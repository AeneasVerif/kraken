/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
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
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 3 (`Sub.Lfk3`)

FrameCalc `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) WP proofs for:
1. `cpc_justify_lfk_hyp` (`cpc_justify_lfk_hyp_wp`)
2. `cpc_check_ord_edges` (`cpc_check_ord_edges_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true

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
open scoped LeanQbe.T.FC

public section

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

private theorem lfk_tags_props {nvBv asBv : BitVec 64}
    (hnv : nvBv.toNat < 2 ^ 32) (has : asBv.toNat ≤ 1) :
    let tagPos := (asBv <<< (1 : Nat)) ||| (nvBv <<< (32 : Nat))
    let tagNeg := (1#64 ||| (asBv <<< (1 : Nat))) ||| (nvBv <<< (32 : Nat))
    ((tagPos &&& 1#64) != 0#64) = false ∧
    ((tagPos >>> 1) &&& 1#64).toNat = asBv.toNat ∧
    (tagPos >>> 32).toNat = nvBv.toNat ∧
    ((tagNeg &&& 1#64) != 0#64) = true ∧
    ((tagNeg >>> 1) &&& 1#64).toNat = asBv.toNat ∧
    (tagNeg >>> 32).toNat = nvBv.toNat := by
  dsimp only
  have has01 : asBv = 0#64 ∨ asBv = 1#64 := by
    by_cases h0 : asBv.toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (by change asBv.toNat = 1; omega))
  have hsh32 : (nvBv <<< (32 : Nat)).toNat = nvBv.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have handLow : ∀ (lo : BitVec 64), lo.toNat < 4 → ((lo &&& (nvBv <<< (32 : Nat))) = 0#64) := by
    intro lo hlo; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have hf : lo.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show lo.toNat < 2 ^ 2 from hlo)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i)))
      rw [hf, Bool.false_and]
  rcases has01 with rfl | rfl
  · have hposN : ((0#64 <<< (1 : Nat)) ||| (nvBv <<< (32 : Nat))).toNat = nvBv.toNat * 2 ^ 32 := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (handLow _ (by decide)),
        BitVec.toNat_add, hsh32]; simp; omega
    have hnegN : (((1#64 ||| (0#64 <<< (1 : Nat))) ||| (nvBv <<< (32 : Nat)))).toNat =
        nvBv.toNat * 2 ^ 32 + 1 := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (handLow _ (by decide)),
        BitVec.toNat_add, hsh32, show (1#64 ||| (0#64 <<< (1 : Nat))).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hp0 : (((0#64 <<< (1 : Nat)) ||| (nvBv <<< (32 : Nat))) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hposN, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; change (nvBv.toNat * 2 ^ 32) % 2 = 0; omega
    have hn1 : ((((1#64 ||| (0#64 <<< (1 : Nat))) ||| (nvBv <<< (32 : Nat)))) &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hnegN, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; change (nvBv.toNat * 2 ^ 32 + 1) % 2 = 1; omega
    refine ⟨by rw [hp0]; rfl, ?_, ?_, by rw [hn1]; rfl, ?_, ?_⟩
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hposN, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change ((nvBv.toNat * 2 ^ 32) / 2) % 2 = 0; omega
    · rw [BitVec.toNat_ushiftRight, hposN, Nat.shiftRight_eq_div_pow]; omega
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hnegN, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change ((nvBv.toNat * 2 ^ 32 + 1) / 2) % 2 = 0; omega
    · rw [BitVec.toNat_ushiftRight, hnegN, Nat.shiftRight_eq_div_pow]; omega
  · have hposN : ((1#64 <<< (1 : Nat)) ||| (nvBv <<< (32 : Nat))).toNat =
        nvBv.toNat * 2 ^ 32 + 2 := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (handLow _ (by decide)),
        BitVec.toNat_add, hsh32, show (1#64 <<< (1 : Nat)).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hnegN : (((1#64 ||| (1#64 <<< (1 : Nat))) ||| (nvBv <<< (32 : Nat)))).toNat =
        nvBv.toNat * 2 ^ 32 + 3 := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (handLow _ (by decide)),
        BitVec.toNat_add, hsh32, show (1#64 ||| (1#64 <<< (1 : Nat))).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hp0 : (((1#64 <<< (1 : Nat)) ||| (nvBv <<< (32 : Nat))) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hposN, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; change (nvBv.toNat * 2 ^ 32 + 2) % 2 = 0; omega
    have hn1 : ((((1#64 ||| (1#64 <<< (1 : Nat))) ||| (nvBv <<< (32 : Nat)))) &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hnegN, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; change (nvBv.toNat * 2 ^ 32 + 3) % 2 = 1; omega
    refine ⟨by rw [hp0]; rfl, ?_, ?_, by rw [hn1]; rfl, ?_, ?_⟩
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hposN, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change ((nvBv.toNat * 2 ^ 32 + 2) / 2) % 2 = 1; omega
    · rw [BitVec.toNat_ushiftRight, hposN, Nat.shiftRight_eq_div_pow]; omega
    · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hnegN, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change ((nvBv.toNat * 2 ^ 32 + 3) / 2) % 2 = 1; omega
    · rw [BitVec.toNat_ushiftRight, hnegN, Nat.shiftRight_eq_div_pow]; omega

theorem cpc_justify_lfk_hyp_wp (Γ : Env)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hMatch : Γ.Has "cpc_match_lfk_atom" cpcMatchLfkAtomSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcJustifyLfkHypSpec xs m Q X →
      Func.wp Γ cpc_justify_lfk_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, hypBs, h, scrLen, R_hyp, F,
     hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd, hhDec,
     hscrMin, hscrGeWl, hscrEnd, hhypCase, hm, hQ⟩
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
  let arithSort := (nvAndSort >>> 32).toNat
  let auxOff := c.header.layout.auxOff
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  let MemInv : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      R_hyp ⋆ region scratchPtr scrLen ⋆ F
  have hret0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32, htotEq]
  have hnv32 : nVars < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide)
  rcases lfk_tags_props (nvBv := nvAndSort &&& 0xFFFFFFFF#64) (asBv := nvAndSort >>> 32)
    hnv32 hasLe with ⟨htagPosNeg, htagPosAs, htagPosNv, htagNegNeg, htagNegAs, htagNegNv⟩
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
  have hCallAtom : ∀ {tid : BitVec 32} {tag : BitVec 64} {neg : Bool} {ml : Mem 64}
      {aTid : Arg Val i32} {aTag : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
      aTid.val = tid → aTag.val = tag → tid.toNat < d.nNodes →
      ((tag &&& 1#64) != 0#64) = neg →
      ((tag >>> 1) &&& 1#64).toNat = arithSort →
      (tag >>> 32).toNat = nVars → MemInv ml →
      (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → MemInv m' →
        (rc = 1#64 → DagAtomImpliesLinHyp d arithSort
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) neg tid.toNat h) →
        wp Γ Q X (k (rc, ())) m') →
      wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) "cpc_match_lfk_atom"
        (Arg.var workPtr, aTid, aTag, Arg.var vmapPtr, Arg.var hypPtr,
         Arg.var scratchPtr, ()) k) ml := by
    intro tid tag neg ml aTid aTag k haT haG htidLt hnegEq hasEq hnvEq hml hk
    apply wp_call_of_spec; dsimp only [vals]; rw [haT, haG]; dsimp only [Arg.val]; apply hMatch
    have hmSplit : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ F)) ml :=
      sep_cast hml (by dsimp only [MemInv]; ac_rfl)
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws.state, vmapOff, hypBs, h, scrLen, R_hyp, _,
      hctx, hworkFit, hstEq,
      by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe, htidLt, hvmPtr,
      by rw [hnvEq]; exact hvmBnd, hhDec, by rw [hnvEq]; exact hhypScr,
      hmSplit, fun rc m' hrc01 hm' hrcOk => ?_⟩
    have hmFold : MemInv m' := sep_cast hm' (by dsimp only [MemInv]; ac_rfl)
    exact hk rc m' hrc01 hmFold fun h1 => by simpa only [hnegEq, hasEq, hnvEq] using hrcOk h1
  rcases decodeOneLfkHyp_unpack hhDec with ⟨hhLen8, hhLenNt, hkDec, htermsLen, htermsEq⟩
  have hmHyp0 : (bytes certPtr cert ⋆ R_hyp ⋆
      (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        region scratchPtr scrLen ⋆ F)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_justify_lfk_hyp_body
  refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp0
    (by change 0 + 8 ≤ hypBs.length; exact hhLen8) ?_
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJhom => ?_)
  · have hmSt0 : (bytes workPtr ws.state.toBytes ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F)) m := sep_cast hm (by ac_rfl)
    have hmCert0 : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F)) m := sep_cast hm (by ac_rfl)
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
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)) mAfterP :=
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
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)) mAfterP :=
        sep_cast hmAfterP (by dsimp only [MemInv]; ac_rfl)
      have hmStL : (bytes workPtr ws.state.toBytes ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)) mAfterP :=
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
      refine hCallAtom rfl rfl hftLt htagPosNeg htagPosAs htagPosNv hmAfterP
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
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)) mAfterP :=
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
      refine hCallAtom rfl rfl hcurLt htagNegNeg htagNegAs htagNegNv hml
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
              R_hyp ⋆ region scratchPtr scrLen ⋆ F)) mx := by
          unfold cpcBufs; simp only [↓reduceIte]
          exact sep_cast hmx (by dsimp only [MemInv]; ac_rfl)
        exact focus_rawNodeRec hdag hcurRaw hmB
      have hmBufs1 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (bytes workPtr ws.state.toBytes ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)) m1 := by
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
        refine hCallAtom rfl rfl ha0Lt htagNegNeg htagNegAs htagNegNv hm1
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
            R_hyp ⋆ region scratchPtr scrLen ⋆ F,
          hdag, sep_cast hm1 (by dsimp only [MemInv]; ac_rfl), ?_⟩
        refine wp_loop_inv (ts := [i32]) (fun (k, ()) mk => k.toNat ≤ nr.a1.toNat ∧ MemInv mk)
          (fun (k, ()) _ => nr.a1.toNat - k.toNat)
          (fun _ hJpool => by
            c0_hfast_nogrp_nobound; exact hJpool (0#32, ()) m1 ⟨Nat.zero_le _, hm1⟩)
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
            R_hyp ⋆ region scratchPtr scrLen ⋆ F)
          hRd32 hctx hcurLt hopOr har3 hkLt rfl ha0kNat
          (sep_cast hmk (by dsimp only [MemInv]; ac_rfl)) fun lk hlkLt hPoolDisj => ?_
        refine hCallAtom rfl rfl hlkLt htagNegNeg htagNegAs htagNegNv hmk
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
    refine wp_jnz_split' (fun hk1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hnt1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    have hkind1 : (auxRd64 hypBs 0).toNat % 256 = 1 := by
      have h1 := congrArg BitVec.toNat (of_decide_eq_true hk1B)
      change (auxRd64 hypBs 0 &&& 0xFF#64).toNat = 1 at h1
      rwa [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at h1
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
    have htv0 : (auxRd64 hypBs 8).toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true htv0B)
    have htcNeg : (auxRd64 hypBs 16).toInt < 0 := by
      dsimp only [Arg.val] at htcNegB
      rw [BitVec.slt_eq_decide, decide_eq_true_eq] at htcNegB
      exact htcNegB
    have hkLt : h.kind = .lt := by rw [hkind1] at hkDec; exact (Option.some.inj hkDec).symm
    have hEq : h = ⟨.lt, [⟨0, (auxRd64 hypBs 16).toInt⟩]⟩ := by
      cases h with
      | mk kd ts =>
        dsimp only at hkLt htermsEq
        subst hkLt
        rw [hnt1] at htermsEq
        simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero]
          at htermsEq
        change _ = (LinHyp.mk .lt [⟨0, (auxRd64 hypBs 16).toInt⟩])
        rw [htermsEq, htv0]
    exact hQ 1#64 m (Or.inr rfl) hm fun _ => Or.inl ⟨(auxRd64 hypBs 16).toInt, htcNeg, hEq⟩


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

theorem bytes64_getD_auxRd64 :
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

theorem cpcWorkAt_eq_loc (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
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
  constructor <;> intro hm <;> framecalc using hm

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
  rw [h56] at hm1
  have hsp := region_split_eq (a := p + 56#64) (n1 := 8) (n2 := scrLen - 64)
    (n := scrLen - 56) (by omega) (by omega)
  have h64 : p + 56#64 + BitVec.ofNat 64 8 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [h64] at hsp; rw [hsp] at hm1
  exact ⟨tmpWs, hlen, by framecalc using hm1⟩

private theorem ord_uncarve_scratch {p : BitVec 64} {scrLen : Nat}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hscr : 64 ≤ scrLen) (hfit : p.toNat + scrLen < 2 ^ 64) (hlen : tmpWs.length = 7)
    (hm : (array (t := i64) p tmpWs ⋆ region (p + 56#64) 8 ⋆
      region (p + 64#64) (scrLen - 64) ⋆ R) m) :
    (region p scrLen ⋆ R) m := by
  have hmA : (array64 p tmpWs ⋆
      (region (p + 56#64) 8 ⋆ region (p + 64#64) (scrLen - 64) ⋆ R)) m := by
    rw [array64_eq_array]; framecalc using hm
  have hr1 : (region p 56 ⋆
      (region (p + 56#64) 8 ⋆ region (p + 64#64) (scrLen - 64) ⋆ R)) m :=
    sep_mono (P := array64 p tmpWs) (P' := region p 56)
      (fun _ h => array64_to_region_len hlen (by omega) h) hmA
  have hr2 : ((region p 56 ⋆ region (p + 56#64) 8) ⋆
      (region (p + 64#64) (scrLen - 64) ⋆ R)) m := by framecalc using hr1
  rw [region_merge_of_sum (n := 64) rfl rfl (by decide : 56 + 8 ≤ 2 ^ 64)] at hr2
  have hr3 : ((region p 64 ⋆ region (p + 64#64) (scrLen - 64)) ⋆ R) m := by framecalc using hr2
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
    (wl : WorkLayout) (ws : CpcWork) (scrLen : Nat) (tmpWs : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    array (t := i64) pS tmpWs ⋆ region (pS + 56#64) 8 ⋆
    region (pS + 64#64) (scrLen - 64) ⋆ F

private theorem bv64_ord_edge_offs {e : Val i64} (he : 8 * (3 + 2 * e.toNat) < 2 ^ 64) :
    (((2 : Val i64) + (e <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (2 + 2 * e.toNat) ∧
    (((3 : Val i64) + (e <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (3 + 2 * e.toNat) := by
  change ((2#64 + (e <<< (1 : Nat))) <<< (3 : Nat)).toNat = _ ∧
    ((3#64 + (e <<< (1 : Nat))) <<< (3 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (3#64 : BitVec 64).toNat = 3 from rfl]
  omega

theorem cpc_check_ord_edges_wp (Γ : Env)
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
  rcases hact with ⟨hctx, hworkFit, hwlLe, _hstEq, _⟩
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
  have hm0 : OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws scrLen tmpWs0 F m :=
    sep_cast hmCarve0 (by dsimp only [OrdEdgeMem]; ac_rfl)
  have hUnpackExit : ∀ {tmpWs : List (BitVec 64)} {m' : Mem 64},
      tmpWs.length = 7 →
      OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws scrLen tmpWs F m' →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
    intro tmpWs m' hL hm'
    have h1 : (array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆
        region (scratchPtr + 64#64) (scrLen - 64) ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' :=
      sep_cast hm' (by dsimp only [OrdEdgeMem]; ac_rfl)
    have hr := ord_uncarve_scratch (by omega) hscrFit hL h1
    rw [cpcWorkAt_eq_loc, ← hscrPtr]; exact sep_cast hr (by ac_rfl)
  have hret0_ord : ∀ {tmpWs : List (BitVec 64)} {m' : Mem 64},
      tmpWs.length = 7 →
      OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws scrLen tmpWs F m' →
      Q (0#64, ()) m' :=
    fun hL hm' => hQ 0#64 _ (Or.inl rfl) (hUnpackExit hL hm') (fun hc => absurd hc (by decide))
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_check_ord_edges_body
  c0_hstraight
  refine wp_call_aux_rd64 hAux64 (auxOff + ordOff) hmCert0 hordPtr hcertFit
    (by change auxOff + ordOff + 8 + 8 ≤ cert.length; omega) ?_
  c0_hstraight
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
        OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws scrLen tmpWs F ml)
    (fun (eBv, ()) _ => nEdges - eBv.toNat)
    (fun _ hJe => by
      c0_hfast_nogrp_nobound
      exact hJe (0#64, ()) m
        ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), tmpWs0, htmp0L, hm0⟩)
    (fun _ ⟨eBv, ⟨⟩⟩ ml ⟨heLe, hEdgesOk, tmpWs, htmpL, hmL⟩ ihE => ?_)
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
          region (scratchPtr + 64#64) (scrLen - 64) ⋆ F)) ml :=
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
          region (scratchPtr + 56#64) 8 ⋆ region (scratchPtr + 64#64) (scrLen - 64) ⋆ F)) ml :=
      sep_cast hmL (by dsimp only [OrdEdgeMem]; ac_rfl)
    c0_hstraight
    refine wp_store_acc64 scratchPtr 0 (by omega) hmTmp0 (by dsimp only [Arg.val]; simp)
      fun m1 hm1 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 1 (by simp [htmpL]) hm1 (by dsimp only [Arg.val]; rfl)
      fun m2 hm2 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 2 (by simp [htmpL]) hm2 (by dsimp only [Arg.val]; rfl)
      fun m3 hm3 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 3 (by simp [htmpL]) hm3 (by dsimp only [Arg.val]; rfl)
      fun m4 hm4 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 4 (by simp [htmpL]) hm4 (by dsimp only [Arg.val]; rfl)
      fun m5 hm5 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 5 (by simp [htmpL]) hm5 (by dsimp only [Arg.val]; rfl)
      fun m6 hm6 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 6 (by simp [htmpL]) hm6 (by dsimp only [Arg.val]; rfl)
      fun m7 hm7 => ?_
    dsimp only [Arg.val] at hm7
    let tmpNew : List (BitVec 64) := [768#64, euBv + 1#64, 1#64, evBv + 1#64, -1#64, 0#64, -ekBv]
    have htmpEq : ((((((tmpWs.set 0 ((3 : Val i64) <<< OfNat.ofNat 8)).set 1
        (euBv + (1 : Val i64))).set 2 (1 : Val i64)).set 3
        (evBv + (1 : Val i64))).set 4 (-(1 : Val i64))).set 5
        (0 : Val i64)).set 6 (-ekBv) = tmpNew := by
      rcases tmpWs with
        _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try cases htmpL
      rfl
    have hm7' : (array (t := i64) scratchPtr tmpNew ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (scratchPtr + 56#64) 8 ⋆ region (scratchPtr + 64#64) (scrLen - 64) ⋆ F)) m7 :=
      htmpEq ▸ hm7
    clear hm7; rename_i _ _; let hm7 := hm7'
    have hnv32 : nVars + 1 < 2 ^ 32 := by omega
    rcases ord_tmp_hyp_decode (eu := euBv) (ev := evBv) (ek := ekBv)
      (by omega) (by omega) hekLo hekHi with ⟨hhyBsLen, hhyBsDec⟩
    have harrBytes : (array (t := i64) scratchPtr tmpNew : Mem 64 → Prop) =
        bytes scratchPtr (bytes64 tmpNew) := by
      rw [← array64_eq_array, Common.array64_eq_bytes scratchPtr tmpNew
        (by show 8 * 7 ≤ 2 ^ 64; decide)]
    have hnv1Nat : ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat = nVars + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by dsimp only [nVars] at hnv32 ⊢; omega)]
    rcases bv64_pack32_lo_hi (a := (nvAndSort &&& 0xFFFFFFFF#64) + 1#64)
      (b := nvAndSort >>> 32) (by rw [hnv1Nat]; exact hnv32) hasLe with ⟨hnv1Lo, hnv1Hi⟩
    rw [hnv1Nat] at hnv1Lo
    have hnv1Val : ((nvAndSort &&& (4294967295 : Val i64)) + (1 : Val i64) |||
        (nvAndSort >>> 32) <<< 32) =
        ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64 ||| (nvAndSort >>> 32) <<< 32) := rfl
    have hscr64Val : scratchPtr + (64 : Val i64) = scratchPtr + 64#64 := rfl
    c0_hstraight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hnv1Val, hscr64Val]; apply hJust
    have hmJust : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        bytes scratchPtr (bytes64 tmpNew) ⋆ region (scratchPtr + 64#64) (scrLen - 64) ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (scratchPtr + 56#64) 8 ⋆ F)) m7 := by
      rw [harrBytes] at hm7; exact sep_cast hm7 (by ac_rfl)
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      vmapOff, bytes64 tmpNew,
      ⟨.le, [⟨euBv.toNat + 1, 1⟩, ⟨evBv.toNat + 1, -1⟩, ⟨0, -ekBv.toInt⟩]⟩,
      scrLen - 64, bytes scratchPtr (bytes64 tmpNew), _,
      hstepPtr, hactCopy,
      by rw [hnv1Lo]; omega,
      by rw [hnv1Lo]; omega,
      by rw [hnv1Hi]; exact hasLe,
      hvmPtr,
      by rw [hnv1Lo]; omega,
      hhyBsDec,
      by rw [hnv1Lo]; omega,
      by dsimp only [wl] at hscrPtrNat hscrOffLe ⊢; rw [hsubScrNat, hscrPtrNat]; omega,
      by dsimp only [wl] at hscrPtrNat hscrOffLe ⊢; rw [hsubScrNat, hscrPtrNat, hscrLen]; omega,
      Or.inl ⟨by rw [hhyBsLen]; omega, rfl⟩,
      hmJust, fun rJ m8 hrJ01 hm8 hrJOk => ?_⟩
    have hm8Ord :
        OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws scrLen tmpNew F m8 := by
      rw [← harrBytes] at hm8; exact sep_cast hm8 (by dsimp only [OrdEdgeMem]; ac_rfl)
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nobound; exact hret0_ord (by rfl) hm8Ord)
      (fun hrJNe0 => ?_)
    c0_hfast_nogrp_nobound
    have he1 : (eBv + (1 : Val i64)).toNat = eBv.toNat + 1 := by
      change (eBv + 1#64).toNat = _; rw [BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hjust1 := hrJOk (hrJ01.resolve_left (of_decide_eq_false hrJNe0))
    dsimp only at hjust1
    rw [hnv1Hi, hnv1Lo, Nat.add_sub_cancel] at hjust1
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


#assert_std3 cpc_justify_lfk_hyp_wp
#assert_std3 cpc_check_ord_edges_wp

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
