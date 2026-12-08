/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLrat1
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLrat2Aux
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lrat_check_bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.Omega

/-!
# Sundance LRAT Clause Entailment & Dispatcher WP Proofs (`HelpersSubLrat2`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for:
* `sc_lrat_lit_in_clause_wp`
* `sc_lrat_formula_entails_cl_wp`
* `sc_check_sub_lrat_wp` (linking directly to verified `lb_parse_dimacs_header` and
  `lrat_check_bytes`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

/-! ## 1. Pure Helpers for `LitMap`, `SubLratArgs` & `region` Carving -/

private theorem lrat_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0083) (hf : flags.toNat = 0) :
    opc = StepOp.subLrat.toUInt16 ∧ routeAuxSubKind opc flags = some .lrat := by
  have ho' : opc = 0x0083 := u16_eq_of_toNat (by simpa using ho)
  have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf)
  subst ho' hf'; exact ⟨rfl, rfl⟩


theorem decodeLitMap?_of_len {lmBytes : List UInt8} {n : Nat} (h : lmBytes.length = 8 * n) :
    ∃ litMap, decodeLitMap? lmBytes 0 n = some litMap ∧
      litMap.size = n ∧
      ∀ j < n, litMap[j]? = some ⟨rd32Bs lmBytes (8 * j), rd32Bs lmBytes (8 * j + 4)⟩ :=
  decodeLitMap?_of_len_aux h

/-! ## 2. `sc_lrat_lit_in_clause_wp` -/

private theorem wp_unwrap_not_at_lrat {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr nodeOff tid : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff) (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ r, (r ≠ 0xFFFFFFFF#64 →
      ∃ n, prob.nodes[tid.toNat]? = some n ∧ n.op = NodeOp.not.toUInt16 ∧
        n.ar = .inline1 ∧ r.toNat = n.a0.toNat ∧ n.a0.toNat < prob.nodes.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hUnwrap (probPtr, nodeOff, tid, ()) m _ X ⟨prob, probBytes, R, hm, hprob, hwf, hno, htid, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_load_info_01 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {infoPtr w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) infoPtr [w0, w1, w2] ⋆ R) m)
    (hk : wp Γ Q X (k w0 w1) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o0.fst, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun a =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o1.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun b => k a b) m := by
  rw [array_cons, array_cons, array_cons, array_nil] at hm
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_load_cl_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {clBuf iBv : BitVec 64} {clWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hi : iBv.toNat < clWs.length) (hlen : clWs.length < 2 ^ 61)
    (hm : (array (t := i64) clBuf clWs ⋆ R) m)
    (hk : wp Γ Q X (k (clWs[iBv.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var iBv, Arg.imm 8, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var clBuf, Arg.var o.fst, ())) fun p =>
      .load i64 (Arg.var p.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hdiv : (iBv * 8#64).toNat / 8 = iBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < clWs.length) (hb : b < clWs.length),
          a = b → clWs[a]'ha = clWs[b]'hb := by rintro a _ _ _ rfl; rfl
      simpa only [hcongr _ _ _ hi hdiv] using hk


theorem sc_lrat_lit_in_clause_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec) :
    ∀ xs m Q X, scLratLitInClauseSpec xs m Q X →
      Func.wp Γ sc_lrat_lit_in_clause_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, lmPtr, nLits, clInfo, tidBv, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, lmBytes, litMap, clBuf, nCl, w2, clWs, R,
     hm, hprob, hwf, hno, htidLt, hlmLen, hnlMax, hdecLm, huniq, hnClLe, hcl61, hQ⟩
  unfold Func.wp sc_lrat_lit_in_clause_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨hlmSz, hlmGet⟩ := decodeLitMap?_getElem hlmLen hdecLm
  have hlm60 : lmBytes.length < 2 ^ 60 := by omega
  have hpbMem : (bytes probPtr probBytes ⋆ (bytes lmPtr lmBytes ⋆
      array (t := i64) clInfo [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ R)) mem := by
    framecalc using hm
  have hlmMem : (bytes lmPtr lmBytes ⋆ (bytes probPtr probBytes ⋆
      array (t := i64) clInfo [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ R)) mem := by
    framecalc using hm
  have hinfoMem : (array (t := i64) clInfo [clBuf, nCl, w2] ⋆ (bytes probPtr probBytes ⋆
      bytes lmPtr lmBytes ⋆ array (t := i64) clBuf clWs ⋆ R)) mem := by framecalc using hm
  have hclMem : (array (t := i64) clBuf clWs ⋆ (bytes probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
      array (t := i64) clInfo [clBuf, nCl, w2] ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_info_01 hinfoMem ?_
  refine wp_unwrap_not_at_lrat hUnwrap hpbMem hprob hwf hno htidLt fun innerBv hinner => ?_
  -- Outer loop `while (i < n_cl)`
  refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => ml = mem ∧ iBv.toNat ≤ nCl.toNat)
    (fun (iBv, ()) _ => nCl.toNat - iBv.toNat)
    (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) mem ⟨rfl, Nat.zero_le _⟩) ?_
  rintro Ji ⟨iBv, ⟨⟩⟩ ml ⟨hmlI, hiLe⟩ ihI
  subst ml
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun _ => by simp only [wp]; exact hret0)
  dsimp only at hiLt; change iBv.toNat < nCl.toNat at hiLt
  have hiCl : iBv.toNat < clWs.length := by omega
  refine wp_load_cl_at hiCl hcl61 hclMem ?_
  let code := clWs[iBv.toNat]'hiCl
  have hcodeMem : code ∈ clWs.take nCl.toNat := by
    rw [List.mem_iff_getElem]
    exact ⟨iBv.toNat, by rw [List.length_take]; omega, by simp [code]⟩
  refine wp_let_lshr_imm (n := 1) rfl (by decide) ?_
  refine wp_let_and_imm ?_; dsimp only
  let vBv := code >>> (1 : Nat)
  let isNegBv := code &&& 1#64
  have hvNat : vBv.toNat = code.toNat >>> 1 := by
    dsimp only [vBv]; rw [BitVec.toNat_ushiftRight]
  have hisNat : isNegBv.toNat = code.toNat &&& 1 := by
    dsimp only [isNegBv]; rw [BitVec.toNat_and]; rfl
  -- Inner loop `while (j < n_lits)`
  refine wp_loop_inv (ts := [i64])
    (fun (jBv, ()) ml => ml = mem ∧ jBv.toNat ≤ nLits.toNat)
    (fun (jBv, ()) _ => nLits.toNat - jBv.toNat)
    (by rintro Jj hJj; simp only [wp]; exact hJj (0#64, ()) mem ⟨rfl, Nat.zero_le _⟩) ?_
  rintro Jj ⟨jBv, ⟨⟩⟩ ml ⟨hmlJ, hjLe⟩ ihJ
  subst ml
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun _ => by
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := bv64_toNat_add_one (by omega)
    exact ihI (iBv + 1#64, ()) mem (by dsimp only; rw [hi1]; omega) ⟨rfl, by omega⟩)
  dsimp only at hjLt; change jBv.toNat < nLits.toNat at hjLt
  have hj8 : (jBv * 8#64).toNat = 8 * jBv.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hj8_4 : (jBv * 8#64 + 4#64).toNat = 8 * jBv.toNat + 4 := by
    rw [bv64_add_toNat_eq (by rw [hj8]; change _ + 4 < _; omega), hj8]; rfl
  refine wp_join_grp1_bv
    (P := fun jN m' => m' = mem ∧ jN.toNat ≤ nLits.toNat ∧ jBv.toNat < jN.toNat)
    (fun jN m' ⟨hm', hjN, hgt⟩ => by
      subst m'; simp only [wp]
      exact ihJ (jN, ()) mem (by dsimp only; omega) ⟨rfl, hjN⟩) ?_
  rintro JjN hJjN
  refine wp_lrat_mul8 ?_; dsimp only
  refine wp_rd32_at hRd32 hlmMem hlm60
    (by change (jBv * 8#64).toNat + 4 ≤ _; rw [hj8]; omega) ?_; dsimp only
  refine wp_let_cmp_eq_split (fun hveq => ?_) (fun _ => by
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_toNat_add_one (by omega)
    exact hJjN (jBv + 1#64) mem ⟨rfl, by omega, by omega⟩)
  refine wp_lrat_mul8 ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hlmMem hlm60
    (by change (jBv * 8#64 + 4#64).toNat + 4 ≤ _; rw [hj8_4]; omega) ?_; dsimp only
  let mtidBv := rd32Bv64 lmBytes (jBv * 8#64 + 4#64).toNat
  have heAt := hlmGet jBv.toNat hjLt
  have hlk := litMapLookup_of_unique_idx heAt huniq
  have hvarEq : (rd32Bs lmBytes (8 * jBv.toNat)).toNat = code.toNat >>> 1 := by
    have h := congrArg BitVec.toNat hveq
    rw [rd32Bv64_toNat, hj8] at h; rw [← hvNat]; exact h
  have hmtidEq : mtidBv.toNat = (rd32Bs lmBytes (8 * jBv.toNat + 4)).toNat := by
    dsimp only [mtidBv]; rw [rd32Bv64_toNat, hj8_4]
  have hlkV : litMapLookup litMap (code.toNat >>> 1) =
      some (rd32Bs lmBytes (8 * jBv.toNat + 4)) := by
    rw [← hvarEq]; exact hlk
  -- Join point after `if (is_neg == 0 && m_tid == tid)`
  refine wp_join_grp0_bv (P := fun m' => m' = mem)
    (fun m' hm' => by
      subst m'
      refine wp_let_cmp_eq_imm_split (fun his1 => ?_) (fun _ => by
        simp only [wp]; exact hJjN nLits mem ⟨rfl, Nat.le_refl _, hjLt⟩)
      refine wp_let_cmp_ne_imm_split (fun hinNe => ?_) (fun _ => by
        simp only [wp]; exact hJjN nLits mem ⟨rfl, Nat.le_refl _, hjLt⟩)
      refine wp_let_cmp_eq_split (fun hmtIn => ?_) (fun _ => by
        simp only [wp]; exact hJjN nLits mem ⟨rfl, Nat.le_refl _, hjLt⟩)
      simp only [wp]
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨code, hcodeMem, Or.inr ⟨?_, ?_⟩⟩
      · have h := congrArg BitVec.toNat his1; change isNegBv.toNat = 1 at h; rw [← hisNat]; exact h
      · obtain ⟨nd, hndAt, hop, har, hinEq, _⟩ := hinner (fun h => hinNe h)
        have htidU32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
          change tidBv.toNat % 2 ^ 32 = tidBv.toNat
          have := (ProbWireView.of_decode hprob).nNodes_lt; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨nd, by rw [htidU32]; exact hndAt, hop, har, ?_⟩
        rw [hlkV]; congr 1
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have h := congrArg BitVec.toNat hmtIn
        change mtidBv.toNat = innerBv.toNat at h
        change (rd32Bs lmBytes (8 * jBv.toNat + 4)).toNat = nd.a0.toNat
        rw [← hmtidEq, h, hinEq]) ?_
  rintro J1 hJ1
  refine wp_let_cmp_eq_imm_split (fun his0 => ?_) (fun _ => by simp only [wp]; exact hJ1 mem rfl)
  refine wp_let_cmp_eq_split (fun hmtTid => ?_) (fun _ => by simp only [wp]; exact hJ1 mem rfl)
  simp only [wp]
  refine hQ 1#64 (Or.inr rfl) fun _ => ⟨code, hcodeMem, Or.inl ⟨?_, ?_⟩⟩
  · have h := congrArg BitVec.toNat his0; change isNegBv.toNat = 0 at h; rw [← hisNat]; exact h
  · rw [hlkV]; congr 1
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat hmtTid
    change mtidBv.toNat = tidBv.toNat at h
    have h32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
      change tidBv.toNat % 2 ^ 32 = tidBv.toNat
      have := (ProbWireView.of_decode hprob).nNodes_lt; exact Nat.mod_eq_of_lt (by omega)
    change (rd32Bs lmBytes (8 * jBv.toNat + 4)).toNat = (UInt32.ofNat tidBv.toNat).toNat
    rw [h32, ← hmtidEq, h]

/-! ## 3. `sc_lrat_formula_entails_cl_wp` -/

private theorem wp_lrat_lit_in_cl_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLit : Γ.Has "sc_lrat_lit_in_clause" scLratLitInClauseSpec)
    {prob : SundanceProb} {probBytes lmBytes : List UInt8} {litMap : Array LitMapEntry}
    {probPtr nodeOff lmPtr nLits infoPtr tid clBuf nCl w2 : BitVec 64}
    {clWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
      array (t := i64) infoPtr [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff) (htid : tid.toNat < prob.nodes.size)
    (hlmLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap) (huniq : LitMapVarsUnique litMap)
    (hnClLe : nCl.toNat ≤ clWs.length) (hcl61 : clWs.length < 2 ^ 61)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ClCodesMatchLit prob litMap (clWs.take nCl.toNat) (UInt32.ofNat tid.toNat)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lrat_lit_in_clause"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var lmPtr, Arg.var nLits, Arg.var infoPtr,
       Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hLit (probPtr, nodeOff, lmPtr, nLits, infoPtr, tid, ()) m _ X
      ⟨prob, probBytes, lmBytes, litMap, clBuf, nCl, w2, clWs, R,
       hm, hprob, hwf, hno, htid, hlmLen, hnlMax, hdecLm, huniq, hnClLe, hcl61, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_load_info_2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {infoPtr w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) infoPtr [w0, w1, w2] ⋆ R) m) (hk : wp Γ Q X (k w2) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o2.fst, ())) fun p =>
      .load i64 (Arg.var p.fst) k) m := by
  rw [array_cons, array_cons, array_cons, array_nil] at hm
  have hc : (cell64 (infoPtr + 16#64) w2 ⋆
      (cell64 infoPtr w0 ⋆ cell64 (infoPtr + 8#64) w1 ⋆ R)) m := by
    rw [show infoPtr + 16#64 = infoPtr + 8#64 + 8#64 by bv_omega]; framecalc using hm
  clear hm
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_lrat_pool_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {poolOff poBv kBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (poolOff + (poBv + kBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var poBv, Arg.var kBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem arity_eq_pooled_lrat {a : ArityCode} (h : a.toUInt16.toNat = 3) : a = .pooled := by
  cases a <;> simp [ArityCode.toUInt16] at h; rfl

theorem sc_lrat_formula_entails_cl_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hLit : Γ.Has "sc_lrat_lit_in_clause" scLratLitInClauseSpec) :
    ∀ xs m Q X, scLratFormulaEntailsClSpec xs m Q X →
      Func.wp Γ sc_lrat_formula_entails_cl_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, lmPtr, infoPtr, tidBv, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, lmBytes, litMap, clBuf, nCl, nLits, clWs, R,
     hm, hprob, hwf, hno, hpo, htidLt, hlmLen, hnlMax, hdecLm, huniq, hnClLe, hcl61, hQ⟩
  unfold Func.wp sc_lrat_formula_entails_cl_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64
  have hnoB := hpv.node_bound; have hpoB := hpv.pool_bound
  have hnNodes32 := hpv.nNodes_lt; have hnPoolEq := hpv.nPool_eq
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hpbMem : (bytes probPtr probBytes ⋆ (bytes lmPtr lmBytes ⋆
      array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ R)) mem := by
    framecalc using hm
  have hinfoMem : (array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆ (bytes probPtr probBytes ⋆
      bytes lmPtr lmBytes ⋆ array (t := i64) clBuf clWs ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_info_2 hinfoMem ?_
  refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno htidLt hlmLen hnlMax hdecLm huniq hnClLe hcl61
    fun rc0 _ hok0 => ?_
  refine wp_let_cmp_eq_imm_split (fun hrc0 => ?_) (fun _ => ?_)
  · simp only [wp]
    exact hQ 1#64 (Or.inr rfl) fun _ cert hcdag M ρ cl hcls htidH =>
      lrat_lit_holds_of_match hcdag M ρ hcls (hok0 hrc0) htidH
  · obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get tidBv.toNat htidLt
    have hrec : (nodeOff + tidBv * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * tidBv.toNat := by
      rw [bv64_add_mul16_toNat_fast (by rw [hno]; omega), hno]
    have hr4 : (nodeOff + tidBv * 16#64 + 4#64).toNat =
        prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 4 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
    have hr8 : (nodeOff + tidBv * 16#64 + 8#64).toNat =
        prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 8 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
    have htidU32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
      change tidBv.toNat % 2 ^ 32 = tidBv.toNat; exact Nat.mod_eq_of_lt (by omega)
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
    refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_; dsimp only
    let w2Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8#64).toNat
    have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
      rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 hopW
    have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
      rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 harW
    -- Join point after `if (op == SC_OP_OR)` -> `if (op == SC_OP_AND)`
    refine wp_join_grp0_bv (P := fun m' => m' = mem)
      (fun m' hm' => by
        subst m'
        refine wp_join_grp0_bv (P := fun m'' => m'' = mem)
          (fun m'' hm'' => by subst m''; simp only [wp]; exact hret0) ?_
        rintro Jend hJend
        refine wp_let_cmp_eq_imm_split (fun hopAnd => ?_) (fun _ => by
          simp only [wp]; exact hJend mem rfl)
        have hopEq : nd.op = NodeOp.and.toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have h := congrArg BitVec.toNat hopAnd; change (w2Bv &&& 65535#64).toNat = 9 at h
          rw [hopE] at h; exact h
        refine wp_join_grp0_fwd_bv fun Jend2 hJend2 => ?_
        refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => ?_)
        · -- `AND` `inline2`
          have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
            have h := congrArg BitVec.toNat har2
            change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
          refine wp_rd32_at hRd32 hpbMem hplen60
            (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
          refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
            (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
          dsimp only
          let c0Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat
          let c1Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4#64).toNat
          have hc0E : c0Bv.toNat = nd.a0.toNat :=
            rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
          have hc1E : c1Bv.toNat = nd.a1.toNat :=
            rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
          have hchLt := (hwf.1.2 tidBv.toNat htidLt nd hndAt).2.2
          have hc0Lt : c0Bv.toNat < prob.nodes.size := by
            have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
          have hc1Lt : c1Bv.toNat < prob.nodes.size := by
            have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
          refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hc0Lt hlmLen hnlMax hdecLm huniq
            hnClLe hcl61 fun r0 _ h0Ok => ?_
          refine wp_let_cmp_eq_imm_split (fun hr0 => ?_) (fun _ => ?_)
          · simp only [wp]
            refine hQ 1#64 (Or.inr rfl) fun _ cert hcdag M ρ cl hcls htidH =>
              lrat_clause_holds_of_and_inline2 hcdag M ρ hcls
                (by rw [htidU32]; exact hndAt) hopEq harEq (Or.inl ?_) htidH
            have h := h0Ok hr0
            change ClCodesMatchLit _ _ _ (UInt32.ofNat c0Bv.toNat) at h
            rwa [hc0E, UInt32.ofNat_toNat] at h
          · refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hc1Lt hlmLen hnlMax hdecLm huniq
              hnClLe hcl61 fun r1 _ h1Ok => ?_
            refine wp_let_cmp_eq_imm_split (fun hr1 => ?_) (fun _ => by
              simp only [wp]; exact hJend2 mem (hJend mem rfl))
            simp only [wp]
            refine hQ 1#64 (Or.inr rfl) fun _ cert hcdag M ρ cl hcls htidH =>
              lrat_clause_holds_of_and_inline2 hcdag M ρ hcls
                (by rw [htidU32]; exact hndAt) hopEq harEq (Or.inr ?_) htidH
            have h := h1Ok hr1
            change ClCodesMatchLit _ _ _ (UInt32.ofNat c1Bv.toNat) at h
            rwa [hc1E, UInt32.ofNat_toNat] at h
        · -- `AND` `pooled`
          refine wp_join_grp0_fwd_bv fun Jend3 hJend3 => ?_
          refine wp_let_cmp_eq_imm_split (fun har3 => ?_) (fun _ => by
            simp only [wp]; exact hJend3 mem (hJend2 mem (hJend mem rfl)))
          have harEq : nd.ar = .pooled := arity_eq_pooled_lrat (by
            have h := congrArg BitVec.toNat har3
            change (w2Bv >>> (16 : Nat)).toNat = 3 at h; omega)
          refine wp_rd32_at hRd32 hpbMem hplen60
            (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
          refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
            (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
          dsimp only
          refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 20 + 4 ≤ _; omega) ?_; dsimp only
          let poBv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat
          let lenBv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4#64).toNat
          let nPoolBv := rd32Bv64 probBytes (20 : BitVec 64).toNat
          have hpoE : poBv.toNat = nd.a0.toNat :=
            rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
          have hlenE : lenBv.toNat = nd.a1.toNat :=
            rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
          have hnpoolE : nPoolBv.toNat = prob.pool.size := by
            dsimp only [nPoolBv]; rw [rd32Bv64_toNat]; exact hnPoolEq
          refine wp_let_cmp_ugt_ret0 hret0 fun hpoLeNp => ?_
          refine wp_let_sub_ugt_ret0 hret0 fun hlenLeRem => ?_
          change poBv.toNat ≤ nPoolBv.toNat at hpoLeNp
          change lenBv.toNat ≤ (nPoolBv - poBv).toNat at hlenLeRem
          have hpFit : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
            rw [bv64_sub_toNat_eq hpoLeNp] at hlenLeRem; omega
          refine wp_loop_inv (ts := [i64])
            (fun (kBv, ()) ml => ml = mem ∧ kBv.toNat ≤ lenBv.toNat)
            (fun (kBv, ()) _ => lenBv.toNat - kBv.toNat)
            (by rintro Jk hJk; simp only [wp]; exact hJk (0#64, ()) mem ⟨rfl, Nat.zero_le _⟩) ?_
          rintro Jk ⟨kBv, ⟨⟩⟩ ml ⟨hmlK, hkLe⟩ ihK
          subst ml
          try dsimp only [Blocks.get]
          refine wp_let_cmp_ult_split (fun hkLt => ?_) (fun _ => by
            simp only [wp]; exact hJend3 mem (hJend2 mem (hJend mem rfl)))
          dsimp only at hkLt; change kBv.toNat < lenBv.toNat at hkLt
          have hpOff : (poolOff + (poBv + kBv) * 4#64).toNat =
              prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat) := by
            rw [bv64_add_add_mul4_toNat_fast (by rw [hpo]; omega), hpo]
          refine wp_lrat_pool_off ?_; dsimp only
          refine wp_rd32_at hRd32 hpbMem hplen60
            (by change (poolOff + (poBv + kBv) * 4#64).toNat + 4 ≤ _; rw [hpOff]; omega) ?_
          dsimp only
          let ckBv := rd32Bv64 probBytes (poolOff + (poBv + kBv) * 4#64).toNat
          let ck := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat))
          have hckAt : prob.pool[poBv.toNat + kBv.toNat]? = some ck :=
            hpv.pool_get (poBv.toNat + kBv.toNat) (by omega)
          have hckE : ckBv.toNat = ck.toNat := by dsimp only [ckBv, ck]; rw [rd32Bv64_toNat, hpOff]
          have hckLt : ckBv.toNat < prob.nodes.size := by
            have hch := (hwf.1.2 tidBv.toNat htidLt nd hndAt).2.2 ck.toNat (by
              unfold dagNodeChildIds; rw [harEq]
              refine List.mem_map.mpr ⟨ck, ?_, rfl⟩
              rw [Array.mem_toList_iff, Array.mem_iff_getElem]
              refine ⟨kBv.toNat, by simp [probToDag]; omega, ?_⟩
              rw [Array.getElem_extract]
              have hget := hckAt
              rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
              simpa [probToDag, hpoE] using hget)
            omega
          refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hckLt hlmLen hnlMax hdecLm huniq
            hnClLe hcl61 fun rk _ hkOk => ?_
          refine wp_let_cmp_eq_imm_split (fun hrk1 => ?_) (fun _ => by
            refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
            have hk1 : (kBv + 1#64).toNat = kBv.toNat + 1 := bv64_toNat_add_one (by omega)
            exact ihK (kBv + 1#64, ()) mem (by dsimp only; rw [hk1]; omega) ⟨rfl, by omega⟩)
          simp only [wp]
          refine hQ 1#64 (Or.inr rfl) fun _ cert hcdag M ρ cl hcls htidH =>
            lrat_clause_holds_of_and_pooled hcdag M ρ hcls
              (by rw [htidU32]; exact hndAt) hopEq harEq hpFit (k := kBv.toNat) (by omega)
              (by rw [← hpoE]; exact hckAt) ?_ htidH
          have h := hkOk hrk1
          change ClCodesMatchLit _ _ _ (UInt32.ofNat ckBv.toNat) at h
          rwa [hckE, UInt32.ofNat_toNat] at h) ?_
    rintro JafterOr hJafterOr
    refine wp_let_cmp_eq_imm_split (fun hopOr => ?_) (fun _ => by
      simp only [wp]; exact hJafterOr mem rfl)
    have hopEq : nd.op = NodeOp.or.toUInt16 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have h := congrArg BitVec.toNat hopOr; change (w2Bv &&& 65535#64).toNat = 10 at h
      rw [hopE] at h; exact h
    -- `if (ar == SC_AR_POOLED)` (both branches return, so no join group before inline2)
    refine wp_let_cmp_eq_imm_split (fun har3 => ?_) (fun _ => ?_)
    · -- `OR` `pooled`
      have harEq : nd.ar = .pooled := arity_eq_pooled_lrat (by
        have h := congrArg BitVec.toNat har3; change (w2Bv >>> (16 : Nat)).toNat = 3 at h; omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
      refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
      refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 20 + 4 ≤ _; omega) ?_; dsimp only
      let poBv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat
      let lenBv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4#64).toNat
      let nPoolBv := rd32Bv64 probBytes (20 : BitVec 64).toNat
      have hpoE : poBv.toNat = nd.a0.toNat :=
        rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
      have hlenE : lenBv.toNat = nd.a1.toNat :=
        rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
      have hnpoolE : nPoolBv.toNat = prob.pool.size := by
        dsimp only [nPoolBv]; rw [rd32Bv64_toNat]; exact hnPoolEq
      refine wp_let_cmp_ugt_ret0 hret0 fun hpoLeNp => ?_
      refine wp_let_sub_ugt_ret0 hret0 fun hlenLeRem => ?_
      change poBv.toNat ≤ nPoolBv.toNat at hpoLeNp
      change lenBv.toNat ≤ (nPoolBv - poBv).toNat at hlenLeRem
      have hpFit : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
        rw [bv64_sub_toNat_eq hpoLeNp] at hlenLeRem; omega
      refine wp_loop_inv (ts := [i64])
        (fun (kBv, ()) ml => ml = mem ∧ kBv.toNat ≤ lenBv.toNat ∧
          ∀ j < kBv.toNat, ∃ dk, prob.pool[nd.a0.toNat + j]? = some dk ∧
            ClCodesMatchLit prob litMap (clWs.take nCl.toNat) dk)
        (fun (kBv, ()) _ => lenBv.toNat - kBv.toNat)
        (by rintro Jk hJk; simp only [wp]
            exact hJk (0#64, ()) mem
              ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
        ?_
      rintro Jk ⟨kBv, ⟨⟩⟩ ml ⟨hmlK, hkLe, hall⟩ ihK
      subst ml
      try dsimp only [Blocks.get]
      refine wp_let_cmp_ult_split (fun hkLt => ?_) (fun hkGe => ?_)
      · dsimp only at hkLt; change kBv.toNat < lenBv.toNat at hkLt
        have hpOff : (poolOff + (poBv + kBv) * 4#64).toNat =
            prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat) := by
          rw [bv64_add_add_mul4_toNat_fast (by rw [hpo]; omega), hpo]
        refine wp_lrat_pool_off ?_; dsimp only
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (poolOff + (poBv + kBv) * 4#64).toNat + 4 ≤ _; rw [hpOff]; omega) ?_
        dsimp only
        let dkBv := rd32Bv64 probBytes (poolOff + (poBv + kBv) * 4#64).toNat
        let dk := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat))
        have hdkAt : prob.pool[poBv.toNat + kBv.toNat]? = some dk :=
          hpv.pool_get (poBv.toNat + kBv.toNat) (by omega)
        have hdkE : dkBv.toNat = dk.toNat := by dsimp only [dkBv, dk]; rw [rd32Bv64_toNat, hpOff]
        have hdkLt : dkBv.toNat < prob.nodes.size := by
          have hch := (hwf.1.2 tidBv.toNat htidLt nd hndAt).2.2 dk.toNat (by
            unfold dagNodeChildIds; rw [harEq]
            refine List.mem_map.mpr ⟨dk, ?_, rfl⟩
            rw [Array.mem_toList_iff, Array.mem_iff_getElem]
            refine ⟨kBv.toNat, by simp [probToDag]; omega, ?_⟩
            rw [Array.getElem_extract]
            have hget := hdkAt
            rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
            simpa [probToDag, hpoE] using hget)
          omega
        refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hdkLt hlmLen hnlMax hdecLm huniq
          hnClLe hcl61 fun rk h01k hkOk => ?_
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hrkNe => ?_
        refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        have hk1 : (kBv + 1#64).toNat = kBv.toNat + 1 := bv64_toNat_add_one (by omega)
        refine ihK (kBv + 1#64, ()) mem (by dsimp only; rw [hk1]; omega)
          ⟨rfl, by omega, fun j hj => ?_⟩
        rw [hk1] at hj
        by_cases hlt : j < kBv.toNat
        · exact hall j hlt
        · have hjEq : j = kBv.toNat := by omega
          subst hjEq
          refine ⟨dk, by rw [← hpoE]; exact hdkAt, ?_⟩
          have h := hkOk (h01k.resolve_left hrkNe)
          change ClCodesMatchLit _ _ _ (UInt32.ofNat dkBv.toNat) at h
          rwa [hdkE, UInt32.ofNat_toNat] at h
      · simp only [wp]
        dsimp only at hkGe; change lenBv.toNat ≤ kBv.toNat at hkGe
        refine hQ 1#64 (Or.inr rfl) fun _ cert hcdag M ρ cl hcls htidH =>
          lrat_clause_holds_of_or_pooled hcdag M ρ hcls
            (by rw [htidU32]; exact hndAt) hopEq harEq hpFit
            (fun j hj => hall j (by omega)) htidH
    · -- `if (ar == SC_AR_INLINE2)`
      refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => by
        simp only [wp]; exact hJafterOr mem rfl)
      refine wp_loop_inv (ts := [i64, i64])
        (fun (curBv, budBv, ()) ml => ml = mem ∧ curBv.toNat < prob.nodes.size ∧
          ∀ (cert : SundanceCert), CertDagWf prob cert →
            ∀ (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) (cl : CNF.Clause Nat),
              cl.literals = (clWs.take nCl.toNat).map decodeClCode →
              evalBoolNode (extendDag prob cert) M ρ (UInt32.ofNat tidBv.toNat) →
              evalBoolNode (extendDag prob cert) M ρ (UInt32.ofNat curBv.toNat) ∨
              ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l)
        (fun (_, budBv, ()) _ => budBv.toNat)
        (by rintro Jc hJc; simp only [wp]
            exact hJc (tidBv, 1024#64, ()) mem ⟨rfl, htidLt, fun _ _ _ _ _ _ h => Or.inl h⟩) ?_
      rintro Jc ⟨curBv, budBv, ⟨⟩⟩ ml ⟨hmlC, hcurLt, hcurOr⟩ ihC
      subst ml
      try dsimp only [Blocks.get]
      refine wp_let_cmp_ugt_imm_split_bv (fun hbudPos => ?_) (fun _ => by
        simp only [wp]; exact hret0)
      change 0 < budBv.toNat at hbudPos
      have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
        rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]
        change budBv.toNat - 1 < _; omega
      refine wp_let_sub_imm_bv ?_; dsimp only
      obtain ⟨cnd, hcndAt, hca0W, hca1W, hcopW, hcarW, _⟩ := hpv.node_get curBv.toNat hcurLt
      have hcrec : (nodeOff + curBv * 16#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat := by
        rw [bv64_add_mul16_toNat_fast (by rw [hno]; omega), hno]
      have hcr4 : (nodeOff + curBv * 16#64 + 4#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 4 := by
        rw [bv64_add_toNat_eq (by rw [hcrec]; change _ + 4 < _; omega), hcrec]; rfl
      have hcr8 : (nodeOff + curBv * 16#64 + 8#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 8 := by
        rw [bv64_add_toNat_eq (by rw [hcrec]; change _ + 8 < _; omega), hcrec]; rfl
      refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
      refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
        (by change (nodeOff + curBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hcr8]; omega) ?_
      dsimp only
      let cw2Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 8#64).toNat
      have hcopE : (cw2Bv &&& 65535#64).toNat = cnd.op.toNat :=
        rd32Bv64_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hcr8 hcopW
      have hcarE : (cw2Bv >>> (16 : Nat)).toNat = cnd.ar.toUInt16.toNat :=
        rd32Bv64_hi16_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hcr8 hcarW
      -- Join point for `else return sc_lrat_lit_in_clause(..., cur)`
      refine wp_join_grp0_bv (P := fun m'' => m'' = mem)
        (fun m'' hm'' => by
          subst m''
          refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hcurLt hlmLen hnlMax hdecLm huniq
            hnClLe hcl61 fun rC h01C hCOk => ?_; dsimp only; simp only [wp]
          refine hQ rC h01C fun hr1 cert hcdag M ρ cl hcls htidH => ?_
          rcases hcurOr cert hcdag M ρ cl hcls htidH with hcurH | hlit
          · exact lrat_lit_holds_of_match hcdag M ρ hcls (hCOk hr1) hcurH
          · exact hlit) ?_
      rintro Jelse hJelse
      refine wp_let_and_imm ?_
      refine wp_let_cmp_eq_imm_split (fun hcop10 => ?_) (fun _ => by
        simp only [wp]; exact hJelse mem rfl)
      refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
      refine wp_let_cmp_eq_imm_split (fun hcar2 => ?_) (fun _ => by
        simp only [wp]; exact hJelse mem rfl)
      have hcopEq : cnd.op = NodeOp.or.toUInt16 := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have h := congrArg BitVec.toNat hcop10; change (cw2Bv &&& 65535#64).toNat = 10 at h
        rw [hcopE] at h; exact h
      have hcarEq : cnd.ar = .inline2 := bv_ar_from_u16.2.1 (by
        have h := congrArg BitVec.toNat hcar2; change (cw2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + curBv * 16#64).toNat + 4 ≤ _; rw [hcrec]; omega) ?_; dsimp only
      let l0Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64).toNat
      have hl0E : l0Bv.toNat = cnd.a0.toNat :=
        rd32Bv64_u32_of_off (nodeOff + curBv * 16#64) hcrec hca0W
      have hchLt := (hwf.1.2 curBv.toNat hcurLt cnd hcndAt).2.2
      have hl0Lt : l0Bv.toNat < prob.nodes.size := by
        have h := hchLt cnd.a0.toNat (by simp [dagNodeChildIds, hcarEq]); omega
      refine wp_lrat_lit_in_cl_at hLit hm hprob hwf hno hl0Lt hlmLen hnlMax hdecLm huniq
        hnClLe hcl61 fun r0 h01_0 h0Ok => ?_
      refine wp_let_cmp_eq_imm_ret0 hret0 fun hr0Ne => ?_
      have hr0_1 : r0 = 1#64 := h01_0.resolve_left hr0Ne
      refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
        (by change (nodeOff + curBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hcr4]; omega) ?_
      dsimp only; simp only [wp]
      let l1Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 4#64).toNat
      have hl1E : l1Bv.toNat = cnd.a1.toNat :=
        rd32Bv64_u32_of_off (nodeOff + curBv * 16#64 + 4#64) hcr4 hca1W
      have hl1Lt : l1Bv.toNat < prob.nodes.size := by
        have h := hchLt cnd.a1.toNat (by simp [dagNodeChildIds, hcarEq]); omega
      refine ihC (l1Bv, budBv - 1#64, ()) mem hbud1
        ⟨rfl, hl1Lt, fun cert hcdag M ρ cl hcls htidH => ?_⟩
      rcases hcurOr cert hcdag M ρ cl hcls htidH with hcurH | hlit
      · have hcurU32 : (UInt32.ofNat curBv.toNat).toNat = curBv.toNat := by
          change curBv.toNat % 2 ^ 32 = curBv.toNat; exact Nat.mod_eq_of_lt (by omega)
        rcases evalBoolNode_or_inline2_elim hcdag M ρ (tid := UInt32.ofNat curBv.toNat)
            (by rw [hcurU32]; exact hcndAt) hcopEq hcarEq hcurH with ha0H | ha1H
        · right
          have hm0 := h0Ok hr0_1
          change ClCodesMatchLit _ _ _ (UInt32.ofNat l0Bv.toNat) at hm0
          rw [hl0E, UInt32.ofNat_toNat] at hm0
          exact lrat_lit_holds_of_match hcdag M ρ hcls hm0 ha0H
        · left; rw [hl1E, UInt32.ofNat_toNat]; exact ha1H
      · exact Or.inr hlit

/-! ## 4. `sc_check_sub_lrat_wp` -/


theorem sc_check_sub_lrat_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hHdr : Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec)
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    (hParseCl : Γ.Has "sc_lrat_parse_clause" scLratParseClauseSpec)
    (hEntails : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec) :
    ∀ xs m Q X, scCheckSubLratSpec xs m Q X → Func.wp Γ sc_check_sub_lrat_body xs m Q X := by
  rintro ⟨statePtr, stepIdxBv, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hstPtr, hsiEq, hstepLt, hscopes0, hinv, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_check_sub_lrat_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, hcertFit, hworkFit, hnpn, _, _, _, _, hftLen,
    _, _, _, _, _, hswOff, hlayTot, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hcv := CertWireView.of_decode hcert
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64
  have hch := hcv.hdr_eq; have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hswLt32 : cert.hdr.stepWords.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 litMapWs m' (Or.inl rfl) rfl hm' (fun hc => absurd hc (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hcell0⟩, ⟨_, hcell16⟩, _, ⟨_, hcell48⟩, _, ⟨_, hcell112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by unfold CheckMem at hm; framecalc using hm)
  obtain ⟨Rcb, hcbMem⟩ : ∃ Rcb, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  dsimp only
  refine wp_load_cell64_0 hcell0 ?_; refine wp_load_cell64_off hcell16 ?_
  refine wp_certSec_imm_var hCertSec hcbMem hclen64 hclen60 fun stepOff hstepOffDef => ?_
  refine wp_rd32_imm_var hRd32 hcbMem hclen60 (by change 32 + 4 ≤ _; omega)
    fun stepWords hstepWordsDef => ?_
  refine wp_certSec_imm_var hCertSec hcbMem hclen64 hclen60 fun auxBase hauxBaseDef => ?_
  refine wp_rd32_imm_var hRd32 hcbMem hclen60 (by change 44 + 4 ≤ _; omega)
    fun auxBytes hauxBytesDef => ?_
  have hstoEq : stepOff.toNat = cert.hdr.layout.stepOff := by
    rw [hstepOffDef]
    exact certSecOff_bv64_toNat hch (5 : BitVec 64) (by change cert.hdr.layout.stepOff < _; omega)
  have habEq : auxBase.toNat = cert.hdr.layout.auxOff := by
    rw [hauxBaseDef]
    exact certSecOff_bv64_toNat hch (6 : BitVec 64) (by change cert.hdr.layout.auxOff < _; omega)
  have hswEq : stepWords.toNat = cert.hdr.stepWords.toNat := by
    rw [hstepWordsDef]; exact rd32Bv64_eq_of_off (32 : BitVec 64) rfl hcv.stepWords_eq
  have haxEq : auxBytes.toNat = cert.hdr.auxBytes.toNat := by
    rw [hauxBytesDef]; exact rd32Bv64_eq_of_off (44 : BitVec 64) rfl hcv.auxBytes_eq
  dsimp only
  refine wp_findStep_at hFindStep hcbMem (by omega) (by omega) hclen60 fun soff hsoffOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hsoffNe => ?_
  obtain ⟨posStep, hposEq, hposEnd, hsoffVal⟩ := hsoffOk hsoffNe
  have hsoffNat : soff.toNat = cert.hdr.layout.stepOff + 4 * posStep := by
    rw [hsoffVal, BitVec.toNat_ofNat, hstoEq]; exact Nat.mod_eq_of_lt (by omega)
  have hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat := by
    rw [hsoffNat, hposEq, hstoEq]
  obtain ⟨step, hstepAt, hswEnd, hopcW, hflagsW, _, hnpW, hnaW, _, hargSz, hpremW, hargW, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  have hso8 : (soff + 8).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have hso12 : (soff + 12).toNat = soff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  refine wp_rd32_at_var hRd32 hcbMem hclen60 (by change soff.toNat + 4 ≤ _; omega)
    fun w0Bv hw0Def => ?_; dsimp only
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (soff + 8).toNat + 4 ≤ _; rw [hso8]; omega) fun npBv hnpDef => ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (soff + 12).toNat + 4 ≤ _; rw [hso12]; omega) fun naBv hnaDef => ?_; dsimp only
  have hopcE : (w0Bv &&& 65535#64).toNat = step.hdr.opc.toNat := by
    rw [hw0Def]; exact rd32Bv64_u16_of_off soff (by rw [hsoffEq]; omega) hopcW
  have hflgE : (w0Bv >>> (16 : Nat)).toNat = step.hdr.flags.toNat := by
    rw [hw0Def]; exact rd32Bv64_hi16_u16_of_off soff (by rw [hsoffEq]; omega) hflagsW
  have hnpE : npBv.toNat = step.hdr.nPrem.toNat := by
    rw [hnpDef]; exact rd32Bv64_u32_of_off (soff + 8) (by rw [hso8, hsoffEq]; omega) hnpW
  have hnaE : naBv.toNat = step.hdr.nArg.toNat := by
    rw [hnaDef]; exact rd32Bv64_u32_of_off (soff + 12) (by rw [hso12, hsoffEq]; omega) hnaW
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hopc131 => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hflg0 => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hna6 => ?_
  obtain ⟨hopcEq, hroute⟩ := lrat_route_ok
    (by have h := congrArg BitVec.toNat hopc131; change (w0Bv &&& 65535#64).toNat = 131 at h
        rw [← hopcE]; exact h)
    (by have h := congrArg BitVec.toNat hflg0; change (w0Bv >>> (16 : Nat)).toNat = 0 at h
        rw [← hflgE]; exact h)
  have hflgZero : step.hdr.flags = 0 := u16_eq_of_toNat (by
    have h := congrArg BitVec.toNat hflg0; change (w0Bv >>> (16 : Nat)).toNat = 0 at h
    rw [← hflgE]; exact h)
  have hnaNat : step.hdr.nArg.toNat = 6 := by
    have h := congrArg BitVec.toNat hna6; change naBv.toNat = 6 at h; omega
  refine wp_let_aoff_var fun aoff haoffDef => ?_; dsimp only
  have haoffEq : aoff.toNat = cert.hdr.layout.stepOff +
      4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
        step.hdr.nPrem.toNat) := by
    have h4p : (4#64 + npBv).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [bv64_add_toNat_eq (by change 4 + npBv.toNat < _; omega)]; change 4 + npBv.toNat = _; omega
    have hm4 : ((4#64 + npBv) * 4#64).toNat = 4 * (4 + step.hdr.nPrem.toNat) := by
      rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]; change _ * 4 = _; omega
    rw [haoffDef, bv64_add_toNat_eq (by rw [hm4]; omega), hm4, hsoffEq]; omega
  have ha4 : (aoff + 4).toNat = aoff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have ha8 : (aoff + 8).toNat = aoff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have ha12 : (aoff + 12).toNat = aoff.toNat + 12 := bv64_add_toNat_eq (by change _ + 12 < _; omega)
  have ha16 : (aoff + 16).toNat = aoff.toNat + 16 := bv64_add_toNat_eq (by change _ + 16 < _; omega)
  have ha20 : (aoff + 20).toNat = aoff.toNat + 20 := bv64_add_toNat_eq (by change _ + 20 < _; omega)
  refine wp_rd32_at_var hRd32 hcbMem hclen60 (by change aoff.toNat + 4 ≤ _; omega)
    fun lmOff hlmOffDef => ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (aoff + 4).toNat + 4 ≤ _; rw [ha4]; omega) fun nLits hnLitsDef => ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (aoff + 8).toNat + 4 ≤ _; rw [ha8]; omega) fun dimOff hdimOffDef => ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (aoff + 12).toNat + 4 ≤ _; rw [ha12]; omega) fun dimLen hdimLenDef => ?_; dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (aoff + 16).toNat + 4 ≤ _; rw [ha16]; omega) fun lratOff hlratOffDef => ?_
  dsimp only
  refine wp_let_add_imm_rd32_var hRd32 hcbMem hclen60
    (by change (aoff + 20).toNat + 4 ≤ _; rw [ha20]; omega) fun lratLen hlratLenDef => ?_
  dsimp only
  have hargsEq : step.subLratArgs? =
      some ⟨lmOff.toNat, nLits.toNat, dimOff.toNat, dimLen.toNat,
            lratOff.toNat, lratLen.toNat⟩ := by
    unfold DecodedStep.subLratArgs?
    have hsz6 : step.args.size = 6 := by omega
    simp only [hsz6, ↓reduceDIte, hflgZero, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    have hargAt : ∀ k (hk : k < 6), step.args[k]'(by omega) =
        rd32Bs certBytes (aoff.toNat + 4 * k) := fun k hk => by
      have hw := hargW k (by omega)
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hw
      rw [hw]; congr 1; omega
    rw [hlmOffDef, hnLitsDef, hdimOffDef, hdimLenDef, hlratOffDef, hlratLenDef]
    congr 1
    · rw [rd32Bv64_toNat, hargAt 0 (by decide)]; simp
    · rw [rd32Bv64_toNat, ha4, hargAt 1 (by decide)]
    · rw [rd32Bv64_toNat, ha8, hargAt 2 (by decide)]
    · rw [rd32Bv64_toNat, ha12, hargAt 3 (by decide)]
    · rw [rd32Bv64_toNat, ha16, hargAt 4 (by decide)]
    · rw [rd32Bv64_toNat, ha20, hargAt 5 (by decide)]
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hnlMax' => ?_
  have hnlMax : nLits.toNat ≤ 0x4000000 := by change nLits.toNat ≤ 0x4000000 at hnlMax'; omega
  refine wp_let_cmp_ugt_ret0 hret0M fun hlmOffLe => ?_
  refine wp_lrat_mul8 ?_; dsimp only
  refine wp_let_sub_ugt_ret0 hret0M fun hlmLenLe' => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hdimOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hdimLenLe' => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hlratOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hlratLenLe' => ?_
  have hlmLenLe : 8 * nLits.toNat ≤ cert.hdr.auxBytes.toNat - lmOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hlmLenLe'
    have hm8 : (nLits * 8#64).toNat = 8 * nLits.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    rw [hm8] at hlmLenLe'; omega
  have hdimLenLe : dimLen.toNat ≤ cert.hdr.auxBytes.toNat - dimOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hdimLenLe'; omega
  have hlratLenLe : lratLen.toNat ≤ cert.hdr.auxBytes.toNat - lratOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hlratLenLe'; omega
  refine wp_lrat_disj_check hret0M (by omega) (by omega) fun hdisjDL => ?_
  refine wp_load_cell64_off hcell112 ?_
  refine wp_let_cmp_ult_imm_ret0 hret0M fun hswGe256 => ?_
  change 256 ≤ st.subWorkLen.toNat at hswGe256
  refine wp_lrat_add3_ptr ?_; dsimp only
  let lmPtr := st.certPtr + auxBase + lmOff
  let lmBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + lmOff.toNat) (8 * nLits.toNat)
  have hlmBLen : lmBytes.length = 8 * nLits.toNat := by
    simp only [lmBytes, sliceBytes, List.length_take, List.length_drop]; omega
  obtain ⟨litMap, hdecLm, hlmSz, hlmGet⟩ := decodeLitMap?_of_len hlmBLen
  have hlmSlice := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + lmOff.toNat) (8 * nLits.toNat) (by omega) (by omega)
  have hlmPtrEq := lrat_ptr_add2 st.certPtr auxBase lmOff habEq
  obtain ⟨Rlm, hlmBMem⟩ : ∃ Rlm, (bytes lmPtr lmBytes ⋆ Rlm) mem := by
    rw [hlmSlice, hlmPtrEq] at hcbMem; exact ⟨_, by framecalc using hcbMem⟩
  refine wp_lrat_lm_uniq_loop hRd32 hlmBLen hnlMax hlmBMem hcell48 hret0M fun huniqI => ?_
  have huniqLm : LitMapVarsUnique litMap := by
    intro a b hab hb ea eb hea heb
    have haLt : a < nLits.toNat := by omega
    have hbLt : b < nLits.toNat := by omega
    rw [hlmGet a haLt, Option.some.injEq] at hea; subst hea
    rw [hlmGet b hbLt, Option.some.injEq] at heb; subst heb
    exact huniqI a b hab hbLt
  have hswEnd' : cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff
      stepIdxBv.toNat + 4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat) ≤ certBytes.length := by
    omega
  have hdimAuxLe : dimOff.toNat + dimLen.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hlratAuxLe : lratOff.toNat + lratLen.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hlmSplit : ∃ RlmR, bytes st.certPtr certBytes = (bytes lmPtr lmBytes ⋆ RlmR) :=
    ⟨_, by rw [hlmSlice, hlmPtrEq]⟩
  have h_after := wp_lrat_after_lm_uniq (Γ := Γ) (Q := Q) (X := X) (mem := mem)
    hRd32 hProbSec hHdr hSkip hParseCl hEntails hLrat
    hprob hwf hcert hcdag hcertFit hworkFit hnpn hftLen hswOff hlayTot hstepLt hstepAt
    hopcEq hscopes0 hroute hargsEq habEq hsoffEq hswEnd' hnpE hpremW hdimAuxLe hlratAuxLe hdisjDL
    hswGe256 hlmBLen hnlMax hdecLm huniqLm hlmSplit hm hQ
  exact h_after

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
