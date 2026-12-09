/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.ProofsComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Xor.ProofsCert`: FrameCalc WP Proof for `vxg2_cert_gauss_clause`

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for Stage 2
trail-relative watched-Gauss conflict (`imp_lit == 0xFFFFFFFF`) and unit-propagation reason
(`imp_lit != 0xFFFFFFFF`) clause verification (`vxg2_cert_gauss_clause`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure Clause-Take & Entailment Helpers -/

@[simp] private theorem bv32_toNat_mod_2pow64 (x : BitVec 32) :
    x.toNat % 18446744073709551616 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem clauseSat_take_of_contradiction {F0 : List (List Nat)}
    {tmpWs mrkF : List (BitVec 32)} {nv len : Nat}
    (hlen : len ≤ tmpWs.length)
    (hmrkZ : ∀ v < nv, mrkF.getD v 0#32 = 0#32)
    (hsum : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i < len, litEval α (tmpWs.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkF α nv = true) :
    ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α ((tmpWs.take len).map BitVec.toNat) := by
  intro α hα
  refine clauseSat_of_contradiction fun hall => ?_
  have hfalse : ∀ i < len, litEval α (tmpWs.getD i 0#32).toNat = false := by
    intro i hi
    have hilt : i < tmpWs.length := Nat.lt_of_lt_of_le hi hlen
    have hmem : (tmpWs.getD i 0#32).toNat ∈ (tmpWs.take len).map BitVec.toNat := by
      rw [← getElem_eq_getD_u32_x tmpWs i hilt]
      refine List.mem_map.mpr ⟨tmpWs[i]'hilt, ?_, rfl⟩
      have htkL : i < (tmpWs.take len).length := by
        rw [List.length_take_of_le hlen]; exact hi
      have htkEq : (tmpWs.take len)[i]'htkL = tmpWs[i]'hilt := List.getElem_take
      rw [← htkEq]
      exact List.getElem_mem htkL
    exact hall _ hmem
  have h1 := hsum α hα hfalse
  rw [xorMrk32Sum_zero α hmrkZ] at h1
  cases h1

private theorem map_take_bnd_of_getD {tmpWs : List (BitVec 32)} {len twoNv : Nat}
    (hlen : len ≤ tmpWs.length)
    (hbnd : ∀ i < len, (tmpWs.getD i 0#32).toNat < twoNv) :
    ∀ l ∈ (tmpWs.take len).map BitVec.toNat, l < twoNv := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨x, hx, rfl⟩
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  have hiLen : i < len := by
    rw [List.length_take_of_le hlen] at hi; exact hi
  have hilt : i < tmpWs.length := Nat.lt_of_lt_of_le hiLen hlen
  have htkEq : (tmpWs.take len)[i]'hi = tmpWs[i]'hilt := List.getElem_take
  rw [htkEq, getElem_eq_getD_u32_x tmpWs i hilt]
  exact hbnd i hiLen

private theorem unsat_of_clauseSat_take_zero {F0 : List (List Nat)} {tmpWs : List (BitVec 32)}
    (hent : ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α ((tmpWs.take 0).map BitVec.toNat)) :
    ¬SatExists F0 := by
  rintro ⟨α, hα⟩
  rcases hent α hα with ⟨_, hmem, _⟩
  nomatch hmem

private theorem unit_entailed_of_clauseSat_take_one {F0 : List (List Nat)}
    {tmpWs : List (BitVec 32)} (htmpL : 1 ≤ tmpWs.length)
    (hent : ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α ((tmpWs.take 1).map BitVec.toNat)) :
    ∀ α : Nat → Bool, ClausesSat α F0 →
      litEval α (tmpWs.getD 0 0#32).toNat = true := by
  intro α hα
  have htk1 : (tmpWs.take 1).map BitVec.toNat = [(tmpWs.getD 0 0#32).toNat] := by
    cases htw : tmpWs with
    | nil => rw [htw] at htmpL; nomatch htmpL
    | cons x _ => rfl
  have hc := hent α hα
  rw [htk1] at hc
  rcases hc with ⟨l, hl, hev⟩
  rcases List.mem_singleton.mp hl with rfl
  exact hev

/-! ## 2. `vxg2_cert_gauss_clause` WP Proof -/

private structure Vxg2CertCtx (Γ : Env) (cert work nv : BitVec 64)
    (certs offsWs poolWs : List (BitVec 32))
    (F0 : List (List Nat)) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hTog : Γ.Has "vxg2_toggle_sources" vxg2ToggleSourcesSpec
  hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec
  hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec
  hoffsL : offsWs.length = 16384
  hpoolL : poolWs.length = 16384
  hQ : ∀ (r : BitVec 64) (outWs' valsWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
    (mem' : Mem 64),
    Vxg2SliceLens outWs' offsWs valsWs' poolWs mrkWs' tqWs' tmpWs' →
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
    (∀ v < nv.toNat, mrkWs'.getD v 0#32 = 0#32) →
    ValsSound F0 (2 * nv.toNat) valsWs' →
    (∃ Facc', Cnf1Decoded outWs' nv.toNat Facc' ∧ Vxg2StreamInv nv.toNat F0 Facc') →
    (r = 2#64 → ¬SatExists F0) →
    (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs' offsWs valsWs' poolWs mrkWs' tqWs' tmpWs' ⋆ R) mem' →
    Q (r, ()) mem'

private theorem cert_j_inv_step {F0 : List (List Nat)} {mrkJ tqJ tmpJ : List (BitVec 32)}
    {clOff j tcntJ nv : BitVec 64} {impLitBv rv32 pol32 xorRhsJ : BitVec 32}
    (hnv8192 : nv.toNat ≤ 8192)
    (hmrkJL : mrkJ.length = 16384) (htqJL : tqJ.length = 16384) (htmpJL : tmpJ.length = 16384)
    (hclOffLe1 : clOff.toNat ≤ 1) (hjLt64 : j.toNat < 64)
    (hrvLtNv : rv32.toNat < nv.toNat) (hrvLtMrk : rv32.toNat < mrkJ.length)
    (hpolLe1 : pol32.toNat ≤ 1) (htcntLt : tcntJ.toNat < 16384) (hxorJLe1 : xorRhsJ.toNat ≤ 1)
    (hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1)
    (htcnt1 : (tcntJ + 1 : BitVec 64).toNat = tcntJ.toNat + 1)
    (hclImp : impLitBv ≠ 0xFFFFFFFF#32 → clOff.toNat = 1)
    (htmpJ0 : impLitBv ≠ 0xFFFFFFFF#32 → tmpJ.getD 0 0#32 = impLitBv)
    (htmpJBnd : ∀ i < clOff.toNat + j.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat)
    (hmrkJ01 : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32)
    (htqJBnd : ∀ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat < nv.toNat)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + j.toNat →
        litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32)) :
    let mrkN := mrkJ.set rv32.toNat (mrkJ.getD rv32.toNat 0#32 ^^^ 1#32)
    let tqN := tqJ.set tcntJ.toNat rv32
    let tmpN := tmpJ.set (clOff.toNat + j.toNat) ((rv32 <<< (1 : BitVec 32)) ||| pol32)
    (impLitBv ≠ 0xFFFFFFFF#32 → tmpN.getD 0 0#32 = impLitBv) ∧
    (∀ i < clOff.toNat + (j + 1 : BitVec 64).toNat, (tmpN.getD i 0#32).toNat < 2 * nv.toNat) ∧
    (∀ v < nv.toNat, mrkN.getD v 0#32 = 0#32 ∨ mrkN.getD v 0#32 = 1#32) ∧
    (∀ q < (tcntJ + 1 : BitVec 64).toNat, (tqN.getD q 0#32).toNat < nv.toNat) ∧
    (∀ v < nv.toNat, mrkN.getD v 0#32 ≠ 0#32 →
      ∃ q < (tcntJ + 1 : BitVec 64).toNat, (tqN.getD q 0#32).toNat = v) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + (j + 1 : BitVec 64).toNat →
        litEval α (tmpN.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkN α nv.toNat = ((xorRhsJ ^^^ pol32) != 0#32)) := by
  refine ⟨fun hne => by
      have := hclImp hne; rw [getD_set_ne_x _ _ _ (by wnf_omega)]; exact htmpJ0 hne,
    fun i hi => by
      rw [hj1] at hi
      by_cases hij : i = clOff.toNat + j.toNat
      · subst hij
        rw [getD_set_self_x _ _ _ _ (by rw [htmpJL]; wnf_omega),
          bv32_lit_pol rv32 (by wnf_omega) pol32 hpolLe1]; wnf_omega
      · rw [getD_set_ne_x _ _ _ (Ne.symm hij)]; exact htmpJBnd i (by wnf_omega),
    fun v hv => by
      by_cases hvr : v = rv32.toNat
      · subst hvr; rw [getD_set_self_x _ _ _ _ hrvLtMrk]
        rcases hmrkJ01 rv32.toNat hrvLtNv with h0 | h1
        · rw [h0]; exact Or.inr (by decide)
        · rw [h1]; exact Or.inl (by decide)
      · rw [getD_set_ne_x _ _ _ (Ne.symm hvr)]; exact hmrkJ01 v hv,
    fun q hq => by
      rw [htcnt1] at hq
      by_cases hqt : q = tcntJ.toNat
      · subst hqt; rw [getD_set_self_x _ _ _ _ (by rw [htqJL]; exact htcntLt)]; exact hrvLtNv
      · rw [getD_set_ne_x _ _ _ (Ne.symm hqt)]; exact htqJBnd q (by wnf_omega),
    fun v hv hne => by
      rw [htcnt1]
      by_cases hvr : v = rv32.toNat
      · subst hvr
        exact ⟨tcntJ.toNat, by wnf_omega,
          by rw [getD_set_self_x _ _ _ _ (by rw [htqJL]; exact htcntLt)]⟩
      · rw [getD_set_ne_x _ _ _ (Ne.symm hvr)] at hne
        obtain ⟨q, hq, hqv⟩ := hcovJ v hv hne
        exact ⟨q, by wnf_omega, by rw [getD_set_ne_x _ _ _ (by wnf_omega)]; exact hqv⟩,
    fun α hα hfalse => by
      have hprev : xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32) := by
        refine hsumJ α hα fun i hlo hhi => ?_
        have hf := hfalse i hlo (by rw [hj1]; wnf_omega)
        rwa [getD_set_ne_x _ _ _ (by wnf_omega)] at hf
      have hlast : litEval α ((rv32 <<< (1 : BitVec 32)) ||| pol32).toNat = false := by
        have hf := hfalse (clOff.toNat + j.toNat) (by wnf_omega) (by rw [hj1]; wnf_omega)
        rwa [getD_set_self_x _ _ _ _ (by rw [htmpJL]; wnf_omega)] at hf
      have hαRv := bv32_lit_pol_false_iff α rv32 pol32 (by wnf_omega) hpolLe1 hlast
      rw [xorMrk32Sum_toggle α hrvLtNv (by wnf_omega) (hmrkJ01 rv32.toNat hrvLtNv),
        hprev, hαRv, ← xor_u32_01_bne hxorJLe1 hpolLe1]⟩

private theorem cert_imp_clear_inv {F0 : List (List Nat)} {mrkJ tqJ tmpJ : List (BitVec 32)}
    {clOff tcntJ nv : BitVec 64} {impLitBv xorRhsJ nRv32 : BitVec 32}
    (hmrkJL : mrkJ.length = 16384) (hnv8192 : nv.toNat ≤ 8192) (hcl1 : clOff.toNat = 1)
    (htmp0Imp : tmpJ.getD 0 0#32 = impLitBv)
    (hivLtNv : (impLitBv >>> (1 : BitVec 32)).toNat < nv.toNat)
    (hivLtMrk : (impLitBv >>> (1 : BitVec 32)).toNat < mrkJ.length)
    (hmrkIv1 : mrkJ.getD (impLitBv >>> (1 : BitVec 32)).toNat 0#32 = 1#32)
    (hxorReq : xorRhsJ = (impLitBv &&& 1#32) ^^^ 1#32)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + nRv32.toNat →
        litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32)) :
    let mrkC := mrkJ.set (impLitBv >>> (1 : BitVec 32)).toNat 0#32
    (∀ v < nv.toNat, mrkC.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i < clOff.toNat + nRv32.toNat, litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkC α nv.toNat = true) := by
  refine ⟨fun v hv hne => by
      by_cases hvi : v = (impLitBv >>> (1 : BitVec 32)).toNat
      · subst hvi; rw [getD_set_self_x _ _ _ _ hivLtMrk] at hne; exact absurd rfl hne
      · rw [getD_set_ne_x _ _ _ (Ne.symm hvi)] at hne; exact hcovJ v hv hne,
    fun α hα hall => by
      have himpFalse : litEval α impLitBv.toNat = false := by
        have h0 := hall 0 (by wnf_omega); rwa [htmp0Imp] at h0
      have hαIv := bv32_imp_lit_false_iff α impLitBv himpFalse
      have hs := hsumJ α hα (fun i _ hhi => hall i hhi)
      rw [xorMrk32Sum_clear_one α hivLtNv (by wnf_omega) hmrkIv1,
        hs, hxorReq, bv32_imp_req_rhs_bne impLitBv, hαIv]
      cases ((impLitBv &&& 1#32) != 0#32) <;> rfl⟩

private def vxg2CertEmitTailExpr (work tot : Val i64) :
    Expr Val Cont [i64] :=
  .group
    (fun _ =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_append_clause"
            (Arg.var work, Arg.var (work + 98304 * 4), Arg.var tot, ()) fun _ =>
            .ret (Arg.imm 1, ()))
        Blocks.nil)
    fun Js =>
      .let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
          args := (Arg.var tot, Arg.imm 1, ()) } fun p =>
        .jnz (Arg.var p.fst)
          (.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
            .let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (work + 98304 * 4), Arg.var p.fst, ()) } fun p =>
              .load i32 (Arg.var p.fst) fun ld =>
                .let_
                  { sig := [i32, i32], code := OpCode.xor i32,
                    args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                  .let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, ()) } fun p =>
                    .let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      .let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (work + 32768 * 4), Arg.var p.fst, ()) } fun p =>
                        .load i32 (Arg.var p.fst) fun ld_1 =>
                          .let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                              args := (Arg.var ld_1, Arg.imm 0, ()) } fun p =>
                            .jnz (Arg.var p.fst) (.ret (Arg.imm 2, ()))
                              (.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld, ()) } fun p =>
                                .let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                  .let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (work + 32768 * 4), Arg.var p.fst,
                                        ()) } fun p =>
                                    .store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                                      (.jump (ts := []) Js.fst ())))
          (.jump (ts := []) Js.fst ())

private theorem vxg2_cert_emit_tail_wp {Γ : Env}
    {cert work nv clOff : BitVec 64} {nRv32 : BitVec 32}
    {certs outWs offsWs valsWs poolWs mrkF tqJ tmpJ : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlQ : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CertCtx Γ cert work nv certs offsWs poolWs F0 R Q X)
    (houtL : outWs.length = 16384) (hvalsL : valsWs.length = 16384)
    (hmrkFL : mrkF.length = 16384) (htqJL : tqJ.length = 16384) (htmpJL : tmpJ.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (hclOffLe1 : clOff.toNat ≤ 1) (hnRvLe64 : nRv32.toNat ≤ 64)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc) (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (hmrkZero : ∀ v < nv.toNat, mrkF.getD v 0#32 = 0#32)
    (htmpJBnd : ∀ i < clOff.toNat + nRv32.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat)
    (hsumF : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i < clOff.toNat + nRv32.toNat, litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkF α nv.toNat = true)
    (hmlF : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkF tqJ tmpJ ⋆ R) mlQ) :
    wp Γ Q X (vxg2CertEmitTailExpr work (clOff + BitVec.setWidth 64 nRv32)) mlQ := by
  unfold vxg2CertEmitTailExpr
  rw [show (98304 * 4 : BitVec 64) = 393216#64 from rfl,
    show (32768 * 4 : BitVec 64) = 131072#64 from rfl]
  let nRvBv := BitVec.setWidth 64 nRv32
  have hnRvBvNat : nRvBv.toNat = nRv32.toNat := bv_setWidth64_toNat_x nRv32
  have htotNat : (clOff + nRvBv).toNat = clOff.toNat + nRv32.toNat := by
    rw [bv64_add_x clOff nRvBv (by rw [hnRvBvNat]; wnf_omega), hnRvBvNat]
  have htotLeTmp : (clOff + nRvBv).toNat ≤ tmpJ.length := by rw [htotNat, htmpJL]; wnf_omega
  have hclEnt : ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α ((tmpJ.take (clOff + nRvBv).toNat).map BitVec.toNat) := by
    rw [htotNat]; exact clauseSat_take_of_contradiction (by rw [htmpJL]; wnf_omega) hmrkZero hsumF
  have hclBnd : ∀ l ∈ (tmpJ.take (clOff + nRvBv).toNat).map BitVec.toNat, l < 2 * nv.toNat := by
    rw [htotNat]; exact map_take_bnd_of_getD (by rw [htmpJL]; wnf_omega) htmpJBnd
  refine wp_join_state0
    (fun (_ : Unit) mlU => ∃ valsU : List (BitVec 32),
      valsU.length = 16384 ∧ ValsSound F0 (2 * nv.toNat) valsU ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsU poolWs mrkF tqJ tmpJ ⋆ R) mlU)
    (fun _ () mlU hInvU => ?_) (fun Ju1 hJu1 => ?_)
  rotate_left
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have htot1 : (clOff + nRvBv).toNat = 1 := by
            have h1 : clOff + BitVec.setWidth 64 nRv32 = 1#64 := ‹_›
            change (clOff + BitVec.setWidth 64 nRv32).toNat = 1; rw [h1]; rfl
          have huEnt : ∀ α : Nat → Bool, ClausesSat α F0 →
              litEval α (tmpJ.getD 0 0#32).toNat = true := by
            rw [htot1] at hclEnt
            exact unit_entailed_of_clauseSat_take_one (by rw [htmpJL]; decide) hclEnt
          have hulLt : (tmpJ.getD 0 0#32).toNat < 2 * nv.toNat := htmpJBnd 0 (by wnf_omega)
          have htmp0Ld : 0 < tmpJ.length := by rw [htmpJL]; decide
          have hulEq : tmpJ[0]'htmp0Ld = tmpJ.getD 0 0#32 :=
            getElem_eq_getD_u32_x tmpJ 0 htmp0Ld
          let ulBv := tmpJ[0]'htmp0Ld
          have hulBvLt : ulBv.toNat < 2 * nv.toNat := by
            dsimp only [ulBv]; rw [hulEq]; exact hulLt
          have hulNegLt : (ulBv ^^^ 1#32).toNat < 2 * nv.toNat := by
            rw [bv32_xor1_toNat_x]; exact xor1_lt_even hulBvLt (by wnf_omega)
          have hldNeg : (ulBv ^^^ 1#32).toNat < valsWs.length := by rw [hvalsL]; wnf_omega
          have hstUl : ulBv.toNat < valsWs.length := by rw [hvalsL]; wnf_omega
          unfold Vxg2WorkSlices at hmlF
          have hmU1Pre : (array (t := i32) (work + 393216#64) tmpJ ⋆
              array (t := i32) (work + 131072#64) valsWs ⋆
              (array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 196608#64) poolWs ⋆
                array (t := i32) (work + 262144#64) mrkF ⋆
                array (t := i32) (work + 327680#64) tqJ ⋆ R)) mlQ := by
            framecalc using hmlF
          clear hmlF
          sym =>
            fsteps_nogrp
            · tactic =>
                have hnegNz : valsWs.getD (ulBv.toNat ^^^ 1) 0#32 ≠ 0#32 := by
                  have h1 := hc
                  simp only [getElem_eq_getD_u32_x, bv32_xor1_toNat_x] at h1
                  dsimp only [ulBv]; rw [hulEq]; exact h1
                exact hctx.hQ 2#64 outWs valsWs mrkF tqJ tmpJ mlQ
                  ⟨houtL, hctx.hoffsL, hvalsL, hctx.hpoolL, hmrkFL, htqJL, htmpJL⟩
                  (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
                  (fun _ => unsat_of_conflicting_vals hvals hulBvLt
                    (by dsimp only [ulBv]; rw [hulEq]; exact huEnt) hnegNz)
                  (by unfold Vxg2WorkSlices; framecalc using hmU1Pre)
            · tactic =>
                rename_i _ vals1 hvals1Eq hvals1L hmU1
                refine hJu1 () _ ⟨vals1, by rw [hvals1L, hvalsL], ?_,
                  by unfold Vxg2WorkSlices; framecalc using hmU1⟩
                rw [hvals1Eq, getElem_eq_getD_u32_x tmpJ 0 (by rw [htmpJL]; decide)]
                exact valsSound_set hvals huEnt
      · tactic => exact hJu1 () mlQ ⟨valsWs, hvalsL, hvals, hmlF⟩
  · clear hmlF hvals; simp only [Blocks.get_here]
    rcases hInvU with ⟨valsU, hvalsUL, hvalsUSnd, hmlU⟩
    unfold Vxg2WorkSlices at hmlU
    refine wp_call_of_spec _ _ (hctx.hApp
      (work, work + 393216#64, clOff + BitVec.setWidth 64 nRv32, ())
      mlU _ X ⟨outWs, tmpJ, nv.toNat, F0, Facc,
        array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
          array (t := i32) (work + 131072#64) valsU ⋆
          array (t := i32) (work + 196608#64) poolWs ⋆
          array (t := i32) (work + 262144#64) mrkF ⋆
          array (t := i32) (work + 327680#64) tqJ ⋆ R,
        by framecalc using hmlU, houtL, htotLeTmp, by rw [htmpJL]; decide,
        hdecOut, hinv, hclBnd, hclEnt, ?_⟩)
    intro _ out1 mE hout1L _ hinvE hmE
    sym =>
      fsteps
      tactic =>
        exact hctx.hQ 1#64 out1 valsU mrkF tqJ tmpJ mE
          ⟨hout1L, hctx.hoffsL, hvalsUL, hctx.hpoolL, hmrkFL, htqJL, htmpJL⟩
          (Or.inr (Or.inl rfl)) hmrkZero hvalsUSnd hinvE (fun h => absurd h (by decide))
          (by unfold Vxg2WorkSlices; framecalc using hmE)

private def vxg2CertLoop2EmitExpr (work clOff tcntJ : BitVec 64) (nRv32 : BitVec 32) :
    Expr Val Cont [i64] :=
  .group
    (fun Js =>
      Blocks.cons
        (fun (p_q : Tup Val [i64]) =>
          .let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
              args := (Arg.var p_q.fst, Arg.var tcntJ, ()) } fun p =>
            .jnz (Arg.var p.fst)
              (.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_q.fst, Arg.imm 4, ()) } fun p_1 =>
                .let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (work + 81920 * 4), Arg.var p_1.fst, ()) } fun p_2 =>
                  .load i32 (Arg.var p_2.fst) fun v =>
                    .let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var v, ()) } fun p_3 =>
                      .let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
                        .let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (work + 65536 * 4), Arg.var p_4.fst, ()) }
                          fun p_5 =>
                          .load i32 (Arg.var p_5.fst) fun mv =>
                            .let_
                              { sig := [i32, i32],
                                code := OpCode.cmp CmpOp.ne i32 .bool rfl,
                                args := (Arg.var mv, Arg.imm 0, ()) } fun p_6 =>
                              .jnz (Arg.var p_6.fst)
                                (.call (as := [i64, i64, i64]) (bs := [i64])
                                  "vxg2_clear_marks"
                                  (Arg.var (work + 65536 * 4), Arg.var (work + 81920 * 4),
                                    Arg.var tcntJ, ())
                                  fun _ => .ret (Arg.imm 0, ()))
                                (.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_q.fst, Arg.imm 1, ()) } fun q' =>
                                  .jump Js.fst (Arg.var q'.fst, ())))
              (.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var clOff, Arg.var (BitVec.setWidth 64 nRv32), ()) } fun p =>
                .let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                    args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_1 =>
                  .jnz (Arg.var p_1.fst) (.ret (Arg.imm 2, ()))
                    (vxg2CertEmitTailExpr work p.fst)))
        Blocks.nil)
    fun Js => .jump (ts := [i64]) Js.fst (Arg.imm 0, ())

private theorem vxg2_cert_loop2_emit_wp {Γ : Env}
    {cert work nv clOff tcntJ : BitVec 64} {nRv32 : BitVec 32}
    {certs outWs offsWs valsWs poolWs mrkF tqJ tmpJ : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlF : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CertCtx Γ cert work nv certs offsWs poolWs F0 R Q X)
    (houtL : outWs.length = 16384) (hvalsL : valsWs.length = 16384)
    (hmrkFL : mrkF.length = 16384) (htqJL : tqJ.length = 16384) (htmpJL : tmpJ.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (hclOffLe1 : clOff.toNat ≤ 1) (hnRvLe64 : nRv32.toNat ≤ 64)
    (htcntJLe : tcntJ.toNat ≤ 16384)
    (htqJBnd : ∀ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat < nv.toNat)
    (hcovF : ∀ v < nv.toNat, mrkF.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc) (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (htmpJBnd : ∀ i < clOff.toNat + nRv32.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat)
    (hsumF : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i < clOff.toNat + nRv32.toNat, litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkF α nv.toNat = true)
    (hmlF : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkF tqJ tmpJ ⋆ R) mlF) :
    wp Γ Q X (vxg2CertLoop2EmitExpr work clOff tcntJ nRv32) mlF := by
  unfold vxg2CertLoop2EmitExpr
  rw [show (81920 * 4 : BitVec 64) = 327680#64 from rfl,
    show (65536 * 4 : BitVec 64) = 262144#64 from rfl]
  refine wp_loop_inv (ts := [i64])
    (fun (q, ()) mlQ =>
      mlQ = mlF ∧ q.toNat ≤ tcntJ.toNat ∧
      ∀ q' < q.toNat, mrkF.getD (tqJ.getD q' 0#32).toNat 0#32 = 0#32)
    (fun (q, ()) _ => tcntJ.toNat - q.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (q, ()) mlQ hQinv ih2 => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by wnf_omega⟩
  · rcases hQinv with ⟨rfl, hqLe, hqChk⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqLt : q.toNat < tcntJ.toNat := hc
          have hloadTq : q.toNat < tqJ.length := by rw [htqJL]; wnf_omega
          have htqQvLt : (tqJ[q.toNat]'hloadTq).toNat < mrkF.length := by
            rw [getElem_eq_getD_u32_x tqJ q.toNat hloadTq, hmrkFL]
            have := htqJBnd q.toNat hqLt; wnf_omega
          have hq1 : (q + 1 : BitVec 64).toNat = q.toNat + 1 :=
            bv64_add_x q 1 (by show q.toNat + 1 < 2 ^ 64; wnf_omega)
          unfold Vxg2WorkSlices at hmlF
          have hmQPre : (array (t := i32) (work + 262144#64) mrkF ⋆
              array (t := i32) (work + 327680#64) tqJ ⋆
              (array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 131072#64) valsWs ⋆
                array (t := i32) (work + 196608#64) poolWs ⋆
                array (t := i32) (work + 393216#64) tmpJ ⋆ R)) mlQ := by
            framecalc using hmlF
          clear hmlF
          generalize hRq : (array (t := i32) cert certs ⋆
            array (t := i32) work outWs ⋆
            array (t := i32) (work + 65536#64) offsWs ⋆
            array (t := i32) (work + 131072#64) valsWs ⋆
            array (t := i32) (work + 196608#64) poolWs ⋆
            array (t := i32) (work + 393216#64) tmpJ ⋆ R) = R_q at hmQPre
          sym =>
            fsteps
            · ftactic =>
                subst hRq
                exact vxg2_clear_marks_ret_wp hctx.hClear hmrkFL htqJL
                  hnv8192 htcntJLe htqJBnd hcovF hmQPre
                  fun mrk' m' hL hZ hm' =>
                    hctx.hQ 0#64 outWs valsWs mrk' tqJ tmpJ m'
                      ⟨houtL, hctx.hoffsL, hvalsL, hctx.hpoolL, hL, htqJL, htmpJL⟩
                      (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
                      (fun h => absurd h (by decide))
                      (by unfold Vxg2WorkSlices; framecalc using hm')
            · tactic => wnf_omega
            · tactic =>
                have hmrkQ0 : mrkF.getD (tqJ.getD q.toNat 0#32).toNat 0#32 = 0#32 := by
                  have h1 := hc
                  simp only [getElem_eq_getD_u32_x] at h1; exact h1
                refine ⟨rfl, by rw [hq1]; wnf_omega, fun q' hq' => ?_⟩
                rw [hq1] at hq'
                by_cases hqq : q' = q.toNat
                · subst hqq; exact hmrkQ0
                · exact hqChk q' (by wnf_omega)
      · ftactic =>
          have hqGe : tcntJ.toNat ≤ q.toNat := by
            have hlt : ¬ q.toNat < tcntJ.toNat := ‹¬ q.toNat < tcntJ.toNat›; wnf_omega
          have hqEq : q.toNat = tcntJ.toNat := by wnf_omega
          rw [hqEq] at hqChk
          have hmrkZero : ∀ v < nv.toNat, mrkF.getD v 0#32 = 0#32 :=
            mrk_all_zero_of_tq_checked hcovF hqChk
          have htot0 : clOff.toNat + nRv32.toNat = 0 := by
            have h1 : clOff + BitVec.setWidth 64 nRv32 = 0#64 := ‹_›
            have h2 := congrArg BitVec.toNat h1
            rw [bv64_add_x clOff _ (by rw [bv_setWidth64_toNat_x]; wnf_omega),
              bv_setWidth64_toNat_x] at h2
            exact h2
          exact hctx.hQ 2#64 outWs valsWs mrkF tqJ tmpJ mlQ
            ⟨houtL, hctx.hoffsL, hvalsL, hctx.hpoolL, hmrkFL, htqJL, htmpJL⟩
            (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
            (fun _ => unsat_of_clauseSat_take_zero
              (clauseSat_take_of_contradiction (tmpWs := tmpJ) (len := 0)
                (Nat.zero_le _) hmrkZero
                (fun α hα _ => hsumF α hα (fun i hi => absurd hi (by wnf_omega)))))
            hmlF
      · ftactic =>
          have hqGe : tcntJ.toNat ≤ q.toNat := by
            have hlt : ¬ q.toNat < tcntJ.toNat := ‹¬ q.toNat < tcntJ.toNat›; wnf_omega
          have hqEq : q.toNat = tcntJ.toNat := by wnf_omega
          rw [hqEq] at hqChk
          have hmrkZero : ∀ v < nv.toNat, mrkF.getD v 0#32 = 0#32 :=
            mrk_all_zero_of_tq_checked hcovF hqChk
          clear ih2 J2 hqGe hqLe hqEq hqChk hcovF htqJBnd htcntJLe
          change wp Γ Q X (vxg2CertEmitTailExpr work (clOff + BitVec.setWidth 64 nRv32)) mlQ
          exact vxg2_cert_emit_tail_wp hctx houtL hvalsL hmrkFL htqJL htmpJL
            hnv8192 hclOffLe1 hnRvLe64 hdecOut hinv hvals hmrkZero htmpJBnd hsumF hmlF

private theorem vxg2_cert_clear_ret0_wp {Γ : Env} {cert work nv tcnt : BitVec 64}
    {certs outWs offsWs valsWs poolWs mrk tq tmp : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CertCtx Γ cert work nv certs offsWs poolWs F0 R Q X)
    (houtL : outWs.length = 16384) (hvalsL : valsWs.length = 16384)
    (hmrkL : mrk.length = 16384) (htqL : tq.length = 16384) (htmpL : tmp.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (htcntLe : tcnt.toNat ≤ 16384)
    (htqBnd : ∀ q < tcnt.toNat, (tq.getD q 0#32).toNat < nv.toNat)
    (hcov : ∀ v < nv.toNat, mrk.getD v 0#32 ≠ 0#32 →
      ∃ q < tcnt.toNat, (tq.getD q 0#32).toNat = v)
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc) (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hm : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrk tq tmp ⋆ R) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
      (Arg.var (work + 262144#64), Arg.var (work + 327680#64), Arg.var tcnt, ()) fun _ =>
        .ret (Arg.imm 0, ())) m := by
  refine vxg2_clear_marks_ret_wp hctx.hClear hmrkL htqL hnv8192 htcntLe htqBnd hcov
    (by unfold Vxg2WorkSlices at hm; framecalc using hm) fun mrk' m' hL hZ hm' =>
      hctx.hQ 0#64 outWs valsWs mrk' tq tmp m'
        ⟨houtL, hctx.hoffsL, hvalsL, hctx.hpoolL, hL, htqL, htmpL⟩
        (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩ (fun h => absurd h (by decide))
        (by unfold Vxg2WorkSlices; framecalc using hm')

private def CertRvLoopInv (cert work nv clOff : BitVec 64) (impLitBv nRv32 : BitVec 32)
    (certs outWs offsWs valsWs poolWs : List (BitVec 32))
    (F0 : List (List Nat)) (R : Mem 64 → Prop)
    (tcntJ : BitVec 64) (xorRhsJ : BitVec 32) (j : BitVec 64) (mlJ : Mem 64) : Prop :=
  ∃ mrkJ tqJ tmpJ : List (BitVec 32),
    mrkJ.length = 16384 ∧ tqJ.length = 16384 ∧ tmpJ.length = 16384 ∧
    j.toNat ≤ nRv32.toNat ∧ tcntJ.toNat ≤ 16384 ∧ xorRhsJ.toNat ≤ 1 ∧
    (impLitBv ≠ 0xFFFFFFFF#32 → tmpJ.getD 0 0#32 = impLitBv) ∧
    (∀ i < clOff.toNat + j.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat) ∧
    (∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32) ∧
    (∀ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat < nv.toNat) ∧
    (∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + j.toNat →
        litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32)) ∧
    (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkJ tqJ tmpJ ⋆ R) mlJ

private theorem cert_rv_step_inv
    {cert work nv clOff j tcntJ : BitVec 64} {impLitBv nRv32 rv32 pol32 xorRhsJ : BitVec 32}
    {certs outWs offsWs valsWs poolWs mrkJ tqJ tmpJ mrkN tqN tmpN : List (BitVec 32)}
    {F0 : List (List Nat)} {R : Mem 64 → Prop} {mJN : Mem 64}
    (hnv8192 : nv.toNat ≤ 8192) (hclOffLe1 : clOff.toNat ≤ 1)
    (hjLt : j.toNat < nRv32.toNat) (hnRvLe64 : nRv32.toNat ≤ 64)
    (hmrkJL : mrkJ.length = 16384) (htqJL : tqJ.length = 16384) (htmpJL : tmpJ.length = 16384)
    (hxorJLe1 : xorRhsJ.toNat ≤ 1)
    (hclImp : impLitBv ≠ 0xFFFFFFFF#32 → clOff.toNat = 1)
    (htmpJ0 : impLitBv ≠ 0xFFFFFFFF#32 → tmpJ.getD 0 0#32 = impLitBv)
    (htmpJBnd : ∀ i < clOff.toNat + j.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat)
    (hmrkJ01 : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32)
    (htqJBnd : ∀ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat < nv.toNat)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + j.toNat →
        litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32))
    (hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1)
    (hrvLtNv : rv32.toNat < nv.toNat) (hpolLe1 : pol32.toNat ≤ 1) (htcntLt : tcntJ.toNat < 16384)
    (hmrkNEq : mrkN = mrkJ.set rv32.toNat
      (mrkJ[rv32.toNat]'(by rw [hmrkJL]; wnf_omega) ^^^ 1#32))
    (hmrkNL : mrkN.length = mrkJ.length)
    (htqNEq : tqN = tqJ.set tcntJ.toNat rv32) (htqNL : tqN.length = tqJ.length)
    (htmpNEq : tmpN = tmpJ.set (clOff.toNat + j.toNat) ((rv32 <<< (1 : Val i32)) ||| pol32))
    (htmpNL : tmpN.length = tmpJ.length)
    (hmJN : (array (t := i32) cert certs ⋆
      (array (t := i32) (work + 262144#64) mrkN ⋆
        (array (t := i32) (work + 327680#64) tqN ⋆
          (array (t := i32) (work + 393216#64) tmpN ⋆
            (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 131072#64) valsWs ⋆
              array (t := i32) (work + 196608#64) poolWs ⋆ R))))) mJN) :
    CertRvLoopInv cert work nv clOff impLitBv nRv32 certs outWs offsWs valsWs poolWs F0 R
      (tcntJ + 1) (xorRhsJ ^^^ pol32) (j + 1) mJN := by
  have hrvLtMrk : rv32.toNat < mrkJ.length := by rw [hmrkJL]; wnf_omega
  have htcnt1 : (tcntJ + 1 : BitVec 64).toNat = tcntJ.toNat + 1 :=
    bv64_add_x tcntJ 1 (by show tcntJ.toNat + 1 < 2 ^ 64; wnf_omega)
  have hmrkNEq' : mrkN = mrkJ.set rv32.toNat (mrkJ.getD rv32.toNat 0#32 ^^^ 1#32) := by
    rw [hmrkNEq, getElem_eq_getD_u32_x mrkJ rv32.toNat hrvLtMrk]
  have htmpNEq' : tmpN = tmpJ.set (clOff.toNat + j.toNat)
      ((rv32 <<< (1 : BitVec 32)) ||| pol32) := htmpNEq
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ :=
    cert_j_inv_step hnv8192 hmrkJL htqJL htmpJL hclOffLe1 (by wnf_omega) hrvLtNv hrvLtMrk hpolLe1
      htcntLt hxorJLe1 hj1 htcnt1 hclImp htmpJ0 htmpJBnd hmrkJ01 htqJBnd hcovJ hsumJ
  rw [← hmrkNEq'] at hs3 hs5 hs6
  rw [← htqNEq] at hs4 hs5
  rw [← htmpNEq'] at hs1 hs2 hs6
  exact ⟨mrkN, tqN, tmpN,
    by rw [hmrkNL, hmrkJL], by rw [htqNL, htqJL], by rw [htmpNL, htmpJL],
    by rw [hj1]; wnf_omega, by rw [htcnt1]; wnf_omega,
    xor_u32_01_le1 hxorJLe1 hpolLe1, hs1, hs2, hs3, hs4, hs5, hs6,
    by unfold Vxg2WorkSlices; framecalc using hmJN⟩

private def vxg2CertPostRvExpr (work clOff tcntJ : BitVec 64)
    (impLitBv xorRhsJ nRv32 : BitVec 32) : Expr Val Cont [i64] :=
  .group
    (fun _ =>
      Blocks.cons (fun (_ : Tup Val []) => vxg2CertLoop2EmitExpr work clOff tcntJ nRv32) Blocks.nil)
    fun Js =>
      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl,
              args := (Arg.var impLitBv, Arg.imm 4294967295, ()) } fun p_2 =>
        .jnz (Arg.var p_2.fst)
          (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl,
                   args := (Arg.var xorRhsJ, Arg.imm 1, ()) } fun p_3 =>
            .jnz (Arg.var p_3.fst)
              (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
                (Arg.var (work + 65536 * 4), Arg.var (work + 81920 * 4), Arg.var tcntJ, ())
                fun _ => .ret (Arg.imm 0, ()))
              (.jump Js.fst ()))
          (.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                   args := (Arg.var impLitBv, Arg.imm 1, ()) } fun p_3 =>
          .let_ { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_3.fst, ()) } fun p_4 =>
          .let_ { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var impLitBv, Arg.imm 1, ()) } fun p_5 =>
          .let_ { sig := [i32, i32], code := OpCode.xor i32,
                  args := (Arg.var p_5.fst, Arg.imm 1, ()) } fun p_6 =>
            .group
              (fun _ =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    .call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
                      (Arg.var (work + 65536 * 4), Arg.var (work + 81920 * 4), Arg.var tcntJ, ())
                      fun _ => .ret (Arg.imm 0, ()))
                  Blocks.nil)
              fun Js_1 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_7 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (work + 65536 * 4), Arg.var p_7.fst, ()) } fun p_8 =>
                .load i32 (Arg.var p_8.fst) fun ld =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl,
                        args := (Arg.var ld, Arg.imm 1, ()) } fun p_9 =>
                  .jnz (Arg.var p_9.fst) (.jump Js_1.fst ())
                    (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl,
                             args := (Arg.var xorRhsJ, Arg.var p_6.fst, ()) } fun p =>
                      .jnz (Arg.var p.fst) (.jump Js_1.fst ())
                        (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (work + 65536 * 4), Arg.var p.fst, ()) } fun p =>
                        .store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                          (.jump Js.fst ()))))

private theorem vxg2_cert_post_rv_wp {Γ : Env}
    {cert work nv clOff tcntJ : BitVec 64} {impLitBv xorRhsJ nRv32 : BitVec 32}
    {certs outWs offsWs valsWs poolWs mrkJ tqJ tmpJ tmp0 : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlJ : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CertCtx Γ cert work nv certs offsWs poolWs F0 R Q X)
    (houtL : outWs.length = 16384) (hvalsL : valsWs.length = 16384)
    (hmrkJL : mrkJ.length = 16384) (htqJL : tqJ.length = 16384) (htmpJL : tmpJ.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (hclOffLe1 : clOff.toNat ≤ 1) (hnRvLe64 : nRv32.toNat ≤ 64)
    (htcntJLe : tcntJ.toNat ≤ 16384)
    (himpInv0 : (impLitBv = 0xFFFFFFFF#32 ∧ clOff = 0#64) ∨
      (impLitBv ≠ 0xFFFFFFFF#32 ∧ clOff = 1#64 ∧
        impLitBv.toNat < 2 * nv.toNat ∧ tmp0.getD 0 0#32 = impLitBv))
    (htmpJ0 : impLitBv ≠ 0xFFFFFFFF#32 → tmpJ.getD 0 0#32 = impLitBv)
    (htmpJBnd : ∀ i < clOff.toNat + nRv32.toNat, (tmpJ.getD i 0#32).toNat < 2 * nv.toNat)
    (htqJBnd : ∀ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat < nv.toNat)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (∀ i, clOff.toNat ≤ i → i < clOff.toNat + nRv32.toNat →
        litEval α (tmpJ.getD i 0#32).toNat = false) →
      xorMrk32Sum mrkJ α nv.toNat = (xorRhsJ != 0#32))
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc) (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hmlJ : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkJ tqJ tmpJ ⋆ R) mlJ) :
    wp Γ Q X (vxg2CertPostRvExpr work clOff tcntJ impLitBv xorRhsJ nRv32) mlJ := by
  unfold vxg2CertPostRvExpr
  rw [show (81920 * 4 : BitVec 64) = 327680#64 from rfl,
    show (65536 * 4 : BitVec 64) = 262144#64 from rfl]
  refine wp_join_state0
    (fun (_ : Unit) mlF => ∃ mrkF : List (BitVec 32), mrkF.length = 16384 ∧
      (∀ v < nv.toNat, mrkF.getD v 0#32 ≠ 0#32 →
        ∃ q < tcntJ.toNat, (tqJ.getD q 0#32).toNat = v) ∧
      (∀ α : Nat → Bool, ClausesSat α F0 →
        (∀ i < clOff.toNat + nRv32.toNat, litEval α (tmpJ.getD i 0#32).toNat = false) →
        xorMrk32Sum mrkF α nv.toNat = true) ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkF tqJ tmpJ ⋆ R) mlF)
    (fun _ () mlF hInvF => ?_) (fun Jpost hJpost => ?_)
  rotate_left
  · sym =>
      fsteps_nogrp
      · ftactic =>
          exact vxg2_cert_clear_ret0_wp hctx houtL hvalsL hmrkJL htqJL
            htmpJL hnv8192 htcntJLe htqJBnd hcovJ hvals hdecOut hinv hmlJ
      · tactic =>
          have himpEq : impLitBv = 0xFFFFFFFF#32 := ‹_›
          have hxorEq1 : xorRhsJ = 1#32 := ‹_›
          exact hJpost () mlJ ⟨mrkJ, hmrkJL, hcovJ, fun α hα hall => by
            have hs := hsumJ α hα (fun i _ hhi => hall i hhi)
            rwa [hxorEq1] at hs, hmlJ⟩
      · ftactic =>
          have himpNe : impLitBv ≠ 0xFFFFFFFF#32 := ‹_›
          have ⟨hcl1, himpLt⟩ : clOff.toNat = 1 ∧ impLitBv.toNat < 2 * nv.toNat :=
            himpInv0.elim (fun h => absurd h.1 himpNe)
              (fun h => ⟨by rw [h.2.1]; rfl, h.2.2.1⟩)
          have htmp0Imp : tmpJ.getD 0 0#32 = impLitBv := htmpJ0 himpNe
          have hivNat := bv32_ushr1_toNat_x impLitBv
          have hivLtNv : impLitBv.toNat / 2 < nv.toNat := by wnf_omega
          have hivLtMrk : impLitBv.toNat / 2 < mrkJ.length := by rw [hmrkJL]; wnf_omega
          unfold Vxg2WorkSlices at hmlJ
          have hmIvPre : (array (t := i32) (work + 262144#64) mrkJ ⋆
              array (t := i32) (work + 327680#64) tqJ ⋆
              (array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                array (t := i32) (work + 65536#64) offsWs ⋆
                array (t := i32) (work + 131072#64) valsWs ⋆
                array (t := i32) (work + 196608#64) poolWs ⋆
                array (t := i32) (work + 393216#64) tmpJ ⋆ R)) mlJ := by
            framecalc using hmlJ
          clear hmlJ
          sym =>
            fsteps
            · ftactic =>
                exact vxg2_cert_clear_ret0_wp hctx houtL hvalsL hmrkJL htqJL htmpJL hnv8192
                  htcntJLe htqJBnd hcovJ hvals hdecOut hinv
                  (by unfold Vxg2WorkSlices; framecalc using hmIvPre)
            · ftactic =>
                exact vxg2_cert_clear_ret0_wp hctx houtL hvalsL hmrkJL htqJL htmpJL hnv8192
                  htcntJLe htqJBnd hcovJ hvals hdecOut hinv
                  (by unfold Vxg2WorkSlices; framecalc using hmIvPre)
            · tactic =>
                rename_i _ mrkC hmrkCEq hmrkCL hmC
                have hmrkIv1 : mrkJ.getD (impLitBv >>> (1 : BitVec 32)).toNat 0#32 = 1#32 := by
                  have h1 : mrkJ[impLitBv.toNat / 2]'hivLtMrk = (1 : Val i32) := ‹_›
                  rw [hivNat, ← getElem_eq_getD_u32_x mrkJ _ hivLtMrk]; exact h1
                have hxorReq : xorRhsJ = (impLitBv &&& 1#32) ^^^ 1#32 := ‹_›
                rw [← hivNat] at hmrkCEq
                obtain ⟨hc1, hc2⟩ := cert_imp_clear_inv hmrkJL hnv8192 hcl1 htmp0Imp
                  (by rw [hivNat]; exact hivLtNv) (by rw [hivNat]; exact hivLtMrk)
                  hmrkIv1 hxorReq hcovJ hsumJ
                rw [← hmrkCEq] at hc1 hc2
                exact hJpost () _ ⟨mrkC, by rw [hmrkCL, hmrkJL], hc1, hc2,
                  by unfold Vxg2WorkSlices; framecalc using hmC⟩
  · simp only [Blocks.get_here]
    rcases hInvF with ⟨mrkF, hmrkFL, hcovF, hsumF, hmlF⟩
    exact vxg2_cert_loop2_emit_wp hctx houtL hvalsL hmrkFL htqJL htmpJL hnv8192 hclOffLe1
      hnRvLe64 htcntJLe htqJBnd hcovF hdecOut hinv hvals htmpJBnd hsumF hmlF

public theorem vxg2_cert_gauss_clause_wp (Γ : Env)
    (hTog : Γ.Has "vxg2_toggle_sources" vxg2ToggleSourcesSpec)
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec) :
    ∀ xs m Q X, vxg2CertGaussClauseSpec xs m Q X →
      Func.wp Γ vxg2_cert_gauss_clause_body xs m Q X := by
  rintro ⟨cert, cpos, work, nXors, nv, ⟨⟩⟩ mem Q X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, F0, Facc, R,
      hm, hlens, hnv8192, hcpos4, hcert60, hcertFit, hdecOut, hinv, hvals, hpool, hmrkZ, hQ⟩
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs valsWs mrkWs tqWs tmpWs mem hlens (Or.inl rfl) hmrkZ hvals
      ⟨Facc, hdecOut, hinv⟩ (fun h => absurd h (by decide)) hm
  have hctx : Vxg2CertCtx Γ cert work nv certs offsWs poolWs F0 R Q X :=
    ⟨hTog, hClear, hApp, hlens.2.1, hlens.2.2.2.1, hQ⟩
  clear hTog hClear hApp hQ
  have hload1 : cpos.toNat + 1 < certs.length := by wnf_omega
  have hload2 : cpos.toNat + 2 < certs.length := by wnf_omega
  have hload3 : cpos.toNat + 3 < certs.length := by wnf_omega
  have hget1 := getElem_eq_getD_u32_x certs _ hload1
  have hget2 := getElem_eq_getD_u32_x certs _ hload2
  unfold Func.wp vxg2_cert_gauss_clause_body
  sym =>
    fsteps
    ftactic =>
      have hnRv64 : (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ 64 := by
        have h1 := hc
        simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x,
          show (64 : Val i64).toNat = 64 from rfl] at h1; wnf_omega
      clear hc hret0
      generalize certs[cpos.toNat + 1]'hload1 = nSrcs32 at hget1 ⊢
      generalize certs[cpos.toNat + 2]'hload2 = nRv32 at hget2 ⊢
      generalize certs[cpos.toNat + 3]'hload3 = impLitBv at ⊢
      have hnSrcsNat : nSrcs32.toNat = (certs.getD (cpos.toNat + 1) 0#32).toNat := by rw [hget1]
      have hnRvNat : nRv32.toNat = (certs.getD (cpos.toNat + 2) 0#32).toNat := by rw [hget2]
      have hnRvLe64 : nRv32.toNat ≤ 64 := by rw [hnRvNat]; exact hnRv64
      have hfitRv : cpos.toNat + 4 + nSrcs32.toNat + 2 * nRv32.toNat ≤ certs.length := by
        rw [hnSrcsNat, hnRvNat]; exact hcertFit
      have hcpos4Nat : (cpos + 4#64).toNat = cpos.toNat + 4 :=
        bv64_add_x cpos 4#64 (by show cpos.toNat + 4 < 2 ^ 64; wnf_omega)
      let nSrcsBv := BitVec.setWidth 64 nSrcs32; let nRvBv := BitVec.setWidth 64 nRv32
      have hnSrcsBvNat := bv_setWidth64_toNat_x nSrcs32
      have hnRvBvNat := bv_setWidth64_toNat_x nRv32
      refine wp_call_of_spec _ _ (hctx.hTog (cert, cpos + 4#64, nSrcsBv, work, nXors, ()) mem _ X
        ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv.toNat, F0, R, hm, hlens,
          hnv8192, by rw [hcpos4Nat, hnSrcsBvNat]; wnf_omega, hcert60, hpool, hmrkZ, ?_⟩)
      intro packed mrk1 tq1 m1 hmrk1L htq1L hm1 hpackFail hpackOk
      clear hm hmrkZ hpool
      sym =>
        fsteps_nogrp
        · tactic =>
            have hfailEq : packed = 0xFFFFFFFFFFFFFFFF#64 := ‹_›
            exact hctx.hQ 0#64 outWs valsWs mrk1 tq1 tmpWs m1
              ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hmrk1L, htq1L,
                hlens.2.2.2.2.2.2⟩
              (Or.inl rfl) (hpackFail hfailEq) hvals ⟨Facc, hdecOut, hinv⟩
              (fun h => absurd h (by decide)) hm1
        · ftactic =>
            have hokNe : packed ≠ 0xFFFFFFFFFFFFFFFF#64 := ‹_›
            obtain ⟨htcntLe, hmrk1_01, htq1Bnd, hcov1, hsum1⟩ := hpackOk hokNe
            have ⟨hxorRhsBne, hxorRhs01⟩ := unpack_tcnt_rhs_x packed
            have hsumRhs0 : ∀ α : Nat → Bool, ClausesSat α F0 →
                xorMrk32Sum mrk1 α nv.toNat =
                  (BitVec.setWidth 32 (packed &&& (1 : Val i64)) != 0#32) :=
              fun α hα => (hsum1 α hα).trans hxorRhsBne.symm
            have hxor0Le1 : (BitVec.setWidth 32 (packed &&& (1 : Val i64))).toNat ≤ 1 :=
              hxorRhs01
            generalize packed >>> (1 : Nat) = tcnt0 at htcntLe htq1Bnd hcov1 ⊢
            generalize BitVec.setWidth 32 (packed &&& (1 : Val i64)) =
              xorRhs0 at hsumRhs0 hxor0Le1 ⊢
            clear hxorRhsBne hxorRhs01 hokNe hpackFail hpackOk hsum1
            have hrvPosNat : (cpos + 4#64 + BitVec.setWidth 64 nSrcs32).toNat =
                cpos.toNat + 4 + nSrcs32.toNat := by
              change (cpos + 4#64 + nSrcsBv).toNat = _
              rw [bv64_add_x _ _ (by rw [hcpos4Nat, hnSrcsBvNat]; wnf_omega),
                hcpos4Nat, hnSrcsBvNat]
            generalize cpos + 4#64 + BitVec.setWidth 64 nSrcs32 = rvPos at hrvPosNat ⊢
            clear nSrcsBv hnSrcsBvNat hcpos4Nat hnSrcsNat hnRvNat hget1 hget2 hnRv64
            refine wp_join_state1 (fun clOff : Val i64 => clOff)
              (fun clOff m' => m1 = m' ∧
                ((impLitBv = 0xFFFFFFFF#32 ∧ clOff = 0#64) ∨
                  (impLitBv ≠ 0xFFFFFFFF#32 ∧ clOff = 1#64)))
              (fun _ clOff _ ⟨hmEq1, hclCase⟩ => ?_) (fun Jcl hJcl => ?_)
            rotate_left
            · sym =>
                fsteps_nogrp
                · tactic =>
                    have himpEq : impLitBv = 0xFFFFFFFF#32 := ‹_›
                    exact ⟨rfl, Or.inl ⟨himpEq, rfl⟩⟩
                · tactic =>
                    have himpNe : impLitBv ≠ 0xFFFFFFFF#32 := ‹_›
                    exact ⟨rfl, Or.inr ⟨himpNe, rfl⟩⟩
            · subst hmEq1; simp only [Blocks.get_here]
              refine wp_join_state0
                (fun (_ : Unit) m2 => ∃ tmp0 : List (BitVec 32), tmp0.length = 16384 ∧
                  ((impLitBv = 0xFFFFFFFF#32 ∧ clOff = 0#64) ∨
                    (impLitBv ≠ 0xFFFFFFFF#32 ∧ clOff = 1#64 ∧
                      impLitBv.toNat < 2 * nv.toNat ∧ tmp0.getD 0 0#32 = impLitBv)) ∧
                  (array (t := i32) cert certs ⋆
                    Vxg2WorkSlices work outWs offsWs valsWs poolWs mrk1 tq1 tmp0 ⋆ R) m2)
                (fun _ () m2 hInv2 => ?_) (fun Jimp hJimp => ?_)
              rotate_left
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact vxg2_cert_clear_ret0_wp hctx hlens.1 hlens.2.2.1 hmrk1L htq1L
                        hlens.2.2.2.2.2.2 hnv8192 htcntLe htq1Bnd hcov1 hvals hdecOut hinv hm1
                  · ftactic =>
                      have himpNe : impLitBv ≠ 0xFFFFFFFF#32 := ‹_›
                      have hcl1 : clOff = 1#64 :=
                        hclCase.elim (fun h => absurd h.1 himpNe) And.right
                      have himpLt : impLitBv.toNat < 2 * nv.toNat := by
                        have h1 : ¬ nv.toNat * BitVec.toNat 2 % 2 ^ 64 ≤ impLitBv.toNat % 2 ^ 64 :=
                          hc
                        change ¬ (nv.toNat * 2) % 2 ^ 64 ≤ impLitBv.toNat % 2 ^ 64 at h1; wnf_omega
                      have htmp0St : (0 * 4#64).toNat / 4 < tmpWs.length := by
                        rw [hlens.2.2.2.2.2.2]; decide
                      unfold Vxg2WorkSlices at hm1
                      have hmTmpPre : (array (t := i32) (work + 393216#64) tmpWs ⋆
                          (array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                            array (t := i32) (work + 65536#64) offsWs ⋆
                            array (t := i32) (work + 131072#64) valsWs ⋆
                            array (t := i32) (work + 196608#64) poolWs ⋆
                            array (t := i32) (work + 262144#64) mrk1 ⋆
                            array (t := i32) (work + 327680#64) tq1 ⋆ R)) m1 := by
                        framecalc using hm1
                      clear hm1
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          rename_i _ tmp0 htmp0Eq htmp0L hm2
                          refine hJimp () _ ⟨tmp0, by rw [htmp0L, hlens.2.2.2.2.2.2],
                            Or.inr ⟨himpNe, hcl1, himpLt, ?_⟩,
                            by unfold Vxg2WorkSlices; framecalc using hm2⟩
                          rw [htmp0Eq,
                            getD_set_self_x _ _ _ _ (by rw [hlens.2.2.2.2.2.2]; decide)]
                  · tactic =>
                      have himpEq : impLitBv = 0xFFFFFFFF#32 := ‹_›
                      have hcl0 : clOff = 0#64 :=
                        hclCase.elim And.right (fun h => absurd himpEq h.1)
                      exact hJimp () m1 ⟨tmpWs, hlens.2.2.2.2.2.2, Or.inl ⟨himpEq, hcl0⟩, hm1⟩
              · clear hm1 hclCase; simp only [Blocks.get_here]
                rcases hInv2 with ⟨tmp0, htmp0L, himpInv0, hm2⟩
                have hclOffLe1 : clOff.toNat ≤ 1 := by
                  rcases himpInv0 with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> decide
                have htmp0Bnd : ∀ i < clOff.toNat, (tmp0.getD i 0#32).toNat < 2 * nv.toNat := by
                  intro i hi; rcases himpInv0 with ⟨_, rfl⟩ | ⟨_, rfl, himpLt, h0Eq⟩
                  · exact absurd hi (by wnf_omega)
                  · have hi0 : i = 0 := by change i < 1 at hi; wnf_omega
                    subst hi0; rw [h0Eq]; exact himpLt
                refine wp_loop_inv (ts := [i64, i32, i64])
                  (fun (tcntJ, xorRhsJ, j, ()) mlJ =>
                    CertRvLoopInv cert work nv clOff impLitBv nRv32
                      certs outWs offsWs valsWs poolWs F0 R tcntJ xorRhsJ j mlJ)
                  (fun (_, _, j, ()) _ => nRv32.toNat - j.toNat)
                  (fun J1 hJ1 => ?_) (fun J1 (tcntJ, xorRhsJ, j, ()) mlJ hJinv ih1 => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      refine ⟨mrk1, tq1, tmp0, hmrk1L, htq1L, htmp0L, Nat.zero_le _,
                        htcntLe, hxor0Le1,
                        fun hne => himpInv0.elim (fun h => absurd h.1 hne) (fun h => h.2.2.2),
                        fun i hi => htmp0Bnd i (by wnf_omega), hmrk1_01, htq1Bnd, hcov1,
                        fun α hα _ => hsumRhs0 α hα, hm2⟩
                · clear hm2 hsumRhs0 hcov1 htq1Bnd hmrk1_01 htcntLe hxor0Le1 htmp0Bnd htmp0L
                    mrk1 tq1 hmrk1L htq1L
                  rcases hJinv with ⟨mrkJ, tqJ, tmpJ, hmrkJL, htqJL, htmpJL, hjLe, htcntJLe,
                    hxorJLe1, htmpJ0, htmpJBnd, hmrkJ01, htqJBnd, hcovJ, hsumJ, hmlJ⟩
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat < nRv32.toNat := by
                          have hlt : j.toNat < nRv32.toNat % 2 ^ 64 := hc; wnf_omega
                        have hloadRv : rvPos.toNat + 2 * j.toNat < certs.length := by
                          rw [hrvPosNat]; wnf_omega
                        have hloadPol : rvPos.toNat + 2 * j.toNat + 1 < certs.length := by
                          rw [hrvPosNat]; wnf_omega
                        have hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1 :=
                          bv64_add_x j 1 (by show j.toNat + 1 < 2 ^ 64; wnf_omega)
                        unfold Vxg2WorkSlices at hmlJ
                        have hmJPre : (array (t := i32) cert certs ⋆
                            array (t := i32) (work + 262144#64) mrkJ ⋆
                            array (t := i32) (work + 327680#64) tqJ ⋆
                            array (t := i32) (work + 393216#64) tmpJ ⋆
                            (array (t := i32) work outWs ⋆
                              array (t := i32) (work + 65536#64) offsWs ⋆
                              array (t := i32) (work + 131072#64) valsWs ⋆
                              array (t := i32) (work + 196608#64) poolWs ⋆ R)) mlJ := by
                          framecalc using hmlJ
                        clear hmlJ
                        generalize hRj : (array (t := i32) work outWs ⋆
                          array (t := i32) (work + 65536#64) offsWs ⋆
                          array (t := i32) (work + 131072#64) valsWs ⋆
                          array (t := i32) (work + 196608#64) poolWs ⋆ R) = R_j at hmJPre
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            generalize certs[rvPos.toNat + 2 * j.toNat]'hloadRv = rv32 at ⊢
                            generalize certs[rvPos.toNat + 2 * j.toNat + 1]'hloadPol = pol32 at ⊢
                            refine wp_join_state0 (fun (_ : Unit) m' => mlJ = m')
                              (fun _ () _ hmEqF => by
                                subst hmEqF; simp only [Blocks.get_here]; subst hRj
                                exact vxg2_clear_marks_ret_wp hctx.hClear hmrkJL htqJL hnv8192
                                  htcntJLe htqJBnd hcovJ (by framecalc using hmJPre)
                                  fun mrk' m' hL hZ hm' =>
                                    hctx.hQ 0#64 outWs valsWs mrk' tqJ tmpJ m'
                                      ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL,
                                        htqJL, htmpJL⟩
                                      (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
                                      (fun h => absurd h (by decide))
                                      (by unfold Vxg2WorkSlices; framecalc using hm'))
                              (fun Jfail hJfail => ?_)
                            sym =>
                              fsteps_nogrp
                              · tactic => exact hJfail () mlJ rfl
                              · tactic => exact hJfail () mlJ rfl
                              · tactic => exact hJfail () mlJ rfl
                              · tactic => exact hJfail () mlJ rfl
                              · tactic =>
                                  change nRv32.toNat - (j + 1 : BitVec 64).toNat < _; wnf_omega
                              · tactic =>
                                  have hrvLtNv : rv32.toNat < nv.toNat := by
                                    have h1 : ¬ nv.toNat ≤ rv32.toNat % 2 ^ 64 := ‹_›; wnf_omega
                                  have hpolLe1 : pol32.toNat ≤ 1 := by
                                    have h1 : ¬ BitVec.toNat 1 < pol32.toNat := ‹_›
                                    change ¬ 1 < pol32.toNat at h1; wnf_omega
                                  have htcntLt : tcntJ.toNat < 16384 := by
                                    have h1 : ¬ BitVec.toNat 16384 ≤ tcntJ.toNat := ‹_›
                                    change ¬ 16384 ≤ tcntJ.toNat at h1; wnf_omega
                                  rename_i _ mrkN hmrkNEq hmrkNL _ _ tqN htqNEq htqNL _ _
                                    tmpN htmpNEq htmpNL hmJN
                                  subst hRj
                                  exact cert_rv_step_inv hnv8192 hclOffLe1 hjLt hnRvLe64 hmrkJL
                                    htqJL htmpJL hxorJLe1
                                    (fun hne => himpInv0.elim (fun h => absurd h.1 hne)
                                      (fun h => by rw [h.2.1]; rfl))
                                    htmpJ0 htmpJBnd hmrkJ01 htqJBnd hcovJ hsumJ hj1 hrvLtNv
                                    hpolLe1 htcntLt hmrkNEq hmrkNL htqNEq htqNL htmpNEq htmpNL hmJN
                    · ftactic =>
                        have hjGe : nRv32.toNat ≤ j.toNat := by
                          have hlt : ¬ j.toNat < nRv32.toNat % 2 ^ 64 := hc; wnf_omega
                        have hjEq : j.toNat = nRv32.toNat := by wnf_omega
                        rw [hjEq] at htmpJBnd hsumJ; clear ih1 J1 hjGe hjLe hjEq
                        dsimp only
                        exact vxg2_cert_post_rv_wp hctx hlens.1 hlens.2.2.1 hmrkJL htqJL htmpJL
                          hnv8192 hclOffLe1 hnRvLe64 htcntJLe himpInv0 htmpJ0 htmpJBnd htqJBnd
                          hcovJ hsumJ hvals hdecOut hinv hmlJ

end LeanQbe.T.Examples.Vibesat.Xor
