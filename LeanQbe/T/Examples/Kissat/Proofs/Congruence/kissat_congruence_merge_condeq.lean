/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_congruence_merge_condeq`
(`Proofs.Congruence.kissat_congruence_merge_condeq`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private abbrev qC32 {rs : List Ty} (o : CmpOp) (a b : Arg Val i32)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp o i32 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

private abbrev qC64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

private abbrev qBin32 {rs : List Ty} (c : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := c, args := (a, b, ()) } fun r => k (.var r.1)

private abbrev qBin64 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun r => k (.var r.1)

private abbrev qZ32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } fun r => k (.var r.1)

private abbrev qTr64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } fun r => k (.var r.1)

private theorem iteGateDef_negAll {F_cur : List (List Nat)} {cv cond g t e : Nat}
    {w1 w2 : BitVec 64}
    (hpos : CondEqElemOk F_cur cv (litNeg cond) w1)
    (hneg : CondEqElemOk F_cur cv cond w2)
    (hg1 : (w1 >>> 32).toNat = g) (ht : (w1 &&& 4294967295#64).toNat = t)
    (hg2 : (w2 >>> 32).toNat = g) (he : (w2 &&& 4294967295#64).toNat = e) :
    IteGateDef (cnfOfClauses F_cur) (litNeg g) cond (litNeg t) (litNeg e) := by
  rcases hpos with ⟨_, _, _, _, _, hp1, hp2⟩
  rcases hneg with ⟨_, _, _, _, _, hn1, hn2⟩
  rw [hg1, ht] at hp1 hp2
  rw [hg2, he] at hn1 hn2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [litNeg_invol]; exact entails_perm_213 hp2
  · rw [litNeg_invol]; exact entails_perm_213 hn2
  · rw [litNeg_invol]; exact entails_perm_213 hp1
  · rw [litNeg_invol]; exact entails_perm_213 hn1

private abbrev mergeInnerAst (Jc : Cont [i32, i64]) (neg_n : BitVec 64)
    (cond g_cap : BitVec 32) (wk2Ptr scrPtr w1 : BitVec 64) (a1 : BitVec 32)
    (g : BitVec 32) (i2 : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]])
    (fun Js => Blocks.cons (fun p27 =>
      qC64 .ult (.var p27.2.1) (.var neg_n) fun p28 =>
      Expr.jnz p28
        (qZ32 (.var p27.1) fun p29 =>
        qBin64 (OpCode.add i64) p29 (.imm 5) fun p30 =>
        qZ32 (.var g_cap) fun p31 =>
        qC64 .ule p30 p31 fun p32 =>
        Expr.jnz p32
          (qBin64 (OpCode.mul i64) (.var p27.2.1) (.imm 8) fun p33 =>
          qBin64 (OpCode.add i64) (.var wk2Ptr) p33 fun p34 =>
          Expr.load i64 p34 fun ld4 =>
          qBin64 (OpCode.lshr i64) (.var ld4) (.imm 32) fun p35 =>
          qTr64 p35 fun p36 =>
          qC32 .ne p36 (.var a1) fun p37 =>
          Expr.jnz p37
            (Expr.jump Jc (.var p27.1, .var p27.2.1, ()))
            (qTr64 (.var w1) fun p38 =>
            qTr64 (.var ld4) fun p39 =>
            Expr.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p =>
                qBin64 (OpCode.add i64) (.var p27.2.1) (.imm 1) fun p40 =>
                Expr.jump Js.1 (.var p.1, p40, ())) Blocks.nil)
              fun Jcont =>
              qBin32 (OpCode.xor i32) p38 (.imm 1) fun p40 =>
              qC32 .ne p39 p40 fun p41 =>
              Expr.jnz p41
                (Expr.group (sig := [[i32, i32, i32]])
                  (fun _ => Blocks.cons (fun p42 =>
                    qZ32 (.var p27.1) fun p43 =>
                    qBin64 (OpCode.mul i64) p43 (.imm 4) fun p44 =>
                    qBin64 (OpCode.add i64) (.var scrPtr) p44 fun p45 =>
                    Expr.store (.var p42.1) p45
                      (qZ32 (.var p27.1) fun p46 =>
                      qBin64 (OpCode.add i64) p46 (.imm 1) fun p47 =>
                      qBin64 (OpCode.mul i64) p47 (.imm 4) fun p48 =>
                      qBin64 (OpCode.add i64) (.var scrPtr) p48 fun p49 =>
                      qBin32 (OpCode.shl i32) (.imm 2) (.imm 28) fun p50 =>
                      qBin32 (OpCode.or i32) p50 (.imm 3) fun p51 =>
                      Expr.store p51 p49
                        (qZ32 (.var p27.1) fun p52 =>
                        qBin64 (OpCode.add i64) p52 (.imm 2) fun p53 =>
                        qBin64 (OpCode.mul i64) p53 (.imm 4) fun p54 =>
                        qBin64 (OpCode.add i64) (.var scrPtr) p54 fun p55 =>
                        Expr.store (t := i32) (.var cond) p55
                          (qZ32 (.var p27.1) fun p56 =>
                          qBin64 (OpCode.add i64) p56 (.imm 3) fun p57 =>
                          qBin64 (OpCode.mul i64) p57 (.imm 4) fun p58 =>
                          qBin64 (OpCode.add i64) (.var scrPtr) p58 fun p59 =>
                          Expr.store (.var p42.2.1) p59
                            (qZ32 (.var p27.1) fun p60 =>
                            qBin64 (OpCode.add i64) p60 (.imm 4) fun p61 =>
                            qBin64 (OpCode.mul i64) p61 (.imm 4) fun p62 =>
                            qBin64 (OpCode.add i64) (.var scrPtr) p62 fun p63 =>
                            Expr.store (.var p42.2.2.1) p63
                              (qBin32 (OpCode.add i32) (.var p27.1) (.imm 5) fun p64 =>
                              Expr.jump Jcont.1 (p64, ()))))))) Blocks.nil)
                  fun Jemit =>
                  qBin32 (OpCode.and i32) p38 (.imm 1) fun pb =>
                  qC32 .ne pb (.imm 0) fun pc =>
                  Expr.jnz pc
                    (qBin32 (OpCode.xor i32) (.var a1) (.imm 1) fun pa =>
                    qBin32 (OpCode.xor i32) p38 (.imm 1) fun pt =>
                    qBin32 (OpCode.xor i32) p39 (.imm 1) fun pe =>
                    Expr.jump Jemit.1 (pa, pt, pe, ()))
                    (Expr.jump Jemit.1 (.var a1, p38, p39, ())))
                (Expr.jump Jcont.1 (.var p27.1, ()))))
          (Expr.jump Jc (.var p27.1, .var p27.2.1, ())))
        (Expr.jump Jc (.var p27.1, .var p27.2.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (.var g, .var i2, ())

private theorem merge_inner_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Jc : Cont [i32, i64]}
    {maxA : Nat} {F_cur : List (List Nat)} {cv : Nat}
    {neg_n wk2Ptr scrPtr w1Expr w1 i2 : BitVec 64}
    {cond g_len g_cap a1Expr a1 g : BitVec 32}
    {wk2 : List (BitVec 64)} {scr0 scr : List (BitVec 32)} {R' : Mem 64 → Prop} {m1 : Mem 64}
    (hmaxA : 3 ≤ maxA) (hcv : 3 ≤ cv) (hcv_bd : 2 * cv < 0xFFFFFFFF)
    (hcond : cond.toNat < 2 * cv)
    (hcap_scr : g_cap.toNat ≤ scr.length)
    (hn2 : neg_n.toNat ≤ wk2.length) (hw2_bd : wk2.length < 2 ^ 61)
    (hw2_ok : ∀ k < neg_n.toNat, CondEqElemOk F_cur cv cond.toNat (wk2[k]?.getD 0#64))
    (hw1_ok : CondEqElemOk F_cur cv (litNeg cond.toNat) w1)
    (ha1_w1 : (w1 >>> 32).toNat = a1.toNat)
    (hw1_eq : w1Expr = w1) (ha1_eq : a1Expr = a1)
    (hi2 : i2.toNat ≤ neg_n.toNat)
    (hg_lo : g_len.toNat ≤ g.toNat) (hg_hi : g.toNat ≤ g_cap.toNat)
    (hlen : scr.length = scr0.length)
    (hpref : ∀ idx < g_len.toNat, scr[idx]? = scr0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr g.toNat 0)
    (hm1 : (array (t := i32) scrPtr scr ⋆ array64 wk2Ptr wk2 ⋆ R') m1)
    (hJc : ∀ (g' : BitVec 32) (j' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      j'.toNat ≤ neg_n.toNat → g_len.toNat ≤ g'.toNat → g'.toNat ≤ g_cap.toNat →
      scr'.length = scr0.length → (∀ idx < g_len.toNat, scr'[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur cv scr' g'.toNat 0 →
      (array (t := i32) scrPtr scr' ⋆ array64 wk2Ptr wk2 ⋆ R') m' →
      Jc (g', j', ()) m') :
    wp Γ Q X (mergeInnerAst Jc neg_n cond g_cap wk2Ptr scrPtr w1Expr a1Expr g i2) m1 := by
  subst w1Expr
  subst a1Expr
  refine wp_while_state (ts := [i32, i64])
    (α := BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun (g', j, _) => (g', j, ()))
    (fun (_, j, _) => neg_n.toNat - j.toNat)
    (fun (g', j, scr1) mp =>
      j.toNat ≤ neg_n.toNat ∧ g_len.toNat ≤ g'.toNat ∧ g'.toNat ≤ g_cap.toNat ∧
      scr1.length = scr0.length ∧ (∀ idx < g_len.toNat, scr1[idx]? = scr0[idx]?) ∧
      CongGateSeqOk maxA F_cur cv scr1 g'.toNat 0 ∧
      (array (t := i32) scrPtr scr1 ⋆ array64 wk2Ptr wk2 ⋆ R') mp)
    ?_ ?_
  · intro Jp hJp
    sym =>
      fsteps_nogrp
      ftactic => exact hJp (g, i2, scr) m1 ⟨hi2, hg_lo, hg_hi, hlen, hpref, hseq, hm1⟩
  · rintro Jp ⟨g', j, scr1⟩ mp ⟨hj_le, hgl, hgh, hls, hpf, hsq, hmp⟩ ihp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJc g' j scr1 mp hj_le hgl hgh hls hpf hsq hmp
      · ftactic =>
          have hj_lt : j.toNat < neg_n.toNat := by assumption
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by bv_omega
          have hcmp :
              (g'.toNat + BitVec.toNat (5 : BitVec 64)) % 2 ^ 64 ≤ g_cap.toNat % 2 ^ 64 := by
            assumption
          have hg_lt := g'.isLt
          have hcap_lt := g_cap.isLt
          have h5 : BitVec.toNat (5 : BitVec 64) = 5 := rfl
          rw [h5] at hcmp
          have hg_le5 : g'.toNat + 5 ≤ g_cap.toNat := by omega
          have ha2_eq : BitVec.setWidth 32 (wk2[j.toNat]'(by omega) >>> 32#64) = a1 := by
            first | exact (by assumption) | exact not_not.mp (by assumption)
          have ha2_w2 : (wk2[j.toNat]?.getD 0#64 >>> 32).toNat = a1.toNat := by
            rw [List.getElem?_eq_getElem (i := j.toNat) (by omega), Option.getD_some,
              ← u64_trunc_shr32, ha2_eq]
          let t := BitVec.setWidth 32 w1
          let e := BitVec.setWidth 32 (wk2[j.toNat]'(by omega))
          have ht_w1 : (w1 &&& 4294967295#64).toNat = t.toNat := (u64_trunc_toNat w1).symm
          have he_w2 : (wk2[j.toNat]?.getD 0#64 &&& 4294967295#64).toNat = e.toNat := by
            rw [List.getElem?_eq_getElem (i := j.toNat) (by omega), Option.getD_some]
            exact (u64_trunc_toNat _).symm
          have hw2j : CondEqElemOk F_cur cv cond.toNat (wk2[j.toNat]?.getD 0#64) :=
            hw2_ok j.toNat hj_lt
          refine wp_join_state (ts := [i32])
            (α := BitVec 32 × List (BitVec 32))
            (fun (g'', _) => (g'', ()))
            (fun (g'', scr2) mn =>
              g_len.toNat ≤ g''.toNat ∧ g''.toNat ≤ g_cap.toNat ∧
              scr2.length = scr0.length ∧ (∀ idx < g_len.toNat, scr2[idx]? = scr0[idx]?) ∧
              CongGateSeqOk maxA F_cur cv scr2 g''.toNat 0 ∧
              (array (t := i32) scrPtr scr2 ⋆ array64 wk2Ptr wk2 ⋆ R') mn)
            ?_ ?_
          · rintro _ ⟨g'', scr2⟩ mn ⟨hl2, hh2, hln2, hpf2, hsq2, hmn2⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ihp (g'', j + 1#64, scr2) mn (by dsimp only; rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, hl2, hh2, hln2, hpf2, hsq2, hmn2⟩
          · intro Jcont hJcont
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have ha1_lt : a1.toNat < 2 * cv := by
                    have h := hw1_ok.1; rw [ha1_w1] at h; exact h
                  have ht_lt : t.toNat < 2 * cv := by
                    have h := hw1_ok.2.1; rw [ht_w1] at h; exact h
                  have he_lt : e.toNat < 2 * cv := by
                    have h := hw2j.2.1; rw [he_w2] at h; exact h
                  refine wp_join_state_pure (ts := [i32, i32, i32])
                    (α := BitVec 32 × BitVec 32 × BitVec 32)
                    (fun (op0, op1, op2) => (op0, op1, op2, ()))
                    (fun (op0, op1, op2) =>
                      op0.toNat < 2 * cv ∧ op1.toNat < 2 * cv ∧ op2.toNat < 2 * cv ∧
                      IteGateDef (cnfOfClauses F_cur) op0.toNat cond.toNat op1.toNat op2.toNat)
                    ?_ ?_
                  · rintro _ ⟨op0, op1, op2⟩ ⟨hop0, hop1, hop2, hite⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have htag : ((2#32 <<< 28#32) ||| 3#32) = 536870915#32 := by decide
                        have hg5 : (g' + 5#32).toNat = g'.toNat + 5 := by bv_omega
                        let scr2 := ((((scr1.set g'.toNat op0).set (g'.toNat + 1)
                          ((2#32 <<< 28#32) ||| 3#32)).set (g'.toNat + 2) cond).set
                            (g'.toNat + 3) op1).set (g'.toNat + 4) op2
                        have hls2 : scr2.length = scr0.length := by simp [scr2, hls]
                        have hpf_step : ∀ idx < g'.toNat, scr2[idx]? = scr1[idx]? := by
                          intro idx hidx
                          dsimp only [scr2]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega)]
                        have hpf2 : ∀ idx < g_len.toNat, scr2[idx]? = scr0[idx]? := fun idx hidx =>
                          (hpf_step idx (by omega)).trans (hpf idx hidx)
                        have hs0 : scr2[g'.toNat]? = some op0 := by
                          dsimp only [scr2]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by omega)]
                        have hs1 : scr2[g'.toNat + 1]? = some 536870915#32 := by
                          dsimp only [scr2]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by simp [hls]; omega), htag]
                        have hs2 : scr2[g'.toNat + 2]? = some cond := by
                          dsimp only [scr2]
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by simp [hls]; omega)]
                        have hs3 : scr2[g'.toNat + 3]? = some op1 := by
                          dsimp only [scr2]
                          rw [List.getElem?_set_ne (by omega),
                            List.getElem?_set_self (by simp [hls]; omega)]
                        have hs4 : scr2[g'.toNat + 4]? = some op2 := by
                          dsimp only [scr2]
                          exact List.getElem?_set_self (by simp [hls]; omega)
                        have hsq2 : CongGateSeqOk maxA F_cur cv scr2 (g' + 5#32).toNat 0 := by
                          rw [hg5]
                          exact congGateSeqOk_push_ite hmaxA hcv hcv_bd
                            (by rw [hls2, ← hlen]; omega) hpf_step hsq hs0 hs1 hs2 hs3 hs4
                            hop0 hcond hop1 hop2 hite
                        refine hJcont (g' + 5#32, scr2) _
                          ⟨by rw [hg5]; omega, by rw [hg5]; omega, hls2, hpf2, hsq2, ?_⟩
                        dsimp only [scr2]; framecalc
                  · intro Jemit hJemit
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have ha_lit : (a1 ^^^ 1#32).toNat = litNeg a1.toNat :=
                            cg_bv32_xor1_eq_litNeg a1
                          have ht_lit : (t ^^^ 1#32).toNat = litNeg t.toNat :=
                            cg_bv32_xor1_eq_litNeg t
                          have he_lit : (e ^^^ 1#32).toNat = litNeg e.toNat :=
                            cg_bv32_xor1_eq_litNeg e
                          refine hJemit (a1 ^^^ 1#32, t ^^^ 1#32, e ^^^ 1#32)
                            ⟨by rw [ha_lit]; exact litNeg_lt ha1_lt,
                              by rw [ht_lit]; exact litNeg_lt ht_lt,
                              by rw [he_lit]; exact litNeg_lt he_lt, ?_⟩
                          rw [ha_lit, ht_lit, he_lit]
                          exact iteGateDef_negAll hw1_ok hw2j ha1_w1 ht_w1 ha2_w2 he_w2
                      · ftactic =>
                          exact hJemit (a1, t, e)
                            ⟨ha1_lt, ht_lt, he_lt,
                              iteGateDef_of_condEq hw1_ok hw2j ha1_w1 ht_w1 ha2_w2 he_w2⟩
              · ftactic =>
                  exact hJcont (g', scr1) mp ⟨hgl, hgh, hls, hpf, hsq, hmp⟩
      · ftactic =>
          exact hJc g' j scr1 mp hj_le hgl hgh hls hpf hsq hmp
      · ftactic =>
          exact hJc g' j scr1 mp hj_le hgl hgh hls hpf hsq hmp

/-- Canonical WP soundness proof for `kissat_congruence_merge_condeq`. -/
public theorem kissat_congruence_merge_condeq_wp (Γ : Env) :
    ∀ a m Q X, congMergeCondeqSpec a m Q X →
      Func.wp Γ kissat_congruence_merge_condeq_body a m Q X := by
  rintro ⟨hp, cond, pos_n, neg_n, g_len, g_cap, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, h, scr, wk1, wk2, R, hmaxA, hmaxA_hi, hmv, hcv_mv, hsc_bd, hcv,
      hcond, hscr_len, hgcap_bd, hpos_len, hneg_len, hwk1_bd, hwk2_bd,
      hwk1_ok, hwk2_ok, hseq0, hm0, hQ⟩
  have hcv_bd : 2 * h.cur_vars.toNat < 0xFFFFFFFF := by
    unfold dimacsBound at hmv; omega
  unfold Func.wp kissat_congruence_merge_condeq_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ g_len scr m0 hscr_len (fun hle => ⟨Nat.le_refl _, hle⟩)
          (fun _ _ => rfl) hseq0 hm0
    · ftactic =>
        exact hQ g_len scr m0 hscr_len (fun hle => ⟨Nat.le_refl _, hle⟩)
          (fun _ _ => rfl) hseq0 hm0
    · ftactic =>
        have hgt : g_cap.toNat < g_len.toNat := by assumption
        exact hQ g_len scr m0 hscr_len (fun hle => False.elim (by omega))
          (fun _ _ => rfl) hseq0 hm0
    · ftactic =>
        have hg_le_cap : g_len.toNat ≤ g_cap.toNat := by
          have hnot : ¬ g_cap.toNat < g_len.toNat := by assumption
          omega
        refine wp_while_state (ts := [i32, i64, i64])
          (α := BitVec 32 × BitVec 64 × BitVec 64 × List (BitVec 32))
          (fun (g, i1, i2, _) => (g, i1, i2, ()))
          (fun (_, i1, i2, _) => (pos_n.toNat - i1.toNat) + (neg_n.toNat - i2.toNat))
          (fun (g, i1, i2, scr1) m1 =>
            i1.toNat ≤ pos_n.toNat ∧ i2.toNat ≤ neg_n.toNat ∧
            g_len.toNat ≤ g.toNat ∧ g.toNat ≤ g_cap.toNat ∧
            scr1.length = h.scratch_cap.toNat ∧
            (∀ idx < g_len.toNat, scr1[idx]? = scr[idx]?) ∧
            CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g.toNat 0 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆
              array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m1)
          ?_ ?_
        · intro Jw hJw
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJw (g_len, 0#64, 0#64, scr) m0
                ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, hg_le_cap,
                  hscr_len, fun _ _ => rfl, hseq0, hm0⟩
        · rintro Jw ⟨g, i1, i2, scr1⟩ m1
            ⟨hi1_le, hi2_le, hg_lo, hg_hi, hlen1, hpref1, hseq1, hm1⟩ ihw
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi1_lt : i1.toNat < pos_n.toNat := by assumption
                have hi2_lt : i2.toNat < neg_n.toNat := by assumption
                have hi1_1 : (i1 + 1#64).toNat = i1.toNat + 1 := by bv_omega
                have hi2_1 : (i2 + 1#64).toNat = i2.toNat + 1 := by bv_omega
                refine wp_join_state (ts := [i32, i64, i64])
                  (α := BitVec 32 × BitVec 64 × BitVec 64 × List (BitVec 32))
                  (fun (g', i1', i2', _) => (g', i1', i2', ()))
                  (fun (g', i1', i2', scr2) m2 =>
                    i1.toNat ≤ i1'.toNat ∧ i2.toNat ≤ i2'.toNat ∧
                    (i1.toNat < i1'.toNat ∨ i2.toNat < i2'.toNat) ∧
                    i1'.toNat ≤ pos_n.toNat ∧ i2'.toNat ≤ neg_n.toNat ∧
                    g_len.toNat ≤ g'.toNat ∧ g'.toNat ≤ g_cap.toNat ∧
                    scr2.length = h.scratch_cap.toNat ∧
                    (∀ idx < g_len.toNat, scr2[idx]? = scr[idx]?) ∧
                    CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g'.toNat 0 ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
                      array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m2)
                  ?_ ?_
                · rintro _ ⟨g', i1', i2', scr2⟩ m2
                    ⟨ha, hb, hdec, hc, hd, he, hf, hln2, hpf2, hsq2, hm2⟩
                  rw [Blocks.get_here]; dsimp only
                  exact ihw (g', i1', i2', scr2) m2 (by dsimp only; omega)
                    ⟨hc, hd, he, hf, hln2, hpf2, hsq2, hm2⟩
                · intro Ja hJa
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hJa (g, i1 + 1#64, i2, scr1) m1
                          ⟨by rw [hi1_1]; omega, Nat.le_refl _, Or.inl (by rw [hi1_1]; omega),
                            by rw [hi1_1]; omega, hi2_le, hg_lo, hg_hi, hlen1, hpref1, hseq1, hm1⟩
                    · ftactic =>
                        refine wp_join_state (ts := [i32, i64, i64])
                          (α := BitVec 32 × BitVec 64 × BitVec 64 × List (BitVec 32))
                          (fun (g', i1', i2', _) => (g', i1', i2', ()))
                          (fun (g', i1', i2', scr2) m2 =>
                            i1.toNat ≤ i1'.toNat ∧ i2.toNat ≤ i2'.toNat ∧
                            (i1.toNat < i1'.toNat ∨ i2.toNat < i2'.toNat) ∧
                            i1'.toNat ≤ pos_n.toNat ∧ i2'.toNat ≤ neg_n.toNat ∧
                            g_len.toNat ≤ g'.toNat ∧ g'.toNat ≤ g_cap.toNat ∧
                            scr2.length = h.scratch_cap.toNat ∧
                            (∀ idx < g_len.toNat, scr2[idx]? = scr[idx]?) ∧
                            CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g'.toNat 0 ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
                              array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m2)
                          (fun _ ⟨g', i1', i2', scr2⟩ m2 h => by
                            rw [Blocks.get_here]; exact hJa (g', i1', i2', scr2) m2 h)
                          ?_
                        · intro Jb hJb
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hJb (g, i1, i2 + 1#64, scr1) m1
                                  ⟨Nat.le_refl _, by rw [hi2_1]; omega,
                                    Or.inr (by rw [hi2_1]; omega), hi1_le,
                                    by rw [hi2_1]; omega, hg_lo, hg_hi, hlen1, hpref1, hseq1, hm1⟩
                            · ftactic =>
                                refine wp_join_state (ts := [i32, i64])
                                  (α := BitVec 32 × BitVec 64 × List (BitVec 32))
                                  (fun (g', j', _) => (g', j', ()))
                                  (fun (g', j', scr2) m2 =>
                                    j'.toNat ≤ neg_n.toNat ∧ g_len.toNat ≤ g'.toNat ∧
                                    g'.toNat ≤ g_cap.toNat ∧
                                    scr2.length = h.scratch_cap.toNat ∧
                                    (∀ idx < g_len.toNat, scr2[idx]? = scr[idx]?) ∧
                                    CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g'.toNat 0 ∧
                                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
                                      array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m2)
                                  ?_ ?_
                                · rintro _ ⟨g', j', scr2⟩ m2 ⟨_, hgl2, hgh2, hln2, hpf2, hsq2, hm2⟩
                                  rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hJb (g', i1 + 1#64, i2, scr2) m2
                                        ⟨by rw [hi1_1]; omega, Nat.le_refl _,
                                          Or.inl (by rw [hi1_1]; omega), by rw [hi1_1]; omega,
                                          hi2_le, hgl2, hgh2, hln2, hpf2, hsq2, hm2⟩
                                · intro Jc hJc
                                  let w1 := wk1[i1.toNat]'(by omega)
                                  let a1 := BitVec.setWidth 32 (w1 >>> 32#64)
                                  have ha1_w1 : (w1 >>> 32).toNat = a1.toNat :=
                                    (u64_trunc_shr32 w1).symm
                                  have hw1_ok' : CondEqElemOk F_cur h.cur_vars.toNat
                                      (litNeg cond.toNat) w1 := by
                                    have h0 := hwk1_ok i1.toNat hi1_lt
                                    rwa [List.getElem?_eq_getElem (i := i1.toNat) (by omega),
                                      Option.getD_some] at h0
                                  refine merge_inner_wp (R' := Eq (h.At hp) ⋆
                                      array64 h.work_stk1 wk1 ⋆ R)
                                    hmaxA hcv hcv_bd hcond (by rw [hlen1]; exact hgcap_bd)
                                    hneg_len hwk2_bd hwk2_ok hw1_ok' ha1_w1 rfl rfl
                                    hi2_le hg_lo hg_hi (by rw [hlen1, hscr_len]) hpref1 hseq1
                                    (by framecalc)
                                    (fun g' j' scr' m' h1 h2 h3 h4 h5 h6 h7 =>
                                      hJc (g', j', scr') m'
                                        ⟨h1, h2, h3, by rw [h4, hscr_len], h5, h6,
                                          by framecalc⟩)
            · ftactic => exact hQ g scr1 m1 hlen1 (fun _ => ⟨hg_lo, hg_hi⟩) hpref1 hseq1 hm1
            · ftactic => exact hQ g scr1 m1 hlen1 (fun _ => ⟨hg_lo, hg_hi⟩) hpref1 hseq1 hm1
            · ftactic => exact hQ g scr1 m1 hlen1 (fun _ => ⟨hg_lo, hg_hi⟩) hpref1 hseq1 hm1
