/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_bsearch_u64
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_congruence_extract_condeq`
(`Proofs.Congruence.kissat_congruence_extract_condeq`)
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
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp o i32 .bool rfl, args := (a, b, ()) } fun p =>
    k (.var p.1)

private abbrev qC64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool rfl, args := (a, b, ()) } fun p =>
    k (.var p.1)

private abbrev qBin32 {rs : List Ty} (c : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := c, args := (a, b, ()) } fun p => k (.var p.1)

private abbrev qBin64 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun p => k (.var p.1)

private abbrev qZ32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } fun p => k (.var p.1)

private abbrev qTr64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } fun p => k (.var p.1)

private theorem condEq_pair1 {F_cur : List (List Nat)} {cv lit : Nat} {w1 w2 : BitVec 64}
    {a neg_a b : BitVec 32}
    (hw1 : CondBinElemOk F_cur cv lit w1) (hw2 : CondBinElemOk F_cur cv lit w2)
    (ha1 : (w1 >>> 32).toNat = a.toNat) (hb1 : (w1 &&& 4294967295#64).toNat = b.toNat)
    (ha2 : (w2 >>> 32).toNat = neg_a.toNat)
    (hb2 : (w2 &&& 4294967295#64).toNat = (b ^^^ 1#32).toNat)
    (hneg_a : neg_a.toNat = litNeg a.toNat) :
    CondEqElemOk F_cur cv lit ((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 (b ^^^ 1#32)) ∧
    CondEqElemOk F_cur cv lit ((BitVec.setWidth 64 b <<< 32) ||| BitVec.setWidth 64 neg_a) ∧
    CondEqElemOk F_cur cv lit
      ((BitVec.setWidth 64 (b ^^^ 1#32) <<< 32) ||| BitVec.setWidth 64 a) := by
  rcases hw1 with ⟨ha_lt, hb_lt, hne_ab, hne_al, hne_bl, hent1⟩
  rcases hw2 with ⟨hna_lt, hnb_lt, _, _, _, hent2⟩
  rw [ha1] at ha_lt hne_ab hne_al hent1
  rw [hb1] at hb_lt hne_ab hne_bl hent1
  rw [ha2] at hna_lt hent2
  rw [hb2] at hnb_lt hent2
  have hnb_lit : (b ^^^ 1#32).toNat = litNeg b.toNat := cg_bv32_xor1_eq_litNeg b
  have hnb_invol : litNeg (b ^^^ 1#32).toNat = b.toNat := by
    rw [hnb_lit, litNeg_invol]
  have hna_invol : litNeg neg_a.toNat = a.toNat := by
    rw [hneg_a, litNeg_invol]
  have hne_lr1 : a.toNat / 2 ≠ (b ^^^ 1#32).toNat / 2 := by
    rw [hnb_lit, litNeg_div2]; exact hne_ab
  have hne_rl1 : (b ^^^ 1#32).toNat / 2 ≠ lit / 2 := by
    rw [hnb_lit, litNeg_div2]; exact hne_bl
  have hne_ll2 : neg_a.toNat / 2 ≠ lit / 2 := by
    rw [hneg_a, litNeg_div2]; exact hne_al
  have hne_rl2 : b.toNat / 2 ≠ neg_a.toNat / 2 := by
    rw [hneg_a, litNeg_div2]; exact hne_ab.symm
  refine ⟨?_, ?_, ?_⟩
  · refine condEqElemOk_mk ha_lt hnb_lt hne_lr1 hne_al hne_rl1 ?_ ?_
    · rw [hnb_invol]; exact hent1
    · rw [← hneg_a]; exact hent2
  · refine condEqElemOk_mk hb_lt hna_lt hne_rl2 hne_bl hne_ll2 ?_ ?_
    · rw [hna_invol]; exact entails_swap23 hent1
    · rw [← hnb_lit]; exact entails_swap23 hent2
  · refine condEqElemOk_mk hnb_lt ha_lt hne_lr1.symm hne_rl1 hne_al ?_ ?_
    · rw [← hneg_a]; exact entails_swap23 hent2
    · rw [hnb_invol]; exact entails_swap23 hent1

private theorem condEq_pair2 {F_cur : List (List Nat)} {cv lit : Nat} {w1 w2 : BitVec 64}
    {a neg_a b : BitVec 32}
    (hw1 : CondBinElemOk F_cur cv lit w1) (hw2 : CondBinElemOk F_cur cv lit w2)
    (ha1 : (w1 >>> 32).toNat = neg_a.toNat) (hb1 : (w1 &&& 4294967295#64).toNat = b.toNat)
    (ha2 : (w2 >>> 32).toNat = a.toNat)
    (hb2 : (w2 &&& 4294967295#64).toNat = (b ^^^ 1#32).toNat)
    (hneg_a : neg_a.toNat = litNeg a.toNat) :
    CondEqElemOk F_cur cv lit ((BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 b) ∧
    CondEqElemOk F_cur cv lit
      ((BitVec.setWidth 64 (b ^^^ 1#32) <<< 32) ||| BitVec.setWidth 64 neg_a) ∧
    CondEqElemOk F_cur cv lit ((BitVec.setWidth 64 b <<< 32) ||| BitVec.setWidth 64 a) := by
  rcases hw1 with ⟨hna_lt, hb_lt, hne_ab, hne_al, hne_bl, hent1⟩
  rcases hw2 with ⟨ha_lt, hnb_lt, _, _, _, hent2⟩
  rw [ha1] at hna_lt hne_ab hne_al hent1
  rw [hb1] at hb_lt hne_ab hne_bl hent1
  rw [ha2] at ha_lt hent2
  rw [hb2] at hnb_lt hent2
  rw [hneg_a, litNeg_div2] at hne_ab hne_al
  have hnb_lit : (b ^^^ 1#32).toNat = litNeg b.toNat := cg_bv32_xor1_eq_litNeg b
  have hnb_invol : litNeg (b ^^^ 1#32).toNat = b.toNat := by
    rw [hnb_lit, litNeg_invol]
  have hna_invol : litNeg neg_a.toNat = a.toNat := by
    rw [hneg_a, litNeg_invol]
  have hne_lr2 : neg_a.toNat / 2 ≠ (b ^^^ 1#32).toNat / 2 := by
    rw [hneg_a, hnb_lit, litNeg_div2, litNeg_div2]; exact hne_ab
  have hne_ll2 : neg_a.toNat / 2 ≠ lit / 2 := by
    rw [hneg_a, litNeg_div2]; exact hne_al
  have hne_rl2 : (b ^^^ 1#32).toNat / 2 ≠ lit / 2 := by
    rw [hnb_lit, litNeg_div2]; exact hne_bl
  refine ⟨?_, ?_, ?_⟩
  · refine condEqElemOk_mk ha_lt hb_lt hne_ab hne_al hne_bl ?_ ?_
    · rw [← hnb_lit]; exact hent2
    · rw [← hneg_a]; exact hent1
  · refine condEqElemOk_mk hnb_lt hna_lt hne_lr2.symm hne_rl2 hne_ll2 ?_ ?_
    · rw [hna_invol]; exact entails_swap23 hent2
    · rw [hnb_invol]; exact entails_swap23 hent1
  · refine condEqElemOk_mk hb_lt ha_lt hne_ab.symm hne_bl hne_al ?_ ?_
    · rw [← hneg_a]; exact entails_swap23 hent1
    · rw [← hnb_lit]; exact entails_swap23 hent2

private abbrev ceqDedupAst (ceq u : BitVec 64) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_congruence_u64_sort" [i64, i64] []
    (.var ceq, .var u, ()) (fun _ =>
    Expr.group (sig := [[i64, i64]])
      (fun Js => Blocks.cons (fun p5 =>
        qC64 .ult (.var p5.2.1) (.var u) fun p6 =>
        Expr.jnz p6
          (Expr.group (sig := [[i64]])
            (fun _Js1 => Blocks.cons (fun p =>
              qBin64 (OpCode.add i64) (.var p5.2.1) (.imm 1) fun p7 =>
              Expr.jump Js.1 (.var p.1, p7, ())) Blocks.nil)
            fun Js1 =>
            qBin64 (OpCode.mul i64) (.var p5.2.1) (.imm 8) fun p7 =>
            qBin64 (OpCode.add i64) (.var ceq) p7 fun p8 =>
            Expr.load i64 p8 fun ld =>
            qBin64 (OpCode.sub i64) (.var p5.1) (.imm 1) fun p9 =>
            qBin64 (OpCode.mul i64) p9 (.imm 8) fun p10 =>
            qBin64 (OpCode.add i64) (.var ceq) p10 fun p11 =>
            Expr.load i64 p11 fun ld1 =>
            qC64 .ne (.var ld) (.var ld1) fun p12 =>
            Expr.jnz p12
              (qBin64 (OpCode.mul i64) (.var p5.1) (.imm 8) fun p13 =>
              qBin64 (OpCode.add i64) (.var ceq) p13 fun p14 =>
              qBin64 (OpCode.mul i64) (.var p5.2.1) (.imm 8) fun p15 =>
              qBin64 (OpCode.add i64) (.var ceq) p15 fun p =>
              Expr.load i64 p fun ld2 =>
              Expr.store (.var ld2) p14
                (qBin64 (OpCode.add i64) (.var p5.1) (.imm 1) fun pq =>
                Expr.jump Js1.1 (pq, ())))
              (Expr.jump Js1.1 (.var p5.1, ())))
          (Expr.ret (.var p5.1, ()))) Blocks.nil)
      fun Js => Expr.jump Js.1 (.imm 1, .imm 1, ())) .auto

private theorem ceq_dedup_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec)
    {F_cur : List (List Nat)} {cv lit : Nat} {cb ceq cap u : BitVec 64}
    {cb_xs ceq1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hcap_bd : cap.toNat < 2 ^ 61)
    (hlen1 : ceq1.length = cap.toNat) (hu1 : u.toNat ≤ cap.toNat)
    (helms1 : ∀ k < u.toNat, CondEqElemOk F_cur cv lit (ceq1[k]?.getD 0#64))
    (hm1 : (array64 cb cb_xs ⋆ array64 ceq ceq1 ⋆ R) m1)
    (hgt1 : 1 < u.toNat)
    (hQ : ∀ (u' : BitVec 64) (ceq' : List (BitVec 64)) (m' : Mem 64),
      ceq'.length = cap.toNat → u'.toNat ≤ cap.toNat →
      (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceq'[k]?.getD 0#64)) →
      (array64 cb cb_xs ⋆ array64 ceq ceq' ⋆ R) m' → Q (u', ()) m') :
    wp Γ Q X (ceqDedupAst ceq u) m1 := by
  refine wp_call_of_spec _ _
    (hSort (ceq, u, ()) m1 _ X
      ⟨ceq1, array64 cb cb_xs ⋆ R, by omega, by omega, (by framecalc),
        fun ceq2 m2 hlen2 _ hperm2 _ hm2 => by
          have helms2 : ∀ k < u.toNat, CondEqElemOk F_cur cv lit (ceq2[k]?.getD 0#64) :=
            fun k hk => by
            obtain ⟨j, hj, hkj⟩ := hperm2 k hk
            rw [hkj]
            exact helms1 j hj
          refine wp_while_state (ts := [i64, i64])
            (α := BitVec 64 × BitVec 64 × List (BitVec 64))
            (fun (q, j, _) => (q, j, ()))
            (fun (_, j, _) => u.toNat - j.toNat)
            (fun (q, j, ceqd) md =>
              1 ≤ q.toNat ∧ q.toNat ≤ j.toNat ∧ j.toNat ≤ u.toNat ∧
              ceqd.length = cap.toNat ∧
              (∀ k, j.toNat ≤ k → k < ceqd.length → ceqd[k]? = ceq2[k]?) ∧
              (∀ k < q.toNat, CondEqElemOk F_cur cv lit (ceqd[k]?.getD 0#64)) ∧
              (array64 cb cb_xs ⋆ array64 ceq ceqd ⋆ R) md)
            ?_ ?_
          · intro Jd hJd
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hJd (1#64, 1#64, ceq2) m2
                  ⟨by rw [show (1#64).toNat = 1 from rfl]; omega,
                    by rw [show (1#64).toNat = 1 from rfl]; omega,
                    by rw [show (1#64).toNat = 1 from rfl]; omega,
                    by omega, fun _ _ _ => rfl,
                    fun k hk =>
                      helms2 k (by rw [show (1#64).toNat = 1 from rfl] at hk; omega),
                    by framecalc⟩
          · rintro Jd ⟨q, j, ceqd⟩ md ⟨hq1, hqj, hju, hld, htaild, helmd, hmd⟩ ihd
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hj_lt : j.toNat < u.toNat := by assumption
                  have hq_sub : (q - 1#64).toNat = q.toNat - 1 := by bv_omega
                  have hj_add : (j + 1#64).toNat = j.toNat + 1 := by bv_omega
                  refine wp_join_state (ts := [i64])
                    (α := BitVec 64 × List (BitVec 64))
                    (fun (q', _) => (q', ()))
                    (fun (q', ceqd') md' =>
                      1 ≤ q'.toNat ∧ q'.toNat ≤ j.toNat + 1 ∧
                      ceqd'.length = cap.toNat ∧
                      (∀ k, j.toNat + 1 ≤ k → k < ceqd'.length → ceqd'[k]? = ceq2[k]?) ∧
                      (∀ k < q'.toNat, CondEqElemOk F_cur cv lit (ceqd'[k]?.getD 0#64)) ∧
                      (array64 cb cb_xs ⋆ array64 ceq ceqd' ⋆ R) md')
                    ?_ ?_
                  · rintro _ ⟨q', ceqd'⟩ md' ⟨hq'1, hq'j, hld', htaild', helmd', hmd'⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ihd (q', j + 1#64, ceqd') md'
                          (by dsimp only; rw [hj_add]; omega)
                          ⟨hq'1, by rw [hj_add]; exact hq'j, by rw [hj_add]; omega,
                            hld', fun k hk1 hk2 =>
                              htaild' k (by rw [hj_add] at hk1; exact hk1) hk2,
                            helmd', hmd'⟩
                  · intro Jq hJq
                    have htail_val :
                        ceqd[j.toNat]'(by omega) = ceq2[j.toNat]'(by omega) := by
                      apply Option.some.inj
                      rw [← List.getElem?_eq_getElem (by omega),
                        ← List.getElem?_eq_getElem (by omega)]
                      exact htaild j.toNat (Nat.le_refl _) (by omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hq_add : (q + 1#64).toNat = q.toNat + 1 := by bv_omega
                          let ceqd' := ceqd.set q.toNat (ceqd[j.toNat]'(by omega))
                          refine hJq (q + 1#64, ceqd') _
                            ⟨by rw [hq_add]; omega, by rw [hq_add]; omega,
                              by simp [ceqd', hld], ?_, ?_, ?_⟩
                          · exact fun k hk1 hk2 =>
                              (List.getElem?_set_ne (by omega : q.toNat ≠ k)).trans
                                (htaild k (by omega) (by simp [ceqd'] at hk2; exact hk2))
                          · intro k hk
                            rw [hq_add] at hk
                            by_cases hkq : k = q.toNat
                            · subst hkq
                              have heq : ceqd'[q.toNat]? = ceq2[j.toNat]? := by
                                dsimp only [ceqd']
                                rw [List.getElem?_set_self (by omega), htail_val,
                                  ← List.getElem?_eq_getElem (by omega)]
                              rw [heq]; exact helms2 j.toNat hj_lt
                            · have hne_q : q.toNat ≠ k := by omega
                              dsimp only [ceqd']
                              rw [List.getElem?_set_ne hne_q]
                              exact helmd k (by omega)
                          · dsimp only [ceqd']; framecalc
                      · ftactic =>
                          exact hJq (q, ceqd) md
                            ⟨hq1, by omega, hld,
                              fun k hk1 hk2 => htaild k (by omega) hk2, helmd, hmd⟩
              · ftactic =>
                  have hj_ge : ¬ j.toNat < u.toNat := by assumption
                  exact hQ q ceqd md hld (by omega) helmd hmd⟩)

private abbrev ceqLoop1Ast (Jk : Cont [i64]) (cb ceq cap i end0 end1 u : BitVec 64)
    (a neg_a : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js5 => Blocks.cons (fun p19 =>
      qC64 .ult (.var p19.2.1) (.var end0) fun p20 =>
      Expr.jnz p20
        (qBin64 (OpCode.mul i64) (.var p19.2.1) (.imm 8) fun p21 =>
        qBin64 (OpCode.add i64) (.var cb) p21 fun p22 =>
        Expr.load i64 p22 fun ld =>
        qTr64 (.var ld) fun p23 =>
        qBin32 (OpCode.xor i32) p23 (.imm 1) fun p24 =>
        qZ32 (.var neg_a) fun p25 =>
        qBin64 (OpCode.shl i64) p25 (.imm 32) fun p26 =>
        qZ32 p24 fun p27 =>
        qBin64 (OpCode.or i64) p26 p27 fun p28 =>
        Expr.group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p =>
            qBin64 (OpCode.add i64) (.var p19.2.1) (.imm 1) fun p29 =>
            Expr.jump Js5.1 (.var p.1, p29, ())) Blocks.nil)
          fun Js =>
          @Expr.call Val Cont [i64] "kissat_congruence_bsearch_u64"
            [i64, i64, i64, i64] [.bool]
            (.var cb, .var end0, .var end1, p28, ()) (fun p29 =>
          Expr.jnz (.var p29.1)
            (Expr.group (sig := [[i64]])
              (fun _Js6 => Blocks.cons (fun p => Expr.jump Js.1 (.var p.1, ())) Blocks.nil)
              fun JsE =>
              qBin64 (OpCode.add i64) (.var p19.1) (.imm 2) fun p30 =>
              qC64 .ule p30 (.var cap) fun p31 =>
              Expr.jnz p31
                (Expr.group (sig := [[i32]])
                  (fun _Js6 => Blocks.cons (fun p32 =>
                    Expr.group (sig := [[i32]])
                      (fun _Js7 => Blocks.cons (fun p33 =>
                        qBin64 (OpCode.mul i64) (.var p19.1) (.imm 8) fun p34 =>
                        qBin64 (OpCode.add i64) (.var ceq) p34 fun p35 =>
                        qZ32 (.var a) fun p36 =>
                        qBin64 (OpCode.shl i64) p36 (.imm 32) fun p37 =>
                        qZ32 p24 fun p38 =>
                        qBin64 (OpCode.or i64) p37 p38 fun p39 =>
                        Expr.store p39 p35
                          (qBin64 (OpCode.add i64) (.var p19.1) (.imm 1) fun p40 =>
                          qBin64 (OpCode.mul i64) p40 (.imm 8) fun p41 =>
                          qBin64 (OpCode.add i64) (.var ceq) p41 fun p =>
                          qZ32 (.var p32.1) fun p42 =>
                          qBin64 (OpCode.shl i64) p42 (.imm 32) fun p43 =>
                          qZ32 (.var p33.1) fun p44 =>
                          qBin64 (OpCode.or i64) p43 p44 fun p45 =>
                          Expr.store p45 p
                            (qBin64 (OpCode.add i64) (.var p19.1) (.imm 2) fun pn =>
                            Expr.jump JsE.1 (pn, ())))) Blocks.nil)
                      fun Jlo =>
                      qBin32 (OpCode.and i32) p24 (.imm 1) fun p =>
                      qC32 .ne p (.imm 0) fun c =>
                      Expr.jnz c (Expr.jump Jlo.1 (.var neg_a, ())) (Expr.jump Jlo.1 (.var a, ())))
                    Blocks.nil)
                  fun Jhi =>
                  qBin32 (OpCode.and i32) p24 (.imm 1) fun p =>
                  qC32 .ne p (.imm 0) fun c =>
                  Expr.jnz c (Expr.jump Jhi.1 (p23, ())) (Expr.jump Jhi.1 (p24, ())))
                (Expr.jump JsE.1 (.var p19.1, ())))
            (Expr.jump Js.1 (.var p19.1, ()))) .auto)
        (Expr.jump Jk (.var p19.1, ()))) Blocks.nil)
    fun Js5 => Expr.jump Js5.1 (.var u, .var i, ())

private theorem ceq_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {Jk : Cont [i64]}
    (hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec)
    {F_cur : List (List Nat)} {cv lit : Nat} {cb ceq cap i end0 end1 u m : BitVec 64}
    {aExpr negAExpr a neg_a : BitVec 32} {cb_xs ceq1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm_len : m.toNat ≤ cb_xs.length) (hcb_bd : cb_xs.length < 2 ^ 61)
    (hsort : SortedRange64 cb_xs 0 m.toNat)
    (hcb_ok : ∀ k < m.toNat, CondBinElemOk F_cur cv lit (cb_xs[k]?.getD 0#64))
    (hcap_bd : cap.toNat < 2 ^ 61) (hlen1 : ceq1.length = cap.toNat) (hu1 : u.toNat ≤ cap.toNat)
    (helms1 : ∀ k < u.toNat, CondEqElemOk F_cur cv lit (ceq1[k]?.getD 0#64))
    (hm1 : (array64 cb cb_xs ⋆ array64 ceq ceq1 ⋆ R) m1)
    (hi_end0 : i.toNat ≤ end0.toNat) (hend0_end1 : end0.toNat ≤ end1.toNat)
    (hend1_m : end1.toNat ≤ m.toNat)
    (hi_hi : ∀ x, i.toNat ≤ x → x < end0.toNat → ((cb_xs[x]?.getD 0#64) >>> 32).toNat = a.toNat)
    (hneg_a : neg_a.toNat = litNeg a.toNat)
    (ha_eq : aExpr = a) (hna_eq : negAExpr = neg_a)
    (hJk : ∀ (u' : BitVec 64) (ceq' : List (BitVec 64)) (m' : Mem 64),
      ceq'.length = cap.toNat → u'.toNat ≤ cap.toNat →
      (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceq'[k]?.getD 0#64)) →
      (array64 cb cb_xs ⋆ array64 ceq ceq' ⋆ R) m' → Jk (u', ()) m') :
    wp Γ Q X (ceqLoop1Ast Jk cb ceq cap i end0 end1 u aExpr negAExpr) m1 := by
  subst aExpr
  subst negAExpr
  refine wp_while_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun (u', p, _) => (u', p, ()))
    (fun (_, p, _) => end0.toNat - p.toNat)
    (fun (u', p, ceqp) mp =>
      i.toNat ≤ p.toNat ∧ p.toNat ≤ end0.toNat ∧ ceqp.length = cap.toNat ∧
      u'.toNat ≤ cap.toNat ∧
      (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceqp[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceqp ⋆ R) mp)
    ?_ ?_
  · intro Jp hJp
    sym =>
      fsteps_nogrp
      ftactic => exact hJp (u, i, ceq1) m1 ⟨Nat.le_refl _, hi_end0, hlen1, hu1, helms1, hm1⟩
  · rintro Jp ⟨u', p, ceqp⟩ mp ⟨hip, hpe0, hlp, hup, helmp, hmp⟩ ihp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end0.toNat := by assumption
          have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
          let w1 := cb_xs[p.toNat]'(by omega)
          let b := BitVec.setWidth 32 w1
          let nb := b ^^^ 1#32
          let key := (BitVec.setWidth 64 neg_a <<< 32) ||| BitVec.setWidth 64 nb
          have hw1_ok : CondBinElemOk F_cur cv lit w1 := by
            have := hcb_ok p.toNat (by omega)
            rwa [List.getElem?_eq_getElem (i := p.toNat) (by omega), Option.getD_some] at this
          have ha1 : (w1 >>> 32).toNat = a.toNat := by
            have h := hi_hi p.toNat hip hp_lt
            rwa [List.getElem?_eq_getElem (i := p.toNat) (by omega), Option.getD_some] at h
          have hb1 : (w1 &&& 4294967295#64).toNat = b.toNat := (u64_trunc_toNat w1).symm
          refine wp_join_state (ts := [i64])
            (α := BitVec 64 × List (BitVec 64))
            (fun (u'', _) => (u'', ()))
            (fun (u'', ceqn) mn =>
              ceqn.length = cap.toNat ∧ u''.toNat ≤ cap.toNat ∧
              (∀ k < u''.toNat, CondEqElemOk F_cur cv lit (ceqn[k]?.getD 0#64)) ∧
              (array64 cb cb_xs ⋆ array64 ceq ceqn ⋆ R) mn)
            ?_ ?_
          · rintro _ ⟨u'', ceqn⟩ mn ⟨hln, hun, helmn, hmn⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ihp (u'', p + 1#64, ceqn) mn (by dsimp only; rw [hp1]; omega)
                  ⟨by rw [hp1]; omega, by rw [hp1]; omega, hln, hun, helmn, hmn⟩
          · intro Js_next hJs_next
            refine wp_call_of_spec _ _
              (hBsearch (cb, end0, end1, key, ()) mp _ X
                ⟨cb_xs, array64 ceq ceqp ⋆ R, hend0_end1, by omega, hcb_bd,
                  sortedRange64_sub hsort hend0_end1 (by omega), (by framecalc),
                  fun r hr => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hr_t : r = true := by assumption
                          obtain ⟨idx, hidx_lo, hidx_hi, hidx_eq⟩ := hr.mp hr_t
                          have hw2_ok : CondBinElemOk F_cur cv lit key := by
                            have := hcb_ok idx (by omega)
                            rwa [hidx_eq, Option.getD_some] at this
                          have ⟨hok1, hok2, hok3⟩ := condEq_pair1 hw1_ok hw2_ok ha1 hb1
                            (u64_pack32_hi neg_a nb) (u64_pack32_lo neg_a nb) hneg_a
                          refine wp_join_state (ts := [i64])
                            (α := BitVec 64 × List (BitVec 64))
                            (fun (u'', _) => (u'', ()))
                            (fun (u'', ceqn) mn =>
                              ceqn.length = cap.toNat ∧ u''.toNat ≤ cap.toNat ∧
                              (∀ k < u''.toNat, CondEqElemOk F_cur cv lit (ceqn[k]?.getD 0#64)) ∧
                              (array64 cb cb_xs ⋆ array64 ceq ceqn ⋆ R) mn)
                            (fun _ ⟨u'', ceqn⟩ mn h => by
                              rw [Blocks.get_here]; exact hJs_next (u'', ceqn) mn h)
                            ?_
                          · intro JsE hJsE
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hu2_le : (u' + 2#64).toNat ≤ cap.toNat := by bv_omega
                                  have hu2_nat : (u' + 2#64).toNat = u'.toNat + 2 := by bv_omega
                                  have hu1_nat : (u' + 1#64).toNat = u'.toNat + 1 := by bv_omega
                                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                    (fun lhs => (lhs, ()))
                                    (fun lhs =>
                                      ((nb &&& 1#32) ≠ 0#32 ∧ lhs = b) ∨
                                      ((nb &&& 1#32) = 0#32 ∧ lhs = nb))
                                    ?_ ?_
                                  · rintro _ lhs hlhs
                                    rw [Blocks.get_here]; dsimp only
                                    refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                      (fun rhs => (rhs, ()))
                                      (fun rhs =>
                                        ((nb &&& 1#32) ≠ 0#32 ∧ rhs = neg_a) ∨
                                        ((nb &&& 1#32) = 0#32 ∧ rhs = a))
                                      ?_ ?_
                                    · rintro _ rhs hrhs
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hok_pair : CondEqElemOk F_cur cv lit
                                              ((BitVec.setWidth 64 lhs <<< 32) |||
                                                BitVec.setWidth 64 rhs) := by
                                            rcases hlhs with ⟨hne, rfl⟩ | ⟨heq, rfl⟩
                                            · rcases hrhs with ⟨_, rfl⟩ | ⟨he2, _⟩
                                              · exact hok2
                                              · exact absurd he2 hne
                                            · rcases hrhs with ⟨hn2, _⟩ | ⟨_, rfl⟩
                                              · exact absurd heq hn2
                                              · exact hok3
                                          let wA := (BitVec.setWidth 64 a <<< 32) |||
                                            BitVec.setWidth 64 nb
                                          let wB := (BitVec.setWidth 64 lhs <<< 32) |||
                                            BitVec.setWidth 64 rhs
                                          let ceq' := (ceqp.set u'.toNat wA).set (u'.toNat + 1) wB
                                          refine hJsE (u' + 2#64, ceq') _
                                            ⟨by simp [ceq', hlp], by rw [hu2_nat]; omega, ?_, ?_⟩
                                          · intro k hk
                                            rw [hu2_nat] at hk
                                            by_cases hk1 : k = u'.toNat + 1
                                            · subst hk1; dsimp only [ceq']
                                              rw [List.getElem?_set_self (by simp [hlp]; omega),
                                                Option.getD_some]
                                              exact hok_pair
                                            · by_cases hk0 : k = u'.toNat
                                              · subst hk0; dsimp only [ceq']
                                                rw [List.getElem?_set_ne (by omega :
                                                    u'.toNat + 1 ≠ u'.toNat),
                                                  List.getElem?_set_self (by omega),
                                                  Option.getD_some]
                                                exact hok1
                                              · dsimp only [ceq']
                                                rw [List.getElem?_set_ne (by omega),
                                                  List.getElem?_set_ne (by omega)]
                                                exact helmp k (by omega)
                                          · dsimp only [ceq']; rw [← hu1_nat]; framecalc
                                    · intro _ _
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inl ⟨by assumption, rfl⟩
                                        · ftactic => exact Or.inr ⟨by assumption, rfl⟩
                                  · intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact Or.inl ⟨by assumption, rfl⟩
                                      · ftactic => exact Or.inr ⟨by assumption, rfl⟩
                              · ftactic => exact hJsE (u', ceqp) mp ⟨hlp, hup, helmp, hmp⟩
                      · ftactic => exact hJs_next (u', ceqp) mp ⟨hlp, hup, helmp, hmp⟩⟩)
      · ftactic => exact hJk u' ceqp mp hlp hup helmp hmp

private abbrev ceqLoop2Ast (Jk : Cont [i64]) (cb ceq cap i end0 end1 u : BitVec 64)
    (a neg_a : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js5 => Blocks.cons (fun p19 =>
      qC64 .ult (.var p19.2.1) (.var end1) fun p20 =>
      Expr.jnz p20
        (qBin64 (OpCode.mul i64) (.var p19.2.1) (.imm 8) fun p21 =>
        qBin64 (OpCode.add i64) (.var cb) p21 fun p22 =>
        Expr.load i64 p22 fun ld =>
        qTr64 (.var ld) fun p23 =>
        qBin32 (OpCode.xor i32) p23 (.imm 1) fun p24 =>
        qZ32 (.var a) fun p25 =>
        qBin64 (OpCode.shl i64) p25 (.imm 32) fun p26 =>
        qZ32 p24 fun p27 =>
        qBin64 (OpCode.or i64) p26 p27 fun p28 =>
        Expr.group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p =>
            qBin64 (OpCode.add i64) (.var p19.2.1) (.imm 1) fun p29 =>
            Expr.jump Js5.1 (.var p.1, p29, ())) Blocks.nil)
          fun Js =>
          @Expr.call Val Cont [i64] "kissat_congruence_bsearch_u64"
            [i64, i64, i64, i64] [.bool]
            (.var cb, .var i, .var end0, p28, ()) (fun p29 =>
          Expr.jnz (.var p29.1)
            (Expr.group (sig := [[i64]])
              (fun _Js6 => Blocks.cons (fun p => Expr.jump Js.1 (.var p.1, ())) Blocks.nil)
              fun JsE =>
              qBin64 (OpCode.add i64) (.var p19.1) (.imm 2) fun p30 =>
              qC64 .ule p30 (.var cap) fun p31 =>
              Expr.jnz p31
                (Expr.group (sig := [[i32]])
                  (fun _Js6 => Blocks.cons (fun p32 =>
                    Expr.group (sig := [[i32]])
                      (fun _Js7 => Blocks.cons (fun p33 =>
                        qBin64 (OpCode.mul i64) (.var p19.1) (.imm 8) fun p34 =>
                        qBin64 (OpCode.add i64) (.var ceq) p34 fun p35 =>
                        qZ32 (.var a) fun p36 =>
                        qBin64 (OpCode.shl i64) p36 (.imm 32) fun p37 =>
                        qZ32 p23 fun p38 =>
                        qBin64 (OpCode.or i64) p37 p38 fun p39 =>
                        Expr.store p39 p35
                          (qBin64 (OpCode.add i64) (.var p19.1) (.imm 1) fun p40 =>
                          qBin64 (OpCode.mul i64) p40 (.imm 8) fun p41 =>
                          qBin64 (OpCode.add i64) (.var ceq) p41 fun p =>
                          qZ32 (.var p32.1) fun p42 =>
                          qBin64 (OpCode.shl i64) p42 (.imm 32) fun p43 =>
                          qZ32 (.var p33.1) fun p44 =>
                          qBin64 (OpCode.or i64) p43 p44 fun p45 =>
                          Expr.store p45 p
                            (qBin64 (OpCode.add i64) (.var p19.1) (.imm 2) fun pn =>
                            Expr.jump JsE.1 (pn, ())))) Blocks.nil)
                      fun Jlo =>
                      qBin32 (OpCode.and i32) p23 (.imm 1) fun p =>
                      qC32 .ne p (.imm 0) fun c =>
                      Expr.jnz c (Expr.jump Jlo.1 (.var neg_a, ())) (Expr.jump Jlo.1 (.var a, ())))
                    Blocks.nil)
                  fun Jhi =>
                  qBin32 (OpCode.and i32) p23 (.imm 1) fun p =>
                  qC32 .ne p (.imm 0) fun c =>
                  Expr.jnz c (Expr.jump Jhi.1 (p24, ())) (Expr.jump Jhi.1 (p23, ())))
                (Expr.jump JsE.1 (.var p19.1, ())))
            (Expr.jump Js.1 (.var p19.1, ()))) .auto)
        (Expr.jump Jk (.var p19.1, ()))) Blocks.nil)
    fun Js5 => Expr.jump Js5.1 (.var u, .var end0, ())

private theorem ceq_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {Jk : Cont [i64]}
    (hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec)
    {F_cur : List (List Nat)} {cv lit : Nat} {cb ceq cap i end0 end1 u m : BitVec 64}
    {aExpr negAExpr a neg_a : BitVec 32} {cb_xs ceq1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm_len : m.toNat ≤ cb_xs.length) (hcb_bd : cb_xs.length < 2 ^ 61)
    (hsort : SortedRange64 cb_xs 0 m.toNat)
    (hcb_ok : ∀ k < m.toNat, CondBinElemOk F_cur cv lit (cb_xs[k]?.getD 0#64))
    (hcap_bd : cap.toNat < 2 ^ 61) (hlen1 : ceq1.length = cap.toNat) (hu1 : u.toNat ≤ cap.toNat)
    (helms1 : ∀ k < u.toNat, CondEqElemOk F_cur cv lit (ceq1[k]?.getD 0#64))
    (hm1 : (array64 cb cb_xs ⋆ array64 ceq ceq1 ⋆ R) m1)
    (hi_end0 : i.toNat ≤ end0.toNat) (hend0_end1 : end0.toNat ≤ end1.toNat)
    (hend1_m : end1.toNat ≤ m.toNat)
    (hend_hi : ∀ x, end0.toNat ≤ x → x < end1.toNat →
      ((cb_xs[x]?.getD 0#64) >>> 32).toNat = neg_a.toNat)
    (hneg_a : neg_a.toNat = litNeg a.toNat)
    (ha_eq : aExpr = a) (hna_eq : negAExpr = neg_a)
    (hJk : ∀ (u' : BitVec 64) (ceq' : List (BitVec 64)) (m' : Mem 64),
      ceq'.length = cap.toNat → u'.toNat ≤ cap.toNat →
      (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceq'[k]?.getD 0#64)) →
      (array64 cb cb_xs ⋆ array64 ceq ceq' ⋆ R) m' → Jk (u', ()) m') :
    wp Γ Q X (ceqLoop2Ast Jk cb ceq cap i end0 end1 u aExpr negAExpr) m1 := by
  subst aExpr
  subst negAExpr
  refine wp_while_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun (u', p, _) => (u', p, ()))
    (fun (_, p, _) => end1.toNat - p.toNat)
    (fun (u', p, ceqp) mp =>
      end0.toNat ≤ p.toNat ∧ p.toNat ≤ end1.toNat ∧ ceqp.length = cap.toNat ∧
      u'.toNat ≤ cap.toNat ∧
      (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceqp[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceqp ⋆ R) mp)
    ?_ ?_
  · intro Jp hJp
    sym =>
      fsteps_nogrp
      ftactic => exact hJp (u, end0, ceq1) m1 ⟨Nat.le_refl _, hend0_end1, hlen1, hu1, helms1, hm1⟩
  · rintro Jp ⟨u', p, ceqp⟩ mp ⟨hep, hpe1, hlp, hup, helmp, hmp⟩ ihp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end1.toNat := by assumption
          have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
          let w1 := cb_xs[p.toNat]'(by omega)
          let b := BitVec.setWidth 32 w1
          let nb := b ^^^ 1#32
          let key := (BitVec.setWidth 64 a <<< 32) ||| BitVec.setWidth 64 nb
          have hw1_ok : CondBinElemOk F_cur cv lit w1 := by
            have := hcb_ok p.toNat (by omega)
            rwa [List.getElem?_eq_getElem (i := p.toNat) (by omega), Option.getD_some] at this
          have ha1 : (w1 >>> 32).toNat = neg_a.toNat := by
            have h := hend_hi p.toNat hep hp_lt
            rwa [List.getElem?_eq_getElem (i := p.toNat) (by omega), Option.getD_some] at h
          have hb1 : (w1 &&& 4294967295#64).toNat = b.toNat := (u64_trunc_toNat w1).symm
          refine wp_join_state (ts := [i64])
            (α := BitVec 64 × List (BitVec 64))
            (fun (u'', _) => (u'', ()))
            (fun (u'', ceqn) mn =>
              ceqn.length = cap.toNat ∧ u''.toNat ≤ cap.toNat ∧
              (∀ k < u''.toNat, CondEqElemOk F_cur cv lit (ceqn[k]?.getD 0#64)) ∧
              (array64 cb cb_xs ⋆ array64 ceq ceqn ⋆ R) mn)
            ?_ ?_
          · rintro _ ⟨u'', ceqn⟩ mn ⟨hln, hun, helmn, hmn⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ihp (u'', p + 1#64, ceqn) mn (by dsimp only; rw [hp1]; omega)
                  ⟨by rw [hp1]; omega, by rw [hp1]; omega, hln, hun, helmn, hmn⟩
          · intro Js_next hJs_next
            refine wp_call_of_spec _ _
              (hBsearch (cb, i, end0, key, ()) mp _ X
                ⟨cb_xs, array64 ceq ceqp ⋆ R, hi_end0, by omega, hcb_bd,
                  sortedRange64_sub hsort hi_end0 (by omega), (by framecalc),
                  fun r hr => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hr_t : r = true := by assumption
                          obtain ⟨idx, hidx_lo, hidx_hi, hidx_eq⟩ := hr.mp hr_t
                          have hw2_ok : CondBinElemOk F_cur cv lit key := by
                            have := hcb_ok idx (by omega)
                            rwa [hidx_eq, Option.getD_some] at this
                          have ⟨hok1, hok2, hok3⟩ := condEq_pair2 hw1_ok hw2_ok ha1 hb1
                            (u64_pack32_hi a nb) (u64_pack32_lo a nb) hneg_a
                          refine wp_join_state (ts := [i64])
                            (α := BitVec 64 × List (BitVec 64))
                            (fun (u'', _) => (u'', ()))
                            (fun (u'', ceqn) mn =>
                              ceqn.length = cap.toNat ∧ u''.toNat ≤ cap.toNat ∧
                              (∀ k < u''.toNat, CondEqElemOk F_cur cv lit (ceqn[k]?.getD 0#64)) ∧
                              (array64 cb cb_xs ⋆ array64 ceq ceqn ⋆ R) mn)
                            (fun _ ⟨u'', ceqn⟩ mn h => by
                              rw [Blocks.get_here]; exact hJs_next (u'', ceqn) mn h)
                            ?_
                          · intro JsE hJsE
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hu2_le : (u' + 2#64).toNat ≤ cap.toNat := by bv_omega
                                  have hu2_nat : (u' + 2#64).toNat = u'.toNat + 2 := by bv_omega
                                  have hu1_nat : (u' + 1#64).toNat = u'.toNat + 1 := by bv_omega
                                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                    (fun lhs => (lhs, ()))
                                    (fun lhs =>
                                      ((b &&& 1#32) ≠ 0#32 ∧ lhs = nb) ∨
                                      ((b &&& 1#32) = 0#32 ∧ lhs = b))
                                    ?_ ?_
                                  · rintro _ lhs hlhs
                                    rw [Blocks.get_here]; dsimp only
                                    refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                      (fun rhs => (rhs, ()))
                                      (fun rhs =>
                                        ((b &&& 1#32) ≠ 0#32 ∧ rhs = neg_a) ∨
                                        ((b &&& 1#32) = 0#32 ∧ rhs = a))
                                      ?_ ?_
                                    · rintro _ rhs hrhs
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hok_pair : CondEqElemOk F_cur cv lit
                                              ((BitVec.setWidth 64 lhs <<< 32) |||
                                                BitVec.setWidth 64 rhs) := by
                                            rcases hlhs with ⟨hne, rfl⟩ | ⟨heq, rfl⟩
                                            · rcases hrhs with ⟨_, rfl⟩ | ⟨he2, _⟩
                                              · exact hok2
                                              · exact absurd he2 hne
                                            · rcases hrhs with ⟨hn2, _⟩ | ⟨_, rfl⟩
                                              · exact absurd heq hn2
                                              · exact hok3
                                          let wA := (BitVec.setWidth 64 a <<< 32) |||
                                            BitVec.setWidth 64 b
                                          let wB := (BitVec.setWidth 64 lhs <<< 32) |||
                                            BitVec.setWidth 64 rhs
                                          let ceq' := (ceqp.set u'.toNat wA).set (u'.toNat + 1) wB
                                          refine hJsE (u' + 2#64, ceq') _
                                            ⟨by simp [ceq', hlp], by rw [hu2_nat]; omega, ?_, ?_⟩
                                          · intro k hk
                                            rw [hu2_nat] at hk
                                            by_cases hk1 : k = u'.toNat + 1
                                            · subst hk1; dsimp only [ceq']
                                              rw [List.getElem?_set_self (by simp [hlp]; omega),
                                                Option.getD_some]
                                              exact hok_pair
                                            · by_cases hk0 : k = u'.toNat
                                              · subst hk0; dsimp only [ceq']
                                                rw [List.getElem?_set_ne (by omega :
                                                    u'.toNat + 1 ≠ u'.toNat),
                                                  List.getElem?_set_self (by omega),
                                                  Option.getD_some]
                                                exact hok1
                                              · dsimp only [ceq']
                                                rw [List.getElem?_set_ne (by omega),
                                                  List.getElem?_set_ne (by omega)]
                                                exact helmp k (by omega)
                                          · dsimp only [ceq']; rw [← hu1_nat]; framecalc
                                    · intro _ _
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inl ⟨by assumption, rfl⟩
                                        · ftactic => exact Or.inr ⟨by assumption, rfl⟩
                                  · intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact Or.inl ⟨by assumption, rfl⟩
                                      · ftactic => exact Or.inr ⟨by assumption, rfl⟩
                              · ftactic => exact hJsE (u', ceqp) mp ⟨hlp, hup, helmp, hmp⟩
                      · ftactic => exact hJs_next (u', ceqp) mp ⟨hlp, hup, helmp, hmp⟩⟩)
      · ftactic => exact hJk u' ceqp mp hlp hup helmp hmp

/-- Canonical WP soundness proof for `kissat_congruence_extract_condeq`. -/
public theorem kissat_congruence_extract_condeq_wp (Γ : Env)
    (hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec)
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec) :
    ∀ a m Q X, congExtractCondeqSpec a m Q X →
      Func.wp Γ kissat_congruence_extract_condeq_body a m Q X := by
  rintro ⟨cb, m, ceq, cap, ⟨⟩⟩ m0 Q X
    ⟨F_cur, cv, lit, cb_xs, ceq0, R, hm_len, hcb_bd, hsort, hcb_ok, hcap_len, hcap_bd, hm0, hQ⟩
  unfold Func.wp kissat_congruence_extract_condeq_body
  refine wp_while_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun (u, i, _) => (u, i, ()))
    (fun (_, i, _) => m.toNat - i.toNat)
    (fun (u, i, ceq1) m1 =>
      i.toNat ≤ m.toNat ∧ ceq1.length = cap.toNat ∧ u.toNat ≤ cap.toNat ∧
      (∀ k < u.toNat, CondEqElemOk F_cur cv lit (ceq1[k]?.getD 0#64)) ∧
      (array64 cb cb_xs ⋆ array64 ceq ceq1 ⋆ R) m1)
    ?_ ?_
  · intro Jw hJw
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJw (0#64, 0#64, ceq0) m0
          ⟨Nat.zero_le _, hcap_len, Nat.zero_le _,
            fun k hk => by rw [show (0#64).toNat = 0 from rfl] at hk; omega, hm0⟩
  ·
      rintro Jw ⟨u, i, ceq1⟩ m1 ⟨him, hlen1, hu1, helms1, hm1⟩ ihw
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < m.toNat := by assumption
            have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
            let a := BitVec.setWidth 32 (cb_xs[i.toNat]'(by omega) >>> 32#64)
            have ha_at : ((cb_xs[i.toNat]?.getD 0#64) >>> 32).toNat = a.toNat := by
              rw [List.getElem?_eq_getElem (i := i.toNat) (by omega), Option.getD_some]
              exact (u64_trunc_shr32 _).symm
            refine wp_join_state (ts := [i64, i64])
              (α := BitVec 64 × BitVec 64 × List (BitVec 64))
              (fun (u', i', _) => (u', i', ()))
              (fun (u', i', ceq2) m2 =>
                i.toNat < i'.toNat ∧ i'.toNat ≤ m.toNat ∧ ceq2.length = cap.toNat ∧
                u'.toNat ≤ cap.toNat ∧
                (∀ k < u'.toNat, CondEqElemOk F_cur cv lit (ceq2[k]?.getD 0#64)) ∧
                (array64 cb cb_xs ⋆ array64 ceq ceq2 ⋆ R) m2)
              ?_ ?_
            · rintro _ ⟨u', i', ceq2⟩ m2 ⟨hi_lt', hi'm, hlen2, hu2, helms2, hm2⟩
              rw [Blocks.get_here]; dsimp only
              exact ihw (u', i', ceq2) m2 (by dsimp only; omega) ⟨hi'm, hlen2, hu2, helms2, hm2⟩
            · intro Jstep hJstep
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_while_state1 (t := i64) (α := BitVec 64) id
                      (fun j => m.toNat - j.toNat)
                      (fun j mj => mj = m1 ∧ i.toNat < j.toNat ∧ j.toNat ≤ m.toNat) ?_ ?_
                    · intro Jskip hJskip
                      sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨rfl, by rw [hi1]; omega, by rw [hi1]; omega⟩
                    · rintro Jskip j mj ⟨hmj, hij, hjm⟩ ihskip
                      subst mj
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hj_lt : j.toNat < m.toNat := by assumption
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            dsimp only [id]; rw [hj1]; omega
                        · ftactic =>
                            have hj_lt : j.toNat < m.toNat := by assumption
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            dsimp only [id]
                            exact ⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega⟩
                        · ftactic =>
                            exact hJstep (u, j, ceq1) m1 ⟨hij, hjm, hlen1, hu1, helms1, hm1⟩
                        · ftactic =>
                            exact hJstep (u, j, ceq1) m1 ⟨hij, hjm, hlen1, hu1, helms1, hm1⟩
                · ftactic =>
                    have ha0 : a &&& 1#32 = 0#32 := by assumption
                    refine wp_while_state1 (t := i64) (α := BitVec 64) id
                      (fun end0 => m.toNat - end0.toNat)
                      (fun end0 mj => mj = m1 ∧ i.toNat < end0.toNat ∧ end0.toNat ≤ m.toNat ∧
                        ∀ x, i.toNat ≤ x → x < end0.toNat →
                          ((cb_xs[x]?.getD 0#64) >>> 32).toNat = a.toNat)
                      ?_ ?_
                    · intro Jend0 hJend0
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨rfl, by rw [hi1]; omega, by rw [hi1]; omega,
                            fun x hx1 hx2 => ?_⟩
                          have hxi : x = i.toNat := by rw [hi1] at hx2; omega
                          subst hxi; exact ha_at
                    · rintro Jend0 end0 mj ⟨hmj, hi_end0, hend0_m, hi_hi⟩ ihend0
                      subst mj
                      rw [Blocks.get_here]; dsimp only
                      refine wp_join0 (fun mj => mj = m1) (fun _ mj hm2 => ?_) ?_
                      · subst mj; rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let neg_a := a ||| 1#32
                            have ha_xor : neg_a = a ^^^ 1#32 := bv32_or1_eq_xor1 a ha0
                            have hneg_a : neg_a.toNat = litNeg a.toNat := by
                              rw [ha_xor]; exact cg_bv32_xor1_eq_litNeg a
                            refine wp_while_state1 (t := i64) (α := BitVec 64) id
                              (fun end1 => m.toNat - end1.toNat)
                              (fun end1 mj => mj = m1 ∧ end0.toNat ≤ end1.toNat ∧
                                end1.toNat ≤ m.toNat ∧
                                ∀ y, end0.toNat ≤ y → y < end1.toNat →
                                  ((cb_xs[y]?.getD 0#64) >>> 32).toNat = neg_a.toNat)
                              ?_ ?_
                            · intro Jend1 hJend1
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨rfl, Nat.le_refl _, hend0_m,
                                    fun y hy1 hy2 => by omega⟩
                            · rintro Jend1 end1 mj ⟨hmj, hend0_end1, hend1_m, hend_hi⟩ ihend1
                              subst mj
                              rw [Blocks.get_here]; dsimp only
                              refine wp_join0 (fun mj => mj = m1) (fun _ mj hm4 => ?_) ?_
                              · subst mj; rw [Blocks.get_here]
                                refine wp_join_state (ts := [i64])
                                  (α := BitVec 64 × List (BitVec 64))
                                  (fun (u', _) => (u', ()))
                                  (fun (u', ceq2) m2 =>
                                    ceq2.length = cap.toNat ∧ u'.toNat ≤ cap.toNat ∧
                                    (∀ k < u'.toNat,
                                      CondEqElemOk F_cur cv lit (ceq2[k]?.getD 0#64)) ∧
                                    (array64 cb cb_xs ⋆ array64 ceq ceq2 ⋆ R) m2)
                                  ?_ ?_
                                · rintro _ ⟨u', ceq2⟩ m2 ⟨hl2, hu2, helms2, hm2⟩
                                  rw [Blocks.get_here]; dsimp only
                                  exact hJstep (u', end1, ceq2) m2
                                    ⟨by omega, hend1_m, hl2, hu2, helms2, hm2⟩
                                · intro Jdone hJdone
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_state (ts := [i64])
                                          (α := BitVec 64 × List (BitVec 64))
                                          (fun (u', _) => (u', ()))
                                          (fun (u', ceq2) m2 =>
                                            ceq2.length = cap.toNat ∧ u'.toNat ≤ cap.toNat ∧
                                            (∀ k < u'.toNat, CondEqElemOk F_cur cv lit
                                              (ceq2[k]?.getD 0#64)) ∧
                                            (array64 cb cb_xs ⋆ array64 ceq ceq2 ⋆ R) m2)
                                          (fun _ ⟨u', ceq2⟩ m2 h => by
                                            rw [Blocks.get_here]; exact hJdone (u', ceq2) m2 h)
                                          ?_
                                        · intro Jk hJk
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ceq_loop1_wp hBsearch hm_len hcb_bd
                                                  hsort hcb_ok hcap_bd hlen1 hu1 helms1
                                                  hm1 (Nat.le_of_lt hi_end0) hend0_end1 hend1_m
                                                  hi_hi hneg_a rfl rfl
                                                  (fun u' ceq' m' h1 h2 h3 h4 =>
                                                    hJk (u', ceq') m' ⟨h1, h2, h3, h4⟩)
                                            · ftactic =>
                                                exact ceq_loop2_wp hBsearch hm_len hcb_bd
                                                  hsort hcb_ok hcap_bd hlen1 hu1 helms1
                                                  hm1 (Nat.le_of_lt hi_end0) hend0_end1 hend1_m
                                                  hend_hi hneg_a rfl rfl
                                                  (fun u' ceq' m' h1 h2 h3 h4 =>
                                                    hJk (u', ceq') m' ⟨h1, h2, h3, h4⟩)
                                    · ftactic =>
                                        exact hJdone (u, ceq1) m1 ⟨hlen1, hu1, helms1, hm1⟩
                              · intro J4 hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hend1_lt : end1.toNat < m.toNat := by assumption
                                      have hend1_1 : (end1 + 1).toNat = end1.toNat + 1 := by
                                        bv_omega
                                      dsimp only [id]; rw [hend1_1]; omega
                                  · ftactic =>
                                      have hend1_lt : end1.toNat < m.toNat := by assumption
                                      have hend1_eq : BitVec.setWidth 32
                                          (cb_xs[end1.toNat]'(by omega) >>> 32#64) = neg_a := by
                                        assumption
                                      have hend1_1 : (end1 + 1).toNat = end1.toNat + 1 := by
                                        bv_omega
                                      dsimp only [id]
                                      refine ⟨rfl, by rw [hend1_1]; omega, by rw [hend1_1]; omega,
                                        fun y hy1 hy2 => ?_⟩
                                      rw [hend1_1] at hy2
                                      by_cases hye : y = end1.toNat
                                      · subst hye
                                        rw [List.getElem?_eq_getElem (i := end1.toNat) (by omega),
                                          Option.getD_some, ← u64_trunc_shr32, hend1_eq]
                                      · exact hend_hi y hy1 (by omega)
                                  · ftactic => rfl
                                  · ftactic => rfl
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hend0_lt : end0.toNat < m.toNat := by assumption
                              have hend0_1 : (end0 + 1).toNat = end0.toNat + 1 := by bv_omega
                              dsimp only [id]; rw [hend0_1]; omega
                          · ftactic =>
                              have hend0_lt : end0.toNat < m.toNat := by assumption
                              have hend0_eq :
                                  BitVec.setWidth 32 (cb_xs[end0.toNat]'(by omega) >>> 32#64) = a :=
                                by assumption
                              have hend0_1 : (end0 + 1).toNat = end0.toNat + 1 := by bv_omega
                              dsimp only [id]
                              refine ⟨rfl, by rw [hend0_1]; omega, by rw [hend0_1]; omega,
                                fun x hx1 hx2 => ?_⟩
                              rw [hend0_1] at hx2
                              by_cases hxe : x = end0.toNat
                              · subst hxe
                                rw [List.getElem?_eq_getElem (i := end0.toNat) (by omega),
                                  Option.getD_some, ← u64_trunc_shr32, hend0_eq]
                              · exact hi_hi x hx1 (by omega)
                          · ftactic => rfl
                          · ftactic => rfl
        · ftactic => exact hQ u ceq1 m1 hlen1 hu1 helms1 hm1
        · ftactic =>
            have hgt1 : ¬ u.toNat ≤ (1#64).toNat := by assumption
            rw [show (1#64).toNat = 1 from rfl] at hgt1
            exact ceq_dedup_wp hSort hcap_bd hlen1 hu1 helms1 hm1 (by omega) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Congruence