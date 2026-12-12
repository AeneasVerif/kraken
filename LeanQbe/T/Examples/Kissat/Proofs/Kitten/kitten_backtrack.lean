/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Bt
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_backtrack` (`Proofs.Kitten.kitten_backtrack`)

Proves `Func.wp Γ kitten_backtrack_body` against `kittenBacktrackSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

@[reducible] private def K1BtMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
              (kittenBtRest E kPtr ks ⋆ R))))))

private theorem k1_bt_hdr_set2 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (8 / 4) x = kittenHdrWords { ks with lvl := x } := rfl

private theorem k1_bt_hdr_set3 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (12 / 4) x = kittenHdrWords { ks with prop := x } := rfl

private theorem k1_bt_hdr_set4 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (16 / 4) x = kittenHdrWords { ks with trl_end := x } := rfl

private theorem k1_bt_hdr_set5 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (20 / 4) x = kittenHdrWords { ks with unass := x } := rfl

private theorem k1_bt_hdr_set9 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (36 / 4) x = kittenHdrWords { ks with qsearch := x } := rfl

private theorem k1_bt_tail_step (L : KittenLayout) {ks st : KittenState}
    (htail : kittenTailEq L ks st) (hnv : st.nv = ks.nv)
    (lit : BitVec 32) (hlit : lit.toNat < 2 * ks.nv.toNat) :
    let v := (lit >>> 1).toNat
    let st' := { st with
      vals := (st.vals.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8
      lvlArr := st.lvlArr.set v 0#32
      rsn := st.rsn.set v 0xFFFFFFFF#32 }
    kittenTailEq L ks st' := by
  have hdiv : (lit >>> 1).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hxor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by simp [BitVec.toNat_xor]
  refine kittenTailEq_trans htail ?_
  refine ⟨rfl, rfl, fun w hw _ => ?_⟩
  rw [hnv] at hw
  have hdiv_x : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hne_v : lit.toNat / 2 ≠ w := by omega
  have hne_l0 : lit.toNat ≠ 2 * w := by omega
  have hne_l1 : lit.toNat ≠ 2 * w + 1 := by omega
  have hne_x0 : lit.toNat ^^^ 1 ≠ 2 * w := by omega
  have hne_x1 : lit.toNat ^^^ 1 ≠ 2 * w + 1 := by omega
  dsimp only; rw [hdiv, hxor]
  refine ⟨List.getElem?_set_ne hne_v, List.getElem?_set_ne hne_v, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [List.getElem?_set_ne hne_x0, List.getElem?_set_ne hne_l0]
  · rw [List.getElem?_set_ne hne_x1, List.getElem?_set_ne hne_l1]

private theorem k1_bt_tail_hdrs (L : KittenLayout) {ks st : KittenState}
    (htail : kittenTailEq L ks st) (te pr lv un qs : BitVec 32) :
    kittenTailEq L ks
      { st with trl_end := te, prop := pr, lvl := lv, unass := un, qsearch := qs } :=
  ⟨htail.1, htail.2.1, fun w hw1 hw2 => htail.2.2 w hw1 hw2⟩

private noncomputable def k1BtWithUnass (st : KittenState) (u : BitVec 32) : KittenState :=
  { st with unass := u }

private theorem k1BtWithUnass_eq (st : KittenState) :
    k1BtWithUnass st st.unass = st := rfl

private theorem k1_bt_finish_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks st : KittenState} {target_lvl te unass : BitVec 32} (best_v : BitVec 32)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hbt : K1BtLoopInv E ks target_lvl te (k1BtWithUnass st unass))
    (htail : kittenTailEq E.cap ks st)
    (hsync : target_lvl = 0#32 ∨ KittenTrailSynced ks)
    (hexit : te = 0#32 ∨ ∃ i < te.toNat, i = te.toNat - 1 ∧
      (st.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat) :
    let ksFin := { st with
      unass := unass
      qsearch := best_v
      trl_end := te
      prop := if te.toNat < st.prop.toNat then te else st.prop
      lvl := target_lvl }
    KittenBacktrackPost E P ks ksFin target_lvl := by
  intro ksFin
  have hbt' := hbt.put_qsearch best_v
  have hexit' : te = 0#32 ∨ ∃ i < te.toNat, i = te.toNat - 1 ∧
      (({ k1BtWithUnass st unass with qsearch := best_v } : KittenState).lvlArr[
        (ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := hexit
  have hfin := k1BtLoopInv_finish hE hinv hmv hbt' hsync hexit'
  rcases hfin with ⟨h1, h2, h3, h4, h5, h6⟩
  have h7 : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat →
      i < ksFin.trl_end.toNat := by
    intro i hi hle
    change i < te.toNat
    rcases Nat.lt_or_ge i te.toNat with hlt | hge
    · exact hlt
    · exfalso; have := hbt.popped_gt i hge hi; omega
  exact ⟨h1, h2, h3, h4, h5, k1_bt_tail_hdrs E.cap htail te _ target_lvl unass best_v, h6, h7⟩

private theorem k1_bt_exit (Γ : Env) (kPtr : BitVec 64) (target_lvl : BitVec 32)
    (Q : Post []) (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : target_lvl = 0#32 ∨ KittenTrailSynced ks)
    (hQ : ∀ ks' m', KittenBacktrackPost E P ks ks' target_lvl →
      (kittenMem E kPtr ks' ⋆ R) m' → Q () m')
    (te best_v _best_st unass : BitVec 32) (st : KittenState) (m' : Mem 64)
    (hsh_st : st.ShapesOk E)
    (hbt : K1BtLoopInv E ks target_lvl te (k1BtWithUnass st unass))
    (htail : kittenTailEq E.cap ks st)
    (hexit : te = 0#32 ∨ ∃ i < te.toNat, i = te.toNat - 1 ∧
      (st.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat)
    (hm' : K1BtMem E kPtr st R m') :
    wp Γ Q X
      (Expr.let_
        { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
        fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
            args := (Arg.var p.fst, Arg.imm 4, ()) }
          fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var kPtr, Arg.var p.fst, ()) }
            fun p =>
            Expr.store (t := i32) (Arg.var unass) (Arg.var p.fst)
              (Expr.let_
                { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.imm 9, ()) }
                fun p =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                    args := (Arg.var p.fst, Arg.imm 4, ()) }
                  fun p =>
                  Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args := (Arg.var kPtr, Arg.var p.fst, ()) }
                    fun p =>
                    Expr.store (t := i32) (Arg.var best_v) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                          fun p =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                              args := (Arg.var kPtr, Arg.var p.fst, ()) }
                            fun p =>
                            Expr.store (t := i32) (Arg.var te) (Arg.var p.fst)
                  (Expr.group
                    (fun _ =>
                      Blocks.cons
                        (fun (_ : Tup Val []) =>
                          Expr.let_
                            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                              args := (Arg.imm 2, ()) }
                            fun p =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                args := (Arg.var p.fst, Arg.imm 4, ()) }
                              fun p =>
                              Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var kPtr, Arg.var p.fst, ()) }
                                fun p =>
                                Expr.store (t := i32) (Arg.var target_lvl) (Arg.var p.fst)
                                  (Expr.ret ()))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) }
                      fun p =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                          args := (Arg.var p.fst, Arg.imm 4, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var kPtr, Arg.var p.fst, ()) }
                          fun p =>
                          Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
                            Expr.let_
                              { sig := [Ty.bits 32, Ty.bits 32],
                                code := OpCode.cmp CmpOp.ult (Ty.bits 32) Ty.bool (by decide),
                                args := (Arg.var te, Arg.var ld, ()) }
                              fun p =>
                              Expr.jnz (Arg.var p.fst)
                                (Expr.let_
                                  { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                    args := (Arg.imm 3, ()) }
                                  fun p =>
                                  Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.mul (Ty.bits 64),
                                      args := (Arg.var p.fst, Arg.imm 4, ()) }
                                    fun p =>
                                    Expr.let_
                                      { sig := [Ty.bits 64, Ty.bits 64],
                                        code := OpCode.add (Ty.bits 64),
                                        args := (Arg.var kPtr, Arg.var p.fst, ()) }
                                      fun p =>
                                      Expr.store (t := i32) (Arg.var te) (Arg.var p.fst)
                                        (Expr.jump Js.fst ()))
                                (Expr.jump Js.fst ()))))) m' := by
  have hkh_st : (kittenHdrWords st).length = 32 := kittenHdrWords_length hsh_st.hdrTail_len
  dsimp only [K1BtMem] at hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i
        _ p5 p5_h _ _
        _ p9 p9_h _ _
        _ p4 p4_h _ hm''
      let stU := { st with unass := unass, qsearch := best_v, trl_end := te }
      have hhdrU :
          (((kittenHdrWords st).set (20 / 4) unass).set (36 / 4) best_v).set (16 / 4) te =
            kittenHdrWords stU := rfl
      rw [p4_h, p9_h, p5_h, hhdrU] at hm''
      let stP := if te.toNat < st.prop.toNat then { stU with prop := te } else stU
      refine wp_join_state0 (α := KittenState)
        (fun s m1 => s = stP ∧ K1BtMem E kPtr s R m1) ?_ ?_
      · intro Jf s0 m1 ⟨hs0, hm1⟩
        rw [hs0] at hm1; clear hm''
        have hkhP : (kittenHdrWords stP).length = 32 := by dsimp only [stP]; split <;> exact hkh_st
        dsimp only [K1BtMem] at hm1
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ p2 p2_h _ hm2
            rw [p2_h, k1_bt_hdr_set2] at hm2
            let ksFin := { st with
              unass := unass
              qsearch := best_v
              trl_end := te
              prop := if te.toNat < st.prop.toNat then te else st.prop
              lvl := target_lvl }
            have heq : { stP with lvl := target_lvl } = ksFin := by
              dsimp only [stP, stU, ksFin]
              by_cases hp : te.toNat < st.prop.toNat <;> simp [hp]
            change K1BtMem E kPtr { stP with lvl := target_lvl } R _ at hm2
            rw [heq] at hm2
            have hpost := k1_bt_finish_post best_v hE hinv hmv hbt htail hsync hexit
            exact hQ ksFin _ hpost (by simp only [kittenMem_eq_bt, sep_assoc]; exact hm2)
      · intro Jf hJf
        have hkhU : (kittenHdrWords stU).length = 32 := kittenHdrWords_length hsh_st.hdrTail_len
        have hpr3 : (kittenHdrWords stU)[12 / 4]'(by omega) = st.prop := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ p3 p3_h _ hm3
              have hp : te.toNat < st.prop.toNat := by
                have hc : te.toNat < (kittenHdrWords stU)[12 / 4].toNat := by assumption
                rw [hpr3] at hc; exact hc
              rw [p3_h, k1_bt_hdr_set3] at hm3
              exact hJf _ _ ⟨by simp [stP, hp], hm3⟩
          · ftactic =>
              have hp : ¬ te.toNat < st.prop.toNat := by
                have hc : ¬ te.toNat < (kittenHdrWords stU)[12 / 4].toNat := by assumption
                rw [hpr3] at hc; exact hc
              exact hJf _ _ ⟨by simp [stP, hp], hm''⟩

private theorem k1_bt_step (Γ : Env) (target_lvl : BitVec 32) (kPtr64 : BitVec 64)
    (Q : Post []) (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsh : ks.ShapesOk E) (hev : 256 ≤ E.effV ∧ E.effV ≤ 8192 ∧ E.effV % 2 = 0)
    (hnv : ks.nv.toNat ≤ E.effV)
    (B : Cont [i32, i32, i32, i32]) (L1 : Cont [i32, i32, i32, i32])
    (te best_v best_st' unass : BitVec 32) (st : KittenState) (m' : Mem 64)
    (hB : ∀ st' : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × KittenState, ∀ m1,
      (st'.2.2.2.2.ShapesOk E ∧
       K1BtLoopInv E ks target_lvl st'.1 (k1BtWithUnass st'.2.2.2.2 st'.2.2.2.1) ∧
       kittenTailEq E.cap ks st'.2.2.2.2 ∧
       (st'.1 = 0#32 ∨ ∃ i < st'.1.toNat, i = st'.1.toNat - 1 ∧
         (st'.2.2.2.2.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
           target_lvl.toNat) ∧
       K1BtMem E kPtr64 st'.2.2.2.2 R m1) → B (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, ()) m1)
    (hL : ∀ st' : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × KittenState, ∀ m1,
      st'.1.toNat < te.toNat →
      (st'.2.2.2.2.ShapesOk E ∧
       K1BtLoopInv E ks target_lvl st'.1 (k1BtWithUnass st'.2.2.2.2 st'.2.2.2.1) ∧
       kittenTailEq E.cap ks st'.2.2.2.2 ∧ K1BtMem E kPtr64 st'.2.2.2.2 R m1) →
      L1 (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, ()) m1)
    (hsh_st : st.ShapesOk E)
    (hbt : K1BtLoopInv E ks target_lvl te (k1BtWithUnass st unass))
    (htail : kittenTailEq E.cap ks st) (hm' : K1BtMem E kPtr64 st R m') :
    wp Γ Q X
      (Expr.let_
        { sig := [Ty.bits 32, Ty.bits 32],
          code := OpCode.cmp CmpOp.ult (Ty.bits 32) Ty.bool (by decide),
          args := (Arg.imm 0, Arg.var te, ()) }
        fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.sub (Ty.bits 32),
              args := (Arg.var te, Arg.imm 1, ()) }
            fun p =>
            Expr.let_
              { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p.fst, ()) }
              fun p =>
            Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.lshr (Ty.bits 32),
                args := (Arg.var ld, Arg.imm 1, ()) }
              fun p =>
            Expr.let_
              { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p_1 =>
            Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                args := (Arg.var p_1.fst, Arg.imm 4, ()) }
              fun p_1 =>
            Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p_1.fst, ()) }
              fun p_1 =>
            Expr.load (Ty.bits 32) (Arg.var p_1.fst) fun ld_1 =>
            Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32],
                code := OpCode.cmp CmpOp.ule (Ty.bits 32) Ty.bool (by decide),
                args := (Arg.var ld_1, Arg.var target_lvl, ()) }
              fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.jump B (Arg.var te, Arg.var best_v, Arg.var best_st', Arg.var unass, ()))
              (Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.sub (Ty.bits 32),
                  args := (Arg.var te, Arg.imm 1, ()) }
                fun p_1 =>
                Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                  fun p_2 =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oVals)),
                      Arg.var p_2.fst, ()) }
                  fun p_2 =>
                Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_3 =>
                Expr.store (t := i8) (Arg.var p_3.fst) (Arg.var p_2.fst)
                  (Expr.let_
                    { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.xor (Ty.bits 32),
                      args := (Arg.var ld, Arg.imm 1, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                        args := (Arg.var p_2.fst, ()) }
                      fun p_2 =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oVals)),
                          Arg.var p_2.fst, ()) }
                      fun p_2 =>
                    Expr.let_
                      { sig := [Ty.bits 32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                      fun p_3 =>
                    Expr.store (t := i8) (Arg.var p_3.fst) (Arg.var p_2.fst)
                      (Expr.let_
                        { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                          args := (Arg.var p.fst, ()) }
                        fun p_2 =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                          args := (Arg.var p_2.fst, Arg.imm 4, ()) }
                        fun p_2 =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oLvl)),
                            Arg.var p_2.fst, ()) }
                        fun p_2 =>
                      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_2.fst)
                        (Expr.let_
                          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, ()) }
                          fun p_2 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                            args := (Arg.var p_2.fst, Arg.imm 4, ()) }
                          fun p_2 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oRsn)),
                              Arg.var p_2.fst, ()) }
                          fun p_2 =>
                        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_2.fst)
                          (Expr.let_
                            { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.add (Ty.bits 32),
                              args := (Arg.var unass, Arg.imm 1, ()) }
                            fun p_2 =>
                            Expr.let_
                              { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                args := (Arg.var p.fst, ()) }
                              fun p_3 =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                args := (Arg.var p_3.fst, Arg.imm 4, ()) }
                              fun p_3 =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var (kPtr64 + BitVec.ofNat 64 (4 * E.oQStamp)),
                                  Arg.var p_3.fst, ()) }
                              fun p_3 =>
                            Expr.load (Ty.bits 32) (Arg.var p_3.fst) fun ld_2 =>
                            Expr.group
                              (fun _ =>
                                Blocks.cons
                                  (fun (p_4 : Tup Val [i32, i32]) =>
                                    Expr.jump L1
                                      (Arg.var p_1.fst, Arg.var p_4.fst, Arg.var p_4.snd.fst,
                                        Arg.var p_2.fst, ()))
                                  Blocks.nil)
                              fun Js =>
                              Expr.let_
                                { sig := [Ty.bits 32, Ty.bits 32],
                                  code := OpCode.cmp CmpOp.ugt (Ty.bits 32) Ty.bool (by decide),
                                  args := (Arg.var ld_2, Arg.var best_st', ()) }
                                fun p_3 =>
                                Expr.jnz (Arg.var p_3.fst)
                                  (Expr.jump Js.fst (Arg.var p.fst, Arg.var ld_2, ()))
                                  (Expr.jump Js.fst (Arg.var best_v, Arg.var best_st', ()))))))))
          (Expr.jump B (Arg.var te, Arg.var best_v, Arg.var best_st', Arg.var unass, ()))) m' := by
  have htrl_st : st.trl = ks.trl := hbt.eqs.trl_eq
  have hnv_st : st.nv = ks.nv := hbt.eqs.nv_eq
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
  have htr_st_len := hsh_st.trl_len
  have hlv_st_len := hsh_st.lvlArr_len
  have hrs_st_len := hsh_st.rsn_len
  have hqs_st_len := hsh_st.qstampArr_len
  have hvl_st_len := hsh_st.vals_len
  dsimp only [K1BtMem] at hm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpos : 0 < te.toNat := by
          have hc : (0#32 : BitVec 32).toNat < te.toNat := by assumption
          simpa using hc
        have hte1_lt : te.toNat - 1 < ks.trl_end.toNat := by have := hbt.te_le; omega
        have hte_sub : (te - 1#32).toNat = te.toNat - 1 := by
          have hle : (1#32 : BitVec 32) ≤ te := by change 1 ≤ te.toNat; omega
          rw [BitVec.toNat_sub_of_le hle]; rfl
        have hte1_len : (te - 1#32).toNat < E.effV := by have := hinv.assign.trl_end_le; omega
        have hte1_st : (te - 1#32).toNat < st.trl.length := by rw [htr_st_len]; exact hte1_len
        let lit := ks.trl[te.toNat - 1]'(by omega)
        have hlit_lt : lit.toNat < 2 * ks.nv.toNat := by
          have hm1 := kitten_mem_trailLits_of_lt hte1_lt htrl_len
          rw [List.getElem?_eq_getElem (by omega : te.toNat - 1 < ks.trl.length),
            Option.getD_some] at hm1
          exact hinv.assign.trl_lt lit.toNat hm1
        have hlit_eq : st.trl[(te - 1#32).toNat]'hte1_st = lit := by
          simp only [lit, hte_sub, htrl_st]
        have hv_eq : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit_lt).1
        have hv_st_len : (st.trl[(te - 1#32).toNat]'hte1_st >>> (1 : Nat)).toNat < E.effV := by
          rw [hlit_eq, hv_eq]; omega
        have hv_lvl_len :
            (st.trl[(te - 1#32).toNat]'hte1_st >>> (1 : Nat)).toNat < st.lvlArr.length := by
          rw [hlv_st_len]; exact hv_st_len
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine hB (te, best_v, best_st', unass, st) _ ⟨hsh_st, hbt, htail,
                Or.inr ⟨te.toNat - 1, Nat.sub_lt hpos Nat.one_pos, rfl, ?_⟩, hm'⟩
              have hc : (st.lvlArr[(st.trl[(te - 1#32).toNat]'hte1_st >>>
                  (1 : Nat)).toNat]'hv_lvl_len).toNat ≤ target_lvl.toNat := by assumption
              have hhc : (st.lvlArr[(st.trl[(te - 1#32).toNat]'hte1_st >>>
                  (1 : Nat)).toNat]?.getD 0#32).toNat ≤ target_lvl.toNat := by
                rw [List.getElem?_eq_getElem hv_lvl_len, Option.getD_some]; exact hc
              rw [hlit_eq, hv_eq] at hhc
              rwa [List.getElem?_eq_getElem (by omega : te.toNat - 1 < ks.trl.length),
                Option.getD_some]
          · ftactic =>
              have hpop : target_lvl.toNat <
                  (st.lvlArr[(ks.trl[te.toNat - 1]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                have hc : ¬ (st.lvlArr[(st.trl[(te - 1#32).toNat]'hte1_st >>>
                    (1 : Nat)).toNat]'hv_lvl_len).toNat ≤ target_lvl.toNat := by assumption
                have hhc : ¬ (st.lvlArr[(st.trl[(te - 1#32).toNat]'hte1_st >>>
                    (1 : Nat)).toNat]?.getD 0#32).toNat ≤ target_lvl.toNat := by
                  rw [List.getElem?_eq_getElem hv_lvl_len, Option.getD_some]; exact hc
                rw [hlit_eq, hv_eq] at hhc
                rw [List.getElem?_eq_getElem (by omega : te.toNat - 1 < ks.trl.length),
                  Option.getD_some]
                exact Nat.lt_of_not_le hhc
              have hlit_lt2 : st.trl[(te - 1#32).toNat].toNat < 2 * E.effV := by
                rw [hlit_eq]; omega
              have hnlit_lt2 : (st.trl[(te - 1#32).toNat] ^^^ (1 : BitVec 32)).toNat <
                  2 * E.effV := by
                have hx := (k1_bv32_xor1_lt hlit_lt).2
                rw [hlit_eq]; exact Nat.lt_of_lt_of_le hx (by omega)
              have hstep := k1BtLoopInv_step hE hinv hmv hbt hpos hpop
              have htail_step := k1_bt_tail_step E.cap htail hnv_st lit hlit_lt
              have hl0_eq : ks.trl[te.toNat - 1]?.getD 0#32 = lit := by
                rw [List.getElem?_eq_getElem (by omega : te.toNat - 1 < ks.trl.length),
                  Option.getD_some]
              rw [hl0_eq] at hstep
              let st1 := { st with
                vals := (st.vals.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8
                lvlArr := st.lvlArr.set (lit >>> 1).toNat 0#32
                rsn := st.rsn.set (lit >>> 1).toNat 0xFFFFFFFF#32 }
              have hsh1 : st1.ShapesOk E :=
                { hsh_st with
                  vals_len := by simp [st1, hvl_st_len]
                  lvlArr_len := by simp [st1, hlv_st_len]
                  rsn_len := by simp [st1, hrs_st_len] }
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i
                    _ pval0 pval0_h _ _
                    _ pval1 pval1_h _ _
                    _ plvl plvl_h _ _
                    _ prsn prsn_h _ hm1
                  rw [prsn_h, plvl_h, pval1_h, pval0_h] at hm1
                  simp only [hlit_eq] at hm1 ⊢
                  refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                    (fun x => (x.1, x.2, ()))
                    (fun _ m1 => K1BtMem E kPtr64 st1 R m1) ?_ ?_
                  · rintro Jj ⟨bv, bs⟩ m1 hm1'
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hL (te - 1#32, bv, bs, unass + 1#32, st1) _
                          (by dsimp only; omega) ⟨hsh1, hstep.1, htail_step, hm1'⟩
                  · intro Jj hJj
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJj (lit >>> 1, st.qstampArr[(lit >>> 1).toNat]) _ hm1
                      · ftactic => exact hJj (best_v, best_st') _ hm1
    · ftactic =>
        have hte_z : te = 0#32 := by
          have hc : ¬ (0#32 : BitVec 32).toNat < te.toNat := by assumption
          exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos (by simpa using hc))
        exact hB (te, best_v, best_st', unass, st) _ ⟨hsh_st, hbt, htail, Or.inl hte_z, hm'⟩

/-- FrameCalc `Func.wp` proof for `kitten_backtrack`. -/
public theorem kitten_backtrack_wp (Γ : Env) :
    ∀ args m Q X, kittenBacktrackSpec args m Q X →
      Func.wp Γ kitten_backtrack_body args m Q X := by
  rintro ⟨kPtr, target_lvl, ⟨⟩⟩ m Q X ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync⟩, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h0 : (kittenHdrWords ks)[0] = ks.nv := rfl
  have h3 : (kittenHdrWords ks)[12 / 4]'(by omega) = ks.prop := rfl
  have h4 : (kittenHdrWords ks)[16 / 4]'(by omega) = ks.trl_end := rfl
  have h5 : (kittenHdrWords ks)[20 / 4]'(by omega) = ks.unass := rfl
  have h9 : (kittenHdrWords ks)[36 / 4]'(by omega) = ks.qsearch := rfl
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have hqs_len := hsh.qstampArr_len
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rs := k1_ptr_rsn kPtr hE
  have hptr_qs := k1_ptr_qstamp kPtr hE
  have hptr_tr := k1_ptr_trl kPtr hE
  have hptr_vl := k1_ptr_vals kPtr hE
  unfold Func.wp kitten_backtrack_body
  simp only [kittenMem_eq_bt, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hte0 : ks.trl_end = 0#32 := by
          have hc : (kittenHdrWords ks)[16 / 4] = 0#32 := by assumption
          rw [h4] at hc; exact hc
        let stProp := if (0 : Nat) < ks.prop.toNat then { ks with prop := 0#32 } else ks
        refine wp_join_state0 (α := KittenState)
          (fun st m' => st = stProp ∧ K1BtMem E kPtr st R m') ?_ ?_
        · intro Jf st0 m0 ⟨hst0, hm0⟩
          rw [hst0] at hm0; clear hm
          have hkh0 : (kittenHdrWords stProp).length = 32 := by
            dsimp only [stProp]; split <;> exact hkh
          dsimp only [K1BtMem] at hm0
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ p2 p2_h _ hm'
              rw [p2_h, k1_bt_hdr_set2] at hm'
              have hfin := k1BtLoopInv_finish hE hinv hmv (k1BtLoopInv_init hE hinv hmv) hsync
                (Or.inl hte0)
              let ksEx := { ks with
                trl_end := ks.trl_end
                prop := if ks.trl_end.toNat < ks.prop.toNat then ks.trl_end else ks.prop
                lvl := target_lvl }
              have heq : { stProp with lvl := target_lvl } = ksEx := by
                dsimp only [stProp, ksEx]; rw [hte0]
                by_cases hp : (0 : Nat) < ks.prop.toNat <;> simp [hp, hte0]
              change K1BtMem E kPtr { stProp with lvl := target_lvl } R _ at hm'
              rw [heq] at hm'
              have htail_fin : kittenTailEq E.cap ks ksEx :=
                k1_bt_tail_hdrs E.cap (kittenTailEq_refl E.cap ks) _ _ _ _ _
              rcases hfin with ⟨h1, h2, h3, h4, h5, h6⟩
              have h7 : ∀ i < ks.trl_end.toNat,
                  (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                    target_lvl.toNat →
                  i < ksEx.trl_end.toNat := fun i hi _ => by rw [hte0] at hi; simp at hi
              exact hQ ksEx _ ⟨h1, h2, h3, h4, h5, htail_fin, h6, h7⟩
                (by simp only [kittenMem_eq_bt, sep_assoc]; exact hm')
        · intro Jf hJf
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ p3 p3_h _ hm'
                have hp : (0 : Nat) < ks.prop.toNat := by
                  have hc : (0#32 : BitVec 32).toNat < (kittenHdrWords ks)[12 / 4].toNat := by
                    assumption
                  rw [h3] at hc; simpa using hc
                rw [p3_h, k1_bt_hdr_set3] at hm'
                exact hJf _ _ ⟨by simp [stProp, hp], hm'⟩
            · ftactic =>
                have hp : ¬ (0 : Nat) < ks.prop.toNat := by
                  have hc : ¬ (0#32 : BitVec 32).toNat < (kittenHdrWords ks)[12 / 4].toNat := by
                    assumption
                  rw [h3] at hc; simpa using hc
                exact hJf _ _ ⟨by simp [stProp, hp], hm⟩
    · ftactic =>
        rw [h21, hptr_lv, hptr_rs, hptr_qs, hptr_tr, hptr_vl]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state1 (fun st : BitVec 32 => st)
              (fun _ m' => K1BtMem E kPtr ks R m') ?_ ?_
            · intro J0 best_st m0 hm0
              clear hm
              dsimp only [K1BtMem] at hm0
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_break_state
                    (β := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × KittenState)
                    (fun bst => (bst.1, bst.2.1, bst.2.2.1, bst.2.2.2.1, ()))
                    (fun bst m' =>
                      bst.2.2.2.2.ShapesOk E ∧
                      K1BtLoopInv E ks target_lvl bst.1
                        (k1BtWithUnass bst.2.2.2.2 bst.2.2.2.1) ∧
                      kittenTailEq E.cap ks bst.2.2.2.2 ∧
                      (bst.1 = 0#32 ∨ ∃ i < bst.1.toNat, i = bst.1.toNat - 1 ∧
                        (bst.2.2.2.2.lvlArr[
                          (ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                          target_lvl.toNat) ∧
                      K1BtMem E kPtr bst.2.2.2.2 R m')
                    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × KittenState)
                    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())) (fun st => st.1.toNat)
                    (fun st m' =>
                      st.2.2.2.2.ShapesOk E ∧
                      K1BtLoopInv E ks target_lvl st.1
                        (k1BtWithUnass st.2.2.2.2 st.2.2.2.1) ∧
                      kittenTailEq E.cap ks st.2.2.2.2 ∧
                      K1BtMem E kPtr st.2.2.2.2 R m')
                    ?_ ?_ ?_
                  · rintro B ⟨te, best_v, _best_st, unass, st⟩ m' ⟨hsh_st, hbt, htail, hexit, hm'⟩
                    dsimp only at hsh_st hbt htail hexit hm'
                    exact k1_bt_exit Γ kPtr target_lvl Q X E P ks R hE hinv hmv hsync hQ te
                      best_v _best_st unass st m' hsh_st hbt htail hexit hm'
                  · rintro B L1 ⟨te, best_v, best_st', unass, st⟩ m' hB hL
                      ⟨hsh_st, hbt, htail, hm'⟩
                    rw [Blocks.get_here]
                    dsimp only at hsh_st hbt htail hm' hB hL ⊢
                    exact k1_bt_step Γ target_lvl kPtr Q X E P ks R hE hinv hmv hsh hev hnv B
                      L1 te best_v best_st' unass st m' hB hL hsh_st hbt htail hm'
                  · intro B L1 hB hL
                    exact wp_jump_state
                      (proj := fun st : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                          KittenState =>
                        (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
                      (ks.trl_end, ks.qsearch, best_st, ks.unass, ks) rfl
                      (hL (ks.trl_end, ks.qsearch, best_st, ks.unass, ks) m0
                        ⟨hsh, k1BtWithUnass_eq ks ▸ k1BtLoopInv_init hE hinv hmv,
                          kittenTailEq_refl E.cap ks, hm0⟩)
            · intro J0 hJ0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hqs_lt : (kittenHdrWords ks)[36 / 4].toNat < ks.qstampArr.length := by
                      have hc : (kittenHdrWords ks)[36 / 4].toNat <
                          (kittenHdrWords ks)[0 / 4].toNat := by assumption
                      change ks.qsearch.toNat < ks.nv.toNat at hc
                      rw [hqs_len]; change ks.qsearch.toNat < E.effV; omega
                    sym =>
                      fsteps_nogrp
                      ftactic => exact hm
                · ftactic => exact hm

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
