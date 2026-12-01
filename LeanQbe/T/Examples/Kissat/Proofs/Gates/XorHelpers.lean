/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_xor_gate_pattern
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Kissat Gates XOR Proof Helpers (`Proofs.Gates.XorHelpers`)

Shared FrameCalc sub-expressions, invariants, mask-bit lemmas, and inner loop WP proofs
(`m7_xor_clean_lm_wp`, `m7_setMaskBit_wp`, `m7_xor_commit_wp`, `m7_xor_neg_scan_wp`) for
`kissat_find_xor_gate` (`set_option framecalc.check true`, `0` `FullMem`, `0` `Proof.*`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

@[expose] public def XorMaskEntriesOk (scr : List (BitVec 32)) (base lim : Nat)
    (mask : BitVec 32) : Prop :=
  mask.toNat < 65536 ∧
  ∀ t < 16, (mask &&& (1#32 <<< t)) ≠ 0#32 → (scr[base + t]?.getD 0#32).toNat < lim

@[expose] public def XorCollectInv (hp : BitVec 64) (h : FullHdr) (ar : List (BitVec 32))
    (vals lm0 : List (BitVec 8)) (scr0 : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop)
    (sz k ci : BitVec 32) (mc : Mem 64) : Prop :=
  ∃ (lmc : List (BitVec 8)) (scrc : List (BitVec 32)),
    ci.toNat ≤ sz.toNat ∧ k.toNat ≤ 4 ∧
    lmc.length = lm0.length ∧ ScrFrame scr0 scrc 1024 1096 ∧
    (∀ j < k.toNat, (scrc[1092 + j]?.getD 0#32).toNat < 2 * nv) ∧
    (∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
      ∃ j < k.toNat,
        y = (scrc[1092 + j]?.getD 0#32).toNat ∨
        y = ((scrc[1092 + j]?.getD 0#32) ^^^ 1#32).toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc

@[expose] public def m7SetMaskBitExpr (pScr : BitVec 64) (base idx : BitVec 32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var idx, Arg.imm 5, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i32, (Arg.imm base, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_1 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_1.fst, Arg.imm 4, ())⟩ fun p_2 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_2.fst, ())⟩ fun p_3 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var idx, Arg.imm 31, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (Arg.var p.fst) (Arg.var p_3.fst) k

@[expose] public def m7XorLmClearExpr (pScr pLm : BitVec 64) (k : BitVec 32)
    (after : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]])
    (fun lbls =>
      Blocks.cons (fun c_idx =>
        Expr.let_ ⟨OpCode.ult i32, (Arg.var c_idx.fst, Arg.var k, ())⟩ fun b =>
        Expr.jnz (Arg.var b.fst)
          (Expr.let_ ⟨OpCode.add i32, (Arg.imm 1092, Arg.var c_idx.fst, ())⟩ fun p0 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p0.fst, ())⟩ fun p1 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p1.fst, Arg.imm 4, ())⟩ fun p2 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p2.fst, ())⟩ fun p3 =>
           Expr.load i32 (Arg.var p3.fst) fun l =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var l, ())⟩ fun q0 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var q0.fst, ())⟩ fun q1 =>
           Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm (t := i32) 0, ())⟩ fun z0 =>
           Expr.store (Arg.var z0.fst) (Arg.var q1.fst) (
           Expr.let_ ⟨OpCode.xor i32, (Arg.var l, Arg.imm 1, ())⟩ fun lx =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lx.fst, ())⟩ fun r0 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var r0.fst, ())⟩ fun r1 =>
           Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm (t := i32) 0, ())⟩ fun z1 =>
           Expr.store (Arg.var z1.fst) (Arg.var r1.fst) (
           Expr.let_ ⟨OpCode.add i32, (Arg.var c_idx.fst, Arg.imm 1, ())⟩ fun nx =>
           Expr.jump lbls.1 (Arg.var nx.fst, ()))))
          after)
        Blocks.nil)
    (fun lbls => Expr.jump lbls.1 (Arg.imm (t := i32) 0, ()))

@[expose] public def m7XorCommitExpr (pScr : BitVec 64) (k fullPmask fullNmask : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var k, ())⟩ fun need =>
  Expr.group (sig := [[i32]])
    (fun lbl69 =>
      Blocks.cons (fun p =>
        Expr.let_ ⟨OpCode.ult i32, (Arg.var p.fst, Arg.var need.fst, ())⟩ fun cond =>
        Expr.jnz (Arg.var cond.fst)
          (Expr.group (sig := [[]])
            (fun _lbl72 =>
              Blocks.cons (fun _ =>
                Expr.group (sig := [[]])
                  (fun _lbl73 =>
                    Blocks.cons (fun _ =>
                      Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun np =>
                      Expr.jump lbl69.1 (Arg.var np.fst, ())) Blocks.nil)
                  (fun lbl73 =>
                    Expr.let_ ⟨OpCode.lshr i32, (Arg.var fullNmask, Arg.var p.fst, ())⟩ fun s =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var s.fst, Arg.imm 1, ())⟩ fun b =>
                    Expr.let_ ⟨OpCode.ne i32, (Arg.var b.fst, Arg.imm 0, ())⟩ fun c0 =>
                    Expr.jnz (Arg.var c0.fst)
                      (Expr.let_ ⟨OpCode.add i32, (Arg.imm 1076, Arg.var p.fst, ())⟩ fun a0 =>
                       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var a0.fst, ())⟩ fun a1 =>
                       Expr.let_ ⟨OpCode.mul i64, (Arg.var a1.fst, Arg.imm 4, ())⟩ fun a2 =>
                       Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var a2.fst, ())⟩ fun a3 =>
                       Expr.load i32 (Arg.var a3.fst) fun idx =>
                       m7SetMaskBitExpr pScr 1040#32 idx (Expr.jump lbl73.1 ()))
                      (Expr.jump lbl73.1 ()))) Blocks.nil)
            (fun lbl72 =>
              Expr.let_ ⟨OpCode.lshr i32, (Arg.var fullPmask, Arg.var p.fst, ())⟩ fun s =>
              Expr.let_ ⟨OpCode.and i32, (Arg.var s.fst, Arg.imm 1, ())⟩ fun b =>
              Expr.let_ ⟨OpCode.ne i32, (Arg.var b.fst, Arg.imm 0, ())⟩ fun c0 =>
              Expr.jnz (Arg.var c0.fst)
                (Expr.let_ ⟨OpCode.add i32, (Arg.imm 1060, Arg.var p.fst, ())⟩ fun a0 =>
                 Expr.let_ ⟨OpCode.zext 32 64, (Arg.var a0.fst, ())⟩ fun a1 =>
                 Expr.let_ ⟨OpCode.mul i64, (Arg.var a1.fst, Arg.imm 4, ())⟩ fun a2 =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var a2.fst, ())⟩ fun a3 =>
                 Expr.load i32 (Arg.var a3.fst) fun idx =>
                 m7SetMaskBitExpr pScr 1024#32 idx (Expr.jump lbl72.1 ()))
                (Expr.jump lbl72.1 ())))
          (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 1056, ())⟩ fun w0 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var w0.fst, Arg.imm 4, ())⟩ fun w1 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var w1.fst, ())⟩ fun w2 =>
           Expr.store (Arg.imm (t := i32) 1) (Arg.var w2.fst) (
           Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 1057, ())⟩ fun y0 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var y0.fst, Arg.imm 4, ())⟩ fun y1 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var y1.fst, ())⟩ fun y2 =>
           Expr.store (Arg.imm (t := i32) 0) (Arg.var y2.fst) (
           Expr.ret (Arg.imm (t := .bool) true, ())))))
        Blocks.nil)
    (fun lbl69 => Expr.jump lbl69.1 (Arg.imm (t := i32) 0, ()))

@[expose] public def m7XorNegScanExpr (hp pScr : Val i64) (nn nl k otgt : Val i32)
    (onDone : Val i32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js7 =>
      Blocks.cons
        (fun p41 =>
          Expr.let_ ⟨OpCode.ult i32, (Arg.var p41.snd.fst, Arg.var nn, ())⟩ fun p42 =>
          Expr.jnz (Arg.var p42.fst)
            (Expr.let_ ⟨OpCode.ne i32, (Arg.var p41.fst, Arg.var otgt, ())⟩ fun p43 =>
             Expr.jnz (Arg.var p43.fst)
               (Expr.let_ ⟨OpCode.add i32, (Arg.imm 512, Arg.var p41.snd.fst, ())⟩ fun p44 =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p44.fst, ())⟩ fun p45 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p45.fst, Arg.imm 4, ())⟩ fun p46 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p46.fst, ())⟩ fun p47 =>
                Expr.load i32 (Arg.var p47.fst) fun ld =>
                Expr.group (sig := [[i32]])
                  (fun _JsNext =>
                    Blocks.cons
                      (fun pNext =>
                        Expr.let_ ⟨OpCode.add i32, (Arg.var p41.snd.fst, Arg.imm 1, ())⟩ fun p48 =>
                        Expr.jump Js7.fst (Arg.var pNext.fst, Arg.var p48.fst, ()))
                      Blocks.nil)
                  (fun Js =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p48 =>
                    Expr.let_ ⟨OpCode.eq i32, (Arg.var p48.fst, Arg.imm 0, ())⟩ fun p49 =>
                    Expr.jnz (Arg.var p49.fst)
                      (Expr.call
                        "kissat_xor_gate_pattern" (as := [i64, i32, i32, i32]) (bs := [i32])
                        (Arg.var hp, Arg.var nl, Arg.var ld, Arg.var k, ())
                        fun pat =>
                        Expr.group (sig := [[i32]])
                          (fun _Js8 =>
                            Blocks.cons
                              (fun px => Expr.jump Js.fst (Arg.var px.fst, ()))
                              Blocks.nil)
                          (fun JsJoin =>
                            Expr.let_ ⟨OpCode.ult i32, (Arg.var pat.fst, Arg.imm 16, ())⟩
                              fun p50 =>
                            Expr.jnz (Arg.var p50.fst)
                              (Expr.let_ ⟨OpCode.lshr i32, (Arg.var otgt, Arg.var pat.fst, ())⟩
                                fun p51 =>
                               Expr.let_ ⟨OpCode.and i32, (Arg.var p51.fst, Arg.imm 1, ())⟩
                                 fun p52 =>
                               Expr.let_ ⟨OpCode.ne i32, (Arg.var p52.fst, Arg.imm 0, ())⟩
                                 fun p53 =>
                               Expr.jnz (Arg.var p53.fst)
                                 (Expr.let_ ⟨OpCode.lshr i32,
                                     (Arg.var p41.fst, Arg.var pat.fst, ())⟩ fun p54 =>
                                  Expr.let_ ⟨OpCode.and i32, (Arg.var p54.fst, Arg.imm 1, ())⟩
                                    fun p55 =>
                                  Expr.let_ ⟨OpCode.eq i32, (Arg.var p55.fst, Arg.imm 0, ())⟩
                                    fun p56 =>
                                  Expr.jnz (Arg.var p56.fst)
                                    (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var pat.fst, ())⟩
                                      fun p57 =>
                                     Expr.let_ ⟨OpCode.or i32,
                                         (Arg.var p41.fst, Arg.var p57.fst, ())⟩ fun p58 =>
                                     Expr.let_ ⟨OpCode.add i32,
                                         (Arg.imm 1076, Arg.var pat.fst, ())⟩ fun q0 =>
                                     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var q0.fst, ())⟩ fun q1 =>
                                     Expr.let_ ⟨OpCode.mul i64, (Arg.var q1.fst, Arg.imm 4, ())⟩
                                       fun q2 =>
                                     Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var q2.fst, ())⟩
                                       fun q3 =>
                                     Expr.store (Arg.var p41.snd.fst) (Arg.var q3.fst)
                                       (Expr.jump JsJoin.fst (Arg.var p58.fst, ())))
                                    (Expr.jump JsJoin.fst (Arg.var p41.fst, ())))
                                 (Expr.jump JsJoin.fst (Arg.var p41.fst, ())))
                              (Expr.jump JsJoin.fst (Arg.var p41.fst, ()))))
                      (Expr.jump Js.fst (Arg.var p41.fst, ()))))
               (onDone p41.fst))
            (onDone p41.fst))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, Arg.imm (t := i32) 0, ()))

public theorem m7_shl16_toNat {p : BitVec 32} (hp : p.toNat < 16) :
    (1#32 <<< p).toNat = 2 ^ p.toNat := by
  change (1#32 <<< p.toNat).toNat = 2 ^ p.toNat
  rw [BitVec.toNat_shiftLeft, show (1#32).toNat = 1 from rfl, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.pow_lt_pow_right (by omega) hp) (by omega))

public theorem xorMaskEntriesOk_init {scr : List (BitVec 32)} {base lim : Nat}
    (hlen : base + 16 ≤ scr.length) {idx : BitVec 32} (hidx : idx.toNat < lim) :
    XorMaskEntriesOk (scr.set base idx) base lim 1#32 := by
  refine ⟨by decide, fun t ht hbit => ?_⟩
  have ht0 : t = 0 := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rfl
    · exfalso; apply hbit
      apply BitVec.eq_of_getLsbD_eq; intro k
      by_cases hk : k = 0 <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] <;> omega
  subst ht0
  rw [show base + 0 = base from Nat.add_zero _, List.getElem?_set_self (by omega),
    Option.getD_some]
  exact hidx

public theorem xorMaskEntriesOk_zero (scr : List (BitVec 32)) (base lim : Nat) :
    XorMaskEntriesOk scr base lim 0#32 :=
  ⟨by decide, fun _ _ h => by simp at h⟩

public theorem xorMaskEntriesOk_set {scr : List (BitVec 32)} {base lim : Nat}
    {mask pat j : BitVec 32} (hm : XorMaskEntriesOk scr base lim mask)
    (hlen : base + 16 ≤ scr.length) (hpat : pat.toNat < 16) (hj : j.toNat < lim) :
    XorMaskEntriesOk (scr.set (base + pat.toNat) j) base lim (mask ||| (1#32 <<< pat)) := by
  have hshl := m7_shl16_toNat hpat
  have hshl_lt : (1#32 <<< pat).toNat < 2 ^ 16 := by
    rw [hshl]; exact Nat.pow_lt_pow_right (by omega) hpat
  refine ⟨?_, fun t ht hbit => ?_⟩
  · rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow hm.1 hshl_lt
  · by_cases htp : t = pat.toNat
    · subst htp
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact hj
    · rw [List.getElem?_set_ne (by omega)]
      refine hm.2 t ht fun h0 => hbit ?_
      have hmk : mask.getLsbD t = false := by
        have := congrArg (fun x => x.getLsbD t) h0
        simpa [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show t < 32 by omega] using this
      have hpk : (1#32 <<< pat).getLsbD t = false := by
        change (1#32 <<< pat.toNat).getLsbD t = false
        simp [BitVec.getLsbD_shiftLeft]; intro _ _ _; omega
      apply BitVec.eq_of_getLsbD_eq; intro k
      by_cases hk : k = t
      · rw [hk]; simp [BitVec.getLsbD_and, BitVec.getLsbD_or, hmk]; intro _ _ _; omega
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]; intro _ _; omega

public theorem m7_setMaskBit_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm : List (BitVec 8)) (scr : List (BitVec 32))
    (R : Mem 64 → Prop) (base idx : BitVec 32) (m : Mem 64)
    (Q : Post [.bool]) (X : XPost) (k : Expr Val Cont [.bool])
    (h1056 : 1056 ≤ scr.length)
    (hbase : base.toNat = 1024 ∨ base.toNat = 1040) (hidx : idx.toNat < 512)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1056 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (m7SetMaskBitExpr h.scratch_buf base idx k) m := by
  have hmi := m7_mask_idx_lo base idx hbase hidx
  unfold m7SetMaskBitExpr
  sym =>
    fsteps_nogrp
    ftactic => (
      refine hk _ _ ?_ (by simp only [sep_assoc]; assumption)
      subst_vars
      exact scrFrame_set (by omega) (by omega))

public theorem m7_xor_clean_lm_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 lm : List (BitVec 8)) (scr : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop) (k : BitVec 32) (m : Mem 64)
    (Q : Post [.bool]) (X : XPost) (after : Expr Val Cont [.bool])
    (hlm0 : 2 * nv ≤ lm0.length) (hlm : lm.length = lm0.length)
    (h1096 : 1096 ≤ scr.length) (hk4 : k.toNat ≤ 4)
    (hrec : ∀ j < k.toNat, (scr[1092 + j]?.getD 0#32).toNat < 2 * nv)
    (hnz : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 →
      ∃ j < k.toNat, y = (scr[1092 + j]?.getD 0#32).toNat ∨
        y = ((scr[1092 + j]?.getD 0#32) ^^^ 1#32).toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hafter : ∀ (lm' : List (BitVec 8)) (m' : Mem 64),
      lm'.length = lm0.length → LitMarkClear lm' →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m' →
      wp Γ Q X after m') :
    wp Γ Q X (m7XorLmClearExpr h.scratch_buf h.lit_mark k after) m := by
  unfold m7XorLmClearExpr
  refine wp_loop_group (ts := [i32])
    (fun rem (ci, ()) mc => ∃ lmc : List (BitVec 8),
      lmc.length = lm0.length ∧ ci.toNat ≤ k.toNat ∧ rem = k.toNat - ci.toNat ∧
      (∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
        ∃ j, ci.toNat ≤ j ∧ j < k.toNat ∧
          (y = (scr[1092 + j]?.getD 0#32).toNat ∨
            y = ((scr[1092 + j]?.getD 0#32) ^^^ 1#32).toNat)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr ⋆ R) mc)
    ?_ ?_
  · rintro L rem ⟨ci, ⟨⟩⟩ mc hL ⟨lmc, hlmc, hci_le, rfl, hnz_c, hmc⟩
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hci_lt : ci.toNat < k.toNat := by assumption
          have h1092_eq : (1092#32 + ci).toNat = 1092 + ci.toNat := by
            rw [BitVec.toNat_add, show (1092#32 : BitVec 32).toNat = 1092 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1092_sc : (1092#32 + ci).toNat < scr.length := by omega
          let l := scr[(1092#32 + ci).toNat]'h1092_sc
          have hl_orig : l = scr[1092 + ci.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact getElem_congr h1092_eq h1092_sc (by omega)
          have hl_lt : l.toNat < 2 * nv := by rw [hl_orig]; exact hrec ci.toNat hci_lt
          have hl1_lt : (l ^^^ 1#32).toNat < 2 * nv := xor1_lt l hl_lt
          have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          dsimp only [l] at hl_lt hl1_lt
          sym =>
            fsteps
            ftactic => (
              refine hL (k.toNat - (ci + 1#32).toNat) (ci + 1#32, ()) _ (by omega)
                ⟨_, ?_, by omega, rfl, ?_, by simp only [sep_assoc]; assumption⟩
              · subst_vars; simp [hlmc]
              · subst_vars
                refine lm_clear2_step (by omega) (by omega) (fun y hy hy_nz => ?_)
                obtain ⟨j, hj_ge, hj_lt, hy_eq⟩ := hnz_c y hy hy_nz
                by_cases hjeq : j = ci.toNat
                · subst hjeq; rw [← hl_orig] at hy_eq
                  rcases hy_eq with h0 | h1
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨j, by omega, hj_lt, hy_eq⟩)))
      · ftactic => (
          have hci_eq : ci.toNat = k.toNat := by
            have hge : ¬ ci.toNat < k.toNat := by assumption
            omega
          have hclr : LitMarkClear lmc := fun y hy =>
            Classical.byContradiction fun hy_nz => by
              obtain ⟨j, hj_ge, hj_lt, _⟩ := hnz_c y hy hy_nz; omega
          exact hafter lmc mc hlmc hclr hmc)
  · intro L hL
    simp only [wp_jump]
    exact hL k.toNat (0#32, ()) m
      ⟨lm, hlm, Nat.zero_le _, by simp,
        fun y hy hy_nz => let ⟨j, hj, hy_eq⟩ := hnz y hy hy_nz; ⟨j, Nat.zero_le _, hj, hy_eq⟩,
        hm⟩

public theorem m7_xor_commit_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm : List (BitVec 8)) (scr0 scr_in : List (BitVec 32))
    (R : Mem 64 → Prop) (k fullPmask fullNmask : BitVec 32)
    (m_in : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h1096 : 1096 ≤ scr0.length) (hf_in : ScrFrame scr0 scr_in 1024 1096)
    (hk1 : 1 ≤ k.toNat) (hk4 : k.toNat ≤ 4)
    (hpm_ok : ∀ b < 16, (fullPmask &&& (1#32 <<< b)) ≠ 0#32 →
      (scr_in[1060 + b]?.getD 0#32).toNat < 512)
    (hnm_ok : ∀ b < 16, (fullNmask &&& (1#32 <<< b)) ≠ 0#32 →
      (scr_in[1076 + b]?.getD 0#32).toNat < 512)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7XorCommitExpr h.scratch_buf k fullPmask fullNmask) m_in := by
  have hQw : False ∨
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr0 scr' 1024 1096 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  have hneed_le : (1#32 <<< k).toNat ≤ 16 := by
    change (1#32 <<< k.toNat).toNat ≤ 16
    have hpow : 2 ^ k.toNat ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hk4
    rw [BitVec.toNat_shiftLeft, show (1#32).toNat = 1 from rfl, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (by omega)]
    exact hpow
  unfold m7XorCommitExpr
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_group (ts := [i32])
        (fun rem (p, ()) mc => ∃ scr_c : List (BitVec 32),
          ScrFrame scr_in scr_c 1024 1056 ∧ p.toNat ≤ (1#32 <<< k).toNat ∧
          rem = (1#32 <<< k).toNat - p.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) mc)
        ?_ ?_
      · rintro L rem ⟨p, ⟨⟩⟩ mc hL ⟨scr_c, hf_c, hp_le, rfl, hm_c⟩
        have hsc_c : 1096 ≤ scr_c.length := by rw [hf_c.1, hf_in.1]; exact h1096
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hp_lt : p.toNat < (1#32 <<< k).toNat := by
                have hc' : p.toNat < (1#32 <<< (k.toNat % 32)).toNat := by assumption
                change p.toNat < (1#32 <<< k.toNat).toNat
                rwa [Nat.mod_eq_of_lt (by omega)] at hc'
              have hp16 : p.toNat < 16 := by omega
              have hp1 : (p + 1#32).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine wp_join_group (ts := [])
                (fun _ m72 => ∃ scr_d : List (BitVec 32),
                  ScrFrame scr_in scr_d 1024 1056 ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr_d ⋆ R) m72)
                ?_ ?_
              · rintro _ ⟨⟩ m72 ⟨scr_d, hf_d, hm_d⟩
                rw [Blocks.get_here]
                have hsc_d : 1096 ≤ scr_d.length := by rw [hf_d.1, hf_in.1]; exact h1096
                refine wp_join_group (ts := [])
                  (fun _ m73 => ∃ scr_e : List (BitVec 32),
                    ScrFrame scr_in scr_e 1024 1056 ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                      array (t := i8) h.lit_mark lm ⋆
                      array (t := i32) h.scratch_buf scr_e ⋆ R) m73)
                  ?_ ?_
                · rintro _ ⟨⟩ m73 ⟨scr_e, hf_e, hm_e⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps
                    ftactic => (
                      exact hL ((1#32 <<< k).toNat - (p + 1#32).toNat) (p + 1#32, ()) m73
                        (by omega) ⟨scr_e, hf_e, by omega, rfl, hm_e⟩)
                · intro _ hJ73
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have hnm_b : ((fullNmask >>> p.toNat) &&& 1#32) ≠ 0#32 := by
                          have hc' : ((fullNmask >>> (p.toNat % 32)) &&& 1#32) ≠ 0#32 := by
                            assumption
                          rwa [Nat.mod_eq_of_lt (by omega)] at hc'
                        have hnm_bit := m7_bit_test_imp fullNmask p hp16 hnm_b
                        have h1076_eq : (1076#32 + p).toNat = 1076 + p.toNat := by
                          rw [BitVec.toNat_add, show (1076#32 : BitVec 32).toNat = 1076 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have h1076_sc : (1076#32 + p).toNat < scr_d.length := by omega
                        let idx := scr_d[(1076#32 + p).toNat]'h1076_sc
                        have hidx_orig : idx = scr_in[1076 + p.toNat]?.getD 0#32 := by
                          have hlt : 1076 + p.toNat < scr_d.length := by omega
                          have hg := hf_d.2 (1076 + p.toNat) (by rw [← hf_d.1]; exact hlt)
                            (Or.inr (by omega))
                          rw [List.getElem?_eq_getElem hlt] at hg
                          rw [← hg, Option.getD_some]
                          exact getElem_congr h1076_eq h1076_sc hlt
                        have hidx_lt : idx.toNat < 512 := by
                          rw [hidx_orig]; exact hnm_ok p.toNat hp16 hnm_bit
                        sym =>
                          fsteps_nogrp
                          ftactic => (
                            refine m7_setMaskBit_wp Γ hp h ar vals lm scr_d R 1040#32 idx m72 Q X _
                              (by omega) (Or.inr rfl) hidx_lt hm_d ?_
                            intro scr_e me hf_de hm_e
                            simp only [wp_jump]
                            exact hJ73 () me ⟨scr_e, scrFrame_trans hf_d hf_de, hm_e⟩))
                    · ftactic => exact ⟨scr_d, hf_d, hm_d⟩
              · intro _ hJ72
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hpm_b : ((fullPmask >>> p.toNat) &&& 1#32) ≠ 0#32 := by
                        have hc' : ((fullPmask >>> (p.toNat % 32)) &&& 1#32) ≠ 0#32 := by
                          assumption
                        rwa [Nat.mod_eq_of_lt (by omega)] at hc'
                      have hpm_bit := m7_bit_test_imp fullPmask p hp16 hpm_b
                      have h1060_eq : (1060#32 + p).toNat = 1060 + p.toNat := by
                        rw [BitVec.toNat_add, show (1060#32 : BitVec 32).toNat = 1060 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have h1060_sc : (1060#32 + p).toNat < scr_c.length := by omega
                      let idx := scr_c[(1060#32 + p).toNat]'h1060_sc
                      have hidx_orig : idx = scr_in[1060 + p.toNat]?.getD 0#32 := by
                        have hlt : 1060 + p.toNat < scr_c.length := by omega
                        have hg := hf_c.2 (1060 + p.toNat) (by rw [← hf_c.1]; exact hlt)
                          (Or.inr (by omega))
                        rw [List.getElem?_eq_getElem hlt] at hg
                        rw [← hg, Option.getD_some]
                        exact getElem_congr h1060_eq h1060_sc hlt
                      have hidx_lt : idx.toNat < 512 := by
                        rw [hidx_orig]; exact hpm_ok p.toNat hp16 hpm_bit
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine m7_setMaskBit_wp Γ hp h ar vals lm scr_c R 1024#32 idx mc Q X _
                            (by omega) (Or.inl rfl) hidx_lt hm_c ?_
                          intro scr_d md hf_cd hm_d
                          simp only [wp_jump]
                          exact hJ72 () md ⟨scr_d, scrFrame_trans hf_c hf_cd, hm_d⟩))
                  · ftactic => exact ⟨scr_c, hf_c, hm_c⟩)
          · ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              refine hQ true _ _ ?_ (by simp only [sep_assoc]; assumption)
              subst_vars
              have hf0 : ScrFrame scr0 scr_c 1024 1096 :=
                scrFrame_trans hf_in (scrFrame_weaken (by omega) (by omega) hf_c)
              exact scrFrame_set_trans (scrFrame_set_trans hf0 (by omega) (by omega))
                (by omega) (by omega))
      · intro L hL
        simp only [wp_jump]
        exact hL (1#32 <<< k).toNat (0#32, ()) m_in
          ⟨scr_in, scrFrame_refl scr_in _ _, Nat.zero_le _, by simp, hm_in⟩)

public theorem m7_xor_neg_scan_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lmc : List (BitVec 8)) (scr0 scrp' : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop) (nn nl k_b full_nm : BitVec 32)
    (mp' : Mem 64) (Q : Post [.bool]) (X : XPost)
    (onDone : Val i32 → Expr Val Cont [.bool])
    (hXorPat : ∀ (cr : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      (∃ j < nn.toNat, cr = scr0[512 + j]?.getD 0#32) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      ScrFrame scr0 scr_c 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
      Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, nl, cr, k_b, ()) m_c Qc Xc)
    (h1096 : 1096 ≤ scr0.length) (hf_p : ScrFrame scr0 scrp' 1024 1096)
    (hnn512 : nn.toNat ≤ 512)
    (hn_ok : ∀ j < nn.toNat, GateEntryOk ar nv (scr0[512 + j]?.getD 0#32))
    (hmp' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrp' ⋆ R) mp')
    (honDone : ∀ (nmask : BitVec 32) (scrn : List (BitVec 32)) (mn : Mem 64),
      ScrFrame scrp' scrn 1076 1092 →
      XorMaskEntriesOk scrn 1076 nn.toNat nmask →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrn ⋆ R) mn →
      wp Γ Q X (onDone nmask) mn) :
    wp Γ Q X (m7XorNegScanExpr hp h.scratch_buf nn nl k_b full_nm onDone) mp' := by
  unfold m7XorNegScanExpr
  refine wp_loop_group (ts := [i32, i32])
    (fun remn (nmask, j2, ()) mn =>
      ∃ scrn : List (BitVec 32),
        j2.toNat ≤ nn.toNat ∧ remn = nn.toNat - j2.toNat ∧
        ScrFrame scrp' scrn 1076 1092 ∧ XorMaskEntriesOk scrn 1076 nn.toNat nmask ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrn ⋆ R) mn)
    ?_ ?_
  · rintro Ln remn ⟨nmask, j2, ⟨⟩⟩ mn hLn ⟨scrn, hj2_le, rfl, hfn, hnm_ok, hmn⟩
    have hscrn_len : 1096 ≤ scrn.length := by rw [hfn.1, hf_p.1]; exact h1096
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hj2_lt : j2.toNat < nn.toNat := by assumption
          have h512_eq : (512#32 + j2).toNat = 512 + j2.toNat := by
            rw [BitVec.toNat_add, show (512#32 : BitVec 32).toNat = 512 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hj2_sc : (512#32 + j2).toNat < scrn.length := by omega
          let c2j := scrn[(512#32 + j2).toNat]'hj2_sc
          have hc2j_orig : c2j = scr0[512 + j2.toNat]?.getD 0#32 := by
            have hlt : 512 + j2.toNat < scrn.length := by omega
            have hfpn : ScrFrame scr0 scrn 1024 1096 :=
              scrFrame_trans hf_p (scrFrame_weaken (by omega) (by omega) hfn)
            have hg := hfpn.2 (512 + j2.toNat) (by rw [← hfpn.1]; exact hlt) (Or.inl (by omega))
            rw [List.getElem?_eq_getElem hlt] at hg
            rw [← hg, Option.getD_some]
            exact getElem_congr h512_eq hj2_sc hlt
          have hj21 : (j2 + 1#32).toNat = j2.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
            (fun nm' mn' =>
              ∃ scr_k : List (BitVec 32),
                ScrFrame scrp' scr_k 1076 1092 ∧ XorMaskEntriesOk scr_k 1076 nn.toNat nm' ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                  array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_k ⋆ R) mn')
            ?_ ?_
          · rintro _ nm' mn' ⟨scr_k, h1, h2, h3⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps
              ftactic => (
                exact hLn (nn.toNat - (j2 + 1#32).toNat) (nm', j2 + 1#32, ()) mn' (by omega)
                  ⟨scr_k, by omega, rfl, h1, h2, h3⟩)
          · intro _ hJnm
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hc2j_nb : (c2j &&& 0x80000000#32) = 0#32 := by assumption
                  have hcl : GateClauseOk ar nv c2j.toNat := by
                    have hent := hn_ok j2.toNat hj2_lt
                    rw [← hc2j_orig] at hent
                    exact gateEntryOk_clause hent hc2j_nb
                  refine wp_call_of_spec _ _
                    (hXorPat c2j scrn mn _ X ⟨j2.toNat, hj2_lt, hc2j_orig⟩ hc2j_nb hcl
                      (scrFrame_trans hf_p (scrFrame_weaken (by omega) (by omega) hfn)) hmn ?_)
                  intro pat hpat
                  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                    (fun nm' mn' =>
                      ∃ scr_k : List (BitVec 32),
                        ScrFrame scrp' scr_k 1076 1092 ∧ XorMaskEntriesOk scr_k 1076 nn.toNat nm' ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmc ⋆
                          array (t := i32) h.scratch_buf scr_k ⋆ R) mn')
                    ?_ ?_
                  · rintro _ nm' mn' hst
                    rw [Blocks.get_here]; dsimp only
                    simp only [wp_jump]
                    exact hJnm nm' mn' hst
                  · intro _ hJp2
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          have hpat_lt : pat.toNat < 16 := by assumption
                          have h1076_eq : (1076#32 + pat).toNat = 1076 + pat.toNat := by
                            rw [BitVec.toNat_add, show (1076#32 : BitVec 32).toNat = 1076 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hsh : (1 : BitVec 32) <<< (pat.toNat % 32) = 1#32 <<< pat := by
                            change 1#32 <<< (pat.toNat % 32) = 1#32 <<< pat.toNat
                            rw [Nat.mod_eq_of_lt (by omega)]
                          have hnm_s := xorMaskEntriesOk_set hnm_ok (by omega) hpat_lt hj2_lt
                          refine ⟨_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                          · subst_vars
                            exact scrFrame_set_trans hfn (by omega) (by omega)
                          · subst_vars
                            rw [show scrn.set _ j2 = scrn.set (1076 + pat.toNat) j2 from
                              congrArg (fun x => scrn.set x j2) (by omega), hsh]
                            exact hnm_s)
                      · ftactic => exact ⟨scrn, hfn, hnm_ok, hmn⟩
                      · ftactic => exact ⟨scrn, hfn, hnm_ok, hmn⟩
                      · ftactic => exact ⟨scrn, hfn, hnm_ok, hmn⟩)
              · ftactic => exact ⟨scrn, hfn, hnm_ok, hmn⟩)
      · ftactic => exact honDone nmask scrn mn hfn hnm_ok hmn
      · ftactic => exact honDone nmask scrn mn hfn hnm_ok hmn
  · intro Ln hLn
    simp only [wp_jump]
    exact hLn nn.toNat (0#32, 0#32, ()) mp'
      ⟨scrp', Nat.zero_le _, by simp, scrFrame_refl scrp' _ _, xorMaskEntriesOk_zero _ _ _, hmp'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
