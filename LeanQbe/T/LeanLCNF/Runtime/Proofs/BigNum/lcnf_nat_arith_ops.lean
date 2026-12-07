/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_arith
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Binary Arith/Cmp Phase Helpers for `lcnf_nat_arith` (`Runtime.Proofs.BigNum.lcnf_nat_arith_ops`)

`Γ`-parametric FrameCalc phase lemmas for `op ∈ [1..8]` of `lcnf_nat_arith`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Subexpressions for Binary Ops `1..8` -/

@[expose] public def natArithOp1Expr (rt scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
    (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
     Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
     Arg.var (BitVec.ofNat 64 (limbLenNat bVal)),
     Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))), ()) fun p_19 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
    (Arg.var rt,
     Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
     Arg.var p_19.fst, ()) fun p =>
  Expr.ret (Arg.var p.fst, ())

@[expose] public def natArithOp2Expr (rt scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
    (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
     Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
     Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), ()) fun p_20 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_21 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sle i64 Ty.bool,
              args := (Arg.var p_20.fst, Arg.var p_21.fst, ()) } fun p_22 =>
  Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 1, ()))
    (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
       Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
       Arg.var (BitVec.ofNat 64 (limbLenNat bVal)),
       Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))), ()) fun p_23 =>
     Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
       (Arg.var rt,
        Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
        Arg.var p_23.fst, ()) fun p =>
     Expr.ret (Arg.var p.fst, ()))

@[expose] public def natArithOp3Expr (rt scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var (BitVec.ofNat 64 (limbLenNat aVal)), Arg.imm 0, ()) } fun p_21 =>
  Expr.jnz (Arg.var p_21.fst) (Expr.ret (Arg.imm 1, ()))
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                 args := (Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), Arg.imm 0, ()) } fun p_22 =>
     Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 1, ()))
       (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
         (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
          Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
          Arg.var (BitVec.ofNat 64 (limbLenNat bVal)),
          Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
          ()) fun p_23 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
          (Arg.var rt,
           Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
           Arg.var p_23.fst, ()) fun p =>
        Expr.ret (Arg.var p.fst, ())))

@[expose] public def natArithOp4Expr (rt scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), Arg.imm 0, ()) } fun p_22 =>
  Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 1, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
       Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
       Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), ()) fun p_23 =>
     Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_24 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool,
                 args := (Arg.var p_23.fst, Arg.var p_24.fst, ()) } fun p_25 =>
     Expr.jnz (Arg.var p_25.fst) (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 8, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
                      ()) } fun p_26 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (scr +
                      BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
                             Arg.var p_26.fst, ()) } fun p_27 =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
          (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
           Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
           Arg.var (BitVec.ofNat 64 (limbLenNat bVal)),
           Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
           Arg.var p_27.fst, ()) fun _ =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
          (Arg.var rt,
           Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
           Arg.var (BitVec.ofNat 64 (limbLenNat aVal)), ()) fun p =>
        Expr.ret (Arg.var p.fst, ())))

@[expose] public def natArithOp5Expr (rt scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _Js =>
      Blocks.cons
        (fun _ =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
            (Arg.var rt, Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)), ()) fun p =>
          Expr.ret (Arg.var p.fst, ()))
        Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                args := (Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), Arg.imm 0, ()) } fun p_23 =>
    Expr.jnz (Arg.var p_23.fst) (Expr.jump Js.fst ())
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
        (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
         Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
         Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), ()) fun p_24 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_25 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool,
                   args := (Arg.var p_24.fst, Arg.var p_25.fst, ()) } fun p_26 =>
       Expr.jnz (Arg.var p_26.fst) (Expr.jump Js.fst ())
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.imm 8, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
                        ()) } fun p_27 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (scr +
                        BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
                               Arg.var p_27.fst, ()) } fun p_28 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
             Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
             Arg.var (BitVec.ofNat 64 (limbLenNat bVal)),
             Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
             Arg.var p_28.fst, ()) fun _ =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
            (Arg.var rt, Arg.var p_28.fst, Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), ()) fun p =>
          Expr.ret (Arg.var p.fst, ())))

@[expose] public def natArithCmpExpr (scr : BitVec 64) (aVal bVal : Nat) (cmp : CmpOp) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _Js => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal)),
       Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)),
       Arg.var (BitVec.ofNat 64 (limbLenNat bVal)), ()) fun p =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_z =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp cmp i64 Ty.bool,
                args := (Arg.var p.fst, Arg.var p_z.fst, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
      (Expr.jump Js.fst (Arg.imm 0, ()))

@[expose] public def natArithOp678Expr (rt op scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var op, Arg.imm 6, ()) } fun p_23 =>
  Expr.jnz (Arg.var p_23.fst) (natArithCmpExpr scr aVal bVal CmpOp.eq)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                 args := (Arg.var op, Arg.imm 7, ()) } fun p_24 =>
     Expr.jnz (Arg.var p_24.fst) (natArithCmpExpr scr aVal bVal CmpOp.slt)
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                    args := (Arg.var op, Arg.imm 8, ()) } fun p_25 =>
        Expr.jnz (Arg.var p_25.fst) (natArithCmpExpr scr aVal bVal CmpOp.sle)
          (Expr.exit (as := [i64, i64]) "lcnf_panic" (Arg.var rt, Arg.imm 5, ()))))

@[expose] public def natArithOp123Expr (rt op scr : BitVec 64) (aVal bVal : Nat) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var op, Arg.imm 1, ()) } fun p_18 =>
  Expr.jnz (Arg.var p_18.fst) (natArithOp1Expr rt scr aVal bVal)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                 args := (Arg.var op, Arg.imm 2, ()) } fun p_19 =>
     Expr.jnz (Arg.var p_19.fst) (natArithOp2Expr rt scr aVal bVal)
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                    args := (Arg.var op, Arg.imm 3, ()) } fun p_20 =>
        Expr.jnz (Arg.var p_20.fst) (natArithOp3Expr rt scr aVal bVal)
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                       args := (Arg.var op, Arg.imm 4, ()) } fun p_21 =>
           Expr.jnz (Arg.var p_21.fst) (natArithOp4Expr rt scr aVal bVal)
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                          args := (Arg.var op, Arg.imm 5, ()) } fun p_22 =>
              Expr.jnz (Arg.var p_22.fst) (natArithOp5Expr rt scr aVal bVal)
                (natArithOp678Expr rt op scr aVal bVal)))))

/-! ## 2. Binary Op Phase Lemmas (`1..8`) -/

private theorem lcnf_nat_arith_op678_wp {Γ : Env} (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (rt op : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hop : op.toNat ∈ [6, 7, 8])
    (_hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (_hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hlenTot : (scrA' ++ scrB' ++ scrOut).length = scrLimbs.length)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op.toNat aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp678Expr rt op scr aVal bVal) m := by
  have hm_big : (bigNumRtInv rt st scr (scrA' ++ scrB' ++ scrOut) ⋆ lcnfHeap objs ⋆ R) m := by
    dsimp only [bigNumRtInv]
    have hlenAB : (scrA' ++ scrB').length = limbLenNat aVal + limbLenNat bVal := by
      simp [hlenA, hlenB]
    rw [hlenTot, array64_append, hlenAB, array64_append, hlenA]
    framecalc using hm
  have hret_cmp : ∀ (P : Prop) [Decidable P] (hp : op.toNat = 6 → (P ↔ aVal = bVal))
      (hp7 : op.toNat = 7 → (P ↔ aVal < bVal)) (hp8 : op.toNat = 8 → (P ↔ aVal ≤ bVal)),
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = if P then 1#64 else 0#64) ∧ m' = m → Q (r, ()) m' := by
    intro P _ hp6 hp7 hp8 r m' ⟨hr, hm'⟩
    rw [hm']
    refine hQ r st (scrA' ++ scrB' ++ scrOut) objs m (preservesMeta_refl _) (Nat.le_refl _)
      (BigNumRtWf.with_state_len hwf hwf.1 hlenTot) ?_ hm_big
    dsimp only [natArithPost]
    rcases (by simpa using hop : op.toNat = 6 ∨ op.toNat = 7 ∨ op.toNat = 8) with h6 | h7 | h8
    · simp only [h6, ↓reduceIte, hr]
      by_cases hP : P
      · have hab := (hp6 h6).mp hP; simp only [hP, ↓reduceIte, hab]; exact ⟨trivial, trivial⟩
      · have hnab := mt (hp6 h6).mpr hP; simp only [hP, ↓reduceIte, hnab]; exact ⟨trivial, trivial⟩
    · simp only [h7, ↓reduceIte, hr]
      by_cases hP : P
      · have hab := (hp7 h7).mp hP; simp only [hP, ↓reduceIte, hab]; exact ⟨trivial, trivial⟩
      · have hnab := mt (hp7 h7).mpr hP; simp only [hP, ↓reduceIte, hnab]; exact ⟨trivial, trivial⟩
    · simp only [h8, ↓reduceIte, hr]
      by_cases hP : P
      · have hab := (hp8 h8).mp hP; simp only [hP, ↓reduceIte, hab]; exact ⟨trivial, trivial⟩
      · have hnab := mt (hp8 h8).mpr hP; simp only [hP, ↓reduceIte, hnab]; exact ⟨trivial, trivial⟩
  let R_cmp : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
    array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R
  dsimp only [natArithOp678Expr, natArithCmpExpr]
  c0_hstraight
  by_cases h6 : op = 6#64
  · subst h6
    apply l2c_wp_jnz_true Γ rfl
    apply wp_join_group (fun (xs : Tup Val [i64]) (m' : Mem 64) =>
      (xs.fst = if aVal = bVal then 1#64 else 0#64) ∧ m' = m)
    · intro _ xs m' ⟨hxs, hm'⟩
      simp only [Blocks.get]; rw [wp_ret]
      exact hret_cmp (aVal = bVal) (fun _ => Iff.rfl) (fun h => by simp at h)
        (fun h => by simp at h) xs.fst m' ⟨hxs, hm'⟩
    · intro _ hJs
      apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
        (by dsimp only [R_cmp]; framecalc using hm)
      c0_hstraight; rw [hvalA', hvalB']
      by_cases heq : aVal = bVal
      · apply l2c_wp_jnz_true Γ ((cmpResult64_eq0_iff aVal bVal).mpr heq)
        rw [wp_jump]; exact hJs (1#64, ()) m ⟨by simp [heq], rfl⟩
      · have hf0 : (cmpResult64 aVal bVal == 0#64) = false :=
          Bool.eq_false_iff.mpr fun ht => heq ((cmpResult64_eq0_iff aVal bVal).mp ht)
        apply l2c_wp_jnz_false Γ hf0
        rw [wp_jump]; exact hJs (0#64, ()) m ⟨by simp [heq], rfl⟩
  · apply l2c_wp_jnz_false Γ (beq_false_of_ne h6)
    c0_hstraight
    by_cases h7 : op = 7#64
    · subst h7
      apply l2c_wp_jnz_true Γ rfl
      apply wp_join_group (fun (xs : Tup Val [i64]) (m' : Mem 64) =>
        (xs.fst = if aVal < bVal then 1#64 else 0#64) ∧ m' = m)
      · intro _ xs m' ⟨hxs, hm'⟩
        simp only [Blocks.get]; rw [wp_ret]
        exact hret_cmp (aVal < bVal) (fun h => by simp at h) (fun _ => Iff.rfl)
          (fun h => by simp at h) xs.fst m' ⟨hxs, hm'⟩
      · intro _ hJs
        apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
          (by dsimp only [R_cmp]; framecalc using hm)
        c0_hstraight; rw [hvalA', hvalB']
        by_cases hlt : aVal < bVal
        · apply l2c_wp_jnz_true Γ ((cmpResult64_slt0_iff aVal bVal).mpr hlt)
          rw [wp_jump]; exact hJs (1#64, ()) m ⟨by simp [hlt], rfl⟩
        · have hf0 : (cmpResult64 aVal bVal).slt 0#64 = false :=
            Bool.eq_false_iff.mpr fun ht => hlt ((cmpResult64_slt0_iff aVal bVal).mp ht)
          apply l2c_wp_jnz_false Γ hf0
          rw [wp_jump]; exact hJs (0#64, ()) m ⟨by simp [hlt], rfl⟩
    · apply l2c_wp_jnz_false Γ (beq_false_of_ne h7)
      c0_hstraight
      have h8 : op = 8#64 := by
        rcases (by simpa using hop : op.toNat = 6 ∨ op.toNat = 7 ∨ op.toNat = 8) with h | h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h6
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h7
        · exact BitVec.eq_of_toNat_eq (by simpa using h)
      subst h8
      apply l2c_wp_jnz_true Γ rfl
      apply wp_join_group (fun (xs : Tup Val [i64]) (m' : Mem 64) =>
        (xs.fst = if aVal ≤ bVal then 1#64 else 0#64) ∧ m' = m)
      · intro _ xs m' ⟨hxs, hm'⟩
        simp only [Blocks.get]; rw [wp_ret]
        exact hret_cmp (aVal ≤ bVal) (fun h => by simp at h) (fun h => by simp at h)
          (fun _ => Iff.rfl) xs.fst m' ⟨hxs, hm'⟩
      · intro _ hJs
        apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
          (by dsimp only [R_cmp]; framecalc using hm)
        c0_hstraight; rw [hvalA', hvalB']
        by_cases hle : aVal ≤ bVal
        · apply l2c_wp_jnz_true Γ ((cmpResult64_sle0_iff aVal bVal).mpr hle)
          rw [wp_jump]; exact hJs (1#64, ()) m ⟨by simp [hle], rfl⟩
        · have hf0 : (cmpResult64 aVal bVal).sle 0#64 = false :=
            Bool.eq_false_iff.mpr fun ht => hle ((cmpResult64_sle0_iff aVal bVal).mp ht)
          apply l2c_wp_jnz_false Γ hf0
          rw [wp_jump]; exact hJs (0#64, ()) m ⟨by simp [hle], rfl⟩

private theorem nat_arith_finish
    {rt : BitVec 64} (op : Nat) {aVal bVal : Nat} {st st' : RtC0State} {scr : BitVec 64}
    {scrLimbs scrA' scrB' scrOut scrOut' : List (BitVec 64)}
    {objs objs' : List LcnfObj} {R : Mem 64 → Prop} {m' : Mem 64}
    {res : BitVec 64} {Q : Post [i64]}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hlenO' : scrOut'.length = scrOut.length)
    (hmst : st'.PreservesMeta st) (hrem : st'.rem ≤ st.rem) (hb' : st'.Bounded48)
    (hpost : natArithPost op aVal bVal res objs objs')
    (hm' : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut' ⋆
      lcnfHeap objs' ⋆ R) m')
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    Q (res, ()) m' := by
  have hlenOutTot : (scrA' ++ scrB' ++ scrOut').length = scrLimbs.length := by
    simp [hlenA, hlenB, hlenO']; omega
  have hwf' := BigNumRtWf.with_state_len hwf hb' hlenOutTot
  have hm_big : (bigNumRtInv rt st' scr (scrA' ++ scrB' ++ scrOut') ⋆ lcnfHeap objs' ⋆ R) m' := by
    dsimp only [bigNumRtInv]
    have hlenAB : (scrA' ++ scrB').length = limbLenNat aVal + limbLenNat bVal := by
      simp [hlenA, hlenB]
    rw [hlenOutTot, array64_append, hlenAB, array64_append, hlenA]
    framecalc using hm'
  exact hQ res st' (scrA' ++ scrB' ++ scrOut') objs' m' hmst hrem hwf' hpost hm_big

private theorem nat_arith_from_out_wp {Γ : Env}
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    {rt : BitVec 64} (op : Nat) {aVal bVal : Nat} {st : RtC0State} {scr : BitVec 64}
    {scrLimbs scrA' scrB' scrOut scrOut' : List (BitVec 64)}
    {objs : List LcnfObj} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]} {X : XPost} {tnNat : Nat}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hok : natArithOk op aVal bVal scrLimbs.length st)
    (htn_le : tnNat ≤ scrOut'.length) (hlenO' : scrOut'.length = scrOut.length)
    (hvalO : limbsVal (scrOut'.take tnNat) = natArithRes op aVal bVal)
    (htn_eq : limbLenNat (natArithRes op aVal bVal) = tnNat)
    (hop15 : op ∈ [1, 2, 3, 4, 5])
    (hm' : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut' ⋆
      lcnfHeap objs ⋆ R) m')
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
        (Arg.var rt, Arg.var (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))),
         Arg.var (BitVec.ofNat 64 tnNat), ()) fun p => Expr.ret (Arg.var p.fst, ())) m' := by
  have ok := hok
  dsimp only [natArithOk] at ok
  simp only [nat_op123_toNat_ne17 hop15, hop15, ↓reduceIte] at ok
  rcases ok with ⟨_, hmax_res, halloc⟩
  have htn_max : tnNat ≤ mpzMaxLimbs := by rwa [← htn_eq]
  have htn_bv : (BitVec.ofNat 64 tnNat).toNat = tnNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at htn_max; omega)]
  have hvalO' : limbsVal (scrOut'.take (BitVec.ofNat 64 tnNat).toNat) =
      natArithRes op aVal bVal := by
    rwa [htn_bv]
  have htrim : trimLenLoop scrOut' (BitVec.ofNat 64 tnNat).toNat =
      limbLenNat (natArithRes op aVal bVal) := by
    rw [htn_bv, ← limbLenNat_trimLenLoop htn_le, hvalO]
  let R_outFrom : Mem 64 → Prop := cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆
    array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆ R
  apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := scrOut') (objs := objs) (R := R_outFrom)
    (by rwa [htn_bv]) (by rwa [htn_bv]) hwf.1
    (fun hge => by rw [hvalO'] at hge; rw [htrim]; exact halloc hge)
    (by dsimp only [R_outFrom]; framecalc using hm')
  intro p st' objs' m2 hmst hrem hb' hrep hsm hbg hm2
  c0_hstraight
  rw [hvalO'] at hrep hsm hbg
  refine nat_arith_finish op hwf hlenA hlenB hlenTot hlenO' hmst hrem hb' ?_
    (by dsimp only [R_outFrom] at hm2; framecalc using hm2) hQ
  dsimp only [natArithPost]
  simp only [nat_op123_toNat_ne6 hop15, nat_op123_toNat_ne7 hop15,
    nat_op123_toNat_ne8 hop15, ↓reduceIte]
  refine ⟨hrep, fun o ho => ?_⟩
  by_cases hs : natArithRes op aVal bVal < 2 ^ 63
  · rw [hsm hs]; exact ho
  · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
    exact List.mem_cons_of_mem _ ho

private theorem lcnf_nat_arith_op1_wp {Γ : Env}
    (hAdd : Γ.Has "bn_add" bnAddSpec) (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal)
    (hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length)
    (hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hok : natArithOk 1 aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 1 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp1Expr rt scr aVal bVal) m := by
  let R_abOut : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  have hout1 : max (BitVec.ofNat 64 (limbLenNat aVal)).toNat
      (BitVec.ofNat 64 (limbLenNat bVal)).toNat + 1 ≤ scrOut.length := by
    rw [hna_bv, hnb_bv]; omega
  have hlt1 : max (BitVec.ofNat 64 (limbLenNat aVal)).toNat
      (BitVec.ofNat 64 (limbLenNat bVal)).toNat + 1 < 2 ^ 64 := by
    rw [hna_bv, hnb_bv]; unfold mpzMaxLimbs at hna_max hnb_max; omega
  dsimp only [natArithOp1Expr]
  apply bn_add_call_wp Γ hAdd (aXs := scrA') (bXs := scrB') (outXs := scrOut) (R := R_abOut)
    hna_leA hnb_leB hout1 hlt1 (by dsimp only [R_abOut]; framecalc using hm)
  intro outXs' m1
  dsimp only
  intro hlenO' htnO hvalO hm1
  rw [hvalA', hvalB'] at htnO hvalO ⊢
  try rw [Nat.mul_comm (limbLenNat aVal) 8] at hm1
  exact nat_arith_from_out_wp hFrom 1 hwf hlenA hlenB hlenTot hok (by rw [hlenO']; exact htnO)
    hlenO' hvalO rfl (by simp) (by dsimp only [R_abOut] at hm1; framecalc using hm1) hQ

private theorem lcnf_nat_arith_op2_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length)
    (hok : natArithOk 2 aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 2 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp2Expr rt scr aVal bVal) m := by
  let R_cmp : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
    array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R
  let R_abOut : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  dsimp only [natArithOp2Expr]
  apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
    (by dsimp only [R_cmp]; framecalc using hm)
  c0_hstraight
  rw [hvalA', hvalB']
  by_cases hle : aVal ≤ bVal
  · apply l2c_wp_jnz_true Γ ((cmpResult64_sle0_iff aVal bVal).mpr hle)
    c0_hstraight
    refine nat_arith_finish 2 hwf hlenA hlenB hlenTot rfl (preservesMeta_refl _)
      (Nat.le_refl _) hwf.1 ?_ hm hQ
    dsimp only [natArithPost, natArithRes, natRep]
    have hsub0 : aVal - bVal = 0 := by omega
    simp [hsub0]
  · have hgt : bVal ≤ aVal := by omega
    have hle_f : (cmpResult64 aVal bVal).sle 0#64 = false :=
      Bool.eq_false_iff.mpr fun ht => hle ((cmpResult64_sle0_iff aVal bVal).mp ht)
    apply l2c_wp_jnz_false Γ hle_f
    have hout2 : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrOut.length := by
      rw [hna_bv]; omega
    apply bn_sub_call_wp Γ hSub (aXs := scrA') (bXs := scrB') (outXs := scrOut) (R := R_abOut)
      hna_leA hnb_leB hout2 (by rw [hvalA', hvalB']; exact hgt)
      (by dsimp only [R_abOut]; framecalc using hm)
    intro outXs' m1
    dsimp only
    intro hlenO' htnO hvalO hm1
    rw [hvalA', hvalB'] at htnO hvalO
    try rw [hvalA', hvalB']
    try rw [Nat.mul_comm (limbLenNat aVal) 8] at hm1
    exact nat_arith_from_out_wp hFrom 2 hwf hlenA hlenB hlenTot hok (by rw [hlenO']; exact htnO)
      hlenO' hvalO rfl (by simp) (by dsimp only [R_abOut] at hm1; framecalc using hm1) hQ

private theorem lcnf_nat_arith_op3_wp {Γ : Env}
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal)
    (hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length)
    (hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hok : natArithOk 3 aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 3 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp3Expr rt scr aVal bVal) m := by
  let R_abOut : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  dsimp only [natArithOp3Expr]
  c0_hstraight
  by_cases ha0 : aVal = 0
  · have hna0 : BitVec.ofNat 64 (limbLenNat aVal) = 0#64 := by simp [ha0, limbLenNat]
    apply l2c_wp_jnz_true Γ (by rw [hna0]; rfl)
    c0_hstraight
    refine nat_arith_finish 3 hwf hlenA hlenB hlenTot rfl (preservesMeta_refl _)
      (Nat.le_refl _) hwf.1 ?_ hm hQ
    simp [natArithPost, natArithRes, natRep, ha0]
  · have hna_pos : 0 < limbLenNat aVal := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero ha0)
    have hna_lt64 : limbLenNat aVal < 2 ^ 64 := by unfold mpzMaxLimbs at hna_max; omega
    apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt hna_pos hna_lt64)
    c0_hstraight
    by_cases hb0 : bVal = 0
    · have hnb0 : BitVec.ofNat 64 (limbLenNat bVal) = 0#64 := by simp [hb0, limbLenNat]
      apply l2c_wp_jnz_true Γ (by rw [hnb0]; rfl)
      c0_hstraight
      refine nat_arith_finish 3 hwf hlenA hlenB hlenTot rfl (preservesMeta_refl _)
        (Nat.le_refl _) hwf.1 ?_ hm hQ
      simp [natArithPost, natArithRes, natRep, hb0]
    · have hnb_pos : 0 < limbLenNat bVal := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
      have hnb_lt64 : limbLenNat bVal < 2 ^ 64 := by unfold mpzMaxLimbs at hnb_max; omega
      apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt hnb_pos hnb_lt64)
      have hout3 : (BitVec.ofNat 64 (limbLenNat aVal)).toNat +
          (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrOut.length := by
        rw [hna_bv, hnb_bv]; omega
      have hlt3 : (BitVec.ofNat 64 (limbLenNat aVal)).toNat +
          (BitVec.ofNat 64 (limbLenNat bVal)).toNat < 2 ^ 64 := by
        rw [hna_bv, hnb_bv]; unfold mpzMaxLimbs at hna_max hnb_max; omega
      apply bn_mul_call_wp Γ hMul (aXs := scrA') (bXs := scrB') (outXs := scrOut) (R := R_abOut)
        hna_leA hnb_leB hout3 hlt3 (by dsimp only [R_abOut]; framecalc using hm)
      intro outXs' m1 hlenO' htnO hvalO hm1
      rw [hvalA', hvalB'] at htnO hvalO
      try rw [hvalA', hvalB']
      exact nat_arith_from_out_wp hFrom 3 hwf hlenA hlenB hlenTot hok (by rw [hlenO']; exact htnO)
        hlenO' hvalO rfl (by simp) (by dsimp only [R_abOut] at hm1; framecalc using hm1) hQ

private theorem lcnf_nat_arith_op4_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal)
    (hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length)
    (hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hok : natArithOk 4 aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 4 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp4Expr rt scr aVal bVal) m := by
  let R_cmp : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
    array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R
  let R_abOut : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  have h8mul := bv64_mul8_of_lt (limbLenNat aVal) (by unfold mpzMaxLimbs at hna_max; omega)
  dsimp only [natArithOp4Expr]
  c0_hstraight
  by_cases hb0 : bVal = 0
  · have hnb0 : BitVec.ofNat 64 (limbLenNat bVal) = 0#64 := by simp [hb0, limbLenNat]
    apply l2c_wp_jnz_true Γ (by rw [hnb0]; rfl)
    c0_hstraight
    refine nat_arith_finish 4 hwf hlenA hlenB hlenTot rfl (preservesMeta_refl _)
      (Nat.le_refl _) hwf.1 ?_ hm hQ
    simp [natArithPost, natArithRes, natRep, hb0]
  · have hnb_pos : 0 < limbLenNat bVal := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
    have hnb_lt64 : limbLenNat bVal < 2 ^ 64 := by unfold mpzMaxLimbs at hnb_max; omega
    apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt hnb_pos hnb_lt64)
    apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
      (by dsimp only [R_cmp]; framecalc using hm)
    c0_hstraight
    rw [hvalA', hvalB']
    by_cases hlt : aVal < bVal
    · apply l2c_wp_jnz_true Γ ((cmpResult64_slt0_iff aVal bVal).mpr hlt)
      c0_hstraight
      refine nat_arith_finish 4 hwf hlenA hlenB hlenTot rfl (preservesMeta_refl _)
        (Nat.le_refl _) hwf.1 ?_ hm hQ
      simp [natArithPost, natArithRes, natRep, Nat.div_eq_of_lt hlt]
    · have hge : bVal ≤ aVal := by omega
      have hna_pos : 0 < limbLenNat aVal := limbLenNat_pos_iff.mpr (by omega)
      have hlt_f : (cmpResult64 aVal bVal).slt 0#64 = false :=
        Bool.eq_false_iff.mpr fun ht => hlt ((cmpResult64_slt0_iff aVal bVal).mp ht)
      apply l2c_wp_jnz_false Γ hlt_f
      c0_hstraight
      rw [h8mul]
      have hm_split := hm
      rw [array64_split_len
        (a := scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
        (k := limbLenNat aVal) (by omega)] at hm_split
      try rw [Nat.mul_comm (limbLenNat aVal) 8] at hm_split
      have hq_len : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤
          (scrOut.take (limbLenNat aVal)).length := by
        rw [List.length_take_of_le (by omega), hna_bv]; exact le_refl _
      have hr_len : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤
          (scrOut.drop (limbLenNat aVal)).length := by
        rw [List.length_drop, hnb_bv]; omega
      have hmsb : scrB'[(BitVec.ofNat 64 (limbLenNat bVal)).toNat - 1]! ≠ 0#64 := by
        rw [hnb_bv]
        exact limbsVal_msb_nz hnb_pos (by omega) (by conv => lhs; rw [← hnb_bv, hvalB'])
      apply bn_divmod_call_wp Γ hDivMod (aXs := scrA') (bXs := scrB')
        (qXs := scrOut.take (limbLenNat aVal)) (rXs := scrOut.drop (limbLenNat aVal))
        (R := R_abOut) (by rw [hna_bv]; exact hna_pos) (by rw [hnb_bv]; exact hnb_pos)
        hna_leA hnb_leB hq_len hr_len hmsb (by dsimp only [R_abOut]; framecalc using hm_split)
      intro qXs' rXs' m1 hlenQ hlenR hvalQ _ hm1
      rw [hvalA', hvalB'] at hvalQ
      have hq_len' : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ qXs'.length := by
        rw [hlenQ]; exact hq_len
      have hok' := hok
      dsimp only [natArithOk] at hok'
      simp only [show (4 : Nat) ≠ 17 by omega, show (4 : Nat) ∈ [1, 2, 3, 4, 5] by simp,
        ↓reduceIte] at hok'
      rcases hok' with ⟨_, _, halloc⟩
      have hq_val : limbsVal (qXs'.take (limbLenNat aVal)) = aVal / bVal := by
        rwa [hna_bv] at hvalQ
      have htrimQ : trimLenLoop qXs' (BitVec.ofNat 64 (limbLenNat aVal)).toNat =
          limbLenNat (aVal / bVal) := by
        rw [hna_bv, ← limbLenNat_trimLenLoop
          (by rw [hlenQ, List.length_take_of_le (by omega)]; exact le_refl _), hq_val]
      apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := qXs') (objs := objs)
        (R := cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆
          array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
          array64 ((scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) +
            BitVec.ofNat 64 (8 * limbLenNat aVal)) rXs' ⋆ R)
        hq_len' (by rw [hna_bv]; exact hna_max) hwf.1
        (fun hge => by rw [hvalQ] at hge; rw [htrimQ]; exact halloc hge)
        (by dsimp only [R_abOut] at hm1; framecalc using hm1)
      intro p st' objs' m2 hmst hrem hb' hrep hsm hbg hm2
      c0_hstraight
      have hqr_len : (qXs' ++ rXs').length = scrOut.length := by
        rw [List.length_append, hlenQ, hlenR, List.length_take_of_le (by omega),
          List.length_drop]; omega
      have hq'_len : qXs'.length = limbLenNat aVal := by
        rw [hlenQ, List.length_take_of_le (by omega)]
      have hm2' : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) (qXs' ++ rXs') ⋆
        lcnfHeap objs' ⋆ R) m2 := by
        rw [array64_append, hq'_len]
        try rw [Nat.mul_comm (limbLenNat aVal) 8]
        framecalc using hm2
      rw [hvalQ] at hrep hsm hbg
      refine nat_arith_finish 4 hwf hlenA hlenB hlenTot hqr_len hmst hrem hb' ?_ hm2' hQ
      dsimp only [natArithPost, natArithRes]
      refine ⟨hrep, fun o ho => ?_⟩
      by_cases hs : aVal / bVal < 2 ^ 63
      · rw [hsm hs]; exact ho
      · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
        exact List.mem_cons_of_mem _ ho

private theorem lcnf_nat_arith_op5_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal)
    (hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal)
    (hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal)
    (hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal)
    (hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length)
    (hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length)
    (hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hok : natArithOk 5 aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost 5 aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp5Expr rt scr aVal bVal) m := by
  let R_cmp : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
    array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R
  let R_abOut : Mem 64 → Prop := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
  have h8mul := bv64_mul8_of_lt (limbLenNat aVal) (by unfold mpzMaxLimbs at hna_max; omega)
  dsimp only [natArithOp5Expr]
  apply wp_join_group
    (fun _ m' => (bVal = 0 ∨ aVal < bVal) ∧
      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
        lcnfHeap objs ⋆ R) m')
  · intro _ _ m' ⟨hcase, hm'⟩
    simp only [Blocks.get]
    have hmod_eq : aVal % bVal = aVal := by
      rcases hcase with rfl | hlt
      · simp
      · exact Nat.mod_eq_of_lt hlt
    have hok' := hok
    dsimp only [natArithOk] at hok'
    simp only [show (5 : Nat) ≠ 17 by omega, show (5 : Nat) ∈ [1, 2, 3, 4, 5] by simp,
      ↓reduceIte] at hok'
    rcases hok' with ⟨_, _, halloc⟩
    have hmod_res : natArithRes 5 aVal bVal = aVal := by simp [natArithRes, hmod_eq]
    rw [hmod_res] at halloc
    have ha_val' : limbsVal (scrA'.take (limbLenNat aVal)) = aVal := by rwa [hna_bv] at hvalA'
    have htrimA :
        trimLenLoop scrA' (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
      rw [hna_bv, ← limbLenNat_trimLenLoop (by omega), ha_val']
    apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := scrA') (objs := objs)
      (R := cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆ R)
      hna_leA (by rw [hna_bv]; exact hna_max) hwf.1
      (fun hge => by rw [hvalA'] at hge; rw [htrimA]; exact halloc hge) (by framecalc using hm')
    intro p st' objs' m2 hmst hrem hb' hrep hsm hbg hm2
    c0_hstraight
    rw [hvalA'] at hrep hsm hbg
    refine nat_arith_finish 5 hwf hlenA hlenB hlenTot rfl hmst hrem hb' ?_
      (by framecalc using hm2) hQ
    dsimp only [natArithPost, natArithRes]
    rw [hmod_eq]
    refine ⟨hrep, fun o ho => ?_⟩
    by_cases hs : aVal < 2 ^ 63
    · rw [hsm hs]; exact ho
    · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
      exact List.mem_cons_of_mem _ ho
  · intro _ hJs
    c0_hstraight
    by_cases hb0 : bVal = 0
    · have hnb0 : BitVec.ofNat 64 (limbLenNat bVal) = 0#64 := by simp [hb0, limbLenNat]
      apply l2c_wp_jnz_true Γ (by rw [hnb0]; rfl)
      rw [wp_jump]; exact hJs () m ⟨Or.inl hb0, hm⟩
    · have hnb_pos : 0 < limbLenNat bVal := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
      have hnb_lt64 : limbLenNat bVal < 2 ^ 64 := by unfold mpzMaxLimbs at hnb_max; omega
      apply l2c_wp_jnz_false Γ (bv64_ne0_of_pos_lt hnb_pos hnb_lt64)
      apply bn_cmp_call_wp Γ hCmp (aXs := scrA') (bXs := scrB') (R := R_cmp) hna_leA hnb_leB
        (by dsimp only [R_cmp]; framecalc using hm)
      c0_hstraight
      rw [hvalA', hvalB']
      by_cases hlt : aVal < bVal
      · apply l2c_wp_jnz_true Γ ((cmpResult64_slt0_iff aVal bVal).mpr hlt)
        rw [wp_jump]; exact hJs () m ⟨Or.inr hlt, hm⟩
      · have hge : bVal ≤ aVal := by omega
        have hna_pos : 0 < limbLenNat aVal := limbLenNat_pos_iff.mpr (by omega)
        have hlt_f : (cmpResult64 aVal bVal).slt 0#64 = false :=
          Bool.eq_false_iff.mpr fun ht => hlt ((cmpResult64_slt0_iff aVal bVal).mp ht)
        apply l2c_wp_jnz_false Γ hlt_f
        c0_hstraight
        rw [h8mul]
        have hm_split := hm
        rw [array64_split_len
          (a := scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
          (k := limbLenNat aVal) (by omega)] at hm_split
        try rw [Nat.mul_comm (limbLenNat aVal) 8] at hm_split
        have hq_len : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤
            (scrOut.take (limbLenNat aVal)).length := by
          rw [List.length_take_of_le (by omega), hna_bv]; exact le_refl _
        have hr_len : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤
            (scrOut.drop (limbLenNat aVal)).length := by
          rw [List.length_drop, hnb_bv]; omega
        have hmsb : scrB'[(BitVec.ofNat 64 (limbLenNat bVal)).toNat - 1]! ≠ 0#64 := by
          rw [hnb_bv]
          exact limbsVal_msb_nz hnb_pos (by omega) (by conv => lhs; rw [← hnb_bv, hvalB'])
        apply bn_divmod_call_wp Γ hDivMod (aXs := scrA') (bXs := scrB')
          (qXs := scrOut.take (limbLenNat aVal)) (rXs := scrOut.drop (limbLenNat aVal))
          (R := R_abOut) (by rw [hna_bv]; exact hna_pos) (by rw [hnb_bv]; exact hnb_pos)
          hna_leA hnb_leB hq_len hr_len hmsb (by dsimp only [R_abOut]; framecalc using hm_split)
        intro qXs' rXs' m1 hlenQ hlenR _ hvalR hm1
        rw [hvalA', hvalB'] at hvalR
        have hr_len' : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ rXs'.length := by
          rw [hlenR]; exact hr_len
        have hok' := hok
        dsimp only [natArithOk] at hok'
        simp only [show (5 : Nat) ≠ 17 by omega, show (5 : Nat) ∈ [1, 2, 3, 4, 5] by simp,
          ↓reduceIte] at hok'
        rcases hok' with ⟨_, _, halloc⟩
        have hr_val : limbsVal (rXs'.take (limbLenNat bVal)) = aVal % bVal := by
          rwa [hnb_bv] at hvalR
        have htrimR : trimLenLoop rXs' (BitVec.ofNat 64 (limbLenNat bVal)).toNat =
            limbLenNat (aVal % bVal) := by
          rw [hnb_bv, ← limbLenNat_trimLenLoop
            (by rw [hlenR, List.length_drop]; omega), hr_val]
        apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := rXs') (objs := objs)
          (R := cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrA' ⋆
            array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) qXs' ⋆ R)
          hr_len' (by rw [hnb_bv]; exact hnb_max) hwf.1
          (fun hge => by rw [hvalR] at hge; rw [htrimR]; exact halloc hge)
          (by dsimp only [R_abOut] at hm1; framecalc using hm1)
        intro p st' objs' m2 hmst hrem hb' hrep hsm hbg hm2
        c0_hstraight
        have hqr_len : (qXs' ++ rXs').length = scrOut.length := by
          rw [List.length_append, hlenQ, hlenR, List.length_take_of_le (by omega),
            List.length_drop]; omega
        have hq'_len : qXs'.length = limbLenNat aVal := by
          rw [hlenQ, List.length_take_of_le (by omega)]
        have hm2' : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
          array64 scr scrA' ⋆
          array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
          array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal)))
            (qXs' ++ rXs') ⋆
          lcnfHeap objs' ⋆ R) m2 := by
          rw [array64_append, hq'_len]
          try rw [Nat.mul_comm (limbLenNat aVal) 8]
          framecalc using hm2
        rw [hvalR] at hrep hsm hbg
        refine nat_arith_finish 5 hwf hlenA hlenB hlenTot hqr_len hmst hrem hb' ?_ hm2' hQ
        dsimp only [natArithPost, natArithRes]
        refine ⟨hrep, fun o ho => ?_⟩
        by_cases hs : aVal % bVal < 2 ^ 63
        · rw [hsm hs]; exact ho
        · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
          exact List.mem_cons_of_mem _ ho

public theorem lcnf_nat_arith_op123_wp {Γ : Env}
    (hAdd : Γ.Has "bn_add" bnAddSpec) (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (rt op : BitVec 64) (aVal bVal : Nat) (st : RtC0State) (scr : BitVec 64)
    (scrLimbs : List (BitVec 64)) (scrA' scrB' scrOut : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hop : op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8])
    (hlenA : scrA'.length = limbLenNat aVal) (hlenB : scrB'.length = limbLenNat bVal)
    (hvalA : limbsVal (scrA'.take (limbLenNat aVal)) = aVal)
    (hvalB : limbsVal (scrB'.take (limbLenNat bVal)) = bVal)
    (hlenTot : scrA'.length + scrB'.length + scrOut.length = scrLimbs.length)
    (hneed : 2 * (limbLenNat aVal + limbLenNat bVal) + 2 ≤ scrLimbs.length)
    (hna_max : limbLenNat aVal ≤ mpzMaxLimbs) (hnb_max : limbLenNat bVal ≤ mpzMaxLimbs)
    (hok : natArithOk op.toNat aVal bVal scrLimbs.length st)
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal)) scrB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal + limbLenNat bVal))) scrOut ⋆
      lcnfHeap objs ⋆ R) m)
    (hQ : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op.toNat aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (natArithOp123Expr rt op scr aVal bVal) m := by
  have hna_bv : (BitVec.ofNat 64 (limbLenNat aVal)).toNat = limbLenNat aVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hna_max; omega)]
  have hnb_bv : (BitVec.ofNat 64 (limbLenNat bVal)).toNat = limbLenNat bVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hnb_max; omega)]
  have hna_leA : (BitVec.ofNat 64 (limbLenNat aVal)).toNat ≤ scrA'.length := by omega
  have hnb_leB : (BitVec.ofNat 64 (limbLenNat bVal)).toNat ≤ scrB'.length := by omega
  have hvalA' : limbsVal (scrA'.take (BitVec.ofNat 64 (limbLenNat aVal)).toNat) = aVal := by
    rwa [hna_bv]
  have hvalB' : limbsVal (scrB'.take (BitVec.ofNat 64 (limbLenNat bVal)).toNat) = bVal := by
    rwa [hnb_bv]
  have hlenTot' : (scrA' ++ scrB' ++ scrOut).length = scrLimbs.length := by
    simp [hlenA, hlenB]; omega
  have hout_ge : limbLenNat aVal + limbLenNat bVal + 2 ≤ scrOut.length := by omega
  dsimp only [natArithOp123Expr]
  c0_hstraight
  by_cases h1 : op = 1#64
  · subst h1
    apply l2c_wp_jnz_true Γ rfl
    exact lcnf_nat_arith_op1_wp hAdd hFrom rt aVal bVal st scr scrLimbs scrA' scrB' scrOut objs R
      m Q X hwf hlenA hlenB hvalA' hvalB' hna_bv hnb_bv hna_leA hnb_leB hlenTot hout_ge
      hna_max hnb_max hok hm hQ
  · apply l2c_wp_jnz_false Γ (beq_false_of_ne h1)
    c0_hstraight
    by_cases h2 : op = 2#64
    · subst h2
      apply l2c_wp_jnz_true Γ rfl
      exact lcnf_nat_arith_op2_wp hCmp hSub hFrom rt aVal bVal st scr scrLimbs scrA' scrB' scrOut
        objs R m Q X hwf hlenA hlenB hvalA' hvalB' hna_bv hna_leA hnb_leB hlenTot hout_ge hok hm hQ
    · apply l2c_wp_jnz_false Γ (beq_false_of_ne h2)
      c0_hstraight
      by_cases h3 : op = 3#64
      · subst h3
        apply l2c_wp_jnz_true Γ rfl
        exact lcnf_nat_arith_op3_wp hMul hFrom rt aVal bVal st scr scrLimbs scrA' scrB' scrOut
          objs R m Q X hwf hlenA hlenB hvalA' hvalB' hna_bv hnb_bv hna_leA hnb_leB hlenTot hout_ge
          hna_max hnb_max hok hm hQ
      · apply l2c_wp_jnz_false Γ (beq_false_of_ne h3)
        c0_hstraight
        by_cases h4 : op = 4#64
        · subst h4
          apply l2c_wp_jnz_true Γ rfl
          exact lcnf_nat_arith_op4_wp hCmp hDivMod hFrom rt aVal bVal st scr scrLimbs scrA' scrB'
            scrOut objs R m Q X hwf hlenA hlenB hvalA' hvalB' hna_bv hnb_bv hna_leA hnb_leB hlenTot
            hout_ge hna_max hnb_max hok hm hQ
        · apply l2c_wp_jnz_false Γ (beq_false_of_ne h4)
          c0_hstraight
          by_cases h5 : op = 5#64
          · subst h5
            apply l2c_wp_jnz_true Γ rfl
            exact lcnf_nat_arith_op5_wp hCmp hDivMod hFrom rt aVal bVal st scr scrLimbs scrA' scrB'
              scrOut objs R m Q X hwf hlenA hlenB hvalA' hvalB' hna_bv hnb_bv hna_leA hnb_leB
              hlenTot hout_ge hna_max hnb_max hok hm hQ
          · apply l2c_wp_jnz_false Γ (beq_false_of_ne h5)
            have hop678 : op.toNat ∈ [6, 7, 8] := by
              have : op.toNat ≠ 1 ∧ op.toNat ≠ 2 ∧ op.toNat ≠ 3 ∧ op.toNat ≠ 4 ∧ op.toNat ≠ 5 := by
                refine ⟨fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h)),
                  fun h => h2 (BitVec.eq_of_toNat_eq (by simpa using h)),
                  fun h => h3 (BitVec.eq_of_toNat_eq (by simpa using h)),
                  fun h => h4 (BitVec.eq_of_toNat_eq (by simpa using h)),
                  fun h => h5 (BitVec.eq_of_toNat_eq (by simpa using h))⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hop ⊢
              omega
            exact lcnf_nat_arith_op678_wp hCmp rt op aVal bVal st scr scrLimbs scrA' scrB' scrOut
              objs R m Q X hwf hop678 hna_max hnb_max hna_leA hnb_leB hvalA' hvalB' hlenTot' hlenA
              hlenB hm hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
