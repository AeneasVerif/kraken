/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_write_cone_dimacs
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Dimacs.RoundTrip
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# WP Soundness Proof for `cec_write_cone_dimacs` (`Cec.Proofs.ConeSat.cec_write_cone_dimacs`)

Proves `cec_write_cone_dimacs_wp` (`Γ`-parametric `Func.wp` soundness for `cec_write_cone_dimacs`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.Sat
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem wd_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem bv64_add_sub_cancel (a b : BitVec 64) : (a + b) - a = b := by bv_omega

private theorem bv32_add1_lt_wd {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem fit_shift_len {b p e r : Nat} (h : b + p + (e + r) < 2 ^ 64) :
    b + (p + e) + r < 2 ^ 64 := by omega

private theorem dim_len_add_drop {n cap : Nat} (h : n ≤ cap) : n + (cap - n) = cap := by omega

private theorem dim_need_tail_sub {need pref t : Nat} (h : need = pref + t + 2) :
    need - pref = t + 2 := by omega

private theorem dim_need_tail2_sub {need pref e1 e2 e3 e4 : Nat}
    (h : need = pref + e1 + e2 + 2 + e3 + e4 + 2) :
    need - pref = e1 + (e2 + (2 + (e3 + (e4 + 2)))) := by omega

private theorem dim_fit_tail {base pref t need cap : Nat}
    (h1 : need = pref + t + 2) (h2 : need ≤ cap) (h3 : base + cap < 2 ^ 64) :
    pref + t + 2 ≤ 2 ^ 64 ∧ base + pref + t + 2 < 2 ^ 64 := by omega

private theorem dim_fit_tail2 {base pref e1 e2 e3 e4 need cap : Nat}
    (h1 : need = pref + e1 + e2 + 2 + e3 + e4 + 2) (h2 : need ≤ cap) (h3 : base + cap < 2 ^ 64) :
    pref + e1 + e2 + 2 + e3 + e4 + 2 ≤ 2 ^ 64 ∧
      base + pref + e1 + e2 + 2 + e3 + e4 + 2 < 2 ^ 64 := by omega

private theorem dim_step_len_split {need pref step : Nat} (h : pref + step ≤ need) :
    need - pref = step + (need - (pref + step)) := by omega

private theorem dim_pref_fit_step {base pref step need cap : Nat}
    (h1 : pref + step ≤ need) (h2 : need ≤ cap) (h3 : base + cap < 2 ^ 64) :
    base + pref + (step + (need - (pref + step))) < 2 ^ 64 := by omega

private theorem dim_u64_le_of_add_lt {a b : Nat} (h : a + b < 2 ^ 64) : b ≤ 2 ^ 64 := by omega

private theorem dim_vo_mul2_lt {vo : Nat} (h : vo < 2 ^ 31) : vo * 2 < 2 ^ 32 := by omega

private theorem dim_lt_2p31_of_le {v nv : Nat} (h1 : v < nv) (h2 : nv < 0x80000000) :
    v < 2 ^ 31 := by omega

private def dimGateLoopRest (cxPtr : BitVec 64) (s : CecCtxState)
    (l2n : List (BitVec 32)) (dimBs : List UInt8) (need : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array (t := i32) s.local_to_node l2n ⋆
    bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R

private def dimTargetRest (s : CecCtxState)
    (newW : List (BitVec 64)) (l2n cone : List (BitVec 32))
    (dimBs : List UInt8) (need : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
    bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R

@[local framecalc ←] private theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

private theorem wp_writeLitGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (base cur : BitVec 64) (pref : List UInt8) (lit : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length +
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length ≤ 2 ^ 64)
    (hfit : cur.toNat +
      ((encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
        region cur ((encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length + restLen) ⋆
        R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))) ⋆
        region (cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length)
          restLen ⋆ R) m' →
      wp Γ Q X (k (cur + BitVec.ofNat 64
        (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var lit, ()) k) m := by
  have hfit_split :
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length + restLen ≤ 2 ^ 64 := by
    omega
  rw [region_split hfit_split] at hm
  sym =>
    fcall! hWriteLit
    tactic =>
      apply hk _
      rw [hcur] at hm ⊢
      rw [ptr_add_ofNat_assoc]
      change (bytes base (pref ++ encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))) ⋆
        region (base + BitVec.ofNat 64 (pref.length +
          (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length)) restLen ⋆ R) _
      rw [← ptr_add_ofNat_assoc]
      framecalc using hm

private theorem wp_writeEndGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + 2 ≤ 2 ^ 64)
    (hfit : cur.toNat + (2 + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (2 + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ [asciiZero, asciiNewline]) ⋆
        region (cur + 2#64) restLen ⋆ R) m' →
      wp Γ Q X (k (cur + 2#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var cur, ()) k) m := by
  rw [region_split (n1 := 2) (n2 := restLen) (by omega)] at hm
  sym =>
    fcall! hWriteEnd
    tactic =>
      apply hk _
      rw [hcur] at hm ⊢
      framecalc using hm

c0_subexpr! gateLoopSubExpr from cec_write_cone_dimacs_body at
  [ letSkip 2, group, body 0
  , letSkip 1, loadSkip 1, callSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1 ]

c0_subexpr! targetExitSubExpr from cec_write_cone_dimacs_body at
  [ letSkip 2, group, body 0
  , letSkip 1, loadSkip 1, callSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1
  , group, body 0, letSkip 1, jnzF ]

private theorem region_zero_elim {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 0 ⋆ R) m) : R m := by
  rw [region_zero, Std.ExtHashMap.sep_comm, Std.ExtHashMap.sep_emp] at hm
  exact hm

private theorem wp_writeLitStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (base cur : BitVec 64) (pref : List UInt8) (loc restLen : Nat) (hloc : loc < 2 ^ 32)
    (e : List UInt8) (he : e = encodeDimacsLit (dimacsLitOf0 loc))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hfit : base.toNat + pref.length + (e.length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (e.length + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ e) ⋆
        region (base + BitVec.ofNat 64 (pref.length + e.length)) restLen ⋆ R) m' →
      wp Γ Q X (k (base + BitVec.ofNat 64 (pref.length + e.length), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (BitVec.ofNat 32 loc), ()) k) m := by
  have hl : litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 loc)) = dimacsLitOf0 loc :=
    litToDimacs_ofNat hloc
  have hcur_nat : cur.toNat = base.toNat + pref.length := by
    rw [hcur, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := base.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine wp_writeLitGrow hWriteLit base cur pref (BitVec.ofNat 32 loc) restLen R m hcur
    (by change _ ≤ 2 ^ 64; rw [hl, ← he]; omega)
    (by change _ < 2 ^ 64; rw [hl, ← he, hcur_nat]; omega)
    (by rw [hl, ← he]; exact hm) k fun m' hm' => ?_
  rw [hl, ← he, hcur, ptr_add_ofNat_assoc] at hm' ⊢
  exact hk m' hm'

private theorem wp_writeEndStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hfit : base.toNat + pref.length + (2 + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (2 + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ [asciiZero, asciiNewline]) ⋆
        region (base + BitVec.ofNat 64 (pref.length + 2)) restLen ⋆ R) m' →
      wp Γ Q X (k (base + BitVec.ofNat 64 (pref.length + 2), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var cur, ()) k) m := by
  have hcur_nat : cur.toNat = base.toNat + pref.length := by
    rw [hcur, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := base.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine wp_writeEndGrow hWriteEnd base cur pref restLen R m hcur
    (by omega) (by rw [hcur_nat]; omega) hm k fun m' hm' => ?_
  rw [hcur, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ptr_add_ofNat_assoc] at hm' ⊢
  exact hk m' hm'

private theorem range_flatMap_prefix_le {α β : Type} (f : Nat → List α) (g : α → List β)
    {a b : Nat} (hab : a ≤ b) :
    (((List.range a).flatMap f).flatMap g).length ≤
      (((List.range b).flatMap f).flatMap g).length := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.le_of_lt_succ hlt)
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.length_append]
      omega

private theorem wp_writeAndGate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8)
    (oLoc aLoc bLoc restLen : Nat) (ho : oLoc < 2 ^ 32) (ha : aLoc < 2 ^ 32) (hb : bLoc < 2 ^ 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (stepBs : List UInt8)
    (hstep : stepBs = (andGateClauses1 oLoc aLoc bLoc).flatMap encodeDimacsClause)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hfit : base.toNat + pref.length + (stepBs.length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (stepBs.length + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ stepBs) ⋆
        region (base + BitVec.ofNat 64 (pref.length + stepBs.length)) restLen ⋆ R) m' →
      wp Γ Q X (k (base + BitVec.ofNat 64 (pref.length + stepBs.length), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (BitVec.ofNat 32 (oLoc ^^^ 1)), ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var (BitVec.ofNat 32 aLoc), ()) fun p2 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p2.1, ()) fun p3 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32,
          args := (Arg.var (BitVec.ofNat 32 oLoc), Arg.imm 1, ()) } fun on2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p3.1, Arg.var on2.1, ()) fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var (BitVec.ofNat 32 bLoc), ()) fun p5 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p5.1, ()) fun p6 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p6.1, Arg.var (BitVec.ofNat 32 oLoc), ()) fun p7 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32,
          args := (Arg.var (BitVec.ofNat 32 aLoc), Arg.imm 1, ()) } fun an2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p7.1, Arg.var an2.1, ()) fun p8 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32,
          args := (Arg.var (BitVec.ofNat 32 bLoc), Arg.imm 1, ()) } fun bn2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p8.1, Arg.var bn2.1, ()) fun p9 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p9.1, ()) k) m := by
  have hstep' : stepBs =
      encodeDimacsLit (dimacsLitOf0 (oLoc ^^^ 1)) ++
      encodeDimacsLit (dimacsLitOf0 aLoc) ++ [asciiZero, asciiNewline] ++
      encodeDimacsLit (dimacsLitOf0 (oLoc ^^^ 1)) ++
      encodeDimacsLit (dimacsLitOf0 bLoc) ++ [asciiZero, asciiNewline] ++
      encodeDimacsLit (dimacsLitOf0 oLoc) ++
      encodeDimacsLit (dimacsLitOf0 (aLoc ^^^ 1)) ++
      encodeDimacsLit (dimacsLitOf0 (bLoc ^^^ 1)) ++ [asciiZero, asciiNewline] := by
    rw [hstep, andGateClauses1_encode]; simp only [List.append_assoc]
  have hon : oLoc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow ho (by decide)
  have han : aLoc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow ha (by decide)
  have hbn : bLoc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hb (by decide)
  let e1 := encodeDimacsLit (dimacsLitOf0 (oLoc ^^^ 1))
  let e2 := encodeDimacsLit (dimacsLitOf0 aLoc)
  let e3 := [asciiZero, asciiNewline]
  let e4 := encodeDimacsLit (dimacsLitOf0 (oLoc ^^^ 1))
  let e5 := encodeDimacsLit (dimacsLitOf0 bLoc)
  let e6 := [asciiZero, asciiNewline]
  let e7 := encodeDimacsLit (dimacsLitOf0 oLoc)
  let e8 := encodeDimacsLit (dimacsLitOf0 (aLoc ^^^ 1))
  let e9 := encodeDimacsLit (dimacsLitOf0 (bLoc ^^^ 1))
  let e10 := [asciiZero, asciiNewline]
  have hsl : stepBs.length =
      e1.length + e2.length + 2 + e4.length + e5.length + 2 +
        e7.length + e8.length + e9.length + 2 := by
    rw [hstep']; simp only [List.length_append, List.length_cons, List.length_nil, e1, e2, e4, e5,
      e7, e8, e9]
  have hfit' : base.toNat + pref.length +
      (e1.length + (e2.length + (2 + (e4.length + (e5.length + (2 +
        (e7.length + (e8.length + (e9.length + (2 + restLen)))))))))) < 2 ^ 64 := by
    rw [hsl] at hfit; omega
  have hm1 : (bytes base pref ⋆
      region cur (e1.length + (e2.length + (2 + (e4.length + (e5.length + (2 +
        (e7.length + (e8.length + (e9.length + (2 + restLen)))))))))) ⋆ R) m := by
    rw [hsl] at hm
    simpa only [Nat.add_assoc] using hm
  have hfit1 : base.toNat + (pref ++ e1).length +
      (e2.length + (2 + (e4.length + (e5.length + (2 +
        (e7.length + (e8.length + (e9.length + (2 + restLen))))))))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit'
  have hfit2 : base.toNat + (pref ++ e1 ++ e2).length +
      (2 + (e4.length + (e5.length + (2 +
        (e7.length + (e8.length + (e9.length + (2 + restLen)))))))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit1
  have hfit3 : base.toNat + (pref ++ e1 ++ e2 ++ e3).length +
      (e4.length + (e5.length + (2 +
        (e7.length + (e8.length + (e9.length + (2 + restLen))))))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit2
  have hfit4 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4).length +
      (e5.length + (2 + (e7.length + (e8.length + (e9.length + (2 + restLen)))))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit3
  have hfit5 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5).length +
      (2 + (e7.length + (e8.length + (e9.length + (2 + restLen))))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit4
  have hfit6 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6).length +
      (e7.length + (e8.length + (e9.length + (2 + restLen)))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit5
  have hfit7 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7).length +
      (e8.length + (e9.length + (2 + restLen))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit6
  have hfit8 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8).length +
      (e9.length + (2 + restLen)) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit7
  have hfit9 : base.toNat + (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9).length +
      (2 + restLen) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit8
  refine wp_writeLitStep hWriteLit base cur pref (oLoc ^^^ 1) _ hon e1 rfl R m hcur
    hfit' hm1 _ fun m1 hm1' => ?_
  refine wp_writeLitStep hWriteLit base _ (pref ++ e1) aLoc _ ha e2 rfl R m1
    (by simp [List.length_append]) hfit1 hm1' _ fun m2 hm2' => ?_
  refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2) _ R m2
    (by simp [List.length_append, Nat.add_assoc]) hfit2 hm2' _ fun m3 hm3' => ?_
  sym =>
    fsteps
    tactic =>
      rw [bv32_xor1_eq_ofNat ho]
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3)
        (oLoc ^^^ 1) _ hon e4 rfl R m3
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        hfit3 hm3' _ fun m4 hm4' => ?_
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3 ++ e4)
        bLoc _ hb e5 rfl R m4
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        hfit4 hm4' _ fun m5 hm5' => ?_
      refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5) _ R m5
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        hfit5 hm5' _ fun m6 hm6' => ?_
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6)
        oLoc _ ho e7 rfl R m6
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
        hfit6 hm6' _ fun m7 hm7' => ?_
      sym =>
        fsteps
        tactic =>
          rw [bv32_xor1_eq_ofNat ha]
          refine wp_writeLitStep hWriteLit base _
            (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7)
            (aLoc ^^^ 1) _ han e8 rfl R m7
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
            hfit7 hm7' _ fun m8 hm8' => ?_
          sym =>
            fsteps
            tactic =>
              rw [bv32_xor1_eq_ofNat hb]
              refine wp_writeLitStep hWriteLit base _
                (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8)
                (bLoc ^^^ 1) _ hbn e9 rfl R m8
                (congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
                hfit8 hm8' _ fun m9 hm9' => ?_
              refine wp_writeEndStep hWriteEnd base _
                (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9) restLen R m9
                (congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
                hfit9 hm9' _ fun m10 hm10' => ?_
              have hlen2 : [asciiZero, asciiNewline].length = 2 := rfl
              have hptr_fin : base + BitVec.ofNat 64
                  ((pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9).length + 2) =
                  base + BitVec.ofNat 64 (pref.length + stepBs.length) :=
                congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, hlen2, hsl, Nat.add_assoc])
              have hbs_fin : pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 =
                  pref ++ stepBs := by
                rw [hstep']; simp only [List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
              rw [hptr_fin] at hm10' ⊢
              rw [show [asciiZero, asciiNewline] = e10 from rfl, hbs_fin] at hm10'
              exact hk m10 hm10'

private theorem wp_writeTarget1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (tLit : Nat)
    (ht_lt : tLit < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (te : List UInt8) (hte : te = encodeDimacsLit (dimacsLitOf0 tLit))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (_hpref_fit : pref.length + te.length + 2 ≤ 2 ^ 64)
    (hfit : base.toNat + pref.length + te.length + 2 < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (te.length + 2) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ (te ++ [asciiZero, asciiNewline])) ⋆
        region (base + BitVec.ofNat 64 (pref.length + te.length + 2)) 0 ⋆ R) m' →
      wp Γ Q X (k (base + BitVec.ofNat 64 (pref.length + te.length + 2), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (BitVec.ofNat 32 tLit), ()) fun p1 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p1.1, ()) k) m := by
  refine wp_writeLitStep hWriteLit base cur pref tLit 2 ht_lt te hte R m hcur
    (by omega) hm _ fun m1 hm1 => ?_
  refine wp_writeEndStep hWriteEnd base _ (pref ++ te) 0 R m1
    (by simp [List.length_append]) (by simp [List.length_append]; omega) hm1 _ fun m2 hm2 => ?_
  simp only [List.length_append, Nat.add_assoc] at hm2 ⊢
  rw [List.append_assoc] at hm2
  exact hk m2 hm2

private theorem wp_writeTarget2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (tl rl : Nat)
    (htl : tl < 2 ^ 32) (hrl : rl < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (e1 e2 e3 e4 : List UInt8)
    (he1 : e1 = encodeDimacsLit (dimacsLitOf0 tl))
    (he2 : e2 = encodeDimacsLit (dimacsLitOf0 rl))
    (he3 : e3 = encodeDimacsLit (dimacsLitOf0 (tl ^^^ 1)))
    (he4 : e4 = encodeDimacsLit (dimacsLitOf0 (rl ^^^ 1)))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (_hpref_fit : pref.length + e1.length + e2.length + 2 + e3.length + e4.length + 2 ≤ 2 ^ 64)
    (hfit : base.toNat + pref.length +
      e1.length + e2.length + 2 + e3.length + e4.length + 2 < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur
      (e1.length + (e2.length + (2 + (e3.length + (e4.length + 2))))) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ (e1 ++ e2 ++ [asciiZero, asciiNewline] ++
        e3 ++ e4 ++ [asciiZero, asciiNewline])) ⋆
        region (base + BitVec.ofNat 64
          (pref.length + e1.length + e2.length + 2 + e3.length + e4.length + 2)) 0 ⋆ R) m' →
      wp Γ Q X (k (base + BitVec.ofNat 64
        (pref.length + e1.length + e2.length + 2 + e3.length + e4.length + 2), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (BitVec.ofNat 32 tl), ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var (BitVec.ofNat 32 rl), ()) fun p2 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p2.1, ()) fun p3 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32,
          args := (Arg.var (BitVec.ofNat 32 tl), Arg.imm 1, ()) } fun ntl =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p3.1, Arg.var ntl.1, ()) fun p4 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.xor i32,
          args := (Arg.var (BitVec.ofNat 32 rl), Arg.imm 1, ()) } fun nrl =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var nrl.1, ()) fun p5 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p5.1, ()) k) m := by
  have htx : tl ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow htl (by decide : 1 < 2 ^ 32)
  have hrx : rl ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hrl (by decide : 1 < 2 ^ 32)
  have hfit0 : base.toNat + pref.length +
      (e1.length + (e2.length + (2 + (e3.length + (e4.length + 2))))) < 2 ^ 64 := by
    simpa only [Nat.add_assoc] using hfit
  have hfit1 : base.toNat + (pref ++ e1).length +
      (e2.length + (2 + (e3.length + (e4.length + 2)))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit0
  have hfit2 : base.toNat + (pref ++ e1 ++ e2).length +
      (2 + (e3.length + (e4.length + 2))) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit1
  have hfit3 : base.toNat + (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline]).length +
      (e3.length + (e4.length + 2)) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit2
  have hfit4 : base.toNat + (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3).length +
      (e4.length + 2) < 2 ^ 64 := by
    rw [List.length_append]; exact fit_shift_len hfit3
  have hfit5 : base.toNat + (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4).length +
      (2 + 0) < 2 ^ 64 := by
    rw [List.length_append, Nat.add_zero]; exact fit_shift_len hfit4
  refine wp_writeLitStep hWriteLit base cur pref tl _ htl e1 he1 R m hcur
    hfit0 hm _ fun m1 hm1 => ?_
  refine wp_writeLitStep hWriteLit base _ (pref ++ e1) rl _ hrl e2 he2 R m1
    (by simp [List.length_append]) hfit1 hm1 _ fun m2 hm2 => ?_
  refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2) _ R m2
    (by simp [List.length_append, Nat.add_assoc]) hfit2 hm2 _ fun m3 hm3 => ?_
  sym =>
    fsteps
    tactic =>
      rw [bv32_xor1_eq_ofNat htl]
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline])
        (tl ^^^ 1) _ htx e3 he3 R m3
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, List.length_cons, List.length_nil]))
        hfit3 hm3 _ fun m4 hm4 => ?_
      sym =>
        fsteps
        tactic =>
          rw [bv32_xor1_eq_ofNat hrl]
          refine wp_writeLitStep hWriteLit base _
            (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3)
            (rl ^^^ 1) _ hrx e4 he4 R m4
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, List.length_cons, List.length_nil]))
            hfit4 hm4 _ fun m5 hm5 => ?_
          refine wp_writeEndStep hWriteEnd base _
            (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4) 0 R m5
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, List.length_cons, List.length_nil]))
            hfit5 hm5 _ fun m6 hm6 => ?_
          have hptr_fin : base + BitVec.ofNat 64
              ((pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4).length + 2) =
              base + BitVec.ofNat 64
                (pref.length + e1.length + e2.length + 2 + e3.length + e4.length + 2) :=
            congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, List.length_cons, List.length_nil])
          have hbs_fin : pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4 ++
              [asciiZero, asciiNewline] =
              pref ++ (e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4 ++
                [asciiZero, asciiNewline]) := by
            simp only [List.append_assoc]
          rw [hptr_fin] at hm6 ⊢
          rw [hbs_fin] at hm6
          exact hk m6 hm6

/-! ## Top-Level DIMACS Serialization Definitions -/

private def coneDimacsNcNat (rhs : BitVec 32) (nCone : Nat) : Nat :=
  3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2)

private def coneDimacsHdrBs (nv ncNat : Nat) : List UInt8 :=
  dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++ natToBytes ncNat ++ [asciiNewline]

private def coneGateClausesFn (newW : List (BitVec 64)) (n2l cone : List (BitVec 32))
    (i : Nat) : List (CNF.Clause Nat) :=
  let nd := (cone[i]?.getD 0#32).toNat
  let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
  let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
  let aLoc := (mapLocalLit n2l l0).toNat
  let bLoc := (mapLocalLit n2l l1).toNat
  andGateClauses1 oLoc aLoc bLoc

private def conePrefGateBs (hdrBs : List UInt8) (newW : List (BitVec 64))
    (n2l cone : List (BitVec 32)) (k : Nat) : List UInt8 :=
  hdrBs ++ ((List.range k).flatMap (coneGateClausesFn newW n2l cone)).flatMap encodeDimacsClause

private theorem coneFullBs_parse {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {lhs rhs : BitVec 32} {nCone nv : Nat}
    (hcap_bd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hncone_le : nCone ≤ s.new_len.toNat)
    (hlhs_ge2 : 2 ≤ lhs.toNat)
    (hpm : ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n)
    (hinv : ConeAssignedInv s newW n2l l2n cone
      (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone nv) :
    Kissat.Ref.parseDimacs
      (coneDimacsHdrBs nv (coneDimacsNcNat rhs nCone) ++
        (coneCnfClauses1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone).flatMap
          encodeDimacsClause) =
      some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone) := by
  have hnv_le_cap : nv ≤ s.new_cap.toNat := Nat.le_trans hpm.2.2.1 hpm.2.2.2.1
  have hnv_half : nv < 0x80000000 := by
    have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
    omega
  have hnc_cls_lt : (coneCnfClauses1 newW n2l cone
      (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone).length < Kissat.Ref.dimacsBound := by
    rw [coneCnfClauses1_length newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone]
    have := cecMaxNodes_add_4out_3mul_lt
    have hnew_len_le : s.new_len.toNat ≤ s.new_cap.toNat := hpm.2.2.2.1
    have hdb : 2 ≤ Kissat.Ref.dimacsBound := by decide
    split <;> omega
  have hnv_db : nv < Kissat.Ref.dimacsBound := by
    have := cecMaxNodes_add_4out_3mul_lt
    have hdb : cecMaxNodesNat + 4 * cecMaxOutNat < Kissat.Ref.dimacsBound := by decide
    omega
  dsimp only [coneDimacsHdrBs, coneDimacsNcNat, coneCnf1]
  have hlen_cls := coneCnfClauses1_length newW n2l cone
    (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone
  simp only [UInt32.toNat_ofBitVec] at hlen_cls
  rw [← hlen_cls]
  exact Dimacs.parseDimacs_encodeDimacsWithMv nv _ hnv_db hnc_cls_lt
    (coneCnfClauses1_lit_bounds hinv hnv_half hlhs_ge2)

/-! ## `cec_write_cone_dimacs_wp` -/

private theorem wp_write_dimacs_finish
    {cxPtr : BitVec 64} {lhs rhs nCone : BitVec 32}
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {dimBs fullBs : List UInt8} {need : Nat} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hneed_len : need = fullBs.length)
    (hcap_dim : need ≤ s.dimacs_cap.toNat)
    (hdim_len : dimBs.length = s.dimacs_cap.toNat)
    (hparse_full : Kissat.Ref.parseDimacs fullBs =
      some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat))
    (hQ : ∀ (written : BitVec 64) (dimBs' : List UInt8) (m' : Mem 64),
      written = BitVec.ofNat 64 need →
      dimBs'.length = s.dimacs_cap.toNat →
      Kissat.Ref.parseDimacs (dimBs'.take need) =
        some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
      Q (written, PUnit.unit) m')
    (pfin : BitVec 64) (mfin : Mem 64)
    (hpfin : pfin = s.dimacs_buf + BitVec.ofNat 64 need)
    (hmfin : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf fullBs ⋆ region pfin 0 ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) mfin) :
    Q (pfin - s.dimacs_buf, ()) mfin := by
  have hfit_full : fullBs.length ≤ 2 ^ 64 :=
    hneed_len ▸ Nat.le_trans hcap_dim (Nat.le_trans (Nat.le_of_lt s.dimacs_cap.isLt) (by decide))
  have hret_sub : (s.dimacs_buf + BitVec.ofNat 64 need) - s.dimacs_buf =
      BitVec.ofNat 64 need := bv64_add_sub_cancel s.dimacs_buf (BitVec.ofNat 64 need)
  have hmfin' : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf fullBs ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) mfin :=
    region_zero_elim (a := pfin) (wd_sep_of_eq hmfin (by ac_rfl))
  have hmfin_bm : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf fullBs ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) mfin := by
    have hm1 : (bytes s.dimacs_buf fullBs ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆
          (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R))) mfin :=
      wd_sep_of_eq hmfin' (by ac_rfl)
    have hm2 : (bytesMem s.dimacs_buf fullBs ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆
          (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R))) mfin :=
      sep_mono (fun _ => bytes_to_bytesMem hfit_full) hm1
    exact wd_sep_of_eq hm2 (by ac_rfl)
  let dimBs' := fullBs ++ dimBs.drop need
  have hdim'_len : dimBs'.length = s.dimacs_cap.toNat := by
    dsimp only [dimBs']
    rw [List.length_append, List.length_drop, ← hneed_len, hdim_len]
    exact dim_len_add_drop hcap_dim
  have hdim'_take : dimBs'.take need = fullBs := by
    dsimp only [dimBs']
    rw [List.take_append_of_le_length (hneed_len ▸ Nat.le_refl _),
      List.take_of_length_le (hneed_len ▸ Nat.le_refl _)]
  have hm_join :
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) mfin := by
    rw [coneMapMem, cecCtxMem_eq_At]
    dsimp only [dimBs']
    rw [← bytesMem_join (by rw [← hneed_len] :
      s.dimacs_buf + BitVec.ofNat 64 need = s.dimacs_buf + BitVec.ofNat 64 fullBs.length)]
    rw [show (toCecCtx s).At cxPtr = (toCecCtx s).toBytes.At cxPtr from rfl]
    exact wd_sep_of_eq hmfin_bm (by ac_rfl)
  rw [hpfin, hret_sub]
  exact hQ (BitVec.ofNat 64 need) dimBs' mfin rfl hdim'_len (hdim'_take ▸ hparse_full) hm_join

private theorem wp_write_target_ret (Γ : Env)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    {cxPtr p : BitVec 64} {lhs rhs nCone : BitVec 32}
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {dimBs fullBs prefBs : List UInt8} {need : Nat} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {ml : Mem 64}
    (hneed_len : need = fullBs.length)
    (hcap_dim : need ≤ s.dimacs_cap.toNat)
    (hdim_fit : s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64)
    (hdim_len : dimBs.length = s.dimacs_cap.toNat)
    (hfull_eq_gate : prefBs ++
      (targetClauses1 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
        (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat rhs.toNat).flatMap
        encodeDimacsClause = fullBs)
    (hparse_full : Kissat.Ref.parseDimacs fullBs =
      some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat))
    (hmap_lhs : 2 ≤ lhs.toNat → ∃ vt, n2l[lhs.toNat / 2]? = some vt)
    (hmap_rhs : 2 ≤ rhs.toNat → ∃ vr, n2l[rhs.toNat / 2]? = some vr)
    (hlhs_ge2 : 2 ≤ lhs.toNat)
    (hp_eq : p = s.dimacs_buf + BitVec.ofNat 64 prefBs.length)
    (_hpref_le : prefBs.length ≤ need)
    (hml : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆
      bytes s.dimacs_buf prefBs ⋆
      region p (need - prefBs.length) ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) ml)
    (hQ : ∀ (written : BitVec 64) (dimBs' : List UInt8) (m' : Mem 64),
      written = BitVec.ofNat 64 need →
      dimBs'.length = s.dimacs_cap.toNat →
      Kissat.Ref.parseDimacs (dimBs'.take need) =
        some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
      Q (written, PUnit.unit) m') :
    wp Γ Q X (targetExitSubExpr cxPtr lhs rhs s.node_to_local p) ml := by
  have htl_n : lhs.toNat / 2 < n2l.length := by
    obtain ⟨vt, hn2l_t⟩ := hmap_lhs hlhs_ge2
    exact (List.getElem?_eq_some_iff.mp hn2l_t).1
  have htl_n' : (lhs >>> 1).toNat < n2l.length := by
    rw [bv32_ushr1_div2]; exact htl_n
  have htl_bv : (n2l[lhs.toNat / 2]'htl_n <<< 1) ||| (lhs &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat :=
    bv32_shl1_or_and1_raw htl_n
  have hmlT : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array (t := i32) s.node_to_local n2l ⋆
      bytes s.dimacs_buf prefBs ⋆ region p (need - prefBs.length) ⋆
      dimTargetRest s newW l2n cone dimBs need R) ml := by
    unfold dimTargetRest; exact wd_sep_of_eq hml (by ac_rfl)
  clear hml
  unfold targetExitSubExpr
  by_cases hr1 : rhs.toNat ≤ 1
  · have hc_true : decide (rhs ≤ 1#32) = true := by
      rw [decide_eq_true_iff]
      change rhs.toNat ≤ (1#32).toNat
      simpa [show (1#32 : BitVec 32).toNat = 1 from rfl] using hr1
    sym =>
      fsteps
      tactic =>
        dsimp only
        simp only [bv32_ushr1_div2, htl_bv, bv32_xor_rhs_and1
          (UInt32.toNat_lt _) (UInt32.ofBitVec rhs)]
        let tLit := (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^ rhs.toNat % 2
        let te := encodeDimacsLit (dimacsLitOf0 tLit)
        have ht_lt : tLit < 2 ^ 32 := Nat.xor_lt_two_pow (UInt32.toNat_lt _)
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
        have htail : fullBs = prefBs ++ (te ++ [asciiZero, asciiNewline]) := by
          rw [← hfull_eq_gate, targetClauses1_encode]
          simp only [hr1, ↓reduceIte]; rfl
        have hneed_tail : need = prefBs.length + te.length + 2 := by
          rw [hneed_len, htail, List.length_append, List.length_append]
          simp only [List.length_cons, List.length_nil, Nat.add_assoc]
        have ⟨hpf, hft⟩ := dim_fit_tail hneed_tail hcap_dim hdim_fit
        rw [dim_need_tail_sub hneed_tail] at hmlT
        refine wp_writeTarget1 hWriteLit hWriteEnd s.dimacs_buf p
          prefBs tLit ht_lt
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array (t := i32) s.node_to_local n2l ⋆
            dimTargetRest s newW l2n cone dimBs need R)
          ml te rfl hp_eq hpf hft (wd_sep_of_eq hmlT (by ac_rfl)) _
          fun m2 hm2 => ?_
        rw [← hneed_tail, ← htail] at hm2
        sym =>
          fsteps
          tactic =>
            unfold dimTargetRest at hm2
            exact wp_write_dimacs_finish hneed_len hcap_dim hdim_len hparse_full hQ _ m2
              (by rw [← hneed_tail])
              (by rw [← hneed_tail]; exact wd_sep_of_eq hm2 (by ac_rfl))
  · obtain ⟨vr, hn2l_r⟩ := hmap_rhs (Nat.lt_of_not_le hr1)
    have hrl_n : rhs.toNat / 2 < n2l.length :=
      (List.getElem?_eq_some_iff.mp hn2l_r).1
    have hrl_n' : (rhs >>> 1).toNat < n2l.length := by
      rw [bv32_ushr1_div2]; exact hrl_n
    have hrl_bv : (n2l[rhs.toNat / 2]'hrl_n <<< 1) ||| (rhs &&& (1 : BitVec 32)) =
        BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat :=
      bv32_shl1_or_and1_raw hrl_n
    sym =>
      fsteps
      tactic =>
        let tl := (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
        let rl := (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat
        have htl_lt : tl < 2 ^ 32 := UInt32.toNat_lt _
        have hrl_lt : rl < 2 ^ 32 := UInt32.toNat_lt _
        let e1 := encodeDimacsLit (dimacsLitOf0 tl)
        let e2 := encodeDimacsLit (dimacsLitOf0 rl)
        let e3 := encodeDimacsLit (dimacsLitOf0 (tl ^^^ 1))
        let e4 := encodeDimacsLit (dimacsLitOf0 (rl ^^^ 1))
        have htail : fullBs = prefBs ++
            (e1 ++ e2 ++ [asciiZero, asciiNewline] ++
             e3 ++ e4 ++ [asciiZero, asciiNewline]) := by
          rw [← hfull_eq_gate, targetClauses1_encode]
          simp only [hr1, ↓reduceIte, List.append_assoc]; rfl
        have hneed_tail : need =
            prefBs.length + e1.length + e2.length + 2 + e3.length + e4.length + 2 := by
          have hlen2 : [asciiZero, asciiNewline].length = 2 := rfl
          rw [hneed_len, htail]
          simp only [List.length_append, hlen2, Nat.add_assoc]
        have ⟨hpf, hft⟩ := dim_fit_tail2 hneed_tail hcap_dim hdim_fit
        rw [dim_need_tail2_sub hneed_tail] at hmlT
        dsimp only
        simp only [bv32_ushr1_div2, htl_bv, hrl_bv]
        rw [show (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat = tl from rfl,
          show (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat = rl from rfl]
        refine wp_writeTarget2 hWriteLit hWriteEnd s.dimacs_buf p
          prefBs tl rl htl_lt hrl_lt
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array (t := i32) s.node_to_local n2l ⋆
            dimTargetRest s newW l2n cone dimBs need R) ml
          e1 e2 e3 e4 rfl rfl rfl rfl hp_eq hpf hft
          (wd_sep_of_eq hmlT (by ac_rfl)) _ fun m6 hm6 => ?_
        rw [← hneed_tail, ← htail] at hm6
        sym =>
          fsteps
          tactic =>
            unfold dimTargetRest at hm6
            exact wp_write_dimacs_finish hneed_len hcap_dim hdim_len hparse_full hQ _ m6
              (by rw [← hneed_tail])
              (by rw [← hneed_tail]; exact wd_sep_of_eq hm6 (by ac_rfl))

private theorem wp_write_gate_loop (Γ : Env)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    {cxPtr : BitVec 64} {lhs rhs nCone : BitVec 32}
    {s : CecCtxState} {newW : List (BitVec 64)} {n2l l2n cone : List (BitVec 32)}
    {dimBs hdrBs fullBs : List UInt8} {need : Nat} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m0 : Mem 64}
    (hneed_len : need = fullBs.length)
    (hcap_dim : need ≤ s.dimacs_cap.toNat)
    (hdim_fit : s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64)
    (hdim_len : dimBs.length = s.dimacs_cap.toNat)
    (hfull_eq_gate : conePrefGateBs hdrBs newW n2l cone nCone.toNat ++
      (targetClauses1 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
        (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat rhs.toNat).flatMap
        encodeDimacsClause = fullBs)
    (hparse_full : Kissat.Ref.parseDimacs fullBs =
      some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat))
    (hmap_lhs : 2 ≤ lhs.toNat → ∃ vt, n2l[lhs.toNat / 2]? = some vt)
    (hmap_rhs : 2 ≤ rhs.toNat → ∃ vr, n2l[rhs.toNat / 2]? = some vr)
    (hlhs_ge2 : 2 ≤ lhs.toNat)
    (hgates : ∀ i < nCone.toNat, ∃ nd l0 l1,
      cone[i]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      2 ≤ l0.toNat ∧ 2 ≤ l1.toNat ∧ l0.toNat / 2 < nd.toNat ∧ l1.toNat / 2 < nd.toNat)
    (hmap : ∀ i < nCone.toNat, ∃ nd l0 l1,
      cone[i]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      (∃ vo, n2l[nd.toNat]? = some vo ∧ vo.toNat < 2 ^ 31) ∧
      (∃ va, n2l[l0.toNat / 2]? = some va) ∧
      (∃ vb, n2l[l1.toNat / 2]? = some vb))
    (hhdr_le_need : hdrBs.length ≤ need)
    (hm0 : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf hdrBs ⋆
      region (s.dimacs_buf + BitVec.ofNat 64 hdrBs.length) (need - hdrBs.length) ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) m0)
    (hQ : ∀ (written : BitVec 64) (dimBs' : List UInt8) (m' : Mem 64),
      written = BitVec.ofNat 64 need →
      dimBs'.length = s.dimacs_cap.toNat →
      Kissat.Ref.parseDimacs (dimBs'.take need) =
        some (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
      Q (written, PUnit.unit) m') :
    wp Γ Q X (gateLoopSubExpr cxPtr lhs rhs nCone
      (s.dimacs_buf + BitVec.ofNat 64 hdrBs.length) s.cone_buf s.new_aig s.node_to_local) m0 := by
  unfold gateLoopSubExpr
  fwhile (proj := fun st : Tup Val [i64, i32] => st)
    (μ := fun st => nCone.toNat - st.2.1.toNat)
    (inv := fun st => st.2.1.toNat ≤ nCone.toNat ∧
      (conePrefGateBs hdrBs newW n2l cone st.2.1.toNat).length ≤ need ∧
      st.1 = s.dimacs_buf +
        BitVec.ofNat 64 (conePrefGateBs hdrBs newW n2l cone st.2.1.toNat).length)
    (mem := fun st =>
      array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.cone_buf cone ⋆
        bytes s.dimacs_buf (conePrefGateBs hdrBs newW n2l cone st.2.1.toNat) ⋆
        region st.1
          (need - (conePrefGateBs hdrBs newW n2l cone st.2.1.toNat).length))
    (R := dimGateLoopRest cxPtr s l2n dimBs need R)
  · sym =>
      fsteps_nogrp
      · tactic =>
          refine ⟨Nat.zero_le _, ?_, ?_⟩
          · simpa [conePrefGateBs] using hhdr_le_need
          · simp [conePrefGateBs]
      · tactic =>
          rw [show conePrefGateBs hdrBs newW n2l cone (BitVec.toNat 0) = hdrBs by
            simp [conePrefGateBs]]
          unfold dimGateLoopRest
          exact wd_sep_of_eq hm0 (by ac_rfl)
  · rename_i J2 st ml hml _hih hi_le hpref_le hp_eq
    rcases st with ⟨p, i, ⟨⟩⟩
    sym =>
      fstep
      fstep
      · tactic =>
          clear hparse_full hmap_lhs hmap_rhs hlhs_ge2 hQ hdim_len
          have hi_lt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
          obtain ⟨nd, l0, l1, hci, hwg, hl0_ge, hl1_ge, hl0_lt, hl1_lt⟩ := hgates i.toNat hi_lt
          obtain ⟨nd', l0', l1', hci', hwg', ⟨vo, hn2l_o, hvo⟩,
            ⟨va, hn2l_a⟩, ⟨vb, hn2l_b⟩⟩ := hmap i.toNat hi_lt
          have hnd_eq : nd = nd' := Option.some.inj (by rw [← hci, hci'])
          subst hnd_eq
          rw [hwg] at hwg'; injection hwg' with hw_eq
          have h01 : l0 = l0' ∧ l1 = l1' := by
            have hd := congrArg decodeGate64 hw_eq
            rw [decodeGate64_encodeGate64, decodeGate64_encodeGate64] at hd
            exact ⟨(Prod.ext_iff.mp hd).1, (Prod.ext_iff.mp hd).2⟩
          rcases h01 with ⟨rfl, rfl⟩
          have hi_cone : i.toNat < cone.length := (List.getElem?_eq_some_iff.mp hci).1
          have hci_get : cone[i.toNat]'hi_cone = nd :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hci])
          have hnd_w : nd.toNat < newW.length := (List.getElem?_eq_some_iff.mp hwg).1
          have hnd_n : nd.toNat < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_o).1
          have ha_n : l0.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_a).1
          have hb_n : l1.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_b).1
          have hwg_get : newW[nd.toNat]'hnd_w = encodeGate64 l0 l1 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_w, hwg])
          have hlo_eq : BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295) =
              l0.toBitVec := by
            rw [hwg_get]; exact encodeGate64_lo_u32 l0 l1
          have hhi_eq : BitVec.setWidth 32 (newW[nd.toNat]'hnd_w >>> 32) = l1.toBitVec := by
            rw [hwg_get]; exact encodeGate64_hi_u32 l0 l1
          have ho_bv : n2l[nd.toNat]'hnd_n <<< 1 = BitVec.ofNat 32 (vo.toNat * 2) := by
            have h1 : n2l[nd.toNat]'hnd_n = vo :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_n, hn2l_o])
            rw [h1]; exact bv32_shl1_eq_ofNat hvo
          have ha_bv : (n2l[l0.toNat / 2]'ha_n <<< 1) ||| (l0.toBitVec &&& (1 : BitVec 32)) =
              BitVec.ofNat 32 (mapLocalLit n2l l0).toNat :=
            bv32_shl1_or_and1_raw ha_n
          have hb_bv : (n2l[l1.toNat / 2]'hb_n <<< 1) ||| (l1.toBitVec &&& (1 : BitVec 32)) =
              BitVec.ofNat 32 (mapLocalLit n2l l1).toNat :=
            bv32_shl1_or_and1_raw hb_n
          have hlo_eq64 : BitVec.setWidth 32 (newW[nd.toNat]'hnd_w &&& 4294967295#64) =
              l0.toBitVec := hlo_eq
          have hnd_get' : (cone[i.toNat]'hi_cone).toNat = nd.toNat := by rw [hci_get]
          have hnd_w' : (cone[i.toNat]'hi_cone).toNat < newW.length := by
            rw [hci_get]; exact hnd_w
          have hnd_n' : (cone[i.toNat]'hi_cone).toNat < n2l.length := by
            rw [hci_get]; exact hnd_n
          have ha_n' : (BitVec.setWidth 32
              (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w' &&& 4294967295#64) >>> 1).toNat <
              n2l.length := by
            simp only [hci_get, hlo_eq64, bv32_ushr1_div2]; exact ha_n
          have hb_n' : (BitVec.setWidth 32
              (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w' >>> 32) >>> 1).toNat < n2l.length := by
            simp only [hci_get, hhi_eq, bv32_ushr1_div2]; exact hb_n
          let oLoc := vo.toNat * 2
          let aLoc := (mapLocalLit n2l l0).toNat
          let bLoc := (mapLocalLit n2l l1).toNat
          let stepBs := (andGateClauses1 oLoc aLoc bLoc).flatMap encodeDimacsClause
          have hpref_next : conePrefGateBs hdrBs newW n2l cone (i.toNat + 1) =
              conePrefGateBs hdrBs newW n2l cone i.toNat ++ stepBs := by
            dsimp only [conePrefGateBs]
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.flatMap_append, List.append_assoc]
            congr 1; congr 1
            dsimp only [coneGateClausesFn, stepBs, oLoc, aLoc, bLoc]
            rw [hci, Option.getD_some, hwg, Option.getD_some,
              decodeGate64_encodeGate64, hn2l_o, Option.getD_some, Nat.mul_comm vo.toNat 2]
          have hpref_next_le :
              (conePrefGateBs hdrBs newW n2l cone (i.toNat + 1)).length ≤ need := by
            rw [hneed_len, ← hfull_eq_gate]
            dsimp only [conePrefGateBs]
            have hsub := range_flatMap_prefix_le
              (coneGateClausesFn newW n2l cone) encodeDimacsClause (Nat.succ_le_of_lt hi_lt)
            simp only [List.length_append]
            exact Nat.le_trans (Nat.add_le_add_left hsub _) (Nat.le_add_right _ _)
          have hpref_add_le :
              (conePrefGateBs hdrBs newW n2l cone i.toNat).length + stepBs.length ≤ need := by
            rwa [hpref_next, List.length_append] at hpref_next_le
          have hlen_split : need - (conePrefGateBs hdrBs newW n2l cone i.toNat).length =
              stepBs.length +
                (need - (conePrefGateBs hdrBs newW n2l cone (i.toNat + 1)).length) := by
            rw [hpref_next, List.length_append]; exact dim_step_len_split hpref_add_le
          rw [hlen_split] at hml
          have ho_lt : oLoc < 2 ^ 32 := dim_vo_mul2_lt hvo
          have ha_lt : aLoc < 2 ^ 32 := UInt32.toNat_lt _
          have hb_lt : bLoc < 2 ^ 32 := UInt32.toNat_lt _
          have hi1 : (i + 1).toNat = i.toNat + 1 := bv32_add1_lt_wd hi_lt
          sym =>
            fsteps
            tactic =>
              dsimp only
              simp only [hci_get, hlo_eq, hlo_eq64, hhi_eq, ho_bv,
                bv32_ushr1_div2, UInt32.toNat_toBitVec, ha_bv, hb_bv]
              rw [show vo.toNat * 2 = oLoc from rfl,
                show (mapLocalLit n2l l0).toNat = aLoc from rfl,
                show (mapLocalLit n2l l1).toNat = bLoc from rfl,
                bv32_xor1_eq_ofNat ho_lt]
              refine wp_writeAndGate hWriteLit hWriteEnd s.dimacs_buf p
                (conePrefGateBs hdrBs newW n2l cone i.toNat) oLoc aLoc bLoc
                (need - (conePrefGateBs hdrBs newW n2l cone (i.toNat + 1)).length)
                ho_lt ha_lt hb_lt
                (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
                  array (t := i32) s.cone_buf cone ⋆
                  dimGateLoopRest cxPtr s l2n dimBs need R) ml stepBs rfl hp_eq
                (by rw [hpref_next, List.length_append]
                    exact dim_pref_fit_step hpref_add_le hcap_dim hdim_fit)
                (wd_sep_of_eq hml (by ac_rfl)) _ fun m_step hm_step => ?_
              sym =>
                fsteps
                · tactic => rw [hi1]; exact Nat.sub_succ_lt_self nCone.toNat i.toNat hi_lt
                · tactic =>
                    refine ⟨by rw [hi1]; exact Nat.succ_le_of_lt hi_lt,
                      by rw [hi1]; exact hpref_next_le,
                      (by rw [hi1, hpref_next, List.length_append])⟩
                · tactic =>
                    rw [hi1, hpref_next]
                    rw [hpref_next] at hm_step
                    exact wd_sep_of_eq hm_step (by ac_rfl)
      · tactic =>
          have hi_eq : i.toNat = nCone.toNat :=
            Nat.le_antisymm hi_le (Nat.le_of_not_lt ‹¬ i.toNat < nCone.toNat›)
          rw [hi_eq] at hpref_le hp_eq hml
          unfold dimGateLoopRest at hml
          exact wp_write_target_ret Γ hWriteLit hWriteEnd hneed_len hcap_dim
            hdim_fit hdim_len hfull_eq_gate hparse_full hmap_lhs hmap_rhs
            hlhs_ge2 hp_eq hpref_le (wd_sep_of_eq hml (by ac_rfl)) hQ

/-- WP soundness proof for `cec_write_cone_dimacs` against `cecWriteConeDimacsSpec`. -/
public theorem cec_write_cone_dimacs_wp (Γ : Env)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, cecWriteConeDimacsSpec xs m Q X →
      Func.wp Γ cec_write_cone_dimacs_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, nv, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, dimBs, need, R,
      hneed, hcap_dim, hdim_fit, hdim_len, hinv, hm, hQ⟩
  have hinv_copy := hinv
  rcases hinv with ⟨hcap_bd, hncone_le, hlhs_ge2, hpm, hgates, hmap, hmap_lhs, hmap_rhs, hnv_pos⟩
  have hnv_le_cap : nv.toNat ≤ s.new_cap.toNat := Nat.le_trans hpm.2.2.1 hpm.2.2.2.1
  have hn2l_len : n2l.length = s.new_cap.toNat := hpm.1
  have hnv_half : nv.toNat < 0x80000000 := by
    have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
    omega
  have h3nc_lt : 3 * nCone.toNat + 2 < 2 ^ 32 := by
    have := cecMaxNodes_add_4out_3mul_lt
    have hnew_len_le : s.new_len.toNat ≤ s.new_cap.toNat := hpm.2.2.2.1
    have hdb : Kissat.Ref.dimacsBound < 2 ^ 32 := by decide
    omega
  obtain ⟨ncNat, hncNat_def⟩ : ∃ x : Nat, x = coneDimacsNcNat rhs nCone.toNat := ⟨_, rfl⟩
  obtain ⟨hdrBs, hhdrBs_def⟩ : ∃ x : List UInt8, x = coneDimacsHdrBs nv.toNat ncNat := ⟨_, rfl⟩
  obtain ⟨fullBs, hfullBs_def⟩ : ∃ x : List UInt8,
      x = hdrBs ++ (coneCnfClauses1 newW n2l cone (UInt32.ofBitVec lhs)
        (UInt32.ofBitVec rhs) nCone.toNat).flatMap encodeDimacsClause := ⟨_, rfl⟩
  have hneed_len : need = fullBs.length := by
    rw [hneed, hfullBs_def, hhdrBs_def, hncNat_def]
    exact coneDimacsLenNat_eq_encode_length newW n2l cone
      (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat
  have hfull_eq_gate : conePrefGateBs hdrBs newW n2l cone nCone.toNat ++
      (targetClauses1 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
        (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat rhs.toNat).flatMap
        encodeDimacsClause = fullBs := by
    rw [hfullBs_def]
    dsimp only [conePrefGateBs, coneCnfClauses1, coneGateClausesFn]
    rw [List.flatMap_append, List.append_assoc]
    rfl
  have hneed_le_dim : need ≤ dimBs.length := hdim_len.symm ▸ hcap_dim
  have hdim_split := bytesMem_split s.dimacs_buf dimBs hneed_le_dim
  rw [coneMapMem, cecCtxMem_eq_At, hdim_split] at hm
  have htake_len : (dimBs.take need).length = need := by
    simp [List.length_take, Nat.min_eq_left hneed_le_dim]
  obtain ⟨Rbuf, hRbuf_def⟩ : ∃ P : Mem 64 → Prop,
      P = (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R) := ⟨_, rfl⟩
  have hneed_u64 : need ≤ 2 ^ 64 :=
    Nat.le_trans hcap_dim (dim_u64_le_of_add_lt hdim_fit)
  have hm_reg : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ region s.dimacs_buf need ⋆ Rbuf) m := by
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    have hm' : (region s.dimacs_buf need ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆ Rbuf)) m := by
      have hreg := sep_mono (fun _ h => bytesMem_to_region_len htake_len hneed_u64 h) (by
        have : (bytesMem s.dimacs_buf (dimBs.take need) ⋆
            (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
              array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
              array (t := i32) s.cone_buf cone ⋆ Rbuf)) m := by
          rw [hRbuf_def]
          rw [show (toCecCtx s).At cxPtr = (toCecCtx s).toBytes.At cxPtr from rfl] at hm
          exact wd_sep_of_eq hm (by ac_rfl)
        exact this)
      exact hreg
    exact wd_sep_of_eq hm' (by ac_rfl)
  clear hm
  unfold Func.wp cec_write_cone_dimacs_body
  sym =>
    fsteps_nogrp
    fjoin (fun (nc, ()) ml => nc = BitVec.ofNat 32 ncNat ∧ ml = m)
    · tactic =>
        rename_i nc _ hnc_eq hml_eq
        rw [hnc_eq] at *
        subst hml_eq
        have hnc_toNat : (BitVec.ofNat 32 ncNat).toNat = ncNat := by
          rw [hncNat_def] at *
          dsimp only [coneDimacsNcNat]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            split
            · exact Nat.lt_trans (Nat.add_lt_add_left (by decide) _) h3nc_lt
            · exact h3nc_lt)]
        have hhdr_le_need : hdrBs.length ≤ need := by
          rw [hneed_len, hfullBs_def]; simp [List.length_append]
        have hneed_add : hdrBs.length + (need - hdrBs.length) = need :=
          Nat.add_sub_cancel' hhdr_le_need
        have hm_split := hm_reg
        clear hm_reg
        rw [← hneed_add, region_split (hneed_add.symm ▸ hneed_u64)] at hm_split
        have hhdr_def :
            dimacsHeaderPrefix ++ natToBytes nv.toNat ++ [asciiSpace] ++
              natToBytes ncNat ++ [asciiNewline] = hdrBs := by
          rw [hhdrBs_def]; rfl
        rw [hRbuf_def] at hm_split
        sym =>
          fsteps
          fcall! hWriteHdr
          fsteps_nogrp
          tactic =>
            rw [hnc_toNat, hhdr_def] at hm ⊢
            rw [hhdrBs_def] at hm
            rw [show coneDimacsHdrBs nv.toNat ncNat =
              coneDimacsHdrBs nv.toNat (coneDimacsNcNat rhs nCone.toNat) from
                by rw [hncNat_def]] at hm
            have hparse_full : Kissat.Ref.parseDimacs fullBs =
                some (coneCnf1 newW n2l cone
                  (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) := by
              rw [hfullBs_def, hhdrBs_def, hncNat_def]
              exact coneFullBs_parse hcap_bd hncone_le hlhs_ge2 hpm hinv_copy
            exact wp_write_gate_loop Γ hWriteLit hWriteEnd hneed_len hcap_dim hdim_fit
              hdim_len hfull_eq_gate hparse_full
              (fun h => by obtain ⟨vt, hv, _⟩ := hmap_lhs h; exact ⟨vt, hv⟩)
              (fun h => by obtain ⟨vr, hr, _⟩ := hmap_rhs h; exact ⟨vr, hr⟩)
              hlhs_ge2 hgates
              (fun i hi => by
                obtain ⟨nd, l0, l1, hc, hw, ⟨vo, hvo1, hvo2⟩, ⟨va, ha, _⟩, ⟨vb, hb, _⟩⟩ :=
                  hmap i hi
                exact ⟨nd, l0, l1, hc, hw, ⟨vo, hvo1, dim_lt_2p31_of_le hvo2 hnv_half⟩,
                  ⟨va, ha⟩, ⟨vb, hb⟩⟩)
              hhdr_le_need
              (by rw [← hncNat_def, ← hhdrBs_def] at hm; dsimp only [i32] at hm ⊢
                  exact wd_sep_of_eq hm (by ac_rfl)) hQ
    · fsteps
      · tactic =>
          refine ⟨?_, rfl⟩
          rw [hncNat_def]; dsimp only [coneDimacsNcNat]
          apply BitVec.eq_of_toNat_eq
          have hr1 : rhs.toNat ≤ 1 := ‹rhs.toNat ≤ 1›
          simp [hr1, BitVec.toNat_add, BitVec.toNat_mul]
      · tactic =>
          refine ⟨?_, rfl⟩
          rw [hncNat_def]; dsimp only [coneDimacsNcNat]
          apply BitVec.eq_of_toNat_eq
          have hr2 : ¬ rhs.toNat ≤ 1 := ‹¬ rhs.toNat ≤ 1›
          simp [hr2, BitVec.toNat_add, BitVec.toNat_mul]

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
