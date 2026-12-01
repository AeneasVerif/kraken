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
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.DimacsBridge
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_write_cone_dimacs` (`Cec.Proofs.ConeSat.cec_write_cone_dimacs`)

Proves `cec_write_cone_dimacs_wp` (`Γ`-parametric `Func.wp` soundness for `cec_write_cone_dimacs`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.Sat
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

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
  c0_call hWriteLit
  refine ⟨_, (by change cur.toNat + (encodeDimacsLit _).length < 2 ^ 64; omega),
    (by framecalc using hm), fun m' hm' => ?_⟩
  dsimp only
  apply hk m'
  rw [hcur] at hm' ⊢
  rw [ptr_add_ofNat_assoc]
  change (bytes base (pref ++ encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))) ⋆
    region (base + BitVec.ofNat 64 (pref.length +
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length)) restLen ⋆ R) m'
  rw [← ptr_add_ofNat_assoc]
  framecalc using hm'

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
  c0_call hWriteEnd
  refine ⟨_, (by omega), (by framecalc using hm), fun m' hm' => ?_⟩
  dsimp only
  apply hk m'
  rw [hcur] at hm' ⊢
  framecalc using hm'

private theorem bv32_ushr1_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv32_shl1_eq_ofNat {v : BitVec 32} (hv : v.toNat < 0x80000000) :
    v <<< 1 = BitVec.ofNat 32 (v.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  change (v <<< (1 : Nat)).toNat = (BitVec.ofNat 32 (v.toNat * 2)).toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_xor1_eq_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    BitVec.ofNat 32 loc ^^^ (1 : BitVec 32) = BitVec.ofNat 32 (loc ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : loc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hloc (by decide)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc, Nat.mod_eq_of_lt hx]
  rfl

private theorem bv32_shl1_or_and1_raw {n2l : List (BitVec 32)} {l : UInt32}
    (hl : l.toNat / 2 < n2l.length) :
    (n2l[l.toNat / 2]'hl <<< (1 : BitVec 32)) ||| (l.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (mapLocalLit n2l l).toNat := by
  have hget : n2l[l.toNat / 2]?.getD cecNone32 = n2l[l.toNat / 2]'hl := by
    simp [List.getElem?_eq_getElem hl]
  unfold mapLocalLit
  simp only [hget]
  apply BitVec.eq_of_toNat_eq
  change ((n2l[l.toNat / 2]'hl <<< (1 : BitVec 32)) |||
      (l.toBitVec &&& (1 : BitVec 32))).toNat =
    ((UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat) % 2 ^ 32
  have hlt : (UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem bv32_xor_rhs_and1 {tl : Nat} (htl : tl < 2 ^ 32) (rhs : UInt32) :
    BitVec.ofNat 32 tl ^^^ (rhs.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (tl ^^^ (rhs.toNat % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (rhs.toBitVec &&& (1 : BitVec 32)).toNat = rhs.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  have hx : tl ^^^ (rhs.toNat % 2) < 2 ^ 32 :=
    Nat.xor_lt_two_pow htl (by omega : rhs.toNat % 2 < 2 ^ 32)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hand,
    Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt hx]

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
  refine wp_writeLitStep hWriteLit base cur pref (oLoc ^^^ 1) _ hon e1 rfl R m hcur
    hfit' hm1 _ fun m1 hm1' => ?_
  refine wp_writeLitStep hWriteLit base _ (pref ++ e1) aLoc _ ha e2 rfl R m1
    (by simp [List.length_append])
    (by simp [List.length_append]; omega) hm1' _ fun m2 hm2' => ?_
  refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2) _ R m2
    (by simp [List.length_append, Nat.add_assoc])
    (by simp [List.length_append]; omega) hm2' _ fun m3 hm3' => ?_
  sym =>
    fsteps
    tactic =>
      rw [bv32_xor1_eq_ofNat ho]
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3)
        (oLoc ^^^ 1) _ hon e4 rfl R m3
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        (by simp [List.length_append, e3]; omega) hm3' _ fun m4 hm4' => ?_
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3 ++ e4)
        bLoc _ hb e5 rfl R m4
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        (by simp [List.length_append, e3]; omega) hm4' _ fun m5 hm5' => ?_
      refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5) _ R m5
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, List.length_cons, List.length_nil]))
        (by simp [List.length_append, e3]; omega) hm5' _ fun m6 hm6' => ?_
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6)
        oLoc _ ho e7 rfl R m6
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
        (by simp [List.length_append, e3, e6]; omega) hm6' _ fun m7 hm7' => ?_
      sym =>
        fsteps
        tactic =>
          rw [bv32_xor1_eq_ofNat ha]
          refine wp_writeLitStep hWriteLit base _
            (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7)
            (aLoc ^^^ 1) _ han e8 rfl R m7
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
            (by simp [List.length_append, e3, e6]; omega) hm7' _ fun m8 hm8' => ?_
          sym =>
            fsteps
            tactic =>
              rw [bv32_xor1_eq_ofNat hb]
              refine wp_writeLitStep hWriteLit base _
                (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8)
                (bLoc ^^^ 1) _ hbn e9 rfl R m8
                (congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
                (by simp [List.length_append, e3, e6]; omega) hm8' _ fun m9 hm9' => ?_
              refine wp_writeEndStep hWriteEnd base _
                (pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9) restLen R m9
                (congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil]))
                (by simp [List.length_append, e3, e6]; omega) hm9' _ fun m10 hm10' => ?_
              have hptr_fin : base + BitVec.ofNat 64
                  ((pref ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9).length + 2) =
                  base + BitVec.ofNat 64 (pref.length + stepBs.length) :=
                congrArg (base + BitVec.ofNat 64 ·)
                  (by simp only [List.length_append, e3, e6, List.length_cons, List.length_nil,
                    hsl]; omega)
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
  refine wp_writeLitStep hWriteLit base cur pref tl _ htl e1 he1 R m hcur
    (by omega) hm _ fun m1 hm1 => ?_
  refine wp_writeLitStep hWriteLit base _ (pref ++ e1) rl _ hrl e2 he2 R m1
    (by simp [List.length_append]) (by simp [List.length_append]; omega) hm1 _ fun m2 hm2 => ?_
  refine wp_writeEndStep hWriteEnd base _ (pref ++ e1 ++ e2) _ R m2
    (by simp [List.length_append, Nat.add_assoc])
    (by simp [List.length_append]; omega) hm2 _ fun m3 hm3 => ?_
  sym =>
    fsteps
    tactic =>
      rw [bv32_xor1_eq_ofNat htl]
      refine wp_writeLitStep hWriteLit base _ (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline])
        (tl ^^^ 1) _ htx e3 he3 R m3
        (congrArg (base + BitVec.ofNat 64 ·)
          (by simp only [List.length_append, List.length_cons, List.length_nil]))
        (by simp [List.length_append]; omega) hm3 _ fun m4 hm4 => ?_
      sym =>
        fsteps
        tactic =>
          rw [bv32_xor1_eq_ofNat hrl]
          refine wp_writeLitStep hWriteLit base _
            (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3)
            (rl ^^^ 1) _ hrx e4 he4 R m4
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, List.length_cons, List.length_nil]))
            (by simp [List.length_append]; omega) hm4 _ fun m5 hm5 => ?_
          refine wp_writeEndStep hWriteEnd base _
            (pref ++ e1 ++ e2 ++ [asciiZero, asciiNewline] ++ e3 ++ e4) 0 R m5
            (congrArg (base + BitVec.ofNat 64 ·)
              (by simp only [List.length_append, List.length_cons, List.length_nil]))
            (by simp [List.length_append]; omega) hm5 _ fun m6 hm6 => ?_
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
  exact parseDimacs_coneCnf1 nv _ hnv_db hnc_cls_lt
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
  have hfit_full : fullBs.length ≤ 2 ^ 64 := by
    have := s.dimacs_buf.isLt; have := s.dimacs_cap.isLt; omega
  have hret_sub : (s.dimacs_buf + BitVec.ofNat 64 need) - s.dimacs_buf =
      BitVec.ofNat 64 need := by
    apply BitVec.eq_of_toNat_eq
    bv_omega
  have hmfin' : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf fullBs ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) mfin :=
    region_zero_elim (a := pfin) (by framecalc using hmfin)
  have hmfin_bm : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf fullBs ⋆
      (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) mfin := by
    have hm1 : (bytes s.dimacs_buf fullBs ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆
          (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R))) mfin := by
      framecalc using hmfin'
    have hm2 : (bytesMem s.dimacs_buf fullBs ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆
          (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R))) mfin :=
      sep_mono (fun _ => bytes_to_bytesMem hfit_full) hm1
    framecalc using hm2
  let dimBs' := fullBs ++ dimBs.drop need
  have hdim'_len : dimBs'.length = s.dimacs_cap.toNat := by
    dsimp only [dimBs']
    rw [List.length_append, List.length_drop, ← hneed_len, hdim_len]
    omega
  have hdim'_take : dimBs'.take need = fullBs := by
    dsimp only [dimBs']
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hm_join :
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) mfin := by
    rw [coneMapMem, cecCtxMem_eq_At]
    dsimp only [dimBs']
    rw [← bytesMem_join (by rw [← hneed_len] :
      s.dimacs_buf + BitVec.ofNat 64 need = s.dimacs_buf + BitVec.ofNat 64 fullBs.length)]
    framecalc using hmfin_bm
  rw [hpfin, hret_sub]
  exact hQ (BitVec.ofNat 64 need) dimBs' mfin rfl hdim'_len (hdim'_take ▸ hparse_full) hm_join

private def targetExitExpr
    (cxPtr n2lPtr bufPtr : BitVec 64) (lhs rhs : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var lhs, Arg.imm 1, ()) }
    fun p1 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p1.fst, ()) }
    fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p2.fst, Arg.imm 4, ()) }
    fun p3 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var n2lPtr, Arg.var p3.fst, ()) }
    fun p4 =>
  Expr.load i32 (Arg.var p4.fst) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
    fun p5 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var lhs, Arg.imm 1, ()) }
    fun p6 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p5.fst, Arg.var p6.fst, ()) }
    fun tl =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
      args := (Arg.var rhs, Arg.imm 1, ()) }
    fun c =>
  Expr.jnz (Arg.var c.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var rhs, Arg.imm 1, ()) }
      fun b1 =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var tl.fst, Arg.var b1.fst, ()) }
       fun t1 =>
     Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var bufPtr, Arg.var t1.fst, ())
       fun (w1 : Tup Val [i64]) =>
     Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var w1.fst, ())
       fun (w2 : Tup Val [i64]) =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cxPtr, Arg.imm 136, ()) }
       fun px =>
     Expr.load i64 (Arg.var px.fst) fun lb =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var w2.fst, Arg.var lb, ()) }
       fun retv =>
     Expr.ret (Arg.var retv.fst, ()))
    (Expr.let_
      { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var rhs, Arg.imm 1, ()) }
      fun r1 =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var r1.fst, ()) }
       fun r2 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r2.fst, Arg.imm 4, ()) }
      fun r3 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var n2lPtr, Arg.var r3.fst, ()) }
       fun r4 =>
     Expr.load i32 (Arg.var r4.fst) fun ld2 =>
     Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld2, Arg.imm 1, ()) }
       fun r5 =>
     Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var rhs, Arg.imm 1, ()) }
       fun r6 =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var r5.fst, Arg.var r6.fst, ()) }
       fun rl =>
     Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var bufPtr, Arg.var tl.fst, ())
       fun (w1 : Tup Val [i64]) =>
     Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var w1.fst, Arg.var rl.fst, ())
       fun (w2 : Tup Val [i64]) =>
     Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var w2.fst, ())
       fun (w3 : Tup Val [i64]) =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var tl.fst, Arg.imm 1, ()) }
       fun ntl =>
     Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var w3.fst, Arg.var ntl.fst, ())
       fun (w4 : Tup Val [i64]) =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var rl.fst, Arg.imm 1, ()) }
       fun nrl =>
     Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var w4.fst, Arg.var nrl.fst, ())
       fun (w5 : Tup Val [i64]) =>
     Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var w5.fst, ())
       fun (w6 : Tup Val [i64]) =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cxPtr, Arg.imm 136, ()) }
       fun px =>
     Expr.load i64 (Arg.var px.fst) fun lb =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var w6.fst, Arg.var lb, ()) }
       fun retv =>
     Expr.ret (Arg.var retv.fst, ()))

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
    (hpref_le : prefBs.length ≤ need)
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
    wp Γ Q X (targetExitExpr cxPtr s.node_to_local p lhs rhs) ml := by
  have htl_n : lhs.toNat / 2 < n2l.length := by
    obtain ⟨vt, hn2l_t⟩ := hmap_lhs hlhs_ge2
    exact (List.getElem?_eq_some_iff.mp hn2l_t).1
  have htl_n' : (lhs >>> 1).toNat < n2l.length := by
    rw [bv32_ushr1_div2]; exact htl_n
  have htl_bv : (n2l[lhs.toNat / 2]'htl_n <<< 1) ||| (lhs &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat :=
    bv32_shl1_or_and1_raw htl_n
  unfold targetExitExpr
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
        have ht_lt : tLit < 2 ^ 32 := Nat.xor_lt_two_pow (UInt32.toNat_lt _) (by omega)
        have htail : fullBs = prefBs ++ (te ++ [asciiZero, asciiNewline]) := by
          rw [← hfull_eq_gate, targetClauses1_encode]
          simp only [hr1, ↓reduceIte]; rfl
        have hneed_tail : need = prefBs.length + te.length + 2 := by
          rw [hneed_len, htail, List.length_append, List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
        rw [show need - prefBs.length = te.length + 2 by omega] at hml
        refine wp_writeTarget1 hWriteLit hWriteEnd s.dimacs_buf p
          prefBs tLit ht_lt _ ml te rfl hp_eq (by omega) (by omega) (by framecalc using hml) _
          fun m2 hm2 => ?_
        rw [← hneed_tail, ← htail] at hm2
        sym =>
          fsteps
          tactic =>
            exact wp_write_dimacs_finish hneed_len hcap_dim hdim_len hparse_full hQ _ m2
              (by rw [← hneed_tail]) (by framecalc using hm2)
  · obtain ⟨vr, hn2l_r⟩ := hmap_rhs (show 2 ≤ rhs.toNat by omega)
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
          rw [hneed_len, htail]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [show need - prefBs.length =
            e1.length + (e2.length + (2 + (e3.length + (e4.length + 2)))) by omega] at hml
        dsimp only
        simp only [bv32_ushr1_div2, htl_bv, hrl_bv]
        rw [show (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat = tl from rfl,
          show (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat = rl from rfl]
        refine wp_writeTarget2 hWriteLit hWriteEnd s.dimacs_buf p
          prefBs tl rl htl_lt hrl_lt _ ml
          e1 e2 e3 e4 rfl rfl rfl rfl hp_eq (by omega) (by omega)
          (by framecalc using hml) _ fun m6 hm6 => ?_
        rw [← hneed_tail, ← htail] at hm6
        sym =>
          fsteps
          tactic =>
            exact wp_write_dimacs_finish hneed_len hcap_dim hdim_len hparse_full hQ _ m6
              (by rw [← hneed_tail]) (by framecalc using hm6)

private theorem encodeGate64_lo_u32 (l r : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l r &&& 4294967295) = l.toBitVec := by
  unfold encodeGate64
  have hff : ∀ i < 32, (4294967295#64).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · have hi64 : i < 64 := by omega
    simp [hi, hi64, hff i hi]
  · simp [hi]

private theorem encodeGate64_hi_u32 (l r : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l r >>> 32) = r.toBitVec := by
  unfold encodeGate64
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · have hlt : 32 + i < 64 := by omega
    simp [hi, hlt, BitVec.getLsbD_ushiftRight]
  · simp [hi]

private def gateLoopExpr
    (cxPtr conePtr aigPtr n2lPtr p0 : BitVec 64) (lhs rhs nCone : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_9 : Tup Val [i64, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
              args := (Arg.var p_9.snd.fst, Arg.var nCone, ()) } fun p_10 =>
          Expr.jnz (Arg.var p_10.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var p_9.snd.fst, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var conePtr, Arg.var p2.fst, ()) } fun p3 =>
             Expr.load i32 (Arg.var p3.fst) fun nd =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var nd, ()) } fun p4 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p4.fst, Arg.imm 8, ()) } fun p5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aigPtr, Arg.var p5.fst, ()) } fun p6 =>
             Expr.load i64 (Arg.var p6.fst) fun gate =>
             Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                         args := (Arg.var gate, Arg.imm 4294967295, ()) } fun p7 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                         args := (Arg.var p7.fst, ()) } fun l0 =>
             Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 32, ()) } fun s32 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                         args := (Arg.var gate, Arg.var s32.fst, ()) } fun p8 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                         args := (Arg.var p8.fst, ()) } fun l1 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var nd, ()) } fun q1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var q1.fst, Arg.imm 4, ()) } fun q2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var n2lPtr, Arg.var q2.fst, ()) } fun q3 =>
             Expr.load i32 (Arg.var q3.fst) fun q4 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                         args := (Arg.var q4, Arg.imm 1, ()) } fun oLoc =>
             Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                         args := (Arg.var l0.fst, Arg.imm 1, ()) } fun a1 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var a1.fst, ()) } fun a2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2.fst, Arg.imm 4, ()) } fun a3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var n2lPtr, Arg.var a3.fst, ()) } fun a4 =>
             Expr.load i32 (Arg.var a4.fst) fun a5 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                         args := (Arg.var a5, Arg.imm 1, ()) } fun a6 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var l0.fst, Arg.imm 1, ()) } fun a7 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                         args := (Arg.var a6.fst, Arg.var a7.fst, ()) } fun aLoc =>
             Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                         args := (Arg.var l1.fst, Arg.imm 1, ()) } fun b1 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var b1.fst, ()) } fun b2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var b2.fst, Arg.imm 4, ()) } fun b3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var n2lPtr, Arg.var b3.fst, ()) } fun b4 =>
             Expr.load i32 (Arg.var b4.fst) fun b5 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                         args := (Arg.var b5, Arg.imm 1, ()) } fun b6 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var l1.fst, Arg.imm 1, ()) } fun b7 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                         args := (Arg.var b6.fst, Arg.var b7.fst, ()) } fun bLoc =>
             Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                         args := (Arg.var oLoc.fst, Arg.imm 1, ()) } fun oNeg1 =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var p_9.fst, Arg.var oNeg1.fst, ()) fun (w1 : Tup Val [i64]) =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w1.fst, Arg.var aLoc.fst, ()) fun (w2 : Tup Val [i64]) =>
             Expr.call (as := [i64]) "bv_write_clause_end"
                (Arg.var w2.fst, ()) fun (w3 : Tup Val [i64]) =>
             Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                         args := (Arg.var oLoc.fst, Arg.imm 1, ()) } fun oNeg2 =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w3.fst, Arg.var oNeg2.fst, ()) fun (w4 : Tup Val [i64]) =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w4.fst, Arg.var bLoc.fst, ()) fun (w5 : Tup Val [i64]) =>
             Expr.call (as := [i64]) "bv_write_clause_end"
                (Arg.var w5.fst, ()) fun (w6 : Tup Val [i64]) =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w6.fst, Arg.var oLoc.fst, ()) fun (w7 : Tup Val [i64]) =>
             Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                         args := (Arg.var aLoc.fst, Arg.imm 1, ()) } fun aNeg =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w7.fst, Arg.var aNeg.fst, ()) fun (w8 : Tup Val [i64]) =>
             Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                         args := (Arg.var bLoc.fst, Arg.imm 1, ()) } fun bNeg =>
             Expr.call (as := [i64, i32]) "bv_write_lit"
                (Arg.var w8.fst, Arg.var bNeg.fst, ()) fun (w9 : Tup Val [i64]) =>
             Expr.call (as := [i64]) "bv_write_clause_end"
                (Arg.var w9.fst, ()) fun (w10 : Tup Val [i64]) =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_9.snd.fst, Arg.imm 1, ()) } fun iNext =>
             Expr.jump Js.fst (Arg.var w10.fst, Arg.var iNext.fst, ()))
            (targetExitExpr cxPtr n2lPtr p_9.fst lhs rhs))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var p0, Arg.imm 0, ()))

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
    wp Γ Q X (gateLoopExpr cxPtr s.cone_buf s.new_aig s.node_to_local
      (s.dimacs_buf + BitVec.ofNat 64 hdrBs.length) lhs rhs nCone) m0 := by
  unfold gateLoopExpr
  refine wp_loop_inv (ts := [i64, i32])
    (fun (p, i, ()) ml => ∃ bs : List UInt8,
      i.toNat ≤ nCone.toNat ∧
      bs = conePrefGateBs hdrBs newW n2l cone i.toNat ∧
      bs.length ≤ need ∧
      p = s.dimacs_buf + BitVec.ofNat 64 bs.length ∧
      (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
        array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf bs ⋆
        region p (need - bs.length) ⋆
        (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R)) ml)
    (fun (_, i, ()) _ => nCone.toNat - i.toNat)
    (fun J2 hJ2 => by
      sym =>
        fsteps
        tactic =>
          refine ⟨hdrBs, Nat.zero_le _, ?_, hhdr_le_need, rfl, ?_⟩
          · simp [conePrefGateBs]
          · framecalc using hm0)
    (fun J2 (p, i, ()) ml ⟨bs, hi_le, hbs, hpref_le, hp_eq, hml⟩ ih => by
      sym =>
        fstep
        fstep
        · tactic =>
            clear hparse_full hmap_lhs hmap_rhs hlhs_ge2 hQ hdim_len
            subst hbs
            have hi_lt : i.toNat < nCone.toNat := by omega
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
              rw [h1]; exact bv32_shl1_eq_ofNat (by omega)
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
                (coneGateClausesFn newW n2l cone) encodeDimacsClause
                (by omega : i.toNat + 1 ≤ nCone.toNat)
              simp only [List.length_append] at *
              omega
            have hlen_split : need - (conePrefGateBs hdrBs newW n2l cone i.toNat).length =
                stepBs.length +
                  (need - (conePrefGateBs hdrBs newW n2l cone (i.toNat + 1)).length) := by
              rw [hpref_next, List.length_append] at hpref_next_le ⊢; omega
            rw [hlen_split] at hml
            have ho_lt : oLoc < 2 ^ 32 := by dsimp only [oLoc]; omega
            have ha_lt : aLoc < 2 ^ 32 := UInt32.toNat_lt _
            have hb_lt : bLoc < 2 ^ 32 := UInt32.toNat_lt _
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
                  ho_lt ha_lt hb_lt _ ml stepBs rfl hp_eq
                  (by rw [hpref_next, List.length_append] at hpref_next_le; omega)
                  (by framecalc using hml) _ fun m_step hm_step => ?_
                sym =>
                  fsteps
                  · tactic => bv_omega
                  · tactic =>
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      refine ⟨conePrefGateBs hdrBs newW n2l cone (i + 1).toNat,
                        by rw [hi1]; omega, rfl, by rw [hi1]; exact hpref_next_le,
                        (by rw [hi1, hpref_next, List.length_append]), ?_⟩
                      rw [hi1, hpref_next]
                      framecalc using hm_step
        · tactic =>
            subst hbs
            have hi_eq : i.toNat = nCone.toNat := by omega
            rw [hi_eq] at hpref_le hp_eq hml
            exact wp_write_target_ret Γ hWriteLit hWriteEnd hneed_len hcap_dim
              hdim_fit hdim_len hfull_eq_gate hparse_full hmap_lhs hmap_rhs
              hlhs_ge2 hp_eq hpref_le (by framecalc using hml) hQ)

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
  have hneed_le_dim : need ≤ dimBs.length := by omega
  have hdim_split := bytesMem_split s.dimacs_buf dimBs hneed_le_dim
  rw [coneMapMem, cecCtxMem_eq_At, hdim_split] at hm
  have htake_len : (dimBs.take need).length = need := by
    simp [List.length_take, Nat.min_eq_left hneed_le_dim]
  obtain ⟨Rbuf, hRbuf_def⟩ : ∃ P : Mem 64 → Prop,
      P = (bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs.drop need) ⋆ R) := ⟨_, rfl⟩
  have hm_reg : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ region s.dimacs_buf need ⋆ Rbuf) m := by
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    have hm' : (region s.dimacs_buf need ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆ Rbuf)) m := by
      have hreg := sep_mono (fun _ h => bytesMem_to_region_len htake_len
        (by have := s.dimacs_buf.isLt; omega) h) (by
        have : (bytesMem s.dimacs_buf (dimBs.take need) ⋆
            (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
              array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
              array (t := i32) s.cone_buf cone ⋆ Rbuf)) m := by
          rw [hRbuf_def]; framecalc using hm
        exact this)
      exact hreg
    framecalc using hm'
  clear hm
  unfold Func.wp cec_write_cone_dimacs_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (nc, ()) ml => nc = BitVec.ofNat 32 ncNat ∧ ml = m)
        (fun J (nc, ()) ml ⟨hnc_eq, hml_eq⟩ => by
          subst hnc_eq; subst hml_eq
          have hnc_toNat : (BitVec.ofNat 32 ncNat).toNat = ncNat := by
            rw [hncNat_def] at *
            dsimp only [coneDimacsNcNat]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
          have hhdr_le_need : hdrBs.length ≤ need := by
            rw [hneed_len, hfullBs_def]; simp [List.length_append]
          have hm_split := hm_reg
          clear hm_reg
          rw [show need = hdrBs.length + (need - hdrBs.length) by omega,
            region_split (by omega)] at hm_split
          sym =>
            fsteps
            tactic =>
              c0_call hWriteHdr
              dsimp only [bvWriteDimacsHdrSpec, vals, Arg.val]
              rw [hnc_toNat]
              have hhdr_def :
                  dimacsHeaderPrefix ++ natToBytes nv.toNat ++ [asciiSpace] ++
                    natToBytes ncNat ++ [asciiNewline] = hdrBs := by
                rw [hhdrBs_def]; rfl
              rw [hhdr_def]
              refine ⟨_, (by omega), (by framecalc using hm_split), fun m_hdr hm_hdr => ?_⟩
              have hm_hdr' : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
                  array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
                  array (t := i32) s.cone_buf cone ⋆ bytes s.dimacs_buf hdrBs ⋆
                  region (s.dimacs_buf + BitVec.ofNat 64 hdrBs.length)
                    (need - hdrBs.length) ⋆ Rbuf) m_hdr := by
                rw [hRbuf_def] at hm_hdr ⊢
                rw [hhdrBs_def] at hm_hdr ⊢
                rw [show coneDimacsHdrBs nv.toNat ncNat =
                  coneDimacsHdrBs nv.toNat (coneDimacsNcNat rhs nCone.toNat) from
                    by rw [hncNat_def]]
                framecalc using hm_hdr
              clear hm_hdr
              rename_i unused_nc; clear unused_nc
              sym =>
                fsteps_nogrp
                tactic =>
                  have hparse_full : Kissat.Ref.parseDimacs fullBs =
                      some (coneCnf1 newW n2l cone
                        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat) := by
                    rw [hfullBs_def, hhdrBs_def, hncNat_def]
                    exact coneFullBs_parse hcap_bd hncone_le hlhs_ge2 hpm hinv_copy
                  rw [hRbuf_def] at hm_hdr'
                  exact wp_write_gate_loop Γ hWriteLit hWriteEnd hneed_len hcap_dim hdim_fit
                    hdim_len hfull_eq_gate hparse_full
                    (fun h => by obtain ⟨vt, hv, _⟩ := hmap_lhs h; exact ⟨vt, hv⟩)
                    (fun h => by obtain ⟨vr, hr, _⟩ := hmap_rhs h; exact ⟨vr, hr⟩)
                    hlhs_ge2 hgates
                    (fun i hi => by
                      obtain ⟨nd, l0, l1, hc, hw, ⟨vo, hvo1, hvo2⟩, ⟨va, ha, _⟩, ⟨vb, hb, _⟩⟩ :=
                        hmap i hi
                      exact ⟨nd, l0, l1, hc, hw, ⟨vo, hvo1, by omega⟩, ⟨va, ha⟩, ⟨vb, hb⟩⟩)
                    hhdr_le_need (by framecalc using hm_hdr') hQ)
        (fun J hJ => by
          sym =>
            fsteps
            · tactic =>
                refine ⟨?_, rfl⟩
                rw [hncNat_def]; dsimp only [coneDimacsNcNat]
                apply BitVec.eq_of_toNat_eq
                have hr1 : rhs.toNat ≤ 1 := by
                  simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *; omega
                simp [hr1, BitVec.toNat_add, BitVec.toNat_mul]
            · tactic =>
                refine ⟨?_, rfl⟩
                rw [hncNat_def]; dsimp only [coneDimacsNcNat]
                apply BitVec.eq_of_toNat_eq
                have hr2 : ¬ rhs.toNat ≤ 1 := by
                  simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *; omega
                simp [hr2, BitVec.toNat_add, BitVec.toNat_mul])

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
