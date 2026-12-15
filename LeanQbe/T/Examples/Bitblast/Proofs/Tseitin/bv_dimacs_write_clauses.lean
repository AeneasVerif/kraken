/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Clause-Writing WP Helpers for `bv_dimacs_write` (`Proofs.Tseitin.bv_dimacs_write_clauses`)

Factoring `wp_writeLitGrow`, `wp_writeEndGrow`, `wp_writeClause{1,2,3}`,
`wp_writeAndClause3`, `wp_writeIteClauses`, and `wp_writeAndClauses` out of
`Proofs.Tseitin.bv_dimacs_write`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

public theorem wp_writeLitGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (base cur : BitVec 64) (pref : List UInt8) (lit : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + (encodeDimacsLit (litToDimacs { toBitVec := lit })).length ≤ 2 ^ 64)
    (hfit : cur.toNat +
      ((encodeDimacsLit (litToDimacs { toBitVec := lit })).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
        region cur ((encodeDimacsLit (litToDimacs { toBitVec := lit })).length + restLen) ⋆
        R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ encodeDimacsLit (litToDimacs { toBitVec := lit })) ⋆
        region (cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := lit })).length)
          restLen ⋆ R) m' →
      wp Γ Q X (k (cur + BitVec.ofNat 64
        (encodeDimacsLit (litToDimacs { toBitVec := lit })).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var lit, ()) k) m := by
  rw [region_split (by c0_grind)] at hm
  apply wp_call_of_spec; apply hWriteLit
  try dsimp only [bvWriteLitSpec, vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨_, by change cur.toNat + (encodeDimacsLit _).length < 2 ^ 64; c0_grind,
    by fperm hm, fun m' hm' => ?_⟩
  try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm' ⊢
  apply hk m'; rw [hcur] at hm' ⊢; rw [ptr_add_ofNat]
  change (bytes base (pref ++ encodeDimacsLit (litToDimacs { toBitVec := lit })) ⋆
    region (base + BitVec.ofNat 64 (pref.length +
      (encodeDimacsLit (litToDimacs { toBitVec := lit })).length)) restLen ⋆ R) m'
  rw [bytes_append_split base pref _ pref.length rfl (by rw [List.length_append]; exact hpref_fit),
    ← ptr_add_ofNat]
  fperm hm'

public theorem wp_writeEndGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + 2 ≤ 2 ^ 64) (hfit : cur.toNat + (2 + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (2 + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ [asciiZero, asciiNewline]) ⋆
        region (cur + 2#64) restLen ⋆ R) m' →
      wp Γ Q X (k (cur + 2#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var cur, ()) k) m := by
  rw [region_split (n1 := 2) (n2 := restLen) (by c0_grind)] at hm
  apply wp_call_of_spec; apply hWriteEnd
  try dsimp only [bvWriteClauseEndSpec, vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨_, by c0_grind, by fperm hm, fun m' hm' => ?_⟩
  try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm' ⊢
  apply hk m'; rw [hcur] at hm' ⊢
  rw [bytes_append_split base pref _ pref.length rfl (by rw [List.length_append]; exact hpref_fit)]
  fperm hm'

public theorem wp_writeClause1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) ≤ 2 ^ 64)
    (hfit : cur.toNat +
      (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur
      (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p1.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  dsimp only [lb1] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 (2 + restLen) R m hcur
    (by c0_grind) (by c0_grind) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by c0_grind)]
  refine wp_writeEndGrow hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1) restLen R
    m1 hcur1 (by dsimp only [lb1]; simp only [List.length_append]; c0_grind)
    (by dsimp only [lb1] at hcur1_nat ⊢; rw [hcur1_nat]; c0_grind) hm1 _ fun m2 hm2 => ?_
  have hcb_len : (pref ++ (lb1 ++ [asciiZero, asciiNewline])).length =
      (pref ++ lb1).length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
  have hcur2 : (cur + BitVec.ofNat 64 lb1.length + 2#64) =
      base + BitVec.ofNat 64 (pref ++ (lb1 ++ [asciiZero, asciiNewline])).length := by
    rw [hcur1, BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add, ← hcb_len]
  rw [hcur2]; rw [hcur2, List.append_assoc] at hm2; exact hk m2 hm2

private theorem wp_writeClause2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 l2 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) ≤ 2 ^ 64)
    (hfit : cur.toNat + (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
      region cur (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l2 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p1.fst, Arg.var l2, ())
          fun (p2 : Tup Val [i64]) =>
            Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p2.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  let lb2 := encodeDimacsLit (litToDimacs { toBitVec := l2 })
  dsimp only [lb1, lb2] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 ((lb2.length + 2) + restLen) R m hcur
    (by c0_grind) (by c0_grind) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by c0_grind)]
  refine wp_writeClause1 hWriteLit hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1)
    l2 restLen R m1 hcur1 (by dsimp only [lb1, lb2]; simp only [List.length_append]; c0_grind)
    (by dsimp only [lb1, lb2] at hcur1_nat ⊢; rw [hcur1_nat]; c0_grind) hm1 cont fun m2 hm2 => ?_
  simp only [List.append_assoc] at hk hm2 ⊢; exact hk m2 hm2

private theorem wp_writeClause3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 l2 l3 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) ≤ 2 ^ 64)
    (hfit : cur.toNat + (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
      region cur (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l2 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l3 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p1.fst, Arg.var l2, ())
          fun (p2 : Tup Val [i64]) =>
            Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p2.fst, Arg.var l3, ())
              fun (p3 : Tup Val [i64]) =>
                Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p3.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  let lb2 := encodeDimacsLit (litToDimacs { toBitVec := l2 })
  let lb3 := encodeDimacsLit (litToDimacs { toBitVec := l3 })
  dsimp only [lb1, lb2, lb3] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 ((lb2.length + (lb3.length + 2)) + restLen)
    R m hcur (by c0_grind) (by c0_grind) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by c0_grind)]
  refine wp_writeClause2 hWriteLit hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1)
    l2 l3 restLen R m1 hcur1 (by dsimp only [lb1, lb2, lb3]; simp only [List.length_append]; omega)
    (by dsimp only [lb1, lb2, lb3] at hcur1_nat ⊢; rw [hcur1_nat]; omega) hm1 cont fun m2 hm2 => ?_
  simp only [List.append_assoc] at hk hm2 ⊢; exact hk m2 hm2

private theorem wp_writeAndClause3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 l0 l1 : BitVec 32)
    (restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length +
      ((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
       (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
       (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) ≤ 2 ^ 64)
    (hfit : cur.toNat +
      (((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur
      (((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := v63 }) ++
        encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 }) ++
        encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit" (Arg.var cur, Arg.var v63, ())
        fun p1 =>
       Expr.let_ ⟨OpCode.xor i32, (Arg.var l0, Arg.imm 1#32, ())⟩ fun x0 =>
       Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
         (Arg.var p1.1, Arg.var x0.1, ()) fun p2 =>
       Expr.let_ ⟨OpCode.xor i32, (Arg.var l1, Arg.imm 1#32, ())⟩ fun x1 =>
       Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
         (Arg.var p2.1, Arg.var x1.1, ()) fun p3 =>
       Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p3.1, ()) cont) m := by
  dsimp only at hk ⊢
  rw [show ∀ a b c r : Nat, (a + b + c + 2) + r = a + ((b + (c + 2)) + r) by intros; c0_grind]
    at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref v63 _ R m hcur (by c0_grind) hfit hm _
    fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length =
      base + BitVec.ofNat 64
        (pref ++ encodeDimacsLit (litToDimacs { toBitVec := v63 })).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1n : (cur + BitVec.ofNat 64
      (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length).toNat =
      cur.toNat + (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length :=
    bv64_add_ofNat_toNat (by c0_grind)
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [Nat.add_assoc] at hm1
      refine wp_writeLitGrow hWriteLit base _ _ (l0 ^^^ 1#32) _ R m1 hcur1
        (by simp only [List.length_append]; omega) (by rw [hcur1n]; omega) hm1 _ fun m2 hm2 => ?_
      have hcur2 :
          (cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length) +
          BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length =
          base + BitVec.ofNat 64 ((pref ++ encodeDimacsLit (litToDimacs { toBitVec := v63 })) ++
            encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length := by
        rw [hcur1, BitVec.add_assoc, ← BitVec.ofNat_add]; simp only [List.length_append]
      have hcur2n : ((cur + BitVec.ofNat 64
          (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length) +
          BitVec.ofNat 64
            (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length).toNat =
          cur.toNat + (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
            (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length := by
        rw [bv64_add_ofNat_toNat (by rw [hcur1n]; c0_grind), hcur1n]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_writeClause1 hWriteLit hWriteEnd base _ _ (l1 ^^^ 1#32) restLen R m2 hcur2
            (by simp only [List.length_append]; c0_grind) (by rw [hcur2n]; c0_grind) hm2 cont
            fun m3 hm3 => ?_
          simp only [List.append_assoc] at hk hm3 ⊢; exact hk m3 hm3

public theorem wp_writeIteClauses {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 v64 c t f : BitVec 32)
    (outNode restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hv63 : litToDimacs { toBitVec := v63 } = (outNode + 1, true))
    (hv64 : litToDimacs { toBitVec := v64 } = (outNode + 1, false))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length ≤ 2 ^ 64)
    (hfit : cur.toNat + (((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let bs := (iteClauses outNode { toBitVec := c } { toBitVec := t }
        { toBitVec := f }).flatMap encodeDimacsClause
      ∀ m', (bytes base (pref ++ bs) ⋆
        region (base + BitVec.ofNat 64 (pref ++ bs).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ bs).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (c ^^^ 1#32), ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var (t ^^^ 1#32), ()) fun p2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p2.1, Arg.var v63, ()) fun p3 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p3.1, ()) fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var (c ^^^ 1#32), ()) fun p5 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p5.1, Arg.var t, ()) fun p6 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p6.1, Arg.var v64, ()) fun p7 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p7.1, ()) fun p8 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p8.1, Arg.var c, ()) fun p9 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p9.1, Arg.var (f ^^^ 1#32), ()) fun p10 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p10.1, Arg.var v63, ()) fun p11 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p11.1, ()) fun p12 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p12.1, Arg.var c, ()) fun p13 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p13.1, Arg.var f, ()) fun p14 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p14.1, Arg.var v64, ()) fun p15 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p15.1, ()) cont) m := by
  have heq := iteClauses_flatMap_eq outNode { toBitVec := c } { toBitVec := t } { toBitVec := f }
  rw [← hv63, ← hv64] at heq; dsimp only [UInt32.ofBitVec] at heq hk hpref_fit hfit hm
  rw [heq] at hk hpref_fit hfit hm
  simp only [List.length_append, List.length_cons, List.length_nil] at hpref_fit hfit hm
  rw [add_c3_assoc] at hfit hm
  refine wp_writeClause3 hWriteLit hWriteEnd base cur pref (c ^^^ 1#32) (t ^^^ 1#32) v63
    _ R m hcur (by c0_grind) hfit hm _ fun m1 hm1 => ?_
  rw [add_c3_assoc] at hm1
  refine wp_writeClause3 hWriteLit hWriteEnd base _ _ (c ^^^ 1#32) t v64 _ R m1 rfl ?_ ?_ hm1 _
    fun m2 hm2 => ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
  · simp only [List.length_append, Nat.add_assoc]; rw [cur_shift_add _ hcur] <;>
      (simp only [List.length_cons, List.length_nil]; c0_grind)
  · rw [add_c3_assoc] at hm2
    refine wp_writeClause3 hWriteLit hWriteEnd base _ _ c (f ^^^ 1#32) v63 _ R m2 rfl ?_ ?_ hm2 _
      fun m3 hm3 => ?_
    · simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
    · simp only [List.length_append, Nat.add_assoc]; rw [cur_shift_add _ hcur] <;>
        (simp only [List.length_cons, List.length_nil]; c0_grind)
    · rw [add_c3_last] at hm3
      refine wp_writeClause3 hWriteLit hWriteEnd base _ _ c f v64 restLen R m3 rfl ?_ ?_ hm3 cont
        fun m4 hm4 => ?_
      · simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
      · simp only [List.length_append, Nat.add_assoc]; rw [cur_shift_add _ hcur] <;>
          (simp only [List.length_cons, List.length_nil]; c0_grind)
      · simp only [List.append_assoc] at hk hm4 ⊢; exact hk m4 hm4

public theorem wp_writeAndClauses {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 v64 l0 l1 : BitVec 32)
    (outNode restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hv63 : litToDimacs { toBitVec := v63 } = (outNode + 1, true))
    (hv64 : litToDimacs { toBitVec := v64 } = (outNode + 1, false))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length ≤ 2 ^ 64)
    (hfit : cur.toNat + (((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let bs := (andClauses outNode { toBitVec := l0 }
        { toBitVec := l1 }).flatMap encodeDimacsClause
      ∀ m', (bytes base (pref ++ bs) ⋆
        region (base + BitVec.ofNat 64 (pref ++ bs).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ bs).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var v64, ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var l0, ()) fun p2 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p2.1, ()) fun p3 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p3.1, Arg.var v64, ()) fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var l1, ()) fun p5 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p5.1, ()) fun p6 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p6.1, Arg.var v63, ()) fun p7 =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var l0, Arg.imm 1#32, ())⟩ fun x0 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p7.1, Arg.var x0.1, ()) fun p8 =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var l1, Arg.imm 1#32, ())⟩ fun x1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p8.1, Arg.var x1.1, ()) fun p9 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p9.1, ()) cont) m := by
  have heq := andClauses_flatMap_eq outNode { toBitVec := l0 } { toBitVec := l1 }
  rw [← hv63, ← hv64] at heq; dsimp only [UInt32.ofBitVec] at heq hk hpref_fit hfit hm
  rw [heq] at hk hpref_fit hfit hm
  simp only [List.length_append, List.length_cons, List.length_nil] at hpref_fit hfit hm
  rw [add_c2_assoc] at hfit hm
  refine wp_writeClause2 hWriteLit hWriteEnd base cur pref v64 l0 _ R m hcur (by c0_grind) hfit hm _
    fun m1 hm1 => ?_
  rw [add_c2_assoc] at hm1
  refine wp_writeClause2 hWriteLit hWriteEnd base _ _ v64 l1 _ R m1 rfl ?_ ?_ hm1 _
    fun m2 hm2 => ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
  · simp only [List.length_append, Nat.add_assoc]; rw [cur_shift_add _ hcur] <;>
      (simp only [List.length_cons, List.length_nil]; c0_grind)
  · refine wp_writeAndClause3 hWriteLit hWriteEnd base _ _ v63 l0 l1 restLen R m2 rfl ?_ ?_ hm2
      cont fun m3 hm3 => ?_
    · simp only [List.length_append, List.length_cons, List.length_nil]; c0_grind
    · simp only [List.length_append, Nat.add_assoc]; rw [cur_shift_add _ hcur] <;>
        (simp only [List.length_cons, List.length_nil]; c0_grind)
    · simp only [List.append_assoc] at hk hm3 ⊢; exact hk m3 hm3

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
