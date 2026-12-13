/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RHelpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# ARiSCA `ar_build_R` Pass 2 AST Matchers & Inner `j` Loop (`Arisca.Proofs.Poly.RPass2Loop`)

AST sub-expression extractors for Pass 2 of `ar_build_R_body`, shared pure helper lemmas for
subset expansion and flip checks, and the FrameCalc WP lemma `buildR_pass2_J_wp` for the inner
`j <= mlen` subset-expansion loop.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-! ## 1. Pass 2 AST Extractors -/

@[expose] public def buildRPass2EntryExpr (cx : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) : Expr Val Cont [.bool] :=
  match ar_build_R_body Val Cont (cx, v, ()) with
  | @Expr.let_ _ _ _ [.bits 64] _ r0 => match r0 (0#64, ()) with
    | @Expr.load _ _ _ (.bits 64) _ r1 => match r1 0#64 with
      | @Expr.let_ _ _ _ [.bits 64] _ r2 => match r2 (0#64, ()) with
        | @Expr.let_ _ _ _ [.bits 64] _ r3 => match r3 (0#64, ()) with
          | @Expr.let_ _ _ _ [.bits 64] _ r4 => match r4 (0#64, ()) with
            | @Expr.load _ _ _ (.bits 32) _ r5 => match r5 off with
              | @Expr.let_ _ _ _ [.bits 64] _ r6 => match r6 (0#64, ()) with
                | @Expr.load _ _ _ (.bits 64) _ r7 => match r7 0#64 with
                  | @Expr.let_ _ _ _ [.bits 64] _ r8 => match r8 (0#64, ()) with
                    | @Expr.let_ _ _ _ [.bits 64] _ r9 => match r9 (0#64, ()) with
                      | @Expr.let_ _ _ _ [.bits 64] _ r10 => match r10 (0#64, ()) with
                        | @Expr.load _ _ _ (.bits 32) _ r11 => match r11 cnt with
                          | @Expr.let_ _ _ _ [.bits 64] _ r12 => match r12 (0#64, ()) with
                            | @Expr.load _ _ _ (.bits 64) _ r13 => match r13 0#64 with
                              | @Expr.let_ _ _ _ [.bits 64] _ r14 => match r14 (0#64, ()) with
                                | @Expr.let_ _ _ _ [.bits 64] _ r15 => match r15 (0#64, ()) with
                                  | @Expr.load _ _ _ (.bits 8) _ r16 => match r16 0#8 with
                                    | @Expr.let_ _ _ _ [.bits 8] _ r17 => (match r17 (0#8, ()) with
    | @Expr.let_ _ _ _ [.bits 32] _ r18 => match r18 (0#32, ()) with
      | @Expr.let_ _ _ _ [.bits 32] _ r19 => match r19 (0#32, ()) with
        | @Expr.let_ _ _ _ [.bool] _ r20 => match r20 (fv_b, ()) with
          | @Expr.group _ _ _ [[.bits 64]] bs21 _ =>
            match bs21 (fun _ _ => False, ()) with
            | .cons b21 _ => match b21 (bw, ()) with
              | @Expr.group _ _ _ [[.bits 64]] bs22 _ =>
                match bs22 (fun _ _ => False, ()) with
                | .cons b22 _ => match b22 (bt, ()) with
                  | @Expr.group _ _ _ [[.bool, .bits 64, .bits 64, .bits 32]] bs23 _ =>
                    match bs23 (fun _ _ => False, ()) with
                    | .cons b23 _ =>
                      match b23 (any, bt, bw, cnt, ()) with
                      | @Expr.let_ _ _ _ [.bool] _ r24 =>
                        match r24 (false, ()) with
                        | .jnz _ _ eNF => match eNF with
                          | @Expr.group _ _ _ [[]] bsNF _ =>
                            match bsNF (fun _ _ => False, ()) with
                            | .cons bNF _ => bNF ()
                            | _ => .ret (Arg.imm false, ())
                          | _ => .ret (Arg.imm false, ())
                        | _ => .ret (Arg.imm false, ())
                      | _ => .ret (Arg.imm false, ())
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ()))
                                    | _ => .ret (Arg.imm false, ())
                                  | _ => .ret (Arg.imm false, ())
                                | _ => .ret (Arg.imm false, ())
                              | _ => .ret (Arg.imm false, ())
                            | _ => .ret (Arg.imm false, ())
                          | _ => .ret (Arg.imm false, ())
                        | _ => .ret (Arg.imm false, ())
                      | _ => .ret (Arg.imm false, ())
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def buildRPass2P2Exit (Ji : Cont [.bits 32, .bits 64, .bits 32]) (cx : Val i64)
    (v off cnt : Val i32) (fv_b any : Val .bool) (bt bw : Val i64) (iC : Val i32)
    (rpC : Val i64) (nC : Val i32) : Expr Val Cont [.bool] × Expr Val Cont [.bool] :=
  match buildRPass2EntryExpr cx v off cnt fv_b any bt bw with
  | @Expr.let_ _ _ _ [.bits 64] _ n0 => match n0 (0#64, ()) with
    | @Expr.load _ _ _ (.bits 32) _ n1 => match n1 0#32 with
      | @Expr.let_ _ _ _ [.bits 64] _ n2 => match n2 (0#64, ()) with
        | @Expr.let_ _ _ _ [.bool] _ n3 => match n3 (false, ()) with
          | .jnz _ _ nf1 => match nf1 with
            | @Expr.let_ _ _ _ [.bits 64] _ n4 => match n4 (0#64, ()) with
              | @Expr.load _ _ _ (.bits 32) _ n5 => match n5 0#32 with
                | @Expr.let_ _ _ _ [.bits 64] _ n6 => match n6 (0#64, ()) with
                  | @Expr.let_ _ _ _ [.bool] _ n7 => match n7 (false, ()) with
                    | .jnz _ _ nf2 => match nf2 with
                      | @Expr.let_ _ _ _ [.bits 64] _ n8 => match n8 (0#64, ()) with
                        | @Expr.load _ _ _ (.bits 64) _ n9 => match n9 0#64 with
                          | @Expr.let_ _ _ _ [.bool] _ n10 => match n10 (false, ()) with
                            | .jnz _ _ nf3 => match nf3 with
                              | @Expr.group _ _ _ [[.bits 64, .bits 32]] bsInit _ =>
                                match bsInit (fun _ _ => False, ()) with
                                | .cons bInit _ => match bInit (0#64, 0#32, ()) with
                                  | @Expr.group _ _ _ [[.bits 32, .bits 64, .bits 32]] bsP2 _ =>
                                    match bsP2 (Ji, ()) with
                                    | .cons bP2 _ => match bP2 (iC, rpC, nC, ()) with
                                      | @Expr.let_ _ _ _ [.bool] _ p2c => match p2c (false, ()) with
                                        | .jnz _ eLoop eAfter => (eLoop, eAfter)
                                        | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                                      | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                                    | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                                  | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                                | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                              | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                            | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                          | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                        | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                      | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                    | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                  | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
                | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
              | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
            | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
          | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
        | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
      | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
    | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
  | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))

@[expose] public def buildRPass2AfterExpr (cx ixPtr ix2Ptr : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) (nFinal : Val i32) : Expr Val Cont [.bool] :=
  match (buildRPass2P2Exit (fun _ _ => False) cx v off cnt fv_b any bt bw cnt 0#64 nFinal).2 with
  | @Expr.let_ _ _ _ [.bits 64] _ a0 => match a0 (0#64, ()) with
    | @Expr.load _ _ _ (.bits 64) _ a1 => match a1 ixPtr with
      | @Expr.let_ _ _ _ [.bits 64] _ a2 => match a2 (0#64, ()) with
        | @Expr.load _ _ _ (.bits 64) _ a3 => a3 ix2Ptr
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def buildRPass2SExpr (Ji : Cont [.bits 32, .bits 64, .bits 32])
    (cx rsPoolPtr mPtr nSBv : Val i64) (v off cnt : Val i32) (fv_b any : Val .bool)
    (bt bw : Val i64) (iC : Val i32) (rpC : Val i64) (nC mOffBv mlenBv : Val i32)
    (cl ch : Val i64) (fF jF : Val i32) : Expr Val Cont [.bool] :=
  match (buildRPass2P2Exit Ji cx v off cnt fv_b any bt bw iC rpC nC).1 with
  | @Expr.let_ _ _ _ [.bits 64] _ e0 => match e0 (0#64, ()) with
    | @Expr.load _ _ _ (.bits 64) _ e1 => match e1 rsPoolPtr with
      | @Expr.let_ _ _ _ [.bits 64] _ e2 => match e2 (0#64, ()) with
        | @Expr.load _ _ _ (.bits 64) _ e3 => match e3 0#64 with
          | @Expr.let_ _ _ _ [.bits 32] _ e4 => match e4 (0#32, ()) with
            | @Expr.let_ _ _ _ [.bits 64] _ e5 => match e5 (0#64, ()) with
              | @Expr.let_ _ _ _ [.bits 64] _ e6 => match e6 (0#64, ()) with
                | @Expr.let_ _ _ _ [.bits 64] _ e7 => match e7 (0#64, ()) with
                  | @Expr.load _ _ _ (.bits 32) _ e8 => match e8 mOffBv with
                    | @Expr.let_ _ _ _ [.bits 64] _ e9 => match e9 (0#64, ()) with
                      | @Expr.let_ _ _ _ [.bits 64] _ e10 => match e10 (0#64, ()) with
                        | @Expr.let_ _ _ _ [.bits 64] _ e11 => match e11 (mPtr, ()) with
                          | @Expr.let_ _ _ _ [.bits 64] _ e11b => match e11b (0#64, ()) with
                            | @Expr.let_ _ _ _ [.bits 64] _ e11c => match e11c (0#64, ()) with
                              | @Expr.let_ _ _ _ [.bits 64] _ e11d => match e11d (0#64, ()) with
                                | @Expr.load _ _ _ (.bits 32) _ e12 => match e12 mlenBv with
                                  | @Expr.let_ _ _ _ [.bits 64] _ e13 => match e13 (0#64, ()) with
                                    | @Expr.load _ _ _ (.bits 64) _ e14 => (match e14 0#64 with
    | @Expr.let_ _ _ _ [.bits 32] _ e15 => match e15 (0#32, ()) with
      | @Expr.let_ _ _ _ [.bits 64] _ e16 => match e16 (0#64, ()) with
        | @Expr.let_ _ _ _ [.bits 64] _ e17 => match e17 (0#64, ()) with
          | @Expr.let_ _ _ _ [.bits 64] _ e17b => match e17b (0#64, ()) with
            | @Expr.load _ _ _ (.bits 64) _ e18 => match e18 cl with
              | @Expr.let_ _ _ _ [.bits 64] _ e19 => match e19 (0#64, ()) with
                | @Expr.load _ _ _ (.bits 64) _ e20 => match e20 0#64 with
                  | @Expr.let_ _ _ _ [.bits 32] _ e21 => match e21 (0#32, ()) with
                    | @Expr.let_ _ _ _ [.bits 64] _ e22 => match e22 (0#64, ()) with
                      | @Expr.let_ _ _ _ [.bits 64] _ e23 => match e23 (0#64, ()) with
                        | @Expr.let_ _ _ _ [.bits 64] _ e23b => match e23b (0#64, ()) with
                          | @Expr.load _ _ _ (.bits 64) _ e24 => match e24 ch with
                            | @Expr.group _ _ _ [[.bits 32, .bits 32]] bsF _ =>
                              match bsF (fun _ _ => False, ()) with
                              | .cons bF _ => match bF (fF, jF, ()) with
                                | @Expr.let_ _ _ _ [.bool] _ fc => match fc (false, ()) with
                                  | .jnz _ _ eSPre => match eSPre with
                                    | @Expr.let_ _ _ _ [.bits 64] _ s0 => match s0 (0#64, ()) with
                                      | @Expr.let_ _ _ _ [.bits 64] _ s1 => s1 (nSBv, ())
                                      | _ => .ret (Arg.imm false, ())
                                    | _ => .ret (Arg.imm false, ())
                                  | _ => .ret (Arg.imm false, ())
                                | _ => .ret (Arg.imm false, ())
                              | _ => .ret (Arg.imm false, ())
                            | _ => .ret (Arg.imm false, ())
                          | _ => .ret (Arg.imm false, ())
                        | _ => .ret (Arg.imm false, ())
                      | _ => .ret (Arg.imm false, ())
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ()))
                                    | _ => .ret (Arg.imm false, ())
                                  | _ => .ret (Arg.imm false, ())
                                | _ => .ret (Arg.imm false, ())
                              | _ => .ret (Arg.imm false, ())
                            | _ => .ret (Arg.imm false, ())
                          | _ => .ret (Arg.imm false, ())
                        | _ => .ret (Arg.imm false, ())
                      | _ => .ret (Arg.imm false, ())
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def buildRPass2SBranches (Ji : Cont [.bits 32, .bits 64, .bits 32])
    (Js : Cont [.bits 64, .bits 32, .bits 32, .bits 64]) (cx rsPoolPtr mPtr nSBv : Val i64)
    (v off cnt : Val i32) (fv_b any : Val .bool) (bt bw : Val i64) (iC : Val i32)
    (rpC : Val i64) (nC mOffBv mlenBv : Val i32) (cl ch : Val i64) (fF jF : Val i32)
    (rpS : Val i64) (nS_cur jU : Val i32) (S : Val i64) :
    Expr Val Cont [.bool] × Expr Val Cont [.bool] :=
  match buildRPass2SExpr Ji cx rsPoolPtr mPtr nSBv v off cnt fv_b any bt bw iC rpC nC mOffBv
      mlenBv cl ch fF jF with
  | @Expr.group _ _ _ [[.bits 64, .bits 32, .bits 32, .bits 64]] bsS _ =>
    match bsS (Js, ()) with
    | .cons bS _ => match bS (rpS, nS_cur, jU, S, ()) with
      | @Expr.let_ _ _ _ [.bool] _ sc => match sc (false, ()) with
        | .jnz _ eSBody eSAfter => (eSBody, eSAfter)
        | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
      | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
    | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))
  | _ => (.ret (Arg.imm false, ()), .ret (Arg.imm false, ()))

@[expose] public def buildRPass2JExpr (Ji : Cont [.bits 32, .bits 64, .bits 32])
    (Js : Cont [.bits 64, .bits 32, .bits 32, .bits 64])
    (cx rsPoolPtr mPtr nSBv rpoolPtr outPtr : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) (iC : Val i32) (rpC : Val i64)
    (nC mOffBv mlenBv : Val i32) (cl ch : Val i64) (fF jF : Val i32)
    (rpS : Val i64) (nS_cur jU : Val i32) (S : Val i64) : Expr Val Cont [.bool] :=
  match (buildRPass2SBranches Ji Js cx rsPoolPtr mPtr nSBv v off cnt fv_b any bt bw iC rpC nC
      mOffBv mlenBv cl ch fF jF rpS nS_cur jU S).1 with
  | @Expr.let_ _ _ _ [.bits 64] _ j0 => match j0 (0#64, ()) with
    | @Expr.load _ _ _ (.bits 64) _ j1 => match j1 rpoolPtr with
      | @Expr.let_ _ _ _ [.bits 64] _ j2 => match j2 (0#64, ()) with
        | @Expr.let_ _ _ _ [.bits 64] _ j3 => j3 (outPtr, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def buildRPass2JAfterExpr (Ji : Cont [.bits 32, .bits 64, .bits 32])
    (Js : Cont [.bits 64, .bits 32, .bits 32, .bits 64])
    (cx rsPoolPtr mPtr nSBv rpoolPtr outPtr : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) (iC : Val i32) (rpC : Val i64)
    (nC mOffBv mlenBv : Val i32) (cl ch : Val i64) (fF jF : Val i32)
    (rpS : Val i64) (nS_cur jU : Val i32) (S : Val i64)
    (jJ kJ fiJ parJ : Val i32) : Expr Val Cont [.bool] :=
  match buildRPass2JExpr Ji Js cx rsPoolPtr mPtr nSBv rpoolPtr outPtr v off cnt fv_b any bt bw
      iC rpC nC mOffBv mlenBv cl ch fF jF rpS nS_cur jU S with
  | @Expr.group _ _ _ [[.bits 32, .bits 32, .bits 32, .bits 32]] bsJ _ =>
    match bsJ (fun _ _ => False, ()) with
    | .cons bJ _ => match bJ (jJ, kJ, fiJ, parJ, ()) with
      | @Expr.let_ _ _ _ [.bool] _ jc => match jc (false, ()) with
        | .jnz _ _ eJAfter => match eJAfter with
          | @Expr.let_ _ _ _ [.bits 64] _ ja0 =>
            match ja0 (BitVec.signExtend 64 0#32, ()) with
            | @Expr.let_ _ _ _ [.bits 64] _ ja1 => match ja1 (0#64, ()) with
              | @Expr.let_ _ _ _ [.bits 64] _ ja2 =>
                match ja2 (outPtr + BitVec.ofNat 64 0 * 4, ()) with
                | @Expr.let_ _ _ _ [.bits 32] _ ja3 => ja3 (kJ - 1#32, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

/-! ## 2. Shared Pass 2 Pure Helper Lemmas -/

public theorem nat_xor1_mod2 (x : Nat) :
    (x ^^^ 1) % 2 = if x % 2 = 0 then 1 else 0 := by
  have hb := Nat.testBit_xor x 1 0
  simp only [Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod] at hb
  have hm2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hm2' : (x ^^^ 1) % 2 = 0 ∨ (x ^^^ 1) % 2 = 1 := by omega
  rcases hm2 with h0 | h1 <;> rcases hm2' with g0 | g1 <;> simp_all

public theorem list_getLast?_some_eq {α : Type} (xs : List α) (d : α) (hx : 0 < xs.length) :
    xs.getLast? = some (xs.getD (xs.length - 1) d) := by
  have hne : xs ≠ [] := by intro h; subst h; simp at hx
  rw [List.getLast?_eq_some_getLast hne, getD_eq_getElem xs d (by omega),
    List.getLast_eq_getElem]

public theorem neg_polyEvalRange {nOut : Nat} (σ : Nat → Bool)
    (pool tm : List (BitVec 32)) (tl th : List (BitVec 64)) (off n : Nat) :
    -polyEvalRange nOut σ pool tm tl th off n =
      (List.range n).foldl
        (fun acc k => acc + -termEval nOut σ pool tm tl th (off + k)) 0#nOut := by
  induction n with
  | zero => simp [polyEvalRange]
  | succ n ih =>
    rw [polyEvalRange_succ, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, BitVec.neg_add, ih, ← BitVec.sub_eq_add_neg]

public theorem expandSum_signed_eq {nOut bd : Nat} (σ : Nat → Bool)
    (flippedArr : List (BitVec 8)) (pool tm : List (BitVec 32)) (tl th : List (BitVec 64))
    (idx : Nat) (fv_b : Bool)
    (hσ : ∀ w < bd, σ (2 * w + 1) = !(σ (2 * w)))
    (hxs : ∀ x ∈ symListAt pool (tm.getD idx 0#32).toNat, x / 2 < bd) :
    expandSum nOut σ flippedArr (coeff128 nOut (tl.getD idx 0#64) (th.getD idx 0#64)) []
        (if fv_b then 1 else 0) (symListAt pool (tm.getD idx 0#32).toNat) =
      (if fv_b then -termEval nOut σ pool tm tl th idx
       else termEval nOut σ pool tm tl th idx) := by
  rw [expandSum_eq nOut bd σ flippedArr _ [] (if fv_b then 1 else 0) _ hσ hxs]
  simp only [monoValL_nil, Bool.true_and, termEval]
  cases hmv : monoValL σ (symListAt pool (tm.getD idx 0#32).toNat) <;> cases fv_b <;>
    simp [bv]

public theorem ruleBt8_mono (flippedArr : List (BitVec 8)) (rsPool rsM : List (BitVec 32))
    (off a b : Nat) (h : a ≤ b) :
    ruleBt8 flippedArr rsPool rsM off a ≤ ruleBt8 flippedArr rsPool rsM off b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [ruleBt8_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

public theorem ruleBw8_mono (flippedArr : List (BitVec 8)) (rsPool rsM : List (BitVec 32))
    (off a b : Nat) (h : a ≤ b) :
    ruleBw8 flippedArr rsPool rsM off a ≤ ruleBw8 flippedArr rsPool rsM off b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [ruleBw8_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

public theorem flipCond_true_bv (flippedArr : List (BitVec 8)) (x : BitVec 32)
    (hx : (x >>> 1#32).toNat < flippedArr.length)
    (heven : x &&& 1#32 = 0#32)
    (hne : ¬ BitVec.setWidth 32 (flippedArr[x.toNat / 2 ^ (1 % 2 ^ 32)]'(by
        simp; rw [← bv32_shr1_toNat x]; exact hx)) = BitVec.ofNat 32 0) :
    flipCond flippedArr x.toNat = true := by
  simp only [flipCond, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨(bv32_and1_eq_zero_iff x).mp heven, ?_⟩
  rw [getD_eq_getElem flippedArr 0#8 (by rw [← bv32_shr1_toNat x]; exact hx)]
  intro hz; apply hne; simp [hz]

public theorem flipCond_false_nz_bv (flippedArr : List (BitVec 8)) (x : BitVec 32)
    (hx : (x >>> 1#32).toNat < flippedArr.length)
    (heq0 : BitVec.setWidth 32 (flippedArr[x.toNat / 2 ^ (1 % 2 ^ 32)]'(by
        simp; rw [← bv32_shr1_toNat x]; exact hx)) = BitVec.ofNat 32 0) :
    flipCond flippedArr x.toNat = false := by
  simp only [flipCond, Bool.and_eq_false_iff, bne_eq_false_iff_eq]
  right
  rw [getD_eq_getElem flippedArr 0#8 (by rw [← bv32_shr1_toNat x]; exact hx)]
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat heq0
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))] at ht
  simpa using ht

public theorem flipCond_false_odd_bv (flippedArr : List (BitVec 8)) (x : BitVec 32)
    (hodd : ¬ x &&& 1#32 = 0#32) :
    flipCond flippedArr x.toNat = false := by
  simp only [flipCond, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; intro hmod; exact hodd ((bv32_and1_eq_zero_iff x).mpr hmod)

private theorem pass2_J_keep_step {flippedArr : List (BitVec 8)} {rsPool : List (BitVec 32)}
    {mOff rpS S : Nat} {jJ kJ fiJ parJ xJ : BitVec 32} {rpoolJ : List (BitVec 32)}
    (hfl_cond : flipCond flippedArr xJ.toNat = false)
    (hkJ : kJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length + 1)
    (hfiJ : fiJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1)
    (hfiJ_bd : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)))
    (hparJ : parJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.2 % 2)
    (htake_fc : flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) =
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)) +
        (if flipCond flippedArr xJ.toNat then 1 else 0))
    (haccJ_eq : ∀ p < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S) ([], 0, 0)).1.getD p 0)
    (h1 : (1#32 : BitVec 32).toNat = 1) :
    let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)
    let stNext := expandStep flippedArr S stPrev xJ.toNat
    fiJ.toNat = stNext.2.1 ∧
    stNext.2.1 ≤ flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) ∧
    parJ.toNat = stNext.2.2 % 2 ∧
    dedupPush stPrev.1 xJ.toNat = stNext.1 ∧
    (kJ.toNat > 1 → (rpoolJ.getD (rpS + (kJ - 1#32).toNat) 0#32).toNat =
      stPrev.1.getD (stPrev.1.length - 1) 0) := by
  let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
    (expandStep flippedArr S) ([], 0, 0)
  have h1s : fiJ.toNat = (expandStep flippedArr S stPrev xJ.toNat).2.1 := by
    simp [expandStep, hfl_cond, stPrev, hfiJ]
  have h2s : (expandStep flippedArr S stPrev xJ.toNat).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) := by
    simp [expandStep, hfl_cond, stPrev, htake_fc]; omega
  have h3s : parJ.toNat = (expandStep flippedArr S stPrev xJ.toNat).2.2 % 2 := by
    simp [expandStep, hfl_cond, stPrev, hparJ]
  have h4s : dedupPush stPrev.1 xJ.toNat = (expandStep flippedArr S stPrev xJ.toNat).1 := by
    simp [expandStep, hfl_cond, stPrev]
  refine ⟨h1s, h2s, h3s, h4s, fun hk1 => ?_⟩
  have hk_sub : (kJ - 1#32).toNat = kJ.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; omega)), h1]
  rw [hk_sub, hkJ, Nat.add_sub_cancel]
  have hlen_pos : 0 < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length := by omega
  rw [show rpS + ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length =
      rpS + 1 + (((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S) ([], 0, 0)).1.length - 1) by omega]
  exact haccJ_eq _ (Nat.sub_lt hlen_pos Nat.one_pos)

/-! ## 3. Pass 2 Inner `j` Loop WP (`buildR_pass2_J_wp`) -/

private def Pass2JInv (flippedArr : List (BitVec 8)) (rsPool rpoolS : List (BitVec 32))
    (mOff mlen rpS S : Nat) (Fmem : List (BitVec 32) → Mem 64 → Prop)
    (remJ : Nat) (jJ kJ fiJ parJ : BitVec 32) (mJ : Mem 64) : Prop :=
  ∃ rpoolJ : List (BitVec 32),
    let st := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)
    1 ≤ jJ.toNat ∧ jJ.toNat ≤ mlen + 1 ∧ remJ = mlen + 1 - jJ.toNat ∧
    rpoolJ.length = rpoolS.length ∧ kJ.toNat = st.1.length + 1 ∧
    st.1.length ≤ jJ.toNat - 1 ∧ fiJ.toNat = st.2.1 ∧
    st.2.1 ≤ flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)) ∧
    parJ.toNat = st.2.2 % 2 ∧
    (∀ idx < rpS, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32) ∧
    (∀ p < st.1.length, (rpoolJ.getD (rpS + 1 + p) 0#32).toNat = st.1.getD p 0) ∧
    Fmem rpoolJ mJ

private theorem pass2_J_flip0_inv {flippedArr : List (BitVec 8)}
    {rsPool rpoolS rpoolJ : List (BitVec 32)} {mOff mlen rpS : Nat} {S : BitVec 64}
    {Fmem : List (BitVec 32) → Mem 64 → Prop} {jJ kJ fiJ parJ xJ : BitVec 32} {mJ : Mem 64}
    (htake_j : (symListAt rsPool mOff).take jJ.toNat =
      (symListAt rsPool mOff).take (jJ.toNat - 1) ++ [xJ.toNat])
    (htake_fc : flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) =
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)) +
        (if flipCond flippedArr xJ.toNat then 1 else 0))
    (hjJ_le_m : jJ.toNat ≤ mlen)
    (hjJ1_nat : (jJ + 1#32).toNat = jJ.toNat + 1)
    (hfiJ_64 : fiJ.toNat < 64)
    (hmod64 : fiJ.toNat % 2 ^ 64 % 64 = fiJ.toNat)
    (hfl_cond : flipCond flippedArr xJ.toNat = true)
    (hbit_bv : BitVec.setWidth 32 ((S >>> (fiJ.toNat % 2 ^ 64 % 64)) &&& 1) = 0)
    (hrpoolJ : rpoolJ.length = rpoolS.length)
    (hkJ : kJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).1.length + 1)
    (haccJ_le : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).1.length ≤ jJ.toNat - 1)
    (hfiJ : fiJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.1)
    (hfiJ_bd : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)))
    (hparJ : parJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.2 % 2)
    (hprefJ : ∀ idx < rpS, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32)
    (haccJ_eq : ∀ p < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S.toNat) ([], 0, 0)).1.getD p 0)
    (hmJ : Fmem rpoolJ mJ) :
    Pass2JInv flippedArr rsPool rpoolS mOff mlen rpS S.toNat Fmem
      (mlen + 1 - (jJ + 1#32).toNat) (jJ + 1#32) kJ (fiJ + 1#32) parJ mJ := by
  let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
    (expandStep flippedArr S.toNat) ([], 0, 0)
  have hfiJ1_nat : (fiJ + 1#32).toNat = fiJ.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : fiJ.toNat + 1 < 2 ^ 32)]
  have hbit0 : (S.toNat / 2 ^ stPrev.2.1) % 2 = 0 := by
    have h1 := congrArg BitVec.toNat hbit_bv
    rw [hmod64, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at h1
    dsimp only [stPrev]; rw [← hfiJ]; exact h1
  have hstep : expandStep flippedArr S.toNat stPrev xJ.toNat =
      (stPrev.1, stPrev.2.1 + 1, stPrev.2.2) := by
    simp [expandStep, hfl_cond, hbit0]
  refine ⟨rpoolJ, by omega, by omega, rfl, hrpoolJ, ?_, ?_, ?_, ?_, ?_, hprefJ, ?_, hmJ⟩
  all_goals rw [hjJ1_nat, Nat.add_sub_cancel, htake_j, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  · change kJ.toNat = (expandStep _ _ stPrev xJ.toNat).1.length + 1
    rw [hstep]; exact hkJ
  · change (expandStep _ _ stPrev xJ.toNat).1.length ≤ jJ.toNat
    rw [hstep]; dsimp only [stPrev]; omega
  · change (fiJ + 1#32).toNat = (expandStep _ _ stPrev xJ.toNat).2.1
    rw [hstep, hfiJ1_nat, hfiJ]
  · change (expandStep _ _ stPrev xJ.toNat).2.1 ≤ _
    rw [hstep]; dsimp only [stPrev] at hfiJ_bd ⊢
    rw [← htake_j, htake_fc, hfl_cond]; simp only [↓reduceIte]; omega
  · change parJ.toNat = (expandStep _ _ stPrev xJ.toNat).2.2 % 2
    rw [hstep]; exact hparJ
  · change ∀ p < (expandStep _ _ stPrev xJ.toNat).1.length, _
    rw [hstep]; exact haccJ_eq

private theorem pass2_J_flip1_step {flippedArr : List (BitVec 8)}
    {rsPool rpoolJ : List (BitVec 32)} {mOff rpS : Nat} {S : BitVec 64}
    {jJ kJ fiJ parJ xJ : BitVec 32}
    (hfl_cond : flipCond flippedArr xJ.toNat = true)
    (heven : xJ &&& 1#32 = 0#32)
    (_hxJ_half_30 : xJ.toNat / 2 < 0x3FFFFFFF)
    (hfiJ_64 : fiJ.toNat < 64)
    (hmod64 : fiJ.toNat % 2 ^ 64 % 64 = fiJ.toNat)
    (hnz : ¬ BitVec.setWidth 32 ((S >>> (fiJ.toNat % 2 ^ 64 % 64)) &&& 1) = 0)
    (hkJ : kJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).1.length + 1)
    (hfiJ : fiJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.1)
    (hfiJ_bd : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)))
    (hparJ : parJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.2 % 2)
    (htake_fc : flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) =
      flipCount flippedArr ((symListAt rsPool mOff).take (jJ.toNat - 1)) +
        (if flipCond flippedArr xJ.toNat then 1 else 0))
    (haccJ_eq : ∀ p < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S.toNat) ([], 0, 0)).1.getD p 0) :
    let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)
    let stNext := expandStep flippedArr S.toNat stPrev xJ.toNat
    (fiJ + 1#32).toNat = stNext.2.1 ∧
    stNext.2.1 ≤ flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat) ∧
    (parJ ^^^ 1#32).toNat = stNext.2.2 % 2 ∧
    dedupPush stPrev.1 (xJ + 1#32).toNat = stNext.1 ∧
    (kJ.toNat > 1 → (rpoolJ.getD (rpS + (kJ - 1#32).toNat) 0#32).toNat =
      stPrev.1.getD (stPrev.1.length - 1) 0) := by
  let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
    (expandStep flippedArr S.toNat) ([], 0, 0)
  have hfiJ1_nat : (fiJ + 1#32).toNat = fiJ.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : fiJ.toNat + 1 < 2 ^ 32)]
  have hbit1 : (S.toNat / 2 ^ stPrev.2.1) % 2 ≠ 0 := by
    intro h0; apply hnz; apply BitVec.eq_of_toNat_eq
    rw [hmod64, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    dsimp only [stPrev] at h0; rw [← hfiJ] at h0; simp only [h0, Nat.zero_mod]; rfl
  have hxJ1_nat : (xJ + 1#32).toNat = xJ.toNat + 1 := by
    have hmod2 : xJ.toNat % 2 = 0 := (bv32_and1_eq_zero_iff xJ).mp heven
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : xJ.toNat + 1 < 2 ^ 32)]
  have hpar1_nat : (parJ ^^^ 1#32).toNat = (stPrev.2.2 ^^^ 1) % 2 := by
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl, hparJ, nat_xor1_mod2]
    have hmod1 : stPrev.2.2 % 2 = 0 ∨ stPrev.2.2 % 2 = 1 := by omega
    dsimp only [stPrev] at hmod1
    rcases hmod1 with hp | hp <;> rw [hp] <;> rfl
  have h132 : (1#32 : BitVec 32).toNat = 1 := rfl
  refine ⟨hfiJ1_nat.trans (by simp [expandStep, hfl_cond, hbit1, stPrev, hfiJ]),
    ?_, ?_, ?_, ?_⟩
  · simp [expandStep, hfl_cond, hbit1, stPrev, htake_fc]; omega
  · simp [expandStep, hfl_cond, hbit1, stPrev, hpar1_nat]
  · change dedupPush stPrev.1 (xJ + 1#32).toNat = (expandStep flippedArr S.toNat stPrev xJ.toNat).1
    simp [expandStep, hfl_cond, hbit1, stPrev, hxJ1_nat]
  · intro hk1
    have hk_sub : (kJ - 1#32).toNat = kJ.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h132]; omega)), h132]
    rw [hk_sub, hkJ, Nat.add_sub_cancel]
    have hlen_pos : 0 < stPrev.1.length := by dsimp only [stPrev] at hkJ ⊢; omega
    rw [show rpS + stPrev.1.length = rpS + 1 + (stPrev.1.length - 1) by omega]
    exact haccJ_eq (stPrev.1.length - 1) (Nat.sub_lt hlen_pos Nat.one_pos)

private theorem pass2_J_store_inv {flippedArr : List (BitVec 8)}
    {rsPool rpoolS rpoolJ : List (BitVec 32)} {mOff mlen rpS S : Nat}
    {Fmem : List (BitVec 32) → Mem 64 → Prop} {jJ kJ fiP parP xP : BitVec 32} {mNext : Mem 64}
    (hjJ1 : 1 ≤ jJ.toNat) (hjJ_le_m : jJ.toNat ≤ mlen)
    (hjJ1_nat : (jJ + 1#32).toNat = jJ.toNat + 1)
    (hrpS_len : rpS + mlen + 1 ≤ rpoolS.length)
    (hrpoolJ : rpoolJ.length = rpoolS.length)
    (hkJ : kJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length + 1)
    (haccJ_le : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length ≤ jJ.toNat - 1)
    (hprefJ : ∀ idx < rpS, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32)
    (haccJ_eq : ∀ p < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S) ([], 0, 0)).1.getD p 0)
    (hstep_len : ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length ≤ jJ.toNat)
    (hfiP : fiP.toNat = ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1)
    (hfiP_bd : ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat))
    (hparP : parP.toNat = ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.2 % 2)
    (hdedup : dedupPush ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1 xP.toNat =
      ((symListAt rsPool mOff |>.take jJ.toNat).foldl
        (expandStep flippedArr S) ([], 0, 0)).1)
    (hnotdup : ¬ (1 < kJ.toNat ∧ ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.getLast? = some xP.toNat))
    (hmNext : Fmem (rpoolJ.set (rpS + kJ.toNat) xP) mNext) :
    Pass2JInv flippedArr rsPool rpoolS mOff mlen rpS S Fmem
      (mlen + 1 - (jJ + 1#32).toNat) (jJ + 1#32) (kJ + 1#32) fiP parP mNext := by
  let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
    (expandStep flippedArr S) ([], 0, 0)
  let stNext := (symListAt rsPool mOff |>.take jJ.toNat).foldl
    (expandStep flippedArr S) ([], 0, 0)
  have hps := pass2_dedup_slice_ok (rpool := rpoolJ) (rp := rpS) (mlen := mlen)
    (acc := stPrev.1) (x := xP) (by omega) (by dsimp only [stPrev]; omega) haccJ_eq
  have hnotlast : ¬ stPrev.1.getLast? = some xP.toNat := by
    intro h
    by_cases hk1 : 1 < kJ.toNat
    · exact hnotdup ⟨hk1, h⟩
    · have hlen0 : stPrev.1.length = 0 := by dsimp only [stPrev]; omega
      rw [List.length_eq_zero_iff.mp hlen0] at h; cases h
  dsimp only at hps; rw [ite_eq_right hnotlast, hdedup] at hps
  have hidx_store : rpS + kJ.toNat < rpoolJ.length := by omega
  have hkk1 : (kJ + 1#32).toNat = kJ.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : kJ.toNat + 1 < 2 ^ 32)]
  refine ⟨rpoolJ.set (rpS + kJ.toNat) xP, by omega, by omega, rfl,
    by rw [List.length_set]; exact hrpoolJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmNext⟩
  · rw [hjJ1_nat, Nat.add_sub_cancel]; refine hkk1.trans ?_
    change kJ.toNat + 1 = stNext.1.length + 1
    rw [hkJ, ← hdedup]
    dsimp only [stPrev] at hnotlast ⊢
    simp only [dedupPush, ite_eq_right hnotlast, List.length_append, List.length_singleton]
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hstep_len
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hfiP
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hfiP_bd
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hparP
  · intro idx hidx
    rw [← hprefJ idx hidx, getD_set_eq rpoolJ 0#32 xP hidx_store, ite_eq_right (by omega)]
  · rw [hjJ1_nat, Nat.add_sub_cancel]
    intro p hp
    rw [hkJ, show rpS + (stPrev.1.length + 1) = rpS + 1 + stPrev.1.length by omega]
    exact hps.2.2.2 p hp

private theorem pass2_J_dup_inv {flippedArr : List (BitVec 8)}
    {rsPool rpoolS rpoolJ : List (BitVec 32)} {mOff mlen rpS S : Nat}
    {Fmem : List (BitVec 32) → Mem 64 → Prop} {jJ kJ fiP parP xP : BitVec 32} {mJ : Mem 64}
    (hjJ1 : 1 ≤ jJ.toNat) (hjJ_le_m : jJ.toNat ≤ mlen)
    (hjJ1_nat : (jJ + 1#32).toNat = jJ.toNat + 1)
    (hrpS_len : rpS + mlen + 1 ≤ rpoolS.length)
    (hrpoolJ : rpoolJ.length = rpoolS.length)
    (hkJ : kJ.toNat = ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length + 1)
    (haccJ_le : ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length ≤ jJ.toNat - 1)
    (hprefJ : ∀ idx < rpS, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32)
    (haccJ_eq : ∀ p < ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S) ([], 0, 0)).1.getD p 0)
    (hstep_len : ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).1.length ≤ jJ.toNat)
    (hfiP : fiP.toNat = ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1)
    (hfiP_bd : ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.1 ≤
      flipCount flippedArr ((symListAt rsPool mOff).take jJ.toNat))
    (hparP : parP.toNat = ((symListAt rsPool mOff |>.take jJ.toNat).foldl
      (expandStep flippedArr S) ([], 0, 0)).2.2 % 2)
    (hdedup : dedupPush ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S) ([], 0, 0)).1 xP.toNat =
      ((symListAt rsPool mOff |>.take jJ.toNat).foldl
        (expandStep flippedArr S) ([], 0, 0)).1)
    (hk_gt1 : 1 < kJ.toNat)
    (hlastK : kJ.toNat > 1 → (rpoolJ.getD (rpS + (kJ - 1#32).toNat) 0#32).toNat =
      ((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S) ([], 0, 0)).1.getD
        (((symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S) ([], 0, 0)).1.length - 1) 0)
    (hc_eq : rpoolJ.getD (rpS + (kJ - 1#32).toNat) 0#32 = xP)
    (hmJ : Fmem rpoolJ mJ) :
    Pass2JInv flippedArr rsPool rpoolS mOff mlen rpS S Fmem
      (mlen + 1 - (jJ + 1#32).toNat) (jJ + 1#32) kJ fiP parP mJ := by
  let stPrev := (symListAt rsPool mOff |>.take (jJ.toNat - 1)).foldl
    (expandStep flippedArr S) ([], 0, 0)
  have h132 : (1#32 : BitVec 32).toNat = 1 := rfl
  have hk_sub : (kJ - 1#32).toNat = kJ.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h132]; omega)), h132]
  have hlen_pos : 0 < stPrev.1.length := by dsimp only [stPrev]; omega
  have hdup : stPrev.1.getLast? = some xP.toNat := by
    rw [list_getLast?_some_eq stPrev.1 0 hlen_pos, ← hlastK hk_gt1]
    exact congrArg some (congrArg BitVec.toNat hc_eq)
  have hps := pass2_dedup_slice_ok (rpool := rpoolJ) (rp := rpS) (mlen := mlen)
    (acc := stPrev.1) (x := xP) (by omega) (by dsimp only [stPrev]; omega) haccJ_eq
  dsimp only at hps; rw [ite_eq_left hdup, hdedup] at hps
  refine ⟨rpoolJ, by omega, by omega, rfl, hrpoolJ, ?_, ?_, ?_, ?_, ?_, hprefJ, ?_, hmJ⟩
  · rw [hjJ1_nat, Nat.add_sub_cancel, ← hdedup, dedupPush, ite_eq_left hdup]; exact hkJ
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hstep_len
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hfiP
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hfiP_bd
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hparP
  · rw [hjJ1_nat, Nat.add_sub_cancel]; exact hps.2.2.2

private theorem pass2_J_exit_post {Γ : T.Env}
    {Ji : Cont [.bits 32, .bits 64, .bits 32]}
    {Js : Cont [.bits 64, .bits 32, .bits 32, .bits 64]}
    {cx : BitVec 64} {v off cnt : BitVec 32} {fv_b any : Bool} {bt bw : BitVec 64}
    {iC : BitVec 32} {rpC : BitVec 64} {nC mOffBv mlenBv : BitVec 32} {cl ch : BitVec 64}
    {fF jF : BitVec 32} {rpS : BitVec 64} {nS_cur jU : BitVec 32} {S : BitVec 64}
    {s : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {rmLen rpoolLen : Nat} {rmS rm2 : List (BitVec 32)} {rlS rhS rl2 rh2 : List (BitVec 64)}
    {rpoolS rpoolJ : List (BitVec 32)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {Q : Post [.bool]} {X : XPost} {jJ kJ fiJ parJ : BitVec 32}
    (hmlen_eq : mlenBv = rsPool.getD mOffBv.toNat 0#32)
    (hjJ_eq : jJ.toNat = mlenBv.toNat + 1)
    (hrpoolJ : rpoolJ.length = rpoolS.length)
    (hkJ : kJ.toNat = ((symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).1.length + 1)
    (haccJ_le : ((symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).1.length ≤ jJ.toNat - 1)
    (hparJ : parJ.toNat = ((symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
      (expandStep flippedArr S.toNat) ([], 0, 0)).2.2 % 2)
    (hprefJ : ∀ idx < rpS.toNat, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32)
    (haccJ_eq : ∀ p < ((symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length,
      (rpoolJ.getD (rpS.toNat + 1 + p) 0#32).toNat =
        ((symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
          (expandStep flippedArr S.toNat) ([], 0, 0)).1.getD p 0)
    (hmJ : (arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
      array (t := i32) s.rpool rpoolJ ⋆
      buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen
        rm2 rl2 rh2 R) mJ)
    (hAfterJ : ∀ (jJ kJ fiJ parJ : BitVec 32) (rpoolJ : List (BitVec 32)) (mJ : Mem 64),
      jJ.toNat = mlenBv.toNat + 1 → rpoolJ.length = rpoolS.length →
      kJ.toNat = ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length + 1 →
      ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length ≤ mlenBv.toNat →
      parJ.toNat = ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).2.2 % 2 →
      (∀ idx < rpS.toNat, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32) →
      (∀ p < ((symListAt rsPool mOffBv.toNat).foldl
          (expandStep flippedArr S.toNat) ([], 0, 0)).1.length,
        (rpoolJ.getD (rpS.toNat + 1 + p) 0#32).toNat =
          ((symListAt rsPool mOffBv.toNat).foldl
            (expandStep flippedArr S.toNat) ([], 0, 0)).1.getD p 0) →
      (arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
        array (t := i32) s.rpool rpoolJ ⋆
        buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen
          rm2 rl2 rh2 R) mJ →
      wp Γ Q X (buildRPass2JAfterExpr Ji Js cx s.rs_pool
        (s.rs_pool + BitVec.setWidth 64 mOffBv * 4)
        (1#64 <<< ((fF.setWidth 64).toNat % 64)) s.rpool (s.rpool + rpS * 4) v off cnt fv_b any
        bt bw iC rpC nC mOffBv mlenBv cl ch fF jF rpS nS_cur jU S jJ kJ fiJ parJ) mJ) :
    wp Γ Q X (buildRPass2JAfterExpr Ji Js cx s.rs_pool
      (s.rs_pool + BitVec.setWidth 64 mOffBv * 4)
      (1#64 <<< ((fF.setWidth 64).toNat % 64)) s.rpool (s.rpool + rpS * 4) v off cnt fv_b any
      bt bw iC rpC nC mOffBv mlenBv cl ch fF jF rpS nS_cur jU S jJ kJ fiJ parJ) mJ := by
  have htake_all : (symListAt rsPool mOffBv.toNat).take (jJ.toNat - 1) =
      symListAt rsPool mOffBv.toNat := by
    rw [hjJ_eq, Nat.add_sub_cancel]
    apply List.take_of_length_le
    simp only [symListAt, ← hmlen_eq, List.length_map, List.length_range, le_refl]
  exact hAfterJ jJ kJ fiJ parJ rpoolJ mJ hjJ_eq hrpoolJ
    (by rw [htake_all] at hkJ; exact hkJ)
    (by rw [← htake_all]; exact Nat.le_trans haccJ_le (by omega))
    (by rw [htake_all] at hparJ; exact hparJ) hprefJ
    (fun p hp => by rw [← htake_all] at hp ⊢; exact haccJ_eq p hp) hmJ

public theorem buildR_pass2_J_wp (Γ : T.Env)
    {Ji : Cont [.bits 32, .bits 64, .bits 32]}
    {Js : Cont [.bits 64, .bits 32, .bits 32, .bits 64]}
    {cx : BitVec 64} {v off cnt : BitVec 32} {fv_b any : Bool} {bt bw : BitVec 64}
    {iC : BitVec 32} {rpC : BitVec 64} {nC mOffBv mlenBv : BitVec 32} {cl ch : BitVec 64}
    {fF jF : BitVec 32} {rpS : BitVec 64} {nS_cur jU : BitVec 32} {S : BitVec 64}
    {s : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {rmLen rpoolLen : Nat} {rmS rm2 : List (BitVec 32)} {rlS rhS rl2 rh2 : List (BitVec 64)}
    {rpoolS : List (BitVec 32)} {R : Mem 64 → Prop} {mS : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hnn_bd : s.n_nets.toNat ≤ 0x3FFFFFFF) (hfl_len : s.n_nets.toNat ≤ flippedArr.length)
    (hmlen_eq : mlenBv = rsPool.getD mOffBv.toNat 0#32)
    (hmlen_32 : mlenBv.toNat + 1 < 2 ^ 32)
    (hmlen_end : mOffBv.toNat + mlenBv.toNat + 1 ≤ rsPool.length)
    (hxs_bd : ∀ x ∈ symListAt rsPool mOffBv.toNat, x / 2 < s.n_nets.toNat)
    (hf_max : flipCount flippedArr (symListAt rsPool mOffBv.toNat) ≤ arRMaxF)
    (hrpS_len : rpS.toNat + mlenBv.toNat + 1 ≤ rpoolS.length)
    (_hrpS_32 : rpS.toNat + mlenBv.toNat + 1 < 2 ^ 32)
    (hmS : (arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆
      array64 s.rh rhS ⋆ array (t := i32) s.rpool rpoolS ⋆
      buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen
        rm2 rl2 rh2 R) mS)
    (hAfterJ : ∀ (jJ kJ fiJ parJ : BitVec 32) (rpoolJ : List (BitVec 32)) (mJ : Mem 64),
      jJ.toNat = mlenBv.toNat + 1 → rpoolJ.length = rpoolS.length →
      kJ.toNat = ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length + 1 →
      ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).1.length ≤ mlenBv.toNat →
      parJ.toNat = ((symListAt rsPool mOffBv.toNat).foldl
        (expandStep flippedArr S.toNat) ([], 0, 0)).2.2 % 2 →
      (∀ idx < rpS.toNat, rpoolJ.getD idx 0#32 = rpoolS.getD idx 0#32) →
      (∀ p < ((symListAt rsPool mOffBv.toNat).foldl
          (expandStep flippedArr S.toNat) ([], 0, 0)).1.length,
        (rpoolJ.getD (rpS.toNat + 1 + p) 0#32).toNat =
          ((symListAt rsPool mOffBv.toNat).foldl
            (expandStep flippedArr S.toNat) ([], 0, 0)).1.getD p 0) →
      (arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
        array (t := i32) s.rpool rpoolJ ⋆
        buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen
          rm2 rl2 rh2 R) mJ →
      wp Γ Q X (buildRPass2JAfterExpr Ji Js cx s.rs_pool
        (s.rs_pool + BitVec.setWidth 64 mOffBv * 4)
        (1#64 <<< ((fF.setWidth 64).toNat % 64)) s.rpool (s.rpool + rpS * 4) v off cnt fv_b any
        bt bw iC rpC nC mOffBv mlenBv cl ch fF jF rpS nS_cur jU S jJ kJ fiJ parJ) mJ) :
    wp Γ Q X (buildRPass2JExpr Ji Js cx s.rs_pool (s.rs_pool + BitVec.setWidth 64 mOffBv * 4)
      (1#64 <<< ((fF.setWidth 64).toNat % 64)) s.rpool (s.rpool + rpS * 4) v off cnt fv_b any
      bt bw iC rpC nC mOffBv mlenBv cl ch fF jF rpS nS_cur jU S) mS := by
  let Fro0 : Mem 64 → Prop :=
    arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
      buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen rm2 rl2 rh2 R
  let Fmem : List (BitVec 32) → Mem 64 → Prop := fun rp =>
    arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆ array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
      array (t := i32) s.rpool rp ⋆
      buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen rm2 rl2 rh2 R
  dsimp only [buildRPass2JExpr, buildRPass2SBranches, buildRPass2SExpr, buildRPass2P2Exit,
    buildRPass2EntryExpr]
  refine wp_loop_group (ts := [i32, i32, i32, i32]) (fun remJ pJ mJ =>
      Pass2JInv flippedArr rsPool rpoolS mOffBv.toNat mlenBv.toNat rpS.toNat S.toNat Fmem
        remJ pJ.1 pJ.2.1 pJ.2.2.1 pJ.2.2.2.1 mJ)
    ?_ ?_
  · intro Jj remJ pJ mJ hrecJ hinv
    rcases pJ with ⟨jJ, kJ, fiJ, parJ, ⟨⟩⟩
    dsimp only [Pass2JInv] at hinv
    refine hinv.elim fun rpoolJ h0 => ?_; clear hinv
    have hjJ1 := h0.1; have hjJle := h0.2.1; have hremJ := h0.2.2.1; have hrpoolJ := h0.2.2.2.1
    have h1 := h0.2.2.2.2; clear h0
    have hkJ := h1.1; have haccJ_le := h1.2.1; have hfiJ := h1.2.2.1; have hfiJ_bd := h1.2.2.2.1
    have h2 := h1.2.2.2.2; clear h1
    have hparJ := h2.1; have hprefJ := h2.2.1; have haccJ_eq := h2.2.2.1; have hmJ := h2.2.2.2
    clear h2
    dsimp only [Fmem] at hmJ
    have hmJ_ro : (array (t := i32) s.rpool rpoolJ ⋆ Fro0) mJ := by
      dsimp only [Fro0]; exact sep_cast hmJ (by ac_rfl)
    have hPackRo : ∀ rp' m', (array (t := i32) s.rpool rp' ⋆ Fro0) m' → Fmem rp' m' := by
      intro rp' m' h'; dsimp only [Fro0, Fmem] at h' ⊢; exact sep_cast h' (by ac_rfl)
    have hmOff64 : (BitVec.setWidth 64 mOffBv).toNat = mOffBv.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega)]
    sym =>
      peel_blocks; fstep; fstep
      · fsteps_nogrp
        ftactic =>
          have hjJ_le_m : jJ.toNat ≤ mlenBv.toNat := by wnf_omega
          have hmJ_lt : mOffBv.toNat + jJ.toNat < rsPool.length := by wnf_omega
          let xJ := rsPool[mOffBv.toNat + jJ.toNat]'hmJ_lt
          have hxj_eq : xJ.toNat = (rsPool.getD (mOffBv.toNat + jJ.toNat) 0#32).toNat :=
            congrArg BitVec.toNat (getD_eq_getElem rsPool 0#32 hmJ_lt).symm
          have htake_j : (symListAt rsPool mOffBv.toNat).take jJ.toNat =
              (symListAt rsPool mOffBv.toNat).take (jJ.toNat - 1) ++ [xJ.toNat] := by
            rw [hxj_eq]; exact symListAt_take_succ hjJ1 (by rw [← hmlen_eq]; exact hjJ_le_m)
          have hxj_mem : xJ.toNat ∈ symListAt rsPool mOffBv.toNat := by
            simp only [symListAt, ← hmlen_eq, List.mem_map, List.mem_range]
            refine ⟨jJ.toNat - 1, by wnf_omega, ?_⟩
            rw [show mOffBv.toNat + 1 + (jJ.toNat - 1) = mOffBv.toNat + jJ.toNat by wnf_omega,
              ← hxj_eq]
          have hxj_half : xJ.toNat / 2 < flippedArr.length :=
            Nat.lt_of_lt_of_le (hxs_bd _ hxj_mem) hfl_len
          have hxJ_half : (xJ >>> 1#32).toNat < flippedArr.length := by
            rw [bv32_shr1_toNat]; exact hxj_half
          let stPrev := (symListAt rsPool mOffBv.toNat |>.take (jJ.toNat - 1)).foldl
            (expandStep flippedArr S.toNat) ([], 0, 0)
          have htake_fc : flipCount flippedArr ((symListAt rsPool mOffBv.toNat).take jJ.toNat) =
              flipCount flippedArr ((symListAt rsPool mOffBv.toNat).take (jJ.toNat - 1)) +
                (if flipCond flippedArr xJ.toNat then 1 else 0) := by
            rw [htake_j, flipCount_append, flipCount_cons, flipCount_nil]; simp only [Nat.add_zero]
          have hjJ1_nat : (jJ + 1#32).toNat = jJ.toNat + 1 := bv32_add1_toNat (by wnf_omega)
          have hfc_pref : flipCount flippedArr
              ((symListAt rsPool mOffBv.toNat).take (jJ.toNat - 1)) ≤
              flipCount flippedArr (symListAt rsPool mOffBv.toNat) := by
            conv => rhs; rw [← List.take_append_drop (jJ.toNat - 1) (symListAt rsPool mOffBv.toNat)]
            rw [flipCount_append]; wnf_omega
          have hfiJ_64 : fiJ.toNat < 64 := by have : arRMaxF = 24 := rfl; wnf_omega
          refine wp_join_group (ts := [i32, i32, i32, i32]) (fun pP mP =>
              mP = mJ ∧
              let stNext := expandStep flippedArr S.toNat stPrev xJ.toNat
              pP.1 = jJ ∧ pP.2.1.toNat = stNext.2.1 ∧
              stNext.2.1 ≤ flipCount flippedArr ((symListAt rsPool mOffBv.toNat).take jJ.toNat) ∧
              pP.2.2.1.toNat = stNext.2.2 % 2 ∧
              dedupPush stPrev.1 pP.2.2.2.1.toNat = stNext.1 ∧
              (kJ.toNat > 1 → (rpoolJ.getD (rpS.toNat + (kJ - 1#32).toNat) 0#32).toNat =
                stPrev.1.getD (stPrev.1.length - 1) 0))
            ?_ ?_
          · intro Jp pP mP hpP
            rcases pP with ⟨jP, fiP, parP, xP, ⟨⟩⟩
            dsimp only at hpP
            have hmP : mP = mJ := hpP.1; have hjP : jP = jJ := hpP.2.1
            have hfiP := hpP.2.2.1; have hfiP_bd := hpP.2.2.2.1
            have hparP := hpP.2.2.2.2.1; have hdedup := hpP.2.2.2.2.2.1
            have hlastK := hpP.2.2.2.2.2.2; clear hpP
            cases hmP; cases hjP
            let stNext := (symListAt rsPool mOffBv.toNat |>.take jJ.toNat).foldl
              (expandStep flippedArr S.toNat) ([], 0, 0)
            have hstNext_eq : expandStep flippedArr S.toNat stPrev xJ.toNat = stNext := by
              dsimp only [stNext, stPrev]
              rw [htake_j, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hstNext_eq] at hfiP hfiP_bd hparP hdedup
            have hstep_len : stNext.1.length ≤ jJ.toNat := by
              dsimp only [stNext]
              have h1 := expandFold_len_le flippedArr S.toNat
                ((symListAt rsPool mOffBv.toNat).take jJ.toNat) [] 0 0
              simp only [List.length_nil, Nat.zero_add, List.length_take] at h1; wnf_omega
            refine wp_join_group (ts := []) (fun _ mK =>
                mK = mJ ∧ ¬ (1 < kJ.toNat ∧ stPrev.1.getLast? = some xP.toNat))
              ?_ ?_
            · intro Jk _ mK hmK_p
              cases hmK_p.1
              have hnotdup := hmK_p.2; clear hmK_p
              have hidx_store : rpS.toNat + kJ.toNat < rpoolJ.length := by wnf_omega
              have hk64 : (kJ.setWidth 64).toNat = kJ.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega)]
              dsimp only [Fro0] at hmJ_ro hPackRo
              generalize hFro : (arCtxMem cx s ⋆ array (t := i32) s.rm rmS ⋆
                array64 s.rl rlS ⋆ array64 s.rh rhS ⋆
                buildRPass2Ro s ruleOff ruleN rsM rsL rsH rsPool flippedArr rmLen rpoolLen
                  rm2 rl2 rh2 R) = Fro at hmJ_ro hPackRo
              clear Fro0 hFro hmS hmJ hAfterJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hrecJ (mlenBv.toNat + 1 - (jJ + 1#32).toNat)
                    (jJ + 1#32, kJ + 1#32, fiP, parP, ()) _
                    (by rw [hremJ, hjJ1_nat]; wnf_omega)
                    (pass2_J_store_inv hjJ1 hjJ_le_m hjJ1_nat hrpS_len hrpoolJ hkJ haccJ_le hprefJ
                      haccJ_eq hstep_len hfiP hfiP_bd hparP hdedup hnotdup
                      (hPackRo _ _ (by framecalc)))
            · intro Jk hJk
              have h132 : (1#32 : BitVec 32).toNat = 1 := rfl
              have hlen_st : stPrev.1.length + 1 = kJ.toNat := hkJ.symm
              clear Fro0 hmJ_ro hPackRo hmS hAfterJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk_gt1 : 1 < kJ.toNat := ‹(1 : BitVec 32).toNat < kJ.toNat›
                    have hk_sub : (kJ - 1#32).toNat = kJ.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h132]; wnf_omega)),
                        h132]
                    have hk1_lt : rpS.toNat + (kJ - 1#32).toNat < rpoolJ.length := by wnf_omega
                    refine hrecJ (mlenBv.toNat + 1 - (jJ + 1#32).toNat)
                      (jJ + 1#32, kJ, fiP, parP, ()) mJ
                      (by rw [hremJ, hjJ1_nat]; wnf_omega)
                      (pass2_J_dup_inv hjJ1 hjJ_le_m hjJ1_nat hrpS_len hrpoolJ hkJ haccJ_le hprefJ
                        haccJ_eq hstep_len hfiP hfiP_bd hparP hdedup hk_gt1 hlastK ?_ hmJ)
                    rw [getD_eq_getElem rpoolJ 0#32 hk1_lt]
                    simpa only [hk_sub]
                · ftactic =>
                    have hk_gt1 : 1 < kJ.toNat := ‹(1 : BitVec 32).toNat < kJ.toNat›
                    have hk_sub : (kJ - 1#32).toNat = kJ.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h132]; wnf_omega)),
                        h132]
                    have hk1_lt : rpS.toNat + (kJ - 1#32).toNat < rpoolJ.length := by wnf_omega
                    have hlen_pos : 0 < stPrev.1.length := by wnf_omega
                    have hlast_eq : (rpoolJ[rpS.toNat + (kJ - 1#32).toNat]'hk1_lt).toNat =
                        stPrev.1.getD (stPrev.1.length - 1) 0 := by
                      rw [← getD_eq_getElem rpoolJ 0#32 hk1_lt]; exact hlastK hk_gt1
                    refine ⟨rfl, fun ⟨_, hgl⟩ => ?_⟩
                    rw [list_getLast?_some_eq stPrev.1 0 hlen_pos, ← hlast_eq,
                      ← getD_eq_getElem rpoolJ 0#32 hk1_lt] at hgl
                    have hneg_getD : ¬ rpoolJ.getD (rpS.toNat + (kJ - 1#32).toNat) 0#32 = xP := by
                      rw [getD_eq_getElem rpoolJ 0#32 hk1_lt]
                      simpa only [hk_sub]
                    exact hneg_getD (BitVec.eq_of_toNat_eq (Option.some.inj hgl))
                · ftactic =>
                    have hnotlt : ¬ 1 < kJ.toNat := ‹¬ (1 : BitVec 32).toNat < kJ.toNat›
                    exact ⟨rfl, fun ⟨hk_gt1, _⟩ => hnotlt hk_gt1⟩
          · intro Jp hJp
            have hxJ_half' : xJ.toNat / 2 < flippedArr.length := hxj_half
            have hxJ_bd30 : xJ.toNat / 2 < 0x3FFFFFFF :=
              Nat.lt_of_lt_of_le (hxs_bd _ hxj_mem) hnn_bd
            have hmod64 : fiJ.toNat % 2 ^ 64 % 64 = fiJ.toNat := by
              rw [Nat.mod_eq_of_lt (by wnf_omega : fiJ.toNat < 2 ^ 64), Nat.mod_eq_of_lt hfiJ_64]
            clear Fro0 hmJ_ro hPackRo hmS hAfterJ
            sym =>
              fsteps
              · ftactic =>
                  have hfl_cond :=
                    flipCond_true_bv flippedArr xJ hxJ_half (by simpa only [xJ])
                      (by simpa only [xJ])
                  exact hrecJ (mlenBv.toNat + 1 - (jJ + 1#32).toNat)
                    (jJ + 1#32, kJ, fiJ + 1#32, parJ, ()) mJ
                    (by rw [hremJ, hjJ1_nat]; wnf_omega)
                    (pass2_J_flip0_inv htake_j htake_fc hjJ_le_m hjJ1_nat hfiJ_64 hmod64
                      hfl_cond ‹_› hrpoolJ hkJ haccJ_le hfiJ hfiJ_bd hparJ hprefJ haccJ_eq hmJ)
              · ftactic =>
                  have heven : xJ &&& 1#32 = 0#32 := by simpa only [xJ]
                  have hfl_cond :=
                    flipCond_true_bv flippedArr xJ hxJ_half heven (by simpa only [xJ])
                  exact ⟨rfl, rfl, pass2_J_flip1_step hfl_cond heven hxJ_bd30 hfiJ_64 hmod64
                    ‹_› hkJ hfiJ hfiJ_bd hparJ htake_fc haccJ_eq⟩
              · ftactic =>
                  have hfl_cond :=
                    flipCond_false_nz_bv flippedArr xJ hxJ_half (by simpa only [xJ])
                  exact ⟨rfl, rfl,
                    pass2_J_keep_step hfl_cond hkJ hfiJ hfiJ_bd hparJ htake_fc haccJ_eq rfl⟩
              · ftactic =>
                  have hfl_cond := flipCond_false_odd_bv flippedArr xJ (by simpa only [xJ])
                  exact ⟨rfl, rfl,
                    pass2_J_keep_step hfl_cond hkJ hfiJ hfiJ_bd hparJ htake_fc haccJ_eq rfl⟩
      · fstep; fstep; fstep; fstep
        ftactic =>
          exact pass2_J_exit_post hmlen_eq (by wnf_omega) hrpoolJ hkJ haccJ_le hparJ hprefJ
            haccJ_eq hmJ hAfterJ
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ mlenBv.toNat (1#32, 1#32, 0#32, 0#32, ()) mS
          ⟨rpoolS, Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _),
            (Nat.add_sub_cancel mlenBv.toNat 1).symm,
            rfl, rfl, Nat.zero_le 0, rfl, Nat.zero_le _, rfl,
            fun _ _ => rfl, fun _ hp => absurd hp (Nat.not_lt_zero _), hmS⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
