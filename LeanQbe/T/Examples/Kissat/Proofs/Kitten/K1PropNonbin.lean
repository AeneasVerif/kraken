/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc Non-Binary Watch Helper for `kitten_propagate` (`Proofs.Kitten.K1PropNonbin`)

Contains `k1PropRelocExpr`/`k1_prop_reloc`, `k1PropNonbinTailExpr`/`k1_prop_nonbin_tail`, and
`k1PropNonbinLoadExpr`/`k1_prop_nonbin_load` (`0` `Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Watch Relocation Sub-Block (`k1_prop_reloc`) -/

private theorem k1_prop_reloc_unlink {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {prev nl nxt : BitVec 32}
    {wh wl : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont []}
    (hnl_wh : nl.toNat < wh.length)
    (hprv_wl : prev ≠ 0xFFFFFFFF#32 → (prev <<< (1 : Nat)).toNat < wl.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆ Rtail)) m)
    (hJs : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (if prev = 0xFFFFFFFF#32 then wh.set nl.toNat nxt else wh) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (if prev = 0xFFFFFFFF#32 then wl else wl.set (prev <<< (1 : Nat)).toNat nxt) ⋆
          Rtail)) m' → Js () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var prev, Arg.imm 4294967295, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js ()))
        (Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var prev, Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' _ hp _ hm'
        have heq : prev = 0xFFFFFFFF#32 := by assumption
        rw [hp] at hm'
        simp only [heq, ↓reduceIte]; exact hm'
    · ftactic =>
        have hne : prev ≠ 0xFFFFFFFF#32 := by assumption
        have hpwl := hprv_wl hne
        rw [k1p_pull1] at hm
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m' _ hp _ hm'
            rw [hp] at hm'
            simp only [hne, ↓reduceIte]; exact sep_cast hm' (by ac_rfl)

private theorem k1_prop_reloc_unlink_tail {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {prev nl nxt : BitVec 32}
    {wt : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont []}
    (hnl_wt : nl.toNat < wt.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail) m)
    (hJs : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (if nxt = 0xFFFFFFFF#32 then wt.set nl.toNat prev else wt) ⋆ Rtail) m' →
      Js () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var nxt, Arg.imm 4294967295, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) prev) (Arg.var p.fst) (Expr.jump Js ()))
        (Expr.jump Js ())) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' _ hp _ hm'
        have heq : nxt = 0xFFFFFFFF#32 := by assumption
        rw [hp] at hm'
        simp only [heq, ↓reduceIte]; exact hm'
    · ftactic =>
        have hne : nxt ≠ 0xFFFFFFFF#32 := by assumption
        simp only [hne, ↓reduceIte]; exact hm

private theorem k1_prop_reloc_wsteps {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {w repl other : BitVec 32}
    {wh wl wt : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i32]}
    (hrepl_wh : repl.toNat < wh.length) (hrepl_wt : repl.toNat < wt.length)
    (hw_wl0 : (w <<< (1 : Nat)).toNat < wl.length)
    (hw_wl1 : ((w <<< (1 : Nat)) + 1#32).toNat < wl.length)
    (htl_wl : wt[repl.toNat]'hrepl_wt ≠ 0xFFFFFFFF#32 →
      ((wt[repl.toNat]'hrepl_wt) <<< (1 : Nat)).toNat < wl.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail))) m)
    (hk : ∀ m',
      let tl := wt[repl.toNat]'hrepl_wt
      let wl1 := (wl.set (w <<< (1 : Nat)).toNat 0xFFFFFFFF#32).set
        ((w <<< (1 : Nat)) + 1#32).toNat other
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (if tl = 0xFFFFFFFF#32 then wh.set repl.toNat w else wh) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (if tl = 0xFFFFFFFF#32 then wl1 else wl1.set (tl <<< (1 : Nat)).toNat w) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
          (wt.set repl.toNat w) ⋆ Rtail))) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64,
          args := (Arg.var (w <<< (1 : Nat)), ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
      Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst)
        (Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var (w <<< (1 : Nat)), Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
          (Expr.group (sig := [[]])
            (fun _Js => Blocks.cons (fun _p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) k) Blocks.nil)
            fun Js =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
              fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump Js.fst ()))
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
                fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump Js.fst ()))))) m := by
  let tl := wt[repl.toNat]'hrepl_wt
  let wl1 := (wl.set (w <<< (1 : Nat)).toNat 0xFFFFFFFF#32).set
    ((w <<< (1 : Nat)) + 1#32).toNat other
  rw [k1p_pull1] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ _ hp1 _ _ m2 _ hp2 _ hm2
      rw [hp2, hp1, ← k1p_pull1] at hm2
      refine wp_join0 (fun m3 =>
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (if tl = 0xFFFFFFFF#32 then wh.set repl.toNat w else wh) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (if tl = 0xFFFFFFFF#32 then wl1 else wl1.set (tl <<< (1 : Nat)).toNat w) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail))) m3) ?_ ?_
      · intro _Js m3 hm3
        rw [Blocks.get_here]
        rw [k1p_pull2] at hm3
        generalize hWh1 : (if tl = 0xFFFFFFFF#32 then wh.set repl.toNat w else wh) = wh1 at hm3
        generalize hWl1 : (if tl = 0xFFFFFFFF#32 then wl1 else wl1.set (tl <<< (1 : Nat)).toNat w) =
            wl2 at hm3
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i hp4 _ hm4
            rw [hp4, ← hWh1, ← hWl1, ← k1p_pull2] at hm4
            exact hk _ hm4
      · intro _Js _hJs
        rw [k1p_pull2] at hm2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hteq : tl = 0xFFFFFFFF#32 := by assumption
              rename_i hp3 _ _ hp3b _ hm3
              rw [hp3, hp3b] at hm3
              simp only [hteq, ↓reduceIte]
              dsimp only [wl1]
              exact sep_cast hm3 (by ac_rfl)
          · ftactic =>
              have htne : tl ≠ 0xFFFFFFFF#32 := by assumption
              have htl_wl1 : (tl <<< (1 : Nat)).toNat < wl1.length := by
                dsimp only [wl1]; simp [List.length_set]; exact htl_wl htne
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [← k1p_pull2, k1p_pull1] at hm2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i hp3 _ hm3
                      rw [hp3] at hm3
                      simp only [htne, ↓reduceIte]
                      dsimp only [wl1, tl]
                      exact sep_cast hm3 (by ac_rfl)

@[expose, reducible] public def k1PropRelocExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr cl : BitVec 64)
    (te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl ri repl other nxt : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cl, Arg.var p.fst, ()) } fun p =>
  Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cl, Arg.var p.fst, ()) }
      fun p =>
    Expr.store (Arg.var (t := i32) repl) (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ri, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cl, Arg.var p.fst, ()) }
        fun p =>
      Expr.store (Arg.var (t := i32) nl) (Arg.var p.fst)
        (Expr.group (sig := [[]])
          (fun _Js_1 => Blocks.cons (fun _p =>
            Expr.group (sig := [[]])
              (fun _Js_2 => Blocks.cons (fun _p =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var (w1 <<< (1 : Nat)), ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
                  fun p =>
                Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var (w1 <<< (1 : Nat)), Arg.imm 1, ()) } fun p =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
                    fun p =>
                  Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
                    (Expr.group (sig := [[]])
                      (fun _Js_3 => Blocks.cons (fun _p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w1) (Arg.var p.fst)
                          (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var tk1,
                            Arg.var (vis1 + 1#64), Arg.var prev1, Arg.var (t := i32) nxt, ())))
                        Blocks.nil)
                      fun Js_3 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var repl, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                            Arg.var p.fst, ()) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w1) (Arg.var p.fst) (Expr.jump Js_3.fst ()))
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.shl i32,
                            args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w1) (Arg.var p.fst)
                          (Expr.jump Js_3.fst ()))))) Blocks.nil)
              fun Js_2 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var nxt, Arg.imm 4294967295, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl, ()) }
                  fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                      Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var (t := i32) prev1) (Arg.var p.fst) (Expr.jump Js_2.fst ()))
                (Expr.jump Js_2.fst ())) Blocks.nil)
          fun Js_1 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var prev1, Arg.imm 4294967295, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js_1.fst ()))
            (Expr.let_
              { sig := [i32, i32], code := OpCode.shl i32,
                args := (Arg.var prev1, Arg.imm 1, ()) } fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js_1.fst ())))))

private theorem k1p_flatten_nodup_disj {chains : List (List Nat)} (hnd : chains.flatten.Nodup) :
    ∀ i j (hi : i < chains.length) (hj : j < chains.length), i ≠ j →
      ∀ a ∈ chains[i]'hi, a ∉ chains[j]'hj := by
  induction chains with
  | nil => intro _ _ hi; simp at hi
  | cons c cs ih =>
    intro i j hi hj hne a ha
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro haj
        exact hnd.2.2 a ha a (List.mem_flatten.mpr ⟨cs[j']'(Nat.lt_of_succ_lt_succ hj),
          List.getElem_mem _, haj⟩) rfl
    | succ i' =>
      cases j with
      | zero =>
        intro haj
        exact hnd.2.2 a haj a (List.mem_flatten.mpr ⟨cs[i']'(Nat.lt_of_succ_lt_succ hi),
          List.getElem_mem _, ha⟩) rfl
      | succ j' =>
        exact ih hnd.2.1 i' j' (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)) a ha

public theorem k1_prop_reloc {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr cl : BitVec 64} {ks0 ks1 : KittenState}
    {hdrTe hdrUn prop te1 un1 prev1 w1 nl off ri repl other nxt : BitVec 32}
    {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (_hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (_hw0_mc : w1.toNat < 2 * E.maxCl)
    (hoff_eq : off = ks1.clOff[w1.toNat / 2]?.getD 0#32)
    (hcl_eq : cl = kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 off * 4)
    (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (hother_eq : other =
      ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (wslot w1.toNat ^^^ 1)]?.getD 0#32)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < kittenClauseSize ks1 (w1.toNat / 2))
    (hrepl_eq : repl = ks1.arena[off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_nv : ks1.vals[repl.toNat]? ≠ some 2#8)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1) ks1 Rfr m)
    (hL1 : ∀ (chains' : List (List Nat)) (wslot' : Nat → Nat) (ks' : KittenState) (m' : Mem 64),
      K1PropStateInv E P ks0 prop te1 un1 ks' →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' wslot' done todo' prev1 nxt →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks') ks' Rfr m' →
      L1 (te1, un1, tk1, vis1 + 1#64, prev1, nxt, ()) m') :
    wp Γ Q X (k1PropRelocExpr L1 E kPtr cl te1 un1 tk1 vis1 prev1 w1 nl ri repl other nxt) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hwf_c := hcl.cl_wf _ hw0_nc
  have hal := hcl.alen_le; have hnv := hcl.nv_le; have hnc := hcl.nc_le
  have hoff_nat : off.toNat = kittenClauseOff ks1 (w1.toNat / 2) := by rw [hoff_eq]; rfl
  have hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2) := by omega
  have hcap0 : off.toNat < E.acap := by rw [hoff_nat]; omega
  have hcap1 : off.toNat + 1 < E.acap := by rw [hoff_nat]; omega
  have hcap_r : off.toNat + ri.toNat < E.acap := by rw [hoff_nat]; omega
  have har_len : ks1.arena.length = E.acap := hsh.arena_len
  have hrepl_mem : repl.toNat ∈ kittenClauseLits ks1 (w1.toNat / 2) := by
    rw [hrepl_eq, hoff_nat, kitten_mem_clauseLits_iff (by rw [har_len]; omega)]
    exact ⟨ri.toNat, hri_lt, rfl⟩
  have hrepl_nv_lt := hwf_c.2.1 _ hrepl_mem
  have hrepl_ne : repl.toNat ≠ nl.toNat := fun h => by
    rw [h] at hrepl_nv; exact hrepl_nv hnl_f
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  have hnl_bn : BitVec.ofNat 32 nl.toNat = nl := by simp
  have hwc_bn : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1
      (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
  obtain ⟨hinv', ⟨chains', wslot', hwc'⟩⟩ :=
    k1WatchReloc_preserves hsi.inv hnl_lt hwc_bn hri_ge hri_lt hE.1 hrepl_ne hother_eq
      (by rw [← hoff_nat]; exact hrepl_eq)
  rw [hw_bn, ← hnxt_eq] at hinv' hwc'
  let ar' := ((ks1.arena.set (kittenClauseOff ks1 (w1.toNat / 2)) other).set
    (kittenClauseOff ks1 (w1.toNat / 2) + 1) repl).set
    (kittenClauseOff ks1 (w1.toNat / 2) + ri.toNat) (BitVec.ofNat 32 nl.toNat)
  let wh1 := if prev1 = 0xFFFFFFFF#32 then ks1.whead.set nl.toNat nxt else ks1.whead
  let wn1 := if prev1 = 0xFFFFFFFF#32 then ks1.wnext else ks1.wnext.set prev1.toNat nxt
  let wt1 := if nxt = 0xFFFFFFFF#32 then ks1.wtail.set nl.toNat prev1 else ks1.wtail
  let ks1u : KittenState := { ks1 with arena := ar', whead := wh1, wnext := wn1 }
  let ks1r : KittenState := { ks1u with wtail := wt1 }
  have hsi' := hsi.reloc hinv' hsi.mv_eq hsi.sync
    ⟨rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      have htl := k1_reloc_tailEq (kittenTailEq_refl E.cap ks1) hnl_lt hrepl_nv_lt
        (arOff := kittenClauseOff ks1 (w1.toNat / 2)) (ri := ri.toNat) (prev := prev1)
        (w := w1) (repl := repl) (other := other) (nxt := nxt)
      exact htl)
    rfl rfl rfl rfl rfl
  have ha0_len : off.toNat < ks1.arena.length := by rw [har_len]; exact hcap0
  have ha1_len : off.toNat + 1 < ks1.arena.length := by rw [har_len]; exact hcap1
  have har_r_len : off.toNat + ri.toNat < ks1.arena.length := by rw [har_len]; exact hcap_r
  have h4_1 : (4 * off.toNat + 4) / 4 = off.toNat + 1 := by omega
  have h4_r : (4 * off.toNat + 4 * ri.toNat) / 4 = off.toNat + ri.toNat := by omega
  have har'_eq :
      ((ks1.arena.set off.toNat other).set (off.toNat + 1) repl).set (off.toNat + ri.toNat) nl =
        ar' := by
    dsimp only [ar']; rw [hoff_nat, hnl_bn]
  dsimp only [k1PropRelocExpr]; rw [hcl_eq]
  dsimp only [K1PropMem] at hm
  rw [k1p_pull12] at hm
  generalize hRa :
    (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks0.prop hdrTe hdrUn ks1)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks1.wnext ks1.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks1.units ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))))) = R_a at hm
  have hcl1_lt : (4 * off.toNat + 4) / 4 <
      (ks1.arena.set off.toNat other).length := by
    rw [List.length_set, h4_1]; exact ha1_len
  have hclr_lt : (4 * off.toNat + 4 * ri.toNat) / 4 <
      ((ks1.arena.set off.toNat other).set
        ((4 * off.toNat + 4) / 4) repl).length := by
    rw [List.length_set, List.length_set, h4_r]; exact har_r_len
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ _ hp0 _ _ _ _ hp1 _ _ m_ar _ hp2 _ hm_ar
      rw [hp2, hp1, hp0, h4_1, h4_r, har'_eq, ← hRa, ← k1p_pull12] at hm_ar
      have hwh_len : nl.toNat < ks1.whead.length := by rw [hsh.whead_len]; omega
      have hwt_len : nl.toNat < ks1.wtail.length := by rw [hsh.wtail_len]; omega
      have hprv_lt : prev1 ≠ 0xFFFFFFFF#32 → prev1.toNat < ks1.wnext.length := fun hp => by
        rcases hwc.prev_rel with ⟨_, hpf, _⟩ | ⟨_, u, _, hp_eq, hu_len, _⟩
        · exact absurd hpf hp
        · rw [hsh.wnext_len] at hu_len ⊢; grind
      have hwl_eq : ks1.wnext.length = ks1.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
      have hshl_w : (w1 <<< (1 : Nat)).toNat = 2 * w1.toNat := by grind
      have hshl_w1 : ((w1 <<< (1 : Nat)) + 1#32).toNat = 2 * w1.toNat + 1 := by grind
      refine wp_join0 (fun m1 =>
        K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1u) ks1u Rfr m1) ?_ ?_
      · intro _Js1 m1 hm1
        rw [Blocks.get_here]
        refine wp_join0 (fun m2 =>
          K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1r) ks1r Rfr m2) ?_ ?_
        · intro _Js2 m2 hm2
          rw [Blocks.get_here]
          have hwl1_len : ks1r.wnext.length = ks1r.wblit.length := by
            dsimp only [ks1r, ks1u, wn1]; split <;> simp [hsh.wnext_len, hsh.wblit_len]
          have hrepl_wh1 : repl.toNat < ks1r.whead.length := by
            dsimp only [ks1r, ks1u, wh1]; split <;> simp [hsh.whead_len] <;> omega
          have hrepl_wt1 : repl.toNat < ks1r.wtail.length := by
            dsimp only [ks1r, wt1]; split <;> simp [hsh.wtail_len] <;> omega
          have hw_wn1 : w1.toNat < ks1r.wnext.length := by
            dsimp only [ks1r, ks1u, wn1]; split <;> simp [hw0_len]
          have hw_wl1_0 : (w1 <<< (1 : Nat)).toNat <
              (kittenInterleave ks1r.wnext ks1r.wblit).length := by
            rw [kittenInterleave_length hwl1_len, hshl_w]; omega
          have hw_wl1_1 : ((w1 <<< (1 : Nat)) + 1#32).toNat <
              (kittenInterleave ks1r.wnext ks1r.wblit).length := by
            rw [kittenInterleave_length hwl1_len, hshl_w1]; omega
          have htl_get : ks1r.wtail[repl.toNat]'hrepl_wt1 =
              ks1r.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 := by
            rw [List.getElem?_eq_getElem hrepl_wt1, Option.getD_some]
          have htl_info : ks1r.wtail[repl.toNat]'hrepl_wt1 ≠ 0xFFFFFFFF#32 →
              (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat < ks1.wnext.length ∧
              (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat ≠ w1.toNat := by
            intro hne
            have hwt_r : ks1r.wtail[repl.toNat]? = ks1.wtail[repl.toNat]? := by
              dsimp only [ks1r, wt1]; split
              · exact List.getElem?_set_ne (Ne.symm hrepl_ne)
              · rfl
            have htl_eq : ks1r.wtail[repl.toNat]'hrepl_wt1 =
                ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 := by
              rw [htl_get, hwt_r]
            have htl_ch := hwc.chains_wc repl.toNat hrepl_nv_lt
            cases hch_eq : (chains[repl.toNat]?.getD []).getLast? with
            | none =>
              have h2 := htl_ch.2
              rw [hch_eq] at h2
              exact absurd (htl_eq.trans h2) hne
            | some u =>
              have hu_mem : u ∈ chains[repl.toNat]?.getD [] := List.mem_of_getLast? hch_eq
              have hu_lt : u < ks1.wnext.length :=
                k1_wchain_lt_length htl_ch.1 u hu_mem
              have hwn_32 : ks1.wnext.length < 2 ^ 32 := by rw [hsh.wnext_len]; omega
              have htl_last : ks1.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 u := by
                have h2 := htl_ch.2; rw [hch_eq] at h2; exact h2
              have htl_nat : (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat = u := by
                rw [htl_eq, htl_last, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans hu_lt hwn_32)]
              refine ⟨htl_nat ▸ hu_lt, fun heq => ?_⟩
              have hl_ch : nl.toNat < chains.length := by rw [hwc.len_eq]; exact hnl_lt
              have hr_ch : repl.toNat < chains.length := by rw [hwc.len_eq]; exact hrepl_nv_lt
              have hu_in_r : u ∈ chains[repl.toNat]'hr_ch := by
                simpa [List.getElem?_eq_getElem hr_ch] using hu_mem
              have hw_in_l : w1.toNat ∈ chains[nl.toNat]'hl_ch := by
                have hc := hwc.chain_l
                rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at hc
                rw [hc]; exact List.mem_append_right _ List.mem_cons_self
              exact k1p_flatten_nodup_disj hwc.nodup repl.toNat nl.toNat hr_ch hl_ch hrepl_ne
                u hu_in_r ((htl_nat ▸ heq) ▸ hw_in_l)
          have htl_wl : ks1r.wtail[repl.toNat]'hrepl_wt1 ≠ 0xFFFFFFFF#32 →
              ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<< (1 : Nat)).toNat <
                (kittenInterleave ks1r.wnext ks1r.wblit).length := fun hne => by
            obtain ⟨hlt, _⟩ := htl_info hne
            rw [hsh.wnext_len] at hlt
            rw [kittenInterleave_length hwl1_len]
            have hwn_len : ks1r.wnext.length = 2 * E.maxCl := by
              dsimp only [ks1r, ks1u, wn1]; split <;> simp [hsh.wnext_len]
            rw [hwn_len]; grind
          dsimp only [K1PropMem] at hm2
          rw [k1p_pull_wh_wl_wt] at hm2
          refine k1_prop_reloc_wsteps hrepl_wh1 hrepl_wt1 hw_wl1_0 hw_wl1_1 htl_wl hm2
            fun m_final hm_final => ?_
          rw [← k1p_pull_wh_wl_wt] at hm_final
          have hwl_step :
              (if ks1r.wtail[repl.toNat]'hrepl_wt1 = 0xFFFFFFFF#32 then
                ((kittenInterleave ks1r.wnext ks1r.wblit).set
                  (w1 <<< (1 : Nat)).toNat 0xFFFFFFFF#32).set
                  ((w1 <<< (1 : Nat)) + 1#32).toNat other
              else
                (((kittenInterleave ks1r.wnext ks1r.wblit).set
                  (w1 <<< (1 : Nat)).toNat 0xFFFFFFFF#32).set
                  ((w1 <<< (1 : Nat)) + 1#32).toNat other).set
                  ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<< (1 : Nat)).toNat w1) =
              kittenInterleave (kittenWatchStep0 ks1r w1 repl other).wnext
                (kittenWatchStep0 ks1r w1 repl other).wblit := by
            have hev1 : (kittenInterleave ks1r.wnext ks1r.wblit).set
                (w1 <<< (1 : Nat)).toNat 0xFFFFFFFF#32 =
                kittenInterleave (ks1r.wnext.set w1.toNat 0xFFFFFFFF#32) ks1r.wblit := by
              rw [hshl_w]; exact kittenInterleave_set_even _ hwl1_len hw_wn1
            have hod1 : (kittenInterleave (ks1r.wnext.set w1.toNat 0xFFFFFFFF#32) ks1r.wblit).set
                ((w1 <<< (1 : Nat)) + 1#32).toNat other =
                kittenInterleave (ks1r.wnext.set w1.toNat 0xFFFFFFFF#32)
                  (ks1r.wblit.set w1.toNat other) := by
              rw [hshl_w1]
              exact kittenInterleave_set_odd _ (by simp [hwl1_len]) (by simp [hw_wn1])
            rw [hev1, hod1]
            by_cases hteq : ks1r.wtail[repl.toNat]'hrepl_wt1 = 0xFFFFFFFF#32
            · simp only [hteq, ↓reduceIte, kittenWatchStep0, ← htl_get]
            · simp only [hteq, ↓reduceIte, kittenWatchStep0, ← htl_get]
              obtain ⟨htl_lt, htl_ne_w⟩ := htl_info hteq
              have htl_wn1 : (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat < ks1r.wnext.length := by
                dsimp only [ks1r, ks1u, wn1]; split
                · exact htl_lt
                · rw [List.length_set]; exact htl_lt
              have hshl_tl : ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<< (1 : Nat)).toNat =
                  2 * (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat := by
                rw [hsh.wnext_len] at htl_lt; grind
              rw [hshl_tl, kittenInterleave_set_even _ (by simp [hwl1_len]) (by simp [htl_wn1])]
              congr 1
              exact List.set_comm 0xFFFFFFFF#32 w1 htl_ne_w.symm
          have hm_step : K1PropMem E kPtr
              (k1PropHdrState ks0.prop hdrTe hdrUn (kittenWatchStep0 ks1r w1 repl other))
              (kittenWatchStep0 ks1r w1 repl other) Rfr m_final := by
            rw [hwl_step] at hm_final
            dsimp only [K1PropMem, kittenWatchStep0] at hm_final ⊢
            rw [← htl_get] at hm_final ⊢; exact hm_final
          exact hL1 chains' wslot' (kittenWatchStep0 ks1r w1 repl other) m_final
            hsi' (by dsimp only [kittenWatchStep0, ks1r, ks1u]; exact hnl_f) hwc' hm_step
        · intro _Js2 hJs2
          dsimp only [K1PropMem] at hm1
          rw [k1p_pull10] at hm1
          refine k1_prop_reloc_unlink_tail hwt_len hm1 fun m_wt hm_wt => ?_
          rw [← k1p_pull10] at hm_wt
          exact hJs2 _ hm_wt
      · intro _Js1 hJs1
        have hprv_ev : prev1 ≠ 0xFFFFFFFF#32 →
            (prev1 <<< (1 : Nat)).toNat < (kittenInterleave ks1.wnext ks1.wblit).length :=
          fun hpne => by
            have := hprv_lt hpne
            rw [kittenInterleave_length hwl_eq, hsh.wnext_len] at *; grind
        rw [k1p_pull_wh_wl_wt] at hm_ar
        refine k1_prop_reloc_unlink hwh_len hprv_ev hm_ar fun m_un hm_un => ?_
        rw [← k1p_pull_wh_wl_wt] at hm_un
        have hks_eq :
            K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1u) ks1u Rfr m_un := by
          by_cases hp : prev1 = 0xFFFFFFFF#32
          · simp only [hp, ↓reduceIte] at hm_un
            dsimp only [ks1u, ar', wh1, wn1]; simp only [hp, ↓reduceIte]; exact hm_un
          · simp only [hp, ↓reduceIte] at hm_un
            have hprv_wn := hprv_lt hp
            have hshl_p : (prev1 <<< (1 : Nat)).toNat = 2 * prev1.toNat := by
              rw [hsh.wnext_len] at hprv_wn; grind
            have hev_p :
                (kittenInterleave ks1.wnext ks1.wblit).set (prev1 <<< (1 : Nat)).toNat nxt =
                kittenInterleave (ks1.wnext.set prev1.toNat nxt) ks1.wblit := by
              rw [hshl_p]; exact kittenInterleave_set_even _ hwl_eq hprv_wn
            rw [hev_p] at hm_un
            dsimp only [ks1u, ar', wh1, wn1]; simp only [hp, ↓reduceIte]; exact hm_un
        exact hJs1 _ hks_eq

/-! ## 2. Non-Binary Exhausted-Scan Conflict/Propagate Tail (`k1_prop_nonbin_tail`) -/

@[expose, reducible] public def k1PropNonbinTailExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (w1 nxt cid other : BitVec 32) (ov : BitVec 8) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p_113 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ov, ()) } fun p_114 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_113.fst, ()) } fun p_115 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_114.fst, Arg.var p_115.fst, ()) } fun p_116 =>
  Expr.jnz (Arg.var p_116.fst)
    (k1PropTailCommitExpr E kPtr (prop + 1#32) te1 un1 tk1 (vis1 + 1#64) nxt cid)
    (Expr.group (sig := [[i32, i32]])
      (fun _Js => Blocks.cons (fun p =>
        Expr.jump L1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var tk1,
          Arg.var (vis1 + 1#64), Arg.var w1, Arg.var nxt, ())) Blocks.nil)
      fun Js =>
      Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
      Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ov, ()) } fun p_117 =>
      Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var p_117.fst, Arg.var p.fst, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (k1PropAssignOrCallExpr Js.fst E kPtr klvl te1 un1 cid other)
        (Expr.jump Js.fst (Arg.var te1, Arg.var un1, ())))

public theorem k1_prop_nonbin_tail {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks1 : KittenState}
    {hdrTe hdrUn prop klvl te1 un1 prev1 w1 nl nxt cid other : BitVec 32} {tk1 vis1 : BitVec 64}
    {ov : BitVec 8} {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hwc : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hws_lt : wslot w1.toNat < 2)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (htail : KittenWChain ks1.wnext nxt todo')
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (har_slot :
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + wslot w1.toNat]?.getD 0#32).toNat = nl.toNat)
    (hother_eq : other =
      ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (wslot w1.toNat ^^^ 1)]?.getD 0#32)
    (hother_nv : other.toNat < 2 * ks1.nv.toNat)
    (hother_mem : other.toNat ∈ kittenClauseLits ks1 (w1.toNat / 2))
    (hov_eq : ks1.vals[other.toNat]? = some ov) (hov_ne1 : ov ≠ 1#8)
    (hr_nv : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat < 2 * ks1.nv.toNat)
    (hr_f : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
      ks1.vals[(ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat]? = some 2#8)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1) ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (ks' : KittenState) (hdrTe' hdrUn' : BitVec 32) (wslot' : Nat → Nat) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains wslot' (done ++ [w1.toNat]) todo' w1 nxt →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' hdrUn' ks') ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1, vis1 + 1#64, w1, nxt, ()) m') :
    wp Γ Q X (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 w1 nxt cid other ov) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hnv := hcl.nv_le
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  have hwc_bn : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1
      (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
  have hwc_sk : K1WChainCursor ks1 nl.toNat chains wslot (done ++ [w1.toNat]) todo' w1 nxt := by
    rw [hnxt_eq]
    simpa [hw_bn] using k1WatchSkip_cursor hE hsh hwc_bn hw0_len
  dsimp only [k1PropNonbinTailExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hov_2 : ov = 2#8 := by
          have hc2 : BitVec.setWidth 32 ov = BitVec.ofNat 32 2 := by assumption
          exact k1_u8_of_sw32 (by decide) hc2
        have hprop1_le : (prop + 1#32).toNat ≤ te1.toNat := by
          have := hsi.inv.assign.trl_end_le; rw [hsi.te_eq] at *; grind
        have hsi1 : K1PropStateInv E P ks0 (prop + 1#32) te1 un1 ks1 :=
          { hsi with prop_le := by rw [hsi.te_eq]; exact hprop1_le }
        have hcid_div : cid.toNat = w1.toNat / 2 := by rw [hcid_eq]; grind
        have hcid_nc : cid.toNat < ks1.nc.toNat := by rw [hcid_div]; exact hw0_nc
        have hcid_ne : cid ≠ 0xFFFFFFFF#32 := by
          intro h
          have hnc_w := hcl.nc_le
          rw [h] at hcid_nc
          have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
          omega
        refine k1_prop_tail_commit hE hsi1 htail (fun h => absurd h hcid_ne)
          (fun _ => ⟨hcid_nc, ?_⟩) hm hQ
        rw [hcid_div]
        have hov_f : ks1.vals[other.toNat]? = some 2#8 := by rw [hov_eq, hov_2]
        exact k1_prop_nonbin_confl hE hsi.inv hsi.mv_eq (by omega) hws_lt
          hsz_ge har_slot hnl_f (by rw [← hother_eq]; exact hov_f) hr_f
    · ftactic =>
        have hov_ne2 : ov ≠ 2#8 := fun h => by
          have hc2 : BitVec.setWidth 32 ov ≠ BitVec.ofNat 32 2 := by assumption
          exact hc2 (by subst h; decide)
        refine wp_join_group (ts := [i32, i32])
          (fun arg m2 => ∃ (ks' : KittenState) (hdrTe' hdrUn' : BitVec 32) (wslot' : Nat → Nat),
            arg.1 = ks'.trl_end ∧ arg.2.1 = ks'.unass ∧
            K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' ∧
            te1.toNat ≤ ks'.trl_end.toNat ∧
            ks'.vals[nl.toNat]? = some 2#8 ∧
            K1WChainCursor ks' nl.toNat chains wslot' (done ++ [w1.toNat]) todo' w1 nxt ∧
            K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' hdrUn' ks') ks' Rfr m2) ?_ ?_
        · rintro _ ⟨te2, un2, ⟨⟩⟩ m2
            ⟨ks', hdrTe', hdrUn', wslot', rfl, rfl, hsi', hte', hnl', hwc', hm'⟩
          rw [Blocks.get_here]
          exact hL1 ks' hdrTe' hdrUn' wslot' m2 hsi' hte' hnl' hwc' hm'
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hov_0 : ov = 0#8 := by
                  have hc0 : BitVec.setWidth 32 ov = BitVec.ofNat 32 0 := by assumption
                  exact k1_u8_of_sw32 (by decide) hc0
                have hcid_div : cid.toNat = w1.toNat / 2 := by rw [hcid_eq]; grind
                have hcid_ne : cid ≠ 0xFFFFFFFF#32 := by
                  intro h
                  have hnc_w := hcl.nc_le
                  rw [h] at hcid_div
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                  omega
                have hother_0 : ks1.vals[other.toNat]? = some 0#8 := by rw [hov_eq, hov_0]
                obtain ⟨hl0, hcid_ok⟩ := k1_prop_nonbin_assign_hyps hE hsi.inv hsi.mv_eq hsi.sync
                  (by omega) hws_lt hsz_ge har_slot (by rw [← hother_eq]; exact hother_mem)
                  hnl_lt hnl_f (by rw [← hother_eq]; exact hother_0) hr_nv hr_f
                rw [← hother_eq, ← hcid_div] at hcid_ok
                rw [← hother_eq] at hl0
                rw [hkl_eq, hsi.pres.lvl]
                exact k1_prop_assign_or_call Js hAssign hE hsi hnl_lt hnl_f hwc_sk
                  hother_nv hother_0 hl0 hcid_ne hcid_ok hm
                  fun ks' hdrTe' hdrUn' wslot' m' hsi' hte' hnl' hwc' hm' =>
                    hJs _ m' ⟨ks', hdrTe', hdrUn', wslot', rfl, rfl, hsi', hte', hnl', hwc', hm'⟩
            · ftactic =>
                have hov_ne0 : ov ≠ 0#8 := fun h => by
                  have hc0 : BitVec.setWidth 32 ov ≠ BitVec.ofNat 32 0 := by assumption
                  exact hc0 (by subst h; decide)
                rcases hsi.inv.assign.vals_dom other.toNat hother_nv with h0 | h1 | h2
                · rw [hov_eq] at h0; exact absurd h0 hov_ne0
                · rw [hov_eq] at h1; exact absurd h1 hov_ne1
                · rw [hov_eq] at h2; exact absurd h2 hov_ne2

/-! ## 3. Non-Binary Watch Dispatcher (`k1_prop_nonbin_load`) -/

@[expose, reducible] public def k1PropNonbinValsExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr cl : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl nxt cid sz other : BitVec 32) : Expr Val Cont [i32] :=
  Expr.load i8 (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals) + BitVec.setWidth 64 other))
    fun ld_11 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_21 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_11, ()) } fun p_22 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_21.fst, ()) } fun p_23 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_22.fst, Arg.var p_23.fst, ()) } fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var (w1 <<< (1 : Nat)), Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
      (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var tk1, Arg.var (vis1 + 1#64),
        Arg.var w1, Arg.var nxt, ())))
    (Expr.group (sig := [[i32, i32, i32]])
      (fun _B2 => Blocks.cons (fun p_25 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_25.snd.fst, Arg.imm 4294967295, ()) } fun p_26 =>
        Expr.jnz (Arg.var p_26.fst)
          (k1PropRelocExpr L1 E kPtr cl te1 un1 tk1 vis1 prev1 w1 nl
            p_25.snd.fst p_25.snd.snd.fst other nxt)
          (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 w1 nxt cid other ld_11))
        Blocks.nil)
      (fun B2 => k1PropScanExpr B2.fst E kPtr cl sz))

private theorem k1_prop_nonbin_vals {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr cl : BitVec 64} {ks0 ks1 : KittenState}
    {hdrTe hdrUn prop klvl te1 un1 prev1 w1 nl nxt cid off sz other : BitVec 32}
    {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hws_lt : wslot w1.toNat < 2)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (htail : KittenWChain ks1.wnext nxt todo')
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2)
    (har_slot :
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + wslot w1.toNat]?.getD 0#32).toNat = nl.toNat)
    (hoff_eq : off = ks1.clOff[w1.toNat / 2]?.getD 0#32)
    (hsz_eq : sz = (ks1.clSz[w1.toNat / 2]?.getD 0#32 &&& 0x3FFF#32))
    (hcl_eq : cl = kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 off * 4)
    (hother_eq : other =
      ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (wslot w1.toNat ^^^ 1)]?.getD 0#32)
    (hother_nv : other.toNat < 2 * ks1.nv.toNat)
    (hother_mem : other.toNat ∈ kittenClauseLits ks1 (w1.toNat / 2))
    (hother_vals : other.toNat < ks1.vals.length)
    (har_ok : ∀ idx < kittenClauseSize ks1 (w1.toNat / 2),
      kittenClauseOff ks1 (w1.toNat / 2) + idx < E.acap ∧
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + idx]?.getD 0#32).toNat < 2 * ks1.nv.toNat)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1) ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (chains' : List (List Nat)) (wslot' : Nat → Nat) (done' : List Nat) (prev' : BitVec 32)
      (ks' : KittenState) (hdrTe' hdrUn' : BitVec 32) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' wslot' done' todo' prev' nxt →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' hdrUn' ks') ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1, vis1 + 1#64, prev', nxt, ()) m') :
    wp Γ Q X (k1PropNonbinValsExpr L1 E kPtr cl prop klvl te1 un1 tk1 vis1 prev1 w1 nl nxt cid
      sz other) m := by
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hwf_c := hcl.cl_wf _ hw0_nc
  have hal := hcl.alen_le
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  dsimp only [K1PropMem] at hm
  rw [k1p_pull5] at hm
  generalize hRv :
    (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks0.prop hdrTe hdrUn ks1)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks1.wnext ks1.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks1.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks1.arena ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))))) = R_v at hm
  dsimp only [k1PropNonbinValsExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc1 : BitVec.setWidth 32 (ks1.vals[other.toNat]'hother_vals) =
            BitVec.ofNat 32 1 := by assumption
        have hwl_eq : ks1.wnext.length = ks1.wblit.length :=
          hsh.wnext_len.trans hsh.wblit_len.symm
        have hshl_w : (w1 <<< (1 : Nat)).toNat = 2 * w1.toNat := by grind
        have hshl_w1 : ((w1 <<< (1 : Nat)) + 1#32).toNat = 2 * w1.toNat + 1 := by grind
        have hw_wl_odd : ((w1 <<< (1 : Nat)) + 1#32).toNat <
            (kittenInterleave ks1.wnext ks1.wblit).length := by
          rw [kittenInterleave_length hwl_eq, hshl_w1, hsh.wnext_len]; omega
        rw [← hRv, ← k1p_pull5, k1p_pull7] at hm
        obtain ⟨wl0, hwl0⟩ : ∃ wl0, wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
        rw [← hwl0] at hm hw_wl_odd
        generalize hRw :
          (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks0.prop hdrTe hdrUn ks1)) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
            (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks1.units ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks1.arena ⋆
            (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))))) = R_wl at hm
        have hwc_bn : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1
            (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
        obtain ⟨hinvW, hwcW⟩ := k1WatchKeep_preserves hsi.inv hnl_lt hwc_bn hE.1
          hother_nv hother_mem hsz_ne2
        let ksW : KittenState := { ks1 with wblit := ks1.wblit.set w1.toNat other }
        have hsiW : K1PropStateInv E P ks0 prop te1 un1 ksW :=
          hsi.reloc hinvW hsi.mv_eq hsi.sync
            ⟨rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
            rfl rfl rfl rfl rfl
        have hwcW' : K1WChainCursor ksW nl.toNat chains wslot (done ++ [w1.toNat]) todo'
            w1 nxt := by
          simpa [ksW, hw_bn, hnxt_eq] using hwcW
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m1 pk_w hpk_w _ hm_w
            rw [hpk_w, hwl0, hshl_w1, kittenInterleave_set_odd _ hwl_eq hw0_len,
              ← hRw, ← k1p_pull7] at hm_w
            have hmW : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ksW) ksW Rfr m1 :=
              hm_w
            have hsiW' : K1PropStateInv E P ks0 prop ksW.trl_end ksW.unass ksW := by
              rw [hsiW.te_eq, hsiW.un_eq]; exact hsiW
            rw [← hsiW.te_eq, ← hsiW.un_eq]
            exact hL1 chains wslot (done ++ [w1.toNat]) w1 ksW hdrTe hdrUn m1 hsiW'
              (by rw [hsiW.te_eq]; exact Nat.le_refl _) hnl_f hwcW' hmW
    · ftactic =>
        have hc_ne : BitVec.setWidth 32 (ks1.vals[other.toNat]'hother_vals) ≠
            BitVec.ofNat 32 1 := by assumption
        have hov_ne1 : ks1.vals[other.toNat]'hother_vals ≠ 1#8 := fun h =>
          hc_ne (by rw [h]; decide)
        let ov := ks1.vals[other.toNat]'hother_vals
        have hov_eq : ks1.vals[other.toNat]? = some ov := List.getElem?_eq_getElem hother_vals
        rw [← hRv, ← k1p_pull5] at hm
        rw [k1p_pull12, k1p_pull6] at hm
        generalize hRsc :
          (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks0.prop hdrTe hdrUn ks1)) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
              (kittenInterleave ks1.wnext ks1.wblit) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks1.units ⋆
            (kittenPropRest E kPtr ks1 ⋆ Rfr)))))))))))) = R_sc at hm
        refine wp_join_group (ts := [i32, i32, i32])
          (fun b m2 => m2 = m ∧
            ((b.2.1 = 0xFFFFFFFF#32 ∧ ∀ q, 2 ≤ q → q < sz.toNat →
              ks1.vals[(ks1.arena[off.toNat + q]?.getD 0#32).toNat]? = some 2#8) ∨
             (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < sz.toNat ∧
              b.2.2.1 = ks1.arena[off.toNat + b.2.1.toNat]?.getD 0#32 ∧
              ks1.vals[b.2.2.1.toNat]? ≠ some 2#8))) ?_ ?_
        · rintro _ ⟨r0, ri, repl, ⟨⟩⟩ m2 ⟨rfl, hres⟩
          dsimp only at hres ⊢
          rw [Blocks.get_here]
          rw [← hRsc, ← k1p_pull6, ← k1p_pull12] at hm
          sym =>
            fstep
            fstep
            · ftactic =>
                rcases hres with ⟨hff, _⟩ | ⟨hri2, hri_lt, hrepl_eq, hrepl_nv⟩
                · have hne : ri ≠ 0xFFFFFFFF#32 := by assumption
                  exact absurd hff hne
                · exact k1_prop_reloc L1 hE hsi hnl_lt hnl_f hw_ne hwc hw0_len hw0_nc
                    hw0_mc hoff_eq hcl_eq hnxt_eq hother_eq hri2
                    (by rw [hsz_eq] at hri_lt; exact hri_lt) hrepl_eq hrepl_nv hm
                    fun chains' wslot' ks' m' hsi' hnl' hwc' hm' => by
                      have hsi'' : K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' := by
                        rw [hsi'.te_eq, hsi'.un_eq]; exact hsi'
                      rw [← hsi'.te_eq, ← hsi'.un_eq]
                      exact hL1 chains' wslot' done prev1 ks' hdrTe hdrUn m' hsi''
                        (by rw [hsi'.te_eq]; exact Nat.le_refl _) hnl' hwc' hm'
            · ftactic =>
                rcases hres with ⟨_, hq2⟩ | ⟨_, hri_lt, _, _⟩
                · have hq_nv : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
                      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat <
                        2 * ks1.nv.toNat :=
                    fun q _ hq => (har_ok q hq).2
                  have hq_f : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
                      ks1.vals[(ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) +
                        q]?.getD 0#32).toNat]? = some 2#8 :=
                    fun q hq1 hq2' => by
                      rw [hoff_eq, hsz_eq] at hq2
                      exact hq2 q hq1 hq2'
                  exact k1_prop_nonbin_tail L1 hAssign hE hsi hkl_eq hprop_lt hnl_lt hnl_f
                    hwc hw0_len hw0_nc hws_lt hcid_eq hnxt_eq htail hsz_ge har_slot hother_eq
                    hother_nv hother_mem hov_eq hov_ne1 hq_nv hq_f hm hQ
                    (fun ks' hdrTe' hdrUn' wslot' m' hsi' hte' hnl' hwc' hm' =>
                      hL1 chains wslot' (done ++ [w1.toNat]) w1 ks' hdrTe' hdrUn' m'
                        hsi' hte' hnl' hwc' hm')
                · exfalso
                  have hc_eq : ri = 0xFFFFFFFF#32 := by assumption
                  rw [hc_eq, hsz_eq] at hri_lt
                  have := hwf_c.1
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                  change _ < kittenClauseSize ks1 (w1.toNat / 2) at hri_lt
                  omega
        · intro B2 hB2
          exact k1_prop_scan B2 hE hsi.inv hsi.mv_eq hw0_nc hoff_eq hsz_eq hcl_eq hsz_ge har_ok
            hm hB2

@[expose, reducible] public def k1PropNonbinLoadExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl nxt cid : BitVec 32) : Expr Val Cont [i32] :=
  Expr.load i32 (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 cid * 4))
    fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cid, ()) } fun p_8 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_8.fst, Arg.imm 4, ()) }
    fun p_9 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_9.fst, ()) } fun p_10 =>
  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_1, Arg.imm 16383, ()) }
    fun p_sz =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_11 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 4, ()) }
    fun p_12 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_12.fst, ()) }
    fun p_13 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_a0 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_a0.fst, Arg.imm 4, ()) }
    fun p_a1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.var p_a1.fst, ()) }
    fun p_a2 =>
  Expr.load i32 (Arg.var p_a2.fst) fun ld_c0 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_b0 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_b0.fst, Arg.imm 4, ()) }
    fun p_b1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.var p_b1.fst, ()) }
    fun p_b2 =>
  Expr.load i32 (Arg.var p_b2.fst) fun ld_c1 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var ld_c0, Arg.var ld_c1, ()) }
    fun p_x0 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var p_x0.fst, Arg.var nl, ()) }
    fun p_oth =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tk1, Arg.imm 1, ()) }
    fun p_18 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_oth.fst, ()) } fun p_19 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_19.fst, ()) }
    fun p_20 =>
  Expr.load i8 (Arg.var p_20.fst) fun ld_11 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_21 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_11, ()) } fun p_22 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_21.fst, ()) } fun p_23 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_22.fst, Arg.var p_23.fst, ()) } fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var (w1 <<< (1 : Nat)), Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var (t := i32) p_oth.fst) (Arg.var p.fst)
      (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var p_18.fst, Arg.var (vis1 + 1#64),
        Arg.var w1, Arg.var nxt, ())))
    (Expr.group (sig := [[i32, i32, i32]])
      (fun _B2 => Blocks.cons (fun p_25 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_25.snd.fst, Arg.imm 4294967295, ()) } fun p_26 =>
        Expr.jnz (Arg.var p_26.fst)
          (k1PropRelocExpr L1 E kPtr p_13.fst te1 un1 p_18.fst vis1 prev1 w1 nl
            p_25.snd.fst p_25.snd.snd.fst p_oth.fst nxt)
          (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 p_18.fst vis1 w1 nxt cid
            p_oth.fst ld_11))
        Blocks.nil)
      (fun B2 => k1PropScanExpr B2.fst E kPtr p_13.fst p_sz.fst))

public theorem k1_prop_nonbin_load {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks1 : KittenState}
    {hdrTe hdrUn prop klvl te1 un1 prev1 w1 nl nxt cid : BitVec 32} {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains wslot done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hws_lt : wslot w1.toNat < 2)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (htail : KittenWChain ks1.wnext nxt todo')
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2)
    (har_slot :
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + wslot w1.toNat]?.getD 0#32).toNat = nl.toNat)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe hdrUn ks1) ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (chains' : List (List Nat)) (wslot' : Nat → Nat) (done' : List Nat) (prev' : BitVec 32)
      (ks' : KittenState) (hdrTe' hdrUn' : BitVec 32) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' wslot' done' todo' prev' nxt →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' hdrUn' ks') ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1 + 1#64, vis1 + 1#64, prev', nxt, ()) m') :
    wp Γ Q X (k1PropNonbinLoadExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 prev1 w1 nl nxt cid) m := by
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hnc := hcl.nc_le
  have hnl_bn : BitVec.ofNat 32 nl.toNat = nl := by simp
  obtain ⟨har_ok, hother_nv, hother_mem, hother_mv2, hoff0_cap, hoff1_cap, hxor_other⟩ :=
    k1_nonbin_setup hE hsi.inv hsi.mv_eq hw0_nc hsz_ge hws_lt hnl_lt har_slot
  have hcid_div : cid.toNat = w1.toNat / 2 := by rw [hcid_eq]; grind
  have hcid_co : cid.toNat < ks1.clOff.length := by rw [hsh.clOff_len, hcid_div]; omega
  have hcid_cs : cid.toNat < ks1.clSz.length := by rw [hsh.clSz_len, hcid_div]; omega
  let off := ks1.clOff[w1.toNat / 2]?.getD 0#32
  let other := ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (wslot w1.toNat ^^^ 1)]?.getD 0#32
  have hco_eq : off.toNat = kittenClauseOff ks1 (w1.toNat / 2) := rfl
  have hld_co : ks1.clOff[cid.toNat]'hcid_co = off := by
    dsimp only [off]; rw [← hcid_div, List.getElem?_eq_getElem hcid_co, Option.getD_some]
  have hld_cs : ks1.clSz[cid.toNat]'hcid_cs = ks1.clSz[w1.toNat / 2]?.getD 0#32 := by
    rw [← hcid_div, List.getElem?_eq_getElem hcid_cs, Option.getD_some]
  have ha0_len : off.toNat < ks1.arena.length := by rw [hsh.arena_len, hco_eq]; exact hoff0_cap
  have ha1_len : off.toNat + 1 < ks1.arena.length := by rw [hsh.arena_len, hco_eq]; exact hoff1_cap
  have h4_1 : (4 * (ks1.clOff[cid.toNat]'hcid_co).toNat + 4) / 4 = off.toNat + 1 := by
    rw [hld_co]; omega
  have ha0_lt : (ks1.clOff[cid.toNat]'hcid_co).toNat < ks1.arena.length := by
    rw [hld_co]; exact ha0_len
  have ha1_lt : (4 * (ks1.clOff[cid.toNat]'hcid_co).toNat + 4) / 4 < ks1.arena.length := by
    rw [h4_1]; exact ha1_len
  have hother_vals : other.toNat < ks1.vals.length := by rw [hsh.vals_len]; exact hother_mv2
  have hxor_eq : ((ks1.arena[(ks1.clOff[cid.toNat]'hcid_co).toNat]'ha0_lt) ^^^
      (ks1.arena[(4 * (ks1.clOff[cid.toNat]'hcid_co).toNat + 4) / 4]'ha1_lt) ^^^ nl) = other := by
    have hc0 : ks1.arena[(ks1.clOff[cid.toNat]'hcid_co).toNat]'ha0_lt =
        ks1.arena[kittenClauseOff ks1 (w1.toNat / 2)]?.getD 0#32 := by
      simp only [hld_co, hco_eq]
      rw [List.getElem?_eq_getElem (by rw [← hco_eq]; exact ha0_len), Option.getD_some]
    have hc1 : ks1.arena[(4 * (ks1.clOff[cid.toNat]'hcid_co).toNat + 4) / 4]'ha1_lt =
        ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + 1]?.getD 0#32 := by
      simp only [h4_1, hco_eq]
      rw [List.getElem?_eq_getElem (by rw [← hco_eq]; exact ha1_len), Option.getD_some]
    rw [hc0, hc1, ← hnl_bn]; exact hxor_other
  dsimp only [k1PropNonbinLoadExpr]
  dsimp only [K1PropMem] at hm
  rw [k1p_pull12, k1p_pull10, k1p_pull10] at hm
  generalize hRa :
    (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks0.prop hdrTe hdrUn ks1)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks1.wnext ks1.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks1.units ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))) = R_a at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← hRa, ← k1p_pull10, ← k1p_pull10, ← k1p_pull12] at hm
      exact k1_prop_nonbin_vals L1 hAssign hE hsi hkl_eq hprop_lt hnl_lt hnl_f hw_ne hwc
        hw0_len hw0_nc hw0_mc hws_lt hcid_eq hnxt_eq htail hsz_ge hsz_ne2 har_slot
        hld_co (by rw [hld_cs]; rfl) rfl hxor_eq
        (by rw [hxor_eq]; exact hother_nv) (by rw [hxor_eq]; exact hother_mem)
        (by rw [hxor_eq]; exact hother_vals) har_ok hm hQ hL1

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
