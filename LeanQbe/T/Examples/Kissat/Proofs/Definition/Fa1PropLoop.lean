/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-List Loop for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropLoop`)

Provides `fidPropWatchLoopExpr` and `fidProp_watch_loop_wp` over `(Eq (h.At hp) ⋆ array scr ⋆ R)`
with `framecalc.check = true` (`0` legacy `Full*` imports; `0` `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-- Compiled C0 expression for the inner watch-list loop of `kissat_def_kitten_propagate`. -/
@[expose] public def fidPropWatchLoopExpr (pScr hp : BitVec 64)
    (mv mv4 nv nc acap flit whead_flit : BitVec 32) (ticks0 : BitVec 64)
    (J_out : Cont [i64]) : Expr Val Cont [i32] :=
  let o_vals : BitVec 32 := 4224 + 9 * mv
  let o_wnext : BitVec 32 := 4224 + 13 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_cl_off : BitVec 32 := 4224 + 29 * mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i64, i64, i32, i32, i32]]) (fun Js_2 =>
    Blocks.cons (fun p_69 =>
      Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 4, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                      args := (Arg.var p_69.snd.fst, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_69.fst, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump J_out (Arg.var p.fst, ())) Blocks.nil) fun Js_exit =>
      Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var nc, Arg.imm 1, ()) } fun p_70 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_69.snd.snd.snd.fst, Arg.var p_70.fst, ()) } fun p_71 =>
      Expr.jnz (Arg.var p_71.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var mv4, Arg.imm 1, ()) } fun p_72 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p_69.snd.snd.snd.snd.fst, Arg.var p_72.fst, ()) }
           fun p_73 =>
         Expr.jnz (Arg.var p_73.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_69.snd.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_74 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var o_wnext, Arg.var p_69.snd.snd.snd.fst, ()) } fun p_75 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_75.fst, ()) } fun p_76 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_76.fst, Arg.imm 4, ()) } fun p_77 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pScr, Arg.var p_77.fst, ()) } fun p_78 =>
            Expr.load i32 (Arg.var p_78.fst) fun ld_12 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_69.snd.fst, Arg.imm 1, ()) } fun p_79 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var o_wblk, Arg.var p_69.snd.snd.snd.fst, ()) } fun p_80 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_80.fst, ()) } fun p_81 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_81.fst, Arg.imm 4, ()) } fun p_82 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pScr, Arg.var p_82.fst, ()) } fun p_83 =>
            Expr.load i32 (Arg.var p_83.fst) fun ld_13 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_13, Arg.imm 2147483647, ()) } fun p_84 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var nv, Arg.imm 1, ()) } fun p_85 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                        args := (Arg.var p_84.fst, Arg.var p_85.fst, ()) } fun p_86 =>
            Expr.jnz (Arg.var p_86.fst)
              (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
              (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var o_vals, Arg.var p_84.fst, ()) } fun p_87 =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var p_87.fst, ()) } fun p_88 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_88.fst, Arg.imm 4, ()) } fun p_89 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pScr, Arg.var p_89.fst, ()) } fun p_90 =>
               Expr.load i32 (Arg.var p_90.fst) fun ld_14 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld_14, Arg.imm 1, ()) } fun p_91 =>
               Expr.jnz (Arg.var p_91.fst)
                 (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                    Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                 (Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var p_69.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_92 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld_13, Arg.imm 2147483648, ()) } fun p_93 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool
                                (by decide),
                              args := (Arg.var p_93.fst, Arg.imm 0, ()) } fun p_94 =>
                  Expr.jnz (Arg.var p_94.fst)
                    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                   (by decide),
                                 args := (Arg.var ld_14, Arg.imm 2, ()) } fun p_95 =>
                     Expr.jnz (Arg.var p_95.fst)
                       (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 4, ()) } fun p_96 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                                    args := (Arg.var p_79.fst, Arg.var p_96.fst, ()) } fun p_97 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_69.fst, Arg.var p_97.fst, ()) } fun p_98 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_98.fst, Arg.imm 1, ()) } fun p_99 =>
                        Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                          (Arg.var hp, Arg.var p_99.fst, PUnit.unit) fun _ =>
                          Expr.ret (Arg.var p_92.fst, ()))
                       (Expr.group (sig := [[]]) (fun _ =>
                          Blocks.cons (fun _ =>
                            Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                              Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                            Blocks.nil) fun Js =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var ld_14, Arg.imm 0, ()) } fun p_96 =>
                        Expr.jnz (Arg.var p_96.fst)
                          (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                             (Arg.var hp, Arg.var p_84.fst, Arg.var p_92.fst, PUnit.unit) fun _ =>
                             Expr.jump Js.fst ())
                          (Expr.jump Js.fst ())))
                    (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                 args := (Arg.var p_69.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_95 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                 args := (Arg.var o_cl_off, Arg.var p_92.fst, ()) } fun p_96 =>
                     Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var p_96.fst, ()) } fun p_97 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_97.fst, Arg.imm 4, ()) } fun p_98 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pScr, Arg.var p_98.fst, ()) } fun p_99 =>
                     Expr.load i32 (Arg.var p_99.fst) fun ld_15 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                 args := (Arg.var o_cl_meta, Arg.var p_92.fst, ()) } fun p_100 =>
                     Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var p_100.fst, ()) } fun p_101 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_101.fst, Arg.imm 4, ()) } fun p_102 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pScr, Arg.var p_102.fst, ()) } fun p_103 =>
                     Expr.load i32 (Arg.var p_103.fst) fun ld_16 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                 args := (Arg.var ld_16, Arg.imm 65535, ()) } fun p_104 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool
                                   (by decide),
                                 args := (Arg.var p_104.fst, Arg.imm 2, ()) } fun p_105 =>
                     Expr.jnz (Arg.var p_105.fst)
                       (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                          Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                       (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_15, Arg.var p_104.fst, ()) } fun p_106 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var p_106.fst, Arg.var acap, ()) } fun p_107 =>
                        Expr.jnz (Arg.var p_107.fst)
                          (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                             Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var o_arena, Arg.var ld_15, ()) }
                             fun p_108 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                                       args := (Arg.var p_95.fst, Arg.imm 1, ()) } fun p_109 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var p_108.fst, Arg.var p_109.fst, ()) }
                             fun p_110 =>
                           Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (Arg.var p_110.fst, ()) } fun p_111 =>
                           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var p_111.fst, Arg.imm 4, ()) } fun p_112 =>
                           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var pScr, Arg.var p_112.fst, ()) } fun p_113 =>
                           Expr.load i32 (Arg.var p_113.fst) fun ld_17 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                       args := (Arg.var nv, Arg.imm 1, ()) } fun p_114 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                         (by decide),
                                       args := (Arg.var ld_17, Arg.var p_114.fst, ()) } fun p_115 =>
                           Expr.jnz (Arg.var p_115.fst)
                             (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                                Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var p_69.fst, Arg.imm 1, ()) } fun p_116 =>
                              Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var o_vals, Arg.var ld_17, ()) } fun p_117 =>
                              Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var p_117.fst, ()) } fun p_118 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_118.fst, Arg.imm 4, ()) } fun p_119 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var pScr, Arg.var p_119.fst, ()) }
                                fun p_120 =>
                              Expr.load i32 (Arg.var p_120.fst) fun ld_18 =>
                              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32
                                            Ty.bool (by decide),
                                          args := (Arg.var ld_18, Arg.imm 1, ()) } fun p_121 =>
                              Expr.jnz (Arg.var p_121.fst)
                                (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                             args := (Arg.var o_wblk,
                                               Arg.var p_69.snd.snd.snd.fst, ()) } fun p =>
                                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                             args := (Arg.var p.fst, ()) } fun p =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
                                 Expr.store (Arg.var ld_17) (Arg.var p.fst)
                                   (Expr.jump Js_2.fst (Arg.var p_116.fst, Arg.var p_79.fst,
                                      Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12,
                                      Arg.var p_74.fst, ())))
                                (fidPropReplExpr pScr hp mv mv4 nv nc flit
                                   p_69.snd.snd.snd.fst p_69.snd.snd.fst ld_12 p_74.fst ld_17
                                   p_95.fst ld_15 p_104.fst p_92.fst p_116.fst p_79.fst
                                   Js_2.fst))))))))
           (Expr.jump Js_exit.fst ()))
        (Expr.jump Js_exit.fst ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var ticks0, Arg.imm 0, Arg.imm 4294967295, Arg.var whead_flit,
    Arg.imm 0, ())

public theorem fidProp_watch_loop_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (mv4 flit whead_flit : BitVec 32) (ticks0 : BitVec 64)
    (J_out : Cont [i64]) (m_in : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let nv := scr0[4192]'(by have := fidK6BufOk_fit hok; omega)
    let nc := scr0[4193]'(by have := fidK6BufOk_fit hok; omega)
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
    4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    4224 + 47 * mv.toNat ≤ scr0.length → scr0.length < 2 ^ 30 →
    mv4.toNat = 4 * mv.toNat → flit.toNat < 2 * nv.toNat →
    FidPropKeep scr0 mv.toNat scr_in →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (scrb : List (BitVec 32)) (ticks' : BitVec 64) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb → scrb[4196]? = scr_in[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_out (Arg.var ticks', ())) mb) →
    (∀ (r : BitVec 32) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      Q (r, ()) mb) →
    wp Γ Q X (fidPropWatchLoopExpr h.scratch_buf hp mv mv4 nv nc acap flit whead_flit
      ticks0 J_out) m_in := by
  intro mv nv nc acap hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt
    hmv4 hflit hkin hm_in hJout hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have h4192 : 4192 < scr0.length := by omega
  have h4193 : 4193 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  dsimp only [fidPropWatchLoopExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i64, i64, i32, i32, i32])
        (fun rem (ticks, props, prev, cid, wsteps, ()) m =>
          ∃ scra : List (BitVec 32), FidPropKeep scr0 mv.toNat scra ∧
            scra[4196]? = scr_in[4196]? ∧ wsteps.toNat ≤ 8 * mv.toNat ∧
            rem = 8 * mv.toNat - wsteps.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m) ?_ ?_
      · rintro L2 rem ⟨ticks, props, prev, cid, wsteps, ⟨⟩⟩ m hL2
          ⟨scra, hka, h4196a, hw_le, hrem, hma⟩
        subst hrem
        have hla : scra.length = scr0.length := hka.1
        let invExit : Mem 64 → Prop := fun m' => ∃ scrb : List (BitVec 32),
          FidPropKeep scr0 mv.toNat scrb ∧ scrb[4196]? = scr_in[4196]? ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m'
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 invExit ?_ ?_
            · rintro _ mb ⟨scrb, hkb, h4196b, hmb⟩
              sym =>
                fsteps
                ftactic => exact hJout scrb _ mb hkb h4196b hmb
            · intro Jexit hJexit
              have hw_ok : wsteps.toNat < (mv4 <<< 1#32).toNat →
                  wsteps.toNat < 8 * mv.toNat ∧ (wsteps + 1#32).toNat = wsteps.toNat + 1 := by
                intro hhc
                rw [fa1_bv32_shl1 (x := mv4) (by omega), hmv4] at hhc
                exact ⟨by omega, fa1_bv32_add1 (by omega)⟩
              have hcid_ok : cid.toNat < (nc <<< 1#32).toNat →
                  cid.toNat < 2 * nc.toNat ∧ (cid >>> 1#32).toNat < nc.toNat := by
                intro hhc
                rw [fa1_bv32_shl1 (x := nc) (by omega)] at hhc
                exact ⟨hhc, by rw [fa1_bv32_lshr1]; omega⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                      (ticks, props + 1#64, cid, _, wsteps + 1#32, ()) m (by omega)
                      ⟨scra, hka, h4196a, by omega, rfl, hma⟩
                · ftactic =>
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                      (ticks, props + 1#64, cid, _, wsteps + 1#32, ()) m (by omega)
                      ⟨scra, hka, h4196a, by omega, rfl, hma⟩
                · ftactic =>
                    exact fidProp_call_add_ticks hTicks hFr hmin hma hka
                      (fun scrb mb hkb _ hmb => hQret _ scrb mb hkb hmb)
                · ftactic =>
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    refine wp_join0 invExit ?_ ?_
                    · rintro _ mb ⟨scrb, hkb, h4196b, hmb⟩
                      sym =>
                        fsteps
                        ftactic =>
                          exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                            (ticks, props + 1#64, cid, _, wsteps + 1#32, ())
                            mb (by omega)
                            ⟨scrb, hkb, h4196b, by omega, rfl, hmb⟩
                    · intro Js hJs
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact fidProp_call_assign hAssign hFr hok h4214 hmv_eq
                              hmv_hi hbge hma hka (fun scrb mb hkb h4196_b hmb => by
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact ⟨scrb, hkb, h4196_b.trans h4196a, hmb⟩)
                        · ftactic => exact ⟨scra, hka, h4196a, hma⟩
                · ftactic =>
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                      (ticks, props + 1#64, cid, _, wsteps + 1#32, ()) m (by omega)
                      ⟨scra, hka, h4196a, by omega, rfl, hma⟩
                · ftactic =>
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                      (ticks, props + 1#64, cid, _, wsteps + 1#32, ()) m (by omega)
                      ⟨scra, hka, h4196a, by omega, rfl, hma⟩
                · ftactic =>
                    have ⟨hcid, hc_id⟩ := hcid_ok (by assumption)
                    have ⟨_, hw1⟩ := hw_ok (by assumption)
                    have hwn_n : (4224#32 + 13#32 * mv + cid).toNat =
                        4224 + 13 * mv.toNat + cid.toNat :=
                      fa1_k6_off_add mv cid (k := 13) hmv_hi (by decide) (by omega)
                    have hwn_lt : (4224#32 + 13#32 * mv + cid).toNat < scra.length := by
                      rw [hla, hwn_n]; exact fidProp_k_lt 13 (by omega) hmv_lo hbge
                    have hwb_n : (4224#32 + 21#32 * mv + cid).toNat =
                        4224 + 21 * mv.toNat + cid.toNat :=
                      fa1_k6_off_add mv cid (k := 21) hmv_hi (by decide) (by omega)
                    have hwb_lt : (4224#32 + 21#32 * mv + cid).toNat < scra.length := by
                      rw [hla, hwb_n]; exact fidProp_k_lt 21 (by omega) hmv_lo hbge
                    have hco_n : (4224#32 + 29#32 * mv + (cid >>> 1#32)).toNat =
                        4224 + 29 * mv.toNat + (cid >>> 1#32).toNat :=
                      fa1_k6_off_add mv (cid >>> 1#32) (k := 29) hmv_hi
                        (by decide) (by omega)
                    have hcm_n : (4224#32 + 33#32 * mv + (cid >>> 1#32)).toNat =
                        4224 + 33 * mv.toNat + (cid >>> 1#32).toNat :=
                      fa1_k6_off_add mv (cid >>> 1#32) (k := 33) hmv_hi
                        (by decide) (by omega)
                    have hco_lt : (4224#32 + 29#32 * mv + (cid >>> 1#32)).toNat <
                        scra.length := by rw [hla, hco_n]; omega
                    have hcm_lt : (4224#32 + 33#32 * mv + (cid >>> 1#32)).toNat <
                        scra.length := by rw [hla, hcm_n]; omega
                    let next := scra[(4224#32 + 13#32 * mv + cid).toNat]'hwn_lt
                    let off := scra[(4224#32 + 29#32 * mv + (cid >>> 1#32)).toNat]'hco_lt
                    let cm := scra[(4224#32 + 33#32 * mv + (cid >>> 1#32)).toNat]'hcm_lt
                    let sz := cm &&& 65535#32
                    have hsz_le : sz.toNat ≤ 65535 := fa1_bv32_and_ffff_le cm
                    have hcm_mod : (4224 + 33 % 2 ^ 32 * mv.toNat + (cid >>> 1).toNat) % 2 ^ 32 =
                        (4224#32 + 33#32 * mv + (cid >>> 1#32)).toNat := by
                      show (4224 + 33 * mv.toNat + (cid >>> 1#32).toNat) % 2 ^ 32 = _
                      rw [hcm_n]; apply Nat.mod_eq_of_lt; omega
                    have hcm_get : scra[(4224 + 33 % 2 ^ 32 * mv.toNat +
                          (cid >>> 1).toNat) % 2 ^ 32]'(by
                        rw [hcm_mod]; exact hcm_lt) = cm := by
                      rw [← Option.some_inj,
                        ← List.getElem?_eq_getElem (by rw [hcm_mod]; exact hcm_lt),
                        hcm_mod, List.getElem?_eq_getElem hcm_lt]
                    have hsz_ge : 2 ≤ sz.toNat := by
                      have hnot : ¬ (scra[(4224 + 33 % 2 ^ 32 * mv.toNat +
                            (cid >>> 1).toNat) % 2 ^ 32]'(by
                          rw [hcm_mod]; exact hcm_lt) &&& 65535).toNat < 2 := by assumption
                      rw [hcm_get] at hnot; exact Nat.le_of_not_lt hnot
                    have hcl := (fidPropKeep_bufOk hok h4214 hmv_eq
                      hka).2.2.2.2.2.2 (cid >>> 1#32).toNat (by
                        have hk_nc := hka.2.1 4193 (by decide)
                        unfold fkhNc
                        rw [hk_nc, List.getElem?_eq_getElem h4193,
                          Option.getD_some]
                        exact hc_id)
                    have hco_eq : scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat +
                        (cid >>> 1#32).toNat]?.getD 0#32 = off := by
                      have hk_mv := hka.2.2.2.1 4214 (by decide) (by decide)
                      change scra[4224 + 29 * (scra[4214]?.getD 0#32).toNat +
                        (cid >>> 1#32).toNat]?.getD 0#32 = off
                      rw [hk_mv, hmv_eq, List.getElem?_eq_getElem (by omega),
                        Option.getD_some]
                      dsimp only [off]; congr 1; exact hco_n.symm
                    have hcm_eq : scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat +
                        (cid >>> 1#32).toNat]?.getD 0#32 = cm := by
                      have hk_mv := hka.2.2.2.1 4214 (by decide) (by decide)
                      change scra[4224 + 33 * (scra[4214]?.getD 0#32).toNat +
                        (cid >>> 1#32).toNat]?.getD 0#32 = cm
                      rw [hk_mv, hmv_eq, List.getElem?_eq_getElem (by omega),
                        Option.getD_some]
                      dsimp only [cm]; congr 1; exact hcm_n.symm
                    have hk_ac := hka.2.2.2.1 4207 (by decide) (by decide)
                    have hac_eq : scra[fkhAcap]?.getD 0#32 = acap := by
                      change scra[4207]?.getD 0#32 = acap
                      rw [hk_ac, List.getElem?_eq_getElem h4207,
                        Option.getD_some]
                    dsimp only at hcl
                    rw [hco_eq, hcm_eq, hac_eq] at hcl
                    have hos_le : off.toNat + sz.toNat ≤ acap.toNat :=
                      hcl.1
                    have hslot_lt : (cid &&& 1#32).toNat < 2 := by
                      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat =
                        1 from rfl]
                      have := Nat.and_le_right (n := cid.toNat) (m := 1)
                      omega
                    have hslotx_lt : ((cid &&& 1#32) ^^^ 1#32).toNat < 2 :=
                      fa1_slot_xor1_lt cid
                    have hoi_n : (4224#32 + 47#32 * mv + off +
                        ((cid &&& 1#32) ^^^ 1#32)).toNat =
                        4224 + 47 * mv.toNat + off.toNat +
                          ((cid &&& 1#32) ^^^ 1#32).toNat :=
                      fa1_k6_off_add2 mv off ((cid &&& 1#32) ^^^ 1#32)
                        (k := 47) hmv_hi (by decide) (by omega)
                    have hoi_lt : (4224#32 + 47#32 * mv + off +
                        ((cid &&& 1#32) ^^^ 1#32)).toNat < scra.length := by
                      rw [hla, hoi_n]; omega
                    let other := scra[(4224#32 + 47#32 * mv + off +
                      ((cid &&& 1#32) ^^^ 1#32)).toNat]'hoi_lt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                            (ticks, props + 1#64, cid, next,
                              wsteps + 1#32, ()) m (by omega)
                            ⟨scra, hka, h4196a, by omega, rfl, hma⟩
                      · ftactic =>
                          have h4196_1 : ∀ {v : BitVec 32} (x : List (BitVec 32)),
                              x = scra.set (4224#32 + 21#32 * mv + cid).toNat v →
                              x[4196]? = scr_in[4196]? := fun x hx => by
                            subst hx; rw [List.getElem?_set_ne (by rw [hwb_n]; omega)]; exact h4196a
                          refine hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
                            (ticks + 1#64, props + 1#64, cid, next, wsteps + 1#32, ()) _
                            (by omega) ⟨_, ?_, ?_, by omega, rfl, by framecalc⟩
                          · exact fidPropKeep_eq_w 21 (by assumption) hmv_hi (Or.inr (Or.inr rfl))
                              (by omega) hka
                          · exact h4196_1 _ (by assumption)
                      · ftactic =>
                          have hco_mod : (4224 + 29 % 2 ^ 32 * mv.toNat +
                              (cid >>> 1).toNat) % 2 ^ 32 =
                              (4224#32 + 29#32 * mv + (cid >>> 1#32)).toNat := by
                            show (4224 + 29 * mv.toNat + (cid >>> 1#32).toNat) % 2 ^ 32 = _
                            rw [hco_n]; apply Nat.mod_eq_of_lt; omega
                          have hco_get : scra[(4224 + 29 % 2 ^ 32 * mv.toNat +
                              (cid >>> 1).toNat) % 2 ^ 32]'(by rw [hco_mod]; exact hco_lt) =
                              off := by
                            rw [← Option.some_inj,
                              ← List.getElem?_eq_getElem (by rw [hco_mod]; exact hco_lt),
                              hco_mod, List.getElem?_eq_getElem hco_lt]
                          have hoi_mod : (4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat +
                              ((cid &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32 =
                              (4224#32 + 47#32 * mv + off + ((cid &&& 1#32) ^^^ 1#32)).toNat := by
                            show (4224 + 47 * mv.toNat + off.toNat +
                              ((cid &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32 = _
                            rw [hoi_n]; apply Nat.mod_eq_of_lt; omega
                          have hoi_get : scra[(4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat +
                              ((cid &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32]'(by
                                rw [hoi_mod]; exact hoi_lt) = other := by
                            rw [← Option.some_inj,
                              ← List.getElem?_eq_getElem (by rw [hoi_mod]; exact hoi_lt),
                              hoi_mod, List.getElem?_eq_getElem hoi_lt]
                          have hother_lt : other.toNat < 2 * nv.toNat := by
                            have hnot : ¬ (nv <<< 1#32).toNat ≤
                                (scra[(4224 + 47 % 2 ^ 32 * mv.toNat +
                                  (scra[(4224 + 29 % 2 ^ 32 * mv.toNat + (cid >>> 1).toNat) %
                                    2 ^ 32]'(by rw [hco_mod]; exact hco_lt)).toNat +
                                  ((cid &&& 1#32) ^^^ 1#32).toNat) % 2 ^ 32]'(by
                                    rw [hco_get, hoi_mod]; exact hoi_lt)).toNat := by assumption
                            simp only [hco_get] at hnot
                            rw [hoi_get, fa1_bv32_shl1 (x := nv) (by omega)] at hnot
                            omega
                          exact fidProp_repl_wp Γ Fr h hp R Q X scr0
                            scra mv4 flit cid prev next (wsteps + 1#32)
                            other (cid &&& 1#32) off sz (cid >>> 1#32)
                            (ticks + 1#64) (props + 1#64) L2 m
                            hTicks hAssign hFr hok h4214 hmv_lo hmv_hi
                            hnv_le hnc_le hlen_scr hbge hcap_lt hmv4 hflit
                            hcid hother_lt hslot_lt hsz_ge hsz_le
                            hos_le hka hma
                            (fun scrb prev' mb hkb h4196b hmb =>
                              hL2 (8 * mv.toNat -
                                  (wsteps + 1#32).toNat)
                                (ticks + 1#64, props + 1#64, prev',
                                  next, wsteps + 1#32, ()) mb
                                (by omega)
                                ⟨scrb, hkb, h4196b.trans h4196a,
                                  by omega, rfl, hmb⟩)
                            (hQret (cid >>> 1#32))
                · ftactic => exact ⟨scra, hka, h4196a, hma⟩
                · ftactic => exact ⟨scra, hka, h4196a, hma⟩
      · intro L2 hL2
        sym =>
          fsteps
          ftactic =>
            exact hL2 (8 * mv.toNat)
              (ticks0, 0#64, 4294967295#32, whead_flit, 0#32, ()) m_in
              ⟨scr_in, hkin, rfl, by simp, rfl, hm_in⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
