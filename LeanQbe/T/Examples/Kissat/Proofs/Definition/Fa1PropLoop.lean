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
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-List Loop for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropLoop`)

Provides `fidPropWatchLoopExpr` and `fidProp_watch_loop_wp` over `(Eq (h.At hp) ⋆ array scr ⋆ R)`
using `KittenScrOff` direct scratch-step combinators (`framecalc.check`, `framecalc.canonAddr`,
`framecalc.foldPk`; `0` legacy `Full*` imports; `0` `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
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
  refine wp_loop_group (ts := [i64, i64, i32, i32, i32])
    (fun rem (ticks, props, prev, cid, wsteps, ()) m =>
      ∃ scra : List (BitVec 32), FidPropKeep scr0 mv.toNat scra ∧
        scra[4196]? = scr_in[4196]? ∧ wsteps.toNat ≤ 8 * mv.toNat ∧
        rem = 8 * mv.toNat - wsteps.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m) ?_
    (fun L2 hL2 => head_wp_jump rfl rfl (hL2 (8 * mv.toNat)
      (ticks0, 0#64, 4294967295#32, whead_flit, 0#32, ()) m_in
      ⟨scr_in, hkin, rfl, by simp, rfl, hm_in⟩))
  rintro L2 rem ⟨ticks, props, prev, cid, wsteps, ⟨⟩⟩ m hL2
    ⟨scra, hka, h4196a, hw_le, hrem, hma⟩
  subst hrem
  rw [Blocks.get_here]; dsimp only
  have hla : scra.length = scr0.length := hka.1
  let invExit : Mem 64 → Prop := fun m' => ∃ scrb : List (BitVec 32),
    FidPropKeep scr0 mv.toNat scrb ∧ scrb[4196]? = scr_in[4196]? ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m'
  refine wp_join0 invExit
    (fun _ mb ⟨scrb, hkb, h4196b, hmb⟩ => by
      rw [Blocks.get_here]
      refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      exact hJout scrb _ mb hkb h4196b hmb)
    (fun Jexit hJexit => ?_)
  refine head_wp_shl_imm (va := nc) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hcid_sh => ?_)
    (fun _ => head_wp_jump rfl rfl (hJexit m ⟨scra, hka, h4196a, hma⟩))
  have hcid : cid.toNat < 2 * nc.toNat := by
    rw [scr_bv32_shl1_nat (by omega)] at hcid_sh; exact hcid_sh
  refine head_wp_shl_imm (va := mv4) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hw_sh => ?_)
    (fun _ => head_wp_jump rfl rfl (hJexit m ⟨scra, hka, h4196a, hma⟩))
  have hw_lt : wsteps.toNat < 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by omega), hmv4] at hw_sh; omega
  have hw1 : (wsteps + 1#32).toNat = wsteps.toNat + 1 := scr_bv32_add1 (by omega)
  refine head_wp_add (va := wsteps) (vb := 1#32) rfl rfl ?_; dsimp only
  have hcid8 : cid.toNat < 8 * mv.toNat := by omega
  have hbgea : 4224 + 47 * mv.toNat ≤ scra.length := hla ▸ hbge
  have hcapa : scra.length < 2 ^ 30 := hla ▸ hcap_lt
  have hi13 := scr_reg_lt 13 8 hcid8 hbgea
  have hi21 := scr_reg_lt 21 8 hcid8 hbgea
  refine scr_off_load_wp (scr_off_k_add_lt 13 hi13 hcapa) hi13 hma ?_
  generalize scra[4224 + 13 * mv.toNat + cid.toNat]'hi13 = next
  refine head_wp_add (va := props) (vb := 1#64) rfl rfl ?_; dsimp only
  refine scr_off_load_wp (scr_off_k_add_lt 21 hi21 hcapa) hi21 hma ?_
  generalize scra[4224 + 21 * mv.toNat + cid.toNat]'hi21 = wblk
  have hstep : ∀ (t' : BitVec 64) scrb mb, FidPropKeep scr0 mv.toNat scrb →
      scrb[4196]? = scr_in[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (.jump L2 (Arg.var t', Arg.var (props + 1#64), Arg.var cid, Arg.var next,
        Arg.var (wsteps + 1#32), ())) mb := fun t' scrb mb hkb h4196b hmb =>
    head_wp_jump rfl rfl (hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
      (t', props + 1#64, cid, next, wsteps + 1#32, ()) mb (by omega)
      ⟨scrb, hkb, h4196b, by omega, rfl, hmb⟩)
  refine head_wp_and (va := wblk) (vb := 2147483647#32) rfl rfl ?_; dsimp only
  generalize wblk &&& 2147483647#32 = blit
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_uge (fun _ => hstep ticks scra m hka h4196a hma) (fun hblit_sh => ?_)
  have hblit : blit.toNat < 2 * nv.toNat := by
    rw [scr_bv32_shl1_nat (by omega)] at hblit_sh; exact hblit_sh
  have hi9 := scr_reg_lt 9 2 (Nat.lt_of_lt_of_le hblit (Nat.mul_le_mul_left 2 hnv_le)) hbgea
  refine scr_off_load_wp (scr_off_k_add_lt 9 hi9 hcapa) hi9 hma ?_
  generalize scra[4224 + 9 * mv.toNat + blit.toNat]'hi9 = bval
  refine scr_jnz_eq_imm (fun _ => hstep ticks scra m hka h4196a hma) (fun _ => ?_)
  refine head_wp_lshr_imm (va := cid) (c := 1) rfl rfl ?_; dsimp only
  have hc_id : (cid >>> (1 : Nat)).toNat < nc.toNat := by rw [scr_bv32_lshr1_nat]; omega
  refine scr_jnz_and_ne0 (fun _ => ?_) (fun _ => ?_)
  · refine scr_jnz_eq_imm (fun _ => ?_) (fun _ => ?_)
    · refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      exact fidProp_call_add_ticks hTicks hFr hmin hma hka
        (fun scrb mb hkb _ hmb => hQret _ scrb mb hkb hmb)
    · refine wp_join0 invExit
        (fun _ mb ⟨scrb, hkb, h4196b, hmb⟩ => by
          rw [Blocks.get_here]; exact hstep ticks scrb mb hkb h4196b hmb)
        (fun _ hJs => ?_)
      refine scr_jnz_eq_imm (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs m ⟨scra, hka, h4196a, hma⟩))
      exact fidProp_call_assign hAssign hFr hok h4214 hmv_eq hmv_hi hbge hma hka
        (fun scrb mb hkb h4196_b hmb =>
          head_wp_jump rfl rfl (hJs mb ⟨scrb, hkb, h4196_b.trans h4196a, hmb⟩))
  · refine head_wp_and (va := cid) (vb := 1#32) rfl rfl ?_; dsimp only
    have hc4 : (cid >>> (1 : Nat)).toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hc_id hnc_le
    have hi29 := scr_reg_lt 29 4 hc4 hbgea
    have hi33 := scr_reg_lt 33 4 hc4 hbgea
    refine scr_off_load_wp (scr_off_k_add_lt 29 hi29 hcapa) hi29 hma ?_
    generalize hoff : scra[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi29 = off
    refine scr_off_load_wp (scr_off_k_add_lt 33 hi33 hcapa) hi33 hma ?_
    refine head_wp_and (va := scra[4224 + 33 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi33)
      (vb := 65535#32) rfl rfl ?_; dsimp only
    generalize hsz :
      scra[4224 + 33 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi33 &&& 65535#32 = sz
    refine scr_jnz_ult_imm (fun _ => hstep ticks scra m hka h4196a hma) (fun hsz_ge => ?_)
    change 2 ≤ sz.toNat at hsz_ge
    refine head_wp_add (va := off) (vb := sz) rfl rfl ?_; dsimp only
    refine scr_jnz_ugt (fun _ => hstep ticks scra m hka h4196a hma) (fun _ => ?_)
    have hcl := (fidPropKeep_bufOk hok h4214 hmv_eq hka).2.2.2.2.2.2 (cid >>> (1 : Nat)).toNat (by
      have hk_nc := hka.2.1 4193 (by decide)
      unfold fkhNc; rw [hk_nc, List.getElem?_eq_getElem h4193, Option.getD_some]; exact hc_id)
    have hk_mv : scra[fkhMaxV]?.getD 0#32 = mv := by
      change scra[4214]?.getD 0#32 = mv
      rw [hka.2.2.2.1 4214 (by decide) (by decide), hmv_eq]
    have hk_ac : scra[fkhAcap]?.getD 0#32 = acap := by
      change scra[4207]?.getD 0#32 = acap
      rw [hka.2.2.2.1 4207 (by decide) (by decide), List.getElem?_eq_getElem h4207,
        Option.getD_some]
    dsimp only at hcl
    rw [hk_mv, hk_ac, ← scr_getElem_getD hi29, ← scr_getElem_getD hi33, hoff, hsz] at hcl
    have hos_le : off.toNat + sz.toNat ≤ acap.toNat := hcl.1
    have hsz_le : sz.toNat ≤ 65535 := hsz ▸ scr_bv32_and_ffff_le _
    have hslot_lt : (cid &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
      have := Nat.and_le_right (n := cid.toNat) (m := 1); omega
    have hslotx_lt : ((cid &&& 1#32) ^^^ 1#32).toNat < 2 := fa1_slot_xor1_lt cid
    refine head_wp_add (va := 4224 + 47 * mv) (vb := off) rfl rfl ?_; dsimp only
    refine head_wp_xor (va := cid &&& 1#32) (vb := 1#32) rfl rfl ?_; dsimp only
    refine scr_off_load_wp (scr_off_k_add2 47 (by omega)) (by omega) hma ?_
    generalize scra[4224 + 47 * mv.toNat + off.toNat +
      ((cid &&& 1#32) ^^^ 1#32).toNat]'(by omega) = other
    refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
    refine scr_jnz_uge (fun _ => hstep ticks scra m hka h4196a hma) (fun hoth_sh => ?_)
    have hother_lt : other.toNat < 2 * nv.toNat := by
      rw [scr_bv32_shl1_nat (by omega)] at hoth_sh; exact hoth_sh
    have hi9o := scr_reg_lt 9 2 (Nat.lt_of_lt_of_le hother_lt (Nat.mul_le_mul_left 2 hnv_le)) hbgea
    refine head_wp_add (va := ticks) (vb := 1#64) rfl rfl ?_; dsimp only
    refine scr_off_load_wp (scr_off_k_add_lt 9 hi9o hcapa) hi9o hma ?_
    refine scr_jnz_eq_imm (fun _ => ?_) (fun _ => ?_)
    · refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 hcapa) hi21 hma fun m' hm' => ?_
      have hwb_n := scr_off_k_add_lt 21 hi21 hcapa
      refine hstep (ticks + 1#64) _ m' ?_ ?_ hm'
      · exact fidPropKeep_eq_w 21 (by rw [hwb_n]) hmv_hi (Or.inr (Or.inr rfl)) hcid8 hka
      · rw [List.getElem?_set_ne (by omega)]; exact h4196a
    · exact fidProp_repl_wp Γ Fr h hp R Q X scr0 scra mv4 flit cid prev next (wsteps + 1#32)
        other (cid &&& 1#32) off sz (cid >>> (1 : Nat)) (ticks + 1#64) (props + 1#64) L2 m
        hTicks hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt hmv4
        hflit hcid hother_lt hslot_lt hsz_ge hsz_le hos_le hka hma
        (fun scrb prev' mb hkb h4196b hmb =>
          head_wp_jump rfl rfl (hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
            (ticks + 1#64, props + 1#64, prev', next, wsteps + 1#32, ()) mb (by omega)
            ⟨scrb, hkb, h4196b.trans h4196a, by omega, rfl, hmb⟩))
        (hQret (cid >>> (1 : Nat)))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
