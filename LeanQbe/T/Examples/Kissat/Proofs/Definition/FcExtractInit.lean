/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Init Helpers for `kissat_def_kitten_extract_and_solve`
(`Proofs.Definition.FcExtractInit`)

Witness-free FrameCalc WP proofs for the post-extraction initialization phases of
`kissat_def_kitten_extract_and_solve`:
1. `fc_tmk_clear_wp`: clears `tarjan_mark[wsort[0..nv)]`.
2. `fc_triv_unit_wp`: trivial-unit mask clear/set (`4002..4131`) returning `true`.
3. `fc_scalars_wp`: writes the `25` K6 header slots (`4192..4216`).
4. `fc_init_vars_wp`: initializes K6 variable arrays (`4224..4224+9*mv`).
5. `fc_init_lits_wp`: initializes K6 literal watch arrays (`4224+9*mv..4224+29*mv`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev fcTmkClearExpr (expPtr tmkPtr : BitVec 64) (nv : BitVec 32)
    (K_after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun k : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var k.fst, Arg.var nv, ()))
      fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var k.fst, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var expPtr, Arg.var p_3.fst, ())) fun p_4 =>
      Expr.load i32 (Arg.var p_4.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_6.fst, ())) fun p_7 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_7.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var k.fst, Arg.imm 1, ())) fun p_8 =>
        Expr.jump Js.fst (Arg.var p_8.fst, ())))
      K_after) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public noncomputable abbrev fcTrivMaskBody (scrPtr : BitVec 64) (eid pm : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group (fun Js_1 : Tup Cont [[i32]] => Blocks.cons (fun pk : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pk.fst, Arg.imm 128, ()))
      fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4002, Arg.var pk.fst, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_2.fst, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_4.fst, ())) fun p_5 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_5.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1, ())) fun p_6 =>
        Expr.jump Js_1.fst (Arg.var p_6.fst, ())))
      (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var eid, Arg.imm 5, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pm, Arg.var p_2.fst, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var eid, Arg.imm 31, ())) fun p_7 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p_7.fst, ())) fun p_8 =>
      Expr.store (Arg.var p_8.fst) (Arg.var p_6.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4130, ())) fun p_9 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_9.fst, Arg.imm 4, ())) fun p_10 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_10.fst, ())) fun p_11 =>
        Expr.store (t := i32) (Arg.imm 1) (Arg.var p_11.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4131, ())) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, ())) fun p_13 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_13.fst, ())) fun p_14 =>
          Expr.store (t := i32) (Arg.imm 1) (Arg.var p_14.fst)
            (Expr.ret (rs := [i64]) (Arg.imm (t := i64) 2, ())))))
    ) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())

public noncomputable abbrev fcTrivUnitExpr (scrPtr : BitVec 64) (triv_unit : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var triv_unit, Arg.imm 2047, ())) fun eid =>
  Expr.group (fun _ : Tup Cont [[i32]] =>
    Blocks.cons (fun pm : Tup Val [i32] => fcTrivMaskBody scrPtr eid.fst pm.fst) Blocks.nil)
  fun Js =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var triv_unit, Arg.imm 11, ())) fun p_1 =>
  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_1.fst, Arg.imm 0, ())) fun p_2 =>
  Expr.jnz (Arg.var p_2.fst)
    (Expr.jump Js.fst (Arg.imm 4002, ())) (Expr.jump Js.fst (Arg.imm 4066, ()))

public noncomputable abbrev fcScalarsExpr (scrPtr : BitVec 64)
    (mv_s mv4 mv2 acap_s nv nc alen n_units tick_lim : BitVec 32)
    (K_after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4192, ())) fun p_76 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_76.fst, Arg.imm 4, ())) fun p_77 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_77.fst, ())) fun p_78 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p_78.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4193, ())) fun p_79 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_79.fst, Arg.imm 4, ())) fun p_80 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_80.fst, ())) fun p_81 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p_81.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4194, ())) fun p_82 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_82.fst, Arg.imm 4, ())) fun p_83 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_83.fst, ())) fun p_84 =>
  Expr.store (t := i32) (Arg.var nc) (Arg.var p_84.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4195, ())) fun p_85 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_85.fst, Arg.imm 4, ())) fun p_86 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_86.fst, ())) fun p_87 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_87.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4196, ())) fun p_88 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_88.fst, Arg.imm 4, ())) fun p_89 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_89.fst, ())) fun p_90 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_90.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4197, ())) fun p_91 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_91.fst, Arg.imm 4, ())) fun p_92 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_92.fst, ())) fun p_93 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_93.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4198, ())) fun p_94 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_94.fst, Arg.imm 4, ())) fun p_95 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_95.fst, ())) fun p_96 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p_96.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4199, ())) fun p_97 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_97.fst, Arg.imm 4, ())) fun p_98 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_98.fst, ())) fun p_99 =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_99.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4200, ())) fun p_100 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_100.fst, Arg.imm 4, ())) fun p_101 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_101.fst, ())) fun p_102 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_102.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4201, ())) fun p_103 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_103.fst, Arg.imm 4, ())) fun p_104 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_104.fst, ())) fun p_105 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p_106 =>
  Expr.store (t := i32) (Arg.var p_106.fst) (Arg.var p_105.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4202, ())) fun p_107 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_107.fst, Arg.imm 4, ())) fun p_108 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_108.fst, ())) fun p_109 =>
  Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p_110 =>
  Expr.store (t := i32) (Arg.var p_110.fst) (Arg.var p_109.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4203, ())) fun p_111 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_111.fst, Arg.imm 4, ())) fun p_112 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_112.fst, ())) fun p_113 =>
  Expr.store (t := i32) (Arg.var nv) (Arg.var p_113.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4204, ())) fun p_114 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_114.fst, Arg.imm 4, ())) fun p_115 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_115.fst, ())) fun p_116 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_116.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4205, ())) fun p_117 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_117.fst, Arg.imm 4, ())) fun p_118 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_118.fst, ())) fun p_119 =>
  Expr.store (t := i32) (Arg.var tick_lim) (Arg.var p_119.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4206, ())) fun p_120 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_120.fst, Arg.imm 4, ())) fun p_121 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_121.fst, ())) fun p_122 =>
  Expr.store (t := i32) (Arg.var alen) (Arg.var p_122.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4207, ())) fun p_123 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_123.fst, Arg.imm 4, ())) fun p_124 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_124.fst, ())) fun p_125 =>
  Expr.store (t := i32) (Arg.var acap_s) (Arg.var p_125.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4208, ())) fun p_126 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_126.fst, Arg.imm 4, ())) fun p_127 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_127.fst, ())) fun p_128 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_128.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4209, ())) fun p_129 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_129.fst, Arg.imm 4, ())) fun p_130 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_130.fst, ())) fun p_131 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_131.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4210, ())) fun p_132 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_132.fst, Arg.imm 4, ())) fun p_133 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_133.fst, ())) fun p_134 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_134.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4211, ())) fun p_135 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_135.fst, Arg.imm 4, ())) fun p_136 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_136.fst, ())) fun p_137 =>
  Expr.store (t := i32) (Arg.var n_units) (Arg.var p_137.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4212, ())) fun p_138 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_138.fst, Arg.imm 4, ())) fun p_139 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_139.fst, ())) fun p_140 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_140.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4213, ())) fun p_141 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_141.fst, Arg.imm 4, ())) fun p_142 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_142.fst, ())) fun p_143 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_143.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4214, ())) fun p_144 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_144.fst, Arg.imm 4, ())) fun p_145 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_145.fst, ())) fun p_146 =>
  Expr.store (t := i32) (Arg.var mv_s) (Arg.var p_146.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4215, ())) fun p_147 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_147.fst, Arg.imm 4, ())) fun p_148 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_148.fst, ())) fun p_149 =>
  Expr.store (t := i32) (Arg.var mv4) (Arg.var p_149.fst)
  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4216, ())) fun p_150 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_150.fst, Arg.imm 4, ())) fun p_151 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_151.fst, ())) fun p_152 =>
  Expr.store (t := i32) (Arg.var mv2) (Arg.var p_152.fst) K_after))))))))))))))))))))))))

public noncomputable abbrev fcInitVarsExpr (scrPtr : BitVec 64)
    (nv o_rsn o_qprev o_qnext o_qst o_flags : BitVec 32)
    (K_after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun pi : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pi.fst, Arg.var nv, ()))
      fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var pi.fst, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_2.fst, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_4.fst, ())) fun p_5 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_5.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_rsn, Arg.var pi.fst, ())) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_6.fst, ())) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_7.fst, Arg.imm 4, ())) fun p_8 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_8.fst, ())) fun p_9 =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_9.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_flags, Arg.var pi.fst, ())) fun p_10 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_10.fst, ())) fun p_11 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_12.fst, ())) fun p_13 =>
          Expr.store (t := i32) (Arg.imm 0) (Arg.var p_13.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qst, Arg.var pi.fst, ())) fun p_14 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_14.fst, ())) fun p_15 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_15.fst, Arg.imm 4, ())) fun p_16 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_16.fst, ())) fun p_17 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pi.fst, Arg.imm 1, ())) fun p_18 =>
            Expr.store (Arg.var p_18.fst) (Arg.var p_17.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qprev, Arg.var pi.fst, ()))
                fun p_19 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_19.fst, ())) fun p_20 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 4, ())) fun p_21 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_21.fst, ()))
                fun p_22 =>
              Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun pv : Tup Val [i32] =>
                Expr.store (Arg.var pv.fst) (Arg.var p_22.fst)
                  (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qnext, Arg.var pi.fst, ()))
                    fun p_23 =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_23.fst, ())) fun p_24 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_24.fst, Arg.imm 4, ()))
                    fun p_25 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var scrPtr, Arg.var p_25.fst, ())) fun p_26 =>
                  Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun pn : Tup Val [i32] =>
                    Expr.store (Arg.var pn.fst) (Arg.var p_26.fst)
                      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pi.fst, Arg.imm 1, ()))
                        fun p_27 => Expr.jump Js.fst (Arg.var p_27.fst, ())))
                    Blocks.nil)
                  fun Js_2 =>
                  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pi.fst, Arg.imm 1, ())) fun p_27 =>
                  Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl)
                    (Arg.var p_27.fst, Arg.var nv, ())) fun p_28 =>
                  Expr.jnz (Arg.var p_28.fst)
                    (Expr.jump Js_2.fst (Arg.imm 4294967295, ()))
                    (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pi.fst, Arg.imm 1, ()))
                      fun p_29 => Expr.jump Js_2.fst (Arg.var p_29.fst, ()))))
                Blocks.nil)
              fun Js_1 =>
              Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var pi.fst, Arg.imm 0, ()))
                fun p_23 =>
              Expr.jnz (Arg.var p_23.fst)
                (Expr.jump Js_1.fst (Arg.imm 4294967295, ()))
                (Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var pi.fst, Arg.imm 1, ())) fun p_24 =>
                  Expr.jump Js_1.fst (Arg.var p_24.fst, ())))))))
      K_after) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public noncomputable abbrev fcInitLitsExpr (scrPtr : BitVec 64)
    (nv o_vals o_whead o_wtail : BitVec 32)
    (K_after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun pl : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p_1 =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pl.fst, Arg.var p_1.fst, ()))
      fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_vals, Arg.var pl.fst, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_6.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_whead, Arg.var pl.fst, ())) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_7.fst, ())) fun p_8 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_9.fst, ())) fun p_10 =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_10.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_wtail, Arg.var pl.fst, ())) fun p_11 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_11.fst, ())) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, ())) fun p_13 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_13.fst, ())) fun p_14 =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_14.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pl.fst, Arg.imm 1, ())) fun p_15 =>
            Expr.jump Js.fst (Arg.var p_15.fst, ())))))
      K_after) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-! ## 2. Sub-Phase WP Lemmas -/

public theorem fc_scr_idx_div4 (x : BitVec 32) (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat]; omega), fc_zext32_toNat]

public theorem fc_tmk_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K_after : Expr Val Cont [i64]}
    {expPtr tmkPtr : BitVec 64} {exp tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {nv : BitVec 32} {cur_vars : Nat}
    (hexp_ge : 2 * cur_vars ≤ exp.length) (htmk_ge : cur_vars ≤ tmk.length)
    (hexp_lt : exp.length < 2 ^ 30) (htmk_lt : tmk.length < 2 ^ 30)
    (hreg : FcTmkReg nv.toNat cur_vars exp tmk)
    (hm : (array (t := i32) expPtr exp ⋆ array (t := i32) tmkPtr tmk ⋆ R) m)
    (hK : ∀ (tmk' : List (BitVec 32)) (m' : Mem 64),
      tmk'.length = tmk.length → TmkZeroArr tmk' cur_vars →
      (array (t := i32) expPtr exp ⋆ array (t := i32) tmkPtr tmk' ⋆ R) m' →
      wp Γ Q X K_after m') :
    wp Γ Q X (fcTmkClearExpr expPtr tmkPtr nv K_after) m := by
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ tmk1 : List (BitVec 32),
      p.1.toNat ≤ nv.toNat ∧ tmk1.length = tmk.length ∧
      FcTmkClearInv p.1.toNat nv.toNat cur_vars exp tmk1 ∧
      (array (t := i32) expPtr exp ⋆ array (t := i32) tmkPtr tmk1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => nv.toNat - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨tmk, Nat.zero_le _, rfl, fc_tmkClear_init hreg, hm⟩
  · intro J p m1 ⟨tmk1, hp_le, htmk1_len, hclr1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.fst.toNat < nv.toNat := by assumption
          have hw_lt : p.fst.toNat < exp.length := by have := hreg.1; omega
          have hreg_p := hclr1.2.1 p.fst.toNat (Nat.le_refl _) hp_lt
          rw [List.getElem?_eq_getElem hw_lt, Option.getD_some] at hreg_p
          have he_lt : exp[p.fst.toNat].toNat < cur_vars := hreg_p.1
          have ht_lt : exp[p.fst.toNat].toNat < tmk1.length := by omega
          have hidx_p : (BitVec.setWidth 64 p.fst * 4#64).toNat / 4 = p.fst.toNat :=
            fc_scr_idx_div4 p.fst (by omega)
          have hidx_e :
              (BitVec.setWidth 64 exp[p.fst.toNat] * 4#64).toNat / 4 = exp[p.fst.toNat].toNat :=
            fc_scr_idx_div4 _ (by omega)
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 :=
            fc_add1_toNat hp_lt (by have := hreg.1; omega)
          sym =>
            fsteps_nogrp
            · ftactic => change nv.toNat - (p.fst + 1#32).toNat < nv.toNat - p.fst.toNat
                         rw [hp1]; omega
            · ftactic =>
                refine ⟨tmk1.set exp[p.fst.toNat].toNat 0#32, ?_, ?_, ?_, ?_⟩
                · change (p.fst + 1#32).toNat ≤ nv.toNat; rw [hp1]; omega
                · rw [List.length_set]; exact htmk1_len
                · change FcTmkClearInv (p.fst + 1#32).toNat nv.toNat cur_vars exp _
                  rw [hp1]; exact fc_tmkClear_step hclr1 hp_lt hw_lt (by omega)
                · framecalc
      · ftactic =>
          have hp_eq : p.fst.toNat = nv.toNat := by omega
          rw [hp_eq] at hclr1
          exact hK tmk1 m1 htmk1_len (fc_tmkClear_done hclr1) hm1

private theorem fc_shl1_ne0 (s : Nat) (hs : s < 32) :
    (1#32 <<< s) ≠ 0#32 := by
  intro h
  have h1 := congrArg (fun x : BitVec 32 => x.getLsbD s) h
  simp [hs] at h1

private theorem fc_triv_mask_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {eid mbase : BitVec 32}
    (hcap : m8MinCap ≤ scr.length) (hscr_lt : scr.length < 2 ^ 30)
    (hmbase : mbase = 4002#32 ∨ mbase = 4066#32) (heid : eid.toNat < 2001)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
      (∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) →
      scr'[mbase.toNat + eid.toNat / 32]?.getD 0#32 ≠ 0#32 →
      (array (t := i32) scrPtr scr' ⋆ R) m' → Q (2#64, ()) m') :
    wp Γ Q X (fcTrivMaskBody scrPtr eid mbase) m := by
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ scr1 : List (BitVec 32),
      p.1.toNat ≤ 128 ∧ scr1.length = scr.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr[i]?) ∧
      (∀ i, 4132 ≤ i → scr1[i]? = scr[i]?) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => 128 - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ => rfl, hm⟩
  · intro J p m1 ⟨scr1, hp_le, hlen1, hlo1, hhi1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.fst.toNat < 128 := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by decide)
          have ha_bv : ((4002 : BitVec 32) + p.fst).toNat = 4002 + p.fst.toNat := by grind
          have hidx : (BitVec.setWidth 64 ((4002 : BitVec 32) + p.fst) * 4#64).toNat / 4 =
              4002 + p.fst.toNat := by grind
          have hlt : 4002 + p.fst.toNat < scr1.length := by unfold m8MinCap at hcap; omega
          sym =>
            fsteps_nogrp
            · ftactic => change 128 - (p.fst + 1#32).toNat < 128 - p.fst.toNat
                         rw [hp1]; omega
            · ftactic =>
                refine ⟨scr1.set (4002 + p.fst.toNat) 0#32, ?_, ?_, ?_, ?_, ?_⟩
                · change (p.fst + 1#32).toNat ≤ 128; rw [hp1]; omega
                · rw [List.length_set]; exact hlen1
                · intro i hi
                  rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo1 i hi]
                · intro i hi
                  rw [List.getElem?_set_ne (by omega), hhi1 i hi]
                · framecalc
      · ftactic =>
          obtain ⟨hm_lo, hm_hi⟩ := fc_mask_widx hmbase heid
          let wi : BitVec 32 := mbase + (eid >>> (5 : BitVec 32))
          have hwi_eq : wi = mbase + (eid >>> 5#32) := rfl
          have hwi_nat : wi.toNat = mbase.toNat + eid.toNat / 32 := by
            rw [hwi_eq]; rcases hmbase with rfl | rfl <;> grind
          have hidx_w : (BitVec.setWidth 64 wi * 4#64).toNat / 4 = wi.toNat :=
            fc_scr_idx_div4 wi (by rw [hwi_eq]; omega)
          have hscr_ge : 16384 ≤ scr1.length := by unfold m8MinCap at hcap; omega
          have hlt_w : wi.toNat < scr1.length := by rw [hwi_eq]; omega
          have h4130 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4130) * 4#64).toNat / 4 =
              4130 := by decide
          have h4131 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4131) * 4#64).toNat / 4 =
              4131 := by decide
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hQ _ _ ?_ ?_ ?_ ?_ (by assumption)
              · omega
              · intro i hi
                subst_vars
                rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
                  List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
                  List.getElem?_set_ne (by
                    change (mbase + (eid >>> 5#32)).toNat ≠ i
                    unfold m8PosMask at hi; omega), hlo1 i hi]
              · intro i hi
                subst_vars
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by
                    change (mbase + (eid >>> 5#32)).toNat ≠ i; omega), hhi1 i hi]
              · subst_vars
                rw [← hwi_nat,
                  List.getElem?_set_ne (by rw [hwi_eq]; omega),
                  List.getElem?_set_ne (by rw [hwi_eq]; omega)]
                change ¬(scr1.set wi.toNat (1#32 <<< ((eid &&& 31#32).toNat % 32)))[wi.toNat]?.getD
                  0#32 = 0#32
                rw [List.getElem?_set_self hlt_w, Option.getD_some]
                exact fc_shl1_ne0 ((eid &&& 31#32).toNat % 32) (Nat.mod_lt _ (by decide))

public theorem fc_triv_unit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {ar scr0 scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat} {triv_unit : BitVec 32}
    (hcap : m8MinCap ≤ scr.length) (hscr_lt : scr.length < 2 ^ 30)
    (htriv_ne : triv_unit ≠ 4294967295#32)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
      (∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) →
      DefK6TrivOk ar scr0 scr' v_var np nn →
      (array (t := i32) scrPtr scr' ⋆ R) m' → Q (2#64, ()) m') :
    wp Γ Q X (fcTrivUnitExpr scrPtr triv_unit) m := by
  obtain ⟨hside, hnp, hnn, heid_lt, hnbin, hall⟩ := htriv htriv_ne
  have heid_mod : (triv_unit &&& 2047#32).toNat = triv_unit.toNat % 2048 := by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hsh11 : (triv_unit >>> (11 : BitVec 32)).toNat = triv_unit.toNat / 2048 := by grind
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32])
        (fun p m1 =>
          ((p.fst = 4002#32 ∧ triv_unit.toNat / 2048 = 0) ∨
            (p.fst = 4066#32 ∧ triv_unit.toNat / 2048 = 1)) ∧ m1 = m)
        (fun _ p m1 ⟨hpm, hm1⟩ => by
          subst hm1; rw [Blocks.get_here]
          have hpm_or : p.fst = 4002#32 ∨ p.fst = 4066#32 :=
            hpm.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
          refine fc_triv_mask_wp hcap hscr_lt hpm_or heid_lt hm
            fun scr' m' hl' hlo' hhi' hnz hm' => hQ scr' m' hl' hlo' hhi' ?_ hm'
          rcases hpm with ⟨hp4, hs0⟩ | ⟨hp4, hs1⟩
          · rw [hp4] at hnz
            refine ⟨fun hpos0 => ?_, fun _ => ?_⟩
            · have hmi : (triv_unit &&& 2047#32).toNat / 32 < 64 := by omega
              exact absurd (hpos0 _ hmi) hnz
            · refine ⟨triv_unit.toNat % 2048, hnp hs0, ?_, ?_⟩
              · rw [ite_eq_left hs0] at hnbin; exact hnbin
              · rw [ite_eq_left hs0, ite_eq_left hs0] at hall; exact hall
          · rw [hp4] at hnz
            have hne0 : triv_unit.toNat / 2048 ≠ 0 := by omega
            refine ⟨fun _ => ?_, fun hneg0 => ?_⟩
            · refine ⟨triv_unit.toNat % 2048, hnn hs1, ?_, ?_⟩
              · rw [ite_eq_right hne0] at hnbin; exact hnbin
              · rw [ite_eq_right hne0, ite_eq_right hne0] at hall; exact hall
            · have hmi : (triv_unit &&& 2047#32).toNat / 32 < 64 := by omega
              exact absurd (hneg0 _ hmi) hnz)
        (fun _ hJ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h0 : triv_unit >>> (11 : BitVec 32) = 0#32 := by assumption
                have h0n : triv_unit.toNat / 2048 = 0 := by
                  rw [← hsh11]; exact congrArg BitVec.toNat h0
                exact ⟨Or.inl ⟨rfl, h0n⟩, rfl⟩
            · ftactic =>
                have hne : triv_unit >>> (11 : BitVec 32) ≠ 0#32 := by assumption
                have h1n : triv_unit.toNat / 2048 = 1 := by
                  rcases hside with h0 | h1
                  · exfalso; apply hne; apply BitVec.eq_of_toNat_eq; rw [hsh11, h0]; rfl
                  · exact h1
                exact ⟨Or.inr ⟨rfl, h1n⟩, rfl⟩)

private theorem fc_scr_set_k {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr0 scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (k : BitVec 32) (a : Arg Val i32) {K : Expr Val Cont [i64]}
    (hlo : 4192 ≤ k.toNat) (hhi : k.toNat < 4224)
    (hcap : m8MinCap ≤ scr0.length) (hlen : scr.length = scr0.length)
    (hpre : ∀ i < 4192, scr[i]? = scr0[i]?) (hpost : ∀ i, 4224 ≤ i → scr[i]? = scr0[i]?)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr0.length →
      (∀ i < 4192, scr'[i]? = scr0[i]?) →
      (∀ i, 4224 ≤ i → scr'[i]? = scr0[i]?) →
      scr'[k.toNat]? = some a.val →
      (∀ i, i ≠ k.toNat → scr'[i]? = scr[i]?) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm (t := i32) k, ())) fun p1 =>
       Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p2.fst, ())) fun p3 =>
       Expr.store (t := i32) a (Arg.var p3.fst) K) m := by
  have hlt : k.toNat < scr.length := by unfold m8MinCap at hcap; omega
  have hidx : (BitVec.setWidth 64 k * 4#64).toNat / 4 = k.toNat :=
    fc_scr_idx_div4 k (by omega)
  cases a with
  | var v =>
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hK (scr.set k.toNat v) _ (by rw [List.length_set, hlen]) ?_ ?_ ?_ ?_ ?_
        · intro i hi; rw [List.getElem?_set_ne (by omega), hpre i hi]
        · intro i hi; rw [List.getElem?_set_ne (by omega), hpost i hi]
        · exact List.getElem?_set_self hlt
        · intro i hne; exact List.getElem?_set_ne (Ne.symm hne)
        · framecalc
  | imm v =>
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hK (scr.set k.toNat v) _ (by rw [List.length_set, hlen]) ?_ ?_ ?_ ?_ ?_
        · intro i hi; rw [List.getElem?_set_ne (by omega), hpre i hi]
        · intro i hi; rw [List.getElem?_set_ne (by omega), hpost i hi]
        · exact List.getElem?_set_self hlt
        · intro i hne; exact List.getElem?_set_ne (Ne.symm hne)
        · framecalc

private theorem fc_scr_set_k_sub1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr0 scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (k nv : BitVec 32) {K : Expr Val Cont [i64]}
    (hlo : 4192 ≤ k.toNat) (hhi : k.toNat < 4224)
    (hcap : m8MinCap ≤ scr0.length) (hlen : scr.length = scr0.length)
    (hpre : ∀ i < 4192, scr[i]? = scr0[i]?) (hpost : ∀ i, 4224 ≤ i → scr[i]? = scr0[i]?)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr0.length →
      (∀ i < 4192, scr'[i]? = scr0[i]?) →
      (∀ i, 4224 ≤ i → scr'[i]? = scr0[i]?) →
      (∀ i, i ≠ k.toNat → scr'[i]? = scr[i]?) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm (t := i32) k, ())) fun p1 =>
       Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p2.fst, ())) fun p3 =>
       Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p4 =>
       Expr.store (t := i32) (Arg.var p4.fst) (Arg.var p3.fst) K) m := by
  have hlt : k.toNat < scr.length := by unfold m8MinCap at hcap; omega
  have hidx : (BitVec.setWidth 64 k * 4#64).toNat / 4 = k.toNat :=
    fc_scr_idx_div4 k (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hK (scr.set k.toNat (nv - 1#32)) _ (by rw [List.length_set, hlen]) ?_ ?_ ?_ ?_
      · intro i hi; rw [List.getElem?_set_ne (by omega), hpre i hi]
      · intro i hi; rw [List.getElem?_set_ne (by omega), hpost i hi]
      · intro i hne; exact List.getElem?_set_ne (Ne.symm hne)
      · framecalc

public theorem fc_scalars_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s mv4 mv2 acap_s nv nc alen n_units tick_lim : BitVec 32}
    {K_after : Expr Val Cont [i64]}
    (hcap : m8MinCap ≤ scr.length)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ i < 4192, scr'[i]? = scr[i]?) →
      (∀ i, 4224 ≤ i → scr'[i]? = scr[i]?) →
      scr'[fkhNv]? = some nv →
      scr'[fkhNc]? = some nc → scr'[fkhOrigNc]? = some nc →
      scr'[fkhLvl]? = some 0#32 → scr'[fkhTrlEnd]? = some 0#32 →
      scr'[fkhIncons]? = some 0xFFFFFFFF#32 →
      scr'[fkhAlen]? = some alen → scr'[fkhAcap]? = some acap_s →
      scr'[fkhNunits]? = some n_units →
      scr'[fkhMaxV]? = some mv_s →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K_after m') :
    wp Γ Q X (fcScalarsExpr scrPtr mv_s mv4 mv2 acap_s nv nc alen n_units tick_lim K_after) m := by
  dsimp only [fcScalarsExpr]
  refine fc_scr_set_k 4192 (Arg.var nv) (by decide) (by decide) hcap rfl
    (fun _ _ => rfl) (fun _ _ => rfl) hm fun s0 m0 hl0 hp0 hq0 hs0 _ hm0 => ?_
  refine fc_scr_set_k 4193 (Arg.var nc) (by decide) (by decide) hcap hl0 hp0 hq0 hm0
    fun s1 m1 hl1 hp1 hq1 hs1 hn1 hm1 => ?_
  refine fc_scr_set_k 4194 (Arg.var nc) (by decide) (by decide) hcap hl1 hp1 hq1 hm1
    fun s2 m2 hl2 hp2 hq2 hs2 hn2 hm2 => ?_
  have h1_2 : s2[4193]? = some nc := by rw [hn2 4193 (by decide)]; exact hs1
  refine fc_scr_set_k 4195 (Arg.imm 0) (by decide) (by decide) hcap hl2 hp2 hq2 hm2
    fun s3 m3 hl3 hp3 hq3 hs3 hn3 hm3 => ?_
  refine fc_scr_set_k 4196 (Arg.imm 0) (by decide) (by decide) hcap hl3 hp3 hq3 hm3
    fun s4 m4 hl4 hp4 hq4 _ hn4 hm4 => ?_
  refine fc_scr_set_k 4197 (Arg.imm 0) (by decide) (by decide) hcap hl4 hp4 hq4 hm4
    fun s5 m5 hl5 hp5 hq5 hs5 hn5 hm5 => ?_
  refine fc_scr_set_k 4198 (Arg.var nv) (by decide) (by decide) hcap hl5 hp5 hq5 hm5
    fun s6 m6 hl6 hp6 hq6 _ hn6 hm6 => ?_
  refine fc_scr_set_k 4199 (Arg.imm 4294967295) (by decide) (by decide) hcap hl6 hp6 hq6 hm6
    fun s7 m7 hl7 hp7 hq7 hs7 hn7 hm7 => ?_
  refine fc_scr_set_k 4200 (Arg.imm 0) (by decide) (by decide) hcap hl7 hp7 hq7 hm7
    fun s8 m8 hl8 hp8 hq8 _ hn8 hm8 => ?_
  refine fc_scr_set_k_sub1 4201 nv (by decide) (by decide) hcap hl8 hp8 hq8 hm8
    fun s9 m9 hl9 hp9 hq9 hn9 hm9 => ?_
  refine fc_scr_set_k_sub1 4202 nv (by decide) (by decide) hcap hl9 hp9 hq9 hm9
    fun s10 m10 hl10 hp10 hq10 hn10 hm10 => ?_
  refine fc_scr_set_k 4203 (Arg.var nv) (by decide) (by decide) hcap hl10 hp10 hq10 hm10
    fun s11 m11 hl11 hp11 hq11 _ hn11 hm11 => ?_
  refine fc_scr_set_k 4204 (Arg.imm 0) (by decide) (by decide) hcap hl11 hp11 hq11 hm11
    fun s12 m12 hl12 hp12 hq12 _ hn12 hm12 => ?_
  refine fc_scr_set_k 4205 (Arg.var tick_lim) (by decide) (by decide) hcap hl12 hp12 hq12 hm12
    fun s13 m13 hl13 hp13 hq13 _ hn13 hm13 => ?_
  refine fc_scr_set_k 4206 (Arg.var alen) (by decide) (by decide) hcap hl13 hp13 hq13 hm13
    fun s14 m14 hl14 hp14 hq14 hs14 hn14 hm14 => ?_
  refine fc_scr_set_k 4207 (Arg.var acap_s) (by decide) (by decide) hcap hl14 hp14 hq14 hm14
    fun s15 m15 hl15 hp15 hq15 hs15 hn15 hm15 => ?_
  refine fc_scr_set_k 4208 (Arg.imm 0) (by decide) (by decide) hcap hl15 hp15 hq15 hm15
    fun s16 m16 hl16 hp16 hq16 _ hn16 hm16 => ?_
  refine fc_scr_set_k 4209 (Arg.imm 0) (by decide) (by decide) hcap hl16 hp16 hq16 hm16
    fun s17 m17 hl17 hp17 hq17 _ hn17 hm17 => ?_
  refine fc_scr_set_k 4210 (Arg.imm 0) (by decide) (by decide) hcap hl17 hp17 hq17 hm17
    fun s18 m18 hl18 hp18 hq18 _ hn18 hm18 => ?_
  refine fc_scr_set_k 4211 (Arg.var n_units) (by decide) (by decide) hcap hl18 hp18 hq18 hm18
    fun s19 m19 hl19 hp19 hq19 hs19 hn19 hm19 => ?_
  refine fc_scr_set_k 4212 (Arg.imm 0) (by decide) (by decide) hcap hl19 hp19 hq19 hm19
    fun s20 m20 hl20 hp20 hq20 _ hn20 hm20 => ?_
  refine fc_scr_set_k 4213 (Arg.imm 0) (by decide) (by decide) hcap hl20 hp20 hq20 hm20
    fun s21 m21 hl21 hp21 hq21 _ hn21 hm21 => ?_
  refine fc_scr_set_k 4214 (Arg.var mv_s) (by decide) (by decide) hcap hl21 hp21 hq21 hm21
    fun s22 m22 hl22 hp22 hq22 hs22 hn22 hm22 => ?_
  refine fc_scr_set_k 4215 (Arg.var mv4) (by decide) (by decide) hcap hl22 hp22 hq22 hm22
    fun s23 m23 hl23 hp23 hq23 _ hn23 hm23 => ?_
  refine fc_scr_set_k 4216 (Arg.var mv2) (by decide) (by decide) hcap hl23 hp23 hq23 hm23
    fun s24 m24 hl24 hp24 hq24 _ hn24 hm24 => ?_
  refine hK s24 m24 hl24 hp24 hq24 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm24
  · rw [show fkhNv = 4192 from rfl, hn24 _ (by decide), hn23 _ (by decide), hn22 _ (by decide),
      hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide), hn18 _ (by decide),
      hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide), hn14 _ (by decide),
      hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide), hn10 _ (by decide),
      hn9 _ (by decide), hn8 _ (by decide), hn7 _ (by decide), hn6 _ (by decide),
      hn5 _ (by decide), hn4 _ (by decide), hn3 _ (by decide), hn2 _ (by decide),
      hn1 _ (by decide)]; exact hs0
  · rw [show fkhNc = 4193 from rfl, hn24 _ (by decide), hn23 _ (by decide), hn22 _ (by decide),
      hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide), hn18 _ (by decide),
      hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide), hn14 _ (by decide),
      hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide), hn10 _ (by decide),
      hn9 _ (by decide), hn8 _ (by decide), hn7 _ (by decide), hn6 _ (by decide),
      hn5 _ (by decide), hn4 _ (by decide), hn3 _ (by decide)]; exact h1_2
  · rw [show fkhOrigNc = 4194 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide),
      hn14 _ (by decide), hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide),
      hn10 _ (by decide), hn9 _ (by decide), hn8 _ (by decide), hn7 _ (by decide),
      hn6 _ (by decide), hn5 _ (by decide), hn4 _ (by decide), hn3 _ (by decide)]; exact hs2
  · rw [show fkhLvl = 4195 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide),
      hn14 _ (by decide), hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide),
      hn10 _ (by decide), hn9 _ (by decide), hn8 _ (by decide), hn7 _ (by decide),
      hn6 _ (by decide), hn5 _ (by decide), hn4 _ (by decide)]; exact hs3
  · rw [show fkhTrlEnd = 4197 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide),
      hn14 _ (by decide), hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide),
      hn10 _ (by decide), hn9 _ (by decide), hn8 _ (by decide), hn7 _ (by decide),
      hn6 _ (by decide)]; exact hs5
  · rw [show fkhIncons = 4199 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide),
      hn14 _ (by decide), hn13 _ (by decide), hn12 _ (by decide), hn11 _ (by decide),
      hn10 _ (by decide), hn9 _ (by decide), hn8 _ (by decide)]; exact hs7
  · rw [show fkhAlen = 4206 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide), hn15 _ (by decide)]; exact hs14
  · rw [show fkhAcap = 4207 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide), hn19 _ (by decide),
      hn18 _ (by decide), hn17 _ (by decide), hn16 _ (by decide)]; exact hs15
  · rw [show fkhNunits = 4211 from rfl, hn24 _ (by decide), hn23 _ (by decide),
      hn22 _ (by decide), hn21 _ (by decide), hn20 _ (by decide)]; exact hs19
  · rw [show fkhMaxV = 4214 from rfl, hn24 _ (by decide), hn23 _ (by decide)]; exact hs22

private theorem fc_init_vars_step {scr1 : List (BitVec 32)} {mv_n pi_n p0 p1 p6 p4 : Nat}
    {v4 : BitVec 32} (hpi : pi_n < mv_n) (hfit : 4224 + 9 * mv_n ≤ scr1.length)
    (hp0 : p0 = 4224 + pi_n) (hp1 : p1 = 4224 + mv_n + pi_n)
    (hp6 : p6 = 4224 + 6 * mv_n + pi_n) (hp4 : p4 = 4224 + 4 * mv_n + pi_n)
    (hvr1 : ∀ u < pi_n,
      scr1[4224 + u]?.getD 0#32 = 0#32 ∧
      scr1[4224 + mv_n + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr1[4224 + 6 * mv_n + u]?.getD 0#32 = 0#32) :
    let scr2 := (((scr1.set p0 0#32).set p1 4294967295#32).set p6 0#32).set p4 v4
    ∀ u < pi_n + 1,
      scr2[4224 + u]?.getD 0#32 = 0#32 ∧
      scr2[4224 + mv_n + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr2[4224 + 6 * mv_n + u]?.getD 0#32 = 0#32 := by
  subst hp0 hp1 hp6 hp4
  dsimp only; intro u hu
  by_cases hup : u < pi_n
  · repeat rw [List.getElem?_set_ne (by omega)]
    exact hvr1 u hup
  · have heq : u = pi_n := by omega
    subst heq
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp; omega), Option.getD_some]
    · rw [List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp; omega), Option.getD_some]

public theorem fc_init_vars_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s nv o_rsn o_qprev o_qnext o_qst o_flags : BitVec 32}
    {K_after : Expr Val Cont [i64]}
    (hmv_hi : mv_s.toNat ≤ 8192) (hfit : 4224 + 9 * mv_s.toNat ≤ scr.length)
    (hnv : nv.toNat ≤ mv_s.toNat)
    (ho1 : o_rsn = 4224#32 + mv_s) (ho2 : o_qprev = 4224#32 + 2#32 * mv_s)
    (ho3 : o_qnext = 4224#32 + 3#32 * mv_s) (ho4 : o_qst = 4224#32 + 4#32 * mv_s)
    (ho6 : o_flags = 4224#32 + 6#32 * mv_s)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ idx < scr.length, (idx < 4224 ∨ 4224 + 9 * mv_s.toNat ≤ idx) →
        scr'[idx]? = scr[idx]?) →
      (∀ u < nv.toNat,
        scr'[4224 + u]?.getD 0#32 = 0#32 ∧
        scr'[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr'[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K_after m') :
    wp Γ Q X (fcInitVarsExpr scrPtr nv o_rsn o_qprev o_qnext o_qst o_flags K_after) m := by
  have h1 : o_rsn.toNat = 4224 + mv_s.toNat := by grind
  have h2 : o_qprev.toNat = 4224 + 2 * mv_s.toNat := by
    rw [ho2]; exact fc_off_mul hmv_hi (by decide)
  have h3 : o_qnext.toNat = 4224 + 3 * mv_s.toNat := by
    rw [ho3]; exact fc_off_mul hmv_hi (by decide)
  have h4 : o_qst.toNat = 4224 + 4 * mv_s.toNat := by
    rw [ho4]; exact fc_off_mul hmv_hi (by decide)
  have h6 : o_flags.toNat = 4224 + 6 * mv_s.toNat := by
    rw [ho6]; exact fc_off_mul hmv_hi (by decide)
  clear ho1 ho2 ho3 ho4 ho6
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ scr1 : List (BitVec 32),
      p.1.toNat ≤ nv.toNat ∧ scr1.length = scr.length ∧
      (∀ idx < scr.length, (idx < 4224 ∨ 4224 + 9 * mv_s.toNat ≤ idx) →
        scr1[idx]? = scr[idx]?) ∧
      (∀ u < p.1.toNat,
        scr1[4224 + u]?.getD 0#32 = 0#32 ∧
        scr1[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => nv.toNat - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr, Nat.zero_le _, rfl, fun _ _ _ => rfl,
        fun _ hu => absurd hu (Nat.not_lt_zero _), hm⟩
  · intro J p m1 ⟨scr1, hp_le, hlen1, hag1, hvr1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.fst.toNat < nv.toNat := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by omega)
          have ha0 : (4224#32 + p.fst).toNat = 4224 + p.fst.toNat := by grind
          have ha1 : (o_rsn + p.fst).toNat = 4224 + mv_s.toNat + p.fst.toNat := by grind
          have ha6 : (o_flags + p.fst).toNat = 4224 + 6 * mv_s.toNat + p.fst.toNat := by grind
          have ha4 : (o_qst + p.fst).toNat = 4224 + 4 * mv_s.toNat + p.fst.toNat := by grind
          have ha2 : (o_qprev + p.fst).toNat = 4224 + 2 * mv_s.toNat + p.fst.toNat := by grind
          have ha3 : (o_qnext + p.fst).toNat = 4224 + 3 * mv_s.toNat + p.fst.toNat := by grind
          let VarInv : Mem 64 → Prop := fun m_a => ∃ scr_a : List (BitVec 32),
            scr_a.length = scr.length ∧
            (∀ idx < scr.length, (idx < 4224 ∨ 4224 + 9 * mv_s.toNat ≤ idx) →
              scr_a[idx]? = scr[idx]?) ∧
            (∀ u < p.fst.toNat + 1,
              scr_a[4224 + u]?.getD 0#32 = 0#32 ∧
              scr_a[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
              scr_a[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32) ∧
            (array (t := i32) scrPtr scr_a ⋆ R) m_a
          refine wp_join_group (ts := [i32]) (fun _ => VarInv)
            (fun _ pv m_a ⟨scr_a, hla, haga, hvra, hm_a⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i32]) (fun _ => VarInv)
                    (fun _ pn m_b ⟨scr_b, hlb, hagb, hvrb, hm_b⟩ => by
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            change nv.toNat - (p.fst + 1#32).toNat < nv.toNat - p.fst.toNat
                            rw [hp1]; omega
                        · ftactic =>
                            refine ⟨_, ?_, ?_, ?_, ?_, by assumption⟩
                            · change (p.fst + 1#32).toNat ≤ nv.toNat; rw [hp1]; omega
                            · omega
                            · intro idx hix hbd
                              subst_vars
                              rw [List.getElem?_set_ne (by omega), hagb idx hix hbd]
                            · intro u hu; subst_vars
                              change u < (p.fst + 1#32).toNat at hu; rw [hp1] at hu
                              rw [List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega)]
                              exact hvrb u hu)
                    (fun _ hJ2 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨_, ?_, ?_, ?_, by assumption⟩
                            · omega
                            · intro idx hix hbd
                              subst_vars; rw [List.getElem?_set_ne (by omega), haga idx hix hbd]
                            · intro u hu; subst_vars
                              rw [List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega)]
                              exact hvra u hu
                        · ftactic =>
                            refine ⟨_, ?_, ?_, ?_, by assumption⟩
                            · omega
                            · intro idx hix hbd
                              subst_vars; rw [List.getElem?_set_ne (by omega), haga idx hix hbd]
                            · intro u hu; subst_vars
                              rw [List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega),
                                List.getElem?_set_ne (by omega)]
                              exact hvra u hu))
            (fun _ hJ1 => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨_, ?_, ?_, ?_, by assumption⟩
                    · omega
                    · intro idx hix hbd
                      subst_vars
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        hag1 idx hix hbd]
                    · subst_vars
                      exact fc_init_vars_step (by omega) (by omega) ha0 ha1 ha6 ha4 hvr1
                · ftactic =>
                    refine ⟨_, ?_, ?_, ?_, by assumption⟩
                    · omega
                    · intro idx hix hbd
                      subst_vars
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        hag1 idx hix hbd]
                    · subst_vars
                      exact fc_init_vars_step (by omega) (by omega) ha0 ha1 ha6 ha4 hvr1)
      · ftactic =>
          have hpeq : p.fst.toNat = nv.toNat := by omega
          rw [hpeq] at hvr1
          exact hK scr1 m1 hlen1 hag1 hvr1 hm1

public theorem fc_init_lits_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s nv o_vals o_whead o_wtail : BitVec 32} {K_after : Expr Val Cont [i64]}
    (hmv_hi : mv_s.toNat ≤ 8192) (hfit : 4224 + 47 * mv_s.toNat ≤ scr.length)
    (hscr_lt : scr.length < 2 ^ 30) (hnv : nv.toNat ≤ mv_s.toNat)
    (ho9 : o_vals = 4224#32 + 9#32 * mv_s) (ho11 : o_whead = 4224#32 + 11#32 * mv_s)
    (ho45 : o_wtail = 4224#32 + 45#32 * mv_s)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ idx < scr.length,
        (idx < 4224 + 9 * mv_s.toNat ∨
          (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr'[idx]? = scr[idx]?) →
      (∀ l < 2 * nv.toNat,
        scr'[4224 + 9 * mv_s.toNat + l]?.getD 0#32 = 0#32 ∧
        scr'[4224 + 11 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr'[4224 + 45 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K_after m') :
    wp Γ Q X (fcInitLitsExpr scrPtr nv o_vals o_whead o_wtail K_after) m := by
  have h9 : o_vals.toNat = 4224 + 9 * mv_s.toNat := by
    rw [ho9]; exact fc_off_mul hmv_hi (by decide)
  have h11 : o_whead.toNat = 4224 + 11 * mv_s.toNat := by
    rw [ho11]; exact fc_off_mul hmv_hi (by decide)
  have h45 : o_wtail.toNat = 4224 + 45 * mv_s.toNat := by
    rw [ho45]; exact fc_off_mul hmv_hi (by decide)
  clear ho9 ho11 ho45
  have hnv2 : (nv <<< (1 : BitVec 32)).toNat = 2 * nv.toNat := by
    have := fc_shl_bv32 (k := 1) (x := nv) (by decide) (by omega)
    simpa [Nat.mul_comm] using this
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ scr1 : List (BitVec 32),
      p.1.toNat ≤ 2 * nv.toNat ∧ scr1.length = scr.length ∧
      (∀ idx < scr.length,
        (idx < 4224 + 9 * mv_s.toNat ∨
          (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr1[idx]? = scr[idx]?) ∧
      (∀ l < p.1.toNat,
        scr1[4224 + 9 * mv_s.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => 2 * nv.toNat - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr, Nat.zero_le _, rfl, fun _ _ _ => rfl,
        fun _ hl => absurd hl (Nat.not_lt_zero _), hm⟩
  · intro J p m1 ⟨scr1, hp_le, hlen1, hag1, hlt1, hm1⟩ hcont
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt_sh : p.fst.toNat < (nv <<< (1 : BitVec 32)).toNat := by assumption
          have hp_lt : p.fst.toNat < 2 * nv.toNat := by rw [hnv2] at hp_lt_sh; exact hp_lt_sh
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by omega)
          change 2 * nv.toNat - (p.fst + 1#32).toNat < 2 * nv.toNat - p.fst.toNat
          rw [hp1]; omega
      · ftactic =>
          have hp_lt_sh : p.fst.toNat < (nv <<< (1 : BitVec 32)).toNat := by assumption
          have hp_lt : p.fst.toNat < 2 * nv.toNat := by rw [hnv2] at hp_lt_sh; exact hp_lt_sh
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by omega)
          have ha9 : (o_vals + p.fst).toNat = 4224 + 9 * mv_s.toNat + p.fst.toNat := by grind
          have ha11 : (o_whead + p.fst).toNat = 4224 + 11 * mv_s.toNat + p.fst.toNat := by grind
          have ha45 : (o_wtail + p.fst).toNat = 4224 + 45 * mv_s.toNat + p.fst.toNat := by grind
          refine ⟨_, ?_, ?_, ?_, ?_, by assumption⟩
          · change (p.fst + 1#32).toNat ≤ 2 * nv.toNat; rw [hp1]; omega
          · omega
          · intro idx hix hbd
            subst_vars
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), hag1 idx hix hbd]
          · intro l hl; subst_vars
            change l < (p.fst + 1#32).toNat at hl; rw [hp1] at hl
            by_cases hlp : l < p.fst.toNat
            · repeat rw [List.getElem?_set_ne (by omega)]
              exact hlt1 l hlp
            · have heq : l = p.fst.toNat := by omega
              subst heq
              refine ⟨?_, ?_, ?_⟩
              · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                  ← ha9, List.getElem?_set_self (by omega), Option.getD_some]
              · rw [List.getElem?_set_ne (by omega), ← ha11,
                  List.getElem?_set_self (by simp; omega), Option.getD_some]
              · rw [← ha45, List.getElem?_set_self (by simp; omega), Option.getD_some]
      · ftactic =>
          have hge_sh : ¬ p.fst.toNat < (nv <<< (1 : BitVec 32)).toNat := by assumption
          have hpeq : p.fst.toNat = 2 * nv.toNat := by omega
          rw [hpeq] at hlt1
          exact hK scr1 m1 hlen1 hag1 hlt1 hm1

end LeanQbe.T.Examples.Kissat.Proofs.Definition
