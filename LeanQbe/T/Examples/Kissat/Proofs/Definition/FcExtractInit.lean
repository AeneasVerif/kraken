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
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Init Helpers for `kissat_def_kitten_extract_and_solve`
(`Proofs.Definition.FcExtractInit`)

Witness-free `FC.Head` WP proofs for the post-extraction initialization phases of
`kissat_def_kitten_extract_and_solve`:
1. `fc_tmk_clear_wp`: clears `tarjan_mark[wsort[0..nv)]`.
2. `fc_triv_unit_wp`: trivial-unit mask clear/set (`4002..4131`) returning `true`.
3. `fc_scalars_wp`: writes the `25` K6 header slots (`4192..4216`).
4. `fc_init_vars_wp`: initializes K6 variable arrays (`4224..4224+9*mv`).
5. `fc_init_lits_wp`: initializes K6 literal watch arrays (`4224+9*mv..4224+29*mv`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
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

/-! ## 2. Pure Bounds & `FC.Head` Micro-Kit -/

private theorem fc_bv32_add {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fc_bv32_lshr (x : BitVec 32) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem fc_blk_lt {b m k1 k2 d u1 u2 : Nat} (hk : k1 + d ≤ k2) (hu1 : u1 < d * m) :
    b + k1 * m + u1 < b + k2 * m + u2 := by
  have h1 : k1 * m + u1 < (k1 + d) * m := by rw [Nat.add_mul]; exact Nat.add_lt_add_left hu1 _
  exact Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left h1 b)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right m hk) b) (Nat.le_add_right _ u2))
private theorem fc_blk_lt0 {b m k1 k2 d u1 : Nat} (hk : k1 + d ≤ k2) (hu1 : u1 < d * m) :
    b + k1 * m + u1 < b + k2 * m := by
  simpa only [Nat.add_zero] using fc_blk_lt (b := b) (u2 := 0) hk hu1
private theorem fc_blk0_lt {b m k2 u1 u2 : Nat} (hk : 1 ≤ k2) (hu1 : u1 < m) :
    b + u1 < b + k2 * m + u2 := by
  simpa only [Nat.zero_mul, Nat.add_zero] using
    fc_blk_lt (b := b) (k1 := 0) (k2 := k2) (d := 1) (u1 := u1) (u2 := u2) hk (by simpa using hu1)
private theorem fc_blk1_lt {b m k2 u1 u2 : Nat} (hk : 2 ≤ k2) (hu1 : u1 < m) :
    b + m + u1 < b + k2 * m + u2 := by
  simpa only [Nat.one_mul] using
    fc_blk_lt (b := b) (k1 := 1) (k2 := k2) (d := 1) (u1 := u1) (u2 := u2) hk (by simpa using hu1)
private theorem fc_blk0_lt1 {b m u1 u2 : Nat} (hu1 : u1 < m) : b + u1 < b + m + u2 := by
  simpa only [Nat.one_mul] using fc_blk0_lt (b := b) (k2 := 1) (u2 := u2) (by decide) hu1
private theorem set_ne_lt {s : List (BitVec 32)} {i j : Nat} {v : BitVec 32} (h : i < j) :
    (s.set i v)[j]? = s[j]? := List.getElem?_set_ne (Nat.ne_of_lt h)
private theorem set_ne_gt {s : List (BitVec 32)} {i j : Nat} {v : BitVec 32} (h : j < i) :
    (s.set i v)[j]? = s[j]? := List.getElem?_set_ne (Nat.ne_of_gt h)
private theorem fc_pres_out {scr scr1 : List (BitVec 32)} {lo hi p : Nat} {v : BitVec 32}
    (hlo : lo ≤ p) (hhi : p < hi)
    (hag : ∀ idx < scr.length, (idx < lo ∨ hi ≤ idx) → scr1[idx]? = scr[idx]?) :
    ∀ idx < scr.length, (idx < lo ∨ hi ≤ idx) → (scr1.set p v)[idx]? = scr[idx]? :=
  fun idx hix hbd => by
    rw [List.getElem?_set_ne (hbd.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hlo))
      (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h))), hag idx hix hbd]
private theorem fc_addr4_zext (b : BitVec 64) (x : BitVec 32) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * x.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (x.setWidth 64 * 4#64).toNat = (BitVec.ofNat 64 (4 * x.toNat)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem fc_addr_add {base : BitVec 64} {oa ia : Arg Val i32} {off idx : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs} (ho : oa.val = off) (hi : ia.val = idx)
    (hk : wp Γ Q X (k (base + (off + idx).setWidth 64 * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (oa, ia, ())) fun p0 =>
      .let_ (Op.mk (.zext 32 64) (.var p0.1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) k) m :=
  head_wp_add ho hi <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private theorem fc_load32_zext {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {ia : Arg Val i32} {idx : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hi : ia.val = idx) (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (ia, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (fc_addr4_zext base idx ▸ loadVal_array (t := i32) (by decide) hlt hm) hk
private theorem fc_store32_at {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {va : Arg Val i32} {idx val : BitVec 32} {n : Nat} {K : Expr Val Cont rs}
    (hv : va.val = val) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hK : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X (.store (t := i32) va (.var (base + idx.setWidth 64 * 4#64)) K) m :=
  head_wp_store hv rfl
    (fc_addr4_zext base idx ▸ store_array (t := i32) val (by decide) (hn ▸ hlt) hm)
    fun m' hm' => hK m' (hn ▸ hm')
private theorem fc_store32_zext {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {ia va : Arg Val i32} {idx val : BitVec 32} {n : Nat} {K : Expr Val Cont rs}
    (hi : ia.val = idx) (hv : va.val = val) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hK : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (ia, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 =>
      .store (t := i32) va (.var p3.1) K) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    fc_store32_at hv hn hlt hm hK
private theorem fc_store32_add {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {oa ia va : Arg Val i32} {off idx val : BitVec 32} {n : Nat} {K : Expr Val Cont rs}
    (ho : oa.val = off) (hi : ia.val = idx) (hv : va.val = val) (hn : (off + idx).toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hK : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X (.let_ (Op.mk (.add i32) (oa, ia, ())) fun p0 =>
      .let_ (Op.mk (.zext 32 64) (.var p0.1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 =>
      .store (t := i32) va (.var p3.1) K) m :=
  fc_addr_add ho hi <| fc_store32_at hv hn hlt hm hK
end Kit

/-! ## 3. Sub-Phase WP Lemmas -/

public theorem fc_scr_idx_div4 (x : BitVec 32) (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat]; exact Nat.lt_trans hx (by decide)), fc_zext32_toNat]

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
  have _ := htmk_lt
  refine wp_while_state1 (α := BitVec 32) id (fun k => nv.toNat - k.toNat)
    (fun k m1 => ∃ tmk1 : List (BitVec 32), k.toNat ≤ nv.toNat ∧ tmk1.length = tmk.length ∧
      FcTmkClearInv k.toNat nv.toNat cur_vars exp tmk1 ∧
      (array (t := i32) expPtr exp ⋆ array (t := i32) tmkPtr tmk1 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 m
      ⟨tmk, Nat.zero_le _, rfl, fc_tmkClear_init hreg, hm⟩))
    fun _ k m1 ⟨tmk1, hk_le, htmk1_len, hclr1, hm1⟩ hcont => ?_
  rw [Blocks.get_here]
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => ?_) (fun hf => ?_)
  · have hk_lt : k.toNat < nv.toNat := of_decide_eq_true ht
    have hnv_le : nv.toNat ≤ exp.length := Nat.le_trans hreg.1 hexp_ge
    have hw_lt : k.toNat < exp.length := Nat.lt_of_lt_of_le hk_lt hnv_le
    have hreg_k := hclr1.2.1 k.toNat (Nat.le_refl _) hk_lt
    rw [List.getElem?_eq_getElem hw_lt, Option.getD_some] at hreg_k
    have ht_lt : exp[k.toNat].toNat < tmk1.length :=
      htmk1_len.symm ▸ Nat.lt_of_lt_of_le hreg_k.1 htmk_ge
    have hk1 := fc_add1_toNat hk_lt (Nat.lt_of_le_of_lt hnv_le (Nat.lt_trans hexp_lt (by decide)))
    refine fc_load32_zext rfl hw_lt (by rw [sep_assoc] at hm1; exact hm1) ?_
    have hm1' : (array (t := i32) tmkPtr tmk1 ⋆ (array (t := i32) expPtr exp ⋆ R)) m1 := by
      rw [sep_comm (array (t := i32) expPtr exp), sep_assoc] at hm1; exact hm1
    refine fc_store32_zext (val := 0#32) rfl rfl rfl ht_lt hm1' fun m2 hm2 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hcont (k + 1#32) m2
        (by rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
        ⟨tmk1.set exp[k.toNat].toNat 0#32, hk1.symm ▸ Nat.succ_le_of_lt hk_lt,
          by rw [List.length_set, htmk1_len],
          hk1.symm ▸ fc_tmkClear_step hclr1 hk_lt hw_lt (htmk1_len.symm ▸ htmk_ge),
          by rw [← sep_assoc, sep_comm (array (t := i32) tmkPtr _)] at hm2; exact hm2⟩)
  · have hk_eq := Nat.le_antisymm hk_le (Nat.le_of_not_lt (of_decide_eq_false hf))
    exact hK tmk1 m1 htmk1_len (fc_tmkClear_done (hk_eq ▸ hclr1)) hm1

private theorem fc_shl1_ne0 (s : Nat) (hs : s < 32) : (1#32 <<< s) ≠ 0#32 := fun h => by
  have h1 := congrArg (fun x : BitVec 32 => x.getLsbD s) h; simp [hs] at h1

private theorem fc_triv_mask_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {eid mbase : BitVec 32} (hcap : m8MinCap ≤ scr.length) (hscr_lt : scr.length < 2 ^ 30)
    (hmbase : mbase = 4002#32 ∨ mbase = 4066#32) (heid : eid.toNat < 2001)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64), scr'.length = scr.length →
      (∀ i < m8PosMask, scr'[i]? = scr[i]?) → (∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) →
      scr'[mbase.toNat + eid.toNat / 32]?.getD 0#32 ≠ 0#32 →
      (array (t := i32) scrPtr scr' ⋆ R) m' → Q (2#64, ()) m') :
    wp Γ Q X (fcTrivMaskBody scrPtr eid mbase) m := by
  have _ := hscr_lt; have hcap_n : 16384 ≤ scr.length := hcap
  refine wp_while_state1 (α := BitVec 32) id (fun pk => 128 - pk.toNat)
    (fun pk m1 => ∃ scr1 : List (BitVec 32), pk.toNat ≤ 128 ∧ scr1.length = scr.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr[i]?) ∧ (∀ i, 4132 ≤ i → scr1[i]? = scr[i]?) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 m
      ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ => rfl, hm⟩))
    fun _ pk m1 ⟨scr1, hp_le, hlen1, hlo1, hhi1, hm1⟩ hcont => ?_
  rw [Blocks.get_here]
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => ?_) (fun _ => ?_)
  · have hp_lt : pk.toNat < 128 := of_decide_eq_true ht
    have hp1 := fc_add1_toNat hp_lt (by decide)
    have ha_lt : 4002 + pk.toNat < 4130 := Nat.add_lt_add_left hp_lt 4002
    have ha_bv : (4002#32 + pk).toNat = 4002 + pk.toNat :=
      fc_bv32_add (Nat.lt_trans ha_lt (by decide))
    have hlt := hlen1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans ha_lt (by decide)) hcap_n
    refine fc_store32_add (val := 0#32) rfl rfl rfl ha_bv hlt hm1 fun m2 hm2 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hcont (pk + 1#32) m2
        (by rw [hp1]; exact Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
        ⟨scr1.set (4002 + pk.toNat) 0#32, hp1.symm ▸ Nat.succ_le_of_lt hp_lt,
          by rw [List.length_set, hlen1],
          fun i hi => by
            rw [set_ne_gt (Nat.lt_of_lt_of_le (show i < 4002 from hi) (Nat.le_add_right _ _)),
              hlo1 i hi],
          fun i hi => by
            rw [set_ne_lt (Nat.lt_of_lt_of_le ha_lt (Nat.le_trans (by decide) hi)), hhi1 i hi],
          hm2⟩)
  · obtain ⟨hm_lo, hm_hi⟩ := fc_mask_widx hmbase heid
    have hsh5 := fc_bv32_lshr eid 5
    have hdiv_lt : eid.toNat / 32 < 64 := Nat.div_lt_of_lt_mul (Nat.lt_trans heid (by decide))
    have hwi_nat : (mbase + (eid >>> 5)).toNat = mbase.toNat + eid.toNat / 32 := by
      rw [fc_bv32_add ?_, hsh5]; rw [hsh5]
      rcases hmbase with rfl | rfl <;>
        exact Nat.lt_trans (Nat.add_lt_add_left hdiv_lt _) (by decide)
    have hwi_lo : 4002 ≤ (mbase + (eid >>> 5)).toNat := hm_lo
    have hwi_hi : (mbase + (eid >>> 5)).toNat < 4130 := hm_hi
    have hlt_w : (mbase + (eid >>> 5)).toNat < scr1.length :=
      hlen1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hwi_hi (by decide)) hcap_n
    let wi := mbase + (eid >>> 5); let maskv := 1#32 <<< ((eid &&& 31#32).toNat % 32)
    refine head_wp_lshr_imm (va := eid) (c := 5) rfl rfl <|
      fc_addr_add (off := mbase) (idx := eid >>> 5) rfl rfl <|
      head_wp_and (va := eid) (vb := 31#32) rfl rfl <|
      head_wp_shl (va := 1#32) (vb := eid &&& 31#32) rfl rfl <|
      fc_store32_at (val := maskv) rfl rfl hlt_w hm1 fun m2 hm2 =>
      fc_store32_zext (idx := 4130#32) (val := 1#32) (n := 4130) rfl rfl rfl
        (by rw [List.length_set, hlen1]; exact Nat.lt_of_lt_of_le (by decide) hcap_n) hm2
      fun m3 hm3 => fc_store32_zext (idx := 4131#32) (val := 1#32) (n := 4131) rfl rfl rfl
        (by rw [List.length_set, List.length_set, hlen1]
            exact Nat.lt_of_lt_of_le (by decide) hcap_n)
        hm3 fun m4 hm4 => head_wp_ret rfl <|
        hQ _ m4 (by rw [List.length_set, List.length_set, List.length_set, hlen1]) ?_ ?_ ?_ hm4
    · intro i hi; have hi4 : i < 4002 := hi
      rw [set_ne_gt (Nat.lt_trans hi4 (by decide)), set_ne_gt (Nat.lt_trans hi4 (by decide)),
        set_ne_gt (Nat.lt_of_lt_of_le hi4 hwi_lo), hlo1 i hi]
    · intro i hi
      rw [set_ne_lt (Nat.lt_of_lt_of_le (by decide) hi),
        set_ne_lt (Nat.lt_of_lt_of_le (by decide) hi),
        set_ne_lt (Nat.lt_of_lt_of_le hwi_hi (Nat.le_trans (by decide) hi)), hhi1 i hi]
    · rw [← hwi_nat, set_ne_gt (Nat.lt_trans hwi_hi (by decide)), set_ne_gt hwi_hi,
        List.getElem?_set_self hlt_w, Option.getD_some]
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
  have hsh11 := fc_bv32_lshr triv_unit 11
  refine head_wp_and (va := triv_unit) (vb := 2047#32) rfl rfl <| wp_join_group (ts := [i32])
    (fun p m1 => ((p.fst = 4002#32 ∧ triv_unit.toNat / 2048 = 0) ∨
      (p.fst = 4066#32 ∧ triv_unit.toNat / 2048 = 1)) ∧ m1 = m)
    (fun _ p m1 ⟨hpm, hm1⟩ => by
      subst hm1; rw [Blocks.get_here]
      have hmi : (triv_unit &&& 2047#32).toNat / 32 < 64 :=
        Nat.div_lt_of_lt_mul (Nat.lt_trans heid_lt (by decide))
      refine fc_triv_mask_wp hcap hscr_lt
        (hpm.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) heid_lt hm
        fun scr' m' hl' hlo' hhi' hnz hm' => hQ scr' m' hl' hlo' hhi' ?_ hm'
      rcases hpm with ⟨hp4, hs0⟩ | ⟨hp4, hs1⟩
      · rw [hp4] at hnz
        rw [ite_eq_left hs0] at hnbin; rw [ite_eq_left hs0, ite_eq_left hs0] at hall
        exact ⟨fun h0 => absurd (h0 _ hmi) hnz, fun _ => ⟨_, hnp hs0, hnbin, hall⟩⟩
      · rw [hp4] at hnz; have hne0 : triv_unit.toNat / 2048 ≠ 0 := by rw [hs1]; decide
        rw [ite_eq_right hne0] at hnbin; rw [ite_eq_right hne0, ite_eq_right hne0] at hall
        exact ⟨fun _ => ⟨_, hnn hs1, hnbin, hall⟩, fun h0 => absurd (h0 _ hmi) hnz⟩)
    (fun _ hJ => head_wp_lshr_imm (va := triv_unit) (c := 11) rfl rfl <|
      head_wp_cmp_eq (va := triv_unit >>> 11) (vb := 0#32) rfl rfl <| head_wp_jnz rfl
        (fun ht => head_wp_jump rfl rfl <| hJ _ m
          ⟨Or.inl ⟨rfl, hsh11.symm.trans (congrArg BitVec.toNat (beq_iff_eq.mp ht))⟩, rfl⟩)
        (fun hf => head_wp_jump rfl rfl <| hJ _ m ⟨Or.inr ⟨rfl,
          hside.elim (fun h0 => absurd (BitVec.eq_of_toNat_eq (by rw [hsh11, h0]; rfl))
            (beq_eq_false_iff_ne.mp hf)) id⟩, rfl⟩))

private def ScrHdr (scr0 scr : List (BitVec 32)) : Prop :=
  m8MinCap ≤ scr0.length ∧ scr.length = scr0.length ∧ ∀ i, 4224 ≤ i → scr[i]? = scr0[i]?

private theorem fc_scr_set_k {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr0 scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (k : BitVec 32) (a : Arg Val i32) {K : Expr Val Cont [i64]}
    (hhi : k.toNat < 4224) (hh : ScrHdr scr0 scr) (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64), ScrHdr scr0 scr' →
      scr'[k.toNat]? = some a.val → (∀ i < k.toNat, scr'[i]? = scr[i]?) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.imm (t := i32) k, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var scrPtr, .var p2.fst, ())) fun p3 =>
      .store (t := i32) a (.var p3.fst) K) m := by
  have hlt := hh.2.1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hhi (by decide)) hh.1
  exact fc_store32_zext rfl rfl rfl hlt hm fun m' hm' => hK (scr.set k.toNat a.val) m'
    ⟨hh.1, by rw [List.length_set, hh.2.1],
      fun i hi => by rw [set_ne_lt (Nat.lt_of_lt_of_le hhi hi), hh.2.2 i hi]⟩
    (List.getElem?_set_self hlt) (fun _ hi => set_ne_gt hi) hm'

private theorem fc_scr_set_k_sub1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr0 scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (k nv : BitVec 32) {K : Expr Val Cont [i64]}
    (hhi : k.toNat < 4224) (hh : ScrHdr scr0 scr) (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hK : ∀ (scr' : List (BitVec 32)) (m' : Mem 64), ScrHdr scr0 scr' →
      (∀ i < k.toNat, scr'[i]? = scr[i]?) →
      (array (t := i32) scrPtr scr' ⋆ R) m' → wp Γ Q X K m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.imm (t := i32) k, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var scrPtr, .var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.sub i32) (.var nv, .imm 1, ())) fun p4 =>
      .store (t := i32) (.var p4.fst) (.var p3.fst) K) m := by
  have hlt := hh.2.1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hhi (by decide)) hh.1
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_sub rfl rfl <| fc_store32_at rfl rfl hlt hm fun m' hm' =>
      hK (scr.set k.toNat (nv - 1#32)) m'
        ⟨hh.1, by rw [List.length_set, hh.2.1],
          fun i hi => by rw [set_ne_lt (Nat.lt_of_lt_of_le hhi hi), hh.2.2 i hi]⟩
        (fun _ hi => set_ne_gt hi) hm'

private theorem fc_pre {s1 s2 s3 : List (BitVec 32)} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h1 : ∀ i < k2, s3[i]? = s2[i]?) (h2 : ∀ i < k1, s2[i]? = s1[i]?) :
    ∀ i < k1, s3[i]? = s1[i]? := fun i hi => (h1 i (Nat.lt_of_lt_of_le hi hle)).trans (h2 i hi)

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
  refine fc_scr_set_k 4192 (.var nv) (by decide) ⟨hcap, rfl, fun _ _ => rfl⟩ hm
    fun _ _ h0 hs0 hn0 hm0 =>
    fc_scr_set_k 4193 (.var nc) (by decide) h0 hm0 fun _ _ h1 hs1 hn1 hm1 =>
    fc_scr_set_k 4194 (.var nc) (by decide) h1 hm1 fun _ _ h2 hs2 hn2 hm2 =>
    fc_scr_set_k 4195 (.imm 0) (by decide) h2 hm2 fun _ _ h3 hs3 hn3 hm3 =>
    fc_scr_set_k 4196 (.imm 0) (by decide) h3 hm3 fun _ _ h4 _ hn4 hm4 =>
    fc_scr_set_k 4197 (.imm 0) (by decide) h4 hm4 fun _ _ h5 hs5 hn5 hm5 =>
    fc_scr_set_k 4198 (.var nv) (by decide) h5 hm5 fun _ _ h6 _ hn6 hm6 =>
    fc_scr_set_k 4199 (.imm 4294967295) (by decide) h6 hm6 fun _ _ h7 hs7 hn7 hm7 =>
    fc_scr_set_k 4200 (.imm 0) (by decide) h7 hm7 fun _ _ h8 _ hn8 hm8 =>
    fc_scr_set_k_sub1 4201 nv (by decide) h8 hm8 fun _ _ h9 hn9 hm9 =>
    fc_scr_set_k_sub1 4202 nv (by decide) h9 hm9 fun _ _ h10 hn10 hm10 =>
    fc_scr_set_k 4203 (.var nv) (by decide) h10 hm10 fun _ _ h11 _ hn11 hm11 =>
    fc_scr_set_k 4204 (.imm 0) (by decide) h11 hm11 fun _ _ h12 _ hn12 hm12 =>
    fc_scr_set_k 4205 (.var tick_lim) (by decide) h12 hm12 fun _ _ h13 _ hn13 hm13 =>
    fc_scr_set_k 4206 (.var alen) (by decide) h13 hm13 fun _ _ h14 hs14 hn14 hm14 =>
    fc_scr_set_k 4207 (.var acap_s) (by decide) h14 hm14 fun _ _ h15 hs15 hn15 hm15 =>
    fc_scr_set_k 4208 (.imm 0) (by decide) h15 hm15 fun _ _ h16 _ hn16 hm16 =>
    fc_scr_set_k 4209 (.imm 0) (by decide) h16 hm16 fun _ _ h17 _ hn17 hm17 =>
    fc_scr_set_k 4210 (.imm 0) (by decide) h17 hm17 fun _ _ h18 _ hn18 hm18 =>
    fc_scr_set_k 4211 (.var n_units) (by decide) h18 hm18 fun _ _ h19 hs19 hn19 hm19 =>
    fc_scr_set_k 4212 (.imm 0) (by decide) h19 hm19 fun _ _ h20 _ hn20 hm20 =>
    fc_scr_set_k 4213 (.imm 0) (by decide) h20 hm20 fun _ _ h21 _ hn21 hm21 =>
    fc_scr_set_k 4214 (.var mv_s) (by decide) h21 hm21 fun _ _ h22 hs22 hn22 hm22 =>
    fc_scr_set_k 4215 (.var mv4) (by decide) h22 hm22 fun _ _ h23 _ hn23 hm23 =>
    fc_scr_set_k 4216 (.var mv2) (by decide) h23 hm23 fun s24 m24 h24 _ hn24 hm24 => ?_
  have p22 := fc_pre (by decide) hn24 hn23
  have p19 := fc_pre (by decide) (fc_pre (by decide) (fc_pre (by decide) p22 hn22) hn21) hn20
  have p15 := fc_pre (by decide) (fc_pre (by decide)
    (fc_pre (by decide) (fc_pre (by decide) p19 hn19) hn18) hn17) hn16
  have p14 := fc_pre (by decide) p15 hn15
  have p7 := fc_pre (by decide) (fc_pre (by decide) (fc_pre (by decide) (fc_pre (by decide)
    (fc_pre (by decide) (fc_pre (by decide) (fc_pre (by decide) p14 hn14) hn13) hn12)
    hn11) hn10) hn9) hn8
  have p5 := fc_pre (by decide) (fc_pre (by decide) p7 hn7) hn6
  have p3 := fc_pre (by decide) (fc_pre (by decide) p5 hn5) hn4
  have p2 := fc_pre (by decide) p3 hn3; have p1 := fc_pre (by decide) p2 hn2
  have p0 := fc_pre (by decide) p1 hn1
  exact hK s24 m24 h24.2.1 (fc_pre (by decide) p0 hn0) h24.2.2
    ((p0 4192 (by decide)).trans hs0) ((p1 4193 (by decide)).trans hs1)
    ((p2 4194 (by decide)).trans hs2) ((p3 4195 (by decide)).trans hs3)
    ((p5 4197 (by decide)).trans hs5) ((p7 4199 (by decide)).trans hs7)
    ((p14 4206 (by decide)).trans hs14) ((p15 4207 (by decide)).trans hs15)
    ((p19 4211 (by decide)).trans hs19) ((p22 4214 (by decide)).trans hs22) hm24

private def VarsOk (mv_n lim : Nat) (scr1 : List (BitVec 32)) : Prop :=
  ∀ u < lim, scr1[4224 + u]?.getD 0#32 = 0#32 ∧
    scr1[4224 + mv_n + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
    scr1[4224 + 6 * mv_n + u]?.getD 0#32 = 0#32

private theorem fc_vars_step3 {scr1 : List (BitVec 32)} {mv_n pi_n : Nat}
    (hpi : pi_n < mv_n) (hfit : 4224 + 9 * mv_n ≤ scr1.length) (hvr1 : VarsOk mv_n pi_n scr1) :
    VarsOk mv_n (pi_n + 1)
      (((scr1.set (4224 + pi_n) 0#32).set (4224 + mv_n + pi_n) 4294967295#32).set
        (4224 + 6 * mv_n + pi_n) 0#32) := fun u hu => by
  have hu_mv : u < mv_n := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hu) hpi
  have hpi1 : pi_n < 1 * mv_n := by rw [Nat.one_mul]; exact hpi
  by_cases hup : u < pi_n
  · refine ⟨?_, ?_, ?_⟩
    · rw [set_ne_gt (fc_blk0_lt (by decide) hu_mv), set_ne_gt (fc_blk0_lt1 hu_mv),
        set_ne_gt (Nat.add_lt_add_left hup 4224)]; exact (hvr1 u hup).1
    · rw [set_ne_gt (fc_blk1_lt (by decide) hu_mv), set_ne_gt (Nat.add_lt_add_left hup _),
        set_ne_lt (fc_blk0_lt1 hpi)]; exact (hvr1 u hup).2.1
    · rw [set_ne_gt (Nat.add_lt_add_left hup _), set_ne_lt (fc_blk1_lt (by decide) hpi),
        set_ne_lt (fc_blk0_lt (by decide) hpi)]; exact (hvr1 u hup).2.2
  · rw [Nat.le_antisymm (Nat.le_of_lt_succ hu) (Nat.le_of_not_lt hup)]
    have hlt0 : 4224 + pi_n < scr1.length := Nat.lt_of_lt_of_le
      (by simpa only [Nat.add_zero] using fc_blk0_lt (k2 := 9) (u2 := 0) (by decide) hpi) hfit
    have hlt1 : 4224 + mv_n + pi_n < (scr1.set (4224 + pi_n) 0#32).length := by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le
        (by simpa only [Nat.add_zero] using fc_blk1_lt (k2 := 9) (u2 := 0) (by decide) hpi) hfit
    have hlt6 : 4224 + 6 * mv_n + pi_n <
        ((scr1.set (4224 + pi_n) 0#32).set (4224 + mv_n + pi_n) 4294967295#32).length := by
      rw [List.length_set, List.length_set]
      exact Nat.lt_of_lt_of_le (fc_blk_lt0 (k1 := 6) (k2 := 9) (d := 1) (by decide) hpi1) hfit
    refine ⟨?_, ?_, ?_⟩
    · rw [set_ne_gt (fc_blk0_lt (by decide) hpi), set_ne_gt (fc_blk0_lt1 hpi),
        List.getElem?_set_self hlt0, Option.getD_some]
    · rw [set_ne_gt (fc_blk1_lt (by decide) hpi), List.getElem?_set_self hlt1, Option.getD_some]
    · rw [List.getElem?_set_self hlt6, Option.getD_some]

private theorem fc_vars_vr_set {scr_a : List (BitVec 32)} {mv_n k pi_n : Nat} {v : BitVec 32}
    (hk2 : 2 ≤ k) (hk6 : k + 1 ≤ 6) (hpi : pi_n < mv_n) (hvr : VarsOk mv_n (pi_n + 1) scr_a) :
    VarsOk mv_n (pi_n + 1) (scr_a.set (4224 + k * mv_n + pi_n) v) := fun u hu => by
  have hu_mv := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hu) hpi
  have hpi1 : pi_n < 1 * mv_n := by rw [Nat.one_mul]; exact hpi
  rw [set_ne_gt (fc_blk0_lt (Nat.le_trans (by decide) hk2) hu_mv),
    set_ne_gt (fc_blk1_lt hk2 hu_mv), set_ne_lt (fc_blk_lt (d := 1) hk6 hpi1)]
  exact hvr u hu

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
  have h1 : o_rsn.toNat = 4224 + mv_s.toNat := by
    rw [ho1]; exact fc_bv32_add (Nat.lt_of_le_of_lt (Nat.add_le_add_left hmv_hi 4224) (by decide))
  have h2 := ho2 ▸ fc_off_mul (k := 2) hmv_hi (by decide)
  have h3 := ho3 ▸ fc_off_mul (k := 3) hmv_hi (by decide)
  have h4 := ho4 ▸ fc_off_mul (k := 4) hmv_hi (by decide)
  have h6 := ho6 ▸ fc_off_mul (k := 6) hmv_hi (by decide)
  clear ho1 ho2 ho3 ho4 ho6
  let StepInv (lim : Nat) (m_a : Mem 64) : Prop := ∃ scr_a : List (BitVec 32),
    scr_a.length = scr.length ∧
    (∀ idx < scr.length, (idx < 4224 ∨ 4224 + 9 * mv_s.toNat ≤ idx) → scr_a[idx]? = scr[idx]?) ∧
    VarsOk mv_s.toNat lim scr_a ∧ (array (t := i32) scrPtr scr_a ⋆ R) m_a
  refine wp_while_state1 (α := BitVec 32) id (fun pi => nv.toNat - pi.toNat)
    (fun pi m1 => pi.toNat ≤ nv.toNat ∧ StepInv pi.toNat m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 m ⟨Nat.zero_le _, scr, rfl, fun _ _ _ => rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _), hm⟩))
    fun _ pi m1 ⟨hp_le, scr1, hlen1, hag1, hvr1, hm1⟩ hcont => ?_
  rw [Blocks.get_here]
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => ?_) (fun hf => ?_)
  · have hp_lt : pi.toNat < nv.toNat := of_decide_eq_true ht
    have hpi_mv := Nat.lt_of_lt_of_le hp_lt hnv
    have hpi1 : pi.toNat < 1 * mv_s.toNat := by rw [Nat.one_mul]; exact hpi_mv
    have hp1 := fc_add1_toNat hp_lt (Nat.lt_of_le_of_lt (Nat.le_trans hnv hmv_hi) (by decide))
    have hbd9 : 4224 + 9 * mv_s.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hmv_hi) 4224) (by decide)
    have hlt9 : ∀ k, k + 1 ≤ 9 → 4224 + k * mv_s.toNat + pi.toNat < 4224 + 9 * mv_s.toNat :=
      fun _ hk => fc_blk_lt0 (b := 4224) (d := 1) hk hpi1
    have hadd : ∀ {o : BitVec 32} {k : Nat}, o.toNat = 4224 + k * mv_s.toNat → k + 1 ≤ 9 →
        (o + pi).toNat = 4224 + k * mv_s.toNat + pi.toNat := fun {o k} ho hk => by
      rw [fc_bv32_add (ho ▸ Nat.lt_trans (hlt9 k hk) hbd9), ho]
    have ha0 : (4224#32 + pi).toNat = 4224 + pi.toNat := by
      simpa only [Nat.zero_mul, Nat.add_zero] using
        hadd (o := 4224#32) (k := 0) (by rw [Nat.zero_mul, Nat.add_zero]; rfl) (by decide)
    have ha1 : (o_rsn + pi).toNat = 4224 + mv_s.toNat + pi.toNat := by
      simpa only [Nat.one_mul] using hadd (k := 1) (by rw [Nat.one_mul]; exact h1) (by decide)
    have ha2 := hadd h2 (by decide); have ha3 := hadd h3 (by decide)
    have ha4 := hadd h4 (by decide); have ha6 := hadd h6 (by decide)
    have hb0 : 4224 + pi.toNat < 4224 + 9 * mv_s.toNat := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hlt9 0 (by decide)
    have hb1 : 4224 + mv_s.toNat + pi.toNat < 4224 + 9 * mv_s.toNat := by
      simpa only [Nat.one_mul] using hlt9 1 (by decide)
    have hfit1 : 4224 + 9 * mv_s.toNat ≤ scr1.length := hlen1.symm ▸ hfit
    have hge : ∀ a b, 4224 ≤ 4224 + a + b :=
      fun a b => Nat.le_trans (Nat.le_add_right 4224 a) (Nat.le_add_right _ b)
    refine fc_store32_add (val := 0#32) rfl rfl rfl ha0 (Nat.lt_of_lt_of_le hb0 hfit1) hm1
      fun m2 hm2 => fc_store32_add (val := 4294967295#32) rfl rfl rfl ha1
      (by rw [List.length_set]; exact Nat.lt_of_lt_of_le hb1 hfit1) hm2 fun m3 hm3 =>
      fc_store32_add (val := 0#32) rfl rfl rfl ha6
      (by rw [List.length_set, List.length_set]
          exact Nat.lt_of_lt_of_le (hlt9 6 (by decide)) hfit1)
      hm3 fun m4 hm4 => fc_addr_add (off := o_qst) (idx := pi) rfl rfl <|
      head_wp_add (va := pi) (vb := 1#32) rfl rfl <|
      fc_store32_at (val := pi + 1#32) rfl ha4
      (by rw [List.length_set, List.length_set, List.length_set]
          exact Nat.lt_of_lt_of_le (hlt9 4 (by decide)) hfit1) hm4 fun m5 hm5 => ?_
    have hinv5 : StepInv (pi.toNat + 1) m5 :=
      ⟨_, by rw [List.length_set, List.length_set, List.length_set, List.length_set, hlen1],
        fc_pres_out (hge _ _) (hlt9 4 (by decide)) <|
          fc_pres_out (hge _ _) (hlt9 6 (by decide)) <|
          fc_pres_out (hge _ _) hb1 <| fc_pres_out (Nat.le_add_right 4224 _) hb0 hag1,
        fc_vars_vr_set (by decide) (by decide) hpi_mv (fc_vars_step3 hpi_mv hfit1 hvr1), hm5⟩
    refine fc_addr_add (off := o_qprev) (idx := pi) rfl rfl <|
      wp_join_group (ts := [i32]) (fun _ => StepInv (pi.toNat + 1))
      (fun _ pv m_a ⟨scr_a, hla, haga, hvra, hm_a⟩ => by
        rw [Blocks.get_here]
        refine fc_store32_at (val := pv.1) rfl ha2
          (hla.symm ▸ Nat.lt_of_lt_of_le (hlt9 2 (by decide)) hfit) hm_a fun m_a1 hm_a1 => ?_
        have hinv_a1 : StepInv (pi.toNat + 1) m_a1 :=
          ⟨_, by rw [List.length_set, hla], fc_pres_out (hge _ _) (hlt9 2 (by decide)) haga,
            fc_vars_vr_set (by decide) (by decide) hpi_mv hvra, hm_a1⟩
        refine fc_addr_add (off := o_qnext) (idx := pi) rfl rfl <|
          wp_join_group (ts := [i32]) (fun _ => StepInv (pi.toNat + 1))
          (fun _ pn m_b ⟨scr_b, hlb, hagb, hvrb, hm_b⟩ => by
            rw [Blocks.get_here]
            refine fc_store32_at (val := pn.1) rfl ha3
              (hlb.symm ▸ Nat.lt_of_lt_of_le (hlt9 3 (by decide)) hfit) hm_b fun m_b1 hm_b1 =>
              head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hcont (pi + 1#32) m_b1
                (by rw [hp1]; exact Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
                ⟨hp1.symm ▸ Nat.succ_le_of_lt hp_lt, _, by rw [List.length_set, hlb],
                  fc_pres_out (hge _ _) (hlt9 3 (by decide)) hagb,
                  hp1.symm ▸ fc_vars_vr_set (by decide) (by decide) hpi_mv hvrb, hm_b1⟩)
          (fun _ hJ2 => head_wp_add rfl rfl <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJ2 _ m_a1 hinv_a1))
            (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ2 _ m_a1 hinv_a1))))
      (fun _ hJ1 => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl (hJ1 _ m5 hinv5))
        (fun _ => head_wp_sub rfl rfl <| head_wp_jump rfl rfl (hJ1 _ m5 hinv5)))
  · have hpeq := Nat.le_antisymm hp_le (Nat.le_of_not_lt (of_decide_eq_false hf))
    exact hK scr1 m1 hlen1 hag1 (hpeq ▸ hvr1) hm1

private theorem fc_lits_pres_set {scr scr1 : List (BitVec 32)} {mv_n k pl_n : Nat} {v : BitVec 32}
    (hk : k = 9 ∨ k = 11 ∨ k = 45) (hpl : pl_n < 2 * mv_n)
    (hag : ∀ idx < scr.length, (idx < 4224 + 9 * mv_n ∨
      (4224 + 29 * mv_n ≤ idx ∧ idx < 4224 + 45 * mv_n) ∨ 4224 + 47 * mv_n ≤ idx) →
      scr1[idx]? = scr[idx]?) :
    ∀ idx < scr.length, (idx < 4224 + 9 * mv_n ∨
      (4224 + 29 * mv_n ≤ idx ∧ idx < 4224 + 45 * mv_n) ∨ 4224 + 47 * mv_n ≤ idx) →
      (scr1.set (4224 + k * mv_n + pl_n) v)[idx]? = scr[idx]? := fun idx hix hbd => by
  have hne : 4224 + k * mv_n + pl_n ≠ idx := by
    rcases hbd with hlo | ⟨hmid_lo, hmid_hi⟩ | hhi
    · have hge9 : 9 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlo (Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right mv_n hge9) 4224) (Nat.le_add_right _ _)))
    · rcases hk with rfl | rfl | rfl
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (fc_blk_lt0 (d := 2) (by decide) hpl) hmid_lo)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (fc_blk_lt0 (d := 2) (by decide) hpl) hmid_lo)
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hmid_hi (Nat.le_add_right _ _))
    · have hk47 : k + 2 ≤ 47 := by rcases hk with rfl | rfl | rfl <;> decide
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (fc_blk_lt0 (d := 2) hk47 hpl) hhi)
  rw [List.getElem?_set_ne hne, hag idx hix hbd]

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
  have _ := hscr_lt
  have h9 := ho9 ▸ fc_off_mul (k := 9) hmv_hi (by decide)
  have h11 := ho11 ▸ fc_off_mul (k := 11) hmv_hi (by decide)
  have h45 := ho45 ▸ fc_off_mul (k := 45) hmv_hi (by decide)
  clear ho9 ho11 ho45
  have hnv2 : (nv <<< 1).toNat = 2 * nv.toNat := by
    simpa only [Nat.pow_one, Nat.mul_comm] using
      fc_shl_bv32 (k := 1) (x := nv) (by decide)
        (Nat.lt_of_le_of_lt (Nat.le_trans hnv hmv_hi) (by decide))
  refine wp_while_state1 (α := BitVec 32) id (fun pl => 2 * nv.toNat - pl.toNat)
    (fun pl m1 => ∃ scr1 : List (BitVec 32), pl.toNat ≤ 2 * nv.toNat ∧ scr1.length = scr.length ∧
      (∀ idx < scr.length, (idx < 4224 + 9 * mv_s.toNat ∨
        (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
        4224 + 47 * mv_s.toNat ≤ idx) → scr1[idx]? = scr[idx]?) ∧
      (∀ l < pl.toNat,
        scr1[4224 + 9 * mv_s.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 m ⟨scr, Nat.zero_le _, rfl, fun _ _ _ => rfl,
      fun _ hl => absurd hl (Nat.not_lt_zero _), hm⟩))
    fun _ pl m1 ⟨scr1, hp_le, hlen1, hag1, hlt1, hm1⟩ hcont => ?_
  rw [Blocks.get_here]
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl <|
    head_wp_cmp_ult (va := pl) (vb := nv <<< 1) rfl rfl <|
    head_wp_jnz rfl (fun ht => ?_) (fun hf => ?_)
  · have hp_lt : pl.toNat < 2 * nv.toNat := hnv2 ▸ of_decide_eq_true ht
    have hpl_mv := Nat.lt_of_lt_of_le hp_lt (Nat.mul_le_mul_left 2 hnv)
    have hp1 := fc_add1_toNat hp_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans hnv hmv_hi)) (by decide))
    have hbd47 : 4224 + 47 * mv_s.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 47 hmv_hi) 4224) (by decide)
    have hlt47 : ∀ k, k + 2 ≤ 47 → 4224 + k * mv_s.toNat + pl.toNat < 4224 + 47 * mv_s.toNat :=
      fun _ hk => fc_blk_lt0 (b := 4224) (d := 2) hk hpl_mv
    have hadd : ∀ {o : BitVec 32} {k : Nat}, o.toNat = 4224 + k * mv_s.toNat → k + 2 ≤ 47 →
        (o + pl).toNat = 4224 + k * mv_s.toNat + pl.toNat := fun {o k} ho hk => by
      rw [fc_bv32_add (ho ▸ Nat.lt_trans (hlt47 k hk) hbd47), ho]
    have ha9 := hadd h9 (by decide); have ha11 := hadd h11 (by decide)
    have ha45 := hadd h45 (by decide); have hfit1 := hlen1.symm ▸ hfit
    have hlt9 := Nat.lt_of_lt_of_le (hlt47 9 (by decide)) hfit1
    have hlt11 : 4224 + 11 * mv_s.toNat + pl.toNat <
        (scr1.set (4224 + 9 * mv_s.toNat + pl.toNat) 0#32).length := by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le (hlt47 11 (by decide)) hfit1
    have hlt45 : 4224 + 45 * mv_s.toNat + pl.toNat <
        ((scr1.set (4224 + 9 * mv_s.toNat + pl.toNat) 0#32).set
          (4224 + 11 * mv_s.toNat + pl.toNat) 4294967295#32).length := by
      rw [List.length_set, List.length_set]; exact Nat.lt_of_lt_of_le (hlt47 45 (by decide)) hfit1
    refine fc_store32_add (val := 0#32) rfl rfl rfl ha9 hlt9 hm1 fun m2 hm2 =>
      fc_store32_add (val := 4294967295#32) rfl rfl rfl ha11 hlt11 hm2 fun m3 hm3 =>
      fc_store32_add (val := 4294967295#32) rfl rfl rfl ha45 hlt45 hm3 fun m4 hm4 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hcont (pl + 1#32) m4
        (by rw [hp1]; exact Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
        ⟨_, hp1.symm ▸ Nat.succ_le_of_lt hp_lt,
          by rw [List.length_set, List.length_set, List.length_set, hlen1],
          fc_lits_pres_set (Or.inr (Or.inr rfl)) hpl_mv <|
            fc_lits_pres_set (Or.inr (Or.inl rfl)) hpl_mv <|
            fc_lits_pres_set (Or.inl rfl) hpl_mv hag1,
          fun l hl => by
            rw [hp1] at hl
            have hl_mv := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hl) hpl_mv
            have hbl : ∀ {k1 k2 u1 u2}, k1 + 2 ≤ k2 → u1 < 2 * mv_s.toNat →
                4224 + k1 * mv_s.toNat + u1 < 4224 + k2 * mv_s.toNat + u2 :=
              fun hk hu => fc_blk_lt (b := 4224) (d := 2) hk hu
            by_cases hlp : l < pl.toNat
            · refine ⟨?_, ?_, ?_⟩
              · rw [set_ne_gt (hbl (by decide) hl_mv), set_ne_gt (hbl (by decide) hl_mv),
                  set_ne_gt (Nat.add_lt_add_left hlp _)]; exact (hlt1 l hlp).1
              · rw [set_ne_gt (hbl (by decide) hl_mv), set_ne_gt (Nat.add_lt_add_left hlp _),
                  set_ne_lt (hbl (by decide) hpl_mv)]; exact (hlt1 l hlp).2.1
              · rw [set_ne_gt (Nat.add_lt_add_left hlp _), set_ne_lt (hbl (by decide) hpl_mv),
                  set_ne_lt (hbl (by decide) hpl_mv)]; exact (hlt1 l hlp).2.2
            · rw [Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.le_of_not_lt hlp)]
              refine ⟨?_, ?_, ?_⟩
              · rw [set_ne_gt (hbl (by decide) hpl_mv), set_ne_gt (hbl (by decide) hpl_mv),
                  List.getElem?_set_self hlt9, Option.getD_some]
              · rw [set_ne_gt (hbl (by decide) hpl_mv), List.getElem?_set_self hlt11,
                  Option.getD_some]
              · rw [List.getElem?_set_self hlt45, Option.getD_some],
          hm4⟩
  · have hpeq := Nat.le_antisymm hp_le (Nat.le_of_not_lt (hnv2 ▸ of_decide_eq_false hf))
    exact hK scr1 m1 hlen1 hag1 (hpeq ▸ hlt1) hm1

end LeanQbe.T.Examples.Kissat.Proofs.Definition
