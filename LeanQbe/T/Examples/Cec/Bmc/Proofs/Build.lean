/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Examples.Cec.Bmc.Proofs.BuildAux

/-!
# `bmc_build` Composition (`Cec/Bmc/Proofs/Build.lean`)

Proves `bmc_build_wp`: FrameCalc V2 WP soundness for `bmc_build` against `bmcBuildSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc

/-! ## 1. Witness-Arena Unpack & Collapse -/

private theorem bb_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem bmc_arena_unpack {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      bmcPads s ⋆ region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold bmcPads bmcTail
  dsimp only at hm ⊢
  exact bb_sep_of_eq hm (by ac_rfl)

private theorem bmc_arena_collapse {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      bmcPads s ⋆ region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = s.work_cap.toNat ∧ (bytesMem s.work_ptr workBs' ⋆ R) m := by
  refine wcArenaMem_to_bytesMem hPtrs hLn hLr hBd hCn hAn hVl hSt ?_
  unfold wcArenaMem
  unfold bmcPads bmcTail at hm
  dsimp only at hm ⊢
  exact bb_sep_of_eq hm (by ac_rfl)

/-! ## 2. Pure Unroller Facts -/

private theorem bmcPairsFlat_length (ps : List (UInt32 × UInt32)) :
    (bmcPairsFlat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [bmcPairsFlat, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem bmcPairsFlat_append (xs ys : List (UInt32 × UInt32)) :
    bmcPairsFlat (xs ++ ys) = bmcPairsFlat xs ++ bmcPairsFlat ys := by
  simp only [bmcPairsFlat, List.flatMap_append]

private theorem bmc_frameGates_length {g : Aiger19} (hwf : g.Wf) (i k t : Nat) :
    (Bmc.frameGates g i k t).length = Bmc.blk g := by
  simp only [Bmc.frameGates, Bmc.frameAnds, Bmc.frameGuards, Bmc.andGates, Bmc.guardGates,
    List.length_append, List.length_map, Array.length_toList, List.length_range,
    List.length_cons, List.length_nil, Bmc.blk, hwf.base_wf.ands_sz]

private theorem bmc_gatesUpTo_length {g : Aiger19} (hwf : g.Wf) (i k t : Nat) :
    ((List.range t).flatMap (Bmc.frameGates g i k)).length = t * Bmc.blk g := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, bmc_frameGates_length hwf, Nat.succ_mul]

private theorem bmc_lmapAt_size {g : Aiger19} (hwf : g.Wf) (k : Nat) :
    ∀ t, (Bmc.lmapAt g k t).size = g.base.L
  | 0 => by
    simp only [Bmc.lmapAt, Bmc.lmap0, Bmc.lmap0Of, Array.size_ofFn,
      hwf.base_wf.latchReset_sz]
  | t + 1 => by
    simp only [Bmc.lmapAt, Bmc.lmapNext, Array.size_map, hwf.base_wf.latchNext_sz]

/-- Gate-prefix join after frame `t`. -/
private theorem bmc_gates_join {g : Aiger19} (hwf : g.Wf) (i k t : Nat) (a : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a (bmcPairsFlat ((List.range t).flatMap (Bmc.frameGates g i k))) ⋆
      array (t := i32) (a + BitVec.ofNat 64 (8 * (t * Bmc.blk g)))
        (bmcPairsFlat (Bmc.frameGates g i k t)) ⋆ R) m) :
    (array (t := i32) a
      (bmcPairsFlat ((List.range (t + 1)).flatMap (Bmc.frameGates g i k))) ⋆ R) m := by
  rw [array_i32_join (by
    rw [bmcPairsFlat_length, bmc_gatesUpTo_length hwf, show 4 * (2 * (t * Bmc.blk g)) =
      8 * (t * Bmc.blk g) by omega])] at hm
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, bmcPairsFlat_append]
  exact hm

/-- Output-prefix join after frame `t`. -/
private theorem bmc_outs_join (g : Aiger19) (k t : Nat) (a : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a
        (bmcPairsFlat ((List.range t).map fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
      array (t := i32) (a + BitVec.ofNat 64 (8 * t))
        (bmcPairsFlat [(Bmc.outLit g k t, (0 : UInt32))]) ⋆ R) m) :
    (array (t := i32) a
      (bmcPairsFlat ((List.range (t + 1)).map fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
      R) m := by
  rw [array_i32_join (by
    rw [bmcPairsFlat_length, List.length_map, List.length_range,
      show 4 * (2 * t) = 8 * t by omega])] at hm
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, bmcPairsFlat_append]
  exact hm

/-! ## 3. Unrolling Loop (`while (t <= k)`) & Exit -/

/-- IR of the `bmc_build` unrolling loop and its exit (`cx`, `bx` = context pointers). -/
private def bmcLoopExpr {L : List Ty → Type} (cx bx : BitVec 64) (k : BitVec 32)
    (lm0 lm1 : BitVec 64) : Expr Val L [.bool, i64, i64] :=
  Expr.group (sig := [([i64, i64, i64, i32, i32] : List Ty)])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ (op2 (.cmp .ule i32 .bool (by rfl)) (Arg.var p.snd.snd.snd.snd.fst)
            (Arg.var k)) fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.call "bmc_frame" (as := [i64, i64, i32, i32, i64, i64]) (bs := [i32])
                (Arg.var cx, Arg.var bx, Arg.var p.snd.snd.snd.snd.fst,
                  Arg.var p.snd.snd.snd.fst, Arg.var p.fst, Arg.var p.snd.fst, PUnit.unit)
                fun p_2 =>
                Expr.let_ (op2 (.add i32) (Arg.var p.snd.snd.snd.snd.fst) (Arg.imm 1))
                  fun p_3 =>
                  Expr.jump Js.fst (Arg.var p.snd.fst, Arg.var p.fst, Arg.var p.fst,
                    Arg.var p_2.fst, Arg.var p_3.fst, PUnit.unit))
              (Expr.let_ (op1 (.zext 32 64) (Arg.var k)) fun p =>
                Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 8) (Arg.var p.fst)) fun p_2 =>
                Expr.let_ (op2 (.add i64) (Arg.var bx) (Arg.imm 36)) fun p_3 =>
                Expr.load i32 (Arg.var p_3.fst) fun ld =>
                Expr.let_ (op1 (.zext 32 64) (Arg.var ld)) fun p_4 =>
                Expr.let_ (op2 (.mul i64) (Arg.var p_2.fst) (Arg.var p_4.fst)) fun p_5 =>
                Expr.let_ (op2 (.add i64) (Arg.imm 20) (Arg.var p_5.fst)) fun p_6 =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 8) (Arg.var p.fst)) fun p =>
                Expr.let_ (op2 (.add i64) (Arg.var p_6.fst) (Arg.var p.fst)) fun p =>
                Expr.let_ (op2 (.add i64) (Arg.var bx) (Arg.imm 16)) fun p_7 =>
                Expr.load i64 (Arg.var p_7.fst) fun ld =>
                Expr.let_ (op2 (.sub i64) (Arg.var ld) (Arg.imm 20)) fun p_8 =>
                Expr.ret (Arg.imm true, Arg.var p_8.fst, Arg.var p.fst, PUnit.unit)))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var lm0, Arg.var lm1, Arg.imm 0, Arg.imm 1, Arg.imm 0,
      PUnit.unit))

/-- Heap re-packing after one `bmc_frame` call: extend the written gate/output prefixes and
swap the latch-map roles. -/
private theorem bmc_iter_mem {cx bx lm ln : BitVec 64} {s : WcCtxState} {b : BmcCtxState}
    {g : Aiger19} {i k t : Nat} {gR oR : List (BitVec 32)} {RL : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf)
    (hm : (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
      array (t := i32) lm (wcU32List (Bmc.lmapAt g k t)) ⋆
      array (t := i32) ln (wcU32List (Bmc.lmapAt g k (t + 1))) ⋆
      array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t * Bmc.blk g)))
        (bmcPairsFlat (Bmc.frameGates g i k t)) ⋆
      array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t))
        (bmcPairsFlat [(Bmc.outLit g k t, (0 : UInt32))]) ⋆
      (array (t := i32) b.gate0 (bmcPairsFlat ((List.range t).flatMap (Bmc.frameGates g i k))) ⋆
        array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t * Bmc.blk g)) +
          BitVec.ofNat 64 (4 * (2 * Bmc.blk g))) (gR.drop (2 * Bmc.blk g)) ⋆
        array (t := i32) b.out0 (bmcPairsFlat ((List.range t).map
          fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
        array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (4 * 2))
          (oR.drop 2) ⋆ RL)) m) :
    (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
      array (t := i32) ln (wcU32List (Bmc.lmapAt g k (t + 1))) ⋆
      array (t := i32) lm (wcU32List (Bmc.lmapAt g k t)) ⋆
      array (t := i32) b.gate0
        (bmcPairsFlat ((List.range (t + 1)).flatMap (Bmc.frameGates g i k))) ⋆
      array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * ((t + 1) * Bmc.blk g)))
        (gR.drop (2 * Bmc.blk g)) ⋆
      array (t := i32) b.out0 (bmcPairsFlat ((List.range (t + 1)).map
        fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
      array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * (t + 1))) (oR.drop 2) ⋆ RL) m := by
  have hA : b.gate0 + BitVec.ofNat 64 (8 * (t * Bmc.blk g)) +
      BitVec.ofNat 64 (4 * (2 * Bmc.blk g)) =
      b.gate0 + BitVec.ofNat 64 (8 * ((t + 1) * Bmc.blk g)) := by
    have h : 8 * (t * Bmc.blk g) + 4 * (2 * Bmc.blk g) = 8 * ((t + 1) * Bmc.blk g) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [ptr_add_ofNat_assoc, h]
  have hB : b.out0 + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (4 * 2) =
      b.out0 + BitVec.ofNat 64 (8 * (t + 1)) := by
    have h : 8 * t + 4 * 2 = 8 * (t + 1) := by omega
    rw [ptr_add_ofNat_assoc, h]
  rw [hA, hB] at hm
  have h1 : (array (t := i32) b.gate0
        (bmcPairsFlat ((List.range t).flatMap (Bmc.frameGates g i k))) ⋆
      array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t * Bmc.blk g)))
        (bmcPairsFlat (Bmc.frameGates g i k t)) ⋆
      (array (t := i32) b.out0 (bmcPairsFlat ((List.range t).map
          fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
        array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t))
          (bmcPairsFlat [(Bmc.outLit g k t, (0 : UInt32))]) ⋆
        (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
          array (t := i32) ln (wcU32List (Bmc.lmapAt g k (t + 1))) ⋆
          array (t := i32) lm (wcU32List (Bmc.lmapAt g k t)) ⋆
          array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * ((t + 1) * Bmc.blk g)))
            (gR.drop (2 * Bmc.blk g)) ⋆
          array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * (t + 1))) (oR.drop 2) ⋆ RL))) m := by
    exact bb_sep_of_eq hm (by ac_rfl)
  have h2 := bmc_gates_join hwf i k t b.gate0 h1
  rw [sep_comm, sep_assoc] at h2
  have h3 := bmc_outs_join g k t b.out0 h2
  exact bb_sep_of_eq h3 (by ac_rfl)

private theorem bmc_pl_toNat_eq {k blk : BitVec 32}
    (hkO : k.toNat + 1 ≤ 1048576) (hblk : (k.toNat + 1) * blk.toNat ≤ 67108864) :
    (20#64 + 8#64 * (BitVec.setWidth 64 k + 1#64) * BitVec.setWidth 64 blk +
      8#64 * (BitVec.setWidth 64 k + 1#64)).toNat =
      20 + 8 * ((k.toNat + 1) * blk.toNat) + 8 * (k.toNat + 1) := by
  have hk1 : (BitVec.setWidth 64 k + 1#64).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h8k : (8#64 * (BitVec.setWidth 64 k + 1#64)).toNat = 8 * (k.toNat + 1) := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, hk1,
      Nat.mod_eq_of_lt (by omega)]
  have hblk64 : (BitVec.setWidth 64 blk).toNat = blk.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans blk.isLt (by decide))]
  have hblk1 : blk.toNat ≤ (k.toNat + 1) * blk.toNat := Nat.le_mul_of_pos_left _ (by omega)
  have hmul : (8#64 * (BitVec.setWidth 64 k + 1#64) * BitVec.setWidth 64 blk).toNat =
      8 * ((k.toNat + 1) * blk.toNat) := by
    rw [BitVec.toNat_mul, h8k, hblk64, Nat.mul_assoc, Nat.mod_eq_of_lt (by omega)]
  have h20 : (20#64 + 8#64 * (BitVec.setWidth 64 k + 1#64) * BitVec.setWidth 64 blk).toNat =
      20 + 8 * ((k.toNat + 1) * blk.toNat) := by
    rw [BitVec.toNat_add, show (20#64 : BitVec 64).toNat = 20 from rfl, hmul,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h20, h8k, Nat.mod_eq_of_lt (by omega)]

private theorem wcHdrMatch_of_pres {s1 s2 : WcCtxState} {hdr : AigerHdr19}
    (hp : WcLayoutPreserves s2 s1) (hm : WcHdrMatch s1 hdr) : WcHdrMatch s2 hdr := by
  have h8 := hp.2.2.2.2.2.2.2.2
  exact ⟨(congrArg BitVec.toNat h8.1).trans hm.1,
    (congrArg BitVec.toNat h8.2.1).trans hm.2.1,
    (congrArg BitVec.toNat h8.2.2.1).trans hm.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.1).trans hm.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.1).trans hm.2.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.2.1).trans hm.2.2.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.2.2.1).trans hm.2.2.2.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.2.2.2.1).trans hm.2.2.2.2.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.2.2.2.2.1).trans hm.2.2.2.2.2.2.2.2.1,
    (congrArg BitVec.toNat h8.2.2.2.2.2.2.2.2.2).trans hm.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2⟩

/-- WP of the unrolling loop: all `k + 1` frames get written, then `(true, cec2, len)`. -/
private theorem bmc_loop_wp (Γ : Env) (hFrame : Γ.Has "bmc_frame" bmcFrameSpec)
    {cx bx : BitVec 64} {s : WcCtxState} {b : BmcCtxState} {g : Aiger19} {i k : Nat}
    {lm1J gJ oJ : List (BitVec 32)} {RL : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool, i64, i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hwf : g.Wf) (hWM : WcModelMatch s g) (hCM : BmcCtxMatch b g i k)
    (hLm1L : lm1J.length = s.L.toNat) (hGJL : gJ.length = 2 * ((k + 1) * Bmc.blk g))
    (hOJL : oJ.length = 2 * (k + 1))
    (hm : (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
      array (t := i32) b.lm0 (wcU32List (Bmc.lmapAt g k 0)) ⋆ array (t := i32) b.lm1 lm1J ⋆
      array (t := i32) b.gate0 gJ ⋆ array (t := i32) b.out0 oJ ⋆ RL) m)
    (hQ : ∀ (lmF lnF : BitVec 64) (xs ys : List (BitVec 32)) (pl : BitVec 64) m',
      xs.length = s.L.toNat → ys.length = s.L.toNat →
      ((lmF = b.lm0 ∧ lnF = b.lm1) ∨ (lmF = b.lm1 ∧ lnF = b.lm0)) →
      pl.toNat = 20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1) →
      (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆ array (t := i32) lmF xs ⋆
        array (t := i32) lnF ys ⋆ array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
        array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆ RL) m' →
      Q (true, b.gate0 - 20#64, pl, ()) m') :
    wp Γ Q X (bmcLoopExpr cx bx b.k b.lm0 b.lm1) m := by
  obtain ⟨hNPi, hBlkG, hProp, hK, hOk⟩ := hCM
  have hOk' := hOk
  simp only [Bmc.ok, Bool.and_eq_true, decide_eq_true_eq] at hOk'
  obtain ⟨⟨_, hOut⟩, hNodes⟩ := hOk'
  unfold cecMaxNodes at hNodes
  unfold cecMaxOut at hOut
  have hm0 : (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
      array (t := i32) b.lm0 (wcU32List (Bmc.lmapAt g k (0#32 : BitVec 32).toNat)) ⋆
      array (t := i32) b.lm1 lm1J ⋆
      array (t := i32) b.gate0 (bmcPairsFlat
        ((List.range (0#32 : BitVec 32).toNat).flatMap (Bmc.frameGates g i k))) ⋆
      array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * ((0#32 : BitVec 32).toNat * Bmc.blk g)))
        gJ ⋆
      array (t := i32) b.out0 (bmcPairsFlat ((List.range (0#32 : BitVec 32).toNat).map
        fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
      array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * (0#32 : BitVec 32).toNat)) oJ ⋆ RL) m := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.range_zero, List.flatMap_nil,
      List.map_nil, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
    rw [show bmcPairsFlat [] = [] from rfl, array_nil (t := i32), array_nil (t := i32)]
    simp only [sep_emp]
    exact bb_sep_of_eq hm (by ac_rfl)
  clear hm
  unfold bmcLoopExpr
  sym =>
    floop (lm : BitVec 64) (ln : BitVec 64) (_tmp : BitVec 64) (gv : BitVec 32) (t : BitVec 32)
      ghost (lnJ : List (BitVec 32)) (gR : List (BitVec 32)) (oR : List (BitVec 32))
      inv (hT : t.toNat ≤ k + 1)
        (hG : gv = (Bmc.guardIn g k t.toNat).toBitVec)
        (hLL : (lm = b.lm0 ∧ ln = b.lm1) ∨ (lm = b.lm1 ∧ ln = b.lm0))
        (hLnJ : lnJ.length = s.L.toNat)
        (hGR : gR.length = 2 * ((k + 1 - t.toNat) * Bmc.blk g))
        (hOR : oR.length = 2 * (k + 1 - t.toNat))
      mem (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s g ⋆
        array (t := i32) lm (wcU32List (Bmc.lmapAt g k t.toNat)) ⋆ array (t := i32) ln lnJ ⋆
        array (t := i32) b.gate0
          (bmcPairsFlat ((List.range t.toNat).flatMap (Bmc.frameGates g i k))) ⋆
        array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t.toNat * Bmc.blk g))) gR ⋆
        array (t := i32) b.out0 (bmcPairsFlat ((List.range t.toNat).map
          fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
        array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t.toNat)) oR ⋆ RL)
      decreasing (k + 1 - t.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(lm1J, gJ, oJ), by simp, rfl, Or.inl ⟨rfl, rfl⟩, hLm1L,
          by simp [hGJL], by simp [hOJL], hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hTk : t.toNat ≤ k := by rw [← hK]; exact ‹t.toNat ≤ b.k.toNat›
          have hRem : 1 ≤ k + 1 - t.toNat := Nat.le_sub_of_add_le' (Nat.succ_le_succ hTk)
          have hGRle : 2 * Bmc.blk g ≤ gR.length := by
            rw [hGR]; exact Nat.mul_le_mul_left 2
              (Nat.le_mul_of_pos_left (Bmc.blk g) (Nat.lt_of_lt_of_le Nat.zero_lt_one hRem))
          have hORle : 2 ≤ oR.length := by
            rw [hOR]; exact Nat.mul_le_mul_left 2 hRem
          rw [array_i32_split _ gR hGRle, array_i32_split _ oR hORle] at hm
          apply wp_call_of_spec
          apply hFrame
          simp only [vals, Arg.val]
          refine ⟨s, b, g, i, k, lnJ, gR.take (2 * Bmc.blk g), oR.take 2,
            array (t := i32) b.gate0
              (bmcPairsFlat ((List.range t.toNat).flatMap (Bmc.frameGates g i k))) ⋆
            array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t.toNat * Bmc.blk g)) +
              BitVec.ofNat 64 (4 * (2 * Bmc.blk g))) (gR.drop (2 * Bmc.blk g)) ⋆
            array (t := i32) b.out0 (bmcPairsFlat ((List.range t.toNat).map
              fun u => (Bmc.outLit g k u, (0 : UInt32)))) ⋆
            array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t.toNat) + BitVec.ofNat 64 (4 * 2))
              (oR.drop 2) ⋆ RL,
            hwf, hWM, ⟨hNPi, hBlkG, hProp, hK, hOk⟩, hTk, hG, hLnJ,
            by rw [List.length_take, Nat.min_eq_left hGRle],
            by rw [List.length_take, Nat.min_eq_left hORle],
            bb_sep_of_eq hm (by ac_rfl), ?_⟩
          intro mF hmF
          have hJ := bmc_iter_mem hwf hmF
          clear hmF
          sym =>
            fsteps_nogrp
            ftactic =>
              have ht1 : (t + 1).toNat = t.toNat + 1 := by
                rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 32) = 1 from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hTk)
                    (Nat.lt_of_le_of_lt hOut (by decide)))]
              rw [ht1]
              refine ⟨(wcU32List (Bmc.lmapAt g k t.toNat), gR.drop (2 * Bmc.blk g), oR.drop 2),
                ⟨Nat.succ_le_succ hTk, rfl, ?_,
                  by rw [wcU32List_length, bmc_lmapAt_size hwf, hWM.2.1],
                  ?_, ?_, hJ⟩, Nat.sub_succ_lt_self (k + 1) t.toNat (Nat.lt_succ_of_le hTk)⟩
              · rcases hLL with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exact Or.inl ⟨h2, h1⟩
              · have hmul : (k + 1 - (t.toNat + 1)) * Bmc.blk g + Bmc.blk g =
                    (k + 1 - t.toNat) * Bmc.blk g := by
                  rw [← Nat.succ_mul]; congr 1
                  exact (fun a b (h : a ≤ b) => by omega) t.toNat k hTk
                rw [List.length_drop, hGR, ← hmul, Nat.mul_add, Nat.add_sub_cancel]
              · rw [List.length_drop, hOR]
                exact (fun a b (h : a ≤ b) => by omega) t.toNat k hTk
      · tactic =>
          have hTe : t.toNat = k + 1 := by
            have h := ‹¬t.toNat ≤ b.k.toNat›; rw [hK] at h
            exact Nat.le_antisymm hT (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
          have hGR0 : gR = [] := List.eq_nil_of_length_eq_zero (by rw [hGR, hTe]; simp)
          have hOR0 : oR = [] := List.eq_nil_of_length_eq_zero (by rw [hOR, hTe]; simp)
          subst hGR0 hOR0
          rw [hTe, array_nil (t := i32), array_nil (t := i32),
            show (List.range (k + 1)).flatMap (Bmc.frameGates g i k) = Bmc.gates g i k from rfl,
            show (List.range (k + 1)).map (fun u => (Bmc.outLit g k u, (0 : UInt32))) =
              Bmc.outs g k from rfl] at hm
          rw [bmcCtxMem_eq_At] at hm
          generalize hRexit :
            (wcCtxMem cx s ⋆ bmcModelMem s g ⋆
              array (t := i32) lm (wcU32List (Bmc.lmapAt g k (k + 1))) ⋆
              array (t := i32) ln lnJ ⋆
              array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
              array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆ RL) = Rexit
          have hmE : (Eq ((toBmcCtx b).At bx) ⋆ Rexit) mL := by
            rw [← hRexit]; simp only [sep_emp] at hm
            exact bb_sep_of_eq hm (by ac_rfl)
          clear hm
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← bmcCtxMem_eq_At, ← hRexit] at hmE
              refine hQ lm ln (wcU32List (Bmc.lmapAt g k (k + 1))) lnJ _ mL
                (by rw [wcU32List_length, bmc_lmapAt_size hwf, hWM.2.1]) hLnJ hLL ?_
                (bb_sep_of_eq hmE (by ac_rfl))
              rw [← hK, ← hBlkG]
              exact bmc_pl_toNat_eq (by rw [hK]; exact hOut)
                (by
                  rw [hK, hBlkG]
                  exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNodes))

/-! ## 4. Success Collapse -/

/-- Success-path packaging of the final heap into the `bmcBuildSpec` postcondition. -/
private theorem bmc_build_finish {descPtr : BitVec 64} {d : BmcDescState}
    {aigBs : List UInt8} {R : Mem 64 → Prop} {s : WcCtxState} {b : BmcCtxState}
    {g : Aiger19} {vl st : List UInt8} {lmF lnF : BitVec 64} {xs ys : List (BitVec 32)}
    {pl : BitVec 64} {mF : Mem 64}
    (hParse : parseAiger19 aigBs = some g) (hwf : g.Wf) (hWM : WcModelMatch s g)
    (hCM : BmcCtxMatch b g d.prop.toNat d.k.toNat) (hPtrs : WcArenaPtrs s)
    (hTail : BmcTailPtrs s b) (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hFit : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hxs : xs.length = s.L.toNat) (hys : ys.length = s.L.toNat)
    (hLL : (lmF = b.lm0 ∧ lnF = b.lm1) ∨ (lmF = b.lm1 ∧ lnF = b.lm0))
    (hVal : vl.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * ((d.k.toNat + 1) * Bmc.blk g) + 8 * (d.k.toNat + 1))
    (hmF : (wcCtxMem d.work_ptr s ⋆ bmcCtxMem (bmcTail s) b ⋆ bmcModelMem s g ⋆
      array (t := i32) lmF xs ⋆ array (t := i32) lnF ys ⋆
      array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g d.prop.toNat d.k.toNat)) ⋆
      array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g d.k.toNat)) ⋆
      (bmcDescMem descPtr d ⋆
        array (t := i32) (b.gate0 - 20#64)
          (bmcHdrWords b.n_pi.toNat ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
        region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1))) (bmcRestBytes s b) ⋆
        (bytesMem s.val vl ⋆ bytesMem s.state st ⋆ bmcPads s ⋆
          bytesMem d.aig_ptr aigBs ⋆ R))) mF) :
    ∃ (g : Aiger19) (p : CecProb) (pre post : List UInt8),
      parseAiger19 aigBs = some g ∧
      bmcProb g d.prop.toNat d.k.toNat = some p ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      b.gate0 - 20#64 = d.work_ptr + BitVec.ofNat 64 pre.length ∧
      pre.length + (encodeCecProbOf p).length + post.length = d.work_cap.toNat ∧
      d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 ∧
      (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr pre ⋆
        bytesMem (b.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (b.gate0 - 20#64 + pl) post ⋆ R) mF := by
  obtain ⟨p, hp⟩ : ∃ p, bmcProb g d.prop.toNat d.k.toNat = some p := by
    unfold bmcProb; simp only [hCM.2.2.2.2, ↓reduceIte]; exact ⟨_, rfl⟩
  rw [← hWp] at hmF
  have hFit' : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 := by rw [hWp, hWc]; exact hFit
  have hC : ∃ X Y : List (BitVec 32), X.length = s.L.toNat ∧ Y.length = s.L.toNat ∧
      (wcCtxMem s.work_ptr s ⋆ bmcModelMem s g ⋆ bytesMem s.val vl ⋆
        bytesMem s.state st ⋆ bmcPads s ⋆ bmcCtxMem (bmcTail s) b ⋆
        array (t := i32) b.lm0 X ⋆ array (t := i32) b.lm1 Y ⋆
        array (t := i32) (b.gate0 - 20#64)
          (bmcHdrWords b.n_pi.toNat ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
        array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g d.prop.toNat d.k.toNat)) ⋆
        array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g d.k.toNat)) ⋆
        region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1))) (bmcRestBytes s b) ⋆
        (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ R)) mF := by
    have hPair : ∃ X Y : List (BitVec 32), X.length = s.L.toNat ∧ Y.length = s.L.toNat ∧
        (array (t := i32) lmF xs ⋆ array (t := i32) lnF ys) =
          (array (t := i32) b.lm0 X ⋆ array (t := i32) b.lm1 Y) := by
      rcases hLL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨xs, ys, hxs, hys, rfl⟩
      · exact ⟨ys, xs, hys, hxs, sep_comm _ _⟩
    obtain ⟨X, Y, hX, hY, hEq⟩ := hPair
    simp only [sep_assoc] at hmF
    rw [← sep_assoc (array (t := i32) lmF xs), hEq] at hmF
    exact ⟨X, Y, hX, hY, bb_sep_of_eq hmF (by ac_rfl)⟩
  obtain ⟨X, Y, hX, hY, hmC⟩ := hC
  obtain ⟨pre, post, hpp, hplL, hSum, hm'⟩ := bmc_final_collapse hwf hp hWM hCM hPtrs hTail
    hFit' hX hY hVal hSt hpl hmC
  rw [hWp] at hpp hm'
  rw [hWc] at hSum
  exact ⟨g, p, pre, post, hParse, hp, hplL, hpp, hSum, hFit, bb_sep_of_eq hm' (by ac_rfl)⟩

/-! ## 5. `bmc_build_wp` -/
public theorem bmc_build_wp (Γ : Env)
    (hInit : Γ.Has "bmc_init" bmcInitSpec)
    (hHdr : Γ.Has "wc_parse_hdr" wcParseHdrSpec)
    (hLayout : Γ.Has "wc_layout" wcLayoutSpec)
    (hLoad : Γ.Has "wc_load_aiger" wcLoadAigerSpec)
    (hSetup : Γ.Has "bmc_setup" bmcSetupSpec)
    (hLmap0 : Γ.Has "bmc_lmap0" bmcLmap0Spec)
    (hFrame : Γ.Has "bmc_frame" bmcFrameSpec) :
    ∀ xs m Q X, bmcBuildSpec xs m Q X → Func.wp Γ bmc_build_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, aigBs, workBs, R, hDescNz, hAigLen, hWorkLen, hm, hQ⟩
  let QRej : Mem 64 → Prop := fun m' =>
    ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
      (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m'
  have hFinishRej : ∀ m', QRej m' → Q (false, 0#64, 0#64, ()) m' := by
    intro m' hRej
    exact hQ false 0#64 0#64 m' (fun _ => hRej) (fun h => by cases h)
  sym =>
    fsteps_nogrp
    fcall hInit
    rename_i ctxAddr m0 hInit0 hInitNz
    fsteps_nogrp
    · ftactic =>
        obtain ⟨workBs', hLen, hm0'⟩ := hInit0 ‹ctxAddr = 0#64›
        exact hFinishRej m0 ⟨workBs', hLen, bb_sep_of_eq hm0' (by ac_rfl)⟩
    · tactic =>
        obtain ⟨hCtxEq, _, _, _, hCap, hAigFit, hWorkFit,
          s0, hs0Ap, hs0Al, _, _, _, _, hs0Work, hs0Cap, hm0⟩ :=
          hInitNz ‹ctxAddr ≠ 0#64›
        subst hCtxEq
        let RPre : Mem 64 → Prop := bmcDescMem descPtr d ⋆ R
        have hm0' : (wcCtxMem d.work_ptr s0 ⋆ bytesMem d.aig_ptr aigBs ⋆
            region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
              (d.work_cap.toNat - wcCtxBytesNat) ⋆ RPre) m0 := by
          dsimp only [RPre]; exact bb_sep_of_eq hm0 (by ac_rfl)
        clear hm0
        sym =>
          fcall hHdr
          rename_i okH s1 m1 hHT hHF
          fsteps_nogrp
          · tactic =>
              obtain ⟨hdr, p1, hHdrP, hs1Eq, hMatch, hs1Pos⟩ := hHT ‹okH = true›
              have hs1W : s1.work_ptr = d.work_ptr ∧ s1.work_cap = d.work_cap := by
                rw [hs1Eq, hs0Work, hs0Cap]; exact ⟨rfl, rfl⟩
              have hS1MBd : s1.M.toNat ≤ wcAigerMaxMNat := by
                rw [hMatch.1]; exact hMatch.2.2.2.2.2.2.2.2.2.2.1
              rw [← hs1W.1, ← hs1W.2] at hm
              sym =>
                fcall hLayout
                rename_i okL m2 hLT hLF
                fsteps_nogrp
                · tactic =>
                    obtain ⟨s2, ln0, lr0, bd0, cn0, an0, vl0, st0, hPres, hPtrs2,
                      hLn0, hLr0, hBd0, hCn0, hAn0, hVl0, hSt0, hm2⟩ := hLT ‹okL = true›
                    have hP6 := hPres.2.2.2.2.2.2
                    have hs2Work : s2.work_ptr = d.work_ptr := hP6.1.trans hs1W.1
                    have hs2Cap : s2.work_cap = d.work_cap := hP6.2.1.trans hs1W.2
                    have hs2Ap : s2.aig_ptr = d.aig_ptr := by rw [hPres.1, hs1Eq, hs0Ap]
                    have hs2Al : s2.aig_len = d.aig_len := by rw [hPres.2.1, hs1Eq, hs0Al]
                    have hs2M : s2.M = s1.M := hP6.2.2.1
                    have hs2L : s2.L = s1.L := hP6.2.2.2.2.1
                    have hMatch2 : WcHdrMatch s2 hdr := wcHdrMatch_of_pres hPres hMatch
                    have hHdrP2 : parseAigerHdr19 aigBs = some (hdr, s2.aig_pos.toNat) := by
                      rw [hPres.2.2.1, hs1Pos]; exact hHdrP
                    sym =>
                      fcall hLoad
                      rename_i okA s3 ln1 lr1 bd1 cn1 an1 m3 hLn1 hLr1 hBd1 hCn1 hAn1
                        hAT pA hs3Eq
                      fsteps_nogrp
                      · tactic =>
                          obtain ⟨g, hParseG, hGI, hGL, hGO, hGA, hGM, hGBad, hGCons,
                            hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq⟩ := hAT ‹okA = true›
                          have hwfG : g.Wf := parseAiger19_wf hParseG
                          have hs3W : s3.work_ptr = d.work_ptr := by rw [hs3Eq, hs2Work]
                          have hs3Cap : s3.work_cap = d.work_cap := by rw [hs3Eq, hs2Cap]
                          have hPtrs3 : WcArenaPtrs s3 := by rw [hs3Eq]; exact hPtrs2
                          have hMatch3 : WcHdrMatch s3 hdr := by rw [hs3Eq]; exact hMatch2
                          have hGI3 : g.base.I = s3.I.toNat := by rw [hs3Eq]; exact hGI
                          have hGL3 : g.base.L = s3.L.toNat := by rw [hs3Eq]; exact hGL
                          have hGA3 : g.base.A = s3.A.toNat := by rw [hs3Eq]; exact hGA
                          have hGM3 : g.base.M = s3.M.toNat := by rw [hs3Eq]; exact hGM
                          have hGBad3 : g.badLits.size = s3.n_bad.toNat := by
                            rw [hs3Eq]; exact hGBad
                          have hGCons3 : g.cons.size = s3.C.toNat := by
                            rw [hs3Eq]; exact hGCons
                          have hLn3 : (wcU32List g.base.latchNext).length = s3.L.toNat := by
                            rw [wcU32List_length, hwfG.base_wf.latchNext_sz, hGL3]
                          have hLr3 : (wcRstBytes g.base.latchReset).length = s3.L.toNat := by
                            rw [wcRstBytes_length, hwfG.base_wf.latchReset_sz, hGL3]
                          have hBd3 : (wcU32List g.badLits).length = s3.n_bad.toNat := by
                            rw [wcU32List_length, hGBad3]
                          have hCn3 : (wcU32List g.cons).length = s3.C.toNat := by
                            rw [wcU32List_length, hGCons3]
                          have hAn3 : (wcAndsFlat g.base.ands).length = 2 * s3.A.toNat := by
                            rw [wcAndsFlat_length, hwfG.base_wf.ands_sz, hGA3]
                          have hVl3 : vl0.length = s3.M.toNat + 1 := by
                            rw [hs3Eq, hs2M]; exact hVl0
                          have hSt3 : st0.length = s3.L.toNat := by
                            rw [hs3Eq, hs2L]; exact hSt0
                          have hMBd3 : s3.M.toNat ≤ wcAigerMaxMNat := by
                            rw [hMatch3.1]; exact hMatch3.2.2.2.2.2.2.2.2.2.2.1
                          have hMSum3 : s3.M.toNat = s3.I.toNat + s3.L.toNat + s3.A.toNat := by
                            rw [hMatch3.1, hMatch3.2.1, hMatch3.2.2.1, hMatch3.2.2.2.2.1]
                            exact hMatch3.2.2.2.2.2.2.2.2.2.2.2
                          have hWFit3 : s3.work_ptr.toNat + s3.work_cap.toNat < 2 ^ 64 := by
                            rw [hs3W, hs3Cap]; exact hWorkFit
                          have hm3u := bmc_arena_unpack
                            (bb_sep_of_eq hm (by ac_rfl) :
                              (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                (bytesMem d.aig_ptr aigBs ⋆ RPre)) m3)
                          rw [hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq, hs3W] at hm3u
                          let RArena : Mem 64 → Prop :=
                            array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                            array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                            array (t := i32) s3.cons (wcU32List g.cons) ⋆
                            array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                            bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆ bmcPads s3 ⋆
                            bytesMem d.aig_ptr aigBs ⋆ R
                          have hm3b : (wcCtxMem d.work_ptr s3 ⋆ bmcDescMem descPtr d ⋆
                              region (bmcTail s3) (s3.work_cap.toNat - wcNeedBytes s3) ⋆
                              bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆ RArena) m3 := by
                            dsimp only [RArena, RPre] at hm3u ⊢; exact bb_sep_of_eq hm3u (by ac_rfl)
                          clear hm3u hm
                          sym =>
                            fcall hSetup
                            rename_i bxAddr m4 hSF hST
                            fsteps_nogrp
                            · ftactic =>
                                have hm4 := hSF ‹bxAddr = 0#64›
                                dsimp only [RArena] at hm4
                                rw [← hs3W] at hm4
                                obtain ⟨workBs', hWLen', hmW'⟩ := bmc_arena_collapse hPtrs3
                                  hLn3 hLr3 hBd3 hCn3 hAn3 hVl3 hSt3
                                  (bb_sep_of_eq hm4 (by ac_rfl) :
                                    (wcCtxMem s3.work_ptr s3 ⋆
                                      array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                                      bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                      array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                                      array (t := i32) s3.cons (wcU32List g.cons) ⋆
                                      array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                                      bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆
                                      bmcPads s3 ⋆
                                      region (bmcTail s3) (s3.work_cap.toNat - wcNeedBytes s3) ⋆
                                      (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ R)) m4)
                                rw [hs3Cap] at hWLen'
                                rw [hs3W] at hmW'
                                exact hFinishRej m4 ⟨workBs', hWLen', bb_sep_of_eq hmW' (by ac_rfl)⟩
                            · tactic =>
                                obtain ⟨hBxEq, b, lm0J, lm1J, gJ, oJ, hbProp, hbK, hPropLt, hKOut,
                                  hNPi, hBlk, hNodes, hTail, hLm0L, hLm1L, hGJL, hOJL, hm4⟩ :=
                                  hST ‹bxAddr ≠ 0#64›
                                subst hBxEq
                                have hRstSz : g.base.latchReset.size = s3.L.toNat := by
                                  rw [hwfG.base_wf.latchReset_sz, hGL3]
                                have hLNpi : s3.L.toNat ≤ b.n_pi.toNat := by
                                  rw [hNPi]; exact Nat.le_add_left _ _
                                have hNpiFit : b.n_pi.toNat + 1 < 2 ^ 32 := by
                                  have h1 : b.n_pi.toNat + 1 < 67108864 :=
                                    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNodes
                                  exact Nat.lt_trans h1 (by decide)
                                have hm4b : (wcCtxMem d.work_ptr s3 ⋆ bmcCtxMem (bmcTail s3) b ⋆
                                    bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                    array (t := i32) b.lm0 lm0J ⋆
                                    (bmcDescMem descPtr d ⋆ array (t := i32) b.lm1 lm1J ⋆
                                      array (t := i32) (b.gate0 - 20#64)
                                        (bmcHdrWords b.n_pi.toNat
                                          ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
                                      array (t := i32) b.gate0 gJ ⋆
                                      array (t := i32) b.out0 oJ ⋆
                                      region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
                                        (bmcRestBytes s3 b) ⋆ RArena)) m4 := by
                                  exact bb_sep_of_eq hm4 (by ac_rfl)
                                clear hm4
                                sym =>
                                  fcall hLmap0
                                  rename_i m5
                                  fsteps_nogrp
                                  tactic =>
                                    rw [bmcCtxMem_eq_At] at hm
                                    generalize hR5 :
                                      (wcCtxMem d.work_ptr s3 ⋆
                                        bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                        array (t := i32) b.lm0
                                          (wcU32List (Bmc.lmap0Of
                                            (b.n_pi.toNat + 1 - s3.L.toNat)
                                            g.base.latchReset)) ⋆
                                        (bmcDescMem descPtr d ⋆ array (t := i32) b.lm1 lm1J ⋆
                                          array (t := i32) (b.gate0 - 20#64)
                                            (bmcHdrWords b.n_pi.toNat
                                              ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
                                          array (t := i32) b.gate0 gJ ⋆
                                          array (t := i32) b.out0 oJ ⋆
                                          region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
                                            (bmcRestBytes s3 b) ⋆ RArena)) = R5
                                    have hm5 : (Eq ((toBmcCtx b).At (bmcTail s3)) ⋆ R5) m5 := by
                                      rw [← hR5]; framecalc using hm
                                    clear hm
                                    sym =>
                                      fsteps_nogrp
                                      tactic =>
                                        rw [← bmcCtxMem_eq_At, ← hR5] at hm5
                                        have hBlkG : b.blk.toNat = Bmc.blk g := by
                                          rw [hBlk, Bmc.blk, hGA3, hGCons3]
                                        have hOk : Bmc.ok g d.prop.toNat d.k.toNat = true := by
                                          simp only [Bmc.ok, Bool.and_eq_true, decide_eq_true_eq]
                                          refine ⟨⟨by rw [hGBad3]; exact hPropLt, hKOut⟩, ?_⟩
                                          rw [← hBlkG, Bmc.nPi, hGI3, hGL3, ← hNPi]
                                          exact hNodes
                                        have hCM : BmcCtxMatch b g d.prop.toNat d.k.toNat :=
                                          ⟨by rw [hNPi, Bmc.nPi, hGI3, hGL3], hBlkG,
                                            by rw [hbProp], by rw [hbK], hOk⟩
                                        have hWM : WcModelMatch s3 g :=
                                          ⟨hGI3, hGL3, hGA3, hGM3, hGBad3, hGCons3, hMBd3⟩
                                        have hLm0Eq : wcU32List (Bmc.lmap0Of
                                            (b.n_pi.toNat + 1 - s3.L.toNat) g.base.latchReset) =
                                            wcU32List (Bmc.lmapAt g d.k.toNat 0) := by
                                          simp only [Bmc.lmapAt, Bmc.lmap0]
                                          rw [hNPi, hGI3]
                                          congr 2
                                          exact (fun a b : Nat => by omega)
                                            ((d.k.toNat + 1) * g.base.I) s3.L.toNat
                                        rw [hLm0Eq] at hm5
                                        let RTail : Mem 64 → Prop :=
                                          bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆
                                          bmcPads s3 ⋆ bytesMem d.aig_ptr aigBs ⋆ R
                                        let RL : Mem 64 → Prop :=
                                          bmcDescMem descPtr d ⋆
                                          array (t := i32) (b.gate0 - 20#64)
                                            (bmcHdrWords b.n_pi.toNat
                                              ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
                                          region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
                                            (bmcRestBytes s3 b) ⋆ RTail
                                        have hmL : (wcCtxMem d.work_ptr s3 ⋆
                                            bmcCtxMem (bmcTail s3) b ⋆ bmcModelMem s3 g ⋆
                                            array (t := i32) b.lm0
                                              (wcU32List (Bmc.lmapAt g d.k.toNat 0)) ⋆
                                            array (t := i32) b.lm1 lm1J ⋆
                                            array (t := i32) b.gate0 gJ ⋆
                                            array (t := i32) b.out0 oJ ⋆ RL) m5 := by
                                          unfold bmcModelMem
                                          dsimp only [RL, RTail, RArena] at hm5 ⊢
                                          exact bb_sep_of_eq hm5 (by ac_rfl)
                                        clear hm5
                                        refine bmc_loop_wp Γ hFrame hwfG hWM hCM hLm1L
                                          (by rw [hGJL, hBlkG]) hOJL hmL ?_
                                        intro lmF lnF xs ys pl mF hxs hys hLL hpl hmF
                                        exact hQ true (b.gate0 - 20#64) pl mF
                                          (fun h => absurd h (by decide))
                                          (fun _ => bmc_build_finish hParseG hwfG hWM hCM hPtrs3
                                            hTail hs3W hs3Cap hWorkFit hxs hys hLL hVl3 hSt3
                                            hpl hmF)
                      · ftactic =>
                          obtain ⟨workBs', hWLen', hmW'⟩ := wcArenaMem_to_bytesMem
                            (by rw [hs3Eq]; exact hPtrs2)
                            (by rw [hs3Eq]; exact hLn1) (by rw [hs3Eq]; exact hLr1)
                            (by rw [hs3Eq]; exact hBd1) (by rw [hs3Eq]; exact hCn1)
                            (by rw [hs3Eq]; exact hAn1)
                            (by rw [hs3Eq, hs2M]; exact hVl0)
                            (by rw [hs3Eq, hs2L]; exact hSt0)
                            (bb_sep_of_eq hm (by ac_rfl) :
                              (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                                (bytesMem d.aig_ptr aigBs ⋆ RPre)) m3)
                          rw [hs3Eq, hs2Cap] at hWLen'
                          rw [hs3Eq, hs2Work] at hmW'
                          dsimp only [RPre] at hmW'
                          exact hFinishRej m3 ⟨workBs', hWLen', bb_sep_of_eq hmW' (by ac_rfl)⟩
                · ftactic =>
                    have hmF := hLF ‹okL = false›
                    obtain ⟨workBs', hWLen', hmW'⟩ := wcCtx_region_to_bytesMem
                      (by rw [hs1W.2]; exact hCap)
                      (bb_sep_of_eq hmF (by ac_rfl) :
                        (wcCtxMem s1.work_ptr s1 ⋆
                          region (s1.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                            (s1.work_cap.toNat - wcCtxBytesNat) ⋆
                          (bytesMem d.aig_ptr aigBs ⋆ RPre)) m2)
                    rw [hs1W.2] at hWLen'
                    rw [hs1W.1] at hmW'
                    dsimp only [RPre] at hmW'
                    exact hFinishRej m2 ⟨workBs', hWLen', bb_sep_of_eq hmW' (by ac_rfl)⟩
          · ftactic =>
              have hs1Eq := hHF ‹okH = false›
              rw [hs1Eq, ← hs0Work, ← hs0Cap] at hm
              obtain ⟨workBs', hWLen', hmW'⟩ := wcCtx_region_to_bytesMem
                (by rw [hs0Cap]; exact hCap)
                (bb_sep_of_eq hm (by ac_rfl) :
                  (wcCtxMem s0.work_ptr s0 ⋆
                    region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                      (s0.work_cap.toNat - wcCtxBytesNat) ⋆
                    (bytesMem d.aig_ptr aigBs ⋆ RPre)) m1)
              rw [hs0Cap] at hWLen'
              rw [hs0Work] at hmW'
              dsimp only [RPre] at hmW'
              exact hFinishRej m1 ⟨workBs', hWLen', bb_sep_of_eq hmW' (by ac_rfl)⟩

end LeanQbe.T.Examples.Cec.Bmc.Proofs
