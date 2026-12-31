/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceNewtonHelpersWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 2 Normal-Plane Newton Projector WP Proofs (`13`–`14`, 100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceNewtonWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `13`–`14`:
13. `vkst_newton_axis_delta_wp` (`brep_vkst_newton_axis_delta`)
14. `vkst_newton_project_step_wp` (`brep_vkst_newton_project_step`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 3. O(1) Head Combinators for Flat Newton Projector Stepping -/

private theorem vkst_nw_load64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {n : Nat} {k : Val i64 → Expr Val Cont [i64]}
    (hLd : loadVal m i64 (p + BitVec.ofNat 64 n) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .load i64 (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkst_nw_store64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p val : BitVec 64} {n : Nat} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 (p + BitVec.ofNat 64 n))
    (hk : wp Γ Q X k (storeMem m i64 (p + BitVec.ofNat 64 n) val)) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .store (t := i64) (.var val) (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨hOk, hk⟩

private theorem vkst_nw_store64_off_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {n v : Nat} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 (p + BitVec.ofNat 64 n))
    (hk : wp Γ Q X k (storeMem m i64 (p + BitVec.ofNat 64 n) (BitVec.ofNat 64 v))) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .store (t := i64) (.imm (OfNat.ofNat v)) (.var vA.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; exact ⟨hOk, hk⟩

private theorem vkst_nw_store64_0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p val : BitVec 64} {k : Expr Val Cont [i64]}
    (hOk : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p val)) :
    wp Γ Q X (.store (t := i64) (.var val) (.var p) k) m :=
  ⟨hOk, hk⟩

private theorem vkst_nw_eq0_ret3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {k : Expr Val Cont [i64]}
    (h0 : v = 0#64 → Q (3#64, ()) m) (hNe : v ≠ 0#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var v, .imm 0, ())) fun vc =>
      .jnz (.var vc.1) (.ret (.imm 3, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => h0 (of_decide_eq_true hc), fun hc => hNe (of_decide_eq_false hc)⟩

private theorem vkst_nw_ugt_imm_ret3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : BitVec 64} {k : Expr Val Cont [i64]}
    (hGt : lim.toNat < v.toNat → Q (3#64, ()) m)
    (hLe : v.toNat ≤ lim.toNat → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var v, .imm lim, ())) fun vc =>
      .jnz (.var vc.1) (.ret (.imm 3, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hGt (of_decide_eq_true hc),
    fun hc => hLe (Nat.le_of_not_lt (of_decide_eq_false hc))⟩

private theorem vkst_nw_ne1_ret_rc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hNe : rc ≠ 1#64 → Q (rc, ()) m) (h1 : rc = 1#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var rc, .imm 1, ())) fun vc =>
      .jnz (.var vc.1) (.ret (.var rc, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hNe (of_decide_eq_true hc),
    fun hc => h1 (by have := of_decide_eq_false hc; exact Decidable.of_not_not this)⟩

private theorem vkst_nw_ne1_ret6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hNe : rc ≠ 1#64 → Q (6#64, ()) m) (h1 : rc = 1#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var rc, .imm 1, ())) fun vc =>
      .jnz (.var vc.1) (.ret (.imm 6, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hNe (of_decide_eq_true hc),
    fun hc => h1 (by have := of_decide_eq_false hc; exact Decidable.of_not_not this)⟩

private theorem vkst_nw_sext_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {n : Nat} {v : VkabI128Model} {val : Int} {k : Expr Val Cont [i64]}
    (hLoLt : v.lo < 2 ^ 64) (hHi64 : vkstInI64 v.hi) (hVal : vkabI128Val v = val)
    (hLd : loadVal m i64 (p + BitVec.ofNat 64 n) = some (BitVec.ofInt 64 v.hi))
    (hFail : ¬ vkstInI64 val → Q (6#64, ()) m)
    (hOk : vkstInI64 val → BitVec.ofNat 64 v.lo = BitVec.ofInt 64 val → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm (OfNat.ofNat n), ())) fun vA =>
      .load i64 (.var vA.1) fun lHi =>
      .group (sig := [[i64]]) (fun _ => Blocks.cons (fun vE =>
        .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var lHi, .var vE.1, ())) fun vC =>
        .jnz (.var vC.1) (.ret (.imm 6, ())) k) Blocks.nil)
      (fun j => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var (BitVec.ofNat 64 v.lo), .imm 0, ()))
        fun vS => .jnz (.var vS.1)
          (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun vM => .jump j.1 (.var vM.1, ()))
          (.jump j.1 (.imm 0, ())))) m := by
  have hSext := hVal ▸ vkst_i128_hi_sext_iff hLoLt hHi64
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨BitVec.ofInt 64 v.hi, hLd, fun Js hJs => ?_⟩
  have hStep := hJs.1
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val] at hStep
  have hRun : ∀ e : BitVec 64,
      e = (if (BitVec.ofNat 64 v.lo).slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64) →
      Js.1 (e, ()) m := fun e he => by
    apply hStep (e, ()) m; subst he
    refine ⟨fun hc => hFail (mt hSext.1.mpr (of_decide_eq_true hc)), fun hc => ?_⟩
    have hEq := Decidable.of_not_not (of_decide_eq_false hc)
    exact hOk (hSext.1.mp hEq) (hSext.2 hEq)
  refine ⟨fun hS => hRun ((0 : BitVec 64) - 1#64) (by
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS; rw [ite_eq_left hS]),
    fun hS => hRun 0#64 (by
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS
      rw [ite_eq_right (by rw [hS]; decide)])⟩

private theorem vkst_nw_val_shift_ok {v : Int} (hv : vkstInI64 v)
    (h : (BitVec.ofInt 64 v + (1073741824 : BitVec 64)).toNat ≤ (2147483648 : BitVec 64).toNat) :
    vkstInVal v := by
  rw [BitVec.toNat_add, show (2147483648 : BitVec 64).toNat = 2147483648 from rfl,
    show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at h
  exact (vkst_bv64_shift_le_iff hv (B := 1073741824) (by omega)).mp h

private theorem vkst_nw_val_shift_fail {v : Int} (hv : vkstInI64 v)
    (h : (2147483648 : BitVec 64).toNat < (BitVec.ofInt 64 v + (1073741824 : BitVec 64)).toNat) :
    ¬ vkstInVal v := by
  intro hOk
  rw [BitVec.toNat_add, show (2147483648 : BitVec 64).toNat = 2147483648 from rfl,
    show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at h
  have := (vkst_bv64_shift_le_iff hv (B := 1073741824) (by omega)).mpr hOk; omega

private theorem vkst_nw_grad_shift_ok {v : Int} (hv : vkstInI64 v)
    (h : (BitVec.ofInt 64 v + (268435456 : BitVec 64)).toNat ≤ (536870912 : BitVec 64).toNat) :
    vkstInGrad v := by
  rw [BitVec.toNat_add, show (536870912 : BitVec 64).toNat = 536870912 from rfl,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at h
  exact (vkst_bv64_shift_le_iff hv (B := 268435456) (by omega)).mp h

private theorem vkst_nw_grad_shift_fail {v : Int} (hv : vkstInI64 v)
    (h : (536870912 : BitVec 64).toNat < (BitVec.ofInt 64 v + (268435456 : BitVec 64)).toNat) :
    ¬ vkstInGrad v := by
  intro hOk
  rw [BitVec.toNat_add, show (536870912 : BitVec 64).toNat = 536870912 from rfl,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at h
  have := (vkst_bv64_shift_le_iff hv (B := 268435456) (by omega)).mpr hOk; omega

private theorem vkst_nw_shift_imm_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v bnd spn : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : spn.toNat < (v + bnd).toNat → Q (6#64, ()) m)
    (hOk : (v + bnd).toNat ≤ spn.toNat → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var v, .imm bnd, ())) fun vS =>
      .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var vS.1, .imm spn, ())) fun vC =>
      .jnz (.var vC.1) (.ret (.imm 6, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hFail (of_decide_eq_true hc),
    fun hc => hOk (Nat.le_of_not_lt (of_decide_eq_false hc))⟩

private theorem vkst_nw_shift_var_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v bnd spn : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : spn.toNat < (v + bnd).toNat → Q (6#64, ()) m)
    (hOk : (v + bnd).toNat ≤ spn.toNat → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var v, .var bnd, ())) fun vS =>
      .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var vS.1, .var spn, ())) fun vC =>
      .jnz (.var vC.1) (.ret (.imm 6, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hFail (of_decide_eq_true hc),
    fun hc => hOk (Nat.le_of_not_lt (of_decide_eq_false hc))⟩

private theorem vkst_nw_rescale_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : Int} {qCur qOut : Nat} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hq1 : 1 ≤ qCur) (hq2 : qCur ≤ vkstMaxQ)
    (hqo1 : 1 ≤ qOut) (hqo2 : qOut ≤ vkstMaxQ)
    (hb : vkstInScaledQ qCur b) (hNe : qCur ≠ qOut)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (vkstRescaleCoord b qCur qOut), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (BitVec.ofInt 64 b), .var (BitVec.ofNat 64 qOut), ()))
      fun vS => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun vU =>
        .let_ (Op.mk (.lshr i64) (.var (BitVec.ofNat 64 qCur), .imm 1, ())) fun vH =>
        .let_ (Op.mk (.add i64) (.var vU.1, .var vH.1, ())) fun vA =>
        .let_ (Op.mk (.udiv 64) (.var vA.1, .var (BitVec.ofNat 64 qCur), ())) fun vR =>
        .group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil)
          (fun j2 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var vS.1, .imm 0, ())) fun vN =>
            .jnz (.var vN.1)
              (.let_ (Op.mk (.sub i64) (.imm 0, .var vR.1, ())) fun vNeg => .jump j2.1 (.var vNeg.1,
                ()))
              (.jump j2.1 (.var vR.1, ())))) Blocks.nil)
      (fun j1 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var vS.1, .imm 0, ())) fun vN =>
        .jnz (.var vN.1)
          (.let_ (Op.mk (.sub i64) (.imm 0, .var vS.1, ())) fun vNeg => .jump j1.1 (.var vNeg.1,
            ()))
          (.jump j1.1 (.var vS.1, ())))) m := by
  have hEq := (vkst_rescale_coord_wp_eq b qCur qOut hq1 hq2 hqo1 hqo2 hb).1 hNe
  have hqNe0 : BitVec.ofNat 64 qCur ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [vkst_bv64_ofNat_toNat (by unfold vkstMaxQ at hq2; omega)] at this
    simp at this; omega
  have hShrEq : BitVec.ofNat 64 qCur >>> ((1 : BitVec 64).toNat % 64) =
      BitVec.ofNat 64 qCur >>> (1 : Nat) := rfl
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, lift2, Arg.val]
  intro Js1 hJs1
  have hS1 := hJs1.1
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, lift2, Arg.val] at hS1
  have hU : ∀ u : BitVec 64,
      u = (if (BitVec.ofInt 64 b * BitVec.ofNat 64 qOut).slt 0#64 then
        0#64 - BitVec.ofInt 64 b * BitVec.ofNat 64 qOut
      else BitVec.ofInt 64 b * BitVec.ofNat 64 qOut) → Js1.1 (u, ()) m := fun u hu => by
    apply hS1 (u, ()) m
    refine ⟨hqNe0, fun Js2 hJs2 => ?_⟩
    have hS2 := hJs2.1
    refine ⟨fun hS => ?_, fun hS => ?_⟩
    · apply hS2 _ m
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS
      have hRes : (0 : BitVec 64) -
          (u + (BitVec.ofNat 64 qCur >>> ((1 : BitVec 64).toNat % 64))) / BitVec.ofNat 64 qCur =
          BitVec.ofInt 64 (vkstRescaleCoord b qCur qOut) := by
        rw [hShrEq, ← hEq, hu]; simp only [hS, ↓reduceIte]; rfl
      rw [hRes]; exact hk
    · apply hS2 _ m
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS
      have hRes : (u + (BitVec.ofNat 64 qCur >>> ((1 : BitVec 64).toNat % 64))) /
          BitVec.ofNat 64 qCur = BitVec.ofInt 64 (vkstRescaleCoord b qCur qOut) := by
        rw [hShrEq, ← hEq, hu]; simp only [hS, Bool.false_eq_true, ↓reduceIte]
      rw [hRes]; exact hk
  exact ⟨fun hS => hU _ (by
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS; rw [ite_eq_left hS]; rfl),
    fun hS => hU _ (by
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hS
      rw [ite_eq_right (by rw [hS]; decide)])⟩

private theorem vkst_nw_add_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m := hk

private theorem vkst_nw_add_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m := hk

private theorem vkst_nw_sub_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var a, .var b, ())) k) m := hk

private theorem vkst_nw_mul_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var a, .var b, ())) k) m := hk

private theorem vkst_nw_mul_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var a, .imm b, ())) k) m := hk

private theorem vkst_nw_mul_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm a, .var b, ())) k) m := hk

private theorem vkst_nw_load64_0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hLd : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (.var p) k) m := ⟨v, hLd, hk⟩

private theorem vkst_nw_ret_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} (hQ : Q (BitVec.ofNat 64 n, ()) m) :
    wp Γ Q X (.ret (.imm (OfNat.ofNat n), ())) m := hQ

private theorem vkst_nw_cmp_vi_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .imm b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

private theorem vkst_nw_cmp_vv_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp op i64 Ty.bool rfl) (.var a, .var b, ())) fun vc =>
      .jnz (.var vc.1) eT eF) m := ⟨hT, hF⟩

private theorem vkst_nw_ne1_ret3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hNe : rc ≠ 1#64 → Q (3#64, ()) m) (h1 : rc = 1#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var rc, .imm 1, ())) fun vc =>
      .jnz (.var vc.1) (.ret (.imm 3, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => hNe (of_decide_eq_true hc),
    fun hc => h1 (Decidable.of_not_not (of_decide_eq_false hc))⟩

private theorem vkst_nw_while_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64] → Expr Val Cont [i64]} {it : BitVec 64}
    (h : wp Γ Q X (body (it, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (it, ())) m := h

private theorem vkst_nw_join3_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [i64, i64, i64] → Expr Val Cont [i64]} {a b c : BitVec 64}
    (h : wp Γ Q X (body (a, b, c, ())) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here (a, b, c, ())) m := h

private theorem vkst_nw_join0_head {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Val [] → Expr Val Cont [i64]}
    (h : wp Γ Q X (body ()) m) :
    wp Γ Q X ((Blocks.cons body Blocks.nil).get Member.here ()) m := h

private theorem vkst_nw_store_i128_2 {p : BitVec 64} {v : Int} {S : Mem 64 → Prop} {mx : Mem 64}
    (hv : -(2 ^ 126 : Int) ≤ v ∧ v ≤ 2 ^ 126) (hmx : (VkstWord64Slots p 2 ⋆ S) mx) :
    let iv := vkabI128OfInt v
    storeOk mx i64 p ∧
    storeOk (storeMem mx i64 p (BitVec.ofNat 64 iv.lo)) i64 (p + 8#64) ∧
    (VkstI128At p iv ⋆ S)
      (storeMem (storeMem mx i64 p (BitVec.ofNat 64 iv.lo)) i64 (p + 8#64)
        (BitVec.ofInt 64 iv.hi)) := by
  have a := vkst_word64Slots_append p 1 1
  change VkstWord64Slots p 2 = (VkstWord64Slots p 1 ⋆ VkstWord64Slots (p + 8#64) 1) at a
  rw [a] at hmx
  obtain ⟨ok0, h1⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 (vkabI128OfInt v).lo)
    (fperm% hmx : (VkstWord64Slots p 1 ⋆ _) mx)
  obtain ⟨ok1, h2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 (vkabI128OfInt v).hi)
    (fperm% h1 : (VkstWord64Slots (p + 8#64) 1 ⋆ _) _)
  refine ⟨ok0, ok1, ?_⟩
  obtain ⟨ma, mb, hu, hdj, hC, hS⟩ :=
    sep_iff.mp (fperm% h2 : ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆ S) _)
  have hRng := vkst_i128_ofInt_range (v := v) ⟨by omega, by omega⟩
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hRng.1, hRng.2, hC⟩, hS⟩

/-! ## 4. Modular Sub-Expressions of `brep_vkst_newton_project_step` -/

private abbrev vkstNewtonRescaleExpr {L : List Ty → Type}
    (pSa pSb pCfg pOut qOut bndOut spnOut it : Val i64) (jLoop : L [i64])
    (qCur dxQ dyQ dzQ : Val i64) : Expr Val L [i64] :=
  .let_ (Op.mk (.add i64) (.var pOut, .imm 288, ())) fun v1 => .load i64 (.var v1.1) fun l2 =>
  .let_ (Op.mk (.add i64) (.var pOut, .imm 296, ())) fun v3 => .load i64 (.var v3.1) fun l4 =>
  .let_ (Op.mk (.add i64) (.var pOut, .imm 304, ())) fun v5 => .load i64 (.var v5.1) fun l6 =>
  .group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun v8 => .let_ (Op.mk (.sub i64)
  (.var v8.1, .var dxQ, ())) fun v9 => .let_ (Op.mk (.sub i64) (.var v8.2.1, .var dyQ, ()))
  fun v10 => .let_ (Op.mk (.sub i64) (.var v8.2.2.1, .var dzQ, ())) fun v11 => .let_ (Op.mk
  (.add i64) (.var v9.1, .var bndOut, ())) fun v12 => .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl)
  (.var v12.1, .var spnOut, ())) fun v13 => .jnz (.var v13.1) (.ret (.imm 6, ())) (.let_
  (Op.mk (.add i64) (.var v10.1, .var bndOut, ())) fun v14 => .let_ (Op.mk (.cmp .ugt i64
  Ty.bool rfl) (.var v14.1, .var spnOut, ())) fun v15 => .jnz (.var v15.1) (.ret (.imm 6, ()))
  (.let_ (Op.mk (.add i64) (.var v11.1, .var bndOut, ())) fun v16 => .let_ (Op.mk (.cmp .ugt
  i64 Ty.bool rfl) (.var v16.1, .var spnOut, ())) fun v17 => .jnz (.var v17.1) (.ret (.imm 6,
  ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 288, ())) fun v18 => .store (t := i64) (.var
  v9.1) (.var v18.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 296, ())) fun v19 => .store (t
  := i64) (.var v10.1) (.var v19.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 304, ())) fun
  v20 => .store (t := i64) (.var v11.1) (.var v20.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm
  312, ())) fun v21 => .store (t := i64) (.var qOut) (.var v21.1) (.let_ (Op.mk (.add i64)
  (.var it, .imm 1, ())) fun v22 => .let_ (Op.mk (.add i64) (.var pOut, .imm 288, ())) fun v23
  => .let_ (Op.mk (.add i64) (.var pOut, .imm 96, ())) fun v24 => .call (as := [i64, i64,
  i64]) (bs := [i64]) "brep_vkst_eval_surf_grad_q" (.var pSa, .var v23.1, .var v24.1, ()) fun
  v25 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v25.1, .imm 1, ())) fun v26 => .jnz
  (.var v26.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 288, ())) fun v27
  => .let_ (Op.mk (.add i64) (.var pOut, .imm 192, ())) fun v28 => .call (as := [i64, i64,
  i64]) (bs := [i64]) "brep_vkst_eval_surf_grad_q" (.var pSb, .var v27.1, .var v28.1, ()) fun
  v29 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v29.1, .imm 1, ())) fun v30 => .jnz
  (.var v30.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 96, ())) fun v31
  => .let_ (Op.mk (.add i64) (.var pOut, .imm 168, ())) fun v32 => .load i64 (.var v32.1) fun
  l33 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 8, ())) fun v34 => .load i64 (.var v34.1)
  fun l35 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 16, ())) fun v36 => .load i64 (.var
  v36.1) fun l37 => .call (as := [i64, i64, i64, i64]) (bs := [i64])
  "brep_vkst_i128_abs_le_tol" (.var v31.1, .var l33, .var l35, .var l37, ()) fun v38 => .let_
  (Op.mk (.add i64) (.var pOut, .imm 192, ())) fun v39 => .let_ (Op.mk (.add i64) (.var pOut,
  .imm 264, ())) fun v40 => .load i64 (.var v40.1) fun l41 => .let_ (Op.mk (.add i64) (.var
  pCfg, .imm 24, ())) fun v42 => .load i64 (.var v42.1) fun l43 => .let_ (Op.mk (.add i64)
  (.var pCfg, .imm 32, ())) fun v44 => .load i64 (.var v44.1) fun l45 => .call (as := [i64,
  i64, i64, i64]) (bs := [i64]) "brep_vkst_i128_abs_le_tol" (.var v39.1, .var l41, .var l43,
  .var l45, ()) fun v46 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var v38.1, .imm 1, ()))
  fun v47 => .jnz (.var v47.1) (.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var v46.1, .imm 1,
  ())) fun v48 => .jnz (.var v48.1) (.store (t := i64) (.var v9.1) (.var pOut) (.let_ (Op.mk
  (.add i64) (.var pOut, .imm 8, ())) fun v49 => .store (t := i64) (.var v10.1) (.var v49.1)
  (.let_ (Op.mk (.add i64) (.var pOut, .imm 16, ())) fun v50 => .store (t := i64) (.var v11.1)
  (.var v50.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 24, ())) fun v51 => .store (t := i64)
  (.var qOut) (.var v51.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 80, ())) fun v52 =>
  .store (t := i64) (.var v22.1) (.var v52.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 88,
  ())) fun v53 => .store (t := i64) (.imm 1) (.var v53.1) (.ret (.imm 1, ())))))))) (.jump
  jLoop (.var v22.1, ()))) (.jump jLoop (.var v22.1, ())))))))))))) Blocks.nil) fun j54 =>
  .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var qCur, .var qOut, ())) fun v55 => .jnz (.var
  v55.1) (.let_ (Op.mk (.mul i64) (.var l2, .var qOut, ())) fun v56 => .group (sig := [[i64]])
  (fun _ => Blocks.cons (fun v58 => .let_ (Op.mk (.lshr i64) (.var qCur, .imm 1, ())) fun v59
  => .let_ (Op.mk (.add i64) (.var v58.1, .var v59.1, ())) fun v60 => .let_ (Op.mk (.udiv 64)
  (.var v60.1, .var qCur, ())) fun v61 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun
  v63 => .let_ (Op.mk (.mul i64) (.var l4, .var qOut, ())) fun v64 => .group (sig := [[i64]])
  (fun _ => Blocks.cons (fun v66 => .let_ (Op.mk (.lshr i64) (.var qCur, .imm 1, ())) fun v67
  => .let_ (Op.mk (.add i64) (.var v66.1, .var v67.1, ())) fun v68 => .let_ (Op.mk (.udiv 64)
  (.var v68.1, .var qCur, ())) fun v69 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun
  v71 => .let_ (Op.mk (.mul i64) (.var l6, .var qOut, ())) fun v72 => .group (sig := [[i64]])
  (fun _ => Blocks.cons (fun v74 => .let_ (Op.mk (.lshr i64) (.var qCur, .imm 1, ())) fun v75
  => .let_ (Op.mk (.add i64) (.var v74.1, .var v75.1, ())) fun v76 => .let_ (Op.mk (.udiv 64)
  (.var v76.1, .var qCur, ())) fun v77 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun
  v79 => .jump j54.1 (.var v63.1, .var v71.1, .var v79.1, ())) Blocks.nil) fun j80 => .let_
  (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var v72.1, .imm 0, ())) fun v81 => .jnz (.var v81.1)
  (.let_ (Op.mk (.sub i64) (.imm 0, .var v77.1, ())) fun v82 => .jump j80.1 (.var v82.1, ()))
  (.jump j80.1 (.var v77.1, ()))) Blocks.nil) fun j83 => .let_ (Op.mk (.cmp .slt i64 Ty.bool
  rfl) (.var v72.1, .imm 0, ())) fun v84 => .jnz (.var v84.1) (.let_ (Op.mk (.sub i64) (.imm
  0, .var v72.1, ())) fun v85 => .jump j83.1 (.var v85.1, ())) (.jump j83.1 (.var v72.1, ())))
  Blocks.nil) fun j86 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var v64.1, .imm 0, ()))
  fun v87 => .jnz (.var v87.1) (.let_ (Op.mk (.sub i64) (.imm 0, .var v69.1, ())) fun v88 =>
  .jump j86.1 (.var v88.1, ())) (.jump j86.1 (.var v69.1, ()))) Blocks.nil) fun j89 => .let_
  (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var v64.1, .imm 0, ())) fun v90 => .jnz (.var v90.1)
  (.let_ (Op.mk (.sub i64) (.imm 0, .var v64.1, ())) fun v91 => .jump j89.1 (.var v91.1, ()))
  (.jump j89.1 (.var v64.1, ()))) Blocks.nil) fun j92 => .let_ (Op.mk (.cmp .slt i64 Ty.bool
  rfl) (.var v56.1, .imm 0, ())) fun v93 => .jnz (.var v93.1) (.let_ (Op.mk (.sub i64) (.imm
  0, .var v61.1, ())) fun v94 => .jump j92.1 (.var v94.1, ())) (.jump j92.1 (.var v61.1, ())))
  Blocks.nil) fun j95 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var v56.1, .imm 0, ()))
  fun v96 => .jnz (.var v96.1) (.let_ (Op.mk (.sub i64) (.imm 0, .var v56.1, ())) fun v97 =>
  .jump j95.1 (.var v97.1, ())) (.jump j95.1 (.var v56.1, ()))) (.jump j54.1 (.var l2, .var
  l4, .var l6, ()))

private abbrev vkstNewtonGramExpr {L : List Ty → Type}
    (pSa pSb pCfg pOut qOut bndOut spnOut it : Val i64) (jLoop : L [i64])
    (fa fb gax gay gaz gbx gby gbz : Val i64) : Expr Val L [i64] :=
  .let_ (Op.mk (.mul i64) (.var gax, .var gax, ())) fun v1 => .let_ (Op.mk (.mul i64) (.var
  gay, .var gay, ())) fun v2 => .let_ (Op.mk (.add i64) (.var v1.1, .var v2.1, ())) fun v3 =>
  .let_ (Op.mk (.mul i64) (.var gaz, .var gaz, ())) fun v4 => .let_ (Op.mk (.add i64) (.var
  v3.1, .var v4.1, ())) fun v5 => .let_ (Op.mk (.mul i64) (.var gax, .var gbx, ())) fun v6 =>
  .let_ (Op.mk (.mul i64) (.var gay, .var gby, ())) fun v7 => .let_ (Op.mk (.add i64) (.var
  v6.1, .var v7.1, ())) fun v8 => .let_ (Op.mk (.mul i64) (.var gaz, .var gbz, ())) fun v9 =>
  .let_ (Op.mk (.add i64) (.var v8.1, .var v9.1, ())) fun v10 => .let_ (Op.mk (.mul i64) (.var
  gbx, .var gbx, ())) fun v11 => .let_ (Op.mk (.mul i64) (.var gby, .var gby, ())) fun v12 =>
  .let_ (Op.mk (.add i64) (.var v11.1, .var v12.1, ())) fun v13 => .let_ (Op.mk (.mul i64)
  (.var gbz, .var gbz, ())) fun v14 => .let_ (Op.mk (.add i64) (.var v13.1, .var v14.1, ()))
  fun v15 => .let_ (Op.mk (.mul i64) (.var v5.1, .var v15.1, ())) fun v16 => .let_ (Op.mk
  (.add i64) (.var pOut, .imm 32, ())) fun v17 => .store (t := i64) (.var v16.1) (.var v17.1)
  (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var v5.1, .var v15.1, ())
  fun v18 => .let_ (Op.mk (.add i64) (.var pOut, .imm 40, ())) fun v19 => .store (t := i64)
  (.var v18.1) (.var v19.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 32, ())) fun v20 =>
  .let_ (Op.mk (.mul i64) (.var v10.1, .var v10.1, ())) fun v21 => .call (as := [i64, i64])
  (bs := [i64]) "brep_vkst_mul128_hi" (.var v10.1, .var v10.1, ()) fun v22 => .call (as :=
  [i64, i64, i64]) (bs := [i64]) "brep_vkst_sub_i128" (.var v20.1, .var v21.1, .var v22.1, ())
  fun _ => .let_ (Op.mk (.add i64) (.var pOut, .imm 40, ())) fun v24 => .load i64 (.var v24.1)
  fun l25 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l25, .imm 0, ())) fun v26 => .jnz
  (.var v26.1) (.ret (.imm 3, ())) (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_
  (Op.mk (.mul i64) (.var v15.1, .var fa, ())) fun v29 => .let_ (Op.mk (.add i64) (.var pOut,
  .imm 48, ())) fun v30 => .store (t := i64) (.var v29.1) (.var v30.1) (.call (as := [i64,
  i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var v15.1, .var fa, ()) fun v31 => .let_ (Op.mk
  (.add i64) (.var pOut, .imm 56, ())) fun v32 => .store (t := i64) (.var v31.1) (.var v32.1)
  (.let_ (Op.mk (.add i64) (.var pOut, .imm 48, ())) fun v33 => .let_ (Op.mk (.mul i64) (.var
  v10.1, .var fb, ())) fun v34 => .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi"
  (.var v10.1, .var fb, ()) fun v35 => .call (as := [i64, i64, i64]) (bs := [i64])
  "brep_vkst_sub_i128" (.var v33.1, .var v34.1, .var v35.1, ()) fun _ => .let_ (Op.mk (.mul
  i64) (.var v5.1, .var fb, ())) fun v37 => .let_ (Op.mk (.add i64) (.var pOut, .imm 64, ()))
  fun v38 => .store (t := i64) (.var v37.1) (.var v38.1) (.call (as := [i64, i64]) (bs :=
  [i64]) "brep_vkst_mul128_hi" (.var v5.1, .var fb, ()) fun v39 => .let_ (Op.mk (.add i64)
  (.var pOut, .imm 72, ())) fun v40 => .store (t := i64) (.var v39.1) (.var v40.1) (.let_
  (Op.mk (.add i64) (.var pOut, .imm 64, ())) fun v41 => .let_ (Op.mk (.mul i64) (.var v10.1,
  .var fa, ())) fun v42 => .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var
  v10.1, .var fa, ()) fun v43 => .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_sub_i128"
  (.var v41.1, .var v42.1, .var v43.1, ()) fun _ => .let_ (Op.mk (.add i64) (.var pOut, .imm
  312, ())) fun v45 => .load i64 (.var v45.1) fun l46 => .let_ (Op.mk (.add i64) (.var pOut,
  .imm 32, ())) fun v47 => .let_ (Op.mk (.add i64) (.var pOut, .imm 320, ())) fun v48 => .call
  (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_mul_i128_i64" (.var v47.1, .var l46, .var
  v48.1, ()) fun _ => .call (as := [i64, i64, i64, i64]) (bs := [i64])
  "brep_vkst_newton_axis_delta" (.var pOut, .var gax, .var gbx, .var qOut, ()) fun v50 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkst_newton_axis_delta" (.var pOut,
  .var gay, .var gby, .var qOut, ()) fun v51 => .call (as := [i64, i64, i64, i64]) (bs :=
  [i64]) "brep_vkst_newton_axis_delta" (.var pOut, .var gaz, .var gbz, .var qOut, ()) fun v52
  => (vkstNewtonRescaleExpr pSa pSb pCfg pOut qOut bndOut spnOut it jLoop l46 v50.1 v51.1
  v52.1)))))) Blocks.nil) fun j53 => .let_ (Op.mk (.add i64) (.var pOut, .imm 40, ())) fun v54
  => .load i64 (.var v54.1) fun l55 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var l55, .imm
  0, ())) fun v56 => .jnz (.var v56.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 32, ())) fun
  v57 => .load i64 (.var v57.1) fun l58 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var l58,
  .imm 0, ())) fun v59 => .jnz (.var v59.1) (.ret (.imm 3, ())) (.jump j53.1 ())) (.jump j53.1
  ()))))

private abbrev vkstNewtonLoopExpr {L : List Ty → Type}
    (pSa pSb pCfg pOut qOut maxIt bndOut spnOut : Val i64) : Expr Val L [i64] :=
  .group (sig := [[i64]]) (fun j1 => Blocks.cons (fun v2 => .let_ (Op.mk (.cmp .ult i64
  Ty.bool rfl) (.var v2.1, .var maxIt, ())) fun v3 => .jnz (.var v3.1) (.let_ (Op.mk (.add
  i64) (.var pOut, .imm 288, ())) fun v4 => .let_ (Op.mk (.add i64) (.var pOut, .imm 96, ()))
  fun v5 => .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_eval_surf_grad_q" (.var
  pSa, .var v4.1, .var v5.1, ()) fun v6 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v6.1,
  .imm 1, ())) fun v7 => .jnz (.var v7.1) (.ret (.var v6.1, ())) (.let_ (Op.mk (.add i64)
  (.var pOut, .imm 288, ())) fun v8 => .let_ (Op.mk (.add i64) (.var pOut, .imm 192, ())) fun
  v9 => .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_eval_surf_grad_q" (.var pSb,
  .var v8.1, .var v9.1, ()) fun v10 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v10.1,
  .imm 1, ())) fun v11 => .jnz (.var v11.1) (.ret (.var v10.1, ())) (.let_ (Op.mk (.add i64)
  (.var pOut, .imm 96, ())) fun v12 => .load i64 (.var v12.1) fun l13 => .let_ (Op.mk (.add
  i64) (.var pOut, .imm 192, ())) fun v14 => .load i64 (.var v14.1) fun l15 => .let_ (Op.mk
  (.add i64) (.var pOut, .imm 112, ())) fun v16 => .load i64 (.var v16.1) fun l17 => .let_
  (Op.mk (.add i64) (.var pOut, .imm 128, ())) fun v18 => .load i64 (.var v18.1) fun l19 =>
  .let_ (Op.mk (.add i64) (.var pOut, .imm 144, ())) fun v20 => .load i64 (.var v20.1) fun l21
  => .let_ (Op.mk (.add i64) (.var pOut, .imm 208, ())) fun v22 => .load i64 (.var v22.1) fun
  l23 => .let_ (Op.mk (.add i64) (.var pOut, .imm 224, ())) fun v24 => .load i64 (.var v24.1)
  fun l25 => .let_ (Op.mk (.add i64) (.var pOut, .imm 240, ())) fun v26 => .load i64 (.var
  v26.1) fun l27 => .let_ (Op.mk (.add i64) (.var pOut, .imm 104, ())) fun v28 => .load i64
  (.var v28.1) fun l29 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v31 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l29, .var v31.1, ())) fun v32 => .jnz (.var v32.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 200, ())) fun v33 => .load i64
  (.var v33.1) fun l34 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v36 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l34, .var v36.1, ())) fun v37 => .jnz (.var v37.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 120, ())) fun v38 => .load i64
  (.var v38.1) fun l39 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v41 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l39, .var v41.1, ())) fun v42 => .jnz (.var v42.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 136, ())) fun v43 => .load i64
  (.var v43.1) fun l44 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v46 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l44, .var v46.1, ())) fun v47 => .jnz (.var v47.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 152, ())) fun v48 => .load i64
  (.var v48.1) fun l49 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v51 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l49, .var v51.1, ())) fun v52 => .jnz (.var v52.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 216, ())) fun v53 => .load i64
  (.var v53.1) fun l54 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v56 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l54, .var v56.1, ())) fun v57 => .jnz (.var v57.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 232, ())) fun v58 => .load i64
  (.var v58.1) fun l59 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v61 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l59, .var v61.1, ())) fun v62 => .jnz (.var v62.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pOut, .imm 248, ())) fun v63 => .load i64
  (.var v63.1) fun l64 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun v66 => .let_
  (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var l64, .var v66.1, ())) fun v67 => .jnz (.var v67.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var l13, .imm 1073741824, ())) fun v68 =>
  .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var v68.1, .imm 2147483648, ())) fun v69 => .jnz
  (.var v69.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var l15, .imm 1073741824, ()))
  fun v70 => .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var v70.1, .imm 2147483648, ())) fun
  v71 => .jnz (.var v71.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var l17, .imm
  268435456, ())) fun v72 => .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var v72.1, .imm
  536870912, ())) fun v73 => .jnz (.var v73.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64)
  (.var l19, .imm 268435456, ())) fun v74 => .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var
  v74.1, .imm 536870912, ())) fun v75 => .jnz (.var v75.1) (.ret (.imm 6, ())) (.let_ (Op.mk
  (.add i64) (.var l21, .imm 268435456, ())) fun v76 => .let_ (Op.mk (.cmp .ugt i64 Ty.bool
  rfl) (.var v76.1, .imm 536870912, ())) fun v77 => .jnz (.var v77.1) (.ret (.imm 6, ()))
  (.let_ (Op.mk (.add i64) (.var l23, .imm 268435456, ())) fun v78 => .let_ (Op.mk (.cmp .ugt
  i64 Ty.bool rfl) (.var v78.1, .imm 536870912, ())) fun v79 => .jnz (.var v79.1) (.ret (.imm
  6, ())) (.let_ (Op.mk (.add i64) (.var l25, .imm 268435456, ())) fun v80 => .let_ (Op.mk
  (.cmp .ugt i64 Ty.bool rfl) (.var v80.1, .imm 536870912, ())) fun v81 => .jnz (.var v81.1)
  (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var l27, .imm 268435456, ())) fun v82 =>
  .let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (.var v82.1, .imm 536870912, ())) fun v83 => .jnz
  (.var v83.1) (.ret (.imm 6, ())) (vkstNewtonGramExpr pSa pSb pCfg pOut qOut bndOut spnOut
  v2.1 j1.1 l13 l15 l17 l19 l21 l23 l25 l27)))))))))) Blocks.nil) fun j84 => .let_ (Op.mk
  (.cmp .slt i64 Ty.bool rfl) (.var l27, .imm 0, ())) fun v85 => .jnz (.var v85.1) (.let_
  (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun v86 => .jump j84.1 (.var v86.1, ())) (.jump
  j84.1 (.imm 0, ())))) Blocks.nil) fun j87 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var
  l25, .imm 0, ())) fun v88 => .jnz (.var v88.1) (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1,
  ())) fun v89 => .jump j87.1 (.var v89.1, ())) (.jump j87.1 (.imm 0, ())))) Blocks.nil) fun
  j90 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l23, .imm 0, ())) fun v91 => .jnz
  (.var v91.1) (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun v92 => .jump j90.1 (.var
  v92.1, ())) (.jump j90.1 (.imm 0, ())))) Blocks.nil) fun j93 => .let_ (Op.mk (.cmp .slt i64
  Ty.bool rfl) (.var l21, .imm 0, ())) fun v94 => .jnz (.var v94.1) (.let_ (Op.mk (.sub i64)
  (.imm 0, .imm 1, ())) fun v95 => .jump j93.1 (.var v95.1, ())) (.jump j93.1 (.imm 0, ()))))
  Blocks.nil) fun j96 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l19, .imm 0, ())) fun
  v97 => .jnz (.var v97.1) (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun v98 => .jump
  j96.1 (.var v98.1, ())) (.jump j96.1 (.imm 0, ())))) Blocks.nil) fun j99 => .let_ (Op.mk
  (.cmp .slt i64 Ty.bool rfl) (.var l17, .imm 0, ())) fun v100 => .jnz (.var v100.1) (.let_
  (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun v101 => .jump j99.1 (.var v101.1, ())) (.jump
  j99.1 (.imm 0, ())))) Blocks.nil) fun j102 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var
  l15, .imm 0, ())) fun v103 => .jnz (.var v103.1) (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1,
  ())) fun v104 => .jump j102.1 (.var v104.1, ())) (.jump j102.1 (.imm 0, ())))) Blocks.nil)
  fun j105 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l13, .imm 0, ())) fun v106 =>
  .jnz (.var v106.1) (.let_ (Op.mk (.sub i64) (.imm 0, .imm 1, ())) fun v107 => .jump j105.1
  (.var v107.1, ())) (.jump j105.1 (.imm 0, ()))))) (.let_ (Op.mk (.add i64) (.var pOut, .imm
  288, ())) fun v108 => .load i64 (.var v108.1) fun l109 => .store (t := i64) (.var l109)
  (.var pOut) (.let_ (Op.mk (.add i64) (.var pOut, .imm 296, ())) fun v110 => .load i64 (.var
  v110.1) fun l111 => .let_ (Op.mk (.add i64) (.var pOut, .imm 8, ())) fun v112 => .store (t
  := i64) (.var l111) (.var v112.1) (.let_ (Op.mk (.add i64) (.var pOut, .imm 304, ())) fun
  v113 => .load i64 (.var v113.1) fun l114 => .let_ (Op.mk (.add i64) (.var pOut, .imm 16,
  ())) fun v115 => .store (t := i64) (.var l114) (.var v115.1) (.let_ (Op.mk (.add i64) (.var
  pOut, .imm 24, ())) fun v116 => .store (t := i64) (.var qOut) (.var v116.1) (.let_ (Op.mk
  (.add i64) (.var pOut, .imm 80, ())) fun v117 => .store (t := i64) (.var v2.1) (.var v117.1)
  (.let_ (Op.mk (.add i64) (.var pOut, .imm 88, ())) fun v118 => .store (t := i64) (.imm 0)
  (.var v118.1) (.ret (.imm 6, ()))))))))) Blocks.nil) fun j119 => .jump j119.1 (.imm 0, ())

private theorem vkst_nw_div_bound {a d : Int} :
    -(2 ^ 26 : Int) ≤ vkstDivRound128 a d ∧ vkstDivRound128 a d ≤ 2 ^ 26 := by
  unfold vkstDivRound128; dsimp only
  generalize hq : a.natAbs / d.natAbs = q
  by_cases h1 : vkstDivCap < q
  · rw [ite_eq_left h1]; by_cases h3 : a < 0 <;> simp [h3, vkstDivSentinel]
  · rw [ite_eq_right h1]
    have hqLe : q ≤ 8388608 := by unfold vkstDivCap at h1; omega
    by_cases h2 : d.natAbs ≤ 2 * (a.natAbs % d.natAbs)
    · rw [ite_eq_left h2]; by_cases h3 : a < 0 <;> (simp only [h3, ↓reduceIte]; omega)
    · rw [ite_eq_right h2]; by_cases h3 : a < 0 <;> (simp only [h3, ↓reduceIte]; omega)

private theorem vkst_nw_rescale_bound {v : Int} {qCur qOut : Nat}
    (hq1 : 1 ≤ qCur) (hq2 : qCur ≤ vkstMaxQ) (hqo2 : qOut ≤ vkstMaxQ) (hv : vkstInScaledQ qCur v) :
    -(2 ^ 33 : Int) ≤ vkstRescaleCoord v qCur qOut ∧ vkstRescaleCoord v qCur qOut ≤ 2 ^ 33 := by
  unfold vkstRescaleCoord; unfold vkstInScaledQ vkstCoordBound at hv; unfold vkstMaxQ at hq2 hqo2
  by_cases heq : qCur = qOut
  · rw [ite_eq_left heq]; omega
  · rw [ite_eq_right heq]; dsimp only
    have hm := vkst_int_mul_bound (a := v) (b := (qOut : Int))
      (A := 16384 * 256) (B := 256) (by omega) (by omega)
    have hna : (v * (qOut : Int)).natAbs ≤ 16384 * 256 * 256 := by omega
    have hd := Nat.div_le_self ((v * (qOut : Int)).natAbs + qCur / 2) qCur
    have hrLe : ((v * (qOut : Int)).natAbs + qCur / 2) / qCur ≤ 2 ^ 32 := by omega
    generalize hr : ((v * (qOut : Int)).natAbs + qCur / 2) / qCur = r at hrLe ⊢
    by_cases hs : v * (qOut : Int) < 0
    · rw [ite_eq_left hs]; omega
    · rw [ite_eq_right hs]; omega

private theorem vkst_nw_mback {pOut : BitVec 64} {cur : VkstRatPt3Model}
    {detG alphaNum betaNum qCur : Int} {mR m : Mem 64}
    (hMem : (VkstWord64Slots pOut 4 ⋆ VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
      VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
      VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
      VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
      VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
      VkstRatPt3At (pOut + 288#64) cur ⋆
      VkstI128At (pOut + 320#64) (vkabI128OfInt (detG * qCur)) ⋆
      VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m) :
    (VkstWord64Slots pOut 46 ⋆ Eq mR) m := by
  have s1 := vkst_word64Slots_of_i128At (fperm% hMem : (VkstI128At (pOut + 32#64) _ ⋆ _) m)
  have s2 := vkst_word64Slots_of_i128At (fperm% s1 : (VkstI128At (pOut + 48#64) _ ⋆ _) m)
  have s3 := vkst_word64Slots_of_i128At (fperm% s2 : (VkstI128At (pOut + 64#64) _ ⋆ _) m)
  have s4 := vkst_word64Slots_of_i128At (fperm% s3 : (VkstI128At (pOut + 320#64) _ ⋆ _) m)
  have s12 : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
      VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) cur ⋆
      VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m := by
    rw [vkst_newton_slots_split12 pOut, vkst_newton_slots_split6 (pOut + 320#64)]
    simp only [BitVec.add_assoc]; fperm s4
  exact vkst_newton_recover_46 s12

private theorem vkst_nw_shift_fail {qOut : Nat} {v : Int} (hqo2 : qOut ≤ vkstMaxQ)
    (hv : vkstInI64 v)
    (hGt : (BitVec.ofNat 64 (2 * (16384 * qOut))).toNat <
      (BitVec.ofInt 64 v + BitVec.ofNat 64 (16384 * qOut)).toNat) :
    ¬ vkstInScaledQ qOut v := fun hIn => by
  unfold vkstInScaledQ vkstCoordBound at hIn
  have hB : 16384 * qOut < 2 ^ 60 := by unfold vkstMaxQ at hqo2; omega
  rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega),
    vkst_bv64_ofNat_toNat (by omega)] at hGt
  have := (vkst_bv64_shift_le_iff hv (B := 16384 * qOut) hB).mpr ⟨by omega, by omega⟩; omega

private theorem vkst_nw_shift_ok {qOut : Nat} {v : Int} (hqo2 : qOut ≤ vkstMaxQ)
    (hv : vkstInI64 v)
    (hLe : (BitVec.ofInt 64 v + BitVec.ofNat 64 (16384 * qOut)).toNat ≤
      (BitVec.ofNat 64 (2 * (16384 * qOut))).toNat) :
    vkstInScaledQ qOut v := by
  have hB : 16384 * qOut < 2 ^ 60 := by unfold vkstMaxQ at hqo2; omega
  rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega),
    vkst_bv64_ofNat_toNat (by omega)] at hLe
  have := (vkst_bv64_shift_le_iff hv (B := 16384 * qOut) hB).mp hLe
  unfold vkstInScaledQ vkstCoordBound; omega

private theorem vkst_nw_ok_finish {Q : Post [i64]} {sa sb : VkabSurfModel}
    {p0 : VkstRatPt3Model} {cfg : VkstNewtonCfgModel} {pOut it : BitVec 64}
    {nx ny nz detG alphaNum betaNum qCur : Int} {gaOut gbOut : VkstSurfGradOutModel}
    {R : Mem 64 → Prop} {mR m11 : Mem 64}
    (hRmR : R mR) (hqo64 : cfg.qOut < 2 ^ 64) (_hmi2 : cfg.maxIters ≤ vkstMaxNewtonIters)
    (_hitLt : it.toNat < cfg.maxIters) (hit1 : (it + 1#64).toNat = it.toNat + 1)
    (hnx64 : vkstInI64 nx) (hny64 : vkstInI64 ny) (hnz64 : vkstInI64 nz)
    (hLoopEq : (vkstOk, (⟨⟨nx, ny, nz, cfg.qOut⟩, vkabI128OfInt detG, vkabI128OfInt alphaNum,
      vkabI128OfInt betaNum, it.toNat + 1, 1⟩ : VkstNewtonOutModel)) =
      vkstNewtonProjectEval sa sb p0 cfg)
    (hPostH : VkstHold (let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
      if rc = vkstOk then ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
      else ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hm11 : (VkstWord64Slots pOut 4 ⋆ VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
      VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
      VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
      VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
      VkstSurfGradOutAt (pOut + 96#64) gaOut ⋆ VkstSurfGradOutAt (pOut + 192#64) gbOut ⋆
      VkstRatPt3At (pOut + 288#64) ⟨nx, ny, nz, cfg.qOut⟩ ⋆
      VkstI128At (pOut + 320#64) (vkabI128OfInt (detG * qCur)) ⋆
      VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m11) :
    let m1 := storeMem m11 i64 pOut (BitVec.ofInt 64 nx)
    let m2 := storeMem m1 i64 (pOut + 8#64) (BitVec.ofInt 64 ny)
    let m3 := storeMem m2 i64 (pOut + 16#64) (BitVec.ofInt 64 nz)
    let m4 := storeMem m3 i64 (pOut + 24#64) (BitVec.ofNat 64 cfg.qOut)
    let m5 := storeMem m4 i64 (pOut + 80#64) (it + (1 : BitVec 64))
    let m6 := storeMem m5 i64 (pOut + 88#64) 1#64
    storeOk m11 i64 pOut ∧ storeOk m1 i64 (pOut + 8#64) ∧ storeOk m2 i64 (pOut + 16#64) ∧
    storeOk m3 i64 (pOut + 24#64) ∧ storeOk m4 i64 (pOut + 80#64) ∧
    storeOk m5 i64 (pOut + 88#64) ∧ Q (1#64, ()) m6 := by
  have hP4 : VkstWord64Slots pOut 4 =
      (VkstWord64Slots pOut 1 ⋆ VkstWord64Slots (pOut + 8#64) 1 ⋆
       VkstWord64Slots (pOut + 16#64) 1 ⋆ VkstWord64Slots (pOut + 24#64) 1) := by
    have a1 := vkst_word64Slots_append pOut 1 3
    have a2 := vkst_word64Slots_append (pOut + 8#64) 1 2
    have a3 := vkst_word64Slots_append (pOut + 16#64) 1 1
    simp only [BitVec.add_assoc] at a2 a3
    change VkstWord64Slots (pOut + 8#64) 3 =
      (VkstWord64Slots (pOut + 8#64) 1 ⋆ VkstWord64Slots (pOut + 16#64) 2) at a2
    change VkstWord64Slots (pOut + 16#64) 2 =
      (VkstWord64Slots (pOut + 16#64) 1 ⋆ VkstWord64Slots (pOut + 24#64) 1) at a3
    rw [a1, a2, a3]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hP4] at hm11
  obtain ⟨okO0, mo0⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 nx)
    (fperm% hm11 : (VkstWord64Slots pOut 1 ⋆ _) m11)
  obtain ⟨okO1, mo1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 ny)
    (fperm% mo0 : (VkstWord64Slots (pOut + 8#64) 1 ⋆ _) _)
  obtain ⟨okO2, mo2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 nz)
    (fperm% mo1 : (VkstWord64Slots (pOut + 16#64) 1 ⋆ _) _)
  obtain ⟨okO3, mo3⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.qOut)
    (fperm% mo2 : (VkstWord64Slots (pOut + 24#64) 1 ⋆ _) _)
  obtain ⟨okO4, mo4⟩ := vkst_word64Slots_one_store (it + (1 : BitVec 64))
    (fperm% mo3 : (VkstWord64Slots (pOut + 80#64) 1 ⋆ _) _)
  obtain ⟨okO5, mo5⟩ := vkst_word64Slots_one_store 1#64
    (fperm% mo4 : (VkstWord64Slots (pOut + 88#64) 1 ⋆ _) _)
  refine ⟨okO0, okO1, okO2, okO3, okO4, okO5, ?_⟩
  have hP := hPostH.val; rw [← hLoopEq] at hP; dsimp only at hP
  rw [ite_eq_left rfl] at hP; apply hP
  have sGa := vkst_word64Slots_of_surfGradOutAt
    (fperm% mo5 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) _)
  have sGb := vkst_word64Slots_of_surfGradOutAt
    (fperm% sGa : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) _)
  have sCur := vkst_word64Slots_of_ratPt3At
    (fperm% sGb : (VkstRatPt3At (pOut + 288#64) _ ⋆ _) _)
  have sDen := vkst_word64Slots_of_i128At
    (fperm% sCur : (VkstI128At (pOut + 320#64) _ ⋆ _) _)
  have h34 : VkstWord64Slots (pOut + 96#64) 34 =
      (VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
       VkstWord64Slots (pOut + 288#64) 4 ⋆ VkstWord64Slots (pOut + 320#64) 2 ⋆
       VkstWord64Slots (pOut + 336#64) 4) := by
    have a1 := vkst_word64Slots_append (pOut + 96#64) 12 22
    have a2 := vkst_word64Slots_append (pOut + 192#64) 12 10
    have a3 := vkst_word64Slots_append (pOut + 288#64) 4 6
    have a4 := vkst_word64Slots_append (pOut + 320#64) 2 4
    simp only [BitVec.add_assoc] at a1 a2 a3 a4
    change VkstWord64Slots (pOut + 96#64) 34 =
      (VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 22) at a1
    change VkstWord64Slots (pOut + 192#64) 22 =
      (VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstWord64Slots (pOut + 288#64) 10) at a2
    change VkstWord64Slots (pOut + 288#64) 10 =
      (VkstWord64Slots (pOut + 288#64) 4 ⋆ VkstWord64Slots (pOut + 320#64) 6) at a3
    change VkstWord64Slots (pOut + 320#64) 6 =
      (VkstWord64Slots (pOut + 320#64) 2 ⋆ VkstWord64Slots (pOut + 336#64) 4) at a4
    rw [a1, a2, a3, a4]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  have hitBv : it + (1 : BitVec 64) = BitVec.ofNat 64 (it.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hLt := (it + 1#64).isLt
    rw [show (1 : BitVec 64) = 1#64 from rfl, hit1, vkst_bv64_ofNat_toNat (by omega)]
  rw [hitBv] at sDen
  obtain ⟨mOa, mOb, huO, hdjO, hOC, hOR⟩ := sep_iff.mp
    (fperm% sDen : ((cell64 pOut _ ⋆ cell64 (pOut + 8#64) _ ⋆
      cell64 (pOut + 16#64) _ ⋆ cell64 (pOut + 24#64) _) ⋆ _) _)
  have hPAt : VkstRatPt3At pOut ⟨nx, ny, nz, cfg.qOut⟩ mOa := ⟨hnx64, hny64, hnz64, hqo64, hOC⟩
  have hAll1 := sep_iff.mpr ⟨mOa, mOb, huO, hdjO, hPAt, hOR⟩
  have hAll2 : ((VkstRatPt3At pOut ⟨nx, ny, nz, cfg.qOut⟩ ⋆
      VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
      VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
      VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
      cell64 (pOut + 80#64) (BitVec.ofNat 64 (it.toNat + 1)) ⋆
      cell64 (pOut + 88#64) 1#64 ⋆ VkstWord64Slots (pOut + 96#64) 34) ⋆ Eq mR)
      (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m11 i64 pOut
        (BitVec.ofInt 64 nx)) i64 (pOut + 8#64) (BitVec.ofInt 64 ny))
        i64 (pOut + 16#64) (BitVec.ofInt 64 nz)) i64 (pOut + 24#64) (BitVec.ofNat 64 cfg.qOut))
        i64 (pOut + 80#64) (BitVec.ofNat 64 (it.toNat + 1))) i64 (pOut + 88#64) 1#64) := by
    rw [h34]; fperm hAll1
  obtain ⟨mFa, mFb, huF, hdjF, hFC, rfl⟩ := sep_iff.mp hAll2
  have hLt := (it + 1#64).isLt
  rw [hitBv]
  exact sep_iff.mpr ⟨mFa, mR, huF, hdjF,
    ⟨by dsimp only; omega, by dsimp only; decide, hFC⟩, hRmR⟩

/-! ## 5. Modular WP Proofs for `brep_vkst_newton_project_step` (4 Focused Helpers) -/

private theorem vkst_newton_rescale_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {p0 cur : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {pSa pSb pCfg pOut it : BitVec 64} {jLoop : Cont [i64]}
    {R : Mem 64 → Prop} {mR : Mem 64}
    {gax gay gaz gbx gby gbz detG alphaNum betaNum : Int}
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR) (hRmR : R mR)
    (hNna : ¬ (pSa = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 96#64 = 0#64))
    (hNnb : ¬ (pSb = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 192#64 = 0#64))
    (hqo64 : cfg.qOut < 2 ^ 64) (htan64 : cfg.tolANum < 2 ^ 64) (htad64 : cfg.tolADen < 2 ^ 64)
    (htbn64 : cfg.tolBNum < 2 ^ 64) (htbd64 : cfg.tolBDen < 2 ^ 64)
    (lTan : loadVal mR i64 (pCfg + 8#64) = some (BitVec.ofNat 64 cfg.tolANum))
    (lTad : loadVal mR i64 (pCfg + 16#64) = some (BitVec.ofNat 64 cfg.tolADen))
    (lTbn : loadVal mR i64 (pCfg + 24#64) = some (BitVec.ofNat 64 cfg.tolBNum))
    (lTbd : loadVal mR i64 (pCfg + 32#64) = some (BitVec.ofNat 64 cfg.tolBDen))
    (hCfgV : VkstNewtonCfgValid sa sb cfg) (hVa : VkstSurfEvalQValid sa cur)
    (hitLt : it.toNat < cfg.maxIters) (hDetPos : 0 < detG)
    (hMem : (VkstWord64Slots pOut 4 ⋆ VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
      VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
      VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
      VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
      VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
      VkstRatPt3At (pOut + 288#64) cur ⋆
      VkstI128At (pOut + 320#64) (vkabI128OfInt (detG * (cur.q : Int))) ⋆
      VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m)
    (hLoopEq :
      (let dxQ := vkstDivRound128 ((alphaNum * gax + betaNum * gbx) * (cfg.qOut : Int))
        (detG * (cur.q : Int))
       let dyQ := vkstDivRound128 ((alphaNum * gay + betaNum * gby) * (cfg.qOut : Int))
        (detG * (cur.q : Int))
       let dzQ := vkstDivRound128 ((alphaNum * gaz + betaNum * gbz) * (cfg.qOut : Int))
        (detG * (cur.q : Int))
       let nx := vkstRescaleCoord cur.xQ cur.q cfg.qOut - dxQ
       let ny := vkstRescaleCoord cur.yQ cur.q cfg.qOut - dyQ
       let nz := vkstRescaleCoord cur.zQ cur.q cfg.qOut - dzQ
       if !(decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
            decide (vkstInScaledQ cfg.qOut nz)) then
         (vkstErrCertFail, default)
       else
         let nxt : VkstRatPt3Model := ⟨nx, ny, nz, cfg.qOut⟩
         let fa2 := vkcbSurfEvalRawQ sa nx ny nz cfg.qOut
         let fb2 := vkcbSurfEvalRawQ sb nx ny nz cfg.qOut
         let okA := vkstAbsLeTolB fa2 (vkcbQScale sa.kind cfg.qOut) cfg.tolANum cfg.tolADen
         let okB := vkstAbsLeTolB fb2 (vkcbQScale sb.kind cfg.qOut) cfg.tolBNum cfg.tolBDen
         let outStep : VkstNewtonOutModel :=
           ⟨nxt, vkabI128OfInt detG, vkabI128OfInt alphaNum, vkabI128OfInt betaNum,
            it.toNat + 1, 1⟩
         if okA && okB then (vkstOk, outStep)
         else vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat - 1)
           (it.toNat + 1) nxt outStep) = vkstNewtonProjectEval sa sb p0 cfg)
    (hPostH : VkstHold (let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
      if rc = vkstOk then ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
      else ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hCont : ∀ (nxt : VkstRatPt3Model) (outStep : VkstNewtonOutModel) (mNext : Mem 64),
      (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
       VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) nxt ⋆
       VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) mNext →
      vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat - 1) (it.toNat + 1) nxt outStep =
        vkstNewtonProjectEval sa sb p0 cfg →
      jLoop (it + 1#64, ()) mNext) :
    wp Γ Q X (vkstNewtonRescaleExpr pSa pSb pCfg pOut (BitVec.ofNat 64 cfg.qOut)
      (BitVec.ofNat 64 (16384 * cfg.qOut)) (BitVec.ofNat 64 (2 * (16384 * cfg.qOut))) it jLoop
      (BitVec.ofNat 64 cur.q)
      (BitVec.ofInt 64 (vkstDivRound128 ((alphaNum * gax + betaNum * gbx) * (cfg.qOut : Int))
        (detG * (cur.q : Int))))
      (BitVec.ofInt 64 (vkstDivRound128 ((alphaNum * gay + betaNum * gby) * (cfg.qOut : Int))
        (detG * (cur.q : Int))))
      (BitVec.ofInt 64 (vkstDivRound128 ((alphaNum * gaz + betaNum * gbz) * (cfg.qOut : Int))
        (detG * (cur.q : Int))))) m := by
  have ⟨hqo1, hqo2, hmi1, hmi2, htanLe, htad1, htad2, htbnLe, htbd1, htbd2,
    hSaV, hSbV, hqsA, hqsB⟩ := hCfgV
  have hqoN := vkst_bv64_ofNat_toNat hqo64
  have htanN := vkst_bv64_ofNat_toNat htan64
  have htadN := vkst_bv64_ofNat_toNat htad64
  have htbnN := vkst_bv64_ofNat_toNat htbn64
  have htbdN := vkst_bv64_ofNat_toNat htbd64
  have hOff : ∀ a b : BitVec 64, pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
  rcases vkst_ratPt3RoAt_of_at (fperm% hMem : (VkstRatPt3At (pOut + 288#64) cur ⋆ _) m) with
    ⟨_, _, _, hqCur64, lCx, lCy, lCz, _⟩
  rcases hVa with ⟨_, hqCur1, hqCur2, _, hCxSc, hCySc, hCzSc⟩
  let dxQ := vkstDivRound128 ((alphaNum * gax + betaNum * gbx) * (cfg.qOut : Int))
    (detG * (cur.q : Int))
  let dyQ := vkstDivRound128 ((alphaNum * gay + betaNum * gby) * (cfg.qOut : Int))
    (detG * (cur.q : Int))
  let dzQ := vkstDivRound128 ((alphaNum * gaz + betaNum * gbz) * (cfg.qOut : Int))
    (detG * (cur.q : Int))
  let bx := vkstRescaleCoord cur.xQ cur.q cfg.qOut
  let by_ := vkstRescaleCoord cur.yQ cur.q cfg.qOut
  let bz := vkstRescaleCoord cur.zQ cur.q cfg.qOut
  let nx := bx - dxQ; let ny := by_ - dyQ; let nz := bz - dzQ
  have hDenPos : 0 < detG * (cur.q : Int) := Int.mul_pos hDetPos (by omega)
  dsimp only at hLoopEq
  have hdxB := vkst_nw_div_bound (a := (alphaNum * gax +
    betaNum * gbx) * (cfg.qOut : Int)) (d := detG * (cur.q : Int))
  have hdyB := vkst_nw_div_bound (a := (alphaNum * gay +
    betaNum * gby) * (cfg.qOut : Int)) (d := detG * (cur.q : Int))
  have hdzB := vkst_nw_div_bound (a := (alphaNum * gaz +
    betaNum * gbz) * (cfg.qOut : Int)) (d := detG * (cur.q : Int))
  have hRescB : ∀ {v : Int}, vkstInScaledQ cur.q v →
      -(2 ^ 33 : Int) ≤ vkstRescaleCoord v cur.q cfg.qOut ∧
      vkstRescaleCoord v cur.q cfg.qOut ≤ 2 ^ 33 := fun hv =>
    vkst_nw_rescale_bound hqCur1 hqCur2 hqo2 hv
  have hnx64 : vkstInI64 nx := by
    have := hRescB hCxSc; change -(2 ^ 63 : Int) ≤ _ ∧ _ < 2 ^ 63; dsimp only [nx, bx, dxQ] at *
    omega
  have hny64 : vkstInI64 ny := by
    have := hRescB hCySc; change -(2 ^ 63 : Int) ≤ _ ∧ _ < 2 ^ 63; dsimp only [ny, by_, dyQ] at *
    omega
  have hnz64 : vkstInI64 nz := by
    have := hRescB hCzSc; change -(2 ^ 63 : Int) ≤ _ ∧ _ < 2 ^ 63; dsimp only [nz, bz, dzQ] at *
    omega
  have hMBack := vkst_nw_mback (fperm% hMem)
  have hFail6 : ∀ (hEq : (vkstErrCertFail, default) = vkstNewtonProjectEval sa sb p0 cfg),
      Q (6#64, ()) m := fun hEq => by
    have hP := hPostH.val; rw [← hEq] at hP; dsimp only at hP
    rw [ite_eq_right (by decide : vkstErrCertFail ≠ vkstOk)] at hP; apply hP
    obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp hMBack
    exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
  have hShiftFail := fun {v : Int} => vkst_nw_shift_fail (v := v) hqo2
  have hShiftOk := fun {v : Int} => vkst_nw_shift_ok (v := v) hqo2
  with_reducible apply vkst_nw_load64_off (by simpa using lCx)
  with_reducible apply vkst_nw_load64_off (by simpa [hOff] using lCy)
  with_reducible apply vkst_nw_load64_off (by simpa [hOff] using lCz)
  apply wp_join_group (ts := [i64, i64, i64])
    (P := fun (rx, ry, rz, ()) ml => m = ml ∧
      rx = BitVec.ofInt 64 bx ∧ ry = BitVec.ofInt 64 by_ ∧ rz = BitVec.ofInt 64 bz)
  · rintro _ ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
    with_reducible apply vkst_nw_join3_head
    with_reducible apply vkst_nw_sub_vv
    with_reducible apply vkst_nw_sub_vv
    with_reducible apply vkst_nw_sub_vv
    rw [vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq]
    with_reducible apply vkst_nw_shift_var_step
    · intro hGt
      have hF := hShiftFail hnx64 hGt
      have hCF : (decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
          decide (vkstInScaledQ cfg.qOut nz)) = false := by simp [hF]
      rw [hCF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq; exact hFail6 hLoopEq
    intro hnxLe
    with_reducible apply vkst_nw_shift_var_step
    · intro hGt
      have hF := hShiftFail hny64 hGt
      have hCF : (decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
          decide (vkstInScaledQ cfg.qOut nz)) = false := by simp [hF]
      rw [hCF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq; exact hFail6 hLoopEq
    intro hnyLe
    with_reducible apply vkst_nw_shift_var_step
    · intro hGt
      have hF := hShiftFail hnz64 hGt
      have hCF : (decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
          decide (vkstInScaledQ cfg.qOut nz)) = false := by simp [hF]
      rw [hCF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq; exact hFail6 hLoopEq
    intro hnzLe
    have hnxV := hShiftOk hnx64 hnxLe
    have hnyV := hShiftOk hny64 hnyLe
    have hnzV := hShiftOk hnz64 hnzLe
    have hCT : (decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
        decide (vkstInScaledQ cfg.qOut nz)) = true := by simp [hnxV, hnyV, hnzV]
    rw [hCT] at hLoopEq; simp only [Bool.not_true] at hLoopEq
    rw [ite_eq_right (by decide : false ≠ true)] at hLoopEq
    let nxt : VkstRatPt3Model := ⟨nx, ny, nz, cfg.qOut⟩
    have hNxtVa : VkstSurfEvalQValid sa nxt := ⟨hSaV, hqo1, hqo2, hqsA, hnxV, hnyV, hnzV⟩
    have hNxtVb : VkstSurfEvalQValid sb nxt := ⟨hSbV, hqo1, hqo2, hqsB, hnxV, hnyV, hnzV⟩
    have hCurSl := vkst_word64Slots_of_ratPt3At (fperm% hMem : (VkstRatPt3At (pOut + 288#64) cur ⋆
      _) m)
    have hC4 : (VkstWord64Slots (pOut + 288#64) 1 ⋆ VkstWord64Slots (pOut + 296#64) 1 ⋆
        VkstWord64Slots (pOut + 304#64) 1 ⋆ VkstWord64Slots (pOut + 312#64) 1 ⋆
        VkstWord64Slots pOut 4 ⋆ VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
        VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
        VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
        VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
        VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
        VkstI128At (pOut + 320#64) (vkabI128OfInt (detG * (cur.q : Int))) ⋆
        VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m := by
      have c1 := vkst_word64Slots_append (pOut + 288#64) 1 3
      have c2 := vkst_word64Slots_append (pOut + 296#64) 1 2
      have c3 := vkst_word64Slots_append (pOut + 304#64) 1 1
      simp only [BitVec.add_assoc] at c1 c2 c3
      change VkstWord64Slots (pOut + 288#64) 4 = (VkstWord64Slots (pOut + 288#64) 1 ⋆
        VkstWord64Slots (pOut + 296#64) 3) at c1
      change VkstWord64Slots (pOut + 296#64) 3 = (VkstWord64Slots (pOut + 296#64) 1 ⋆
        VkstWord64Slots (pOut + 304#64) 2) at c2
      change VkstWord64Slots (pOut + 304#64) 2 = (VkstWord64Slots (pOut + 304#64) 1 ⋆
        VkstWord64Slots (pOut + 312#64) 1) at c3
      rw [c1, c2, c3] at hCurSl; fperm hCurSl
    obtain ⟨okN0, mn0⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 nx) (fperm% hC4 :
      (VkstWord64Slots (pOut + 288#64) 1 ⋆ _) m)
    obtain ⟨okN1, mn1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 ny) (fperm% mn0 :
      (VkstWord64Slots (pOut + 296#64) 1 ⋆ _) _)
    obtain ⟨okN2, mn2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 nz) (fperm% mn1 :
      (VkstWord64Slots (pOut + 304#64) 1 ⋆ _) _)
    obtain ⟨okN3, mn3⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.qOut) (fperm% mn2 :
      (VkstWord64Slots (pOut + 312#64) 1 ⋆ _) _)
    let mNxt := storeMem (storeMem (storeMem (storeMem m i64 (pOut + 288#64) (BitVec.ofInt 64 nx))
        i64 (pOut + 296#64) (BitVec.ofInt 64 ny)) i64 (pOut + 304#64) (BitVec.ofInt 64 nz))
        i64 (pOut + 312#64) (BitVec.ofNat 64 cfg.qOut)
    have hNxtAt : (VkstRatPt3At (pOut + 288#64) nxt ⋆
        VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
        VkstWord64Slots pOut 4 ⋆ VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
        VkstI128At (pOut + 48#64) (vkabI128OfInt alphaNum) ⋆
        VkstI128At (pOut + 64#64) (vkabI128OfInt betaNum) ⋆
        VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
        VkstI128At (pOut + 320#64) (vkabI128OfInt (detG * (cur.q : Int))) ⋆
        VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) mNxt := by
      obtain ⟨mNa, mNb, huN, hdjN, hNC, hNR⟩ := sep_iff.mp
        (fperm% mn3 : ((cell64 (pOut + 288#64) _ ⋆ cell64 (pOut + 296#64) _ ⋆
          cell64 (pOut + 304#64) _ ⋆ cell64 (pOut + 312#64) _) ⋆ _) _)
      have hAt : VkstRatPt3At (pOut + 288#64) nxt mNa :=
        ⟨hnx64, hny64, hnz64, hqo64, by simp only [BitVec.add_assoc]; exact hNC⟩
      have := sep_iff.mpr ⟨mNa, mNb, huN, hdjN, hAt, hNR⟩
      fperm this
    have hit1 : (it + 1#64).toNat = it.toNat + 1 :=
      vkst_bv64_add1_toNat (by unfold vkstMaxNewtonIters at hmi2; omega)
    with_reducible apply vkst_nw_store64_off okN0
    with_reducible apply vkst_nw_store64_off okN1
    with_reducible apply vkst_nw_store64_off okN2
    with_reducible apply vkst_nw_store64_off okN3
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_add_vi
    apply wp_call_of_spec; apply hEval
    dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
    have hNna' : ¬ (pSa = 0#64 ∨ pOut + 288 = 0#64 ∨ pOut + 96 = 0#64) := hNna
    rw [ite_eq_right hNna']
    obtain ⟨mGa2, mRA2, huA2, hdjA2, hGaSl2, hRA2⟩ :=
      sep_iff.mp (fperm% hNxtAt : (VkstWord64Slots (pOut + 96#64) 12 ⋆ _) _)
    have hSA2 := vkst_surfRoAt_frame (fperm% hRA2 : (Eq mR ⋆ _) mRA2) hSaRo
    have hNxtRo2 : VkstRatPt3RoAt (pOut + 288) nxt mRA2 :=
      vkst_ratPt3RoAt_of_at (fperm% hRA2 : (VkstRatPt3At (pOut + 288#64) nxt ⋆ _) mRA2)
    have hGaSl2' := sep_iff.mpr ⟨mGa2, mRA2, huA2, hdjA2, hGaSl2, rfl⟩
    rw [← show (96 : BitVec 64) = 96#64 from rfl] at hGaSl2'
    refine ⟨sa, nxt, _, mRA2, hRA2, hSA2, hNxtRo2,
      hGaSl2', Or.inl ⟨hNxtVa, fun m10 hm10 => ?_⟩⟩
    change (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m10 at hm10
    with_reducible apply vkst_nw_ne1_ret6 (fun h => absurd rfl h); intro _
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_add_vi
    apply wp_call_of_spec; apply hEval
    dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
    have hNnb' : ¬ (pSb = 0#64 ∨ pOut + 288 = 0#64 ∨ pOut + 192 = 0#64) := hNnb
    rw [ite_eq_right hNnb']
    obtain ⟨mGb2, mRB2, huB2, hdjB2, hGbSl2, hRB2⟩ :=
      sep_iff.mp (fperm% hm10 : (VkstWord64Slots (pOut + 192#64) 12 ⋆ _) m10)
    have hSB2 := vkst_surfRoAt_frame (fperm% hRB2 : (Eq mR ⋆ _) mRB2) hSbRo
    have hNxtRo3 : VkstRatPt3RoAt (pOut + 288) nxt mRB2 :=
      vkst_ratPt3RoAt_of_at (fperm% hRB2 : (VkstRatPt3At (pOut + 288#64) nxt ⋆ _) mRB2)
    have hGbSl2' := sep_iff.mpr ⟨mGb2, mRB2, huB2, hdjB2, hGbSl2, rfl⟩
    rw [← show (192 : BitVec 64) = 192#64 from rfl] at hGbSl2'
    refine ⟨sb, nxt, _, mRB2, hRB2, hSB2, hNxtRo3,
      hGbSl2', Or.inl ⟨hNxtVb, fun m11 hm11 => ?_⟩⟩
    change (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m11 at hm11
    with_reducible apply vkst_nw_ne1_ret6 (fun h => absurd rfl h); intro _
    have hBndA2 := vkst_eval_surf_grad_bounds hNxtVa
    have hBndB2 := vkst_eval_surf_grad_bounds hNxtVb
    have hqA2Eq : (vkstEvalSurfGradOut sa nxt).qScale = vkcbQScale sa.kind cfg.qOut := by
      unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sa nxt with ⟨_, _, _⟩; rfl
    have hqB2Eq : (vkstEvalSurfGradOut sb nxt).qScale = vkcbQScale sb.kind cfg.qOut := by
      unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sb nxt with ⟨_, _, _⟩; rfl
    have hA2Ro : VkstI128RoAt (pOut + 96) (vkstEvalSurfGradOut sa nxt).val m11 ∧
        loadVal m11 i64 (pOut + 168#64) = some (BitVec.ofNat 64 (vkcbQScale sa.kind cfg.qOut)) := by
      obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, hC⟩, _⟩ :=
        sep_iff.mp (fperm% hm11 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m11)
      have h0 : (_ ⋆ fun _ => True) m11 := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, trivial⟩
      have hLd := loadVal_cell64 (fperm% h0 : (cell64 (pOut + 96#64 + 72#64) _ ⋆ _) m11)
      rw [hOff, hqA2Eq] at hLd
      exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (pOut + 96#64) _ ⋆ _) m11), hLd⟩
    have hB2Ro : VkstI128RoAt (pOut + 192) (vkstEvalSurfGradOut sb nxt).val m11 ∧
        loadVal m11 i64 (pOut + 264#64) = some (BitVec.ofNat 64 (vkcbQScale sb.kind cfg.qOut)) := by
      obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, hC⟩, _⟩ :=
        sep_iff.mp (fperm% hm11 : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m11)
      have h0 : (_ ⋆ fun _ => True) m11 := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, trivial⟩
      have hLd := loadVal_cell64 (fperm% h0 : (cell64 (pOut + 192#64 + 72#64) _ ⋆ _) m11)
      rw [hOff, hqB2Eq] at hLd
      exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (pOut + 192#64) _ ⋆ _) m11), hLd⟩
    have hLift11 : ∀ {t a v}, loadVal mR t a = some v → loadVal m11 t a = some v :=
      fun hld => loadVal_frame (fperm% hm11 : (Eq mR ⋆ _) m11) hld
    have hqsBnd : ∀ (k : Nat), k ≤ vkabSurfTorus →
        1 ≤ vkcbQScale k cfg.qOut ∧ vkcbQScale k cfg.qOut ≤ 2 ^ 32 := fun k hk => by
      unfold vkstMaxQ at hqo2; unfold vkabSurfTorus at hk
      have h2 := Nat.mul_le_mul hqo2 hqo2; have h4 := Nat.mul_le_mul h2 h2
      have hp2 := Nat.mul_pos hqo1 hqo1; have hp4 := Nat.mul_pos hp2 hp2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        (unfold vkcbQScale vkabSurfPlane vkabSurfTorus; split <;> (try split) <;> exact ⟨by omega,
          by omega⟩)
    have hqsAB := hqsBnd sa.kind hSaV.2.1
    have hqsBB := hqsBnd sb.kind hSbV.2.1
    dsimp only [nxt] at hBndA2 hBndB2
    have hvFa2 : vkabI128Val (vkstEvalSurfGradOut sa nxt).val =
      vkcbSurfEvalRawQ sa nx ny nz cfg.qOut := by
      have : (vkstEvalSurfGradOut sa nxt).val =
        vkabI128OfInt (vkcbSurfEvalRawQ sa nx ny nz cfg.qOut) := by
        unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sa nxt with ⟨_, _, _⟩; rfl
      rw [this]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
    have hvFb2 : vkabI128Val (vkstEvalSurfGradOut sb nxt).val =
      vkcbSurfEvalRawQ sb nx ny nz cfg.qOut := by
      have : (vkstEvalSurfGradOut sb nxt).val =
        vkabI128OfInt (vkcbSurfEvalRawQ sb nx ny nz cfg.qOut) := by
        unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sb nxt with ⟨_, _, _⟩; rfl
      rw [this]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_load64_off hA2Ro.2
    with_reducible apply vkst_nw_load64_off (hLift11 lTan)
    with_reducible apply vkst_nw_load64_off (hLift11 lTad)
    apply wp_call_of_spec; apply hTol
    dsimp only [vals, Arg.val, vkstI128AbsLeTolSpec]
    rw [vkst_bv64_ofNat_toNat (by omega), htanN, htadN]
    refine ⟨(vkstEvalSurfGradOut sa nxt).val, hA2Ro.1, by rw [hvFa2]; omega, by rw [hvFa2]; omega,
      hqsAB.1, hqsAB.2, htanLe, htad1, htad2, ?_⟩
    rw [hvFa2]
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_load64_off hB2Ro.2
    with_reducible apply vkst_nw_load64_off (hLift11 lTbn)
    with_reducible apply vkst_nw_load64_off (hLift11 lTbd)
    apply wp_call_of_spec; apply hTol
    dsimp only [vals, Arg.val, vkstI128AbsLeTolSpec]
    rw [vkst_bv64_ofNat_toNat (by omega), htbnN, htbdN]
    refine ⟨(vkstEvalSurfGradOut sb nxt).val, hB2Ro.1, by rw [hvFb2]; omega, by rw [hvFb2]; omega,
      hqsBB.1, hqsBB.2, htbnLe, htbd1, htbd2, ?_⟩
    rw [hvFb2]
    generalize hOkAE : vkstAbsLeTolB (vkcbSurfEvalRawQ sa nx ny nz cfg.qOut)
      (vkcbQScale sa.kind cfg.qOut) cfg.tolANum cfg.tolADen = okA at hLoopEq ⊢
    generalize hOkBE : vkstAbsLeTolB (vkcbSurfEvalRawQ sb nx ny nz cfg.qOut)
      (vkcbQScale sb.kind cfg.qOut) cfg.tolBNum cfg.tolBDen = okB at hLoopEq ⊢
    have hGoCont : (okA && okB) = false → jLoop (it + 1#64, ()) m11 := fun hF => by
      rw [hF] at hLoopEq; rw [ite_eq_right (by decide : false ≠ true)] at hLoopEq
      have sGa := vkst_word64Slots_of_surfGradOutAt
        (fperm% hm11 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m11)
      have sGb := vkst_word64Slots_of_surfGradOutAt
        (fperm% sGa : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m11)
      have sD := vkst_word64Slots_of_i128At (fperm% sGb : (VkstI128At (pOut + 32#64) _ ⋆ _) m11)
      have sA := vkst_word64Slots_of_i128At (fperm% sD : (VkstI128At (pOut + 48#64) _ ⋆ _) m11)
      have sB := vkst_word64Slots_of_i128At (fperm% sA : (VkstI128At (pOut + 64#64) _ ⋆ _) m11)
      have sDe := vkst_word64Slots_of_i128At (fperm% sB : (VkstI128At (pOut + 320#64) _ ⋆ _) m11)
      have hNextMem : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
          VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) nxt ⋆
          VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m11 := by
        rw [vkst_newton_slots_split12 pOut, vkst_newton_slots_split6 (pOut + 320#64)]
        simp only [BitVec.add_assoc]; fperm sDe
      exact hCont nxt _ m11 hNextMem hLoopEq
    with_reducible apply vkst_nw_cmp_vi_jnz
    · intro hOkA
      with_reducible apply vkst_nw_cmp_vi_jnz
      · intro hOkB
        have hA : okA = true := by
          cases h : okA
          · rw [h] at hOkA; exact absurd hOkA (by decide)
          · rfl
        have hB : okB = true := by
          cases h : okB
          · rw [h] at hOkB; exact absurd hOkB (by decide)
          · rfl
        rw [hA, hB] at hLoopEq; simp only [Bool.and_true, ↓reduceIte] at hLoopEq
        obtain ⟨okO0, okO1, okO2, okO3, okO4, okO5, hDone⟩ :=
          vkst_nw_ok_finish hRmR hqo64 hmi2 hitLt hit1 hnx64 hny64 hnz64 hLoopEq hPostH
            (fperm% hm11)
        with_reducible apply vkst_nw_store64_0 okO0
        with_reducible apply vkst_nw_store64_off okO1
        with_reducible apply vkst_nw_store64_off okO2
        with_reducible apply vkst_nw_store64_off okO3
        with_reducible apply vkst_nw_store64_off okO4
        with_reducible apply vkst_nw_store64_off_imm okO5
        with_reducible apply vkst_nw_ret_imm
        exact hDone
      · intro hNb; exact hGoCont (by
          cases h : okB
          · simp
          · rw [h] at hNb; exact absurd hNb (by decide))
    · intro hNa; exact hGoCont (by
        cases h : okA
        · simp
        · rw [h] at hNa; exact absurd hNa (by decide))
  · intro J hJ
    with_reducible apply vkst_nw_cmp_vv_jnz
    · intro hNeB
      have hEqQ : cur.q ≠ cfg.qOut := fun h => by
        simp only [CmpOp.evalBits] at hNeB; exact of_decide_eq_true hNeB (by rw [h])
      with_reducible apply vkst_nw_rescale_step hqCur1 hqCur2 hqo1 hqo2 hCxSc hEqQ
      with_reducible apply vkst_nw_rescale_step hqCur1 hqCur2 hqo1 hqo2 hCySc hEqQ
      with_reducible apply vkst_nw_rescale_step hqCur1 hqCur2 hqo1 hqo2 hCzSc hEqQ
      exact hJ _ m ⟨rfl, rfl, rfl, rfl⟩
    · intro hEqB
      have hEqQ : cur.q = cfg.qOut := by
        simp only [CmpOp.evalBits] at hEqB
        have hBv := Decidable.of_not_not (of_decide_eq_false hEqB)
        have := congrArg BitVec.toNat hBv
        rw [vkst_bv64_ofNat_toNat hqCur64, hqoN] at this; exact this
      exact hJ _ m ⟨rfl, by simp [bx, vkstRescaleCoord, hEqQ],
        by simp [by_, vkstRescaleCoord, hEqQ], by simp [bz, vkstRescaleCoord, hEqQ]⟩

private theorem vkst_newton_gram_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {p0 cur : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {pSa pSb pCfg pOut it : BitVec 64} {jLoop : Cont [i64]}
    {R : Mem 64 → Prop} {mR : Mem 64}
    {fa fb gax gay gaz gbx gby gbz : Int}
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec)
    (hMul128 : Γ.Has "brep_vkst_mul_i128_i64" vkstMulI128I64Spec)
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hAxis : Γ.Has "brep_vkst_newton_axis_delta" vkstNewtonAxisDeltaSpec)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR) (hRmR : R mR)
    (hNna : ¬ (pSa = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 96#64 = 0#64))
    (hNnb : ¬ (pSb = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 192#64 = 0#64))
    (hqo64 : cfg.qOut < 2 ^ 64) (htan64 : cfg.tolANum < 2 ^ 64) (htad64 : cfg.tolADen < 2 ^ 64)
    (htbn64 : cfg.tolBNum < 2 ^ 64) (htbd64 : cfg.tolBDen < 2 ^ 64)
    (lTan : loadVal mR i64 (pCfg + 8#64) = some (BitVec.ofNat 64 cfg.tolANum))
    (lTad : loadVal mR i64 (pCfg + 16#64) = some (BitVec.ofNat 64 cfg.tolADen))
    (lTbn : loadVal mR i64 (pCfg + 24#64) = some (BitVec.ofNat 64 cfg.tolBNum))
    (lTbd : loadVal mR i64 (pCfg + 32#64) = some (BitVec.ofNat 64 cfg.tolBDen))
    (hCfgV : VkstNewtonCfgValid sa sb cfg) (hVa : VkstSurfEvalQValid sa cur)
    (hitLt : it.toNat < cfg.maxIters)
    (hfaV : vkstInVal fa) (hfbV : vkstInVal fb)
    (hgaxV : vkstInGrad gax) (hgayV : vkstInGrad gay) (hgazV : vkstInGrad gaz)
    (hgbxV : vkstInGrad gbx) (hgbyV : vkstInGrad gby) (hgbzV : vkstInGrad gbz)
    (hMem : (VkstWord64Slots pOut 4 ⋆ VkstWord64Slots (pOut + 32#64) 2 ⋆
      VkstWord64Slots (pOut + 48#64) 2 ⋆ VkstWord64Slots (pOut + 64#64) 2 ⋆
      VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
      VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
      VkstRatPt3At (pOut + 288#64) cur ⋆ VkstWord64Slots (pOut + 320#64) 2 ⋆
      VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m)
    (hLoopEq :
      (let (detG, alphaNum, betaNum) := vkstGramCramer fa fb gax gay gaz gbx gby gbz
      if detG ≤ 0 then (vkstErrDegenerate, default)
      else
        let dxQ := vkstDivRound128 ((alphaNum * gax + betaNum * gbx) * (cfg.qOut : Int))
          (detG * (cur.q : Int))
        let dyQ := vkstDivRound128 ((alphaNum * gay + betaNum * gby) * (cfg.qOut : Int))
          (detG * (cur.q : Int))
        let dzQ := vkstDivRound128 ((alphaNum * gaz + betaNum * gbz) * (cfg.qOut : Int))
          (detG * (cur.q : Int))
        let nx := vkstRescaleCoord cur.xQ cur.q cfg.qOut - dxQ
        let ny := vkstRescaleCoord cur.yQ cur.q cfg.qOut - dyQ
        let nz := vkstRescaleCoord cur.zQ cur.q cfg.qOut - dzQ
        if !(decide (vkstInScaledQ cfg.qOut nx) && decide (vkstInScaledQ cfg.qOut ny) &&
             decide (vkstInScaledQ cfg.qOut nz)) then
          (vkstErrCertFail, default)
        else
          let nxt : VkstRatPt3Model := ⟨nx, ny, nz, cfg.qOut⟩
          let fa2 := vkcbSurfEvalRawQ sa nx ny nz cfg.qOut
          let fb2 := vkcbSurfEvalRawQ sb nx ny nz cfg.qOut
          let okA := vkstAbsLeTolB fa2 (vkcbQScale sa.kind cfg.qOut) cfg.tolANum cfg.tolADen
          let okB := vkstAbsLeTolB fb2 (vkcbQScale sb.kind cfg.qOut) cfg.tolBNum cfg.tolBDen
          let outStep : VkstNewtonOutModel :=
            ⟨nxt, vkabI128OfInt detG, vkabI128OfInt alphaNum, vkabI128OfInt betaNum,
             it.toNat + 1, 1⟩
          if okA && okB then (vkstOk, outStep)
          else vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat - 1)
            (it.toNat + 1) nxt outStep) = vkstNewtonProjectEval sa sb p0 cfg)
    (hPostH : VkstHold (let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
      if rc = vkstOk then ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
      else ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hCont : ∀ (nxt : VkstRatPt3Model) (outStep : VkstNewtonOutModel) (mNext : Mem 64),
      (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
       VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) nxt ⋆
       VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) mNext →
      vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat - 1) (it.toNat + 1) nxt outStep =
        vkstNewtonProjectEval sa sb p0 cfg →
      jLoop (it + 1#64, ()) mNext) :
    wp Γ Q X (vkstNewtonGramExpr pSa pSb pCfg pOut (BitVec.ofNat 64 cfg.qOut)
      (BitVec.ofNat 64 (16384 * cfg.qOut)) (BitVec.ofNat 64 (2 * (16384 * cfg.qOut))) it jLoop
      (BitVec.ofInt 64 fa) (BitVec.ofInt 64 fb)
      (BitVec.ofInt 64 gax) (BitVec.ofInt 64 gay) (BitVec.ofInt 64 gaz)
      (BitVec.ofInt 64 gbx) (BitVec.ofInt 64 gby) (BitVec.ofInt 64 gbz)) m := by
  have ⟨hqo1, hqo2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hCfgV
  have hqoN := vkst_bv64_ofNat_toNat hqo64
  have hOff : ∀ a b : BitVec 64, pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
  have hFa64 : vkstInI64 fa := by unfold vkstInVal vkstValBound at hfaV; constructor <;> omega
  have hFb64 : vkstInI64 fb := by unfold vkstInVal vkstValBound at hfbV; constructor <;> omega
  have hGax64 : vkstInI64 gax := by unfold vkstInGrad vkstGradBound at hgaxV; constructor <;> omega
  have hGay64 : vkstInI64 gay := by unfold vkstInGrad vkstGradBound at hgayV; constructor <;> omega
  have hGaz64 : vkstInI64 gaz := by unfold vkstInGrad vkstGradBound at hgazV; constructor <;> omega
  have hGbx64 : vkstInI64 gbx := by unfold vkstInGrad vkstGradBound at hgbxV; constructor <;> omega
  have hGby64 : vkstInI64 gby := by unfold vkstInGrad vkstGradBound at hgbyV; constructor <;> omega
  have hGbz64 : vkstInI64 gbz := by unfold vkstInGrad vkstGradBound at hgbzV; constructor <;> omega
  obtain ⟨hgaa64, hgab64, hgbb64, hggB, hab2B, hdetB,
    hgbbFaB, hgabFbB, hAlB, hgaaFbB, hgabFaB, hBeB⟩ :=
    vkst_newton_gram_bounds hfaV hfbV hgaxV hgayV hgazV hgbxV hgbyV hgbzV
  let gaa := gax * gax + gay * gay + gaz * gaz
  let gab := gax * gbx + gay * gby + gaz * gbz
  let gbb := gbx * gbx + gby * gby + gbz * gbz
  let detG := gaa * gbb - gab * gab
  let alphaNum := gbb * fa - gab * fb
  let betaNum := gaa * fb - gab * fa
  change -(2 ^ 116 : Int) ≤ gaa * gbb ∧ gaa * gbb ≤ 2 ^ 116 at hggB
  change -(2 ^ 116 : Int) ≤ gab * gab ∧ gab * gab ≤ 2 ^ 116 at hab2B
  change -(2 ^ 117 : Int) ≤ detG ∧ detG ≤ 2 ^ 117 at hdetB
  change -(2 ^ 91 : Int) ≤ gbb * fa ∧ gbb * fa ≤ 2 ^ 91 at hgbbFaB
  change -(2 ^ 91 : Int) ≤ gab * fb ∧ gab * fb ≤ 2 ^ 91 at hgabFbB
  change -(6 * 2 ^ 86 : Int) ≤ alphaNum ∧ alphaNum ≤ 6 * 2 ^ 86 at hAlB
  change -(2 ^ 91 : Int) ≤ gaa * fb ∧ gaa * fb ≤ 2 ^ 91 at hgaaFbB
  change -(2 ^ 91 : Int) ≤ gab * fa ∧ gab * fa ≤ 2 ^ 91 at hgabFaB
  change -(6 * 2 ^ 86 : Int) ≤ betaNum ∧ betaNum ≤ 6 * 2 ^ 86 at hBeB
  have hgg126 : -(2 ^ 126 : Int) ≤ gaa * gbb ∧ gaa * gbb ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hggB.1, Int.le_trans hggB.2 (by omega)⟩
  have hab126 : -(2 ^ 126 : Int) ≤ gab * gab ∧ gab * gab ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hab2B.1, Int.le_trans hab2B.2 (by omega)⟩
  have hdet126 : -(2 ^ 126 : Int) ≤ detG ∧ detG ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hdetB.1, Int.le_trans hdetB.2 (by omega)⟩
  have hdet127 : vkstInI128 detG :=
    ⟨Int.le_trans (by omega) hdetB.1, Int.lt_of_le_of_lt hdetB.2 (by omega)⟩
  have hgbbFa126 : -(2 ^ 126 : Int) ≤ gbb * fa ∧ gbb * fa ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hgbbFaB.1, Int.le_trans hgbbFaB.2 (by omega)⟩
  have hgabFb126 : -(2 ^ 126 : Int) ≤ gab * fb ∧ gab * fb ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hgabFbB.1, Int.le_trans hgabFbB.2 (by omega)⟩
  have hAl127 : vkstInI128 alphaNum :=
    ⟨Int.le_trans (by omega) hAlB.1, Int.lt_of_le_of_lt hAlB.2 (by omega)⟩
  have hgaaFb126 : -(2 ^ 126 : Int) ≤ gaa * fb ∧ gaa * fb ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hgaaFbB.1, Int.le_trans hgaaFbB.2 (by omega)⟩
  have hgabFa126 : -(2 ^ 126 : Int) ≤ gab * fa ∧ gab * fa ≤ 2 ^ 126 :=
    ⟨Int.le_trans (by omega) hgabFaB.1, Int.le_trans hgabFaB.2 (by omega)⟩
  have hBe127 : vkstInI128 betaNum :=
    ⟨Int.le_trans (by omega) hBeB.1, Int.lt_of_le_of_lt hBeB.2 (by omega)⟩
  have hSubDiff : ∀ {a b c d : Int}, vkstInI64 a → vkstInI64 b → vkstInI64 c → vkstInI64 d →
      -(2 ^ 126 : Int) ≤ a * b ∧ a * b ≤ 2 ^ 126 →
      -(2 ^ 126 : Int) ≤ c * d ∧ c * d ≤ 2 ^ 126 →
      vkabI128Val (vkabI128OfInt (a * b)) -
        ((BitVec.ofInt 64 (vkstMul128Hi c d)).toInt * (2 ^ 64 : Int) +
         ((BitVec.ofInt 64 c * BitVec.ofInt 64 d).toNat : Int)) = a * b - c * d :=
    fun {a b c d} _ _ hc hd hab hcd => by
      have hm := vkst_i128_mul_store_eq hc hd hcd
      have hRng := vkst_i128_ofInt_range (v := c * d) ⟨by omega, by omega⟩
      rw [vkst_i128_val_ofInt ⟨by omega, by omega⟩, hm.1, hm.2,
        vkst_bv64_ofInt_toInt hRng.2, vkst_bv64_ofNat_toNat hRng.1]
      have hv := vkst_i128_val_ofInt (v := c * d) ⟨by omega, by omega⟩
      unfold vkabI128Val at hv; omega
  have hDetBnd : -(2 ^ 126 : Int) ≤ gaa * gbb ∧ gaa * gbb ≤ 2 ^ 126 := hgg126
  obtain ⟨hDetLo, hDetHi⟩ := vkst_i128_mul_store_eq hgaa64 hgbb64 hDetBnd
  obtain ⟨okD0, okD1, mD1⟩ := vkst_nw_store_i128_2 (v := gaa * gbb) hDetBnd
    (fperm% hMem : (VkstWord64Slots (pOut + 32#64) 2 ⋆ _) m)
  with_reducible apply vkst_nw_mul_vv; with_reducible apply vkst_nw_mul_vv
  with_reducible apply vkst_nw_add_vv; with_reducible apply vkst_nw_mul_vv
  with_reducible apply vkst_nw_add_vv; with_reducible apply vkst_nw_mul_vv
  with_reducible apply vkst_nw_mul_vv; with_reducible apply vkst_nw_add_vv
  with_reducible apply vkst_nw_mul_vv; with_reducible apply vkst_nw_add_vv
  with_reducible apply vkst_nw_mul_vv; with_reducible apply vkst_nw_mul_vv
  with_reducible apply vkst_nw_add_vv; with_reducible apply vkst_nw_mul_vv
  with_reducible apply vkst_nw_add_vv; with_reducible apply vkst_nw_mul_vv
  simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]
  rw [← vkst_bv64_ofInt_mul gaa gbb, hDetLo]
  with_reducible apply vkst_nw_store64_off okD0
  apply wp_call_of_spec; apply hMulHi
  dsimp only [vals, Arg.val, vkstMul128HiSpec]
  rw [vkst_bv64_ofInt_toInt hgaa64, vkst_bv64_ofInt_toInt hgbb64, hDetHi]
  with_reducible apply vkst_nw_store64_off (by simpa [hOff] using okD1)
  with_reducible apply vkst_nw_add_vi
  with_reducible apply vkst_nw_mul_vv
  apply wp_call_of_spec; apply hMulHi
  dsimp only [vals, Arg.val, vkstMul128HiSpec]; rw [vkst_bv64_ofInt_toInt hgab64]
  apply wp_call_of_spec; apply hSub128; dsimp only [vals, Arg.val, vkstSubI128Spec]
  have hSubDet := hSubDiff hgaa64 hgbb64 hgab64 hgab64 hgg126 hab126
  have mD1' := mD1
  have h40 : pOut + 32#64 + 8#64 = pOut + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [h40, ← show (32 : BitVec 64) = 32#64 from rfl] at mD1'
  refine ⟨vkabI128OfInt (gaa * gbb), _, by rw [hSubDet]; exact hdet127, mD1',
    fun m3 hm3 => ?_⟩
  change (VkstI128At (pOut + 32#64) _ ⋆ _) m3 at hm3
  rw [hSubDet] at hm3
  rcases vkst_i128RoAt_of_i128At (fperm% hm3 : (VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆
    _) m3) with
    ⟨_, _, hDetLoLd, hDetHiLd⟩
  have hFail3 : detG ≤ 0 → Q (3#64, ()) m3 := fun hLe0 => by
    dsimp only [vkstGramCramer] at hLoopEq; rw [ite_eq_left hLe0] at hLoopEq
    have hP := hPostH.val; rw [← hLoopEq] at hP; dsimp only at hP
    rw [ite_eq_right (by decide : vkstErrDegenerate ≠ vkstOk)] at hP; apply hP
    have sD := vkst_word64Slots_of_i128At (fperm% hm3 : (VkstI128At (pOut + 32#64) _ ⋆ _) m3)
    have s12 : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
        VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) cur ⋆
        VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m3 := by
      rw [vkst_newton_slots_split12 pOut, vkst_newton_slots_split6 (pOut + 320#64)]
      simp only [BitVec.add_assoc]; fperm sD
    obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp (vkst_newton_recover_46 s12)
    exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
  with_reducible apply vkst_nw_load64_off (by simpa [hOff] using hDetHiLd)
  with_reducible apply (vkst_nw_cmp_vi_jnz (fun hLt => vkst_nw_ret_imm (hFail3 ((vkst_i128_gt0_iff
    (v := detG) hdet126).mp (Or.inl (by simpa [CmpOp.evalBits] using hLt))))))
  intro hNlt
  apply wp_join_group (ts := []) (P := fun () ml3 => m3 = ml3 ∧ 0 < detG)
  · rintro _ ⟨⟩ _ ⟨rfl, hDetPos⟩
    with_reducible apply vkst_nw_join0_head
    dsimp only [vkstGramCramer] at hLoopEq
    rw [ite_eq_right (by omega : ¬ detG ≤ 0)] at hLoopEq
    obtain ⟨hAlLo, hAlHi⟩ := vkst_i128_mul_store_eq hgbb64 hFa64 hgbbFa126
    obtain ⟨okA0, okA1, mA1⟩ := vkst_nw_store_i128_2 (v := gbb * fa) hgbbFa126
      (fperm% hm3 : (VkstWord64Slots (pOut + 48#64) 2 ⋆ _) m3)
    with_reducible apply vkst_nw_mul_vv
    rw [hAlLo]; with_reducible apply vkst_nw_store64_off okA0
    apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, vkstMul128HiSpec]
    rw [vkst_bv64_ofInt_toInt hgbb64, vkst_bv64_ofInt_toInt hFa64, hAlHi]
    with_reducible apply vkst_nw_store64_off (by simpa [hOff] using okA1)
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_mul_vv
    apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, vkstMul128HiSpec]
    rw [vkst_bv64_ofInt_toInt hgab64, vkst_bv64_ofInt_toInt hFb64]
    apply wp_call_of_spec; apply hSub128; dsimp only [vals, Arg.val, vkstSubI128Spec]
    have hSubAl := hSubDiff hgbb64 hFa64 hgab64 hFb64 hgbbFa126 hgabFb126
    have mA1' := mA1
    have h56 : pOut + 48#64 + 8#64 = pOut + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h56, ← show (48 : BitVec 64) = 48#64 from rfl] at mA1'
    refine ⟨vkabI128OfInt (gbb * fa), _, by rw [hSubAl]; exact hAl127, mA1',
      fun m4 hm4 => ?_⟩
    change (VkstI128At (pOut + 48#64) _ ⋆ _) m4 at hm4
    rw [hSubAl] at hm4
    obtain ⟨hBeLo, hBeHi⟩ := vkst_i128_mul_store_eq hgaa64 hFb64 hgaaFb126
    obtain ⟨okB0, okB1, mB1⟩ := vkst_nw_store_i128_2 (v := gaa * fb) hgaaFb126
      (fperm% hm4 : (VkstWord64Slots (pOut + 64#64) 2 ⋆ _) m4)
    with_reducible apply vkst_nw_mul_vv
    rw [hBeLo]; with_reducible apply vkst_nw_store64_off okB0
    apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, vkstMul128HiSpec]
    rw [vkst_bv64_ofInt_toInt hgaa64, vkst_bv64_ofInt_toInt hFb64, hBeHi]
    with_reducible apply vkst_nw_store64_off (by simpa [hOff] using okB1)
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_mul_vv
    apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, vkstMul128HiSpec]
    rw [vkst_bv64_ofInt_toInt hgab64, vkst_bv64_ofInt_toInt hFa64]
    apply wp_call_of_spec; apply hSub128; dsimp only [vals, Arg.val, vkstSubI128Spec]
    have hSubBe := hSubDiff hgaa64 hFb64 hgab64 hFa64 hgaaFb126 hgabFa126
    have mB1' := mB1
    have h72 : pOut + 64#64 + 8#64 = pOut + 72#64 := by rw [BitVec.add_assoc]; rfl
    rw [h72, ← show (64 : BitVec 64) = 64#64 from rfl] at mB1'
    refine ⟨vkabI128OfInt (gaa * fb), _, by rw [hSubBe]; exact hBe127, mB1',
      fun m5 hm5 => ?_⟩
    change (VkstI128At (pOut + 64#64) _ ⋆ _) m5 at hm5
    rw [hSubBe] at hm5
    rcases vkst_ratPt3RoAt_of_at (fperm% hm5 : (VkstRatPt3At (pOut + 288#64) cur ⋆
      _) m5) with ⟨_, _, _, hCurQ64, _, _, _, hCurQLd⟩
    have hDetRo5 := vkst_i128RoAt_of_i128At
      (fperm% hm5 : (VkstI128At (pOut + 32#64) (vkabI128OfInt detG) ⋆ _) m5)
    have hqCur1 := hVa.2.1; have hqCur2 := hVa.2.2.1
    have hqCurInt : (BitVec.ofNat 64 cur.q).toInt = (cur.q : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, vkst_bv64_ofNat_toNat hCurQ64]
      unfold vkstMaxQ at hqCur2; rw [ite_eq_left (by omega)]
    have hDenQB : 0 < detG * (cur.q : Int) ∧ detG * (cur.q : Int) < 2 ^ 126 := by
      unfold vkstMaxQ at hqCur2
      have h1 := vkst_int_mul_bound (a := detG) (b := (cur.q : Int))
        (A := 2 ^ 117) (B := 256) hdetB (by omega)
      exact ⟨Int.mul_pos hDetPos (by omega), Int.lt_of_le_of_lt h1.2 (by omega)⟩
    with_reducible apply vkst_nw_load64_off (by simpa [hOff] using hCurQLd)
    with_reducible apply vkst_nw_add_vi
    with_reducible apply vkst_nw_add_vi
    apply wp_call_of_spec; apply hMul128; dsimp only [vals, Arg.val, vkstMulI128I64Spec]
    have hDetV : vkabI128Val (vkabI128OfInt detG) * (BitVec.ofNat 64 cur.q).toInt =
        detG * (cur.q : Int) := by rw [vkst_i128_val_ofInt hdet127, hqCurInt]
    have hDetRo5' : VkstI128RoAt (pOut + 32) (vkabI128OfInt detG) m5 := hDetRo5
    have hm5' := (fperm% hm5 : (VkstWord64Slots (pOut + 320#64) 2 ⋆ _) m5)
    rw [← show (320 : BitVec 64) = 320#64 from rfl] at hm5'
    refine ⟨vkabI128OfInt detG, _, by rw [hDetV]; exact ⟨Int.le_trans (by omega) (Int.le_of_lt
      hDenQB.1), Int.lt_trans hDenQB.2 (by omega)⟩, hDetRo5',
      hm5', fun m6 hm6 => ?_⟩
    change (VkstI128At (pOut + 320#64) _ ⋆ _) m6 at hm6
    rw [hDetV] at hm6
    have hAlV : vkabI128Val (vkabI128OfInt alphaNum) = alphaNum :=
      vkst_i128_val_ofInt hAl127
    have hBeV : vkabI128Val (vkabI128OfInt betaNum) = betaNum :=
      vkst_i128_val_ofInt hBe127
    have hDeV : vkabI128Val (vkabI128OfInt (detG * (cur.q : Int))) = detG * (cur.q : Int) :=
      vkst_i128_val_ofInt ⟨Int.le_trans (by omega) (Int.le_of_lt hDenQB.1),
        Int.lt_trans hDenQB.2 (by omega)⟩
    apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, vkstNewtonAxisDeltaSpec]
    rw [vkst_bv64_ofInt_toInt hGax64, vkst_bv64_ofInt_toInt hGbx64, hqoN]
    refine ⟨vkabI128OfInt alphaNum, vkabI128OfInt betaNum,
      vkabI128OfInt (detG * (cur.q : Int)), _,
      by rw [hAlV]; exact hAlB.1, by rw [hAlV]; exact hAlB.2,
      by rw [hBeV]; exact hBeB.1, by rw [hBeV]; exact hBeB.2,
      hgaxV, hgbxV, hqo1, hqo2, by rw [hDeV]; exact hDenQB.1, by rw [hDeV]; exact hDenQB.2,
      (fperm% hm6 : (VkstI128At (pOut + 48#64) _ ⋆ VkstI128At (pOut + 64#64) _ ⋆
        VkstI128At (pOut + 320#64) _ ⋆ VkstWord64Slots (pOut + 336#64) 4 ⋆ _) m6),
      fun m7 hm7 => ?_⟩
    rw [hAlV, hBeV, hDeV]
    apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, vkstNewtonAxisDeltaSpec]
    rw [vkst_bv64_ofInt_toInt hGay64, vkst_bv64_ofInt_toInt hGby64, hqoN]
    refine ⟨vkabI128OfInt alphaNum, vkabI128OfInt betaNum,
      vkabI128OfInt (detG * (cur.q : Int)), _,
      by rw [hAlV]; exact hAlB.1, by rw [hAlV]; exact hAlB.2,
      by rw [hBeV]; exact hBeB.1, by rw [hBeV]; exact hBeB.2,
      hgayV, hgbyV, hqo1, hqo2, by rw [hDeV]; exact hDenQB.1, by rw [hDeV]; exact hDenQB.2,
      hm7, fun m8 hm8 => ?_⟩
    rw [hAlV, hBeV, hDeV]
    apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, vkstNewtonAxisDeltaSpec]
    rw [vkst_bv64_ofInt_toInt hGaz64, vkst_bv64_ofInt_toInt hGbz64, hqoN]
    refine ⟨vkabI128OfInt alphaNum, vkabI128OfInt betaNum,
      vkabI128OfInt (detG * (cur.q : Int)), _,
      by rw [hAlV]; exact hAlB.1, by rw [hAlV]; exact hAlB.2,
      by rw [hBeV]; exact hBeB.1, by rw [hBeV]; exact hBeB.2,
      hgazV, hgbzV, hqo1, hqo2, by rw [hDeV]; exact hDenQB.1, by rw [hDeV]; exact hDenQB.2,
      hm8, fun m9 hm9 => ?_⟩
    rw [hAlV, hBeV, hDeV]
    with_reducible exact (vkst_newton_rescale_wp hTol hEval hSaRo hSbRo hRmR hNna hNnb
      hqo64 htan64 htad64 htbn64 htbd64 lTan lTad lTbn lTbd hCfgV hVa hitLt hDetPos
      (fperm% hm9) hLoopEq hPostH hCont)
  · intro J hJ
    with_reducible apply vkst_nw_load64_off (by simpa [hOff] using hDetHiLd)
    with_reducible apply vkst_nw_cmp_vi_jnz
    · intro hHiB
      have hHi0 : BitVec.ofInt 64 (vkabI128OfInt detG).hi = 0#64 := by
        simp only [CmpOp.evalBits] at hHiB; exact of_decide_eq_true hHiB
      with_reducible apply vkst_nw_load64_off hDetLoLd
      with_reducible apply (vkst_nw_cmp_vi_jnz (fun hLoB => vkst_nw_ret_imm (hFail3
        ((vkst_i128_gt0_iff (v := detG) hdet126).mp (Or.inr ⟨hHi0,
        by simp only [CmpOp.evalBits] at hLoB; rw [show (0 : BitVec 64) =
        0#64 from rfl] at hLoB; exact of_decide_eq_true hLoB⟩)))))
      intro hLoB
      have hLo0 : BitVec.ofNat 64 (vkabI128OfInt detG).lo ≠ 0#64 := by
        simp only [CmpOp.evalBits] at hLoB; exact of_decide_eq_false hLoB
      apply hJ () m3; refine ⟨rfl, ?_⟩
      have hN : ¬ detG ≤ 0 := fun hle => by
        rcases (vkst_i128_gt0_iff (v := detG) hdet126).mpr hle with h | ⟨_, h⟩
        · simp only [CmpOp.evalBits] at hNlt; rw [show (0 : BitVec 64) = 0#64 from rfl] at hNlt
          rw [hNlt] at h; exact Bool.noConfusion h
        · exact hLo0 h
      omega
    · intro hHiB
      have hHi0 : BitVec.ofInt 64 (vkabI128OfInt detG).hi ≠ 0#64 := by
        simp only [CmpOp.evalBits] at hHiB; exact of_decide_eq_false hHiB
      apply hJ () m3; refine ⟨rfl, ?_⟩
      have hN : ¬ detG ≤ 0 := fun hle => by
        rcases (vkst_i128_gt0_iff (v := detG) hdet126).mpr hle with h | ⟨h, _⟩
        · simp only [CmpOp.evalBits] at hNlt; rw [show (0 : BitVec 64) = 0#64 from rfl] at hNlt
          rw [hNlt] at h; exact Bool.noConfusion h
        · exact hHi0 h
      omega

private theorem vkst_newton_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {p0 : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {pSa pSb pCfg pOut : BitVec 64} {R : Mem 64 → Prop} {mR : Mem 64}
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec)
    (hMul128 : Γ.Has "brep_vkst_mul_i128_i64" vkstMulI128I64Spec)
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hAxis : Γ.Has "brep_vkst_newton_axis_delta" vkstNewtonAxisDeltaSpec)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR) (hRmR : R mR)
    (hNna : ¬ (pSa = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 96#64 = 0#64))
    (hNnb : ¬ (pSb = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 192#64 = 0#64))
    (hqo64 : cfg.qOut < 2 ^ 64) (hmi64 : cfg.maxIters < 2 ^ 64)
    (htan64 : cfg.tolANum < 2 ^ 64) (htad64 : cfg.tolADen < 2 ^ 64)
    (htbn64 : cfg.tolBNum < 2 ^ 64) (htbd64 : cfg.tolBDen < 2 ^ 64)
    (lTan : loadVal mR i64 (pCfg + 8#64) = some (BitVec.ofNat 64 cfg.tolANum))
    (lTad : loadVal mR i64 (pCfg + 16#64) = some (BitVec.ofNat 64 cfg.tolADen))
    (lTbn : loadVal mR i64 (pCfg + 24#64) = some (BitVec.ofNat 64 cfg.tolBNum))
    (lTbd : loadVal mR i64 (pCfg + 32#64) = some (BitVec.ofNat 64 cfg.tolBDen))
    (hCfgV : VkstNewtonCfgValid sa sb cfg)
    (hInit : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
      VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) p0 ⋆
      VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m)
    (hPostH : VkstHold (let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
      if rc = vkstOk then ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
      else ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m')) :
    wp Γ Q X (vkstNewtonLoopExpr pSa pSb pCfg pOut (BitVec.ofNat 64 cfg.qOut)
      (BitVec.ofNat 64 cfg.maxIters) (BitVec.ofNat 64 (16384 * cfg.qOut))
      (BitVec.ofNat 64 (2 * (16384 * cfg.qOut)))) m := by
  have hmiN := vkst_bv64_ofNat_toNat hmi64
  have hSaV := hCfgV.2.2.2.2.2.2.2.2.2.2.1
  have hSbV := hCfgV.2.2.2.2.2.2.2.2.2.2.2.1
  have hmi2 := hCfgV.2.2.2.1
  have hOff : ∀ a b : BitVec 64, pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
  apply vkst_wp_while_nat (ts := [i64])
    (I := fun (it, ()) ml => it.toNat ≤ cfg.maxIters ∧
      ∃ (cur : VkstRatPt3Model) (lastOut : VkstNewtonOutModel),
        (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
         VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) cur ⋆
         VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) ml ∧
        vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat) it.toNat cur lastOut =
          vkstNewtonProjectEval sa sb p0 cfg)
    (V := fun (it, ()) _ => cfg.maxIters - it.toNat)
  · refine ⟨by simp, p0, default, hInit, by simp [vkstNewtonProjectEval]⟩
  · rintro _Jw ⟨it, ⟨⟩⟩ ml ⟨hitLe, cur, lastOut, hMl, hLoopEq⟩ _ih
    have hFailWith : ∀ (rc : Nat) {res : VkstNewtonOutModel} (mF : Mem 64), rc ≠ vkstOk →
        (VkstWord64Slots pOut 46 ⋆ Eq mR) mF →
        (rc, res) = vkstNewtonProjectEval sa sb p0 cfg →
        Q (BitVec.ofNat 64 rc, ()) mF := fun rc _ mF hrcNe hmF hEv => by
      have hP := hPostH.val; rw [← hEv] at hP; dsimp only at hP
      rw [ite_eq_right hrcNe] at hP; apply hP
      obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp hmF
      exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
    with_reducible apply vkst_nw_while_head
    with_reducible apply vkst_nw_cmp_vv_jnz
    · intro hitB
      have hitLt : it.toNat < cfg.maxIters := by
        simp only [CmpOp.evalBits] at hitB; rw [← hmiN]; exact of_decide_eq_true hitB
      with_reducible apply vkst_nw_add_vi
      with_reducible apply vkst_nw_add_vi
      have hUnf : vkstNewtonLoop sa sb cfg (cfg.maxIters - it.toNat) it.toNat cur lastOut =
          vkstNewtonLoop sa sb cfg ((cfg.maxIters - it.toNat - 1) + 1) it.toNat cur lastOut := by
        rw [show (cfg.maxIters - it.toNat - 1) + 1 = cfg.maxIters - it.toNat by omega]
      rw [hUnf] at hLoopEq; dsimp only [vkstNewtonLoop] at hLoopEq
      obtain ⟨mGa, mRestA, huA, hdjA, hGaSl, hRestA⟩ :=
        sep_iff.mp (fperm% hMl : (VkstWord64Slots (pOut + 96#64) 12 ⋆ _) ml)
      have hSaA := vkst_surfRoAt_frame (fperm% hRestA : (Eq mR ⋆ _) mRestA) hSaRo
      have hCurRoA := vkst_ratPt3RoAt_of_at
        (fperm% hRestA : (VkstRatPt3At (pOut + 288#64) cur ⋆ _) mRestA)
      apply wp_call_of_spec; apply hEval
      dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
      have hNna' : ¬ (pSa = 0#64 ∨ pOut + 288 = 0#64 ∨ pOut + 96 = 0#64) := hNna
      rw [ite_eq_right hNna']
      have hCurRoA' : VkstRatPt3RoAt (pOut + 288) cur mRestA := hCurRoA
      have hGaSl' := sep_iff.mpr ⟨mGa, mRestA, huA, hdjA, hGaSl, rfl⟩
      rw [← show (96 : BitVec 64) = 96#64 from rfl] at hGaSl'
      refine ⟨sa, cur, _, mRestA, hRestA, hSaA, hCurRoA', hGaSl', ?_⟩
      by_cases hVa : VkstSurfEvalQValid sa cur
      · left; refine ⟨hVa, fun m1 hm1 => ?_⟩
        change (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m1 at hm1
        with_reducible apply vkst_nw_ne1_ret_rc (fun h => absurd rfl h); intro _
        with_reducible apply vkst_nw_add_vi
        with_reducible apply vkst_nw_add_vi
        obtain ⟨mGb, mRestB, huB, hdjB, hGbSl, hRestB⟩ :=
          sep_iff.mp (fperm% hm1 : (VkstWord64Slots (pOut + 192#64) 12 ⋆ _) m1)
        have hSbB := vkst_surfRoAt_frame (fperm% hRestB : (Eq mR ⋆ _) mRestB) hSbRo
        have hCurRoB := vkst_ratPt3RoAt_of_at
          (fperm% hRestB : (VkstRatPt3At (pOut + 288#64) cur ⋆ _) mRestB)
        apply wp_call_of_spec; apply hEval
        dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
        have hNnb' : ¬ (pSb = 0#64 ∨ pOut + 288 = 0#64 ∨ pOut + 192 = 0#64) := hNnb
        rw [ite_eq_right hNnb']
        have hCurRoB' : VkstRatPt3RoAt (pOut + 288) cur mRestB := hCurRoB
        have hGbSl' := sep_iff.mpr ⟨mGb, mRestB, huB, hdjB, hGbSl, rfl⟩
        rw [← show (192 : BitVec 64) = 192#64 from rfl] at hGbSl'
        refine ⟨sb, cur, _, mRestB, hRestB, hSbB, hCurRoB', hGbSl', ?_⟩
        by_cases hVb : VkstSurfEvalQValid sb cur
        · left; refine ⟨hVb, fun m2 hm2 => ?_⟩
          change (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m2 at hm2
          with_reducible apply vkst_nw_ne1_ret_rc (fun h => absurd rfl h); intro _
          have hCondT : (decide (1 ≤ cur.q) && decide (cur.q ≤ vkstMaxQ) &&
              decide (cur.q * sa.frameScale ≤ vkstMaxQS) &&
              decide (cur.q * sb.frameScale ≤ vkstMaxQS) &&
              decide (vkstInScaledQ cur.q cur.xQ) &&
              decide (vkstInScaledQ cur.q cur.yQ) &&
              decide (vkstInScaledQ cur.q cur.zQ)) = true := by
            simp [hVa.2.1, hVa.2.2.1, hVa.2.2.2.1, hVb.2.2.2.1,
              hVa.2.2.2.2.1, hVa.2.2.2.2.2.1, hVa.2.2.2.2.2.2]
          rw [hCondT] at hLoopEq; simp only [Bool.not_true] at hLoopEq
          rw [ite_eq_right (by decide : false ≠ true)] at hLoopEq
          have hM2Back : (VkstWord64Slots pOut 46 ⋆ Eq mR) m2 := by
            have s1 := vkst_word64Slots_of_surfGradOutAt
              (fperm% hm2 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m2)
            have s2 := vkst_word64Slots_of_surfGradOutAt
              (fperm% s1 : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m2)
            exact vkst_newton_recover_46 (fperm% s2)
          have hLds : ∀ {p : BitVec 64} {o : VkstSurfGradOutModel},
              (VkstSurfGradOutAt p o ⋆ fun _ => True) m2 →
              VkstI128RoAt p o.val m2 ∧ VkstI128RoAt (p + 16#64) o.gx m2 ∧
              VkstI128RoAt (p + 32#64) o.gy m2 ∧ VkstI128RoAt (p + 48#64) o.gz m2 := fun {p o} h =>
                by
            obtain ⟨m1', m2', hu', hdj', ⟨_, _, _, _, hC'⟩, _⟩ := sep_iff.mp h
            have h0 : (_ ⋆ fun _ => True) m2 := sep_iff.mpr ⟨m1', m2', hu', hdj', hC', trivial⟩
            exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At p o.val ⋆ _) m2),
              vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 16#64) o.gx ⋆ _) m2),
              vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 32#64) o.gy ⋆ _) m2),
              vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 48#64) o.gz ⋆ _) m2)⟩
          have hATr : (VkstSurfGradOutAt (pOut + 96#64) (vkstEvalSurfGradOut sa cur) ⋆
            fun _ => True) m2 := by
            obtain ⟨ma, mb, hu, hdj, hA, _⟩ :=
              sep_iff.mp (fperm% hm2 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m2)
            exact sep_iff.mpr ⟨ma, mb, hu, hdj, hA, trivial⟩
          have hBTr : (VkstSurfGradOutAt (pOut + 192#64) (vkstEvalSurfGradOut sb cur) ⋆
            fun _ => True) m2 := by
            obtain ⟨ma, mb, hu, hdj, hB, _⟩ :=
              sep_iff.mp (fperm% hm2 : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m2)
            exact sep_iff.mpr ⟨ma, mb, hu, hdj, hB, trivial⟩
          obtain ⟨rFa, rGax, rGay, rGaz⟩ := hLds hATr
          obtain ⟨rFb, rGbx, rGby, rGbz⟩ := hLds hBTr
          have hBndA := vkst_eval_surf_grad_bounds hVa
          have hBndB := vkst_eval_surf_grad_bounds hVb
          dsimp only at hBndA hBndB
          have hvFa : vkabI128Val (vkstEvalSurfGradOut sa cur).val =
              vkcbSurfEvalRawQ sa cur.xQ cur.yQ cur.zQ cur.q :=
            vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvFb : vkabI128Val (vkstEvalSurfGradOut sb cur).val =
              vkcbSurfEvalRawQ sb cur.xQ cur.yQ cur.zQ cur.q :=
            vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hGaEq : (vkstEvalSurfGradOut sa cur).gx = vkabI128OfInt (vkstSurfGradRawQ sa cur).1 ∧
              (vkstEvalSurfGradOut sa cur).gy = vkabI128OfInt (vkstSurfGradRawQ sa cur).2.1 ∧
              (vkstEvalSurfGradOut sa cur).gz = vkabI128OfInt (vkstSurfGradRawQ sa cur).2.2 := by
            unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sa cur with ⟨_, _, _⟩
            exact ⟨rfl, rfl, rfl⟩
          have hGbEq : (vkstEvalSurfGradOut sb cur).gx = vkabI128OfInt (vkstSurfGradRawQ sb cur).1 ∧
              (vkstEvalSurfGradOut sb cur).gy = vkabI128OfInt (vkstSurfGradRawQ sb cur).2.1 ∧
              (vkstEvalSurfGradOut sb cur).gz = vkabI128OfInt (vkstSurfGradRawQ sb cur).2.2 := by
            unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sb cur with ⟨_, _, _⟩
            exact ⟨rfl, rfl, rfl⟩
          have hvGax : vkabI128Val (vkstEvalSurfGradOut sa cur).gx = (vkstSurfGradRawQ sa cur).1 :=
            by
            rw [hGaEq.1]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvGay : vkabI128Val (vkstEvalSurfGradOut sa cur).gy =
            (vkstSurfGradRawQ sa cur).2.1 := by
            rw [hGaEq.2.1]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvGaz : vkabI128Val (vkstEvalSurfGradOut sa cur).gz =
            (vkstSurfGradRawQ sa cur).2.2 := by
            rw [hGaEq.2.2]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvGbx : vkabI128Val (vkstEvalSurfGradOut sb cur).gx = (vkstSurfGradRawQ sb cur).1 :=
            by
            rw [hGbEq.1]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvGby : vkabI128Val (vkstEvalSurfGradOut sb cur).gy =
            (vkstSurfGradRawQ sb cur).2.1 := by
            rw [hGbEq.2.1]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          have hvGbz : vkabI128Val (vkstEvalSurfGradOut sb cur).gz =
            (vkstSurfGradRawQ sb cur).2.2 := by
            rw [hGbEq.2.2]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
          -- Generalize raw values so `omega` / `simp` stay O(1)
          generalize hFaE : vkcbSurfEvalRawQ sa cur.xQ cur.yQ cur.zQ cur.q = fa at hvFa hLoopEq
          generalize hFbE : vkcbSurfEvalRawQ sb cur.xQ cur.yQ cur.zQ cur.q = fb at hvFb hLoopEq
          generalize hGAE : vkstSurfGradRawQ sa cur = gA at hvGax hvGay hvGaz hLoopEq
          generalize hGBE : vkstSurfGradRawQ sb cur = gB at hvGbx hvGby hvGbz hLoopEq
          rcases gA with ⟨gax, gay, gaz⟩; rcases gB with ⟨gbx, gby, gbz⟩
          dsimp only at hvGax hvGay hvGaz hvGbx hvGby hvGbz hLoopEq
          have hIn64Val : ∀ {x : Int}, vkstInVal x → vkstInI64 x := fun h => by
            unfold vkstInVal vkstValBound at h; constructor <;> omega
          have hIn64Grad : ∀ {x : Int}, vkstInGrad x → vkstInI64 x := fun h => by
            unfold vkstInGrad vkstGradBound at h; constructor <;> omega
          have hSextFail : ∀ (ok : Prop), ¬ ok →
              (vkstInVal fa ∧ vkstInVal fb ∧ vkstInGrad gax ∧ vkstInGrad gay ∧
               vkstInGrad gaz ∧ vkstInGrad gbx ∧ vkstInGrad gby ∧ vkstInGrad gbz → ok) →
              Q (6#64, ()) m2 := fun ok hNot hImp => by
            have hF : (decide (vkstInVal fa) && decide (vkstInVal fb) &&
                decide (vkstInGrad gax) && decide (vkstInGrad gay) &&
                decide (vkstInGrad gaz) && decide (vkstInGrad gbx) &&
                decide (vkstInGrad gby) && decide (vkstInGrad gbz)) = false := by
              apply Bool.eq_false_iff.mpr; intro hT
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
              exact hNot (hImp ⟨hT.1.1.1.1.1.1.1, hT.1.1.1.1.1.1.2, hT.1.1.1.1.1.2,
                hT.1.1.1.1.2, hT.1.1.1.2, hT.1.1.2, hT.1.2, hT.2⟩)
            rw [hF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq
            exact hFailWith vkstErrCertFail m2 (by decide) hM2Back hLoopEq
          rcases rFa with ⟨rFa1, rFa2, rFaLo, rFaHi⟩
          rcases rFb with ⟨rFb1, rFb2, rFbLo, rFbHi⟩
          rcases rGax with ⟨rGax1, rGax2, rGaxLo, rGaxHi⟩
          rcases rGay with ⟨rGay1, rGay2, rGayLo, rGayHi⟩
          rcases rGaz with ⟨rGaz1, rGaz2, rGazLo, rGazHi⟩
          rcases rGbx with ⟨rGbx1, rGbx2, rGbxLo, rGbxHi⟩
          rcases rGby with ⟨rGby1, rGby2, rGbyLo, rGbyHi⟩
          rcases rGbz with ⟨rGbz1, rGbz2, rGbzLo, rGbzHi⟩
          with_reducible apply vkst_nw_load64_off rFaLo
          with_reducible apply vkst_nw_load64_off rFbLo
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGaxLo)
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGayLo)
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGazLo)
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGbxLo)
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGbyLo)
          with_reducible apply vkst_nw_load64_off (by simpa [hOff] using rGbzLo)
          with_reducible apply (vkst_nw_sext_step rFa1 rFa2 hvFa (by simpa [hOff] using rFaHi) (fun
            h => hSextFail _ h (fun x => hIn64Val x.1))); intro hFa64 hFaLo
          with_reducible apply (vkst_nw_sext_step rFb1 rFb2 hvFb (by simpa [hOff] using rFbHi) (fun
            h => hSextFail _ h (fun x => hIn64Val x.2.1))); intro hFb64 hFbLo
          with_reducible apply (vkst_nw_sext_step rGax1 rGax2 hvGax (by simpa [hOff] using rGaxHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.1))); intro hGax64 hGaxLo
          with_reducible apply (vkst_nw_sext_step rGay1 rGay2 hvGay (by simpa [hOff] using rGayHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.2.1))); intro hGay64 hGayLo
          with_reducible apply (vkst_nw_sext_step rGaz1 rGaz2 hvGaz (by simpa [hOff] using rGazHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.2.2.1))); intro hGaz64 hGazLo
          with_reducible apply (vkst_nw_sext_step rGbx1 rGbx2 hvGbx (by simpa [hOff] using rGbxHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.2.2.2.1))); intro hGbx64 hGbxLo
          with_reducible apply (vkst_nw_sext_step rGby1 rGby2 hvGby (by simpa [hOff] using rGbyHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.2.2.2.2.1))); intro hGby64 hGbyLo
          with_reducible apply (vkst_nw_sext_step rGbz1 rGbz2 hvGbz (by simpa [hOff] using rGbzHi)
            (fun h => hSextFail _ h (fun x => hIn64Grad x.2.2.2.2.2.2.2))); intro hGbz64 hGbzLo
          rw [hFaLo, hFbLo, hGaxLo, hGayLo, hGazLo, hGbxLo, hGbyLo, hGbzLo]
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _ (vkst_nw_val_shift_fail
            hFa64 h) (fun x => x.1))); intro hfaO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _ (vkst_nw_val_shift_fail
            hFb64 h) (fun x => x.2.1))); intro hfbO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGax64 h) (fun x => x.2.2.1))); intro hgaxO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGay64 h) (fun x => x.2.2.2.1))); intro hgayO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGaz64 h) (fun x => x.2.2.2.2.1))); intro hgazO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGbx64 h) (fun x => x.2.2.2.2.2.1))); intro hgbxO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGby64 h) (fun x => x.2.2.2.2.2.2.1))); intro hgbyO
          with_reducible apply (vkst_nw_shift_imm_step (fun h => hSextFail _
            (vkst_nw_grad_shift_fail hGbz64 h) (fun x => x.2.2.2.2.2.2.2))); intro hgbzO
          have hfaV := vkst_nw_val_shift_ok hFa64 hfaO
          have hfbV := vkst_nw_val_shift_ok hFb64 hfbO
          have hgaxV := vkst_nw_grad_shift_ok hGax64 hgaxO
          have hgayV := vkst_nw_grad_shift_ok hGay64 hgayO
          have hgazV := vkst_nw_grad_shift_ok hGaz64 hgazO
          have hgbxV := vkst_nw_grad_shift_ok hGbx64 hgbxO
          have hgbyV := vkst_nw_grad_shift_ok hGby64 hgbyO
          have hgbzV := vkst_nw_grad_shift_ok hGbz64 hgbzO
          have hInOk : (decide (vkstInVal fa) && decide (vkstInVal fb) &&
              decide (vkstInGrad gax) && decide (vkstInGrad gay) &&
              decide (vkstInGrad gaz) && decide (vkstInGrad gbx) &&
              decide (vkstInGrad gby) && decide (vkstInGrad gbz)) = true := by
            simp [hfaV, hfbV, hgaxV, hgayV, hgazV, hgbxV, hgbyV, hgbzV]
          rw [hInOk] at hLoopEq; simp only [Bool.not_true] at hLoopEq
          rw [ite_eq_right (by decide : false ≠ true)] at hLoopEq
          have hm2Clean : (VkstWord64Slots pOut 4 ⋆ VkstWord64Slots (pOut + 32#64) 2 ⋆
              VkstWord64Slots (pOut + 48#64) 2 ⋆ VkstWord64Slots (pOut + 64#64) 2 ⋆
              VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1 ⋆
              VkstWord64Slots (pOut + 96#64) 12 ⋆ VkstWord64Slots (pOut + 192#64) 12 ⋆
              VkstRatPt3At (pOut + 288#64) cur ⋆ VkstWord64Slots (pOut + 320#64) 2 ⋆
              VkstWord64Slots (pOut + 336#64) 4 ⋆ Eq mR) m2 := by
            have s1 := vkst_word64Slots_of_surfGradOutAt
              (fperm% hm2 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m2)
            have s2 := vkst_word64Slots_of_surfGradOutAt
              (fperm% s1 : (VkstSurfGradOutAt (pOut + 192#64) _ ⋆ _) m2)
            rw [vkst_newton_slots_split12 pOut, vkst_newton_slots_split6 (pOut + 320#64)] at s2
            simp only [BitVec.add_assoc] at s2; fperm s2
          have hit1 : (it + 1#64).toNat = it.toNat + 1 :=
            vkst_bv64_add1_toNat (by unfold vkstMaxNewtonIters at hmi2; omega)
          with_reducible exact (vkst_newton_gram_wp hMulHi hSub128 hMul128 hTol hEval hAxis
            hSaRo hSbRo hRmR hNna hNnb hqo64 htan64 htad64 htbn64 htbd64
            lTan lTad lTbn lTbd hCfgV hVa hitLt hfaV hfbV hgaxV hgayV hgazV hgbxV hgbyV hgbzV
            hm2Clean hLoopEq hPostH (fun nxt outStep mNext hNext hEqNext => _ih _ mNext
              ⟨⟨by rw [hit1]; omega, nxt, outStep, hNext, by
                rw [show cfg.maxIters - (it + 1#64).toNat = cfg.maxIters - it.toNat - 1 by
                  rw [hit1]; omega, hit1]; exact hEqNext⟩, by dsimp only; rw [hit1]; omega⟩))
        · right; refine ⟨hVb, ?_⟩
          with_reducible apply vkst_nw_ne1_ret_rc _ (fun h => absurd h (by decide)); intro _
          have hF : (decide (1 ≤ cur.q) && decide (cur.q ≤ vkstMaxQ) &&
              decide (cur.q * sa.frameScale ≤ vkstMaxQS) &&
              decide (cur.q * sb.frameScale ≤ vkstMaxQS) &&
              decide (vkstInScaledQ cur.q cur.xQ) &&
              decide (vkstInScaledQ cur.q cur.yQ) &&
              decide (vkstInScaledQ cur.q cur.zQ)) = false := by
            apply Bool.eq_false_iff.mpr; intro hT
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
            exact hVb ⟨hSbV, hT.1.1.1.1.1.1, hT.1.1.1.1.1.2, hT.1.1.1.2,
              hT.1.1.2, hT.1.2, hT.2⟩
          rw [hF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq
          have s1 := vkst_word64Slots_of_surfGradOutAt
            (fperm% hm1 : (VkstSurfGradOutAt (pOut + 96#64) _ ⋆ _) m1)
          exact hFailWith vkstErrDegenerate m1 (by decide) (vkst_newton_recover_46 (fperm% s1))
            hLoopEq
      · right; refine ⟨hVa, ?_⟩
        with_reducible apply vkst_nw_ne1_ret_rc _ (fun h => absurd h (by decide)); intro _
        have hF : (decide (1 ≤ cur.q) && decide (cur.q ≤ vkstMaxQ) &&
            decide (cur.q * sa.frameScale ≤ vkstMaxQS) &&
            decide (cur.q * sb.frameScale ≤ vkstMaxQS) &&
            decide (vkstInScaledQ cur.q cur.xQ) &&
            decide (vkstInScaledQ cur.q cur.yQ) &&
            decide (vkstInScaledQ cur.q cur.zQ)) = false := by
          apply Bool.eq_false_iff.mpr; intro hT
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
          exact hVa ⟨hSaV, hT.1.1.1.1.1.1, hT.1.1.1.1.1.2, hT.1.1.1.1.2,
            hT.1.1.2, hT.1.2, hT.2⟩
        rw [hF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq
        exact hFailWith vkstErrDegenerate ml (by decide) (vkst_newton_recover_46 (fperm% hMl))
          hLoopEq
    · intro hitB
      have hitEnd : cfg.maxIters - it.toNat = 0 := by
        simp only [CmpOp.evalBits] at hitB; have := of_decide_eq_false hitB; rw [hmiN] at this
        omega
      rw [hitEnd] at hLoopEq; dsimp only [vkstNewtonLoop] at hLoopEq
      rcases vkst_ratPt3RoAt_of_at (fperm% hMl : (VkstRatPt3At (pOut + 288#64) cur ⋆
        _) ml) with ⟨_, _, _, _, lCx0, _, _, _⟩
      rw [vkst_newton_slots_split12 pOut] at hMl
      have hP04 : VkstWord64Slots pOut 4 =
          (VkstWord64Slots pOut 1 ⋆ VkstWord64Slots (pOut + 8#64) 1 ⋆
           VkstWord64Slots (pOut + 16#64) 1 ⋆ VkstWord64Slots (pOut + 24#64) 1) := by
        have a1 := vkst_word64Slots_append pOut 1 3
        have a2 := vkst_word64Slots_append (pOut + 8#64) 1 2
        have a3 := vkst_word64Slots_append (pOut + 16#64) 1 1
        simp only [BitVec.add_assoc] at a2 a3
        change VkstWord64Slots (pOut + 8#64) 3 = (VkstWord64Slots (pOut + 8#64) 1 ⋆
          VkstWord64Slots (pOut + 16#64) 2) at a2
        change VkstWord64Slots (pOut + 16#64) 2 = (VkstWord64Slots (pOut + 16#64) 1 ⋆
          VkstWord64Slots (pOut + 24#64) 1) at a3
        rw [a1, a2, a3]; funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
      rw [hP04] at hMl
      obtain ⟨ok0, m1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 cur.xQ) (fperm% hMl :
        (VkstWord64Slots pOut 1 ⋆ _) ml)
      obtain ⟨ok1, m2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 cur.yQ) (fperm% m1 :
        (VkstWord64Slots (pOut + 8#64) 1 ⋆ _) _)
      obtain ⟨ok2, m3⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 cur.zQ) (fperm% m2 :
        (VkstWord64Slots (pOut + 16#64) 1 ⋆ _) _)
      obtain ⟨ok3, m4⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.qOut) (fperm% m3 :
        (VkstWord64Slots (pOut + 24#64) 1 ⋆ _) _)
      obtain ⟨ok4, m5⟩ := vkst_word64Slots_one_store it (fperm% m4 : (VkstWord64Slots (pOut +
        80#64) 1 ⋆ _) _)
      obtain ⟨ok5, m6⟩ := vkst_word64Slots_one_store 0#64 (fperm% m5 : (VkstWord64Slots (pOut +
        88#64) 1 ⋆ _) _)
      have hL1 := (vkst_ratPt3RoAt_of_at (fperm% m1 : (VkstRatPt3At (pOut + 288#64) cur ⋆
        _) _)).2.2.2.2.2.1
      have hL2 := (vkst_ratPt3RoAt_of_at (fperm% m2 : (VkstRatPt3At (pOut + 288#64) cur ⋆
        _) _)).2.2.2.2.2.2.1
      with_reducible apply vkst_nw_load64_off lCx0
      with_reducible apply vkst_nw_store64_0 ok0
      with_reducible apply vkst_nw_load64_off (by simpa [hOff] using hL1)
      with_reducible apply vkst_nw_store64_off ok1
      with_reducible apply vkst_nw_load64_off (by simpa [hOff] using hL2)
      with_reducible apply vkst_nw_store64_off ok2
      with_reducible apply vkst_nw_store64_off ok3
      with_reducible apply vkst_nw_store64_off ok4
      with_reducible apply vkst_nw_store64_off_imm ok5
      with_reducible apply vkst_nw_ret_imm
      have c0 := vkst_word64Slots_of_cell64 (fperm% m6 : (cell64 pOut _ ⋆ _) _)
      have c1 := vkst_word64Slots_of_cell64 (fperm% c0 : (cell64 (pOut + 8#64) _ ⋆ _) _)
      have c2 := vkst_word64Slots_of_cell64 (fperm% c1 : (cell64 (pOut + 16#64) _ ⋆ _) _)
      have c3 := vkst_word64Slots_of_cell64 (fperm% c2 : (cell64 (pOut + 24#64) _ ⋆ _) _)
      have c4 := vkst_word64Slots_of_cell64 (fperm% c3 : (cell64 (pOut + 80#64) _ ⋆ _) _)
      have c5 := vkst_word64Slots_of_cell64 (fperm% c4 : (cell64 (pOut + 88#64) _ ⋆ _) _)
      exact hFailWith vkstErrCertFail _ (by decide)
        (vkst_newton_recover_46 (by rw [vkst_newton_slots_split12 pOut, hP04]; fperm c5)) hLoopEq

/-- 14. `brep_vkst_newton_project_step` [EXPORT]: verified normal-plane Newton projector WP. -/
public theorem vkst_newton_project_step_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec)
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec)
    (hMul128 : Γ.Has "brep_vkst_mul_i128_i64" vkstMulI128I64Spec)
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hAxis : Γ.Has "brep_vkst_newton_axis_delta" vkstNewtonAxisDeltaSpec) :
    ∀ xs m Q X, vkstNewtonProjectStepSpec xs m Q X →
      Func.wp Γ brep_vkst_newton_project_step.body xs m Q X := by
  dsimp [brep_vkst_newton_project_step, vkstNewtonProjectStepSpec]
  rintro ⟨pSa, pSb, pP0, pCfg, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSa = 0#64 ∨ pSb = 0#64 ∨ pP0 = 0#64 ∨ pCfg = 0#64 ∨ pOut = 0#64
  · rw [ite_eq_left hNull] at hPre
    by_cases h1 : pSa = 0#64
    · subst h1; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
    · refine ⟨fun hc => absurd (of_decide_eq_true hc) h1, fun _ => ?_⟩
      by_cases h2 : pSb = 0#64
      · subst h2; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
      · refine ⟨fun hc => absurd (of_decide_eq_true hc) h2, fun _ => ?_⟩
        by_cases h3 : pP0 = 0#64
        · subst h3; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
        · refine ⟨fun hc => absurd (of_decide_eq_true hc) h3, fun _ => ?_⟩
          by_cases h4 : pCfg = 0#64
          · subst h4; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
          · refine ⟨fun hc => absurd (of_decide_eq_true hc) h4, fun _ => ?_⟩
            have h5 : pOut = 0#64 := by
              rcases hNull with h | h | h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact absurd h h3
              · exact absurd h h4
              · exact h
            subst h5; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
  · rw [ite_eq_right hNull] at hPre
    have hSaNe : pSa ≠ 0#64 := fun h => hNull (Or.inl h)
    have hSbNe : pSb ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hP0Ne : pP0 ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hCfgNe : pCfg ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hOutNe : pOut ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨sa, sb, p0, cfg, R, mR, hRmR, hOutNw, hSaRo, hSbRo, hP0Ro, hCfgRo, hMem, hDisj⟩ := hPre
    dsimp only at hOutNw hSaRo hSbRo hP0Ro hCfgRo hMem hDisj
    have hHold : VkstHold (
        (VkstNewtonCfgValid sa sb cfg ∧
          let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
          if rc = vkstOk then
            ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
          else
            ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') ∨
        (¬ VkstNewtonCfgValid sa sb cfg ∧ Q (3#64, ()) m)) := ⟨hDisj⟩
    clear hDisj
    have hFail3 : VkstHold (¬ VkstNewtonCfgValid sa sb cfg → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val.elim (fun h => absurd h.1 hN) (fun h => h.2)⟩
    have hLiftRo : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v := fun hld =>
      loadVal_frame (fperm% hMem : (Eq mR ⋆ VkstWord64Slots pOut 46) m) hld
    have hSaM := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSaRo
    have hSbM := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSbRo
    rcases hCfgRo with ⟨hqo64, htan64, htad64, htbn64, htbd64, hmi64,
      lQo, lTan, lTad, lTbn, lTbd, lMi⟩
    have hqoN := vkst_bv64_ofNat_toNat hqo64
    have hmiN := vkst_bv64_ofNat_toNat hmi64
    have htanN := vkst_bv64_ofNat_toNat htan64
    have htadN := vkst_bv64_ofNat_toNat htad64
    have htbnN := vkst_bv64_ofNat_toNat htbn64
    have htbdN := vkst_bv64_ofNat_toNat htbd64
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hSaNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hSbNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hP0Ne, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hCfgNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hOutNe, fun _ => ?_⟩
    refine ⟨_, hLiftRo lQo, ?_⟩
    refine ⟨_, hLiftRo lMi, ?_⟩
    refine ⟨fun hc => by
      have h0 : cfg.qOut = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hqoN] at this; exact this
      exact hFail3.val fun h => by have := h.1; omega, fun hqoNe0 => ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [hqoN, show (256 : BitVec 64).toNat = 256 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.1; unfold vkstMaxQ at this; omega, fun hqoLe => ?_⟩
    refine ⟨fun hc => by
      have h0 : cfg.maxIters = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hmiN] at this; exact this
      exact hFail3.val fun h => by have := h.2.2.1; omega, fun hmiNe0 => ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [hmiN, show (8 : BitVec 64).toNat = 8 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.2.2.1; unfold vkstMaxNewtonIters at this; omega,
        fun hmiLe => ?_⟩
    refine ⟨_, hLiftRo lTan, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [htanN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.2.2.2.1; unfold vkstMaxTol at this; omega,
        fun htanLeB => ?_⟩
    refine ⟨_, hLiftRo lTad, ?_⟩
    refine ⟨fun hc => by
      have h0 : cfg.tolADen = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [htadN] at this; exact this
      exact hFail3.val fun h => by have := h.2.2.2.2.2.1; omega, fun htadNe0 => ?_⟩
    refine ⟨_, hLiftRo lTad, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [htadN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.2.2.2.2.2.1; unfold vkstMaxTol at this; omega,
        fun htadLeB => ?_⟩
    refine ⟨_, hLiftRo lTbn, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [htbnN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this; omega,
        fun htbnLeB => ?_⟩
    refine ⟨_, hLiftRo lTbd, ?_⟩
    refine ⟨fun hc => by
      have h0 : cfg.tolBDen = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [htbdN] at this; exact this
      exact hFail3.val fun h => by have := h.2.2.2.2.2.2.2.2.1; omega, fun htbdNe0 => ?_⟩
    refine ⟨_, hLiftRo lTbd, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
      rw [htbdN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
      exact hFail3.val fun h => by have := h.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this; omega,
        fun htbdLeB => ?_⟩
    have hqo1 : 1 ≤ cfg.qOut := by
      have : cfg.qOut ≠ 0 := fun hz => of_decide_eq_false hqoNe0 (by rw [hz]; rfl); omega
    have hqo2 : cfg.qOut ≤ vkstMaxQ := by
      have := of_decide_eq_false hqoLe; dsimp only [Arg.val] at this
      rw [hqoN, show (256 : BitVec 64).toNat = 256 from rfl] at this; unfold vkstMaxQ; omega
    have hmi1 : 1 ≤ cfg.maxIters := by
      have : cfg.maxIters ≠ 0 := fun hz => of_decide_eq_false hmiNe0 (by rw [hz]; rfl); omega
    have hmi2 : cfg.maxIters ≤ vkstMaxNewtonIters := by
      have := of_decide_eq_false hmiLe; dsimp only [Arg.val] at this
      rw [hmiN, show (8 : BitVec 64).toNat = 8 from rfl] at this; unfold vkstMaxNewtonIters; omega
    have htanLe : cfg.tolANum ≤ vkstMaxTol := by
      have := of_decide_eq_false htanLeB; dsimp only [Arg.val] at this
      rw [htanN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at this; unfold vkstMaxTol
      omega
    have htad1 : 1 ≤ cfg.tolADen := by
      have : cfg.tolADen ≠ 0 := fun hz => of_decide_eq_false htadNe0 (by rw [hz]; rfl); omega
    have htad2 : cfg.tolADen ≤ vkstMaxTol := by
      have := of_decide_eq_false htadLeB; dsimp only [Arg.val] at this
      rw [htadN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at this; unfold vkstMaxTol
      omega
    have htbnLe : cfg.tolBNum ≤ vkstMaxTol := by
      have := of_decide_eq_false htbnLeB; dsimp only [Arg.val] at this
      rw [htbnN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at this; unfold vkstMaxTol
      omega
    have htbd1 : 1 ≤ cfg.tolBDen := by
      have : cfg.tolBDen ≠ 0 := fun hz => of_decide_eq_false htbdNe0 (by rw [hz]; rfl); omega
    have htbd2 : cfg.tolBDen ≤ vkstMaxTol := by
      have := of_decide_eq_false htbdLeB; dsimp only [Arg.val] at this
      rw [htbdN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at this; unfold vkstMaxTol
      omega
    apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, vkstCheckSurfSpec]
    rw [ite_eq_right hSaNe]
    refine ⟨sa, hSaM, fun rcA _ hIffA => ?_⟩
    refine ⟨fun hNeA => hFail3.val fun h => of_decide_eq_true hNeA (hIffA.mpr
      h.2.2.2.2.2.2.2.2.2.2.1), fun hEqA => ?_⟩
    have hSaV : VkabSurfValid sa := hIffA.mp (Decidable.of_not_not (of_decide_eq_false hEqA))
    apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, vkstCheckSurfSpec]
    rw [ite_eq_right hSbNe]
    refine ⟨sb, hSbM, fun rcB _ hIffB => ?_⟩
    refine ⟨fun hNeB => hFail3.val fun h => of_decide_eq_true hNeB (hIffB.mpr
      h.2.2.2.2.2.2.2.2.2.2.2.1), fun hEqB => ?_⟩
    have hSbV : VkabSurfValid sb := hIffB.mp (Decidable.of_not_not (of_decide_eq_false hEqB))
    have hscA := vkst_bv64_ofNat_toNat hSaRo.1.2.2.1
    have hscB := vkst_bv64_ofNat_toNat hSbRo.1.2.2.1
    refine ⟨_, hLiftRo hSaRo.2.2.2.1, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at hgt
      rw [BitVec.toNat_mul, hqoN, hscA,
        Nat.mod_eq_of_lt (by
          have hsc := hSaV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hqo2
          have := Nat.mul_le_mul hqo2 hsc; omega),
        show (4096 : BitVec 64).toNat = 4096 from rfl] at hgt
      exact hFail3.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxQS at this; omega, fun hqsAOk => ?_⟩
    refine ⟨_, hLiftRo hSbRo.2.2.2.1, ?_⟩
    refine ⟨fun hc => by
      have hgt := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at hgt
      rw [BitVec.toNat_mul, hqoN, hscB,
        Nat.mod_eq_of_lt (by
          have hsc := hSbV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hqo2
          have := Nat.mul_le_mul hqo2 hsc; omega),
        show (4096 : BitVec 64).toNat = 4096 from rfl] at hgt
      exact hFail3.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2; unfold vkstMaxQS at this; omega, fun hqsBOk => ?_⟩
    have hqsA : cfg.qOut * sa.frameScale ≤ vkstMaxQS := by
      have hle := of_decide_eq_false hqsAOk; dsimp only [Arg.val, lift2] at hle
      rw [BitVec.toNat_mul, hqoN, hscA,
        Nat.mod_eq_of_lt (by
          have hsc := hSaV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hqo2
          have := Nat.mul_le_mul hqo2 hsc; omega),
        show (4096 : BitVec 64).toNat = 4096 from rfl] at hle; unfold vkstMaxQS; omega
    have hqsB : cfg.qOut * sb.frameScale ≤ vkstMaxQS := by
      have hle := of_decide_eq_false hqsBOk; dsimp only [Arg.val, lift2] at hle
      rw [BitVec.toNat_mul, hqoN, hscB,
        Nat.mod_eq_of_lt (by
          have hsc := hSbV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hqo2
          have := Nat.mul_le_mul hqo2 hsc; omega),
        show (4096 : BitVec 64).toNat = 4096 from rfl] at hle; unfold vkstMaxQS; omega
    have hCfgV : VkstNewtonCfgValid sa sb cfg :=
      ⟨hqo1, hqo2, hmi1, hmi2, htanLe, htad1, htad2, htbnLe, htbd1, htbd2,
        hSaV, hSbV, hqsA, hqsB⟩
    have hPostH : VkstHold (let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
        if rc = vkstOk then ∀ m', (VkstNewtonOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
        else ∀ m', (VkstWord64Slots pOut 46 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') :=
      ⟨hHold.val.elim (fun h => h.2) (fun h => absurd hCfgV h.1)⟩
    clear hHold hFail3
    have hSubNe : ∀ off : Nat, off < 368 → pOut + BitVec.ofNat 64 off ≠ 0#64 := fun off hoff h0 =>
      by
      have hPoutPos : 0 < pOut.toNat :=
        Classical.byContradiction fun h => hOutNe (BitVec.eq_of_toNat_eq (by simp; omega))
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
    have hNna : ¬ (pSa = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 96#64 = 0#64) := by
      rintro (h | h | h); exact hSaNe h; exact hSubNe 288 (by decide) h
      exact hSubNe 96 (by decide) h
    have hNnb : ¬ (pSb = 0#64 ∨ pOut + 288#64 = 0#64 ∨ pOut + 192#64 = 0#64) := by
      rintro (h | h | h); exact hSbNe h; exact hSubNe 288 (by decide) h
      exact hSubNe 192 (by decide) h
    have hCurSplit : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
        VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstWord64Slots (pOut + 288#64) 4 ⋆
        VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m := by
      have a1 := vkst_word64Slots_append pOut 12 34
      have a2 := vkst_word64Slots_append (pOut + 96#64) 12 22
      have a3 := vkst_word64Slots_append (pOut + 192#64) 12 10
      have a4 := vkst_word64Slots_append (pOut + 288#64) 4 6
      simp only [BitVec.add_assoc] at a2 a3 a4
      change VkstWord64Slots (pOut + 96#64) 34 = (VkstWord64Slots (pOut + 96#64) 12 ⋆
        VkstWord64Slots (pOut + 192#64) 22) at a2
      change VkstWord64Slots (pOut + 192#64) 22 = (VkstWord64Slots (pOut + 192#64) 12 ⋆
        VkstWord64Slots (pOut + 288#64) 10) at a3
      change VkstWord64Slots (pOut + 288#64) 10 = (VkstWord64Slots (pOut + 288#64) 4 ⋆
        VkstWord64Slots (pOut + 320#64) 6) at a4
      rw [a1, a2, a3, a4] at hMem; fperm hMem
    have hCur4 : (VkstWord64Slots (pOut + 288#64) 1 ⋆ VkstWord64Slots (pOut + 296#64) 1 ⋆
        VkstWord64Slots (pOut + 304#64) 1 ⋆ VkstWord64Slots (pOut + 312#64) 1 ⋆
        VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
        VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) m := by
      have c1 := vkst_word64Slots_append (pOut + 288#64) 1 3
      have c2 := vkst_word64Slots_append (pOut + 296#64) 1 2
      have c3 := vkst_word64Slots_append (pOut + 304#64) 1 1
      simp only [BitVec.add_assoc] at c1 c2 c3
      change VkstWord64Slots (pOut + 288#64) 4 = (VkstWord64Slots (pOut + 288#64) 1 ⋆
        VkstWord64Slots (pOut + 296#64) 3) at c1
      change VkstWord64Slots (pOut + 296#64) 3 = (VkstWord64Slots (pOut + 296#64) 1 ⋆
        VkstWord64Slots (pOut + 304#64) 2) at c2
      change VkstWord64Slots (pOut + 304#64) 2 = (VkstWord64Slots (pOut + 304#64) 1 ⋆
        VkstWord64Slots (pOut + 312#64) 1) at c3
      rw [c1, c2, c3] at hCurSplit; fperm hCurSplit
    obtain ⟨okC0, mc0⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 p0.xQ) (fperm% hCur4 :
      (VkstWord64Slots (pOut + 288#64) 1 ⋆ _) m)
    obtain ⟨okC1, mc1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 p0.yQ) (fperm% mc0 :
      (VkstWord64Slots (pOut + 296#64) 1 ⋆ _) _)
    obtain ⟨okC2, mc2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 p0.zQ) (fperm% mc1 :
      (VkstWord64Slots (pOut + 304#64) 1 ⋆ _) _)
    obtain ⟨okC3, mc3⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 p0.q) (fperm% mc2 :
      (VkstWord64Slots (pOut + 312#64) 1 ⋆ _) _)
    let mCur0 := storeMem (storeMem (storeMem (storeMem m i64 (pOut +
      288#64) (BitVec.ofInt 64 p0.xQ))
        i64 (pOut + 296#64) (BitVec.ofInt 64 p0.yQ)) i64 (pOut + 304#64) (BitVec.ofInt 64 p0.zQ))
        i64 (pOut + 312#64) (BitVec.ofNat 64 p0.q)
    have hCurInit : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
        VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) p0 ⋆
        VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR) mCur0 := by
      obtain ⟨mCa, mCb, huC, hdjC, hCC, hRestC⟩ := sep_iff.mp
        (fperm% mc3 : ((cell64 (pOut + 288#64) _ ⋆ cell64 (pOut + 296#64) _ ⋆
          cell64 (pOut + 304#64) _ ⋆ cell64 (pOut + 312#64) _) ⋆
          (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
           VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstWord64Slots (pOut + 320#64) 6 ⋆ Eq mR)) _)
      have hAt : VkstRatPt3At (pOut + 288#64) p0 mCa :=
        ⟨hP0Ro.1, hP0Ro.2.1, hP0Ro.2.2.1, hP0Ro.2.2.2.1, by simp only [BitVec.add_assoc]; exact hCC⟩
      have := sep_iff.mpr ⟨mCa, mCb, huC, hdjC, hAt, hRestC⟩
      fperm this
    have hBndOut : (16384 : BitVec 64) * BitVec.ofNat 64 cfg.qOut =
        BitVec.ofNat 64 (16384 * cfg.qOut) := by
      apply BitVec.eq_of_toNat_eq; unfold vkstMaxQ at hqo2
      rw [BitVec.toNat_mul, show (16384 : BitVec 64).toNat = 16384 from rfl, hqoN,
        vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    have hSpnOut : BitVec.ofNat 64 (16384 * cfg.qOut) * (2 : BitVec 64) =
        BitVec.ofNat 64 (2 * (16384 * cfg.qOut)) := by
      apply BitVec.eq_of_toNat_eq; unfold vkstMaxQ at hqo2
      rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
        show (2 : BitVec 64).toNat = 2 from rfl,
        vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hLiftP : ∀ {ml : Mem 64} {F : Mem 64 → Prop}, (Eq mR ⋆ F) ml →
        ∀ {t a v}, loadVal mR t a = some v → loadVal ml t a = some v :=
      fun {_ _} hml {_ _ _} hld => loadVal_frame hml hld
    refine ⟨_, hLiftRo hP0Ro.2.2.2.2.1, okC0, ?_⟩
    refine ⟨_, hLiftP (fperm% mc0) hP0Ro.2.2.2.2.2.1, okC1, ?_⟩
    refine ⟨_, hLiftP (fperm% mc1) hP0Ro.2.2.2.2.2.2.1, okC2, ?_⟩
    refine ⟨_, hLiftP (fperm% mc2) hP0Ro.2.2.2.2.2.2.2, okC3, ?_⟩
    with_reducible apply vkst_nw_mul_iv
    with_reducible apply vkst_nw_mul_vi
    rw [hBndOut, hSpnOut]
    with_reducible exact (vkst_newton_loop_wp (X := X) hMulHi hSub128 hMul128 hTol hEval hAxis
      hSaRo hSbRo hRmR hNna hNnb hqo64 hmi64 htan64 htad64 htbn64 htbd64
      lTan lTad lTbn lTbd hCfgV hCurInit hPostH)

#assert_std3 vkst_newton_project_step_wp

end LeanQbe.T.Examples.BRep.Proofs
