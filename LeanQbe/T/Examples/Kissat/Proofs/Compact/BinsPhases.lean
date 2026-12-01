/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Binary-Watch Compaction Phase Helpers (`Proofs.Compact.BinsPhases`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

public theorem bv64_mul4_eq {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat :=
  bv64_mul4_div4 (by omega)

public theorem bv64_shl1_add1_nat {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 :=
  bv64_shl1_add1_toNat h

public theorem bv64_shl2_add_nat {x : BitVec 64} {d : Nat} (hd : d < 4)
    (h : 4 * x.toNat + 4 ≤ 2 ^ 64) :
    (x <<< (2 : Nat) + BitVec.ofNat 64 d).toNat = 4 * x.toNat + d := by
  have h1 : (x <<< (2 : Nat)).toNat = 4 * x.toNat := bv64_shl2_toNat (by omega)
  have h2 : (BitVec.ofNat 64 d).toNat = d := bv64_ofNat_toNat (by omega)
  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]

@[expose] public def binsPostPExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h l off64 end64 keptP q wvecP wstkP : Val i64) (J1 : Cont [i64, i64]) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js_3 =>
  Blocks.cons (fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var end64, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_25.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_25.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.jump Js_3.fst (Arg.var p.fst, ())))
  (Expr.group (sig := [[]]) (fun _Js_4 =>
  Blocks.cons (fun _ =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 464, ())⟩ fun p_28 =>
  Expr.load i64 (Arg.var p_28.fst) fun ld =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var end64, Arg.var q, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 464, ())⟩ fun p =>
  Expr.store (Arg.var p_30.fst) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var l, Arg.imm 1, ())⟩ fun p =>
  Expr.jump J1 (Arg.var keptP, Arg.var p.fst, ()))) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var q, Arg.var off64, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
  (Expr.jump Js.fst ())))
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var l, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var q, Arg.var off64, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.store (Arg.var p_28.fst) (Arg.var p.fst)
  (Expr.jump Js.fst ())))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var q, ())

@[expose] public def binsPLoopExpr (Val : Ty → Type) (Cont : List Ty → Type)
    (h kept l off64 end64 wvecP wstkP mapP valsP nlits : Val i64)
    (keep_l : Val .bool) (J1 : Cont [i64, i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js_2 =>
  Blocks.cons (fun p_23 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_23.snd.fst, Arg.var end64, ())⟩
    fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
  (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_23.snd.fst, Arg.imm 4, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p.fst, ())⟩ fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_6 =>
  Expr.group (sig := [[i64, i64, i64]]) (fun _Js =>
  Blocks.cons (fun p =>
  Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
    Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483648, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst)
  (Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483647, ())⟩ fun p =>
  Expr.group (sig := [[i64, i64]]) (fun _Js_3 =>
  Blocks.cons (fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.fst, Arg.imm 1, ())⟩ fun p_25 =>
  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_25.fst, Arg.var p.snd.fst, ())) Blocks.nil)
    fun Js =>
  Expr.jnz (Arg.var keep_l)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_25 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p_25.fst, Arg.var nlits, ())⟩
    fun p_26 =>
  Expr.jnz (Arg.var p_26.fst)
  (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_28.fst, Arg.imm 4, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.load i32 (Arg.var p_30.fst) fun ld_7 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var ld_7, Arg.imm 4294967295, ())⟩
    fun p_31 =>
  Expr.jnz (Arg.var p_31.fst)
  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_32 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_32.fst, ())⟩ fun p_33 =>
  Expr.load i8 (Arg.var p_33.fst) fun ld =>
  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_34 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_35 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_34.fst, ())⟩ fun p_36 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var p_35.fst, Arg.var p_36.fst, ())⟩
    fun p_37 =>
  Expr.jnz (Arg.var p_37.fst)
  (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_38 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_38.fst, ())⟩ fun p_39 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_39.fst, Arg.imm 4, ())⟩ fun p_40 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var mapP, Arg.var p_40.fst, ())⟩ fun p_41 =>
  Expr.load i32 (Arg.var p_41.fst) fun ld =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_42 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p_42.fst, Arg.var p.fst, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_23.snd.snd.fst, Arg.imm 4, ())⟩ fun p_43 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wstkP, Arg.var p_43.fst, ())⟩ fun p_44 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 2147483647, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var p.fst, Arg.imm 2147483648, ())⟩ fun p =>
  Expr.store (Arg.var p.fst) (Arg.var p_44.fst)
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.snd.fst, Arg.imm 1, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.fst, Arg.imm 1, ())⟩ fun p_45 =>
  Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.snd.fst, ())))
  (Expr.let_ ⟨OpCode.add i64, (Arg.var p_23.snd.fst, Arg.imm 2, ())⟩ fun p =>
  Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p.fst, Arg.var p_23.snd.snd.fst, ())))
  (binsPostPExpr Val Cont h l off64 end64 p_23.fst p_23.snd.snd.fst wvecP wstkP J1)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var kept, Arg.var off64, Arg.var off64, ())


private structure BPKSt (q0 end0 : Nat) where
  k : BitVec 64
  hk_ge : q0 ≤ k.toNat
  hk_le : k.toNat ≤ end0

private structure BPInSt (off0 end0 : Nat) where
  kept : BitVec 64
  p : BitVec 64
  q : BitVec 64
  hq_ge : off0 ≤ q.toNat
  hqp : q.toNat ≤ p.toNat
  hp_le : p.toNat ≤ end0


private theorem kissat_compact_binaries_post_p {Γ : Env} {Q : Post []} {X : XPost}
    {J1 : Cont [i64, i64]} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {inv ar : List (BitVec 32)} {vals : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp old_cv ncv l off64 end64 keptP q : BitVec 64} {off0 sz0 : Nat}
    {wvecL wstkL wstkP : List (BitVec 32)} {wuL : BitVec 64} {mP : Mem 64}
    (hoff_def : off0 = watchOff wvecL l.toNat) (hsz_def : sz0 = watchSize wvecL l.toNat)
    (hcv_eq : h.cur_vars = old_cv) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat) (hwvL : wvecL.length = 4 * h.max_vars.toNat)
    (hlayL : WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL)
    (hl_lt : l.toNat < 2 * old_cv.toNat) (hoff64 : off64.toNat = off0)
    (hend64 : end64.toNat = off0 + sz0) (hbd_l : off0 + sz0 ≤ h.wlen.toNat)
    (hsz_pos : 0 < sz0) (hq_ge : off0 ≤ q.toNat) (hq_le : q.toNat ≤ off0 + sz0)
    (hkept_end : keptP.toNat ≤ (l.toNat + 1) * h.wcap.toNat) (hwsP : wstkP.length = h.wcap.toNat)
    (houtP : ∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkP[i]? = wstkL[i]?)
    (hpreP : CompactPreBinSliceOk ncv.toNat inv F_cur wstkP l.toNat off0 (q.toNat - off0))
    (hpreL : ∀ ol < l.toNat,
      CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hwatL : ∀ ol, l.toNat ≤ ol → ol < 2 * old_cv.toNat →
      WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hmP : (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkP ⋆ R) mP)
    (hLoop1 : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      2 * old_cv.toNat - ys.2.1.toNat < 2 * old_cv.toNat - l.toNat →
      (ys.2.1.toNat ≤ 2 * old_cv.toNat ∧ ys.1.toNat ≤ ys.2.1.toNat * h.wcap.toNat ∧
        ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
          wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
          WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
          (∀ ol < ys.2.1.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (∀ ol, ys.2.1.toNat ≤ ol → ol < 2 * old_cv.toNat →
            WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
              (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ R) m') →
      J1 ys m') :
    wp Γ Q X (binsPostPExpr Val Cont hp l off64 end64 keptP q h.watch_vec h.watch_stk J1) mP := by
  subst hoff_def; subst hsz_def
  let off0 := watchOff wvecL l.toNat
  let sz0 := watchSize wvecL l.toNat
  unfold dimacsBound at hmx hwc
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  have hl1_eq : (l + 1#64).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
  have h2l_eq : (l <<< (1 : Nat)).toNat = 2 * l.toNat := bv64_shl1_toNat (by omega)
  have h2l1_eq : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 :=
    bv64_shl1_add1_nat (by omega)
  have h2l_lt : 2 * l.toNat < wvecL.length := by omega
  have h2l1_lt : 2 * l.toNat + 1 < wvecL.length := by omega
  have hbd_cap : off0 + sz0 ≤ h.wcap.toNat := by omega
  have hend_bv : end64 = BitVec.ofNat 64 (off0 + sz0) :=
    BitVec.eq_of_toNat_eq (by rw [hend64, bv64_ofNat_toNat (by omega)])
  unfold binsPostPExpr
  refine wp_while_state (fun stk : BPKSt q.toNat (off0 + sz0) => (stk.k, ()))
    (fun stk => off0 + sz0 - stk.k.toNat)
    (fun stk mK =>
      ∃ wstkK : List (BitVec 32), wstkK.length = h.wcap.toNat ∧
        (∀ i, i < off0 ∨ off0 + sz0 ≤ i → wstkK[i]? = wstkL[i]?) ∧
        (∀ i, off0 ≤ i → i < q.toNat → wstkK[i]? = wstkP[i]?) ∧
        (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
          array (t := i32) h.watch_stk wstkK ⋆ R) mK)
    ?_ ?_
  · intro Jk hJk
    sym => fstep; ftactic => refine hJk ⟨q, Nat.le_refl _, hq_le⟩ mP ⟨wstkP, hwsP, houtP,
      fun _ _ _ => rfl, hmP⟩
  · rintro Jk stk mK ⟨wstkK, hwsK, houtK, hpreK, hmK⟩ hstepk
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have h1 : stk.k.toNat < end64.toNat := hc
          have hk_lt : stk.k.toNat < off0 + sz0 := by omega
          clear hc
          have hk_ws : stk.k.toNat < wstkK.length := by omega
          have hge := stk.hk_ge
          have hk1_eq : (stk.k + 1#64).toNat = stk.k.toNat + 1 := bv64_add1_toNat (by omega)
          sym =>
            fsteps <;> ftactic =>
              (rename_i mK' wstkK' heqK' hlenK' hmK'
               refine hstepk ⟨stk.k + 1#64, by rw [hk1_eq]; have := stk.hk_ge; omega,
                 by rw [hk1_eq]; omega⟩ mK' (by rw [hk1_eq]; omega)
                 ⟨wstkK', hlenK'.trans hwsK, fun i hi => ?_, fun i h1 h2 => ?_, ?_⟩
               · rw [heqK', bv64_mul4_eq (by omega), List.getElem?_set_ne (by omega)]
                 exact houtK i hi
               · rw [heqK', bv64_mul4_eq (by omega), List.getElem?_set_ne (by omega)]
                 exact hpreK i h1 h2
               · simpa only [Std.ExtHashMap.sep_assoc] using hmK')
      · ftactic =>
          clear hc
          have hpreK_ok : CompactPreBinSliceOk ncv.toNat inv F_cur wstkK
              l.toNat (watchOff wvecL l.toNat) (q.toNat - watchOff wvecL l.toNat) :=
            compactPreBinSliceOk_relocate
              (fun idx hi => hpreK (watchOff wvecL l.toNat + idx) (by omega) (by omega)) hpreP
          have hfin := compactBins_finish_lit (cmax := h.max_vars.toNat)
            (wcap := h.wcap.toNat) (cv := old_cv.toNat) (wlen := h.wlen.toNat)
            (ncv := ncv.toNat) (inv := inv) (F_cur := F_cur)
            (by unfold dimacsBound; exact hwc) (hcv_eq ▸ hcv_le) hwvL hwl_le
            hlayL hl_lt hq_ge hq_le hwsK houtK hpreK_ok
          let wvecG : List (BitVec 32) :=
            if q.toNat = off0 then (wvecL.set (2 * l.toNat) 0#32).set (2 * l.toNat + 1) 0#32
            else wvecL.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off0))
          let wuG : BitVec 64 := wuL + (end64 - q)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [])
                (fun _ mG =>
                  (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
                    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecG ⋆
                    array (t := i32) h.watch_stk wstkK ⋆ R) mG)
                ?_ ?_
              · rintro _ ⟨⟩ mG hmG
                sym =>
                  fsteps
                  · ftactic => erw [hl1_eq]; omega
                  · ftactic =>
                      rename_i mG' hmG'
                      have hpreG : ∀ ol < (l + 1).toNat, CompactPreBinSliceOk ncv.toNat inv F_cur
                          wstkK ol (watchOff wvecG ol) (watchSize wvecG ol) := by
                        intro ol hol
                        erw [hl1_eq] at hol
                        by_cases hol_eq : ol = l.toNat
                        · subst hol_eq; exact hfin.2.2.2
                        · obtain ⟨hs_eq, hws_eq⟩ := hfin.2.2.1 ol (by omega) hol_eq
                          rw [hs_eq.1, hs_eq.2]
                          exact compactPreBinSliceOk_relocate hws_eq (hpreL ol (by omega))
                      have hwatG : ∀ ol, (l + 1).toNat ≤ ol → ol < 2 * old_cv.toNat →
                          WatchSliceOk F_cur old_cv.toNat alen ar wstkK ol
                            (watchOff wvecG ol) (watchSize wvecG ol) := by
                        intro ol hlo hol
                        erw [hl1_eq] at hlo
                        obtain ⟨hs_eq, hws_eq⟩ := hfin.2.2.1 ol (by omega) (by omega)
                        rw [hs_eq.1, hs_eq.2]
                        exact compact_watchSliceOk_relocate hws_eq (hwatL ol (by omega) hol)
                      exact ⟨by erw [hl1_eq]; omega, by erw [hl1_eq]; exact hkept_end,
                        wvecG, wstkK, wuG, hfin.1, hwsK, hfin.2.1, hpreG, hwatG,
                        by simpa only [Std.ExtHashMap.sep_assoc, FullHdr.set_wusable, wuG] using
                          hmG'⟩
              · intro Jg hJg
                have h2l_st : (l <<< (1 : Nat)).toNat < wvecL.length := by rw [h2l_eq]; omega
                have h2l1_st : (l <<< (1 : Nat) + 1#64).toNat < wvecL.length := by
                  rw [h2l1_eq]; omega
                have h2l1_set : (l <<< (1 : Nat) + 1#64).toNat <
                    (wvecL.set (l <<< (1 : Nat)).toNat 0#32).length := by
                  rw [List.length_set]; exact h2l1_st
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hq_off : q.toNat = off0 := by
                        have hbv : q = off64 := hc
                        rw [hbv, hoff64]
                      sym =>
                        fsteps <;> ftactic =>
                          (rename_i mG1 w1 h1 _ hm1 mG2 w2 h2 _ hm2
                           have hweq : w2 = wvecG := by
                             rw [h2, h1]
                             dsimp only [wvecG]
                             rw [ite_eq_left hq_off, bv64_mul4_eq (by rw [h2l_eq]; omega),
                               bv64_mul4_eq (by rw [h2l1_eq]; omega), h2l_eq, h2l1_eq]
                           rw [← hweq]
                           simpa only [Std.ExtHashMap.sep_assoc] using hm2)
                  · ftactic =>
                      have hq_ne : q.toNat ≠ off0 := by
                        intro heq; apply hc; apply BitVec.eq_of_toNat_eq; rw [hoff64, heq]
                      have hqsub64 : (q - off64).toNat = q.toNat - off0 := by
                        rw [bv64_sub_toNat (by omega), hoff64]
                      have hq_diff : q.toNat - off0 < 2 ^ 32 := by omega
                      have hsub32 : (q - off64).setWidth 32 = BitVec.ofNat 32 (q.toNat - off0) :=
                        by
                          apply BitVec.eq_of_toNat_eq
                          rw [bv32_ofNat_toNat hq_diff, BitVec.toNat_setWidth, hqsub64,
                            Nat.mod_eq_of_lt hq_diff]
                      sym =>
                        fsteps <;> ftactic =>
                          (rename_i mG1 w1 h1 _ hm1
                           have hweq : w1 = wvecG := by
                             rw [h1]
                             dsimp only [wvecG]
                             rw [ite_eq_right hq_ne, bv64_mul4_eq (by rw [h2l1_eq]; omega),
                               h2l1_eq, hsub32]
                           rw [← hweq]
                           simpa only [Std.ExtHashMap.sep_assoc] using hm1)

public theorem kissat_compact_binaries_ploop {Γ : Env} {Q : Post []} {X : XPost}
    {J1 : Cont [i64, i64]} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {inv ar : List (BitVec 32)} {vals : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {hp old_cv ncv kept l off64 end64 nlits : BitVec 64}
    {keep_l : Bool} {off0 sz0 : Nat} {wvecL wstkL : List (BitVec 32)}
    {wuL : BitVec 64} {mL : Mem 64}
    (hoff_def : off0 = watchOff wvecL l.toNat) (hsz_def : sz0 = watchSize wvecL l.toNat)
    (hcv_eq : h.cur_vars = old_cv) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hv_len : vals.length = 2 * h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwvL : wvecL.length = 4 * h.max_vars.toNat) (hwsL : wstkL.length = h.wcap.toNat)
    (hkl_mul_lt : 2 * h.max_vars.toNat * h.wcap.toNat < 2 ^ 60)
    (hbij : CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv)
    (hlayL : WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL)
    (hl_lt : l.toNat < 2 * old_cv.toNat) (hkept_le : kept.toNat ≤ l.toNat * h.wcap.toNat)
    (hoff64 : off64.toNat = off0) (hend64 : end64.toNat = off0 + sz0)
    (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbd_l : off0 + sz0 ≤ h.wlen.toNat) (hsz_pos : 0 < sz0)
    (hslice_l : WatchSliceOk F_cur old_cv.toNat alen ar wstkL l.toNat off0 sz0)
    (hpreL : ∀ ol < l.toNat,
      CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hwatL : ∀ ol, l.toNat ≤ ol → ol < 2 * old_cv.toNat →
      WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol (watchOff wvecL ol) (watchSize wvecL ol))
    (hmL : (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ R) mL)
    (hLoop1 : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      2 * old_cv.toNat - ys.2.1.toNat < 2 * old_cv.toNat - l.toNat →
      (ys.2.1.toNat ≤ 2 * old_cv.toNat ∧ ys.1.toNat ≤ ys.2.1.toNat * h.wcap.toNat ∧
        ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
          wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
          WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
          (∀ ol < ys.2.1.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (∀ ol, ys.2.1.toNat ≤ ol → ol < 2 * old_cv.toNat →
            WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
              (watchOff wvecL ol) (watchSize wvecL ol)) ∧
          (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ R) m') →
      J1 ys m') :
    wp Γ Q X (binsPLoopExpr Val Cont hp kept l off64 end64 h.watch_vec h.watch_stk h.work_stk1
      h.values nlits keep_l J1) mL := by
  have hbd_cap : off0 + sz0 ≤ h.wcap.toNat := by omega
  unfold dimacsBound at hmx hwc
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  unfold binsPLoopExpr
  refine wp_while_state
    (fun stp : BPInSt off0 (off0 + sz0) => (stp.kept, stp.p, stp.q, ()))
    (fun stp => off0 + sz0 - stp.p.toNat)
    (fun stp mP =>
      stp.kept.toNat ≤ l.toNat * h.wcap.toNat + (stp.q.toNat - off0) ∧
      ∃ wstkP : List (BitVec 32), wstkP.length = h.wcap.toNat ∧
        (∀ i, (i < off0 ∨ stp.p.toNat ≤ i) → wstkP[i]? = wstkL[i]?) ∧
        CompactPreBinSliceOk ncv.toNat inv F_cur wstkP l.toNat off0 (stp.q.toNat - off0) ∧
        WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat
          stp.p.toNat (off0 + sz0 - stp.p.toNat) ∧
        (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
          array (t := i32) h.watch_stk wstkP ⋆ R) mP)
    ?_ ?_
  · intro Jp hJp
    sym =>
      fstep
      ftactic =>
        have h0_sub : off64.toNat - off0 = 0 := by omega
        refine hJp ⟨kept, off64, off64, by omega, by omega, by omega⟩ mL
          ⟨by dsimp only; rw [h0_sub, Nat.add_zero]; exact hkept_le,
           wstkL, hwsL, fun _ _ => rfl, by dsimp only; rw [h0_sub]; exact .empty,
           by rw [hoff64, Nat.add_sub_cancel_left]; exact hslice_l, hmL⟩
  · rintro Jp stp mP ⟨hkp_le, wstkP, hwsP, houtP, hpreP, hremP, hmP⟩ hstepp
    have hq_ge := stp.hq_ge
    have hqp := stp.hqp
    have hpe := stp.hp_le
    have hkp_bd : stp.kept.toNat ≤ (l.toNat + 1) * h.wcap.toNat := by
      have hq1 : stp.q.toNat - off0 ≤ sz0 := by omega
      have hq2 : sz0 ≤ h.wcap.toNat := by omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have h1 : stp.p.toNat < end64.toNat := hc
          have hp_lt : stp.p.toNat < off0 + sz0 := by omega
          clear hc
          have hp_wstk : stp.p.toNat < wstkP.length := by omega
          let w0 := wstkP[stp.p.toNat]'hp_wstk
          have hw0_some : wstkP[stp.p.toNat]? = some w0 := List.getElem?_eq_getElem hp_wstk
          have hstep := compact_watchSliceOk_step hremP (by omega) hw0_some
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64, i64, i64])
                (fun (kept', p', q', ()) mP' =>
                  off0 ≤ q'.toNat ∧ q'.toNat ≤ p'.toNat ∧ p'.toNat ≤ off0 + sz0 ∧
                  stp.p.toNat < p'.toNat ∧
                  kept'.toNat ≤ l.toNat * h.wcap.toNat + (q'.toNat - off0) ∧
                  ∃ wstkP' : List (BitVec 32), wstkP'.length = h.wcap.toNat ∧
                    (∀ i, (i < off0 ∨ p'.toNat ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
                    CompactPreBinSliceOk ncv.toNat inv F_cur wstkP' l.toNat off0
                      (q'.toNat - off0) ∧
                    WatchSliceOk F_cur old_cv.toNat alen ar wstkP' l.toNat
                      p'.toNat (off0 + sz0 - p'.toNat) ∧
                    (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
                      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
                      array (t := i32) h.watch_stk wstkP' ⋆ R) mP')
                (fun _ ⟨kept', p', q', ⟨⟩⟩ mP'
                    ⟨hq', hqp', hp', hp_inc, hkp', wstkP', hwsP', houtP', hpreP', hremP', hmP'⟩ =>
                  by
                    sym => fsteps; ftactic =>
                      exact hstepp ⟨kept', p', q', hq', hqp', hp'⟩ mP'
                        (Nat.sub_lt_sub_left hp_lt hp_inc)
                        ⟨hkp', wstkP', hwsP', houtP', hpreP', hremP', hmP'⟩)
                (fun Jstep hJstep => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h_wstk_eq :
                            ∀ {i j} (hi : i < wstkP.length) (hj : j < wstkP.length),
                              i = j → wstkP[i]'hi = wstkP[j]'hj := by
                          rintro _ _ _ _ rfl; rfl
                        have hp_mul : (stp.p * 4#64).toNat / 4 = stp.p.toNat :=
                          bv64_mul4_eq (by omega)
                        have hp_mul_nat : stp.p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            stp.p.toNat := by
                          change stp.p.toNat * 4 % 2 ^ 64 / 4 = stp.p.toNat
                          rw [Nat.mod_eq_of_lt (by omega)]; omega
                        have hbin0 : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                          dsimp only [w0]
                          have h1 :
                              wstkP[stp.p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hp_mul_nat]; exact hp_wstk) &&& (2147483648 : BitVec 32) ≠
                              (0 : BitVec 32) := hc
                          erw [h_wstk_eq _ hp_wstk hp_mul_nat] at h1
                          exact h1
                        clear hc
                        have ⟨_, _, hent, htail⟩ := hstep.1 hbin0
                        have hrem' : WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat
                            (stp.p.toNat + 1) (off0 + sz0 - (stp.p.toNat + 1)) := by
                          simpa [Nat.sub_sub] using htail
                        have hp1_eq : (stp.p + 1#64).toNat = stp.p.toNat + 1 :=
                          bv64_add1_toNat (by omega)
                        let ot := w0 &&& 0x7FFFFFFF#32
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [i64, i64])
                              (fun (kept', q', ()) mP' =>
                                off0 ≤ q'.toNat ∧ q'.toNat ≤ stp.p.toNat + 1 ∧
                                kept'.toNat ≤ l.toNat * h.wcap.toNat + (q'.toNat - off0) ∧
                                ∃ wstkP' : List (BitVec 32), wstkP'.length = h.wcap.toNat ∧
                                  (∀ i, (i < off0 ∨ stp.p.toNat + 1 ≤ i) → wstkP'[i]? = wstkL[i]?) ∧
                                  CompactPreBinSliceOk ncv.toNat inv F_cur wstkP' l.toNat off0
                                    (q'.toNat - off0) ∧
                                  WatchSliceOk F_cur old_cv.toNat alen ar wstkP' l.toNat
                                    (stp.p.toNat + 1) (off0 + sz0 - (stp.p.toNat + 1)) ∧
                                  (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
                                    array (t := i32) h.work_stk1 ws1 ⋆
                                    array (t := i32) h.watch_vec wvecL ⋆
                                    array (t := i32) h.watch_stk wstkP' ⋆ R) mP')
                              (fun _ ⟨kept', q', ⟨⟩⟩ mP'
                                  ⟨hq', hqp', hkp', wstkP', hwsP', houtP', hpreP', hremP', hmP'⟩ =>
                                by
                                  sym => fsteps; ftactic =>
                                    exact ⟨hq', by erw [hp1_eq]; omega, by erw [hp1_eq]; omega,
                                      by erw [hp1_eq]; omega, hkp', wstkP', hwsP',
                                      fun i hi => houtP' i (hi.elim Or.inl
                                        fun h2 => Or.inr (by erw [hp1_eq] at h2; omega)),
                                      hpreP', by erw [hp1_eq]; exact hremP', hmP'⟩)
                              (fun Jkeep hJkeep => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have h_ot_lt : ot.toNat < 2 * old_cv.toNat := by
                                        have h1 : (wstkP[stp.p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                                            (by rw [hp_mul_nat]; exact hp_wstk) &&&
                                            0x7FFFFFFF#32).toNat % 2 ^ 64 < nlits.toNat := by
                                          assumption
                                        rw [Nat.mod_eq_of_lt
                                          (Nat.lt_trans (BitVec.isLt _) (by decide)), hnlits] at h1
                                        dsimp only [ot, w0]
                                        erw [h_wstk_eq _ hp_wstk hp_mul_nat] at h1
                                        exact h1
                                      have hot_ws1 :
                                          ((ot >>> (1 : BitVec 32)).setWidth 64).toNat <
                                          ws1.length :=
                                        bv32_shr1_zext_lt h_ot_lt
                                          (by omega : old_cv.toNat ≤ ws1.length)
                                      have hot_vals : (ot.setWidth 64).toNat < vals.length := by
                                        rw [bv32_setWidth64_toNat]; omega
                                      have h_ot_ws1' :
                                          ((((wstkP[(stp.p * 4#64).toNat / 4]'(by
                                            rw [hp_mul]; exact hp_wstk)) &&&
                                            0x7FFFFFFF#32) >>>
                                            (1 : BitVec 32)).setWidth 64).toNat < ws1.length := by
                                        dsimp only [ot, w0] at hot_ws1
                                        erw [h_wstk_eq (by rw [hp_mul]; exact hp_wstk)
                                          hp_wstk hp_mul]
                                        exact hot_ws1
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i h_ws1_hc mP' wstkP_raw heq_w hlenP' hmP'
                                            have h_ws1_eq :
                                                ((ot >>> (1 : BitVec 32)).setWidth 64).toNat =
                                                ot.toNat / 2 := by
                                              rw [bv32_setWidth64_toNat]
                                              change (ot >>> (1 : Nat)).toNat = ot.toNat / 2
                                              exact bv32_shr1_toNat ot
                                            have h_ws1_bv :
                                                ∀ {i j} (hi : i < ws1.length) (hj : j < ws1.length),
                                                  i = j → ws1[i]'hi = ws1[j]'hj := by
                                              rintro _ _ _ _ rfl; rfl
                                            have hneq :
                                                ws1[((ot >>> (1 : BitVec 32)).setWidth
                                                  64).toNat]'hot_ws1 ≠ 0xFFFFFFFF#32 := by
                                              have h_idx_eq :
                                                  ((ot >>> (1 : BitVec 32)).setWidth 64).toNat =
                                                  ((wstkP[stp.p.toNat * (4 % 2 ^ 64) %
                                                    2 ^ 64 / 4]'(by
                                                      rw [hp_mul_nat]; exact hp_wstk) &&&
                                                    0x7FFFFFFF#32) >>> (1 : Nat)).toNat := by
                                                rw [bv32_setWidth64_toNat]
                                                dsimp only [ot, w0]
                                                exact congrArg
                                                  (fun x => ((x &&& 0x7FFFFFFF#32) >>>
                                                    (1 : Nat)).toNat)
                                                  (h_wstk_eq hp_wstk _ hp_mul_nat.symm)
                                              erw [h_ws1_bv hot_ws1 (by
                                                rw [← h_idx_eq]; exact hot_ws1) h_idx_eq]
                                              exact h_ws1_hc
                                            have hmap_ot :
                                                ws1[ot.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
                                              intro heq
                                              rw [List.getElem?_eq_getElem
                                                (by omega : ot.toNat / 2 < ws1.length)] at heq
                                              simp only [h_ws1_eq] at hneq
                                              exact hneq (Option.some.inj heq)
                                            rcases hbij.map_ok (ot.toNat / 2) (by omega) with
                                                hff | ⟨nv', hnv', hle_ot, hval_ot, hm_ot, hi_ot⟩
                                            · exact absurd hff hmap_ot
                                            · have hnv'_30 : nv' < 2 ^ 30 := by omega
                                              have hpack := bv32_lit_pack hnv'_30 ot
                                              have hnot_lt :
                                                  ((BitVec.ofNat 32 nv' <<< 1#32) |||
                                                    (ot &&& 1#32)).toNat < 0x7FFFFFFF := by
                                                rw [hpack]; omega
                                              have hbw := bv32_bin_word_props hnot_lt
                                              let wnew :=
                                                (((BitVec.ofNat 32 nv' <<< 1#32) |||
                                                  (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
                                                0x80000000#32
                                              have hq_wstk : stp.q.toNat < wstkP.length := by omega
                                              have hq1_eq : (stp.q + 1#64).toNat =
                                                  stp.q.toNat + 1 := bv64_add1_toNat (by omega)
                                              have hkp1_eq :
                                                  (stp.kept + 1#64).toNat = stp.kept.toNat + 1 :=
                                                by
                                                  have : stp.kept.toNat + 1 < 2 ^ 64 := by
                                                    have : (l.toNat + 1) * h.wcap.toNat ≤
                                                        2 * h.max_vars.toNat * h.wcap.toNat :=
                                                      Nat.mul_le_mul_right _ (by omega)
                                                    omega
                                                  exact bv64_add1_toNat this
                                              let wstkP' := wstkP.set stp.q.toNat wnew
                                              have hun :
                                                  compactUnmapLit inv
                                                    (wnew &&& 0x7FFFFFFF#32).toNat = ot.toNat := by
                                                rw [hbw.2.2, hpack]
                                                rw [compactUnmapLit_pair (ov := ot.toNat / 2)
                                                  (by rw [hi_ot, Option.getD_some,
                                                    bv32_ofNat_toNat (by omega)])
                                                  (Nat.mod_lt _ (by decide))]
                                                omega
                                              have hpre' : CompactPreBinSliceOk ncv.toNat inv F_cur
                                                  wstkP' l.toNat off0 (stp.q.toNat + 1 - off0) := by
                                                rw [show stp.q.toNat + 1 - off0 =
                                                  (stp.q.toNat - off0) + 1 by omega]
                                                exact compactPreBinSliceOk_append_bin hpreP
                                                  (fun idx hi => by
                                                    dsimp only [wstkP']
                                                    rw [List.getElem?_set_ne (by omega)])
                                                  (by
                                                    dsimp only [wstkP']
                                                    rw [show off0 + (stp.q.toNat - off0) =
                                                      stp.q.toNat by omega,
                                                      List.getElem?_set_self hq_wstk])
                                                  hbw.1 hbw.2.1 (by rw [hbw.2.2, hpack]; omega)
                                                  (hun ▸ hent)
                                              have hrem_set : WatchSliceOk F_cur old_cv.toNat alen
                                                  ar wstkP' l.toNat (stp.p.toNat + 1)
                                                  (off0 + sz0 - (stp.p.toNat + 1)) := by
                                                refine compact_watchSliceOk_relocate ?_ hrem'
                                                intro idx _
                                                dsimp only [wstkP']
                                                rw [List.getElem?_set_ne (by omega)]
                                              have h_ws1_val :
                                                  ws1[((ot >>> (1 : BitVec 32)).setWidth
                                                    64).toNat]'hot_ws1 = BitVec.ofNat 32 nv' := by
                                                apply Option.some.inj
                                                rw [← List.getElem?_eq_getElem hot_ws1, h_ws1_eq]
                                                exact hm_ot
                                              have hq_mul : (stp.q * 4#64).toNat / 4 =
                                                  stp.q.toNat := bv64_mul4_eq (by omega)
                                              have h_sh_ws1 :
                                                  ((wstkP[(stp.p * 4#64).toNat / 4]'(by
                                                    rw [hp_mul]; exact hp_wstk) &&&
                                                    0x7FFFFFFF#32) >>> (1 : Nat)).toNat =
                                                  ((ot >>> (1 : BitVec 32)).setWidth 64).toNat := by
                                                rw [bv32_setWidth64_toNat]
                                                dsimp only [ot, w0]
                                                exact congrArg
                                                  (fun x => ((x &&& 0x7FFFFFFF#32) >>>
                                                    (1 : Nat)).toNat)
                                                  (h_wstk_eq _ hp_wstk hp_mul)
                                              have h_idx_w :
                                                  ws1[((wstkP[(stp.p * 4#64).toNat / 4]'(by
                                                    rw [hp_mul]; exact hp_wstk) &&&
                                                    0x7FFFFFFF#32) >>> (1 : Nat)).toNat]'(by
                                                      rw [h_sh_ws1]; exact hot_ws1) =
                                                  BitVec.ofNat 32 nv' := by
                                                erw [h_ws1_bv _ hot_ws1 h_sh_ws1]
                                                exact h_ws1_val
                                              have h_w0_eq :
                                                  wstkP[(stp.p * 4#64).toNat / 4]'(by
                                                    rw [hp_mul]; exact hp_wstk) = w0 :=
                                                h_wstk_eq _ hp_wstk hp_mul
                                              have heq_w_raw : wstkP_raw = wstkP' := by
                                                rw [heq_w]
                                                dsimp only [wstkP', wnew, ot]
                                                rw [hq_mul, h_idx_w, h_w0_eq]; rfl
                                              refine ⟨by erw [hq1_eq]; omega,
                                                by erw [hq1_eq]; omega,
                                                by erw [hkp1_eq, hq1_eq]; omega,
                                                wstkP', by simp [wstkP', hwsP], fun i hi => ?_,
                                                by erw [hq1_eq]; exact hpre', hrem_set, ?_⟩
                                              · dsimp only [wstkP']
                                                rw [List.getElem?_set_ne (by omega)]
                                                exact houtP i (hi.elim Or.inl
                                                  fun h2 => Or.inr (by omega))
                                              · rw [← heq_w_raw]
                                                simpa only [Std.ExtHashMap.sep_assoc] using hmP'
                                        all_goals
                                          (ftactic =>
                                             sym => fsteps; ftactic =>
                                               exact ⟨hq_ge, by omega, hkp_le, wstkP, hwsP,
                                                 fun i hi => houtP i (hi.elim Or.inl
                                                   fun h2 => Or.inr (by omega)),
                                                 hpreP, hrem', hmP⟩)
                                  all_goals
                                    (ftactic =>
                                       sym => fsteps; ftactic =>
                                         exact ⟨hq_ge, by omega, hkp_le, wstkP, hwsP,
                                           fun i hi => houtP i (hi.elim Or.inl
                                             fun h2 => Or.inr (by omega)),
                                           hpreP, hrem', hmP⟩))
                    · ftactic =>
                        have h_wstk_eq :
                            ∀ {i j} (hi : i < wstkP.length) (hj : j < wstkP.length),
                              i = j → wstkP[i]'hi = wstkP[j]'hj := by
                          rintro _ _ _ _ rfl; rfl
                        have hp_mul_nat : stp.p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            stp.p.toNat := by
                          change stp.p.toNat * 4 % 2 ^ 64 / 4 = stp.p.toNat
                          rw [Nat.mod_eq_of_lt (by omega)]; omega
                        have hlg0 : (w0 &&& 0x80000000#32) = 0#32 := by
                          dsimp only [w0]
                          have h1 :
                              wstkP[stp.p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hp_mul_nat]; exact hp_wstk) &&& (2147483648 : BitVec 32) =
                              (0 : BitVec 32) := hc
                          erw [h_wstk_eq _ hp_wstk hp_mul_nat] at h1
                          exact h1
                        clear hc
                        have ⟨_, hrem'⟩ := hstep.2 hlg0
                        have hp2_eq : (stp.p + 2#64).toNat = stp.p.toNat + 2 :=
                          bv64_add2_toNat (by omega)
                        have hrem_p2 : WatchSliceOk F_cur old_cv.toNat alen ar wstkP l.toNat
                            (stp.p.toNat + 2) (off0 + sz0 - (stp.p.toNat + 2)) := by
                          simpa [Nat.sub_sub] using hrem'
                        sym => fsteps; ftactic =>
                          exact ⟨hq_ge, by erw [hp2_eq]; omega, by erw [hp2_eq]; omega,
                            by erw [hp2_eq]; omega, hkp_le, wstkP, hwsP,
                            fun i hi => houtP i (hi.elim Or.inl
                              fun h2 => Or.inr (by erw [hp2_eq] at h2; omega)),
                            hpreP, by erw [hp2_eq]; exact hrem_p2, hmP⟩)
      · ftactic =>
          have hp_eq : stp.p.toNat = off0 + sz0 := by
            have h1 : ¬ stp.p.toNat < end64.toNat := hc
            omega
          clear hc
          rw [hp_eq] at houtP
          clear hstepp Jp
          exact kissat_compact_binaries_post_p hoff_def hsz_def hcv_eq hcv_le
            (by unfold dimacsBound; exact hmx) (by unfold dimacsBound; exact hwc)
            hwl_le hwvL hlayL hl_lt hoff64 hend64 hbd_l hsz_pos hq_ge (by omega)
            hkp_bd hwsP houtP hpreP hpreL hwatL hmP hLoop1


end LeanQbe.T.Examples.Kissat.Proofs.Compact
