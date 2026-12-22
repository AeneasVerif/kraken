/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 NativeBin 5-Arg Recognizer, Proof Checker, Runner & Callback WPs
(`SingleFile/UnivV2AccelTcSafeNb5Wp2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) FrameCalc `Func.wpRoInd` proofs for
the remaining `4` V2 5-arg NativeBin functions in `lkSfV2NbCbSrc_fns` (`KernelV2.lean`):
1. `lk_sf_v2_nb5_recognize`
2. `lk_sf_v2_nb5_check_proof`
3. `lk_sf_v2_nb5_run_bin`
4. `lk_sf_v2_native_bin5_cb`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Env.AddDeclProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Kernel KernelV2 Wp2 NativeBinCb NativeBinWpCore NativeBinWp
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeNb5Wp2 leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem nb5wp2_callInd_exec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

private theorem nb5wp2_roLoad_cell64 {roMem m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 p v ⋆ R) (roLoadMem roMem m)) :
    loadVal (roLoadMem roMem m) i64 p = some v :=
  loadVal_cell64 h

private theorem nb5wp2_sfPropOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {K1 K2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m K1)
    (hi : ∀ m', K1 m' → K2 m') : sfPropOomToWctx wctx err m K2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases ho : err = 15#32
  · rw [ite_eq_left ho] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  · rw [ite_eq_right ho] at h ⊢; exact hi m h

private theorem nb5wp2_bv64_mul_eq (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) :
    i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hfit]

private theorem nb5wp2_ite_mono {c : Prop} [Decidable c] {P R R' : Prop}
    (h : if c then P else R) (hf : R → R') : if c then P else R' := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢; exact hf h

private theorem nb5wp2_step_call_eq0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as : List Ty} {n : Nat} {f : Sym} {xs : Tup (Arg Val) as} {S : Spec as [.bits n]}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]} {hint : InlineHint}
    (hf : Γ.Has f S) (hM : SpecMono S)
    (h : lkCps S (vals xs) (fun (v, ()) m1 =>
      if v = 0#n then Q (0#32, ()) m1 else wpRoInd ro Γ Ψ Q X k m1) m) :
    wpRoInd ro Γ Ψ Q X
      (@Expr.call Val Cont [i32] f as [.bits n] xs (fun (p : BitVec n × PUnit) =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (.bits n) .bool rfl)
            (Arg.var p.fst, Arg.imm 0#n, ())) fun (c : Bool × PUnit) =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 0#32, ())) k) hint) m := by
  refine wpRoInd_call_m hf hM h fun ⟨v, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases hv : v = 0#n
  · rw [ite_eq_left hv] at h1
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) (decide_eq_true hv)
      (fun _ => h1) (fun h => nomatch h)
  · rw [ite_eq_right hv] at h1
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) (decide_eq_false hv)
      (fun h => nomatch h) (fun _ => h1)

private theorem nb5wp2_step_call_ne {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as : List Ty} {n : Nat} {f : Sym} {xs : Tup (Arg Val) as} {S : Spec as [.bits n]}
    {target : BitVec n} {m : Mem 64} {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]}
    {hint : InlineHint}
    (hf : Γ.Has f S) (hM : SpecMono S)
    (h : lkCps S (vals xs) (fun (v, ()) m1 =>
      if v ≠ target then Q (0#32, ()) m1 else wpRoInd ro Γ Ψ Q X k m1) m) :
    wpRoInd ro Γ Ψ Q X
      (@Expr.call Val Cont [i32] f as [.bits n] xs (fun (p : BitVec n × PUnit) =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (.bits n) .bool rfl)
            (Arg.var p.fst, Arg.imm target, ())) fun (c : Bool × PUnit) =>
          Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 0#32, ())) k) hint) m := by
  refine wpRoInd_call_m hf hM h fun ⟨v, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases hv : v ≠ target
  · rw [ite_eq_left hv] at h1
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) (decide_eq_true hv)
      (fun _ => h1) (fun h => nomatch h)
  · rw [ite_eq_right hv] at h1
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) (decide_eq_false hv)
      (fun h => nomatch h) (fun _ => h1)

local macro "nb5_eq0 " hf:ident hM:ident hIn:ident " => " v:ident m1:ident h1:ident : tactic =>
  `(tactic| (
    refine nb5wp2_step_call_eq0 $hf $hM (lkCps_mono $hM $hIn ?_)
    clear $hIn
    rintro ⟨$v, ⟨⟩⟩ $m1 htmp
    refine nb5wp2_ite_mono htmp fun $h1 => ?_
    clear htmp $v))

local macro "nb5_ne " hf:ident hM:ident hIn:ident " => " v:ident m1:ident h1:ident : tactic =>
  `(tactic| (
    refine nb5wp2_step_call_ne $hf $hM (lkCps_mono $hM $hIn ?_)
    clear $hIn
    rintro ⟨$v, ⟨⟩⟩ $m1 htmp
    refine nb5wp2_ite_mono htmp fun $h1 => ?_
    clear htmp $v))

public section

/-! ## 1. `lk_sf_v2_nb5_recognize` -/

/-- Tail CPS continuation of `lk_sf_v2_nb5_recognize` after verifying `b0_l`, `b1_l`, `w_l` tags. -/
@[expose] def lkSfV2Nb5RecTailSpec (ro : RoState)
    (S_isPtr S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_natU64 S_sbLen : Spec [i64, i64] [i32])
    (tbl out idx aHwp b0L b1L wL : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  lkCps S_get (b0L, 0#32, ()) (fun (b0Nat, ()) m1 =>
  lkCps S_get (b1L, 0#32, ()) (fun (b1Nat, ()) m2 =>
  ∃ (w0 : BitVec 64) (Rw0 : Mem 64 → Prop),
    (cell64 (out + 40#64) w0 ⋆ Rw0) m2 ∧
    ∀ m3, (cell64 (out + 40#64) 0#64 ⋆ Rw0) m3 →
    lkCps S_get (wL, 0#32, ()) (fun (wNat, ()) m4 =>
    lkCps S_natU64 (wNat, out + 40#64, ()) (fun (okW, ()) m5 =>
    if okW = 0#32 then Q (0#32, ()) m5 else
    ∃ (wc0 maxW : BitVec 64) (Rwc Rmw : Mem 64 → Prop),
      (cell64 (out + 40#64) wc0 ⋆ Rwc) m5 ∧
      (cell64 (tbl + idx * 40#64 + 24#64) maxW ⋆ Rmw) (roLoadMem ro.mem m5) ∧
      if maxW.ult wc0 = true then Q (0#32, ()) m5 else
      lkCps S_sbLen (b0Nat, out + 24#64, ()) (fun (ok0, ()) m6 =>
      if ok0 = 0#32 then Q (0#32, ()) m6 else
      lkCps S_sbLen (b1Nat, out + 32#64, ()) (fun (ok1, ()) m7 =>
      if ok1 = 0#32 then Q (0#32, ()) m7 else
      ∃ (l0 l1 wc1 : BitVec 64) (Rl : Mem 64 → Prop),
        (cell64 (out + 24#64) l0 ⋆ cell64 (out + 32#64) l1 ⋆
         cell64 (out + 40#64) wc1 ⋆ Rl) m7 ∧
        let cap64 : BitVec 64 := 0x1000000000#64
        if cap64.ult l0 = true ∨ (cap64 - l0).ult l1 = true ∨
            (cap64 - l0 - l1).ult wc1 = true then Q (0#32, ()) m7 else
        lkCps S_isPtr (aHwp, ()) (fun (ipP, ()) m8 =>
        if ipP = 0#32 then Q (0#32, ()) m8 else
        lkCps S_gnd (aHwp, ()) (fun (gdP, ()) m9 =>
        if gdP = 0#32 then Q (0#32, ()) m9 else
        ∃ (o0 o1 o2 o6 : BitVec 64) (Ro : Mem 64 → Prop),
          (cell64 out o0 ⋆ cell64 (out + 8#64) o1 ⋆ cell64 (out + 16#64) o2 ⋆
           cell64 (out + 48#64) o6 ⋆ Ro) m9 ∧
          ∀ m10, (cell64 out idx ⋆ cell64 (out + 8#64) b0Nat ⋆
            cell64 (out + 16#64) b1Nat ⋆ cell64 (out + 48#64) aHwp ⋆ Ro) m10 →
            Q (1#32, ()) m10) m8) m7) m6) m5) m4) m3) m1) m

/-- Middle CPS continuation of `lk_sf_v2_nb5_recognize` after `idx < numEntries`. -/
@[expose] def lkSfV2Nb5RecArgsSpec (ro : RoState)
    (S_isPtr S_tag S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_isBa : Spec [i64] [i32]) (S_natU64 S_sbLen : Spec [i64, i64] [i32])
    (tbl out idx aHwp aW aB1 aB0 : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  lkCps S_isPtr (aB0, ()) (fun (ipB0, ()) m1 =>
  if ipB0 = 0#32 then Q (0#32, ()) m1 else
  lkCps S_tag (aB0, ()) (fun (tgB0, ()) m2 =>
  if tgB0 ≠ 5#32 then Q (0#32, ()) m2 else
  lkCps S_isPtr (aB1, ()) (fun (ipB1, ()) m3 =>
  if ipB1 = 0#32 then Q (0#32, ()) m3 else
  lkCps S_tag (aB1, ()) (fun (tgB1, ()) m4 =>
  if tgB1 ≠ 5#32 then Q (0#32, ()) m4 else
  lkCps S_isPtr (aW, ()) (fun (ipW, ()) m5 =>
  if ipW = 0#32 then Q (0#32, ()) m5 else
  lkCps S_tag (aW, ()) (fun (tgW, ()) m6 =>
  if tgW ≠ 9#32 then Q (0#32, ()) m6 else
  lkCps S_get (aB0, 0#32, ()) (fun (b0Fn, ()) m7 =>
  lkCps S_get (aB1, 0#32, ()) (fun (b1Fn, ()) m8 =>
  lkCps S_isPtr (b0Fn, ()) (fun (ipF0, ()) m9 =>
  if ipF0 = 0#32 then Q (0#32, ()) m9 else
  lkCps S_tag (b0Fn, ()) (fun (tgF0, ()) m10 =>
  if tgF0 ≠ 4#32 then Q (0#32, ()) m10 else
  lkCps S_get (b0Fn, 1#32, ()) (fun (lpF0, ()) m11 =>
  if lpF0 ≠ 1#64 then Q (0#32, ()) m11 else
  lkCps S_get (b0Fn, 0#32, ()) (fun (nmF0, ()) m12 =>
  lkCps S_isBa (nmF0, ()) (fun (ba0, ()) m13 =>
  if ba0 = 0#32 then Q (0#32, ()) m13 else
  lkCps S_isPtr (b1Fn, ()) (fun (ipF1, ()) m14 =>
  if ipF1 = 0#32 then Q (0#32, ()) m14 else
  lkCps S_tag (b1Fn, ()) (fun (tgF1, ()) m15 =>
  if tgF1 ≠ 4#32 then Q (0#32, ()) m15 else
  lkCps S_get (b1Fn, 1#32, ()) (fun (lpF1, ()) m16 =>
  if lpF1 ≠ 1#64 then Q (0#32, ()) m16 else
  lkCps S_get (b1Fn, 0#32, ()) (fun (nmF1, ()) m17 =>
  lkCps S_isBa (nmF1, ()) (fun (ba1, ()) m18 =>
  if ba1 = 0#32 then Q (0#32, ()) m18 else
  lkCps S_get (aB0, 1#32, ()) (fun (b0Le, ()) m19 =>
  lkCps S_get (aB1, 1#32, ()) (fun (b1Le, ()) m20 =>
  lkCps S_isPtr (b0Le, ()) (fun (ipL0, ()) m21 =>
  if ipL0 = 0#32 then Q (0#32, ()) m21 else
  lkCps S_tag (b0Le, ()) (fun (tgL0, ()) m22 =>
  if tgL0 ≠ 9#32 then Q (0#32, ()) m22 else
  lkCps S_isPtr (b1Le, ()) (fun (ipL1, ()) m23 =>
  if ipL1 = 0#32 then Q (0#32, ()) m23 else
  lkCps S_tag (b1Le, ()) (fun (tgL1, ()) m24 =>
  if tgL1 ≠ 9#32 then Q (0#32, ()) m24 else
  lkCps S_get (b0Le, 0#32, ()) (fun (b0L, ()) m25 =>
  lkCps S_get (b1Le, 0#32, ()) (fun (b1L, ()) m26 =>
  lkCps S_get (aW, 0#32, ()) (fun (wL, ()) m27 =>
  lkCps S_tag (b0L, ()) (fun (tb0, ()) m28 =>
  if tb0 ≠ 0#32 then Q (0#32, ()) m28 else
  lkCps S_tag (b1L, ()) (fun (tb1, ()) m29 =>
  if tb1 ≠ 0#32 then Q (0#32, ()) m29 else
  lkCps S_tag (wL, ()) (fun (tw, ()) m30 =>
  if tw ≠ 0#32 then Q (0#32, ()) m30 else
  lkSfV2Nb5RecTailSpec ro S_isPtr S_gnd S_get S_natU64 S_sbLen
    tbl out idx aHwp b0L b1L wL m30 Q)
  m29) m28) m27) m26) m25) m24) m23) m22) m21) m20) m19) m18) m17) m16) m15)
  m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

/-- Exact CPS contract for `lk_sf_v2_nb5_recognize(e, eval_wp_name, tbl, num_entries, out)`. -/
@[expose] def lkSfV2Nb5RecognizeSpec (ro : RoState)
    (S_isPtr S_tag S_gnd : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_neq : Spec [i64, i64, i64] [i32]) (S_tfind : Spec [i64, i64, i64] [i64])
    (S_isBa : Spec [i64] [i32]) (S_natU64 S_sbLen : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (e, evalWpNm, tbl, numEntries, out, ()) m Q _ =>
  if evalWpNm = 0#64 then Q (0#32, ()) m else
  lkCps S_isPtr (e, ()) (fun (ip0, ()) m1 =>
  if ip0 = 0#32 then Q (0#32, ()) m1 else
  lkCps S_tag (e, ()) (fun (tg0, ()) m2 =>
  if tg0 ≠ 5#32 then Q (0#32, ()) m2 else
  lkCps S_gnd (e, ()) (fun (gd0, ()) m3 =>
  if gd0 = 0#32 then Q (0#32, ()) m3 else
  lkCps S_get (e, 1#32, ()) (fun (aHwp, ()) m4 =>
  lkCps S_get (e, 0#32, ()) (fun (e1, ()) m5 =>
  lkCps S_isPtr (e1, ()) (fun (ip1, ()) m6 =>
  if ip1 = 0#32 then Q (0#32, ()) m6 else
  lkCps S_tag (e1, ()) (fun (tg1, ()) m7 =>
  if tg1 ≠ 5#32 then Q (0#32, ()) m7 else
  lkCps S_get (e1, 1#32, ()) (fun (aW, ()) m8 =>
  lkCps S_get (e1, 0#32, ()) (fun (e2, ()) m9 =>
  lkCps S_isPtr (e2, ()) (fun (ip2, ()) m10 =>
  if ip2 = 0#32 then Q (0#32, ()) m10 else
  lkCps S_tag (e2, ()) (fun (tg2, ()) m11 =>
  if tg2 ≠ 5#32 then Q (0#32, ()) m11 else
  lkCps S_get (e2, 1#32, ()) (fun (aB1, ()) m12 =>
  lkCps S_get (e2, 0#32, ()) (fun (e3, ()) m13 =>
  lkCps S_isPtr (e3, ()) (fun (ip3, ()) m14 =>
  if ip3 = 0#32 then Q (0#32, ()) m14 else
  lkCps S_tag (e3, ()) (fun (tg3, ()) m15 =>
  if tg3 ≠ 5#32 then Q (0#32, ()) m15 else
  lkCps S_get (e3, 1#32, ()) (fun (aB0, ()) m16 =>
  lkCps S_get (e3, 0#32, ()) (fun (e4, ()) m17 =>
  lkCps S_isPtr (e4, ()) (fun (ip4, ()) m18 =>
  if ip4 = 0#32 then Q (0#32, ()) m18 else
  lkCps S_tag (e4, ()) (fun (tg4, ()) m19 =>
  if tg4 ≠ 5#32 then Q (0#32, ()) m19 else
  lkCps S_get (e4, 1#32, ()) (fun (aSym, ()) m20 =>
  lkCps S_get (e4, 0#32, ()) (fun (hd, ()) m21 =>
  lkCps S_isPtr (hd, ()) (fun (ipH, ()) m22 =>
  if ipH = 0#32 then Q (0#32, ()) m22 else
  lkCps S_tag (hd, ()) (fun (tgH, ()) m23 =>
  if tgH ≠ 4#32 then Q (0#32, ()) m23 else
  lkCps S_get (hd, 1#32, ()) (fun (hlp, ()) m24 =>
  if hlp ≠ 1#64 then Q (0#32, ()) m24 else
  lkCps S_get (hd, 0#32, ()) (fun (hnm, ()) m25 =>
  lkCps S_neq (0#64, hnm, evalWpNm, ()) (fun (eqH, ()) m26 =>
  if eqH = 0#32 then Q (0#32, ()) m26 else
  lkCps S_isPtr (aSym, ()) (fun (ipS, ()) m27 =>
  if ipS = 0#32 then Q (0#32, ()) m27 else
  lkCps S_tag (aSym, ()) (fun (tgS, ()) m28 =>
  if tgS ≠ 9#32 then Q (0#32, ()) m28 else
  lkCps S_get (aSym, 0#32, ()) (fun (symLit, ()) m29 =>
  lkCps S_isPtr (symLit, ()) (fun (ipSL, ()) m30 =>
  if ipSL = 0#32 then Q (0#32, ()) m30 else
  lkCps S_tag (symLit, ()) (fun (tgSL, ()) m31 =>
  if tgSL ≠ 1#32 then Q (0#32, ()) m31 else
  lkCps S_get (symLit, 0#32, ()) (fun (symStr, ()) m32 =>
  lkCps S_tfind (tbl, numEntries, symStr, ()) (fun (idx, ()) m33 =>
  if idx.ult numEntries = false then Q (0#32, ()) m33 else
  lkSfV2Nb5RecArgsSpec ro S_isPtr S_tag S_gnd S_get S_isBa S_natU64 S_sbLen
    tbl out idx aHwp aW aB1 aB0 m33 Q)
  m32) m31) m30) m29) m28) m27) m26) m25) m24) m23) m22) m21) m20) m19) m18)
  m17) m16) m15) m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2Nb5RecTailSpec_mono (ro : RoState)
    {S_isPtr S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_natU64 S_sbLen : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hGdM : SpecMono S_gnd) (hGtM : SpecMono S_get)
    (hNuM : SpecMono S_natU64) (hSlM : SpecMono S_sbLen)
    {tbl out idx aHwp b0L b1L wL : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkSfV2Nb5RecTailSpec ro S_isPtr S_gnd S_get S_natU64 S_sbLen
      tbl out idx aHwp b0L b1L wL m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfV2Nb5RecTailSpec ro S_isPtr S_gnd S_get S_natU64 S_sbLen
      tbl out idx aHwp b0L b1L wL m Q2 := by
  refine lkCps_mono hGtM h fun ⟨b0Nat, ⟨⟩⟩ m1 h1 =>
    lkCps_mono hGtM h1 fun ⟨b1Nat, ⟨⟩⟩ m2 ⟨w0, Rw0, hmw, hk3⟩ =>
    ⟨w0, Rw0, hmw, fun m3 hm3 =>
    lkCps_mono hGtM (hk3 m3 hm3) fun ⟨wNat, ⟨⟩⟩ m4 h4 =>
    lkCps_mono hNuM h4 fun ⟨okW, ⟨⟩⟩ m5 h5 => ?_⟩
  dsimp only at h5 ⊢
  by_cases g0 : okW = 0#32; · rw [ite_eq_left g0] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right g0] at h5 ⊢
  rcases h5 with ⟨wc0, maxW, Rwc, Rmw, hmwc, hmmw, h5⟩
  refine ⟨wc0, maxW, Rwc, Rmw, hmwc, hmmw, ?_⟩
  by_cases g1 : maxW.ult wc0 = true; · rw [ite_eq_left g1] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right g1] at h5 ⊢
  refine lkCps_mono hSlM h5 fun ⟨ok0, ⟨⟩⟩ m6 h6 => ?_
  dsimp only at h6 ⊢
  by_cases g2 : ok0 = 0#32; · rw [ite_eq_left g2] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right g2] at h6 ⊢
  refine lkCps_mono hSlM h6 fun ⟨ok1, ⟨⟩⟩ m7 h7 => ?_
  dsimp only at h7 ⊢
  by_cases g3 : ok1 = 0#32; · rw [ite_eq_left g3] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right g3] at h7 ⊢
  rcases h7 with ⟨l0, l1, wc1, Rl, hml, h7⟩
  refine ⟨l0, l1, wc1, Rl, hml, ?_⟩
  by_cases g4 : (0x1000000000#64 : BitVec 64).ult l0 = true ∨
      (0x1000000000#64 - l0).ult l1 = true ∨
      (0x1000000000#64 - l0 - l1).ult wc1 = true
  · rw [ite_eq_left g4] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right g4] at h7 ⊢
  refine lkCps_mono hIpM h7 fun ⟨ipP, ⟨⟩⟩ m8 h8 => ?_
  dsimp only at h8 ⊢
  by_cases g5 : ipP = 0#32; · rw [ite_eq_left g5] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right g5] at h8 ⊢
  refine lkCps_mono hGdM h8 fun ⟨gdP, ⟨⟩⟩ m9 h9 => ?_
  dsimp only at h9 ⊢
  by_cases g6 : gdP = 0#32; · rw [ite_eq_left g6] at h9 ⊢; exact hi _ _ h9
  rw [ite_eq_right g6] at h9 ⊢
  rcases h9 with ⟨o0, o1, o2, o6, Ro, hmo, hk10⟩
  exact ⟨o0, o1, o2, o6, Ro, hmo, fun m10 hm10 => hi _ _ (hk10 m10 hm10)⟩

theorem lkSfV2Nb5RecArgsSpec_mono (ro : RoState)
    {S_isPtr S_tag S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_isBa : Spec [i64] [i32]} {S_natU64 S_sbLen : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGdM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hBaM : SpecMono S_isBa)
    (hNuM : SpecMono S_natU64) (hSlM : SpecMono S_sbLen)
    {tbl out idx aHwp aW aB1 aB0 : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (h : lkSfV2Nb5RecArgsSpec ro S_isPtr S_tag S_gnd S_get S_isBa S_natU64 S_sbLen
      tbl out idx aHwp aW aB1 aB0 m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkSfV2Nb5RecArgsSpec ro S_isPtr S_tag S_gnd S_get S_isBa S_natU64 S_sbLen
      tbl out idx aHwp aW aB1 aB0 m Q2 := by
  refine lkCps_mono hIpM h fun ⟨ipB0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases g1 : ipB0 = 0#32; · rw [ite_eq_left g1] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g1] at h1 ⊢
  refine lkCps_mono hTgM h1 fun ⟨tgB0, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases g2 : tgB0 ≠ 5#32; · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢
  refine lkCps_mono hIpM h2 fun ⟨ipB1, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g3 : ipB1 = 0#32; · rw [ite_eq_left g3] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right g3] at h3 ⊢
  refine lkCps_mono hTgM h3 fun ⟨tgB1, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases g4 : tgB1 ≠ 5#32; · rw [ite_eq_left g4] at h4 ⊢; exact hi _ _ h4
  rw [ite_eq_right g4] at h4 ⊢
  refine lkCps_mono hIpM h4 fun ⟨ipW, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases g5 : ipW = 0#32; · rw [ite_eq_left g5] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right g5] at h5 ⊢
  refine lkCps_mono hTgM h5 fun ⟨tgW, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases g6 : tgW ≠ 9#32; · rw [ite_eq_left g6] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right g6] at h6 ⊢
  refine lkCps_mono hGtM h6 fun ⟨b0Fn, ⟨⟩⟩ m7 h7 =>
    lkCps_mono hGtM h7 fun ⟨b1Fn, ⟨⟩⟩ m8 h8 =>
    lkCps_mono hIpM h8 fun ⟨ipF0, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases g9 : ipF0 = 0#32; · rw [ite_eq_left g9] at h9 ⊢; exact hi _ _ h9
  rw [ite_eq_right g9] at h9 ⊢
  refine lkCps_mono hTgM h9 fun ⟨tgF0, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases g10 : tgF0 ≠ 4#32; · rw [ite_eq_left g10] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right g10] at h10 ⊢
  refine lkCps_mono hGtM h10 fun ⟨lpF0, ⟨⟩⟩ m11 h11 => ?_; dsimp only at h11 ⊢
  by_cases g11 : lpF0 ≠ 1#64; · rw [ite_eq_left g11] at h11 ⊢; exact hi _ _ h11
  rw [ite_eq_right g11] at h11 ⊢
  refine lkCps_mono hGtM h11 fun ⟨nmF0, ⟨⟩⟩ m12 h12 =>
    lkCps_mono hBaM h12 fun ⟨ba0, ⟨⟩⟩ m13 h13 => ?_; dsimp only at h13 ⊢
  by_cases g13 : ba0 = 0#32; · rw [ite_eq_left g13] at h13 ⊢; exact hi _ _ h13
  rw [ite_eq_right g13] at h13 ⊢
  refine lkCps_mono hIpM h13 fun ⟨ipF1, ⟨⟩⟩ m14 h14 => ?_; dsimp only at h14 ⊢
  by_cases g14 : ipF1 = 0#32; · rw [ite_eq_left g14] at h14 ⊢; exact hi _ _ h14
  rw [ite_eq_right g14] at h14 ⊢
  refine lkCps_mono hTgM h14 fun ⟨tgF1, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases g15 : tgF1 ≠ 4#32; · rw [ite_eq_left g15] at h15 ⊢; exact hi _ _ h15
  rw [ite_eq_right g15] at h15 ⊢
  refine lkCps_mono hGtM h15 fun ⟨lpF1, ⟨⟩⟩ m16 h16 => ?_; dsimp only at h16 ⊢
  by_cases g16 : lpF1 ≠ 1#64; · rw [ite_eq_left g16] at h16 ⊢; exact hi _ _ h16
  rw [ite_eq_right g16] at h16 ⊢
  refine lkCps_mono hGtM h16 fun ⟨nmF1, ⟨⟩⟩ m17 h17 =>
    lkCps_mono hBaM h17 fun ⟨ba1, ⟨⟩⟩ m18 h18 => ?_; dsimp only at h18 ⊢
  by_cases g18 : ba1 = 0#32; · rw [ite_eq_left g18] at h18 ⊢; exact hi _ _ h18
  rw [ite_eq_right g18] at h18 ⊢
  refine lkCps_mono hGtM h18 fun ⟨b0Le, ⟨⟩⟩ m19 h19 =>
    lkCps_mono hGtM h19 fun ⟨b1Le, ⟨⟩⟩ m20 h20 =>
    lkCps_mono hIpM h20 fun ⟨ipL0, ⟨⟩⟩ m21 h21 => ?_; dsimp only at h21 ⊢
  by_cases g21 : ipL0 = 0#32; · rw [ite_eq_left g21] at h21 ⊢; exact hi _ _ h21
  rw [ite_eq_right g21] at h21 ⊢
  refine lkCps_mono hTgM h21 fun ⟨tgL0, ⟨⟩⟩ m22 h22 => ?_; dsimp only at h22 ⊢
  by_cases g22 : tgL0 ≠ 9#32; · rw [ite_eq_left g22] at h22 ⊢; exact hi _ _ h22
  rw [ite_eq_right g22] at h22 ⊢
  refine lkCps_mono hIpM h22 fun ⟨ipL1, ⟨⟩⟩ m23 h23 => ?_; dsimp only at h23 ⊢
  by_cases g23 : ipL1 = 0#32; · rw [ite_eq_left g23] at h23 ⊢; exact hi _ _ h23
  rw [ite_eq_right g23] at h23 ⊢
  refine lkCps_mono hTgM h23 fun ⟨tgL1, ⟨⟩⟩ m24 h24 => ?_; dsimp only at h24 ⊢
  by_cases g24 : tgL1 ≠ 9#32; · rw [ite_eq_left g24] at h24 ⊢; exact hi _ _ h24
  rw [ite_eq_right g24] at h24 ⊢
  refine lkCps_mono hGtM h24 fun ⟨b0L, ⟨⟩⟩ m25 h25 =>
    lkCps_mono hGtM h25 fun ⟨b1L, ⟨⟩⟩ m26 h26 =>
    lkCps_mono hGtM h26 fun ⟨wL, ⟨⟩⟩ m27 h27 =>
    lkCps_mono hTgM h27 fun ⟨tb0, ⟨⟩⟩ m28 h28 => ?_; dsimp only at h28 ⊢
  by_cases g28 : tb0 ≠ 0#32; · rw [ite_eq_left g28] at h28 ⊢; exact hi _ _ h28
  rw [ite_eq_right g28] at h28 ⊢
  refine lkCps_mono hTgM h28 fun ⟨tb1, ⟨⟩⟩ m29 h29 => ?_; dsimp only at h29 ⊢
  by_cases g29 : tb1 ≠ 0#32; · rw [ite_eq_left g29] at h29 ⊢; exact hi _ _ h29
  rw [ite_eq_right g29] at h29 ⊢
  refine lkCps_mono hTgM h29 fun ⟨tw, ⟨⟩⟩ m30 h30 => ?_; dsimp only at h30 ⊢
  by_cases g30 : tw ≠ 0#32; · rw [ite_eq_left g30] at h30 ⊢; exact hi _ _ h30
  rw [ite_eq_right g30] at h30 ⊢
  exact lkSfV2Nb5RecTailSpec_mono ro hIpM hGdM hGtM hNuM hSlM h30 hi

theorem lkSfV2Nb5RecognizeSpec_mono (ro : RoState)
    {S_isPtr S_tag S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_neq : Spec [i64, i64, i64] [i32]} {S_tfind : Spec [i64, i64, i64] [i64]}
    {S_isBa : Spec [i64] [i32]} {S_natU64 S_sbLen : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGdM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hNeM : SpecMono S_neq) (hTfM : SpecMono S_tfind)
    (hBaM : SpecMono S_isBa) (hNuM : SpecMono S_natU64) (hSlM : SpecMono S_sbLen) :
    SpecMono (lkSfV2Nb5RecognizeSpec ro S_isPtr S_tag S_gnd S_get S_neq S_tfind S_isBa
      S_natU64 S_sbLen) := by
  rintro ⟨e, evalWpNm, tbl, numEntries, out, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV2Nb5RecognizeSpec] at h ⊢
  by_cases g0 : evalWpNm = 0#64; · rw [ite_eq_left g0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g0] at h ⊢
  refine lkCps_mono hIpM h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases g1 : ip0 = 0#32; · rw [ite_eq_left g1] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g1] at h1 ⊢
  refine lkCps_mono hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases g2 : tg0 ≠ 5#32; · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢
  refine lkCps_mono hGdM h2 fun ⟨gd0, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g3 : gd0 = 0#32; · rw [ite_eq_left g3] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right g3] at h3 ⊢
  refine lkCps_mono hGtM h3 fun ⟨aHwp, ⟨⟩⟩ m4 h4 =>
    lkCps_mono hGtM h4 fun ⟨e1, ⟨⟩⟩ m5 h5 =>
    lkCps_mono hIpM h5 fun ⟨ip1, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases g6 : ip1 = 0#32; · rw [ite_eq_left g6] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right g6] at h6 ⊢
  refine lkCps_mono hTgM h6 fun ⟨tg1, ⟨⟩⟩ m7 h7 => ?_; dsimp only at h7 ⊢
  by_cases g7 : tg1 ≠ 5#32; · rw [ite_eq_left g7] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right g7] at h7 ⊢
  refine lkCps_mono hGtM h7 fun ⟨aW, ⟨⟩⟩ m8 h8 =>
    lkCps_mono hGtM h8 fun ⟨e2, ⟨⟩⟩ m9 h9 =>
    lkCps_mono hIpM h9 fun ⟨ip2, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases g10 : ip2 = 0#32; · rw [ite_eq_left g10] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right g10] at h10 ⊢
  refine lkCps_mono hTgM h10 fun ⟨tg2, ⟨⟩⟩ m11 h11 => ?_; dsimp only at h11 ⊢
  by_cases g11 : tg2 ≠ 5#32; · rw [ite_eq_left g11] at h11 ⊢; exact hi _ _ h11
  rw [ite_eq_right g11] at h11 ⊢
  refine lkCps_mono hGtM h11 fun ⟨aB1, ⟨⟩⟩ m12 h12 =>
    lkCps_mono hGtM h12 fun ⟨e3, ⟨⟩⟩ m13 h13 =>
    lkCps_mono hIpM h13 fun ⟨ip3, ⟨⟩⟩ m14 h14 => ?_; dsimp only at h14 ⊢
  by_cases g14 : ip3 = 0#32; · rw [ite_eq_left g14] at h14 ⊢; exact hi _ _ h14
  rw [ite_eq_right g14] at h14 ⊢
  refine lkCps_mono hTgM h14 fun ⟨tg3, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases g15 : tg3 ≠ 5#32; · rw [ite_eq_left g15] at h15 ⊢; exact hi _ _ h15
  rw [ite_eq_right g15] at h15 ⊢
  refine lkCps_mono hGtM h15 fun ⟨aB0, ⟨⟩⟩ m16 h16 =>
    lkCps_mono hGtM h16 fun ⟨e4, ⟨⟩⟩ m17 h17 =>
    lkCps_mono hIpM h17 fun ⟨ip4, ⟨⟩⟩ m18 h18 => ?_; dsimp only at h18 ⊢
  by_cases g18 : ip4 = 0#32; · rw [ite_eq_left g18] at h18 ⊢; exact hi _ _ h18
  rw [ite_eq_right g18] at h18 ⊢
  refine lkCps_mono hTgM h18 fun ⟨tg4, ⟨⟩⟩ m19 h19 => ?_; dsimp only at h19 ⊢
  by_cases g19 : tg4 ≠ 5#32; · rw [ite_eq_left g19] at h19 ⊢; exact hi _ _ h19
  rw [ite_eq_right g19] at h19 ⊢
  refine lkCps_mono hGtM h19 fun ⟨aSym, ⟨⟩⟩ m20 h20 =>
    lkCps_mono hGtM h20 fun ⟨hd, ⟨⟩⟩ m21 h21 =>
    lkCps_mono hIpM h21 fun ⟨ipH, ⟨⟩⟩ m22 h22 => ?_; dsimp only at h22 ⊢
  by_cases g22 : ipH = 0#32; · rw [ite_eq_left g22] at h22 ⊢; exact hi _ _ h22
  rw [ite_eq_right g22] at h22 ⊢
  refine lkCps_mono hTgM h22 fun ⟨tgH, ⟨⟩⟩ m23 h23 => ?_; dsimp only at h23 ⊢
  by_cases g23 : tgH ≠ 4#32; · rw [ite_eq_left g23] at h23 ⊢; exact hi _ _ h23
  rw [ite_eq_right g23] at h23 ⊢
  refine lkCps_mono hGtM h23 fun ⟨hlp, ⟨⟩⟩ m24 h24 => ?_; dsimp only at h24 ⊢
  by_cases g24 : hlp ≠ 1#64; · rw [ite_eq_left g24] at h24 ⊢; exact hi _ _ h24
  rw [ite_eq_right g24] at h24 ⊢
  refine lkCps_mono hGtM h24 fun ⟨hnm, ⟨⟩⟩ m25 h25 =>
    lkCps_mono hNeM h25 fun ⟨eqH, ⟨⟩⟩ m26 h26 => ?_; dsimp only at h26 ⊢
  by_cases g26 : eqH = 0#32; · rw [ite_eq_left g26] at h26 ⊢; exact hi _ _ h26
  rw [ite_eq_right g26] at h26 ⊢
  refine lkCps_mono hIpM h26 fun ⟨ipS, ⟨⟩⟩ m27 h27 => ?_; dsimp only at h27 ⊢
  by_cases g27 : ipS = 0#32; · rw [ite_eq_left g27] at h27 ⊢; exact hi _ _ h27
  rw [ite_eq_right g27] at h27 ⊢
  refine lkCps_mono hTgM h27 fun ⟨tgS, ⟨⟩⟩ m28 h28 => ?_; dsimp only at h28 ⊢
  by_cases g28 : tgS ≠ 9#32; · rw [ite_eq_left g28] at h28 ⊢; exact hi _ _ h28
  rw [ite_eq_right g28] at h28 ⊢
  refine lkCps_mono hGtM h28 fun ⟨symLit, ⟨⟩⟩ m29 h29 =>
    lkCps_mono hIpM h29 fun ⟨ipSL, ⟨⟩⟩ m30 h30 => ?_; dsimp only at h30 ⊢
  by_cases g30 : ipSL = 0#32; · rw [ite_eq_left g30] at h30 ⊢; exact hi _ _ h30
  rw [ite_eq_right g30] at h30 ⊢
  refine lkCps_mono hTgM h30 fun ⟨tgSL, ⟨⟩⟩ m31 h31 => ?_; dsimp only at h31 ⊢
  by_cases g31 : tgSL ≠ 1#32; · rw [ite_eq_left g31] at h31 ⊢; exact hi _ _ h31
  rw [ite_eq_right g31] at h31 ⊢
  refine lkCps_mono hGtM h31 fun ⟨symStr, ⟨⟩⟩ m32 h32 =>
    lkCps_mono hTfM h32 fun ⟨idx, ⟨⟩⟩ m33 h33 => ?_; dsimp only at h33 ⊢
  by_cases g33 : idx.ult numEntries = false; · rw [ite_eq_left g33] at h33 ⊢; exact hi _ _ h33
  rw [ite_eq_right g33] at h33 ⊢
  exact lkSfV2Nb5RecArgsSpec_mono ro hIpM hTgM hGdM hGtM hBaM hNuM hSlM h33 hi

theorem lk_sf_v2_nb5_recognize_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr S_tag S_gnd : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_neq : Spec [i64, i64, i64] [i32]} {S_tfind : Spec [i64, i64, i64] [i64]}
    {S_isBa : Spec [i64] [i32]} {S_natU64 S_sbLen : Spec [i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGdM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hNeM : SpecMono S_neq) (hTfM : SpecMono S_tfind)
    (hBaM : SpecMono S_isBa) (hNuM : SpecMono S_natU64) (hSlM : SpecMono S_sbLen)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGd : Γ.Has "lk_ro_expr_is_ground" S_gnd) (hGt : Γ.Has "lk_ro_ctor_get" S_get)
    (hNe : Γ.Has "lk_name_eq" S_neq) (hTf : Γ.Has "lk_sf_v2_nb5_table_find" S_tfind)
    (hBa : Γ.Has "lk_sf_v2_is_ba_mk_name" S_isBa) (hNu : Γ.Has "lk_ro_nat_to_u64" S_natU64)
    (hSl : Γ.Has "lk_ro_sized_bytes_len" S_sbLen) :
    ∀ xs m Q X,
      lkSfV2Nb5RecognizeSpec ro S_isPtr S_tag S_gnd S_get S_neq S_tfind S_isBa S_natU64 S_sbLen
        xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_recognize.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_recognize]; rintro ⟨e, evalWpNm, tbl, numEntries, out, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_nb5_recognize_body; dsimp only [lkSfV2Nb5RecognizeSpec] at h
  by_cases g0 : evalWpNm = 0#64; · rw [ite_eq_left g0] at h; subst g0; sym => fsteps
  rw [ite_eq_right g0] at h
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) (decide_eq_false g0)
    (fun h => nomatch h) fun _ => ?_
  nb5_eq0 hIp hIpM h => ip0 m1 h1
  nb5_ne hTg hTgM h1 => tg0 m2 h2
  nb5_eq0 hGd hGdM h2 => gd0 m3 h3
  refine wpRoInd_call_m hGt hGtM h3 fun ⟨aHwp, ⟨⟩⟩ m4 h4 => ?_
  refine wpRoInd_call_m hGt hGtM h4 fun ⟨e1, ⟨⟩⟩ m5 h5 => ?_
  nb5_eq0 hIp hIpM h5 => ip1 m6 h6
  nb5_ne hTg hTgM h6 => tg1 m7 h7
  refine wpRoInd_call_m hGt hGtM h7 fun ⟨aW, ⟨⟩⟩ m8 h8 => ?_
  refine wpRoInd_call_m hGt hGtM h8 fun ⟨e2, ⟨⟩⟩ m9 h9 => ?_
  nb5_eq0 hIp hIpM h9 => ip2 m10 h10
  nb5_ne hTg hTgM h10 => tg2 m11 h11
  refine wpRoInd_call_m hGt hGtM h11 fun ⟨aB1, ⟨⟩⟩ m12 h12 => ?_
  refine wpRoInd_call_m hGt hGtM h12 fun ⟨e3, ⟨⟩⟩ m13 h13 => ?_
  nb5_eq0 hIp hIpM h13 => ip3 m14 h14
  nb5_ne hTg hTgM h14 => tg3 m15 h15
  refine wpRoInd_call_m hGt hGtM h15 fun ⟨aB0, ⟨⟩⟩ m16 h16 => ?_
  refine wpRoInd_call_m hGt hGtM h16 fun ⟨e4, ⟨⟩⟩ m17 h17 => ?_
  nb5_eq0 hIp hIpM h17 => ip4 m18 h18
  nb5_ne hTg hTgM h18 => tg4 m19 h19
  refine wpRoInd_call_m hGt hGtM h19 fun ⟨aSym, ⟨⟩⟩ m20 h20 => ?_
  refine wpRoInd_call_m hGt hGtM h20 fun ⟨hd, ⟨⟩⟩ m21 h21 => ?_
  nb5_eq0 hIp hIpM h21 => ipH m22 h22
  nb5_ne hTg hTgM h22 => tgH m23 h23
  nb5_ne hGt hGtM h23 => hlp m24 h24
  refine wpRoInd_call_m hGt hGtM h24 fun ⟨hnm, ⟨⟩⟩ m25 h25 => ?_
  nb5_eq0 hNe hNeM h25 => eqH m26 h26
  nb5_eq0 hIp hIpM h26 => ipS m27 h27
  nb5_ne hTg hTgM h27 => tgS m28 h28
  refine wpRoInd_call_m hGt hGtM h28 fun ⟨symLit, ⟨⟩⟩ m29 h29 => ?_
  nb5_eq0 hIp hIpM h29 => ipSL m30 h30
  nb5_ne hTg hTgM h30 => tgSL m31 h31
  refine wpRoInd_call_m hGt hGtM h31 fun ⟨symStr, ⟨⟩⟩ m32 h32 => ?_
  refine wpRoInd_call_m hTf hTfM h32 fun ⟨idx, ⟨⟩⟩ m33 h33 => ?_
  dsimp only at h33
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases g33 : idx.ult numEntries = false
  · rw [ite_eq_left g33] at h33
    have hge : numEntries.ule idx = true := by
      simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at g33 ⊢; omega
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) hge
      (fun _ => h33) (fun h => nomatch h)
  rw [ite_eq_right g33] at h33
  have hgeF : numEntries.ule idx = false := by
    simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not] at g33 ⊢; omega
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) hgeF
    (fun h => nomatch h) fun _ => ?_
  dsimp only [lkSfV2Nb5RecArgsSpec] at h33
  nb5_eq0 hIp hIpM h33 => ipB0 m34 h34
  nb5_ne hTg hTgM h34 => tgB0 m35 h35
  nb5_eq0 hIp hIpM h35 => ipB1 m36 h36
  nb5_ne hTg hTgM h36 => tgB1 m37 h37
  nb5_eq0 hIp hIpM h37 => ipW m38 h38
  nb5_ne hTg hTgM h38 => tgW m39 h39
  refine wpRoInd_call_m hGt hGtM h39 fun ⟨b0Fn, ⟨⟩⟩ m40 h40 => ?_
  refine wpRoInd_call_m hGt hGtM h40 fun ⟨b1Fn, ⟨⟩⟩ m41 h41 => ?_
  nb5_eq0 hIp hIpM h41 => ipF0 m42 h42
  nb5_ne hTg hTgM h42 => tgF0 m43 h43
  nb5_ne hGt hGtM h43 => lpF0 m44 h44
  refine wpRoInd_call_m hGt hGtM h44 fun ⟨nmF0, ⟨⟩⟩ m45 h45 => ?_
  nb5_eq0 hBa hBaM h45 => ba0 m46 h46
  nb5_eq0 hIp hIpM h46 => ipF1 m47 h47
  nb5_ne hTg hTgM h47 => tgF1 m48 h48
  nb5_ne hGt hGtM h48 => lpF1 m49 h49
  refine wpRoInd_call_m hGt hGtM h49 fun ⟨nmF1, ⟨⟩⟩ m50 h50 => ?_
  nb5_eq0 hBa hBaM h50 => ba1 m51 h51
  refine wpRoInd_call_m hGt hGtM h51 fun ⟨b0Le, ⟨⟩⟩ m52 h52 => ?_
  refine wpRoInd_call_m hGt hGtM h52 fun ⟨b1Le, ⟨⟩⟩ m53 h53 => ?_
  nb5_eq0 hIp hIpM h53 => ipL0 m54 h54
  nb5_ne hTg hTgM h54 => tgL0 m55 h55
  nb5_eq0 hIp hIpM h55 => ipL1 m56 h56
  nb5_ne hTg hTgM h56 => tgL1 m57 h57
  refine wpRoInd_call_m hGt hGtM h57 fun ⟨b0L, ⟨⟩⟩ m58 h58 => ?_
  refine wpRoInd_call_m hGt hGtM h58 fun ⟨b1L, ⟨⟩⟩ m59 h59 => ?_
  refine wpRoInd_call_m hGt hGtM h59 fun ⟨wL, ⟨⟩⟩ m60 h60 => ?_
  nb5_ne hTg hTgM h60 => tb0 m61 h61
  nb5_ne hTg hTgM h61 => tb1 m62 h62
  nb5_ne hTg hTgM h62 => tw m63 h63
  dsimp only [lkSfV2Nb5RecTailSpec] at h63
  refine wpRoInd_call_m hGt hGtM h63 fun ⟨b0Nat, ⟨⟩⟩ m64 h64 => ?_
  refine wpRoInd_call_m hGt hGtM h64 fun ⟨b1Nat, ⟨⟩⟩ m65 ⟨w0, Rw0, hmw, hk66⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
  rename_i m66 hm66
  have h66 := hk66 m66 (by framecalc using hm66); clear hmw hm66 hk66
  refine wpRoInd_call_m hGt hGtM h66 fun ⟨wNat, ⟨⟩⟩ m67 h67 => ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  nb5_eq0 hNu hNuM h67 => okW m68 h68
  rcases h68 with ⟨wc0, maxW, Rwc, Rmw, hmwc, hmmw, h68⟩
  have hMwL := nb5wp2_roLoad_cell64 hmmw; clear hmmw
  have hWcL : loadVal (roLoadMem ro.mem m68) i64 (out + 40#64) = some wc0 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 hmwc)
  clear hmwc
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_load rfl hWcL ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_load rfl hMwL ?_
  clear hWcL hMwL
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases g68b : maxW.ult wc0 = true
  · rw [ite_eq_left g68b] at h68
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) g68b
      (fun _ => h68) (fun h => nomatch h)
  have g68bF : maxW.ult wc0 = false := Bool.eq_false_iff.mpr g68b
  rw [ite_eq_right g68b] at h68
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) g68bF
    (fun h => nomatch h) fun _ => ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  nb5_eq0 hSl hSlM h68 => ok0 m69 h69
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  nb5_eq0 hSl hSlM h69 => ok1 m70 h70
  rcases h70 with ⟨l0, l1, wc1, Rl, hml, h70⟩; dsimp only at h70
  have hL0 : loadVal (roLoadMem ro.mem m70) i64 (out + 24#64) = some l0 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml :
      (cell64 (out + 24#64) l0 ⋆ _) m70))
  have hL1 : loadVal (roLoadMem ro.mem m70) i64 (out + 32#64) = some l1 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml :
      (cell64 (out + 32#64) l1 ⋆ _) m70))
  have hWc1 : loadVal (roLoadMem ro.mem m70) i64 (out + 40#64) = some wc1 :=
    loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml :
      (cell64 (out + 40#64) wc1 ⋆ _) m70))
  clear hml
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_load rfl hL0 ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_load rfl hL1 ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_load rfl hWc1 ?_
  clear hL0 hL1 hWc1
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases c0 : (0x1000000000#64 : BitVec 64).ult l0 = true
  · rw [ite_eq_left (Or.inl c0)] at h70
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) c0
      (fun _ => h70) (fun h => nomatch h)
  have c0F : (0x1000000000#64 : BitVec 64).ult l0 = false := Bool.eq_false_iff.mpr c0
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) c0F
    (fun h => nomatch h) fun _ => ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases c1 : (0x1000000000#64 - l0).ult l1 = true
  · rw [ite_eq_left (Or.inr (Or.inl c1))] at h70
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) c1
      (fun _ => h70) (fun h => nomatch h)
  have c1F : (0x1000000000#64 - l0).ult l1 = false := Bool.eq_false_iff.mpr c1
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) c1F
    (fun h => nomatch h) fun _ => ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases c2 : (0x1000000000#64 - l0 - l1).ult wc1 = true
  · rw [ite_eq_left (Or.inr (Or.inr c2))] at h70
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) c2
      (fun _ => h70) (fun h => nomatch h)
  have c2F : (0x1000000000#64 - l0 - l1).ult wc1 = false := Bool.eq_false_iff.mpr c2
  rw [ite_eq_right (by rintro (h | h | h); exact c0 h; exact c1 h; exact c2 h)] at h70
  refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) c2F
    (fun h => nomatch h) fun _ => ?_
  nb5_eq0 hIp hIpM h70 => ipP m71 h71
  nb5_eq0 hGd hGdM h71 => gdP m72 h72
  rcases h72 with ⟨o0, o1, o2, o6, Ro, hmo, hk73⟩
  sym => fsteps_nogrp; ftactic => rename_i m73 hm73; framecalc using hm73

/-! ## 2. `lk_sf_v2_nb5_check_proof` -/

/-- Exact CPS contract for `lk_sf_v2_nb5_check_proof(rt, wctx, nctx, e, ba_mk_name)`. -/
@[expose] def lkSfV2Nb5CheckProofSpec
    (S_get : Spec [i64, i32] [i64]) (S_inc : Spec [i64] [])
    (S_mkConst : Spec [i64, i64, i64] [i64]) (S_mkAppBn : Spec [i64, i64, i64] [i64])
    (S_app : Spec [i64, i64, i64] [i64]) (S_dec : Spec [i64, i64] [i32])
    (S_ver : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, e, baMkNm, ()) m Q _ =>
  ∃ (trBuf singH idx wpHead : BitVec 64) (R0 : Mem 64 → Prop),
    (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
     cell64 trBuf idx ⋆ cell64 (singH + idx * 8#64) wpHead ⋆ R0) m ∧
    if wpHead = 0#64 ∨ baMkNm = 0#64 then Q (0#32, ()) m else
    lkCps S_get (e, 0#32, ()) (fun (e1, ()) m1 =>
    lkCps S_get (e1, 1#32, ()) (fun (aW, ()) m2 =>
    lkCps S_get (e1, 0#32, ()) (fun (e2, ()) m3 =>
    lkCps S_get (e2, 0#32, ()) (fun (e3, ()) m4 =>
    lkCps S_get (e3, 0#32, ()) (fun (e4, ()) m5 =>
    lkCps S_get (e4, 1#32, ()) (fun (aSym, ()) m6 =>
    lkCps S_inc (baMkNm, ()) (fun () m7 =>
    lkCps S_mkConst (rt, baMkNm, 1#64, ()) (fun (baMk, ()) m8 =>
    if baMk = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#32, ()) m9 else
    ∃ (b0Nat : BitVec 64) (Rb0 : Mem 64 → Prop),
      (cell64 (trBuf + 8#64) b0Nat ⋆ Rb0) m8 ∧
      lkCps S_mkAppBn (rt, baMk, b0Nat, ()) (fun (eB0, ()) m9 =>
      if eB0 = 0#64 then
        sfPropOomToWctx wctx 15#32 m9 fun m10 =>
          lkCps S_dec (rt, baMk, ()) (fun _ m11 => Q (0#32, ()) m11) m10
      else ∃ (b1Nat : BitVec 64) (Rb1 : Mem 64 → Prop),
        (cell64 (trBuf + 16#64) b1Nat ⋆ Rb1) m9 ∧
        lkCps S_mkAppBn (rt, baMk, b1Nat, ()) (fun (eB1, ()) m10 =>
        if eB1 = 0#64 then
          sfPropOomToWctx wctx 15#32 m10 fun m11 =>
            lkCps S_dec (rt, eB0, ()) (fun _ m12 =>
            lkCps S_dec (rt, baMk, ()) (fun _ m13 => Q (0#32, ()) m13) m12) m11
        else lkCps S_inc (wpHead, ()) (fun () m11 =>
          lkCps S_inc (aSym, ()) (fun () m12 =>
          lkCps S_app (rt, wpHead, aSym, ()) (fun (p1, ()) m13 =>
          if p1 = 0#64 then
            sfPropOomToWctx wctx 15#32 m13 fun m14 =>
              lkCps S_dec (rt, eB1, ()) (fun _ m15 =>
              lkCps S_dec (rt, eB0, ()) (fun _ m16 =>
              lkCps S_dec (rt, baMk, ()) (fun _ m17 => Q (0#32, ()) m17) m16) m15) m14
          else lkCps S_app (rt, p1, eB0, ()) (fun (p2, ()) m14 =>
            if p2 = 0#64 then
              sfPropOomToWctx wctx 15#32 m14 fun m15 =>
                lkCps S_dec (rt, eB1, ()) (fun _ m16 =>
                lkCps S_dec (rt, 1#64, ()) (fun _ m17 =>
                lkCps S_dec (rt, baMk, ()) (fun _ m18 => Q (0#32, ()) m18) m17) m16) m15
            else lkCps S_app (rt, p2, eB1, ()) (fun (p3, ()) m15 =>
              if p3 = 0#64 then
                sfPropOomToWctx wctx 15#32 m15 fun m16 =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ m17 =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ m18 =>
                  lkCps S_dec (rt, baMk, ()) (fun _ m19 => Q (0#32, ()) m19) m18) m17) m16
              else lkCps S_inc (aW, ()) (fun () m16 =>
                lkCps S_app (rt, p3, aW, ()) (fun (expTy, ()) m17 =>
                if expTy = 0#64 then
                  sfPropOomToWctx wctx 15#32 m17 fun m18 =>
                    lkCps S_dec (rt, 1#64, ()) (fun _ m19 =>
                    lkCps S_dec (rt, 1#64, ()) (fun _ m20 =>
                    lkCps S_dec (rt, baMk, ()) (fun _ m21 => Q (0#32, ()) m21) m20) m19) m18
                else lkCps S_ver (rt, wctx, nctx, expTy, ()) (fun (vr, ()) m18 =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ m19 =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ m20 =>
                  lkCps S_dec (rt, baMk, ()) (fun _ m21 => Q (vr, ()) m21) m20) m19) m18) m17)
                m16) m15) m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2Nb5CheckProofSpec_mono
    {S_get : Spec [i64, i32] [i64]} {S_inc : Spec [i64] []}
    {S_mkConst : Spec [i64, i64, i64] [i64]} {S_mkAppBn : Spec [i64, i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hGtM : SpecMono S_get) (hInM : SpecMono S_inc) (hMcM : SpecMono S_mkConst)
    (hAbM : SpecMono S_mkAppBn) (hApM : SpecMono S_app) (hDeM : SpecMono S_dec)
    (hVeM : SpecMono S_ver) :
    SpecMono (lkSfV2Nb5CheckProofSpec S_get S_inc S_mkConst S_mkAppBn S_app S_dec S_ver) := by
  rintro ⟨rt, wctx, nctx, e, baMkNm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, singH, idx, wpHead, R0, hm0, h⟩ hi
  refine ⟨trBuf, singH, idx, wpHead, R0, hm0, ?_⟩
  by_cases g0 : wpHead = 0#64 ∨ baMkNm = 0#64; · rw [ite_eq_left g0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g0] at h ⊢
  refine lkCps_mono hGtM h fun ⟨e1, ⟨⟩⟩ m1 h1 =>
    lkCps_mono hGtM h1 fun ⟨aW, ⟨⟩⟩ m2 h2 =>
    lkCps_mono hGtM h2 fun ⟨e2, ⟨⟩⟩ m3 h3 =>
    lkCps_mono hGtM h3 fun ⟨e3, ⟨⟩⟩ m4 h4 =>
    lkCps_mono hGtM h4 fun ⟨e4, ⟨⟩⟩ m5 h5 =>
    lkCps_mono hGtM h5 fun ⟨aSym, ⟨⟩⟩ m6 h6 =>
    lkCps_mono hInM h6 fun () m7 h7 =>
    lkCps_mono hMcM h7 fun ⟨baMk, ⟨⟩⟩ m8 h8 => ?_
  dsimp only at h8 ⊢
  by_cases g8 : baMk = 0#64
  · rw [ite_eq_left g8] at h8 ⊢; exact nb5wp2_sfPropOom_mono h8 fun _ hq => hi _ _ hq
  rw [ite_eq_right g8] at h8 ⊢; rcases h8 with ⟨b0Nat, Rb0, hmb0, h8⟩
  refine ⟨b0Nat, Rb0, hmb0, lkCps_mono hAbM h8 fun ⟨eB0, ⟨⟩⟩ m9 h9 => ?_⟩; dsimp only at h9 ⊢
  by_cases g9 : eB0 = 0#64
  · rw [ite_eq_left g9] at h9 ⊢
    exact nb5wp2_sfPropOom_mono h9 fun _ h10 => lkCps_mono hDeM h10 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g9] at h9 ⊢; rcases h9 with ⟨b1Nat, Rb1, hmb1, h9⟩
  refine ⟨b1Nat, Rb1, hmb1, lkCps_mono hAbM h9 fun ⟨eB1, ⟨⟩⟩ m10 h10 => ?_⟩; dsimp only at h10 ⊢
  by_cases g10 : eB1 = 0#64
  · rw [ite_eq_left g10] at h10 ⊢
    exact nb5wp2_sfPropOom_mono h10 fun _ h11 =>
      lkCps_mono hDeM h11 fun _ _ h12 => lkCps_mono hDeM h12 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g10] at h10 ⊢
  refine lkCps_mono hInM h10 fun () m11 h11 =>
    lkCps_mono hInM h11 fun () m12 h12 =>
    lkCps_mono hApM h12 fun ⟨p1, ⟨⟩⟩ m13 h13 => ?_; dsimp only at h13 ⊢
  by_cases g13 : p1 = 0#64
  · rw [ite_eq_left g13] at h13 ⊢
    exact nb5wp2_sfPropOom_mono h13 fun _ h14 =>
      lkCps_mono hDeM h14 fun _ _ h15 =>
        lkCps_mono hDeM h15 fun _ _ h16 => lkCps_mono hDeM h16 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g13] at h13 ⊢
  refine lkCps_mono hApM h13 fun ⟨p2, ⟨⟩⟩ m14 h14 => ?_; dsimp only at h14 ⊢
  by_cases g14 : p2 = 0#64
  · rw [ite_eq_left g14] at h14 ⊢
    exact nb5wp2_sfPropOom_mono h14 fun _ h15 =>
      lkCps_mono hDeM h15 fun _ _ h16 =>
        lkCps_mono hDeM h16 fun _ _ h17 => lkCps_mono hDeM h17 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g14] at h14 ⊢
  refine lkCps_mono hApM h14 fun ⟨p3, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases g15 : p3 = 0#64
  · rw [ite_eq_left g15] at h15 ⊢
    exact nb5wp2_sfPropOom_mono h15 fun _ h16 =>
      lkCps_mono hDeM h16 fun _ _ h17 =>
        lkCps_mono hDeM h17 fun _ _ h18 => lkCps_mono hDeM h18 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g15] at h15 ⊢
  refine lkCps_mono hInM h15 fun () m16 h16 =>
    lkCps_mono hApM h16 fun ⟨expTy, ⟨⟩⟩ m17 h17 => ?_; dsimp only at h17 ⊢
  by_cases g17 : expTy = 0#64
  · rw [ite_eq_left g17] at h17 ⊢
    exact nb5wp2_sfPropOom_mono h17 fun _ h18 =>
      lkCps_mono hDeM h18 fun _ _ h19 =>
        lkCps_mono hDeM h19 fun _ _ h20 => lkCps_mono hDeM h20 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g17] at h17 ⊢
  exact lkCps_mono hVeM h17 fun ⟨vr, ⟨⟩⟩ _ h18 =>
    lkCps_mono hDeM h18 fun _ _ h19 =>
      lkCps_mono hDeM h19 fun _ _ h20 => lkCps_mono hDeM h20 fun _ _ hq => hi _ _ hq

theorem lk_sf_v2_nb5_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_get : Spec [i64, i32] [i64]} {S_inc : Spec [i64] []}
    {S_mkConst : Spec [i64, i64, i64] [i64]} {S_mkAppBn : Spec [i64, i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hGtM : SpecMono S_get) (hInM : SpecMono S_inc) (hMcM : SpecMono S_mkConst)
    (hAbM : SpecMono S_mkAppBn) (hApM : SpecMono S_app) (hDeM : SpecMono S_dec)
    (hVeM : SpecMono S_ver)
    (hGt : Γ.Has "lk_ro_ctor_get" S_get) (hInc : Γ.Has "lk_inc" S_inc)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hMc : Γ.Has "lk_expr_mk_const" S_mkConst)
    (hAb : Γ.Has "lk_sf_nb_mk_app_borrowed_nat" S_mkAppBn)
    (hAp : Γ.Has "lk_expr_mk_app" S_app) (hDec : Γ.Has "lk_dec" S_dec)
    (hVer : Γ.Has "lk_sf_v2_nb_verify_exp_ty" S_ver) :
    ∀ xs m Q X,
      lkSfV2Nb5CheckProofSpec S_get S_inc S_mkConst S_mkAppBn S_app S_dec S_ver xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_check_proof]
  rintro ⟨rt, wctx, nctx, e, baMkNm, ⟨⟩⟩ m Q X ⟨trBuf, singH, idx, wpHead, R0, hm0, h⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_check_proof_body
  by_cases g0 : wpHead = 0#64 ∨ baMkNm = 0#64
  · rw [ite_eq_left g0] at h
    rcases g0 with rfl | rfl <;> sym => fsteps
  rw [ite_eq_right g0] at h; have ⟨hw0, hb0⟩ := not_or.mp g0
  sym => fsteps; ftactic =>
  clear hm0
  refine wpRoInd_call_m hGt hGtM h fun ⟨e1, ⟨⟩⟩ m1 h1 => ?_; clear h; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h1 fun ⟨aW, ⟨⟩⟩ m2 h2 => ?_; clear h1; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h2 fun ⟨e2, ⟨⟩⟩ m3 h3 => ?_; clear h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h3 fun ⟨e3, ⟨⟩⟩ m4 h4 => ?_; clear h3; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h4 fun ⟨e4, ⟨⟩⟩ m5 h5 => ?_; clear h4; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h5 fun ⟨aSym, ⟨⟩⟩ m6 h6 => ?_; clear h5 hGt hGtM
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h6 fun () m7 h7 => ?_; clear h6; sym => fsteps; ftactic =>
  refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m7, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨nilV, ⟨⟩⟩ m7b ⟨hN, rfl⟩
  injection hN with hN; subst hN; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMc hMcM h7 fun ⟨baMk, ⟨⟩⟩ m8 h8 => ?_; clear h7 hMc hMcM
  dsimp only at h8 ⊢
  by_cases g8 : baMk = 0#64
  · rw [ite_eq_left g8] at h8; subst g8; dsimp only [sfPropOomToWctx] at h8
    simp only [↓reduceIte] at h8; rcases h8 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g8] at h8; rcases h8 with ⟨b0Nat, Rb0, hmb0, h8⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAb hAbM h8 fun ⟨eB0, ⟨⟩⟩ m9 h9 => ?_; clear h8 hmb0; dsimp only at h9 ⊢
  by_cases g9 : eB0 = 0#64
  · rw [ite_eq_left g9] at h9; subst g9; dsimp only [sfPropOomToWctx] at h9
    simp only [↓reduceIte] at h9; rcases h9 with ⟨_, _, _, hk10⟩
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM (hk10 _ (by framecalc)) fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g9] at h9; rcases h9 with ⟨b1Nat, Rb1, hmb1, h9⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAb hAbM h9 fun ⟨eB1, ⟨⟩⟩ m10 h10 => ?_; clear h9 hmb1 hAb hAbM
  dsimp only at h10 ⊢
  by_cases g10 : eB1 = 0#64
  · rw [ite_eq_left g10] at h10; subst g10; dsimp only [sfPropOomToWctx] at h10
    simp only [↓reduceIte] at h10; rcases h10 with ⟨_, _, _, hk11⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hk11 _ (by framecalc)) fun _ m12 h12 => ?_
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h12 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g10] at h10; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h10 fun () m11 h11 => ?_; clear h10; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h11 fun () m12 h12 => ?_; clear h11; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAp hApM h12 fun ⟨p1, ⟨⟩⟩ m13 h13 => ?_; clear h12; dsimp only at h13 ⊢
  by_cases g13 : p1 = 0#64
  · rw [ite_eq_left g13] at h13; subst g13; dsimp only [sfPropOomToWctx] at h13
    simp only [↓reduceIte] at h13; rcases h13 with ⟨_, _, _, hk14⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hk14 _ (by framecalc)) fun _ m15 h15 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h15 fun _ m16 h16 => ?_
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h16 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g13] at h13; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAp hApM h13 fun ⟨p2, ⟨⟩⟩ m14 h14 => ?_; clear h13; dsimp only at h14 ⊢
  by_cases g14 : p2 = 0#64
  · rw [ite_eq_left g14] at h14; subst g14; dsimp only [sfPropOomToWctx] at h14
    simp only [↓reduceIte] at h14; rcases h14 with ⟨_, _, _, hk15⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hk15 _ (by framecalc)) fun _ m16 h16 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h16 fun _ m17 h17 => ?_
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h17 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g14] at h14; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAp hApM h14 fun ⟨p3, ⟨⟩⟩ m15 h15 => ?_; clear h14; dsimp only at h15 ⊢
  by_cases g15 : p3 = 0#64
  · rw [ite_eq_left g15] at h15; subst g15; dsimp only [sfPropOomToWctx] at h15
    simp only [↓reduceIte] at h15; rcases h15 with ⟨_, _, _, hk16⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hk16 _ (by framecalc)) fun _ m17 h17 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h17 fun _ m18 h18 => ?_
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h18 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g15] at h15; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h15 fun () m16 h16 => ?_; clear h15 hInc hInM
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAp hApM h16 fun ⟨expTy, ⟨⟩⟩ m17 h17 => ?_; clear h16 hAp hApM
  dsimp only at h17 ⊢
  by_cases g17 : expTy = 0#64
  · rw [ite_eq_left g17] at h17; subst g17; dsimp only [sfPropOomToWctx] at h17
    simp only [↓reduceIte] at h17; rcases h17 with ⟨_, _, _, hk18⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hk18 _ (by framecalc)) fun _ m19 h19 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h19 fun _ m20 h20 => ?_
      sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h20 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right g17] at h17; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hVer hVeM h17 fun ⟨vr, ⟨⟩⟩ m18 h18 => ?_; clear h17 hVer hVeM
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM h18 fun _ m19 h19 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM h19 fun _ m20 h20 => ?_
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hDec hDeM h20 fun _ _ hq => by sym => fsteps

/-! ## 3. `lk_sf_v2_nb5_run_bin` -/

/-- Exact CPS contract for `lk_sf_v2_nb5_run_bin(rt, wctx, nctx)`. -/
@[expose] def lkSfV2Nb5RunBinSpec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_allocCp : Spec [i64, i64, i64] [i64]) (S_allocWork : Spec [i64, i64] [i64])
    (S_free : Spec [i64, i64] [])
    (S_nat : Spec [i64, i64] [i64]) (S_mkLit : Spec [i64, i64] [i64]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
  ∃ (trBuf tbl idx b0N b0L b1L wcap : BitVec 64) (R0 : Mem 64 → Prop),
    (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
     cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
     cell64 (trBuf + 24#64) b0L ⋆ cell64 (trBuf + 32#64) b1L ⋆
     cell64 (trBuf + 40#64) wcap ⋆ R0) m ∧
    lkCps S_allocCp (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
    if b0Raw = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#64, ()) m2 else
    ∃ (b1N : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 (trBuf + 16#64) b1N ⋆ R1) m1 ∧
      lkCps S_allocCp (rt, b1N, trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
      if b1Raw = 0#64 then
        lkCps S_free (rt, b0Raw, ()) (fun () m3 =>
          sfPropOomToWctx wctx 15#32 m3 fun m4 => Q (0#64, ()) m4) m2
      else lkCps S_allocWork (rt, wcap, ()) (fun (workRaw, ()) m3 =>
        if workRaw = 0#64 then
          lkCps S_free (rt, b1Raw, ()) (fun () m4 =>
          lkCps S_free (rt, b0Raw, ()) (fun () m5 =>
            sfPropOomToWctx wctx 15#32 m5 fun m6 => Q (0#64, ()) m6) m4) m3
        else ∃ (fnPtr : BitVec 64) (Rf : Mem 64 → Prop),
          (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ Rf) (roLoadMem ro.mem m3) ∧
          Ψ fnPtr [i64, i64, i64, i64, i64, i64] [i64]
            (b0Raw, b0L, b1Raw, b1L, workRaw, wcap, ()) m3
            (fun (rc, ()) m4 =>
              lkCps S_free (rt, workRaw, ()) (fun () m5 =>
              lkCps S_free (rt, b1Raw, ()) (fun () m6 =>
              lkCps S_free (rt, b0Raw, ()) (fun () m7 =>
              lkCps S_nat (rt, rc, ()) (fun (rcNat, ()) m8 =>
                if rcNat = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9 else
                lkCps S_mkLit (rt, rcNat, ()) (fun (outE, ()) m9 =>
                  if outE = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
                  else Q (outE, ()) m9) m8) m7) m6) m5) m4)
            (fun _ _ _ _ => False)) m2) m1) m

theorem lkSfV2Nb5RunBinSpec_mono (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_allocWork : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []}
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    (hAcM : SpecMono S_allocCp) (hAwM : SpecMono S_allocWork) (hFrM : SpecMono S_free)
    (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit) :
    SpecMono (lkSfV2Nb5RunBinSpec ro Ψ S_allocCp S_allocWork S_free S_nat S_mkLit) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, h⟩ hi
  refine ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0,
    lkCps_mono hAcM h fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
  by_cases g0 : b0Raw = 0#64
  · rw [ite_eq_left g0] at h1 ⊢; exact nb5wp2_sfPropOom_mono h1 fun _ hq => hi _ _ hq
  rw [ite_eq_right g0] at h1 ⊢; rcases h1 with ⟨b1N, R1, hm1, h1⟩
  refine ⟨b1N, R1, hm1, lkCps_mono hAcM h1 fun ⟨b1Raw, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
  by_cases g1 : b1Raw = 0#64
  · rw [ite_eq_left g1] at h2 ⊢
    exact lkCps_mono hFrM h2 fun () _ h3 => nb5wp2_sfPropOom_mono h3 fun _ hq => hi _ _ hq
  rw [ite_eq_right g1] at h2 ⊢
  refine lkCps_mono hAwM h2 fun ⟨workRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g2 : workRaw = 0#64
  · rw [ite_eq_left g2] at h3 ⊢
    exact lkCps_mono hFrM h3 fun () _ h4 =>
      lkCps_mono hFrM h4 fun () _ h5 => nb5wp2_sfPropOom_mono h5 fun _ hq => hi _ _ hq
  rw [ite_eq_right g2] at h3 ⊢; rcases h3 with ⟨fnPtr, Rf, hfnRo, hPsi⟩
  refine ⟨fnPtr, Rf, hfnRo, hΨM _ _ _ _ _ _ _ _ _ hPsi fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_⟩
  refine lkCps_mono hFrM h4 fun () _ h5 =>
    lkCps_mono hFrM h5 fun () _ h6 =>
    lkCps_mono hFrM h6 fun () _ h7 =>
    lkCps_mono hNaM h7 fun ⟨rcNat, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases g8 : rcNat = 0#64
  · rw [ite_eq_left g8] at h8 ⊢; exact nb5wp2_sfPropOom_mono h8 fun _ hq => hi _ _ hq
  rw [ite_eq_right g8] at h8 ⊢
  refine lkCps_mono hMlM h8 fun ⟨outE, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases g9 : outE = 0#64
  · rw [ite_eq_left g9] at h9 ⊢; exact nb5wp2_sfPropOom_mono h9 fun _ hq => hi _ _ hq
  rw [ite_eq_right g9] at h9 ⊢; exact hi _ _ h9

theorem lk_sf_v2_nb5_run_bin_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_allocWork : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []}
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    (hAcM : SpecMono S_allocCp) (hAwM : SpecMono S_allocWork) (hFrM : SpecMono S_free)
    (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit)
    (hAc : Γ.Has "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hAw : Γ.Has "lk_sf_nb_alloc_zero_work" S_allocWork)
    (hFree : Γ.Has "c0_mheap_free" S_free)
    (hNat : Γ.Has "lk_nat_from_u64" S_nat)
    (hMl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) :
    ∀ xs m Q X, lkSfV2Nb5RunBinSpec ro Ψ S_allocCp S_allocWork S_free S_nat S_mkLit xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_run_bin.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_run_bin]
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, hAc0⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_run_bin_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc0 fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_; clear hm0; dsimp only at h1 ⊢
  by_cases g0 : b0Raw = 0#64
  · rw [ite_eq_left g0] at h1; subst g0; dsimp only [sfPropOomToWctx] at h1
    simp only [↓reduceIte] at h1; rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g0] at h1; rcases h1 with ⟨b1N, R1, hm1, hAc1⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc1 fun ⟨b1Raw, ⟨⟩⟩ m2 h2 => ?_; clear hm1; dsimp only at h2 ⊢
  by_cases g1 : b1Raw = 0#64
  · rw [ite_eq_left g1] at h2; subst g1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h2 fun () m3 h3 => ?_
      dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
      rcases h3 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g1] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAw hAwM h2 fun ⟨workRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g2 : workRaw = 0#64
  · rw [ite_eq_left g2] at h3; subst g2; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h3 fun () m4 h4 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
      dsimp only [sfPropOomToWctx] at h5; simp only [↓reduceIte] at h5
      rcases h5 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g2] at h3; rcases h3 with ⟨fnPtr, Rf, hfnRo, hPsi⟩
  have hfnL := nb5wp2_roLoad_cell64 hfnRo; clear hAc hAw hAcM hAwM hfnRo
  sym => fsteps; ftactic =>
  refine FC.Head.head_wpRoInd_load rfl hfnL ?_
  refine nb5wp2_callInd_exec hPsi fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h5 fun () m6 h6 => ?_; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_; clear hFree hFrM
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hNat hNaM h7 fun ⟨rcNat, ⟨⟩⟩ m8 h8 => ?_; clear hNat hNaM
  dsimp only at h8 ⊢
  by_cases g8 : rcNat = 0#64
  · rw [ite_eq_left g8] at h8; subst g8; dsimp only [sfPropOomToWctx] at h8
    simp only [↓reduceIte] at h8; rcases h8 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g8] at h8; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMl hMlM h8 fun ⟨outE, ⟨⟩⟩ m9 h9 => ?_; clear hMl hMlM
  dsimp only at h9 ⊢
  by_cases g9 : outE = 0#64
  · rw [ite_eq_left g9] at h9; subst g9; dsimp only [sfPropOomToWctx] at h9
    simp only [↓reduceIte] at h9; rcases h9 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right g9] at h9; sym => fsteps

/-! ## 4. `lk_sf_v2_native_bin5_cb` -/

/-- Recursive loop CPS contract for scanning `nctx->pins[pi..numPins]` for `ByteArray.mk`. -/
@[expose] def lkSfV2Nb5PinScanLoopSpec (S_isBa : Spec [i64] [i32])
    (nctx pins nPins : BitVec 64) :
    Nat → List (BitVec 64) → Mem 64 → (BitVec 64 → Mem 64 → Prop) → Prop
  | _, [], m, K =>
    (∃ Rpn, (cell64 (nctx + 16#64) nPins ⋆ Rpn) m) ∧ K 0#64 m
  | i, nm :: rest, m, K =>
    (∃ Rp, (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
            cell64 (pins + BitVec.ofNat 64 (i * 32)) nm ⋆ Rp) m) ∧
    lkCps S_isBa (nm, ()) (fun (ok, ()) m1 =>
      if ok ≠ 0#32 then
        (∃ Rp2, (cell64 (nctx + 8#64) pins ⋆
                 cell64 (pins + BitVec.ofNat 64 (i * 32)) nm ⋆ Rp2) m1) ∧
        K nm m1
      else lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins (i + 1) rest m1 K) m

theorem lkSfV2Nb5PinScanLoopSpec_mono {S_isBa : Spec [i64] [i32]} (hBaM : SpecMono S_isBa)
    {nctx pins nPins : BitVec 64} :
    ∀ (i : Nat) (nms : List (BitVec 64)) (m : Mem 64) (K1 K2 : BitVec 64 → Mem 64 → Prop),
      lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins i nms m K1 →
      (∀ v m', K1 v m' → K2 v m') →
      lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins i nms m K2
  | _, [], _, _, _, ⟨hpn, h⟩, hi => ⟨hpn, hi _ _ h⟩
  | i, nm :: rest, m, K1, K2, ⟨hm, hStep⟩, hi =>
    ⟨hm, lkCps_mono hBaM hStep fun ⟨ok, ⟨⟩⟩ m1 h1 => by
      dsimp only at h1 ⊢
      by_cases g : ok ≠ 0#32
      · rw [ite_eq_left g] at h1 ⊢; exact ⟨h1.1, hi _ _ h1.2⟩
      · rw [ite_eq_right g] at h1 ⊢
        exact lkSfV2Nb5PinScanLoopSpec_mono hBaM (i + 1) rest m1 K1 K2 h1 hi⟩

/-- Exact CPS contract for `lk_sf_v2_native_bin5_cb(rt, wctx, e, nctx, eval_wp_name)`. -/
@[expose] def lkSfV2NativeBin5CbSpec
    (S_rec : Spec [i64, i64, i64, i64, i64] [i32]) (S_isBa : Spec [i64] [i32])
    (S_std3 : Spec [i64, i64, i64] [i32]) (S_pin : Spec [i64, i64, i64, i64] [i32])
    (S_chk : Spec [i64, i64, i64, i64, i64] [i32]) (S_run : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, nctx, evalWpNm, ()) m Q _ =>
  if rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpNm = 0#64 then Q (0#64, ()) m else
  ∃ (env up : BitVec 64) (R0 : Mem 64 → Prop),
    (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) up) ⋆ R0) m ∧
    if env = 0#64 ∨ up ≠ 0#64 then Q (0#64, ()) m else
    ∃ (tcSt pins nPins tbl nEnt trBuf singH : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 nctx tcSt ⋆ cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
       cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 32#64) nEnt ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆ R1) m ∧
      if tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
          (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 then
        Q (0#64, ()) m
      else lkCps S_rec (e, evalWpNm, tbl, nEnt, trBuf, ()) (fun (recOk, ()) m1 =>
        if recOk = 0#32 then Q (0#64, ()) m1 else
        ∃ (idx nEnt1 singH1 : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 trBuf idx ⋆ cell64 (nctx + 32#64) nEnt1 ⋆
           cell64 (nctx + 48#64) singH1 ⋆ R2) m1 ∧
          if idx.ult nEnt1 = false then Q (0#64, ()) m1 else
          ∃ (sh : BitVec 64) (Rsh : Mem 64 → Prop),
            (cell64 (singH1 + idx * 8#64) sh ⋆ Rsh) m1 ∧
            if sh = 0#64 then Q (0#64, ()) m1 else
            ∃ (pins1 nPins1 : BitVec 64) (pinNms : List (BitVec 64)),
              pinNms.length = nPins1.toNat ∧ nPins1.toNat * 32 < 2 ^ 64 ∧
              lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins1 nPins1 0 pinNms m1 fun baMkNm m2 =>
                if baMkNm = 0#64 then Q (0#64, ()) m2 else
                ∃ (proofE : BitVec 64) (Rp2 : Mem 64 → Prop),
                  (cell64 (trBuf + 48#64) proofE ⋆ Rp2) m2 ∧
                  lkCps S_std3 (rt, env, proofE, ()) (fun (sOk, ()) m3 =>
                  if sOk = 0#32 then Q (0#64, ()) m3 else
                  ∃ (pins3 nPins3 : BitVec 64) (Rp3 : Mem 64 → Prop),
                    (cell64 (nctx + 8#64) pins3 ⋆ cell64 (nctx + 16#64) nPins3 ⋆ Rp3) m3 ∧
                    lkCps S_pin (rt, env, pins3, nPins3, ()) (fun (pOk, ()) m4 =>
                    if pOk = 0#32 then Q (0#64, ()) m4 else
                    lkCps S_chk (rt, wctx, nctx, e, baMkNm, ()) (fun (cOk, ()) m5 =>
                    if cOk = 0#32 then Q (0#64, ()) m5 else
                    lkCps S_run (rt, wctx, nctx, ()) Q m5) m4) m3) m2) m

theorem lkSfV2NativeBin5CbSpec_mono
    {S_rec : Spec [i64, i64, i64, i64, i64] [i32]} {S_isBa : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chk : Spec [i64, i64, i64, i64, i64] [i32]} {S_run : Spec [i64, i64, i64] [i64]}
    (hReM : SpecMono S_rec) (hBaM : SpecMono S_isBa) (hStM : SpecMono S_std3)
    (hPiM : SpecMono S_pin) (hCkM : SpecMono S_chk) (hRuM : SpecMono S_run) :
    SpecMono (lkSfV2NativeBin5CbSpec S_rec S_isBa S_std3 S_pin S_chk S_run) := by
  rintro ⟨rt, wctx, e, nctx, evalWpNm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV2NativeBin5CbSpec] at h ⊢
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpNm = 0#64
  · rw [ite_eq_left g0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g0] at h ⊢; rcases h with ⟨env, up, R0, hm0, h⟩
  refine ⟨env, up, R0, hm0, ?_⟩
  by_cases g1 : env = 0#64 ∨ up ≠ 0#64; · rw [ite_eq_left g1] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g1] at h ⊢
  rcases h with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, R1, hm1, h⟩
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, R1, hm1, ?_⟩
  by_cases g2 : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64
  · rw [ite_eq_left g2] at h ⊢; exact hi _ _ h
  rw [ite_eq_right g2] at h ⊢
  refine lkCps_mono hReM h fun ⟨recOk, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases g3 : recOk = 0#32; · rw [ite_eq_left g3] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g3] at h1 ⊢; rcases h1 with ⟨idx, nEnt1, singH1, R2, hm2, h1⟩
  refine ⟨idx, nEnt1, singH1, R2, hm2, ?_⟩
  by_cases g4 : idx.ult nEnt1 = false; · rw [ite_eq_left g4] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g4] at h1 ⊢; rcases h1 with ⟨sh, Rsh, hmsh, h1⟩
  refine ⟨sh, Rsh, hmsh, ?_⟩
  by_cases g5 : sh = 0#64; · rw [ite_eq_left g5] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g5] at h1 ⊢; rcases h1 with ⟨pins1, nPins1, pinNms, hlen, hfit, hlp⟩
  refine ⟨pins1, nPins1, pinNms, hlen, hfit,
    lkSfV2Nb5PinScanLoopSpec_mono hBaM 0 pinNms m1 _ _ hlp fun baMkNm m2 h2 => ?_⟩
  by_cases g6 : baMkNm = 0#64; · rw [ite_eq_left g6] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g6] at h2 ⊢; rcases h2 with ⟨proofE, Rp2, hmp2, h2⟩
  refine ⟨proofE, Rp2, hmp2, lkCps_mono hStM h2 fun ⟨sOk, ⟨⟩⟩ m3 h3 => ?_⟩; dsimp only at h3 ⊢
  by_cases g7 : sOk = 0#32; · rw [ite_eq_left g7] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right g7] at h3 ⊢; rcases h3 with ⟨pins3, nPins3, Rp3, hmp3, h3⟩
  refine ⟨pins3, nPins3, Rp3, hmp3, lkCps_mono hPiM h3 fun ⟨pOk, ⟨⟩⟩ m4 h4 => ?_⟩
  dsimp only at h4 ⊢
  by_cases g8 : pOk = 0#32; · rw [ite_eq_left g8] at h4 ⊢; exact hi _ _ h4
  rw [ite_eq_right g8] at h4 ⊢
  refine lkCps_mono hCkM h4 fun ⟨cOk, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases g9 : cOk = 0#32; · rw [ite_eq_left g9] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right g9] at h5 ⊢
  exact lkCps_mono hRuM h5 fun r m6 hq => hi r m6 hq

private theorem nb5cb_early_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e nctx evalWpNm : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (g0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpNm = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body (rt, wctx, e, nctx, evalWpNm, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin5_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin5_cb_body
  rcases g0 with rfl | rfl | rfl | rfl | rfl <;> sym => fsteps

private theorem nb5cb_bad_env_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e nctx evalWpNm env up : BitVec 64} {R0 : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hn0 : nctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hev0 : evalWpNm ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) up) ⋆ R0) m)
    (g1 : env = 0#64 ∨ up ≠ 0#64) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body (rt, wctx, e, nctx, evalWpNm, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin5_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin5_cb_body
  by_cases hev : env = 0#64
  · subst hev; rw [ite_eq_left rfl, sep_emp] at hm0; sym => fsteps
  have hup : up ≠ 0#64 := g1.resolve_left hev
  rw [ite_eq_right hev] at hm0; sym => fsteps

private theorem nb5cb_bad_ctx_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e nctx evalWpNm env tcSt pins nPins tbl nEnt trBuf singH : BitVec 64}
    {R0 R1 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hn0 : nctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hev0 : evalWpNm ≠ 0#64) (hev : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hm1 : (cell64 nctx tcSt ⋆ cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
            cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 32#64) nEnt ⋆
            cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆ R1) m)
    (g2 : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
          (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body (rt, wctx, e, nctx, evalWpNm, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin5_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin5_cb_body
  by_cases h1 : tcSt = 0#64; · subst h1; sym => fsteps
  by_cases h2 : pins = 0#64; · subst h2; sym => fsteps
  by_cases h3 : nPins = 0#64; · subst h3; sym => fsteps
  by_cases h4 : tbl = 0#64; · subst h4; sym => fsteps
  by_cases h5 : nEnt = 0#64; · subst h5; sym => fsteps
  by_cases h6 : (1024#64 : BitVec 64).ult nEnt = true; · sym => fsteps
  have h6f : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
  by_cases h7 : trBuf = 0#64; · subst h7; sym => fsteps
  have h8 : singH = 0#64 :=
    ((((((g2.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4).resolve_left
      h5).resolve_left h6).resolve_left h7
  subst h8; sym => fsteps

private def nb5cb_after_scan
    (S_std3 : Spec [i64, i64, i64] [i32]) (S_pin : Spec [i64, i64, i64, i64] [i32])
    (S_chk : Spec [i64, i64, i64, i64, i64] [i32]) (S_run : Spec [i64, i64, i64] [i64])
    (rt wctx e nctx env trBuf : BitVec 64) (Q : Post [i64])
    (baMkNm : BitVec 64) (m2 : Mem 64) : Prop :=
  if baMkNm = 0#64 then Q (0#64, ()) m2 else
  ∃ (proofE : BitVec 64) (Rp2 : Mem 64 → Prop),
    (cell64 (trBuf + 48#64) proofE ⋆ Rp2) m2 ∧
    lkCps S_std3 (rt, env, proofE, ()) (fun (sOk, ()) m3 =>
    if sOk = 0#32 then Q (0#64, ()) m3 else
    ∃ (pins3 nPins3 : BitVec 64) (Rp3 : Mem 64 → Prop),
      (cell64 (nctx + 8#64) pins3 ⋆ cell64 (nctx + 16#64) nPins3 ⋆ Rp3) m3 ∧
      lkCps S_pin (rt, env, pins3, nPins3, ()) (fun (pOk, ()) m4 =>
      if pOk = 0#32 then Q (0#64, ()) m4 else
      lkCps S_chk (rt, wctx, nctx, e, baMkNm, ()) (fun (cOk, ()) m5 =>
      if cOk = 0#32 then Q (0#64, ()) m5 else
      lkCps S_run (rt, wctx, nctx, ()) Q m5) m4) m3) m2

theorem lk_sf_v2_native_bin5_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_rec : Spec [i64, i64, i64, i64, i64] [i32]} {S_isBa : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chk : Spec [i64, i64, i64, i64, i64] [i32]} {S_run : Spec [i64, i64, i64] [i64]}
    (hReM : SpecMono S_rec) (hBaM : SpecMono S_isBa) (hStM : SpecMono S_std3)
    (hPiM : SpecMono S_pin) (hCkM : SpecMono S_chk) (hRuM : SpecMono S_run)
    (hRec : Γ.Has "lk_sf_v2_nb5_recognize" S_rec)
    (hBa : Γ.Has "lk_sf_v2_is_ba_mk_name" S_isBa)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb5_check_proof" S_chk)
    (hRun : Γ.Has "lk_sf_v2_nb5_run_bin" S_run) :
    ∀ xs m Q X, lkSfV2NativeBin5CbSpec S_rec S_isBa S_std3 S_pin S_chk S_run xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body xs m Q X := by
  dsimp [lk_sf_v2_native_bin5_cb]; rintro ⟨rt, wctx, e, nctx, evalWpNm, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV2NativeBin5CbSpec] at h
  by_cases g0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpNm = 0#64
  · rw [ite_eq_left g0] at h; exact nb5cb_early_null_wp ro Γ Ψ g0 h
  rw [ite_eq_right g0] at h; rcases h with ⟨env, up, R0, hm0, h⟩
  have ⟨hrt0, g01⟩ := not_or.mp g0; have ⟨hw0, g02⟩ := not_or.mp g01
  have ⟨hn0, g03⟩ := not_or.mp g02; have ⟨he0, hev0⟩ := not_or.mp g03
  by_cases g1 : env = 0#64 ∨ up ≠ 0#64
  · rw [ite_eq_left g1] at h; exact nb5cb_bad_env_wp ro Γ Ψ hrt0 hw0 hn0 he0 hev0 hm0 g1 h
  have ⟨hev, hup⟩ := not_or.mp g1
  have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  rw [ite_eq_right hev] at hm0; rw [ite_eq_right g1] at h
  rcases h with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, R1, hm1, h⟩
  by_cases g2 : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64
  · rw [ite_eq_left g2] at h
    exact nb5cb_bad_ctx_wp ro Γ Ψ hrt0 hw0 hn0 he0 hev0 hev hm0 hm1 g2 h
  rw [ite_eq_right g2] at h
  have h1 : tcSt ≠ 0#64 := fun x => g2 (Or.inl x)
  have h2 : pins ≠ 0#64 := fun x => g2 (Or.inr (Or.inl x))
  have h3 : nPins ≠ 0#64 := fun x => g2 (Or.inr (Or.inr (Or.inl x)))
  have h4 : tbl ≠ 0#64 := fun x => g2 (Or.inr (Or.inr (Or.inr (Or.inl x))))
  have h5 : nEnt ≠ 0#64 := fun x => g2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))
  have h6 : (1024#64 : BitVec 64).ult nEnt = false :=
    Bool.eq_false_iff.mpr fun x => g2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))
  have h7 : trBuf ≠ 0#64 := fun x =>
    g2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))))
  have h8 : singH ≠ 0#64 := fun x =>
    g2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x)))))))
  unfold Func.wpRoInd lk_sf_v2_native_bin5_cb_body
  sym => fsteps_nogrp; ftactic =>
  clear hm0 hm1 g0 g01 g02 g03 g1 g2 h1 h2 h3 h4 h5 h6 h7 h8 hrt0 hw0 hn0 he0 hev0 hev hup
  refine wpRoInd_call_m hRec hReM h fun ⟨recOk, ⟨⟩⟩ m1 h1r => ?_; clear h hRec hReM
  dsimp only at h1r ⊢
  by_cases g3 : recOk = 0#32; · rw [ite_eq_left g3] at h1r; subst g3; sym => fsteps
  rw [ite_eq_right g3] at h1r; rcases h1r with ⟨idx, nEnt1, singH1, R2, hm2, h1r⟩
  by_cases g4 : idx.ult nEnt1 = false
  · rw [ite_eq_left g4] at h1r; sym => fsteps
  have g4t : idx.ult nEnt1 = true := by cases h : idx.ult nEnt1; exact absurd h g4; rfl
  rw [ite_eq_right g4] at h1r; rcases h1r with ⟨sh, Rsh, hmsh, h1r⟩
  by_cases g5 : sh = 0#64
  · rw [ite_eq_left g5] at h1r; subst g5; sym => fsteps
  rw [ite_eq_right g5] at h1r; rcases h1r with ⟨pins1, nPins1, pinNms, hlen, hfit, hlp⟩
  sym => fsteps_nogrp; ftactic =>
  clear hm2 hmsh g3 g4 g4t g5
  rename_i J hJ
  have hExit : ∀ (baMkNm pi : BitVec 64) (m2 : Mem 64),
      nb5cb_after_scan S_std3 S_pin S_chk S_run rt wctx e nctx env trBuf Q baMkNm m2 →
      J (baMkNm, pi, ()) m2 := by
    intro baMkNm pi m2 h2
    apply hJ (baMkNm, pi, ()) m2
    dsimp only [nb5cb_after_scan] at h2
    by_cases g6 : baMkNm = 0#64; · rw [ite_eq_left g6] at h2; subst g6; sym => fsteps
    rw [ite_eq_right g6] at h2; rcases h2 with ⟨proofE, Rp2, hmp2, h2⟩
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hStd3 hStM h2 fun ⟨sOk, ⟨⟩⟩ m3 h3 => ?_
    clear h2 hmp2; dsimp only at h3 ⊢
    by_cases g7 : sOk = 0#32; · rw [ite_eq_left g7] at h3; subst g7; sym => fsteps
    rw [ite_eq_right g7] at h3; rcases h3 with ⟨pins3, nPins3, Rp3, hmp3, h3⟩
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hPin hPiM h3 fun ⟨pOk, ⟨⟩⟩ m4 h4 => ?_
    clear h3 hmp3; dsimp only at h4 ⊢
    by_cases g8 : pOk = 0#32; · rw [ite_eq_left g8] at h4; subst g8; sym => fsteps
    rw [ite_eq_right g8] at h4; sym => fsteps; ftactic =>
    refine wpRoInd_call_m hChk hCkM h4 fun ⟨cOk, ⟨⟩⟩ m5 h5 => ?_; clear h4; dsimp only at h5 ⊢
    by_cases g9 : cOk = 0#32; · rw [ite_eq_left g9] at h5; subst g9; sym => fsteps
    rw [ite_eq_right g9] at h5; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hRun hRuM h5 fun _ _ hq => hq
  clear hJ hStd3 hStM hPin hPiM hChk hCkM hRun hRuM
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun pi => (pi, ())) (fun pi => nPins1.toNat - pi.toNat)
    (fun pi ml => pi.toNat ≤ nPins1.toNat ∧
      lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins1 nPins1 pi.toNat (pinNms.drop pi.toNat)
        ml (nb5cb_after_scan S_std3 S_pin S_chk S_run rt wctx e nctx env trBuf Q))
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      refine hL 0#64 m1 ⟨Nat.zero_le _, ?_⟩
      change lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins1 nPins1 0 pinNms m1
        (nb5cb_after_scan S_std3 S_pin S_chk S_run rt wctx e nctx env trBuf Q)
      exact hlp)
    fun _L pi ml ⟨hpile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hpile hcur ⊢
  by_cases hlt : pi.toNat < nPins1.toNat
  · have hult : pi.ult nPins1 = true := by simp [BitVec.ult, hlt]
    have hdrop : pinNms.drop pi.toNat =
        (pinNms[pi.toNat]'(by omega)) :: pinNms.drop (pi.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨Rp, hmp⟩, hStep⟩
    have hm32 : pi * 32#64 = BitVec.ofNat 64 (pi.toNat * 32) :=
      nb5wp2_bv64_mul_eq pi 32 (by decide) (by omega)
    rw [← hm32] at hmp
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hBa hBaM hStep fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hok : ok ≠ 0#32
    · rw [ite_eq_left hok] at h2; rcases h2 with ⟨⟨Rp2, hmp2⟩, h2⟩
      rw [← hm32] at hmp2
      sym => fsteps; ftactic => exact h2
    · rw [ite_eq_right hok] at h2
      have hok0 : ok = 0#32 := Classical.not_not.mp hok; subst hok0
      have hstepN : (pi + 1#64).toNat = pi.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := nPins1.isLt; omega)
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
      refine FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) (by decide)
        (fun h => nomatch h) fun _ => ?_
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
      exact ih (pi + 1#64) m2 (by rw [hstepN]; omega)
        ⟨by rw [hstepN]; omega, by rw [hstepN]; exact h2⟩
  · have hultF : pi.ult nPins1 = false := by simp [BitVec.ult, hlt]
    have hdrop : pinNms.drop pi.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨Rpn, hmpn⟩, hcur⟩
    sym => fsteps; ftactic => exact hcur

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2Nb5RecTailSpec
#assert_std3 lkSfV2Nb5RecArgsSpec
#assert_std3 lkSfV2Nb5RecognizeSpec
#assert_std3 lkSfV2Nb5RecTailSpec_mono
#assert_std3 lkSfV2Nb5RecArgsSpec_mono
#assert_std3 lkSfV2Nb5RecognizeSpec_mono
#assert_std3 lk_sf_v2_nb5_recognize_wp
#assert_std3 lkSfV2Nb5CheckProofSpec
#assert_std3 lkSfV2Nb5CheckProofSpec_mono
#assert_std3 lk_sf_v2_nb5_check_proof_wp
#assert_std3 lkSfV2Nb5RunBinSpec
#assert_std3 lkSfV2Nb5RunBinSpec_mono
#assert_std3 lk_sf_v2_nb5_run_bin_wp
#assert_std3 lkSfV2Nb5PinScanLoopSpec
#assert_std3 lkSfV2Nb5PinScanLoopSpec_mono
#assert_std3 lkSfV2NativeBin5CbSpec
#assert_std3 lkSfV2NativeBin5CbSpec_mono
#assert_std3 lk_sf_v2_native_bin5_cb_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp2
