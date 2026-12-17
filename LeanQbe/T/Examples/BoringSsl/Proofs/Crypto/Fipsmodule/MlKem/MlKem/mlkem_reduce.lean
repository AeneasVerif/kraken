/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_reduce`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

/-- WP soundness proof for `mlkem_reduce` against `mlkemReduceSpec`. -/
public theorem mlkem_reduce_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPart : Γ.Has "mlkem_reduce_partial" mlkemReducePartialSpec)
    (hOnce : Γ.Has "mlkem_reduce_once" mlkemReduceOnceSpec) :
    ∀ xs m Q X, mlkemReduceSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_reduce_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd mlkem_reduce_body
  dsimp only
  refine wpRoInd_call_m hPart ?_
  refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]
  have hlt : reduceBarrettPartial x.toNat < 2 * mlkemQ := reduceBarrettPartial_lt x.toNat x.isLt
  have htoNat : (BitVec.setWidth 16 (BitVec.ofNat 32 (reduceBarrettPartial x.toNat))).toNat =
      reduceBarrettPartial x.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hq : mlkemQ = 3329 := rfl
    rw [Nat.mod_eq_of_lt (by omega : reduceBarrettPartial x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : reduceBarrettPartial x.toNat < 2 ^ 16)]
  refine wpRoInd_call_m hOnce ⟨by dsimp only [Arg.val]; rw [htoNat]; exact hlt, ?_⟩
  dsimp only [wpRoInd, vals, Arg.val]
  rw [htoNat]
  change Q (BitVec.ofNat 16 (reduceBarrett x.toNat), ()) m
  rw [reduceBarrett_eq x.toNat x.isLt]
  exact hQ

/-- `mlkem_reduce` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem mlkem_reduce_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hPartCt : ∀ (x : BitVec 32) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i32]) (X : XPostG LeakTrace),
      Q (BitVec.ofNat 32 (reduceBarrettPartial x.toNat), ()) m tr →
      Γ.call "mlkem_reduce_partial" [i32] [i32] (x, ()) m tr Q X)
    (hOnceCt : ∀ (x : BitVec 16) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i16]) (X : XPostG LeakTrace),
      Q (BitVec.ofNat 16 (reduceOnce x.toNat), ()) m tr →
      Γ.call "mlkem_reduce_once" [i16] [i16] (x, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ mlkem_reduce_body
      (Pub := Unit) (Sec := BitVec 32 × Mem 64)
      (fun _ sec => (sec.1, ()))
      (fun _ sec => sec.2)
      (fun _ _ => True)
      (fun _ => [.call "mlkem_reduce_partial", .call "mlkem_reduce_once"]) := by
  intro _ ⟨x, m⟩ tr₀ _
  unfold Func.wpGenRo mlkem_reduce_body
  dsimp only
  refine mlkem_ct_call (hPartCt _ _ _ _ _ ?_)
  refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]
  refine ⟨by decide, mlkem_ct_call (hOnceCt _ _ _ _ _ ?_)⟩
  dsimp only [wpGenRo]
  simp [List.append_assoc]

#assert_std3 mlkem_reduce_wp
#assert_std3 mlkem_reduce_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
