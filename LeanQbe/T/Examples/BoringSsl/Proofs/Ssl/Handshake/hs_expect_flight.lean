/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `hs_expect_flight` (`Proofs.Ssl.Handshake.hs_expect_flight`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `hs_expect_flight(hs)` loads `hs->method->expect_flight` from `.data.rel.ro` and dispatches
via `.callInd` using `Ψ`. -/
public theorem hs_expect_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, hsExpectFlightSpec ro Ψ a m Q X →
      Func.wpRoInd ro Γ Ψ hs_expect_flight_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, meth, R, R_ro, hdisj, hm, hro, hΨ⟩
  have hloadMeth : loadVal (roLoadMem ro.mem m) i64 (hsPtr + BitVec.ofInt 64 32) =
      some hs.method :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 32 64 hs.method R m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs) hm
  have hloadFn : loadVal (roLoadMem ro.mem m) i64 (hs.method + BitVec.ofInt 64 8) =
      some meth.expect_flight :=
    loadVal_bits_ro_off ro hs.method meth.toBytes 40 8 64 meth.expect_flight R_ro m
      hdisj (SSL_PROTOCOL_METHOD.toBytes_length meth) (by decide) (by decide)
      (SSL_PROTOCOL_METHOD.slice_expect_flight meth) hro
  unfold Func.wpRoInd hs_expect_flight_body
  dsimp only [wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨hs.method, hloadMeth, meth.expect_flight, hloadFn,
    Q, X, hΨ, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

#assert_std3 hs_expect_flight_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
