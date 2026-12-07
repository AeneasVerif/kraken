/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.Field.Proc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.GrindCheckers.Field.Proc
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Verification & Axiom Audit Suite for `GrindCheckers.Field` (`GrindFieldTest`)

Exercises and audits the verified C0 `FieldNormNum` (`Rat` RPN) + `FieldSolver` (`PolyQ`)
checker (`0` ISA imports, `0` FFI/unsafe, `<= std3` axioms):
1. Module WF, acyclicity, signature, `fiSupported`, and `FastInterp.compile` + `fuse` + `pack64`
   bytecode verification on the 27-function `fieldModule`.
2. Live `FastInterp` (`Pack64` + `Fuse` + `LimbKernel`) execution `#guard`s:
   - Mode-0 fast `i64` path (`add`, `sub`, `mul`, `div`, `inv`, `neg`, `npow`, `zpow`, telescoping
     harmonic series, negative exponents),
   - Mode-0 `>64`-bit `BigNum` overflow fallback (`((3/2)^80) * ((2/3)^80) = 1`,
     `((7/5)^45 + 3/7) - (7/5)^45 = 3/7`, and `2^100` multi-limb literals),
   - Mode-1 `PolyQ` multivariate common-denominator cross-multiplication, Shellsort, and 128-bit
     signed linear cancellation,
   - Negative / rejection tests (division by zero, `0^(-3)`, unequal `i64` / `BigNum` / `PolyQ`,
     zero `PolyQ` denominator, truncated buffers).
3. Kernel `isDefEq` denotation checks (`denoteRpnLhsK` / `denoteRpnRhsK` and
   `denotePolyQLhsK` / `denotePolyQRhsK`) + generic `[Field α] [IsCharP α 0]` soundness
   instantiations of `field_rat_eq_sound`, `field_polyq_eq_sound`, `field_fastinterp_rpn_sound`,
   and `field_fastinterp_polyq_sound`.
4. `#assert_std3` + `collectAxioms` audit on every headline definition and theorem (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindFieldTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Module Lowering, Acyclicity & `Pack64` `FastInterp` Runner -/

#guard fieldModule.fns.length == 27
#guard fieldModule.externs.isEmpty
#guard fieldModule.exits.isEmpty
#guard fieldModule.checkAcyclic == true
#guard fieldModule.fiSupported == true
#guard (FastInterp.compile fieldModule).isOk == true

/-- Run `field_rat_eq_bytes` on `probBA` through the verified `Pack64` + `Fuse` `FastInterp` VM. -/
def runFieldFi (probBA : ByteArray) (workBytes : Nat := fieldDefaultWorkBytes) : UInt64 :=
  match hc : FastInterp.compile fieldModule with
  | .ok _ =>
    let V := fieldVerified6 hc
    if hFit : probBA.size + 0 + workBytes < USize.size then
      FastInterp.runFastInterpPackedRc V V.pack64 probBA ByteArray.empty workBytes trivial hFit
    else
      999
  | .error _ => 998

/-! ## 2. Live `FastInterp` (`Pack64`) Positive & Negative Execution Suite -/

-- Test 1a: Mode 0 fast `i64` path: `(1/2 + 1/3) * 6 = 5`
def probI64Simple : ByteArray :=
  encodeFratRpnEq
    (.mul (.add (.div (.natLit 1) (.natLit 2)) (.div (.natLit 1) (.natLit 3))) (.natLit 6))
    (.natLit 5)

#guard runFieldFi probI64Simple == 1

-- Test 1b: Mode 0 `i64` negative `zpow`, `inv`, `neg`, `sub`, `ratLit`:
def probI64Zpow : ByteArray :=
  encodeFratRpnEq
    (.sub (.zpow (.div (.natLit 3) (.natLit 5)) (-4))
          (.neg (.inv (.ratLit (-81) 19))))
    (.ratLit 202 27)

#guard runFieldFi probI64Zpow == 1

-- Test 1c: Mode 0 telescoping harmonic sum `∑_{k=1}^{15} 1/(k*(k+1)) = 15/16`
def mkTelescopingHarmonic (n : Nat) : FratRpnExpr :=
  Id.run do
    let mut acc : FratRpnExpr := .div (.natLit 1) (.mul (.natLit 1) (.natLit 2))
    for k in [2 : n + 1] do
      let term := .div (.natLit 1) (.mul (.natLit k) (.natLit (k + 1)))
      acc := .add acc term
    return acc

#guard runFieldFi (encodeFratRpnEq (mkTelescopingHarmonic 15) (.div (.natLit 15) (.natLit 16))) == 1

-- Test 2a: Mode 0 `>64`-bit `BigNum` overflow fallback (`3^80 > 2^126 > 2^64`):
-- `((3/2)^80) * ((2/3)^80) = 1`
def probBnPow80 : ByteArray :=
  encodeFratRpnEq
    (.mul (.npow (.div (.natLit 3) (.natLit 2)) 80)
          (.npow (.div (.natLit 2) (.natLit 3)) 80))
    (.natLit 1)

-- Small `3200`-byte scratch forces `i64` overflow (`rc = 2`) and `bn` insufficient-scratch (`0`):
#guard runFieldFi probBnPow80 3200 == 0
-- Full `65536`-byte scratch triggers `frat_eval_bn` fallback and returns `1`:
#guard runFieldFi probBnPow80 == 1

-- Test 2b: Mode 0 `>64`-bit `BigNum` addition/subtraction: `((7/5)^45 + 3/7) - (7/5)^45 = 3/7`
def probBnAddSub : ByteArray :=
  let big := FratRpnExpr.npow (.div (.natLit 7) (.natLit 5)) 45
  encodeFratRpnEq
    (.sub (.add big (.div (.natLit 3) (.natLit 7))) big)
    (.div (.natLit 3) (.natLit 7))

#guard runFieldFi probBnAddSub == 1

-- Test 2c: Mode 0 `>64`-bit `OP_NAT_BN` literal (`(2^100 + 123456789) / (2^100 + 123456789) = 1`)
def probBnNat100 : ByteArray :=
  encodeFratRpnEq
    (.div (.natLit (2 ^ 100 + 123456789)) (.natLit (2 ^ 100 + 123456789)))
    (.intLit 1)

#guard runFieldFi probBnNat100 == 1

-- Test 3: Mode 1 `PolyQ` multivariate common-denominator cancellation:
-- `(3 * x₀^2 * x₁ - 4 * x₂ + 2 * x₂ + 6) / 6 = (6 * x₀^2 * x₁ - 4 * x₂ + 12) / 12`
def probPolyQAccept : ByteArray :=
  let mX2Y := encodePqMon #[(0, 2), (1, 1)]
  let mZ   := encodePqMon #[(2, 1)]
  let mOne := encodePqMon #[]
  encodeFratPolyQEq
    6  #[(mX2Y, 3), (mZ, -4), (mZ, 2), (mOne, 6)]
    12 #[(mZ, -4), (mOne, 12), (mX2Y, 6)]

#guard runFieldFi probPolyQAccept == 1

-- Test 4: Negative / rejection cases (all MUST return `0`!)
#guard runFieldFi (encodeFratRpnEq
  (.div (.natLit 1)
    (.sub (.add (.div (.natLit 1) (.natLit 2)) (.div (.natLit 1) (.natLit 3)))
          (.div (.natLit 5) (.natLit 6))))
  (.natLit 0)) == 0

#guard runFieldFi (encodeFratRpnEq
  (.zpow (.sub (.natLit 1) (.natLit 1)) (-3))
  (.natLit 0)) == 0

#guard runFieldFi (encodeFratRpnEq
  (.add (.div (.natLit 1) (.natLit 2)) (.div (.natLit 1) (.natLit 3)))
  (.div (.natLit 4) (.natLit 5))) == 0

#guard runFieldFi (encodeFratRpnEq
  (.mul (.npow (.div (.natLit 3) (.natLit 2)) 80)
        (.npow (.div (.natLit 2) (.natLit 3)) 80))
  (.natLit 2)) == 0

#guard runFieldFi (encodeFratPolyQEq
  6  #[(encodePqMon #[(0, 2), (1, 1)], 3)]
  12 #[(encodePqMon #[(0, 2), (1, 1)], 7)]) == 0

#guard runFieldFi (encodeFratPolyQEq 0 #[] 6 #[]) == 0
#guard runFieldFi (ByteArray.mk #[1, 2, 3, 4]) == 0

/-! ## 3. Kernel `isDefEq` Denotation & Generic `[Field α] [IsCharP α 0]` Soundness Checks -/

/-- `SizedBytes` for `(1/2 + 1/3) * 6 = 5` (`14` LE `u64` words = `112` bytes). -/
private def sbI64Simple : SizedBytes :=
  SizedBytes.ofList <|
    ([ 0x0000000154415246, 9, 9, 1
     , 0x108, 0x208, 3, 0x108, 0x308, 3, 0, 0x608, 2, 0x508 ] : List UInt64).flatMap
      fun (w : UInt64) =>
      [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8
      , (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8 ]

private theorem sbI64Simple_valid : sbI64Simple.Valid :=
  SizedBytes.ofList_valid _
private theorem sbI64Simple_magic : fratMagicWord sbI64Simple.n = fratMagicRpn := by
  t_kernel_rfl

#guard SizedBytes.ofByteArray probI64Simple == sbI64Simple

/-- Kernel `rfl` check: `denoteRpnLhsK` & `denoteRpnRhsK` reduce directly in the C++ kernel to the
generic field equation `((1 : α) / 2 + 1 / 3) * 6 = 5` with zero `Rat` arithmetic in the kernel! -/
theorem denote_i64Simple_eq {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (hrun : (fieldProc fieldDefaultWorkBytes).post
      (sizedInputs #[sbI64Simple, SizedBytes.ofList []]) ⟨1#64, #[]⟩) :
    ((OfNat.ofNat 1 : α) / OfNat.ofNat 2 + (OfNat.ofNat 1 : α) / OfNat.ofNat 3) *
      OfNat.ofNat 6 = OfNat.ofNat 5 := by
  have hL : denoteRpnLhsK (α := α) sbI64Simple.n =
      ((OfNat.ofNat 1 : α) / OfNat.ofNat 2 + (OfNat.ofNat 1 : α) / OfNat.ofNat 3) *
        OfNat.ofNat 6 := by t_kernel_rfl
  have hR : denoteRpnRhsK (α := α) sbI64Simple.n = (OfNat.ofNat 5 : α) := by t_kernel_rfl
  rw [← hL, ← hR]
  exact field_rat_eq_sound sbI64Simple_valid sbI64Simple_magic hrun

/-- Same generic `[Field α] [IsCharP α 0]` theorem driven purely by `FastInterp` (`Pack64`). -/
theorem fastinterp_i64Simple_eq {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P)
    (hFit : sbI64Simple.toByteArray.size + ByteArray.empty.size +
      fieldDefaultWorkBytes < USize.size)
    (hrc : FastInterp.runFastInterpPackedRc (fieldVerified6 hc) (fieldVerified6 hc).pack64
      sbI64Simple.toByteArray ByteArray.empty fieldDefaultWorkBytes trivial hFit = 1)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] :
    ((OfNat.ofNat 1 : α) / OfNat.ofNat 2 + (OfNat.ofNat 1 : α) / OfNat.ofNat 3) *
      OfNat.ofNat 6 = OfNat.ofNat 5 := by
  have hL : denoteRpnLhsK (α := α) sbI64Simple.n =
      ((OfNat.ofNat 1 : α) / OfNat.ofNat 2 + (OfNat.ofNat 1 : α) / OfNat.ofNat 3) *
        OfNat.ofNat 6 := by t_kernel_rfl
  have hR : denoteRpnRhsK (α := α) sbI64Simple.n = (OfNat.ofNat 5 : α) := by t_kernel_rfl
  rw [← hL, ← hR]
  exact field_fastinterp_rpn_sound hc (fieldVerified6 hc).pack64 sbI64Simple
    ByteArray.empty fieldDefaultWorkBytes sbI64Simple_valid sbI64Simple_magic hFit hrc

/-- `SizedBytes` for Mode-1 `PolyQ` `(2 * x₀) / 2 = (6 * x₀) / 6` (`8` LE `u64` words = `64` B). -/
private def sbPolyQSimple : SizedBytes :=
  SizedBytes.ofList <|
    ([ 0x0001000154415246, 1, 2, 6, 0x100, 2, 0x100, 6 ] : List UInt64).flatMap
      fun (w : UInt64) =>
      [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8
      , (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8 ]

private theorem sbPolyQSimple_valid : sbPolyQSimple.Valid :=
  SizedBytes.ofList_valid _
private theorem sbPolyQSimple_magic : fratMagicWord sbPolyQSimple.n = fratMagicPolyQ := by
  t_kernel_rfl

#guard SizedBytes.ofByteArray
  (encodeFratPolyQEq 2 #[(encodePqMon #[(0, 1)], 2)] 6 #[(encodePqMon #[(0, 1)], 6)]) ==
  sbPolyQSimple

/-- Kernel `rfl` check for Mode-1 `PolyQ` denotation over generic `[Field α] [IsCharP α 0]`. -/
theorem denote_polyqSimple_eq {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α)
    (hrun : (fieldProc fieldDefaultWorkBytes).post
      (sizedInputs #[sbPolyQSimple, SizedBytes.ofList []]) ⟨1#64, #[]⟩) :
    ((2 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) * (NatCast.natCast 2 : α)⁻¹ =
      ((6 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) * (NatCast.natCast 6 : α)⁻¹ := by
  have hL : denotePolyQLhsK ctx sbPolyQSimple.n =
      ((2 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) *
        (NatCast.natCast 2 : α)⁻¹ := by t_kernel_rfl
  have hR : denotePolyQRhsK ctx sbPolyQSimple.len sbPolyQSimple.n =
      ((6 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) *
        (NatCast.natCast 6 : α)⁻¹ := by t_kernel_rfl
  rw [← hL, ← hR]
  exact field_polyq_eq_sound sbPolyQSimple_valid sbPolyQSimple_magic hrun ctx

/-- Pure `FastInterp` (`Pack64`) counterpart for Mode-1 `PolyQ`. -/
theorem fastinterp_polyqSimple_eq {P : FastInterp.Prog}
    (hc : FastInterp.compile fieldModule = .ok P)
    (hFit : sbPolyQSimple.toByteArray.size + ByteArray.empty.size +
      fieldDefaultWorkBytes < USize.size)
    (hrc : FastInterp.runFastInterpPackedRc (fieldVerified6 hc) (fieldVerified6 hc).pack64
      sbPolyQSimple.toByteArray ByteArray.empty fieldDefaultWorkBytes trivial hFit = 1)
    {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
    (ctx : Lean.Grind.CommRing.Context α) :
    ((2 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) * (NatCast.natCast 2 : α)⁻¹ =
      ((6 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) * (NatCast.natCast 6 : α)⁻¹ := by
  have hL : denotePolyQLhsK ctx sbPolyQSimple.n =
      ((2 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) *
        (NatCast.natCast 2 : α)⁻¹ := by t_kernel_rfl
  have hR : denotePolyQRhsK ctx sbPolyQSimple.len sbPolyQSimple.n =
      ((6 : Int) • (ctx.get 0 * 1) + IntCast.intCast (0 : Int)) *
        (NatCast.natCast 6 : α)⁻¹ := by t_kernel_rfl
  rw [← hL, ← hR]
  exact field_fastinterp_polyq_sound hc (fieldVerified6 hc).pack64 sbPolyQSimple
    ByteArray.empty fieldDefaultWorkBytes sbPolyQSimple_valid sbPolyQSimple_magic hFit hrc ctx

/-! ## 4. `<= std3` Axiom & TCB Audits -/

#assert_std3 denoteRpn_eq_of_valid
#assert_std3 denotePolyQ_eq_of_valid
#assert_std3 fieldModule_fns_wf
#assert_std3 fieldModule_checkAcyclic
#assert_std3 fieldModule_ok
#assert_std3 fieldUnit
#assert_std3 fieldInterpReal
#assert_std3 field_callSpec
#assert_std3 fieldProc
#assert_std3 field_rat_eq_sound
#assert_std3 field_polyq_eq_sound
#assert_std3 field_polyq_ofNat_sound
#assert_std3 fieldSpec6At
#assert_std3 denote_i64Simple_eq
#assert_std3 denote_polyqSimple_eq

open Lean Meta in
run_meta do
  for thm in [``fieldVerified6, ``field_fastinterp_sound, ``field_fastinterp_rpn_sound,
      ``field_fastinterp_polyq_sound, ``fastinterp_i64Simple_eq,
      ``fastinterp_polyqSimple_eq] do
    for ax in ← collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbeTest.T.GrindFieldTest
