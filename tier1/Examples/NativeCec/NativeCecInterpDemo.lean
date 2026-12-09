/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbeAttest
public import Tier1.Host.None
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.CecProc
meta import Tier1.Host.None

/-!
# Verified `.interp` Fallback Demo for Combinational CEC (`NativeCecInterpDemo`)

Fast (`<= 5s`) machine-free `.interp` showcase for `LEANQBE_NATIVE_HOST=none` and unsupported
platforms where `CecHost` (`host/none/CecHost.lean`) registers zero `@[native_realization]`:
1. Verifies the `attest` registry & `Std3Guard` contract (`findInterpRealization?` returns
   `cecInterpRealization`, `loadedImages == 0` under `host/none`, and `cecInterpRealization` +
   `cecProc` pass `Std3Guard.ensureStd3ClosedOfType`).
2. Executes the `520`-function `cecInterpRealization` (`decodeFlatModule` + `interpFlatCallBA`)
   directly on real combinational circuits (`2:1` mux, `2-bit` ripple vs CLA adder, `4-bit` buggy
   adder `CEX_PI` counterexample, and malformed payload rejection).
-/

set_option autoImplicit false

namespace NativeCecInterpDemo

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Native.CecProc

private def aigPi (idx0 : Nat) : UInt32 :=
  UInt32.ofNat (2 * (idx0 + 1))

private def aigNeg (l : UInt32) : UInt32 :=
  l ^^^ 1

private def aigMkAnd (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let lit := UInt32.ofNat (2 * (g.A + 1 + g.nodes.size))
  ({ g with nodes := g.nodes.push (a, b) }, lit)

private def aigOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, n) := aigMkAnd g (aigNeg a) (aigNeg b)
  (g1, aigNeg n)

private def aigXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, c0) := aigMkAnd g a (aigNeg b)
  let (g2, c1) := aigMkAnd g1 (aigNeg a) b
  aigOr g2 c0 c1

private def addFA (g : Aig) (a b cin : UInt32) : Aig × UInt32 × UInt32 :=
  let (g, axb) := aigXor g a b
  let (g, sum) := aigXor g axb cin
  let (g, ab) := aigMkAnd g a b
  let (g, caxb) := aigMkAnd g cin axb
  let (g, cout) := aigOr g ab caxb
  (g, sum, cout)

private def muxAndOr : Aig × List UInt32 :=
  let (g, t1) := aigMkAnd { A := 3, nodes := #[] } (aigPi 0) (aigPi 1)
  let (g, t0) := aigMkAnd g (aigNeg (aigPi 0)) (aigPi 2)
  let (g, r) := aigOr g t1 t0
  (g, [r])

private def muxXor : Aig × List UInt32 :=
  let (g, d) := aigXor { A := 3, nodes := #[] } (aigPi 1) (aigPi 2)
  let (g, sd) := aigMkAnd g (aigPi 0) d
  let (g, r) := aigXor g (aigPi 2) sd
  (g, [r])

private def adder2Ripple : Aig × List UInt32 :=
  let (g, s0, c1) := addFA { A := 5, nodes := #[] } (aigPi 0) (aigPi 2) (aigPi 4)
  let (g, s1, c2) := addFA g (aigPi 1) (aigPi 3) c1
  (g, [s0, s1, c2])

private def adder2Cla : Aig × List UInt32 :=
  let g0 : Aig := { A := 5, nodes := #[] }
  let cin := aigPi 4
  let (g, p0) := aigOr g0 (aigPi 0) (aigPi 2)
  let (g, g0b) := aigMkAnd g (aigPi 0) (aigPi 2)
  let (g, p1) := aigOr g (aigPi 1) (aigPi 3)
  let (g, g1b) := aigMkAnd g (aigPi 1) (aigPi 3)
  let (g, p0c) := aigMkAnd g p0 cin
  let (g, c1) := aigOr g g0b p0c
  let (g, p1g0) := aigMkAnd g p1 g0b
  let (g, p1p0) := aigMkAnd g p1 p0
  let (g, p10c) := aigMkAnd g p1p0 cin
  let (g, t2) := aigOr g g1b p1g0
  let (g, c2) := aigOr g t2 p10c
  let (g, b0c) := aigXor g (aigPi 2) cin
  let (g, s0) := aigXor g (aigPi 0) b0c
  let (g, b1c) := aigXor g (aigPi 3) c1
  let (g, s1) := aigXor g (aigPi 1) b1c
  (g, [s0, s1, c2])

private def adder2Buggy : Aig × List UInt32 :=
  let (g, s0, c1) := addFA { A := 5, nodes := #[] } (aigPi 0) (aigPi 2) (aigPi 4)
  let (g, s1) := aigXor g (aigPi 1) (aigPi 3)
  let (g, _, c2) := addFA g (aigPi 1) (aigPi 3) c1
  (g, [s0, s1, c2])

meta def runInterpPair (fm : FlatModule) (label : String) (workCap : Nat)
    (c0 c1 : Aig × List UInt32) (hints : List UInt8) (wantRc : UInt64) : IO Unit := do
  let prob := encodeCecProbOf (combMiterProb c0.1 c0.2 c1.1 c1.2)
  let inputs := inputsToByteArrays #[prob, hints]
  match interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) inputs 2000000 with
  | .ok rc outs =>
    unless rc == wantRc && outs.isEmpty do
      throw <| IO.userError s!"{label}: expected rc={wantRc} outs=[], got rc={rc}"
  | .outOfFuel => throw <| IO.userError s!"{label}: interpFlatCallBA outOfFuel"
  | .ub => throw <| IO.userError s!"{label}: interpFlatCallBA hit UB"
  | .badAbi => throw <| IO.userError s!"{label}: interpFlatCallBA returned badAbi"

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let env := (← getEnv).setExporting false
  let procE := Lean.mkApp (Lean.mkConst ``cecProc) (Lean.mkNatLit cecWorkCapDefault)
  ensureStd3ClosedOfType procE (Lean.mkConst ``NativeProc)
  ensureStd3ClosedOfType (Lean.mkConst ``cecInterpRealization)
    (Lean.mkApp (Lean.mkConst ``InterpRealization) (Lean.mkConst ``cecUnit))
  let ir? := findInterpRealization? env ``cecUnit
  unless ir? == some ``cecInterpRealization do
    throwError "expected cecInterpRealization in registry, got {ir?}"
  let imgs ← LeanQbe.Attest.loadedImages
  unless imgs == 0 do
    throwError "expected loadedImages=0 in interp demo, got {imgs}"
  let some fm := decodeFlatModule cecInterpRealization.flatNat
    | throwError "decodeFlatModule cecInterpRealization.flatNat failed"
  unless fm.fns.size == 520 do
    throwError "expected 520 functions in cecUnit FlatModule, got {fm.fns.size}"
  runInterpPair fm "2:1 Mux (AND-OR vs XOR)" cecWorkCapKitten muxAndOr muxXor [] 20
  runInterpPair fm "2-bit Adder (Ripple vs CLA)" cecWorkCapKitten adder2Ripple adder2Cla [] 20
  runInterpPair fm "2-bit Buggy Adder (CEX_PI)" cecWorkCapDefault
    adder2Ripple adder2Buggy (encodeCecHints [.cexPi #[0x07]]) 10
  let badInputs := inputsToByteArrays #[[0, 1, 2, 3], []]
  match interpFlatCallBA fm "cec_check_bytes" (cecAbi cecWorkCapSmoke) badInputs 200000 with
  | .ok 0 outs =>
    unless outs.isEmpty do throwError "expected empty outs on reject"
  | .ok rc _ => throwError "expected safe reject rc=0, got rc={rc}"
  | .outOfFuel => throwError "expected safe reject rc=0, got outOfFuel"
  | .ub => throwError "expected safe reject rc=0, got ub"
  | .badAbi => throwError "expected safe reject rc=0, got badAbi"
  IO.println s!"NativeCecInterpDemo OK: loadedImages={imgs}, 520-fn .interp PASS"

end NativeCecInterpDemo
