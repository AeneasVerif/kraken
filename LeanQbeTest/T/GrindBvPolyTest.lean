/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.PrintC

/-!
# Closed x86-64 Realization, Soundness, UBSan, & Benchmarks for `GrindCheckers.BvPoly`

Verifies end-to-end (`<= std3`, `0` sorry, `0` warnings):
1. **Closed host-free x86-64 `Realization`**: `bvPolyCert`, `bvPolyImg`,
   `@[native_realization] bvPolyReal : Realization byteSem bvPolyUnit`, `bvPoly_x64_eq_sound`,
   `bvPoly_x64_unsat_sound`, `bvPoly_x64_consistent`, `bvPoly_x64_exists_returns`, `#assert_std3`.
2. **All 4 modular widths `w ∈ {8, 16, 32, 64}`**: wraparound identities `(x + 2^(w-1))^2 = x^2`,
   nilpotent `ZMod (2^w)` Nullstellensatz refutations `2*x - 1 = 0 ⊢ False`, odd Gröbner chains
   via `m⁻¹ mod 2^w`, non-linear ideal membership, Brahmagupta-Fibonacci (4 vars), Euler 4-square
   (8 vars), and Degen 8-square (16 vars, 576 terms).
3. **Multi-engine parity + `probeExec` + `PrintC` strict UBSan/ASan**:
   checks `FastInterp Pack64`, `InterpVM` (`runExec .interpOnly`), `bvPolyProbeBA` (`probeExec`
   scratch state readback `(acc_len, ppos)`), and `PrintC` C99 compiled with `clang -O2
   -fsanitize=undefined,address -fno-sanitize-recover=all`.
4. **End-to-end speedup benchmark** vs Lean `grind` on non-linear `BitVec 64` ring identities.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindBvPolyTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed Host-Free x86-64 Realization (`bvPolyReal`) -/

open scoped LeanQbe.T in
linked_seg_cert! bvPolyCert
  x64Target x64Layout x64LegalTarget x64LabelClean bvPolyUnit.mod (hints := live) (chunkSize := 4)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image bvPolyImg := bvPolyCert.code exports ["bvpoly_check_bytes"]

private theorem bvPoly_abiClean : abiClean bvPolyCert.code = true := by
  t_kernel_rfl

private theorem bvPoly_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bvPolyImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bvPolyImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck bvPolyImg.check base).prog = true
  rw [(checkImage_loaded bvPolyImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def bvPolyRealRaw : Realization byteSem bvPolyUnit :=
  realizeLinked bvPolyUnit bvPolyCert (by decide)
    bvPolyImg ["bvpoly_check_bytes"] (ImageOk.of_checkValidNat bvPolyImg.valid)
    bvPolyImg.hostOf bvPolyImg.loaded bvPoly_abiClean bvPoly_noBareRelLabel

private theorem bvPolyReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["bvpoly_check_bytes"] : List Sym) →
      QbeCallSpec bvPolyUnit fn abi dom post → bvPolyImg.Spec byteSem dom fn abi post :=
  bvPolyRealRaw.lift

/-- Closed host-free x86-64 realization of `bvPolyUnit` (`0` build hypotheses, `<= std3`,
registered for automatic `LeanQbe.Attest.runExec` `.nativeOnly`/`.auto` discovery). -/
@[native_realization] noncomputable def bvPolyReal : Realization byteSem bvPolyUnit :=
  Realization.mk bvPolyImg ["bvpoly_check_bytes"] bvPolyReal_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bvpoly_check_bytes`. -/
theorem bvPoly_x64_spec (workLen : Nat := 65536) :
    bvPolyImg.Spec byteSem (bvPolyDom workLen) "bvpoly_check_bytes" (bvPolyAbi workLen)
      bvPolyPost :=
  bvPolyReal.lift List.mem_cons_self (bvPoly_callSpec workLen)

/-- **Top-level x86-64 Realization Mode-0 Equality / Ideal-Membership Soundness (`<= std3`)**. -/
theorem bvPoly_x64_eq_sound {workLen : Nat} {ins : Array (List UInt8)}
    {ws : List (BitVec 64)} {p : BvPolyProb} {obs : NativeObs}
    (hdom : bvPolyDom workLen ins = true)
    (hret : bvPolyReal.image.Returns byteSem "bvpoly_check_bytes" (bvPolyAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    evalSop env p.lhsProds = evalSop env p.rhsProds :=
  bvPoly_returns_eq_sound
    (bvPolyReal.returns (P := bvPolyProc workLen) List.mem_cons_self hdom hret)
    hrc h0 hbytes hparse hmode env hhyps

/-- **Top-level x86-64 Realization Mode-1 Nullstellensatz Soundness (`<= std3`)**. -/
theorem bvPoly_x64_unsat_sound {workLen : Nat} {ins : Array (List UInt8)}
    {ws : List (BitVec 64)} {p : BvPolyProb} {obs : NativeObs}
    (hdom : bvPolyDom workLen ins = true)
    (hret : bvPolyReal.image.Returns byteSem "bvpoly_check_bytes" (bvPolyAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (h0 : 0 < ins.size)
    (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    False :=
  bvPoly_returns_unsat_sound
    (bvPolyReal.returns (P := bvPolyProc workLen) List.mem_cons_self hdom hret)
    hrc h0 hbytes hparse hmode env hhyps

/-- Consistency: no contract of `bvpoly_check_bytes` is vacuous. -/
theorem bvPoly_x64_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec bvPolyUnit "bvpoly_check_bytes" (bvPolyAbi workLen) (bvPolyDom workLen)
      (fun _ _ => False) :=
  bvPolyReal.consistent (P := bvPolyProc workLen) (ins := #[ [], [] ])
    List.mem_cons_self (bvPolyDom_empty hw)

/-- Totality: every valid `workLen` has an x86-64 `byteSem` run satisfying `bvPolyPost`. -/
theorem bvPoly_x64_exists_returns {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, bvPolyImg.Returns byteSem "bvpoly_check_bytes" (bvPolyAbi workLen) #[ [], [] ] obs ∧
      (bvPolyProc workLen).Returns #[ [], [] ] obs ∧ bvPolyPost #[ [], [] ] obs :=
  bvPolyReal.exists_returns (P := bvPolyProc workLen) List.mem_cons_self (bvPolyDom_empty hw)

/-! ## 2. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bvPolyReal
#assert_std3 bvPoly_x64_spec
#assert_std3 bvPoly_x64_eq_sound
#assert_std3 bvPoly_x64_unsat_sound
#assert_std3 bvPoly_x64_consistent
#assert_std3 bvPoly_x64_exists_returns

/-! ## 3. Problem Builders Across `BitVec 8 / 16 / 32 / 64` -/

/-- `(x0 + 2^(w-1))^2 = x0^2` over `BitVec w` (modular wraparound identity). -/
private def mkWrapSquareProb (w : Nat) : BvPolyProb :=
  let half : Int := Int.ofNat (2 ^ (w - 1))
  let xp := [mkTerm 1 [(0, 1)], mkTerm half []]
  let x := [mkTerm 1 [(0, 1)]]
  ⟨w, 0, [(xp, xp)], [(x, x)], []⟩

/-- Problem statement for `2 * x0 - 1 = 0 ⊢ False` in `ZMod (2^w)` (kernel-reducible). -/
private def mkNilpotentProb (w : Nat) : BvPolyProb :=
  ⟨w, 1, [], [], [[mkTerm 2 [(0, 1)], mkTerm (-1) []]]⟩

/-- `2 * x0 - 1 = 0 ⊢ False` in `ZMod (2^w)` with Nullstellensatz cofactor
`q_0 = -∑_{k=0}^{w-1} (2 * x0)^k` so `q_0 * (2*x0 - 1) = 1 - (2*x0)^w ≡ 1 (mod 2^w)`. -/
private def mkNilpotentUnsat (w : Nat) : BvPolyProb × List (List BvTerm) := Id.run do
  let mut q : List BvTerm := []
  let mut p2 : UInt64 := 1
  for k in [0:w] do
    let negCoeff : BitVec 64 := 0#64 - p2.toBitVec
    let (m0, m1) := mkMonom (if k == 0 then [] else [(0, k)])
    q := q ++ [⟨negCoeff, m0, m1⟩]
    p2 := p2 * 2
  return (mkNilpotentProb w, [q])

/-- Non-linear ideal membership over `BitVec w`:
`x0^2 - x1 = 0`, `x1^2 - x2 = 0` ⊢ `x0^4 = x2` with cofactors `q_0 = x0^2 + x1`, `q_1 = 1`. -/
private def mkIdealQuadProb (w : Nat) : BvPolyProb × List (List BvTerm) :=
  let h0 := [mkTerm 1 [(0, 2)], mkTerm (-1) [(1, 1)]]
  let h1 := [mkTerm 1 [(1, 2)], mkTerm (-1) [(2, 1)]]
  let lhs := [([mkTerm 1 [(0, 2)]], [mkTerm 1 [(0, 2)]])]
  let rhs := [([mkTerm 1 []], [mkTerm 1 [(2, 1)]])]
  let q0 := [mkTerm 1 [(0, 2)], mkTerm 1 [(1, 1)]]
  let q1 := [mkTerm 1 []]
  (⟨w, 0, lhs, rhs, [h0, h1]⟩, [q0, q1])

/-- Odd-length Gröbner ideal chain in `BitVec 64`:
`x_i*(x_i+1) - x_{i+1}*(x_{i+1}+1) - 1 = 0` (`i < m`), `x_0*(x_0+1) - x_m*(x_m+1) = 0` (`m` odd,
`m ≤ 15`). Uses Newton-Hensel modular inverse `m⁻¹ mod 2^64` so `1 = m⁻¹ * (h_end - ∑ h_i)`. -/
private def invOdd64 (a : UInt64) : UInt64 := Id.run do
  let mut x : UInt64 := 1
  for _ in [0:6] do
    x := x * (2 - a * x)
  return x

private def mkGroebnerChainUnsat (m : Nat) (w : Nat := 64) :
    BvPolyProb × List (List BvTerm) := Id.run do
  let mut hyps : List (List BvTerm) := []
  let invM : BitVec 64 := (invOdd64 (UInt64.ofNat m)).toBitVec
  let negInvM : BitVec 64 := 0#64 - invM
  let mut qs : List (List BvTerm) := []
  for i in [0:m] do
    -- x_i^2 + x_i - x_{i+1}^2 - x_{i+1} - 1 = 0
    hyps := hyps ++ [[
      mkTerm 1 [(i, 2)], mkTerm 1 [(i, 1)],
      mkTerm (-1) [(i + 1, 2)], mkTerm (-1) [(i + 1, 1)],
      mkTerm (-1) []
    ]]
    qs := qs ++ [[⟨negInvM, 0#64, 0#64⟩]]
  -- h_end: x_0^2 + x_0 - x_m^2 - x_m = 0
  hyps := hyps ++ [[
    mkTerm 1 [(0, 2)], mkTerm 1 [(0, 1)],
    mkTerm (-1) [(m, 2)], mkTerm (-1) [(m, 1)]
  ]]
  qs := qs ++ [[⟨invM, 0#64, 0#64⟩]]
  return (⟨w, 1, [], [], hyps⟩, qs)

/-- Brahmagupta-Fibonacci 2-square identity (4 vars, degree 4) over `BitVec w`. -/
private def mkBrahmaguptaProb (w : Nat := 64) : BvPolyProb :=
  let sumX := [mkTerm 1 [(0, 2)], mkTerm 1 [(1, 2)]]
  let sumY := [mkTerm 1 [(2, 2)], mkTerm 1 [(3, 2)]]
  let z0 := [mkTerm 1 [(0, 1), (2, 1)], mkTerm (-1) [(1, 1), (3, 1)]]
  let z1 := [mkTerm 1 [(0, 1), (3, 1)], mkTerm 1 [(1, 1), (2, 1)]]
  ⟨w, 0, [(sumX, sumY)], [(z0, z0), (z1, z1)], []⟩

/-- Euler's 4-square identity (8 vars: `x0..x3, y0..y3`, degree 4, 80 terms) over `BitVec w`. -/
private def mkEuler4Prob (w : Nat := 64) : BvPolyProb :=
  let sumX := [mkTerm 1 [(0, 2)], mkTerm 1 [(1, 2)], mkTerm 1 [(2, 2)], mkTerm 1 [(3, 2)]]
  let sumY := [mkTerm 1 [(4, 2)], mkTerm 1 [(5, 2)], mkTerm 1 [(6, 2)], mkTerm 1 [(7, 2)]]
  let z0 := [mkTerm 1 [(0, 1), (4, 1)], mkTerm (-1) [(1, 1), (5, 1)],
             mkTerm (-1) [(2, 1), (6, 1)], mkTerm (-1) [(3, 1), (7, 1)]]
  let z1 := [mkTerm 1 [(0, 1), (5, 1)], mkTerm 1 [(1, 1), (4, 1)],
             mkTerm 1 [(2, 1), (7, 1)], mkTerm (-1) [(3, 1), (6, 1)]]
  let z2 := [mkTerm 1 [(0, 1), (6, 1)], mkTerm (-1) [(1, 1), (7, 1)],
             mkTerm 1 [(2, 1), (4, 1)], mkTerm 1 [(3, 1), (5, 1)]]
  let z3 := [mkTerm 1 [(0, 1), (7, 1)], mkTerm 1 [(1, 1), (6, 1)],
             mkTerm (-1) [(2, 1), (5, 1)], mkTerm 1 [(3, 1), (4, 1)]]
  ⟨w, 0, [(sumX, sumY)], [(z0, z0), (z1, z1), (z2, z2), (z3, z3)], []⟩

/-- Degen's 8-square identity (16 vars: `x0..x7, y0..y7`, degree 4, 576 terms) over `BitVec w`! -/
private def mkDegen8Prob (w : Nat := 64) : BvPolyProb :=
  let sumX := (List.range 8).map fun i => mkTerm 1 [(i, 2)]
  let sumY := (List.range 8).map fun i => mkTerm 1 [(8 + i, 2)]
  let lin (pairs : List (Int × Nat × Nat)) : List BvTerm :=
    pairs.map fun (s, a, b) => mkTerm s [(a, 1), (8 + b, 1)]
  let z0 := lin [(1,0,0), (-1,1,1), (-1,2,2), (-1,3,3), (-1,4,4), (-1,5,5), (-1,6,6), (-1,7,7)]
  let z1 := lin [(1,0,1), (1,1,0), (1,2,3), (-1,3,2), (1,4,5), (-1,5,4), (-1,6,7), (1,7,6)]
  let z2 := lin [(1,0,2), (-1,1,3), (1,2,0), (1,3,1), (1,4,6), (1,5,7), (-1,6,4), (-1,7,5)]
  let z3 := lin [(1,0,3), (1,1,2), (-1,2,1), (1,3,0), (1,4,7), (-1,5,6), (1,6,5), (-1,7,4)]
  let z4 := lin [(1,0,4), (-1,1,5), (-1,2,6), (-1,3,7), (1,4,0), (1,5,1), (1,6,2), (1,7,3)]
  let z5 := lin [(1,0,5), (1,1,4), (-1,2,7), (1,3,6), (-1,4,1), (1,5,0), (-1,6,3), (1,7,2)]
  let z6 := lin [(1,0,6), (1,1,7), (1,2,4), (-1,3,5), (-1,4,2), (1,5,3), (1,6,0), (-1,7,1)]
  let z7 := lin [(1,0,7), (-1,1,6), (1,2,5), (1,3,4), (-1,4,3), (-1,5,2), (1,6,1), (1,7,0)]
  ⟨w, 0, [(sumX, sumY)],
    [(z0, z0), (z1, z1), (z2, z2), (z3, z3), (z4, z4), (z5, z5), (z6, z6), (z7, z7)], []⟩

/-- Multi-variable product expansion `(∑_{i=0}^{k-1} (x_i + i+1)) * (∑ (x_{k-1-i} + i+2))`. -/
private def mkProductCommProb (k : Nat) (w : Nat := 64) : BvPolyProb := Id.run do
  let mut p : List BvTerm := []
  let mut q : List BvTerm := []
  let mut c1 : Int := 0
  let mut c2 : Int := 0
  for i in [0:k] do
    p := p ++ [mkTerm 1 [(i, 1)]]
    q := q ++ [mkTerm 1 [(k - 1 - i, 1)]]
    c1 := c1 + Int.ofNat (i + 1)
    c2 := c2 + Int.ofNat (i + 2)
  p := p ++ [mkTerm c1 []]
  q := q ++ [mkTerm c2 []]
  return ⟨w, 0, [(p, q)], [(q, p)], []⟩

/-! ## 4. Kernel-Checked Open-Term Soundness Examples (`<= std3`) -/

/-- Open-term `BitVec 8` wraparound proof from a verified `bvPolyReal` x86-64 return:
`∀ x : BitVec 8, (x + 128#8) * (x + 128#8) = x * x`. -/
theorem x64_wrap8_open_sound (x : BitVec 8)
    {obs : NativeObs}
    (hdom : bvPolyDom 4096 #[bytesOf (t := i64) (encodeProbWords (mkWrapSquareProb 8)), []] = true)
    (hret : bvPolyReal.image.Returns byteSem "bvpoly_check_bytes" (bvPolyAbi 4096)
      #[bytesOf (t := i64) (encodeProbWords (mkWrapSquareProb 8)), []] obs)
    (hrc : obs.rc = 1#64) :
    (x + 128#8) * (x + 128#8) = x * x := by
  have hparse : parseProbWords (encodeProbWords (mkWrapSquareProb 8)) =
      some (mkWrapSquareProb 8) := rfl
  have heq := bvPoly_x64_eq_sound hdom hret hrc (by decide) rfl hparse rfl
    (fun _ => x) (fun _ hm => by cases hm)
  have h1 : evalSop (fun _ => x) (mkWrapSquareProb 8).lhsProds = (x + 128#8) * (x + 128#8) := by
    change ((1#8 * (x * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) +
      (128#8 * (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) + 0#8)) *
      (1#8 * (x * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) +
      (128#8 * (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) + 0#8))) + 0#8 = _
    simp only [BitVec.mul_one, BitVec.one_mul, BitVec.add_zero]
  have h2 : evalSop (fun _ => x) (mkWrapSquareProb 8).rhsProds = x * x := by
    change ((1#8 * (x * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) + 0#8) *
      (1#8 * (x * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 *
        (1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8 * 1#8)) + 0#8)) + 0#8 = _
    simp only [BitVec.mul_one, BitVec.one_mul, BitVec.add_zero]
  rw [← h1, ← h2]
  exact heq

/-- Open-term `BitVec 16` nilpotent Nullstellensatz refutation from a verified `bvPolyReal` run:
`∀ x : BitVec 16, 2#16 * x + (-1#16) = 0#16 → False`. -/
theorem x64_nilpotent16_open_sound (x : BitVec 16)
    (hx : 2#16 * x + (-1#16) = 0#16) {obs : NativeObs}
    (hdom : bvPolyDom 4096 #[bytesOf (t := i64) (encodeProbWords (mkNilpotentProb 16)),
      bytesOf (t := i64) (encodeCertWords (mkNilpotentUnsat 16).2)] = true)
    (hret : bvPolyReal.image.Returns byteSem "bvpoly_check_bytes" (bvPolyAbi 4096)
      #[bytesOf (t := i64) (encodeProbWords (mkNilpotentProb 16)),
        bytesOf (t := i64) (encodeCertWords (mkNilpotentUnsat 16).2)] obs)
    (hrc : obs.rc = 1#64) : False := by
  have hparse : parseProbWords (encodeProbWords (mkNilpotentProb 16)) =
      some (mkNilpotentProb 16) := rfl
  refine bvPoly_x64_unsat_sound hdom hret hrc (by decide) rfl hparse rfl (fun _ => x) ?_
  intro h hm
  simp only [mkNilpotentProb, List.mem_singleton] at hm
  subst hm
  change 2#16 * (x * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 *
      (1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16)) +
    ((-1#16) * (1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 *
      (1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16 * 1#16)) + 0#16) = 0#16
  simp only [BitVec.mul_one, BitVec.add_zero]
  exact hx

#assert_std3 x64_wrap8_open_sound
#assert_std3 x64_nilpotent16_open_sound

/-! ## 5. End-to-End `FastInterp`, `InterpVM`, `probeExec`, `PrintC` UBSan, & `grind` Benchmark -/

meta section

private def runBvPolyFi (probBA certBA : ByteArray) (workLen : Nat := 65536) :
    Lean.MetaM (UInt64 × Nat) := do
  match hC : FastInterp.compile bvpoly_module with
  | .error e => throwError "FastInterp.compile bvpoly_module failed: {repr e}"
  | .ok _ =>
    let V := bvPolyVerified6 hC
    let pp := V.pack64
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
        workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        let t0 ← IO.monoNanosNow
        let rc := runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
        let t1 ← IO.monoNanosNow
        return (rc, t1 - t0)
      else
        throwError "buffer size exceeds USize.size"
    else
      throwError "BvPolyFiPre violated"

private def runBvPolyInterp (probBA certBA : ByteArray) (workLen : Nat := 65536) :
    Lean.MetaM (UInt64 × Nat) := do
  let t0 ← IO.monoNanosNow
  let res := bvPolyInterpCallBA workLen probBA certBA
  let t1 ← IO.monoNanosNow
  match res with
  | .ok rc _ => return (rc, t1 - t0)
  | .outOfFuel => throwError "bvPolyInterpCallBA ran out of fuel"
  | .ub => throwError "bvPolyInterpCallBA: ub"
  | .badAbi => throwError "bvPolyInterpCallBA: badAbi"

private def assertRc (label : String) (got expected : UInt64) : Lean.MetaM Unit := do
  unless got == expected do
    throwError "BvPoly test '{label}' failed: got rc={got}, expected rc={expected}"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def ubsanDriverC : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <time.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t bv_bvpoly_check_bytes(uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t,uint64_t);\n" ++
  "static uint8_t *read_bin(const char *path, size_t *out_len) {\n" ++
  "  FILE *f = fopen(path, \"rb\");\n" ++
  "  if (!f) { perror(path); exit(2); }\n" ++
  "  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);\n" ++
  "  uint8_t *buf = (uint8_t *)calloc((size_t)(n > 0 ? n : 1), 1);\n" ++
  "  if (n > 0 && fread(buf, 1, (size_t)n, f) != (size_t)n) { exit(3); }\n" ++
  "  fclose(f); *out_len = (size_t)n; return buf;\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 5) return 1;\n" ++
  "  size_t plen = 0, clen = 0;\n" ++
  "  uint8_t *prob = read_bin(argv[1], &plen);\n" ++
  "  uint8_t *cert = read_bin(argv[2], &clen);\n" ++
  "  size_t wlen = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  int reps = atoi(argv[4]);\n" ++
  "  uint8_t *work = (uint8_t *)calloc(wlen, 1);\n" ++
  "  uint64_t rc = 0;\n" ++
  "  struct timespec t0, t1;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t0);\n" ++
  "  for (int i = 0; i < reps; ++i) {\n" ++
  "    rc = bv_bvpoly_check_bytes((uint64_t)(uintptr_t)prob, (uint64_t)plen,\n" ++
  "      (uint64_t)(uintptr_t)cert, (uint64_t)clen,\n" ++
  "      (uint64_t)(uintptr_t)work, (uint64_t)wlen);\n" ++
  "  }\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t1);\n" ++
  "  uint64_t ns = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL +\n" ++
  "                (uint64_t)(t1.tv_nsec - t0.tv_nsec);\n" ++
  "  printf(\"RC=%llu NS_PER_CALL=%llu\\n\", (unsigned long long)rc,\n" ++
  "         (unsigned long long)(ns / (uint64_t)(reps > 0 ? reps : 1)));\n" ++
  "  free(prob); free(cert); free(work);\n" ++
  "  return 0;\n" ++
  "}\n"

/-- Measure Lean's built-in `grind` tactic on a `BitVec` theorem string (elaboration + kernel). -/
private def benchGrindGoalMs (declStr : String) : Lean.Elab.Command.CommandElabM Float := do
  let t0 ← IO.monoNanosNow
  let stx ← match Lean.Parser.runParserCategory (← Lean.getEnv) `command declStr with
    | .ok s => pure s
    | .error e => throwError "parse grind goal failed: {e}"
  Lean.Elab.Command.elabCommand stx
  let t1 ← IO.monoNanosNow
  return Float.ofNat (t1 - t0) / 1000000.0

run_meta do
  let empty := ByteArray.empty

  -- 1. All 4 BitVec widths: wraparound `(x + 2^(w-1))^2 = x^2` + nilpotent Nullstellensatz
  for w in [8, 16, 32, 64] do
    let pWrap := encodeProbBA (mkWrapSquareProb w)
    let (rcFi, _) ← runBvPolyFi pWrap empty 4096
    let (rcVm, _) ← runBvPolyInterp pWrap empty 4096
    assertRc s!"wrap_w{w}_fi" rcFi 1
    assertRc s!"wrap_w{w}_interp" rcVm 1

    let (pNil, qNil) := mkNilpotentUnsat w
    let pNilBA := encodeProbBA pNil
    let qNilBA := encodeCertBA qNil
    let wlNil := bvPolyMinWorkBytes (2 * w + 4)
    let (rcNFi, _) ← runBvPolyFi pNilBA qNilBA wlNil
    let (rcNVm, _) ← runBvPolyInterp pNilBA qNilBA wlNil
    assertRc s!"nilpotent_unsat_w{w}_fi" rcNFi 1
    assertRc s!"nilpotent_unsat_w{w}_interp" rcNVm 1

    -- Perturbed nilpotent certificate must be rejected!
    let badQ := match qNil with
      | (t :: rest) :: qs => ({ t with coeff := t.coeff + 1#64 } :: rest) :: qs
      | other => other
    let (rcNBad, _) ← runBvPolyFi pNilBA (encodeCertBA badQ) wlNil
    assertRc s!"nilpotent_bad_w{w}_reject" rcNBad 0

    -- Non-linear ideal membership x^2=y, y^2=z |- x^4=z
    let (pId, qId) := mkIdealQuadProb w
    let (rcId, _) ← runBvPolyFi (encodeProbBA pId) (encodeCertBA qId) 4096
    assertRc s!"ideal_quad_w{w}_fi" rcId 1

  -- 2. Odd Gröbner chains (m = 3, 7, 15) over BitVec 64 using m⁻¹ mod 2^64
  for m in [3, 7, 15] do
    let (pGr, qGr) := mkGroebnerChainUnsat m 64
    let wl := bvPolyMinWorkBytes (10 * m + 16)
    let (rcGFi, _) ← runBvPolyFi (encodeProbBA pGr) (encodeCertBA qGr) wl
    let (rcGVm, _) ← runBvPolyInterp (encodeProbBA pGr) (encodeCertBA qGr) wl
    assertRc s!"groebner_m{m}_fi" rcGFi 1
    assertRc s!"groebner_m{m}_interp" rcGVm 1

  -- 3. Multi-variable ring identities: Brahmagupta (4v), Euler (8v, 80t), Degen (16v, 576t)
  let pBra := encodeProbBA (mkBrahmaguptaProb 64)
  let pEul := encodeProbBA (mkEuler4Prob 64)
  let pDeg := encodeProbBA (mkDegen8Prob 64)
  assertRc "brahmagupta_64" (← runBvPolyFi pBra empty 4096).1 1
  assertRc "euler4_64" (← runBvPolyFi pEul empty 8192).1 1
  assertRc "degen8_64_fi" (← runBvPolyFi pDeg empty 65536).1 1
  assertRc "degen8_64_interp" (← runBvPolyInterp pDeg empty 65536).1 1

  -- 4. `probeExec` (`bvPolyProbeBA`) dynamic scratch-slice readback test on Euler 4-square
  match bvPolyProbeBA 8192 pEul empty with
  | .ok rc outs =>
    assertRc "probe_euler4_rc" rc 1
    unless outs.size == 1 do
      throwError "probe_euler4: expected 1 probe slice, got {outs.size}"
    match decodeProbeState outs[0]! with
    | some (accLen, ppos) =>
      -- Euler 4-square: 4*4 = 16 LHS terms + 4*(4*4) = 64 RHS terms = 80 accumulated terms
      unless accLen == 80 && ppos.toNat * 8 == pEul.size do
        throwError "probe_euler4 state mismatch: accLen={accLen}, ppos={ppos}"
    | none => throwError "probe_euler4: failed to decode 16-byte state slice"
  | .outOfFuel => throwError "probe_euler4: out of fuel"
  | .ub => throwError "probe_euler4: ub"
  | .badAbi => throwError "probe_euler4: badAbi"

  -- 5. Adversarial fail-closed negative tests
  assertRc "empty_reject" (← runBvPolyFi empty empty 4096).1 0
  assertRc "unaligned_reject" (← runBvPolyFi (ByteArray.mk #[1, 2, 3]) empty 4096).1 0
  assertRc "bad_width_reject" (← runBvPolyFi (encodeProbBA (mkWrapSquareProb 7)) empty 4096).1 0
  assertRc "small_work_reject" (← runBvPolyFi pDeg empty 512).1 0
  -- Perturb one coefficient in Euler 4-square: must reject
  let eulBadProb : BvPolyProb :=
    let e := mkEuler4Prob 64
    { e with lhsProds := [(mkTerm 2 [(0, 2)] :: (e.lhsProds[0]!).1.drop 1, (e.lhsProds[0]!).2)] }
  assertRc "euler4_perturbed_reject" (← runBvPolyFi (encodeProbBA eulBadProb) empty 8192).1 0
  -- Invalid monomial with MSB bit 7 set (`0x80`): must reject
  let badMonomProb : BvPolyProb :=
    ⟨64, 0, [([⟨1#64, 0x80#64, 0#64⟩], [⟨1#64, 0#64, 0#64⟩])],
            [([⟨1#64, 0x80#64, 0#64⟩], [⟨1#64, 0#64, 0#64⟩])], []⟩
  assertRc "msb_overflow_monom_reject" (← runBvPolyFi (encodeProbBA badMonomProb) empty 4096).1 0

  -- 6. `PrintC` C99 + strict UBSan/ASan verification & O3 baseline timing
  let cSrc ← match PrintC.ppModulePrefixed "bv_" bvpoly_module.fns with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppModulePrefixed failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/bvpoly_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "bvpoly_c0.c"
    let drvFile := dir / "bvpoly_drv.c"
    let binUbsan := dir / "bvpoly_ubsan"
    let binO3 := dir / "bvpoly_o3"
    let probEulF := dir / "eul.bin"
    let probDegF := dir / "deg.bin"
    let probNilF := dir / "nil64.bin"
    let certNilF := dir / "nil64_cert.bin"
    let emptyF := dir / "empty.bin"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanDriverC
    IO.FS.writeBinFile probEulF pEul
    IO.FS.writeBinFile probDegF pDeg
    let (pNil64, qNil64) := mkNilpotentUnsat 64
    IO.FS.writeBinFile probNilF (encodeProbBA pNil64)
    IO.FS.writeBinFile certNilF (encodeCertBA qNil64)
    IO.FS.writeBinFile emptyF empty
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=undefined,address",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUbsan.toString]
    let outEulUb ← runCmdChecked binUbsan.toString
      #[probEulF.toString, emptyF.toString, "8192", "10"]
    let outDegUb ← runCmdChecked binUbsan.toString
      #[probDegF.toString, emptyF.toString, "65536", "10"]
    let outNilUb ← runCmdChecked binUbsan.toString
      #[probNilF.toString, certNilF.toString, "16384", "10"]
    unless outEulUb.startsWith "RC=1 " && outDegUb.startsWith "RC=1 " &&
        outNilUb.startsWith "RC=1 " do
      throwError "UBSan mismatch: eul={outEulUb} deg={outDegUb} nil={outNilUb}"
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O3", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binO3.toString]
    let outEulO3 ← runCmdChecked binO3.toString
      #[probEulF.toString, emptyF.toString, "8192", "1000"]
    let outDegO3 ← runCmdChecked binO3.toString
      #[probDegF.toString, emptyF.toString, "65536", "1000"]
    let outNilO3 ← runCmdChecked binO3.toString
      #[probNilF.toString, certNilF.toString, "16384", "1000"]
    let (_, fiEulNs) ← runBvPolyFi pEul empty 8192
    let (_, fiDegNs) ← runBvPolyFi pDeg empty 65536
    let (_, fiNilNs) ← runBvPolyFi (encodeProbBA pNil64) (encodeCertBA qNil64) 16384
    let (_, vmEulNs) ← runBvPolyInterp pEul empty 8192
    let (_, vmDegNs) ← runBvPolyInterp pDeg empty 65536
    IO.println
      s!"[ok] PrintC UBSan+ASan clean: Euler4={outEulUb.trimAscii} Degen8={outDegUb.trimAscii}"
    IO.println
      (s!"[bench] Euler4 (8v,80t): FI={fiEulNs}ns VM={vmEulNs}ns " ++
        s!"O3=({outEulO3.trimAscii})")
    IO.println
      (s!"[bench] Degen8 (16v,576t): FI={fiDegNs}ns VM={vmDegNs}ns " ++
        s!"O3=({outDegO3.trimAscii})")
    IO.println
      s!"[bench] Nil64 (1v,128t): FastInterp={fiNilNs}ns O3=({outNilO3.trimAscii})"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- 7. Head-to-head timing comparison against Lean's built-in `grind` on BitVec 64 identities!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let braGoal :=
    "private theorem _bench_bra (x0 x1 y0 y1 : BitVec 64) : " ++
    "(x0 * x0 + x1 * x1) * (y0 * y0 + y1 * y1) = " ++
    "(x0 * y0 - x1 * y1) * (x0 * y0 - x1 * y1) + " ++
    "(x0 * y1 + x1 * y0) * (x0 * y1 + x1 * y0) := by grind"
  let eulGoal :=
    "private theorem _bench_eul (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) : " ++
    "(x0*x0 + x1*x1 + x2*x2 + x3*x3) * (y0*y0 + y1*y1 + y2*y2 + y3*y3) = " ++
    "(x0*y0 - x1*y1 - x2*y2 - x3*y3)*(x0*y0 - x1*y1 - x2*y2 - x3*y3) + " ++
    "(x0*y1 + x1*y0 + x2*y3 - x3*y2)*(x0*y1 + x1*y0 + x2*y3 - x3*y2) + " ++
    "(x0*y2 - x1*y3 + x2*y0 + x3*y1)*(x0*y2 - x1*y3 + x2*y0 + x3*y1) + " ++
    "(x0*y3 + x1*y2 - x2*y1 + x3*y0)*(x0*y3 + x1*y2 - x2*y1 + x3*y0) := by grind"
  let wrapGoal :=
    "private theorem _bench_wrap (x : BitVec 64) : " ++
    "(x + 9223372036854775808#64) * (x + 9223372036854775808#64) = x * x := by grind"
  let nil8Goal :=
    "private theorem _bench_nil8 (x : BitVec 8) (h : 2#8 * x - 1#8 = 0#8) : False := by grind"
  let tBra ← benchGrindGoalMs braGoal
  let tEul ← benchGrindGoalMs eulGoal
  let tWrap ← benchGrindGoalMs wrapGoal
  let tNil8 ← benchGrindGoalMs nil8Goal
  IO.println
    s!"[bench-grind] Brahmagupta64={tBra}ms Euler4_64={tEul}ms Wrap64={tWrap}ms Nil8={tNil8}ms"

end

end LeanQbeTest.T.GrindBvPolyTest
