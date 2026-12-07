/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Dec
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Notation
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.SolverInstances
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation

/-!
# FastInterp Pack64 Bytecode VM Test & Axiom Audit (`FastInterpPack64Test`)

Exercises and audits all `Pack64` deliverables (`<= std3`, zero `unsafe`, zero kernel unfolding):
1. Live `#guard` `checkPacked` + differential `runFastInterpPackedRc == runFastInterpRc` across
   `lratBytesModule` (`accept=1, reject=0`), `ariscaFiMod` (`2×2` mul `rc=20`), `519`-fn `bvFiModOf`
   (`BCONST false -> 20`), and `collatzFiMod` (`(6,8)->1`, `(27,200)->1`, `(27,50)->0`).
2. Live `#guard` `checkPacked = true` + differential equality on `81`-fn `bignumFiOptMod`
   (`slotAlloc.fuse.pack64`: `self_mul4`, `self_add4`, `self_divmod4_2` + `bn_mul_16`).
3. Live `#guard` `checkPacked = true` + differential equality on `455`-fn `kissatFiOptDualMod`
   (`slotAlloc.fuse.pack64`: `php_4_3 -> 20` and `r3sat_75_320_sat -> 10` with model re-check),
   plus opaque theorem instantiation `kissatOptDual_pack64_sound` (zero kernel unfolding).
4. Negative translation-validator `#guard` tests confirming `checkPacked` rejects corrupted
   opcodes (`> 80`), truncated `words`, and mismatched `fnNames`.
5. Single-line `#print axioms` audit (`<= std3`) across all `Pack64` exported declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpPack64Test

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Native.Collatz

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private def mkPhpDimacs (pigeons holes : Nat) : String := Id.run do
  let nVars := pigeons * holes
  let mut clauses : List String := []
  for p in [:pigeons] do
    let mut lits : List String := []
    for h in [:holes] do
      lits := lits ++ [toString (p * holes + h + 1)]
    clauses := clauses ++ [" ".intercalate lits ++ " 0"]
  for h in [:holes] do
    for p1 in [:pigeons] do
      for p2 in [p1 + 1 : pigeons] do
        let v1 := p1 * holes + h + 1
        let v2 := p2 * holes + h + 1
        clauses := clauses ++ [s!"-{v1} -{v2} 0"]
  s!"p cnf {nVars} {clauses.length}\n" ++ "\n".intercalate clauses ++ "\n"

private def r3sat75_320_sat : String :=
  "p cnf 75 320\n-31 70 17 0\n61 -75 9 0\n-61 -34 71 0\n-61 -70 71 0\n-20 30 -67 0\n" ++
  "-9 21 -6 0\n35 61 50 0\n-55 51 74 0\n-18 -47 -13 0\n28 34 56 0\n39 -54 65 0\n" ++
  "-45 69 -75 0\n44 4 36 0\n21 42 70 0\n-14 -28 -74 0\n-9 62 -12 0\n-53 -20 3 0\n" ++
  "54 16 6 0\n6 49 43 0\n36 -65 -31 0\n1 10 -14 0\n26 -53 -38 0\n-6 44 -41 0\n" ++
  "-49 59 67 0\n-72 -14 65 0\n31 -39 56 0\n-39 71 -44 0\n-75 41 3 0\n-18 -8 43 0\n" ++
  "-46 36 -63 0\n3 -48 -33 0\n-41 -23 47 0\n48 -34 -39 0\n-4 73 -17 0\n-35 31 -42 0\n" ++
  "13 -14 42 0\n-29 -57 22 0\n-28 -73 58 0\n16 -5 -68 0\n-74 24 36 0\n-11 -45 17 0\n" ++
  "35 -60 -45 0\n-54 73 -53 0\n-20 26 1 0\n66 56 72 0\n29 5 59 0\n-67 37 -70 0\n" ++
  "9 -37 -16 0\n5 66 26 0\n-56 -74 7 0\n-16 -22 65 0\n-3 -68 69 0\n-15 44 17 0\n" ++
  "-70 -62 -8 0\n-16 69 -22 0\n17 1 63 0\n-52 -7 35 0\n-68 -67 -55 0\n-1 -8 -17 0\n" ++
  "9 62 -5 0\n-66 -65 -63 0\n10 -45 50 0\n-39 47 -34 0\n55 -16 17 0\n-49 -11 -73 0\n" ++
  "59 70 -49 0\n56 -7 48 0\n-41 -54 -59 0\n69 -35 -10 0\n55 -17 -4 0\n-72 34 -16 0\n" ++
  "68 -49 14 0\n-69 -14 -1 0\n-50 6 -68 0\n-49 23 4 0\n16 -4 15 0\n37 -75 -39 0\n" ++
  "73 -66 -68 0\n71 -13 8 0\n-73 24 -10 0\n-32 -59 51 0\n-51 45 -72 0\n49 65 -31 0\n" ++
  "21 54 73 0\n67 -62 20 0\n-20 21 -13 0\n-67 -57 24 0\n26 -19 75 0\n30 69 38 0\n" ++
  "53 -75 -35 0\n3 -35 -62 0\n-23 -73 -47 0\n19 54 -62 0\n-60 -75 72 0\n-10 52 -6 0\n" ++
  "31 -9 -28 0\n-25 34 18 0\n5 -33 -22 0\n24 55 -12 0\n16 12 -34 0\n5 46 58 0\n" ++
  "-44 -1 -4 0\n-49 63 10 0\n63 -51 -17 0\n-36 -10 56 0\n68 33 13 0\n48 58 38 0\n" ++
  "34 14 44 0\n68 -15 -64 0\n38 73 24 0\n20 23 48 0\n59 16 -14 0\n-43 54 -72 0\n" ++
  "59 -62 40 0\n9 14 24 0\n-74 -51 -46 0\n-50 -7 18 0\n-35 32 -66 0\n52 58 -70 0\n" ++
  "-46 -64 15 0\n13 15 73 0\n15 -24 25 0\n51 -17 19 0\n-25 70 -68 0\n26 -33 -48 0\n" ++
  "-57 53 50 0\n75 40 64 0\n39 -62 4 0\n-1 -14 30 0\n59 26 -25 0\n-5 65 -57 0\n" ++
  "20 -18 60 0\n7 -4 47 0\n-10 64 -69 0\n42 43 -45 0\n11 5 -44 0\n9 26 -56 0\n" ++
  "63 -41 -14 0\n-10 -26 -21 0\n-9 69 -55 0\n-39 3 60 0\n-52 57 -24 0\n-33 47 -48 0\n" ++
  "52 -29 -1 0\n48 -19 -59 0\n27 -3 22 0\n-22 4 -18 0\n-57 63 -24 0\n-52 -58 41 0\n" ++
  "-7 -31 -52 0\n-4 -29 -31 0\n25 -22 -43 0\n-16 7 38 0\n-60 39 -63 0\n-4 -44 -45 0\n" ++
  "-56 -12 1 0\n12 -3 -22 0\n7 -25 -66 0\n62 44 -45 0\n-49 40 -51 0\n24 -53 15 0\n" ++
  "-43 69 52 0\n50 -71 -46 0\n-54 57 30 0\n62 -45 35 0\n-50 -63 6 0\n3 60 12 0\n" ++
  "13 41 31 0\n-8 7 58 0\n-43 -48 -1 0\n-14 -44 -73 0\n11 -27 31 0\n20 -19 -75 0\n" ++
  "-30 37 27 0\n66 54 65 0\n-41 -69 25 0\n11 -6 15 0\n-13 -26 -33 0\n52 -29 14 0\n" ++
  "45 -52 -58 0\n-57 49 -27 0\n-60 -39 -10 0\n63 10 -71 0\n-55 -9 -67 0\n-8 -43 -31 0\n" ++
  "-33 28 42 0\n27 28 60 0\n54 48 25 0\n53 62 61 0\n-5 38 -3 0\n4 20 -38 0\n" ++
  "61 -6 -25 0\n-63 -56 5 0\n-26 -37 -19 0\n-53 -57 -10 0\n37 -49 -48 0\n40 60 61 0\n" ++
  "-29 -47 -37 0\n48 -46 39 0\n67 2 -17 0\n69 -3 -22 0\n27 60 46 0\n-47 -71 -5 0\n" ++
  "2 -36 56 0\n-7 -70 -13 0\n32 -64 -54 0\n-6 4 55 0\n22 -73 32 0\n53 -66 -44 0\n" ++
  "-3 -22 6 0\n8 59 60 0\n66 54 -48 0\n38 -24 10 0\n71 -14 -53 0\n-59 -36 33 0\n" ++
  "-68 -20 74 0\n5 -53 63 0\n-59 -75 35 0\n-71 -15 63 0\n35 -14 -56 0\n5 66 63 0\n" ++
  "58 -25 -40 0\n-50 -51 -41 0\n5 -41 -51 0\n-17 54 33 0\n11 -64 30 0\n11 68 15 0\n" ++
  "16 1 37 0\n9 -56 -35 0\n35 -38 -70 0\n-31 -63 22 0\n23 -60 -51 0\n51 7 -24 0\n" ++
  "40 -25 -17 0\n-68 -20 69 0\n-14 56 -50 0\n-36 -14 -17 0\n17 50 46 0\n10 -25 1 0\n" ++
  "-19 -62 32 0\n-63 -14 41 0\n45 -68 -57 0\n-69 40 -57 0\n50 26 38 0\n-23 -39 22 0\n" ++
  "26 17 -7 0\n53 -23 -15 0\n16 -52 73 0\n36 12 -60 0\n-42 -19 28 0\n73 -48 41 0\n" ++
  "45 44 -37 0\n35 24 -16 0\n-44 32 -37 0\n-58 17 62 0\n-23 68 67 0\n-7 9 54 0\n" ++
  "38 -8 -31 0\n28 -10 -47 0\n-71 64 16 0\n-50 -72 -47 0\n-65 -48 52 0\n-14 -75 -64 0\n" ++
  "1 -48 -9 0\n-11 -27 -42 0\n4 -69 41 0\n-47 28 57 0\n-16 -66 -49 0\n-40 -37 71 0\n" ++
  "-23 11 -56 0\n49 1 -63 0\n-61 -36 18 0\n-56 39 37 0\n11 9 57 0\n-42 -9 2 0\n" ++
  "55 -13 43 0\n-75 29 -42 0\n-12 7 67 0\n66 68 -31 0\n24 30 61 0\n-69 51 -37 0\n" ++
  "68 -30 -26 0\n-18 75 69 0\n46 41 75 0\n-68 27 -58 0\n40 25 -64 0\n-24 14 59 0\n" ++
  "-65 -51 28 0\n-5 -42 64 0\n-8 -31 -52 0\n-23 -37 -33 0\n-44 -15 -27 0\n" ++
  "-23 -73 22 0\n27 -28 -47 0\n-68 51 -70 0\n-39 -57 48 0\n-69 59 -63 0\n35 -67 -54 0\n" ++
  "-50 -65 63 0\n62 -23 -15 0\n-19 -75 42 0\n19 39 -62 0\n-58 48 -64 0\n26 -12 71 0\n" ++
  "37 -70 42 0\n38 2 55 0\n-45 55 -62 0\n32 38 -25 0\n-15 -42 71 0\n-63 -23 -70 0\n" ++
  "-53 -71 74 0\n-8 62 26 0\n22 16 -13 0\n-50 -72 -66 0\n9 -62 -36 0\n34 -16 -28 0\n" ++
  "-48 -56 19 0\n24 34 74 0\n26 -29 32 0\n-45 44 14 0\n"

/-! ## 1. Live `checkPacked` + Differential Parity: LRAT, Arisca, BV -/

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

#guard
  match hc : FastInterp.compile lratBytesModule with
  | .error _ => false
  | .ok _ =>
    let V := (lratBytes_verified6 hc).slotAlloc.fuse
    let pp := V.pack64
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let r0 := runFastInterpRc V cnf prfOk 512 trivial hOk
        let r1 := runFastInterpPackedRc V pp cnf prfOk 512 trivial hOk
        let b0 := runFastInterpRc V cnf prfBad 512 trivial hBad
        let b1 := runFastInterpPackedRc V pp cnf prfBad 512 trivial hBad
        let wOk := runFastInterpPackedWith V pp cnf prfOk 512 trivial hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        let pBadOp := { pp with words := pp.words.set! 0 200 }
        let pTrunc := { pp with words := pp.words.extract 0 (pp.words.size - 1) }
        let pBadFn := { pp with fnNames := #[] }
        checkPacked V.P pp && pp.dirtyOk && !checkPacked V.P pBadOp && !checkPacked V.P pTrunc &&
          !checkPacked V.P pBadFn && r0 == 1 && r1 == 1 && b0 == 0 && b1 == 0 && wOk
      else false
    else false

#guard
  match hc : FastInterp.compile ariscaFiMod with
  | .error _ => false
  | .ok _ =>
    let V := (ariscaFi_verified6 hc).slotAlloc.fuse
    let pp := V.pack64
    let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
    let bs2 := toBA mul2ArtBytes
    if hFit : bs1.size + bs2.size + 16384 < USize.size then
      checkPacked V.P pp &&
      runFastInterpPackedRc V pp bs1 bs2 16384 trivial hFit ==
        runFastInterpRc V bs1 bs2 16384 trivial hFit &&
      runFastInterpPackedRc V pp bs1 bs2 16384 trivial hFit == 20
    else false

#guard
  match hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error _ => false
  | .ok _ =>
    let V := (bvFi_verified6 hc).slotAlloc.fuse
    let pp := V.pack64
    let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
    if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
      checkPacked V.P pp &&
      runFastInterpPackedRc V pp bs1 ByteArray.empty 4096 trivial hFit ==
        runFastInterpRc V bs1 ByteArray.empty 4096 trivial hFit &&
      runFastInterpPackedRc V pp bs1 ByteArray.empty 4096 trivial hFit == 20
    else false

/-! ## 2. Live `81`-Fn BigNum (`bignumFiOptMod`) `Pack64` Parity & Opaque Theorem -/

private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * xs.length)
  for v in xs do
    for j in [:8] do
      out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private theorem bn_pack64_sound {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := (bignumFiOpt_verified6 hc).slotAlloc.fuse
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpPackedRc V V.pack64 bs1 bs2 n trivial hFit).toBitVec m' := by
  intro V
  obtain ⟨_, m', _, _, hpost⟩ := runFastInterpPackedRc_post V V.pack64 bs1 bs2 n trivial hFit
  exact ⟨m', hpost⟩

#guard
  match hc : FastInterp.compile bignumFiOptMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let PsaF := FastInterp.fuse Psa
    let V := ((bignumFiOpt_verified6 hc).slotAllocWith Psa rfl).fuseWith PsaF rfl
    let pp := V.pack64
    let a4 := encodeU64LimbsBA (mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15)
    let b4 := encodeU64LimbsBA (mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    let b2 := encodeU64LimbsBA (mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    let checkCase (op : UInt64) (a b : ByteArray) : Bool :=
      let bs1 := mkFiInput1 op 0 a
      if hFit : bs1.size + b.size + 192 < USize.size then
        let rSafe := runFastInterp V bs1 b 192 trivial hFit
        let rPack := runFastInterpPacked V pp bs1 b 192 trivial hFit
        rPack == rSafe
      else false
    P.fns.size == 81 && checkPacked V.P pp && pp.dirtyOk && pp.limbs.size == 5 &&
      checkCase 0 a4 b4 && checkCase 1 a4 b4 && checkCase 2 a4 b2

/-! ## 3. Live `455`-Fn Kissat (`kissatFiOptDualMod`) `Pack64` Parity & Opaque Theorem -/

private theorem ks_pack64_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := (kissatFiOptDual_verified6 hc).slotAlloc.fuse
    let rc := runFastInterpPackedRc V V.pack64 bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro V rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpPackedRc_post V V.pack64 bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (congrArg UInt64.ofBitVec h0')
  · exact Or.inr (Or.inl (congrArg UInt64.ofBitVec h10'))
  · exact Or.inr (Or.inr (congrArg UInt64.ofBitVec h20'))

#guard
  match hc : FastInterp.compile kissatFiOptDualMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let PsaF := FastInterp.fuse Psa
    let V := ((kissatFiOptDual_verified6 hc).slotAllocWith Psa rfl).fuseWith PsaF rfl
    let pp := V.pack64
    let phpBs := kissatFiInput1 100000000 (mkPhpDimacs 4 3).toUTF8
    let satBs := kissatFiInput1 100000000 r3sat75_320_sat.toUTF8
    let work := 2 * 1024 * 1024
    if h1 : phpBs.size + 0 + work < USize.size then
      if h2 : satBs.size + 0 + work < USize.size then
        let rcPhpPack := runFastInterpPackedRc V pp phpBs ByteArray.empty work trivial h1
        let rcPhpSafe := runFastInterpRc V phpBs ByteArray.empty work trivial h1
        let rcSatPack := runFastInterpPackedRc V pp satBs ByteArray.empty work trivial h2
        let rcSatSafe := runFastInterpRc V satBs ByteArray.empty work trivial h2
        let plan := scanSuperOps V.P
        let fusedCount := plan.foldl (fun acc b => if b != 0 then acc + 1 else acc) 0
        P.fns.size == 455 && checkPacked V.P pp && verifySuperScan V.P plan &&
          verifySuperWords V.P pp.words && fusedCount > 100 && pp.consts.size < 256 * 8 &&
          rcPhpPack == 20 && rcPhpPack == rcPhpSafe &&
          rcSatPack == 10 && rcSatPack == rcSatSafe
      else false
    else false

/-! ## 3b. Negative `verifySuperWords` / `checkPacked` CFG-Safety Test -/

#guard
  let P : Prog := {
    code := #[.jmp 1, .movI 0 1, .movI 1 2, .ret 0]
    fns := #[⟨0, 4, 0, 1, 2⟩]
    fnNames := #["f"] }
  let pp := packProg P
  let plan := scanSuperOps P
  -- `pc=1` is jump target of `.jmp 1`, `pc=2` is interior (`movI -> movI` is op `43`).
  -- Fusing `(pc=1, pc=2)` is legal; forging op `43` at `pc=0` (`jmp 1` crossing target `pc=1`)
  -- or forging op `43` at `pc=2` (`movI -> ret`, wrong component + `.ret`) must be rejected!
  let pBadCross := { pp with words := pp.words.set! 0 43 }
  let pBadComp := { pp with words := pp.words.set! (2 * 8) 43 }
  checkPacked P pp && verifySuperScan P plan && (plan[1]! == 16) &&
    !checkPacked P pBadCross && !checkPacked P pBadComp &&
    !verifySuperWords P pBadCross.words && !verifySuperWords P pBadComp.words

/-! ## 3c. Fused `.jvgt`/`.jsgt8` (`112`/`113`) & `> 256`-Entry `UInt16` Constant Pool Tests -/

private def hasOpcodeByte (pp : PackedProg) (op : UInt8) : Bool := Id.run do
  let n := pp.words.size / 8
  for i in [:n] do
    if pp.words[i * 8]! == op then return true
  return false

private def mkBigPoolCode (n : Nat) : Array Instr :=
  Array.ofFn fun (idx : Fin (n + 1)) =>
    if idx.1 < n then
      let c : UInt64 := (0x123456789abcdef0 : UInt64) ^^^ UInt64.ofNat idx.1
      match idx.1 % 3 with
      | 0 => .movI 0 c
      | 1 => .orI 0 0 c
      | _ => .andI 0 0 c
    else
      .ret 0

private theorem mkBigPoolCode_size (n : Nat) : (mkBigPoolCode n).size = n + 1 := by
  unfold mkBigPoolCode; simp

private def mkBigPoolProg (n : Nat) : Prog :=
  { code := mkBigPoolCode n
  , fns := #[⟨0, (n + 1).toUInt32, 0, 0, 1⟩]
  , fnNames := #["poolTest"] }

private theorem mkBigPoolProg_size (n : Nat) :
    (mkBigPoolProg n).code.size = n + 1 :=
  mkBigPoolCode_size n

private def isPoolChainAux (code : Array Instr) (i : Nat) : Bool :=
  if h : i + 1 < code.size then
    let ok := match code[i] with
      | .movI d _ => d == 0
      | .andI d a _ => d == 0 && a == 0
      | .orI d a _ => d == 0 && a == 0
      | _ => false
    ok && isPoolChainAux code (i + 1)
  else if h2 : i < code.size then
    code[i] == .ret 0
  else
    false

private theorem slot0_ok {hi : ByteArray} (h : hi.size = 8) : Frame.SlotOk hi 0 := by
  unfold Frame.SlotOk; rw [h]; decide

private theorem slice0_ok {hi : ByteArray} (h : hi.size = 8) : Frame.SliceOk hi 0 1 := by
  refine ⟨by decide, fun i hi' => ?_⟩
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have h1 : (1 : UInt16).toNat = 1 := rfl
  rw [h1] at hi'; rw [h0, h]; omega

private theorem usize_ofNat_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (OfNat.ofNat n : USize).toNat = n := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem stepSafe_of_instr_eq {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {ins : Instr} (heq : P.code.uget s.pc hs.hpc = ins)
    (hins : VM.InstrSafe P s ins) :
    VM.stepSafe P s hs =
      (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut := by
  unfold VM.stepSafe
  revert hins
  rw [← heq]
  intro hins'
  rfl

private theorem poolChain_haltsIn (P : Prog) (hk : ∀ pc : Nat, pc < P.code.size →
    isPoolChainAux P.code pc = true) (hbig : P.code.size < 2 ^ 30) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      pc.toNat < P.code.size → P.code.size - 1 - pc.toNat = k →
      hi.size = 8 → mem.size < USize.size →
      VM.SafeHaltsIn P k ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hpc hk0 hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have heq : pc.toNat + 1 = P.code.size := by omega
    have hch := hk pc.toNat hpc
    unfold isPoolChainAux at hch
    have hnot : ¬ (pc.toNat + 1 < P.code.size) := by omega
    simp only [hnot, hpc, ↓reduceDIte, beq_iff_eq] at hch
    have hu : P.code.uget pc hpc = .ret 0 := by simpa [Array.uget] using hch
    have hins' : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.ret 0) := ⟨slice0_ok hhi, trivial⟩
    have hins : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (P.code.uget pc hpc) := by
      rw [hu]; exact hins'
    refine .zero ⟨hpc, hmem, hhiU, hins⟩ ?_
    rw [stepSafe_of_instr_eq _ hu hins']
    exact ⟨_, mem, rfl⟩
  | succ k ih =>
    intro pc hi mem hpc hkS hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have hlt1 : pc.toNat + 1 < P.code.size := by omega
    have hch := hk pc.toNat hpc
    unfold isPoolChainAux at hch
    simp only [hlt1, ↓reduceDIte, Bool.and_eq_true] at hch
    have hcu : P.code[pc.toNat] = P.code.uget pc hpc := rfl
    rw [hcu] at hch
    have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      have h1 := usize_ofNat_toNat 1 (by decide)
      rw [USize.toNat_add, h1, ← hszU, Nat.mod_eq_of_lt (by omega)]
    have hins : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (P.code.uget pc hpc) := by
      cases hcur : P.code.uget pc hpc with
      | movI d imm =>
        rw [hcur] at hch
        have h' : d == 0 := by simpa using hch.1
        rw [beq_iff_eq.mp h']; exact slot0_ok hhi
      | andI d a imm =>
        rw [hcur] at hch
        have h' : d == 0 && a == 0 := by simpa using hch.1
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]; exact ⟨slot0_ok hhi, slot0_ok hhi⟩
      | orI d a imm =>
        rw [hcur] at hch
        have h' : d == 0 && a == 0 := by simpa using hch.1
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]; exact ⟨slot0_ok hhi, slot0_ok hhi⟩
      | _ => rw [hcur] at hch; cases hch.1
    refine .succ ⟨hpc, hmem, hhiU, hins⟩ ?_
    intro s' hs'
    cases hcur : P.code.uget pc hpc with
    | movI d imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.movI d imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1, Frame.set hi d imm hd hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | andI d a imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.andI d a imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1,
          Frame.set hi d (Frame.get hi a hd.2 hhiU &&& imm) hd.1 hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | orI d a imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.orI d a imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1,
          Frame.set hi d (Frame.get hi a hd.2 hhiU ||| imm) hd.1 hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | _ => rw [hcur] at hch; cases hch.1

private theorem isPoolChainAux_all (code : Array Instr) (h0 : isPoolChainAux code 0 = true) :
    ∀ pc, pc < code.size → isPoolChainAux code pc = true := by
  suffices ∀ d i, i + d < code.size → isPoolChainAux code i = true →
      isPoolChainAux code (i + d) = true by
    intro pc hpc
    have h' := this pc 0 (by omega) h0
    rwa [Nat.zero_add] at h'
  intro d
  induction d with
  | zero => intro i _ hi; exact hi
  | succ d ih =>
    intro i hid hi
    have hlt1 : i + 1 < code.size := by omega
    unfold isPoolChainAux at hi
    simp only [hlt1, ↓reduceDIte, Bool.and_eq_true] at hi
    have hstep := ih (i + 1) (by omega) hi.2
    simpa [Nat.add_assoc, Nat.add_comm 1 d] using hstep

private theorem poolChain_safeHalts (P : Prog) (h0 : isPoolChainAux P.code 0 = true)
    (hne : 0 < P.code.size) (hbig : P.code.size < 2 ^ 30) :
    VM.SafeHalts P ⟨0, Frame.initRegs 1, ByteArray.empty, [], 1⟩ := by
  have hmem : ByteArray.empty.size < USize.size :=
    Nat.lt_of_lt_of_le (by decide) USize.le_size
  have hhi : (Frame.initRegs 1).size = 8 := by rw [Frame.initRegs_size]; decide
  have hpc0 : (0 : USize).toNat < P.code.size := hne
  exact ⟨P.code.size - 1, poolChain_haltsIn P (isPoolChainAux_all P.code h0) hbig
    (P.code.size - 1) 0 (Frame.initRegs 1) ByteArray.empty hpc0 rfl hhi hmem⟩

private def fusedJumpProg (v1 : UInt64) : Prog :=
  { code :=
      #[ .jvgt 0 1 3
       , .movI 2 10
       , .jmp 4
       , .movI 2 20
       , .movI 3 v1
       , .jsgt8 3 8
       , .movI 4 1
       , .jmp 9
       , .movI 4 2
       , .addM 0 2 4 0xffffffffffffffff
       , .ret 0 ]
  , fns := #[⟨0, 11, 0, 0, 5⟩]
  , fnNames := #["fusedJumpTest"] }

private theorem slot_lt5_ok {hi : ByteArray} (h : hi.size = 40) {s : Slot} (hs : s.toNat < 5) :
    Frame.SlotOk hi s := by
  unfold Frame.SlotOk; rw [h]; omega

private theorem slice0_5_ok {hi : ByteArray} (h : hi.size = 40) : Frame.SliceOk hi 0 1 := by
  refine ⟨by decide, fun i hi' => ?_⟩
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have h1 : (1 : UInt16).toNat = 1 := rfl
  rw [h1] at hi'; rw [h0, h]; omega

private theorem initRegs_get_zero (n : UInt16) (s : Slot)
    (hs : Frame.SlotOk (Frame.initRegs n) s) (hsz : (Frame.initRegs n).size < USize.size) :
    Frame.get (Frame.initRegs n) s hs hsz = 0 := by
  have hz : ∀ (b : ByteArray) (_ : b = zeroBytes (n.toNat * 8)) j (hj : j < b.size),
      b[j]'hj = 0 := by
    rintro b rfl j hj; exact Array.getElem_replicate ..
  unfold Frame.get Frame.slotGet ld8
  rw [ByteArray.ugetUInt64LE_eq_bytes]
  simp only [hz (Frame.initRegs n) (Frame.initRegs_eq_zeroBytes n)]
  decide

private theorem fusedJump_tail_safe (v1 : UInt64) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      1 ≤ pc.toNat → pc.toNat < 11 → 10 - pc.toNat ≤ k →
      hi.size = 40 → mem.size < USize.size →
      VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hge hlt hk hhi hmem
    have h10 : pc.toNat = 10 := by omega
    have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
    have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
    have hu : (fusedJumpProg v1).code.uget pc hpc = .ret 0 := by
      simp [Array.uget, h10, fusedJumpProg]
    have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.ret 0) :=
      ⟨slice0_5_ok hhi, trivial⟩
    have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
        ((fusedJumpProg v1).code.uget pc hpc) := by
      rw [hu]; exact hins'
    refine ⟨0, .zero ⟨hpc, hmem, hhiU, hins⟩ ?_⟩
    rw [stepSafe_of_instr_eq _ hu hins']; exact ⟨_, mem, rfl⟩
  | succ k ih =>
    intro pc hi mem hge hlt hk hhi hmem
    by_cases h10 : pc.toNat = 10
    · have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
      have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
      have hu : (fusedJumpProg v1).code.uget pc hpc = .ret 0 := by
        simp [Array.uget, h10, fusedJumpProg]
      have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.ret 0) :=
        ⟨slice0_5_ok hhi, trivial⟩
      have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
          ((fusedJumpProg v1).code.uget pc hpc) := by
        rw [hu]; exact hins'
      refine ⟨0, .zero ⟨hpc, hmem, hhiU, hins⟩ ?_⟩
      rw [stepSafe_of_instr_eq _ hu hins']; exact ⟨_, mem, rfl⟩
    · have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
      have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
        have h1 := usize_ofNat_toNat 1 (by decide)
        rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hstep : ∀ n : Nat, 1 ≤ n → n < 10 → pc.toNat = n →
          VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
        intro n _ _ hn
        rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
            n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 2 10 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 2 10) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 2 10 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 2 10 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jmp 4 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jmp 4) := trivial
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have h4 := usize_ofNat_toNat 4 (by decide)
          have ih' := ih 4 hi mem (by rw [h4]; decide) (by rw [h4]; decide)
            (by rw [h4]; omega) hhi hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨4, hi, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 2 20 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 2 20) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 2 20 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 2 20 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 3 v1 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 3 v1) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 3 v1 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 3 v1 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jsgt8 3 8 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jsgt8 3 8) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          by_cases hcond : (Frame.get hi 3 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xff) - 1 < 0x7f
          · have h8 := usize_ofNat_toNat 8 (by decide)
            obtain ⟨mT, hmT⟩ := ih 8 hi mem (by rw [h8]; decide) (by rw [h8]; decide)
              (by rw [h8]; omega) hhi hmem
            refine ⟨mT + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
            have hns : s' = ⟨8, hi, mem, [], 1⟩ := by
              rw [stepSafe_of_instr_eq _ hu hins'] at hs'
              simp [VM.stepSafeAux, hcond] at hs'; exact hs'.symm
            exact hns ▸ hmT
          · obtain ⟨mF, hmF⟩ := ih (pc + 1) hi mem (by omega) (by omega) (by omega) hhi hmem
            refine ⟨mF + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
            have hns : s' = ⟨pc + 1, hi, mem, [], 1⟩ := by
              rw [stepSafe_of_instr_eq _ hu hins'] at hs'
              simp [VM.stepSafeAux, hcond] at hs'; exact hs'.symm
            exact hns ▸ hmF
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 4 1 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 4 1) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 4 1 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 4 1 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jmp 9 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jmp 9) := trivial
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have h9 := usize_ofNat_toNat 9 (by decide)
          have ih' := ih 9 hi mem (by rw [h9]; decide) (by rw [h9]; decide)
            (by rw [h9]; omega) hhi hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨9, hi, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 4 2 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 4 2) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 4 2 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 4 2 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .addM 0 2 4 0xffffffffffffffff := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              (.addM 0 2 4 0xffffffffffffffff) :=
            ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide),
              slot_lt5_ok hhi (by decide)⟩
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 0
              (Frame.get hi 2 (slot_lt5_ok hhi (by decide)) hhiU +
                Frame.get hi 4 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xffffffffffffffff)
              (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 0
              (Frame.get hi 2 (slot_lt5_ok hhi (by decide)) hhiU +
                Frame.get hi 4 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xffffffffffffffff)
              (slot_lt5_ok hhi (by decide)) hhiU, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            simp [VM.stepSafeAux] at hs'; exact hs'.symm
          exact hns ▸ hm
      exact hstep pc.toNat hge (by omega) rfl

private theorem fusedJump_safeHalts (v1 : UInt64) (b0 : UInt8) :
    VM.SafeHalts (fusedJumpProg v1) ⟨0, Frame.initRegs 5, ByteArray.mk #[b0], [], 1⟩ := by
  let hi0 := Frame.initRegs 5
  let mem := ByteArray.mk #[b0]
  have hhi : hi0.size = 40 := by rw [Frame.initRegs_size]; decide
  have hhiU : hi0.size < USize.size := by have := USize.le_size; rw [hhi]; omega
  have hmem1 : mem.size = 1 := rfl
  have hmem : mem.size < USize.size := by have := USize.le_size; rw [hmem1]; omega
  have h0 := usize_ofNat_toNat 0 (by decide)
  have hpc : (0 : USize).toNat < (fusedJumpProg v1).code.size := by
    rw [h0, show (fusedJumpProg v1).code.size = 11 from rfl]; decide
  have hu : (fusedJumpProg v1).code.uget 0 hpc = .jvgt 0 1 3 := rfl
  have h01 : ∀ (hhi' : hi0.size < USize.size) (hb : Frame.SlotOk hi0 0) (hi' : Frame.SlotOk hi0 1),
      (Frame.get hi0 0 hb hhi' + Frame.get hi0 1 hi' hhi').toUSize.toNat < mem.size := by
    intro hhi' hb hi'
    rw [initRegs_get_zero 5 0 hb hhi', initRegs_get_zero 5 1 hi' hhi']
    change (0 : UInt64).toUSize.toNat < mem.size
    rw [show (0 : UInt64).toUSize = 0 from rfl, h0, hmem1]; decide
  have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩ (.jvgt 0 1 3) :=
    ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide), h01⟩
  have hins : VM.InstrSafe (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩
      ((fusedJumpProg v1).code.uget 0 hpc) := by
    rw [hu]; exact hins'
  by_cases hcond : ld1 mem (Frame.get hi0 0 (slot_lt5_ok hhi (by decide)) hhiU +
      Frame.get hi0 1 (slot_lt5_ok hhi (by decide)) hhiU).toUSize
      (h01 hhiU (slot_lt5_ok hhi (by decide)) (slot_lt5_ok hhi (by decide))) - 1 < 0x7f
  · have h3 := usize_ofNat_toNat 3 (by decide)
    obtain ⟨mT, hmT⟩ := fusedJump_tail_safe v1 10 3 hi0 mem
      (by rw [h3]; decide) (by rw [h3]; decide) (by rw [h3]; omega) hhi hmem
    refine ⟨mT + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
    have hns : s' = ⟨3, hi0, mem, [], 1⟩ := by
      rw [stepSafe_of_instr_eq _ hu hins'] at hs'
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
      simp only [hcond, ↓reduceIte] at hs'
      cases hs'; simp
    exact hns ▸ hmT
  · have h1 := usize_ofNat_toNat 1 (by decide)
    have h01_nat : (0 + 1 : USize).toNat = 1 := by
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      rw [USize.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨mF, hmF⟩ := fusedJump_tail_safe v1 10 (0 + 1) hi0 mem
      (by rw [h01_nat]; decide) (by rw [h01_nat]; decide) (by rw [h01_nat]; omega) hhi hmem
    refine ⟨mF + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
    have hns : s' = ⟨0 + 1, hi0, mem, [], 1⟩ := by
      rw [stepSafe_of_instr_eq _ hu hins'] at hs'
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
      simp only [hcond, ↓reduceIte] at hs'
      cases hs'; rfl
    exact hns ▸ hmF

#guard
  let P := mkBigPoolProg 270
  let pp := packProg P
  let hi := Frame.initRegs 1
  if hchk : checkPacked P pp = true then
    if hc0 : isPoolChainAux P.code 0 = true then
      have hszP : P.code.size = 270 + 1 := mkBigPoolProg_size 270
      let hSafe := poolChain_safeHalts P hc0 (by rw [hszP]; decide) (by rw [hszP]; decide)
      let rPack := runPackedSafe P pp hchk 0 () hi ByteArray.empty [] 1 hSafe
      let rSafe := VM.runSafe P 0 () hi ByteArray.empty [] 1 hSafe
      pp.cold.isEmpty && pp.consts.size == 270 * 8 && rPack == rSafe
    else false
  else false

#guard
  let base := mkBigPoolCode 260
  let tail : Array Instr :=
    #[.jeqI 0 0x1111222233334444 261, .movI 0 42, .ret 0]
  let P : Prog :=
    { code := base.extract 0 260 ++ tail
    , fns := #[⟨0, 263, 0, 0, 1⟩]
    , fnNames := #["mixedPoolTest"] }
  let pp := packProg P
  -- 260 distinct constants fit in `consts` (`movI`/`andI`/`orI` `u16`), while late `jeqI`
  -- overflows `8`-bit `internConst8` cleanly into `cold` (`size == 1`) with `checkPacked` = true.
  checkPacked P pp && pp.consts.size == 260 * 8 && pp.cold.size == 1

#guard
  let bVals : List UInt8 := [0, 1, 2, 126, 127, 128, 129, 255]
  let vVals : List UInt64 := [0, 1, 127, 128, 255, 0x101, 0x180]
  vVals.all fun v1 =>
    let P := fusedJumpProg v1
    let pp := packProg P
    match hchk : checkPacked P pp with
    | false => false
    | true =>
      pp.cold.isEmpty && (pp.words[0]! == 112) && (pp.words[5 * 8]! == 113) &&
      bVals.all fun b0 =>
        let mem := ByteArray.mk #[b0]
        let hSafe := fusedJump_safeHalts v1 b0
        let rPack := runPackedSafe P pp hchk 0 () (Frame.initRegs 5) mem [] 1 hSafe
        let rSafe := VM.runSafe P 0 () (Frame.initRegs 5) mem [] 1 hSafe
        let exp0 : UInt64 := if 0 < b0 && b0 < 128 then 20 else 10
        let exp1 : UInt64 :=
          let x := (v1 &&& 0xff)
          if 0 < x && x < 128 then 2 else 1
        rPack == rSafe && rPack.1 == [exp0 + exp1]

/-! ## 3d. Dirty-Frame Gate, Limb Side-Table Negative Checks & `CallBank` Dirty Reuse -/

#guard
  -- Uninit-entry read: `arity = 0`, `numSlots = 2`, reads slot `1` before writing it.
  -- `packProg` must set `dirtyOk = false`, and forging `dirtyOk = true` or a bogus `limbs`
  -- side-table entry must be rejected by `checkPacked`.
  let pUninit : Prog := {
    code := #[.ret 1]
    fns := #[⟨0, 1, 0, 1, 2⟩]
    fnNames := #["bad_uninit"] }
  let ppU := packProg pUninit
  let ppForgeDirty := { ppU with dirtyOk := true }
  let ppForgeLimb := { ppU with limbs := #[default] }
  -- Clean caller + callee exercising dirty recycled `CallBank` frames across repeated calls:
  -- fn 0 (`main`, 2 slots): call f(10) -> s0, call f(20) -> s1, add s0 s1 -> s0, ret s0.
  -- fn 1 (`f`, 1 arg, 4 slots): writes dirty non-zero temporaries to slots 1..3, returns a + 7.
  let pClean : Prog := {
    code := #[
      .movI 0 10, .call 1 0 0, .movI 1 20, .call 1 1 1,
      .addM 0 0 1 0xffffffffffffffff, .ret 0,
      .movI 1 0xdeadbeef, .movI 2 0xcafebabe, .movI 3 0x12345678,
      .addI 0 0 7 0xffffffffffffffff, .ret 0]
    fns := #[⟨0, 6, 0, 1, 2⟩, ⟨6, 5, 1, 1, 4⟩]
    fnNames := #["main", "f"] }
  let ppC := packProg pClean
  let ppCForgeLimb := { ppC with limbs := #[default] }
  checkPacked pUninit ppU && !ppU.dirtyOk &&
    !checkPacked pUninit ppForgeDirty && !checkPacked pUninit ppForgeLimb &&
    checkPacked pClean ppC && ppC.dirtyOk && ppC.limbs.isEmpty &&
    !checkPacked pClean ppCForgeLimb

/-! ## 3e. Promoted Opcodes (`114..126`) Zero-Cold Encoding & Decode Round-Trip -/

#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  let pPromo : Prog := {
    code := #[
      .addI 0 0 0x9e3779b97f4a7c15 m64,
      .mulI 0 0 0xbf58476d1ce4e5b9 m64,
      .subI 0 0 0x94d049bb133111eb m64,
      .sext 1 0 32 m64,
      .ashrI 2 1 63 0 m64,
      .negM 2 2 m64,
      .shlM 3 0 1 32 m32,
      .lshr 3 3 1 32,
      .notM 3 3 m32,
      .cmpI 6 4 0 5 32,
      .cmpI 7 4 0 5 32,
      .cmpI 8 4 0 0 0,
      .cmpI 9 4 0 0 0,
      .ret 0]
    fns := #[⟨0, 14, 1, 1, 5⟩]
    fnNames := #["promo114_126"] }
  let pp := packProg pPromo
  let pBad127 := { pp with words := pp.words.set! 0 127 }
  let opsOk := (List.range 13).all fun i => pp.words[i * 8]! == UInt8.ofNat (114 + i)
  checkPacked pPromo pp && pp.cold.isEmpty && opsOk && !checkPacked pPromo pBad127

/-! ## 4. Single-Line Axiom Audit (`<= std3`) Across `Pack64*` & `Entry` Exports -/

/-- info:
'LeanQbe.T.FastInterp.checkMeta_code_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_code_lt

/-- info:
'LeanQbe.T.FastInterp.checkMeta_words_size'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_words_size

/-- info:
'LeanQbe.T.FastInterp.checkMeta_words_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_words_lt

/-- info:
'LeanQbe.T.FastInterp.checkMeta_fns_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_fns_eq

/-- info:
'LeanQbe.T.FastInterp.checkMeta_fnNames_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_fnNames_eq

/-- info:
'LeanQbe.T.FastInterp.checkPacked_verifySuperWords'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_verifySuperWords

/-- info:
'LeanQbe.T.FastInterp.checkPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_sound

/-- info:
'LeanQbe.T.FastInterp.decodeWord_of_checkPacked_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeWord_of_checkPacked_base

/-- info:
'LeanQbe.T.FastInterp.decodeBaseWord_of_checkPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeBaseWord_of_checkPacked

/-- info:
'LeanQbe.T.FastInterp.dec_op0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op0

/-- info:
'LeanQbe.T.FastInterp.dec_op1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op1

/-- info:
'LeanQbe.T.FastInterp.dec_op9'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op9

/-- info:
'LeanQbe.T.FastInterp.dec_op11'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op11

/-- info:
'LeanQbe.T.FastInterp.dec_op28'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op28

/-- info:
'LeanQbe.T.FastInterp.dec_op45'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op45

/-- info:
'LeanQbe.T.FastInterp.dec_op68'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op68

/-- info:
'LeanQbe.T.FastInterp.dec_op70'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op70

/-- info:
'LeanQbe.T.FastInterp.dec_op89'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op89

/-- info:
'LeanQbe.T.FastInterp.dec_op107'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op107

/-- info:
'LeanQbe.T.FastInterp.stepPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked

/-- info:
'LeanQbe.T.FastInterp.stepPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked_sound

/-- info:
'LeanQbe.T.FastInterp.runPackedLoop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe

/-- info:
'LeanQbe.T.FastInterp.pack_checkPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.pack_checkPacked_sound

/-- info:
'LeanQbe.T.FastInterp.FrameLiveRel.initDirty_call'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.FrameLiveRel.initDirty_call

/-- info:
'LeanQbe.T.FastInterp.FrameLiveAgree.initDirty_call'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.FrameLiveAgree.initDirty_call

/-- info:
'LeanQbe.T.FastInterp.CallBank.execCall_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execCall_spec

/-- info:
'LeanQbe.T.FastInterp.CallBank.execRet_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execRet_cons

/-- info:
'LeanQbe.T.FastInterp.stepBank_preserves_live'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepBank_preserves_live

/-- info:
'LeanQbe.T.FastInterp.stepBank_preserves_packStateRel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepBank_preserves_packStateRel

/-- info:
'LeanQbe.T.FastInterp.checkLimbSideTable_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLimbSideTable_sound

/-- info:
'LeanQbe.T.FastInterp.checkMeta_dirtyOk_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_dirtyOk_sound

/-- info:
'LeanQbe.T.FastInterp.PackedStepRel.of_iter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.PackedStepRel.of_iter

/-- info:
'LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.AVMStateLiveRel.of_liveStateRel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.AVMStateLiveRel.of_liveStateRel

/-- info:
'LeanQbe.T.FastInterp.execLimbKernelHi_refines_frame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLimbKernelHi_refines_frame

/-- info:
'LeanQbe.T.FastInterp.limbKernel_hi_avm_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_hi_avm_equiv

/-- info:
'LeanQbe.T.FastInterp.limbKernel_packedStepRel_iter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_packedStepRel_iter

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe_u64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe_u64

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafe

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_mem_size'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_mem_size

/-- info:
'LeanQbe.T.FastInterp.Verified6.pack64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.pack64

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith_eq

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedRc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedRc

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith_eq

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith_sound

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedRc_post'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedRc_post

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked_post'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked_post

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked_eq_expected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked_eq_expected

end LeanQbeTest.T.FastInterpPack64Test
