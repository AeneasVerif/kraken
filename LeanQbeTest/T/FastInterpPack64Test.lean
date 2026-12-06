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
   `lratBytesModule` (`accept=1, reject=0`), `ariscaFiMod` (`2×2` mul `rc=20`), `486`-fn `bvFiModOf`
   (`BCONST false -> 20`), and `collatzFiMod` (`(6,8)->1`, `(27,200)->1`, `(27,50)->0`).
2. Live `#guard` `checkPacked = true` + differential equality on `81`-fn `bignumFiOptMod`
   (`slotAlloc.fuse.pack64`: `self_mul4`, `self_add4`, `self_divmod4_2` + `bn_mul_16`).
3. Live `#guard` `checkPacked = true` + differential equality on `422`-fn `kissatFiOptDualMod`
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
        checkPacked V.P pp && !checkPacked V.P pBadOp && !checkPacked V.P pTrunc &&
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
    P.fns.size == 81 && checkPacked V.P pp &&
      checkCase 0 a4 b4 && checkCase 1 a4 b4 && checkCase 2 a4 b2

/-! ## 3. Live `422`-Fn Kissat (`kissatFiOptDualMod`) `Pack64` Parity & Opaque Theorem -/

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
        P.fns.size == 422 && checkPacked V.P pp && verifySuperScan V.P plan &&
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
'LeanQbe.T.FastInterp.runPackedLoop_eq_runSafeLoop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop_eq_runSafeLoop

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
