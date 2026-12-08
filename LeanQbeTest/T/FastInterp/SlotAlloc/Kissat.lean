/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit

/-!
# FastInterp Slot Allocation `419`-Fn Kissat Tests (`SlotAlloc.Kissat`)

Sharded from `FastInterpSlotAllocTest` (Section 4 & `Ax.kissatOptDual`): opaque instantiation
`kissatOptDual_slotAlloc_fuse_sound`, `419/419` non-fallback validation, exact slot/code/superop
statistics + loop-weighted low-slot coverage (`<5 ≥ 40%`, `<6 ≥ 47%`, `<8 ≥ 59%`) on
`kissatFiOptDualMod`, and live `runFastInterpRc` on `php_4_3` and `r3sat_75_320_sat`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.SlotAlloc.Kissat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full

private def sumSlots (P : Prog) : Nat :=
  P.fns.foldl (fun s fn => s + fn.numSlots.toNat) 0

private def maxSlots (P : Prog) : Nat :=
  P.fns.foldl (fun mx fn => Nat.max mx fn.numSlots.toNat) 0

private def countLe16 (P : Prog) : Nat :=
  P.fns.foldl (fun c fn => if fn.numSlots.toNat ≤ 16 then c + 1 else c) 0

private def countMov (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .mov .. => c + 1 | _ => c) 0

private def countZext (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .zext .. => c + 1 | _ => c) 0

private def countIncJlt (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .incjlt .. => c + 1 | _ => c) 0

private def countLdSuper (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with
    | .ld4x .. | .ld1x .. | .ld8d .. => c + 1 | _ => c) 0

private def countStSuper (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with
    | .st4x .. | .st1x .. | .st8d .. => c + 1 | _ => c) 0

private def countUdiv (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .udiv .. | .udiv0 .. => c + 1 | _ => c) 0

private def countUrem (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .urem .. => c + 1 | _ => c) 0

private def instrAllSlots (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) : List Nat :=
  let uses := instrUses fns fn ins
  let d0 := match instrDef0? ins with | some s => [s.toNat] | none => []
  let d1 := match instrDef1? ins with | some s => [s.toNat] | none => []
  let cret := match ins with
    | .call fnIdx _ retBase =>
      match fns[fnIdx.toNat]? with
      | some c => (List.range c.retCount.toNat).map (retBase.toNat + ·)
      | none => []
    | _ => []
  uses ++ d0 ++ d1 ++ cret

/-- Loop-weighted operand slot coverage `(lt5, lt6, lt8, total)` across all functions in `P`. -/
private def weightedSlotCoverage (P : Prog) : Nat × Nat × Nat × Nat := Id.run do
  let mut w5 := 0
  let mut w6 := 0
  let mut w8 := 0
  let mut wt := 0
  for fi in [:P.fns.size] do
    let fn := P.fns[fi]!
    let sl := extractSlice P.code fn
    let pws := computePcWeights fn.entry.toNat sl
    for k in [:sl.size] do
      let w := pws.getD k 1
      for s in instrAllSlots P.fns fn sl[k]! do
        wt := wt + w
        if s < 5 then w5 := w5 + w
        if s < 6 then w6 := w6 + w
        if s < 8 then w8 := w8 + w
  return (w5, w6, w8, wt)

/-- Opaque theorem instantiation proving `Verified6.slotAlloc` + `Verified6.fuse` compose on
`419`-fn `kissatFiOptDualMod` with zero kernel unfolding (`<= std3`). -/
theorem kissatOptDual_slotAlloc_fuse_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (congrArg UInt64.ofBitVec h0')
  · exact Or.inr (Or.inl (congrArg UInt64.ofBitVec h10'))
  · exact Or.inr (Or.inr (congrArg UInt64.ofBitVec h20'))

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

/-- Verify that every unchanged function in `Psa` genuinely passed `allocFn` + `checkFnSlotAlloc`
(no silent identity fallback on any of the 419 Kissat functions). -/
private def noFallbackCheck (P Psa : Prog) : Bool := Id.run do
  if P.fns.size != Psa.fns.size then return false
  for i in [:P.fns.size] do
    let f0 := P.fns[i]!
    let f1 := Psa.fns[i]!
    if f1.numSlots == f0.numSlots && f1.codeLen == f0.codeLen then
      let sl := extractSlice P.code f0
      let li := computeLiveHints P.fns f0 sl
      match allocFn P.fns f0 sl li with
      | none => return false
      | some out =>
        if !(checkFnSlotAlloc P.fns f0 out.newNumSlots sl li out.cmap out.pre out.pcMap) then
          return false
  return true

#guard
  match hc : FastInterp.compile kissatFiOptDualMod with
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let Pf := FastInterp.fuse P
    let PsaF := FastInterp.fuse Psa
    let v0 := kissatFiOptDual_verified6 hc
    let vSa := v0.slotAllocWith Psa rfl
    let vSaF := vSa.fuseWith PsaF rfl
    let (w5, w6, w8, wt) := weightedSlotCoverage PsaF
    let statsOk :=
      P.fns.size == kissatModule.fns.length + 1 &&
      noFallbackCheck P Psa &&
      sumSlots P == 24516 && sumSlots Psa == 7437 &&
      maxSlots P == 282 && maxSlots Psa == 78 &&
      countLe16 P == 66 && countLe16 Psa == 243 &&
      countZext P.code == 3863 && countZext Psa.code == 3 &&
      countMov P.code == 13304 && countMov Psa.code == 1925 &&
      P.code.size == 108077 && Psa.code.size == 91675 &&
      Pf.code.size == 82414 && PsaF.code.size == 62351 &&
      countUdiv PsaF.code == 15 && countUrem PsaF.code == 2 &&
      countLdSuper Pf.code == 4451 && countLdSuper PsaF.code == 4450 &&
      countStSuper Pf.code == 1039 && countStSuper PsaF.code == 1361 &&
      countIncJlt PsaF.code == 762 &&
      wt > 0 &&
      w5 * 100 ≥ wt * 40 && w6 * 100 ≥ wt * 47 && w8 * 100 ≥ wt * 59
    let phpBs := kissatFiInput1 100000000 (mkPhpDimacs 4 3).toUTF8
    let satBs := kissatFiInput1 100000000 r3sat75_320_sat.toUTF8
    let work := 2 * 1024 * 1024
    if h1 : phpBs.size + 0 + work < USize.size then
      if h2 : satBs.size + 0 + work < USize.size then
        let rcPhp := runFastInterpRc vSaF phpBs ByteArray.empty work trivial h1
        let rcSat := runFastInterpRc vSaF satBs ByteArray.empty work trivial h2
        statsOk && rcPhp == 20 && rcSat == 10
      else false
    else false
  | .error _ => false

end LeanQbeTest.T.FastInterp.SlotAlloc.Kissat

namespace Ax
open LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes LeanQbeTest.T.FastInterp.SlotAlloc.Kissat

private theorem kissatOptDual {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatOptDual_slotAlloc_fuse_sound hc bs1 bs2 n hFit

/-- info:
'_private.LeanQbeTest.T.FastInterp.SlotAlloc.Kissat.0.Ax.kissatOptDual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kissatOptDual

end Ax
