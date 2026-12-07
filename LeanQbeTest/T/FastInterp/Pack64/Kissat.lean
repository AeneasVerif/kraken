/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.Kissat.Proofs.Full
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Pack64 `419`-Fn Kissat Parity & Opaque Theorem (`Pack64.Kissat`)

Sharded from `FastInterpPack64Test` (Section 3): structural validation on `419`-fn
`kissatFiOptDualMod` (`checkPacked`, `verifySuperScan`, `verifySuperWords`, `fusedCount`,
`consts` pool), live `php_4_3 -> 20` and `r3sat_75_320_sat -> 10` parity
(`runFastInterpPackedRc == runFastInterpRc`), and opaque theorem `ks_pack64_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.Kissat

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full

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
        P.fns.size == kissatModule.fns.length + 1 &&
          checkPacked V.P pp && verifySuperScan V.P plan &&
          verifySuperWords V.P pp.words && fusedCount > 100 && pp.consts.size < 256 * 8 &&
          rcPhpPack == 20 && rcPhpPack == rcPhpSafe &&
          rcSatPack == 10 && rcSatPack == rcSatSafe
      else false
    else false


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [``ks_pack64_sound]

end LeanQbeTest.T.FastInterp.Pack64.Kissat
