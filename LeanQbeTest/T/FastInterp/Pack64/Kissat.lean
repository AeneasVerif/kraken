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
        -- Verify STDKERNEL-KISSAT-1 + STDKERNEL-KISSAT-2A + PR-R67-2 static hits on Kissat
        let (nU32Eq, nMemSub1, nWatchCnt, nWatchSkip,
             nByteScat, nChase, nPathC1, nPathC2, nMaxSkip, nMaxGuard, nU32U8Repl) :=
          pp.stdKernels.foldl (fun (a, b, c, d, e, f, g, h, i, j, r) k =>
            match k.desc with
            | .scan (.u32ShlEq s) =>
              (if s.postInc then a + 1 else a, b, c, d, e, f, g, h, i, j, r)
            | .mem m => (a, if m.dstIdxSub1 then b + 1 else b, c, d, e, f, g, h, i, j, r)
            | .indirectScan (.u32U8 u) =>
              let hit := u.sOff?.isNone && (u.cmpKind == 2 || u.cmpKind == 3)
              (a, b, c, d, e, f, g, h, i, j, if hit then r + 1 else r)
            | .indirectScan (.u32U32Count u) =>
              (a, b, if u.watchCount?.isSome then c + 1 else c, d, e, f, g, h, i, j, r)
            | .indirectScan (.i32AbsScan s) =>
              (a, b, c, if s.watchSkip?.isSome then d + 1 else d, e, f, g, h, i, j, r)
            | .indirectScan (.i32AbsClear cl) =>
              match cl.ext? with
              | some (.u32ByteScatter _) => (a, b, c, d, e + 1, f, g, h, i, j, r)
              | some (.u32Chase _) => (a, b, c, d, e, f + 1, g, h, i, j, r)
              | some (.u32PathCompress _) => (a, b, c, d, e, f, g + 1, h, i, j, r)
              | some (.u32PathCompress2 _) => (a, b, c, d, e, f, g, h + 1, i, j, r)
              | some (.u32MaxSkip _) => (a, b, c, d, e, f, g, h, i + 1, j, r)
              | some (.u32MaxGuard _) => (a, b, c, d, e, f, g, h, i, j + 1, r)
              | _ => (a, b, c, d, e, f, g, h, i, j, r)
            | _ => (a, b, c, d, e, f, g, h, i, j, r)) (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
        let (nLd4x, nLd8x, nJsgt8, nJslt8) :=
          V.P.code.foldl (fun (a, b, c, d) ins =>
            match ins with
            | .ld4x .. => (a + 1, b, c, d)
            | .ld8x .. => (a, b + 1, c, d)
            | .jsgt8 .. => (a, b, c + 1, d)
            | .jslt8 .. => (a, b, c, d + 1)
            | _ => (a, b, c, d)) (0, 0, 0, 0)
        let (nOp7, nSup2, nEbb1, nOp140, nRes131_132) := Id.run do
          let mut c7 := 0
          let mut cS2 := 0
          let mut cEbb := 0
          let mut c140 := 0
          let mut cRes := 0
          let mut i := 0
          while i < V.P.code.size do
            let op := pp.words[i * 8]!
            if op == 7 then c7 := c7 + 1
            else if 156 ≤ op && op ≤ 165 then cS2 := cS2 + 1
            else if 166 ≤ op && op ≤ 173 then cEbb := cEbb + 1
            else if op == 140 then c140 := c140 + 1
            else if op == 131 || op == 132 then cRes := cRes + 1
            let step :=
              match superDescOfOp? op with
              | none => 1
              | some d => match d.shape with | .pair _ _ => 2 | .triple _ _ _ => 3
            i := i + step
          return (c7, cS2, cEbb, c140, cRes)
        P.fns.size == kissatModule.fns.length + 1 &&
          checkPacked V.P pp && verifySuperScan V.P plan &&
          verifySuperWords V.P pp.words && fusedCount > 100 && pp.consts.size < 256 * 8 &&
          V.P.code.size ≤ 57939 && nOp7 ≤ 733 &&
          nSup2 ≥ 1700 && nEbb1 ≥ 700 && nOp140 ≥ 177 && nRes131_132 == 0 &&
          nLd4x ≥ 2033 && nLd8x ≥ 128 && nJsgt8 ≥ 78 && nJslt8 ≥ 92 &&
          nU32Eq ≥ 1 && nMemSub1 ≥ 1 && nWatchCnt ≥ 4 && nWatchSkip ≥ 3 &&
          nByteScat ≥ 14 && nChase ≥ 19 && nPathC1 ≥ 16 && nPathC2 ≥ 4 &&
          nMaxSkip ≥ 3 && nMaxGuard ≥ 5 && nU32U8Repl ≥ 6 &&
          rcPhpPack == 20 && rcPhpPack == rcPhpSafe &&
          rcSatPack == 10 && rcSatPack == rcSatSafe
      else false
    else false

-- `FUSEAMODE-AFFINE2` 2-level affine `addI` chain collapsing two `op 7` triples into two `op 4`
-- `ld4x` instructions (`disp = 12, 16`) with exact `AVM.run` semantic parity
#guard
  let m64 : UInt64 := 0xffffffffffffffff
  let m32 : UInt64 := 0xffffffff
  let pPre : Prog := {
    code := #[
      .addI 2 1 3 m64,
      .shlI 3 2 2 m64,
      .addM 4 0 3 m64,
      .ld4 5 4 m32,
      .addI 6 2 1 m64,
      .shlI 7 6 2 m64,
      .addM 8 0 7 m64,
      .ld4 9 8 m32,
      .xor 0 5 9,
      .ret 0
    ]
    fns := #[⟨0, 10, 2, 1, 10⟩]
    fnNames := #["bcp_lits_affine2"]
  }
  let ppPre := packProg pPre
  let pFus := fuseAmode pPre
  let ppFus := packProg pFus
  let baseMem := (List.range 64).foldl
    (fun m i => m.insert (BitVec.ofNat 64 i) (0 : UInt8)) ∅
  -- ref = 2 -> lits[0] at (2 + 3) * 4 = 20, lits[1] at (2 + 4) * 4 = 24
  let mem0 :=
    match AVM.memStore baseMem 4 20 0x13572468 with
    | some m1 => (AVM.memStore m1 4 24 0x02461357).getD m1
    | none => baseMem
  let semOk :=
    match AVM.run pPre 32 (AVM.init pPre "bcp_lits_affine2" [0, 2] mem0),
          AVM.run pFus 32 (AVM.init pFus "bcp_lits_affine2" [0, 2] mem0) with
    | .done rs1 _, .done rs2 _ => rs1 == [0x13572468 ^^^ 0x02461357] && rs2 == rs1
    | _, _ => false
  ppPre.words[1 * 8]! == 7 && ppPre.words[5 * 8]! == 7 &&
    pFus.code == #[
      .ld4x 5 0 1 12 m32,
      .ld4x 9 0 1 16 m32,
      .xor 0 5 9,
      .ret 0
    ] &&
    checkPacked pFus ppFus && ppFus.cold.isEmpty &&
    ppFus.words[0]! == 160 && ppFus.words[8]! == 4 && semOk

-- Synthetic unit & execution tests for all 4 STDKERNEL-KISSAT-1 pure-Lean kernels
private def mkU32Mem (words : List UInt32) : ByteArray := Id.run do
  let mut ba := ByteArray.mk (Array.replicate (words.length * 4 + 64) 0)
  for (w, i) in words.zipIdx do
    let off := i * 4
    ba := ba.set! off w.toUInt8
    ba := ba.set! (off + 1) (w >>> 8).toUInt8
    ba := ba.set! (off + 2) (w >>> 16).toUInt8
    ba := ba.set! (off + 3) (w >>> 24).toUInt8
  return ba

private def rdU32Mem (ba : ByteArray) (idx : Nat) : UInt32 :=
  let off := idx * 4
  (ba.get! off).toUInt32 ||| ((ba.get! (off + 1)).toUInt32 <<< 8) |||
    ((ba.get! (off + 2)).toUInt32 <<< 16) ||| ((ba.get! (off + 3)).toUInt32 <<< 24)

private def mkHiFrame (nSlots : Nat) (vals : List (Nat × UInt64)) : ByteArray := Id.run do
  let mut hi := ByteArray.mk (Array.replicate (nSlots * 8) 0)
  for (s, v) in vals do
    let off := s * 8
    for k in [:8] do
      hi := hi.set! (off + k) (v >>> (k * 8).toUInt64).toUInt8
  return hi

private def rdHiSlot (hi : ByteArray) (s : Nat) : UInt64 := Id.run do
  let off := s * 8
  let mut acc : UInt64 := 0
  for k in [:8] do
    acc := acc ||| ((hi.get! (off + k)).toUInt64 <<< (k * 8).toUInt64)
  return acc

-- 1. `ScanKernel.u32Eq` (`postInc=true`) + 2. `MemKernel` (`dstIdxSub1=true`)
#guard
  let fn1 : FnInfo := { entry := 0, codeLen := 6, arity := 4, retCount := 1, numSlots := 6 }
  let sl1 : Array Instr := #[
    .ld4x 5 0 1 0 0xffffffff,
    .addI 1 1 1 0xffffffffffffffff,
    .jeq 5 2 4,
    .jult 1 3 0,
    .ret 1,
    .ret 1
  ]
  let live1 := Array.replicate 6 (Array.replicate 6 true |>.set! 5 false)
  let okScan :=
    match checkScanU32ShlEqAt fn1 sl1 live1 0 with
    | some d =>
      let mem := mkU32Mem [11, 22, 33, 44, 55]
      let hiHit := mkHiFrame 6 [(0, 0), (1, 0), (2, 33), (3, 5)]
      let hiMiss := mkHiFrame 6 [(0, 0), (1, 0), (2, 99), (3, 5)]
      let badLive := Array.replicate 6 (Array.replicate 6 true)
      if h1 : hiHit.size < USize.size then
        if h2 : hiMiss.size < USize.size then
          match execScanKernelHiLin (.u32ShlEq d) hiHit mem h1,
                execScanKernelHiLin (.u32ShlEq d) hiMiss mem h2 with
          | .ok ex1 hi1 _, .ok ex2 hi2 _ =>
            d.postInc && ex1 == 4 && rdHiSlot hi1 1 == 3 &&
              ex2 == 4 && rdHiSlot hi2 1 == 5 &&
              (checkScanU32ShlEqAt fn1 sl1 badLive 0).isNone
          | _, _ => false
        else false
      else false
    | none => false
  let fn2 : FnInfo := { entry := 0, codeLen := 7, arity := 3, retCount := 1, numSlots := 6 }
  let sl2 : Array Instr := #[
    .subI 2 1 1 0xffffffffffffffff,
    .shlI 2 2 2 0xffffffffffffffff,
    .addM 2 0 2 0xffffffffffffffff,
    .ld4x 5 0 1 0 0xffffffff,
    .st4 5 2,
    .incjlt 1 3 0,
    .ret 1
  ]
  let live2 := Array.replicate 7 (Array.replicate 6 false |>.set! 1 true)
  let okMem :=
    match checkMemKernelAt #[fn2] fn2 sl2 live2 0 with
    | some d =>
      let mem := mkU32Mem [10, 20, 30, 40, 50]
      let hi0 := mkHiFrame 6 [(0, 0), (1, 1), (3, 5)]
      if h : hi0.size < USize.size then
        match execMemKernelHi d hi0 mem h with
        | .ok _ hi' mem' =>
          d.dstIdxSub1 && rdHiSlot hi' 1 == 5 &&
            rdU32Mem mem' 0 == 20 && rdU32Mem mem' 1 == 30 &&
            rdU32Mem mem' 2 == 40 && rdU32Mem mem' 3 == 50 && rdU32Mem mem' 4 == 50
        | .fallback _ _ => false
      else false
    | none => false
  okScan && okMem

-- 3. `IndirectScanKernel.watchCount` + 4. `IndirectScanKernel.watchSkip` (`kl`-anchored)
#guard
  let fnC : FnInfo := { entry := 0, codeLen := 9, arity := 4, retCount := 1, numSlots := 9 }
  let slC : Array Instr := #[
    .ld4x 4 2 0 0 0xffffffff,
    .andI 5 4 0x80000000,
    .cmpI 1 6 5 0 32,
    .addI 7 0 1 0xffffffffffffffff,
    .addI 8 0 2 0xffffffffffffffff,
    .select 0 6 7 8,
    .addI 3 3 1 0xffffffff,
    .jult 0 1 0,
    .ret 3
  ]
  let liveC := Array.replicate 9 (#[true, true, true, true, false, false, false, false, false])
  let okWC :=
    match checkIndWatchCountAt fnC slC liveC 0 with
    | some wc =>
      -- [bin, large(2w), bin, large(2w)] = 6 words, 4 watches
      let mem :=
        mkU32Mem [0x80000001, 0x00000002, 0xdeadbeef, 0x80000003, 0x00000004, 0xcafebabe]
      let hi0 := mkHiFrame 9 [(0, 0), (1, 6), (2, 0), (3, 10)]
      if h : hi0.size < USize.size then
        match execIndWatchCountHi wc hi0 mem h with
        | .ok ex hi' _ =>
          ex == 8 && rdHiSlot hi' 0 == 6 && rdHiSlot hi' 3 == 14 &&
            (checkIndWatchCountAt fnC slC (Array.replicate 9 (Array.replicate 9 true)) 0).isNone
        | .fallback _ _ => false
      else false
    | none => false
  let fnS : FnInfo := { entry := 0, codeLen := 22, arity := 5, retCount := 1, numSlots := 10 }
  -- st=0..4, largeUnsat=5, kl=6..10, bin=11..17, binUnsat=18, bl=19..20, end=21
  let slS : Array Instr := #[
    .ld4x 5 3 0 0 0xffffffff,
    .jtst 5 0x80000000 11,
    .ld4x 6 3 0 4 0xffffffff,
    .addI 0 0 2 0xffffffffffffffff,
    .jvgt 4 5 6,
    .ret 0,
    .st4x 5 3 1 0,
    .st4x 6 3 1 4,
    .addI 1 1 2 0xffffffffffffffff,
    .jult 0 2 0,
    .jmp 21,
    .addI 0 0 1 0xffffffffffffffff,
    .andI 7 5 0x7fffffff,
    .addM 8 4 7 0xffffffffffffffff,
    .ld1 9 8 255,
    .st4x 5 3 1 0,
    .addI 1 1 1 0xffffffffffffffff,
    .jsgt8 9 19,
    .ret 9,
    .jult 0 2 0,
    .jmp 21,
    .ret 1
  ]
  let liveS := Array.replicate 22 (Array.replicate 10 false)
  let okWS :=
    match checkIndWatchSkipAt fnS slS liveS 6 with
    | some ws =>
      -- vals at byte 64: vals[0]=1 (sat), vals[1]=1 (sat), vals[2]=0 (unsat), vals[3]=255 (-1)
      let mem := (mkU32Mem [0, 0, 0, 0, 0x80000001, 0x00000000, 0x11112222, 0x80000002])
        |>.set! 64 1 |>.set! 65 1 |>.set! 66 0 |>.set! 67 255
      -- Case A (compaction q=0 < p=4 -> bin unsat at idx 7)
      let hiA := mkHiFrame 10 [(0, 4), (1, 0), (2, 8), (3, 0), (4, 64), (5, 0xaa), (6, 0xbb)]
      -- Case B (p == endV -> direct endOff)
      let hiB := mkHiFrame 10 [(0, 2), (1, 0), (2, 2), (3, 0), (4, 64), (5, 0xcc), (6, 0xdd)]
      if hA : hiA.size < USize.size then
        if hB : hiB.size < USize.size then
          match execIndWatchSkipHi ws hiA mem hA, execIndWatchSkipHi ws hiB mem hB with
          | .ok exA hiA' memA', .ok exB hiB' memB' =>
            ws.headerOff == 6 && exA == 18 &&
              rdHiSlot hiA' 0 == 8 && rdHiSlot hiA' 1 == 6 && rdHiSlot hiA' 9 == 0 &&
              rdU32Mem memA' 0 == 0xaa && rdU32Mem memA' 1 == 0xbb &&
              rdU32Mem memA' 2 == 0x80000001 && rdU32Mem memA' 5 == 0x80000002 &&
              exB == 21 && rdHiSlot hiB' 1 == 2 &&
              rdU32Mem memB' 0 == 0xcc && rdU32Mem memB' 1 == 0xdd &&
              (checkIndWatchSkipAt fnS slS (Array.replicate 22 (Array.replicate 10 true)) 6).isNone
          | _, _ => false
        else false
      else false
    | none => false
  okWC && okWS

-- 5. STDKERNEL-KISSAT-2A synthetic unit, execution, aliasing/cycle fallback & liveness tests:
--    `u32ByteScatter`, `u32Chase`, `u32PathCompress`, `u32PathCompress2`
#guard
  -- 5a. `u32ByteScatter` (direct `incjlt` + offset `addI32+jult` + aliasing fallback)
  let fnB1 : FnInfo := { entry := 0, codeLen := 6, arity := 4, retCount := 1, numSlots := 6 }
  let slB1 : Array Instr := #[
    .ld4x 4 2 0 0 0xffffffff,
    .addM 4 3 4 0xffffffffffffffff,
    .movI 5 0x2a,
    .st1 5 4,
    .incjlt 0 1 0,
    .ret 0
  ]
  let liveB1 := Array.replicate 6 (Array.replicate 6 true)
  let okScat :=
    match checkIndU32ByteScatterAt fnB1 slB1 liveB1 0 with
    | some d =>
      let mem := mkU32Mem [2, 5, 1, 7]
      let hiOk := mkHiFrame 6 [(0, 0), (1, 4), (2, 0), (3, 32)]
      let hiAlias := mkHiFrame 6 [(0, 0), (1, 4), (2, 0), (3, 0)]
      if h1 : hiOk.size < USize.size then
        if h2 : hiAlias.size < USize.size then
          match execIndU32ByteScatterHi d hiOk mem h1,
                execIndU32ByteScatterHi d hiAlias mem h2 with
          | .ok ex hi' mem', .fallback _ _ =>
            ex == 5 && rdHiSlot hi' 0 == 4 && rdHiSlot hi' 4 == 39 && rdHiSlot hi' 5 == 0x2a &&
              mem'.get! 34 == 0x2a && mem'.get! 37 == 0x2a &&
              mem'.get! 33 == 0x2a && mem'.get! 39 == 0x2a && mem'.get! 32 == 0
          | _, _ => false
        else false
      else false
    | none => false
  -- 5b. `u32Chase` (3-hop + already-root + OOB fallback)
  let fnCh : FnInfo := { entry := 0, codeLen := 5, arity := 2, retCount := 1, numSlots := 4 }
  let slCh : Array Instr := #[
    .ld4x 2 0 1 0 0xffffffff,
    .jeq 2 1 4,
    .mov 1 2,
    .jmp 0,
    .ret 1
  ]
  let liveCh := Array.replicate 5 (Array.replicate 4 true)
  let okChase :=
    match checkIndU32ChaseAt fnCh slCh liveCh 0 with
    | some d =>
      let mem := mkU32Mem [1, 2, 3, 3]
      let hi0 := mkHiFrame 4 [(0, 0), (1, 0)]
      let hiOob := mkHiFrame 4 [(0, 0), (1, 999)]
      if h1 : hi0.size < USize.size then
        if h2 : hiOob.size < USize.size then
          match execIndU32ChaseHi d hi0 mem h1, execIndU32ChaseHi d hiOob mem h2 with
          | .ok ex hi' _, .fallback _ _ =>
            ex == 4 && rdHiSlot hi' 1 == 3 && rdHiSlot hi' 2 == 3
          | _, _ => false
        else false
      else false
    | none => false
  -- 5c. `u32PathCompress` (form 1: 1-step & 3-step & cycle fallback)
  let fnP1 : FnInfo := { entry := 0, codeLen := 7, arity := 4, retCount := 1, numSlots := 6 }
  let slP1 : Array Instr := #[
    .st4x 1 0 2 0,
    .ld4x 4 0 3 0 0xffffffff,
    .jeq 4 1 6,
    .mov 2 3,
    .mov 3 4,
    .jmp 0,
    .ret 2
  ]
  let liveP1 := Array.replicate 7 (Array.replicate 6 true)
  let okP1 :=
    match checkIndU32PathCompressAt fnP1 slP1 liveP1 0 with
    | some d =>
      let mem3 := mkU32Mem [1, 2, 3, 3]
      let mem1 := mkU32Mem [1, 2, 2]
      let memCyc := mkU32Mem [1, 0, 2]
      let hi3 := mkHiFrame 6 [(0, 0), (1, 3), (2, 0), (3, 1)]
      let hi1 := mkHiFrame 6 [(0, 0), (1, 2), (2, 0), (3, 1)]
      let hiC := mkHiFrame 6 [(0, 0), (1, 2), (2, 0), (3, 1)]
      if h3 : hi3.size < USize.size then
        if h1 : hi1.size < USize.size then
          if hC : hiC.size < USize.size then
            match execIndU32PathCompressHi d hi3 mem3 h3,
                  execIndU32PathCompressHi d hi1 mem1 h1,
                  execIndU32PathCompressHi d hiC memCyc hC with
            | .ok ex3 hi3' m3', .ok ex1 hi1' m1', .fallback _ _ =>
              ex3 == 6 && rdU32Mem m3' 0 == 3 && rdU32Mem m3' 1 == 3 && rdU32Mem m3' 2 == 3 &&
                rdHiSlot hi3' 2 == 1 && rdHiSlot hi3' 3 == 2 && rdHiSlot hi3' 4 == 3 &&
                ex1 == 6 && rdU32Mem m1' 0 == 2 && rdHiSlot hi1' 4 == 2
            | _, _, _ => false
          else false
        else false
      else false
    | none => false
  -- 5d. `u32PathCompress2` (form 2: 3-step)
  let fnP2 : FnInfo := { entry := 0, codeLen := 7, arity := 3, retCount := 1, numSlots := 5 }
  let slP2 : Array Instr := #[
    .shlI 3 2 2 0xffffffffffffffff,
    .addM 3 0 3 0xffffffffffffffff,
    .ld4 2 3 0xffffffff,
    .jeq 2 1 6,
    .st4 1 3,
    .jmp 0,
    .ret 2
  ]
  let liveP2 := Array.replicate 7 (Array.replicate 5 true)
  let okP2 :=
    match checkIndU32PathCompress2At fnP2 slP2 liveP2 0 with
    | some d =>
      let mem := mkU32Mem [1, 2, 3, 3]
      let hi0 := mkHiFrame 5 [(0, 0), (1, 3), (2, 0)]
      if h : hi0.size < USize.size then
        match execIndU32PathCompress2Hi d hi0 mem h with
        | .ok ex hi' m' =>
          ex == 6 && rdU32Mem m' 0 == 3 && rdU32Mem m' 1 == 3 && rdU32Mem m' 2 == 3 &&
            rdHiSlot hi' 2 == 3 && rdHiSlot hi' 3 == 8
        | .fallback _ _ => false
      else false
    | none => false
  okScat && okChase && okP1 && okP2

-- 6. STDKERNEL-KISSAT-2A synthetic tests: `u32MaxSkip` & `u32MaxGuard` (incl. negative liveness)
#guard
  let fnMS : FnInfo := { entry := 0, codeLen := 9, arity := 6, retCount := 1, numSlots := 9 }
  let slMS : Array Instr := #[
    .ld4x 6 2 0 0 0xffffffff,
    .jeq 6 3 6,
    .lshrI 6 6 1,
    .ld4x 6 4 6 0 0xffffffff,
    .cmp 4 7 6 5 32,
    .select 5 7 6 5,
    .incjlt 0 1 0,
    .ret 5,
    .ret 5
  ]
  let liveMS := Array.replicate 9
    (#[true, true, true, true, true, true, false, false, true])
  let okMS :=
    match checkIndU32MaxSkipAt fnMS slMS liveMS 0 with
    | some d =>
      -- arr at 0: [2, 99(skip), 6, 4]; tbl at 32 (word 8): [0, 10, 50, 30]
      let mem := mkU32Mem [2, 99, 6, 4, 0, 0, 0, 0, 0, 10, 50, 30]
      let hi0 := mkHiFrame 9 [(0, 0), (1, 4), (2, 0), (3, 99), (4, 32), (5, 5)]
      let badLive := Array.replicate 9 (Array.replicate 9 true)
      if h : hi0.size < USize.size then
        match execIndU32MaxSkipHi d hi0 mem h with
        | .ok ex hi' _ =>
          ex == 7 && rdHiSlot hi' 0 == 4 && rdHiSlot hi' 5 == 50 &&
            (checkIndU32MaxSkipAt fnMS slMS badLive 0).isNone
        | .fallback _ _ => false
      else false
    | none => false
  let fnMG : FnInfo := { entry := 0, codeLen := 12, arity := 7, retCount := 1, numSlots := 9 }
  let slMG : Array Instr := #[
    .ld4x 7 2 0 0 0xffffffff,
    .ld1x 8 3 7 0 255,
    .jslt8 8 5,
    .mov 5 0,
    .jmp 10,
    .lshrI 7 7 1,
    .ld4x 7 4 7 0 0xffffffff,
    .cmp 4 8 7 6 32,
    .select 5 8 0 5,
    .select 6 8 7 6,
    .incjlt 0 1 0,
    .ret 5
  ]
  let liveMG := Array.replicate 12
    (#[true, true, true, true, true, true, true, false, false])
  let okMG :=
    match checkIndU32MaxGuardAt fnMG slMG liveMG 0 with
    | some d =>
      -- arr at 0: [0, 2, 4, 6]; tbl at 32 (word 8): [10, 40, 20, 30]
      -- vals at byte 64: vals[0]=0xff(-1), vals[2]=0xff(-1), vals[4]=0x01(+1), vals[6]=0xff(-1)
      let mem := (mkU32Mem [0, 2, 4, 6, 0, 0, 0, 0, 10, 40, 20, 30])
        |>.set! 64 0xff |>.set! 66 0xff |>.set! 68 0x01 |>.set! 70 0xff
      let hi0 := mkHiFrame 9 [(0, 0), (1, 4), (2, 0), (3, 64), (4, 32), (5, 99), (6, 0)]
      let badLive := Array.replicate 12 (Array.replicate 9 true)
      if h : hi0.size < USize.size then
        match execIndU32MaxGuardHi d hi0 mem h with
        | .ok ex hi' _ =>
          -- i=0: neg, lvl=10>0 -> best=0, max=10
          -- i=1: neg, lvl=40>10 -> best=1, max=40
          -- i=2: pos -> best=2, max=40
          -- i=3: neg, lvl=30<=40 -> best=2, max=40
          ex == 11 && rdHiSlot hi' 0 == 4 && rdHiSlot hi' 5 == 2 && rdHiSlot hi' 6 == 40 &&
            (checkIndU32MaxGuardAt fnMG slMG badLive 0).isNone
        | .fallback _ _ => false
      else false
    | none => false
  okMS && okMG

-- 7. PR-R67-2 synthetic test: Mode A Form A3 (`ld4x; jvge|jvgt; incjlt`, `sOff? = none`)
#guard
  let fnA3 : FnInfo := { entry := 0, codeLen := 5, arity := 4, retCount := 1, numSlots := 11 }
  let slGe : Array Instr := #[
    .ld4x 2 7 1 0 0xffffffff, .jvge 9 2 4, .incjlt 1 10 0, .ret 0, .ret 2
  ]
  let slGt : Array Instr := #[
    .ld4x 2 7 1 0 0xffffffff, .jvgt 9 2 4, .incjlt 1 10 0, .ret 0, .ret 2
  ]
  let liveA3 := Array.replicate 5 (Array.replicate 11 true)
  match checkIndirectScanAt fnA3 slGe liveA3 0, checkIndirectScanAt fnA3 slGt liveA3 0 with
  | some (.u32U8 dGe), some (.u32U8 dGt) =>
    let memHit := (mkU32Mem [0, 1, 2, 3])
      |>.set! 64 0xff |>.set! 65 0x00 |>.set! 66 0x01 |>.set! 67 0x80
    let memMiss := (mkU32Mem [0, 1, 2, 3])
      |>.set! 64 0xff |>.set! 65 0xff |>.set! 66 0xff |>.set! 67 0xff
    let hi0 := mkHiFrame 11 [(1, 0), (7, 0), (9, 64), (10, 4)]
    if h : hi0.size < USize.size then
      let cpsOk (d : IndU32U8Desc) (mem : ByteArray) (ex : Nat) (hi' : ByteArray) : Bool :=
        execIndU32U8HiCPS d hi0 mem h
          (fun exU hiC _ _ => exU.toNat == ex && hiC == hi') (fun _ _ _ => false)
      match execIndU32U8Hi dGe hi0 memHit h, execIndU32U8Hi dGe hi0 memMiss h,
            execIndU32U8Hi dGt hi0 memHit h with
      | .ok ex1 hi1 _, .ok ex2 hi2 _, .ok ex3 hi3 _ =>
        dGe.sOff?.isNone && dGe.cmpKind == 2 && dGt.sOff?.isNone && dGt.cmpKind == 3 &&
          ex1 == 4 && rdHiSlot hi1 1 == 1 && rdHiSlot hi1 2 == 1 && cpsOk dGe memHit ex1 hi1 &&
          ex2 == 3 && rdHiSlot hi2 1 == 4 && rdHiSlot hi2 2 == 3 && cpsOk dGe memMiss ex2 hi2 &&
          ex3 == 4 && rdHiSlot hi3 1 == 2 && rdHiSlot hi3 2 == 2 && cpsOk dGt memHit ex3 hi3
      | _, _, _ => false
    else false
  | _, _ => false


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [``ks_pack64_sound]

end LeanQbeTest.T.FastInterp.Pack64.Kissat
