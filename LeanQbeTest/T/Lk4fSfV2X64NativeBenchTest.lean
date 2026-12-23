/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbeTest.T.Lk4fSfV2X64Emit
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import LeanQbeTest.T.Lk4fSfV2X64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Native x86-64 Execution & Speed Benchmark of Compiled `670 KB` `lkSfV2KissatX64Img`
(`Lk4fSfV2X64NativeBenchTest`)

Strictly X64-isolated `[M6]` leaf test (`0` `public import`s, `checkEnvNoArm`, `<= std3`,
`0` `sorry`, `0` `axiom`, `0` `maxHeartbeats`, `0` new non-meta `structure`/`inductive`):
1. Verifies the kernel-built `670,104 B` `1,345`-fn Option-B V2 `RoCodeImage`
   (`lkSfV2KissatX64Img`), confirming `nxValid`, `CodeImage.checkValid`, `roRelocs.length = 2`,
   and exact byte/offset identity against `v2KissatLit` and `v2KissatPack`.
2. `mmap`s the exact `670,104 B` x86-64 machine-code bytes natively on x86-64 CPU, applies all
   `.data.rel.ro` `roRelocs`, enforces W^X (`mprotect` RW -> RX; RO NX for any pages beyond
   `rx_len`, with this `670,104 B` image's `.rodata` sharing the final 4 KiB page with tail
   `.text`), allocates an `8 MiB` arena slab + `8 B` `out_hits` + `16 MiB` stack (`>= 8 MiB`):
   - TRUE 1-input `lk_sf_v2_check_single_file_std3` (baked-in `.rodata` `mv_kissat`, `0` side
     inputs!) on `bs_kissat` (`rc = 0, hits = 1`), genuine `std3` axioms (`bsPropextOk`,
     `bsChoiceOk`, `bsQuotSoundOk`, `rc = 0`), and `10` negative security exploits (ALL
     rejected natively on x86-64 silicon: `rc != 0, hits = 0`).
   - Same `670,104 B` image (`lk_sf_v2_check_arena_native` with universal 5-arg `mv_nb5`) on all
     `11` real multi-gate BitVec circuits (`9` UNSAT + `2` SAT + `9`-theorem single-file bundle)
     from `Lk4fSfV2RepoKissatTest`, reporting exact native x86-64 `us`/`ms` vs `FastInterp.RB64`
     `ms` speedups!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64NativeBenchTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgLit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open Std.Tactic.BVDecide

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64NativeBenchTest"

/-- Zero-hypothesis witness tying the benchmarked `lkSfV2KissatX64Img` directly to the closed
`<= std3` kernel `lkSfV2KissatX64Built` proof (`nxValid`, `checkValid`, `2` `.data.rel.ro`
relocations, baked-in `mv_kissat`, `lk_sf_native_bin_table`). -/
theorem lkSfV2X64Bench_image_valid :
    lkSfV2KissatX64Built lkSfV2KissatX64Img ∧
    lkSfV2KissatX64Img.toCodeImage.checkValid lkSfV2RoExports =
      .ok lkSfV2KissatX64Img.toCodeImage ∧
    lkSfV2KissatX64Img.nxValid lkSfV2RoExports = true ∧
    lkSfV2KissatX64Img.roRelocs.length = 2 ∧
    lkSfV2KissatX64Img.text.size = v2KissatLit.len :=
  ⟨lkSfV2KissatX64Img_built, lkSfV2KissatX64Img_built.2.1, lkSfV2KissatX64Img_built.2.2.1,
   lkSfV2KissatX64Img_roMeta.1, lkSfV2KissatX64Img_size_eq.1⟩

meta section

/-! ## 1. `std3` Positive & Adversarial Security Fixtures -/

private def encRawDecls (names : List SfNameEnc) (rawLevels : List (List UInt8))
    (exprs : List SfExprEnc) (rawDecls : List (List UInt8)) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 rawLevels.length ++
  sfPu32 exprs.length ++ sfPu32 rawDecls.length ++
  names.flatMap sfEncName ++ rawLevels.flatten ++
  exprs.flatMap sfEncExpr ++ rawDecls.flatten

private def bsPropextOk : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Eq", .str 1 "refl", .str 0 "Iff", .str 3 "intro", .str 0 "propext"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "mp", .str 0 "mpr" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2, .bvar 3
    , .forallE 9 3 0, .forallE 8 2 6, .forallE 7 1 7
    , .const 1 [2], .app 9 3, .app 10 2, .app 11 2
    , .forallE 8 2 12, .forallE 7 1 13
    , .forallE 9 0 0, .forallE 8 0 15
    , .const 3 [], .app 17 5, .app 18 4
    , .forallE 11 3 5, .forallE 11 20 19, .forallE 10 3 3, .forallE 10 22 21
    , .forallE 9 0 23, .forallE 8 0 24
    , .app 17 3, .app 26 2
    , .const 1 [1], .app 28 0, .app 29 4, .app 30 3
    , .forallE 10 27 31, .forallE 9 0 32, .forallE 8 0 33 ]
    [ .inductDecl [6] 2 0 [(1, 8, [(2, 14)])]
    , .inductDecl [] 2 0 [(3, 16, [(4, 25)])]
    , .axDecl 5 [] 34 0 ]

private def bsChoiceOk : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Nonempty", .str 1 "intro", .str 0 "Classical", .str 3 "choice"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "h" ]
    [.zero, .param 5]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1
    , .forallE 6 1 0, .const 1 [1], .app 5 3, .forallE 7 2 6, .forallE 6 1 7
    , .app 5 2, .forallE 8 9 3, .forallE 6 1 10 ]
    [ .inductDecl [5] 1 0 [(1, 4, [(2, 8)])]
    , .axDecl 4 [5] 11 0 ]

private def bsQuotSoundOk : List UInt8 :=
  encRawDecls
    [ .anon, .str 0 "Eq", .str 1 "refl", .str 0 "Quot", .str 3 "mk", .str 3 "sound"
    , .str 0 "u", .str 0 "α", .str 0 "r", .str 0 "a", .str 0 "b", .str 0 "h" ]
    [sfEncLevel .zero, sfEncLevel (.succ 0), sfEncLevel (.param 6), sfPu8 2 ++ sfPu32 1 ++ sfPu32 2]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2, .bvar 3, .bvar 4
    , .forallE 10 3 0, .forallE 9 2 7, .forallE 7 1 8
    , .const 1 [2], .app 10 3, .app 11 2, .app 12 2
    , .forallE 9 2 13, .forallE 7 1 14
    , .const 3 [2], .const 4 [2], .app 16 6, .app 18 5
    , .app 17 6, .app 20 5, .app 21 4, .app 21 3
    , .const 1 [3], .app 24 19, .app 25 22, .app 26 23
    , .app 4 3, .app 28 2, .forallE 11 29 27, .forallE 10 4 30
    , .forallE 9 3 31, .forallE 8 8 32, .forallE 7 1 33 ]
    [ sfEncDecl (.inductDecl [6] 2 0 [(1, 9, [(2, 15)])])
    , sfPu8 4
    , sfEncDecl (.axDecl 5 [6] 34 0) ]

private def bsBadAxiomFalse : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "bad"]
    [.zero]
    [.sort 0, .const 1 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .axDecl 2 [] 1 0]

private def bsKissatEvilBaWrapper : List UInt8 :=
  let names := kwBaseNames "mk_bv_unsat" "kissat_unsat_ok" ++
    [.str 0 "evilBA", .str 0 "evil_20_eq_10"]
  let baseExprs :=
    kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
  let extraExprs : List KwExprEnc :=
    [ .base (.lam 17 2 31), .base (.const 26 []), .base (.litNatBig kissatSatProgNat)
    , .base (.app 85 86), .base (.app 62 87), .base (.app 88 33), .base (.app 89 34)
    , .base (.app 90 71), .base (.litNat 10), .base (.app 78 91), .base (.app 93 92)
    , .base (.app 82 92) ]
  kwEncLksfStream names kwBaseLevels (baseExprs ++ extraExprs)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 8 84 2 1 1, .thmDecl 27 [] 94 95])

private def bsKissatStub0Mismatch : List UInt8 :=
  mkNativeBinLksfStream "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_unsat" "kissat_unsat_ok" 0 20

private def bsDefFalseShadow : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "P", .str 0 "h", .str 0 "boom"]
    [.zero]
    [ .sort 0, .bvar 0, .bvar 1, .forallE 3 1 2, .forallE 2 0 3
    , .const 1 [], .lam 3 1 1, .lam 2 0 6 ]
    [.defnDecl 1 [] 0 4 2 1 1, .thmDecl 4 [] 5 7]

private def bsFakeNonemptyChoiceFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Nonempty", .str 0 "Classical", .str 3 "choice"
    , .str 0 "boom", .str 0 "u", .str 0 "α", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .param 6]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1, .forallE 7 1 0, .forallE 9 2 3
    , .forallE 8 0 5, .lam 7 1 6, .const 2 [1], .app 8 2, .forallE 10 9 3
    , .forallE 7 1 10, .const 1 [], .const 4 [0], .app 13 12
    , .lam 9 2 2, .lam 8 0 15, .app 14 16 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [6] 4 7 2 1 1
    , .axDecl 4 [6] 11 0, .thmDecl 5 [] 12 17 ]

private def bsFakeEqIffPropextFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Iff", .str 0 "Eq", .str 0 "propext", .str 0 "boom"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2, .const 1 []
    , .forallE 9 0 0, .forallE 8 0 6, .forallE 11 2 3, .forallE 10 0 8
    , .lam 9 0 9, .lam 8 0 10, .forallE 9 3 0, .forallE 8 2 12, .forallE 7 1 13
    , .lam 9 3 5, .lam 8 2 15, .lam 7 1 16, .const 2 [], .app 18 3, .app 19 2
    , .const 3 [1], .app 21 0, .app 22 4, .app 23 3
    , .forallE 12 20 24, .forallE 9 0 25, .forallE 8 0 26
    , .const 4 [], .app 28 5, .app 29 5, .lam 11 2 2, .lam 10 0 31, .app 30 32 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 7 11 2 1 1
    , .defnDecl 3 [6] 14 17 2 1 1, .axDecl 4 [] 27 0, .thmDecl 5 [] 5 33 ]

private def bsUnsafeDefBadLoop : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "badLoop"]
    [.zero]
    [.sort 0, .const 1 [], .const 2 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 1 2 2 1 0]

private def bsOpaqueBad : List UInt8 :=
  encRawDecls
    [.anon, .str 0 "False", .str 0 "bad"]
    [sfEncLevel .zero]
    [.sort 0, .const 1 [], .const 2 []]
    [ sfEncDecl (.inductDecl [] 0 0 [(1, 0, [])])
    , sfPu8 3 ++ sfEncCval 2 [] 1 ++ sfPu32 2 ++ sfPu8 0 ]

/-! ## 2. Real Multi-Gate BitVec Circuits (`bv_decide_qbe`) & Universal 5-Arg `nb5` Encoder -/

private def w0 : BVExpr 1 := .const 0#1
private def wAnd (x y : BVExpr 1) : BVExpr 1 := .bin x .and y
private def wOr (x y : BVExpr 1) : BVExpr 1 := .bin x .or y
private def wXor (x y : BVExpr 1) : BVExpr 1 := .bin x .xor y

private def extractBits {w : Nat} (e : BVExpr w) : Array (BVExpr 1) :=
  Array.ofFn fun (i : Fin w) => .extract i.val 1 e

private def joinBitsAux (bits : Array (BVExpr 1)) (lo len : Nat) : BVExpr len :=
  match len with
  | 0 => .const 0#0
  | 1 => bits.getD lo w0
  | n + 2 =>
    let half := (n + 2) / 2
    .append (joinBitsAux bits (lo + half) (n + 2 - half))
      (joinBitsAux bits lo half) (by omega)
termination_by len

private def fullAdder (a b cin : BVExpr 1) : BVExpr 1 × BVExpr 1 :=
  let p := wXor a b
  (wXor p cin, wOr (wAnd a b) (wAnd p cin))

private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
    out := out.push s
    c := c'
  return joinBitsAux out 0 w

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w := Id.run do
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) (if i == bugBit then w0 else c)
    out := out.push s
    c := c'
  return joinBitsAux out 0 w

private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk
    let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len
    let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0
      let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi)
      gs := gs.push (wAnd xi yi)
    let mut cs := Array.emptyWithCapacity (len + 1)
    cs := cs.push c
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do
        term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do
          acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      cs := cs.push (wOr curG term)
    for j in [:len] do
      out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0
  return joinBitsAux out 0 w

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private def realBvCases : List (String × Nat × Bool × BVLogicalExpr) :=
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1; let z16 : BVExpr 16 := .var 2
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  let x6 : BVExpr 6 := .var 0; let y6 : BVExpr 6 := .var 1; let z6 : BVExpr 6 := .var 2
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  [ ("unit_a1_xor_and_or_16", 16, true, bvNotEq
      (.bin (.bin (.bin x16 .and y16) .or (.bin x16 .and (.un .not y16))) .xor z16)
      (.bin x16 .xor z16))
  , ("unit_a2_add_xor_carry_8", 8, true, bvNotEq
      (.bin (.bin x8 .xor y8) .add (.shiftLeft (.bin x8 .and y8) (.const 1#8)))
      (.bin x8 .add y8))
  , ("unit_a3_or_sub_and_8", 8, true, bvNotEq
      (bvSub (.bin x8 .or y8) (.bin x8 .and y8)) (.bin x8 .xor y8))
  , ("bv_add_comm_8", 8, true, bvNotEq (.bin x8 .add y8) (.bin y8 .add x8))
  , ("bv_add_assoc_6", 6, true, bvNotEq
      (.bin (.bin x6 .add y6) .add z6) (.bin x6 .add (.bin y6 .add z6)))
  , ("bv_mul_comm_4", 4, true, bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4))
  , ("adder_rca_eq_add_8", 8, true, bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8))
  , ("adder_cla_eq_rca_4", 4, true, bvNotEq (bvClaAdd x4 y4 4) (bvRcaAdd x4 y4))
  , ("unit_d6_lt_xor_4", 4, true,
      let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
      let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
      let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
      let goal := bvNotEq (.bin x4 .xor y4) (.const 1#4)
      .gate .and (.gate .and h0 h1) (.gate .and hne goal))
  , ("sat_rca_bug_8", 8, false, bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8))
  , ("sat_add_neq_xor_8", 8, false, bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8))
  ]

private def nb5UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 "mk_any"
  , .str 0 "evalNativeBinRc", .str 0 "a", .str 0 "b", .str 0 "sym"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α"
  ] ++ extraThms.map (.str 0)

private def nb5UnivLevels : List SfLevelEnc :=
  [.zero, .succ 0, .param 22]

private def nb5UnivPreludeExprs : List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 15 2 2)
  , .base (.const 5 []), .base (.forallE 15 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 15 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 16 11 0)
  , .base (.forallE 15 10 15), .base (.forallE 23 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 15 10 21)
  , .base (.forallE 23 14 22), .base (.forallE 20 6 0), .base (.forallE 19 7 24)
  , .base (.forallE 18 7 25), .base (.forallE 17 4 26), .base (.const 12 [])
  , .base (.app 28 13), .base (.app 29 12), .base (.app 30 11), .base (.app 31 10)
  , .base (.forallE 20 6 32), .base (.forallE 19 7 33), .base (.forallE 18 7 34)
  , .base (.forallE 17 4 35)
  , .base (.forallE 21 32 6), .base (.forallE 20 6 37), .base (.forallE 19 7 38)
  , .base (.forallE 18 7 39), .base (.forallE 17 4 40)
  , .base (.litNat 0), .base (.lam 21 32 42), .base (.lam 20 6 43)
  , .base (.lam 19 7 44), .base (.lam 18 7 45), .base (.lam 17 4 46)
  , .base (.const 14 []), .base (.const 13 []), .litStr "bv_solve_bytes_buf"
  , .base (.const 10 [1]), .base (.const 11 [1]) ]

private def nb5UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])]
  , .inductDecl [22] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 36)])]
  , .defnDecl 14 [] 41 47 2 2 1 ]

private def mkNb5UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0, .defn 7 [] 1 2 2 1 1
    , .induct 8 [] 1 0 0 [8] [9] 0 0, .ctor 9 [] 8 8 0 0 1 0
    , .induct 12 [] 27 0 4 [12] [13] 0 0, .ctor 13 [] 36 12 0 0 4 0
    , .defn 14 [] 41 47 2 2 1 ]
  kwEncLkmvBlob (nb5UnivNames []) nb5UnivLevels nb5UnivPreludeExprs
    { evalWpName := 14, csHead := 28, pins := pins }

private def benchNatLimbs64 (n : Nat) : List Nat :=
  let rec go (k : Nat) (acc : List Nat) : List Nat :=
    if h : k = 0 then acc.reverse
    else go (k / 0x10000000000000000) ((k % 0x10000000000000000) :: acc)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
  if n == 0 then [0] else go n []

private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := benchNatLimbs64 n
    sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64
  | other => kwEncExpr other

private def kwEncLksfStreamFull (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExprFull ++ decls.flatMap sfEncDecl

private def mkNb5UnivLksfMulti
    (claims : List (String × List UInt8 × List UInt8 × Nat × Nat)) : List UInt8 := Id.run do
  let names := nb5UnivNames (claims.map (·.1))
  let mut exprs := nb5UnivPreludeExprs
  let mut decls := nb5UnivPreludeDecls
  let mut thmIdx := 24
  for (_, progBs, cfgBs, workCap, claimRet) in claims do
    let b0Nat := encodeBytes progBs
    let b1Nat := encodeBytes cfgBs
    let base := exprs.length
    let addEs : List KwExprEnc :=
      [ .base (.litNatBig b0Nat), .base (.app 9 (base + 0))
      , .base (.litNatBig b1Nat), .base (.app 9 (base + 2))
      , .base (.litNat workCap)
      , .base (.app 49 50), .base (.app (base + 5) (base + 1))
      , .base (.app (base + 6) (base + 3)), .base (.app (base + 7) (base + 4))
      , .base (.app 48 50), .base (.app (base + 9) (base + 1))
      , .base (.app (base + 10) (base + 3)), .base (.app (base + 11) (base + 4))
      , .base (.app (base + 12) (base + 8))
      , .base (.litNat claimRet)
      , .base (.app 51 6), .base (.app (base + 15) (base + 13))
      , .base (.app (base + 16) (base + 14))
      , .base (.app 52 6), .base (.app (base + 18) (base + 14)) ]
    exprs := exprs ++ addEs
    decls := decls ++ [.thmDecl thmIdx [] (base + 17) (base + 19)]
    thmIdx := thmIdx + 1
  return kwEncLksfStreamFull names nb5UnivLevels exprs decls

/-! ## 3. Native x86-64 `mmap` + `roRelocs` + W^X `mprotect` + `16 MiB`-Stack C Runner -/

private def mkNativeX64BenchC : String :=
  String.intercalate "\n"
    [ "#define _GNU_SOURCE"
    , "#include <errno.h>"
    , "#include <inttypes.h>"
    , "#include <pthread.h>"
    , "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "#include <string.h>"
    , "#include <sys/mman.h>"
    , "#include <time.h>"
    , "typedef uint64_t (*sf_std3_fn)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint64_t (*sf_arena_fn)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "static uint64_t ns_now(void) {"
    , "  struct timespec ts;"
    , "  clock_gettime(CLOCK_MONOTONIC, &ts);"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;"
    , "}"
    , "static uint8_t *read_all(const char *path, size_t *out_len) {"
    , "  FILE *f = fopen(path, \"rb\");"
    , "  if (!f) { fprintf(stderr, \"open failed: %s\\n\", path); exit(2); }"
    , "  if (fseek(f, 0, SEEK_END) != 0) exit(3);"
    , "  long sz = ftell(f);"
    , "  if (sz < 0) exit(4);"
    , "  rewind(f);"
    , "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 16);"
    , "  if (!buf) exit(5);"
    , "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(6);"
    , "  fclose(f);"
    , "  *out_len = (size_t)sz;"
    , "  return buf;"
    , "}"
    , "typedef struct {"
    , "  uint8_t *base; uint64_t std3_off; uint64_t arena_off;"
    , "  const char *manifest_path; const char *mv_path;"
    , "} BenchCtx;"
    , "static void *bench_worker(void *arg) {"
    , "  BenchCtx *ctx = (BenchCtx *)arg;"
    , "  sf_std3_fn fn_std3 = (sf_std3_fn)(void *)(ctx->base + ctx->std3_off);"
    , "  sf_arena_fn fn_arena = (sf_arena_fn)(void *)(ctx->base + ctx->arena_off);"
    , "  const size_t slab_len = 8ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)mmap(NULL, slab_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (slab == MAP_FAILED) { perror(\"mmap slab\"); exit(20); }"
    , "  size_t mv_len = 0;"
    , "  uint8_t *mv_buf = read_all(ctx->mv_path, &mv_len);"
    , "  FILE *mf = fopen(ctx->manifest_path, \"r\");"
    , "  if (!mf) { perror(\"open manifest\"); exit(21); }"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char name[128], mode[32], fpath[512];"
    , "    int expect_ok = 0, expect_hits = 0, iters = 1;"
    , "    if (sscanf(line, \"%127s %31s %d %d %d %511s\","
    , "               name, mode, &expect_ok, &expect_hits, &iters, fpath) != 6) continue;"
    , "    size_t flen = 0;"
    , "    uint8_t *fbuf = read_all(fpath, &flen);"
    , "    uint64_t rc = 0, hits = 0, leaked = 0, min_ns = UINT64_MAX, sum_ns = 0;"
    , "    for (int it = 0; it < iters; it++) {"
    , "      memset(slab, 0, slab_len);"
    , "      uint64_t out_hits = 0, t0 = ns_now();"
    , "      if (strcmp(mode, \"std3\") == 0) {"
    , "        rc = fn_std3((uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "                     (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                     (uint64_t)(uintptr_t)&out_hits);"
    , "      } else {"
    , "        rc = fn_arena((uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "                      (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                      (uint64_t)(uintptr_t)mv_buf, (uint64_t)(uintptr_t)&out_hits);"
    , "      }"
    , "      uint64_t dt = ns_now() - t0;"
    , "      hits = out_hits;"
    , "      memcpy(&leaked, slab + 1576, sizeof(uint64_t));"
    , "      if (dt < min_ns) min_ns = dt;"
    , "      sum_ns += dt;"
    , "      if (leaked != 0ULL) {"
    , "        fprintf(stderr, \"LEAK on %s: leaked=%\" PRIu64 \"\\n\", name, leaked);"
    , "        exit(30);"
    , "      }"
    , "      if ((expect_ok && rc != 0ULL) || (!expect_ok && rc == 0ULL)) {"
    , "        fprintf(stderr, \"RC MISMATCH on %s (%s): expect_ok=%d rc=%\" PRIu64 \"\\n\","
    , "                name, mode, expect_ok, rc);"
    , "        exit(31);"
    , "      }"
    , "      if (expect_hits >= 0 && hits != (uint64_t)expect_hits) {"
    , "        fprintf(stderr, \"HITS MISMATCH on %s (%s): expect=%d got=%\" PRIu64 \"\\n\","
    , "                name, mode, expect_hits, hits);"
    , "        exit(32);"
    , "      }"
    , "    }"
    , "    uint64_t avg_ns = sum_ns / (uint64_t)(iters > 0 ? iters : 1);"
    , "    printf(\"RESULT %s %s %\" PRIu64 \" %\" PRIu64 \" %\" PRIu64"
    , "           \" %d %\" PRIu64 \" %\" PRIu64 \"\\n\","
    , "           name, mode, rc, hits, leaked, iters, min_ns, avg_ns);"
    , "    free(fbuf);"
    , "  }"
    , "  fclose(mf); free(mv_buf); munmap(slab, slab_len);"
    , "  return NULL;"
    , "}"
    , "int main(int argc, char **argv) {"
    , "  if (argc < 9) { fprintf(stderr, \"usage\\n\"); return 1; }"
    , "  const char *img_path = argv[1];"
    , "  uint64_t code_size = strtoull(argv[2], NULL, 10);"
    , "  uint64_t ro_off = strtoull(argv[3], NULL, 10);"
    , "  uint64_t std3_off = strtoull(argv[4], NULL, 10);"
    , "  uint64_t arena_off = strtoull(argv[5], NULL, 10);"
    , "  const char *reloc_path = argv[6];"
    , "  const char *mv_path = argv[7];"
    , "  const char *manifest_path = argv[8];"
    , "  size_t img_len = 0;"
    , "  uint8_t *raw = read_all(img_path, &img_len);"
    , "  size_t map_len = (img_len + 4095ULL) & ~4095ULL;"
    , "  uint8_t *base = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (base == MAP_FAILED) { perror(\"mmap img\"); return 10; }"
    , "  memcpy(base, raw, img_len); free(raw);"
    , "  FILE *rf = fopen(reloc_path, \"r\");"
    , "  if (!rf) { perror(\"open relocs\"); return 11; }"
    , "  uint64_t patch_off = 0, target_off = 0; int64_t addend = 0; int n_relocs = 0;"
    , "  while (fscanf(rf, \"%\" SCNu64 \" %\" SCNu64 \" %\" SCNd64,"
    , "                &patch_off, &target_off, &addend) == 3) {"
    , "    if (patch_off < ro_off || patch_off + 8 > img_len) return 12;"
    , "    uint64_t cur = 0;"
    , "    memcpy(&cur, base + patch_off, 8);"
    , "    if (cur != 0ULL) { fprintf(stderr, \"non-zero reloc slot\\n\"); return 13; }"
    , "    uint64_t addr = (uint64_t)(uintptr_t)base + target_off + (uint64_t)addend;"
    , "    memcpy(base + patch_off, &addr, 8);"
    , "    n_relocs++;"
    , "  }"
    , "  fclose(rf);"
    , "  size_t rx_len = (code_size + 4095ULL) & ~4095ULL;"
    , "  if (rx_len > map_len) rx_len = map_len;"
    , "  if (mprotect(base, rx_len, PROT_READ | PROT_EXEC) != 0) {"
    , "    perror(\"mprotect RX\"); return 14;"
    , "  }"
    , "  if (rx_len < map_len) {"
    , "    if (mprotect(base + rx_len, map_len - rx_len, PROT_READ) != 0) {"
    , "      perror(\"mprotect RO\"); return 15;"
    , "    }"
    , "  }"
    , "  printf(\"IMG_READY len=%zu code=%\" PRIu64 \" ro=%\" PRIu64 \" relocs=%d rx=%zu\\n\","
    , "         img_len, code_size, ro_off, n_relocs, rx_len);"
    , "  pthread_t th; pthread_attr_t attr;"
    , "  pthread_attr_init(&attr);"
    , "  if (pthread_attr_setstacksize(&attr, 16ULL * 1024ULL * 1024ULL) != 0) {"
    , "    perror(\"pthread_attr_setstacksize\"); return 16;"
    , "  }"
    , "  BenchCtx ctx = { base, std3_off, arena_off, manifest_path, mv_path };"
    , "  if (pthread_create(&th, &attr, bench_worker, &ctx) != 0) {"
    , "    perror(\"pthread_create\"); return 17;"
    , "  }"
    , "  pthread_join(th, NULL); pthread_attr_destroy(&attr);"
    , "  munmap(base, map_len);"
    , "  printf(\"NATIVE_X64_BENCH_ALL_OK\\n\");"
    , "  return 0;"
    , "}" ] ++ "\n"

/-! ## 4. `FastInterp.RB64` Reference Harness & Live Native x86-64 Benchmark Driver -/

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "cc"
  | none => pure "cc"

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def runRb64Bench (prog : FastInterp.Prog) (zeroSlab : Mem 64) (roBs : List UInt8)
    (slabLen : Nat) (entry : String) (fileBs : List UInt8) (mvBs? : Option (List UInt8))
    (stepCap : Nat := 400000000) : IO (Nat × Nat × Nat × Nat) := do
  let slabAddr : Nat := 0x10000
  let inAddr : Nat := 0x200000
  let mvAddr : Nat := 0x300000
  let auxAddr : Nat := 0x4000
  let mBase := ((zeroSlab.union (roBs.At (BitVec.ofNat 64 0x1000_0000))).union
    (fileBs.At (BitVec.ofNat 64 inAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 auxAddr))
  let (m0, args) := match mvBs? with
    | none =>
      (mBase, [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
              , UInt64.ofNat fileBs.length, UInt64.ofNat auxAddr ])
    | some mv =>
      (mBase.union (mv.At (BitVec.ofNat 64 mvAddr)),
       [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
       , UInt64.ofNat fileBs.length, UInt64.ofNat mvAddr, UInt64.ofNat auxAddr ])
  let t0 ← IO.monoMsNow
  let (vs, mF) ← match FastInterp.AVM.run prog stepCap
      (FastInterp.AVM.init prog entry args m0) with
    | .done vs m' => pure (vs, m')
    | _ => throw (IO.userError s!"RB64 {entry} did not terminate cleanly")
  let t1 ← IO.monoMsNow
  let [rc] := vs | throw (IO.userError s!"RB64 {entry} arity mismatch")
  let hits := readU64Mem mF (BitVec.ofNat 64 auxAddr)
  let leaked := readU64Mem mF (BitVec.ofNat 64 (slabAddr + 1576))
  return (rc.toNat, hits, leaked, t1 - t0)

private def fmtUs (ns : Nat) : String :=
  let us10 := ns / 100
  s!"{us10 / 10}.{us10 % 10}us"

private def fmtMs (ns : Nat) : String :=
  let ms100 := ns / 10000
  s!"{ms100 / 100}.{if ms100 % 100 < 10 then "0" else ""}{ms100 % 100}ms"

private def fmtSpeedup (rbMs : Nat) (natNs : Nat) : String :=
  if natNs == 0 then "inf"
  else
    let rbNs := rbMs * 1000000
    let x10 := (rbNs * 10) / natNs
    s!"{x10 / 10}.{x10 % 10}x"

private def writeListU8 (path : System.FilePath) (bs : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path (ByteArray.mk bs.toArray)

private def readEnvNat (env : Lean.Environment) (nm : Lean.Name) : Lean.CoreM Nat := do
  let some (.defnInfo di) := env.find? nm | throwError "missing def {nm}"
  match di.value with
  | .lit (.natVal n) => return n
  | _ => throwError "expected nat lit for {nm}"

private partial def parseExprStrNatList (e : Lean.Expr) : Lean.CoreM (List (String × Nat)) := do
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl := e.getArg! 2
    if hd.isAppOfArity ``Prod.mk 4 then
      let s ← match hd.getArg! 2 with
        | .lit (.strVal sv) => pure sv
        | other => throwError "expected str lit in fnEntries, got {other}"
      let n ← match hd.getArg! 3 with
        | .lit (.natVal nv) => pure nv
        | other => throwError "expected nat lit in fnEntries, got {other}"
      return (s, n) :: (← parseExprStrNatList tl)
    else throwError "expected Prod.mk in fnEntries, got {hd}"
  throwError "expected List in fnEntries, got {e}"

#eval show Lean.CoreM Unit from do
  -- 1. Extract exact kernel-verified 670,104 B `lkSfV2KissatX64Img` (`v2KissatImg.roImg`)
  let tAsm0 ← IO.monoMsNow
  let env ← Lean.getEnv
  let textNat ← readEnvNat env ``v2KissatLit.textNat
  let totLen ← readEnvNat env ``v2KissatLit.len
  let codeSz ← readEnvNat env ``v2KissatPack.codeSize
  let roSt ← readEnvNat env ``v2KissatPack.roStart
  let fnEntries ← match env.find? `LeanQbeTest.T.Lk4fSfV2KissatImgBuilt.v2KissatImg.fnEntries with
    | some (.defnInfo di) => parseExprStrNatList di.value
    | _ => throwError "missing v2KissatImg.fnEntries in env"
  let (roSt', _, roEntries, roRelocs) ← match packRodataDirsX64 codeSz lkSfV2KissatRoDefs with
    | .ok r => pure r
    | .error e => throwError "packRodataDirsX64 failed: {e}"
  if roSt' != roSt then
    throwError "roStart mismatch: packRodataDirsX64={roSt'} vs v2KissatPack.roStart={roSt}"
  let img : RoCodeImage :=
    Lk4fSingleFileRoImgExistBase.RoCodeImage.ofNat .x86_64
      textNat codeSz roSt fnEntries roEntries roRelocs
  let tAsm1 ← IO.monoMsNow
  match img.toCodeImage.checkValid lkSfV2RoExports with
  | .ok _ => pure ()
  | .error e => throwError "CodeImage.checkValid failed: {e}"
  if !img.nxValid lkSfV2RoExports then
    throwError "RoCodeImage.nxValid failed on lkSfV2KissatX64Img"
  if !img.relocsValid true then
    throwError "RoCodeImage.relocsValid true failed"
  if !checkRoImgConformsAt img lkSfV2KissatRoDefs then
    throwError "checkRoImgConformsAt failed on lkSfV2KissatX64Img"
  if img.text.size != totLen || img.codeSize != codeSz ||
      img.rodataOff != roSt || img.roRelocs.length != 2 then
    throwError "lkSfV2KissatX64Img metadata mismatch: size={img.text.size} vs {totLen}"
  let some std3Off := img.entry? "lk_sf_v2_check_single_file_std3"
    | throwError "missing entry lk_sf_v2_check_single_file_std3"
  let some arenaOff := img.entry? "lk_sf_v2_check_arena_native"
    | throwError "missing entry lk_sf_v2_check_arena_native"
  for sym in ["lk_sf_native_bin_table", "lk_sf_native_bin_count", "lk_sf_nb_trig_bv_solve",
              "lk_sf_v2_builtin_mv_bytes", "lk_sf_v2_builtin_mv_len_val"] do
    if (img.roEntry? sym).isNone then
      throwError "missing .rodata symbol {sym}"
  -- Resolve all 2 `.data.rel.ro` relocations against `img`
  let mut relocLines : List String := []
  for r in img.roRelocs do
    let tgtOff ← if r.isCode then
        match img.entry? r.target with
        | some o => pure o
        | none => throwError "unresolved code reloc target {r.target}"
      else
        match img.roEntry? r.target with
        | some o => pure o
        | none => throwError "unresolved rodata reloc target {r.target}"
    relocLines := relocLines ++ [s!"{img.rodataOff + r.offset} {tgtOff} {r.addend.toInt}"]
  IO.println s!"=== LK4F SF-V2 NATIVE X86-64 BENCHMARK (lkSfV2KissatX64Img) ==="
  IO.println s!"  Image verified: text={img.text.size}B code={img.codeSize}B \
    rodataOff={img.rodataOff}B roRelocs={img.roRelocs.length} \
    nxValid=true checkValid=ok (asm={tAsm1 - tAsm0}ms)"
  -- 2. Prepare BitVec circuits (universal 5-arg `nb5`) + 9-circuit single-file bundle
  let cfgBs := kissatFuelBytes
  let workCap : Nat := 262144
  let mvNb5 := mkNb5UnivPinsBlob
  let mut bvCases : List (String × Nat × Bool × List UInt8 × Nat) := []
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  for (cname, bits, expectUnsat, expr) in realBvCases do
    let some ws := BVProg.encode expr | throwError "BVProg.encode failed on {cname}"
    let progBs := BVProg.wordsToBytesLE ws
    let lksf := mkNb5UnivLksfMulti [(s!"thm5_{cname}", progBs, cfgBs, workCap, 20)]
    bvCases := bvCases ++ [(cname, bits, expectUnsat, lksf, progBs.length)]
    if expectUnsat then
      unsatClaims := unsatClaims ++ [(s!"thm5_{cname}", progBs, cfgBs, workCap, 20)]
  let lksfBundle9 := mkNb5UnivLksfMulti unsatClaims
  let some firstBv := bvCases.find? (fun x => x.1 == "bv_add_comm_8")
    | throwError "missing bv_add_comm_8"
  -- 3. Test corpus: (name, mode, expectOk, expectHits, iters, bytes)
  let std3Cases : List (String × String × Bool × Int × Nat × List UInt8) :=
    [ ("bs_kissat", "std3", true, 1, 20, bs_kissat)
    , ("bs_kissat_prelude", "std3", true, 0, 20, bs_kissat_prelude)
    , ("bsPropextOk", "std3", true, 0, 20, bsPropextOk)
    , ("bsChoiceOk", "std3", true, 0, 20, bsChoiceOk)
    , ("bsQuotSoundOk", "std3", true, 0, 20, bsQuotSoundOk)
    , ("exploit_BadAxiomFalse", "std3", false, 0, 10, bsBadAxiomFalse)
    , ("exploit_kissat_sorry", "std3", false, 0, 10, bs_kissat_sorry)
    , ("exploit_evil_ba_wrapper", "std3", false, 0, 10, bsKissatEvilBaWrapper)
    , ("exploit_stub0_mismatch", "std3", false, 0, 10, bsKissatStub0Mismatch)
    , ("exploit_def_false_shadow", "std3", false, 0, 10, bsDefFalseShadow)
    , ("exploit_sat_forged", "std3", false, 0, 10, bs_kissat_sat_forged)
    , ("exploit_unpinned", "std3", false, 0, 10, bs_kissat_unpinned)
    , ("exploit_bad_hdr", "std3", false, 0, 10, bs_kissat_bad_hdr)
    , ("exploit_FakeNonemptyChoice", "std3", false, 0, 10, bsFakeNonemptyChoiceFalse)
    , ("exploit_FakeEqIffPropext", "std3", false, 0, 10, bsFakeEqIffPropextFalse)
    , ("exploit_UnsafeDefBadLoop", "std3", false, 0, 10, bsUnsafeDefBadLoop)
    , ("exploit_OpaqueBad", "std3", false, 0, 10, bsOpaqueBad)
    , ("pin_guard_nb5_on_mv_kissat", "std3", false, 0, 5, firstBv.2.2.2.1) ]
  let arenaCases : List (String × String × Bool × Int × Nat × List UInt8) :=
    bvCases.map (fun (cname, _, expectUnsat, lksf, _) =>
      (cname, "arena", expectUnsat, 1, 10, lksf)) ++
    [("bundle_9_unsat_circuits", "arena", true, 9, 5, lksfBundle9)]
  let allCases := std3Cases ++ arenaCases
  -- 4. Execute natively on real x86-64 CPU (`mmap` + `roRelocs` + W^X `mprotect` + 16 MiB stack)
  let archOut ← runCmdChecked "uname" #["-m"]
  let mut nativeResults : Std.HashMap String (String × Nat × Nat × Nat × Nat × Nat) := {}
  if archOut.trimAscii.toString != "x86_64" then
    throwError "expected x86_64 host for native bench, got {archOut.trimAscii}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v2_x64_bench_{stamp}"
  IO.FS.createDirAll dir
  try
    let imgPath := dir / "lk_sf_v2_kissat_x64.bin"
    IO.FS.writeBinFile imgPath img.text
    let relocPath := dir / "relocs.txt"
    IO.FS.writeFile relocPath (String.intercalate "\n" relocLines ++ "\n")
    let mvPath := dir / "mv_nb5.bin"
    writeListU8 mvPath mvNb5
    let mut mfLines : List String := []
    for (name, mode, expectOk, expectHits, iters, bs) in allCases do
      let fpath := dir / s!"case_{name}.lksf"
      writeListU8 fpath bs
      let okFlag := if expectOk then "1" else "0"
      mfLines := mfLines ++ [s!"{name} {mode} {okFlag} {expectHits} {iters} {fpath}"]
    let mfPath := dir / "manifest.txt"
    IO.FS.writeFile mfPath (String.intercalate "\n" mfLines ++ "\n")
    let cPath := dir / "bench_runner.c"
    IO.FS.writeFile cPath mkNativeX64BenchC
    let binPath := dir / "bench_runner"
    let cc ← resolveCc
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pthread"
       , cPath.toString, "-o", binPath.toString ]
    let runOut ← runCmdChecked binPath.toString
      #[ imgPath.toString, toString img.codeSize, toString img.rodataOff
       , toString std3Off, toString arenaOff, relocPath.toString
       , mvPath.toString, mfPath.toString ]
    let mut sawAllOk := false
    for line in runOut.splitOn "\n" do
      if line.startsWith "IMG_READY" then
        IO.println s!"  Native loader: {line}"
      else if line == "NATIVE_X64_BENCH_ALL_OK" then
        sawAllOk := true
      else if line.startsWith "RESULT " then
        let parts := line.splitOn " "
        if parts.length == 9 then
          let nm := parts[1]!
          let md := parts[2]!
          let rc := parts[3]!.toNat!
          let hits := parts[4]!.toNat!
          let leaked := parts[5]!.toNat!
          let minNs := parts[7]!.toNat!
          let avgNs := parts[8]!.toNat!
          nativeResults := nativeResults.insert nm (md, rc, hits, leaked, minNs, avgNs)
    if !sawAllOk || nativeResults.size != allCases.length then
      throwError "native runner incomplete: sawAllOk={sawAllOk}, \
        got={nativeResults.size}/{allCases.length}\n{runOut}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()
  -- 5. Print TRUE 1-input `std3` & Security Exploit Rejection Table (Native x86-64)
  IO.println "=== A. TRUE 1-INPUT `lk_sf_v2_check_single_file_std3` (NATIVE x86-64 CPU) ==="
  for (name, _, expectOk, _, iters, bs) in std3Cases do
    let some (_, rc, hits, leaked, minNs, avgNs) := nativeResults[name]?
      | throwError "missing native result for {name}"
    let tag := if expectOk then "ACCEPT" else "REJECT"
    IO.println s!"  [{tag}] {name} ({bs.length}B): rc={rc} hits={hits} leaked={leaked} \
      min={fmtUs minNs} avg={fmtUs avgNs} ({fmtMs avgNs}, {iters}x)"
  -- 6. Head-to-head `FastInterp.RB64` vs Native x86-64 CPU Speedup Benchmark!
  IO.println "=== B. NATIVE x86-64 CPU vs `FastInterp.RB64` SPEEDUP BENCHMARK ==="
  let allFns := lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns
  let modDef : LeanQbe.T.Module :=
    { fns := allFns, externs := [], exits := [], rodata := lkSfV2KissatRoDefs }
  let prog ← match FastInterp.RB64.compileModuleRoOpt modDef
      0x1000_0000 0x2000_0000 true true true with
    | .ok p => pure p
    | .error e => throwError "RB64 compile failed: {repr e}"
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes modDef 0x1000_0000 with
    | .ok r => pure r
    | .error e => throwError "materializeRodataBytes failed: {e}"
  let roBs := roBA.data.toList
  let slabLen : Nat := 524288
  let zeroSlab : Mem 64 := (List.replicate slabLen (0 : UInt8)).At (BitVec.ofNat 64 0x10000)
  -- Compare `bs_kissat` (1-input std3)
  let (rbRc, rbHits, rbLeak, rbMs) ←
    runRb64Bench prog zeroSlab roBs slabLen "lk_sf_v2_check_single_file_std3" bs_kissat none
  let some (_, nRc, nHits, _, nMin, nAvg) := nativeResults["bs_kissat"]?
    | throwError "missing bs_kissat native result"
  if rbRc != nRc || rbHits != nHits || rbLeak != 0 then
    throwError "parity mismatch on bs_kissat: rb=({rbRc},{rbHits}) nat=({nRc},{nHits})"
  IO.println s!"  [1-input std3] bs_kissat ({bs_kissat.length}B): rc={nRc} hits={nHits} | \
    x64={fmtUs nAvg} (min {fmtUs nMin}) vs RB64={rbMs}ms => speedup={fmtSpeedup rbMs nAvg}"
  -- Compare ALL 11 real multi-gate BitVec circuits + 9-circuit single-file bundle!
  let mut totNatNs : Nat := 0
  let mut totRbMs : Nat := 0
  for (cname, bits, expectUnsat, lksf, bvpLen) in bvCases do
    let (rRc, rHits, rLeak, rMs) ←
      runRb64Bench prog zeroSlab roBs slabLen "lk_sf_v2_check_arena_native" lksf (some mvNb5)
    let some (_, cRc, cHits, _, cMin, cAvg) := nativeResults[cname]?
      | throwError "missing native result for {cname}"
    if rRc != cRc || rHits != cHits || rLeak != 0 then
      throwError "parity mismatch on {cname}: rb=({rRc},{rHits}) nat=({cRc},{cHits})"
    totNatNs := totNatNs + cAvg
    totRbMs := totRbMs + rMs
    let kind := if expectUnsat then "UNSAT" else "SAT  "
    IO.println s!"  [{kind} {bits}b] {cname} (bvp1={bvpLen}B, lksf={lksf.length}B): \
      rc={cRc} hits={cHits} | x64={fmtUs cAvg} (min {fmtUs cMin}) vs RB64={rMs}ms => \
      speedup={fmtSpeedup rMs cAvg}"
  let (bRc, bHits, bLeak, bMs) ←
    runRb64Bench prog zeroSlab roBs slabLen "lk_sf_v2_check_arena_native" lksfBundle9
      (some mvNb5) 800000000
  let some (_, bnRc, bnHits, _, bnMin, bnAvg) := nativeResults["bundle_9_unsat_circuits"]?
    | throwError "missing bundle_9_unsat_circuits native result"
  if bRc != bnRc || bHits != bnHits || bLeak != 0 then
    throwError "parity mismatch on bundle_9: rb=({bRc},{bHits}) nat=({bnRc},{bnHits})"
  IO.println s!"  [9-THM BUNDLE] bundle_9_unsat_circuits ({lksfBundle9.length}B): \
    rc={bnRc} hits={bnHits} | x64={fmtMs bnAvg} (min {fmtMs bnMin}) vs RB64={bMs}ms => \
    speedup={fmtSpeedup bMs bnAvg}"
  IO.println s!"  TOTAL 11 circuits: x64={fmtMs totNatNs} vs RB64={totRbMs}ms => \
    overall speedup={fmtSpeedup totRbMs totNatNs}"
  IO.println "SF_E6_S3_V2_X64_NATIVE_BENCH_ALL_PASSED"

end

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [ ``lkSfV2X64Bench_image_valid ]
#assert_std3 lkSfV2X64Bench_image_valid

end LeanQbeTest.T.Lk4fSfV2X64NativeBenchTest
