/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Sundance.Ref.Corpus
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt2
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Ref.Corpus
meta import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt2

/-!
# Standalone `StepOp.subArt` (`0x0088`) Verification & Soundness Test Suite

M6 leaf test (`rdeps == 0`, private imports only, `0` arch imports) verifying:
1. `#assert_std3` kernel axiom audits on `subArtStandaloneModule_ok`, `subArtInterpReal`,
   `sc_check_sub_art_wp`, `sc_bv_lower_verify_wp`, `subArt_stepConclSound`, `bbCoreModule_ok`,
   `subArtStandaloneModule_checkAcyclic`, and `subArtNewFns_wf`.
2. Closed module invariants (`0` externs, `0` exits, acyclic, `<= 6` SysV args, unique names,
   `0` X64/Arm64 imports).
3. End-to-end accepting UNSAT proofs (`rc = 1`) across BV constants, symbolic BV + `bv_dimacs_write`
   + `lrat_check_bytes`, `bvudiv` by zero (`allOnes`), `bvConcat`/`bvZeroExtend`/`bvUlt`, `POOLED`
   `ITE` def-conj, `ubvToInt` + `intLt`, `bvsdiv` 4-way def-conj, and premise/facts lookup.
4. Negative fail-closed soundness regressions (`rc = 0`): SAT formula, `StepOp.subBvp` (`0x0085`)
   magic-byte collision, nonzero `flags = 1`, wrong `na = 3`, tampered unjustified `BCONST false`,
   mismatched `bvAdd` vs `bvAnd`, corrupted binary LRAT proof, and undersized `sub_work`.
5. Bit-exact parity between `FlatInterp.interpModule` and `PrintC` C99 under strict
   `gcc -std=c99 -O2 -fsanitize=undefined,address -fno-sanitize-recover=all`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceSubArtStandaloneTest

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Ref.Corpus
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.Sundance.Proofs.Check

/-! ## 1. `#assert_std3` Kernel Axiom Audits & Structural Guards -/

#assert_std3 subArtStandaloneModule_ok
#assert_std3 subArtInterpReal
#assert_std3 sc_check_sub_art_wp
#assert_std3 sc_bv_lower_verify_wp
#assert_std3 subArt_stepConclSound
#assert_std3 bbCoreModule_ok
#assert_std3 subArtStandaloneModule_checkAcyclic
#assert_std3 subArtNewFns_wf

#guard subArtStandaloneModule.externs.isEmpty
#guard subArtStandaloneModule.exits.isEmpty
#guard subArtStandaloneModule.checkAcyclic == true
#guard subArtStandaloneModule.fns.all (fun f => f.as.length <= 6)
#guard (subArtStandaloneModule.fns.map Fn.name).eraseDups.length ==
  subArtStandaloneModule.fns.length

-- Architecture-isolation guard: standalone Sundance modules & tests must import 0 arch modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceSubArtStandaloneTest leaked arch imports: {arch.toList}"

/-! ## 2. `PROB`, `BVP1(32)`, `tail`, `LRAT`, & `SundanceCheckState` Builders -/

private def alignUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8

private def mkBvp1 (vars : List (UInt32 × UInt32)) (cwords : List UInt32)
    (nodes : List (UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) (root : UInt32) : List UInt8 :=
  let hdr : List UInt32 :=
    [0x31505642, 1, UInt32.ofNat vars.length, UInt32.ofNat nodes.length,
     UInt32.ofNat cwords.length, root, 0, 0]
  let varWs : List UInt32 := vars.flatMap fun (idx, w) => [idx, w]
  let nodeWs : List UInt32 := nodes.flatMap fun (op, w, a, b, c) => [op, w, a, b, c]
  (hdr ++ varWs ++ cwords ++ nodeWs).flatMap u32ToBytesLE

private def mkSubArtAux (progBytes : List UInt8) (vmap tmap : List UInt32)
    (lratBytes : List UInt8) : List UInt8 × Nat × Nat :=
  let progPad := pad8 progBytes
  let tailOff := progPad.length
  let tailRawLen := 16 + 4 * vmap.length + 4 * tmap.length
  let tailPadLen := alignUp8 tailRawLen
  let lratOff := tailOff + tailPadLen
  let tailWs : List UInt32 :=
    [UInt32.ofNat vmap.length, UInt32.ofNat tmap.length,
     UInt32.ofNat lratOff, UInt32.ofNat lratBytes.length] ++ vmap ++ tmap
  let tailPad := pad8 (tailWs.flatMap u32ToBytesLE)
  (progPad ++ tailPad ++ pad8 lratBytes, 0, progBytes.length)

private def mkSubArtCert (concl : UInt32) (prems : Array UInt32)
    (progBytes : List UInt8) (vmap tmap : List UInt32) (lratBytes : List UInt8)
    (opc : StepOp := .subArt) (flags : UInt16 := 0) (extraArgs : Array UInt32 := #[])
    (prefixSteps : Array DecodedStep := #[]) : SundanceCert :=
  let (aux, po, pl) := mkSubArtAux progBytes vmap tmap lratBytes
  let args : Array UInt32 := #[UInt32.ofNat po, UInt32.ofNat pl] ++ extraArgs
  let hdr : StepHeader :=
    { opc := opc.toUInt16, flags := flags, concl := concl,
      nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size }
  let step : DecodedStep := { hdr, prems, args }
  mkSundanceCert #[] #[] #[] #[] #[] (prefixSteps.push step) aux 0 16384

private structure SubArtCase where
  name       : String
  prob       : SundanceProb
  cert       : SundanceCert
  stepIdx    : Nat := 0
  factTerms  : List UInt32 := []
  subWorkLen : Nat := 16384
  expected   : UInt64

/-! ## 3. Concrete Fixtures (8 Positive UNSAT + 8 Negative Soundness) -/

-- (P1) `(assert (= 1bv8 0bv8))` -> trivial UNSAT (`root_lit == 0`)
private def probConstEq : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let lits  := #[1, 0]
  let nodes := #[
    mkNode .bvLit   .literal 1 0 1, -- 0: 1bv8
    mkNode .bvLit   .literal 1 1 1, -- 1: 0bv8
    mkNode .eq        .inline2 0 0 1, -- 2: (= 1bv8 0bv8)
    mkNode .boolFalse .inline0 0 0 0  -- 3: false
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[2] #[]

private def bvpConstEq : List UInt8 :=
  mkBvp1 [] [1, 0]
    [(1, 8, 0, 1, 0),   -- 0: const 1bv8
     (1, 8, 1, 1, 0),   -- 1: const 0bv8
     (22, 1, 0, 1, 0)]  -- 2: eq(0, 1)
    2

private def caseConstEq : SubArtCase :=
  { name := "bv_const_eq_unsat", prob := probConstEq,
    cert := mkSubArtCert 3 #[] bvpConstEq [] [0, 1, 2, 0xFFFFFFFF] [],
    expected := 1 }

-- (P2) Symbolic BV UNSAT exercising `bv_coi_mark` -> `bv_dimacs_write` -> `lrat_check_bytes`!
-- `(assert (= (bvand x y) 1bv1)) (assert (= x 0bv1))`
-- AIG: a0=x (lit 2), a1=y (lit 4), g1=AND(2,4) (id 2, v=3), g2=AND(6,3) (id 3, v=4), root=lit 8.
-- DIMACS clauses (7 clauses, 1-indexed):
--   1: -3 1 0 | 2: -3 2 0 | 3: 3 -1 -2 0 | 4: -4 3 0 | 5: -4 -1 0 | 6: 4 -3 1 0 | 7: 4 0
-- Binary LRAT deriving empty clause (id 8): `a 8 0 7 4 5 1 0` -> LEB128(2*x):
--   [0x61, 16, 0, 14, 8, 10, 2, 0]
private def probAndLrat : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 1]
  let syms  := #[mkSym 0 .varSym 0 1 0, mkSym 1 .varSym 0 1 0]
  let lits  := #[1, 0]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .symRef    .symRef  1 1 0, -- 1: y
    mkNode .bvand     .inline2 1 0 1, -- 2: bvand(x, y)
    mkNode .bvLit   .literal 1 0 1, -- 3: 1bv1
    mkNode .bvLit   .literal 1 1 1, -- 4: 0bv1
    mkNode .eq        .inline2 0 2 3, -- 5: (= (bvand x y) 1bv1)
    mkNode .eq        .inline2 0 0 4, -- 6: (= x 0bv1)
    mkNode .boolFalse .inline0 0 0 0  -- 7: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[5, 6] #[]

private def bvpAndLrat : List UInt8 :=
  mkBvp1 [(0, 1), (1, 1)] [1, 0]
    [(0, 1, 0, 0, 0),   -- 0: var 0 (x)
     (0, 1, 1, 0, 0),   -- 1: var 1 (y)
     (3, 1, 0, 1, 0),   -- 2: bvand(0, 1)
     (1, 1, 0, 1, 0),   -- 3: const 1bv1
     (1, 1, 1, 1, 0),   -- 4: const 0bv1
     (22, 1, 2, 3, 0),  -- 5: eq(2, 3)
     (22, 1, 0, 4, 0),  -- 6: eq(0, 4)
     (27, 1, 5, 6, 0)]  -- 7: gate_and(5, 6)
    7

private def lratAndBytes : List UInt8 :=
  [0x61, 16, 0, 14, 8, 10, 2, 0]

private def caseAndLrat : SubArtCase :=
  { name := "bv_and_lrat_unsat", prob := probAndLrat,
    cert := mkSubArtCert 7 #[] bvpAndLrat [0, 1] [0, 1, 2, 3, 4, 5, 6, 0xFFFFFFFF] lratAndBytes,
    expected := 1 }

-- (P3) SMT-LIB 2.6 total `bvudiv` by zero: `(assert (not (= (bvudiv x 0bv4) 15bv4)))`
private def probUdivZero : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let syms  := #[mkSym 0 .varSym 0 1 0]
  let lits  := #[0, 15]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .bvLit   .literal 1 0 1, -- 1: 0bv4
    mkNode .bvLit   .literal 1 1 1, -- 2: 15bv4
    mkNode .bvudiv    .inline2 1 0 1, -- 3: bvudiv(x, 0bv4) -> purified var 1
    mkNode .eq        .inline2 0 3 2, -- 4: (= (bvudiv x 0bv4) 15bv4)
    mkNode .not       .inline1 0 4 0, -- 5: not(4)
    mkNode .boolFalse .inline0 0 0 0  -- 6: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[5] #[]

private def bvpUdivZero : List UInt8 :=
  mkBvp1 [(0, 4), (1, 4)] [0, 15]
    [(0, 4, 0, 0, 0),    -- 0: var 0 (x)
     (1, 4, 0, 1, 0),    -- 1: const 0bv4
     (1, 4, 1, 1, 0),    -- 2: const 15bv4 (PROB literal)
     (0, 4, 1, 0, 0),    -- 3: var 1 (z = bvudiv(x, 0))
     (22, 1, 3, 2, 0),   -- 4: eq(z, 15bv4)
     (26, 1, 4, 0, 0),   -- 5: bnot(4)
     -- Def-conj for `z = smtUDiv(x, 0bv4)`:
     -- ite(eq(0bv4, 0bv4), eq(z, not(0bv4)), eq(z, udiv(x, 0bv4)))
     (10, 4, 1, 0, 0),   -- 6: allOnes = not(0bv4)
     (22, 1, 1, 1, 0),   -- 7: cond = eq(b, 0bv4)
     (22, 1, 3, 6, 0),   -- 8: bt = eq(z, allOnes)
     (8, 4, 0, 1, 0),    -- 9: udiv(x, b)
     (22, 1, 3, 9, 0),   -- 10: bf = eq(z, udiv(x, b))
     (31, 1, 7, 8, 10),  -- 11: def_conj = ite(7, 8, 10)
     (27, 1, 5, 11, 0)]  -- 12: gate_and(assert_5, def_conj_11)
    12

private def caseUdivZero : SubArtCase :=
  { name := "bv_udiv_zero_unsat", prob := probUdivZero,
    cert := mkSubArtCert 6 #[] bvpUdivZero [0, 3] [0, 1, 2, 3, 4, 5, 0xFFFFFFFF] [],
    expected := 1 }

-- (P4) `bvConcat` + `bvZeroExtend` + `bvUlt`: `(assert (bvult (concat 0bv4 3bv4) (zext 4 2bv4)))`
private def probExtPred : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4, mkSort 2 .bv 8, mkSort 3 .int]
  let lits  := #[0, 3, 2, 4]
  let nodes := #[
    mkNode .bvLit      .literal 1 0 1, -- 0: 0bv4
    mkNode .bvLit      .literal 1 1 1, -- 1: 3bv4
    mkNode .bvLit      .literal 1 2 1, -- 2: 2bv4
    mkNode .intPos     .literal 3 3 1, -- 3: int 4
    mkNode .bvconcat     .inline2 2 0 1, -- 4: concat(0bv4, 3bv4) = 3bv8
    mkNode .bvZeroExtend .inline2 2 3 2, -- 5: zext(4, 2bv4) = 2bv8
    mkNode .bvult        .inline2 0 4 5, -- 6: bvult(3bv8, 2bv8) = false
    mkNode .boolFalse    .inline0 0 0 0  -- 7: false
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[6] #[]

private def bvpExtPred : List UInt8 :=
  mkBvp1 [] [0, 3, 2, 0]
    [(1, 4, 0, 1, 0),    -- 0: 0bv4
     (1, 4, 1, 1, 0),    -- 1: 3bv4
     (1, 4, 2, 1, 0),    -- 2: 2bv4
     (17, 8, 0, 1, 0),   -- 3: append(0bv4, 3bv4)
     (1, 4, 3, 1, 0),    -- 4: 0bv4 (pad for zext)
     (17, 8, 4, 2, 0),   -- 5: append(0bv4, 2bv4)
     (23, 1, 3, 5, 0)]   -- 6: ult(3, 5)
    6

private def caseExtPred : SubArtCase :=
  { name := "bv_ext_pred_unsat", prob := probExtPred,
    cert := mkSubArtCert 7 #[] bvpExtPred [] [0, 1, 2, 0xFFFFFFFF, 3, 5, 6, 0xFFFFFFFF] [],
    expected := 1 }

-- (P5) `POOLED` `ITE` def-conj: `(assert (not (= (ite true 5bv4 2bv4) 5bv4)))`
private def probIteDef : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let lits  := #[5, 2]
  let pool  := #[0, 1, 2]
  let nodes := #[
    mkNode .boolTrue  .inline0 0 0 0, -- 0: true
    mkNode .bvLit   .literal 1 0 1, -- 1: 5bv4
    mkNode .bvLit   .literal 1 1 1, -- 2: 2bv4
    mkNode .ite       .pooled  1 0 3, -- 3: ite(true, 5bv4, 2bv4) -> var 0
    mkNode .eq        .inline2 0 3 1, -- 4: (= z 5bv4)
    mkNode .not       .inline1 0 4 0, -- 5: not(4)
    mkNode .boolFalse .inline0 0 0 0  -- 6: false
  ]
  mkSundanceProb sorts #[] nodes pool lits #[5] #[]

private def bvpIteDef : List UInt8 :=
  mkBvp1 [(0, 4)] [5, 2]
    [(25, 1, 1, 0, 0),   -- 0: bconst true
     (1, 4, 0, 1, 0),    -- 1: 5bv4
     (1, 4, 1, 1, 0),    -- 2: 2bv4
     (0, 4, 0, 0, 0),    -- 3: var 0 (z)
     (22, 1, 3, 1, 0),   -- 4: eq(z, 5bv4)
     (26, 1, 4, 0, 0),   -- 5: bnot(4)
     (22, 1, 3, 2, 0),   -- 6: eq(z, 2bv4)
     (31, 1, 0, 4, 6),   -- 7: ite(true, eq(z, 5bv4), eq(z, 2bv4))
     (27, 1, 5, 7, 0)]   -- 8: gate_and(5, 7)
    8

private def caseIteDef : SubArtCase :=
  { name := "bv_ite_def_unsat", prob := probIteDef,
    cert := mkSubArtCert 6 #[] bvpIteDef [3] [0, 1, 2, 3, 4, 5, 0xFFFFFFFF] [],
    expected := 1 }

-- (P6) `ubvToInt` + `intLt`: `(assert (< (ubv_to_int 5bv4) (ubv_to_int 3bv4)))`
private def probIntConv : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4, mkSort 2 .int]
  let lits  := #[5, 3]
  let nodes := #[
    mkNode .bvLit   .literal 1 0 1, -- 0: 5bv4
    mkNode .bvLit   .literal 1 1 1, -- 1: 3bv4
    mkNode .ubvToInt  .inline1 2 0 0, -- 2: ubv_to_int(5bv4)
    mkNode .ubvToInt  .inline1 2 1 0, -- 3: ubv_to_int(3bv4)
    mkNode .intLt     .inline2 0 2 3, -- 4: (< 5 3)
    mkNode .boolFalse .inline0 0 0 0  -- 5: false
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[4] #[]

-- Signed `slt(a, b) = ult(a ^ intMin, b ^ intMin)` for `w = 5` (`intMin(5) = append(1bv1, 0bv4)`):
private def bvpIntConvSlt : List UInt8 :=
  mkBvp1 [] [5, 3, 0, 1]
    [(1, 4, 0, 1, 0),    -- 0: 5bv4
     (1, 4, 1, 1, 0),    -- 1: 3bv4
     (1, 1, 2, 1, 0),    -- 2: 0bv1
     (17, 5, 2, 0, 0),   -- 3: zext(1, 5bv4)
     (17, 5, 2, 1, 0),   -- 4: zext(1, 3bv4)
     (1, 1, 3, 1, 0),    -- 5: 1bv1
     (1, 4, 2, 1, 0),    -- 6: 0bv4
     (17, 5, 5, 6, 0),   -- 7: intMin(5) = append(1bv1, 0bv4)
     (5, 5, 3, 7, 0),    -- 8: xor(3, intMin)
     (5, 5, 4, 7, 0),    -- 9: xor(4, intMin)
     (23, 1, 8, 9, 0)]   -- 10: ult(8, 9) = slt(3, 4)
    10

private def caseIntConv : SubArtCase :=
  { name := "bv_int_conv_unsat", prob := probIntConv,
    cert := mkSubArtCert 5 #[] bvpIntConvSlt [] [0, 1, 0xFFFFFFFF, 0xFFFFFFFF, 10, 0xFFFFFFFF] [],
    expected := 1 }

-- (P7) Premise/facts lookup + conclusion negation:
-- Fact 0 holds `(= x 1bv4)` (`node 2`); step 1 (`subArt`) has premise `0`, `concl = 2`!
-- `BVP1` root = `gate_and(eq(x, 1bv4), bnot(eq(x, 1bv4)))` -> `root_lit == 0`!
private def probPremiseFact : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let syms  := #[mkSym 0 .varSym 0 1 0]
  let lits  := #[1]
  let nodes := #[
    mkNode .symRef  .symRef  1 0 0, -- 0: x
    mkNode .bvLit .literal 1 0 1, -- 1: 1bv4
    mkNode .eq      .inline2 0 0 1  -- 2: (= x 1bv4)
  ]
  mkSundanceProb sorts syms nodes #[] lits #[] #[]

private def bvpPremiseFact : List UInt8 :=
  mkBvp1 [(0, 4)] [1]
    [(0, 4, 0, 0, 0),   -- 0: x
     (1, 4, 0, 1, 0),   -- 1: 1bv4
     (22, 1, 0, 1, 0),  -- 2: eq(x, 1bv4) (justified by premise 0!)
     (26, 1, 2, 0, 0),  -- 3: bnot(2) (justified by ¬concl!)
     (27, 1, 2, 3, 0)]  -- 4: gate_and(2, 3) -> folds to 0!
    4

private def casePremiseFact : SubArtCase :=
  let dummyStep0 := mkStep .assume 2 #[] #[0]
  { name := "bv_premise_fact_unsat", prob := probPremiseFact,
    cert := mkSubArtCert 2 #[0] bvpPremiseFact [0] [0, 1, 2] [] (prefixSteps := #[dummyStep0]),
    stepIdx := 1, factTerms := [2, 0xFFFFFFFF], expected := 1 }

-- (P8) `bvNot` involution: `(assert (not (= (bvnot (bvnot x)) x)))` -> `root_lit == 0`!
private def probDblNot : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let syms  := #[mkSym 0 .varSym 0 1 0]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .bvnot     .inline1 1 0 0, -- 1: bvnot(x)
    mkNode .bvnot     .inline1 1 1 0, -- 2: bvnot(bvnot(x))
    mkNode .eq        .inline2 0 2 0, -- 3: (= (bvnot (bvnot x)) x)
    mkNode .not       .inline1 0 3 0, -- 4: not(3)
    mkNode .boolFalse .inline0 0 0 0  -- 5: false
  ]
  mkSundanceProb sorts syms nodes #[] #[] #[4] #[]

private def bvpDblNot : List UInt8 :=
  mkBvp1 [(0, 4)] []
    [(0, 4, 0, 0, 0),   -- 0: x
     (10, 4, 0, 0, 0),  -- 1: bvnot(x)
     (10, 4, 1, 0, 0),  -- 2: bvnot(bvnot(x))
     (22, 1, 2, 0, 0),  -- 3: eq(2, 0)
     (26, 1, 3, 0, 0)]  -- 4: bnot(3) -> root_lit == 0!
    4

private def caseDblNot : SubArtCase :=
  { name := "bv_double_not_unsat", prob := probDblNot,
    cert := mkSubArtCert 5 #[] bvpDblNot [0] [0, 1, 2, 3, 4, 0xFFFFFFFF] [],
    expected := 1 }

-- (N1) SAT BV formula `(assert (= x 1bv4))` -> MUST reject (`rc = 0`)
private def probSat : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let syms  := #[mkSym 0 .varSym 0 1 0]
  let lits  := #[1]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .bvLit   .literal 1 0 1, -- 1: 1bv4
    mkNode .eq        .inline2 0 0 1, -- 2: (= x 1bv4)
    mkNode .boolFalse .inline0 0 0 0  -- 3: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[2] #[]

private def bvpSat : List UInt8 :=
  mkBvp1 [(0, 4)] [1]
    [(0, 4, 0, 0, 0),
     (1, 4, 0, 1, 0),
     (22, 1, 0, 1, 0)]
    2

private def caseNegSat : SubArtCase :=
  { name := "neg_sat_formula", prob := probSat,
    cert := mkSubArtCert 3 #[] bvpSat [0] [0, 1, 2, 0xFFFFFFFF] [],
    expected := 0 }

-- (N2) Same valid `BVP1(32)` payload tagged as `StepOp.subBvp` (`0x0085`) -> MUST reject (`rc = 0`)
private def caseNegWrongOpc : SubArtCase :=
  { name := "neg_wrong_opcode_subbvp", prob := probConstEq,
    cert := mkSubArtCert 3 #[] bvpConstEq [] [0, 1, 2, 0xFFFFFFFF] [] (opc := .subBvp),
    expected := 0 }

-- (N3) `StepOp.subArt` (`0x0088`) with nonzero `flags = 1` -> MUST reject (`rc = 0`)
private def caseNegNonzeroFlags : SubArtCase :=
  { name := "neg_nonzero_flags", prob := probConstEq,
    cert := mkSubArtCert 3 #[] bvpConstEq [] [0, 1, 2, 0xFFFFFFFF] [] (flags := 1),
    expected := 0 }

-- (N4) `StepOp.subArt` with `na = 3` instead of `2` -> MUST reject (`rc = 0`)
private def caseNegWrongNargs : SubArtCase :=
  { name := "neg_wrong_nargs", prob := probConstEq,
    cert := mkSubArtCert 3 #[] bvpConstEq [] [0, 1, 2, 0xFFFFFFFF] [] (extraArgs := #[0]),
    expected := 0 }

-- (N5) Tampered `BVP1` root (`BCONST false` unjustified by `PROB`) -> MUST reject (`rc = 0`)
private def bvpTamperedRoot : List UInt8 :=
  mkBvp1 [] [] [(25, 1, 0, 0, 0)] 0

private def caseNegTamperedRoot : SubArtCase :=
  { name := "neg_tampered_bvp_root", prob := probSat,
    cert := mkSubArtCert 3 #[] bvpTamperedRoot [] [] [],
    expected := 0 }

-- (N6) Tampered op mismatch (`PROB` has `bvAdd`, `BVP1` has `bvAnd`) -> MUST reject (`rc = 0`)
private def probAddMismatch : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 4]
  let lits  := #[1, 2, 0]
  let nodes := #[
    mkNode .bvLit   .literal 1 0 1, -- 0: 1bv4
    mkNode .bvLit   .literal 1 1 1, -- 1: 2bv4
    mkNode .bvLit   .literal 1 2 1, -- 2: 0bv4
    mkNode .bvadd     .inline2 1 0 1, -- 3: bvadd(1, 2) = 3 != 0
    mkNode .eq        .inline2 0 3 2, -- 4: (= (bvadd 1 2) 0)
    mkNode .boolFalse .inline0 0 0 0  -- 5: false
  ]
  mkSundanceProb sorts #[] nodes #[] lits #[4] #[]

private def bvpAndInsteadOfAdd : List UInt8 :=
  mkBvp1 [] [1, 2, 0]
    [(1, 4, 0, 1, 0),   -- 0: 1bv4
     (1, 4, 1, 1, 0),   -- 1: 2bv4
     (1, 4, 2, 1, 0),   -- 2: 0bv4
     (3, 4, 0, 1, 0),   -- 3: bvand(1, 2) (WRONG op!)
     (22, 1, 3, 2, 0)]  -- 4: eq(3, 0)
    4

private def caseNegOpMismatch : SubArtCase :=
  { name := "neg_tampered_op_mismatch", prob := probAddMismatch,
    cert := mkSubArtCert 5 #[] bvpAndInsteadOfAdd [] [0, 1, 2, 3, 4, 0xFFFFFFFF] [],
    expected := 0 }

-- (N7) Valid symbolic UNSAT BV formula with corrupted LRAT proof -> MUST reject (`rc = 0`)
private def caseNegBadLrat : SubArtCase :=
  { name := "neg_bad_lrat_proof", prob := probAndLrat,
    cert := mkSubArtCert 7 #[] bvpAndLrat [0, 1] [0, 1, 2, 3, 4, 5, 6, 0xFFFFFFFF]
      [0x61, 16, 0, 14, 0],
    expected := 0 }

-- (N8) Undersized `sub_work` (`64` bytes < `BV_HDR_BYTES = 128`) -> MUST fail closed (`rc = 0`)
private def caseNegUndersizedWork : SubArtCase :=
  { name := "neg_undersized_subwork", prob := probConstEq,
    cert := mkSubArtCert 3 #[] bvpConstEq [] [0, 1, 2, 0xFFFFFFFF] [],
    subWorkLen := 64, expected := 0 }

private def allCases : Array SubArtCase :=
  #[caseConstEq, caseAndLrat, caseUdivZero, caseExtPred, caseIteDef, caseIntConv,
    casePremiseFact, caseDblNot,
    caseNegSat, caseNegWrongOpc, caseNegNonzeroFlags, caseNegWrongNargs,
    caseNegTamperedRoot, caseNegOpMismatch, caseNegBadLrat, caseNegUndersizedWork]

/-! ## 4. FlatInterp + `PrintC` (ASan + UBSan) Runner -/

private def buildStateImage (probPtr probLen certPtr certLen workPtr : BitVec 64)
    (nProbNodes nSteps subWorkLen curStep : Nat) (factTerms : List UInt32) :
    List UInt8 × Nat :=
  let facts : List UInt32 :=
    if factTerms.length == nSteps then factTerms
    else List.replicate nSteps 0xFFFFFFFF
  let lay := computeSundanceWorkLayout nSteps 0 0 subWorkLen
  let hdrWords : List UInt64 :=
    [ UInt64.ofBitVec probPtr, UInt64.ofBitVec probLen,
      UInt64.ofBitVec certPtr, UInt64.ofBitVec certLen,
      UInt64.ofBitVec workPtr, UInt64.ofNat lay.totalBytes,
      UInt64.ofNat nProbNodes, 0,
      UInt64.ofNat nSteps, 0,
      UInt64.ofNat lay.factOff, UInt64.ofNat lay.scopeOff,
      UInt64.ofNat lay.litMapOff, UInt64.ofNat lay.subWorkOff,
      UInt64.ofNat subWorkLen, UInt64.ofNat curStep ]
  let hdrBytes := hdrWords.flatMap u64ToBytesLE
  let factBytes := facts.flatMap u32ToBytesLE
  let pad1 := List.replicate (lay.subWorkOff - (hdrBytes.length + factBytes.length)) (0 : UInt8)
  let subWork := List.replicate (lay.totalBytes - lay.subWorkOff) (0 : UInt8)
  (hdrBytes ++ factBytes ++ pad1 ++ subWork, lay.totalBytes)

private def runSubArtFlat (c : SubArtCase) : Option UInt64 :=
  let probBs := encodeProbBytes c.prob
  let certBs := encodeCertBytes c.cert
  let pPad := alignUp8 (max 8 probBs.length)
  let cPad := alignUp8 (max 8 certBs.length)
  let probPtr : BitVec 64 := 0x10000#64
  let certPtr : BitVec 64 := probPtr + BitVec.ofNat 64 pPad
  let workPtr : BitVec 64 := certPtr + BitVec.ofNat 64 cPad
  let (workBs, _) := buildStateImage probPtr (BitVec.ofNat 64 probBs.length)
    certPtr (BitVec.ofNat 64 certBs.length) workPtr c.prob.nodes.size c.cert.steps.size
    c.subWorkLen c.stepIdx c.factTerms
  let memBs :=
    probBs ++ List.replicate (pPad - probBs.length) 0 ++
    certBs ++ List.replicate (cPad - certBs.length) 0 ++ workBs
  match interpModule subArtStandaloneModule 1000000 "sc_check_sub_art" [i64, i64] [i64]
      (workPtr, BitVec.ofNat 64 c.stepIdx, ()) (memBs.At probPtr) with
  | .ok (rc, ()) _ => some (UInt64.ofBitVec rc)
  | _ => none

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def ubsanDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sa_sc_check_sub_art(uint64_t, uint64_t);\n" ++
  "static uint8_t *read_bin(const char *path, size_t *out_len) {\n" ++
  "  FILE *f = fopen(path, \"rb\");\n" ++
  "  if (!f) { perror(path); exit(2); }\n" ++
  "  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);\n" ++
  "  uint8_t *buf = (uint8_t *)calloc((size_t)(n > 0 ? n : 1), 1);\n" ++
  "  if (n > 0 && fread(buf, 1, (size_t)n, f) != (size_t)n) { exit(3); }\n" ++
  "  fclose(f); *out_len = (size_t)n; return buf;\n" ++
  "}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) return 1;\n" ++
  "  size_t plen = 0, clen = 0, flen = 0;\n" ++
  "  uint8_t *prob = read_bin(argv[1], &plen);\n" ++
  "  uint8_t *cert = read_bin(argv[2], &clen);\n" ++
  "  uint8_t *fbin = read_bin(argv[3], &flen);\n" ++
  "  uint64_t n_nodes = strtoull(argv[4], NULL, 10);\n" ++
  "  uint64_t step_idx = strtoull(argv[5], NULL, 10);\n" ++
  "  uint64_t n_steps = strtoull(argv[6], NULL, 10);\n" ++
  "  uint64_t sw_len = strtoull(argv[7], NULL, 10);\n" ++
  "  uint64_t fact_off = 128;\n" ++
  "  uint64_t sw_off = ((fact_off + n_steps * 4 + 7) / 8) * 8;\n" ++
  "  uint64_t tot = ((sw_off + sw_len + 7) / 8) * 8;\n" ++
  "  uint8_t *work = (uint8_t *)calloc((size_t)tot, 1);\n" ++
  "  uint64_t hdr[16] = {\n" ++
  "    (uint64_t)(uintptr_t)prob, (uint64_t)plen,\n" ++
  "    (uint64_t)(uintptr_t)cert, (uint64_t)clen,\n" ++
  "    (uint64_t)(uintptr_t)work, tot,\n" ++
  "    n_nodes, 0, n_steps, 0, fact_off, sw_off, sw_off, sw_off, sw_len, step_idx\n" ++
  "  };\n" ++
  "  memcpy(work, hdr, 128);\n" ++
  "  if (flen > 0) memcpy(work + fact_off, fbin, flen);\n" ++
  "  uint64_t rc = sa_sc_check_sub_art((uint64_t)(uintptr_t)work, step_idx);\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(prob); free(cert); free(fbin); free(work);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  -- 1. `FlatInterp.interpModule` across all 16 fixtures
  for c in allCases do
    match runSubArtFlat c with
    | none => throw <| IO.userError s!"FlatInterp '{c.name}': failed / out-of-fuel / UB"
    | some rc =>
      unless rc == c.expected do
        throw <| IO.userError s!"FlatInterp '{c.name}': got rc={rc}, expected rc={c.expected}"

  -- 2. `PrintC` C99 compiled with strict ASan + UBSan across all 16 fixtures
  let cSrc ← match PrintC.ppModulePrefixed "sa_" subArtStandaloneModule.fns with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"PrintC.ppModulePrefixed failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_subart_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "subart_c0.c"
    let drvFile := dir / "subart_drv.c"
    let binUbsan := dir / "subart_ubsan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanDriverC
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=undefined,address",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUbsan.toString]
    for c in allCases do
      let pf := dir / s!"{c.name}.prob"
      let cf := dir / s!"{c.name}.cert"
      let ff := dir / s!"{c.name}.facts"
      let facts : List UInt32 :=
        if c.factTerms.length == c.cert.steps.size then c.factTerms
        else List.replicate c.cert.steps.size 0xFFFFFFFF
      IO.FS.writeBinFile pf (ByteArray.mk (encodeProbBytes c.prob).toArray)
      IO.FS.writeBinFile cf (ByteArray.mk (encodeCertBytes c.cert).toArray)
      IO.FS.writeBinFile ff (ByteArray.mk (facts.flatMap u32ToBytesLE).toArray)
      let out ← runCmdChecked binUbsan.toString
        #[pf.toString, cf.toString, ff.toString, toString c.prob.nodes.size,
          toString c.stepIdx, toString c.cert.steps.size, toString c.subWorkLen]
      let want := s!"RC={c.expected}\n"
      unless out == want do
        throw <| IO.userError
          s!"PrintC ASan+UBSan '{c.name}': got '{out.trimAscii}', expected 'RC={c.expected}'"
    IO.println (s!"[ok] SundanceSubArtStandaloneTest: all {allCases.size} fixtures PASS " ++
      "(FlatInterp + PrintC ASan/UBSan)")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end LeanQbeTest.T.SundanceSubArtStandaloneTest
