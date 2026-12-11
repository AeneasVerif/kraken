/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Ref.Wire

/-!
# Sundance Pure `PROB` / `CERT` / `AUX` Byte Fixtures (`Sundance.Ref.Corpus`)

Layer-A `[P-Ref]` pure corpus fixtures (`0` theorems, `0` `meta import`, `0` C0/Logic/Proof
imports). Covers every Sundance Phase-1 theory family plus malformed rejection fixtures:
1. Propositional / Tseitin CNF + `StepOp.subLrat` (`0x0083`)
2. `QF_UF` congruence closure (`StepOp.subCc` `0x0082`, `CC01`)
3. `QF_LRA` Farkas (`StepOp.subLfk` `0x0084`, `flags = 0`, `LFK1`) & `ORD1` (`flags = 1`)
4. `QF_LIA` Branch-and-Bound split tree (`StepOp.subLia` `0x0087`, `flags = 0`) +
   reserved `Cutsat` slot (`flags = 1`)
5. `QF_BV` modular polynomial (`StepOp.subBvp` `0x0085` -> 64-bit `"BVP1"`) vs
   `QF_BV` AIG bitblast (`StepOp.subArt` `0x0088` -> 32-bit `"BVP1"`): BOTH payloads begin
   with identical `"BVP1"` (`0x31505642`) magic bytes to test opcode-strict disambiguation!
6. `QF_DT` algebraic datatype (`PROB.DT` + `dtClash`/`dtInjective`/`dtCollapseSelector`)
7. Quantifiers (`forallOp` + `StepOp.instantiate` `0x00C0` / `StepOp.skolemize` `0x00C1`)
8. Malformed / corrupted `PROB` & `CERT` fixtures (bad magic, bad version, truncated, invalid op)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Sundance.Ref.Corpus

open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref

/-! ## Shared Sort & Step Builder Helpers -/

/-- Canonical sort record helper (`SortRec.mk`). -/
def mkSort (self : SortId) (kind : SortKind) (a b : UInt32 := 0) : SortRec :=
  ⟨self, kind, a, b⟩

/-- Canonical symbol record helper (`SymRec.mk`). -/
def mkSym (self : SymId) (kind : SymKind) (arity : UInt32) (retSort : SortId)
    (argPoolOff : UInt32 := 0) : SymRec :=
  ⟨self, kind, arity, retSort, argPoolOff⟩

/-- Canonical DAG node record helper (`NodeRec.mk`). -/
def mkNode (op : NodeOp) (ar : ArityCode) (sortId : SortId)
    (a0 a1 : UInt32 := 0) : NodeRec :=
  ⟨a0, a1, op.toUInt16, ar, sortId⟩

/-- Canonical proof step helper (`DecodedStep.mk`). -/
def mkStep (opc : StepOp) (concl : TermId) (prems : Array FactId := #[])
    (args : Array UInt32 := #[]) (flags : UInt16 := 0) : DecodedStep :=
  ⟨⟨opc.toUInt16, flags, concl, UInt32.ofNat prems.size, UInt32.ofNat args.size⟩,
   prems, args⟩

/-- Minimal 4-word `CC01` header-only stub starting with `"CC01"` (`0x31304343`). -/
def cc01StubBytes : List UInt8 :=
  encodeU32List [cc01Magic, 2, 1, 1, 0, 1]

/-- Minimal 2-word `LFK1` stub starting with `"LFK1"` (`0x314B464C`). -/
def lfk1StubBytes : List UInt8 :=
  encodeU64List [lfk1Magic.toUInt64 ||| ((2 : UInt64) <<< 32), 2]

/-- Minimal 2-word `ORD1` stub starting with `"ORD1"` (`0x3144524F`). -/
def ord1StubBytes : List UInt8 :=
  encodeU64List [ord1Magic.toUInt64 ||| ((2 : UInt64) <<< 32), 1]

/-- Minimal 64-bit `BvPoly` stub beginning with `"BVP1"` (`0x31505642`),
`width = 8`, `mode = 1`. -/
def bvp1_64StubBytes : List UInt8 :=
  encodeU64List [bvp1Magic.toUInt64, 8, 1, 0, 0, 0]

/-- Minimal 32-bit `Bitblast` AIG stub ALSO beginning with `"BVP1"` (`0x31505642`) (`ver = 1`). -/
def bvp1_32StubBytes : List UInt8 :=
  encodeU32List [bvp1Magic, 1, 0, 1, 0, 0, 26, 1, 0, 0, 0]

/-! ## 1. Propositional / Tseitin CNF + `StepOp.subLrat` (`0x0083`) -/

/-- `(assert (and p (not p)))`: sorts `[Bool]`, syms `[p : Bool]`,
nodes `[0: p, 1: (not p), 2: (and p (not p)), 3: false]`. -/
def propProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool]
  let syms  := #[mkSym 0 .funSym 0 0]
  let nodes := #[
    mkNode .symRef    .symRef  0 0 0, -- 0: p
    mkNode .not       .inline1 0 0 0, -- 1: (not p)
    mkNode .and       .inline2 0 0 1, -- 2: (and p (not p))
    mkNode .boolFalse .inline0 0 0 0  -- 3: false
  ]
  mkSundanceProb sorts syms nodes #[] #[] #[2] #[]

/-- Certificate for `propProb`: `assume 0`, `cnfAndPos`, `subLrat` (`LitMap` + DIMACS + LRAT). -/
def propCert : SundanceCert :=
  let litMapBytes := encodeLitMap #[⟨1, 0⟩]
  let dimacsBytes : List UInt8 := "p cnf 1 2\n1 0\n-1 0\n".toUTF8.toList
  let lratBytes   : List UInt8 := [0x61, 0x06, 0x00, 0x02, 0x04, 0x00]
  let aux := pad8 litMapBytes ++ pad8 dimacsBytes ++ pad8 lratBytes
  let dimacsOff := (pad8 litMapBytes).length
  let lratOff := dimacsOff + (pad8 dimacsBytes).length
  let steps := #[
    mkStep .assume    2 #[] #[0],
    mkStep .cnfAndPos 0 #[0] #[2, 0],
    mkStep .subLrat   3 #[0, 1]
      #[0, 1, UInt32.ofNat dimacsOff, UInt32.ofNat dimacsBytes.length,
        UInt32.ofNat lratOff, UInt32.ofNat lratBytes.length]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 1024

def propProbBytes : List UInt8 := encodeProbBytes propProb
def propCertBytes : List UInt8 := encodeCertBytes propCert

/-! ## 2. `QF_UF` Congruence Closure (`StepOp.subCc` `0x0082`, `CC01`) -/

/-- `(assert (= a b)) (assert (not (= (f a) (f b))))`. -/
def ufProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .usort 0]
  let pool  := #[1, 2, 0, 2, 1] -- [0]: f arg sort=U0; [1..2]: f(a); [3..4]: f(b)
  let syms  := #[
    mkSym 0 .funSym 0 1 0, -- a : U0
    mkSym 1 .funSym 0 1 0, -- b : U0
    mkSym 2 .funSym 1 1 0  -- f : U0 -> U0
  ]
  let nodes := #[
    mkNode .symRef .symRef  1 0 0, -- 0: a
    mkNode .symRef .symRef  1 1 0, -- 1: b
    mkNode .symApp .symApp  1 1 2, -- 2: f(a)
    mkNode .symApp .symApp  1 3 2, -- 3: f(b)
    mkNode .eq     .inline2 0 0 1, -- 4: (= a b)
    mkNode .eq     .inline2 0 2 3, -- 5: (= (f a) (f b))
    mkNode .not    .inline1 0 5 0, -- 6: (not (= (f a) (f b)))
    mkNode .or     .inline2 0 6 5  -- 7: clause
  ]
  mkSundanceProb sorts syms nodes pool #[] #[4, 6] #[]

def ufCert : SundanceCert :=
  let aux := pad8 cc01StubBytes
  let steps := #[
    mkStep .assume 4 #[] #[0],
    mkStep .assume 6 #[] #[1],
    mkStep .subCc  7 #[0, 1] #[0, UInt32.ofNat cc01StubBytes.length, 0, 4]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 2048

def ufProbBytes : List UInt8 := encodeProbBytes ufProb
def ufCertBytes : List UInt8 := encodeCertBytes ufCert

/-! ## 3. `QF_LRA` Farkas (`LFK1`, `flags = 0`) & Difference Logic (`ORD1`, `flags = 1`) -/

/-- `(assert (<= x 0)) (assert (< 0 x))`. -/
def lraProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .real]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- x : Real
  let lits  := #[] -- canonical CPC1 0.0 uses 0 limbs
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .realLit   .literal 1 0 0, -- 1: 0.0
    mkNode .realLe    .inline2 0 0 1, -- 2: x <= 0
    mkNode .realLt    .inline2 0 1 0, -- 3: 0 < x
    mkNode .boolFalse .inline0 0 0 0  -- 4: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[2, 3] #[]

def lraCert : SundanceCert :=
  let aux := pad8 lfk1StubBytes
  let steps := #[
    mkStep .assume 2 #[] #[0],
    mkStep .assume 3 #[] #[1],
    mkStep .subLfk 4 #[0, 1] #[0, UInt32.ofNat lfk1StubBytes.length, 0, 0] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 2048

def ordCert : SundanceCert :=
  let aux := pad8 ord1StubBytes
  let steps := #[
    mkStep .assume 2 #[] #[0],
    mkStep .assume 3 #[] #[1],
    mkStep .subLfk 4 #[0, 1] #[0, UInt32.ofNat ord1StubBytes.length, 0, 0] 1
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 2048

/-! ## 4. `QF_LIA` Branch-and-Bound (`subLia`, `flags = 0`) & Reserved `Cutsat` (`flags = 1`) -/

/-- `(assert (= (* 2 x) 1))` on `x : Int`. -/
def liaBbProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- x : Int
  let lits  := #[0, 1, 2]
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .intPos    .literal 1 2 1, -- 1: 2
    mkNode .intPos    .literal 1 1 1, -- 2: 1
    mkNode .intMul    .inline2 1 1 0, -- 3: 2 * x
    mkNode .eq        .inline2 0 3 2, -- 4: 2 * x = 1
    mkNode .boolFalse .inline0 0 0 0  -- 5: false
  ]
  mkSundanceProb sorts syms nodes #[] lits #[4] #[]

/-- Post-order 3-node B&B tree:
`[0: leafLfk (x<=0), 1: leafLfk (1<=x), 2: splitInt(x, 0, 0, 1)]`. -/
def liaBbTree : Array BbTreeNode :=
  let lfkLen := UInt32.ofNat lfk1StubBytes.length
  #[
    ⟨.leafLfk,  72, lfkLen, 72, 0, 0⟩, -- node 0: left leaf (x <= 0)
    ⟨.leafLfk,  72, lfkLen, 72, 0, 0⟩, -- node 1: right leaf (1 <= x)
    ⟨.splitInt, 0,  0,      0,  0, 1⟩  -- node 2: split x <= 0 | 1 <= x (children 0, 1 < 2)
  ]

def liaBbCert : SundanceCert :=
  let treeBytes := encodeBbTree liaBbTree
  let aux := pad8 treeBytes ++ pad8 lfk1StubBytes
  let steps := #[
    mkStep .assume 4 #[] #[0],
    mkStep .subLia 5 #[0] #[0, 3, 2] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-- Reserved `StepOp.subLia` `flags = 1` (`AuxSubKind.liaCutsat`) placeholder step. -/
def liaCutsatReservedStep : DecodedStep :=
  mkStep .subLia 5 #[0] #[0, 0] 1

/-! ## 5. `QF_BV`: `"BVP1"` Magic-Byte Collision Fixtures (`subBvp` vs `subArt`) -/

/-- `(assert (= x x))` over `(_ BitVec 8)` for testing `subBvp` (64-bit) vs `subArt` (32-bit). -/
def bvProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- x : BitVec 8
  let nodes := #[
    mkNode .symRef    .symRef  1 0 0, -- 0: x
    mkNode .eq        .inline2 0 0 0, -- 1: x = x
    mkNode .boolFalse .inline0 0 0 0  -- 2: false
  ]
  mkSundanceProb sorts syms nodes #[] #[] #[1] #[]

/-- Uses `StepOp.subBvp` (`0x0085`) with `bvp1_64StubBytes` (starts with `"BVP1"`). -/
def bvPolyCert : SundanceCert :=
  let aux := pad8 bvp1_64StubBytes
  let steps := #[
    mkStep .subBvp 1 #[] #[0, UInt32.ofNat bvp1_64StubBytes.length, 0, 0] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-- Uses `StepOp.subArt` (`0x0088`) with `bvp1_32StubBytes` (ALSO starts with `"BVP1"`!). -/
def bvArtCert : SundanceCert :=
  let aux := pad8 bvp1_32StubBytes
  let steps := #[
    mkStep .subArt 2 #[] #[0, UInt32.ofNat bvp1_32StubBytes.length] 0
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps aux 0 4096

/-! ## 6. `QF_DT` Algebraic Datatype Fixture (`Nat`-like `Zero | Succ(pred)`) -/

/-- Datatype `DT0 = Zero | Succ(pred : DT0)` with `PROB.DT` descriptor table. -/
def dtProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .dt 0]
  let pool  := #[1, 1, 1, 0] -- [0]: Succ arg sort; [1]: pred arg sort; [2..3]: Succ(Zero)
  let syms  := #[
    mkSym 0 .ctorSym 0 1 0, -- 0: Zero : DT0
    mkSym 1 .ctorSym 1 1 0, -- 1: Succ : DT0 -> DT0
    mkSym 2 .selSym  1 1 1  -- 2: pred : DT0 -> DT0
  ]
  let dts := #[⟨1, #[⟨0, #[]⟩, ⟨1, #[2]⟩]⟩]
  let nodes := #[
    mkNode .symRef .symRef  1 0 0, -- 0: Zero
    mkNode .symApp .symApp  1 2 2, -- 1: Succ(Zero)
    mkNode .eq     .inline2 0 0 1, -- 2: Zero = Succ(Zero)
    mkNode .not    .inline1 0 2 0  -- 3: not (Zero = Succ(Zero))
  ]
  mkSundanceProb sorts syms nodes pool #[] #[2] #[] dts

def dtCert : SundanceCert :=
  let steps := #[
    mkStep .assume  2 #[] #[0],
    mkStep .dtClash 3 #[] #[0, 1]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 0 512

/-! ## 7. Quantifiers Fixture (`forallOp` + `StepOp.instantiate` `0x00C0`) -/

/-- `(assert (forall ((x Int)) (P x))) (assert (not (P 0)))`. -/
def qiProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int]
  -- pool: [0]=1 (P arg sort), [1..2]=[0, 0] (P(x)), [3..4]=[0, 1] (forall [node 0: x], P(x)),
  --       [5..6]=[0, 3] (P(0))
  let pool  := #[1, 0, 0, 0, 1, 0, 3]
  let syms  := #[
    mkSym 0 .funSym 1 0 0, -- 0: P : Int -> Bool
    mkSym 1 .varSym 0 1 0  -- 1: x : Int (bound var)
  ]
  let lits  := #[]
  let nodes := #[
    mkNode .symRef   .symRef  1 1 0, -- 0: x
    mkNode .symApp   .symApp  0 1 2, -- 1: P(x)
    mkNode .forallOp .pooled  0 3 2, -- 2: (forall ((x Int)) (P x))
    mkNode .intPos   .literal 1 0 0, -- 3: 0
    mkNode .symApp   .symApp  0 5 2, -- 4: P(0)
    mkNode .not      .inline1 0 4 0, -- 5: not (P 0)
    mkNode .not      .inline1 0 2 0, -- 6: not (forall ...)
    mkNode .or       .inline2 0 6 4  -- 7: (or (not (forall ...)) (P 0))
  ]
  mkSundanceProb sorts syms nodes pool lits #[2, 5] #[]

def qiCert : SundanceCert :=
  let steps := #[
    mkStep .assume      2 #[] #[0],
    mkStep .assume      5 #[] #[1],
    mkStep .instantiate 7 #[] #[2, 3]
  ]
  mkSundanceCert #[] #[] #[] #[] #[] steps [] 0 512

/-! ## 8. Malformed / Negative Rejection Fixtures -/

/-- Corrupted `PROB` bytes with bad magic (`0xDEADBEEF`). -/
def badProbMagicBytes : List UInt8 :=
  u32ToBytesLE 0xDEADBEEF ++ (propProbBytes.drop 4)

/-- Corrupted `CERT` bytes with bad magic (`0xBAD0CERT`). -/
def badCertMagicBytes : List UInt8 :=
  u32ToBytesLE 0xBAD0CE47 ++ (propCertBytes.drop 4)

/-- Truncated `PROB` bytes (only 12 bytes < 64B header). -/
def truncatedProbBytes : List UInt8 :=
  propProbBytes.take 12

/-- Corrupted `PROB` bytes with unsupported wire version `2`. -/
def badProbVersionBytes : List UInt8 :=
  propProbBytes.take 4 ++ u32ToBytesLE 2 ++ propProbBytes.drop 8

end LeanQbe.T.Examples.Sundance.Ref.Corpus

end
