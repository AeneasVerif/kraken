/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF
public import Std.Tactic.BVDecide.LRAT.Checker
public import LeanQbe.T.Examples.Dimacs.Format
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.RegaFlat

/-!
# Self-Hosting Wave A1 Pure-Buffer Kernels (`SelfHostWaveA1Kernels`)

Arch-neutral pure-Lean entrypoints shared verbatim between:
1. `LeanLCNF` (`FromIRElab` → `O(N log N)` `lowerModuleHo` → `Driver.compileTFlatFns` →
   native x86-64 linked against the 80-function pure-C0 runtime `rtC0CoreMod` + 5-function
   host slab/panic shim `test/lcnf/lcnf_c0rt_shim.c`, `0` `lcnf_rt.c` functions).
2. Lean 4's built-in compiler (`lean -c` → `leanc -O3`).

Targets covered:
- `Dimacs.parseDimacs` (`LeanQbe.T.Examples.Dimacs.Format`)
- `Std.Tactic.BVDecide.LRAT.check` (`Std.Tactic.BVDecide.LRAT.Checker`)
- `Cec.Seq.parseAiger19` (`LeanQbe.T.Examples.Cec.Seq.Aiger19`)
- `Cec.Model.cecCheckWith` (`LeanQbe.T.Examples.Cec.Model.Checker`, higher-order oracle closures)
- `Rega.lowerFlatFn` (`LeanQbe.T.RegaFlat`, `956` decls, `68` closures, `maxAp = 10`)
- `runSpill64WaveA1` (`64`-parameter direct calls + `64`-parameter closure partial-app/saturation
  spilling across `extra_args[0..31]` and overflow `extra_hi[0..26]` at `rt + 33688`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.SelfHostWaveA1Kernels

open Std.Internal.Sat
open Std.Tactic.BVDecide.LRAT
open LeanQbe.T
open LeanQbe.T.Examples.Dimacs
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Model

/-- Deterministic 64-bit FNV/SplitMix accumulator preventing loop dead-code elimination. -/
def mixW64 (h x : UInt64) : UInt64 :=
  let z := (h ^^^ (x + 0x9e3779b97f4a7c15)) * 0xbf58476d1ce4e5b9
  z ^^^ (z >>> 27)

/-! ## 1. `Dimacs.parseDimacs` Pure-Buffer Kernel -/

/-- Valid 4-variable, 9-clause ASCII DIMACS CNF with comments and multi-digit variable bounds. -/
def dimacsGoodBytes : ByteArray :=
  ("c Wave A1 DIMACS fixture\n" ++
   "p cnf 4 9\n" ++
   "1 2 0\n" ++
   "-1 3 0\n" ++
   "-2 4 0\n" ++
   "-3 -4 0\n" ++
   "1 -3 4 0\n" ++
   "-1 2 -4 0\n" ++
   "2 3 -4 0\n" ++
   "-2 -3 4 0\n" ++
   "-1 -2 -3 0\n").toUTF8

/-- Malformed ASCII DIMACS CNF (variable `9 > mv = 4`, must parse to `none`). -/
def dimacsBadBytes : ByteArray :=
  "p cnf 4 2\n1 9 0\n-1 2 0\n".toUTF8

def hashParsedCnf (cnf : CNF Nat) (seed : UInt64) : UInt64 :=
  cnf.clauses.foldl (fun acc cl =>
    cl.literals.foldl (fun a (v, pol) =>
      mixW64 a (v.toUInt64 * 2 + (if pol then 1 else 0)))
      (mixW64 acc cl.literals.length.toUInt64))
    (mixW64 seed cnf.clauses.size.toUInt64)

@[noinline] def dimacsStep (goodL badL : List UInt8) (acc : UInt64) : UInt64 :=
  match parseDimacs goodL, parseDimacs badL with
  | some cnf, none => hashParsedCnf cnf acc
  | _, _ => 0xdead0001

def runDimacsLoop : Nat → List UInt8 → List UInt8 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | n + 1, goodL, badL, acc => runDimacsLoop n goodL badL (dimacsStep goodL badL acc)

@[noinline] def runDimacsWaveA1 (goodBa badBa : @& ByteArray) (reps : UInt64) : UInt64 :=
  let goodL := goodBa.toList
  let badL := badBa.toList
  runDimacsLoop reps.toNat goodL badL 0x1001

/-! ## 2. `Std.Tactic.BVDecide.LRAT.check` Pure-Buffer Kernel -/

/-- Convert a `1`-based `CNF Nat` (from `Dimacs.parseDimacs`) into `0`-based `CNF Nat` atoms
expected by `Std.Tactic.BVDecide.LRAT.check`. -/
def cnfToZeroIndexed (cnf : CNF Nat) : CNF Nat :=
  { clauses := cnf.clauses.map fun cl =>
      CNF.Clause.ofLiterals (cl.literals.map fun (v, pol) => (v - 1, pol)) }

def putU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

def encodeSignedLitU32 (lit : Int) : UInt32 :=
  let mag := lit.natAbs.toUInt32
  if lit < 0 then (mag <<< 1) ||| 1 else mag <<< 1

def decodeSignedLitU32 (w : UInt32) : Int :=
  let mag : Int := Int.ofNat (w >>> 1).toNat
  if (w &&& 1) == 1 then -mag else mag

def rdU32LE (ba : @& ByteArray) (off : Nat) : UInt32 :=
  let b0 := (ba.get! off).toUInt32
  let b1 := (ba.get! (off + 1)).toUInt32
  let b2 := (ba.get! (off + 2)).toUInt32
  let b3 := (ba.get! (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Encode `Array IntAction` (`.addRup`, `.del`, `.addEmpty`) into a compact binary wire buffer. -/
def encodeLratActions (acts : Array IntAction) : ByteArray :=
  acts.foldl (init := putU32LE ByteArray.empty acts.size.toUInt32) fun ba act =>
    match act with
    | .addRup cid lits hints =>
      let ba := putU32LE (putU32LE ba 1) cid.toUInt32
      let ba := lits.foldl (fun b l => putU32LE b (encodeSignedLitU32 l))
        (putU32LE ba lits.size.toUInt32)
      hints.foldl (fun b h => putU32LE b h.toUInt32) (putU32LE ba hints.size.toUInt32)
    | .del ids =>
      let ba := putU32LE (putU32LE ba 2) ids.size.toUInt32
      ids.foldl (fun b h => putU32LE b h.toUInt32) ba
    | .addEmpty cid hints =>
      let ba := putU32LE (putU32LE ba 3) cid.toUInt32
      hints.foldl (fun b h => putU32LE b h.toUInt32) (putU32LE ba hints.size.toUInt32)
    | .addRat .. => ba

def readNatArr : Nat → @& ByteArray → Nat → Array Nat → Array Nat × Nat
  | 0, _, pos, acc => (acc, pos)
  | k + 1, ba, pos, acc =>
    readNatArr k ba (pos + 4) (acc.push (rdU32LE ba pos).toNat)

def readIntLitArr : Nat → @& ByteArray → Nat → Array Int → Array Int × Nat
  | 0, _, pos, acc => (acc, pos)
  | k + 1, ba, pos, acc =>
    readIntLitArr k ba (pos + 4) (acc.push (decodeSignedLitU32 (rdU32LE ba pos)))

def decodeLratLoop : Nat → @& ByteArray → Nat → Array IntAction → Option (Array IntAction)
  | 0, _, _, acc => some acc
  | k + 1, ba, pos, acc =>
    if pos + 8 > ba.size then none
    else
      let tag := (rdU32LE ba pos).toNat
      if tag == 1 then
        let cid := (rdU32LE ba (pos + 4)).toNat
        if pos + 12 > ba.size then none
        else
          let nLits := (rdU32LE ba (pos + 8)).toNat
          if pos + 12 + 4 * nLits + 4 > ba.size then none
          else
            let (lits, pos1) := readIntLitArr nLits ba (pos + 12) #[]
            let nHints := (rdU32LE ba pos1).toNat
            if pos1 + 4 + 4 * nHints > ba.size then none
            else
              let (hints, pos2) := readNatArr nHints ba (pos1 + 4) #[]
              decodeLratLoop k ba pos2 (acc.push (.addRup cid lits hints))
      else if tag == 2 then
        let nIds := (rdU32LE ba (pos + 4)).toNat
        if pos + 8 + 4 * nIds > ba.size then none
        else
          let (ids, pos1) := readNatArr nIds ba (pos + 8) #[]
          decodeLratLoop k ba pos1 (acc.push (.del ids))
      else if tag == 3 then
        let cid := (rdU32LE ba (pos + 4)).toNat
        if pos + 12 > ba.size then none
        else
          let nHints := (rdU32LE ba (pos + 8)).toNat
          if pos + 12 + 4 * nHints > ba.size then none
          else
            let (hints, pos1) := readNatArr nHints ba (pos + 12) #[]
            decodeLratLoop k ba pos1 (acc.push (.addEmpty cid hints))
      else none

def decodeLratActions (ba : @& ByteArray) : Option (Array IntAction) :=
  if ba.size < 4 then none
  else decodeLratLoop (rdU32LE ba 0).toNat ba 4 #[]

/-- Unsatisfiable 3-variable 8-clause full Boolean cube in DIMACS format. -/
def lratCnfBytes : ByteArray :=
  ("p cnf 3 8\n" ++
   "1 2 3 0\n" ++
   "1 2 -3 0\n" ++
   "1 -2 3 0\n" ++
   "1 -2 -3 0\n" ++
   "-1 2 3 0\n" ++
   "-1 2 -3 0\n" ++
   "-1 -2 3 0\n" ++
   "-1 -2 -3 0\n").toUTF8

/-- Valid multi-step RUP + deletion LRAT proof refuting `lratCnfBytes`. -/
def lratGoodBytes : ByteArray :=
  encodeLratActions
    #[ .addRup 9 #[1, 2] #[1, 2]
     , .del #[1, 2]
     , .addRup 10 #[1] #[9, 3, 4]
     , .del #[3, 4, 9]
     , .addRup 11 #[2] #[10, 5, 6]
     , .del #[5, 6]
     , .addEmpty 12 #[10, 11, 7, 8] ]

/-- Invalid LRAT proof referencing deleted clause `1` and missing hint `8` (`check = false`). -/
def lratBadBytes : ByteArray :=
  encodeLratActions
    #[ .addRup 9 #[1, 2] #[1, 2]
     , .del #[1, 2]
     , .addRup 10 #[1] #[1, 3, 4]
     , .addEmpty 11 #[10, 7] ]

@[noinline] def lratStep (cnfL : List UInt8) (goodBa badBa : @& ByteArray) (acc : UInt64) :
    UInt64 :=
  match parseDimacs cnfL, decodeLratActions goodBa, decodeLratActions badBa with
  | some cnf1, some goodActs, some badActs =>
    let cnf0 := cnfToZeroIndexed cnf1
    let okGood := Std.Tactic.BVDecide.LRAT.check goodActs cnf0
    let okBad := Std.Tactic.BVDecide.LRAT.check badActs cnf0
    if okGood && !okBad then
      mixW64 acc (goodActs.size.toUInt64 * 257 + cnf0.clauses.size.toUInt64)
    else 0xdead0002
  | _, _, _ => 0xdead0003

def runLratLoop : Nat → List UInt8 → @& ByteArray → @& ByteArray → UInt64 → UInt64
  | 0, _, _, _, acc => acc
  | n + 1, cnfL, goodBa, badBa, acc =>
    runLratLoop n cnfL goodBa badBa (lratStep cnfL goodBa badBa acc)

@[noinline] def runLratWaveA1 (cnfBa goodBa badBa : @& ByteArray) (reps : UInt64) : UInt64 :=
  let cnfL := cnfBa.toList
  runLratLoop reps.toNat cnfL goodBa badBa 0x2002

/-! ## 3. `Cec.Seq.parseAiger19` Pure-Buffer Kernel -/

/-- 5-field sequential AIGER fixture (`M=4, I=2, L=1, O=1, A=1` + binary delta-encoded AND). -/
def aiger5Bytes : ByteArray :=
  ByteArray.mk ("aig 4 2 1 1 1\n8\n6\n".toUTF8.data ++ #[4, 2])

/-- 9-field AIGER 1.9 fixture exercising latches+reset, bad, constraints, justice, fair, & ANDs. -/
def aiger9Bytes : ByteArray :=
  ByteArray.mk
    (("aig 3 1 1 0 1 1 1 1 1\n" ++
      "6 0\n" ++
      "7\n" ++
      "2\n" ++
      "2\n4\n6\n" ++
      "3\n").toUTF8.data ++ #[2, 2])

/-- Malformed 10-field header rejected by `parseAiger19`. -/
def aigerBadBytes : ByteArray :=
  "aig 1 1 0 0 0 0 0 0 0 0\n".toUTF8

def hashAiger19 (a : Aiger19) (acc : UInt64) : UInt64 :=
  let h0 := mixW64 acc (a.nFields.toUInt64 * 131 + a.base.I.toUInt64 * 17 + a.base.L.toUInt64)
  let h1 := mixW64 h0 (a.bad.size.toUInt64 * 31 + a.cons.size.toUInt64 * 7 + a.fair.size.toUInt64)
  let h2 := a.justice.foldl (fun h j => mixW64 h j.size.toUInt64) h1
  a.base.ands.foldl (fun h (r0, r1) => mixW64 h (r0.toUInt64 * 65537 + r1.toUInt64)) h2

@[noinline] def aigerStep (b5 b9 bBad : List UInt8) (acc : UInt64) : UInt64 :=
  match parseAiger19 b5, parseAiger19 b9, parseAiger19 bBad with
  | some a5, some a9, none => hashAiger19 a9 (hashAiger19 a5 acc)
  | _, _, _ => 0xdead0004

def runAigerLoop : Nat → List UInt8 → List UInt8 → List UInt8 → UInt64 → UInt64
  | 0, _, _, _, acc => acc
  | n + 1, b5, b9, bBad, acc => runAigerLoop n b5 b9 bBad (aigerStep b5 b9 bBad acc)

@[noinline] def runAiger19WaveA1 (ba5 ba9 baBad : @& ByteArray) (reps : UInt64) : UInt64 :=
  runAigerLoop reps.toNat ba5.toList ba9.toList baBad.toList 0x3003

/-! ## 4. `Cec.Model.cecCheckWith` Higher-Order Pure-Buffer Kernel -/

def assignOfMaskW (m v : Nat) : Bool :=
  (m / 2 ^ v) % 2 == 1

def clauseBoundOkW (maxVars : Nat) (cl : CNF.Clause Nat) : Bool :=
  cl.atoms.all fun v => v < maxVars

def clauseEvalW (α : Nat → Bool) (cl : CNF.Clause Nat) : Bool :=
  cl.literals.any fun lit => α lit.1 == lit.2

def cnfEvalW (α : Nat → Bool) (c : CNF Nat) : Bool :=
  c.clauses.all (clauseEvalW α)

def smallSatUnsatW (maxVars : Nat) (c : CNF Nat) : Bool :=
  c.clauses.all (clauseBoundOkW maxVars) &&
  (List.range (2 ^ maxVars)).all fun m => !(cnfEvalW (assignOfMaskW m) c)

def cutPairsMatchW (vals : Array Bool) : List UInt32 → List UInt32 → Bool
  | [], [] => true
  | l :: ls, r :: rs =>
    (Aig.evalLitIn vals l == Aig.evalLitIn vals r) && cutPairsMatchW vals ls rs
  | _, _ => false

def smallArtCheckW (maxAtoms : Nat) : CutArtOracle :=
  fun g lhs rhs =>
    (g.A ≤ maxAtoms) &&
    (lhs.length == rhs.length) &&
    (List.range (2 ^ (g.A + 1))).all fun m =>
      cutPairsMatchW (g.evalNodes (assignOfMaskW m)) lhs rhs

/-- Associative 3-input AND miter `(a ∧ b) ∧ c` vs `a ∧ (b ∧ c)`. -/
def cecEqProbBytes : ByteArray :=
  ByteArray.mk (encodeCecProb 3 [(2, 4), (8, 6), (4, 6), (2, 12)] [(10, 14)]).toArray

/-- `CEH2` equivalence proof using `strash` + `equivSat` + `outputSat` (`cecAccept = 20`). -/
def cecEqSatHintsBytes : ByteArray :=
  ByteArray.mk
    (encodeCecHints [.strash 8, .equivSat 7 10 0 [4, 5, 6, 7], .outputSat []]).toArray

/-- `CEH2` equivalence proof using `equivArtCut` semantic cut oracle (`cecAccept = 20`). -/
def cecEqArtHintsBytes : ByteArray :=
  ByteArray.mk
    (encodeCecHints [.strash 8, .equivArtCut [14] [10] [1, 2, 3] [4, 5, 6, 7] [7],
      .outputSat []]).toArray

/-- Non-equivalent miter `a ∧ b` vs `a`. -/
def cecNeqProbBytes : ByteArray :=
  ByteArray.mk (encodeCecProb 2 [(2, 4)] [(6, 2)]).toArray

/-- Valid counterexample PI assignment (`cecSat = 10`). -/
def cecCexHintsBytes : ByteArray :=
  ByteArray.mk (encodeCecHints [.strash 4, .cexPi #[1]]).toArray

/-- Unsound/forged hint sequence on non-equivalent miter (`cecReject = 0`). -/
def cecBadHintsBytes : ByteArray :=
  ByteArray.mk (encodeCecHints [.strash 4, .outputSat [3, 4]]).toArray

@[noinline] def cecStep (eqP eqSatH eqArtH neqP cexH badH : List UInt8) (acc : UInt64) : UInt64 :=
  let satOr : SatOracle := smallSatUnsatW 8
  let artOr : CutArtOracle := smallArtCheckW 4
  let r1 := cecCheckWith satOr artOr eqP eqSatH
  let r2 := cecCheckWith satOr artOr eqP eqArtH
  let r3 := cecCheckWith satOr artOr neqP cexH
  let r4 := cecCheckWith satOr artOr neqP badH
  if r1 == 20 && r2 == 20 && r3 == 10 && r4 == 0 then
    mixW64 acc (r1 * 1000 + r2 * 100 + r3 * 10 + r4)
  else 0xdead0005

def runCecLoop :
    Nat → List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8 → List UInt8 →
    UInt64 → UInt64
  | 0, _, _, _, _, _, _, acc => acc
  | n + 1, eqP, eqSatH, eqArtH, neqP, cexH, badH, acc =>
    runCecLoop n eqP eqSatH eqArtH neqP cexH badH
      (cecStep eqP eqSatH eqArtH neqP cexH badH acc)

@[noinline] def runCecWaveA1
    (eqP eqSatH eqArtH neqP cexH badH : @& ByteArray) (reps : UInt64) : UInt64 :=
  runCecLoop reps.toNat eqP.toList eqSatH.toList eqArtH.toList
    neqP.toList cexH.toList badH.toList 0x4004

/-! ## 5. `LeanQbe.T.Rega.lowerFlatFn` Self-Hosted Compiler Pass Kernel -/

abbrev WaveDir := UInt64 × UInt64 × UInt64

def mkWaveIsa (nAlloc : Nat) : Isa where
  Reg := Nat
  VReg := Nat
  Cond := Nat
  Directive := WaveDir
  gpr := {
    condReads := fun _ => 1#8
    negCond := fun c => if Nat.beq c 0 then 1 else 0
    zeroFlags := [0]
    clearFlags := []
    mov := fun d s => [(1, d.toUInt64, s.toUInt64)]
    movi := fun d c => [(2, d.toUInt64, c.toNat.toUInt64)]
    setcc := fun d c => [(3, d.toUInt64, c.toUInt64)]
    jmp := fun _ => [(4, 0, 0)]
    jcc := fun c _ => [(5, c.toUInt64, 0)]
    jnzGpr := fun r _ => ([(6, r.toUInt64, 0)], 1#8)
    op := fun {sig rs} code pas dsts _ =>
      match sig, rs, code, pas, dsts with
      | _, _, .add (.bits 64), (.gpr a, .gpr b, ()), (.gpr d, ()) =>
        some ([(10, d.toUInt64, (a * 64 + b).toUInt64)], 1#8)
      | _, _, .sub (.bits 64), (.gpr a, .gpr b, ()), (.gpr d, ()) =>
        some ([(11, d.toUInt64, (a * 64 + b).toUInt64)], 1#8)
      | _, _, .xor (.bits 64), (.gpr a, .gpr b, ()), (.gpr d, ()) =>
        some ([(12, d.toUInt64, (a * 64 + b).toUInt64)], 1#8)
      | _, _, .cmp _ (.bits 64), (.gpr a, .gpr b, ()), (.gpr d, ()) =>
        some ([(13, d.toUInt64, (a * 64 + b).toUInt64)], 1#8)
      | _, _, _, _, _ => none
    load := fun _ d _ => some ([(14, d.toUInt64, 0)], 0#8)
    store := fun _ _ _ => some ([(15, 0, 0)], 0#8)
    supportsScalarOp := defaultSupportsScalarOp [8, 16, 32, 64] false false false
  }
  vec := {
    vecScratch := [4], vecAllocatable := [0, 1, 2, 3], vecArgRegs := [0, 1], vecRetRegs := [0]
    isAbiVec := fun _ => false, vecSlotWidth := fun _ => none
    vmov := fun _ _ _ => [], vmovi := fun _ _ _ => none
    vslotSt := fun _ _ _ => [], vslotLd := fun _ _ _ => []
    vop := fun _ _ _ _ => none, vload := fun _ _ _ => none, vstore := fun _ _ _ => none
    supportsVecOp := fun _ _ => false
  }
  frame := {
    label := fun s => (0, s.length.toUInt64, 0)
    sp := 0
    scratch := [1]
    allocatable := (List.range nAlloc).map (· + 2)
    calleeSaved := [nAlloc + 2, nAlloc + 3]
    raRegs := []
    argRegs := (List.range (Nat.min nAlloc 6)).map (· + 2)
    retRegs := [2]
    raBytes := 8
    frameSize := (8 * ·)
    prologue := fun n => ([(20, n.toUInt64, 0)], 0#8)
    epilogue := fun n => ([(21, n.toUInt64, 0)], 0#8)
    slotSt := fun i s => [(7, i.toUInt64, s.toUInt64)]
    slotLd := fun d i => [(8, d.toUInt64, i.toUInt64)]
    canonAbi := fun _ _ => ([], 0#8)
    call := fun _ => [(16, 0, 0)]
    exitJmp := fun _ => [(4, 0, 1)]
    ret := [(22, 0, 0)]
  }

/-- Straight-line `n`-op `TFlat [i64]` chain (`add` / `xor` / `sub` alternating). -/
def mkWaveChainFlat : Nat → TFlat [i64]
  | 0 => .ret (.var 0, ())
  | k + 1 =>
    let op : Op K [i64] :=
      if k % 3 == 0 then ⟨.add i64, (.var 0, .var 1, ())⟩
      else if k % 3 == 1 then ⟨.xor i64, (.var 0, .var 1, ())⟩
      else ⟨.sub i64, (.var 0, .var 1, ())⟩
    .let_ op (mkWaveChainFlat k)

/-- Loop + `.jnz` diamond `TFlatFn` (`if i != 0 then jump(acc + i, i - x) else ret`). -/
def mkWaveLoopFlatFn : TFlatFn :=
  let loopBody : TFlat [i64] :=
    .let_ ⟨.cmp .ne i64, (.var 0, .var 2, ())⟩
      (.jnz (.var 0)
        (.let_ ⟨.add i64, (.var 2, .var 1, ())⟩
          (.let_ ⟨.sub i64, (.var 2, .var 4, ())⟩
            (.jump (ts := [i64, i64]) 0 (.var 1, .var 0, ()))))
        (.ret (.var 2, ())))
  { name := "wave_loop"
    as := [i64, i64]
    rs := [i64]
    body := .group (sig := [[i64, i64]]) (.cons loopBody .nil)
      (.jump (ts := [i64, i64]) 0 (.var 1, .var 0, ())) }

/-- High-register-pressure `TFlatFn` keeping 8 values live simultaneously across arithmetic uses
under a 4-GPR `Isa` (`mkWaveIsa 4`), forcing stack-slot spills and reloads in `Rega.lowerFlatFn`. -/
def mkWaveSpillFlatFn : TFlatFn :=
  let b : TFlat [i64] :=
    .let_ ⟨.add i64, (.var 0, .var 1, ())⟩ <|
    .let_ ⟨.xor i64, (.var 0, .var 2, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 2, ())⟩ <|
    .let_ ⟨.sub i64, (.var 0, .var 4, ())⟩ <|
    .let_ ⟨.xor i64, (.var 0, .var 4, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 6, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 5, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 4, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 5, ())⟩ <|
    .let_ ⟨.add i64, (.var 0, .var 6, ())⟩ <|
    .ret (.var 0, ())
  { name := "wave_spill8", as := [i64, i64, i64], rs := [i64], body := b }

def mkChainHints (nOps : Nat) : Hints Nat Nat Nat :=
  { dest := (List.range nOps).foldl (fun d i => d.insert (2 + i) (.gpr (4 + i % 4))) .empty }

def waveLoopHints : Hints Nat Nat Nat :=
  { dest := (((Trie.empty.insert 4 (.gpr 5)).insert 5 (.gpr 2)).insert 6 (.gpr 4))
    entry := Trie.empty.insert 0
      { live := [(.var 1, .gpr 3)], ploc := [.gpr 2, .gpr 4], liveZ := [false], plocZ := [] } }

def waveSpillHints : Hints Nat Nat Nat :=
  { dest := [(3, 6), (4, 2), (5, 2), (6, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 5), (12, 2)]
      |>.foldl (fun d (k, r) => d.insert k (.gpr r)) .empty
    saved := [6] }

def hashWaveDirs (ds : List WaveDir) (acc : UInt64) : UInt64 :=
  ds.foldl (fun h (op, a, b) => mixW64 h (op * 1048573 + a * 1021 + b))
    (mixW64 acc ds.length.toUInt64)

@[noinline] def regaStep (isa14 isa4 : Isa)
    (hChain hLoop : isa14.Hints) (hSpill : isa4.Hints)
    (fnChain fnLoop fnSpill : TFlatFn) (acc : UInt64)
    (proj14 : isa14.Directive → WaveDir) (proj4 : isa4.Directive → WaveDir) : UInt64 :=
  let ext0 : Rega.Ext := { callees := [], exits := [] }
  match Rega.lowerFlatFn isa14 hChain ext0 fnChain,
        Rega.lowerFlatFn isa14 hLoop ext0 fnLoop,
        Rega.lowerFlatFn isa4 hSpill ext0 fnSpill with
  | .ok d1, .ok d2, .ok d3 =>
    let acc1 := hashWaveDirs (d1.map proj14) acc
    let acc2 := hashWaveDirs (d2.map proj14) acc1
    hashWaveDirs (d3.map proj4) acc2
  | _, _, _ => 0xdead0006

def runRegaLoop (isa14 isa4 : Isa)
    (hChain hLoop : isa14.Hints) (hSpill : isa4.Hints)
    (fnChain fnLoop fnSpill : TFlatFn)
    (proj14 : isa14.Directive → WaveDir) (proj4 : isa4.Directive → WaveDir) :
    Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    runRegaLoop isa14 isa4 hChain hLoop hSpill fnChain fnLoop fnSpill proj14 proj4 n
      (regaStep isa14 isa4 hChain hLoop hSpill fnChain fnLoop fnSpill acc proj14 proj4)

@[noinline] def runRegaWaveA1 (nOps : UInt64) (reps : UInt64) : UInt64 :=
  let isa14 := mkWaveIsa 14
  let isa4 := mkWaveIsa 4
  let hChain : isa14.Hints := mkChainHints nOps.toNat
  let hLoop : isa14.Hints := waveLoopHints
  let hSpill : isa4.Hints := waveSpillHints
  let fnChain : TFlatFn :=
    { name := "wave_chain", as := [i64, i64], rs := [i64], body := mkWaveChainFlat nOps.toNat }
  let fnLoop := mkWaveLoopFlatFn
  let fnSpill := mkWaveSpillFlatFn
  runRegaLoop isa14 isa4 hChain hLoop hSpill fnChain fnLoop fnSpill id id reps.toNat 0x5005

/-! ## 6. `> 37`-Parameter Spilling (`64` Params Direct + Higher-Order Closure Saturation) -/

@[noinline] def mix64Direct
    (a00 a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
     a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 : UInt64) : UInt64 :=
  let xs : List UInt64 :=
    [a00, a01, a02, a03, a04, a05, a06, a07, a08, a09, a10, a11, a12, a13, a14, a15,
     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
     a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47,
     a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63]
  (xs.zip (List.range 64)).foldl (fun acc (v, idx) =>
    acc + v * (idx.toUInt64 * 131 + 17)) 0

@[noinline] def mix48Boxed
    (b00 b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11
     b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
     b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35
     b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 : Nat) : Nat :=
  let xs : List Nat :=
    [b00, b01, b02, b03, b04, b05, b06, b07, b08, b09, b10, b11,
     b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23,
     b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35,
     b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47]
  (xs.zip (List.range 48)).foldl (fun acc (v, idx) =>
    acc + v * (idx + 3)) 0

@[noinline] def applyClo40 {α β : Type}
    (f : α → α → α → α → α → α → α → α → α → α →
         α → α → α → α → α → α → α → α → α → α →
         α → α → α → α → α → α → α → α → α → α →
         α → α → α → α → α → α → α → α → α → α → β)
    (c00 c01 c02 c03 c04 c05 c06 c07 c08 c09
     c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
     c20 c21 c22 c23 c24 c25 c26 c27 c28 c29
     c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 : α) : β :=
  f c00 c01 c02 c03 c04 c05 c06 c07 c08 c09
    c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
    c20 c21 c22 c23 c24 c25 c26 c27 c28 c29
    c30 c31 c32 c33 c34 c35 c36 c37 c38 c39

@[noinline] def spill64Step (s : UInt64) (acc : UInt64) : UInt64 :=
  let d := mix64Direct
    (s + 0)  (s + 1)  (s + 2)  (s + 3)  (s + 4)  (s + 5)  (s + 6)  (s + 7)
    (s + 8)  (s + 9)  (s + 10) (s + 11) (s + 12) (s + 13) (s + 14) (s + 15)
    (s + 16) (s + 17) (s + 18) (s + 19) (s + 20) (s + 21) (s + 22) (s + 23)
    (s + 24) (s + 25) (s + 26) (s + 27) (s + 28) (s + 29) (s + 30) (s + 31)
    (s + 32) (s + 33) (s + 34) (s + 35) (s + 36) (s + 37) (s + 38) (s + 39)
    (s + 40) (s + 41) (s + 42) (s + 43) (s + 44) (s + 45) (s + 46) (s + 47)
    (s + 48) (s + 49) (s + 50) (s + 51) (s + 52) (s + 53) (s + 54) (s + 55)
    (s + 56) (s + 57) (s + 58) (s + 59) (s + 60) (s + 61) (s + 62) (s + 63)
  let base := (s % 97).toNat
  let clo := mix48Boxed
    (base + 0) (base + 1) (base + 2) (base + 3)
    (base + 4) (base + 5) (base + 6) (base + 7)
  let cRes := applyClo40 clo
    (base + 8)  (base + 9)  (base + 10) (base + 11) (base + 12)
    (base + 13) (base + 14) (base + 15) (base + 16) (base + 17)
    (base + 18) (base + 19) (base + 20) (base + 21) (base + 22)
    (base + 23) (base + 24) (base + 25) (base + 26) (base + 27)
    (base + 28) (base + 29) (base + 30) (base + 31) (base + 32)
    (base + 33) (base + 34) (base + 35) (base + 36) (base + 37)
    (base + 38) (base + 39) (base + 40) (base + 41) (base + 42)
    (base + 43) (base + 44) (base + 45) (base + 46) (base + 47)
  mixW64 acc (d ^^^ cRes.toUInt64)

def runSpill64Loop : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, s, acc => runSpill64Loop n (s + 7) (spill64Step s acc)

@[noinline] def runSpill64WaveA1 (seed : UInt64) (reps : UInt64) : UInt64 :=
  runSpill64Loop reps.toNat seed 0x6006

end LeanQbeTest.T.SelfHostWaveA1Kernels
