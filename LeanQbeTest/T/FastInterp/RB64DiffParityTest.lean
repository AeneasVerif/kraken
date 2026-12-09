/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.Cec.KissatLinkMod
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.LeanLCNF.LcnfC0Rt
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
import LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.LayoutLemmas
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
meta import LeanQbe.T.Examples.FastInterp.CecFi
meta import LeanQbe.T.Examples.Cec.KissatLinkMod
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.LeanLCNF.LcnfC0Rt
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
meta import LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
meta import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR5 Differential Parity & Static/Kernel Census (`RB64DiffParityTest`)

Deterministic differential parity (`RB64.run`, RB64 `AVM.run`, RB64 `runPackedSafe`, legacy FI
`AVM.run`, legacy FI `runPackedSafe`) and post-FI-ROAD-6b static/kernel census covering:
1. All 8 benchmark suites (`Collatz`, `LRAT`, `UnionFind`, `BigNum`, `Arisca`, `Bitblast`, `Cec`,
   `Kissat`).
2. `LcnfC0BigNum` / `BigNumGmpP1` / `BigNumGmpP2` (`rtR0R1Mod`), `LcnfC0Full` (`rtC0CoreMod`),
   and `LcnfSoftFloatBigRat` (`softFloatMod`, `rtC0FullMod`, `rtC0FullWithBigRatMod`).
3. Hard `pp.dirtyOk == true` parity, post-6b `checkPacked` (`verifySuperDead`), `op 128`, `op 129`,
   `op 130` subops `0..9`, `skipDead`/chain superop census, CISC-amode census, and `ldBool` cold
   delta (`0` in RB64 vs `1` in legacy FI).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64DiffParityTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.UnionFind
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.SoftFloat
open LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Static Census, `runPackedSafe` Bridge (`<= std3`), & Pipeline Comparison -/

private structure StaticCensus where
  fns : Nat
  insns : Nat
  wordsBytes : Nat
  constsBytes : Nat
  coldTotal : Nat
  coldOp255 : Nat
  coldLdBool : Nat
  op128Limbs : Nat
  op128Words : Nat
  op129NatDiv : Nat
  op130Std : Nat
  op130Words : Nat
  stdSubops : Array Nat
  superTotal : Nat
  superChain : Nat
  superSkipDead : Nat
  amodeInstrs : Nat
  amodeWords : Nat
  packedValid : Bool
  dirtyOk : Bool
  deriving Repr, BEq

private def isAmodeInstr : FastInterp.Instr → Bool
  | .ld1d .. | .ld4d .. | .ld8d ..
  | .st1d .. | .st4d .. | .st8d ..
  | .ld1x .. | .ld4x .. | .ld8x ..
  | .st1x .. | .st4x .. | .st8x .. => true
  | _ => false

private def isAmodeOp (op : UInt8) : Bool :=
  op == 4 || op == 18 || op == 22 || op == 66 || op == 95 || op == 102 ||
  (137 ≤ op && op ≤ 142)

private def countSubop (ks : Array StdKernelEntry) (sub : UInt8) : Nat :=
  ks.foldl (fun acc e => if e.desc.subop == sub then acc + 1 else acc) 0

private def countColdLdBool (cold : Array FastInterp.Instr) : Nat :=
  cold.foldl (fun acc ins => match ins with | .ldBool .. => acc + 1 | _ => acc) 0

private def collectCensus (P : FastInterp.Prog) (pp : PackedProg) : StaticCensus := Id.run do
  let n := pp.words.size / 8
  let mut pc := 0
  let mut op128W := 0
  let mut op129W := 0
  let mut op130W := 0
  let mut op255W := 0
  let mut supTot := 0
  let mut supCh := 0
  let mut supSkd := 0
  let mut amW := 0
  while pc < n do
    let op := pp.words.get! (pc * 8)
    match superDescOfOp? op with
    | some d =>
      supTot := supTot + 1
      if d.chain != .none then supCh := supCh + 1
      if d.skipDead != 0 then supSkd := supSkd + 1
      pc := pc + d.shape.len
    | none =>
      if op == limbOpcode then op128W := op128W + 1
      if op == natDivOpcode then op129W := op129W + 1
      if op == stdKernelOpcode then op130W := op130W + 1
      if op == coldOpcode then op255W := op255W + 1
      if isAmodeOp op then amW := amW + 1
      pc := pc + 1
  let subs := (Array.range 10).map fun k => countSubop pp.stdKernels (UInt8.ofNat k)
  let amIns := P.code.foldl (fun acc ins => if isAmodeInstr ins then acc + 1 else acc) 0
  return {
    fns := pp.fns.size
    insns := P.code.size
    wordsBytes := pp.words.size
    constsBytes := pp.consts.size
    coldTotal := pp.cold.size
    coldOp255 := op255W
    coldLdBool := countColdLdBool pp.cold
    op128Limbs := pp.limbs.size
    op128Words := op128W
    op129NatDiv := op129W
    op130Std := pp.stdKernels.size
    op130Words := op130W
    stdSubops := subs
    superTotal := supTot
    superChain := supCh
    superSkipDead := supSkd
    amodeInstrs := amIns
    amodeWords := amW
    packedValid := checkPacked P pp
    dirtyOk := pp.dirtyOk
  }

private structure DualBuild where
  rProg : RB64.Prog
  wStats : WindowStats
  pRb : FastInterp.Prog
  ppRb : PackedProg
  cRb : StaticCensus
  pFi : FastInterp.Prog
  ppFi : PackedProg
  cFi : StaticCensus

private def buildDual (M : Module) : Option DualBuild :=
  match QbeToRB64.compileModulePar M, FastInterp.compilePar M with
  | .ok R, .ok pFi0 =>
    match RB64.lowerParWithStats R with
    | .error _ => none
    | .ok (pRb0, ws) =>
      let pRb := fusePar (slotAllocPar pRb0)
      let ppRb := packProg pRb
      let pFi := fusePar (slotAllocPar pFi0)
      let ppFi := packProg pFi
      some {
        rProg := R
        wStats := ws
        pRb := pRb
        ppRb := ppRb
        cRb := collectCensus pRb ppRb
        pFi := pFi
        ppFi := ppFi
        cFi := collectCensus pFi ppFi
      }
  | _, _ => none

/-- Verified `<= std3` `runPackedSafe` bridge for arbitrary entry + `ByteArray` heap via
`AVM.run` termination witness (`vm_refines` + `stateRel_of_init` + `initMemRaw_refines`). -/
private def runPackedOnArgs (P : FastInterp.Prog) (pp : PackedProg) (entry : String)
    (args : List UInt64) (bs1 bs2 : ByteArray) (outlen fuel : Nat) :
    Option (List UInt64 × ByteArray) :=
  if hwf : FastInterp.Prog.wf P = true then
    if hcl : P.closed = true then
      if hchk : checkPacked P pp = true then
        if hfit : bs1.size + bs2.size + outlen < USize.size then
          match hfind : P.findFn entry with
          | none => none
          | some idx =>
            match hfn : P.fns[idx]? with
            | none => none
            | some fn =>
              if hargs : args.length ≤ fn.arity.toNat then
                let m0 := (bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1
                match hrun : FastInterp.AVM.run P fuel (FastInterp.AVM.init P entry args m0) with
                | .done _ _ =>
                  let mem0 := initMemRaw bs1 bs2 outlen
                  let st := initVMState fn args mem0
                  have hmem : mem0.size < USize.size := by
                    simpa [mem0, initMemRaw_size] using hfit
                  have hrel := stateRel_of_init hwf hcl hfind hfn hargs hmem
                    (initMemRaw_refines bs1 bs2 outlen hfit)
                  have hs : VM.SafeHalts P st := (vm_refines hwf hrel hrun).1
                  some (runPackedSafe P pp hchk st.pc () st.hi st.mem st.stk st.retCount hs)
                | _ => none
              else none
        else none
      else none
    else none
  else none

/-- Verified `<= std3` `runPackedSafe` bridge for canonical base-0 6-argument FastInterp entries. -/
private def runPackedOn6 (P : FastInterp.Prog) (pp : PackedProg) (entry : String)
    (bs1 bs2 : ByteArray) (outlen fuel : Nat) : Option (List UInt64 × ByteArray) :=
  runPackedOnArgs P pp entry (canonArgsList bs1.size bs2.size outlen) bs1 bs2 outlen fuel

/-- 5-way differential parity on a base-0 6-arg workload:
`RB64.run` == RB64 `AVM.run` == RB64 `runPackedSafe` == FI `AVM.run` == FI `runPackedSafe`,
checking both return words and final output `ByteArray` bytes. -/
private def diffParity6 (db : DualBuild) (entry : String)
    (bs1 bs2 : ByteArray) (outlen fuel : Nat) (expRc : Option UInt64 := none) : Bool :=
  let args := canonArgsList bs1.size bs2.size outlen
  let m0 := (bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1
  let rSem := match RB64.run db.rProg fuel (RB64.init db.rProg entry args m0) with
    | .done rs _ => some rs
    | _ => none
  let rRbAvm := match FastInterp.AVM.run db.pRb fuel (FastInterp.AVM.init db.pRb entry args m0) with
    | .done rs _ => some rs
    | _ => none
  let rFiAvm := match FastInterp.AVM.run db.pFi fuel (FastInterp.AVM.init db.pFi entry args m0) with
    | .done rs _ => some rs
    | _ => none
  match rSem, rRbAvm, rFiAvm,
        runPackedOn6 db.pRb db.ppRb entry bs1 bs2 outlen fuel,
        runPackedOn6 db.pFi db.ppFi entry bs1 bs2 outlen fuel with
  | some rs0, some rs1, some rs2, some (rsRb, memRb), some (rsFi, memFi) =>
    let expOk := match expRc with
      | none => true
      | some rc => rs0 == [rc]
    expOk && rs0 == rs1 && rs0 == rs2 && rs0 == rsRb && rs0 == rsFi && memRb == memFi
  | _, _, _, _, _ => false

/-- 5-way differential parity on an arbitrary-arity function with explicit initial `ByteArray`. -/
private def diffParityArgs (db : DualBuild) (entry : String)
    (args : List UInt64) (mem0 : ByteArray) (fuel : Nat)
    (expRs : Option (List UInt64) := none) : Bool :=
  let m0 := mem0.data.toList.At p1
  let rSem := match RB64.run db.rProg fuel (RB64.init db.rProg entry args m0) with
    | .done rs _ => some rs
    | _ => none
  let rRbAvm := match FastInterp.AVM.run db.pRb fuel (FastInterp.AVM.init db.pRb entry args m0) with
    | .done rs _ => some rs
    | _ => none
  let rFiAvm := match FastInterp.AVM.run db.pFi fuel (FastInterp.AVM.init db.pFi entry args m0) with
    | .done rs _ => some rs
    | _ => none
  match rSem, rRbAvm, rFiAvm,
        runPackedOnArgs db.pRb db.ppRb entry args mem0 ByteArray.empty 0 fuel,
        runPackedOnArgs db.pFi db.ppFi entry args mem0 ByteArray.empty 0 fuel with
  | some rs0, some rs1, some rs2, some (rsRb, memRb), some (rsFi, memFi) =>
    let expOk := match expRs with
      | none => true
      | some e => rs0 == e
    expOk && rs0 == rs1 && rs0 == rs2 && rs0 == rsRb && rs0 == rsFi && memRb == memFi
  | _, _, _, _, _ => false

/-- Core static parity gate checked across every corpus module:
`R.wf`, `R.closed`, `R.privOk`, post-6b `checkPacked` (`verifySuperDead`), `dirtyOk == true`,
`coldLdBool == 0`, `coldOp255 <= legacy`, exact `op 128` & `op 129`, and exact `op 130` subops
`{0, 1, 2, 3, 4, 6, 7, 9}` (subops `5` `natGcd` and `8` `float64` are tracked explicitly pending
`RB64-PR4` canonical templates). -/
private def coreStaticGate (db : DualBuild) : Bool :=
  let r := db.cRb
  let f := db.cFi
  let subEq (k : Nat) := r.stdSubops.getD k 0 == f.stdSubops.getD k 0
  db.rProg.wf && db.rProg.closed && db.rProg.privOk &&
  r.packedValid && f.packedValid &&
  r.dirtyOk && f.dirtyOk &&
  r.fns == f.fns &&
  r.coldLdBool == 0 && r.coldLdBool ≤ f.coldLdBool &&
  r.coldOp255 ≤ f.coldOp255 &&
  r.op128Limbs == f.op128Limbs && r.op128Words == f.op128Words &&
  r.op129NatDiv == f.op129NatDiv &&
  subEq 0 && subEq 1 && subEq 2 && subEq 3 && subEq 4 && subEq 6 && subEq 7 && subEq 9 &&
  r.amodeWords * 1000 ≥ f.amodeWords * 995

/-! ## 2. `ldBool` Cold-Delta Verification (`A2.2` / `A5.2`) -/

private def ldBoolProbeMod : Module :=
  let f : Fn := {
    name := "ld_bool_probe"
    as := [i64]
    rs := [i64]
    body := fun _ _ (ptr, ()) =>
      .load .bool (.var ptr) fun b =>
      .let_ (op1 (.ofBool 64) (.var b)) fun (v, ()) =>
      .ret (.var v, ())
  }
  { fns := [f] }

#guard
  match buildDual ldBoolProbeMod with
  | none => false
  | some db =>
    let mem0 := ByteArray.mk #[0]
    let mem1 := ByteArray.mk #[1]
    coreStaticGate db &&
      db.cFi.coldLdBool == 1 && db.cRb.coldLdBool == 0 &&
      db.cFi.coldOp255 ≥ 1 && db.cRb.coldOp255 == 0 &&
      diffParityArgs db "ld_bool_probe" [0] mem0 200 (some [0]) &&
      diffParityArgs db "ld_bool_probe" [0] mem1 200 (some [1])

/-! ## 3. All 8 Benchmark Suites: Static Census & 5-Way Differential Parity -/

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private def u64ListBA (xs : List UInt64) : ByteArray :=
  xs.foldl pushU64LE ByteArray.empty

-- Suite 1: Collatz (`collatzFiMod` + `stageCollatzSweepMod`)
private def stageCollatzSweepFn : Fn :=
  tqbe $collatz_sweep_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %lim =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      loop @sw(%k:l = %lim) {
        %done =b ceql %k, 0
        jnz %done, { ret 1 }, {
          %r =l call $collatz_check(%k, %fuel)
          %bad =b ceql %r, 0
          jnz %bad, { ret 0 }, {
            %k1 =l sub %k, 1
            continue @sw(%k1)
          }
        }
      }
    }
  }

private def stageCollatzSweepMod : Module :=
  fiPrepassPar [("collatz_sweep_fi", ["collatz_check"])]
    (linkEntry collatzMod stageCollatzSweepFn collatzFiExtern)

#guard
  match buildDual collatzFiMod, buildDual stageCollatzSweepMod with
  | some dbC, some dbS =>
    let bsCol := u64ListBA [27, 200]
    let bsSw := u64ListBA [10, 200]
    coreStaticGate dbC && coreStaticGate dbS &&
      dbC.cFi.coldOp255 == 1 && dbC.cRb.coldOp255 == 0 &&
      dbC.cRb.superSkipDead == 1 && dbS.cRb.superSkipDead == 1 &&
      dbC.cRb.amodeWords == 1 && dbS.cRb.amodeWords == 1 &&
      diffParity6 dbC "collatz_fi" bsCol ByteArray.empty 0 50000 (some 1) &&
      diffParity6 dbS "collatz_sweep_fi" bsSw ByteArray.empty 0 100000 (some 1)
  | _, _ => false

-- Suite 2: LRAT (`stageLratMod`, `op130 = 25/25`, accept `1` & reject `0`)
private def stageLratMod : Module :=
  let m0 := lratBytesModule
  fiPrepassPar (policyToInlPlan InlinePolicy.b5 m0) m0

#guard
  match buildDual stageLratMod with
  | none => false
  | some db =>
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    coreStaticGate db &&
      db.cRb.op130Std == 25 && db.cFi.op130Std == 25 &&
      db.cRb.stdSubops.getD 0 0 == 2 &&
      db.cRb.stdSubops.getD 2 0 == 9 &&
      db.cRb.stdSubops.getD 3 0 == 8 &&
      db.cRb.stdSubops.getD 6 0 == 6 &&
      db.cRb.coldOp255 == 0 && db.cRb.superSkipDead > 0 &&
      db.cRb.amodeWords == 31 &&
      diffParity6 db "lrat_check_bytes" cnf prfOk 512 100000 (some 1) &&
      diffParity6 db "lrat_check_bytes" cnf prfBad 512 100000 (some 0)

-- Suite 3: UnionFind (`stageUfMod`, both `use_inl = 0` and `use_inl = 1`)
private def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (seed mask : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %ns =l add %seed, 0x9e3779b97f4a7c15
    %t1 =l shr %ns, 30
    %t2 =l xor %ns, %t1
    %t3 =l mul %t2, 0xbf58476d1ce4e5b9
    %t4 =l shr %t3, 27
    %t5 =l xor %t3, %t4
    %t6 =l mul %t5, 0x94d049bb133111eb
    %t7 =l shr %t6, 31
    %z =l xor %t6, %t7
    %idx =l and %z, %mask
    ⟨k ns idx⟩
  }

private def stageUfFiFn : Fn :=
  tqbe $uf_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 24
    jnz %short, { ret 0 }, {
      %cnt =l load %p1
      %p1_8 =l add %p1, 8
      %rounds =l load %p1_8
      %p1_16 =l add %p1, 16
      %use_inl =l load %p1_16
      %zcnt =b ceql %cnt, 0
      jnz %zcnt, { ret 0 }, {
        %mask =l sub %cnt, 1
        %p2chk =l and %cnt, %mask
        %notp2 =b cnel %p2chk, 0
        jnz %notp2, { ret 0 }, {
          %cap =l shr %n, 3
          %badCap =b cultl %cap, %cnt
          jnz %badCap, { ret 0 }, {
            %pairs =l shr %cnt, 1
            %queries =l shl %cnt, 1
            loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
              %rdone =b ceql %remR, 0
              jnz %rdone, { ret %chk }, {
                loop @ilp(%i:l = 0) {
                  %ilt =b cultl %i, %cnt
                  jnz %ilt, {
                    %ioff =l shl %i, 3
                    %ia =l add %po, %ioff
                    store %i, %ia
                    %i1 =l add %i, 1
                    continue @ilp(%i1)
                  }, {
                    loop @ulp(%remU:l = %pairs, %sU:l = %seed) {
                      %udone =b ceql %remU, 0
                      jnz %udone, {
                        loop @flp(%remF:l = %queries, %sF:l = %sU, %cF:l = %chk) {
                          %fdone =b ceql %remF, 0
                          jnz %fdone, {
                            %remR1 =l sub %remR, 1
                            continue @rlp(%remR1, %sF, %cF)
                          }, {
                            %nsF:l, %x:l <- ufSplitMixK(%sF, %mask)
                            %root =l call $find(%po, %x)
                            %cm =l mul %cF, 1315423911
                            %cF1 =l xor %cm, %root
                            %remF1 =l sub %remF, 1
                            continue @flp(%remF1, %nsF, %cF1)
                          }
                        }
                      }, {
                        %s1:l, %a:l <- ufSplitMixK(%sU, %mask)
                        %s2:l, %b:l <- ufSplitMixK(%s1, %mask)
                        %remU1 =l sub %remU, 1
                        %isinl =b cnel %use_inl, 0
                        jnz %isinl, {
                          call $unionInline(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }, {
                          call $union(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

private def stageUfMod : Module :=
  fiPrepassNoInlPar { fns := ufFns ++ [stageUfFiFn], externs := [], exits := [] }

#guard
  match buildDual stageUfMod with
  | none => false
  | some db =>
    let bsCall := u64ListBA [16, 2, 0]
    let bsInl := u64ListBA [16, 2, 1]
    coreStaticGate db &&
      db.cRb.coldOp255 == 0 && db.cRb.superSkipDead == 7 &&
      db.cRb.superChain == 9 && db.cRb.amodeWords == 6 &&
      diffParity6 db "uf_fi" bsCall ByteArray.empty 128 200000 &&
      diffParity6 db "uf_fi" bsInl ByteArray.empty 128 200000

-- Suite 4: BigNum (`bignumFiOptMod`, `op128 = 5/5`, `op130` sub0=`24/24`, sub9=`10/10`,
-- `mul`, `add`, `divmod` 5-way parity)
private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

#guard
  match buildDual bignumFiOptMod with
  | none => false
  | some db =>
    let a4 := u64ListBA (mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15)
    let b4 := u64ListBA (mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    let b2 := u64ListBA (mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    coreStaticGate db &&
      db.cRb.op128Limbs == 5 && db.cRb.op128Words == 5 &&
      db.cRb.op129NatDiv == 0 &&
      db.cRb.stdSubops.getD 0 0 == 24 &&
      db.cRb.stdSubops.getD 9 0 == 10 &&
      db.cFi.stdSubops.getD 5 0 == 1 && db.cRb.stdSubops.getD 5 0 == 1 &&
      db.cRb.coldOp255 < db.cFi.coldOp255 &&
      db.cRb.superSkipDead > 0 && db.cRb.amodeWords ≥ db.cFi.amodeWords &&
      diffParity6 db "bignum_fi" (mkFiInput1 0 0 a4) b4 192 200000 &&
      diffParity6 db "bignum_fi" (mkFiInput1 1 0 a4) b4 192 200000 &&
      diffParity6 db "bignum_fi" (mkFiInput1 2 0 a4) b2 192 200000 (some 1)

-- Suite 5: Arisca (`stageAriscaMod`, `op130 = 40/40`, `coldOp255: 10 -> 0`, `mul2 -> 20`)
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

private def stageAriscaMod : Module :=
  fiPrepassPar ariscaFiPlan ariscaFiMod

#guard
  match buildDual stageAriscaMod with
  | none => false
  | some db =>
    let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
    let bs2 := toBA mul2ArtBytes
    coreStaticGate db &&
      db.cRb.op130Std == 40 && db.cFi.op130Std == 40 &&
      db.cRb.stdSubops.getD 0 0 == 30 &&
      db.cRb.stdSubops.getD 2 0 == 6 &&
      db.cRb.stdSubops.getD 4 0 == 4 &&
      db.cFi.coldOp255 == 10 && db.cRb.coldOp255 == 0 &&
      db.cRb.superSkipDead > 0 && db.cRb.amodeWords == db.cFi.amodeWords &&
      diffParity6 db "arisca_check_fi" bs1 bs2 65536 500000 (some 20)

-- Suite 6: Bitblast (`stageBvMod`, `coldOp255: 214 -> 25`, `trivUnsat -> 20`)
private def stageBvMod : Module :=
  let kInl := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan
  let kb : Module := {
    fns := kInl.fns ++ LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns
    externs := []
    exits := []
  }
  let m0 := bvFiModOf kb
  let plan := mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) m0)
    [("bv_dimacs_write", ["bv_write_lit"])]
  fiPrepassPar plan m0

private def trivUnsatBvBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

#guard
  match buildDual stageBvMod with
  | none => false
  | some db =>
    let bs1 := bvFiInput1 16 (toBA trivUnsatBvBytes)
    coreStaticGate db &&
      db.cRb.stdSubops.getD 0 0 == 150 &&
      db.cRb.stdSubops.getD 2 0 == 14 &&
      db.cRb.stdSubops.getD 4 0 == 26 &&
      db.cRb.stdSubops.getD 6 0 == 9 &&
      db.cRb.stdSubops.getD 7 0 == 1 &&
      db.cFi.stdSubops.getD 8 0 == 2 && db.cRb.stdSubops.getD 8 0 == 2 &&
      db.cRb.coldOp255 < 40 && db.cFi.coldOp255 > 200 &&
      db.cRb.superSkipDead > 800 && db.cRb.amodeWords == db.cFi.amodeWords &&
      diffParity6 db "bv_solve_fi" bs1 ByteArray.empty 4096 200000 (some 20)

-- Suite 7: Cec (`stageCecMod`, `coldOp255: 188 -> 25`, `amodeWords = 6204/6204`)
private def stageCecMod : Module :=
  let m0 := cecFiModOf LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
  fiPrepassPar (policyToInlPlan (InlinePolicy.const 40) m0) m0

#guard
  match buildDual stageCecMod with
  | none => false
  | some db =>
    coreStaticGate db &&
      db.cRb.stdSubops.getD 0 0 == 150 &&
      db.cRb.stdSubops.getD 2 0 == 14 &&
      db.cRb.stdSubops.getD 4 0 == 26 &&
      db.cRb.stdSubops.getD 6 0 == 9 &&
      db.cRb.stdSubops.getD 7 0 == 1 &&
      db.cFi.stdSubops.getD 8 0 == 2 && db.cRb.stdSubops.getD 8 0 == 2 &&
      db.cRb.coldOp255 < 40 && db.cFi.coldOp255 > 180 &&
      db.cRb.superSkipDead > 850 && db.cRb.amodeWords == db.cFi.amodeWords &&
      diffParity6 db "cec_check_fi" (cecFiInput1 ByteArray.empty) ByteArray.empty 4096 200000
        (some 0)

-- Suite 8: Kissat (`stageKissatMod`, `coldOp255: 147 -> 21`, UNSAT `20` & SAT `10`)
private def stageKissatMod : Module :=
  fiPrepassPar kissatFiPlan kissatFiMod

#guard
  match buildDual stageKissatMod with
  | none => false
  | some db =>
    let bsUnsat := kissatFiInput1 10000 "p cnf 1 2\n1 0\n-1 0\n".toUTF8
    let bsSat := kissatFiInput1 10000 "p cnf 2 2\n1 2 0\n-1 2 0\n".toUTF8
    coreStaticGate db &&
      db.cRb.stdSubops.getD 0 0 == 137 &&
      db.cRb.stdSubops.getD 2 0 == 14 &&
      db.cRb.stdSubops.getD 4 0 == 25 &&
      db.cRb.stdSubops.getD 6 0 == 9 &&
      db.cRb.stdSubops.getD 7 0 == 1 &&
      db.cFi.stdSubops.getD 8 0 == 2 && db.cRb.stdSubops.getD 8 0 == 2 &&
      db.cRb.coldOp255 < 30 && db.cFi.coldOp255 > 140 &&
      db.cRb.superSkipDead > 800 && db.cRb.amodeWords ≥ db.cFi.amodeWords &&
      diffParity6 db "kissat_solve_fi" bsUnsat ByteArray.empty 65536 500000 (some 20) &&
      diffParity6 db "kissat_solve_fi" bsSat ByteArray.empty 65536 500000 (some 10)

/-! ## 4. `LcnfC0BigNum` (`BigNumGmpP1/P2`), `LcnfC0Full`, & `LcnfSoftFloatBigRat` -/

private def rtR0R1Mod : Module :=
  { fns := rtR0_fns ++ rtR1_fns, externs := [], exits := ["lcnf_panic"] }

-- `rtR0R1Mod` (`LcnfC0BigNum` + `BigNumGmpP1`/`P2` live `bn_add`, `bn_sub`, `bn_mul`, `bn_divmod`)
#guard
  match buildDual rtR0R1Mod with
  | none => false
  | some db =>
    let heap0 := ByteArray.mk (Array.replicate 512 0)
    let a4 := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
    let b4 := mkDetLimbs 4 0x0fedcba987654321 0x123456789abcdef1
    let b2 := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let heap1 := writeLimbsBA (writeLimbsBA heap0 0 a4) 64 b4
    let heap2 := writeLimbsBA (writeLimbsBA heap0 0 a4) 64 b2
    coreStaticGate db &&
      db.cRb.fns == 39 &&
      db.cRb.op128Limbs == 5 && db.cRb.op128Words == 5 &&
      db.cRb.op129NatDiv == 0 &&
      db.cRb.op130Std == 10 &&
      db.cRb.stdSubops.getD 0 0 == 9 && db.cRb.stdSubops.getD 4 0 == 1 &&
      db.cRb.superSkipDead > db.cFi.superSkipDead &&
      db.cRb.amodeWords == db.cFi.amodeWords &&
      diffParityArgs db "bn_add" [0, 4, 64, 4, 128] heap1 50000 &&
      diffParityArgs db "bn_sub" [0, 4, 64, 4, 128] heap1 50000 &&
      diffParityArgs db "bn_mul" [0, 4, 64, 4, 128] heap1 100000 &&
      diffParityArgs db "bn_divmod" [0, 4, 64, 2, 128, 256] heap2 100000

-- `LcnfC0Full` (`rtC0CoreMod`), `LcnfSoftFloatBigRat` (`softFloatMod`, `rtC0FullMod`,
-- `rtC0FullWithBigRatMod`) static census + live IEEE-754 binary64 differential parity
#guard
  match buildDual rtC0CoreMod, buildDual softFloatMod,
        buildDual rtC0FullMod, buildDual rtC0FullWithBigRatMod with
  | some dbCore, some dbSf, some dbFull, some dbRat =>
    let f15 : UInt64 := 0x3FF8000000000000 -- 1.5
    let f25 : UInt64 := 0x4004000000000000 -- 2.5
    let fSub : UInt64 := 0x000FFFFFFFFFFFFF -- largest +subnormal
    let fMax : UInt64 := 0x7FEFFFFFFFFFFFFF -- DBL_MAX
    coreStaticGate dbCore && coreStaticGate dbSf &&
      coreStaticGate dbFull && coreStaticGate dbRat &&
      dbCore.cRb.fns == 80 && dbCore.cRb.op128Limbs == 5 && dbCore.cRb.op130Std == 12 &&
      dbSf.cRb.fns == 27 && dbSf.cRb.coldOp255 < dbSf.cFi.coldOp255 &&
      dbFull.cRb.fns == 107 && dbFull.cRb.op128Limbs == 5 && dbFull.cRb.op130Std == 12 &&
      dbFull.cRb.coldOp255 < dbFull.cFi.coldOp255 &&
      dbRat.cRb.fns == 143 && dbRat.cRb.op128Limbs == 6 && dbRat.cRb.op130Std == 12 &&
      dbRat.cRb.coldOp255 < dbRat.cFi.coldOp255 &&
      diffParityArgs dbSf "lcnf_float_bin" [0, 0, f15, f25] ByteArray.empty 20000 &&
      diffParityArgs dbSf "lcnf_float_bin" [0, 1, f25, f15] ByteArray.empty 20000 &&
      diffParityArgs dbSf "lcnf_float_bin" [0, 2, f15, fSub] ByteArray.empty 20000 &&
      diffParityArgs dbSf "lcnf_float_bin" [0, 3, fMax, f25] ByteArray.empty 20000 &&
      diffParityArgs dbSf "sf_of_sci_u64" [16525611975952477901, 0, 55] ByteArray.empty 40000
        (some [0x4F5762068A24FD55]) &&
      diffParityArgs dbSf "sf_of_sci_u64" [16525611975952477901, 1, 55] ByteArray.empty 40000
        (some [0x388192B3118A57C8])
  | _, _, _, _ => false

-- `FuseAmode` profitability guard (`A9`): preserve `op 60` (`addM64+ld8+subb`) and primary
-- `skipDead=3` `op 38` (`addM64+ld8+st8`), while still folding when `d2` is live (`UnionFind`).
#guard
  let m64 : UInt64 := 0xffffffffffffffff
  -- (a) `op 60` (`addM64+ld8+subb`) + trailing `st8` on same address: keep `op 60` + `st8`.
  let pOp60 : FastInterp.Prog := {
    code := #[
      .shlI 8 0 3 m64,
      .addM 2 6 8 m64,
      .ld8 9 2 m64,
      .subb 11 10 9 1 3 m64,
      .st8 11 2,
      .ret 10]
    fns := #[⟨0, 6, 7, 1, 12⟩]
    fnNames := #["keep_op60"] }
  let pp60 := packProg (fuseAmode pOp60)
  -- (b) Primary `op 38` (`addM64+ld8+st8`) with dead `d1, d2`: keep `op 38`.
  let pOp38 : FastInterp.Prog := {
    code := #[
      .shlI 6 1 3 m64,
      .addM 4 5 6 m64,
      .addM 2 0 6 m64,
      .ld8 2 2 m64,
      .st8 2 4,
      .ret 1]
    fns := #[⟨0, 6, 6, 1, 7⟩]
    fnNames := #["keep_op38"] }
  let pp38 := packProg (fuseAmode pOp38)
  -- (c) Live `d2` after `st8` (`UnionFind` path-halving): `op 38` ineligible, so fold to `ld8x`.
  let pLiveD2 : FastInterp.Prog := {
    code := #[
      .shlI 1 3 3 m64,
      .addM 1 0 1 m64,
      .ld8 1 1 m64,
      .st8 1 2,
      .ret 1]
    fns := #[⟨0, 5, 4, 1, 4⟩]
    fnNames := #["fold_live_d2"] }
  let pfLiveD2 := fuseAmode pLiveD2
  checkPacked (fuseAmode pOp60) pp60 && pp60.words[8]! == 60 && pp60.words[32]! == 42 &&
    checkPacked (fuseAmode pOp38) pp38 && pp38.words[16]! == 38 &&
    pfLiveD2.code.size == 3 && pfLiveD2.code[0]! == .ld8x 1 0 3 0 m64

/-! ## 5. Strict `<= std3` Axiom Hygiene Audit -/

#assert_std3 LeanQbe.T.FastInterp.RB64.rb64_verifiedModSpec_of

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``runPackedOnArgs,
  ``runPackedOn6,
  ``collectCensus,
  ``buildDual
]

end LeanQbeTest.T.FastInterp.RB64DiffParityTest
