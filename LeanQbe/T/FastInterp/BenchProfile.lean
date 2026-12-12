/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Exec.Core
public import LeanQbe.T.Inline
public import LeanQbe.T.InlinePlan

/-!
# Static & Dynamic FastInterp Profiler (`LeanQbe.T.FastInterp.BenchProfile`)

Standalone total `VM.stepSafe` instruction/call/jump/2-op/3-op profiler (`reportProfile`) and
timing helpers (`ioBarrierEq`, `ioApplyBarrierEq`, `fmtMs`) extracted from `BenchMain.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.BenchProfile

open LeanQbe.T
open LeanQbe.T.FastInterp

/-- Non-inlined `IO` strictness barrier re-exported from `LeanQbe.T.Exec.Core`. -/
public abbrev ioBarrierEq {α : Type} (x : α) : IO { y : α // y = x } :=
  LeanQbe.T.Exec.ioBarrierEq x

/-- Non-inlined `IO` function-application barrier re-exported from `LeanQbe.T.Exec.Core`. -/
public abbrev ioApplyBarrierEq {α β : Type} (f : α → β) (x : α) :
    IO { y : β // y = f x } :=
  LeanQbe.T.Exec.ioApplyBarrierEq f x

/-- Format nanoseconds as fixed-3-decimal milliseconds (`LeanQbe.T.Exec.fmtNsAsMs`). -/
public abbrev fmtMs (ns : Nat) : String :=
  LeanQbe.T.Exec.fmtNsAsMs ns

/-! ## 6b. Static & Dynamic FastInterp Profiler (`profile`) -/

private def fmtPct (num den : Nat) : String :=
  if den == 0 then "0.00%"
  else
    let bp := (num * 10000 + den / 2) / den
    let whole := bp / 100
    let frac := bp % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}%"

private def condBranchTgt : Instr → Option UInt32
  | .jnz _ t | .jeq _ _ t | .jne _ _ t | .jult _ _ t | .juge _ _ t
  | .jeqI _ _ t | .jneI _ _ t | .jtst _ _ t | .jntst _ _ t
  | .jvgt _ _ t | .jvge _ _ t | .jsgt8 _ t | .jslt8 _ t
  | .incjlt _ _ t => some t
  | _ => none

private def isMemInstr : Instr → Bool
  | .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
  | .st1 .. | .st2 .. | .st4 .. | .st8 ..
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x ..
  | .ld8d .. | .st8d .. | .ld8x .. | .st8x .. | .ld4d .. | .st4d .. | .ld1d .. | .st1d .. => true
  | _ => false

private def isFusedInstr : Instr → Bool
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x .. | .ld8d .. | .st8d ..
  | .ld8x .. | .st8x .. | .ld4d .. | .st4d .. | .ld1d .. | .st1d ..
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt .. => true
  | _ => false

private def isJmpTarget (code : Array Instr) (tgt : UInt32) : Bool :=
  match code[tgt.toNat]? with
  | some (.jmp _) => true
  | _ => false

private structure StaticProgStats where
  ins : Nat := 0
  jmps : Nat := 0
  jmpFt : Nat := 0
  jmpChain : Nat := 0
  condBr : Nat := 0
  condFt : Nat := 0
  condToJmp : Nat := 0
  calls : Nat := 0
  rets : Nat := 0
  memOps : Nat := 0
  fusedOps : Nat := 0

private def collectStaticProgStats (P : Prog) : StaticProgStats := Id.run do
  let code := P.code
  let mut st : StaticProgStats := { ins := code.size }
  for i in [:code.size] do
    let ins := code[i]!
    match ins with
    | .jmp tgt =>
      st := { st with
        jmps := st.jmps + 1
        jmpFt := if tgt.toNat == i + 1 then st.jmpFt + 1 else st.jmpFt
        jmpChain := if isJmpTarget code tgt then st.jmpChain + 1 else st.jmpChain }
    | .call .. | .callTable .. | .callInd .. => st := { st with calls := st.calls + 1 }
    | .ret _ => st := { st with rets := st.rets + 1 }
    | _ =>
      match condBranchTgt ins with
      | some tgt =>
        st := { st with
          condBr := st.condBr + 1
          condFt := if tgt.toNat == i + 1 then st.condFt + 1 else st.condFt
          condToJmp := if isJmpTarget code tgt then st.condToJmp + 1 else st.condToJmp }
      | none => pure ()
    if isMemInstr ins then st := { st with memOps := st.memOps + 1 }
    if isFusedInstr ins then st := { st with fusedOps := st.fusedOps + 1 }
  return st

private def findFnIdxByPc (fns : Array FnInfo) (pc : USize) : Nat :=
  let pcn := pc.toNat
  let rec go (i : Nat) : Nat :=
    if h : i < fns.size then
      let f := fns[i]
      if f.entry.toNat ≤ pcn && pcn < f.entry.toNat + f.codeLen.toNat then i
      else go (i + 1)
    else 0
  go 0

private def arrU64At (a : Array UInt64) (i : Nat) : UInt64 :=
  if h : i < a.size then a[i] else 0

private def incArrU64 (a : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < a.size then
    let v := a[i] + 1
    a.set i v
  else a

private def incEdgeList (callee : Nat) : List (Nat × UInt64) → List (Nat × UInt64)
  | [] => [(callee, 1)]
  | (k, n) :: rest =>
    if k == callee then (k, n + 1) :: rest
    else (k, n) :: incEdgeList callee rest

private def incEdges (edges : Array (List (Nat × UInt64))) (caller callee : Nat) :
    Array (List (Nat × UInt64)) :=
  if caller < edges.size then
    edges.modify caller (incEdgeList callee)
  else edges

private structure ProfResult where
  rc : UInt64
  steps : UInt64
  calls : UInt64
  rets : UInt64
  jmps : UInt64
  jmpFt : UInt64
  jmpChain : UInt64
  condBr : UInt64
  condTaken : UInt64
  condToJmp : UInt64
  memOps : UInt64
  fusedOps : UInt64
  fnSteps : Array UInt64
  callCounts : Array UInt64
  edges : Array (List (Nat × UInt64))
  opCounts : Array UInt64
  biCounts : Array UInt64
  triCounts : Array UInt64

private def profNOps : Nat := 97

private def profOpNames : Array String :=
  #[ "jmp", "jnz", "jeq", "jne", "jult", "juge", "jeqI", "jneI", "jtst", "jntst"
   , "jvgt", "jvge", "jsgt8", "jslt8", "incjlt", "call", "ret", "trap"
   , "addM64", "addM32", "subM64", "subM32", "mulM64", "mulM32", "negM", "notM"
   , "addI64", "addI32", "subI64", "subI32", "mulI64", "mulI32"
   , "and", "or", "xor", "andI", "orI", "xorI"
   , "shlM", "lshr", "ashr", "rotl", "rotr"
   , "shlI64_3", "shlI64_o", "shlI32", "lshrI", "ashrI", "rotlI", "rotrI"
   , "mov", "movI", "cmp", "cmpI", "select", "zext", "sext", "trunc"
   , "addc", "subb", "umulw", "smulw", "udiv", "sdiv", "urem", "srem", "udiv0", "sdiv0"
   , "clz", "ctz", "popcnt", "bswap"
   , "ld1", "ld2", "ld4", "ld8", "ldBool", "st1", "st2", "st4", "st8"
   , "ld4x", "st4x", "ld1x", "st1x", "ld8d", "st8d"
   , "ld8x", "st8x", "ld4d", "st4d", "ld1d", "st1d"
   , "callTable", "stackAddr", "callInd", "roAddr" ]

private def profOpId (ins : Instr) : Nat :=
  let m64 : UInt64 := 0xffffffffffffffff
  match ins with
  | .jmp _ => 0 | .jnz .. => 1 | .jeq .. => 2 | .jne .. => 3 | .jult .. => 4
  | .juge .. => 5 | .jeqI .. => 6 | .jneI .. => 7 | .jtst .. => 8 | .jntst .. => 9
  | .jvgt .. => 10 | .jvge .. => 11 | .jsgt8 .. => 12 | .jslt8 .. => 13 | .incjlt .. => 14
  | .call .. => 15 | .ret _ => 16 | .trap => 17
  | .addM _ _ _ m => if m == m64 then 18 else 19
  | .subM _ _ _ m => if m == m64 then 20 else 21
  | .mulM _ _ _ m => if m == m64 then 22 else 23
  | .negM .. => 24 | .notM .. => 25
  | .addI _ _ _ m => if m == m64 then 26 else 27
  | .subI _ _ _ m => if m == m64 then 28 else 29
  | .mulI _ _ _ m => if m == m64 then 30 else 31
  | .and .. => 32 | .or .. => 33 | .xor .. => 34
  | .andI .. => 35 | .orI .. => 36 | .xorI .. => 37
  | .shlM .. => 38 | .lshr .. => 39 | .ashr .. => 40 | .rotl .. => 41 | .rotr .. => 42
  | .shlI _ _ amt m => if m == m64 then (if amt == 3 then 43 else 44) else 45
  | .lshrI .. => 46 | .ashrI .. => 47 | .rotlI .. => 48 | .rotrI .. => 49
  | .mov .. => 50 | .movI .. => 51 | .cmp .. => 52 | .cmpI .. => 53
  | .select .. => 54 | .zext .. => 55 | .sext .. => 56 | .trunc .. => 57
  | .addc .. => 58 | .subb .. => 59 | .umulw .. => 60 | .smulw .. => 61
  | .udiv .. => 62 | .sdiv .. => 63 | .urem .. => 64 | .srem .. => 65
  | .udiv0 .. => 66 | .sdiv0 .. => 67
  | .clz .. => 68 | .ctz .. => 69 | .popcnt .. => 70 | .bswap .. => 71
  | .ld1 .. => 72 | .ld2 .. => 73 | .ld4 .. => 74 | .ld8 .. => 75 | .ldBool .. => 76
  | .st1 .. => 77 | .st2 .. => 78 | .st4 .. => 79 | .st8 .. => 80
  | .ld4x .. => 81 | .st4x .. => 82 | .ld1x .. => 83 | .st1x .. => 84
  | .ld8d .. => 85 | .st8d .. => 86
  | .ld8x .. => 87 | .st8x .. => 88 | .ld4d .. => 89 | .st4d .. => 90
  | .ld1d .. => 91 | .st1d .. => 92 | .callTable .. => 93 | .stackAddr .. => 94
  | .callInd .. => 95 | .roAddr .. => 96

private def isCtrlBreak : Instr → Bool
  | .jmp _ | .call .. | .callTable .. | .callInd .. | .ret _ | .trap => true
  | ins => (condBranchTgt ins).isSome

private def runProfileLoop (P : Prog) (s : VM.State) (h : VM.SafeHalts P s)
    (curFn : Nat) (fnStk : List Nat)
    (steps calls rets jmps jmpFt jmpChain condBr condTaken condToJmp memOps fusedOps : UInt64)
    (fnSteps callCounts : Array UInt64) (edges : Array (List (Nat × UInt64)))
    (hasP1 hasP2 : Bool) (prevPc prevOp1 prevOp2 : Nat)
    (opCounts biCounts triCounts : Array UInt64) :
    ProfResult :=
  let pc := s.pc
  let ins := P.code.uget pc h.safeStep.hpc
  let steps' := steps + 1
  let fnSteps' := incArrU64 fnSteps curFn
  let memOps' := if isMemInstr ins then memOps + 1 else memOps
  let fusedOps' := if isFusedInstr ins then fusedOps + 1 else fusedOps
  let curOp := profOpId ins
  let opCounts' := incArrU64 opCounts curOp
  let seqOk1 := hasP1 && pc.toNat == prevPc + 1
  let biCounts' :=
    if seqOk1 then incArrU64 biCounts (prevOp1 * profNOps + curOp) else biCounts
  let triCounts' :=
    if seqOk1 && hasP2 then
      incArrU64 triCounts ((prevOp2 * profNOps + prevOp1) * profNOps + curOp)
    else triCounts
  let (calls', rets', jmps', jmpFt', jmpChain', condBr', callCounts', edges', curFn', fnStk') :=
    match ins with
    | .call fnIdx _ _ =>
      let ci := fnIdx.toNat
      (calls + 1, rets, jmps, jmpFt, jmpChain, condBr,
        incArrU64 callCounts ci, incEdges edges curFn ci, ci, curFn :: fnStk)
    | .callTable tblIdx idxSlot _ _ _ _ =>
      let ci :=
        if hslot : idxSlot.toNat * 8 + 8 ≤ s.hi.size then
          let idx := (Frame.get s.hi idxSlot hslot h.safeStep.hhi).toNat
          ((P.callTables.getD tblIdx.toNat #[]).getD idx 0).toNat
        else curFn
      (calls + 1, rets, jmps, jmpFt, jmpChain, condBr,
        incArrU64 callCounts ci, incEdges edges curFn ci, ci, curFn :: fnStk)
    | .callInd ptrSlot _ _ _ _ =>
      let ci :=
        if hslot : ptrSlot.toNat * 8 + 8 ≤ s.hi.size then
          let vptr := Frame.get s.hi ptrSlot hslot h.safeStep.hhi
          ((vptr >>> 3).toUInt32).toNat
        else curFn
      (calls + 1, rets, jmps, jmpFt, jmpChain, condBr,
        incArrU64 callCounts ci, incEdges edges curFn ci, ci, curFn :: fnStk)
    | .ret _ =>
      let (nextFn, nextStk) := match fnStk with
        | [] => (curFn, [])
        | caller :: rest => (caller, rest)
      (calls, rets + 1, jmps, jmpFt, jmpChain, condBr,
        callCounts, edges, nextFn, nextStk)
    | .jmp tgt =>
      let isFt := tgt.toNat == pc.toNat + 1
      let isCh := isJmpTarget P.code tgt
      (calls, rets, jmps + 1,
        (if isFt then jmpFt + 1 else jmpFt),
        (if isCh then jmpChain + 1 else jmpChain),
        condBr, callCounts, edges, curFn, fnStk)
    | _ =>
      let isCb := (condBranchTgt ins).isSome
      (calls, rets, jmps, jmpFt, jmpChain,
        (if isCb then condBr + 1 else condBr),
        callCounts, edges, curFn, fnStk)
  match hres : VM.stepSafe P s h.safeStep with
  | .done rs _mem' =>
    { rc := rs.headD 0
      steps := steps'
      calls := calls'
      rets := rets'
      jmps := jmps'
      jmpFt := jmpFt'
      jmpChain := jmpChain'
      condBr := condBr'
      condTaken := condTaken
      condToJmp := condToJmp
      memOps := memOps'
      fusedOps := fusedOps'
      fnSteps := fnSteps'
      callCounts := callCounts'
      edges := edges'
      opCounts := opCounts'
      biCounts := biCounts'
      triCounts := triCounts' }
  | .next s' =>
    let (condTaken', condToJmp') :=
      match condBranchTgt ins with
      | some tgt =>
        let taken := s'.pc == tgt.toUSize && s'.pc != pc + 1
        let toJmp := if taken then isJmpTarget P.code tgt else false
        (if taken then condTaken + 1 else condTaken,
         if toJmp then condToJmp + 1 else condToJmp)
      | none => (condTaken, condToJmp)
    let keepSeq := !(isCtrlBreak ins) && s'.pc.toNat == pc.toNat + 1
    runProfileLoop P s' (h.next hres) curFn' fnStk'
      steps' calls' rets' jmps' jmpFt' jmpChain' condBr' condTaken' condToJmp'
      memOps' fusedOps' fnSteps' callCounts' edges'
      keepSeq (if keepSeq then seqOk1 else false) pc.toNat curOp prevOp1
      opCounts' biCounts' triCounts'
termination_by (⟨s, h⟩ : { s : VM.State // VM.SafeHalts P s })
decreasing_by exact hres

private def insertDescBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≥ key y then x :: y :: ys else y :: insertDescBy key x ys

private def sortDescBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertDescBy key x (sortDescBy key xs)

private structure FnMeta where
  name : Sym
  size : Nat
  isLeaf : Bool
  numCalls : Nat
  numLoops : Nat
  sites : Nat
  loopSites : Nat

private def collectModuleMeta (M : Module) : List FnMeta :=
  let sites := fnsCallSites M.fns
  let loopSites := fnsLoopCallSites M.fns
  M.fns.map fun fn =>
    { name := fn.name
      size := fn.size
      isLeaf := fn.isLeaf
      numCalls := fn.numCalls
      numLoops := fn.numLoops
      sites := lookupCallSite sites fn.name
      loopSites := lookupCallSite loopSites fn.name }

private def findFnMeta? (ms : List FnMeta) (nm : String) : Option FnMeta :=
  ms.find? (·.name == nm)

private def countPlanInCallers (plan : InlPlan) (callee : Sym) : Nat :=
  plan.foldl (fun acc (_, cs) => if cs.contains callee then acc + 1 else acc) 0

public def reportProfile (lbl : String) (doPrepass doSlotAlloc doFuse : Bool)
    (optNs rawCompNs slotNs fuseNs : Nat) (M : Module) (V : Verified6)
    (bs1 bs2 : ByteArray) (workBytes : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList workBytes)
    (hFit : bs1.size + bs2.size + workBytes < USize.size) : IO UInt32 := do
  let P := V.P
  let metas := collectModuleMeta M
  let planDef := policyToInlPlan (InlinePolicy.const 40) M
  let planB5 := policyToInlPlan InlinePolicy.b5 M
  let sStats := collectStaticProgStats P
  let ⟨s0, hs0⟩ ← ioBarrierEq
    (initVMState V.entryInfo (canonArgsList bs1.size bs2.size workBytes)
      (initMemRawFast bs1 bs2 workBytes))
  have hHaltsFast : VM.SafeHalts V.P
      (initVMState V.entryInfo (canonArgsList bs1.size bs2.size workBytes)
        (initMemRawFast bs1 bs2 workBytes)) := by
    rw [initMemRawFast_eq]
    exact V.hHalts bs1 bs2 workBytes hPre hFit
  let hs : VM.SafeHalts V.P s0 := hs0.symm ▸ hHaltsFast
  let curFn0 := findFnIdxByPc P.fns s0.pc
  let nFns := P.fns.size
  let zeros := Array.mk (List.replicate nFns (0 : UInt64))
  let emptyEdges := Array.mk (List.replicate nFns ([] : List (Nat × UInt64)))
  let zOp := Array.replicate profNOps (0 : UInt64)
  let zBi := Array.replicate (profNOps * profNOps) (0 : UInt64)
  let zTri := Array.replicate (profNOps * profNOps * profNOps) (0 : UInt64)
  let pr := runProfileLoop P s0 hs curFn0 [] 0 0 0 0 0 0 0 0 0 0 0 zeros zeros emptyEdges
    false false 0 0 0 zOp zBi zTri
  let tot := pr.steps.toNat
  let callsNat := pr.calls.toNat
  let compNs := optNs + rawCompNs + slotNs + fuseNs
  IO.println (s!"PROFILE {lbl}: rc={pr.rc} prepass={doPrepass} " ++
    s!"slot_alloc={doSlotAlloc} fused={doFuse}")
  IO.println (s!"  compile_ms={fmtMs compNs} " ++
    s!"(opt={fmtMs optNs} raw={fmtMs rawCompNs} slot={fmtMs slotNs} fuse={fmtMs fuseNs})")
  IO.println (s!"  static: mod_fns={M.fns.length} prog_fns={P.fns.size} ins={sStats.ins} " ++
    s!"jmp={sStats.jmps} ({fmtPct sStats.jmps sStats.ins}, ft={sStats.jmpFt}, " ++
    s!"chain={sStats.jmpChain}) cond={sStats.condBr} (ft={sStats.condFt}, " ++
    s!"to_jmp={sStats.condToJmp}) call={sStats.calls} ret={sStats.rets} " ++
    s!"mem={sStats.memOps} fused={sStats.fusedOps}")
  IO.println s!"  static_plans: const40_callers={planDef.length} b5_callers={planB5.length}"
  IO.println (s!"  dynamic: dispatches={tot} calls={callsNat} ({fmtPct callsNat tot}) " ++
    s!"rets={pr.rets} ({fmtPct pr.rets.toNat tot}) " ++
    s!"jmps={pr.jmps} ({fmtPct pr.jmps.toNat tot}, " ++
    s!"ft={pr.jmpFt} [{fmtPct pr.jmpFt.toNat tot}], " ++
    s!"chain={pr.jmpChain} [{fmtPct pr.jmpChain.toNat tot}]) " ++
    s!"cond={pr.condBr} ({fmtPct pr.condBr.toNat tot}, taken={pr.condTaken}, " ++
    s!"to_jmp={pr.condToJmp}) mem={pr.memOps} ({fmtPct pr.memOps.toNat tot}) " ++
    s!"fused={pr.fusedOps} ({fmtPct pr.fusedOps.toNat tot})")
  let opRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps] do
      let c := (arrU64At pr.opCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_opcodes:"
  for (opId, cnt) in opRows.take 25 do
    IO.println s!"    {profOpNames.getD opId "?"}: {cnt} ({fmtPct cnt tot})"
  let biRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps * profNOps] do
      let c := (arrU64At pr.biCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_2op:"
  for (idx, cnt) in biRows.take 25 do
    let a := idx / profNOps
    let b := idx % profNOps
    let nmA := profOpNames.getD a "?"
    let nmB := profOpNames.getD b "?"
    IO.println s!"    {nmA} -> {nmB}: {cnt} ({fmtPct cnt tot})"
  let triRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps * profNOps * profNOps] do
      let c := (arrU64At pr.triCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_3op:"
  for (idx, cnt) in triRows.take 25 do
    let ab := idx / profNOps
    let c := idx % profNOps
    let a := ab / profNOps
    let b := ab % profNOps
    let nmA := profOpNames.getD a "?"
    let nmB := profOpNames.getD b "?"
    let nmC := profOpNames.getD c "?"
    IO.println s!"    {nmA} -> {nmB} -> {nmC}: {cnt} ({fmtPct cnt tot})"
  let fnRows := (List.range nFns).filterMap fun i =>
    let dc := (arrU64At pr.callCounts i).toNat
    let ds := (arrU64At pr.fnSteps i).toNat
    if dc > 0 || ds > 0 then some (i, dc, ds) else none
  let topCallees := sortDescBy (fun (_, dc, ds) => dc * 1000000000 + ds) fnRows |>.take 40
  IO.println "  top_fns (by dyn_calls then self_steps):"
  for (i, dc, ds) in topCallees do
    let nm := P.fnNames[i]?.getD "?"
    let fi := P.fns[i]!
    let metaStr := match findFnMeta? metas nm with
      | some m =>
        let defC := countPlanInCallers planDef nm
        let b5C := countPlanInCallers planB5 nm
        s!"ir={m.size} leaf={m.isLeaf} loops={m.numLoops} scalls={m.numCalls} " ++
          s!"sites={m.sites}(lp={m.loopSites}) def40={defC} b5={b5C}"
      | none => "ir=?"
    let avgSteps := if dc == 0 then 0 else ds / dc
    IO.println (s!"    [{i}] {nm}: calls={dc} ({fmtPct dc callsNat}) " ++
      s!"self_steps={ds} ({fmtPct ds tot}) avg_steps={avgSteps} " ++
      s!"codeLen={fi.codeLen} slots={fi.numSlots} {metaStr}")
  let mut allEdges : List (Nat × Nat × Nat) := []
  for caller in [:nFns] do
    for (callee, cnt) in pr.edges[caller]! do
      allEdges := (caller, callee, cnt.toNat) :: allEdges
  let topEdges := sortDescBy (fun (_, _, cnt) => cnt) allEdges |>.take 40
  IO.println "  top_edges (caller -> callee):"
  for (caller, callee, cnt) in topEdges do
    let crNm := P.fnNames[caller]?.getD "?"
    let ceNm := P.fnNames[callee]?.getD "?"
    let crIr := (findFnMeta? metas crNm).map (·.size) |>.getD 0
    let ceMeta := findFnMeta? metas ceNm
    let ceIr := ceMeta.map (·.size) |>.getD 0
    let ceLeaf := ceMeta.map (·.isLeaf) |>.getD false
    let inD := (planFor planDef crNm).contains ceNm
    let inB := (planFor planB5 crNm).contains ceNm
    IO.println (s!"    {crNm}(ir={crIr}) -> {ceNm}(ir={ceIr},leaf={ceLeaf}): " ++
      s!"calls={cnt} ({fmtPct cnt callsNat}) def40={inD} b5={inB}")
  return 0


end LeanQbe.T.FastInterp.BenchProfile
