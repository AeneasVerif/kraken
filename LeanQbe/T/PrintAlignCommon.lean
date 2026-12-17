module

import Std.Data.HashSet.Basic
import Std.Data.HashMap.Basic

/-!
# Target-Generic Loop-Header Alignment Helper (`PrintAlignCommon`)

Architecture-neutral backward-branch loop-header detection, zero-fallthrough small-innermost-loop,
top-level tiny-scan, nested-scan, and multi-backedge classification, and assembly alignment printer
parameterized by `labelOf?`, `jmpTarget?`, `isInsn`, `isCall`, `isUncondTerm`, and per-directive /
plain printers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.PrintAlignCommon

open Std

/-- Default instruction-count cap for classifying a call-free innermost backward-branch loop
as small (`<= 24` instructions). -/
@[expose] def defaultSmallLoopMaxInsns : Nat := 24

/-- Default instruction-count cap for classifying a top-level call-free fallthrough scan loop
as tiny (`<= 8` instructions, fitting inside one 32B window on x86-64) so it can be 32-byte
aligned even on fallthrough to prevent 64-byte cache-line split cliffs. -/
@[expose] def defaultTinyFallLoopMaxInsns : Nat := 8

/-- Default instruction-count cap for classifying an innermost call-free nested scan loop
(`<= 12` instructions, enclosed in an outer loop, zero strict-internal unconditional terminators,
at least one conditional branch) for bounded alignment (`.p2align 5,,12`). -/
@[expose] def defaultNestedScanLoopMaxInsns : Nat := 12

/-- Default minimum intra-function backedge count (`>= 3`) for bounded alignment of hot
call-free multi-backedge fallthrough loop headers. -/
@[expose] def defaultMultiBackEdgeMin : Nat := 3

/-- True iff `l` is a function-local block label (`.L*` or `{fn}.L*`) rather than a function
entry label. Resetting `seen` at function-entry labels prevents cross-function and self
tail-calls from being misclassified as intra-function loop headers. -/
@[expose] def isLocalLabel (l : String) : Bool :=
  l.startsWith ".L" || (l.splitOn ".L").length > 1

/-- Collect labels targeted by at least one intra-function backward jump/branch in `p`. -/
private def loopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (p : List α) : HashSet String :=
  let (_, hdrs) := p.foldl (init := (({} : HashSet String), ({} : HashSet String)))
    fun (seen, hdrs) d =>
      match labelOf? d with
      | some l => if isLocalLabel l then (seen.insert l, hdrs) else ({}, hdrs)
      | none =>
        match jmpTarget? d with
        | some tgt => if seen.contains tgt then (seen, hdrs.insert tgt) else (seen, hdrs)
        | none => (seen, hdrs)
  hdrs

/-- Return whether `l` is a backward-branch loop header in `p`. -/
def isLoopHeader {α : Type} (labelOf? jmpTarget? : α → Option String)
    (p : List α) (l : String) : Bool :=
  (loopHeaderSet labelOf? jmpTarget? p).contains l

/-- Return all backward-branch loop-header labels in `p` in order of appearance. -/
def detectLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (p : List α) : List String :=
  let hdrs := loopHeaderSet labelOf? jmpTarget? p
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

/-- Collect intra-function backward-branch loop-header labels in `p` that are immediately
preceded by an unconditional terminator (`isUncondTerm`), so alignment padding before the label
never executes fallthrough NOPs. -/
private def noFallLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isUncondTerm : α → Bool) (p : List α) : HashSet String :=
  let (_, _, hdrs, _) :=
    p.foldl
      (init := (({} : HashSet String), ({} : HashSet String), ({} : HashSet String), false))
      fun (seen, noFall, hdrs, prevUncond) d =>
        match labelOf? d with
        | some l =>
          if isLocalLabel l then
            let noFall' := if prevUncond && !seen.contains l then noFall.insert l else noFall
            (seen.insert l, noFall', hdrs, false)
          else
            ({}, {}, hdrs, false)
        | none =>
          let hdrs' := match jmpTarget? d with
            | some tgt =>
              if seen.contains tgt && noFall.contains tgt then hdrs.insert tgt else hdrs
            | none => hdrs
          (seen, noFall, hdrs', isUncondTerm d)
  hdrs

/-- Return whether `l` is a zero-fallthrough backward-branch loop header in `p`. -/
def isNoFallLoopHeader {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isUncondTerm : α → Bool) (p : List α) (l : String) : Bool :=
  (noFallLoopHeaderSet labelOf? jmpTarget? isUncondTerm p).contains l

/-- Return all zero-fallthrough backward-branch loop-header labels in `p` in order of
appearance. -/
def detectNoFallLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isUncondTerm : α → Bool) (p : List α) : List String :=
  let hdrs := noFallLoopHeaderSet labelOf? jmpTarget? isUncondTerm p
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

private def addSmallInnerForFn {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (maxInsns : Nat) (fnDirs : Array α)
    (acc : HashSet String) : HashSet String := Id.run do
  let n := fnDirs.size
  let mut lblIdx : HashMap String Nat := {}
  let mut noFall : HashSet String := {}
  let mut lastBack : HashMap String Nat := {}
  let mut insnPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut callPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut curInsns : Nat := 0
  let mut curCalls : Nat := 0
  let mut prevUncond : Bool := false
  let mut i : Nat := 0
  insnPfx := insnPfx.push 0
  callPfx := callPfx.push 0
  for d in fnDirs do
    match labelOf? d with
    | some l =>
      if isLocalLabel l && !lblIdx.contains l then
        lblIdx := lblIdx.insert l i
        if prevUncond then
          noFall := noFall.insert l
      prevUncond := false
    | none =>
      match jmpTarget? d with
      | some tgt =>
        if lblIdx.contains tgt then
          lastBack := lastBack.insert tgt i
      | none => pure ()
      prevUncond := isUncondTerm d
    if isInsn d then curInsns := curInsns + 1
    if isCall d then curCalls := curCalls + 1
    insnPfx := insnPfx.push curInsns
    callPfx := callPfx.push curCalls
    i := i + 1
  let mut spans : Array (String × Nat × Nat) := #[]
  for (h, endIdx) in lastBack do
    if let some stIdx := lblIdx[h]? then
      spans := spans.push (h, stIdx, endIdx)
  let mut out := acc
  for (h, stIdx, endIdx) in spans do
    let nInsns := insnPfx[endIdx + 1]! - insnPfx[stIdx]!
    let nCalls := callPfx[endIdx + 1]! - callPfx[stIdx]!
    let hasNested := spans.any fun (h', st', _) =>
      h' != h && stIdx < st' && st' ≤ endIdx
    if noFall.contains h && 0 < nInsns && nInsns ≤ maxInsns && nCalls == 0 && !hasNested then
      out := out.insert h
  return out

/-- Collect intra-function backward-branch loop headers in `p` that are not entered by fallthrough
(immediately preceded by an unconditional jump/return, so alignment padding executes zero dynamic
NOPs) and whose loop span `[hdr .. lastBack]` has `1..maxInsns` instructions, zero calls, and no
nested loop headers. -/
private def smallInnerLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultSmallLoopMaxInsns) : HashSet String := Id.run do
  let mut curFn : Array α := #[]
  let mut out : HashSet String := {}
  for d in p do
    match labelOf? d with
    | some l =>
      if !isLocalLabel l && !curFn.isEmpty then
        out := addSmallInnerForFn labelOf? jmpTarget? isInsn isCall isUncondTerm maxInsns curFn out
        curFn := #[d]
      else
        curFn := curFn.push d
    | none =>
      curFn := curFn.push d
  if !curFn.isEmpty then
    out := addSmallInnerForFn labelOf? jmpTarget? isInsn isCall isUncondTerm maxInsns curFn out
  return out

/-- Return all zero-fallthrough small-innermost call-free loop-header labels in `p` in order. -/
def detectSmallInnerLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultSmallLoopMaxInsns) : List String :=
  let hdrs := smallInnerLoopHeaderSet labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

private def addTinyFallForFn {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (maxInsns : Nat) (fnDirs : Array α)
    (acc : HashSet String) : HashSet String := Id.run do
  if maxInsns == 0 then
    return acc
  let n := fnDirs.size
  let mut lblIdx : HashMap String Nat := {}
  let mut afterCall : HashSet String := {}
  let mut firstBack : HashMap String Nat := {}
  let mut lastBack : HashMap String Nat := {}
  let mut insnPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut callPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut uncondPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut curInsns : Nat := 0
  let mut curCalls : Nat := 0
  let mut curUncond : Nat := 0
  let mut prevWasCall : Bool := false
  let mut i : Nat := 0
  insnPfx := insnPfx.push 0
  callPfx := callPfx.push 0
  uncondPfx := uncondPfx.push 0
  for d in fnDirs do
    match labelOf? d with
    | some l =>
      if isLocalLabel l && !lblIdx.contains l then
        lblIdx := lblIdx.insert l i
        if prevWasCall then
          afterCall := afterCall.insert l
      prevWasCall := false
    | none =>
      match jmpTarget? d with
      | some tgt =>
        if lblIdx.contains tgt then
          if !firstBack.contains tgt then
            firstBack := firstBack.insert tgt i
          lastBack := lastBack.insert tgt i
      | none => pure ()
      prevWasCall := isCall d
    if isInsn d then curInsns := curInsns + 1
    if isCall d then curCalls := curCalls + 1
    if isUncondTerm d then curUncond := curUncond + 1
    insnPfx := insnPfx.push curInsns
    callPfx := callPfx.push curCalls
    uncondPfx := uncondPfx.push curUncond
    i := i + 1
  let mut spansFirst : Array (String × Nat × Nat) := #[]
  let mut spansLast : Array (String × Nat × Nat) := #[]
  for (h, endIdx) in firstBack do
    if let some stIdx := lblIdx[h]? then
      spansFirst := spansFirst.push (h, stIdx, endIdx)
  for (h, endIdx) in lastBack do
    if let some stIdx := lblIdx[h]? then
      spansLast := spansLast.push (h, stIdx, endIdx)
  let mut out := acc
  for (h, stIdx, endIdx) in spansFirst do
    let nInsns := insnPfx[endIdx + 1]! - insnPfx[stIdx]!
    let nCalls := callPfx[endIdx + 1]! - callPfx[stIdx]!
    let nUncond := uncondPfx[endIdx + 1]! - uncondPfx[stIdx]!
    let hasNested := spansFirst.any fun (h', st', _) =>
      h' != h && stIdx < st' && st' ≤ endIdx
    let inOuter := spansLast.any fun (h', st', end') =>
      h' != h && st' < stIdx && endIdx ≤ end'
    if !afterCall.contains h && 0 < nInsns && nInsns ≤ maxInsns && nCalls == 0 &&
        nUncond == 0 && !hasNested && !inOuter then
      out := out.insert h
  return out

/-- Collect top-level intra-function backward-branch loop headers in `p` whose fast-path span
`[hdr .. firstBack]` has `1..maxInsns` instructions, zero calls, zero unconditional terminators
(requiring a conditional backedge and excluding epilogue-trampoline/copy-trampoline `jmp` loops),
no nested loop headers inside the fast path, and is not enclosed inside an outer loop. -/
private def tinyFallLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultTinyFallLoopMaxInsns) : HashSet String := Id.run do
  if maxInsns == 0 then
    return {}
  let mut curFn : Array α := #[]
  let mut out : HashSet String := {}
  for d in p do
    match labelOf? d with
    | some l =>
      if !isLocalLabel l && !curFn.isEmpty then
        out := addTinyFallForFn labelOf? jmpTarget? isInsn isCall isUncondTerm maxInsns curFn out
        curFn := #[d]
      else
        curFn := curFn.push d
    | none =>
      curFn := curFn.push d
  if !curFn.isEmpty then
    out := addTinyFallForFn labelOf? jmpTarget? isInsn isCall isUncondTerm maxInsns curFn out
  return out

/-- Return all top-level tiny call-free scan loop-header labels in `p` in order. -/
def detectTinyFallLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultTinyFallLoopMaxInsns) : List String :=
  let hdrs := tinyFallLoopHeaderSet labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

private structure FnLoopScan where
  lblIdx : HashMap String Nat
  prevFallOk : HashSet String
  firstBack : HashMap String Nat
  lastBack : HashMap String Nat
  backCnt : HashMap String Nat
  insnPfx : Array Nat
  callPfx : Array Nat
  uncondPfx : Array Nat
  condBrPfx : Array Nat

private def scanFnLoops {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (fnDirs : Array α) : FnLoopScan := Id.run do
  let n := fnDirs.size
  let mut lblIdx : HashMap String Nat := {}
  let mut prevFallOk : HashSet String := {}
  let mut firstBack : HashMap String Nat := {}
  let mut lastBack : HashMap String Nat := {}
  let mut backCnt : HashMap String Nat := {}
  let mut insnPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut callPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut uncondPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut condBrPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut curInsns : Nat := 0
  let mut curCalls : Nat := 0
  let mut curUncond : Nat := 0
  let mut curCondBr : Nat := 0
  let mut prevDir? : Option α := none
  let mut i : Nat := 0
  insnPfx := insnPfx.push 0
  callPfx := callPfx.push 0
  uncondPfx := uncondPfx.push 0
  condBrPfx := condBrPfx.push 0
  for d in fnDirs do
    match labelOf? d with
    | some l =>
      if isLocalLabel l && !lblIdx.contains l then
        lblIdx := lblIdx.insert l i
        let ok := match prevDir? with
          | some prev =>
            (labelOf? prev).isNone && isInsn prev && !isCall prev && !isUncondTerm prev
          | none => false
        if ok then
          prevFallOk := prevFallOk.insert l
    | none =>
      match jmpTarget? d with
      | some tgt =>
        if lblIdx.contains tgt then
          if !firstBack.contains tgt then
            firstBack := firstBack.insert tgt i
          lastBack := lastBack.insert tgt i
          backCnt := backCnt.insert tgt (backCnt.getD tgt 0 + 1)
      | none => pure ()
    if isInsn d then curInsns := curInsns + 1
    if isCall d then curCalls := curCalls + 1
    if isUncondTerm d then curUncond := curUncond + 1
    if (jmpTarget? d).isSome && !isUncondTerm d then curCondBr := curCondBr + 1
    insnPfx := insnPfx.push curInsns
    callPfx := callPfx.push curCalls
    uncondPfx := uncondPfx.push curUncond
    condBrPfx := condBrPfx.push curCondBr
    prevDir? := some d
    i := i + 1
  return {
    lblIdx, prevFallOk, firstBack, lastBack, backCnt,
    insnPfx, callPfx, uncondPfx, condBrPfx
  }

private def forEachFn {α : Type} (labelOf? : α → Option String) (p : List α)
    (init : HashSet String) (step : Array α → HashSet String → HashSet String) :
    HashSet String := Id.run do
  let mut curFn : Array α := #[]
  let mut out := init
  for d in p do
    match labelOf? d with
    | some l =>
      if !isLocalLabel l && !curFn.isEmpty then
        out := step curFn out
        curFn := #[d]
      else
        curFn := curFn.push d
    | none =>
      curFn := curFn.push d
  if !curFn.isEmpty then
    out := step curFn out
  return out

private def addNestedScanForFn {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (maxInsns : Nat) (fnDirs : Array α)
    (acc : HashSet String) : HashSet String := Id.run do
  if maxInsns == 0 then
    return acc
  let sc := scanFnLoops labelOf? jmpTarget? isInsn isCall isUncondTerm fnDirs
  let mut spansFirst : Array (String × Nat × Nat) := #[]
  let mut spansLast : Array (String × Nat × Nat) := #[]
  for (h, endIdx) in sc.firstBack do
    if let some stIdx := sc.lblIdx[h]? then
      spansFirst := spansFirst.push (h, stIdx, endIdx)
  for (h, endIdx) in sc.lastBack do
    if let some stIdx := sc.lblIdx[h]? then
      spansLast := spansLast.push (h, stIdx, endIdx)
  let mut out := acc
  for (h, stIdx, endIdx) in spansFirst do
    let nInsns := sc.insnPfx[endIdx + 1]! - sc.insnPfx[stIdx]!
    let nCalls := sc.callPfx[endIdx + 1]! - sc.callPfx[stIdx]!
    let nUncondStrict := sc.uncondPfx[endIdx]! - sc.uncondPfx[stIdx]!
    let nCondBrs := sc.condBrPfx[endIdx + 1]! - sc.condBrPfx[stIdx]!
    let hasNested := spansFirst.any fun (h', st', _) =>
      h' != h && stIdx < st' && st' ≤ endIdx
    let inOuter := spansLast.any fun (h', st', end') =>
      h' != h && st' < stIdx && endIdx ≤ end'
    if sc.prevFallOk.contains h && 0 < nInsns && nInsns ≤ maxInsns && nCalls == 0 &&
        nUncondStrict == 0 && nCondBrs > 0 && !hasNested && inOuter then
      out := out.insert h
  return out

/-- Collect fallthrough innermost call-free nested scan loop headers in `p` enclosed inside an
outer loop whose `[hdr .. firstBack]` span has `1..maxInsns` instructions, zero calls, zero
strict-internal unconditional terminators (`[hdr .. firstBack)`), at least one conditional branch,
and is immediately preceded by a non-call, non-terminator instruction. -/
private def nestedScanLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultNestedScanLoopMaxInsns) : HashSet String :=
  if maxInsns == 0 then {}
  else forEachFn labelOf? p {}
    (addNestedScanForFn labelOf? jmpTarget? isInsn isCall isUncondTerm maxInsns)

/-- Return all innermost call-free nested scan loop-header labels in `p` in order. -/
def detectNestedScanLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (maxInsns : Nat := defaultNestedScanLoopMaxInsns) : List String :=
  let hdrs := nestedScanLoopHeaderSet labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

private def addMultiBackEdgeForFn {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (minBackEdges : Nat) (fnDirs : Array α)
    (acc : HashSet String) : HashSet String := Id.run do
  if minBackEdges == 0 then
    return acc
  let sc := scanFnLoops labelOf? jmpTarget? isInsn isCall isUncondTerm fnDirs
  let mut out := acc
  for (h, endIdx) in sc.firstBack do
    if let some stIdx := sc.lblIdx[h]? then
      let nInsns := sc.insnPfx[endIdx + 1]! - sc.insnPfx[stIdx]!
      let nCalls := sc.callPfx[endIdx + 1]! - sc.callPfx[stIdx]!
      let nUncondStrict := sc.uncondPfx[endIdx]! - sc.uncondPfx[stIdx]!
      let nCondBrs := sc.condBrPfx[endIdx + 1]! - sc.condBrPfx[stIdx]!
      let nBack := sc.backCnt.getD h 0
      if sc.prevFallOk.contains h && minBackEdges ≤ nBack && 0 < nInsns &&
          nCalls == 0 && nUncondStrict == 0 && nCondBrs > 0 then
        out := out.insert h
  return out

/-- Collect fallthrough call-free loop headers in `p` targeted by at least `minBackEdges`
intra-function backward jumps/branches, with zero strict-internal unconditional terminators,
at least one conditional branch, and immediately preceded by a non-call, non-terminator
instruction (excluding epilogue trampolines, post-call joins, and adjacent labels). -/
private def multiBackEdgeLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (minBackEdges : Nat := defaultMultiBackEdgeMin) : HashSet String :=
  if minBackEdges == 0 then {}
  else forEachFn labelOf? p {}
    (addMultiBackEdgeForFn labelOf? jmpTarget? isInsn isCall isUncondTerm minBackEdges)

/-- Return all call-free multi-backedge fallthrough loop-header labels in `p` in order. -/
def detectMultiBackEdgeLoopHeaders {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool) (p : List α)
    (minBackEdges : Nat := defaultMultiBackEdgeMin) : List String :=
  let hdrs := multiBackEdgeLoopHeaderSet
    labelOf? jmpTarget? isInsn isCall isUncondTerm p minBackEdges
  (p.foldl (init := (#[], ({} : HashSet String))) fun (acc, emitted) d =>
    match labelOf? d with
    | some l =>
      if hdrs.contains l && !emitted.contains l then (acc.push l, emitted.insert l)
      else (acc, emitted)
    | none => (acc, emitted)).1.toList

/-- Print `p`, inserting `innerAlignDir?` before zero-fallthrough small-innermost loop-header
labels (and, when `tinyFallMaxInsns > 0`, before top-level tiny call-free scan loops `<=
tinyFallMaxInsns` instructions even on fallthrough), `alignDir?` before all other backward-branch
loop-header labels (suppressing fallthrough headers when `requireNoFall = true`, the default,
except bounded nested scan loops `<= nestedScanMaxInsns` and multi-backedge headers with
`>= multiBackEdgeMin` backedges), and `entryAlign?` before non-local function-entry labels.
When all alignment options are `none`, calls `printPlain p`. -/
def printWithInnerAlign {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool)
    (printPlain : List α → String) (printDir : α → String)
    (alignDir? : Option String) (p : List α)
    (entryAlign? : Option String := none)
    (innerAlignDir? : Option String := none)
    (maxInnerInsns : Nat := defaultSmallLoopMaxInsns)
    (requireNoFall : Bool := true)
    (tinyFallMaxInsns : Nat := 0)
    (nestedScanMaxInsns : Nat := 0)
    (multiBackEdgeMin : Nat := 0)
    (fallAlignDir? : Option String := none) : String :=
  if alignDir?.isNone && entryAlign?.isNone && innerAlignDir?.isNone &&
      fallAlignDir?.isNone then
    printPlain p
  else
    let hdrs : HashSet String :=
      if alignDir?.isSome || innerAlignDir?.isSome || fallAlignDir?.isSome then
        loopHeaderSet labelOf? jmpTarget? p
      else {}
    let smallHdrs : HashSet String :=
      if innerAlignDir?.isSome then
        smallInnerLoopHeaderSet labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInnerInsns
      else {}
    let tinyFallHdrs : HashSet String :=
      if innerAlignDir?.isSome && tinyFallMaxInsns > 0 then
        tinyFallLoopHeaderSet labelOf? jmpTarget? isInsn isCall isUncondTerm p tinyFallMaxInsns
      else {}
    let nestedScanHdrs : HashSet String :=
      if alignDir?.isSome && nestedScanMaxInsns > 0 then
        nestedScanLoopHeaderSet
          labelOf? jmpTarget? isInsn isCall isUncondTerm p nestedScanMaxInsns
      else {}
    let multiBackHdrs : HashSet String :=
      if (fallAlignDir?.isSome || alignDir?.isSome) && multiBackEdgeMin > 0 then
        multiBackEdgeLoopHeaderSet
          labelOf? jmpTarget? isInsn isCall isUncondTerm p multiBackEdgeMin
      else {}
    let effMultiAlign? := fallAlignDir? <|> alignDir?
    let (lines, _) := p.foldl (init := (#[], false)) fun (out, prevUncond) d =>
      let (out, nextUncond) := match labelOf? d with
        | some l =>
          let out :=
            if isLocalLabel l then
              if hdrs.contains l then
                if !requireNoFall || prevUncond then
                  match innerAlignDir? with
                  | some innerDir =>
                    if smallHdrs.contains l || tinyFallHdrs.contains l then out.push innerDir
                    else match alignDir? with
                      | some alignDir => out.push alignDir
                      | none => out
                  | none =>
                    match alignDir? with
                    | some alignDir => out.push alignDir
                    | none => out
                else if tinyFallHdrs.contains l then
                  match innerAlignDir? with
                  | some innerDir => out.push innerDir
                  | none => out
                else if nestedScanHdrs.contains l then
                  match alignDir? with
                  | some alignDir => out.push alignDir
                  | none => out
                else if multiBackHdrs.contains l then
                  match effMultiAlign? with
                  | some multiDir => out.push multiDir
                  | none => out
                else out
              else out
            else
              match entryAlign? with
              | some entryDir => out.push entryDir
              | none => out
          (out, false)
        | none => (out, isUncondTerm d)
      (out.push (printDir d), nextUncond)
    String.intercalate "\n" lines.toList

/-- Print `p`, optionally inserting `alignDir?` before backward-branch loop-header labels and
`entryAlign?` before non-local function-entry labels. When both `alignDir?` and `entryAlign?`
are `none`, delegates directly to `printPlain p`. -/
def printWithAlign {α : Type} (labelOf? jmpTarget? : α → Option String)
    (printPlain : List α → String) (printDir : α → String)
    (alignDir? : Option String) (p : List α)
    (entryAlign? : Option String := none) : String :=
  printWithInnerAlign labelOf? jmpTarget? (fun _ => false) (fun _ => false) (fun _ => false)
    printPlain printDir alignDir? p entryAlign? none defaultSmallLoopMaxInsns false

end LeanQbe.T.PrintAlignCommon
