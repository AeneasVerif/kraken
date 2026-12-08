module

public import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Target-Generic Loop-Header Alignment Helper (`PrintAlignCommon`)

Architecture-neutral backward-branch loop-header detection, zero-fallthrough small-innermost-loop
classification, and assembly alignment printer parameterized by `labelOf?`, `jmpTarget?`,
`isInsn`, `isCall`, `isUncondTerm`, and per-directive / plain printers.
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

/-- True iff `l` is a function-local block label (`.L*` or `{fn}.L*`) rather than a function
entry label. Resetting `seen` at function-entry labels prevents cross-function and self
tail-calls from being misclassified as intra-function loop headers. -/
@[expose] def isLocalLabel (l : String) : Bool :=
  l.startsWith ".L" || (l.splitOn ".L").length > 1

/-- Collect labels targeted by at least one intra-function backward jump/branch in `p`. -/
def loopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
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
def noFallLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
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
def smallInnerLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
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
  let mut firstBack : HashMap String Nat := {}
  let mut lastBack : HashMap String Nat := {}
  let mut insnPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut callPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut uncondPfx : Array Nat := Array.mkEmpty (n + 1)
  let mut curInsns : Nat := 0
  let mut curCalls : Nat := 0
  let mut curUncond : Nat := 0
  let mut i : Nat := 0
  insnPfx := insnPfx.push 0
  callPfx := callPfx.push 0
  uncondPfx := uncondPfx.push 0
  for d in fnDirs do
    match labelOf? d with
    | some l =>
      if isLocalLabel l && !lblIdx.contains l then
        lblIdx := lblIdx.insert l i
    | none =>
      match jmpTarget? d with
      | some tgt =>
        if lblIdx.contains tgt then
          if !firstBack.contains tgt then
            firstBack := firstBack.insert tgt i
          lastBack := lastBack.insert tgt i
      | none => pure ()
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
    if 0 < nInsns && nInsns ≤ maxInsns && nCalls == 0 &&
        nUncond == 0 && !hasNested && !inOuter then
      out := out.insert h
  return out

/-- Collect top-level intra-function backward-branch loop headers in `p` whose fast-path span
`[hdr .. firstBack]` has `1..maxInsns` instructions, zero calls, zero unconditional terminators
(requiring a conditional backedge and excluding epilogue-trampoline/copy-trampoline `jmp` loops),
no nested loop headers inside the fast path, and is not enclosed inside an outer loop. -/
def tinyFallLoopHeaderSet {α : Type} (labelOf? jmpTarget? : α → Option String)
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

/-- Print `p`, inserting `innerAlignDir?` before zero-fallthrough small-innermost loop-header
labels (and, when `tinyFallMaxInsns > 0`, before top-level tiny call-free scan loops `<=
tinyFallMaxInsns` instructions even on fallthrough), `alignDir?` before all other backward-branch
loop-header labels (suppressing fallthrough headers when `requireNoFall = true`, the default, so
alignment padding executes zero dynamic NOPs on non-tiny fallthrough loops), and `entryAlign?`
before non-local function-entry labels. When all alignment options are `none`, calls
`printPlain p`. -/
def printWithInnerAlign {α : Type} (labelOf? jmpTarget? : α → Option String)
    (isInsn isCall isUncondTerm : α → Bool)
    (printPlain : List α → String) (printDir : α → String)
    (alignDir? : Option String) (p : List α)
    (entryAlign? : Option String := none)
    (innerAlignDir? : Option String := none)
    (maxInnerInsns : Nat := defaultSmallLoopMaxInsns)
    (requireNoFall : Bool := true)
    (tinyFallMaxInsns : Nat := 0) : String :=
  if alignDir?.isNone && entryAlign?.isNone && innerAlignDir?.isNone then
    printPlain p
  else
    let hdrs : HashSet String :=
      if alignDir?.isSome || innerAlignDir?.isSome then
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
