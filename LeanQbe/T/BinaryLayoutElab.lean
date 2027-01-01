module

public import LeanQbe.T.BinaryLayout
public meta import Lean
public meta import LeanQbe.T.BinaryLayout
meta import LeanQbe.T.CodeHost

set_option autoImplicit false

public section

namespace LeanQbe.T.BinaryLayoutElab

syntax binaryLayoutOpt := "(" ident ":=" term ")"

syntax (name := binaryLayoutX64Cmd)
  "binary_layout_x64!" ident str (binaryLayoutOpt)* ("for" term:arg)? (binaryLayoutOpt)* : command

syntax (name := binaryLayoutArm64Cmd)
  "binary_layout_arm64!" ident str (binaryLayoutOpt)* ("for" term:arg)? (binaryLayoutOpt)* : command

end LeanQbe.T.BinaryLayoutElab

meta section

namespace LeanQbe.T.BinaryLayoutElab

open Lean Elab Command Meta

private inductive TargetArch where
  | x64
  | arm64
  deriving Repr, DecidableEq, Inhabited

private structure BinaryLayoutOpts where
  sectionName : String := ".text"
  symbols : Option (List String) := none
  allowPadding : Bool := true
  absorbPadding : Bool := false
  interiorPadding : Bool := false
  labels : Bool := true
  compileDefs : Bool := true
  deriving Inhabited

private structure ObjSymbol where
  name : String
  addr : Nat
  deriving Repr, Inhabited

private structure ObjInsn where
  addr : Nat
  byteLen : Nat
  bytesHex : String
  mnemonic : String
  deriving Repr, Inhabited

private def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def trimRightStr (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile isWsChar).reverse)

private def trimStr (s : String) : String :=
  String.ofList ((trimRightStr s).toList.dropWhile isWsChar)

private def dropRightStr (s : String) (n : Nat) : String :=
  let cs := s.toList
  String.ofList (cs.take (cs.length - n))

private def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

private def isHexChar (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def hexVal (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then 10 + (c.toNat - 'a'.toNat)
  else 10 + (c.toNat - 'A'.toNat)

private def parseHexNat? (s : String) : Option Nat := do
  let s := trimStr s
  guard (!s.isEmpty)
  guard (s.all isHexChar)
  let mut acc : Nat := 0
  for c in s.toList do
    acc := acc * 16 + hexVal c
  return acc

private def isHexByteGroup (tok : String) : Bool :=
  !tok.isEmpty && tok.length % 2 == 0 && tok.all isHexChar

private def parseSymbolHeader? (line : String) : Option ObjSymbol := do
  let trimmed := trimRightStr line
  guard (trimmed.endsWith ">:")
  let parts := trimmed.splitOn " <"
  guard (parts.length == 2)
  let addr ← parseHexNat? parts[0]!
  let rest := parts[1]!
  let sym := dropRightStr rest 2
  guard (!sym.isEmpty)
  return { name := sym, addr }

private def parseObjInsnLine? (line : String) : Option ObjInsn := do
  let trimmed := trimStr line
  guard (!trimmed.isEmpty)
  guard (!trimmed.endsWith ">:")
  let colonParts := trimmed.splitOn ":"
  guard (colonParts.length >= 2)
  let addr ← parseHexNat? colonParts[0]!
  let afterColon := trimStr (":".intercalate colonParts.tail!)
  let tabParts := afterColon.splitOn "\t"
  if tabParts.length >= 2 then
    let hexCol := trimStr tabParts[0]!
    let tokens := (hexCol.splitOn " ").filter (!·.isEmpty)
    guard (!tokens.isEmpty)
    guard (tokens.all isHexByteGroup)
    let joined := String.join tokens
    let byteLen := joined.length / 2
    guard (byteLen > 0)
    let mnemonic := trimStr ("\t".intercalate tabParts.tail!)
    return { addr, byteLen, bytesHex := toLowerStr joined, mnemonic }
  else
    let tokens := ((trimStr afterColon).splitOn " ").filter (!·.isEmpty)
    let hexTokens := tokens.takeWhile isHexByteGroup
    guard (!hexTokens.isEmpty)
    let joined := String.join hexTokens
    let byteLen := joined.length / 2
    guard (byteLen > 0)
    let remTokens := tokens.drop hexTokens.length
    let mnemonic := trimStr (" ".intercalate remTokens)
    return { addr, byteLen, bytesHex := toLowerStr joined, mnemonic }

private def isDataMappingSym (nm : String) : Bool :=
  nm == "$d" || nm.startsWith "$d."

private def runObjdumpTool (arch : TargetArch) (binPath sectionName : String) :
    IO (String × IO.Process.Output) := do
  let llvmArgs :=
    #["-d", "--disassemble-zeroes", "--show-all-symbols", "-j", sectionName, binPath]
  let gnuArgs :=
    #["-d", "--disassemble-zeroes", "--show-all-symbols", "--insn-width=16",
      "-j", sectionName, binPath]
  try
    pure ("llvm-objdump", ← IO.Process.output { cmd := "llvm-objdump", args := llvmArgs })
  catch _ =>
    match arch with
    | .arm64 =>
      try
        let cmd := "aarch64-linux-gnu-objdump"
        pure (cmd, ← IO.Process.output { cmd, args := gnuArgs })
      catch _ =>
        pure ("objdump", ← IO.Process.output { cmd := "objdump", args := gnuArgs })
    | .x64 =>
      pure ("objdump", ← IO.Process.output { cmd := "objdump", args := gnuArgs })

private def runObjdump (arch : TargetArch) (binPath sectionName : String) :
    IO (Array ObjSymbol × Array ObjInsn) := do
  let exists? ← System.FilePath.pathExists binPath
  if !exists? then
    throw <| IO.userError s!"binary file not found: {binPath}"
  let (toolName, out) ← runObjdumpTool arch binPath sectionName
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"{toolName} failed on '{binPath}' (section '{sectionName}'): {out.stderr}"
  let mut syms : Array ObjSymbol := #[]
  let mut insns : Array ObjInsn := #[]
  let mut seenSection := false
  let mut inDataMapping := false
  for line in out.stdout.splitOn "\n" do
    let t := trimStr line
    if t.startsWith "Disassembly of section " then
      seenSection := true
      inDataMapping := false
    else if t == "..." then
      throw <| IO.userError
        s!"unexpected '...' ellipsis in objdump for '{binPath}' section '{sectionName}'"
    else if let some sym := parseSymbolHeader? line then
      seenSection := true
      if isDataMappingSym sym.name then
        inDataMapping := true
        syms := syms.push sym
      else if sym.name.startsWith "$" then
        inDataMapping := false
      else
        inDataMapping := false
        syms := syms.push sym
    else if seenSection && !inDataMapping then
      if let some insn := parseObjInsnLine? line then
        if insn.mnemonic.isEmpty && !insns.isEmpty then
          let last := insns.back!
          if last.addr + last.byteLen == insn.addr then
            insns := insns.pop.push {
              last with
              byteLen := last.byteLen + insn.byteLen
              bytesHex := last.bytesHex ++ insn.bytesHex
            }
          else
            insns := insns.push insn
        else
          insns := insns.push insn
  return (syms, insns)

private def isPaddingInsn (arch : TargetArch) (insn : ObjInsn) : Bool :=
  let m := toLowerStr (trimStr insn.mnemonic)
  let h := insn.bytesHex
  match arch with
  | .x64 =>
    m == "nop" || m.startsWith "nop " || m.startsWith "nop\t" ||
    m.startsWith "nopw" || m.startsWith "nopl" || m.startsWith "nopq" ||
    m == "int3" || m.startsWith "int3 " || m.startsWith "int3\t" ||
    h == "90" || h == "cc" || h == "6690" ||
    h.startsWith "0f1f" || h.startsWith "2e0f1f" || h.startsWith "660f1f" ||
    h.startsWith "662e0f1f" || h.startsWith "6666"
  | .arm64 =>
    m == "nop" || m.startsWith "nop " || m.startsWith "nop\t" ||
    h == "1f2003d5"

private def isCallInsn (arch : TargetArch) (insn : ObjInsn) : Bool :=
  let m := toLowerStr (trimStr insn.mnemonic)
  match arch with
  | .x64 =>
    m == "call" || m.startsWith "call " || m.startsWith "call\t" ||
    m == "callq" || m.startsWith "callq " || m.startsWith "callq\t" ||
    m.startsWith "callw" || m.startsWith "calll" || m.startsWith "lcall"
  | .arm64 =>
    m == "bl" || m.startsWith "bl " || m.startsWith "bl\t" ||
    m == "blr" || m.startsWith "blr " || m.startsWith "blr\t"

private def evalStringArg (e : Expr) : MetaM (Option String) := do
  if let .lit (.strVal s) := e then
    return some s
  let eR ← whnfR e
  if let .lit (.strVal s) := eR then
    return some s
  try pure (some (← unsafe evalExpr String (mkConst ``String) eR))
  catch _ => pure none

private def evalNatArg (e : Expr) : MetaM (Option Nat) := do
  if let .lit (.natVal n) := e then
    return some n
  let eR ← whnfR e
  if let .lit (.natVal n) := eR then
    return some n
  try pure (some (← unsafe evalExpr Nat (mkConst ``Nat) eR))
  catch _ => pure none

private def tagOfDirExpr (d : Expr) : MetaM (Option DirTag) := do
  let hd ← match d.getAppFn.constName? with
    | some `Kraken.Directive.instr
    | some `Kraken.Directive.label
    | some `Kraken.Directive.byteArray
    | some `Kraken.Directive.word => pure d
    | _ =>
      let d1 ← whnfR d
      match d1.getAppFn.constName? with
      | some `Kraken.Directive.instr
      | some `Kraken.Directive.label
      | some `Kraken.Directive.byteArray
      | some `Kraken.Directive.word => pure d1
      | _ => withTransparency .all (whnf d1)
  match hd.getAppFn.constName? with
  | some `Kraken.Directive.instr => return some DirTag.instr
  | some `Kraken.Directive.label =>
    let largs := hd.getAppArgs
    if h : 2 < largs.size then
      return (← evalStringArg largs[2]).map DirTag.label
    else return none
  | some `Kraken.Directive.byteArray =>
    let bargs := hd.getAppArgs
    if h : 2 < bargs.size then
      let sz? ← try
        let arr ← unsafe evalExpr ByteArray (mkConst ``ByteArray) bargs[2]
        pure (some arr.size)
      catch _ => pure none
      return sz?.map DirTag.byteArray
    else return none
  | some `Kraken.Directive.word =>
    let wargs := hd.getAppArgs
    if h : 2 < wargs.size then
      return (← evalNatArg wargs[2]).map DirTag.word
    else return none
  | _ => return none

private partial def extractTagsIter (e : Expr) : MetaM (Option (List DirTag)) := do
  let mut work : List Expr := [e]
  let mut acc : Array DirTag := #[]
  while !work.isEmpty do
    let cur :: rest := work | break
    work := rest
    let curR ← match cur.getAppFn.constName? with
      | some ``List.nil | some ``List.cons
      | some ``List.append | some ``HAppend.hAppend => pure cur
      | _ => whnfR cur
    match curR.getAppFn.constName? with
    | some ``List.nil => pure ()
    | some ``List.cons =>
      let args := curR.getAppArgs
      if args.size < 3 then return none
      let some tag ← tagOfDirExpr args[1]! | return none
      acc := acc.push tag
      work := args[2]! :: work
    | some ``List.append =>
      let args := curR.getAppArgs
      if args.size < 3 then return none
      work := args[1]! :: args[2]! :: work
    | some ``HAppend.hAppend =>
      let args := curR.getAppArgs
      if args.size < 6 then return none
      work := args[4]! :: args[5]! :: work
    | _ =>
      let cur1 ← whnfCore curR
      let curNext ←
        if cur1 != curR then
          pure cur1
        else if let some u ← unfoldDefinition? cur1 then
          whnfCore u
        else
          withTransparency .all (whnf cur1)
      if curNext == curR then return none
      work := curNext :: work
  return some acc.toList

private def extractProgTags (progE : Expr) : MetaM (List DirTag) := do
  let tagsExpr ← mkAppM ``LeanQbe.T.progTags #[progE]
  try
    return ← unsafe evalExpr (List DirTag)
      (mkApp (mkConst ``List [Level.zero]) (mkConst ``DirTag)) tagsExpr
  catch _ =>
    match ← extractTagsIter progE with
    | some tags => return tags
    | none =>
      throwError "failed to inspect directive skeleton of program expression:\n{progE}"

private def collectProgLabelSet (tags : List DirTag) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  for tag in tags do
    if let .label s := tag then
      set := set.insert s
  return set

private def isTopLevelAnchorLabel (s : String) : Bool :=
  !s.startsWith "." && (s.splitOn ".L").length <= 1

private def autoEntryAnchors (tags : List DirTag) : List String := Id.run do
  let mut lastInstrIdx? : Option Nat := none
  let mut idx : Nat := 0
  for tag in tags do
    if tag == .instr then
      lastInstrIdx? := some idx
    idx := idx + 1
  let some lastInstr := lastInstrIdx? | return []
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  let mut i : Nat := 0
  for tag in tags do
    if i >= lastInstr then
      break
    if let .label s := tag then
      if isTopLevelAnchorLabel s && !seen.contains s then
        seen := seen.insert s
        out := out.push s
    i := i + 1
  return out.toList

private def splitByAnchors (anchors : List String) (tags : List DirTag) :
    Except String (List (Option String × List DirTag)) := do
  match anchors with
  | [] => return [(none, tags)]
  | a0 :: _ =>
    if anchors.length == 1 && !tags.any (fun | .label s => s == a0 | _ => false) then
      return [(some a0, tags)]
    let mut remAnchors := anchors
    let mut curAnchor : Option String := none
    let mut curTags : Array DirTag := #[]
    let mut chunks : Array (Option String × List DirTag) := #[]
    for tag in tags do
      match tag, remAnchors with
      | .label s, a :: arest =>
        if s == a then
          if curAnchor.isNone then
            if curTags.any (· == .instr) then
              throw s!"program has instructions before first anchor label '{a}'"
            remAnchors := arest
            curAnchor := some a
            curTags := curTags.push tag
          else
            chunks := chunks.push (curAnchor, curTags.toList)
            remAnchors := arest
            curAnchor := some a
            curTags := #[tag]
        else
          curTags := curTags.push tag
      | _, _ =>
        curTags := curTags.push tag
    if !remAnchors.isEmpty then
      throw s!"symbol anchor(s) not found in program labels: {remAnchors}"
    chunks := chunks.push (curAnchor, curTags.toList)
    return chunks.toList

private def buildSymIndex (syms : Array ObjSymbol) : Std.HashMap String (Array ObjSymbol) :=
  Id.run do
    let mut map : Std.HashMap String (Array ObjSymbol) := {}
    for sym in syms do
      let arr := map.getD sym.name #[]
      map := map.insert sym.name (arr.push sym)
    return map

private def lookupObjSymbol (symMap : Std.HashMap String (Array ObjSymbol))
    (syms : Array ObjSymbol) (name : String) : Except String ObjSymbol := do
  let matches_ := symMap.getD name #[]
  if h : matches_.size == 1 then
    return matches_[0]'(by have := beq_iff_eq.mp h; omega)
  else if matches_.isEmpty then
    let preview := (syms.toList.take 20).map (·.name)
    throw s!"symbol '{name}' not found in ELF section; sample symbols: {preview}"
  else
    throw s!"symbol '{name}' appears {matches_.size} times in disassembled section"

private def hexAddr (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

private def sortInsnsByAddr (insns : Array ObjInsn) : Array ObjInsn :=
  let sorted := Id.run do
    for i in [1 : insns.size] do
      if insns[i]!.addr < insns[i - 1]!.addr then
        return false
    return true
  if sorted then insns else insns.qsort (·.addr < ·.addr)

private def sortSymsByAddr (syms : Array ObjSymbol) : Array ObjSymbol :=
  let sorted := Id.run do
    for i in [1 : syms.size] do
      if syms[i]!.addr < syms[i - 1]!.addr then
        return false
    return true
  if sorted then syms else syms.qsort (·.addr < ·.addr)

private def lowerBoundInsnAddr (sortedInsns : Array ObjInsn) (targetAddr : Nat) : Nat :=
  Id.run do
    let mut lo : Nat := 0
    let mut hi : Nat := sortedInsns.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if sortedInsns[mid]!.addr < targetAddr then
        lo := mid + 1
      else
        hi := mid
    return lo

private def lowerBoundSymAddr (sortedSyms : Array ObjSymbol) (targetAddr : Nat) : Nat :=
  Id.run do
    let mut lo : Nat := 0
    let mut hi : Nat := sortedSyms.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if sortedSyms[mid]!.addr < targetAddr then
        lo := mid + 1
      else
        hi := mid
    return lo

private def sliceInsnsByAddr (sortedInsns : Array ObjInsn) (startAddr : Nat)
    (endAddr? : Option Nat) : Array ObjInsn :=
  let lo := lowerBoundInsnAddr sortedInsns startAddr
  let hi := match endAddr? with
    | some e => if e <= startAddr then lo else lowerBoundInsnAddr sortedInsns e
    | none => sortedInsns.size
  sortedInsns.extract lo hi

private def findNextForeignSym? (sortedSyms : Array ObjSymbol) (afterAddr : Nat)
    (isIgnored : String → Bool) : Option ObjSymbol := Id.run do
  let startIdx := lowerBoundSymAddr sortedSyms (afterAddr + 1)
  for i in [startIdx : sortedSyms.size] do
    let s := sortedSyms[i]!
    if !isIgnored s.name then
      return some s
  return none

private def alignChunk (arch : TargetArch) (opts : BinaryLayoutOpts)
    (anchorName? : Option String) (chunkTags : List DirTag)
    (sliceInsns : Array ObjInsn) (chunkStartAddr : Nat)
    (isLastChunk : Bool) (nextAnchorAddr? : Option Nat)
    (nextIsDataPool : Bool := false) :
    Except String (Array Nat) := do
  let nInstr := chunkTags.foldl (fun n t => match t with | .instr => n + 1 | _ => n) 0
  let labelDesc := anchorName?.getD "<section>"
  if sliceInsns.size < nInstr then
    throw <| s!"instruction count mismatch for '{labelDesc}': program has {nInstr} " ++
      s!"instructions, binary slice contains only {sliceInsns.size}"
  let mut out : Array Nat := Array.mkEmpty chunkTags.length
  let mut insnIdx : Nat := 0
  let mut remInstrs : Nat := nInstr
  let mut prevAddrEnd? : Option Nat := none
  let mut lastInstr? : Option (Nat × ObjInsn) := none
  for tag in chunkTags do
    match tag with
    | .instr =>
      if h : insnIdx < sliceInsns.size then
        let cur := sliceInsns[insnIdx]
        if insnIdx == 0 && cur.addr != chunkStartAddr then
          throw <| s!"address mismatch at start of '{labelDesc}': symbol at " ++
            s!"{hexAddr chunkStartAddr}, first instruction at {hexAddr cur.addr}"
        if let some endAddr := prevAddrEnd? then
          if endAddr != cur.addr then
            throw s!"non-contiguous instruction gap in '{labelDesc}' after {hexAddr endAddr}"
        lastInstr? := some (out.size, cur)
        out := out.push cur.byteLen
        prevAddrEnd? := some (cur.addr + cur.byteLen)
        insnIdx := insnIdx + 1
        remInstrs := remInstrs - 1
      else
        throw <| s!"instruction count mismatch for '{labelDesc}': program has {nInstr} " ++
          s!"instructions, binary slice exhausted at {insnIdx}"
    | .label s =>
      if opts.interiorPadding && remInstrs > 0 then
        if h : insnIdx < sliceInsns.size then
          let cur := sliceInsns[insnIdx]
          if isPaddingInsn arch cur then
            let some (prevOutIdx, prevInsn) := lastInstr?
              | throw <| s!"interior padding before label '{s}' in '{labelDesc}' has no " ++
                  "preceding instruction"
            if isCallInsn arch prevInsn then
              throw <| s!"interior padding before label '{s}' in '{labelDesc}' follows call " ++
                s!"instruction '{prevInsn.mnemonic}' at {hexAddr prevInsn.addr}"
            let mut padBytes : Nat := 0
            while h2 : insnIdx < sliceInsns.size do
              let padInsn := sliceInsns[insnIdx]
              if !isPaddingInsn arch padInsn then
                break
              if let some endAddr := prevAddrEnd? then
                if endAddr != padInsn.addr then
                  throw <| s!"non-contiguous instruction gap in '{labelDesc}' after " ++
                    s!"{hexAddr endAddr}"
              padBytes := padBytes + padInsn.byteLen
              prevAddrEnd? := some (padInsn.addr + padInsn.byteLen)
              insnIdx := insnIdx + 1
            out := out.set! prevOutIdx (out[prevOutIdx]! + padBytes)
      out := out.push 1
    | .byteArray _ | .word _ | .align _ _ | .nop _ | .nops _ =>
      lastInstr? := none
      out := out.push 1
  if remInstrs != 0 then
    throw <| s!"instruction count mismatch for '{labelDesc}': {remInstrs} unmatched instructions"
  let extra := sliceInsns.extract insnIdx sliceInsns.size
  if !extra.isEmpty then
    if let some endAddr := prevAddrEnd? then
      if endAddr != extra[0]!.addr then
        throw s!"non-contiguous instruction gap in '{labelDesc}' after {hexAddr endAddr}"
    if !opts.allowPadding then
      let firstExtra := extra[0]!
      throw <| s!"trailing instructions after '{labelDesc}' (expected {nInstr}, got " ++
        s!"{sliceInsns.size}, next '{firstExtra.mnemonic}'); pass (allowPadding := true)"
    let mut prevExtraEnd? : Option Nat := none
    for padInsn in extra do
      let allowLitPoolPad :=
        arch == .arm64 && isLastChunk && nextIsDataPool && padInsn.bytesHex == "00000000"
      if !isPaddingInsn arch padInsn && !allowLitPoolPad then
        throw <| s!"non-padding trailing instruction after '{labelDesc}' at " ++
          s!"{hexAddr padInsn.addr}: '{padInsn.mnemonic}' (bytes {padInsn.bytesHex}); " ++
          s!"program has {nInstr} (aligned {insnIdx}), binary has {sliceInsns.size}"
      if let some endAddr := prevExtraEnd? then
        if endAddr != padInsn.addr then
          throw s!"non-contiguous instruction gap in '{labelDesc}' after {hexAddr endAddr}"
      prevExtraEnd? := some (padInsn.addr + padInsn.byteLen)
    if !isLastChunk then
      let extraBytes := extra.foldl (fun s i => s + i.byteLen) 0
      if !opts.absorbPadding then
        throw <| s!"inter-function padding of {extraBytes} bytes after '{labelDesc}'; " ++
          s!"pass (absorbPadding := true) or assemble without inter-function .p2align"
      let some (lastOutIdx, lastInsn) := lastInstr?
        | throw s!"cannot absorb {extraBytes} padding bytes into empty chunk '{labelDesc}'"
      if isCallInsn arch lastInsn then
        throw <| s!"trailing padding after '{labelDesc}' follows call instruction " ++
          s!"'{lastInsn.mnemonic}' at {hexAddr lastInsn.addr}"
      out := out.set! lastOutIdx (out[lastOutIdx]! + extraBytes)
  else if !isLastChunk then
    if let some nextAddr := nextAnchorAddr? then
      let endAddr := prevAddrEnd?.getD chunkStartAddr
      if nextAddr != endAddr then
        if !opts.absorbPadding then
          throw <| s!"address gap of {nextAddr - endAddr} bytes between '{labelDesc}' " ++
            s!"and next anchor; pass (absorbPadding := true)"
        let some (lastOutIdx, lastInsn) := lastInstr?
          | throw <| s!"address gap of {nextAddr - endAddr} bytes between '{labelDesc}' " ++
              s!"and next anchor; pass (absorbPadding := true)"
        if isCallInsn arch lastInsn then
          throw <| s!"address gap after '{labelDesc}' follows call instruction " ++
            s!"'{lastInsn.mnemonic}' at {hexAddr lastInsn.addr}"
        out := out.set! lastOutIdx (out[lastOutIdx]! + (nextAddr - endAddr))
  return out

private def alignProgToElf (arch : TargetArch) (opts : BinaryLayoutOpts)
    (syms : Array ObjSymbol) (insns : Array ObjInsn) (tags : List DirTag) :
    Except String (Nat × Array Nat) := do
  let sortedInsns := sortInsnsByAddr insns
  let sortedSyms := sortSymsByAddr syms
  let symMap := buildSymIndex syms
  let anchors := match opts.symbols with
    | some xs => xs
    | none => autoEntryAnchors tags
  if anchors.isEmpty then
    if sortedInsns.isEmpty then
      throw "disassembled ELF section contains no instructions"
    let startAddr := sortedInsns[0]!.addr
    let sizes ← alignChunk arch opts none tags sortedInsns startAddr true none
    return (startAddr, sizes)
  let chunks ← splitByAnchors anchors tags
  let progLabelSet := collectProgLabelSet tags
  let anchorInfos ← anchors.mapM fun a => lookupObjSymbol symMap syms a
  for i in [0 : anchorInfos.length] do
    if i + 1 < anchorInfos.length then
      let a1 := anchorInfos[i]!
      let a2 := anchorInfos[i + 1]!
      if a2.addr < a1.addr then
        throw <| s!"symbols '{a1.name}' ({hexAddr a1.addr}) and '{a2.name}' " ++
          s!"({hexAddr a2.addr}) are out of order in ELF"
  let startAddr := anchorInfos.head!.addr
  let mut allSizes : Array Nat := Array.mkEmpty tags.length
  for i in [0 : chunks.length] do
    let (anchor?, chunkTags) := chunks[i]!
    let aName := anchor?.getD anchors[i]!
    let aInfo := anchorInfos[i]!
    let isLast := i + 1 == chunks.length
    let nextForeign? : Option ObjSymbol :=
      if isLast then
        findNextForeignSym? sortedSyms aInfo.addr fun nm =>
          progLabelSet.contains nm || nm.startsWith (aName ++ ".")
      else
        none
    let nextAddr? : Option Nat :=
      if isLast then nextForeign?.map (·.addr) else some anchorInfos[i + 1]!.addr
    let nextIsDataPool : Bool :=
      match nextForeign? with
      | some s => isDataMappingSym s.name
      | none => false
    let sliceInsns := sliceInsnsByAddr sortedInsns aInfo.addr nextAddr?
    let chunkSizes ←
      alignChunk arch opts (some aName) chunkTags sliceInsns aInfo.addr isLast
        (if isLast then none else nextAddr?) nextIsDataPool
    allSizes := allSizes ++ chunkSizes
  return (startAddr, allSizes)

private def alignRawToElf (opts : BinaryLayoutOpts)
    (syms : Array ObjSymbol) (insns : Array ObjInsn) :
    Except String (Nat × Array Nat) := do
  let sortedInsns := sortInsnsByAddr insns
  match opts.symbols with
  | none =>
    if sortedInsns.isEmpty then
      throw "disassembled ELF section contains no instructions"
    return (sortedInsns[0]!.addr, sortedInsns.map (·.byteLen))
  | some [] =>
    throw "(symbols := []) cannot be empty"
  | some (firstSym :: restSyms) =>
    let symMap := buildSymIndex syms
    let sortedSyms := sortSymsByAddr syms
    let symNames := firstSym :: restSyms
    let infos ← symNames.mapM (lookupObjSymbol symMap syms)
    for i in [0 : infos.length] do
      if i + 1 < infos.length then
        let a1 := infos[i]!
        let a2 := infos[i + 1]!
        if a2.addr < a1.addr then
          throw s!"symbols '{a1.name}' and '{a2.name}' are out of order in ELF"
    let firstAddr := infos.head!.addr
    let lastInfo := infos.getLast!
    let endAddr? := (findNextForeignSym? sortedSyms lastInfo.addr fun nm =>
      symNames.contains nm || symNames.any fun p => nm.startsWith (p ++ ".")).map (·.addr)
    let slice := sliceInsnsByAddr sortedInsns firstAddr endAddr?
    if slice.isEmpty then
      throw s!"no instructions found in ELF slice starting at '{firstSym}'"
    return (firstAddr, slice.map (·.byteLen))

private def parseBoolIdent (stx : TSyntax `term) (optName : String) : TermElabM Bool := do
  let e ← Term.elabTerm stx (some (mkConst ``Bool))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e' ← instantiateMVars e
  try
    unsafe evalExpr Bool (mkConst ``Bool) e'
  catch _ =>
    throwError "option '{optName}' must evaluate to a Bool"

private def parseStringLit (stx : TSyntax `term) (optName : String) : TermElabM String := do
  let e ← Term.elabTerm stx (some (mkConst ``String))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e' ← instantiateMVars e
  try
    unsafe evalExpr String (mkConst ``String) e'
  catch _ =>
    throwError "option '{optName}' must evaluate to a String"

private def parseStringList (stx : TSyntax `term) (optName : String) :
    TermElabM (List String) := do
  let listStrTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let e ← Term.elabTerm stx (some listStrTy)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e' ← instantiateMVars e
  try
    unsafe evalExpr (List String) listStrTy e'
  catch _ =>
    throwError "option '{optName}' must evaluate to a List String"

private def parseOpts (optStxs : Array (TSyntax `LeanQbe.T.BinaryLayoutElab.binaryLayoutOpt)) :
    TermElabM BinaryLayoutOpts := do
  let mut opts : BinaryLayoutOpts := {}
  for opt in optStxs do
    match opt with
    | `(binaryLayoutOpt| ($key:ident := $val:term)) =>
      match key.getId.toString with
      | "section" => opts := { opts with sectionName := ← parseStringLit val "section" }
      | "symbols" => opts := { opts with symbols := some (← parseStringList val "symbols") }
      | "allowPadding" =>
        opts := { opts with allowPadding := ← parseBoolIdent val "allowPadding" }
      | "absorbPadding" =>
        opts := { opts with absorbPadding := ← parseBoolIdent val "absorbPadding" }
      | "interiorPadding" =>
        opts := { opts with interiorPadding := ← parseBoolIdent val "interiorPadding" }
      | "labels" =>
        opts := { opts with labels := ← parseBoolIdent val "labels" }
      | "compileDefs" =>
        opts := { opts with compileDefs := ← parseBoolIdent val "compileDefs" }
      | other => throwError "unknown binary_layout option '{other}'"
    | _ => throwError "invalid binary_layout option syntax"
  return opts

private def mkNatListRangeExpr (sizes : Array Nat) (start stop : Nat) : Expr := Id.run do
  let natTy := mkConst ``Nat
  let consC := mkConst ``List.cons [Level.zero]
  let mut acc := mkApp (mkConst ``List.nil [Level.zero]) natTy
  let mut i := stop
  while i > start do
    i := i - 1
    acc := mkApp3 consC natTy (mkNatLit sizes[i]!) acc
  return acc

private def mkNatArrayExpr (sizes : Array Nat) : Expr := Id.run do
  let natTy := mkConst ``Nat
  let listExpr ←
    if sizes.size <= 256 then
      pure (mkNatListRangeExpr sizes 0 sizes.size)
    else do
      let appendC := mkConst ``List.append [Level.zero]
      let chunkSz := 256
      let mut chunks : Array Expr := #[]
      let mut start := 0
      while start < sizes.size do
        let stop := Nat.min (start + chunkSz) sizes.size
        chunks := chunks.push (mkNatListRangeExpr sizes start stop)
        start := stop
      while chunks.size > 1 do
        let mut next : Array Expr := #[]
        let mut i := 0
        while i + 1 < chunks.size do
          next := next.push (mkApp3 appendC natTy chunks[i]! chunks[i + 1]!)
          i := i + 2
        if i < chunks.size then
          next := next.push chunks[i]!
        chunks := next
      pure chunks[0]!
  return mkApp2 (mkConst ``Array.mk [Level.zero]) natTy listExpr

private def addPublicDef (declNm : Name) (ty val : Expr) (compile : Bool := true)
    (reducible : Bool := false) : CommandElabM Unit := do
  liftTermElabM do
    let decl := Declaration.defnDecl {
      name := declNm
      levelParams := []
      type := ty
      value := val
      hints := .abbrev
      safety := .safe
    }
    addDecl decl (forceExpose := true)
    if reducible then
      Lean.setReducibilityStatus declNm .reducible
    if compile then
      compileDecl decl
    else
      modifyEnv (Lean.addNoncomputable · declNm)

private def addPublicTheorem (declNm : Name) (ty val : Expr) : CommandElabM Unit := do
  liftTermElabM do
    addDecl (Declaration.thmDecl {
      name := declNm
      levelParams := []
      type := ty
      value := val
    })

private def targetNames (arch : TargetArch) :
    Name × Name × Name × Name × Name × Name :=
  match arch with
  | .x64 =>
    ( `LeanQbe.T.Amd64.x64BinaryLayout
    , `LeanQbe.T.Amd64.x64BinaryTargetLayout
    , `LeanQbe.T.Amd64.x64HostOfBinary
    , `LeanQbe.T.Amd64.x64HostOfBinary_prog
    , `LeanQbe.T.Amd64.x64HostOfBinary_labelsUnique
    , `Kraken.X64.Program )
  | .arm64 =>
    ( `LeanQbe.T.Arm64.armBinaryLayout
    , `LeanQbe.T.Arm64.armBinaryTargetLayout
    , `LeanQbe.T.Arm64.armHostOfBinary
    , `LeanQbe.T.Arm64.armHostOfBinary_prog
    , `LeanQbe.T.Arm64.armHostOfBinary_labelsUnique
    , `Kraken.AArch64.Program )

private def elabBinaryLayout (arch : TargetArch) (nameStx : TSyntax `ident)
    (pathStx : TSyntax `str) (optsPre : Array (TSyntax `LeanQbe.T.BinaryLayoutElab.binaryLayoutOpt))
    (progStx? : Option (TSyntax `term))
    (optsPost : Array (TSyntax `LeanQbe.T.BinaryLayoutElab.binaryLayoutOpt)) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let baseName := ns ++ nameStx.getId
  let binPath := pathStx.getString
  let opts ← liftTermElabM <| parseOpts (optsPre ++ optsPost)
  let (layoutFn, targLayoutFn, hostFn, hostProgThm, hostLabThm, progTyConst) := targetNames arch
  let env ← getEnv
  if !env.contains layoutFn then
    let modHint := match arch with
      | .x64 => "LeanQbe.T.Amd64.BinaryLayout"
      | .arm64 => "LeanQbe.T.Arm64.BinaryLayout"
    throwError "missing '{layoutFn}' in environment; please add `import {modHint}`"
  let (syms, insns) ← liftIO <| runObjdump arch binPath opts.sectionName
  let progE? ← progStx?.mapM fun stx => liftTermElabM do
    let e ← Term.elabTerm stx (some (mkConst progTyConst))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let (startAddr, sizes) ←
    match progE? with
    | some progE =>
      let tags ← liftTermElabM <| extractProgTags progE
      match alignProgToElf arch opts syms insns tags with
      | .ok res => pure res
      | .error msg => throwError "binary_layout! failed for '{binPath}': {msg}"
    | none =>
      match alignRawToElf opts syms insns with
      | .ok res => pure res
      | .error msg => throwError "binary_layout! failed for '{binPath}': {msg}"
  let startVal := mkApp (mkConst ``Int64.ofInt) (mkApp (mkConst ``Int.ofNat) (mkNatLit startAddr))
  let startNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Start")
  addPublicDef startNm (mkConst ``Int64) startVal (compile := opts.compileDefs)
  let sizesTy := mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)
  let sizesVal := mkNatArrayExpr sizes
  let sizesNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Sizes")
  addPublicDef sizesNm sizesTy sizesVal (compile := opts.compileDefs)
  let sizesConst := mkConst sizesNm
  let boolRefl := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool)
    (mkConst ``Bool.true)
  let (posTy, posProof) ← liftTermElabM do
    let fnApp := mkApp (mkConst ``LeanQbe.T.all_pos_of_toList) sizesConst
    let fnTy ← whnf (← inferType fnApp)
    let retTy := fnTy.bindingBody!.instantiate1 boolRefl
    pure (retTy, mkApp fnApp boolRefl)
  let posNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Sizes_pos")
  addPublicTheorem posNm posTy posProof
  let startC := mkConst startNm
  let posC := mkConst posNm
  let specVal := mkApp3 (mkConst ``LeanQbe.T.BinaryLayoutSpec.mk) startC sizesConst posC
  let specNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Spec")
  addPublicDef specNm (mkConst ``LeanQbe.T.BinaryLayoutSpec) specVal (compile := opts.compileDefs)
  let layoutVal := mkApp3 (mkConst layoutFn) startC sizesConst posC
  let layoutTy ← liftTermElabM (inferType layoutVal)
  let layoutNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Layout")
  addPublicDef layoutNm layoutTy layoutVal (compile := opts.compileDefs) (reducible := true)
  let tLayoutVal := mkApp3 (mkConst targLayoutFn) startC sizesConst posC
  let tLayoutTy ← liftTermElabM (inferType tLayoutVal)
  let tLayoutNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "TargetLayout")
  addPublicDef tLayoutNm tLayoutTy tLayoutVal (compile := opts.compileDefs)
  if let some progE := progE? then
    let smallExpr ← liftTermElabM <| mkAppM ``LeanQbe.T.tableProgSmall #[sizesConst, progE]
    let smallTy ← liftTermElabM <| mkEq smallExpr (mkConst ``Bool.true)
    let smallNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Host_small")
    addPublicTheorem smallNm smallTy boolRefl
    let smallC := mkConst smallNm
    let hostVal := mkApp5 (mkConst hostFn) startC sizesConst posC progE smallC
    let hostTy ← liftTermElabM (inferType hostVal)
    let isNoncomp := !opts.compileDefs || progE.getUsedConstants.any (Lean.isNoncomputable env)
    let hostNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Host")
    addPublicDef hostNm hostTy hostVal (compile := !isNoncomp) (reducible := true)
    let hostC := mkConst hostNm
    let (instrTy, constTy) ← liftTermElabM do
      let listDirTy ← whnf (← inferType progE)
      let some dirTy := listDirTy.getAppArgs[0]?
        | throwError "expected List (Kraken.Directive ...) type for program"
      let dirTyW ← whnf dirTy
      let dirArgs := dirTyW.getAppArgs
      if h : dirArgs.size = 2 then
        pure (dirArgs[0], dirArgs[1])
      else
        throwError "expected Kraken.Directive type for program element, got {dirTyW}"
    let hProgVal := mkApp5 (mkConst hostProgThm) startC sizesConst posC progE smallC
    let hProgTy ← liftTermElabM <|
      mkEq (mkApp3 (mkConst ``LeanQbe.T.CodeHost.prog) instrTy constTy hostC) progE
    let hProgNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Host_prog")
    addPublicTheorem hProgNm hProgTy hProgVal
    if opts.labels then
      let nodupExpr ← liftTermElabM do
        let dirLabFn := mkApp2 (mkConst ``LeanQbe.T.dirLabel?) instrTy constTy
        mkAppM `LeanQbe.T.labelsNodupBy #[dirLabFn, progE]
      let nodupTy ← liftTermElabM <| mkEq nodupExpr (mkConst ``Bool.true)
      let nodupNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Host_labelsNodup")
      addPublicTheorem nodupNm nodupTy boolRefl
      let nodupC := mkConst nodupNm
      let hLabVal := mkApp6 (mkConst hostLabThm) startC sizesConst posC progE smallC nodupC
      let hLabTy := mkApp3 (mkConst ``LeanQbe.T.CodeHost.LabelsUnique) instrTy constTy hostC
      let hLabNm := Name.mkStr baseName.getPrefix (baseName.getString! ++ "Host_labelsUnique")
      addPublicTheorem hLabNm hLabTy hLabVal
  if !opts.compileDefs then
    logInfo m!"{nameStx.getId}: start={hexAddr startAddr}, directives={sizes.size}"

elab_rules : command
  | `(command| binary_layout_x64! $name:ident $path:str $opts1:binaryLayoutOpt*
        $[for $prog:term]? $opts2:binaryLayoutOpt*) =>
    elabBinaryLayout .x64 name path opts1 prog opts2
  | `(command| binary_layout_arm64! $name:ident $path:str $opts1:binaryLayoutOpt*
        $[for $prog:term]? $opts2:binaryLayoutOpt*) =>
    elabBinaryLayout .arm64 name path opts1 prog opts2

end LeanQbe.T.BinaryLayoutElab

end
