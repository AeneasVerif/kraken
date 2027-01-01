module

public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Amd64.PrintATTAlign
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-!
# x86-64 `Amd64/AsmV2` ELF64 Relocatable Object Lowering & Emitter (`ElfLower`)

Routes x86-64 ELF64 `ET_REL` `.o` emission directly through `Amd64/AsmV2.Codec` and shared
`LeanQbe.T.Asm.EmitElf`:
1. When `loopAlign = false` and the module has zero external relocations, calls
   `Codec.assembleX64With` directly (`.text` refinement proved in `ElfLowerSound`).
2. When `loopAlign = true` and the module has zero external relocations, inserts Option-A
   `<= 9`-byte `.nop` alignment directives via `insertAlignPads` and invokes
   `Codec.assembleX64With` directly (`lowerDirectives_aligned_assemble` /
   `ElfLowerSound.lowerDirectives_closed_sound_aligned`).
3. When external relocations exist, layers monotone `relaxLoop`, Option-A `1..15`B `encodeNop`
   (`.p2align 4` entries, `.p2align 5,,12` no-fall/nested-scan/multi-backedge headers,
   `.p2align 5` small-innermost/tiny-fallthrough headers), and `R_X86_64_PLT32` /
   `R_X86_64_PC32` relocation recording on top of `Codec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64
open LeanQbe.T.Asm

/-- Complete lowered x86-64 ELF64 module assembled via `Amd64/AsmV2`. -/
public structure ElfLoweredModule where
  bytes : ByteArray
  labels : List ElfLabel
  relocs : List ElfReloc
  globals : List String
  loopAlign : Bool := true
  deriving Repr, BEq

/-- Single Option-A `0..9`-byte x86-64 NOP encoding (matches `Codec.encodeNopPacket`). -/
@[expose] public def encodeNopOne : Nat → List UInt8
  | 0  => []
  | 1  => [0x90]
  | 2  => [0x66, 0x90]
  | 3  => [0x0f, 0x1f, 0x00]
  | 4  => [0x0f, 0x1f, 0x40, 0x00]
  | 5  => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 6  => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 7  => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8  => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9  => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _  => []

/-- Option-A `1..31`-byte x86-64 NOP alignment sequence (`<= 9`-byte NOP chunks). -/
@[expose] public def encodeNop (n : Nat) : List UInt8 :=
  if n ≤ 31 then (splitNopPad n).flatMap encodeNopOne else []

@[expose] public def branchLen (isJcc isNear : Bool) : Nat :=
  if isNear then (if isJcc then 6 else 5) else 2

@[expose] public def alignPadLen (pc : Nat) : Nat :=
  let rem := pc % 32
  if rem == 0 then 0 else let pad := 32 - rem; if pad <= 12 then pad else 0

@[expose] public def fullLoopAlignPadLen (pc : Nat) : Nat :=
  let rem := pc % 32
  if rem == 0 then 0 else 32 - rem

@[expose] public def entryAlignPadLen (pc : Nat) : Nat :=
  let rem := pc % 16
  if rem == 0 then 0 else 16 - rem

@[expose] public def alignPadForLabel (isLoopHdr : String → Bool) (l : String) (pc : Nat)
    (isSmallInner : String → Bool := fun _ => false) : Nat :=
  if isLoopHdr l then
    if LeanQbe.T.PrintAlignCommon.isLocalLabel l then
      if isSmallInner l then fullLoopAlignPadLen pc else alignPadLen pc
    else entryAlignPadLen pc
  else 0

/-- Insert Option-A `<= 9`-byte `.nop` alignment padding directives before aligned labels,
tracking the exact byte offset `pc` and branch counter `brIdx`. -/
@[expose] public def insertAlignPads (rc : RelaxChoices) (isLoopHdr : String → Bool)
    (pc brIdx : Nat) : List Directive →
    (isSmallInner : String → Bool := fun _ => false) → Except String (List Directive)
  | [], _ => .ok []
  | .label l :: rest, isSmallInner => do
    let pad := alignPadForLabel isLoopHdr l pc isSmallInner
    let ks := splitNopPad pad
    let tail ← insertAlignPads rc isLoopHdr (pc + pad) brIdx rest isSmallInner
    .ok ((ks.map nopDir) ++ .label l :: tail)
  | d :: rest, isSmallInner => do
    let (sz, brIdx') ← dirByteLen rc brIdx d
    let tail ← insertAlignPads rc isLoopHdr (pc + sz) brIdx' rest isSmallInner
    .ok (d :: tail)

@[expose] public def ripAddrOfRm {w : Width} : RegOrMem w → Option AddrExpr
  | .mem a => if a.base == some .rip then some a else none
  | .reg _ => none

@[expose] public def ripAddrOfOpd {w : Width} : Operand w → Option AddrExpr
  | .regOrMem rm => ripAddrOfRm rm
  | .imm _ => none

@[expose] public def ripAddrOfAvxRm {w : AvxWidth} : AvxRegOrMem w → Option AddrExpr
  | .mem a => if a.base == some .rip then some a else none
  | .avx _ => none

@[expose] public def ripAddrOfInstr? : Instr → Option AddrExpr
  | .regular .W64 _ op =>
    match op with
    | .add d s | .or d s | .adc d s | .sbb d s | .and d s | .sub d s | .xor d s | .cmp d s
    | .mov d s => ripAddrOfRm d <|> ripAddrOfOpd s
    | .test a b => ripAddrOfRm a <|> ripAddrOfOpd b
    | .imul none (.reg _) s => ripAddrOfOpd s
    | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d | .inc d | .dec d
    | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _ | .shld d _ _ | .shrd d _ _
    | .shlx _ d _ | .sarx _ d _ | .shrx _ d _ | .popcnt _ d | .tzcnt _ d | .lzcnt _ d
    | .adcx _ d | .adox _ d | .setcc _ d | .cmovcc _ _ d | .rorx _ d _ | .mulx _ _ d =>
      ripAddrOfRm d
    | .movsx _ d | .movzx _ d => ripAddrOfRm d
    | .lea _ a | .prefetch _ a => if a.base == some .rip then some a else none
    | .jmp (.mem a) | .call (.mem a) => if a.base == some .rip then some a else none
    | _ => none
  | .avx .W64 _ op =>
    match op with
    | .movups d s | .vmovups d s | .movaps d s | .vmovaps d s | .vmovdqa d s
    | .subps d s | .addps d s | .movdqu d s | .movdqa d s | .padd _ d s | .pcmpeq _ d s
    | .pshufb d s | .pand d s | .pandn d s | .por d s | .pxor d s | .punpckl _ d s | .punpckh _ d s
    | .pshufd d s _ | .palignr d s _ | .pblendw d s _ | .pclmulqdq d s _ | .vmovdqu d s
    | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s
    | .vmovdqu32 d s | .vmovdqa32 d s | .vpror _ d s _
    | .vmovupd d s => ripAddrOfAvxRm d <|> ripAddrOfAvxRm s
    | .psll _ d sc | .psrl _ d sc =>
      ripAddrOfAvxRm d <|> match sc with | .regOrMem rm => ripAddrOfAvxRm rm | .imm8 _ => none
    | .vpsll _ d s sc | .vpsrl _ d s sc =>
      ripAddrOfAvxRm d <|> ripAddrOfAvxRm s <|>
        match sc with | .regOrMem rm => ripAddrOfAvxRm rm | .imm8 _ => none
    | .movToAvx _ _ s | .vmovIn _ _ s => ripAddrOfRm s
    | .movFromAvx _ d _ | .vmovOut _ d _ => ripAddrOfRm d
    | .vpadd _ d s1 s2 | .vpcmpeq _ d s1 s2 | .vperm _ d s1 s2 | .vpternlog _ d s1 s2 _
    | .vpshufb d s1 s2 | .vshufps d s1 s2 _ | .vpermi2 _ d s1 s2
    | .vpand d s1 s2 | .vpandn d s1 s2 | .vpor d s1 s2 | .vpxor d s1 s2
    | .vpunpckl _ d s1 s2 | .vpunpckh _ d s1 s2 | .vperm2i128 d s1 s2 _
    | .vpclmulqdq d s1 s2 _ =>
      ripAddrOfAvxRm d <|> ripAddrOfAvxRm s1 <|> ripAddrOfAvxRm s2
    | .vinserti64x4 d s1 s2 _ =>
      ripAddrOfAvxRm d <|> ripAddrOfAvxRm s1 <|> ripAddrOfAvxRm s2
    | .vaddsd _ _ s | .vsubsd _ _ s | .vmulsd _ _ s | .vdivsd _ _ s | .vsqrtsd _ _ s
    | .vfmadd231sd _ _ s | .vucomisd _ s | .vcvttsd2si _ _ s
    | .vaddpd _ _ s | .vsubpd _ _ s | .vmulpd _ _ s | .vfmadd231pd _ _ s
    | .vbroadcastsd _ s | .vcvtps2pd _ s | .vunpcklpd _ _ s | .vunpckhpd _ _ s
    | .vinsertf128 _ _ s _
    | .vpandq _ _ s | .vpxorq _ _ s | .vinsertf64x4 _ _ s _ => ripAddrOfAvxRm s
    | .vcvtsi2sd _ _ _ s => ripAddrOfRm s
    | .vextractf128 d _ _ | .vextractf64x4 d _ _ => ripAddrOfAvxRm d
    | .vmovq _ _ | .vzeroupper => none
  | _ => none

/-- Intermediate item produced during Pass 1 before branch relaxation. -/
public inductive LowerAsmItem where
  | label (name : String)
  | fixed (bytes : List UInt8)
  | relBranch (isJcc : Bool) (cc : CondCode) (sym : String) (isExternal : Bool)
  | relImmBranch (isJcc : Bool) (cc : CondCode) (delta : Int)
  | callSym (sym : String) (isExternal : Bool)
  | callImm (delta : Int)
  | ripInstr (ins : Instr) (encLen : Nat) (ripTarget? : Option String)
      (isExternal : Bool) (dummyPkt : EncPacket)
  deriving Repr, Inhabited

@[expose] public def LowerAsmItem.isExtReloc : LowerAsmItem → Bool
  | .relBranch _ _ _ isExt => isExt
  | .callSym _ isExt => isExt
  | .ripInstr _ _ (some _) isExt _ => isExt
  | _ => false

/-- `true` iff `d` is an explicit 3-byte trampoline-slot pad (`nop 3`). -/
@[expose] public def isTrampolinePadDir : Directive → Bool
  | .instr (.regular .W64 .W32 .nop) => true
  | _ => false

/-- `true` iff `d` is a relative `jmp` immediately followed by `nop 3`
(an 8-byte `.text` trampoline slot `[jmp rel32 f; nop 3]`), which MUST remain 5-byte `jmp rel32`
and NEVER relax to 2-byte `jmp rel8` (Pitfall 3). -/
@[expose] public def isPinnedTableJmp : Directive → Option Directive → Bool
  | .instr (.regular .W64 .W64 (.jmp (.rel _))), some next => isTrampolinePadDir next
  | _, _ => false

/-- `true` iff `it` is a relative-branch item (1-to-1 with `isRelBranchInstr`). -/
@[expose] public def LowerAsmItem.isRelBranchItem : LowerAsmItem → Bool
  | .relBranch .. | .relImmBranch .. => true
  | _ => false

/-- Collect item indices of all relative-branch items in order. -/
@[expose] public def collectBranchItemIdxsList : Nat → List LowerAsmItem → List Nat
  | _, [] => []
  | idx, it :: rest =>
    if it.isRelBranchItem then idx :: collectBranchItemIdxsList (idx + 1) rest
    else collectBranchItemIdxsList (idx + 1) rest

/-- Array wrapper for `collectBranchItemIdxsList`. -/
@[expose] public def collectBranchItemIdxs (items : Array LowerAsmItem) : Array Nat :=
  (collectBranchItemIdxsList 0 items.toList).toArray

/-- Count relative branches strictly before directive index `i` (equals `brIdxAt dirs i 0`). -/
@[expose] public def countRelBranchesBefore : List Directive → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | .instr ins :: rest, i + 1 =>
    (if (isRelBranchInstr ins).isSome then 1 else 0) + countRelBranchesBefore rest i
  | _ :: rest, i + 1 => countRelBranchesBefore rest i

/-- Monotonically set `outNear[branchItemIdxs[k]] := true` wherever `finalBrNear[k] = true`. -/
@[expose] public def applyBranchNearUpdates (branchItemIdxs : Array Nat)
    (finalBrNear : Array Bool) : Nat → Array Bool → Array Bool
  | 0, outNear => outNear
  | k + 1, outNear =>
    let outNear' := applyBranchNearUpdates branchItemIdxs finalBrNear k outNear
    if finalBrNear.getD k false then
      outNear'.set! (branchItemIdxs.getD k 0) true
    else
      outNear'

/-- Compute initial `near` flags per item, pinning external branches, out-of-range immediate
branches, and all 8-byte trampoline-table `[jmp rel32 f; nop 3]` slots as non-relaxable near
(`rel32`) jumps. -/
@[expose] public def computeInitNearList : List Directive → List LowerAsmItem → List Bool
  | _, [] => []
  | [], it :: its =>
    (match it with
     | .relBranch _ _ _ isExt => isExt
     | .relImmBranch _ _ delta => delta < -128 || delta > 127
     | _ => false) :: computeInitNearList [] its
  | d :: ds, it :: its =>
    let pinned := isPinnedTableJmp d ds.head?
    let near := match it with
      | .relBranch _ _ _ isExt => isExt || pinned
      | .relImmBranch _ _ delta => delta < -128 || delta > 127 || pinned
      | _ => false
    near :: computeInitNearList ds its

/-- Array wrapper for `computeInitNearList`. -/
@[expose] public def computeInitNear (dirs : List Directive) (items : List LowerAsmItem) :
    Array Bool :=
  (computeInitNearList dirs items).toArray

private def scanDefinedLabelsAux (defined : Std.HashSet String) :
    List Directive → Except String (Std.HashSet String)
  | [] => .ok defined
  | .label l :: rest =>
    if l.isEmpty then .error "ElfLower: empty label name"
    else if defined.contains l then .error s!"duplicate label '{l}'"
    else scanDefinedLabelsAux (defined.insert l) rest
  | _ :: rest => scanDefinedLabelsAux defined rest

public def scanDefinedLabels (dirs : List Directive) :
    Except String (Std.HashSet String) :=
  scanDefinedLabelsAux {} dirs

public def buildGlobalSet (globals : List String)
    (definedLabels : Std.HashSet String) : Except String (Std.HashSet String) := do
  let mut gset : Std.HashSet String := {}
  for g in globals do
    if g.isEmpty then throw "ElfLower: empty global symbol name"
    if gset.contains g then throw s!"ElfLower: duplicate global symbol '{g}'"
    if !definedLabels.contains g then throw s!"global symbol '{g}' not defined in directives"
    gset := gset.insert g
  pure gset

/-- RIP-relative placeholder resolver accepting only `extractRelLabel? disp == some sym`
and returning `0#32`. -/
@[expose] public def resRipZeroFor (sym : String) :
    Nat → ConstExpr → Except String (BitVec 32) := fun _ disp =>
  if extractRelLabel? disp == some sym then .ok 0#32
  else .error "ElfLower: RIP-relative target mismatch"

@[expose] public def directiveToItem (isExtSym : String → Bool) :
    Directive → Except String LowerAsmItem
  | .label l => .ok (.label l)
  | .byteArray bs => .ok (.fixed bs.data.toList)
  | .word n e =>
    match evalWordBytesX64 n e with
    | some bs => .ok (.fixed bs)
    | none => .error s!"ElfLower: unsupported .word byte width {n}"
  | .align _ _ | .nop _ | .nops _ => .error "ElfLower: unsupported pseudo directive"
  | .instr ins =>
    match isRelBranchInstr ins with
    | some (isJcc, cc, res) => do
      let tgt ← res
      match tgt with
      | .inl sym => .ok (.relBranch isJcc cc sym (isExtSym sym))
      | .inr delta => .ok (.relImmBranch isJcc cc delta)
    | none =>
      match isRelCallInstr ins with
      | some res => do
        let tgt ← res
        match tgt with
        | .inl sym => .ok (.callSym sym (isExtSym sym))
        | .inr delta => .ok (.callImm delta)
      | none =>
        match ripAddrOfInstr? ins with
        | none => do
          let pkt ← encodeNonBranchPacket
            (fun _ _ => .error "ElfLower: unexpected RIP-relative address in instruction") ins
          .ok (.fixed (encodePacket pkt))
        | some a =>
          match extractRelLabel? a.disp with
          | some sym =>
            if sym.isEmpty then .error "rip-relative: empty target symbol"
            else do
              let pkt ← encodeNonBranchPacket (resRipZeroFor sym) ins
              match pkt.modrm? with
              | some (_, .mem (.ripRel _)) =>
                .ok (.ripInstr ins (encodePacket pkt).length (some sym) (isExtSym sym) pkt)
              | _ => .error "ElfLower: RIP-relative instruction did not encode as ripRel"
          | none => do
            let pkt ← encodeNonBranchPacket (fun _ _ => .ok 0#32) ins
            match pkt.modrm? with
            | some (_, .mem (.ripRel _)) =>
              .ok (.ripInstr ins (encodePacket pkt).length none false pkt)
            | _ => .error "ElfLower: RIP-relative instruction did not encode as ripRel"

@[expose] public def buildItemsAux (isExtSym : String → Bool) (acc : List LowerAsmItem) :
    List Directive → Except String (List LowerAsmItem)
  | [] => .ok acc.reverse
  | d :: rest => do
    let it ← directiveToItem isExtSym d
    buildItemsAux isExtSym (it :: acc) rest

private inductive RelaxOp where
  | label (lblIdx : Nat) (isAlign isLocal isSmall : Bool)
  | fixed (len : Nat)
  | branch (brIdx : Nat) (isJcc : Bool)

private def pushFixedOp (ops : Array RelaxOp) (len : Nat) : Array RelaxOp :=
  if len == 0 then ops
  else if h : 0 < ops.size then
    match ops[ops.size - 1] with
    | .fixed prev => ops.set (ops.size - 1) (.fixed (prev + len))
    | _ => ops.push (.fixed len)
  else
    ops.push (.fixed len)

private def relaxAux (fuel : Nat) (ops : Array RelaxOp)
    (branchTargets : Array Nat) (labelPcs branchPcs : Array Nat)
    (brNear : Array Bool) : Except String (Array Bool × Array Nat × Nat) := do
  let mut lpcs := labelPcs
  let mut bpcs := branchPcs
  let mut pc : Nat := 0
  for op in ops do
    match op with
    | .label lblIdx isAlign isLocal isSmall =>
      if isAlign then
        let pad :=
          if isLocal then (if isSmall then fullLoopAlignPadLen pc else alignPadLen pc)
          else entryAlignPadLen pc
        pc := pc + pad
      lpcs := lpcs.set! lblIdx pc
    | .fixed len => pc := pc + len
    | .branch brIdx isJcc =>
      bpcs := bpcs.set! brIdx pc
      pc := pc + branchLen isJcc brNear[brIdx]!
  let mut nextNear := brNear
  let mut changed := false
  for brIdx in [0:branchTargets.size] do
    if !nextNear[brIdx]! then
      let insPc := bpcs[brIdx]!
      let targetPc := lpcs[branchTargets[brIdx]!]!
      let delta : Int := (targetPc : Int) - ((insPc + 2 : Nat) : Int)
      if delta < -128 || delta > 127 then
        nextNear := nextNear.set! brIdx true
        changed := true
  if !changed then
    pure (nextNear, lpcs, pc)
  else
    match fuel with
    | 0 => throw "internal error: branch relaxation did not converge"
    | k + 1 => relaxAux k ops branchTargets lpcs bpcs nextNear

private def relaxLoopCore (fuel : Nat) (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (items : Array LowerAsmItem) (initNear : Array Bool)
    (smallHdrs : Std.HashSet String := {}) :
    Except String (Array String × Array Nat × Array Bool × Array Nat × Nat) := do
  let mut labelNames : Array String := #[]
  let mut labelIdMap : Std.HashMap String Nat := {}
  for idx in [0:items.size] do
    if let .label l := items[idx]! then
      labelIdMap := labelIdMap.insert l labelNames.size
      labelNames := labelNames.push l
  let mut ops : Array RelaxOp := #[]
  let mut branchTargets : Array Nat := #[]
  let mut branchItemIdxs : Array Nat := #[]
  let mut lblCounter : Nat := 0
  for idx in [0:items.size] do
    match items[idx]! with
    | .label l =>
      let isLocal := LeanQbe.T.PrintAlignCommon.isLocalLabel l
      let isAlign := loopAlign && (!isLocal || loopHdrs.contains l)
      let isSmall := isLocal && smallHdrs.contains l
      ops := ops.push (.label lblCounter isAlign isLocal isSmall)
      lblCounter := lblCounter + 1
    | .fixed bs => ops := pushFixedOp ops bs.length
    | .relBranch isJcc _ sym isExt =>
      if isExt || initNear[idx]! then
        ops := pushFixedOp ops (branchLen isJcc initNear[idx]!)
      else
        let some targetLbl := labelIdMap.get? sym
          | throw s!"undefined local label '{sym}'"
        let brIdx := branchTargets.size
        branchTargets := branchTargets.push targetLbl
        branchItemIdxs := branchItemIdxs.push idx
        ops := ops.push (.branch brIdx isJcc)
    | .relImmBranch isJcc _ _ =>
      ops := pushFixedOp ops (branchLen isJcc initNear[idx]!)
    | .callSym .. | .callImm .. => ops := pushFixedOp ops 5
    | .ripInstr _ encLen .. => ops := pushFixedOp ops encLen
  let labelPcs := Array.replicate labelNames.size 0
  let branchPcs := Array.replicate branchTargets.size 0
  let brNear := Array.replicate branchTargets.size false
  let (finalBrNear, finalLabelPcs, codeEnd) ←
    relaxAux fuel ops branchTargets labelPcs branchPcs brNear
  pure (labelNames, branchItemIdxs, finalBrNear, finalLabelPcs, codeEnd)

private def buildLabelsMap (labelNames : Array String) (finalLabelPcs : Array Nat) :
    Std.HashMap String Nat := Id.run do
  let mut labelsMap : Std.HashMap String Nat := {}
  for lblIdx in [0:labelNames.size] do
    labelsMap := labelsMap.insert labelNames[lblIdx]! finalLabelPcs[lblIdx]!
  pure labelsMap

/-- Total structurally-recursive monotone `short` -> `near` branch relaxation loop
returning `(isNearPerItem, shortBranches, labelsMap, codeEnd)`. -/
public def relaxLoop (fuel : Nat) (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (items : Array LowerAsmItem) (initNear : Array Bool)
    (smallHdrs : Std.HashSet String := {}) :
    Except String (Array Bool × Array Bool × Std.HashMap String Nat × Nat) := do
  let (labelNames, branchItemIdxs, finalBrNear, finalLabelPcs, codeEnd) ←
    relaxLoopCore fuel loopAlign loopHdrs items initNear smallHdrs
  let outNear := applyBranchNearUpdates branchItemIdxs finalBrNear branchItemIdxs.size initNear
  let allBranchItemIdxs := collectBranchItemIdxs items
  let shortBranches := allBranchItemIdxs.map fun idx => !(outNear.getD idx true)
  let labelsMap := buildLabelsMap labelNames finalLabelPcs
  pure (outNear, shortBranches, labelsMap, codeEnd)

@[expose] public def lowerNonLabelItem (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool) :
    Except String (List UInt8 × Option ElfReloc) := do
  match it with
  | .label _ => .error "internal error: unexpected label in lowerNonLabelItem"
  | .fixed bs => .ok (bs, none)
  | .relBranch isJcc cc sym isExt =>
    if isExt then
      let pkt ← resolveBranchPacket isJcc false cc 0
      let opOff := if isJcc then 2 else 1
      let r : ElfReloc := { offset := curPc + opOff, sym, kind := .x86_64Plt32, addend := -4 }
      .ok (encodePacket pkt, some r)
    else
      let some tpc := labelsMap.get? sym | .error s!"undefined local label '{sym}'"
      let len := branchLen isJcc near
      let delta : Int := (tpc : Int) - ((curPc + len : Nat) : Int)
      let pkt ← resolveBranchPacket isJcc (not near) cc delta
      .ok (encodePacket pkt, none)
  | .relImmBranch isJcc cc delta =>
    let pkt ← resolveBranchPacket isJcc (not near) cc delta
    .ok (encodePacket pkt, none)
  | .callSym sym isExt =>
    if isExt then
      let pkt : EncPacket :=
        { iclass := "CALL_NEAR", spine := .legacy false false none,
          opcodes := [0xE8], imm := .u32 0#32 }
      let r : ElfReloc := { offset := curPc + 1, sym, kind := .x86_64Plt32, addend := -4 }
      .ok (encodePacket pkt, some r)
    else
      let some tpc := labelsMap.get? sym | .error s!"undefined local call '{sym}'"
      let delta : Int := (tpc : Int) - ((curPc + 5 : Nat) : Int)
      let d32 ← checkSignedBits "call rel32" 32 delta
      let pkt : EncPacket :=
        { iclass := "CALL_NEAR", spine := .legacy false false none,
          opcodes := [0xE8], imm := .u32 d32 }
      .ok (encodePacket pkt, none)
  | .callImm delta =>
    let d32 ← checkSignedBits "call rel32" 32 delta
    let pkt : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    .ok (encodePacket pkt, none)
  | .ripInstr ins _ ripTarget? isExt dummyPkt =>
    match isExt, ripTarget? with
    | true, some sym =>
      let bs := encodePacket dummyPkt
      let tlen := (encodeImm dummyPkt.imm).length
      if bs.length < 4 + tlen then
        .error "internal error: invalid RIP-relative encoding length"
      else
        let dispOff := bs.length - 4 - tlen
        if (bs.drop dispOff).take 4 != [0, 0, 0, 0] then
          .error "internal error: non-zero RIP relocation slot"
        else
          let addend : Int64 := Int64.ofInt (-((4 + tlen : Nat) : Int))
          let r : ElfReloc := { offset := curPc + dispOff, sym, kind := .x86_64Pc32, addend }
          .ok (bs, some r)
    | true, none => .error "internal error: external RIP-relative missing target"
    | false, _ =>
      let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
        match extractRelLabel? disp with
        | some sym =>
          match labelsMap.get? sym with
          | some tpc =>
            checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
          | none => .error s!"undefined RIP-relative target '{sym}'"
        | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
      let pkt ← encodeNonBranchPacket resRip ins
      .ok (encodePacket pkt, none)

@[expose] public def lowerItemsAux
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) (buf : ByteArray)
    (lblAcc : List ElfLabel) (relAcc : List ElfReloc) :
    List (LowerAsmItem × Bool) →
    (isSmallInner : String → Bool := fun _ => false) →
    Except String (ByteArray × List ElfLabel × List ElfReloc)
  | [], _ =>
    if buf.size == codeEnd then .ok (buf, lblAcc.reverse, relAcc.reverse)
    else .error "internal error: Pass 1 / Pass 2 code size mismatch"
  | (it, near) :: rest, isSmallInner => do
    match it with
    | .label l =>
      let pad := alignPadForLabel isLoopHdr l buf.size isSmallInner
      let nopBytes := encodeNop pad
      let buf' := pushBytes buf nopBytes
      if labelsMap.get? l != some buf'.size then
        .error s!"internal error: Pass 1 / Pass 2 label offset mismatch for '{l}'"
      else
        let lbl : ElfLabel := {
          name := l, offset := buf'.size, isGlobal := isGlobal l,
          isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
        }
        lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' (lbl :: lblAcc) relAcc rest
          isSmallInner
    | _ =>
      let (bs, rel?) ← lowerNonLabelItem labelsMap buf.size it near
      let buf' := pushBytes buf bs
      let relAcc' := match rel? with | some r => r :: relAcc | none => relAcc
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' lblAcc relAcc' rest
        isSmallInner

@[expose] public def collectLabelsFromDirs (isGlobal : String → Bool)
    (labelsMap : Std.HashMap String Nat) : List Directive → Except String (List ElfLabel)
  | [] => .ok []
  | .label l :: rest => do
    let some off := labelsMap.get? l | throw s!"internal error: missing label '{l}'"
    let tail ← collectLabelsFromDirs isGlobal labelsMap rest
    .ok ({
      name := l, offset := off, isGlobal := isGlobal l,
      isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l
    } :: tail)
  | _ :: rest => collectLabelsFromDirs isGlobal labelsMap rest

/-- Lower `dirs` with exported `.globl` names `globals` into an `ElfLoweredModule` via
`Amd64/AsmV2`. When `loopAlign = false` and no external relocations are needed, invokes
`Codec.assembleX64With` directly so the `.text` bytes are identical to `AsmV2/Sound`. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String ElfLoweredModule := do
  let definedLabels ← scanDefinedLabels dirs
  let globalSet ← buildGlobalSet globals definedLabels
  let noFallHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectNoFallLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let tinyFallHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectTinyFallLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let nestedScanHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectNestedScanLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let multiBackHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectMultiBackEdgeLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  let smallHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Amd64.detectSmallInnerLoopHeaders dirs).foldl
        (fun s l => s.insert l) tinyFallHdrs
    else {}
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      let s := smallHdrs.fold (fun acc l => acc.insert l) noFallHdrs
      let s := nestedScanHdrs.fold (fun acc l => acc.insert l) s
      multiBackHdrs.fold (fun acc l => acc.insert l) s
    else {}
  let isExtSym : String → Bool := fun sym =>
    (!bindDefinedGlobalsLocally && globalSet.contains sym) || !definedLabels.contains sym
  let itemsList ← buildItemsAux isExtSym [] dirs
  let items := itemsList.toArray
  let initNear := computeInitNear dirs itemsList
  let (isNear, shortBranches, labelsMap, codeEnd) ←
    relaxLoop (items.size + 2) loopAlign loopHdrs items initNear smallHdrs
  if isNear.size != itemsList.length then
    throw "internal error: branch mode array size mismatch"
  let isGlobal : String → Bool := fun l => globalSet.contains l
  let isSmallInner : String → Bool := fun l => smallHdrs.contains l
  let hasExt := itemsList.any LowerAsmItem.isExtReloc
  if !hasExt then
    let rc : RelaxChoices := { shortBranches, alignLoopHeaders := false }
    if !loopAlign then
      let (lbls, _) ← pass1Layout rc dirs
      let blob ← assembleX64With rc dirs none
      if blob.bytes.size != codeEnd then
        throw "ElfLower: internal codeEnd mismatch"
      let labels ← collectLabelsFromDirs isGlobal lbls dirs
      pure { bytes := blob.bytes, labels, relocs := [], globals, loopAlign := false }
    else
      let isLoopHdr : String → Bool :=
        fun l => !LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l
      let dirsAligned ← insertAlignPads rc isLoopHdr 0 0 dirs isSmallInner
      let (lbls, _) ← pass1Layout rc dirsAligned
      let blob ← assembleX64With rc dirsAligned none
      if blob.bytes.size != codeEnd then
        throw "ElfLower: internal codeEnd mismatch"
      let labels ← collectLabelsFromDirs isGlobal lbls dirsAligned
      pure { bytes := blob.bytes, labels, relocs := [], globals, loopAlign := true }
  else
    let isLoopHdr : String → Bool :=
      fun l => loopAlign && (!LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l)
    let (bytes, labels, relocs) ←
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd
        (ByteArray.emptyWithCapacity codeEnd) [] [] (itemsList.zip isNear.toList) isSmallInner
    pure { bytes, labels, relocs, globals, loopAlign }

/-- Convert a lowered x86-64 `ElfLoweredModule` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64Input .x86_64 lm.bytes (if lm.loopAlign then 32 else 16)
    lm.bytes.size lm.labels lm.relocs [] exportSyms?

/-- Serialize a lowered x86-64 `ElfLoweredModule` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm exportSyms?)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Convert a lowered x86-64 `ElfLoweredModule` and packed `.rodata` image into an `Elf64Input`
with separate `.rodata` (`SHF_ALLOC`, `STT_OBJECT`, `st_shndx = 2`). -/
@[expose] public def toElf64InputRo (lm : ElfLoweredModule) (packed : LeanQbe.T.PackedRodata)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64InputWithRodata .x86_64 lm.bytes (if lm.loopAlign then 32 else 16)
    lm.bytes.size lm.labels lm.relocs packed [] exportSyms?

/-- Lower `dirs` with exported `.globl` symbols `globals` and read-only data definitions `rodata`,
emitting an x86-64 ELF64 `.o` object with separate `.rodata` section (`R_X86_64_PC32`). -/
public def assembleDirectivesToElf64Ro (globals : List String) (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray := do
  let packed ← LeanQbe.T.packRodataImageNoRelocs rodata
  emitLoweredElf64WithRodata
    (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally) packed
    (toElf64InputRo · · exportSyms?)

public theorem assembleDirectivesToElf64Ro_rejects_relocs (globals : List String)
    (dirs : List Directive) (rodata : List LeanQbe.T.RodataDef)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none)
    (h : rodata.any LeanQbe.T.RodataDef.hasRelocs = true) :
    (assembleDirectivesToElf64Ro globals dirs rodata loopAlign bindDefinedGlobalsLocally
      exportSyms?).isOk = false := by
  unfold assembleDirectivesToElf64Ro LeanQbe.T.packRodataImageNoRelocs
  simp only [h, ↓reduceIte, bind, Except.bind]; rfl

/-! ## Constructive Soundness Theorems (`<= std3`) -/

private theorem lowerNonLabelItem_reloc_wf (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool)
    (bs : List UInt8) (r : ElfReloc)
    (h : lowerNonLabelItem labelsMap curPc it near = .ok (bs, some r)) :
    curPc ≤ r.offset ∧ r.offset + 4 ≤ curPc + bs.length ∧
    (bs.drop (r.offset - curPc)).take 4 = [0, 0, 0, 0] := by
  unfold lowerNonLabelItem at h
  cases it with
  | label _ => simp at h
  | fixed _ => simp at h
  | relImmBranch _ _ _ =>
    simp only [bind, Except.bind] at h
    split at h <;> simp at h
  | callImm _ =>
    simp only [bind, Except.bind] at h
    split at h <;> simp at h
  | relBranch isJcc cc sym isExt =>
    cases isExt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      split at h
      · split at h <;> simp at h
      · simp at h
    | true =>
      simp only [↓reduceIte, resolveBranchPacket, checkSignedBits, bind, Except.bind,
        pure, Except.pure] at h
      cases h with
      | refl =>
        cases isJcc <;>
          simp [encodePacket, encodeSpine, encodeImm, u32LE, Nat.add_sub_cancel_left]
  | callSym sym isExt =>
    cases isExt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      split at h
      · split at h <;> simp at h
      · simp at h
    | true =>
      simp only [↓reduceIte] at h
      cases h
      simp [encodePacket, encodeSpine, encodeImm, u32LE, Nat.add_sub_cancel_left]
  | ripInstr ins encLen ripTarget? isExt dummyPkt =>
    cases isExt with
    | false =>
      simp only [bind, Except.bind] at h
      split at h <;> simp at h
    | true =>
      cases ripTarget? with
      | none => simp at h
      | some sym =>
        dsimp only at h
        split at h
        · contradiction
        · rename_i hge
          split at h
          · contradiction
          · rename_i heq
            simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            dsimp only
            have hbe : ((encodePacket dummyPkt).drop
                ((encodePacket dummyPkt).length - 4 -
                  (encodeImm dummyPkt.imm).length)).take 4 = [0, 0, 0, 0] := by
              simpa [beq_iff_eq] using heq
            refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
            · have hlt : 4 + (encodeImm dummyPkt.imm).length ≤
                  (encodePacket dummyPkt).length := by omega
              omega
            · simpa [Nat.add_sub_cancel_left] using hbe

private theorem lowerItemsAux_relocs_wf
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) (isSmallInner : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      (∀ r ∈ relAcc, r.offset + 4 ≤ buf.size ∧
        (buf.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) →
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf lblAcc relAcc pairs isSmallInner =
        .ok (outBuf, outLbls, outRelocs) →
      (buf.size ≤ outBuf.size ∧
        (∃ tail, outBuf.data.toList = buf.data.toList ++ tail)) ∧
      (∀ r ∈ outRelocs, r.offset + 4 ≤ outBuf.size ∧
        (outBuf.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  intro pairs
  induction pairs with
  | nil =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hacc h
    simp only [lowerItemsAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨Nat.le_refl _, ⟨[], by simp⟩⟩, fun r hr => hacc r (List.mem_reverse.mp hr)⟩
    · contradiction
  | cons p rest ih =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hacc h
    rcases p with ⟨it, near⟩
    cases it with
    | label l =>
      simp only [lowerItemsAux] at h
      split at h
      · contradiction
      · let pad := alignPadForLabel isLoopHdr l buf.size isSmallInner
        let nopBytes := encodeNop pad
        let buf' := pushBytes buf nopBytes
        have hsz' : buf'.size = buf.size + nopBytes.length := pushBytes_size buf nopBytes
        have hlist' : buf'.data.toList = buf.data.toList ++ nopBytes :=
          pushBytes_data_toList buf nopBytes
        have hlen_buf : buf.data.toList.length = buf.size := Array.length_toList
        have hacc' : ∀ r ∈ relAcc, r.offset + 4 ≤ buf'.size ∧
            (buf'.data.toList.drop r.offset).take 4 = [0, 0, 0, 0] := by
          intro r hr
          have ⟨hle, htk⟩ := hacc r hr
          refine ⟨by omega, ?_⟩
          rw [hlist', List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
          exact htk
        have ⟨⟨hle_rest, tail, htail⟩, hrel⟩ :=
          ih buf' _ relAcc outBuf outLbls outRelocs hacc' h
        refine ⟨⟨by omega, ⟨nopBytes ++ tail, ?_⟩⟩, hrel⟩
        rw [htail, hlist', List.append_assoc]
    | _ =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        let buf' := pushBytes buf bs
        have hsz' : buf'.size = buf.size + bs.length := pushBytes_size buf bs
        have hlist' : buf'.data.toList = buf.data.toList ++ bs := pushBytes_data_toList buf bs
        have hlen_buf : buf.data.toList.length = buf.size := Array.length_toList
        have hacc' : ∀ r ∈ (match rel? with | some r => r :: relAcc | none => relAcc),
            r.offset + 4 ≤ buf'.size ∧
            (buf'.data.toList.drop r.offset).take 4 = [0, 0, 0, 0] := by
          intro r hr
          cases rel? with
          | none =>
            have ⟨hle, htk⟩ := hacc r hr
            refine ⟨by omega, ?_⟩
            rw [hlist', List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact htk
          | some r0 =>
            rcases List.mem_cons.mp hr with rfl | hr'
            · have ⟨hle0, hbound0, htk0⟩ := lowerNonLabelItem_reloc_wf _ _ _ _ _ _ hnl
              refine ⟨by omega, ?_⟩
              rw [hlist', List.drop_append]
              have hd : buf.data.toList.drop r.offset = [] :=
                List.drop_eq_nil_of_le (by omega)
              simp [hd, hlen_buf, htk0]
            · have ⟨hle, htk⟩ := hacc r hr'
              refine ⟨by omega, ?_⟩
              rw [hlist', List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by rw [List.length_drop]; omega)]
              exact htk
        have ⟨⟨hle_rest, tail, htail⟩, hrel⟩ := ih buf' _ _ outBuf outLbls outRelocs hacc' h
        refine ⟨⟨by omega, ⟨bs ++ tail, ?_⟩⟩, hrel⟩
        rw [htail, hlist', List.append_assoc]

private theorem lowerItemsAux_hasExt_nonempty
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat)
    (codeEnd : Nat) (isSmallInner : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      (relAcc ≠ [] ∨ ∃ p ∈ pairs, p.1.isExtReloc = true) →
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf lblAcc relAcc pairs isSmallInner =
        .ok (outBuf, outLbls, outRelocs) →
      outRelocs ≠ [] := by
  intro pairs
  induction pairs with
  | nil =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hne h
    simp only [lowerItemsAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      rcases hne with hne | ⟨_, hm, _⟩
      · intro hrev
        exact hne (List.reverse_eq_nil_iff.mp hrev)
      · cases hm
    · contradiction
  | cons p rest ih =>
    intro buf lblAcc relAcc outBuf outLbls outRelocs hne h
    rcases p with ⟨it, near⟩
    cases it with
    | label l =>
      simp only [lowerItemsAux] at h
      split at h
      · contradiction
      · refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
        rcases hne with hne | ⟨q, hq, hqe⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hq with rfl | hqr
          · simp [LowerAsmItem.isExtReloc] at hqe
          · exact Or.inr ⟨q, hqr, hqe⟩
    | fixed bs =>
      simp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at h
      refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
      rcases hne with hne | ⟨q, hq, hqe⟩
      · exact Or.inl hne
      · rcases List.mem_cons.mp hq with rfl | hqr
        · simp [LowerAsmItem.isExtReloc] at hqe
        · exact Or.inr ⟨q, hqr, hqe⟩
    | relImmBranch isJcc cc delta =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        have hnone : rel? = none := by
          unfold lowerNonLabelItem at hnl; simp only [bind, Except.bind] at hnl
          split at hnl <;> simp at hnl
          exact hnl.2.symm
        subst hnone
        refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
        rcases hne with hne | ⟨q, hq, hqe⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hq with rfl | hqr
          · simp [LowerAsmItem.isExtReloc] at hqe
          · exact Or.inr ⟨q, hqr, hqe⟩
    | callImm delta =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        have hnone : rel? = none := by
          unfold lowerNonLabelItem at hnl; simp only [bind, Except.bind] at hnl
          split at hnl <;> simp at hnl
          exact hnl.2.symm
        subst hnone
        refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
        rcases hne with hne | ⟨q, hq, hqe⟩
        · exact Or.inl hne
        · rcases List.mem_cons.mp hq with rfl | hqr
          · simp [LowerAsmItem.isExtReloc] at hqe
          · exact Or.inr ⟨q, hqr, hqe⟩
    | relBranch isJcc cc sym isExt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have his : isExt = false := by
            cases isExt with
            | false => rfl
            | true =>
              simp only [lowerNonLabelItem, ↓reduceIte, resolveBranchPacket, checkSignedBits,
                bind, Except.bind, pure, Except.pure] at hnl
              cases hnl
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [LowerAsmItem.isExtReloc, his] at hqe
            · exact Or.inr ⟨q, hqr, hqe⟩
    | callSym sym isExt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have his : isExt = false := by
            cases isExt with
            | false => rfl
            | true => simp [lowerNonLabelItem] at hnl
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [LowerAsmItem.isExtReloc, his] at hqe
            · exact Or.inr ⟨q, hqr, hqe⟩
    | ripInstr ins encLen ripTarget? isExt dummyPkt =>
      simp only [lowerItemsAux, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i res hnl
        rcases res with ⟨bs, rel?⟩
        cases rel? with
        | some r => exact ih _ _ (r :: relAcc) outBuf outLbls outRelocs (Or.inl (by simp)) h
        | none =>
          have hnot : (LowerAsmItem.ripInstr ins encLen ripTarget? isExt dummyPkt).isExtReloc =
              false := by
            cases isExt with
            | false => cases ripTarget? <;> rfl
            | true =>
              cases ripTarget? with
              | none => rfl
              | some sym =>
                unfold lowerNonLabelItem at hnl; dsimp only at hnl
                split at hnl
                · contradiction
                · split at hnl
                  · contradiction
                  · simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
                    cases hnl.2
          refine ih _ _ relAcc outBuf outLbls outRelocs ?_ h
          rcases hne with hne | ⟨q, hq, hqe⟩
          · exact Or.inl hne
          · rcases List.mem_cons.mp hq with rfl | hqr
            · simp [hqe] at hnot
            · exact Or.inr ⟨q, hqr, hqe⟩

private theorem hasExt_relocs_nonempty_absurd
    {isLoopHdr isGlobal : String → Bool} {labelsMap : Std.HashMap String Nat}
    {codeEnd : Nat} {isSmallInner : String → Bool}
    {itemsList : List LowerAsmItem} {isNear : Array Bool}
    {bytes : ByteArray} {lbls : List ElfLabel} {rels : List ElfReloc}
    (hExt : itemsList.any LowerAsmItem.isExtReloc = true)
    (hsz : ¬((isNear.size != itemsList.length) = true))
    (hl : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd
      (ByteArray.emptyWithCapacity codeEnd) [] [] (itemsList.zip isNear.toList) isSmallInner =
      .ok (bytes, lbls, rels))
    (hno : rels = []) : False := by
  obtain ⟨it, hitMem, hitExt⟩ := List.any_eq_true.mp hExt
  have hlenEq : isNear.toList.length = itemsList.length := by
    have heqSz : isNear.size = itemsList.length := by
      simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hsz
    simpa [Array.length_toList] using heqSz
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hitMem
  have hiZip : i < (itemsList.zip isNear.toList).length := by
    simp [List.length_zip, hi, hlenEq]
  have hpMem : (itemsList[i], isNear.toList[i]'(by omega)) ∈
      itemsList.zip isNear.toList := by
    have := List.getElem_mem hiZip
    simpa [List.getElem_zip] using this
  have hne := lowerItemsAux_hasExt_nonempty _ _ _ _ _ _ _ _ _ _ _ _
    (Or.inr ⟨_, hpMem, by simpa [hget] using hitExt⟩) hl
  exact hne hno

private theorem insertAlignPads_dirsNopPadded (rc : RelaxChoices) (isLoopHdr : String → Bool)
    (isSmallInner : String → Bool) :
    ∀ (pc brIdx : Nat) (dirs dirsAligned : List Directive),
      insertAlignPads rc isLoopHdr pc brIdx dirs isSmallInner = .ok dirsAligned →
      DirsNopPadded dirs dirsAligned
  | _, _, [], dirsAligned, h => by
    simp only [insertAlignPads, Except.ok.injEq] at h; subst h; exact .nil
  | pc, brIdx, .label l :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .label l _ (fun k hk => splitNopPad_bounds _ k hk)
      (insertAlignPads_dirsNopPadded rc isLoopHdr isSmallInner _ brIdx rest tail htail)
  | pc, brIdx, .byteArray arr :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr isSmallInner _ _ rest tail htail)
  | pc, brIdx, .word n e :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr isSmallInner _ _ rest tail htail)
  | pc, brIdx, .instr ins :: rest, dirsAligned, h => by
    simp only [insertAlignPads, bind, Except.bind] at h
    split at h; · contradiction
    split at h; · contradiction
    rename_i tail htail
    simp only [Except.ok.injEq] at h; subst h
    exact .cons _ (insertAlignPads_dirsNopPadded rc isLoopHdr isSmallInner _ _ rest tail htail)

/-- General structural soundness of `lowerDirectives`: exposes the `Elf64Input` relocation
well-formedness (`offset + 4 ≤ text.size` and 4-byte zero placeholder slot in `.text`) and,
when `loopAlign = false` and `lm.relocs = []`, the exact `assembleX64With` witness. -/
public theorem lowerDirectives_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    (loopAlign = false → lm.relocs = [] →
      ∃ rc : RelaxChoices,
        assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes)) ∧
    lm.loopAlign = loopAlign ∧
    (∀ r ∈ lm.relocs, r.offset + 4 ≤ lm.bytes.size ∧
      (lm.bytes.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList _
  split at h; · contradiction
  rename_i rres _
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign
      split at h; · contradiction
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = false := by
        cases loopAlign <;> simp at hnoAlign ⊢
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      refine ⟨fun _ _ => ⟨{ shortBranches, alignLoopHeaders := false }, heq ▸ ha⟩,
        hloop.symm, fun _ hm => nomatch hm⟩
    · rename_i hAlign
      split at h; · contradiction
      split at h; · contradiction
      split at h; · contradiction
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = true := by
        cases loopAlign <;> simp at hAlign ⊢
      exact ⟨fun hnf => by simp [hnf] at hloop, hloop.symm, fun _ hm => nomatch hm⟩
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hrel := (lowerItemsAux_relocs_wf _ _ _ _ _ _ _ [] [] _ _ _
      (fun _ hm => nomatch hm) hl).2
    refine ⟨fun _ hno => ?_, rfl, hrel⟩
    exfalso
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact hasExt_relocs_nonempty_absurd hAny hsz hl hno

/-- Closed-module (`loopAlign = true`, `lm.relocs = []`) assembly identity of `lowerDirectives`:
exposes `DirsNopPadded dirs dirsAligned` and the `assembleX64With` witness for the aligned `.text`
bytes (refined to `XedKrakenDecodeRel` in `ElfLowerSound.lowerDirectives_closed_sound_aligned`). -/
public theorem lowerDirectives_aligned_assemble (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList _
  split at h; · contradiction
  rename_i rres _
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign; simp at hnoAlign
    · split at h; · contradiction
      rename_i dirsAligned hins
      split at h; · contradiction
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hpad := insertAlignPads_dirsNopPadded _ _ _ _ _ _ _ hins
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      exact ⟨{ shortBranches, alignLoopHeaders := false }, _, hpad, heq ▸ ha⟩
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact False.elim (hasExt_relocs_nonempty_absurd hAny hsz hl hno)

/-- ELF64 input well-formedness for `toElf64Input lm exportSyms?`: targets `EM_X86_64`,
sets `.text` alignment (`32` when `loopAlign = true`, else `16`), and guarantees every
relocation lies strictly within `.text` over a 4-byte zero placeholder slot. -/
public theorem toElf64Input_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .x86_64 ∧ inp.text = lm.bytes ∧
    inp.textAlign = (if loopAlign then 32 else 16) ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      (inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64Input, mkElf64Input]
  exact ⟨rfl, rfl, by simp [hs.2.1], hs.2.2⟩

/-- Every defined symbol in `toElf64Input lm exportSyms?` is marked `STT_FUNC` (`isFunc = true`). -/
public theorem toElf64Input_syms_func (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) :
    ∀ s ∈ (toElf64Input lm exportSyms?).syms, s.isDefined = true → s.isFunc = true := by
  intro s hs hdef
  dsimp only [toElf64Input, mkElf64Input] at hs
  rcases List.mem_append.mp hs with hMem | hMem
  · clear hdef; dsimp only [collectDefinedSyms] at hMem
    suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
        s ∈ computeDefinedSymsAux lm.bytes.size isH ls → s.isFunc = true from
      hAux _ _ hMem
    intro isH ls hM
    induction ls with
    | nil => cases hM
    | cons lbl rest ih =>
      simp only [computeDefinedSymsAux, List.mem_cons] at hM
      rcases hM with rfl | hR; · rfl
      · exact ih hR
  · exfalso
    suffices hAux : ∀ (seen : Std.HashSet String) (acc : List ElfSymDef)
        (rs : List ElfReloc), (∀ a ∈ acc, a.isDefined = false) →
        s ∈ collectExternSymsAux seen acc rs → s.isDefined = false by
      have hf := hAux _ _ _ (fun _ h0 => by cases h0) hMem
      rw [hdef] at hf; cases hf
    intro seen acc rs hacc hM
    induction rs generalizing seen acc with
    | nil => exact hacc s (List.mem_reverse.mp hM)
    | cons r rest ih =>
      simp only [collectExternSymsAux] at hM
      split at hM
      · exact ih seen acc hacc hM
      · exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM

/-! ## Non-Relaxable Trampoline Jump Pinning Theorems (`<= std3`, Pitfall 3) -/

private theorem array_getD_setBang_true (a : Array Bool) (j idx : Nat)
    (h : a.getD idx false = true) : (a.set! j true).getD idx false = true := by
  simp only [Array.getD, Array.set!] at h ⊢
  split at h
  · rename_i hlt
    have hlt' : idx < (a.setIfInBounds j true).size := by simp [hlt]
    simp only [hlt', ↓reduceDIte]
    change (a.setIfInBounds j true)[idx]'hlt' = true
    rw [Array.getElem_setIfInBounds]
    split
    · rfl
    · exact h
  · cases h

private theorem applyBranchNearUpdates_mono (branchItemIdxs : Array Nat)
    (finalBrNear : Array Bool) :
    ∀ (k : Nat) (outNear : Array Bool) (idx : Nat),
      outNear.getD idx false = true →
      (applyBranchNearUpdates branchItemIdxs finalBrNear k outNear).getD idx false = true
  | 0, _, _, h => h
  | k + 1, outNear, idx, h => by
    simp only [applyBranchNearUpdates]
    have ih := applyBranchNearUpdates_mono branchItemIdxs finalBrNear k outNear idx h
    split
    · exact array_getD_setBang_true _ _ idx ih
    · exact ih

/-- `relaxLoop` is monotone on `initNear`: every branch index pinned near (`initNear[idx] = true`)
remains near in `outNear` and gets `shortBranches[brIdx] = false`. -/
public theorem relaxLoop_pinned {fuel : Nat} {loopAlign : Bool}
    {loopHdrs : Std.HashSet String} {items : Array LowerAsmItem} {initNear : Array Bool}
    {smallHdrs : Std.HashSet String} {outNear shortBranches : Array Bool}
    {labelsMap : Std.HashMap String Nat} {codeEnd : Nat}
    (h : relaxLoop fuel loopAlign loopHdrs items initNear smallHdrs =
      .ok (outNear, shortBranches, labelsMap, codeEnd)) :
    (∀ idx, initNear.getD idx false = true → outNear.getD idx false = true) ∧
    shortBranches = (collectBranchItemIdxs items).map fun idx => !(outNear.getD idx true) := by
  unfold relaxLoop at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  rename_i res _
  rcases res with ⟨labelNames, branchItemIdxs, finalBrNear, finalLabelPcs, codeEnd'⟩
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨fun idx hidx => applyBranchNearUpdates_mono branchItemIdxs finalBrNear _ initNear idx hidx,
    rfl⟩

private theorem buildItemsAux_map_acc (isExtSym : String → Bool) :
    ∀ (ds : List Directive) (acc : List LowerAsmItem),
      buildItemsAux isExtSym acc ds =
        (buildItemsAux isExtSym [] ds).map (acc.reverse ++ ·)
  | [], acc => by simp [buildItemsAux, Except.map]
  | d :: rest, acc => by
    simp only [buildItemsAux, bind, Except.bind]
    cases hd : directiveToItem isExtSym d with
    | error e => rfl
    | ok it =>
      dsimp only
      rw [buildItemsAux_map_acc isExtSym rest (it :: acc),
        buildItemsAux_map_acc isExtSym rest [it]]
      cases buildItemsAux isExtSym [] rest <;> simp [Except.map, List.append_assoc]

public theorem buildItemsAux_cons_inv {isExtSym : String → Bool} {d : Directive}
    {rest : List Directive} {its : List LowerAsmItem}
    (h : buildItemsAux isExtSym [] (d :: rest) = .ok its) :
    ∃ it its', directiveToItem isExtSym d = .ok it ∧
      buildItemsAux isExtSym [] rest = .ok its' ∧ its = it :: its' := by
  simp only [buildItemsAux, bind, Except.bind] at h
  cases hd : directiveToItem isExtSym d with
  | error e => rw [hd] at h; cases h
  | ok it =>
    rw [hd] at h; dsimp only at h
    rw [buildItemsAux_map_acc isExtSym rest [it]] at h
    cases hr : buildItemsAux isExtSym [] rest with
    | error e => rw [hr] at h; cases h
    | ok its' =>
      rw [hr] at h
      simp only [Except.map, Except.ok.injEq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append] at h
      exact ⟨it, its', rfl, rfl, h.symm⟩

private def dirIsRelBranch : Directive → Bool
  | .instr ins => (isRelBranchInstr ins).isSome
  | _ => false

private theorem isPinnedTableJmp_isRelBranch {d : Directive} {next : Option Directive}
    (hpin : isPinnedTableJmp d next = true) : dirIsRelBranch d = true := by
  cases d with
  | instr ins =>
    cases ins with
    | regular a o op =>
      cases a with
      | W64 =>
        cases o with
        | W64 =>
          cases op with
          | jmp tgt =>
            cases tgt with
            | rel c =>
              simp only [dirIsRelBranch, isRelBranchInstr]
              cases extractRelLabel? c with
              | none => rfl
              | some l => by_cases hl : l.isEmpty <;> simp [hl]
            | _ => cases hpin
          | _ => cases hpin
        | _ => cases hpin
      | _ => cases hpin
    | avx _ _ _ => cases hpin
  | _ => cases hpin

private theorem directiveToItem_isRelBranchItem {isExtSym : String → Bool} {d : Directive}
    {it : LowerAsmItem} (h : directiveToItem isExtSym d = .ok it) :
    it.isRelBranchItem = dirIsRelBranch d := by
  cases d with
  | label _ =>
    simp only [directiveToItem, Except.ok.injEq] at h; subst h; rfl
  | byteArray _ =>
    simp only [directiveToItem, Except.ok.injEq] at h; subst h; rfl
  | word n e =>
    simp only [directiveToItem] at h
    cases hew : evalWordBytesX64 n e <;> simp [hew] at h
    subst h; rfl
  | align _ _ | nop _ | nops _ => simp only [directiveToItem] at h; cases h
  | instr ins =>
    simp only [directiveToItem] at h
    simp only [dirIsRelBranch]
    cases hbr : isRelBranchInstr ins with
    | some br =>
      rcases br with ⟨isJcc, cc, res⟩
      rw [hbr] at h; dsimp only [bind, Except.bind] at h
      cases res with
      | error _ => simp at h
      | ok tgt =>
        cases tgt <;> simp only [Except.ok.injEq] at h <;> subst h <;> rfl
    | none =>
      rw [hbr] at h; dsimp only at h
      cases hrc : isRelCallInstr ins with
      | some res =>
        rw [hrc] at h; dsimp only [bind, Except.bind] at h
        cases res with
        | error _ => simp at h
        | ok tgt =>
          cases tgt <;> simp only [Except.ok.injEq] at h <;> subst h <;> rfl
      | none =>
        rw [hrc] at h; dsimp only [bind, Except.bind] at h
        cases hrip : ripAddrOfInstr? ins with
        | none =>
          rw [hrip] at h; dsimp only at h
          cases hpk : encodeNonBranchPacket
              (fun _ _ => .error "ElfLower: unexpected RIP-relative address in instruction")
              ins with
          | error _ => rw [hpk] at h; cases h
          | ok pkt =>
            rw [hpk] at h; simp only [Except.ok.injEq] at h; subst h; rfl
        | some a =>
          rw [hrip] at h; dsimp only at h
          cases hrl : extractRelLabel? a.disp with
          | none =>
            rw [hrl] at h; dsimp only at h
            cases hpk : encodeNonBranchPacket (fun _ _ => .ok 0#32) ins with
            | error _ => rw [hpk] at h; cases h
            | ok pkt =>
              rw [hpk] at h; dsimp only at h
              cases hmod : pkt.modrm? with
              | none => rw [hmod] at h; cases h
              | some p =>
                rcases p with ⟨r3, rm⟩
                cases rm with
                | reg _ => rw [hmod] at h; cases h
                | mem ma =>
                  cases ma with
                  | baseDisp _ _ | sib _ _ _ _ | idxOnly _ _ _ => rw [hmod] at h; cases h
                  | ripRel _ =>
                    rw [hmod] at h; simp only [Except.ok.injEq] at h; subst h; rfl
          | some sym =>
            rw [hrl] at h; dsimp only at h
            by_cases hem : sym.isEmpty = true
            · simp [hem] at h
            · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
              cases hpk : encodeNonBranchPacket (resRipZeroFor sym) ins with
              | error _ => rw [hpk] at h; cases h
              | ok pkt =>
                rw [hpk] at h; dsimp only at h
                cases hmod : pkt.modrm? with
                | none => rw [hmod] at h; cases h
                | some p =>
                  rcases p with ⟨r3, rm⟩
                  cases rm with
                  | reg _ => rw [hmod] at h; cases h
                  | mem ma =>
                    cases ma with
                    | baseDisp _ _ | sib _ _ _ _ | idxOnly _ _ _ => rw [hmod] at h; cases h
                    | ripRel _ =>
                      rw [hmod] at h; simp only [Except.ok.injEq] at h; subst h; rfl

private theorem collectBranchItemIdxsList_getElem? (isExtSym : String → Bool) :
    ∀ (k : Nat) (ds : List Directive) (its : List LowerAsmItem),
      buildItemsAux isExtSym [] ds = .ok its →
      ∀ (i : Nat) (hi : i < ds.length),
        dirIsRelBranch ds[i] = true →
        (collectBranchItemIdxsList k its)[countRelBranchesBefore ds i]? = some (k + i)
  | _, [], _, _, _, hi, _ => by simp at hi
  | k, d :: rest, its, hbuild, i, hi, hbr => by
    obtain ⟨it, its', hit, hrest, rfl⟩ := buildItemsAux_cons_inv hbuild
    have his := directiveToItem_isRelBranchItem hit
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hbr
      rw [hbr] at his
      simp [collectBranchItemIdxsList, his, countRelBranchesBefore]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hbr' : dirIsRelBranch rest[i'] = true := hbr
      have ih := collectBranchItemIdxsList_getElem? isExtSym (k + 1) rest its' hrest i' hi' hbr'
      have hcnt : countRelBranchesBefore (d :: rest) (i' + 1) =
          (if it.isRelBranchItem then 1 else 0) + countRelBranchesBefore rest i' := by
        rw [his]
        cases d with
        | instr ins => rfl
        | _ => simp [dirIsRelBranch, countRelBranchesBefore]
      rw [hcnt, show k + (i' + 1) = (k + 1) + i' by omega]
      cases hb : it.isRelBranchItem
      · simp only [collectBranchItemIdxsList, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih
      · simp only [collectBranchItemIdxsList, hb, ↓reduceIte]
        rw [show 1 + countRelBranchesBefore rest i' = countRelBranchesBefore rest i' + 1 by omega,
          List.getElem?_cons_succ]
        exact ih

private theorem computeInitNearList_pinned (isExtSym : String → Bool) :
    ∀ (ds : List Directive) (its : List LowerAsmItem),
      buildItemsAux isExtSym [] ds = .ok its →
      ∀ (i : Nat) (hi : i < ds.length),
        isPinnedTableJmp ds[i] ds[i + 1]? = true →
        (computeInitNearList ds its)[i]? = some true
  | [], _, _, _, hi, _ => by simp at hi
  | d :: rest, its, hbuild, i, hi, hpin => by
    obtain ⟨it, its', hit, hrest, rfl⟩ := buildItemsAux_cons_inv hbuild
    cases i with
    | zero =>
      have hhead : (d :: rest)[1]? = rest.head? := by
        cases rest <;> rfl
      rw [List.getElem_cons_zero, hhead] at hpin
      have his := directiveToItem_isRelBranchItem hit
      have hbr := isPinnedTableJmp_isRelBranch hpin
      rw [hbr] at his
      simp only [computeInitNearList, hpin, List.getElem?_cons_zero, Option.some.injEq]
      cases it <;> simp [LowerAsmItem.isRelBranchItem] at his ⊢
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hpin' : isPinnedTableJmp rest[i'] rest[i' + 1]? = true := hpin
      simpa [computeInitNearList] using
        computeInitNearList_pinned isExtSym rest its' hrest i' hi' hpin'

private theorem shortBranches_pinned_of_relaxLoop {isExtSym : String → Bool} {fuel : Nat}
    {loopAlign : Bool} {loopHdrs smallHdrs : Std.HashSet String}
    {dirs : List Directive} {itemsList : List LowerAsmItem}
    {isNear shortBranches : Array Bool} {labelsMap : Std.HashMap String Nat} {codeEnd : Nat}
    (hbuild : buildItemsAux isExtSym [] dirs = .ok itemsList)
    (hrel : relaxLoop fuel loopAlign loopHdrs itemsList.toArray (computeInitNear dirs itemsList)
      smallHdrs = .ok (isNear, shortBranches, labelsMap, codeEnd)) :
    ∀ (i : Nat) (hi : i < dirs.length),
      isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
      ({ shortBranches, alignLoopHeaders := false } : RelaxChoices).isShortBranch
        (countRelBranchesBefore dirs i) = false := by
  obtain ⟨hmono, hsb⟩ := relaxLoop_pinned hrel
  intro i hi hpin
  have hbr := isPinnedTableJmp_isRelBranch hpin
  have hinit_get : (computeInitNear dirs itemsList)[i]? = some true := by
    simpa [computeInitNear] using
      computeInitNearList_pinned isExtSym dirs itemsList hbuild i hi hpin
  have hinit_d : (computeInitNear dirs itemsList).getD i false = true := by
    simp only [Array.getD]
    have ⟨hlt, hv⟩ := Array.getElem?_eq_some_iff.mp hinit_get
    simp [hlt]
    exact hv
  have hout_d : isNear.getD i false = true := hmono i hinit_d
  have hout_t : isNear.getD i true = true := by
    simp only [Array.getD] at hout_d ⊢
    split at hout_d
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
      exact hout_d
    · cases hout_d
  have hidx_get : (collectBranchItemIdxs itemsList.toArray)[countRelBranchesBefore dirs i]? =
      some i := by
    simpa [collectBranchItemIdxs] using
      collectBranchItemIdxsList_getElem? isExtSym 0 dirs itemsList hbuild i hi hbr
  have ⟨hlt_c, hv_c⟩ := Array.getElem?_eq_some_iff.mp hidx_get
  simp only [RelaxChoices.isShortBranch, hsb, Array.getD, Array.size_map, hlt_c, ↓reduceDIte]
  change ((collectBranchItemIdxs itemsList.toArray).map fun idx => !isNear.getD idx true)[
    countRelBranchesBefore dirs i]'(by rw [Array.size_map]; exact hlt_c) = false
  rw [Array.getElem_map, hv_c, hout_t]
  rfl

/-- Pinned-table upgrade of `lowerDirectives_sound` (`loopAlign = false`, `lm.relocs = []`):
witnesses an `rc : RelaxChoices` that BOTH assembles `lm.bytes` AND keeps every trampoline
`[jmp rel32 f; nop 3]` slot pinned near
(`rc.isShortBranch (countRelBranchesBefore dirs i) = false`). -/
public theorem lowerDirectives_pinned_sound (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      ∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (countRelBranchesBefore dirs i) = false := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList hbuild
  split at h; · contradiction
  rename_i rres hrel
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · split at h; · contradiction
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      exact ⟨{ shortBranches, alignLoopHeaders := false }, heq ▸ ha,
        shortBranches_pinned_of_relaxLoop hbuild hrel⟩
    · rename_i hAlign; simp at hAlign
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact False.elim (hasExt_relocs_nonempty_absurd hAny hsz hl hno)

/-- Pinned-table upgrade of `lowerDirectives_aligned_assemble` (`loopAlign = true`,
`lm.relocs = []`): witnesses `rc` and `dirsAligned` with every trampoline slot in `dirs` pinned
near. -/
public theorem lowerDirectives_aligned_pinned_assemble (globals : List String)
    (dirs : List Directive) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      ∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (countRelBranchesBefore dirs i) = false := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList hbuild
  split at h; · contradiction
  rename_i rres hrel
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign; simp at hnoAlign
    · split at h; · contradiction
      rename_i dirsAligned hins
      split at h; · contradiction
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      simp only [Except.ok.injEq] at h
      subst h
      have hpad := insertAlignPads_dirsNopPadded _ _ _ _ _ _ _ hins
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      exact ⟨{ shortBranches, alignLoopHeaders := false }, _, hpad, heq ▸ ha,
        shortBranches_pinned_of_relaxLoop hbuild hrel⟩
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    exact False.elim (hasExt_relocs_nonempty_absurd hAny hsz hl hno)

/-! ## `.rodata` Input Well-Formedness & Full Lowering Decomposition (`P1-10`, `P1-11`) -/

private theorem hashSet_contains_foldl_names_x64 (ns : List String) (s0 : Std.HashSet String)
    (nm : String) (h : s0.contains nm = true ∨ nm ∈ ns) :
    (ns.foldl (fun s x => s.insert x) s0).contains nm = true := by
  induction ns generalizing s0 with
  | nil => rcases h with h0 | hm; exact h0; cases hm
  | cons x rest ih =>
    apply ih
    rcases h with h0 | hm
    · exact Or.inl (by simp [Std.HashSet.contains_insert, h0])
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl (by simp [Std.HashSet.contains_insert])
      · exact Or.inr hrest

private theorem collectExternSymsAux_not_mem_seen_x64 (seen : Std.HashSet String)
    (acc : List ElfSymDef) (rs : List ElfReloc) (nm : String)
    (hseen : seen.contains nm = true) (hacc : ∀ a ∈ acc, a.name ≠ nm) :
    ∀ s ∈ collectExternSymsAux seen acc rs, s.name ≠ nm := by
  induction rs generalizing seen acc with
  | nil => intro s hs; exact hacc s (List.mem_reverse.mp hs)
  | cons r rest ih =>
    intro s hs
    change s ∈ (if seen.contains r.sym then collectExternSymsAux seen acc rest
      else collectExternSymsAux (seen.insert r.sym)
        ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc) rest) at hs
    cases hct : seen.contains r.sym
    · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hs
      have hne : r.sym ≠ nm := by
        intro heq; subst heq; rw [hseen] at hct; cases hct
      exact ih (seen.insert r.sym)
        ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc)
        (by simp [Std.HashSet.contains_insert, hseen])
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hne
          · exact hacc a ha') s hs
    · simp only [hct, ↓reduceIte] at hs
      exact ih seen acc hseen hacc s hs

/-- ELF64 `.rodata` input well-formedness for `toElf64InputRo lm packed exportSyms?` (`P1-10`,
`P2-7`): sets `.text` alignment (`32` when `loopAlign = true`, else `16`, both powers of 2 `≤ 64`),
guarantees every relocation lies strictly within `.text` over a 4-byte zero placeholder slot, and
preserves every `.rodata` definition (including 0-byte definitions) as a defined `STT_OBJECT` in
`.rodata` (never dropped into spurious `SHN_UNDEF`). -/
public theorem toElf64InputRo_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (packed : LeanQbe.T.PackedRodata)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64InputRo lm packed exportSyms?
    inp.mach = .x86_64 ∧ inp.text = lm.bytes ∧
    inp.textAlign = (if loopAlign then 32 else 16) ∧
    (isPow2Nat inp.textAlign = true ∧ inp.textAlign ≤ 64) ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      (inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) ∧
    inp.rodata =
      (if !packed.entries.isEmpty && packed.bytes.isEmpty
       then ByteArray.mk #[0] else packed.bytes) ∧
    inp.rodataAlign = packed.maxAlign ∧
    (∀ e ∈ packed.entries,
      (∃ s ∈ inp.syms,
        s.name = e.name ∧ s.textOff = e.offset ∧ s.size = e.size ∧
        s.isGlobal = e.isGlobal ∧ s.isDefined = true ∧ s.isFunc = false ∧ s.inRodata = true) ∧
      (∀ s ∈ inp.syms, s.name = e.name → s.isDefined = true)) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64InputRo, mkElf64InputWithRodata]
  have hloop : lm.loopAlign = loopAlign := hs.2.1
  refine ⟨rfl, rfl, by simp [hloop],
    by cases loopAlign <;> simp [hloop] <;> decide,
    hs.2.2, rfl, rfl, ?_⟩
  intro e he
  let defFnSyms := collectDefinedSyms lm.labels lm.bytes.size exportSyms?
  let roSyms : List ElfSymDef := packed.entries.map fun e =>
    { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
      size := e.size, isFunc := false, isHidden := false, inRodata := true }
  let sE : ElfSymDef :=
    { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
      size := e.size, isFunc := false, isHidden := false, inRodata := true }
  have hsE_ro : sE ∈ roSyms := List.mem_map.mpr ⟨e, he, rfl⟩
  have hsE_def : sE ∈ defFnSyms ++ roSyms := List.mem_append_right _ hsE_ro
  have hnmIn : e.name ∈ (defFnSyms ++ roSyms).map (·.name) :=
    List.mem_map.mpr ⟨sE, hsE_def, rfl⟩
  refine ⟨⟨sE, List.mem_append_left _ hsE_def, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro s hsMem hnm
  rcases List.mem_append.mp hsMem with hDef | hExt
  · rcases List.mem_append.mp hDef with hFn | hRo
    · dsimp only [defFnSyms, collectDefinedSyms] at hFn
      suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
          s ∈ computeDefinedSymsAux lm.bytes.size isH ls → s.isDefined = true from
        hAux _ _ hFn
      intro isH ls hM
      induction ls with
      | nil => cases hM
      | cons _ _ ih =>
        rcases List.mem_cons.mp hM with rfl | hrest
        · rfl
        · exact ih hrest
    · obtain ⟨e', _, rfl⟩ := List.mem_map.mp hRo
      rfl
  · exfalso
    dsimp only [collectExternSyms] at hExt
    have hseen := hashSet_contains_foldl_names_x64 _ {} e.name (Or.inr hnmIn)
    exact collectExternSymsAux_not_mem_seen_x64 _ [] lm.relocs e.name hseen
      (fun _ hm => nomatch hm) s hExt hnm

/-- Label names defined by `.label _` directives in `dirs`, in stream order. -/
@[expose] public def dirDefinedLabels : List Directive → List String
  | [] => []
  | .label l :: rest => l :: dirDefinedLabels rest
  | _ :: rest => dirDefinedLabels rest

private theorem scanDefinedLabelsAux_nodup :
    ∀ (dirs : List Directive) (seen out : Std.HashSet String),
      scanDefinedLabelsAux seen dirs = .ok out →
      (dirDefinedLabels dirs).Nodup ∧
      (∀ l ∈ dirDefinedLabels dirs, seen.contains l = false)
  | [], _, _, _ => ⟨List.nodup_nil, fun _ hm => nomatch hm⟩
  | .label l :: rest, seen, out, h => by
    unfold scanDefinedLabelsAux at h
    by_cases hem : l.isEmpty = true
    · simp [hem] at h
    · by_cases hdup : seen.contains l = true
      · simp [hem, hdup] at h
      · simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hnd, hnot⟩ := scanDefinedLabelsAux_nodup rest (seen.insert l) out h
        have hnotIn : l ∉ dirDefinedLabels rest := by
          intro hmem
          have hf := hnot l hmem
          simp [Std.HashSet.contains_insert] at hf
        refine ⟨by simpa [dirDefinedLabels] using List.nodup_cons.mpr ⟨hnotIn, hnd⟩,
          fun x hx => ?_⟩
        simp only [dirDefinedLabels, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Bool.eq_false_iff.mpr hdup
        · have hf := hnot x hx'
          by_cases hcx : seen.contains x = true
          · simp [Std.HashSet.contains_insert, hcx] at hf
          · exact Bool.eq_false_iff.mpr hcx
  | .byteArray _ :: rest, seen, out, h | .word _ _ :: rest, seen, out, h
  | .instr _ :: rest, seen, out, h | .align _ _ :: rest, seen, out, h
  | .nop _ :: rest, seen, out, h | .nops _ :: rest, seen, out, h => by
    unfold scanDefinedLabelsAux at h
    exact scanDefinedLabelsAux_nodup rest seen out h

public theorem scanDefinedLabels_nodup {dirs : List Directive} {out : Std.HashSet String}
    (h : scanDefinedLabels dirs = .ok out) : (dirDefinedLabels dirs).Nodup :=
  (scanDefinedLabelsAux_nodup dirs {} out h).1

/-- Complete case decomposition of `lowerDirectives` for `ElfLowerSound`: exposes either the
closed-module (`loopAlign = false` / `true`) `pass1Layout` + `assembleX64With` +
`collectLabelsFromDirs` witnesses or the relocated-module `buildItemsAux` + `lowerItemsAux`
witness with `definedLabels.Nodup`. -/
public theorem lowerDirectives_cases (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    (loopAlign = false ∧ lm.relocs = [] ∧ lm.loopAlign = false ∧
      ∃ (rc : RelaxChoices) (lbls : Std.HashMap String Nat) (totalSz : Nat)
        (isGlobal : String → Bool),
        pass1Layout rc dirs = .ok (lbls, totalSz) ∧
        assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
        collectLabelsFromDirs isGlobal lbls dirs = .ok lm.labels) ∨
    (loopAlign = true ∧ lm.relocs = [] ∧ lm.loopAlign = true ∧
      ∃ (rc : RelaxChoices) (dirsAligned : List Directive)
        (lbls : Std.HashMap String Nat) (totalSz : Nat) (isGlobal : String → Bool),
        DirsNopPadded dirs dirsAligned ∧
        pass1Layout rc dirsAligned = .ok (lbls, totalSz) ∧
        assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
        collectLabelsFromDirs isGlobal lbls dirsAligned = .ok lm.labels) ∨
    (lm.loopAlign = loopAlign ∧ lm.relocs ≠ [] ∧
      ∃ (isExtSym : String → Bool) (itemsList : List LowerAsmItem) (isNear : Array Bool)
        (isLoopHdr isGlobal isSmallInner : String → Bool)
        (labelsMap : Std.HashMap String Nat) (codeEnd : Nat),
        (dirDefinedLabels dirs).Nodup ∧
        buildItemsAux isExtSym [] dirs = .ok itemsList ∧
        isNear.size = itemsList.length ∧
        lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd
          (ByteArray.emptyWithCapacity codeEnd) [] [] (itemsList.zip isNear.toList) isSmallInner =
          .ok (lm.bytes, lm.labels, lm.relocs)) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · contradiction
  rename_i defLbls hscan
  split at h; · contradiction
  split at h; · contradiction
  rename_i itemsList hbuild
  split at h; · contradiction
  rename_i rres _
  rcases rres with ⟨isNear, shortBranches, labelsMap, codeEnd⟩
  split at h; · contradiction
  rename_i hsz
  split at h
  · split at h
    · rename_i hnoAlign
      split at h; · contradiction
      rename_i p1 hp1
      rcases p1 with ⟨lbls, totalSz⟩
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      rename_i lblsOut hcol
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = false := by cases loopAlign <;> simp at hnoAlign ⊢
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      exact Or.inl ⟨hloop, rfl, rfl, { shortBranches, alignLoopHeaders := false },
        lbls, totalSz, _, hp1, heq ▸ ha, hcol⟩
    · rename_i hAlign
      split at h; · contradiction
      rename_i dirsAligned hins
      split at h; · contradiction
      rename_i p1 hp1
      rcases p1 with ⟨lbls, totalSz⟩
      split at h; · contradiction
      rename_i blob ha
      split at h; · contradiction
      split at h; · contradiction
      rename_i lblsOut hcol
      simp only [Except.ok.injEq] at h
      subst h
      have hloop : loopAlign = true := by cases loopAlign <;> simp at hAlign ⊢
      have hpad := insertAlignPads_dirsNopPadded _ _ _ _ _ _ _ hins
      have heq : CodeBlob.mkChecked .x86_64 blob.bytes = blob :=
        (assembleX64With_mkChecked ha).2.2
      exact Or.inr (Or.inl ⟨hloop, rfl, rfl, { shortBranches, alignLoopHeaders := false },
        dirsAligned, lbls, totalSz, _, hpad, hp1, heq ▸ ha, hcol⟩)
  · rename_i hfast
    split at h; · contradiction
    rename_i lres hl
    rcases lres with ⟨bytes, lbls, rels⟩
    simp only [Except.ok.injEq] at h
    subst h
    have hAny : itemsList.any LowerAsmItem.isExtReloc = true := by
      cases ha : itemsList.any LowerAsmItem.isExtReloc <;> simp [ha] at hfast ⊢
    have hne : rels ≠ [] := fun hno => hasExt_relocs_nonempty_absurd hAny hsz hl hno
    have hszEq : isNear.size = itemsList.length := by
      simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hsz
    exact Or.inr (Or.inr ⟨rfl, hne, _, itemsList, isNear, _, _, _, labelsMap, codeEnd,
      scanDefinedLabels_nodup hscan, hbuild, hszEq, hl⟩)

private theorem option_regOrRip_beq_rip {o : Option RegOrRip}
    (h : (o == some .rip) = true) : o = some .rip := by
  cases o with
  | none => cases h
  | some r => cases r with | reg _ => cases h | rip => rfl

private theorem ripAddrOfRm_base_rip {w : Width} {rm : RegOrMem w} {a : AddrExpr}
    (h : ripAddrOfRm rm = some a) : a.base = some .rip := by
  cases rm with
  | reg _ => cases h
  | mem a0 =>
    simp only [ripAddrOfRm] at h
    by_cases hb : (a0.base == some .rip) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact option_regOrRip_beq_rip hb
    · simp [hb] at h

private theorem ripAddrOfOpd_base_rip {w : Width} {opd : Operand w} {a : AddrExpr}
    (h : ripAddrOfOpd opd = some a) : a.base = some .rip := by
  cases opd with
  | imm _ => cases h
  | regOrMem rm => exact ripAddrOfRm_base_rip h

private theorem ripAddrOfAvxRm_base_rip {w : AvxWidth} {rm : AvxRegOrMem w} {a : AddrExpr}
    (h : ripAddrOfAvxRm rm = some a) : a.base = some .rip := by
  cases rm with
  | avx _ => cases h
  | mem a0 =>
    simp only [ripAddrOfAvxRm] at h
    by_cases hb : (a0.base == some .rip) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact option_regOrRip_beq_rip hb
    · simp [hb] at h

private theorem orElse_some_elim {α : Type} {x y : Option α} {a : α}
    (h : (x <|> y) = some a) : x = some a ∨ y = some a := by
  cases x with
  | none => exact Or.inr h
  | some b => exact Or.inl h

public theorem ripAddrOfInstr?_base_rip {ins : Instr} {a : AddrExpr}
    (h : ripAddrOfInstr? ins = some a) : a.base = some .rip := by
  cases ins with
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => cases h
    | W64 =>
      dsimp only [ripAddrOfInstr?] at h
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s
      | mov d s | test d s =>
        rcases orElse_some_elim h with h1 | h2
        · exact ripAddrOfRm_base_rip h1
        · exact ripAddrOfOpd_base_rip h2
      | imul opt r s =>
        cases opt with
        | some _ => cases h
        | none =>
          cases r with
          | mem _ => cases h
          | reg _ => exact ripAddrOfOpd_base_rip h
      | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d
      | rol d _ | ror d _ | shl d _ | shr d _ | sar d _ | shld d _ _ | shrd d _ _
      | shlx _ d _ | sarx _ d _ | shrx _ d _ | popcnt _ d | tzcnt _ d | lzcnt _ d
      | adcx _ d | adox _ d | setcc _ d | cmovcc _ _ d | rorx _ d _ | mulx _ _ d
      | movsx _ d | movzx _ d => exact ripAddrOfRm_base_rip h
      | lea _ a0 | prefetch _ a0 =>
        by_cases hb : (a0.base == some .rip) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h
          subst h; exact option_regOrRip_beq_rip hb
        · simp [hb] at h
      | jmp tgt | call tgt =>
        cases tgt with
        | mem a0 =>
          by_cases hb : (a0.base == some .rip) = true
          · simp only [hb, ↓reduceIte, Option.some.injEq] at h
            subst h; exact option_regOrRip_beq_rip hb
          · simp [hb] at h
        | _ => cases h
      | _ => cases h
  | avx aw w op =>
    cases aw with
    | W8 | W16 | W32 => cases h
    | W64 =>
      dsimp only [ripAddrOfInstr?] at h
      cases op with
      | movups d s | vmovups d s | movaps d s | vmovaps d s | vmovdqa d s
      | subps d s | addps d s | movdqu d s | movdqa d s | padd _ d s | pcmpeq _ d s
      | pshufb d s | pand d s | pandn d s | por d s | pxor d s | punpckl _ d s | punpckh _ d s
      | pshufd d s _ | palignr d s _ | pblendw d s _ | pclmulqdq d s _ | vmovdqu d s
      | sha256rnds2 d s | sha256msg1 d s | sha256msg2 d s
      | vmovdqu32 d s | vmovdqa32 d s | vpror _ d s _ | vmovupd d s =>
        rcases orElse_some_elim h with h1 | h2
        · exact ripAddrOfAvxRm_base_rip h1
        · exact ripAddrOfAvxRm_base_rip h2
      | psll _ d sc | psrl _ d sc =>
        rcases orElse_some_elim h with h1 | h2
        · exact ripAddrOfAvxRm_base_rip h1
        · cases sc with
          | regOrMem rm => exact ripAddrOfAvxRm_base_rip h2
          | imm8 _ => cases h2
      | vpsll _ d s sc | vpsrl _ d s sc =>
        rcases orElse_some_elim h with h1 | h23
        · exact ripAddrOfAvxRm_base_rip h1
        · rcases orElse_some_elim h23 with h2 | h3
          · exact ripAddrOfAvxRm_base_rip h2
          · cases sc with
            | regOrMem rm => exact ripAddrOfAvxRm_base_rip h3
            | imm8 _ => cases h3
      | movToAvx _ _ s | vmovIn _ _ s | vcvtsi2sd _ _ _ s => exact ripAddrOfRm_base_rip h
      | movFromAvx _ d _ | vmovOut _ d _ => exact ripAddrOfRm_base_rip h
      | vpadd _ d s1 s2 | vpcmpeq _ d s1 s2 | vperm _ d s1 s2 | vpternlog _ d s1 s2 _
      | vpshufb d s1 s2 | vshufps d s1 s2 _ | vpermi2 _ d s1 s2 | vinserti64x4 d s1 s2 _
      | vpand d s1 s2 | vpandn d s1 s2 | vpor d s1 s2 | vpxor d s1 s2
      | vpunpckl _ d s1 s2 | vpunpckh _ d s1 s2 | vperm2i128 d s1 s2 _
      | vpclmulqdq d s1 s2 _ =>
        rcases orElse_some_elim h with h1 | h23
        · exact ripAddrOfAvxRm_base_rip h1
        · rcases orElse_some_elim h23 with h2 | h3
          · exact ripAddrOfAvxRm_base_rip h2
          · exact ripAddrOfAvxRm_base_rip h3
      | vaddsd _ _ s | vsubsd _ _ s | vmulsd _ _ s | vdivsd _ _ s | vsqrtsd _ _ s
      | vfmadd231sd _ _ s | vucomisd _ s | vcvttsd2si _ _ s
      | vaddpd _ _ s | vsubpd _ _ s | vmulpd _ _ s | vfmadd231pd _ _ s
      | vbroadcastsd _ s | vcvtps2pd _ s | vunpcklpd _ _ s | vunpckhpd _ _ s | vinsertf128 _ _ s _
      | vpandq _ _ s | vpxorq _ _ s | vinsertf64x4 _ _ s _ => exact ripAddrOfAvxRm_base_rip h
      | vextractf128 d _ _ | vextractf64x4 d _ _ => exact ripAddrOfAvxRm_base_rip h
      | vmovq _ _ | vzeroupper => cases h

end LeanQbe.T.Amd64.AsmV2