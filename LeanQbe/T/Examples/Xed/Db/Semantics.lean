/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types
public import LeanQbe.T.Examples.Xed.Db.Lower
public import LeanQbe.T.Examples.Xed.Db.DisjointSig

/-!
# Intel XED Declarative Decoding Semantics & Determinism (`Db/Semantics.lean`)

Formalizes:
1. Bit-stream & byte-slice framing helpers (`byteBitsMSB`, `matchBitVals`,
   `readByteAt?`, `readUIntLE?`) with constructive `ByteArray` append-tail
   invariance lemmas usable by `A0-XED` (`xed-x64-db-bridge`).
2. Deterministic `ISA()::` spine framing (`evalSpinePrefix`) covering legacy
   prefixes (`0x66`/`0x67`/`0xF0`/`0xF2`/`0xF3`/segments), REX (`0x40..0x4F`),
   VEX2 (`0xC5`), VEX3 (`0xC4`), EVEX (`0x62`), and escape maps (`0F`/`0F38`/`0F3A`).
3. Pattern & NT evaluation (`matchFormAt`, `evalFormOperands`) covering ModRM,
   SIB, displacement (`disp8/16/32/64`), RIP-relative addressing, and immediates.
4. Static well-formedness (`checkDbWfStatic`, NT acyclicity), `XedDb.Wf`,
   relational `XedDb.Decodes`, computable `decodeOne?`, constructive
   `decodes_deterministic`, `decodeOne?_sound`, `decodeOne?_complete`, and
   prefix-free `decodes_append_tail` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Semantics

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower

-- ============================================================================
-- 1. Bit-Level & Byte-Slice Helpers (With Append-Tail Invariance)
-- ============================================================================

/-- Extract the 8 bits of a byte in MSB-first order (bit 7 down to bit 0). -/
@[expose] public def byteBitsMSB (b : UInt8) : List Bool :=
  let n := b.toNat
  [ (n / 128) % 2 == 1
  , (n / 64) % 2 == 1
  , (n / 32) % 2 == 1
  , (n / 16) % 2 == 1
  , (n / 8) % 2 == 1
  , (n / 4) % 2 == 1
  , (n / 2) % 2 == 1
  , n % 2 == 1 ]

/-- Convert an MSB-first bit list to its unsigned `Nat` value. -/
@[expose] public def bitsToNatBE (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => acc * 2 + if b then 1 else 0) 0

/-- Match a `List BitVal` pattern against a concrete MSB-first `List Bool`.
Returns `some val` (the big-endian unsigned value of the matched bits) iff lengths
match and every literal `.b0`/`.b1` agrees with the concrete bit. -/
@[expose] public def matchBitVals (pat : List BitVal) (bits : List Bool) : Option Nat :=
  let rec go (acc : Nat) : List BitVal → List Bool → Option Nat
    | [], [] => some acc
    | .b0 :: ps, false :: bs => go (acc * 2) ps bs
    | .b1 :: ps, true :: bs => go (acc * 2 + 1) ps bs
    | .wild _ :: ps, b :: bs => go (acc * 2 + if b then 1 else 0) ps bs
    | _, _ => none
  go 0 pat bits

/-- Safe indexed byte read from a `ByteArray`. -/
@[expose] public def readByteAt? (bytes : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bytes.size then some (bytes.get off h) else none

/-- Read `n` little-endian bytes starting at `off`, returning `none` if out of bounds. -/
@[expose] public def readUIntLE? (bytes : ByteArray) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | k + 1 =>
    match readByteAt? bytes off, readUIntLE? bytes (off + 1) k with
    | some b, some hi => some (b.toNat + hi * 256)
    | _, _ => none

attribute [local grind =] ByteArray.size_append

@[grind =] public theorem readByteAt?_append_left {bs tail : ByteArray} {off : Nat}
    (hlt : off < bs.size) :
    readByteAt? (bs ++ tail) off = readByteAt? bs off := by
  unfold readByteAt?
  have hlt' : off < (bs ++ tail).size := by grind
  simp only [hlt, hlt', ↓reduceDIte]
  congr 1
  change (bs ++ tail)[off]'hlt' = bs[off]'hlt
  rw [ByteArray.getElem_append_left hlt]

@[grind ->] public theorem readByteAt?_some_lt {bs : ByteArray} {off : Nat} {b : UInt8}
    (h : readByteAt? bs off = some b) : off < bs.size := by
  unfold readByteAt? at h; grind

public theorem readByteAt?_append_of_some {bs tail : ByteArray} {off : Nat} {b : UInt8}
    (h : readByteAt? bs off = some b) :
    readByteAt? (bs ++ tail) off = some b := by
  grind

@[local grind =] private theorem readUIntLE?_append_eq {bs tail : ByteArray} {off n : Nat}
    (h : (readUIntLE? bs off n).isSome) :
    readUIntLE? (bs ++ tail) off n = readUIntLE? bs off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => unfold readUIntLE? at h ⊢; grind

public theorem readUIntLE?_append_of_some {bs tail : ByteArray} {off n v : Nat}
    (h : readUIntLE? bs off n = some v) :
    readUIntLE? (bs ++ tail) off n = some v := by
  grind

/-- Pull `n` bits from `(bytes, off, bitBuf)`, fetching bytes MSB-first as needed. -/
@[expose] public def takeBits (bytes : ByteArray) (off : Nat) (bitBuf : List Bool)
    (n : Nat) : Option (List Bool × Nat × List Bool) :=
  match n with
  | 0 => some ([], off, bitBuf)
  | k + 1 =>
    match bitBuf with
    | b :: rest =>
      match takeBits bytes off rest k with
      | some (tl, off', buf') => some (b :: tl, off', buf')
      | none => none
    | [] =>
      match readByteAt? bytes off with
      | none => none
      | some byte =>
        match byteBitsMSB byte with
        | b :: rest =>
          match takeBits bytes (off + 1) rest k with
          | some (tl, off', buf') => some (b :: tl, off', buf')
          | none => none
        | [] => none

@[local grind =] private theorem takeBits_append_eq {bs tail : ByteArray} {off n : Nat}
    {bitBuf : List Bool} (h : (takeBits bs off bitBuf n).isSome) :
    takeBits (bs ++ tail) off bitBuf n = takeBits bs off bitBuf n := by
  induction n generalizing off bitBuf with
  | zero => rfl
  | succ k ih => unfold takeBits at h ⊢; cases bitBuf <;> grind

public theorem takeBits_append_of_some {bs tail : ByteArray} {off n off' : Nat}
    {bitBuf out buf' : List Bool}
    (h : takeBits bs off bitBuf n = some (out, off', buf')) :
    takeBits (bs ++ tail) off bitBuf n = some (out, off', buf') := by
  grind

-- ============================================================================
-- 2. Declarative `ISA()::` Spine Framing (`evalSpinePrefix`)
-- ============================================================================

/-- Check whether byte `b` is a legacy x86 prefix (returns updated `(env, isPrefix)`). -/
@[expose] public def stepLegacyPrefix (env : FieldEnv) (b : UInt8) : Option FieldEnv :=
  match b.toNat with
  | 0x66 => some ((env.set "OSZ" 1).set "PREFIX66" 1)
  | 0x67 => some ((env.set "ASZ" 1).set "PREFIX67" 1)
  | 0xF0 => some (env.set "LOCK" 1)
  | 0xF2 => some (env.set "REP" 2)
  | 0xF3 => some (env.set "REP" 3)
  | 0x2E => some (env.set "SEG_OVD" 1)
  | 0x3E => some (env.set "SEG_OVD" 2)
  | 0x26 => some (env.set "SEG_OVD" 3)
  | 0x64 => some (env.set "SEG_OVD" 4)
  | 0x65 => some (env.set "SEG_OVD" 5)
  | 0x36 => some (env.set "SEG_OVD" 6)
  | _ => none

/-- Scan up to `fuel` legacy prefixes starting at `off`. -/
@[expose] public def scanLegacyPrefixes (bytes : ByteArray) (off : Nat) (env : FieldEnv) :
    Nat → FieldEnv × Nat
  | 0 => (env, off)
  | fuel + 1 =>
    match readByteAt? bytes off with
    | none => (env, off)
    | some b =>
      match stepLegacyPrefix env b with
      | some env' => scanLegacyPrefixes bytes (off + 1) env' fuel
      | none => (env, off)

/-- Compute effective address size (`EASZ`) and default operand size (`EOSZ`). -/
@[expose] public def setModeSizes (mode : XedMode) (env : FieldEnv) : FieldEnv :=
  let asz := env.get "ASZ"
  let osz := env.get "OSZ"
  let rexw := env.get "REXW"
  let easz :=
    match mode with
    | .long64 => if asz == 1 then 2 else 3
    | .legacy32 => if asz == 1 then 1 else 2
    | .real16 => if asz == 1 then 2 else 1
  let eosz :=
    match mode with
    | .long64 => if rexw == 1 then 3 else if osz == 1 then 1 else 2
    | .legacy32 => if osz == 1 then 1 else 2
    | .real16 => if osz == 1 then 2 else 1
  let smode := mode.toNat
  ((env.set "EASZ" easz).set "EOSZ" eosz).set "SMODE" smode

/-- Map wire VEX/EVEX `pp` bits (`0=NP, 1=66, 2=F3, 3=F2`) to XED `VEX_PREFIX`
(`0=VNP, 1=V66, 2=VF2, 3=VF3`). -/
@[expose] public def decodeVexPp (pp : Nat) : Nat :=
  match pp with
  | 2 => 3
  | 3 => 2
  | v => v

/-- Decode a 2-byte VEX (`0xC5 <p1>`) prefix into `FieldEnv`. -/
@[expose] public def decodeVex2 (mode : XedMode) (env : FieldEnv) (p1 : UInt8) : FieldEnv :=
  let n := p1.toNat
  let rBit := if mode == .long64 then (1 - (n / 128) % 2) else 0
  let vvvvRaw := (n / 8) % 16
  let v3 := (vvvvRaw / 8) % 2
  let v210 := vvvvRaw % 8
  let vl := (n / 4) % 2
  let pp := decodeVexPp (n % 4)
  let e1 := ((((env.set "VEXVALID" 1).set "MAP" 1).set "REXR" rBit).set "REXX" 0).set "REXB" 0
  let e2 := ((((e1.set "REXW" 0).set "VEXDEST3" v3).set "VEXDEST210" v210).set "VL" vl)
  setModeSizes mode (e2.set "VEX_PREFIX" pp)

/-- Decode a 3-byte VEX (`0xC4 <p1> <p2>`) prefix into `FieldEnv`. -/
@[expose] public def decodeVex3 (mode : XedMode) (env : FieldEnv) (p1 p2 : UInt8) : FieldEnv :=
  let n1 := p1.toNat
  let n2 := p2.toNat
  let rBit := if mode == .long64 then (1 - (n1 / 128) % 2) else 0
  let xBit := if mode == .long64 then (1 - (n1 / 64) % 2) else 0
  let bBit := if mode == .long64 then (1 - (n1 / 32) % 2) else 0
  let mapNo := n1 % 32
  let wBit := (n2 / 128) % 2
  let vvvvRaw := (n2 / 8) % 16
  let v3 := (vvvvRaw / 8) % 2
  let v210 := vvvvRaw % 8
  let vl := (n2 / 4) % 2
  let pp := decodeVexPp (n2 % 4)
  let e0 := ((env.set "VEXVALID" 1).set "MAP" mapNo).set "REXR" rBit
  let e1 := (e0.set "REXX" xBit).set "REXB" bBit
  let e2 := ((((e1.set "REXW" wBit).set "VEXDEST3" v3).set "VEXDEST210" v210).set "VL" vl)
  setModeSizes mode (e2.set "VEX_PREFIX" pp)

/-- Decode a 4-byte EVEX (`0x62 <p1> <p2> <p3>`) prefix into `FieldEnv`. -/
@[expose] public def decodeEvex (mode : XedMode) (env : FieldEnv) (p1 p2 p3 : UInt8) : FieldEnv :=
  let n1 := p1.toNat
  let n2 := p2.toNat
  let n3 := p3.toNat
  let rBit := if mode == .long64 then (1 - (n1 / 128) % 2) else 0
  let xBit := if mode == .long64 then (1 - (n1 / 64) % 2) else 0
  let bBit := if mode == .long64 then (1 - (n1 / 32) % 2) else 0
  let r4Bit := if mode == .long64 then (1 - (n1 / 16) % 2) else 0
  let mapNo := n1 % 8
  let wBit := (n2 / 128) % 2
  let vvvvRaw := (n2 / 8) % 16
  let v3 := (vvvvRaw / 8) % 2
  let v210 := vvvvRaw % 8
  let uBit := (n2 / 4) % 2
  let pp := decodeVexPp (n2 % 4)
  let zeroing := (n3 / 128) % 2
  let vl := (n3 / 32) % 4
  let bcrc := (n3 / 16) % 2
  let v4 := 1 - (n3 / 8) % 2
  let mask := n3 % 8
  let e0 := ((env.set "VEXVALID" 2).set "MAP" mapNo).set "REXR" rBit
  let e1 := (e0.set "REXX" xBit).set "REXB" bBit
  let e2 := ((((e1.set "REXR4" r4Bit).set "REXW" wBit).set "VEXDEST3" v3).set "VEXDEST210" v210)
  let e3 := ((((e2.set "VEXDEST4" v4).set "UBIT" uBit).set "VEX_PREFIX" pp).set "ZEROING" zeroing)
  setModeSizes mode (((e3.set "VL" vl).set "BCRC" bcrc).set "MASK" mask)

/-- Peek the legacy opcode map (`0`, `1` for `0F`, `2` for `0F 38`, `3` for `0F 3A`). -/
@[expose] public def peekLegacyMap (bytes : ByteArray) (off : Nat) : Option Nat :=
  match readByteAt? bytes off with
  | none => none
  | some b0 =>
    if b0 == (0x0F : UInt8) then
      match readByteAt? bytes (off + 1) with
      | none => none
      | some b1 =>
        if b1 == (0x38 : UInt8) then some 2
        else if b1 == (0x3A : UInt8) then some 3
        else some 1
    else some 0

/-- Deterministic `ISA()::` prefix & encoding-space framing.
Returns `some (space, mapNo, env₁, patOff)` where `patOff` is the byte offset where
`form.pattern` starts (opcode byte for VEX/EVEX; escape/opcode byte for legacy). -/
@[expose] public def evalSpinePrefix (mode : XedMode) (bytes : ByteArray) :
    Option (XedSpace × Nat × FieldEnv × Nat) :=
  let env0 := FieldEnv.empty.set "MODE" mode.toNat
  let (envP, off1) := scanLegacyPrefixes bytes 0 env0 14
  match readByteAt? bytes off1 with
  | none => none
  | some b =>
    let hasLegacyRefining := envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0
    -- VEX2 (0xC5) in 64-bit mode without legacy refining prefixes
    if b == (0xC5 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1) with
      | some p1 =>
        let envV := decodeVex2 mode envP p1
        some (.vex, 1, envV, off1 + 2)
      | none => none
    -- VEX3 (0xC4) in 64-bit mode without legacy refining prefixes
    else if b == (0xC4 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2) with
      | some p1, some p2 =>
        let envV := decodeVex3 mode envP p1 p2
        some (.vex, p1.toNat % 32, envV, off1 + 3)
      | _, _ => none
    -- EVEX (0x62) in 64-bit mode without legacy refining prefixes
    else if b == (0x62 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2),
            readByteAt? bytes (off1 + 3) with
      | some p1, some p2, some p3 =>
        let envE := decodeEvex mode envP p1 p2 p3
        some (.evex, p1.toNat % 8, envE, off1 + 4)
      | _, _, _ => none
    else
      -- Legacy encoding space (+ optional REX 0x40..0x4F in long64)
      let (envR, off2) :=
        if mode == .long64 && (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8) then
          let n := b.toNat
          let e1 := (((envP.set "REX" 1).set "REXW" ((n / 8) % 2)).set "REXR" ((n / 4) % 2))
          let e2 := (((e1.set "REXX" ((n / 2) % 2)).set "REXB" (n % 2)).set "NOREX" 0)
          (e2, off1 + 1)
        else
          (envP.set "NOREX" 1, off1)
      match peekLegacyMap bytes off2 with
      | none => none
      | some mp =>
        let envF := setModeSizes mode ((envR.set "VEXVALID" 0).set "MAP" mp)
        some (.legacy, mp, envF, off2)

-- Append-tail invariance for `scanLegacyPrefixes`, `peekLegacyMap`, and `evalSpinePrefix`!

@[local grind =] private theorem scanLegacyPrefixes_append_eq {bs tail : ByteArray}
    {off fuel : Nat} {env : FieldEnv}
    (hnext : (readByteAt? bs (scanLegacyPrefixes bs off env fuel).2).isSome) :
    scanLegacyPrefixes (bs ++ tail) off env fuel = scanLegacyPrefixes bs off env fuel := by
  induction fuel generalizing off env with
  | zero => rfl
  | succ k ih => unfold scanLegacyPrefixes at hnext ⊢; grind

@[local grind =] private theorem peekLegacyMap_append_eq {bs tail : ByteArray} {off : Nat}
    (h : (peekLegacyMap bs off).isSome) :
    peekLegacyMap (bs ++ tail) off = peekLegacyMap bs off := by
  unfold peekLegacyMap at h ⊢; grind

/-- Prefix-freeness of `evalSpinePrefix`: appending arbitrary trailing bytes never alters
the parsed prefix/encoding-space state! (`<= std3`, used by `xed-x64-db-bridge`). -/
public theorem evalSpinePrefix_append_of_some {mode : XedMode} {bs tail : ByteArray}
    {sp : XedSpace} {mp off₀ : Nat} {env₁ : FieldEnv}
    (h : evalSpinePrefix mode bs = some (sp, mp, env₁, off₀)) :
    evalSpinePrefix mode (bs ++ tail) = some (sp, mp, env₁, off₀) := by
  unfold evalSpinePrefix at h ⊢; grind

-- ============================================================================
-- 3. Pattern Token & Nonterminal Evaluation (`matchFormAt`)
-- ============================================================================

/-- Evaluate a single field guard `fld (= | !=) gv` in `env`. -/
@[expose] public def evalGuard (env : FieldEnv) (fld : String) (op : GuardOp)
    (gv : GuardVal) : Bool :=
  if isDecSkipField fld then true
  else
    let lhs := env.get fld
    match gv with
    | .num v _ =>
      match op with
      | .eq => lhs == v
      | .neq => lhs != v
    | .any => true
    | .invalid =>
      match op with
      | .eq => lhs == 0
      | .neq => lhs != 0
    | .ident _ =>
      -- Named enum guards default to permissive unless numeric
      true
    | .ntCall _ _ => true

/-- Read ModRM SIB + displacement bytes (when `MOD != 3`), matching Intel XED `MODRM()`. -/
@[expose] public def evalModrmTail (bytes : ByteArray) (off : Nat) (env : FieldEnv) :
    Option (FieldEnv × Nat) :=
  let modVal := env.get "MOD"
  let rmVal := env.get "RM"
  let easz := env.get "EASZ"
  if modVal == 3 then some (env, off)
  else if easz == 1 then
    -- 16-bit addressing
    if modVal == 0 && rmVal == 6 then
      match readUIntLE? bytes off 2 with
      | some d => some ((env.set "DISP" d).set "DISP_WIDTH" 16, off + 2)
      | none => none
    else if modVal == 1 then
      match readUIntLE? bytes off 1 with
      | some d => some ((env.set "DISP" d).set "DISP_WIDTH" 8, off + 1)
      | none => none
    else if modVal == 2 then
      match readUIntLE? bytes off 2 with
      | some d => some ((env.set "DISP" d).set "DISP_WIDTH" 16, off + 2)
      | none => none
    else some (env, off)
  else
    -- 32-bit / 64-bit addressing: SIB when RM == 4
    let sibRes : Option (FieldEnv × Nat × Bool) :=
      if rmVal == 4 then
        match readByteAt? bytes off with
        | none => none
        | some sib =>
          let n := sib.toNat
          let sc := (n / 64) % 4
          let idx := (n / 8) % 8
          let base := n % 8
          let e' := (((env.set "SIB" 1).set "SIBSCALE" sc).set "SIBINDEX" idx).set "SIBBASE" base
          some (e', off + 1, modVal == 0 && base == 5)
      else
        some (env, off, modVal == 0 && rmVal == 5)
    match sibRes with
    | none => none
    | some (env1, off1, needDisp32) =>
      if modVal == 1 then
        match readUIntLE? bytes off1 1 with
        | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
        | none => none
      else if modVal == 2 || needDisp32 then
        match readUIntLE? bytes off1 4 with
        | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
        | none => none
      else
        some (env1, off1)

/-- Classify pattern-level nonterminal behavior for clean semantics & proofs. -/
public inductive PatternNtAction where
  | modrm
  | readLE (valField widthField : String) (nBytes : Nat) (widthVal : Nat)
  | setEnv (f : FieldEnv → FieldEnv)
  | noop
  | unknown

/-- Helper converting `ImmLenRule` to `(nBytes, widthVal)` using `env`. -/
@[expose] public def evalImmLenRule (env : FieldEnv) : ImmLenRule → Nat × Nat
  | .fixed n w => (n, w)
  | .zEosz =>
    let n := if env.get "EOSZ" == 1 then 2 else 4
    (n, n * 8)
  | .vEosz =>
    let eosz := env.get "EOSZ"
    let n := if eosz == 1 then 2 else if eosz == 3 then 8 else 4
    (n, n * 8)
  | .vEasz =>
    let easz := env.get "EASZ"
    let n := if easz == 1 then 2 else if easz == 3 then 8 else 4
    (n, n * 8)

/-- Pure classifier for standard XED pattern nonterminals. -/
@[expose] public def classifyPatternNt (env : FieldEnv) (nm : String) : PatternNtAction :=
  let mode := env.get "MODE"
  let osz := env.get "OSZ"
  match classifyNt nm with
  | .modrm => .modrm
  | .readImm vf wf rule =>
    let (n, w) := evalImmLenRule env rule
    .readLE vf wf n w
  | .df64 => .setEnv fun e =>
      let e1 := e.set "DF64" 1
      if mode == 2 then e1.set "EOSZ" (if osz == 1 then 1 else 3) else e1
  | .force64 => .setEnv fun e => if mode == 2 then e.set "EOSZ" 3 else e
  | .one => .setEnv fun e => e.set "UIMM0" 1
  | .noop => .noop
  | .unknown => .unknown

/-- Evaluate a pattern-level nonterminal call (ModRM, DISP, IMM, DF64, FORCE64, etc.). -/
@[expose] public def evalPatternNt (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) : Option (FieldEnv × Nat) :=
  match classifyPatternNt env nm with
  | .modrm => evalModrmTail bytes off env
  | .readLE vf wf n wv =>
    match readUIntLE? bytes off n with
    | some v => some ((env.set vf v).set wf wv, off + n)
    | none => none
  | .setEnv f => some (f env, off)
  | .noop => some (env, off)
  | .unknown => none

/-- Match a lowered pattern token list against `(bytes, off, bitBuf, env)`. -/
@[expose] public def matchPatToks (bytes : ByteArray) :
    List PatTok → FieldEnv → Nat → List Bool → Option (FieldEnv × Nat)
  | [], env, off, bitBuf =>
    if bitBuf.isEmpty then some (env, off) else none
  | tok :: rest, env, off, bitBuf =>
    match tok with
    | .bits bs =>
      match takeBits bytes off bitBuf bs.length with
      | none => none
      | some (bits, off', buf') =>
        match matchBitVals bs bits with
        | some _ => matchPatToks bytes rest env off' buf'
        | none => none
    | .capture fld bs =>
      match takeBits bytes off bitBuf bs.length with
      | none => none
      | some (bits, off', buf') =>
        match matchBitVals bs bits with
        | none => none
        | some v =>
          let env1 := env.set fld v
          let env2 := if fld == "MOD" then env1.set "MOD3" (if v == 3 then 1 else 0) else env1
          matchPatToks bytes rest env2 off' buf'
    | .captureEq fld bs op gv =>
      match takeBits bytes off bitBuf bs.length with
      | none => none
      | some (bits, off', buf') =>
        match matchBitVals bs bits with
        | none => none
        | some v =>
          let env1 := env.set fld v
          if evalGuard env1 fld op gv then
            matchPatToks bytes rest env1 off' buf'
          else none
    | .guard fld op gv =>
      if evalGuard env fld op gv then matchPatToks bytes rest env off bitBuf else none
    | .ntCall nm _ =>
      if !bitBuf.isEmpty then none
      else
        match evalPatternNt bytes off env nm with
        | none => none
        | some (env', off') => matchPatToks bytes rest env' off' []
    | .range .. | .macro .. | .otherwise | .reset | .encDelete => none

/-- Match one `LoweredForm` against spine-framed `(sp, mp, env₁, bytes, off₀)`. -/
@[expose] public def matchFormAt (form : LoweredForm) (sp : XedSpace) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Option (FieldEnv × Nat) :=
  if form.space != sp || form.mapNo != mp then none
  else
    match matchPatToks bytes form.pattern env₁ off₀ [] with
    | some (env₂, len) =>
      if 1 ≤ len && len ≤ 15 && len ≤ bytes.size then some (env₂, len) else none
    | none => none

@[local grind =] private theorem evalModrmTail_append_eq {bs tail : ByteArray} {off : Nat}
    {env : FieldEnv} (h : (evalModrmTail bs off env).isSome) :
    evalModrmTail (bs ++ tail) off env = evalModrmTail bs off env := by
  unfold evalModrmTail at h ⊢; grind

@[local grind =] private theorem evalPatternNt_append_eq {bs tail : ByteArray} {off : Nat}
    {env : FieldEnv} {nm : String} (h : (evalPatternNt bs off env nm).isSome) :
    evalPatternNt (bs ++ tail) off env nm = evalPatternNt bs off env nm := by
  unfold evalPatternNt at h ⊢; grind

@[local grind =] private theorem matchPatToks_append_eq {bs tail : ByteArray}
    (pat : List PatTok) {env : FieldEnv} {off : Nat} {bitBuf : List Bool}
    (h : (matchPatToks bs pat env off bitBuf).isSome) :
    matchPatToks (bs ++ tail) pat env off bitBuf = matchPatToks bs pat env off bitBuf := by
  induction pat generalizing env off bitBuf with
  | nil => rfl
  | cons tok rest ih => unfold matchPatToks at h ⊢; cases tok <;> grind

public theorem matchFormAt_append_of_some {form : LoweredForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bs tail : ByteArray}
    (h : matchFormAt form sp mp env₁ bs off₀ = some (env₂, len)) :
    matchFormAt form sp mp env₁ (bs ++ tail) off₀ = some (env₂, len) := by
  unfold matchFormAt at h ⊢; grind

-- ============================================================================
-- 4. Operand Evaluation (`evalFormOperands`)
-- ============================================================================

@[expose] public def gpr64Names : Array String :=
  #["RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI",
    "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"]

@[expose] public def gpr32Names : Array String :=
  #["EAX", "ECX", "EDX", "EBX", "ESP", "EBP", "ESI", "EDI",
    "R8D", "R9D", "R10D", "R11D", "R12D", "R13D", "R14D", "R15D"]

@[expose] public def gpr16Names : Array String :=
  #["AX", "CX", "DX", "BX", "SP", "BP", "SI", "DI",
    "R8W", "R9W", "R10W", "R11W", "R12W", "R13W", "R14W", "R15W"]

@[expose] public def gpr8RexNames : Array String :=
  #["AL", "CL", "DL", "BL", "SPL", "BPL", "SIL", "DIL",
    "R8B", "R9B", "R10B", "R11B", "R12B", "R13B", "R14B", "R15B"]

@[expose] public def gpr8NoRexNames : Array String :=
  #["AL", "CL", "DL", "BL", "AH", "CH", "DH", "BH"]

/-- Resolve a GPR name by `(eosz, idx4, hasRex)`. -/
@[expose] public def resolveGpr (eosz idx4 : Nat) (hasRex : Bool) : String :=
  match eosz with
  | 0 => if hasRex then gpr8RexNames.getD idx4 "AL" else gpr8NoRexNames.getD (idx4 % 8) "AL"
  | 1 => gpr16Names.getD idx4 "AX"
  | 2 => gpr32Names.getD idx4 "EAX"
  | _ => gpr64Names.getD idx4 "RAX"

/-- Resolve a standard XED operand nonterminal (`GPRv_R`, `VGPR64_N`, `rIP`, ...) in `env`. -/
@[expose] public def evalOperandNt (nm : String) (env : FieldEnv) : Option String :=
  let eosz := env.get "EOSZ"
  let hasRex := env.get "REX" == 1
  let rIdx := env.get "REXR" * 8 + env.get "REG"
  let bIdx := env.get "REXB" * 8 + env.get "RM"
  let sIdx := env.get "REXB" * 8 + env.get "SRM"
  let vvvvInv := env.get "VEXDEST3" * 8 + env.get "VEXDEST210"
  let nIdx := 15 - (vvvvInv % 16)
  match nm with
  | "GPR8_R" => some (resolveGpr 0 rIdx hasRex)
  | "GPR8_B" => some (resolveGpr 0 bIdx hasRex)
  | "GPR8_SB" => some (resolveGpr 0 sIdx hasRex)
  | "GPRv_R" => some (resolveGpr eosz rIdx hasRex)
  | "GPRv_B" => some (resolveGpr eosz bIdx hasRex)
  | "GPRv_SB" => some (resolveGpr eosz sIdx hasRex)
  | "GPR32_R" | "VGPR32_R" => some (resolveGpr 2 rIdx true)
  | "GPR32_B" | "VGPR32_B" => some (resolveGpr 2 bIdx true)
  | "GPR32_N" | "VGPR32_N" => some (resolveGpr 2 nIdx true)
  | "GPR64_R" | "VGPR64_R" => some (resolveGpr 3 rIdx true)
  | "GPR64_B" | "VGPR64_B" => some (resolveGpr 3 bIdx true)
  | "GPR64_N" | "VGPR64_N" => some (resolveGpr 3 nIdx true)
  | "OrAX" => some (resolveGpr eosz 0 true)
  | "OrDX" => some (resolveGpr eosz 2 true)
  | "rIP" => some (if env.get "MODE" == 2 then "RIP" else "EIP")
  | "rSP" | "SrSP" => some (if env.get "MODE" == 2 then "RSP" else "ESP")
  | "rFLAGS" => some (if env.get "MODE" == 2 then "RFLAGS" else "EFLAGS")
  | _ => none

/-- Evaluate all operands of a matched `LoweredForm` into `List DecOp`. -/
@[expose] public def evalFormOperands (form : LoweredForm) (env : FieldEnv) : List DecOp :=
  form.operands.map fun op =>
    let reg? :=
      match op.rhs with
      | .reg nm => some nm
      | .nt nm => evalOperandNt nm env
      | _ => none
    let imm? :=
      if op.lhs == "IMM0" then some (env.get "UIMM0")
      else if op.lhs == "IMM1" then some (env.get "UIMM1")
      else if op.lhs == "RELBR" then some (env.get "DISP")
      else
        match op.rhs with
        | .imm n => some n
        | _ => none
    { lhs := op.lhs
    , rhs := op.rhs
    , rw := op.rw
    , vis := op.vis
    , oc2 := op.oc2
    , xtype := op.xtype
    , reg? := reg?
    , imm? := imm? }

-- ============================================================================
-- 5. Static Well-Formedness (`checkDbWfStatic`, NT Acyclicity) & `XedDb.Wf`
-- ============================================================================

/-- Extract direct callee NT names referenced by an `NtDef` (LHS + RHS). -/
@[expose] public def ntDirectCallees (nt : NtDef) : List String :=
  nt.rules.flatMap fun r =>
    let lhs := match r with | .dec l _ => l | .enc l _ => l
    let rhs := match r with | .dec _ a => a | .enc _ a => a
    (lhs.filterMap fun | .ntCall nm _ => some nm | _ => none) ++
    (rhs.filterMap fun | .call nm _ | .bindNt _ nm _ => some nm | _ => none)

/-- Check that `nts` has a finite topological stratification (0 cycles, bounded depth `fuel`). -/
@[expose] public def checkNtStratified (nts : Array NtDef) (fuel : Nat) : Bool :=
  let known : List String := nts.toList.map (·.name)
  let edges : List (String × List String) := nts.toList.map fun nt =>
    let cs := (ntDirectCallees nt).filter fun c => c != nt.name && known.contains c
    (nt.name, cs)
  let rec go (resolved : List String) : Nat → Bool
    | 0 => resolved.length == edges.length
    | k + 1 =>
      let newly := edges.filterMap fun (nm, cs) =>
        if !resolved.contains nm && cs.all (resolved.contains ·) then some nm else none
      if newly.isEmpty then resolved.length == edges.length
      else go (newly ++ resolved) k
  go [] fuel

/-- Decidable static well-formedness checker for a `LoweredXedDb`. -/
@[expose] public def checkDbWfStatic (db : LoweredXedDb) : Bool :=
  let formsOk := db.decForms.toList.all fun f =>
    f.formId > 0 && !f.iclass.isEmpty && !f.iform.isEmpty && f.cpl ≤ 3
  let fieldsOk := db.fields.toList.all fun fd =>
    !fd.name.isEmpty && fd.bits > 0
  let ntsOk := db.decNts.isEmpty || checkNtStratified db.decNts (db.decNts.size + 1)
  formsOk && fieldsOk && ntsOk

/-- Well-formedness of a `LoweredXedDb`: static schema/acyclicity checks + the
`constraint_dict_t` disjointness invariant (at most one form matches any byte stream). -/
public structure XedDb.Wf (db : LoweredXedDb) : Prop where
  staticOk : checkDbWfStatic db = true
  formsDisjoint :
    ∀ (mode : XedMode) (bytes : ByteArray)
      (f₁ f₂ : LoweredForm) (sp : XedSpace) (mp off₀ : Nat) (env₁ env₂₁ env₂₂ : FieldEnv)
      (len₁ len₂ : Nat),
      evalSpinePrefix mode bytes = some (sp, mp, env₁, off₀) →
      f₁ ∈ db.decForms.toList →
      f₂ ∈ db.decForms.toList →
      matchFormAt f₁ sp mp env₁ bytes off₀ = some (env₂₁, len₁) →
      matchFormAt f₂ sp mp env₁ bytes off₀ = some (env₂₂, len₂) →
      f₁ = f₂

/-- Constructive projection from `checkDbWfStatic db = true`. -/
public theorem checkDbWfStatic_formsOk {db : LoweredXedDb} (h : checkDbWfStatic db = true) :
    ∀ f ∈ db.decForms.toList, f.formId > 0 ∧ f.iclass ≠ "" ∧ f.iform ≠ "" ∧ f.cpl ≤ 3 := by
  unfold checkDbWfStatic at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.1
  intro f hf
  have hfi := hall f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             String.isEmpty_eq_false_iff] at hfi
  exact ⟨hfi.1.1.1, hfi.1.1.2, hfi.1.2, hfi.2⟩

-- ============================================================================
-- 6. Relational `XedDb.Decodes`, Computable `decodeOne?`, & Theorems (`<= std3`)
-- ============================================================================

/-- Declarative relational decoding semantics for Intel XED `LoweredXedDb` (§3.2). -/
public inductive XedDb.Decodes (db : LoweredXedDb) (mode : XedMode)
    (bytes : ByteArray) : XedDecodedInst → Prop where
  | mk {sp : XedSpace} {mp off₀ len : Nat} {env₁ env₂ : FieldEnv} {form : LoweredForm} :
      evalSpinePrefix mode bytes = some (sp, mp, env₁, off₀) →
      form ∈ db.decForms.toList →
      matchFormAt form sp mp env₁ bytes off₀ = some (env₂, len) →
      1 ≤ len →
      len ≤ 15 →
      len ≤ bytes.size →
      XedDb.Decodes db mode bytes
        { len := len
        , formId := form.formId
        , iclass := form.iclass
        , iform := form.iform
        , env := env₂
        , ops := evalFormOperands form env₂ }

/-- Constructive determinism of `XedDb.Decodes` under `XedDb.Wf` (`<= std3`). -/
public theorem decodes_deterministic
    {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {inst₁ inst₂ : XedDecodedInst}
    (h₁ : XedDb.Decodes db mode bytes inst₁)
    (h₂ : XedDb.Decodes db mode bytes inst₂) :
    inst₁ = inst₂ := by
  cases h₁ with
  | mk hsp₁ hmem₁ hm₁ _ _ _ =>
    cases h₂ with
    | mk hsp₂ hmem₂ hm₂ _ _ _ =>
      rw [hsp₁] at hsp₂
      injection hsp₂ with htuple
      injection htuple with hspEq hrest1
      injection hrest1 with hmpEq hrest2
      injection hrest2 with henvEq hoffEq
      subst hspEq hmpEq henvEq hoffEq
      have hfEq := hWf.formsDisjoint mode bytes _ _ _ _ _ _ _ _ _ _ hsp₁ hmem₁ hmem₂ hm₁ hm₂
      subst hfEq
      rw [hm₁] at hm₂
      injection hm₂ with hpair
      injection hpair with henv2Eq hlenEq
      subst henv2Eq hlenEq
      rfl

/-- Prefix-freeness of `XedDb.Decodes`: appending arbitrary trailing bytes `tail` preserves
every valid decoding (`<= std3`, core bridge theorem for `A0-XED` `xed-x64-db-bridge`). -/
public theorem decodes_append_tail
    {db : LoweredXedDb} {mode : XedMode} {bs tail : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bs inst) :
    XedDb.Decodes db mode (bs ++ tail) inst := by
  cases h with
  | @mk sp mp off₀ len env₁ env₂ form hsp hmem hm h1 h15 hsz =>
    have hsz' : len ≤ (bs ++ tail).size := by rw [ByteArray.size_append]; omega
    exact XedDb.Decodes.mk
      (evalSpinePrefix_append_of_some hsp)
      hmem
      (matchFormAt_append_of_some hm)
      h1 h15 hsz'

/-- Scan a form list for the first matching `LoweredForm` and build `XedDecodedInst`. -/
@[expose] public def findMatchingForm (sp : XedSpace) (mp : Nat) (env₁ : FieldEnv)
    (bytes : ByteArray) (off₀ : Nat) : List LoweredForm → Option XedDecodedInst
  | [] => none
  | f :: rest =>
    match matchFormAt f sp mp env₁ bytes off₀ with
    | some (env₂, len) =>
      some
        { len := len
        , formId := f.formId
        , iclass := f.iclass
        , iform := f.iform
        , env := env₂
        , ops := evalFormOperands f env₂ }
    | none => findMatchingForm sp mp env₁ bytes off₀ rest

/-- Total computable reference decoder over a `LoweredXedDb` (kernel-reducible on shards). -/
@[expose] public def decodeOne? (db : LoweredXedDb) (mode : XedMode) (bytes : ByteArray) :
    Option XedDecodedInst :=
  match evalSpinePrefix mode bytes with
  | none => none
  | some (sp, mp, env₁, off₀) =>
    findMatchingForm sp mp env₁ bytes off₀ db.decForms.toList

private theorem findMatchingForm_sound {sp : XedSpace} {mp off₀ : Nat} {env₁ : FieldEnv}
    {bytes : ByteArray} {fs : List LoweredForm} {inst : XedDecodedInst}
    (h : findMatchingForm sp mp env₁ bytes off₀ fs = some inst) :
    ∃ f ∈ fs, ∃ env₂ len,
      matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len) ∧
      inst = { len := len, formId := f.formId, iclass := f.iclass, iform := f.iform,
               env := env₂, ops := evalFormOperands f env₂ } := by
  induction fs with
  | nil => simp [findMatchingForm] at h
  | cons f rest ih =>
    unfold findMatchingForm at h
    cases hm : matchFormAt f sp mp env₁ bytes off₀ with
    | some res =>
      rw [hm] at h
      injection h with hinst
      exact ⟨f, List.mem_cons_self, res.1, res.2, hm, hinst.symm⟩
    | none =>
      rw [hm] at h
      obtain ⟨f', hf', e, l, hm', hi⟩ := ih h
      exact ⟨f', List.mem_cons_of_mem f hf', e, l, hm', hi⟩

private theorem matchFormAt_bounds {f : LoweredForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray}
    (h : matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    1 ≤ len ∧ len ≤ 15 ∧ len ≤ bytes.size := by
  unfold matchFormAt at h
  split at h
  · cases h
  · cases hm : matchPatToks bytes f.pattern env₁ off₀ [] with
    | none => rw [hm] at h; cases h
    | some res =>
      rw [hm] at h
      rcases res with ⟨e, l⟩
      dsimp only at h
      split at h
      · rename_i hcond
        injection h with hpair
        injection hpair with _ hlen
        subst hlen
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      · cases h

/-- Constructive soundness of `decodeOne?`: every computable result witnesses `XedDb.Decodes`
(`<= std3`, enabling `t_kernel_rfl` proofs of `XedDb.Decodes`!). -/
public theorem decodeOne?_sound {db : LoweredXedDb} {mode : XedMode} {bytes : ByteArray}
    {inst : XedDecodedInst} (h : decodeOne? db mode bytes = some inst) :
    XedDb.Decodes db mode bytes inst := by
  unfold decodeOne? at h
  cases hsp : evalSpinePrefix mode bytes with
  | none => rw [hsp] at h; cases h
  | some res =>
    rw [hsp] at h
    rcases res with ⟨sp, mp, env₁, off₀⟩
    obtain ⟨f, hf, env₂, len, hm, hinst⟩ := findMatchingForm_sound h
    obtain ⟨h1, h15, hsz⟩ := matchFormAt_bounds hm
    subst hinst
    exact XedDb.Decodes.mk hsp hf hm h1 h15 hsz

private theorem findMatchingForm_complete {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray} {f : LoweredForm}
    {fs : List LoweredForm} (hmem : f ∈ fs)
    (hm : matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len))
    (hdisj : ∀ f' ∈ fs, ∀ e' l',
      matchFormAt f' sp mp env₁ bytes off₀ = some (e', l') → f' = f) :
    findMatchingForm sp mp env₁ bytes off₀ fs =
      some { len := len, formId := f.formId, iclass := f.iclass, iform := f.iform,
             env := env₂, ops := evalFormOperands f env₂ } := by
  induction fs with
  | nil => cases hmem
  | cons g rest ih =>
    unfold findMatchingForm
    cases hmg : matchFormAt g sp mp env₁ bytes off₀ with
    | some res =>
      have hgf := hdisj g List.mem_cons_self res.1 res.2 hmg
      subst hgf
      rw [hm] at hmg
      injection hmg with hpair
      cases res; injection hpair with he hl; subst he hl; rfl
    | none =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [hm] at hmg; cases hmg
      · exact ih hrest (fun f' hf' => hdisj f' (List.mem_cons_of_mem g hf'))

/-- Completeness of `decodeOne?` under `XedDb.Wf` (`<= std3`). -/
public theorem decodeOne?_complete {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bytes inst) :
    decodeOne? db mode bytes = some inst := by
  cases h with
  | mk hsp hmem hm _ _ _ =>
    unfold decodeOne?
    rw [hsp]
    exact findMatchingForm_complete hmem hm fun f' hf' e' l' hm' =>
      hWf.formsDisjoint mode bytes f' _ _ _ _ _ e' _ l' _ hsp hf' hmem hm' hm

-- ============================================================================
-- 7. Constructive `checkDbWf` & `checkFormsDisjoint_sound` (`<= std3`)
-- ============================================================================

/-- Metadata soundness from `XedDb.Wf` (`staticOk`) for every decoded instruction. -/
public theorem decodes_wf_meta {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bytes inst) :
    inst.formId > 0 ∧ inst.iclass ≠ "" ∧ inst.iform ≠ "" := by
  cases h with
  | mk _ hmem _ _ _ _ =>
    have hok := checkDbWfStatic_formsOk hWf.staticOk _ hmem
    exact ⟨hok.1, hok.2.1, hok.2.2.1⟩

/-- Read bit `bitPos` (0 = MSB of byte `off₀`) from `bytes`. -/
@[expose] public def readBitAt? (bytes : ByteArray) (off₀ bitPos : Nat) : Option Bool :=
  match readByteAt? bytes (off₀ + bitPos / 8) with
  | none => none
  | some b => (byteBitsMSB b)[bitPos % 8]?

/-- Complete decidable well-formedness checker (`checkDbWfStatic && checkFormsDisjoint`). -/
@[expose] public def checkDbWf (db : LoweredXedDb) : Bool :=
  checkDbWfStatic db && checkFormsDisjoint db.decForms.toList

private def bitsMatchAt (bytes : ByteArray) (off₀ baseBit : Nat)
    (bs : List (Option Bool)) : Prop :=
  ∀ (i : Nat) (b : Bool), bs[i]? = some (some b) → readBitAt? bytes off₀ (baseBit + i) = some b

private def notBitsSatisfied (bytes : ByteArray) (off₀ : Nat) (nb : Nat × List Bool) : Prop :=
  ∃ (i : Nat) (b : Bool), nb.2[i]? = some b ∧ readBitAt? bytes off₀ (nb.1 + i) ≠ some b

private def PostModrmWitness (preModrmLen? : Option Nat) (modCap? rmCap? : Option (Nat × Nat))
    (easzClean : Bool) (postBits : List (Option Bool))
    (bytes : ByteArray) (off₀ : Nat) (env₁ : FieldEnv) : Prop :=
  match preModrmLen?, modCap?, rmCap?, easzClean with
  | some k, some (ms, mw), some (rs, rw), true =>
    ∃ (bitsM bitsR : List Bool) (offPost : Nat),
      bitsM.length = mw ∧
      (∀ (i : Nat) (b : Bool), bitsM[i]? = some b → readBitAt? bytes off₀ (ms + i) = some b) ∧
      bitsR.length = rw ∧
      (∀ (i : Nat) (b : Bool), bitsR[i]? = some b → readBitAt? bytes off₀ (rs + i) = some b) ∧
      (∃ envDummy envPost,
        envDummy.get "MOD" = bitsToNatBE bitsM ∧
        envDummy.get "RM" = bitsToNatBE bitsR ∧
        envDummy.get "EASZ" = env₁.get "EASZ" ∧
        evalModrmTail bytes (off₀ + k) envDummy = some (envPost, offPost)) ∧
      bitsMatchAt bytes offPost 0 postBits
  | _, _, _, _ => True

private structure FormSig.Sat (sig : FormSig) (sp : XedSpace) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Prop where
  space_eq : sig.space = sp
  map_eq : sig.mapNo = mp
  not_unsat : sig.unsat = false
  bits_ok : bitsMatchAt bytes off₀ 0 sig.bits
  notBits_ok : ∀ nb ∈ sig.notBits, notBitsSatisfied bytes off₀ nb
  envEq_ok : ∀ p ∈ sig.envEq, env₁.get p.1 = p.2
  envNeq_ok : ∀ p ∈ sig.envNeq, env₁.get p.1 ≠ p.2
  postModrm_ok :
    PostModrmWitness sig.preModrmLen? sig.modCap? sig.rmCap? sig.easzClean
      sig.postModrmBits bytes off₀ env₁

private def BitCursorInv (bytes : ByteArray) (off₀ bitPos off : Nat)
    (bitBuf : List Bool) : Prop :=
  if bitPos % 8 = 0 then
    off = off₀ + bitPos / 8 ∧ bitBuf = []
  else
    ∃ b, readByteAt? bytes (off₀ + bitPos / 8) = some b ∧
      off = off₀ + bitPos / 8 + 1 ∧
      bitBuf = (byteBitsMSB b).drop (bitPos % 8)

private theorem byteBitsMSB_length (b : UInt8) : (byteBitsMSB b).length = 8 := rfl

private theorem BitCursorInv_empty_mod {bytes : ByteArray} {off₀ bitPos off : Nat}
    (h : BitCursorInv bytes off₀ bitPos off []) :
    bitPos % 8 = 0 ∧ off = off₀ + bitPos / 8 := by
  unfold BitCursorInv at h
  split at h
  · exact ⟨‹_›, h.1⟩
  · rcases h with ⟨b, _, _, hdrop⟩
    have hlt : bitPos % 8 < 8 := Nat.mod_lt bitPos (by decide)
    have hlen : ((byteBitsMSB b).drop (bitPos % 8)).length = 8 - bitPos % 8 := by
      simp [byteBitsMSB_length]
    have hpos : 0 < ((byteBitsMSB b).drop (bitPos % 8)).length := by omega
    rw [← hdrop] at hpos
    cases hpos

private theorem takeBits_step1 {bytes : ByteArray} {off₀ bitPos off : Nat}
    {bitBuf : List Bool} {b : Bool} {off₁ : Nat} {buf₁ : List Bool}
    (hinv : BitCursorInv bytes off₀ bitPos off bitBuf)
    (hstep :
      (match bitBuf with
       | x :: rest => some (x, off, rest)
       | [] =>
         match readByteAt? bytes off with
         | none => none
         | some byte =>
           match byteBitsMSB byte with
           | x :: rest => some (x, off + 1, rest)
           | [] => none) = some (b, off₁, buf₁)) :
    readBitAt? bytes off₀ bitPos = some b ∧
    BitCursorInv bytes off₀ (bitPos + 1) off₁ buf₁ := by
  cases bitBuf with
  | cons x rest =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    unfold BitCursorInv at hinv
    split at hinv
    · cases hinv.2
    · rcases hinv with ⟨byte, hrb, hoff, hdrop⟩
      have hlt : bitPos % 8 < 8 := Nat.mod_lt bitPos (by decide)
      have hlen : (byteBitsMSB byte).length = 8 := byteBitsMSB_length byte
      have hdrop_eq := List.drop_eq_getElem_cons (l := byteBitsMSB byte) (i := bitPos % 8)
        (by omega)
      rw [← hdrop] at hdrop_eq
      injection hdrop_eq with hhd htl
      have hget : (byteBitsMSB byte)[bitPos % 8]? = some x := by
        rw [List.getElem?_eq_getElem (by omega), hhd]
      refine ⟨by simp [readBitAt?, hrb, hget], ?_⟩
      unfold BitCursorInv
      by_cases hm7 : bitPos % 8 + 1 = 8
      · have hm0 : (bitPos + 1) % 8 = 0 := by omega
        have hdiv : (bitPos + 1) / 8 = bitPos / 8 + 1 := by omega
        simp only [hm0, ↓reduceIte, hdiv, hoff]
        refine ⟨by omega, ?_⟩
        rw [htl, hm7, List.drop_of_length_le (by simp [byteBitsMSB_length])]
      · have hm0 : (bitPos + 1) % 8 ≠ 0 := by omega
        have hdiv : (bitPos + 1) / 8 = bitPos / 8 := by omega
        have hmod1 : (bitPos + 1) % 8 = bitPos % 8 + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hm0, hdiv, hmod1]
        exact ⟨byte, hrb, hoff, htl⟩
  | nil =>
    obtain ⟨hm0, hoff0⟩ := BitCursorInv_empty_mod hinv
    subst hoff0
    dsimp only at hstep
    cases hrb : readByteAt? bytes (off₀ + bitPos / 8) with
    | none => simp [hrb] at hstep
    | some byte =>
      rw [hrb] at hstep
      have hlen : (byteBitsMSB byte).length = 8 := byteBitsMSB_length byte
      cases hbm : byteBitsMSB byte with
      | nil => rw [hbm] at hlen; cases hlen
      | cons hd tl =>
        simp only [hbm] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨by simp [readBitAt?, hrb, hm0, hbm], ?_⟩
        unfold BitCursorInv
        have hm1 : (bitPos + 1) % 8 = 1 := by omega
        have hdiv : (bitPos + 1) / 8 = bitPos / 8 := by omega
        simp only [hm1, Nat.one_ne_zero, ↓reduceIte, hdiv]
        exact ⟨byte, hrb, trivial, by simp [hbm]⟩

private theorem takeBits_cursor {bytes : ByteArray} {off₀ : Nat} :
    ∀ (n bitPos off : Nat) (bitBuf : List Bool) {bits : List Bool}
      {off' : Nat} {buf' : List Bool},
      BitCursorInv bytes off₀ bitPos off bitBuf →
      takeBits bytes off bitBuf n = some (bits, off', buf') →
      bits.length = n ∧
      (∀ (i : Nat) (b : Bool),
        bits[i]? = some b → readBitAt? bytes off₀ (bitPos + i) = some b) ∧
      BitCursorInv bytes off₀ (bitPos + n) off' buf'
  | 0, bitPos, off, bitBuf, bits, off', buf', hinv, h => by
    simp only [takeBits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, (fun _ _ hb => by cases hb), by simpa using hinv⟩
  | k + 1, bitPos, off, bitBuf, bits, off', buf', hinv, h => by
    unfold takeBits at h
    cases bitBuf with
    | cons x rest =>
      dsimp only at h
      cases htk : takeBits bytes off rest k with
      | none => rw [htk] at h; cases h
      | some res =>
        rw [htk] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hbit0, hinv1⟩ := takeBits_step1 hinv (b := x) (off₁ := off) (buf₁ := rest) rfl
        obtain ⟨hlen, hbits, hinv2⟩ := takeBits_cursor k (bitPos + 1) off rest hinv1 htk
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro i b hi
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi; exact hbit0
          | succ j =>
            have hj := hbits j b (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj
        · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hinv2
    | nil =>
      dsimp only at h
      cases hrb : readByteAt? bytes off with
      | none => simp only [hrb] at h; cases h
      | some byte =>
        simp only [hrb] at h
        cases hbm : byteBitsMSB byte with
        | nil => simp only [hbm] at h; cases h
        | cons hd rest =>
          simp only [hbm] at h
          cases htk : takeBits bytes (off + 1) rest k with
          | none => simp only [htk] at h; cases h
          | some res =>
            simp only [htk] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hstep :
                (match ([] : List Bool) with
                 | x :: rest => some (x, off, rest)
                 | [] =>
                   match readByteAt? bytes off with
                   | none => none
                   | some byte =>
                     match byteBitsMSB byte with
                     | x :: rest => some (x, off + 1, rest)
                     | [] => none) = some (hd, off + 1, rest) := by
              simp [hrb, hbm]
            obtain ⟨hbit0, hinv1⟩ := takeBits_step1 hinv hstep
            obtain ⟨hlen, hbits, hinv2⟩ :=
              takeBits_cursor k (bitPos + 1) (off + 1) rest hinv1 htk
            refine ⟨by simp [hlen], ?_, ?_⟩
            · intro i b hi
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi; exact hbit0
              | succ j =>
                have hj := hbits j b (by simpa using hi)
                simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj
            · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hinv2

private theorem bitsToNatBE_foldl (bs : List Bool) (acc : Nat) :
    bs.foldl (fun a b => a * 2 + if b then 1 else 0) acc =
      acc * 2 ^ bs.length + bitsToNatBE bs := by
  induction bs generalizing acc with
  | nil => simp [bitsToNatBE]
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, bitsToNatBE] at ih ⊢
    rw [ih (acc * 2 + if b then 1 else 0), ih (0 * 2 + if b then 1 else 0)]
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.pow_succ,
      Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc, Nat.add_assoc]

private theorem bitsToNatBE_append (bs : List Bool) (b : Bool) :
    bitsToNatBE (bs ++ [b]) = bitsToNatBE bs * 2 + if b then 1 else 0 := by
  unfold bitsToNatBE
  rw [List.foldl_append]
  rfl

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs : List α, P xs := by
  intro xs
  have h : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hnil
    | cons x rest ih => simpa using hsnoc rest.reverse x ih
  simpa using h xs.reverse

private theorem bitsToNatBE_lt (bs : List Bool) : bitsToNatBE bs < 2 ^ bs.length := by
  induction bs using list_snoc_ind with
  | hnil => simp [bitsToNatBE]
  | hsnoc bs b ih =>
    rw [bitsToNatBE_append, List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem bitsToNatBE_eq_natToBools :
    ∀ (bs : List Bool) {v : Nat},
      bitsToNatBE bs = v → bs = natToBools bs.length v := by
  intro bs
  induction bs using list_snoc_ind with
  | hnil => intro v hv; simp [bitsToNatBE] at hv; subst hv; rfl
  | hsnoc bs b ih =>
    intro v hv
    rw [bitsToNatBE_append] at hv
    have hdiv : v / 2 = bitsToNatBE bs := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;> omega
    have hmod : (v % 2 == 1) = b := by
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, beq_eq_false_iff_ne] at hv ⊢ <;>
        omega
    rw [List.length_append, List.length_singleton]
    simp only [natToBools, hmod]
    rw [← ih hdiv.symm]

private theorem bitsToNatBE_natToBools {w v : Nat} (hlt : v < 2 ^ w) :
    bitsToNatBE (natToBools w v) = v := by
  induction w generalizing v with
  | zero => simp at hlt; subst hlt; rfl
  | succ k ih =>
    simp only [natToBools, bitsToNatBE_append]
    have hlt' : v / 2 < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
    rw [ih hlt']
    cases h : (v % 2 == 1) <;> simp_all <;> omega

private theorem matchBitVals_go_spec :
    ∀ (pat : List BitVal) (bits : List Bool) (acc v : Nat),
      matchBitVals.go acc pat bits = some v →
      pat.length = bits.length ∧
      (∀ (i : Nat) (bv : BitVal),
        pat[i]? = some bv →
        match bv with
        | .b0 => bits[i]? = some false
        | .b1 => bits[i]? = some true
        | .wild _ => True) ∧
      v = acc * 2 ^ bits.length + bitsToNatBE bits
  | [], [], acc, v, h => by
    simp [matchBitVals.go] at h
    subst h
    exact ⟨rfl, (fun _ _ hb => by cases hb), by simp [bitsToNatBE]⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    simp [matchBitVals.go] at h
  | .b0 :: ps, false :: bs, acc, v, h => by
    simp only [matchBitVals.go] at h
    obtain ⟨hlen, hbits, hval⟩ := matchBitVals_go_spec ps bs (acc * 2) v h
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro i bv hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
      | succ j => exact hbits j bv (by simpa using hi)
    · rw [hval, List.length_cons, Nat.pow_succ]
      have hb : bitsToNatBE (false :: bs) = bitsToNatBE bs := by
        unfold bitsToNatBE; rw [List.foldl_cons]; simp [bitsToNatBE_foldl]
      rw [hb, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ bs.length)]
  | .b0 :: _, true :: _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: _, false :: _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: ps, true :: bs, acc, v, h => by
    simp only [matchBitVals.go] at h
    obtain ⟨hlen, hbits, hval⟩ := matchBitVals_go_spec ps bs (acc * 2 + 1) v h
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro i bv hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
      | succ j => exact hbits j bv (by simpa using hi)
    · rw [hval, List.length_cons, Nat.pow_succ]
      have hb : bitsToNatBE (true :: bs) = 2 ^ bs.length + bitsToNatBE bs := by
        unfold bitsToNatBE; rw [List.foldl_cons]; simp [bitsToNatBE_foldl]
      rw [hb, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ bs.length),
        ← Nat.mul_assoc, Nat.add_assoc]
  | .wild _ :: ps, b :: bs, acc, v, h => by
    simp only [matchBitVals.go] at h
    obtain ⟨hlen, hbits, hval⟩ := matchBitVals_go_spec ps bs (acc * 2 + if b then 1 else 0) v h
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro i bv hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; trivial
      | succ j => exact hbits j bv (by simpa using hi)
    · rw [hval, List.length_cons, Nat.pow_succ]
      have hb : bitsToNatBE (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + bitsToNatBE bs := by
        unfold bitsToNatBE; rw [List.foldl_cons]; simp [bitsToNatBE_foldl]
      rw [hb, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ bs.length),
        ← Nat.mul_assoc, Nat.add_assoc]

private theorem matchBitVals_spec {pat : List BitVal} {bits : List Bool} {v : Nat}
    (h : matchBitVals pat bits = some v) :
    pat.length = bits.length ∧
    (∀ (i : Nat) (bv : BitVal),
      pat[i]? = some bv →
      match bv with
      | .b0 => bits[i]? = some false
      | .b1 => bits[i]? = some true
      | .wild _ => True) ∧
    v = bitsToNatBE bits := by
  obtain ⟨h1, h2, h3⟩ := matchBitVals_go_spec pat bits 0 v h
  exact ⟨h1, h2, by simpa using h3⟩

private theorem bitsMatchAt_empty (bytes : ByteArray) (off₀ baseBit : Nat) :
    bitsMatchAt bytes off₀ baseBit [] :=
  fun _ _ h => by cases h

private theorem bitsMatchAt_append_bitVals {bytes : ByteArray} {off₀ baseBit : Nat}
    {accBs : List (Option Bool)} {pat : List BitVal} {bits : List Bool} {v : Nat}
    (hacc : bitsMatchAt bytes off₀ baseBit accBs)
    (hread : ∀ (i : Nat) (b : Bool),
      bits[i]? = some b → readBitAt? bytes off₀ (baseBit + accBs.length + i) = some b)
    (hm : matchBitVals pat bits = some v) :
    bitsMatchAt bytes off₀ baseBit (accBs ++ pat.map bitValToOptBool) := by
  obtain ⟨hlen, hpat, _⟩ := matchBitVals_spec hm
  intro i b hi
  by_cases hlt : i < accBs.length
  · rw [List.getElem?_append_left hlt] at hi
    exact hacc i b hi
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_map] at hi
    cases hpi : pat[i - accBs.length]? with
    | none => rw [hpi] at hi; cases hi
    | some bv =>
      rw [hpi] at hi
      have hp := hpat (i - accBs.length) bv hpi
      have hidx : baseBit + accBs.length + (i - accBs.length) = baseBit + i := by omega
      cases bv with
      | b0 =>
        simp only [bitValToOptBool, Option.map_some, Option.some.injEq] at hi
        subst hi
        simpa [hidx] using hread (i - accBs.length) false hp
      | b1 =>
        simp only [bitValToOptBool, Option.map_some, Option.some.injEq] at hi
        subst hi
        simpa [hidx] using hread (i - accBs.length) true hp
      | wild _ => simp [bitValToOptBool] at hi

private theorem bitsMatchAt_shift {bytes : ByteArray} {off₀ baseBit : Nat}
    {ob : Option Bool} {rest : List (Option Bool)}
    (h : bitsMatchAt bytes off₀ baseBit (ob :: rest)) :
    (∀ b : Bool, ob = some b → readBitAt? bytes off₀ baseBit = some b) ∧
    bitsMatchAt bytes off₀ (baseBit + 1) rest :=
  ⟨fun b hb => by subst hb; exact h 0 b rfl,
   fun i b hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) b hi⟩

private theorem bitsMatchAt_cons {bytes : ByteArray} {off₀ baseBit : Nat}
    {ob : Option Bool} {rest : List (Option Bool)}
    (h0 : ∀ b : Bool, ob = some b → readBitAt? bytes off₀ baseBit = some b)
    (hrest : bitsMatchAt bytes off₀ (baseBit + 1) rest) :
    bitsMatchAt bytes off₀ baseBit (ob :: rest) := by
  intro i b hi
  cases i with
  | zero => exact h0 b (Option.some.inj hi)
  | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrest j b hi

private theorem setBitsAt_spec {bytes : ByteArray} (off₀ : Nat) :
    ∀ (bs : List (Option Bool)) (baseBit start : Nat) (vals : List Bool),
      start + vals.length ≤ bs.length →
      bitsMatchAt bytes off₀ baseBit bs →
      (∀ (i : Nat) (b : Bool),
        vals[i]? = some b → readBitAt? bytes off₀ (baseBit + start + i) = some b) →
      ∃ bs', setBitsAt bs start vals = some bs' ∧
        bs'.length = bs.length ∧
        bitsMatchAt bytes off₀ baseBit bs'
  | bs, baseBit, _, [], _, hbs, _ =>
    ⟨bs, by cases bs <;> rfl, rfl, hbs⟩
  | [], _, _, _ :: _, hlen, _, _ => by simp at hlen
  | ob :: rest, baseBit, 0, v :: vs, hlen, hbs, hvals => by
    obtain ⟨h0, hrest⟩ := bitsMatchAt_shift hbs
    have hv0 : readBitAt? bytes off₀ baseBit = some v := by
      simpa using hvals 0 v rfl
    have hvalsR : ∀ (i : Nat) (b : Bool),
        vs[i]? = some b → readBitAt? bytes off₀ ((baseBit + 1) + 0 + i) = some b := by
      intro i b hb
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hvals (i + 1) b hb
    obtain ⟨tl, hset, htlen, htl⟩ :=
      setBitsAt_spec off₀ rest (baseBit + 1) 0 vs (by simpa using hlen) hrest hvalsR
    have hcons : bitsMatchAt bytes off₀ baseBit (some v :: tl) :=
      bitsMatchAt_cons (fun b hb => by cases hb; exact hv0) htl
    cases ob with
    | none =>
      exact ⟨some v :: tl, by simp [setBitsAt, hset], by simp [htlen], hcons⟩
    | some b =>
      have hbv := h0 b rfl
      rw [hv0] at hbv
      injection hbv with hvb
      subst hvb
      exact ⟨some v :: tl, by simp [setBitsAt, hset], by simp [htlen], hcons⟩
  | ob :: rest, baseBit, k + 1, v :: vs, hlen, hbs, hvals => by
    obtain ⟨h0, hrest⟩ := bitsMatchAt_shift hbs
    have hvalsR : ∀ (i : Nat) (b : Bool),
        (v :: vs)[i]? = some b →
        readBitAt? bytes off₀ ((baseBit + 1) + k + i) = some b := by
      intro i b hb
      have hidx : (baseBit + 1) + k + i = baseBit + (k + 1) + i := by omega
      rw [hidx]
      exact hvals i b hb
    obtain ⟨tl, hset, htlen, htl⟩ :=
      setBitsAt_spec off₀ rest (baseBit + 1) k (v :: vs)
        (by simp only [List.length_cons] at hlen ⊢; omega) hrest hvalsR
    exact ⟨ob :: tl, by simp [setBitsAt, hset], by simp [htlen], bitsMatchAt_cons h0 htl⟩

private theorem evalGuard_num_iff {env : FieldEnv} {fld : String} {op : GuardOp}
    {gv : GuardVal} {v : Nat} (hskip : isDecSkipField fld = false)
    (hnum : guardValNum? gv = some v) (heval : evalGuard env fld op gv = true) :
    match op with | .eq => env.get fld = v | .neq => env.get fld ≠ v := by
  unfold evalGuard at heval
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at heval
  cases gv <;> cases op <;> simp_all [guardValNum?]

private theorem evalModrmTail_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"])
    (h : evalModrmTail bytes off env = some (env', off')) :
    env'.get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold evalModrmTail at h; dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases h2 : readUIntLE? bytes off 2 <;> simp [h2] at h
        rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
      · split at h
        · cases h1 : readUIntLE? bytes off 1 <;> simp [h1] at h
          rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
        · split at h
          · cases h2 : readUIntLE? bytes off 2 <;> simp [h2] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · cases h; rfl
    · by_cases hrm : (env.get "RM" == 4) = true
      · simp only [hrm, ↓reduceIte] at h
        cases hrb : readByteAt? bytes off with
        | none => simp only [hrb] at h; cases h
        | some sib =>
          simp only [hrb] at h
          split at h
          · cases h1 : readUIntLE? bytes (off + 1) 1 <;> simp [h1] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · split at h
            · cases h4 : readUIntLE? bytes (off + 1) 4 <;> simp [h4] at h
              rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
            · cases h; simp [FieldEnv.get_set_ne, hk]
      · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h1 : readUIntLE? bytes off 1 <;> simp [h1] at h
          rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
        · split at h
          · cases h4 : readUIntLE? bytes off 4 <;> simp [h4] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · cases h; rfl

private theorem evalPatternNt_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ evalNtModifies nm)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k := by
  unfold evalPatternNt classifyPatternNt at h
  simp only [evalNtModifies] at hk
  cases hcl : classifyNt nm <;> simp only [hcl] at h hk <;> try dsimp only at h hk
  · exact evalModrmTail_preserves bytes off env hk h
  · rename_i vf wf rule
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    cases hevr : evalImmLenRule env rule with
    | mk n w =>
      rw [hevr] at h; dsimp only at h
      cases hr : readUIntLE? bytes off n <;> simp [hr] at h
      rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    split <;> simp [FieldEnv.get_set_ne, hk]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    simp only [List.mem_singleton] at hk
    split <;> simp [FieldEnv.get_set_ne, hk]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    simp only [List.mem_singleton] at hk
    exact FieldEnv.get_set_ne env hk 1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
  · cases h

private theorem evalPatternNt_unknown {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} (h1 : isZeroWidthNt nm = false) (h2 : isVarLenNt nm = false) :
    evalPatternNt bytes off env nm = none := by
  unfold evalPatternNt classifyPatternNt
  simp only [isZeroWidthNt, isVarLenNt] at h1 h2
  cases hcl : classifyNt nm <;> simp only [hcl] at h1 h2 <;> simp_all

private theorem evalPatternNt_zeroWidth {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} {env' : FieldEnv} {off' : Nat}
    (hz : isZeroWidthNt nm = true)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    off' = off := by
  unfold evalPatternNt classifyPatternNt at h
  simp only [isZeroWidthNt] at hz
  cases hcl : classifyNt nm <;> simp only [hcl] at hz h <;>
    simp_all [Option.some.injEq, Prod.mk.injEq]

private theorem evalPatternNt_modrm {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} (hm : isModrmNt nm = true) :
    evalPatternNt bytes off env nm = evalModrmTail bytes off env := by
  unfold evalPatternNt classifyPatternNt
  simp only [isModrmNt] at hm
  cases hcl : classifyNt nm <;> simp only [hcl] at hm <;> simp_all

private theorem evalModrmTail_congr {bytes : ByteArray} {off : Nat} {e₁ e₂ : FieldEnv}
    (hm : e₁.get "MOD" = e₂.get "MOD")
    (hr : e₁.get "RM" = e₂.get "RM")
    (he : e₁.get "EASZ" = e₂.get "EASZ") :
    (evalModrmTail bytes off e₁).map Prod.snd = (evalModrmTail bytes off e₂).map Prod.snd := by
  unfold evalModrmTail; dsimp only; rw [hm, hr, he]
  split
  · rfl
  · split
    · split
      · cases readUIntLE? bytes off 2 <;> rfl
      · split
        · cases readUIntLE? bytes off 1 <;> rfl
        · split
          · cases readUIntLE? bytes off 2 <;> rfl
          · rfl
    · by_cases hrm : (e₂.get "RM" == 4) = true
      · simp only [hrm, ↓reduceIte]
        cases readByteAt? bytes off with
        | none => rfl
        | some _ =>
          dsimp only; split
          · cases readUIntLE? bytes (off + 1) 1 <;> rfl
          · split
            · cases readUIntLE? bytes (off + 1) 4 <;> rfl
            · rfl
      · simp only [hrm, Bool.false_eq_true, ↓reduceIte]
        split
        · cases readUIntLE? bytes off 1 <;> rfl
        · split
          · cases readUIntLE? bytes off 4 <;> rfl
          · rfl

private theorem PostModrmWitness_unique {k ms mw rs rw : Nat}
    {pb₁ pb₂ : List (Option Bool)} {bytes : ByteArray} {off₀ : Nat} {env₁ : FieldEnv}
    (h1 : PostModrmWitness (some k) (some (ms, mw)) (some (rs, rw)) true pb₁ bytes off₀ env₁)
    (h2 : PostModrmWitness (some k) (some (ms, mw)) (some (rs, rw)) true pb₂ bytes off₀ env₁) :
    ∃ offPost,
      bitsMatchAt bytes offPost 0 pb₁ ∧ bitsMatchAt bytes offPost 0 pb₂ := by
  rcases h1 with ⟨bm1, br1, off1, hbm1L, hbm1R, hbr1L, hbr1R, ⟨e1, ep1, hm1, hr1, he1, hev1⟩,
    hpb1⟩
  rcases h2 with ⟨bm2, br2, off2, hbm2L, hbm2R, hbr2L, hbr2R, ⟨e2, ep2, hm2, hr2, he2, hev2⟩,
    hpb2⟩
  have hbmEq : bm1 = bm2 := by
    apply List.ext_getElem (hbm1L.trans hbm2L.symm)
    intro i hi1 hi2
    have ha := hbm1R i bm1[i] (List.getElem?_eq_getElem hi1)
    have hb := hbm2R i bm2[i] (List.getElem?_eq_getElem hi2)
    rw [ha] at hb; exact Option.some.inj hb
  have hbrEq : br1 = br2 := by
    apply List.ext_getElem (hbr1L.trans hbr2L.symm)
    intro i hi1 hi2
    have ha := hbr1R i br1[i] (List.getElem?_eq_getElem hi1)
    have hb := hbr2R i br2[i] (List.getElem?_eq_getElem hi2)
    rw [ha] at hb; exact Option.some.inj hb
  have hcon := evalModrmTail_congr (bytes := bytes) (off := off₀ + k) (e₁ := e1) (e₂ := e2)
    (by rw [hm1, hm2, hbmEq]) (by rw [hr1, hr2, hbrEq]) (by rw [he1, he2])
  rw [hev1, hev2] at hcon
  simp only [Option.map_some, Option.some.injEq] at hcon
  subst hcon
  exact ⟨off1, hpb1, hpb2⟩

private def SigAcc.Sat (acc : SigAcc) (bytes : ByteArray) (off₀ bitPos off : Nat)
    (bitBuf : List Bool) (env env₁ : FieldEnv) : Prop :=
  acc.unsat = false ∧
  (if !acc.stoppedBits then
     acc.inPostModrm = false ∧
     bitPos = acc.bits.length ∧ BitCursorInv bytes off₀ bitPos off bitBuf
   else True) ∧
  (if acc.inPostModrm then
     match acc.preModrmLen?, acc.modCap?, acc.rmCap?, acc.easzClean with
     | some k, some (ms, mw), some (rs, rw), true =>
       ∃ (bitsM bitsR : List Bool) (offPost : Nat),
         bitsM.length = mw ∧
         (∀ (i : Nat) (b : Bool), bitsM[i]? = some b →
           readBitAt? bytes off₀ (ms + i) = some b) ∧
         bitsR.length = rw ∧
         (∀ (i : Nat) (b : Bool), bitsR[i]? = some b →
           readBitAt? bytes off₀ (rs + i) = some b) ∧
         (∃ envDummy envPost,
           envDummy.get "MOD" = bitsToNatBE bitsM ∧
           envDummy.get "RM" = bitsToNatBE bitsR ∧
           envDummy.get "EASZ" = env₁.get "EASZ" ∧
           evalModrmTail bytes (off₀ + k) envDummy = some (envPost, offPost)) ∧
         BitCursorInv bytes offPost acc.postModrmBits.length off bitBuf ∧
         bitsMatchAt bytes offPost 0 acc.postModrmBits
     | _, _, _, _ => False
   else
     PostModrmWitness acc.preModrmLen? acc.modCap? acc.rmCap? acc.easzClean
       acc.postModrmBits bytes off₀ env₁) ∧
  bitsMatchAt bytes off₀ 0 acc.bits ∧
  (∀ nb ∈ acc.notBits, notBitsSatisfied bytes off₀ nb) ∧
  (∀ p ∈ acc.envEq, env₁.get p.1 = p.2) ∧
  (∀ p ∈ acc.envNeq, env₁.get p.1 ≠ p.2) ∧
  (∀ f, f ∉ acc.dirty → env.get f = env₁.get f) ∧
  (∀ f s w, assocLookup? acc.caps f = some (s, w) →
    s + w ≤ acc.bits.length ∧
    ∃ bits, bits.length = w ∧
      (∀ (i : Nat) (b : Bool), bits[i]? = some b → readBitAt? bytes off₀ (s + i) = some b) ∧
      env.get f = bitsToNatBE bits)

private theorem sigAcc_postModrmSaved {acc : SigAcc} {bytes : ByteArray} {off₀ bitPos off : Nat}
    {bitBuf : List Bool} {env env₁ : FieldEnv}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁) :
    PostModrmWitness acc.preModrmLen? acc.modCap? acc.rmCap? acc.easzClean
      acc.postModrmBits bytes off₀ env₁ := by
  have hp := hsat.2.2.1
  by_cases hip : acc.inPostModrm = true
  · simp only [hip, ↓reduceIte] at hp
    unfold PostModrmWitness
    cases hp1 : acc.preModrmLen? <;> cases hp2 : acc.modCap? <;>
      cases hp3 : acc.rmCap? <;> cases hp4 : acc.easzClean
    all_goals simp only [hp1, hp2, hp3, hp4] at hp ⊢
    all_goals first | trivial | {
      rcases hp with ⟨bm, br, op, h1, h2, h3, h4, h5, _, h7⟩
      exact ⟨bm, br, op, h1, h2, h3, h4, h5, h7⟩
    }
  · simp only [Bool.not_eq_true] at hip
    simp only [hip, Bool.false_eq_true, ↓reduceIte] at hp
    exact hp

private theorem applyGuardToAcc_sound {acc : SigAcc} {bytes : ByteArray}
    {off₀ bitPos off : Nat} {bitBuf : List Bool} {env env₁ : FieldEnv}
    {fld : String} {op : GuardOp} {gv : GuardVal}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁)
    (hev : evalGuard env fld op gv = true) :
    SigAcc.Sat (applyGuardToAcc acc fld op gv) bytes off₀ bitPos off bitBuf env env₁ := by
  rcases hsat with ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  unfold applyGuardToAcc
  by_cases hskip : (acc.unsat || isDecSkipField fld) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hskip
    simp only [hskip.1, hskip.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases hgv : guardValNum? gv with
    | none => exact ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
    | some v =>
      dsimp only
      have hnum := evalGuard_num_iff hskip.2 hgv hev
      cases hcap : assocLookup? acc.caps fld with
      | some sw =>
        rcases sw with ⟨start, w⟩
        dsimp only
        obtain ⟨hle, bits, hlen, hread, henv⟩ := hcaps fld start w hcap
        have hlt2 : bitsToNatBE bits < 2 ^ w := hlen ▸ bitsToNatBE_lt bits
        by_cases hvlt : v < 2 ^ w
        · simp only [hvlt, ↓reduceIte]
          cases op with
          | eq =>
            simp only at hnum
            have hbEq : bits = natToBools w v := by
              rw [← hlen]; exact bitsToNatBE_eq_natToBools bits (henv.symm.trans hnum)
            have hread' : ∀ (i : Nat) (b : Bool),
                (natToBools w v)[i]? = some b →
                readBitAt? bytes off₀ (0 + start + i) = some b := by
              intro i b hb; rw [← hbEq] at hb; simpa using hread i b hb
            obtain ⟨bs', hset, hbsL, hbsSat⟩ := setBitsAt_spec off₀ acc.bits 0 start
              (natToBools w v) (by rw [natToBools_length]; exact hle) hbits hread'
            simp only [hset]
            unfold SigAcc.Sat; dsimp only
            refine ⟨rfl, ?_, hpm, hbsSat, hnot, heq, hneq, hdirty, ?_⟩
            · by_cases hs : (!acc.stoppedBits) = true
              · simp only [hs, ↓reduceIte] at hstop ⊢
                exact ⟨hstop.1, hstop.2.1.trans hbsL.symm, hstop.2.2⟩
              · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            · intro f s' w' hf
              obtain ⟨hle', r⟩ := hcaps f s' w' hf
              exact ⟨hbsL.symm ▸ hle', r⟩
          | neq =>
            simp only at hnum
            have hneBits : bits ≠ natToBools w v := by
              intro heqB; apply hnum; rw [henv, heqB]; exact bitsToNatBE_natToBools hvlt
            have hdiff : ∃ (i : Nat) (hi : i < w),
                bits[i]'(by omega) ≠ (natToBools w v)[i]'(by rw [natToBools_length]; exact hi) := by
              apply Classical.byContradiction
              intro hnone; apply hneBits
              apply List.ext_getElem (by rw [hlen, natToBools_length])
              intro i hi1 _; apply Classical.byContradiction
              intro hne; exact hnone ⟨i, by omega, hne⟩
            rcases hdiff with ⟨i, hi, hne⟩
            have hbi : bits[i]? = some (bits[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
            have hni : (natToBools w v)[i]? = some ((natToBools w v)[i]'(by
                rw [natToBools_length]; exact hi)) :=
              List.getElem?_eq_getElem (by rw [natToBools_length]; exact hi)
            have hnotSat : notBitsSatisfied bytes off₀ (start, natToBools w v) :=
              ⟨i, _, hni, by rw [hread i _ hbi]; intro heqB; exact hne (Option.some.inj heqB)⟩
            unfold SigAcc.Sat; dsimp only
            refine ⟨rfl, hstop, hpm, hbits, ?_, heq, hneq, hdirty, hcaps⟩
            intro nb hnb
            rcases List.mem_cons.mp hnb with rfl | hrest
            · exact hnotSat
            · exact hnot nb hrest
        · simp only [hvlt, ↓reduceIte]
          cases op with
          | eq => simp only at hnum; omega
          | neq => exact ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
      | none =>
        dsimp only
        by_cases hd : acc.dirty.contains fld = true
        · simp only [hd, ↓reduceIte]
          exact ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
        · have hnotD : fld ∉ acc.dirty := fun hm => hd (List.contains_iff_mem.mpr hm)
          have hfeq : env.get fld = env₁.get fld := hdirty fld hnotD
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          cases op with
          | eq =>
            simp only at hnum
            dsimp only
            have hv1 : env₁.get fld = v := hfeq.symm.trans hnum
            have hnn : envNeqHas acc.envNeq fld v = false := by
              cases htr : envNeqHas acc.envNeq fld v with
              | false => rfl
              | true =>
                simp only [envNeqHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at htr
                rcases htr with ⟨p, hpmem, hp1, hp2⟩
                have hpne := hneq p hpmem
                rw [hp1, hp2, hv1] at hpne; exact absurd rfl hpne
            have hnone :
                { acc with unsat := false, envEq := assocInsert fld v acc.envEq }.Sat
                  bytes off₀ bitPos off bitBuf env env₁ := by
              unfold SigAcc.Sat; dsimp only
              refine ⟨rfl, hstop, hpm, hbits, hnot, ?_, hneq, hdirty, hcaps⟩
              intro p hp
              unfold assocInsert at hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact hv1
              · exact heq p (assocErase_mem_subset hrest)
            cases hlu : assocLookup? acc.envEq fld with
            | none =>
              simp only [hnn, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              exact hnone
            | some v' =>
              have hv' := heq (fld, v') (assocLookup?_mem hlu)
              dsimp only at hv'
              simp only [hv'.symm.trans hv1, bne_self_eq_false, hnn, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte]
              exact hnone
          | neq =>
            simp only at hnum
            dsimp only
            have hv1 : env₁.get fld ≠ v := by rwa [← hfeq]
            have hneqRes :
                { acc with unsat := false, envNeq := (fld, v) :: acc.envNeq }.Sat
                  bytes off₀ bitPos off bitBuf env env₁ := by
              unfold SigAcc.Sat; dsimp only
              refine ⟨rfl, hstop, hpm, hbits, hnot, heq, ?_, hdirty, hcaps⟩
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact hv1
              · exact hneq p hrest
            cases hlu : assocLookup? acc.envEq fld with
            | none =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hneqRes
            | some v' =>
              have hv' := heq (fld, v') (assocLookup?_mem hlu)
              dsimp only at hv'
              simp only [beq_eq_false_iff_ne.mpr (fun he => hv1 (hv'.trans he)),
                Bool.false_eq_true, ↓reduceIte]
              exact hneqRes

private theorem stepSigTok_bits_sound {acc : SigAcc} {bytes : ByteArray}
    {off₀ bitPos off off' : Nat} {bitBuf buf' : List Bool} {env env₁ : FieldEnv}
    {bs : List BitVal} {bits : List Bool} {v : Nat}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁)
    (htk : takeBits bytes off bitBuf bs.length = some (bits, off', buf'))
    (hm : matchBitVals bs bits = some v) :
    SigAcc.Sat (stepSigTok acc (.bits bs)) bytes off₀ (bitPos + bs.length) off' buf' env env₁ := by
  rcases hsat with ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  unfold stepSigTok
  simp only [huns, Bool.false_eq_true, ↓reduceIte]
  by_cases hst : (!acc.stoppedBits) = true
  · simp only [hst, ↓reduceIte] at hstop ⊢
    obtain ⟨_, hreadB, hcur'⟩ := takeBits_cursor bs.length bitPos off bitBuf hstop.2.2 htk
    have hread' : ∀ (i : Nat) (b : Bool),
        bits[i]? = some b → readBitAt? bytes off₀ (0 + acc.bits.length + i) = some b := by
      intro i b hb; simpa [hstop.2.1] using hreadB i b hb
    have hbits' := bitsMatchAt_append_bitVals hbits hread' hm
    unfold SigAcc.Sat; dsimp only
    simp only [hst, hstop.1, Bool.false_eq_true, ↓reduceIte] at hpm ⊢
    refine ⟨by simp, ⟨trivial, by simp [hstop.2.1], by simpa [hstop.2.1] using hcur'⟩,
      hpm, hbits', hnot, heq, hneq, hdirty, ?_⟩
    · intro f s w hf
      obtain ⟨hle, r⟩ := hcaps f s w hf
      exact ⟨by simp; omega, r⟩
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    by_cases hip : acc.inPostModrm = true
    · simp only [hip, ↓reduceIte] at hpm ⊢
      unfold SigAcc.Sat; dsimp only
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      cases hp1 : acc.preModrmLen? <;> cases hp2 : acc.modCap? <;>
        cases hp3 : acc.rmCap? <;> cases hp4 : acc.easzClean
      all_goals simp only [hp1, hp2, hp3, hp4] at hpm ⊢
      case some.some.some.true k ms rs =>
        rcases ms with ⟨ms, mw⟩; rcases rs with ⟨rs, rw⟩
        rcases hpm with ⟨bm, br, op, hbmL, hbmR, hbrL, hbrR, hevM, hcurP, hpb⟩
        obtain ⟨_, hreadB, hcurP'⟩ :=
          takeBits_cursor bs.length acc.postModrmBits.length off bitBuf hcurP htk
        have hread' : ∀ (i : Nat) (b : Bool),
            bits[i]? = some b →
            readBitAt? bytes op (0 + acc.postModrmBits.length + i) = some b := by
          intro i b hb; simpa using hreadB i b hb
        have hpb' := bitsMatchAt_append_bitVals hpb hread' hm
        exact ⟨trivial, trivial,
          ⟨bm, br, op, hbmL, hbmR, hbrL, hbrR, hevM,
            by simpa [List.length_append, List.length_map] using hcurP', hpb'⟩,
          hbits, hnot, heq, hneq, hdirty, hcaps⟩
      all_goals cases hpm
    · simp only [Bool.not_eq_true] at hip
      simp only [hip, Bool.false_eq_true, ↓reduceIte] at hpm ⊢
      unfold SigAcc.Sat
      simp only [hst, hip, Bool.false_eq_true, ↓reduceIte]
      exact ⟨huns, trivial, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩

private theorem stepSigTok_capture_sound {acc : SigAcc} {bytes : ByteArray}
    {off₀ bitPos off off' : Nat} {bitBuf buf' : List Bool} {env env₁ : FieldEnv}
    {fld : String} {bs : List BitVal} {bits : List Bool} {v : Nat}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁)
    (htk : takeBits bytes off bitBuf bs.length = some (bits, off', buf'))
    (hm : matchBitVals bs bits = some v) :
    let env' := if fld == "MOD" then (env.set fld v).set "MOD3" (if v == 3 then 1 else 0)
                else env.set fld v
    SigAcc.Sat (stepSigTok acc (.capture fld bs)) bytes off₀ (bitPos + bs.length) off' buf'
      env' env₁ := by
  intro env'
  have hsp := matchBitVals_spec hm
  have hsaved := sigAcc_postModrmSaved hsat
  rcases hsat with ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  have hdirtyOk : ∀ f, f ∉ (if fld == "MOD" then "MOD3" :: fld :: acc.dirty else fld :: acc.dirty) →
      env'.get f = env₁.get f := by
    intro f hf
    by_cases hmod : fld == "MOD"
    · simp only [hmod, ↓reduceIte, List.mem_cons, not_or] at hf
      simp only [env', hmod, ↓reduceIte]
      rw [FieldEnv.get_set_ne _ hf.1, FieldEnv.get_set_ne _ hf.2.1]
      exact hdirty f hf.2.2
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or] at hf
      simp only [env', hmod, Bool.false_eq_true, ↓reduceIte]
      rw [FieldEnv.get_set_ne _ hf.1]
      exact hdirty f hf.2
  have hcapsBase : ∀ f s w,
      assocLookup? (if fld == "MOD" then assocErase "MOD3" acc.caps else acc.caps) f =
        some (s, w) →
      f ≠ fld ∧ (fld == "MOD" → f ≠ "MOD3") →
      s + w ≤ acc.bits.length ∧
      ∃ bits0, bits0.length = w ∧
        (∀ (i : Nat) (b : Bool), bits0[i]? = some b → readBitAt? bytes off₀ (s + i) = some b) ∧
        env'.get f = bitsToNatBE bits0 := by
    intro f s w hlu ⟨hneF, hneM⟩
    have hlu0 : assocLookup? acc.caps f = some (s, w) := by
      by_cases hmod : fld == "MOD"
      · simp only [hmod, ↓reduceIte] at hlu
        rwa [assocLookup?_erase_ne (hneM hmod).symm] at hlu
      · simpa [hmod] using hlu
    obtain ⟨hle, bits0, hlen0, hread0, henv0⟩ := hcaps f s w hlu0
    refine ⟨hle, bits0, hlen0, hread0, ?_⟩
    by_cases hmod : fld == "MOD"
    · simp only [env', hmod, ↓reduceIte]
      rw [FieldEnv.get_set_ne _ (hneM hmod), FieldEnv.get_set_ne _ hneF, henv0]
    · simp only [env', hmod, Bool.false_eq_true, ↓reduceIte]
      rw [FieldEnv.get_set_ne _ hneF, henv0]
  unfold stepSigTok
  simp only [huns, Bool.false_eq_true, ↓reduceIte]
  by_cases hst : (!acc.stoppedBits) = true
  · simp only [hst, ↓reduceIte] at hstop ⊢
    obtain ⟨_, hreadB, hcur'⟩ := takeBits_cursor bs.length bitPos off bitBuf hstop.2.2 htk
    have hread' : ∀ (i : Nat) (b : Bool),
        bits[i]? = some b → readBitAt? bytes off₀ (0 + acc.bits.length + i) = some b := by
      intro i b hb; simpa [hstop.2.1] using hreadB i b hb
    have hbits' := bitsMatchAt_append_bitVals hbits hread' hm
    unfold SigAcc.Sat; dsimp only
    simp only [hst, hstop.1, Bool.false_eq_true, ↓reduceIte] at hpm ⊢
    refine ⟨by simp, ⟨trivial, by simp [hstop.2.1], by simpa [hstop.2.1] using hcur'⟩, hpm, hbits',
      hnot, heq, hneq, hdirtyOk, ?_⟩
    · intro f s w hf
      by_cases hfe : f = fld
      · subst hfe
        rw [assocLookup?_insert_eq] at hf
        injection hf with hpair; injection hpair with hs hw; subst hs hw
        refine ⟨by simp, bits, hsp.1.symm, ?_, ?_⟩
        · intro i b hb; simpa [hstop.2.1] using hreadB i b hb
        · by_cases hmod : f == "MOD"
          · have hne : f ≠ "MOD3" := fun h => by rw [h] at hmod; cases hmod
            simp only [env', hmod, ↓reduceIte]
            rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_same]; exact hsp.2.2
          · simp only [env', hmod, Bool.false_eq_true, ↓reduceIte, FieldEnv.get_set_same]
            exact hsp.2.2
      · rw [assocLookup?_insert_ne (Ne.symm hfe)] at hf
        have hneM : fld == "MOD" → f ≠ "MOD3" := by
          intro hm heqM; subst heqM
          simp only [hm, ↓reduceIte] at hf
          rw [assocLookup?_erase_eq] at hf; cases hf
        obtain ⟨hle0, r⟩ := hcapsBase f s w hf ⟨hfe, hneM⟩
        exact ⟨by simp; omega, r⟩
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    unfold SigAcc.Sat; dsimp only
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, trivial, hsaved, hbits, hnot, heq, hneq, hdirtyOk, ?_⟩
    · intro f s w hf
      have hneF : f ≠ fld := by
        intro heqF; rw [heqF] at hf
        by_cases hmod : fld == "MOD"
        · simp only [hmod, ↓reduceIte] at hf
          rw [assocLookup?_erase_eq] at hf; cases hf
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hf
          rw [assocLookup?_erase_eq] at hf; cases hf
      rw [assocLookup?_erase_ne (Ne.symm hneF)] at hf
      have hneM : fld == "MOD" → f ≠ "MOD3" := by
        intro hm heqM; subst heqM
        simp only [hm, ↓reduceIte] at hf
        rw [assocLookup?_erase_eq] at hf; cases hf
      exact hcapsBase f s w hf ⟨hneF, hneM⟩

private theorem stepSigTok_captureEq_sound {acc : SigAcc} {bytes : ByteArray}
    {off₀ bitPos off off' : Nat} {bitBuf buf' : List Bool} {env env₁ : FieldEnv}
    {fld : String} {bs : List BitVal} {op : GuardOp} {gv : GuardVal}
    {bits : List Bool} {v : Nat}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁)
    (htk : takeBits bytes off bitBuf bs.length = some (bits, off', buf'))
    (hm : matchBitVals bs bits = some v)
    (hev : evalGuard (env.set fld v) fld op gv = true) :
    SigAcc.Sat (stepSigTok acc (.captureEq fld bs op gv)) bytes off₀
      (bitPos + bs.length) off' buf' (env.set fld v) env₁ := by
  have hsp := matchBitVals_spec hm
  have hsaved := sigAcc_postModrmSaved hsat
  rcases hsat with ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  have hdirtyOk : ∀ f, f ∉ (fld :: acc.dirty) → (env.set fld v).get f = env₁.get f := by
    intro f hf; simp only [List.mem_cons, not_or] at hf
    rw [FieldEnv.get_set_ne _ hf.1]; exact hdirty f hf.2
  have hcapsBase : ∀ f s w, assocLookup? acc.caps f = some (s, w) → f ≠ fld →
      s + w ≤ acc.bits.length ∧
      ∃ bits0, bits0.length = w ∧
        (∀ (i : Nat) (b : Bool), bits0[i]? = some b → readBitAt? bytes off₀ (s + i) = some b) ∧
        (env.set fld v).get f = bitsToNatBE bits0 := by
    intro f s w hlu hne
    obtain ⟨hle, bits0, hlen0, hread0, henv0⟩ := hcaps f s w hlu
    exact ⟨hle, bits0, hlen0, hread0, by rw [FieldEnv.get_set_ne _ hne, henv0]⟩
  unfold stepSigTok
  simp only [huns, Bool.false_eq_true, ↓reduceIte]
  apply applyGuardToAcc_sound _ hev
  by_cases hst : (!acc.stoppedBits) = true
  · simp only [hst, ↓reduceIte] at hstop ⊢
    obtain ⟨_, hreadB, hcur'⟩ := takeBits_cursor bs.length bitPos off bitBuf hstop.2.2 htk
    have hread' : ∀ (i : Nat) (b : Bool),
        bits[i]? = some b → readBitAt? bytes off₀ (0 + acc.bits.length + i) = some b := by
      intro i b hb; simpa [hstop.2.1] using hreadB i b hb
    have hbits' := bitsMatchAt_append_bitVals hbits hread' hm
    unfold SigAcc.Sat; dsimp only
    simp only [hst, hstop.1, Bool.false_eq_true, ↓reduceIte] at hpm ⊢
    refine ⟨by simp, ⟨trivial, by simp [hstop.2.1], by simpa [hstop.2.1] using hcur'⟩, hpm, hbits',
      hnot, heq, hneq, hdirtyOk, ?_⟩
    · intro f s w hf
      by_cases hfe : f = fld
      · subst hfe
        rw [assocLookup?_insert_eq] at hf
        injection hf with hpair; injection hpair with hs hw; subst hs hw
        refine ⟨by simp, bits, hsp.1.symm, ?_, ?_⟩
        · intro i b hb; simpa [hstop.2.1] using hreadB i b hb
        · simp [FieldEnv.get_set_same, hsp.2.2]
      · rw [assocLookup?_insert_ne (Ne.symm hfe)] at hf
        obtain ⟨hle0, r⟩ := hcapsBase f s w hf hfe
        exact ⟨by simp; omega, r⟩
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    unfold SigAcc.Sat; dsimp only
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, trivial, hsaved, hbits, hnot, heq, hneq, hdirtyOk, ?_⟩
    · intro f s w hf
      have hneF : f ≠ fld := by
        intro heqF; rw [heqF] at hf; rw [assocLookup?_erase_eq] at hf; cases hf
      rw [assocLookup?_erase_ne (Ne.symm hneF)] at hf
      exact hcapsBase f s w hf hneF

private theorem stepSigTok_ntCall_sound {acc : SigAcc} {bytes : ByteArray}
    {off₀ bitPos off off' : Nat} {env env' env₁ : FieldEnv}
    {nm : String} {arg : Option String}
    (hsat : SigAcc.Sat acc bytes off₀ bitPos off [] env env₁)
    (hnt : evalPatternNt bytes off env nm = some (env', off')) :
    SigAcc.Sat (stepSigTok acc (.ntCall nm arg)) bytes off₀ bitPos off' [] env' env₁ := by
  have hsaved := sigAcc_postModrmSaved hsat
  rcases hsat with ⟨huns, hstop, hpm, hbits, hnot, heq, hneq, hdirty, hcaps⟩
  have hmod8 : (!acc.stoppedBits && acc.bits.length % 8 != 0) = false := by
    by_cases hst : (!acc.stoppedBits) = true
    · simp only [hst, ↓reduceIte] at hstop
      have hlen0 : acc.bits.length % 8 = 0 := by
        rw [← hstop.2.1]; exact (BitCursorInv_empty_mod hstop.2.2).1
      simp [hst, hlen0]
    · simp [hst]
  have hknown : (!isZeroWidthNt nm && !isVarLenNt nm) = false := by
    cases hbad : (!isZeroWidthNt nm && !isVarLenNt nm) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
      rw [evalPatternNt_unknown hbad.1 hbad.2] at hnt; cases hnt
  have hdirty1 : ∀ f, f ∉ evalNtModifies nm ++ acc.dirty → env'.get f = env₁.get f := by
    intro f hf; rw [List.mem_append, not_or] at hf
    exact (evalPatternNt_preserves bytes off env nm hf.1 hnt).trans (hdirty f hf.2)
  have hcaps1 : ∀ f s w,
      assocLookup? ((evalNtModifies nm).foldl (fun cs m => assocErase m cs) acc.caps) f =
        some (s, w) →
      s + w ≤ acc.bits.length ∧
      ∃ bits0, bits0.length = w ∧
        (∀ (i : Nat) (b : Bool), bits0[i]? = some b → readBitAt? bytes off₀ (s + i) = some b) ∧
        env'.get f = bitsToNatBE bits0 := by
    intro f s w hlu
    have hnotM : f ∉ evalNtModifies nm := by
      intro hm; rw [foldl_assocErase_mem (evalNtModifies nm) acc.caps hm] at hlu; cases hlu
    rw [foldl_assocErase_not_mem (evalNtModifies nm) acc.caps hnotM] at hlu
    obtain ⟨hle, bits0, hlen0, hread0, henv0⟩ := hcaps f s w hlu
    exact ⟨hle, bits0, hlen0, hread0,
      (evalPatternNt_preserves bytes off env nm hnotM hnt).trans henv0⟩
  unfold stepSigTok
  simp only [huns, Bool.false_eq_true, ↓reduceIte, hmod8, hknown]
  by_cases hzw : isZeroWidthNt nm = true
  · simp only [hzw, ↓reduceIte]
    have hoff' := evalPatternNt_zeroWidth hzw hnt; subst hoff'
    unfold SigAcc.Sat; dsimp only
    exact ⟨by simp, hstop, hpm, hbits, hnot, heq, hneq, hdirty1, hcaps1⟩
  · simp only [hzw, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : isModrmNt nm = true ∧ (!acc.stoppedBits) = true
    · simp only [hcond.1, hcond.2, Bool.and_self, ↓reduceIte]
      simp only [hcond.2, ↓reduceIte] at hstop
      have hoffEq := (BitCursorInv_empty_mod hstop.2.2).2
      rw [hstop.2.1] at hoffEq
      have hmTail : evalModrmTail bytes (off₀ + acc.bits.length / 8) env = some (env', off') := by
        rw [← hoffEq, ← evalPatternNt_modrm hcond.1]; exact hnt
      by_cases htrack :
          (!acc.dirty.contains "EASZ" && (assocLookup? acc.caps "MOD").isSome &&
            (assocLookup? acc.caps "RM").isSome) = true
      · simp only [htrack, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrack
        cases hmC : assocLookup? acc.caps "MOD" with
        | none => simp [hmC] at htrack
        | some mc =>
          cases hrC : assocLookup? acc.caps "RM" with
          | none => simp [hrC] at htrack
          | some rc =>
            rcases mc with ⟨ms, mw⟩; rcases rc with ⟨rs, rw⟩
            obtain ⟨_, bitsM, hbmL, hbmR, henvM⟩ := hcaps "MOD" ms mw hmC
            obtain ⟨_, bitsR, hbrL, hbrR, henvR⟩ := hcaps "RM" rs rw hrC
            have heaszClean : "EASZ" ∉ acc.dirty := fun hm =>
              absurd (List.contains_iff_mem.mpr hm) (by rw [htrack.1.1]; simp)
            unfold SigAcc.Sat; dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, trivial,
              ⟨bitsM, bitsR, off', hbmL, hbmR, hbrL, hbrR,
                ⟨env, env', henvM, henvR, hdirty "EASZ" heaszClean, hmTail⟩,
                by unfold BitCursorInv; simp,
                bitsMatchAt_empty bytes off' 0⟩,
              hbits, hnot, heq, hneq, hdirty1, hcaps1⟩
      · simp only [htrack, Bool.false_eq_true, ↓reduceIte]
        unfold SigAcc.Sat; dsimp only
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial, hsaved, hbits, hnot, heq, hneq, hdirty1, hcaps1⟩
    · have hcondF : (isModrmNt nm && !acc.stoppedBits) = false := by
        cases h1 : isModrmNt nm <;> cases h2 : (!acc.stoppedBits) <;> simp_all
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      unfold SigAcc.Sat; dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, hsaved, hbits, hnot, heq, hneq, hdirty1, hcaps1⟩

private theorem matchPatToks_sigAcc (bytes : ByteArray) (off₀ : Nat) :
    ∀ (toks : List PatTok) (acc : SigAcc) (env env₁ env₂ : FieldEnv)
      (off len bitPos : Nat) (bitBuf : List Bool),
      SigAcc.Sat acc bytes off₀ bitPos off bitBuf env env₁ →
      matchPatToks bytes toks env off bitBuf = some (env₂, len) →
      let accEnd := toks.foldl stepSigTok acc
      accEnd.unsat = false ∧
      bitsMatchAt bytes off₀ 0 accEnd.bits ∧
      (∀ nb ∈ accEnd.notBits, notBitsSatisfied bytes off₀ nb) ∧
      (∀ p ∈ accEnd.envEq, env₁.get p.1 = p.2) ∧
      (∀ p ∈ accEnd.envNeq, env₁.get p.1 ≠ p.2) ∧
      (if !accEnd.stoppedBits then accEnd.bits.length % 8 = 0 else True) ∧
      PostModrmWitness accEnd.preModrmLen? accEnd.modCap? accEnd.rmCap? accEnd.easzClean
        accEnd.postModrmBits bytes off₀ env₁
  | [], acc, env, env₁, env₂, off, len, bitPos, bitBuf, hsat, h => by
    simp only [matchPatToks] at h
    split at h
    · next hbe =>
      have hnil : bitBuf = [] := List.isEmpty_iff.mp hbe
      subst hnil
      simp only [List.foldl_nil]
      have hsaved := sigAcc_postModrmSaved hsat
      rcases hsat with ⟨huns, hstop, _, hbits, hnot, heq, hneq, _⟩
      refine ⟨huns, hbits, hnot, heq, hneq, ?_, hsaved⟩
      by_cases hst : (!acc.stoppedBits) = true
      · simp only [hst, ↓reduceIte] at hstop ⊢
        rw [← hstop.2.1]; exact (BitCursorInv_empty_mod hstop.2.2).1
      · simp [hst]
    · cases h
  | tok :: rest, acc, env, env₁, env₂, off, len, bitPos, bitBuf, hsat, h => by
    simp only [List.foldl_cons]
    cases tok with
    | bits bs =>
      simp only [matchPatToks] at h
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some _ =>
          rw [hm] at h
          exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.bits bs))
            env env₁ env₂ r1.2.1 len (bitPos + bs.length) r1.2.2
            (stepSigTok_bits_sound hsat htk hm) h
    | capture fld bs =>
      simp only [matchPatToks] at h
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some _ =>
          rw [hm] at h
          exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.capture fld bs))
            _ env₁ env₂ r1.2.1 len (bitPos + bs.length) r1.2.2
            (stepSigTok_capture_sound hsat htk hm) h
    | captureEq fld bs op gv =>
      simp only [matchPatToks] at h
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h; dsimp only at h
          split at h
          · next hev =>
            exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.captureEq fld bs op gv))
              (env.set fld v) env₁ env₂ r1.2.1 len (bitPos + bs.length) r1.2.2
              (stepSigTok_captureEq_sound hsat htk hm hev) h
          · cases h
    | guard fld op gv =>
      simp only [matchPatToks] at h
      split at h
      · next hev =>
        have hsat' : SigAcc.Sat (stepSigTok acc (.guard fld op gv)) bytes off₀ bitPos off
            bitBuf env env₁ := by
          unfold stepSigTok; simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact applyGuardToAcc_sound hsat hev
        exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.guard fld op gv))
          env env₁ env₂ off len bitPos bitBuf hsat' h
      · cases h
    | ntCall nm arg =>
      simp only [matchPatToks] at h
      split at h
      · cases h
      · next hbe =>
        have hnil : bitBuf = [] := List.isEmpty_iff.mp (by simpa using hbe)
        subst hnil
        cases hnt : evalPatternNt bytes off env nm with
        | none => rw [hnt] at h; cases h
        | some r1 =>
          rw [hnt] at h
          exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.ntCall nm arg))
            r1.1 env₁ env₂ r1.2 len bitPos [] (stepSigTok_ntCall_sound hsat hnt) h
    | range _ _ _ => simp [matchPatToks] at h
    | «macro» _ => simp [matchPatToks] at h
    | otherwise => simp [matchPatToks] at h
    | reset => simp [matchPatToks] at h
    | encDelete => simp [matchPatToks] at h

private theorem bitsMatchExact_false_of_sat {bytes : ByteArray} {off₀ : Nat}
    {merged : List (Option Bool)} {nb : Nat × List Bool}
    (hm : bitsMatchAt bytes off₀ 0 merged)
    (hnb : notBitsSatisfied bytes off₀ nb) :
    bitsMatchExact merged nb.1 nb.2 = false := by
  rcases hnb with ⟨i, b, hbi, hne⟩
  suffices hgen : ∀ (start : Nat) (vs : List Bool) (j : Nat) (b' : Bool),
      vs[j]? = some b' → readBitAt? bytes off₀ (start + j) ≠ some b' →
      bitsMatchExact merged start vs = false from
    hgen nb.1 nb.2 i b hbi hne
  intro start vs
  induction vs generalizing start with
  | nil => intro j _ hb; cases hb
  | cons v rest ih =>
    intro j b' hbj hne'
    unfold bitsMatchExact
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hbj; subst hbj
      cases hget : merged[start]? with
      | none => rfl
      | some ob =>
        cases ob with
        | none => rfl
        | some b0 =>
          have hm0 := hm start b0 hget
          have hbv : b0 ≠ v := fun he => hne' (by simpa [he] using hm0)
          simp [beq_eq_false_iff_ne.mpr hbv]
    | succ k =>
      have ih' := ih (start + 1) k b' hbj (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hne')
      cases hget : merged[start]? with
      | none => rfl
      | some ob => cases ob <;> simp [ih']

private theorem matchFormAt_satisfies_sig {f : LoweredForm} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray} {len : Nat}
    (h : matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    (extractFormSig f).Sat sp mp env₁ bytes off₀ := by
  unfold matchFormAt at h
  split at h
  · cases h
  · next hsm =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hsm
    cases hm : matchPatToks bytes f.pattern env₁ off₀ [] with
    | none => rw [hm] at h; cases h
    | some res =>
      have hsat0 : SigAcc.Sat {} bytes off₀ 0 off₀ [] env₁ env₁ := by
        refine ⟨rfl, ⟨rfl, rfl, ?_⟩, trivial, bitsMatchAt_empty bytes off₀ 0,
          (fun _ hm0 => by cases hm0), (fun _ hm0 => by cases hm0),
          (fun _ hm0 => by cases hm0), (fun _ _ => rfl), (fun _ _ _ hlu => by cases hlu)⟩
        unfold BitCursorInv; simp
      obtain ⟨huns, hbits, hnot, heq, hneq, hmod8, hpm⟩ :=
        matchPatToks_sigAcc bytes off₀ f.pattern {} env₁ env₁ res.1 off₀ res.2 0 [] hsat0 hm
      have htailF : (!(f.pattern.foldl stepSigTok {}).stoppedBits &&
          (f.pattern.foldl stepSigTok {}).bits.length % 8 != 0) = false := by
        by_cases hst : (!(f.pattern.foldl stepSigTok {}).stoppedBits) = true
        · simp only [hst, ↓reduceIte] at hmod8; simp [hst, hmod8]
        · simp [hst]
      have hnotF : ((f.pattern.foldl stepSigTok {}).notBits.any fun nb =>
          bitsMatchExact (f.pattern.foldl stepSigTok {}).bits nb.1 nb.2) = false := by
        cases hbad : ((f.pattern.foldl stepSigTok {}).notBits.any fun nb =>
            bitsMatchExact (f.pattern.foldl stepSigTok {}).bits nb.1 nb.2) with
        | false => rfl
        | true =>
          simp only [List.any_eq_true] at hbad
          rcases hbad with ⟨nb, hnb, hmatch⟩
          rw [bitsMatchExact_false_of_sat hbits (hnot nb hnb)] at hmatch
          cases hmatch
      dsimp only [extractFormSig]
      exact
        { space_eq := hsm.1
        , map_eq := hsm.2
        , not_unsat := by simp [huns, htailF, hnotF]
        , bits_ok := hbits
        , notBits_ok := hnot
        , envEq_ok := heq
        , envNeq_ok := hneq
        , postModrm_ok := hpm }

private theorem envCompat_of_sat {eq1 neq1 eq2 neq2 : List (String × Nat)} {env₁ : FieldEnv}
    (he1 : ∀ p ∈ eq1, env₁.get p.1 = p.2) (hn1 : ∀ p ∈ neq1, env₁.get p.1 ≠ p.2)
    (he2 : ∀ p ∈ eq2, env₁.get p.1 = p.2) (hn2 : ∀ p ∈ neq2, env₁.get p.1 ≠ p.2) :
    envCompat eq1 neq1 eq2 neq2 = true := by
  unfold envCompat
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · have hv1 := he1 p hp
    cases hlu : assocLookup? eq2 p.1 with
    | none => rfl
    | some v2 =>
      have hv2 := he2 (p.1, v2) (assocLookup?_mem hlu)
      dsimp only at hv2 ⊢
      rw [hv2.symm.trans hv1]
      exact beq_self_eq_true _
  · have hv1 := he1 p hp
    cases hbad : envNeqHas neq2 p.1 p.2 with
    | false => rfl
    | true =>
      simp only [envNeqHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
      rcases hbad with ⟨q, hq, hq1, hq2⟩
      have hqn := hn2 q hq
      rw [hq1, hq2, hv1] at hqn; exact absurd rfl hqn
  · have hv2 := he2 p hp
    cases hbad : envNeqHas neq1 p.1 p.2 with
    | false => rfl
    | true =>
      simp only [envNeqHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
      rcases hbad with ⟨q, hq, hq1, hq2⟩
      have hqn := hn1 q hq
      rw [hq1, hq2, hv2] at hqn; exact absurd rfl hqn

private theorem mergeOptBits?_of_sat {bytes : ByteArray} (off₀ : Nat) :
    ∀ (baseBit : Nat) (bs₁ bs₂ : List (Option Bool)),
      bitsMatchAt bytes off₀ baseBit bs₁ →
      bitsMatchAt bytes off₀ baseBit bs₂ →
      ∃ merged, mergeOptBits? bs₁ bs₂ = some merged ∧ bitsMatchAt bytes off₀ baseBit merged
  | _, [], bs₂, _, h2 => ⟨bs₂, rfl, h2⟩
  | _, a :: as, [], h1, _ => ⟨a :: as, rfl, h1⟩
  | baseBit, a :: as, b :: bs, h1, h2 => by
    obtain ⟨ha0, haR⟩ := bitsMatchAt_shift h1
    obtain ⟨hb0, hbR⟩ := bitsMatchAt_shift h2
    obtain ⟨tl, hmR, htl⟩ := mergeOptBits?_of_sat off₀ (baseBit + 1) as bs haR hbR
    unfold mergeOptBits?; dsimp only; rw [hmR]
    cases a with
    | none =>
      cases b with
      | none =>
        exact ⟨none :: tl, rfl, bitsMatchAt_cons (fun _ h => by cases h) htl⟩
      | some y =>
        exact ⟨some y :: tl, rfl, bitsMatchAt_cons (fun z hz => by cases hz; exact hb0 _ rfl) htl⟩
    | some x =>
      cases b with
      | none =>
        exact ⟨some x :: tl, rfl, bitsMatchAt_cons (fun z hz => by cases hz; exact ha0 _ rfl) htl⟩
      | some y =>
        have hx := ha0 x rfl
        have hy := hb0 y rfl
        rw [hx] at hy; injection hy with hxy; subst hxy
        exact ⟨some x :: tl, by simp, bitsMatchAt_cons (fun z hz => by cases hz; exact hx) htl⟩

private theorem optBitsCompat_of_sat {bytes : ByteArray} (off₀ : Nat) :
    ∀ (baseBit : Nat) (bs₁ bs₂ : List (Option Bool)),
      bitsMatchAt bytes off₀ baseBit bs₁ →
      bitsMatchAt bytes off₀ baseBit bs₂ →
      optBitsCompat bs₁ bs₂ = true
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | baseBit, a :: as, b :: bs, h1, h2 => by
    obtain ⟨ha0, haR⟩ := bitsMatchAt_shift h1
    obtain ⟨hb0, hbR⟩ := bitsMatchAt_shift h2
    have hih := optBitsCompat_of_sat off₀ (baseBit + 1) as bs haR hbR
    unfold optBitsCompat
    cases a <;> cases b <;> simp [hih]
    next x y =>
      have hx := ha0 x rfl
      have hy := hb0 y rfl
      rw [hx] at hy; exact Option.some.inj hy

private theorem sigsOverlap_of_sat {s₁ s₂ : FormSig} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray}
    (h1 : s₁.Sat sp mp env₁ bytes off₀)
    (h2 : s₂.Sat sp mp env₁ bytes off₀) :
    sigsOverlap s₁ s₂ = true := by
  unfold sigsOverlap
  have hsp : (s₁.space != s₂.space || s₁.mapNo != s₂.mapNo) = false := by
    simp [h1.space_eq, h2.space_eq, h1.map_eq, h2.map_eq]
  have hec := envCompat_of_sat h1.envEq_ok h1.envNeq_ok h2.envEq_ok h2.envNeq_ok
  obtain ⟨merged, hm, hmSat⟩ := mergeOptBits?_of_sat off₀ 0 s₁.bits s₂.bits
    h1.bits_ok h2.bits_ok
  have hnotOk : ((s₁.notBits ++ s₂.notBits).all
      (fun nb => !bitsMatchExact merged nb.1 nb.2)) = true := by
    simp only [List.all_eq_true, Bool.not_eq_true']
    intro nb hnb
    rcases List.mem_append.mp hnb with h | h
    · exact bitsMatchExact_false_of_sat hmSat (h1.notBits_ok nb h)
    · exact bitsMatchExact_false_of_sat hmSat (h2.notBits_ok nb h)
  simp only [h1.not_unsat, h2.not_unsat, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hsp, hec, Bool.not_true, hm, hnotOk]
  cases hp1 : s₁.preModrmLen? <;> cases hp2 : s₂.preModrmLen? <;>
    cases hm1 : s₁.modCap? <;> cases hm2 : s₂.modCap? <;>
    cases hr1 : s₁.rmCap? <;> cases hr2 : s₂.rmCap? <;>
    cases he1 : s₁.easzClean <;> cases he2 : s₂.easzClean
  all_goals try rfl
  case some.some.some.some.some.some.true.true k1 k2 m1 m2 r1 r2 =>
    dsimp only; split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
      rcases m1 with ⟨ms, mw⟩; rcases r1 with ⟨rs, rw⟩
      have hpw1 := h1.postModrm_ok; have hpw2 := h2.postModrm_ok
      rw [hp1, hm1, hr1, he1] at hpw1; rw [hp2, hm2, hr2, he2] at hpw2
      obtain ⟨offPost, hpb1, hpb2⟩ := PostModrmWitness_unique hpw1 hpw2
      exact optBitsCompat_of_sat offPost 0 s₁.postModrmBits s₂.postModrmBits hpb1 hpb2
    · rfl

private def DisjointAt (e₁ e₂ : FormEntry) : Prop :=
  e₁.form = e₂.form ∨
    ∀ sp mp env₁ bytes off₀,
      e₁.sig.Sat sp mp env₁ bytes off₀ →
      e₂.sig.Sat sp mp env₁ bytes off₀ → False

private theorem DisjointAt.symm {e₁ e₂ : FormEntry} (h : DisjointAt e₁ e₂) :
    DisjointAt e₂ e₁ :=
  match h with
  | Or.inl heq => Or.inl heq.symm
  | Or.inr hdisj => Or.inr fun sp mp env₁ bytes off₀ h2 h1 => hdisj sp mp env₁ bytes off₀ h1 h2

private theorem DisjointAt.of_bool_check {e₁ e₂ : FormEntry}
    (h : (!sigsOverlap e₁.sig e₂.sig || e₁.form == e₂.form) = true) :
    DisjointAt e₁ e₂ := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with hno | heq
  · exact Or.inr fun sp mp env₁ bytes off₀ h1 h2 => by
      have hov := sigsOverlap_of_sat h1 h2
      rw [hno] at hov; cases hov
  · exact Or.inl heq

private theorem DisjointAt.of_bit_diff {d : Nat} {e₁ e₂ : FormEntry}
    (h0 : e₁.sig.bits[d]? = some (some false))
    (h1 : e₂.sig.bits[d]? = some (some true)) :
    DisjointAt e₁ e₂ := by
  refine Or.inr fun sp mp env₁ bytes off₀ hs1 hs2 => ?_
  have hb1 := hs1.bits_ok d false h0
  have hb2 := hs2.bits_ok d true h1
  rw [hb1] at hb2; cases hb2

private theorem checkPairwise_sound :
    ∀ {es : List FormEntry},
      checkPairwise es = true →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt e₁ e₂
  | [], _ => fun _ h => absurd h (by simp)
  | e :: rest, h => by
    unfold checkPairwise at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have ih := checkPairwise_sound h.2
    intro e₁ h1 e₂ h2
    rcases List.mem_cons.mp h1 with rfl | hr1 <;> rcases List.mem_cons.mp h2 with rfl | hr2
    · exact Or.inl rfl
    · exact DisjointAt.of_bool_check (h.1 e₂ hr2)
    · exact (DisjointAt.of_bool_check (h.1 e₁ hr1)).symm
    · exact ih e₁ hr1 e₂ hr2

private theorem checkCross_sound {xs ys : List FormEntry}
    (h : checkCross xs ys = true) :
    ∀ x ∈ xs, ∀ y ∈ ys, DisjointAt x y := by
  unfold checkCross at h
  simp only [List.all_eq_true] at h
  intro x hx y hy
  exact DisjointAt.of_bool_check (h x hx y hy)

private theorem checkBitTrieDisjoint_sound :
    ∀ (fuel d : Nat) {es : List FormEntry},
      checkBitTrieDisjoint d fuel es = true →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt e₁ e₂
  | 0, _, es, h => checkPairwise_sound h
  | fuel + 1, d, es, h => by
    unfold checkBitTrieDisjoint at h
    by_cases hlen : es.length ≤ 16
    · simp only [hlen, ↓reduceIte] at h
      exact checkPairwise_sound h
    · simp only [hlen, ↓reduceIte] at h
      cases hsplit : splitAtBitAux d [] [] [] es with
      | mk wild p =>
        rcases p with ⟨b0, b1⟩
        rw [hsplit] at h; dsimp only at h
        by_cases hemp : (b0.isEmpty && b1.isEmpty) = true
        · simp only [hemp, ↓reduceIte] at h
          exact checkBitTrieDisjoint_sound fuel (d + 1) h
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨hw, hwb0⟩, hwb1⟩, hb0⟩, hb1⟩
          have hdw := checkBitTrieDisjoint_sound fuel (d + 1) hw
          have hdb0 := checkBitTrieDisjoint_sound fuel (d + 1) hb0
          have hdb1 := checkBitTrieDisjoint_sound fuel (d + 1) hb1
          have hc0 := checkCross_sound hwb0
          have hc1 := checkCross_sound hwb1
          have hsp := splitAtBitAux_sound d [] [] [] es
            (fun _ hx => by cases hx) (fun _ hx => by cases hx)
          rw [hsplit] at hsp; dsimp only at hsp
          rcases hsp with ⟨hmem, h0ok, h1ok⟩
          intro e₁ he1 e₂ he2
          rcases hmem e₁ (by simp [he1]) with m1 | m1 | m1 <;>
            rcases hmem e₂ (by simp [he2]) with m2 | m2 | m2
          · exact hdw e₁ m1 e₂ m2
          · exact hc0 e₁ m1 e₂ m2
          · exact hc1 e₁ m1 e₂ m2
          · exact (hc0 e₂ m2 e₁ m1).symm
          · exact hdb0 e₁ m1 e₂ m2
          · exact DisjointAt.of_bit_diff (h0ok e₁ m1) (h1ok e₂ m2)
          · exact (hc1 e₂ m2 e₁ m1).symm
          · exact (DisjointAt.of_bit_diff (h0ok e₂ m2) (h1ok e₁ m1)).symm
          · exact hdb1 e₁ m1 e₂ m2

/-- Soundness of `checkFormsDisjoint`: every form list accepted by `checkFormsDisjoint`
is pairwise disjoint on all inputs accepted by `matchFormAt` (`<= std3`). -/
public theorem checkFormsDisjoint_sound {fs : List LoweredForm}
    (h : checkFormsDisjoint fs = true) :
    ∀ (mode : XedMode) (bytes : ByteArray)
      (f₁ f₂ : LoweredForm) (sp : XedSpace) (mp off₀ : Nat)
      (env₁ env₂₁ env₂₂ : FieldEnv) (len₁ len₂ : Nat),
      evalSpinePrefix mode bytes = some (sp, mp, env₁, off₀) →
      f₁ ∈ fs →
      f₂ ∈ fs →
      matchFormAt f₁ sp mp env₁ bytes off₀ = some (env₂₁, len₁) →
      matchFormAt f₂ sp mp env₁ bytes off₀ = some (env₂₂, len₂) →
      f₁ = f₂ := by
  unfold checkFormsDisjoint at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hleg, hvex⟩, hevex⟩, hxop⟩
  have hcheckSpace : ∀ {es : List FormEntry},
      (∀ p ∈ groupByMapAux [] es, checkBitTrieDisjoint 0 24 p.2 = true) →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt e₁ e₂ := by
    intro es hall e₁ he1 e₂ he2
    by_cases hmp : e₁.sig.mapNo = e₂.sig.mapNo
    · have hb1 : e₁ ∈ bucketOf e₁.sig.mapNo (groupByMapAux [] es) :=
        groupByMapAux_bucketOf [] es e₁ (Or.inr he1)
      have hb2 : e₂ ∈ bucketOf e₁.sig.mapNo (groupByMapAux [] es) := by
        rw [hmp]; exact groupByMapAux_bucketOf [] es e₂ (Or.inr he2)
      have hbMem := bucketOf_mem e₁.sig.mapNo (groupByMapAux [] es) e₁ hb1
      exact checkBitTrieDisjoint_sound 24 0
        (hall (e₁.sig.mapNo, bucketOf e₁.sig.mapNo (groupByMapAux [] es)) hbMem) e₁ hb1 e₂ hb2
    · exact Or.inr fun _ _ _ _ _ hs1 hs2 => hmp (hs1.map_eq.trans hs2.map_eq.symm)
  intro mode bytes f₁ f₂ sp mp off₀ env₁ env₂₁ env₂₂ len₁ len₂ _ hmem1 hmem2 hm1 hm2
  have hs1 := matchFormAt_satisfies_sig hm1
  have hs2 := matchFormAt_satisfies_sig hm2
  let e₁ : FormEntry := { form := f₁, sig := extractFormSig f₁ }
  let e₂ : FormEntry := { form := f₂, sig := extractFormSig f₂ }
  have he1 : e₁ ∈ mkFormEntriesAux [] fs := (mkFormEntriesAux_sound [] fs).2 f₁ hmem1
  have he2 : e₂ ∈ mkFormEntriesAux [] fs := (mkFormEntriesAux_sound [] fs).2 f₂ hmem2
  have hsp : e₁.sig.space = e₂.sig.space := hs1.space_eq.trans hs2.space_eq.symm
  have hspM := (splitBySpaceAux_sound [] [] [] [] (mkFormEntriesAux [] fs)).2.2.2.2
  have hin1 := hspM e₁ he1 hs1.not_unsat
  have hin2 := hspM e₂ he2 hs2.not_unsat
  have hdisj : DisjointAt e₁ e₂ := by
    cases hsp1 : e₁.sig.space <;> rw [hsp1] at hin1 hsp <;> rw [← hsp] at hin2
    · exact hcheckSpace hleg e₁ hin1 e₂ hin2
    · exact hcheckSpace hvex e₁ hin1 e₂ hin2
    · exact hcheckSpace hevex e₁ hin1 e₂ hin2
    · exact hcheckSpace hxop e₁ hin1 e₂ hin2
  rcases hdisj with heq | hbot
  · exact heq
  · exact absurd hs2 (hbot sp mp env₁ bytes off₀ hs1)

/-- Construct `XedDb.Wf` directly from `checkDbWfStatic` and `checkFormsDisjoint` (`<= std3`). -/
public theorem XedDb.Wf.of_checks {db : LoweredXedDb}
    (hStatic : checkDbWfStatic db = true)
    (hDisj : checkFormsDisjoint db.decForms.toList = true) :
    XedDb.Wf db :=
  ⟨hStatic, checkFormsDisjoint_sound hDisj⟩

/-- Soundness of `checkDbWf`: discharging `checkDbWf db = true` proves `XedDb.Wf db` (`<= std3`). -/
public theorem checkDbWf_sound {db : LoweredXedDb} (h : checkDbWf db = true) :
    XedDb.Wf db := by
  unfold checkDbWf at h
  simp only [Bool.and_eq_true] at h
  exact XedDb.Wf.of_checks h.1 h.2

end LeanQbe.T.Examples.Xed.Db.Semantics
