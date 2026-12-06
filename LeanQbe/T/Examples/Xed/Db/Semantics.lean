/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types
public import LeanQbe.T.Examples.Xed.Db.Lower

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

@[grind =] public theorem readByteAt?_append_left {bs tail : ByteArray} {off : Nat}
    (hlt : off < bs.size) :
    readByteAt? (bs ++ tail) off = readByteAt? bs off := by
  unfold readByteAt?
  have hlt' : off < (bs ++ tail).size := by
    rw [ByteArray.size_append]; omega
  simp only [hlt, hlt', ↓reduceDIte]
  congr 1
  change (bs ++ tail)[off]'hlt' = bs[off]'hlt
  rw [ByteArray.getElem_append_left hlt]

@[grind ->] public theorem readByteAt?_some_lt {bs : ByteArray} {off : Nat} {b : UInt8}
    (h : readByteAt? bs off = some b) : off < bs.size := by
  unfold readByteAt? at h
  split at h
  · assumption
  · cases h

public theorem readByteAt?_append_of_some {bs tail : ByteArray} {off : Nat} {b : UInt8}
    (h : readByteAt? bs off = some b) :
    readByteAt? (bs ++ tail) off = some b := by
  rw [readByteAt?_append_left (readByteAt?_some_lt h), h]

public theorem readUIntLE?_append_of_some {bs tail : ByteArray} {off n v : Nat}
    (h : readUIntLE? bs off n = some v) :
    readUIntLE? (bs ++ tail) off n = some v := by
  induction n generalizing off v with
  | zero => exact h
  | succ k ih =>
    unfold readUIntLE? at h ⊢
    cases hb : readByteAt? bs off with
    | none => rw [hb] at h; cases h
    | some b =>
      cases hr : readUIntLE? bs (off + 1) k with
      | none => rw [hb, hr] at h; cases h
      | some hi =>
        rw [hb, hr] at h
        rw [readByteAt?_append_of_some hb, ih hr]
        exact h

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

public theorem takeBits_append_of_some {bs tail : ByteArray} {off n off' : Nat}
    {bitBuf out buf' : List Bool}
    (h : takeBits bs off bitBuf n = some (out, off', buf')) :
    takeBits (bs ++ tail) off bitBuf n = some (out, off', buf') := by
  induction n generalizing off bitBuf out off' buf' with
  | zero => exact h
  | succ k ih =>
    unfold takeBits at h ⊢
    cases bitBuf with
    | cons b rest =>
      dsimp only at h ⊢
      cases ht : takeBits bs off rest k with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h
        rw [ih ht]
        exact h
    | nil =>
      dsimp only at h ⊢
      cases hb : readByteAt? bs off with
      | none => rw [hb] at h; cases h
      | some byte =>
        rw [hb] at h
        rw [readByteAt?_append_of_some hb]
        dsimp only at h ⊢
        cases hbb : byteBitsMSB byte with
        | nil => rw [hbb] at h; cases h
        | cons b rest =>
          rw [hbb] at h
          dsimp only at h ⊢
          cases ht : takeBits bs (off + 1) rest k with
          | none => rw [ht] at h; cases h
          | some res =>
            rw [ht] at h
            rw [ih ht]
            exact h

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

private theorem scanLegacyPrefixes_append {bs tail : ByteArray} {off off1 fuel : Nat}
    {env env1 : FieldEnv} {b : UInt8}
    (hscan : scanLegacyPrefixes bs off env fuel = (env1, off1))
    (hnext : readByteAt? bs off1 = some b) :
    scanLegacyPrefixes (bs ++ tail) off env fuel = (env1, off1) := by
  induction fuel generalizing off env with
  | zero => exact hscan
  | succ k ih =>
    unfold scanLegacyPrefixes at hscan ⊢
    cases hb : readByteAt? bs off with
    | none =>
      rw [hb] at hscan
      dsimp only at hscan
      injection hscan with _ hoff
      subst hoff
      rw [hb] at hnext; cases hnext
    | some b0 =>
      rw [hb] at hscan
      rw [readByteAt?_append_of_some hb]
      dsimp only at hscan ⊢
      cases hst : stepLegacyPrefix env b0 with
      | none =>
        rw [hst] at hscan
        exact hscan
      | some env' =>
        rw [hst] at hscan
        exact ih hscan

private theorem peekLegacyMap_append_of_some {bs tail : ByteArray} {off mp : Nat}
    (h : peekLegacyMap bs off = some mp) :
    peekLegacyMap (bs ++ tail) off = some mp := by
  unfold peekLegacyMap at h ⊢
  cases hb0 : readByteAt? bs off with
  | none => rw [hb0] at h; cases h
  | some b0 =>
    rw [hb0] at h
    rw [readByteAt?_append_of_some hb0]
    dsimp only at h ⊢
    cases h0f : (b0 == (0x0F : UInt8)) with
    | false => simpa [h0f] using h
    | true =>
      simp only [h0f, ↓reduceIte] at h ⊢
      cases hb1 : readByteAt? bs (off + 1) with
      | none => rw [hb1] at h; cases h
      | some b1 =>
        rw [hb1] at h
        rw [readByteAt?_append_of_some hb1]
        exact h

/-- Prefix-freeness of `evalSpinePrefix`: appending arbitrary trailing bytes never alters
the parsed prefix/encoding-space state! (`<= std3`, used by `xed-x64-db-bridge`). -/
public theorem evalSpinePrefix_append_of_some {mode : XedMode} {bs tail : ByteArray}
    {sp : XedSpace} {mp off₀ : Nat} {env₁ : FieldEnv}
    (h : evalSpinePrefix mode bs = some (sp, mp, env₁, off₀)) :
    evalSpinePrefix mode (bs ++ tail) = some (sp, mp, env₁, off₀) := by
  unfold evalSpinePrefix at h ⊢
  dsimp only at h ⊢
  cases hsc : scanLegacyPrefixes bs 0 (FieldEnv.empty.set "MODE" mode.toNat) 14 with
  | mk envP off1 =>
    rw [hsc] at h
    dsimp only at h
    cases hb : readByteAt? bs off1 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      rw [scanLegacyPrefixes_append hsc hb, readByteAt?_append_of_some hb]
      dsimp only at h ⊢
      let hasLR := envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0
      cases hc5 : (b == (0xC5 : UInt8) && mode == .long64 && !hasLR) with
      | true =>
        simp only [hasLR] at hc5
        simp only [hc5, ↓reduceIte] at h ⊢
        cases hp1 : readByteAt? bs (off1 + 1) with
        | none => rw [hp1] at h; cases h
        | some p1 =>
          rw [hp1] at h; rw [readByteAt?_append_of_some hp1]; exact h
      | false =>
        simp only [hasLR] at hc5
        simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc4 : (b == (0xC4 : UInt8) && mode == .long64 && !hasLR) with
        | true =>
          simp only [hasLR] at hc4
          simp only [hc4, ↓reduceIte] at h ⊢
          cases hp1 : readByteAt? bs (off1 + 1) with
          | none => rw [hp1] at h; cases h
          | some p1 =>
            cases hp2 : readByteAt? bs (off1 + 2) with
            | none => rw [hp1, hp2] at h; cases h
            | some p2 =>
              rw [hp1, hp2] at h
              rw [readByteAt?_append_of_some hp1, readByteAt?_append_of_some hp2]
              exact h
        | false =>
          simp only [hasLR] at hc4
          simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h62 : (b == (0x62 : UInt8) && mode == .long64 && !hasLR) with
          | true =>
            simp only [hasLR] at h62
            simp only [h62, ↓reduceIte] at h ⊢
            cases hp1 : readByteAt? bs (off1 + 1) with
            | none => rw [hp1] at h; cases h
            | some p1 =>
              cases hp2 : readByteAt? bs (off1 + 2) with
              | none => rw [hp1, hp2] at h; cases h
              | some p2 =>
                cases hp3 : readByteAt? bs (off1 + 3) with
                | none => rw [hp1, hp2, hp3] at h; cases h
                | some p3 =>
                  rw [hp1, hp2, hp3] at h
                  rw [readByteAt?_append_of_some hp1, readByteAt?_append_of_some hp2,
                      readByteAt?_append_of_some hp3]
                  exact h
          | false =>
            simp only [hasLR] at h62
            simp only [h62, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hrex : (mode == XedMode.long64 && (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8)) with
            | true =>
              simp only [hrex, ↓reduceIte] at h ⊢
              cases hmp : peekLegacyMap bs (off1 + 1) with
              | none => rw [hmp] at h; cases h
              | some mp' =>
                rw [hmp] at h
                rw [peekLegacyMap_append_of_some hmp]
                exact h
            | false =>
              simp only [hrex, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hmp : peekLegacyMap bs off1 with
              | none => rw [hmp] at h; cases h
              | some mp' =>
                rw [hmp] at h
                rw [peekLegacyMap_append_of_some hmp]
                exact h

-- ============================================================================
-- 3. Pattern Token & Nonterminal Evaluation (`matchFormAt`)
-- ============================================================================

/-- Decoder-skip (`DS` in `all-fields.txt`) fields are encoder-side annotations, not dec guards. -/
@[expose] public def isDecSkipField (fld : String) : Bool :=
  fld == "SKIP_OSZ" || fld == "NOREX2" || fld == "NEED_SIB" || fld == "ENC_DELETE"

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

/-- Pure classifier for standard XED pattern nonterminals. -/
@[expose] public def classifyPatternNt (env : FieldEnv) (nm : String) : PatternNtAction :=
  let eosz := env.get "EOSZ"
  let easz := env.get "EASZ"
  let mode := env.get "MODE"
  let osz := env.get "OSZ"
  match nm with
  | "MODRM" | "MODRM64alt32" | "MODRM32" | "MODRM16"
  | "VMODRM_XMM" | "VMODRM_YMM"
  | "UISA_VMODRM_XMM" | "UISA_VMODRM_YMM" | "UISA_VMODRM_ZMM" => .modrm
  | "DF64" => .setEnv fun e =>
      let e1 := e.set "DF64" 1
      if mode == 2 then e1.set "EOSZ" (if osz == 1 then 1 else 3) else e1
  | "FORCE64" => .setEnv fun e => if mode == 2 then e.set "EOSZ" 3 else e
  | "ONE" => .setEnv fun e => e.set "UIMM0" 1
  | "SIMM8" | "UIMM8" | "SE_IMM8" => .readLE "UIMM0" "IMM_WIDTH" 1 8
  | "UIMM8_1" => .readLE "UIMM1" "IMM1_BYTES" 1 1
  | "UIMM16" => .readLE "UIMM0" "IMM_WIDTH" 2 16
  | "UIMM32" => .readLE "UIMM0" "IMM_WIDTH" 4 32
  | "SIMMz" =>
    let n := if eosz == 1 then 2 else 4
    .readLE "UIMM0" "IMM_WIDTH" n (n * 8)
  | "UIMMv" =>
    let n := if eosz == 1 then 2 else if eosz == 3 then 8 else 4
    .readLE "UIMM0" "IMM_WIDTH" n (n * 8)
  | "BRDISP8" | "MEMDISP8" => .readLE "DISP" "DISP_WIDTH" 1 8
  | "MEMDISP16" => .readLE "DISP" "DISP_WIDTH" 2 16
  | "BRDISP32" | "MEMDISP32" => .readLE "DISP" "DISP_WIDTH" 4 32
  | "BRDISPz" =>
    let n := if eosz == 1 then 2 else 4
    .readLE "DISP" "DISP_WIDTH" n (n * 8)
  | "BRDISP64" => .readLE "DISP" "DISP_WIDTH" 8 64
  | "MEMDISP" | "MEMDISPv" =>
    let n := if easz == 1 then 2 else if easz == 3 then 8 else 4
    .readLE "DISP" "DISP_WIDTH" n (n * 8)
  | "IMMUNE66" | "IMMUNE66_LOOP64" | "IMMUNE_REXW" | "IGNORE66"
  | "BRANCH_HINT" | "CET_NO_TRACK" | "REMOVE_SEGMENT" | "CR_WIDTH"
  | "OSZ_NONTERM" | "ASZ_NONTERM" | "REFINING66" | "PREFIX66"
  | "FIX_ROUND_LEN128" | "FIX_ROUND_LEN512" | "EVAPX" | "EVAPX_SCC"
  | "NELEM_FULL" | "NELEM_HALF" | "NELEM_FULLMEM" | "NELEM_TUPLE1"
  | "NELEM_TUPLE2" | "NELEM_TUPLE4" | "NELEM_TUPLE8" | "NELEM_MOVDDUP"
  | "NELEM_GSCAT" | "NELEM_MEM128" | "NELEM_OCTUPLE" | "NELEM_QUARTERMEM"
  | "NELEM_HALFMEM" | "NELEM_TUPLE1_4X" | "NELEM_TUPLE1_BYTE"
  | "NELEM_TUPLE1_WORD" | "NELEM_TUPLE1_SCALAR"
  | "NELEM_EIGHTHMEM" | "NELEM_ONE" | "NELEM_QUARTER"
  | "AVX512_ROUND" | "SAE" | "EVEXR4_ONE" | "OVERRIDE_SEG0" | "OVERRIDE_SEG1"
  | "ESIZE_4_BITS" | "ESIZE_8_BITS" | "ESIZE_16_BITS" | "ESIZE_32_BITS"
  | "ESIZE_64_BITS" | "ESIZE_128_BITS" => .noop
  | _ => .unknown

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

private theorem evalModrmTail_append_of_some {bs tail : ByteArray} {off off' : Nat}
    {env env' : FieldEnv} (h : evalModrmTail bs off env = some (env', off')) :
    evalModrmTail (bs ++ tail) off env = some (env', off') := by
  unfold evalModrmTail at h ⊢
  dsimp only at h ⊢
  cases hmod3 : (env.get "MOD" == 3) with
  | true => simp only [hmod3, ↓reduceIte] at h ⊢; exact h
  | false =>
    simp only [hmod3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases heasz1 : (env.get "EASZ" == 1) with
    | true =>
      simp only [heasz1, ↓reduceIte] at h ⊢
      cases hm0r6 : (env.get "MOD" == 0 && env.get "RM" == 6) with
      | true =>
        simp only [hm0r6, ↓reduceIte] at h ⊢
        cases hr : readUIntLE? bs off 2 with
        | none => rw [hr] at h; cases h
        | some d => rw [hr] at h; rw [readUIntLE?_append_of_some hr]; exact h
      | false =>
        simp only [hm0r6, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hm1 : (env.get "MOD" == 1) with
        | true =>
          simp only [hm1, ↓reduceIte] at h ⊢
          cases hr : readUIntLE? bs off 1 with
          | none => rw [hr] at h; cases h
          | some d => rw [hr] at h; rw [readUIntLE?_append_of_some hr]; exact h
        | false =>
          simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hm2 : (env.get "MOD" == 2) with
          | true =>
            simp only [hm2, ↓reduceIte] at h ⊢
            cases hr : readUIntLE? bs off 2 with
            | none => rw [hr] at h; cases h
            | some d => rw [hr] at h; rw [readUIntLE?_append_of_some hr]; exact h
          | false => simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
    | false =>
      simp only [heasz1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have finishDisp : ∀ (env1 : FieldEnv) (off1 : Nat) (needDisp32 : Bool),
          (if env.get "MOD" == 1 then
            match readUIntLE? bs off1 1 with
            | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
            | none => none
          else if env.get "MOD" == 2 || needDisp32 then
            match readUIntLE? bs off1 4 with
            | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
            | none => none
          else some (env1, off1)) = some (env', off') →
          (if env.get "MOD" == 1 then
            match readUIntLE? (bs ++ tail) off1 1 with
            | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
            | none => none
          else if env.get "MOD" == 2 || needDisp32 then
            match readUIntLE? (bs ++ tail) off1 4 with
            | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
            | none => none
          else some (env1, off1)) = some (env', off') := by
        intro env1 off1 needDisp32 hd
        cases hm1 : (env.get "MOD" == 1) with
        | true =>
          simp only [hm1, ↓reduceIte] at hd ⊢
          cases hr : readUIntLE? bs off1 1 with
          | none => rw [hr] at hd; cases hd
          | some d => rw [hr] at hd; rw [readUIntLE?_append_of_some hr]; exact hd
        | false =>
          simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          cases hm2 : (env.get "MOD" == 2 || needDisp32) with
          | true =>
            simp only [hm2, ↓reduceIte] at hd ⊢
            cases hr : readUIntLE? bs off1 4 with
            | none => rw [hr] at hd; cases hd
            | some d => rw [hr] at hd; rw [readUIntLE?_append_of_some hr]; exact hd
          | false => simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd
      cases hrm4 : (env.get "RM" == 4) with
      | true =>
        simp only [hrm4, ↓reduceIte] at h ⊢
        cases hb : readByteAt? bs off with
        | none => rw [hb] at h; cases h
        | some sib =>
          rw [hb] at h; rw [readByteAt?_append_of_some hb]
          dsimp only at h ⊢
          exact finishDisp _ _ _ h
      | false =>
        simp only [hrm4, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact finishDisp _ _ _ h

private theorem evalPatternNt_append_of_some {bs tail : ByteArray} {off off' : Nat}
    {env env' : FieldEnv} {nm : String}
    (h : evalPatternNt bs off env nm = some (env', off')) :
    evalPatternNt (bs ++ tail) off env nm = some (env', off') := by
  unfold evalPatternNt at h ⊢
  cases hc : classifyPatternNt env nm with
  | modrm => rw [hc] at h; exact evalModrmTail_append_of_some h
  | readLE vf wf n wv =>
    rw [hc] at h
    dsimp only at h ⊢
    cases hr : readUIntLE? bs off n with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; rw [readUIntLE?_append_of_some hr]; exact h
  | setEnv f => rw [hc] at h; exact h
  | noop => rw [hc] at h; exact h
  | unknown => rw [hc] at h; cases h

private theorem matchPatToks_append_of_some {bs tail : ByteArray}
    (pat : List PatTok) {env env' : FieldEnv} {off off' : Nat} {bitBuf : List Bool}
    (h : matchPatToks bs pat env off bitBuf = some (env', off')) :
    matchPatToks (bs ++ tail) pat env off bitBuf = some (env', off') := by
  induction pat generalizing env off bitBuf with
  | nil => exact h
  | cons tok rest ih =>
    unfold matchPatToks at h ⊢
    cases tok with
    | bits cbs =>
      dsimp only at h ⊢
      cases ht : takeBits bs off bitBuf cbs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h
        rw [takeBits_append_of_some ht]
        dsimp only at h ⊢
        rcases res with ⟨bits, off1, buf1⟩
        cases hm : matchBitVals cbs bits with
        | none => rw [hm] at h; cases h
        | some _ => rw [hm] at h; exact ih h
    | capture fld cbs =>
      dsimp only at h ⊢
      cases ht : takeBits bs off bitBuf cbs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h
        rw [takeBits_append_of_some ht]
        dsimp only at h ⊢
        rcases res with ⟨bits, off1, buf1⟩
        cases hm : matchBitVals cbs bits with
        | none => rw [hm] at h; cases h
        | some _ => rw [hm] at h; exact ih h
    | captureEq fld cbs op gv =>
      dsimp only at h ⊢
      cases ht : takeBits bs off bitBuf cbs.length with
      | none => rw [ht] at h; cases h
      | some res =>
        rw [ht] at h
        rw [takeBits_append_of_some ht]
        dsimp only at h ⊢
        rcases res with ⟨bits, off1, buf1⟩
        cases hm : matchBitVals cbs bits with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h
          dsimp only at h ⊢
          cases hg : evalGuard (env.set fld v) fld op gv with
          | true => simp only [hg, ↓reduceIte] at h ⊢; exact ih h
          | false => simp only [hg, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | guard fld op gv =>
      dsimp only at h ⊢
      cases hg : evalGuard env fld op gv with
      | true => simp only [hg, ↓reduceIte] at h ⊢; exact ih h
      | false => simp only [hg, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | ntCall nm arg =>
      dsimp only at h ⊢
      cases hbuf : (!bitBuf.isEmpty) with
      | true => simp only [hbuf, ↓reduceIte] at h; cases h
      | false =>
        simp only [hbuf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hn : evalPatternNt bs off env nm with
        | none => rw [hn] at h; cases h
        | some res =>
          rw [hn] at h
          rw [evalPatternNt_append_of_some hn]
          dsimp only at h ⊢
          exact ih h
    | range _ _ _ => cases h
    | «macro» _ => cases h
    | otherwise => cases h
    | reset => cases h
    | encDelete => cases h

public theorem matchFormAt_append_of_some {form : LoweredForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bs tail : ByteArray}
    (h : matchFormAt form sp mp env₁ bs off₀ = some (env₂, len)) :
    matchFormAt form sp mp env₁ (bs ++ tail) off₀ = some (env₂, len) := by
  unfold matchFormAt at h ⊢
  cases hsp : (form.space != sp || form.mapNo != mp) with
  | true => simp only [hsp, ↓reduceIte] at h; cases h
  | false =>
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hm : matchPatToks bs form.pattern env₁ off₀ [] with
    | none => rw [hm] at h; cases h
    | some res =>
      rw [hm] at h
      rw [matchPatToks_append_of_some form.pattern hm]
      dsimp only at h ⊢
      rcases res with ⟨e, l⟩
      cases hcond : (1 ≤ l && l ≤ 15 && l ≤ bs.size) with
      | true =>
        simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hlen : l ≤ (bs ++ tail).size := by rw [ByteArray.size_append]; omega
        have hcond' : (1 ≤ l && l ≤ 15 && l ≤ (bs ++ tail).size) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hcond.1, hlen⟩
        simp only [hcond', ↓reduceIte]; exact h
      | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h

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

end LeanQbe.T.Examples.Xed.Db.Semantics
