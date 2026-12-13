/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.XedCore
public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types
public import LeanQbe.T.Examples.Xed.Db.Lower
public import LeanQbe.T.Examples.Xed.Db.DisjointSig

/-!
# Intel XED Declarative Decoding Semantics & Determinism (`Db/Semantics.lean`)

Formalizes (building on bit/byte helpers and generic bit-trie soundness from
`Db/DisjointSig.lean`):
1. Deterministic `ISA()::` spine framing (`evalSpinePrefix`) covering legacy
   prefixes (`0x66`/`0x67`/`0xF0`/`0xF2`/`0xF3`/segments), REX (`0x40..0x4F`),
   VEX2 (`0xC5`), VEX3 (`0xC4`), EVEX (`0x62`), and escape maps (`0F`/`0F38`/`0F3A`).
2. Pattern & NT evaluation (`matchFormAt`, `evalFormOperands`) covering ModRM,
   SIB, displacement (`disp8/16/32/64`), RIP-relative addressing, and immediates.
3. Static well-formedness (`checkDbWfStatic`, NT acyclicity), `XedDb.Wf`,
   relational `XedDb.Decodes`, computable `decodeOne?`, constructive
   `decodes_deterministic`, `decodeOne?_sound`, `decodeOne?_complete`,
   prefix-free `decodes_append_tail`, and `checkFormsDisjoint_sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Semantics

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower

-- ============================================================================
-- 1. Declarative `ISA()::` Spine Framing (`evalSpinePrefix`)
-- ============================================================================

export LeanQbe.T.XedCore
  (setModeSizes decodeVexPp peekLegacyMap applyFieldUpdates
   gpr64Names gpr32Names gpr16Names gpr8RexNames gpr8NoRexNames resolveGpr)

/-- Check whether byte `b` is a legacy x86 prefix (returns updated `env`). -/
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

/-- Decode a 2-byte VEX (`0xC5 <p1>`) prefix into `FieldEnv` (shared `XedCore`). -/
@[expose] public def decodeVex2 (mode : XedMode) (env : FieldEnv) (p1 : UInt8) : FieldEnv :=
  LeanQbe.T.XedCore.decodeVex2Mode mode env p1

/-- Decode a 3-byte VEX (`0xC4 <p1> <p2>`) prefix into `FieldEnv` (shared `XedCore`). -/
@[expose] public def decodeVex3 (mode : XedMode) (env : FieldEnv) (p1 p2 : UInt8) : FieldEnv :=
  LeanQbe.T.XedCore.decodeVex3Mode mode env p1 p2

/-- Decode a 4-byte EVEX (`0x62 <p1> <p2> <p3>`) prefix into `FieldEnv` (shared `XedCore`). -/
@[expose] public def decodeEvex (mode : XedMode) (env : FieldEnv) (p1 p2 p3 : UInt8) : FieldEnv :=
  LeanQbe.T.XedCore.decodeEvexMode mode env p1 p2 p3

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
    if b == (0xC5 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1) with
      | some p1 => some (.vex, 1, decodeVex2 mode envP p1, off1 + 2)
      | none => none
    else if b == (0xC4 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2) with
      | some p1, some p2 => some (.vex, p1.toNat % 32, decodeVex3 mode envP p1 p2, off1 + 3)
      | _, _ => none
    else if b == (0x62 : UInt8) && mode == .long64 && !hasLegacyRefining then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2),
            readByteAt? bytes (off1 + 3) with
      | some p1, some p2, some p3 =>
        some (.evex, p1.toNat % 8, decodeEvex mode envP p1 p2 p3, off1 + 4)
      | _, _, _ => none
    else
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

private theorem scanLegacyPrefixes_append_eq {bs tail : ByteArray}
    {off fuel : Nat} {env : FieldEnv}
    (hnext : (readByteAt? bs (scanLegacyPrefixes bs off env fuel).2).isSome) :
    scanLegacyPrefixes (bs ++ tail) off env fuel = scanLegacyPrefixes bs off env fuel := by
  induction fuel generalizing off env with
  | zero => rfl
  | succ k ih =>
    unfold scanLegacyPrefixes at hnext ⊢
    cases hb : readByteAt? bs off with
    | none => rw [hb] at hnext; dsimp only at hnext; rw [hb] at hnext; cases hnext
    | some b =>
      rw [hb] at hnext
      rw [readByteAt?_append_of_some hb]
      dsimp only at hnext ⊢
      cases hs : stepLegacyPrefix env b with
      | none => rfl
      | some env' => rw [hs] at hnext; exact ih hnext

private theorem peekLegacyMap_append_eq {bs tail : ByteArray} {off : Nat}
    (h : (peekLegacyMap bs off).isSome) :
    peekLegacyMap (bs ++ tail) off = peekLegacyMap bs off := by
  unfold peekLegacyMap at h ⊢
  cases hb0 : readByteAt? bs off with
  | none => rw [hb0] at h; cases h
  | some b0 =>
    rw [hb0] at h
    rw [readByteAt?_append_of_some hb0]
    dsimp only at h ⊢
    cases h0f : (b0 == (0x0F : UInt8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [h0f] at h; simp only [↓reduceIte] at h ⊢
      cases hb1 : readByteAt? bs (off + 1) with
      | none => rw [hb1] at h; cases h
      | some b1 => rw [readByteAt?_append_of_some hb1]

/-- Prefix-freeness of `evalSpinePrefix`: appending arbitrary trailing bytes never alters
the parsed prefix/encoding-space state (`<= std3`). -/
private theorem evalSpinePrefix_append_of_some {mode : XedMode} {bs tail : ByteArray}
    {sp : XedSpace} {mp off₀ : Nat} {env₁ : FieldEnv}
    (h : evalSpinePrefix mode bs = some (sp, mp, env₁, off₀)) :
    evalSpinePrefix mode (bs ++ tail) = some (sp, mp, env₁, off₀) := by
  dsimp only [evalSpinePrefix] at h ⊢
  cases hsc : scanLegacyPrefixes bs 0 (FieldEnv.empty.set "MODE" mode.toNat) 14 with
  | mk envP off1 =>
    cases hb : readByteAt? bs off1 with
    | none => rw [hsc, hb] at h; cases h
    | some b =>
      have hscApp := scanLegacyPrefixes_append_eq (tail := tail)
        (bs := bs) (off := 0) (env := FieldEnv.empty.set "MODE" mode.toNat) (fuel := 14)
        (by rw [hsc, hb]; rfl)
      rw [hscApp, hsc]
      rw [hsc, hb] at h
      rw [readByteAt?_append_of_some hb]
      dsimp only at h ⊢
      by_cases hc5 : (b == (0xC5 : UInt8) && mode == .long64 &&
          !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
      · rw [ite_eq_left hc5] at h ⊢
        cases hp1 : readByteAt? bs (off1 + 1) with
        | none => rw [hp1] at h; cases h
        | some p1 => rw [hp1] at h; rw [readByteAt?_append_of_some hp1]; exact h
      · rw [ite_eq_right hc5] at h ⊢
        by_cases hc4 : (b == (0xC4 : UInt8) && mode == .long64 &&
            !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
        · rw [ite_eq_left hc4] at h ⊢
          cases hp1 : readByteAt? bs (off1 + 1) with
          | none => rw [hp1] at h; cases h
          | some p1 =>
            cases hp2 : readByteAt? bs (off1 + 2) with
            | none => rw [hp1, hp2] at h; cases h
            | some p2 =>
              rw [hp1, hp2] at h
              rw [readByteAt?_append_of_some hp1, readByteAt?_append_of_some hp2]
              exact h
        · rw [ite_eq_right hc4] at h ⊢
          by_cases h62 : (b == (0x62 : UInt8) && mode == .long64 &&
              !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
          · rw [ite_eq_left h62] at h ⊢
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
          · rw [ite_eq_right h62] at h ⊢
            generalize (if mode == .long64 && (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8) then _
              else _) = rexRes at h ⊢
            rcases rexRes with ⟨envR, off2⟩
            dsimp only at h ⊢
            cases hpm : peekLegacyMap bs off2 with
            | none => rw [hpm] at h; cases h
            | some mp' =>
              rw [hpm] at h
              rw [peekLegacyMap_append_eq (by rw [hpm]; rfl), hpm]
              exact h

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
  LeanQbe.T.XedCore.evalModrmTailMode bytes off env

/-- Classify pattern-level nonterminal behavior for clean semantics & proofs. -/
public inductive PatternNtAction where
  | modrm
  | readLE (valField widthField : String) (nBytes : Nat) (widthVal : Nat)
  | updEnv (f : FieldEnv → Option FieldEnv)
  | noop
  | unknown

/-- Compute field updates `(k, v)` for a zero-width `ZeroWidthNt`, or `none` if rejected. -/
@[expose] public def evalZeroWidthUpdates (env : FieldEnv) :
    ZeroWidthNt → Option (List (String × Nat))
  | .df64 =>
    if env.get "MODE" == 2 then
      let eosz :=
        if env.get "REXW" == 1 then 3
        else if env.get "OSZ" == 1 then 1
        else 3
      some [("DF64", 1), ("EOSZ", eosz)]
    else some []
  | .force64 =>
    if env.get "MODE" == 2 then some [("EOSZ", 3), ("OSZ", 0)] else some []
  | .immune66 =>
    if env.get "REP" != 0 && env.get "OSZ" != 0 then none
    else
      let eosz := if env.get "MODE" == 2 && env.get "REXW" == 1 then 3 else 2
      some [("EOSZ", eosz), ("OSZ", 0)]
  | .immuneRexw =>
    if env.get "MODE" == 2 then
      let eosz := if env.get "OSZ" == 1 && env.get "REXW" == 0 then 1 else 2
      some [("EOSZ", eosz)]
    else some []
  | .refining66 =>
    let mode := env.get "MODE"
    let eosz :=
      if mode == 0 then 1
      else if mode == 2 && env.get "REXW" == 1 then 3
      else 2
    some [("EOSZ", eosz), ("OSZ", 0)]
  | .crWidth =>
    if env.get "MODE" == 2 then some [("EOSZ", 3), ("DF64", 1), ("OSZ", 0)]
    else some [("EOSZ", 2), ("DF32", 1), ("OSZ", 0)]
  | .evapx =>
    if env.get "NO_APX" == 0 then
      if env.get "NF" == 0 && env.get "MASK" == 0 then
        some [("EVVSPACE", 1), ("SCC", 0), ("BCRC", 0)]
      else if env.get "NF" == 1 && env.get "MASK" == 4 then
        some [("EVVSPACE", 1), ("MASK", 0), ("SCC", 0), ("BCRC", 0)]
      else none
    else none
  | .evapxScc =>
    let v3 := env.get "VEXDEST3"
    let v210 := env.get "VEXDEST210"
    if v3 < 2 && v210 < 8 then
      some [("EVVSPACE", 2), ("DFV", v3 * 8 + v210), ("MASK", 0),
            ("VEXDEST4", 0), ("NF", 0), ("BCRC", 0)]
    else none
  | .sae =>
    if env.get "BCRC" == 1 then some [("SAE", 1)] else none
  | .evexr4One =>
    if env.get "NO_APX" != 0 && env.get "REXR4" == 1 then none else some []
  | .branchHint =>
    let h := env.get "HINT"
    if h == 1 then some [("HINT", 3)]
    else if h == 2 then some [("HINT", 4)]
    else some []
  | .cetNoTrack =>
    if env.get "HINT" == 2 then some [("HINT", 5)] else some []
  | .removeSegment => some [("SEG0", 0)]
  | .fixRoundLen vlVal => some [("VL", vlVal), ("VL_IGN", 1)]
  | .avx512Round => some [("ROUNDC", env.get "LLRC" % 4 + 1), ("SAE", 1)]
  | .esize bits =>
    if env.get "REX" == 0 then some [("ELEMENT_SIZE", bits)] else none
  | .noop => some []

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
  match classifyNt nm with
  | .modrm => .modrm
  | .readImm vf wf rule =>
    let (n, w) := evalImmLenRule env rule
    .readLE vf wf n w
  | .one => .updEnv fun e => some (e.set "UIMM0" 1)
  | .zeroWidth zw => .updEnv fun e => (evalZeroWidthUpdates e zw).map (applyFieldUpdates e)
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
  | .updEnv f => (f env).map fun e' => (e', off)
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

private theorem evalModrmTail32_append_eq {bs tail : ByteArray} {off : Nat}
    {env : FieldEnv} (h : (LeanQbe.T.XedCore.evalModrmTail bs off env).isSome) :
    LeanQbe.T.XedCore.evalModrmTail (bs ++ tail) off env =
      LeanQbe.T.XedCore.evalModrmTail bs off env := by
  dsimp only [LeanQbe.T.XedCore.evalModrmTail] at h ⊢
  cases hm3 : (env.get "MOD" == 3)
  · rw [hm3] at h
    have hdisp : ∀ (env1 : FieldEnv) (off1 : Nat) (nd : Bool),
        (if env.get "MOD" == 1 then
           match readUIntLE? bs off1 1 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
           | none => none
         else if env.get "MOD" == 2 || nd then
           match readUIntLE? bs off1 4 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
           | none => none
         else some (env1, off1)).isSome →
        (if env.get "MOD" == 1 then
           match readUIntLE? (bs ++ tail) off1 1 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
           | none => none
         else if env.get "MOD" == 2 || nd then
           match readUIntLE? (bs ++ tail) off1 4 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
           | none => none
         else some (env1, off1)) =
        (if env.get "MOD" == 1 then
           match readUIntLE? bs off1 1 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
           | none => none
         else if env.get "MOD" == 2 || nd then
           match readUIntLE? bs off1 4 with
           | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
           | none => none
         else some (env1, off1)) := by
      intro env1 off1 nd hs
      cases hm1 : (env.get "MOD" == 1)
      · rw [hm1] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        cases hm2 : (env.get "MOD" == 2 || nd)
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [hm2] at hs; simp only [↓reduceIte] at hs ⊢
          cases hd : readUIntLE? bs off1 4 with
          | none => rw [hd] at hs; cases hs
          | some d => rw [readUIntLE?_append_of_some hd]
      · rw [hm1] at hs; simp only [↓reduceIte] at hs ⊢
        cases hd : readUIntLE? bs off1 1 with
        | none => rw [hd] at hs; cases hs
        | some d => rw [readUIntLE?_append_of_some hd]
    cases hrm4 : (env.get "RM" == 4)
    · rw [hrm4] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact hdisp env off _ h
    · rw [hrm4] at h; simp only [↓reduceIte] at h ⊢
      cases hrb : readByteAt? bs off with
      | none => rw [hrb] at h; cases h
      | some sib =>
        rw [hrb] at h
        rw [readByteAt?_append_of_some hrb]
        exact hdisp _ _ _ h
  · simp only [↓reduceIte]

private theorem evalModrmTail_append_eq {bs tail : ByteArray} {off : Nat}
    {env : FieldEnv} (h : (evalModrmTail bs off env).isSome) :
    evalModrmTail (bs ++ tail) off env = evalModrmTail bs off env := by
  dsimp only [evalModrmTail, LeanQbe.T.XedCore.evalModrmTailMode] at h ⊢
  cases hm3 : (env.get "MOD" == 3)
  · rw [hm3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases he1 : (env.get "EASZ" == 1)
    · rw [he1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact evalModrmTail32_append_eq h
    · rw [he1] at h; simp only [↓reduceIte] at h ⊢
      cases hc0 : (env.get "MOD" == 0 && env.get "RM" == 6)
      · rw [hc0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc1 : (env.get "MOD" == 1)
        · rw [hc1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hc2 : (env.get "MOD" == 2)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [hc2] at h; simp only [↓reduceIte] at h ⊢
            cases hd : readUIntLE? bs off 2 with
            | none => rw [hd] at h; cases h
            | some d => rw [readUIntLE?_append_of_some hd]
        · rw [hc1] at h; simp only [↓reduceIte] at h ⊢
          cases hd : readUIntLE? bs off 1 with
          | none => rw [hd] at h; cases h
          | some d => rw [readUIntLE?_append_of_some hd]
      · rw [hc0] at h; simp only [↓reduceIte] at h ⊢
        cases hd : readUIntLE? bs off 2 with
        | none => rw [hd] at h; cases h
        | some d => rw [readUIntLE?_append_of_some hd]
  · simp only [↓reduceIte]

private theorem evalPatternNt_append_eq {bs tail : ByteArray} {off : Nat}
    {env : FieldEnv} {nm : String} (h : (evalPatternNt bs off env nm).isSome) :
    evalPatternNt (bs ++ tail) off env nm = evalPatternNt bs off env nm := by
  dsimp only [evalPatternNt] at h ⊢
  cases hcl : classifyPatternNt env nm with
  | modrm => rw [hcl] at h; exact evalModrmTail_append_eq h
  | readLE vf wf n wv =>
    rw [hcl] at h; dsimp only at h ⊢
    cases hr : readUIntLE? bs off n with
    | none => rw [hr] at h; cases h
    | some v => rw [readUIntLE?_append_of_some hr]
  | updEnv _ | noop | unknown => rfl

private theorem matchPatToks_append_eq {bs tail : ByteArray}
    (pat : List PatTok) {env : FieldEnv} {off : Nat} {bitBuf : List Bool}
    (h : (matchPatToks bs pat env off bitBuf).isSome) :
    matchPatToks (bs ++ tail) pat env off bitBuf = matchPatToks bs pat env off bitBuf := by
  induction pat generalizing env off bitBuf with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | bits bvs =>
      dsimp only [matchPatToks] at h ⊢
      cases htk : takeBits bs off bitBuf bvs.length with
      | none => rw [htk] at h; cases h
      | some r =>
        rw [htk] at h
        rw [takeBits_append_of_some htk]
        dsimp only at h ⊢
        cases hm : matchBitVals bvs r.1 with
        | none => rfl
        | some _ => rw [hm] at h; exact ih h
    | capture fld bvs =>
      dsimp only [matchPatToks] at h ⊢
      cases htk : takeBits bs off bitBuf bvs.length with
      | none => rw [htk] at h; cases h
      | some r =>
        rw [htk] at h
        rw [takeBits_append_of_some htk]
        dsimp only at h ⊢
        cases hm : matchBitVals bvs r.1 with
        | none => rfl
        | some _ => rw [hm] at h; exact ih h
    | captureEq fld bvs op gv =>
      dsimp only [matchPatToks] at h ⊢
      cases htk : takeBits bs off bitBuf bvs.length with
      | none => rw [htk] at h; cases h
      | some r =>
        rw [htk] at h
        rw [takeBits_append_of_some htk]
        dsimp only at h ⊢
        cases hm : matchBitVals bvs r.1 with
        | none => rfl
        | some v =>
          rw [hm] at h; dsimp only at h ⊢
          cases hg : evalGuard (env.set fld v) fld op gv
          · rfl
          · rw [hg] at h; exact ih h
    | guard fld op gv =>
      dsimp only [matchPatToks] at h ⊢
      cases hg : evalGuard env fld op gv
      · rfl
      · rw [hg] at h; exact ih h
    | ntCall nm arg =>
      dsimp only [matchPatToks] at h ⊢
      cases hne : (!bitBuf.isEmpty)
      · rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hnt : evalPatternNt bs off env nm with
        | none => rw [hnt] at h; cases h
        | some r =>
          have hntApp := evalPatternNt_append_eq (tail := tail) (by rw [hnt]; rfl)
          rw [hnt] at h
          rw [hntApp, hnt]
          exact ih h
      · simp only [↓reduceIte]
    | range _ _ _ => rfl
    | «macro» _ => rfl
    | otherwise => rfl
    | reset => rfl
    | encDelete => rfl

private theorem matchFormAt_append_of_some {form : LoweredForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bs tail : ByteArray}
    (h : matchFormAt form sp mp env₁ bs off₀ = some (env₂, len)) :
    matchFormAt form sp mp env₁ (bs ++ tail) off₀ = some (env₂, len) := by
  dsimp only [matchFormAt] at h ⊢
  by_cases hsp : (form.space != sp || form.mapNo != mp) = true
  · rw [ite_eq_left hsp] at h; cases h
  · rw [ite_eq_right hsp] at h ⊢
    cases hm : matchPatToks bs form.pattern env₁ off₀ [] with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [matchPatToks_append_eq form.pattern (by rw [hm]; rfl), hm]
      rw [hm] at h
      rcases r with ⟨e, l⟩
      dsimp only at h ⊢
      by_cases hc : (decide (1 ≤ l) && decide (l ≤ 15) && decide (l ≤ bs.size)) = true
      · rw [ite_eq_left hc] at h
        injection h with hp; injection hp with he hl; subst he hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hc' : (decide (1 ≤ l) && decide (l ≤ 15) && decide (l ≤ (bs ++ tail).size)) =
            true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, ByteArray.size_append]
          exact ⟨⟨hc.1.1, hc.1.2⟩, Nat.le_trans hc.2 (Nat.le_add_right _ _)⟩
        rw [ite_eq_left hc']
      · rw [ite_eq_right hc] at h; cases h

-- ============================================================================
-- 4. Operand Evaluation (`evalFormOperands`)
-- ============================================================================

/-- Resolve a standard XED operand nonterminal (`GPRv_R`, `VGPR64_N`, `rIP`, ...) in `env`. -/
@[expose] public def evalOperandNt (nm : String) (env : FieldEnv) : Option String :=
  LeanQbe.T.XedCore.evalOperandNt nm env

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

public theorem matchFormAt_bounds {f : LoweredForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray}
    (h : matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    1 ≤ len ∧ len ≤ 15 ∧ len ≤ bytes.size := by
  unfold matchFormAt at h
  by_cases hsp : (f.space != sp || f.mapNo != mp) = true
  · rw [ite_eq_left hsp] at h; cases h
  · rw [ite_eq_right hsp] at h
    cases hm : matchPatToks bytes f.pattern env₁ off₀ [] with
    | none => rw [hm] at h; cases h
    | some res =>
      rw [hm] at h
      rcases res with ⟨e, l⟩
      dsimp only at h
      by_cases hcond : (decide (1 ≤ l) && decide (l ≤ 15) && decide (l ≤ bytes.size)) = true
      · rw [ite_eq_left hcond] at h
        injection h with hpair
        injection hpair with _ hlen
        subst hlen
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      · rw [ite_eq_right hcond] at h; cases h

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
private theorem decodes_wf_meta {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bytes inst) :
    inst.formId > 0 ∧ inst.iclass ≠ "" ∧ inst.iform ≠ "" := by
  cases h with
  | mk _ hmem _ _ _ _ =>
    have hok := checkDbWfStatic_formsOk hWf.staticOk _ hmem
    exact ⟨hok.1, hok.2.1, hok.2.2.1⟩

/-- Complete decidable well-formedness checker (`checkDbWfStatic && checkFormsDisjoint`). -/
@[expose] public def checkDbWf (db : LoweredXedDb) : Bool :=
  checkDbWfStatic db && checkFormsDisjoint db.decForms.toList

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

private theorem evalGuard_num_iff {env : FieldEnv} {fld : String} {op : GuardOp}
    {gv : GuardVal} {v : Nat} (hskip : isDecSkipField fld = false)
    (hnum : guardValNum? gv = some v) (heval : evalGuard env fld op gv = true) :
    match op with | .eq => env.get fld = v | .neq => env.get fld ≠ v := by
  unfold evalGuard at heval
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at heval
  cases gv with
  | num n _ | invalid =>
    injection hnum with hnv; subst hnv
    cases op
    · exact beq_iff_eq.mp heval
    · exact bne_iff_ne.mp heval
  | any | ident _ | ntCall _ _ => cases hnum

private theorem evalModrmTail_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"])
    (h : evalModrmTail bytes off env = some (env', off')) :
    env'.get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold evalModrmTail LeanQbe.T.XedCore.evalModrmTailMode LeanQbe.T.XedCore.evalModrmTail at h
  dsimp only at h
  by_cases hm3 : (env.get "MOD" == 3) = true
  · rw [ite_eq_left hm3] at h; cases h; rfl
  · rw [ite_eq_right hm3] at h
    by_cases he1 : (env.get "EASZ" == 1) = true
    · rw [ite_eq_left he1] at h
      by_cases hc0 : (env.get "MOD" == 0 && env.get "RM" == 6) = true
      · rw [ite_eq_left hc0] at h
        cases h2 : readUIntLE? bytes off 2 <;> simp [h2] at h
        rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
      · rw [ite_eq_right hc0] at h
        by_cases hc1 : (env.get "MOD" == 1) = true
        · rw [ite_eq_left hc1] at h
          cases h1 : readUIntLE? bytes off 1 <;> simp [h1] at h
          rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
        · rw [ite_eq_right hc1] at h
          by_cases hc2 : (env.get "MOD" == 2) = true
          · rw [ite_eq_left hc2] at h
            cases h2 : readUIntLE? bytes off 2 <;> simp [h2] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · rw [ite_eq_right hc2] at h; cases h; rfl
    · rw [ite_eq_right he1, ite_eq_right hm3] at h
      by_cases hrm : (env.get "RM" == 4) = true
      · simp only [hrm, ↓reduceIte] at h
        cases hrb : readByteAt? bytes off with
        | none => simp only [hrb] at h; cases h
        | some sib =>
          simp only [hrb] at h
          by_cases hm1 : (env.get "MOD" == 1) = true
          · rw [ite_eq_left hm1] at h
            cases h1 : readUIntLE? bytes (off + 1) 1 <;> simp [h1] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · rw [ite_eq_right hm1] at h
            by_cases hm2 : (env.get "MOD" == 2 || (env.get "MOD" == 0 && sib.toNat % 8 == 5)) = true
            · rw [ite_eq_left hm2] at h
              cases h4 : readUIntLE? bytes (off + 1) 4 <;> simp [h4] at h
              rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
            · rw [ite_eq_right hm2] at h; cases h; simp [FieldEnv.get_set_ne, hk]
      · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hm1 : (env.get "MOD" == 1) = true
        · rw [ite_eq_left hm1] at h
          cases h1 : readUIntLE? bytes off 1 <;> simp [h1] at h
          rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
        · rw [ite_eq_right hm1] at h
          by_cases hm2 : (env.get "MOD" == 2 || (env.get "MOD" == 0 && env.get "RM" == 5)) = true
          · rw [ite_eq_left hm2] at h
            cases h4 : readUIntLE? bytes off 4 <;> simp [h4] at h
            rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
          · rw [ite_eq_right hm2] at h; cases h; rfl

private theorem applyFieldUpdates_preserves {env : FieldEnv} {upds : List (String × Nat)}
    {k : String} (hk : ∀ p ∈ upds, p.1 ≠ k) :
    (applyFieldUpdates env upds).get k = env.get k := by
  induction upds generalizing env with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [applyFieldUpdates]
    rw [ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))]
    exact FieldEnv.get_set_ne env (Ne.symm (hk p List.mem_cons_self)) p.2

private theorem ite_some_keys {c : Bool} {a b : Option (List (String × Nat))}
    {upds : List (String × Nat)} {ks : List String}
    (ha : a = some upds → ∀ p ∈ upds, p.1 ∈ ks)
    (hb : b = some upds → ∀ p ∈ upds, p.1 ∈ ks)
    (h : (if c then a else b) = some upds) :
    ∀ p ∈ upds, p.1 ∈ ks := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; exact ha h
  · rw [ite_eq_right hc] at h; exact hb h

private theorem none_keys {upds : List (String × Nat)} {ks : List String}
    (h : (none : Option (List (String × Nat))) = some upds) :
    ∀ p ∈ upds, p.1 ∈ ks := by
  cases h

private theorem some_keys {xs upds : List (String × Nat)} {ks : List String}
    (hxs : ∀ p ∈ xs, p.1 ∈ ks) (h : some xs = some upds) :
    ∀ p ∈ upds, p.1 ∈ ks := by
  injection h with hu; subst hu; exact hxs

private theorem evalZeroWidthUpdates_keys {env : FieldEnv} {zw : ZeroWidthNt}
    {upds : List (String × Nat)} (h : evalZeroWidthUpdates env zw = some upds) :
    ∀ p ∈ upds, p.1 ∈ zw.modifies := by
  cases zw <;> dsimp only [evalZeroWidthUpdates, ZeroWidthNt.modifies] at h ⊢
  · exact ite_some_keys (some_keys (by simp)) (some_keys (by simp)) h
  · exact ite_some_keys (some_keys (by simp)) (some_keys (by simp)) h
  · exact ite_some_keys none_keys (some_keys (by simp)) h
  · exact ite_some_keys (some_keys (by simp)) (some_keys (by simp)) h
  · exact some_keys (by simp) h
  · exact ite_some_keys (some_keys (by simp)) (some_keys (by simp)) h
  · exact ite_some_keys
      (ite_some_keys (some_keys (by simp)) (ite_some_keys (some_keys (by simp)) none_keys))
      none_keys h
  · by_cases hc : (decide (env.get "VEXDEST3" < 2) && decide (env.get "VEXDEST210" < 8)) = true
    · rw [ite_eq_left hc] at h; exact some_keys (by simp) h
    · rw [ite_eq_right hc] at h; cases h
  · exact ite_some_keys (some_keys (by simp)) none_keys h
  · exact ite_some_keys none_keys (some_keys (by simp)) h
  · exact ite_some_keys (some_keys (by simp))
      (ite_some_keys (some_keys (by simp)) (some_keys (by simp))) h
  · exact ite_some_keys (some_keys (by simp)) (some_keys (by simp)) h
  · exact some_keys (by simp) h
  · exact some_keys (by simp) h
  · exact some_keys (by simp) h
  · exact ite_some_keys (some_keys (by simp)) none_keys h
  · exact some_keys (by simp) h

private theorem evalPatternNt_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ evalNtModifies nm)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k := by
  unfold evalPatternNt classifyPatternNt at h
  dsimp only [evalNtModifies] at hk
  cases hcl : classifyNt nm <;> rw [hcl] at h hk <;> dsimp only at h hk
  · exact evalModrmTail_preserves bytes off env hk h
  · rename_i vf wf rule
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    cases hevr : evalImmLenRule env rule with
    | mk n w =>
      rw [hevr] at h; dsimp only at h
      cases hr : readUIntLE? bytes off n <;> simp [hr] at h
      rcases h with ⟨rfl, _⟩; simp [FieldEnv.get_set_ne, hk]
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp only [List.mem_singleton] at hk
    exact FieldEnv.get_set_ne env hk 1
  · rename_i zw
    cases hu : evalZeroWidthUpdates env zw <;> simp [hu] at h
    rcases h with ⟨rfl, _⟩
    exact applyFieldUpdates_preserves fun p hp =>
      fun heq => hk (heq ▸ evalZeroWidthUpdates_keys hu p hp)
  · cases h

private theorem evalPatternNt_unknown {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} (h1 : isZeroWidthNt nm = false) (h2 : isVarLenNt nm = false) :
    evalPatternNt bytes off env nm = none := by
  unfold evalPatternNt classifyPatternNt
  dsimp only [isZeroWidthNt, isVarLenNt] at h1 h2
  cases hcl : classifyNt nm <;> rw [hcl] at h1 h2 <;> cases h1 <;> cases h2 <;> rfl

private theorem evalPatternNt_zeroWidth {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} {env' : FieldEnv} {off' : Nat}
    (hz : isZeroWidthNt nm = true)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    off' = off := by
  unfold evalPatternNt classifyPatternNt at h
  dsimp only [isZeroWidthNt] at hz
  cases hcl : classifyNt nm <;> rw [hcl] at hz h
  · cases hz
  · cases hz
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · rename_i zw
    cases hu : evalZeroWidthUpdates env zw <;> simp [hu] at h
    exact h.2.symm
  · cases hz

private theorem evalPatternNt_modrm {bytes : ByteArray} {off : Nat} {env : FieldEnv}
    {nm : String} (hm : isModrmNt nm = true) :
    evalPatternNt bytes off env nm = evalModrmTail bytes off env := by
  unfold evalPatternNt classifyPatternNt
  dsimp only [isModrmNt] at hm
  cases hcl : classifyNt nm <;> rw [hcl] at hm <;> first | rfl | cases hm

private theorem evalModrmTail_congr {bytes : ByteArray} {off : Nat} {e₁ e₂ : FieldEnv}
    (hm : e₁.get "MOD" = e₂.get "MOD")
    (hr : e₁.get "RM" = e₂.get "RM")
    (he : e₁.get "EASZ" = e₂.get "EASZ") :
    (evalModrmTail bytes off e₁).map Prod.snd = (evalModrmTail bytes off e₂).map Prod.snd := by
  dsimp only [evalModrmTail, LeanQbe.T.XedCore.evalModrmTailMode,
    LeanQbe.T.XedCore.evalModrmTail]
  rw [hm, hr, he]
  cases hm3 : (e₂.get "MOD" == 3)
  · cases he1 : (e₂.get "EASZ" == 1)
    · cases hrm : (e₂.get "RM" == 4)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (e₂.get "MOD" == 1) <;>
          cases (e₂.get "MOD" == 2 || (e₂.get "MOD" == 0 && e₂.get "RM" == 5)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          cases readUIntLE? bytes off 1 <;>
          cases readUIntLE? bytes off 4 <;> rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases readByteAt? bytes off with
        | none => rfl
        | some sib =>
          dsimp only
          cases (e₂.get "MOD" == 1) <;>
            cases (e₂.get "MOD" == 2 || (e₂.get "MOD" == 0 && sib.toNat % 8 == 5)) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            cases readUIntLE? bytes (off + 1) 1 <;>
            cases readUIntLE? bytes (off + 1) 4 <;> rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (e₂.get "MOD" == 0 && e₂.get "RM" == 6) <;>
        cases (e₂.get "MOD" == 1) <;>
        cases (e₂.get "MOD" == 2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        cases readUIntLE? bytes off 1 <;>
        cases readUIntLE? bytes off 2 <;> rfl
  · simp only [↓reduceIte]; rfl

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
    · have hcondF : (isModrmNt nm && !acc.stoppedBits) = false :=
        Bool.eq_false_iff.mpr fun h => hcond (Bool.and_eq_true_iff.mp h)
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
    dsimp only [matchPatToks] at h
    by_cases hbe : bitBuf.isEmpty = true
    · rw [ite_eq_left hbe] at h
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
    · rw [ite_eq_right hbe] at h; cases h
  | tok :: rest, acc, env, env₁, env₂, off, len, bitPos, bitBuf, hsat, h => by
    simp only [List.foldl_cons]
    cases tok with
    | bits bs =>
      dsimp only [matchPatToks] at h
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
      dsimp only [matchPatToks] at h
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
      dsimp only [matchPatToks] at h
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h; dsimp only at h
          by_cases hev : evalGuard (env.set fld v) fld op gv = true
          · rw [ite_eq_left hev] at h
            exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.captureEq fld bs op gv))
              (env.set fld v) env₁ env₂ r1.2.1 len (bitPos + bs.length) r1.2.2
              (stepSigTok_captureEq_sound hsat htk hm hev) h
          · rw [ite_eq_right hev] at h; cases h
    | guard fld op gv =>
      dsimp only [matchPatToks] at h
      by_cases hev : evalGuard env fld op gv = true
      · rw [ite_eq_left hev] at h
        have hsat' : SigAcc.Sat (stepSigTok acc (.guard fld op gv)) bytes off₀ bitPos off
            bitBuf env env₁ := by
          unfold stepSigTok; simp only [hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact applyGuardToAcc_sound hsat hev
        exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.guard fld op gv))
          env env₁ env₂ off len bitPos bitBuf hsat' h
      · rw [ite_eq_right hev] at h; cases h
    | ntCall nm arg =>
      dsimp only [matchPatToks] at h
      by_cases hbe : (!bitBuf.isEmpty) = true
      · rw [ite_eq_left hbe] at h; cases h
      · rw [ite_eq_right hbe] at h
        have hnil : bitBuf = [] := List.isEmpty_iff.mp (by simpa using hbe)
        subst hnil
        cases hnt : evalPatternNt bytes off env nm with
        | none => rw [hnt] at h; cases h
        | some r1 =>
          rw [hnt] at h
          exact matchPatToks_sigAcc bytes off₀ rest (stepSigTok acc (.ntCall nm arg))
            r1.1 env₁ env₂ r1.2 len bitPos [] (stepSigTok_ntCall_sound hsat hnt) h
    | range _ _ _ | «macro» _ | otherwise | reset | encDelete => cases h

private theorem matchFormAt_satisfies_sig {f : LoweredForm} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray} {len : Nat}
    (h : matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    (extractFormSig f).Sat sp mp env₁ bytes off₀ := by
  unfold matchFormAt at h
  by_cases hsm0 : (f.space != sp || f.mapNo != mp) = true
  · rw [ite_eq_left hsm0] at h; cases h
  · rw [ite_eq_right hsm0] at h
    have hsm := hsm0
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

private theorem sigsOverlap_of_sat {s₁ s₂ : FormSig} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray}
    (h1 : s₁.Sat sp mp env₁ bytes off₀)
    (h2 : s₂.Sat sp mp env₁ bytes off₀) :
    sigsOverlap s₁ s₂ = true := by
  dsimp only [sigsOverlap]
  have hsp : (s₁.space != s₂.space || s₁.mapNo != s₂.mapNo) = false := by
    simp [h1.space_eq, h2.space_eq, h1.map_eq, h2.map_eq]
  have hec := envCompat_of_sat (getVal := env₁.get)
    h1.envEq_ok h1.envNeq_ok h2.envEq_ok h2.envNeq_ok
  obtain ⟨merged, hm, hmSat⟩ := mergeOptBits?_of_sat off₀ 0 s₁.bits s₂.bits
    h1.bits_ok h2.bits_ok
  have hnotOk : ((s₁.notBits ++ s₂.notBits).all
      (fun nb => !bitsMatchExact merged nb.1 nb.2)) = true := by
    simp only [List.all_eq_true, Bool.not_eq_true']
    intro nb hnb
    rcases List.mem_append.mp hnb with h | h
    · exact bitsMatchExact_false_of_sat hmSat (h1.notBits_ok nb h)
    · exact bitsMatchExact_false_of_sat hmSat (h2.notBits_ok nb h)
  rw [h1.not_unsat, h2.not_unsat, hsp, hec, hm]; dsimp only
  rw [hnotOk]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  cases hp1 : s₁.preModrmLen? <;> cases hp2 : s₂.preModrmLen? <;>
    cases hm1 : s₁.modCap? <;> cases hm2 : s₂.modCap? <;>
    cases hr1 : s₁.rmCap? <;> cases hr2 : s₂.rmCap? <;>
    cases he1 : s₁.easzClean <;> cases he2 : s₂.easzClean
  all_goals try rfl
  case some.some.some.some.some.some.true.true k1 k2 m1 m2 r1 r2 =>
    dsimp only
    by_cases hc : (k1 == k2 && m1 == m2 && r1 == r2) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
      rcases m1 with ⟨ms, mw⟩; rcases r1 with ⟨rs, rw⟩
      have hpw1 := h1.postModrm_ok; have hpw2 := h2.postModrm_ok
      rw [hp1, hm1, hr1, he1] at hpw1; rw [hp2, hm2, hr2, he2] at hpw2
      obtain ⟨offPost, hpb1, hpb2⟩ := PostModrmWitness_unique hpw1 hpw2
      exact optBitsCompat_of_sat offPost 0 s₁.postModrmBits s₂.postModrmBits hpb1 hpb2
    · rw [ite_eq_right hc]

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
  let Sat : FormSig → (XedSpace × Nat × FieldEnv × ByteArray × Nat) → Prop :=
    fun sig c => sig.Sat c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  have hov : ∀ {s₁ s₂ : FormSig} {c}, Sat s₁ c → Sat s₂ c → sigsOverlap s₁ s₂ = true :=
    fun h1 h2 => sigsOverlap_of_sat h1 h2
  have hbit : ∀ {s₁ s₂ : FormSig} {c} {d : Nat} {b₁ b₂ : Bool},
      Sat s₁ c → Sat s₂ c →
      s₁.bits[d]? = some (some b₁) → s₂.bits[d]? = some (some b₂) → b₁ = b₂ := by
    intro s₁ s₂ c d b₁ b₂ hs1 hs2 hb1 hb2
    have r1 := hs1.bits_ok d b₁ hb1
    have r2 := hs2.bits_ok d b₂ hb2
    rw [r1] at r2
    exact Option.some.inj r2
  have hcheckSpace : ∀ {es : List FormEntry},
      (∀ p ∈ groupByMapAux [] es, checkBitTrieDisjoint 0 24 p.2 = true) →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt Sat e₁ e₂ := by
    intro es hall e₁ he1 e₂ he2
    by_cases hmp : e₁.sig.mapNo = e₂.sig.mapNo
    · have hb1 : e₁ ∈ bucketOf e₁.sig.mapNo (groupByMapAux [] es) :=
        groupByMapAux_bucketOf [] es e₁ (Or.inr he1)
      have hb2 : e₂ ∈ bucketOf e₁.sig.mapNo (groupByMapAux [] es) := by
        rw [hmp]; exact groupByMapAux_bucketOf [] es e₂ (Or.inr he2)
      have hbMem := bucketOf_mem e₁.sig.mapNo (groupByMapAux [] es) e₁ hb1
      exact checkBitTrieDisjoint_sound Sat hov hbit 24 0
        (hall (e₁.sig.mapNo, bucketOf e₁.sig.mapNo (groupByMapAux [] es)) hbMem) e₁ hb1 e₂ hb2
    · exact Or.inr fun _ hs1 hs2 => hmp (hs1.map_eq.trans hs2.map_eq.symm)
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
  have hdisj : DisjointAt Sat e₁ e₂ := by
    cases hsp1 : e₁.sig.space <;> rw [hsp1] at hin1 hsp <;> rw [← hsp] at hin2
    · exact hcheckSpace hleg e₁ hin1 e₂ hin2
    · exact hcheckSpace hvex e₁ hin1 e₂ hin2
    · exact hcheckSpace hevex e₁ hin1 e₂ hin2
    · exact hcheckSpace hxop e₁ hin1 e₂ hin2
  rcases hdisj with heq | hbot
  · exact heq
  · exact absurd hs2 (hbot (sp, mp, env₁, bytes, off₀) hs1)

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
