/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types

/-!
# Intel XED Bit/Byte Helpers, Form Signatures & Disjointness (`Db/DisjointSig.lean`)

Pure bit-stream/byte-slice helpers (with `ByteArray` append-tail invariance),
computable abstract signatures (`FormSig`), bit-trie bucketing (`checkFormsDisjoint`),
and parameterized `checkBitTrieDisjoint_sound` used by `Db/Semantics.lean` to
discharge `XedDb.Wf` constructively (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Semantics

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db

-- ============================================================================
-- 1. Pure Bit-Level & Byte-Slice Helpers (With Append-Tail Invariance)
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

public theorem readUIntLE?_append_eq {bs tail : ByteArray} {off n : Nat}
    (h : (readUIntLE? bs off n).isSome) :
    readUIntLE? (bs ++ tail) off n = readUIntLE? bs off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => unfold readUIntLE? at h ⊢; grind

attribute [local grind =] readUIntLE?_append_eq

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

public theorem takeBits_append_eq {bs tail : ByteArray} {off n : Nat}
    {bitBuf : List Bool} (h : (takeBits bs off bitBuf n).isSome) :
    takeBits (bs ++ tail) off bitBuf n = takeBits bs off bitBuf n := by
  induction n generalizing off bitBuf with
  | zero => rfl
  | succ k ih => unfold takeBits at h ⊢; cases bitBuf <;> grind

attribute [local grind =] takeBits_append_eq

public theorem takeBits_append_of_some {bs tail : ByteArray} {off n off' : Nat}
    {bitBuf out buf' : List Bool}
    (h : takeBits bs off bitBuf n = some (out, off', buf')) :
    takeBits (bs ++ tail) off bitBuf n = some (out, off', buf') := by
  grind

/-- Read bit `bitPos` (0 = MSB of byte `off₀`) from `bytes`. -/
@[expose] public def readBitAt? (bytes : ByteArray) (off₀ bitPos : Nat) : Option Bool :=
  match readByteAt? bytes (off₀ + bitPos / 8) with
  | none => none
  | some b => (byteBitsMSB b)[bitPos % 8]?

/-- Predicate stating that concrete bytes starting at bit `baseBit` agree with `bs`. -/
@[expose] public def bitsMatchAt (bytes : ByteArray) (off₀ baseBit : Nat)
    (bs : List (Option Bool)) : Prop :=
  ∀ (i : Nat) (b : Bool), bs[i]? = some (some b) → readBitAt? bytes off₀ (baseBit + i) = some b

/-- Predicate stating that concrete bytes falsify the negated bit vector `nb`. -/
@[expose] public def notBitsSatisfied (bytes : ByteArray) (off₀ : Nat) (nb : Nat × List Bool) :
    Prop :=
  ∃ (i : Nat) (b : Bool), nb.2[i]? = some b ∧ readBitAt? bytes off₀ (nb.1 + i) ≠ some b

/-- Decoder-skip (`DS` in `all-fields.txt`) fields are encoder-side annotations, not dec guards. -/
@[expose] public def isDecSkipField (fld : String) : Bool :=
  fld == "SKIP_OSZ" || fld == "NOREX2" || fld == "NEED_SIB" || fld == "ENC_DELETE"

/-- Convert `v` into an MSB-first fixed-width `List Bool` of length `w`. -/
@[expose] public def natToBools (w v : Nat) : List Bool :=
  match w with
  | 0 => []
  | k + 1 => natToBools k (v / 2) ++ [v % 2 == 1]

/-- Convert a `BitVal` to `Option Bool` (`none` for wildcards). -/
@[expose] public def bitValToOptBool : BitVal → Option Bool
  | .b0 => some false
  | .b1 => some true
  | .wild _ => none

/-- Extract the numeric operand checked by `evalGuard`, if any. -/
@[expose] public def guardValNum? : GuardVal → Option Nat
  | .num v _ => some v
  | .invalid => some 0
  | _ => none

/-- Byte-length / bit-width rule for immediate and displacement pattern nonterminals. -/
public inductive ImmLenRule where
  | fixed (nBytes widthVal : Nat)
  | zEosz
  | vEosz
  | vEasz
  deriving DecidableEq, Repr

/-- Classification of zero-byte pattern nonterminals modeled by `evalPatternNt`. -/
public inductive ZeroWidthNt where
  | df64
  | force64
  | immune66
  | immuneRexw
  | refining66
  | crWidth
  | evapx
  | evapxScc
  | sae
  | evexr4One
  | branchHint
  | cetNoTrack
  | removeSegment
  | fixRoundLen (vlVal : Nat)
  | avx512Round
  | esize (bits : Nat)
  | noop
  deriving DecidableEq, Repr

/-- Unified static classification of XED pattern nonterminals. -/
public inductive NtKind where
  | modrm
  | readImm (valField widthField : String) (rule : ImmLenRule)
  | one
  | zeroWidth (zw : ZeroWidthNt)
  | unknown
  deriving DecidableEq, Repr

/-- Classify a pattern nonterminal once for both `evalPatternNt` and `DisjointSig`. -/
@[expose] public def classifyNt (nm : String) : NtKind :=
  match nm with
  | "MODRM" | "MODRM64alt32" | "MODRM32" | "MODRM16"
  | "VMODRM_XMM" | "VMODRM_YMM"
  | "UISA_VMODRM_XMM" | "UISA_VMODRM_YMM" | "UISA_VMODRM_ZMM" => .modrm
  | "ONE" => .one
  | "SIMM8" | "UIMM8" | "SE_IMM8" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 1 8)
  | "UIMM8_1" => .readImm "UIMM1" "IMM1_BYTES" (.fixed 1 1)
  | "UIMM16" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 2 16)
  | "UIMM32" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 4 32)
  | "SIMMz" => .readImm "UIMM0" "IMM_WIDTH" .zEosz
  | "UIMMv" => .readImm "UIMM0" "IMM_WIDTH" .vEosz
  | "BRDISP8" | "MEMDISP8" => .readImm "DISP" "DISP_WIDTH" (.fixed 1 8)
  | "MEMDISP16" => .readImm "DISP" "DISP_WIDTH" (.fixed 2 16)
  | "BRDISP32" | "MEMDISP32" => .readImm "DISP" "DISP_WIDTH" (.fixed 4 32)
  | "BRDISPz" => .readImm "DISP" "DISP_WIDTH" .zEosz
  | "BRDISP64" => .readImm "DISP" "DISP_WIDTH" (.fixed 8 64)
  | "MEMDISP" | "MEMDISPv" => .readImm "DISP" "DISP_WIDTH" .vEasz
  | "DF64" => .zeroWidth .df64
  | "FORCE64" | "IMMUNE66_LOOP64" => .zeroWidth .force64
  | "IMMUNE66" => .zeroWidth .immune66
  | "IMMUNE_REXW" => .zeroWidth .immuneRexw
  | "REFINING66" | "IGNORE66" => .zeroWidth .refining66
  | "CR_WIDTH" => .zeroWidth .crWidth
  | "EVAPX" => .zeroWidth .evapx
  | "EVAPX_SCC" => .zeroWidth .evapxScc
  | "SAE" => .zeroWidth .sae
  | "EVEXR4_ONE" => .zeroWidth .evexr4One
  | "BRANCH_HINT" => .zeroWidth .branchHint
  | "CET_NO_TRACK" => .zeroWidth .cetNoTrack
  | "REMOVE_SEGMENT" => .zeroWidth .removeSegment
  | "FIX_ROUND_LEN128" => .zeroWidth (.fixRoundLen 0)
  | "FIX_ROUND_LEN512" => .zeroWidth (.fixRoundLen 2)
  | "AVX512_ROUND" => .zeroWidth .avx512Round
  | "ESIZE_4_BITS" => .zeroWidth (.esize 4)
  | "ESIZE_8_BITS" => .zeroWidth (.esize 8)
  | "ESIZE_16_BITS" => .zeroWidth (.esize 16)
  | "ESIZE_32_BITS" => .zeroWidth (.esize 32)
  | "ESIZE_64_BITS" => .zeroWidth (.esize 64)
  | "ESIZE_128_BITS" => .zeroWidth (.esize 128)
  | "OSZ_NONTERM" | "ASZ_NONTERM" | "PREFIX66" | "OVERRIDE_SEG0" | "OVERRIDE_SEG1"
  | "NELEM_FULL" | "NELEM_HALF" | "NELEM_FULLMEM" | "NELEM_TUPLE1"
  | "NELEM_TUPLE2" | "NELEM_TUPLE4" | "NELEM_TUPLE8" | "NELEM_MOVDDUP"
  | "NELEM_GSCAT" | "NELEM_MEM128" | "NELEM_OCTUPLE" | "NELEM_QUARTERMEM"
  | "NELEM_HALFMEM" | "NELEM_TUPLE1_4X" | "NELEM_TUPLE1_BYTE"
  | "NELEM_TUPLE1_WORD" | "NELEM_TUPLE1_SCALAR"
  | "NELEM_EIGHTHMEM" | "NELEM_ONE" | "NELEM_QUARTER" => .zeroWidth .noop
  | _ => .unknown

/-- True iff `nm` is a ModRM nonterminal dispatched to `evalModrmTail`. -/
@[expose] public def isModrmNt (nm : String) : Bool :=
  match classifyNt nm with
  | .modrm => true
  | _ => false

/-- True iff `nm` is a zero-byte pattern nonterminal in `classifyPatternNt`. -/
@[expose] public def isZeroWidthNt (nm : String) : Bool :=
  match classifyNt nm with
  | .one | .zeroWidth _ => true
  | _ => false

/-- True iff `nm` is a variable-byte pattern nonterminal in `classifyPatternNt`. -/
@[expose] public def isVarLenNt (nm : String) : Bool :=
  match classifyNt nm with
  | .modrm | .readImm .. => true
  | _ => false

/-- Fields that a zero-width nonterminal `zw` may modify in `FieldEnv`. -/
@[expose] public def ZeroWidthNt.modifies : ZeroWidthNt → List String
  | .df64 => ["DF64", "EOSZ"]
  | .force64 | .immune66 | .refining66 => ["EOSZ", "OSZ"]
  | .immuneRexw => ["EOSZ"]
  | .crWidth => ["EOSZ", "DF32", "DF64", "OSZ"]
  | .evapx => ["EVVSPACE", "MASK", "SCC", "BCRC"]
  | .evapxScc => ["EVVSPACE", "DFV", "MASK", "VEXDEST4", "NF", "BCRC"]
  | .sae => ["SAE"]
  | .evexr4One | .noop => []
  | .branchHint | .cetNoTrack => ["HINT"]
  | .removeSegment => ["SEG0"]
  | .fixRoundLen _ => ["VL", "VL_IGN"]
  | .avx512Round => ["ROUNDC", "SAE"]
  | .esize _ => ["ELEMENT_SIZE"]

/-- Fields that `evalPatternNt bytes off env nm` may write in `FieldEnv`. -/
@[expose] public def evalNtModifies (nm : String) : List String :=
  match classifyNt nm with
  | .modrm => ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]
  | .readImm vf wf _ => [vf, wf]
  | .one => ["UIMM0"]
  | .zeroWidth zw => zw.modifies
  | .unknown => []

@[expose] public def assocLookup? {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else assocLookup? rest k

@[expose] public def assocErase {α : Type} (k : String) :
    List (String × α) → List (String × α)
  | [] => []
  | (k', v) :: rest => if k == k' then assocErase k rest else (k', v) :: assocErase k rest

@[expose] public def assocInsert {α : Type} (k : String) (v : α)
    (xs : List (String × α)) : List (String × α) :=
  (k, v) :: assocErase k xs

@[expose] public def envNeqHas (xs : List (String × Nat)) (k : String) (v : Nat) : Bool :=
  xs.any fun p => p.1 == k && p.2 == v

/-- Refine wildcard/consistent bits in `bs` starting at bit index `start`. -/
@[expose] public def setBitsAt :
    List (Option Bool) → Nat → List Bool → Option (List (Option Bool))
  | bs, _, [] => some bs
  | [], _, _ :: _ => none
  | ob :: rest, 0, v :: vs =>
    match ob with
    | some b =>
      if b == v then
        match setBitsAt rest 0 vs with
        | some tl => some (some v :: tl)
        | none => none
      else none
    | none =>
      match setBitsAt rest 0 vs with
      | some tl => some (some v :: tl)
      | none => none
  | ob :: rest, k + 1, v :: vs =>
    match setBitsAt rest k (v :: vs) with
    | some tl => some (ob :: tl)
    | none => none

/-- Check whether `merged` forces every bit in `vs` starting at bit index `start`. -/
@[expose] public def bitsMatchExact (merged : List (Option Bool)) (start : Nat) :
    List Bool → Bool
  | [] => true
  | v :: vs =>
    match merged[start]? with
    | some (some b) => (b == v) && bitsMatchExact merged (start + 1) vs
    | _ => false

/-- Abstract bit-stream and field-guard signature extracted from a `LoweredForm`. -/
public structure FormSig where
  space : XedSpace
  mapNo : Nat
  unsat : Bool := false
  bits : List (Option Bool) := []
  notBits : List (Nat × List Bool) := []
  envEq : List (String × Nat) := []
  envNeq : List (String × Nat) := []
  preModrmLen? : Option Nat := none
  modCap? : Option (Nat × Nat) := none
  rmCap? : Option (Nat × Nat) := none
  easzClean : Bool := false
  postModrmBits : List (Option Bool) := []
  deriving DecidableEq, Repr, Inhabited

/-- Accumulator state for symbolic abstract execution of `LoweredForm.pattern`. -/
public structure SigAcc where
  unsat : Bool := false
  stoppedBits : Bool := false
  bits : List (Option Bool) := []
  notBits : List (Nat × List Bool) := []
  envEq : List (String × Nat) := []
  envNeq : List (String × Nat) := []
  dirty : List String := []
  caps : List (String × Nat × Nat) := []
  inPostModrm : Bool := false
  preModrmLen? : Option Nat := none
  modCap? : Option (Nat × Nat) := none
  rmCap? : Option (Nat × Nat) := none
  easzClean : Bool := false
  postModrmBits : List (Option Bool) := []
  deriving DecidableEq, Repr, Inhabited

/-- Incorporate a single guard `(fld, op, gv)` into `acc`. -/
@[expose] public def applyGuardToAcc (acc : SigAcc) (fld : String) (op : GuardOp)
    (gv : GuardVal) : SigAcc :=
  if acc.unsat || isDecSkipField fld then acc
  else
    match guardValNum? gv with
    | none => acc
    | some v =>
      match assocLookup? acc.caps fld with
      | some (start, w) =>
        if v < 2 ^ w then
          match op with
          | .eq =>
            match setBitsAt acc.bits start (natToBools w v) with
            | some bits' => { acc with bits := bits' }
            | none => { acc with unsat := true }
          | .neq => { acc with notBits := (start, natToBools w v) :: acc.notBits }
        else
          match op with
          | .eq => { acc with unsat := true }
          | .neq => acc
      | none =>
        if acc.dirty.contains fld then acc
        else
          match op with
          | .eq =>
            let conflict :=
              match assocLookup? acc.envEq fld with
              | some v' => v' != v
              | none => false
            if conflict || envNeqHas acc.envNeq fld v then { acc with unsat := true }
            else { acc with envEq := assocInsert fld v acc.envEq }
          | .neq =>
            let conflict :=
              match assocLookup? acc.envEq fld with
              | some v' => v' == v
              | none => false
            if conflict then { acc with unsat := true }
            else { acc with envNeq := (fld, v) :: acc.envNeq }

/-- Step symbolic signature accumulator `acc` across one `PatTok`. -/
@[expose] public def stepSigTok (acc : SigAcc) (tok : PatTok) : SigAcc :=
  if acc.unsat then acc
  else
    match tok with
    | .bits bs =>
      let optBs := bs.map bitValToOptBool
      if !acc.stoppedBits then
        { acc with bits := acc.bits ++ optBs }
      else if acc.inPostModrm then
        { acc with postModrmBits := acc.postModrmBits ++ optBs }
      else acc
    | .capture fld bs =>
      let dirty1 := if fld == "MOD" then "MOD3" :: fld :: acc.dirty else fld :: acc.dirty
      let baseCaps := if fld == "MOD" then assocErase "MOD3" acc.caps else acc.caps
      if !acc.stoppedBits then
        let start := acc.bits.length
        { acc with
          bits := acc.bits ++ bs.map bitValToOptBool
          dirty := dirty1
          caps := assocInsert fld (start, bs.length) baseCaps }
      else
        { acc with
          inPostModrm := false
          dirty := dirty1
          caps := assocErase fld baseCaps }
    | .captureEq fld bs op gv =>
      let dirty1 := fld :: acc.dirty
      let acc1 :=
        if !acc.stoppedBits then
          let start := acc.bits.length
          { acc with
            bits := acc.bits ++ bs.map bitValToOptBool
            dirty := dirty1
            caps := assocInsert fld (start, bs.length) acc.caps }
        else
          { acc with
            inPostModrm := false
            dirty := dirty1
            caps := assocErase fld acc.caps }
      applyGuardToAcc acc1 fld op gv
    | .guard fld op gv =>
      applyGuardToAcc acc fld op gv
    | .ntCall nm _ =>
      if !acc.stoppedBits && acc.bits.length % 8 != 0 then
        { acc with unsat := true }
      else if !isZeroWidthNt nm && !isVarLenNt nm then
        { acc with unsat := true }
      else
        let mods := evalNtModifies nm
        let dirty1 := mods ++ acc.dirty
        let caps1 := mods.foldl (fun cs m => assocErase m cs) acc.caps
        if isZeroWidthNt nm then
          { acc with dirty := dirty1, caps := caps1 }
        else if isModrmNt nm && !acc.stoppedBits then
          let modC := assocLookup? acc.caps "MOD"
          let rmC := assocLookup? acc.caps "RM"
          if !acc.dirty.contains "EASZ" && modC.isSome && rmC.isSome then
            { acc with
              stoppedBits := true
              inPostModrm := true
              preModrmLen? := some (acc.bits.length / 8)
              modCap? := modC
              rmCap? := rmC
              easzClean := true
              postModrmBits := []
              dirty := dirty1
              caps := caps1 }
          else
            { acc with
              stoppedBits := true, inPostModrm := false, dirty := dirty1, caps := caps1 }
        else
          { acc with
            stoppedBits := true, inPostModrm := false, dirty := dirty1, caps := caps1 }
    | .range .. | .macro .. | .otherwise | .reset | .encDelete =>
      { acc with unsat := true }

/-- Extract a sound abstract `FormSig` directly from `f.space`, `f.mapNo`, and `f.pattern`. -/
@[expose] public def extractFormSig (f : LoweredForm) : FormSig :=
  let acc := f.pattern.foldl stepSigTok {}
  let unsatTail := !acc.stoppedBits && acc.bits.length % 8 != 0
  let unsatNot := acc.notBits.any fun nb => bitsMatchExact acc.bits nb.1 nb.2
  { space := f.space
  , mapNo := f.mapNo
  , unsat := acc.unsat || unsatTail || unsatNot
  , bits := acc.bits
  , notBits := acc.notBits
  , envEq := acc.envEq
  , envNeq := acc.envNeq
  , preModrmLen? := acc.preModrmLen?
  , modCap? := acc.modCap?
  , rmCap? := acc.rmCap?
  , easzClean := acc.easzClean
  , postModrmBits := acc.postModrmBits }

@[expose] public def envCompat (eq1 neq1 eq2 neq2 : List (String × Nat)) : Bool :=
  eq1.all (fun p =>
    (match assocLookup? eq2 p.1 with | some v => v == p.2 | none => true) &&
    !envNeqHas neq2 p.1 p.2) &&
  eq2.all (fun p => !envNeqHas neq1 p.1 p.2)

@[expose] public def mergeOptBits? :
    List (Option Bool) → List (Option Bool) → Option (List (Option Bool))
  | [], bs => some bs
  | as, [] => some as
  | a :: as, b :: bs =>
    let head? : Option (Option Bool) :=
      match a, b with
      | some x, some y => if x == y then some (some x) else none
      | some x, none => some (some x)
      | none, some y => some (some y)
      | none, none => some none
    match head?, mergeOptBits? as bs with
    | some h, some tl => some (h :: tl)
    | _, _ => none

@[expose] public def optBitsCompat : List (Option Bool) → List (Option Bool) → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs =>
    (match a, b with
     | some x, some y => x == y
     | _, _ => true) && optBitsCompat as bs

/-- Decidable compatibility test for two abstract `FormSig`s (soundness: `false` ⇒ disjoint). -/
@[expose] public def sigsOverlap (s₁ s₂ : FormSig) : Bool :=
  if s₁.unsat || s₂.unsat then false
  else if s₁.space != s₂.space || s₁.mapNo != s₂.mapNo then false
  else if !envCompat s₁.envEq s₁.envNeq s₂.envEq s₂.envNeq then false
  else
    match mergeOptBits? s₁.bits s₂.bits with
    | none => false
    | some merged =>
      if !(s₁.notBits ++ s₂.notBits).all (fun nb => !bitsMatchExact merged nb.1 nb.2) then
        false
      else
        match s₁.preModrmLen?, s₂.preModrmLen?, s₁.modCap?, s₂.modCap?,
              s₁.rmCap?, s₂.rmCap?, s₁.easzClean, s₂.easzClean with
        | some k1, some k2, some m1, some m2, some r1, some r2, true, true =>
          if k1 == k2 && m1 == m2 && r1 == r2 then
            optBitsCompat s₁.postModrmBits s₂.postModrmBits
          else true
        | _, _, _, _, _, _, _, _ => true

public structure FormEntry where
  form : LoweredForm
  sig : FormSig
  deriving DecidableEq, Repr, Inhabited

@[expose] public def checkPairwise : List FormEntry → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun e' => !sigsOverlap e.sig e'.sig || e.form == e'.form) &&
    checkPairwise rest

@[expose] public def checkCross (xs ys : List FormEntry) : Bool :=
  xs.all fun x => ys.all fun y => !sigsOverlap x.sig y.sig || x.form == y.form

@[expose] public def splitAtBitAux (d : Nat)
    (w b0 b1 : List FormEntry) :
    List FormEntry → List FormEntry × List FormEntry × List FormEntry
  | [] => (w, b0, b1)
  | e :: rest =>
    match e.sig.bits[d]? with
    | some (some false) => splitAtBitAux d w (e :: b0) b1 rest
    | some (some true) => splitAtBitAux d w b0 (e :: b1) rest
    | _ => splitAtBitAux d (e :: w) b0 b1 rest

@[expose] public def checkBitTrieDisjoint (d : Nat) : Nat → List FormEntry → Bool
  | 0, es => checkPairwise es
  | fuel + 1, es =>
    if es.length ≤ 16 then checkPairwise es
    else
      let (wild, b0, b1) := splitAtBitAux d [] [] [] es
      if b0.isEmpty && b1.isEmpty then
        checkBitTrieDisjoint (d + 1) fuel es
      else
        checkBitTrieDisjoint (d + 1) fuel wild &&
        checkCross wild b0 &&
        checkCross wild b1 &&
        checkBitTrieDisjoint (d + 1) fuel b0 &&
        checkBitTrieDisjoint (d + 1) fuel b1

@[expose] public def insertMapBucket (mp : Nat) (e : FormEntry) :
    List (Nat × List FormEntry) → List (Nat × List FormEntry)
  | [] => [(mp, [e])]
  | (k, es) :: rest =>
    if k == mp then (k, e :: es) :: rest
    else (k, es) :: insertMapBucket mp e rest

@[expose] public def groupByMapAux :
    List (Nat × List FormEntry) → List FormEntry → List (Nat × List FormEntry)
  | acc, [] => acc
  | acc, e :: rest => groupByMapAux (insertMapBucket e.sig.mapNo e acc) rest

@[expose] public def splitBySpaceAux
    (leg vex evex xop : List FormEntry) :
    List FormEntry →
    List FormEntry × List FormEntry × List FormEntry × List FormEntry
  | [] => (leg, vex, evex, xop)
  | e :: rest =>
    if e.sig.unsat then splitBySpaceAux leg vex evex xop rest
    else
      match e.sig.space with
      | .legacy => splitBySpaceAux (e :: leg) vex evex xop rest
      | .vex => splitBySpaceAux leg (e :: vex) evex xop rest
      | .evex => splitBySpaceAux leg vex (e :: evex) xop rest
      | .xop => splitBySpaceAux leg vex evex (e :: xop) rest

@[expose] public def mkFormEntriesAux (acc : List FormEntry) :
    List LoweredForm → List FormEntry
  | [] => acc
  | f :: rest => mkFormEntriesAux ({ form := f, sig := extractFormSig f } :: acc) rest

/-- Decidable pairwise disjointness checker for any `List LoweredForm` (`<= std3`). -/
@[expose] public def checkFormsDisjoint (fs : List LoweredForm) : Bool :=
  let entries := mkFormEntriesAux [] fs
  let (leg, vex, evex, xop) := splitBySpaceAux [] [] [] [] entries
  let checkSpace (es : List FormEntry) : Bool :=
    (groupByMapAux [] es).all fun (_, bucket) => checkBitTrieDisjoint 0 24 bucket
  checkSpace leg && checkSpace vex && checkSpace evex && checkSpace xop

public theorem natToBools_length (w v : Nat) : (natToBools w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [natToBools, ih]

public theorem assocLookup?_mem {α : Type} :
    ∀ {xs : List (String × α)} {k : String} {v : α},
      assocLookup? xs k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    unfold assocLookup? at h
    cases hk : (k == k')
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (assocLookup?_mem h)
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have heq := beq_iff_eq.mp hk
      subst heq h
      exact List.mem_cons_self

public theorem assocLookup?_erase_eq {α : Type} (k : String) (xs : List (String × α)) :
    assocLookup? (assocErase k xs) k = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    unfold assocErase
    cases h : (k == p.1)
    · simp [assocLookup?, h, ih]
    · exact ih

public theorem assocLookup?_erase_ne {α : Type} {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    (xs : List (String × α)) :
    assocLookup? (assocErase k₁ xs) k₂ = assocLookup? xs k₂ := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    unfold assocErase
    cases h1 : (k₁ == p.1)
    · simp only [Bool.false_eq_true, ↓reduceIte, assocLookup?]
      cases h2 : (k₂ == p.1) <;> simp [ih]
    · have hk : p.1 = k₁ := (beq_iff_eq.mp h1).symm
      rw [← hk] at hne
      simp [assocLookup?, beq_eq_false_iff_ne.mpr hne.symm, ih]

public theorem assocLookup?_insert_eq {α : Type} (k : String) (v : α)
    (xs : List (String × α)) :
    assocLookup? (assocInsert k v xs) k = some v := by
  simp [assocInsert, assocLookup?]

public theorem assocLookup?_insert_ne {α : Type} {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    (v : α) (xs : List (String × α)) :
    assocLookup? (assocInsert k₁ v xs) k₂ = assocLookup? xs k₂ := by
  have h : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [assocInsert, assocLookup?, h, Bool.false_eq_true, ↓reduceIte,
    assocLookup?_erase_ne hne]

public theorem assocErase_mem_subset {α : Type} {k : String} {p : String × α}
    {xs : List (String × α)} (hp : p ∈ assocErase k xs) : p ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons x rest ih =>
    unfold assocErase at hp
    split at hp
    · exact List.mem_cons_of_mem _ (ih hp)
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

public theorem foldl_assocErase_mem {α : Type} (mods : List String)
    (cs : List (String × α)) {k : String} (hk : k ∈ mods) :
    assocLookup? (mods.foldl (fun acc m => assocErase m acc) cs) k = none := by
  induction mods generalizing cs with
  | nil => cases hk
  | cons m rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | hrest
    · have hnone : ∀ (ms : List String) (acc : List (String × α)),
          assocLookup? acc k = none →
          assocLookup? (ms.foldl (fun a x => assocErase x a) acc) k = none := by
        intro ms
        induction ms with
        | nil => intro acc h; exact h
        | cons x rs ih' =>
          intro acc h
          simp only [List.foldl_cons]
          apply ih'
          by_cases he : x = k
          · subst he; exact assocLookup?_erase_eq x acc
          · rw [assocLookup?_erase_ne he]; exact h
      exact hnone rest _ (assocLookup?_erase_eq k cs)
    · exact ih _ hrest

public theorem foldl_assocErase_not_mem {α : Type} (mods : List String)
    (cs : List (String × α)) {k : String} (hk : k ∉ mods) :
    assocLookup? (mods.foldl (fun acc m => assocErase m acc) cs) k = assocLookup? cs k := by
  induction mods generalizing cs with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or] at hk ⊢
    rw [ih _ hk.2, assocLookup?_erase_ne (Ne.symm hk.1)]

public theorem splitAtBitAux_sound (d : Nat) :
    ∀ (w b0 b1 es : List FormEntry),
      (∀ x ∈ b0, x.sig.bits[d]? = some (some false)) →
      (∀ x ∈ b1, x.sig.bits[d]? = some (some true)) →
      let res := splitAtBitAux d w b0 b1 es
      (∀ x ∈ w ++ b0 ++ b1 ++ es, x ∈ res.1 ∨ x ∈ res.2.1 ∨ x ∈ res.2.2) ∧
      (∀ x ∈ res.2.1, x.sig.bits[d]? = some (some false)) ∧
      (∀ x ∈ res.2.2, x.sig.bits[d]? = some (some true))
  | w, b0, b1, [], hb0, hb1 => by
    refine ⟨?_, hb0, hb1⟩
    intro x hx
    simp only [List.append_nil, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  | w, b0, b1, e :: rest, hb0, hb1 => by
    unfold splitAtBitAux
    cases hbit : e.sig.bits[d]? with
    | none =>
      have ih := splitAtBitAux_sound d (e :: w) b0 b1 rest hb0 hb1
      refine ⟨?_, ih.2.1, ih.2.2⟩
      intro x hx
      apply ih.1
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with ((hx | hx) | hx) | (rfl | hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inr hx
    | some ob =>
      cases ob with
      | none =>
        have ih := splitAtBitAux_sound d (e :: w) b0 b1 rest hb0 hb1
        refine ⟨?_, ih.2.1, ih.2.2⟩
        intro x hx
        apply ih.1
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with ((hx | hx) | hx) | (rfl | hx)
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inr hx
      | some b =>
        cases b with
        | false =>
          have hb0' : ∀ x ∈ e :: b0, x.sig.bits[d]? = some (some false) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hbit
            · exact hb0 x hrest
          have ih := splitAtBitAux_sound d w (e :: b0) b1 rest hb0' hb1
          refine ⟨?_, ih.2.1, ih.2.2⟩
          intro x hx
          apply ih.1
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ((hx | hx) | hx) | (rfl | hx)
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr hx
        | true =>
          have hb1' : ∀ x ∈ e :: b1, x.sig.bits[d]? = some (some true) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hbit
            · exact hb1 x hrest
          have ih := splitAtBitAux_sound d w b0 (e :: b1) rest hb0 hb1'
          refine ⟨?_, ih.2.1, ih.2.2⟩
          intro x hx
          apply ih.1
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ((hx | hx) | hx) | (rfl | hx)
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact Or.inl (Or.inr (Or.inr hx))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr hx

public def bucketOf (mp : Nat) : List (Nat × List FormEntry) → List FormEntry
  | [] => []
  | (k, es) :: rest => if k == mp then es else bucketOf mp rest

public theorem bucketOf_mem (mp : Nat) :
    ∀ (acc : List (Nat × List FormEntry)) (x : FormEntry),
      x ∈ bucketOf mp acc → (mp, bucketOf mp acc) ∈ acc
  | [], _, hx => by cases hx
  | (k, es) :: rest, x, hx => by
    unfold bucketOf at hx ⊢
    by_cases hkm : k = mp
    · subst hkm
      simp only [beq_self_eq_true, ↓reduceIte] at hx ⊢
      exact List.mem_cons_self
    · have hbf : (k == mp) = false := beq_eq_false_iff_ne.mpr hkm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact List.mem_cons_of_mem _ (bucketOf_mem mp rest x hx)

public theorem bucketOf_insertMapBucket (k mp : Nat) (e : FormEntry) :
    ∀ acc : List (Nat × List FormEntry),
      bucketOf k (insertMapBucket mp e acc) =
        if k == mp then e :: bucketOf k acc else bucketOf k acc
  | [] => by
    unfold insertMapBucket
    by_cases hkm : k = mp
    · subst hkm; simp [bucketOf]
    · have hbf : (k == mp) = false := beq_eq_false_iff_ne.mpr hkm
      have hbf2 : (mp == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkm)
      simp [bucketOf, hbf, hbf2]
  | (k0, es0) :: rest => by
    unfold insertMapBucket
    by_cases h0 : k0 = mp
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, bucketOf]
      by_cases hk : k = k0
      · subst hk; simp
      · have hbf : (k == k0) = false := beq_eq_false_iff_ne.mpr hk
        have hbf2 : (k0 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
        simp [hbf, hbf2]
    · have hbf0 : (k0 == mp) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hbf0, Bool.false_eq_true, ↓reduceIte, bucketOf]
      by_cases hk0 : k0 = k
      · subst hk0
        have hkm : (k0 == mp) = false := hbf0
        simp [hkm]
      · have hbfk : (k0 == k) = false := beq_eq_false_iff_ne.mpr hk0
        simp only [hbfk, Bool.false_eq_true, ↓reduceIte]
        exact bucketOf_insertMapBucket k mp e rest

public theorem groupByMapAux_bucketOf :
    ∀ (acc : List (Nat × List FormEntry)) (es : List FormEntry) (x : FormEntry),
      (x ∈ bucketOf x.sig.mapNo acc ∨ x ∈ es) →
      x ∈ bucketOf x.sig.mapNo (groupByMapAux acc es)
  | acc, [], x, hx => by
    rcases hx with hx | hx
    · exact hx
    · cases hx
  | acc, e :: rest, x, hx => by
    unfold groupByMapAux
    apply groupByMapAux_bucketOf
    rw [bucketOf_insertMapBucket]
    rcases hx with hx | hmem
    · left; split <;> simp [hx]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · left; simp
      · right; exact hrest

public theorem splitBySpaceAux_sound :
    ∀ (leg vex evex xop es : List FormEntry),
      let res := splitBySpaceAux leg vex evex xop es
      (∀ e ∈ leg, e ∈ res.1) ∧
      (∀ e ∈ vex, e ∈ res.2.1) ∧
      (∀ e ∈ evex, e ∈ res.2.2.1) ∧
      (∀ e ∈ xop, e ∈ res.2.2.2) ∧
      (∀ e ∈ es, e.sig.unsat = false →
        match e.sig.space with
        | .legacy => e ∈ res.1
        | .vex => e ∈ res.2.1
        | .evex => e ∈ res.2.2.1
        | .xop => e ∈ res.2.2.2)
  | leg, vex, evex, xop, [] =>
    ⟨(fun _ h => h), (fun _ h => h), (fun _ h => h), (fun _ h => h),
     (fun _ h => absurd h (by simp))⟩
  | leg, vex, evex, xop, e :: rest => by
    unfold splitBySpaceAux
    by_cases hu : e.sig.unsat = true
    · simp only [hu, ↓reduceIte]
      have ih := splitBySpaceAux_sound leg vex evex xop rest
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
      intro x hx hsat
      rcases List.mem_cons.mp hx with rfl | hrest
      · rw [hu] at hsat; cases hsat
      · exact ih.2.2.2.2 x hrest hsat
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      cases hsp : e.sig.space
      · have ih := splitBySpaceAux_sound (e :: leg) vex evex xop rest
        refine ⟨(fun x hx => ih.1 x (List.mem_cons_of_mem _ hx)), ih.2.1, ih.2.2.1,
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg (e :: vex) evex xop rest
        refine ⟨ih.1, (fun x hx => ih.2.1 x (List.mem_cons_of_mem _ hx)), ih.2.2.1,
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg vex (e :: evex) xop rest
        refine ⟨ih.1, ih.2.1, (fun x hx => ih.2.2.1 x (List.mem_cons_of_mem _ hx)),
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg vex evex (e :: xop) rest
        refine ⟨ih.1, ih.2.1, ih.2.2.1,
          (fun x hx => ih.2.2.2.1 x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.2.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat

public theorem mkFormEntriesAux_sound :
    ∀ (acc : List FormEntry) (fs : List LoweredForm),
      (∀ e ∈ acc, e ∈ mkFormEntriesAux acc fs) ∧
      (∀ f ∈ fs, { form := f, sig := extractFormSig f } ∈ mkFormEntriesAux acc fs)
  | acc, [] => ⟨(fun _ h => h), (fun _ h => absurd h (by simp))⟩
  | acc, f :: rest => by
    unfold mkFormEntriesAux
    have ih := mkFormEntriesAux_sound ({ form := f, sig := extractFormSig f } :: acc) rest
    refine ⟨(fun e he => ih.1 e (List.mem_cons_of_mem _ he)), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ih.1 _ List.mem_cons_self
    · exact ih.2 x hrest

-- ============================================================================
-- Bit-Cursor, Bit-Match, Signature Compatibility & Generic Bit-Trie Soundness
-- ============================================================================

public theorem byteBitsMSB_length (b : UInt8) : (byteBitsMSB b).length = 8 := rfl

@[expose] public def BitCursorInv (bytes : ByteArray) (off₀ bitPos off : Nat)
    (bitBuf : List Bool) : Prop :=
  if bitPos % 8 = 0 then
    off = off₀ + bitPos / 8 ∧ bitBuf = []
  else
    ∃ b, readByteAt? bytes (off₀ + bitPos / 8) = some b ∧
      off = off₀ + bitPos / 8 + 1 ∧
      bitBuf = (byteBitsMSB b).drop (bitPos % 8)

public theorem BitCursorInv_empty_mod {bytes : ByteArray} {off₀ bitPos off : Nat}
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

public theorem takeBits_step1 {bytes : ByteArray} {off₀ bitPos off : Nat}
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

public theorem takeBits_cursor {bytes : ByteArray} {off₀ : Nat} :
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

public theorem bitsToNatBE_lt (bs : List Bool) : bitsToNatBE bs < 2 ^ bs.length := by
  induction bs using list_snoc_ind with
  | hnil => simp [bitsToNatBE]
  | hsnoc bs b ih =>
    rw [bitsToNatBE_append, List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp <;> omega

public theorem bitsToNatBE_eq_natToBools :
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

public theorem bitsToNatBE_natToBools {w v : Nat} (hlt : v < 2 ^ w) :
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
      have hb : bitsToNatBE (b :: bs) =
          (if b then 1 else 0) * 2 ^ bs.length + bitsToNatBE bs := by
        unfold bitsToNatBE; rw [List.foldl_cons]; simp [bitsToNatBE_foldl]
      rw [hb, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ bs.length),
        ← Nat.mul_assoc, Nat.add_assoc]

public theorem matchBitVals_spec {pat : List BitVal} {bits : List Bool} {v : Nat}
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

public theorem bitsMatchAt_empty (bytes : ByteArray) (off₀ baseBit : Nat) :
    bitsMatchAt bytes off₀ baseBit [] :=
  fun _ _ h => by cases h

public theorem bitsMatchAt_append_bitVals {bytes : ByteArray} {off₀ baseBit : Nat}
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

public theorem bitsMatchAt_shift {bytes : ByteArray} {off₀ baseBit : Nat}
    {ob : Option Bool} {rest : List (Option Bool)}
    (h : bitsMatchAt bytes off₀ baseBit (ob :: rest)) :
    (∀ b : Bool, ob = some b → readBitAt? bytes off₀ baseBit = some b) ∧
    bitsMatchAt bytes off₀ (baseBit + 1) rest :=
  ⟨fun b hb => by subst hb; exact h 0 b rfl,
   fun i b hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) b hi⟩

public theorem bitsMatchAt_cons {bytes : ByteArray} {off₀ baseBit : Nat}
    {ob : Option Bool} {rest : List (Option Bool)}
    (h0 : ∀ b : Bool, ob = some b → readBitAt? bytes off₀ baseBit = some b)
    (hrest : bitsMatchAt bytes off₀ (baseBit + 1) rest) :
    bitsMatchAt bytes off₀ baseBit (ob :: rest) := by
  intro i b hi
  cases i with
  | zero => exact h0 b (Option.some.inj hi)
  | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrest j b hi

public theorem setBitsAt_spec {bytes : ByteArray} (off₀ : Nat) :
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

public theorem bitsMatchExact_false_of_sat {bytes : ByteArray} {off₀ : Nat}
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
      have ih' := ih (start + 1) k b' hbj
        (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hne')
      cases hget : merged[start]? with
      | none => rfl
      | some ob => cases ob <;> simp [ih']

public theorem envCompat_of_sat {eq1 neq1 eq2 neq2 : List (String × Nat)}
    {getVal : String → Nat}
    (he1 : ∀ p ∈ eq1, getVal p.1 = p.2) (hn1 : ∀ p ∈ neq1, getVal p.1 ≠ p.2)
    (he2 : ∀ p ∈ eq2, getVal p.1 = p.2) (hn2 : ∀ p ∈ neq2, getVal p.1 ≠ p.2) :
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

public theorem mergeOptBits?_of_sat {bytes : ByteArray} (off₀ : Nat) :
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
        exact ⟨some y :: tl, rfl,
          bitsMatchAt_cons (fun z hz => by cases hz; exact hb0 _ rfl) htl⟩
    | some x =>
      cases b with
      | none =>
        exact ⟨some x :: tl, rfl,
          bitsMatchAt_cons (fun z hz => by cases hz; exact ha0 _ rfl) htl⟩
      | some y =>
        have hx := ha0 x rfl
        have hy := hb0 y rfl
        rw [hx] at hy; injection hy with hxy; subst hxy
        exact ⟨some x :: tl, by simp,
          bitsMatchAt_cons (fun z hz => by cases hz; exact hx) htl⟩

public theorem optBitsCompat_of_sat {bytes : ByteArray} (off₀ : Nat) :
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

/-- Generic pairwise-disjointness relation over an abstract `Sat : FormSig → α → Prop`. -/
@[expose] public def DisjointAt {α : Type} (Sat : FormSig → α → Prop)
    (e₁ e₂ : FormEntry) : Prop :=
  e₁.form = e₂.form ∨ ∀ a : α, Sat e₁.sig a → Sat e₂.sig a → False

public theorem DisjointAt.symm {α : Type} {Sat : FormSig → α → Prop}
    {e₁ e₂ : FormEntry} (h : DisjointAt Sat e₁ e₂) :
    DisjointAt Sat e₂ e₁ :=
  match h with
  | Or.inl heq => Or.inl heq.symm
  | Or.inr hdisj => Or.inr fun a h2 h1 => hdisj a h1 h2

public theorem DisjointAt.of_bool_check {α : Type} (Sat : FormSig → α → Prop)
    (hov : ∀ {s₁ s₂ : FormSig} {a : α}, Sat s₁ a → Sat s₂ a → sigsOverlap s₁ s₂ = true)
    {e₁ e₂ : FormEntry}
    (h : (!sigsOverlap e₁.sig e₂.sig || e₁.form == e₂.form) = true) :
    DisjointAt Sat e₁ e₂ := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with hno | heq
  · exact Or.inr fun a h1 h2 => by
      have hov' := hov h1 h2
      rw [hno] at hov'; cases hov'
  · exact Or.inl heq

public theorem DisjointAt.of_bit_diff {α : Type} (Sat : FormSig → α → Prop)
    (hbit : ∀ {s₁ s₂ : FormSig} {a : α} {d : Nat} {b₁ b₂ : Bool},
      Sat s₁ a → Sat s₂ a →
      s₁.bits[d]? = some (some b₁) → s₂.bits[d]? = some (some b₂) → b₁ = b₂)
    {d : Nat} {e₁ e₂ : FormEntry}
    (h0 : e₁.sig.bits[d]? = some (some false))
    (h1 : e₂.sig.bits[d]? = some (some true)) :
    DisjointAt Sat e₁ e₂ := by
  refine Or.inr fun a hs1 hs2 => ?_
  have heq := hbit hs1 hs2 h0 h1
  cases heq

public theorem checkPairwise_sound {α : Type} (Sat : FormSig → α → Prop)
    (hov : ∀ {s₁ s₂ : FormSig} {a : α}, Sat s₁ a → Sat s₂ a → sigsOverlap s₁ s₂ = true) :
    ∀ {es : List FormEntry},
      checkPairwise es = true →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt Sat e₁ e₂
  | [], _ => fun _ h => absurd h (by simp)
  | e :: rest, h => by
    unfold checkPairwise at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have ih := checkPairwise_sound Sat hov h.2
    intro e₁ h1 e₂ h2
    rcases List.mem_cons.mp h1 with rfl | hr1 <;> rcases List.mem_cons.mp h2 with rfl | hr2
    · exact Or.inl rfl
    · exact DisjointAt.of_bool_check Sat hov (h.1 e₂ hr2)
    · exact (DisjointAt.of_bool_check Sat hov (h.1 e₁ hr1)).symm
    · exact ih e₁ hr1 e₂ hr2

public theorem checkCross_sound {α : Type} (Sat : FormSig → α → Prop)
    (hov : ∀ {s₁ s₂ : FormSig} {a : α}, Sat s₁ a → Sat s₂ a → sigsOverlap s₁ s₂ = true)
    {xs ys : List FormEntry} (h : checkCross xs ys = true) :
    ∀ x ∈ xs, ∀ y ∈ ys, DisjointAt Sat x y := by
  unfold checkCross at h
  simp only [List.all_eq_true] at h
  intro x hx y hy
  exact DisjointAt.of_bool_check Sat hov (h x hx y hy)

/-- Generic soundness of `checkBitTrieDisjoint` for any signature interpretation `Sat`
satisfying `sigsOverlap_of_sat` (`hov`) and bit-consistency (`hbit`). -/
public theorem checkBitTrieDisjoint_sound {α : Type} (Sat : FormSig → α → Prop)
    (hov : ∀ {s₁ s₂ : FormSig} {a : α}, Sat s₁ a → Sat s₂ a → sigsOverlap s₁ s₂ = true)
    (hbit : ∀ {s₁ s₂ : FormSig} {a : α} {d : Nat} {b₁ b₂ : Bool},
      Sat s₁ a → Sat s₂ a →
      s₁.bits[d]? = some (some b₁) → s₂.bits[d]? = some (some b₂) → b₁ = b₂) :
    ∀ (fuel d : Nat) {es : List FormEntry},
      checkBitTrieDisjoint d fuel es = true →
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, DisjointAt Sat e₁ e₂
  | 0, _, es, h => checkPairwise_sound Sat hov h
  | fuel + 1, d, es, h => by
    unfold checkBitTrieDisjoint at h
    by_cases hlen : es.length ≤ 16
    · simp only [hlen, ↓reduceIte] at h
      exact checkPairwise_sound Sat hov h
    · simp only [hlen, ↓reduceIte] at h
      cases hsplit : splitAtBitAux d [] [] [] es with
      | mk wild p =>
        rcases p with ⟨b0, b1⟩
        rw [hsplit] at h; dsimp only at h
        by_cases hemp : (b0.isEmpty && b1.isEmpty) = true
        · simp only [hemp, ↓reduceIte] at h
          exact checkBitTrieDisjoint_sound Sat hov hbit fuel (d + 1) h
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨hw, hwb0⟩, hwb1⟩, hb0⟩, hb1⟩
          have hdw := checkBitTrieDisjoint_sound Sat hov hbit fuel (d + 1) hw
          have hdb0 := checkBitTrieDisjoint_sound Sat hov hbit fuel (d + 1) hb0
          have hdb1 := checkBitTrieDisjoint_sound Sat hov hbit fuel (d + 1) hb1
          have hc0 := checkCross_sound Sat hov hwb0
          have hc1 := checkCross_sound Sat hov hwb1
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
          · exact DisjointAt.of_bit_diff Sat hbit (h0ok e₁ m1) (h1ok e₂ m2)
          · exact (hc1 e₂ m2 e₁ m1).symm
          · exact (DisjointAt.of_bit_diff Sat hbit (h0ok e₂ m2) (h1ok e₁ m1)).symm
          · exact hdb1 e₁ m1 e₂ m2

end LeanQbe.T.Examples.Xed.Db.Semantics
