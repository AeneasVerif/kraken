module

public import LeanQbe.T.Amd64.AsmV2.XedSubsetText

/-!
# Minimal Auditable Intel XED Subset Spec & Decoder (`XedSpec`)

Parses verbatim Intel XED instruction blocks (`XedSubsetText.xedSubsetBlocks`) directly via
`parseXedBlock` and defines the declarative `XedDecodes bytes inst` relation (`evalSpinePrefix`,
`matchFormAt`, `evalFormOperands`, `evalXedMem`).

Target CPUID feature baseline (`evalSpinePrefix`): 64-bit long mode (`MODE = 2`) with
`CPUID.80000001H:ECX.LZCNT[bit 5] = 1` (`LZCNT = 1`) and
`CPUID.(EAX=07H,ECX=0):EBX.BMI1[bit 3] = 1` (`TZCNT = 1`), under which `F3 0F BD` decodes as
`LZCNT` and `F3 0F BC` decodes as `TZCNT` (rather than `BSR`/`BSF` on pre-ABM/BMI1 CPUs).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

/-! ## 1. Core Types & `FieldEnv` -/

inductive XedSpace where
  | legacy
  | vex
  | evex
  deriving DecidableEq, Repr, Inhabited

inductive XedBitVal where
  | b0
  | b1
  | wild
  deriving DecidableEq, Repr, Inhabited

inductive XedGuardOp where
  | eq
  | neq
  deriving DecidableEq, Repr, Inhabited

inductive XedPatTok where
  | bits (bs : List XedBitVal)
  | capture (fld : String) (bs : List XedBitVal)
  | guard (fld : String) (op : XedGuardOp) (val : Nat)
  | nt (nm : String)
  deriving DecidableEq, Repr, Inhabited

structure XedOpSpec where
  lhs : String
  rhs : String
  rw : String
  vis : String
  width : String
  deriving DecidableEq, Repr, Inhabited

structure XedForm where
  iclass : String
  uname : String
  iform : String
  space : XedSpace
  mapNo : Nat
  pattern : List XedPatTok
  operands : List XedOpSpec
  deriving DecidableEq, Repr, Inhabited

structure FieldEnv where
  entries : List (String × Nat) := []
  deriving DecidableEq, Repr, Inhabited

@[expose] def FieldEnv.empty : FieldEnv := ⟨[]⟩

@[expose] def FieldEnv.lookupAux (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupAux k rest

@[expose] def FieldEnv.get (env : FieldEnv) (k : String) : Nat :=
  (FieldEnv.lookupAux k env.entries).getD 0

@[expose] def FieldEnv.setAux (k : String) (v : Nat) :
    List (String × Nat) → List (String × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest else (k', v') :: setAux k v rest

@[expose] def FieldEnv.set (env : FieldEnv) (k : String) (v : Nat) : FieldEnv :=
  ⟨FieldEnv.setAux k v env.entries⟩

/-! ## 2. Mini XED Block Parser (`parseXedBlock`) -/

/-! ## 2. Mini Structural XED Block Parser (`parseXedBlock`) -/

@[expose] def u8sToString (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

@[expose] def splitOnByte (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b == sep then [] :: splitOnByte sep rest
    else
      match splitOnByte sep rest with
      | [] => [[b]]
      | hd :: tl => (b :: hd) :: tl

@[expose] def splitOnceByte (sep : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b == sep then some ([], rest)
    else
      match splitOnceByte sep rest with
      | none => none
      | some (l, r) => some (b :: l, r)

@[expose] def splitOnceSeq (a b : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | x :: y :: rest =>
    if x == a && y == b then some ([], rest)
    else
      match splitOnceSeq a b (y :: rest) with
      | none => none
      | some (l, r) => some (x :: l, r)
  | [_] => none

@[expose] def isSpaceByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

@[expose] def dropLeadingWs : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isSpaceByte b then dropLeadingWs rest else b :: rest

@[expose] def trimWsU8 (bs : List UInt8) : List UInt8 :=
  (dropLeadingWs (dropLeadingWs bs).reverse).reverse

@[expose] def isRelevantXedHead : List UInt8 → Bool
  | 73 :: 67 :: _ => true
  | 73 :: 70 :: _ => true
  | 85 :: 78 :: _ => true
  | 80 :: 65 :: _ => true
  | 79 :: 80 :: _ => true
  | _ => false

@[expose] def splitWsU8 : List UInt8 → List UInt8 → List (List UInt8)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | b :: rest, cur =>
    if isSpaceByte b then
      if cur.isEmpty then splitWsU8 rest []
      else cur.reverse :: splitWsU8 rest []
    else splitWsU8 rest (b :: cur)

@[expose] def hexValU8? (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

@[expose] def parseNatU8Aux (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: rest =>
    let n := b.toNat
    if 48 ≤ n && n ≤ 57 then parseNatU8Aux (acc * 10 + (n - 48)) rest
    else none

@[expose] def parseNatU8 : List UInt8 → Option Nat
  | [] => none
  | b :: rest => parseNatU8Aux 0 (b :: rest)

@[expose] def parseHexByteU8? : List UInt8 → Option UInt8
  | [48, 120, h, l] | [48, 88, h, l] =>
    match hexValU8? h, hexValU8? l with
    | some hv, some lv => some (UInt8.ofNat (hv * 16 + lv))
    | _, _ => none
  | _ => none

@[expose] def bytePatBits (b : UInt8) : List XedBitVal :=
  let n := b.toNat
  [ (n / 128) % 2 == 1, (n / 64) % 2 == 1, (n / 32) % 2 == 1, (n / 16) % 2 == 1
  , (n / 8) % 2 == 1, (n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1 ].map
    (fun bit => if bit then .b1 else .b0)

@[expose] def parseBitLitAux : List UInt8 → Option (List XedBitVal)
  | [] => some []
  | 95 :: cs => parseBitLitAux cs
  | 48 :: cs => (XedBitVal.b0 :: ·) <$> parseBitLitAux cs
  | 49 :: cs => (XedBitVal.b1 :: ·) <$> parseBitLitAux cs
  | _ => none

@[expose] def parseFieldBitsU8 : List UInt8 → Option (List XedBitVal)
  | 48 :: 98 :: cs | 48 :: 66 :: cs => parseBitLitAux cs
  | [] => none
  | cs =>
    if cs.all (fun b => 97 ≤ b.toNat && b.toNat ≤ 122) then
      some (cs.map fun _ => .wild)
    else none

@[expose] def expandStateMacro? (tok : String) : Option (List XedPatTok) :=
  match tok with
  | "mode64" => some [.guard "MODE" .eq 2]
  | "not64" => some [.guard "MODE" .neq 2]
  | "66_prefix" => some [.guard "OSZ" .eq 1]
  | "no66_prefix" => some [.guard "OSZ" .eq 0]
  | "nolock_prefix" => some [.guard "LOCK" .eq 0]
  | "lock_prefix" => some [.guard "LOCK" .eq 1]
  | "norex2_prefix" => some [.guard "REX2" .eq 0]
  | "rex2_refining_prefix" => some [.guard "REX2" .eq 1]
  | "norexw_prefix" => some [.guard "REXW" .eq 0]
  | "rexw_prefix" => some [.guard "REXW" .eq 1]
  | "W0" => some [.guard "REXW" .eq 0]
  | "W1" => some [.guard "REXW" .eq 1]
  | "osz_refining_prefix" => some [.guard "REP" .eq 0, .guard "OSZ" .eq 1]
  | "no_refining_prefix" => some [.guard "REP" .eq 0, .guard "OSZ" .eq 0]
  | "f3_refining_prefix" | "refining_f3" => some [.guard "REP" .eq 3]
  | "not_refining_f3" => some [.guard "REP" .neq 3]
  | "norexb_prefix" => some [.guard "REXB" .eq 0]
  | "norexb4_prefix" => some [.guard "REXB4" .eq 0]
  | "VV1" => some [.guard "VEXVALID" .eq 1]
  | "EVV" => some [.guard "VEXVALID" .eq 2]
  | "V0F" => some [.guard "MAP" .eq 1]
  | "V0F38" => some [.guard "MAP" .eq 2]
  | "V0F3A" => some [.guard "MAP" .eq 3]
  | "VNP" => some [.guard "VEX_PREFIX" .eq 0]
  | "V66" => some [.guard "VEX_PREFIX" .eq 1]
  | "VF2" => some [.guard "VEX_PREFIX" .eq 2]
  | "VF3" => some [.guard "VEX_PREFIX" .eq 3]
  | "VL128" => some [.guard "VL" .eq 0]
  | "VL256" => some [.guard "VL" .eq 1]
  | "VL512" => some [.guard "VL" .eq 2]
  | "NOVSR" => some [.guard "VEXDEST3" .eq 1, .guard "VEXDEST210" .eq 7]
  | "NOEVSR" =>
    some [.guard "VEXDEST3" .eq 1, .guard "VEXDEST210" .eq 7, .guard "VEXDEST4" .eq 0]
  | _ => none

@[expose] def parsePatTokU8 (bs : List UInt8) : Except String (List XedPatTok) :=
  match parseHexByteU8? bs with
  | some b => .ok [.bits (bytePatBits b)]
  | none =>
    match bs with
    | 48 :: 98 :: cs | 48 :: 66 :: cs =>
      match parseBitLitAux cs with
      | some bits => .ok [.bits bits]
      | none => .error s!"XedSpec: bad binary literal '{u8sToString bs}'"
    | _ =>
      match bs.reverse with
      | 41 :: 40 :: nmRev => .ok [.nt (u8sToString nmRev.reverse)]
      | 93 :: restRev =>
        let tokStr := u8sToString bs
        match expandStateMacro? tokStr with
        | some ts => .ok ts
        | none =>
          match splitOnceByte 91 restRev.reverse with
          | some (fld, inner) =>
            match parseFieldBitsU8 inner with
            | some bits => .ok [.capture (u8sToString fld) bits]
            | none => .error s!"XedSpec: bad capture '{tokStr}'"
          | none => .error s!"XedSpec: malformed bracket '{tokStr}'"
      | _ =>
        let tokStr := u8sToString bs
        match expandStateMacro? tokStr with
        | some ts => .ok ts
        | none =>
          match splitOnceSeq 33 61 bs with
          | some (fld, vs) =>
            match parseNatU8 vs with
            | some v => .ok [.guard (u8sToString fld) .neq v]
            | none => .error s!"XedSpec: bad != guard '{tokStr}'"
          | none =>
            match splitOnceByte 61 bs with
            | some (fld, vs) =>
              match parseNatU8 vs with
              | some v => .ok [.guard (u8sToString fld) .eq v]
              | none => .error s!"XedSpec: bad = guard '{tokStr}'"
            | none => .error s!"XedSpec: unknown pattern token '{tokStr}'"

@[expose] def parsePatToksU8 : List (List UInt8) → Except String (List XedPatTok)
  | [] => .ok []
  | t :: rest => do
    let ts ← parsePatTokU8 t
    let tl ← parsePatToksU8 rest
    .ok (ts ++ tl)

@[expose] def parseOpSpecU8 (bs : List UInt8) : Except String XedOpSpec :=
  let (lhs, restBs) :=
    match splitOnceByte 61 bs with
    | some (l, r) => if l.contains 58 then ("", bs) else (u8sToString l, r)
    | none => ("", bs)
  let parts := (splitOnByte 58 restBs).map u8sToString
  match lhs, parts with
  | "", opLhs :: rw :: rest =>
    let vis := if rest.contains "IMPL" then "IMPL" else if rest.contains "SUPP" then "SUPP"
      else "EXPLICIT"
    let w := (rest.find? (fun p => p != "IMPL" && p != "SUPP" && p != "spw")).getD ""
    .ok { lhs := opLhs, rhs := "", rw, vis, width := w }
  | _, rhs :: rw :: rest =>
    let vis := if rest.contains "IMPL" then "IMPL" else if rest.contains "SUPP" then "SUPP"
      else "EXPLICIT"
    let w := (rest.find? (fun p => p != "IMPL" && p != "SUPP" && p != "spw")).getD ""
    .ok { lhs, rhs, rw, vis, width := w }
  | _, _ => .error s!"XedSpec: malformed operand '{u8sToString bs}'"

@[expose] def parseOpSpecsU8 : List (List UInt8) → Except String (List XedOpSpec)
  | [] => .ok []
  | t :: rest => do
    if t.take 14 == [69, 77, 88, 95, 66, 82, 79, 65, 68, 67, 65, 83, 84, 95] then
      parseOpSpecsU8 rest
    else
      let op ← parseOpSpecU8 t
      let tl ← parseOpSpecsU8 rest
      .ok (op :: tl)

@[expose] def inferSpaceAndMapU8 (toks : List (List UInt8)) : XedSpace × Nat :=
  let strs := toks.map u8sToString
  if strs.contains "EVV" then
    let mp := if strs.contains "V0F38" then 2 else if strs.contains "V0F3A" then 3 else 1
    (.evex, mp)
  else if strs.contains "VV1" then
    let mp := if strs.contains "V0F38" then 2 else if strs.contains "V0F3A" then 3 else 1
    (.vex, mp)
  else
    match strs with
    | "0x0F" :: "0x38" :: _ => (.legacy, 2)
    | "0x0F" :: "0x3A" :: _ => (.legacy, 3)
    | "0x0F" :: _ => (.legacy, 1)
    | _ => (.legacy, 0)

@[expose] def stripHashU8 : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b == 35 then [] else b :: stripHashU8 rest

@[expose] def flushXedForm (forms : List XedForm) (ic un ifm : String) :
    Option (List UInt8) → Option (List UInt8) → Except String (List XedForm)
  | none, none => .ok forms
  | some pBs, some oBs => do
    let pToks := splitWsU8 pBs []
    let pat ← parsePatToksU8 pToks
    let ops ← parseOpSpecsU8 (splitWsU8 oBs [])
    let (sp, mp) := inferSpaceAndMapU8 pToks
    .ok (forms ++ [{ iclass := ic, uname := un, iform := ifm,
                      space := sp, mapNo := mp, pattern := pat, operands := ops }])
  | some pBs, none => .error s!"XedSpec: PATTERN without OPERANDS: {u8sToString pBs}"
  | none, some oBs => .error s!"XedSpec: OPERANDS without PATTERN: {u8sToString oBs}"

@[expose] def parseXedLinesAux (ic un : String) (p? o? : Option (List UInt8))
    (forms : List XedForm) : List (List UInt8) → Except String (List XedForm)
  | [] => do
    let forms' ← flushXedForm forms ic un "" p? o?
    if ic.isEmpty then .error "XedSpec: missing ICLASS"
    else if forms'.isEmpty then .error s!"XedSpec: no forms in {ic}"
    else .ok forms'
  | rawLn :: rest =>
    let lead := dropLeadingWs rawLn
    if !isRelevantXedHead lead then
      parseXedLinesAux ic un p? o? forms rest
    else
      let ln := trimWsU8 (stripHashU8 lead)
      match splitOnceByte 58 ln with
      | none => parseXedLinesAux ic un p? o? forms rest
      | some (kRaw, vRaw) =>
        let k := u8sToString (trimWsU8 kRaw)
        let vTrim := trimWsU8 vRaw
        if k == "ICLASS" then
          parseXedLinesAux (u8sToString vTrim) un p? o? forms rest
        else if k == "UNAME" then
          parseXedLinesAux ic (u8sToString vTrim) p? o? forms rest
        else if k == "PATTERN" then do
          let forms' ← flushXedForm forms ic un "" p? o?
          parseXedLinesAux ic un (some vTrim) none forms' rest
        else if k == "OPERANDS" then
          parseXedLinesAux ic un p? (some vTrim) forms rest
        else if k == "IFORM" then do
          let forms' ← flushXedForm forms ic un (u8sToString vTrim) p? o?
          parseXedLinesAux ic un none none forms' rest
        else
          parseXedLinesAux ic un p? o? forms rest

/-- Parse one verbatim `{ ... }` XED block into its `List XedForm`. -/
@[expose] def parseXedBlock (raw : String) : Except String (List XedForm) :=
  parseXedLinesAux "" "" none none [] (splitOnByte 10 raw.toByteArray.data.toList)

theorem splitOnByte_append (sep : UInt8) (a b : List UInt8) (ha : a.any (· == sep) = false) :
    splitOnByte sep (a ++ sep :: b) = a :: splitOnByte sep b := by
  induction a with
  | nil => simp [splitOnByte]
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at ha
    have hne : (x == sep) = false := ha.1
    simp only [List.cons_append, splitOnByte, hne, Bool.false_eq_true, ↓reduceIte, ih ha.2]

theorem splitOnByte_noSep (sep : UInt8) (a : List UInt8) (ha : a.any (· == sep) = false) :
    splitOnByte sep a = [a] := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at ha
    have hne : (x == sep) = false := ha.1
    simp only [splitOnByte, hne, Bool.false_eq_true, ↓reduceIte, ih ha.2]

theorem splitOnByte_xedJoinLines (ls : List String)
    (hno : ls.all (fun l => !(l.toByteArray.data.toList.any (· == 10))) = true) :
    splitOnByte 10 (xedJoinLines ls).toByteArray.data.toList =
      match ls with | [] => [[]] | _ => ls.map (·.toByteArray.data.toList) := by
  match ls with
  | [] => rfl
  | [a] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hno
    exact splitOnByte_noSep 10 a.toByteArray.data.toList hno
  | a :: b :: rest =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hno
    have ha := hno.1
    have hrest : (b :: rest).all (fun l => !(l.toByteArray.data.toList.any (· == 10))) = true := by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
      exact hno.2
    have ih := splitOnByte_xedJoinLines (b :: rest) hrest
    have hba : (xedJoinLines (a :: b :: rest)).toByteArray.data.toList =
        a.toByteArray.data.toList ++ (10 : UInt8) ::
          (xedJoinLines (b :: rest)).toByteArray.data.toList := by
      simp [xedJoinLines]; rfl
    rw [hba, splitOnByte_append 10 _ _ ha, ih]
    rfl

theorem parseXedBlock_xedJoinLines (a : String) (rest : List String)
    (hno : (a :: rest).all (fun l => !(l.toByteArray.data.toList.any (· == 10))) = true) :
    parseXedBlock (xedJoinLines (a :: rest)) =
      parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) := by
  unfold parseXedBlock
  rw [splitOnByte_xedJoinLines (a :: rest) hno]

/-! ## 3. Declarative Spine & Pattern Matching (`evalSpinePrefix`, `matchFormAt`) -/

@[expose] def byteBitsMSB (b : UInt8) : List Bool :=
  let n := b.toNat
  [ (n / 128) % 2 == 1, (n / 64) % 2 == 1, (n / 32) % 2 == 1, (n / 16) % 2 == 1
  , (n / 8) % 2 == 1, (n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1 ]

@[expose] def matchBitVals (pat : List XedBitVal) (bits : List Bool) : Option Nat :=
  let rec go (acc : Nat) : List XedBitVal → List Bool → Option Nat
    | [], [] => some acc
    | .b0 :: ps, false :: bs => go (acc * 2) ps bs
    | .b1 :: ps, true :: bs => go (acc * 2 + 1) ps bs
    | .wild :: ps, b :: bs => go (acc * 2 + if b then 1 else 0) ps bs
    | _, _ => none
  go 0 pat bits

@[expose] def readByteAt? (bytes : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bytes.size then some (bytes.get off h) else none

@[expose] def readUIntLE? (bytes : ByteArray) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | k + 1 =>
    match readByteAt? bytes off, readUIntLE? bytes (off + 1) k with
    | some b, some hi => some (b.toNat + hi * 256)
    | _, _ => none

@[expose] def takeBits (bytes : ByteArray) (off : Nat) (bitBuf : List Bool)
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

@[expose] def resetRex (env : FieldEnv) : FieldEnv :=
  if env.get "REX" == 0 then env
  else ((((env.set "REX" 0).set "REXW" 0).set "REXR" 0).set "REXX" 0).set "REXB" 0

@[expose] def stepLegacyPrefix (env : FieldEnv) (b : UInt8) : Option FieldEnv :=
  let n := b.toNat
  match n with
  | 0x66 => some (((resetRex env).set "OSZ" 1).set "PREFIX66" 1)
  | 0x67 => some ((resetRex env).set "ASZ" 1)
  | 0xF0 => some ((resetRex env).set "LOCK" 1)
  | 0xF2 => some ((resetRex env).set "REP" 2)
  | 0xF3 => some ((resetRex env).set "REP" 3)
  | 0x2E => some ((resetRex env).set "HINT" 1)
  | 0x3E => some ((resetRex env).set "HINT" 2)
  | 0x26 | 0x36 => some (resetRex env)
  | 0x64 => some ((resetRex env).set "SEG_OVD" 4)
  | 0x65 => some ((resetRex env).set "SEG_OVD" 5)
  | _ =>
    if 0x40 ≤ n && n ≤ 0x4F then
      let e1 := (((env.set "REX" 1).set "REXW" ((n / 8) % 2)).set "REXR" ((n / 4) % 2))
      some (((e1.set "REXX" ((n / 2) % 2)).set "REXB" (n % 2)))
    else
      none

@[expose] def scanLegacyPrefixes (bytes : ByteArray) (off : Nat) (env : FieldEnv) :
    Nat → FieldEnv × Nat
  | 0 => (env, off)
  | fuel + 1 =>
    match readByteAt? bytes off with
    | none => (env, off)
    | some b =>
      match stepLegacyPrefix env b with
      | some env' => scanLegacyPrefixes bytes (off + 1) env' fuel
      | none => (env, off)

@[expose] def setLong64Sizes (env : FieldEnv) : FieldEnv :=
  let easz := if env.get "ASZ" == 1 then 2 else 3
  let eosz := if env.get "REXW" == 1 then 3 else if env.get "OSZ" == 1 then 1 else 2
  ((env.set "EASZ" easz).set "EOSZ" eosz).set "SMODE" 2

@[expose] def decodeVexPp (pp : Nat) : Nat :=
  match pp with | 2 => 3 | 3 => 2 | v => v

@[expose] def decodeVex3 (env : FieldEnv) (p1 p2 : UInt8) : FieldEnv :=
  let n1 := p1.toNat
  let n2 := p2.toNat
  let rBit := 1 - (n1 / 128) % 2
  let xBit := 1 - (n1 / 64) % 2
  let bBit := 1 - (n1 / 32) % 2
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
  setLong64Sizes (e2.set "VEX_PREFIX" pp)

@[expose] def decodeVex2 (env : FieldEnv) (p1 : UInt8) : FieldEnv :=
  let n1 := p1.toNat
  decodeVex3 env (UInt8.ofNat ((n1 / 128) % 2 * 128 + 97)) (UInt8.ofNat (n1 % 128))

@[expose] def decodeEvex (env : FieldEnv) (p0 p1 p2 : UInt8) : FieldEnv :=
  let n0 := p0.toNat
  let n1 := p1.toNat
  let n2 := p2.toNat
  let rBit := 1 - (n0 / 128) % 2
  let xBit := 1 - (n0 / 64) % 2
  let bBit := 1 - (n0 / 32) % 2
  let r4Bit := 1 - (n0 / 16) % 2
  let mapNo := n0 % 8
  let wBit := (n1 / 128) % 2
  let vvvvRaw := (n1 / 8) % 16
  let v3 := (vvvvRaw / 8) % 2
  let v210 := vvvvRaw % 8
  let ubit := (n1 / 4) % 2
  let pp := decodeVexPp (n1 % 4)
  let zBit := (n2 / 128) % 2
  let vl := (n2 / 32) % 4
  let bcrc := (n2 / 16) % 2
  let v4Bit := 1 - (n2 / 8) % 2
  let mask := n2 % 8
  let e0 := (((env.set "VEXVALID" 2).set "MAP" mapNo).set "REXR" rBit).set "REXR4" r4Bit
  let e1 := ((e0.set "REXX" xBit).set "REXB" bBit).set "REXW" wBit
  let e2 := (((e1.set "VEXDEST3" v3).set "VEXDEST210" v210).set "UBIT" ubit).set "VEX_PREFIX" pp
  let e3 := ((((e2.set "ZEROING" zBit).set "VL" vl).set "BCRC" bcrc).set "VEXDEST4" v4Bit)
  setLong64Sizes (e3.set "MASK" mask)

@[expose] def peekLegacyMap (bytes : ByteArray) (off : Nat) : Option Nat :=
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

/-- Deterministic 64-bit `ISA()::` prefix & encoding-space framing (assuming `CPUID.LZCNT = 1`
and `CPUID.BMI1` / `TZCNT = 1`). -/
@[expose] def evalSpinePrefix (bytes : ByteArray) :
    Option (XedSpace × Nat × FieldEnv × Nat) :=
  let env0 := ((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1
  let (envP, off1) := scanLegacyPrefixes bytes 0 env0 14
  match readByteAt? bytes off1 with
  | none => none
  | some b =>
    let hasLR :=
      envP.get "PREFIX66" != 0 || envP.get "OSZ" != 0 ||
      envP.get "REP" != 0 || envP.get "LOCK" != 0 || envP.get "REX" != 0
    if b == (0xC4 : UInt8) && !hasLR then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2) with
      | some p1, some p2 =>
        some (.vex, p1.toNat % 32, decodeVex3 envP p1 p2, off1 + 3)
      | _, _ => none
    else if b == (0xC5 : UInt8) && !hasLR then
      match readByteAt? bytes (off1 + 1) with
      | some p1 =>
        some (.vex, 1, decodeVex2 envP p1, off1 + 2)
      | none => none
    else if b == (0x62 : UInt8) && !hasLR then
      match readByteAt? bytes (off1 + 1), readByteAt? bytes (off1 + 2),
            readByteAt? bytes (off1 + 3) with
      | some p0, some p1, some p2 =>
        if (p0.toNat / 4) % 4 == 0 then
          some (.evex, p0.toNat % 8, decodeEvex envP p0 p1 p2, off1 + 4)
        else none
      | _, _, _ => none
    else
      match peekLegacyMap bytes off1 with
      | none => none
      | some mp =>
        let envF := setLong64Sizes ((envP.set "VEXVALID" 0).set "MAP" mp)
        some (.legacy, mp, envF, off1)

@[expose] def evalModrmTail (bytes : ByteArray) (off : Nat) (env : FieldEnv) :
    Option (FieldEnv × Nat) :=
  let modVal := env.get "MOD"
  let rmVal := env.get "RM"
  if modVal == 3 then some (env, off)
  else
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

@[expose] def evalPatternNt (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) : Option (FieldEnv × Nat) :=
  let eosz := env.get "EOSZ"
  let osz := env.get "OSZ"
  match nm with
  | "MODRM" => evalModrmTail bytes off env
  | "DF64" =>
    let e1 := env.set "DF64" 1
    some (e1.set "EOSZ" (if env.get "REXW" == 1 then 3 else if osz == 1 then 1 else 3), off)
  | "FORCE64" | "IMMUNE66_LOOP64" =>
    some ((env.set "EOSZ" 3).set "OSZ" 0, off)
  | "IMMUNE66" =>
    if env.get "REP" != 0 && osz != 0 then none
    else some ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0, off)
  | "REFINING66" | "IGNORE66" =>
    some ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0, off)
  | "ONE" => some (env.set "UIMM0" 1, off)
  | "SIMM8" | "UIMM8" =>
    (readUIntLE? bytes off 1).map fun v => ((env.set "UIMM0" v).set "IMM_WIDTH" 8, off + 1)
  | "SIMMz" =>
    let n := if eosz == 1 then 2 else 4
    (readUIntLE? bytes off n).map fun v => ((env.set "UIMM0" v).set "IMM_WIDTH" (n * 8), off + n)
  | "UIMMv" =>
    let n := if eosz == 1 then 2 else if eosz == 3 then 8 else 4
    (readUIntLE? bytes off n).map fun v => ((env.set "UIMM0" v).set "IMM_WIDTH" (n * 8), off + n)
  | "BRDISP8" =>
    (readUIntLE? bytes off 1).map fun v => ((env.set "DISP" v).set "DISP_WIDTH" 8, off + 1)
  | "BRDISP32" =>
    (readUIntLE? bytes off 4).map fun v => ((env.set "DISP" v).set "DISP_WIDTH" 32, off + 4)
  | "BRANCH_HINT" | "CET_NO_TRACK" | "REMOVE_SEGMENT" =>
    some (env, off)
  | "ESIZE_32_BITS" => some (env.set "ELEMENT_SIZE" 32, off)
  | "ESIZE_64_BITS" => some (env.set "ELEMENT_SIZE" 64, off)
  | "NELEM_FULL" =>
    if env.get "VL" == 2 then
      let nelem :=
        if env.get "BCRC" == 1 then 1
        else if env.get "ELEMENT_SIZE" == 64 then 8 else 16
      some (env.set "NELEM" nelem, off)
    else none
  | "NELEM_FULLMEM" =>
    if env.get "VL" == 2 then
      some (env.set "NELEM" (if env.get "ELEMENT_SIZE" == 64 then 8 else 16), off)
    else none
  | "NELEM_ONE" => some (env.set "NELEM" 1, off)
  | "NELEM_TUPLE4" => some (env.set "NELEM" 4, off)
  | _ => none

@[expose] def evalGuard (env : FieldEnv) (fld : String) (op : XedGuardOp) (v : Nat) : Bool :=
  let lhs := env.get fld
  match op with | .eq => lhs == v | .neq => lhs != v

@[expose] def matchPatToks (bytes : ByteArray) :
    List XedPatTok → FieldEnv → Nat → List Bool → Option (FieldEnv × Nat)
  | [], env, off, bitBuf => if bitBuf.isEmpty then some (env, off) else none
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
        | some v => matchPatToks bytes rest (env.set fld v) off' buf'
    | .guard fld op v =>
      if evalGuard env fld op v then matchPatToks bytes rest env off bitBuf else none
    | .nt nm =>
      if !bitBuf.isEmpty then none
      else
        match evalPatternNt bytes off env nm with
        | none => none
        | some (env', off') => matchPatToks bytes rest env' off' []

@[expose] def matchFormAt (form : XedForm) (sp : XedSpace) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Option (FieldEnv × Nat) :=
  if form.space != sp || form.mapNo != mp then none
  else
    match matchPatToks bytes form.pattern env₁ off₀ [] with
    | some (env₂, len) =>
      if 1 ≤ len && len ≤ 15 && len ≤ bytes.size then some (env₂, len) else none
    | none => none

/-! ## 4. Structured Operand & Memory Extraction (`evalFormOperands`, `XedDecodes`) -/

@[expose] def gpr64Names : Array String :=
  #["RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI",
    "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"]

@[expose] def gpr32Names : Array String :=
  #["EAX", "ECX", "EDX", "EBX", "ESP", "EBP", "ESI", "EDI",
    "R8D", "R9D", "R10D", "R11D", "R12D", "R13D", "R14D", "R15D"]

@[expose] def gpr16Names : Array String :=
  #["AX", "CX", "DX", "BX", "SP", "BP", "SI", "DI",
    "R8W", "R9W", "R10W", "R11W", "R12W", "R13W", "R14W", "R15W"]

@[expose] def gpr8RexNames : Array String :=
  #["AL", "CL", "DL", "BL", "SPL", "BPL", "SIL", "DIL",
    "R8B", "R9B", "R10B", "R11B", "R12B", "R13B", "R14B", "R15B"]

@[expose] def gpr8NoRexNames : Array String :=
  #["AL", "CL", "DL", "BL", "AH", "CH", "DH", "BH"]

@[expose] def resolveGpr (eosz idx4 : Nat) (hasRex : Bool) : String :=
  match eosz with
  | 0 => if hasRex then gpr8RexNames.getD idx4 "AL" else gpr8NoRexNames.getD (idx4 % 8) "AL"
  | 1 => gpr16Names.getD idx4 "AX"
  | 2 => gpr32Names.getD idx4 "EAX"
  | _ => gpr64Names.getD idx4 "RAX"

@[expose] def xmmNames : Array String :=
  #["XMM0", "XMM1", "XMM2", "XMM3", "XMM4", "XMM5", "XMM6", "XMM7",
    "XMM8", "XMM9", "XMM10", "XMM11", "XMM12", "XMM13", "XMM14", "XMM15"]

@[expose] def ymmNames : Array String :=
  #["YMM0", "YMM1", "YMM2", "YMM3", "YMM4", "YMM5", "YMM6", "YMM7",
    "YMM8", "YMM9", "YMM10", "YMM11", "YMM12", "YMM13", "YMM14", "YMM15"]

@[expose] def xmm32Names : Array String :=
  xmmNames ++
    #["XMM16", "XMM17", "XMM18", "XMM19", "XMM20", "XMM21", "XMM22", "XMM23",
      "XMM24", "XMM25", "XMM26", "XMM27", "XMM28", "XMM29", "XMM30", "XMM31"]

@[expose] def ymm32Names : Array String :=
  ymmNames ++
    #["YMM16", "YMM17", "YMM18", "YMM19", "YMM20", "YMM21", "YMM22", "YMM23",
      "YMM24", "YMM25", "YMM26", "YMM27", "YMM28", "YMM29", "YMM30", "YMM31"]

@[expose] def zmmNames : Array String :=
  #["ZMM0", "ZMM1", "ZMM2", "ZMM3", "ZMM4", "ZMM5", "ZMM6", "ZMM7",
    "ZMM8", "ZMM9", "ZMM10", "ZMM11", "ZMM12", "ZMM13", "ZMM14", "ZMM15",
    "ZMM16", "ZMM17", "ZMM18", "ZMM19", "ZMM20", "ZMM21", "ZMM22", "ZMM23",
    "ZMM24", "ZMM25", "ZMM26", "ZMM27", "ZMM28", "ZMM29", "ZMM30", "ZMM31"]

@[expose] def maskNames : Array String :=
  #["K0", "K1", "K2", "K3", "K4", "K5", "K6", "K7"]

@[expose] def evalOperandNt (nm : String) (env : FieldEnv) : Option String :=
  let eosz := env.get "EOSZ"
  let hasRex := env.get "REX" == 1
  let rIdx := env.get "REXR" * 8 + env.get "REG"
  let bIdx := env.get "REXB" * 8 + env.get "RM"
  let sIdx := env.get "REXB" * 8 + env.get "SRM"
  let vvvvInv := env.get "VEXDEST3" * 8 + env.get "VEXDEST210"
  let nIdx := 15 - (vvvvInv % 16)
  let r5Idx := env.get "REXR4" * 16 + rIdx
  let b5Idx := env.get "REXX" * 16 + bIdx
  let n5Idx := env.get "VEXDEST4" * 16 + nIdx
  match nm with
  | "GPR8_R()" => some (resolveGpr 0 rIdx hasRex)
  | "GPR8_B()" => some (resolveGpr 0 bIdx hasRex)
  | "GPR8_SB()" => some (resolveGpr 0 sIdx hasRex)
  | "GPRv_R()" => some (resolveGpr eosz rIdx hasRex)
  | "GPRv_B()" => some (resolveGpr eosz bIdx hasRex)
  | "GPRv_SB()" => some (resolveGpr eosz sIdx hasRex)
  | "GPR16_R()" => some (resolveGpr 1 rIdx true)
  | "GPR16_B()" => some (resolveGpr 1 bIdx true)
  | "GPRz_R()" => some (resolveGpr (if eosz == 1 then 1 else 2) rIdx true)
  | "GPRz_B()" => some (resolveGpr (if eosz == 1 then 1 else 2) bIdx true)
  | "GPR32_R()" | "VGPR32_R()" => some (resolveGpr 2 rIdx true)
  | "GPR32_B()" | "VGPR32_B()" => some (resolveGpr 2 bIdx true)
  | "GPR32_N()" | "VGPR32_N()" => some (resolveGpr 2 nIdx true)
  | "GPR64_R()" | "VGPR64_R()" => some (resolveGpr 3 rIdx true)
  | "GPR64_B()" | "VGPR64_B()" => some (resolveGpr 3 bIdx true)
  | "GPR64_N()" | "VGPR64_N()" => some (resolveGpr 3 nIdx true)
  | "XMM_R()" => some (xmmNames.getD rIdx "XMM0")
  | "XMM_B()" => some (xmmNames.getD bIdx "XMM0")
  | "XMM_N()" => some (xmmNames.getD nIdx "XMM0")
  | "YMM_R()" => some (ymmNames.getD rIdx "YMM0")
  | "YMM_B()" => some (ymmNames.getD bIdx "YMM0")
  | "YMM_N()" => some (ymmNames.getD nIdx "YMM0")
  | "XMM_B3()" => some (xmm32Names.getD b5Idx "XMM0")
  | "YMM_B3()" => some (ymm32Names.getD b5Idx "YMM0")
  | "ZMM_R3()" => some (zmmNames.getD r5Idx "ZMM0")
  | "ZMM_B3()" => some (zmmNames.getD b5Idx "ZMM0")
  | "ZMM_N3()" => some (zmmNames.getD n5Idx "ZMM0")
  | "MASK1()" => some (maskNames.getD (env.get "MASK") "K0")
  | "OrAX()" => some (resolveGpr eosz 0 true)
  | "OrDX()" => some (resolveGpr eosz 2 true)
  | "rIP()" => some "RIP"
  | "XED_REG_AL" => some "AL"
  | "XED_REG_CL" => some "CL"
  | _ => if nm.startsWith "XED_REG_" then some (nm.drop 8).toString else none

structure XedMem where
  base? : Option String
  index? : Option String
  scale : Nat
  disp : Nat
  dispWidth : Nat
  dispScale : Nat := 1
  deriving DecidableEq, Repr, Inhabited

@[expose] def evalXedMem (env : FieldEnv) : XedMem :=
  let modVal := env.get "MOD"
  let rmVal := env.get "RM"
  let rexb := env.get "REXB"
  let rexx := env.get "REXX"
  let disp := env.get "DISP"
  let dispWidth := env.get "DISP_WIDTH"
  let dispScale :=
    if env.get "VEXVALID" == 2 then (env.get "ELEMENT_SIZE" * env.get "NELEM") / 8 else 1
  let addrRegs := if env.get "ASZ" == 1 then gpr32Names else gpr64Names
  let ipReg := if env.get "ASZ" == 1 then "EIP" else "RIP"
  if rmVal == 4 then
    let idx4 := rexx * 8 + env.get "SIBINDEX"
    let sc := if idx4 == 4 then 1 else 1 <<< (env.get "SIBSCALE")
    let sibBase := env.get "SIBBASE"
    let base4 := rexb * 8 + sibBase
    let idx? := if idx4 == 4 then none else some (addrRegs.getD idx4 "RAX")
    let base? := if modVal == 0 && sibBase == 5 then none else some (addrRegs.getD base4 "RAX")
    { base?, index? := idx?, scale := sc, disp, dispWidth, dispScale }
  else
    let base4 := rexb * 8 + rmVal
    let base? :=
      if modVal == 0 && rmVal == 5 then some ipReg else some (addrRegs.getD base4 "RAX")
    { base?, index? := none, scale := 1, disp, dispWidth, dispScale }

structure XedDecOp where
  lhs : String
  rw : String
  vis : String
  width : String
  reg? : Option String := none
  mem? : Option XedMem := none
  imm? : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure XedDecodedInst where
  len : Nat
  iclass : String
  iform : String
  env : FieldEnv
  ops : List XedDecOp
  deriving DecidableEq, Repr, Inhabited

@[expose] def evalFormOperands (form : XedForm) (env : FieldEnv) : List XedDecOp :=
  form.operands.map fun op =>
    let reg? := if op.rhs.isEmpty then none else evalOperandNt op.rhs env
    let mem? := if op.lhs == "MEM0" || op.lhs == "AGEN" then some (evalXedMem env) else none
    let imm? :=
      if op.lhs == "IMM0" then some (env.get "UIMM0")
      else if op.lhs == "RELBR" then some (env.get "DISP")
      else none
    { lhs := op.lhs, rw := op.rw, vis := op.vis, width := op.width, reg?, mem?, imm? }

/-- Declarative relational decoding semantics grounded directly in verbatim `xedSubsetBlocks`. -/
inductive XedDecodes (bytes : ByteArray) : XedDecodedInst → Prop where
  | mk {blkIdx : Nat} {hlt : blkIdx < xedSubsetBlocks.size}
       {forms : List XedForm} {form : XedForm}
       {sp : XedSpace} {mp off₀ len : Nat} {env₁ env₂ : FieldEnv} :
      parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 = .ok forms →
      form ∈ forms →
      evalSpinePrefix bytes = some (sp, mp, env₁, off₀) →
      matchFormAt form sp mp env₁ bytes off₀ = some (env₂, len) →
      1 ≤ len →
      len ≤ 15 →
      len ≤ bytes.size →
      XedDecodes bytes
        { len := len
        , iclass := form.iclass
        , iform := form.iform
        , env := env₂
        , ops := evalFormOperands form env₂ }

/-- Computable decoder targeting a specific `(blkIdx, formIdx)` in `xedSubsetBlocks`. -/
@[expose] def decodeWithForm (blkIdx formIdx : Nat) (bytes : ByteArray) :
    Option XedDecodedInst :=
  if hlt : blkIdx < xedSubsetBlocks.size then
    match parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 with
    | .error _ => none
    | .ok forms =>
      match forms[formIdx]? with
      | none => none
      | some form =>
        match evalSpinePrefix bytes with
        | none => none
        | some (sp, mp, env₁, off₀) =>
          match matchFormAt form sp mp env₁ bytes off₀ with
          | none => none
          | some (env₂, len) =>
            if 1 ≤ len && len ≤ 15 && len ≤ bytes.size then
              some { len, iclass := form.iclass, iform := form.iform,
                     env := env₂, ops := evalFormOperands form env₂ }
            else none
  else none

end LeanQbe.T.Amd64.AsmV2

namespace LeanQbe.T.Amd64.AsmV2

theorem decodeWithForm_sound {blkIdx formIdx : Nat} {bytes : ByteArray}
    {inst : XedDecodedInst} (h : decodeWithForm blkIdx formIdx bytes = some inst) :
    XedDecodes bytes inst := by
  unfold decodeWithForm at h
  split at h
  · next hlt =>
    cases hp : parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 with
    | error _ => rw [hp] at h; cases h
    | ok forms =>
      rw [hp] at h; dsimp only at h
      cases hf : forms[formIdx]? with
      | none => rw [hf] at h; cases h
      | some form =>
        rw [hf] at h; dsimp only at h
        cases hs : evalSpinePrefix bytes with
        | none => rw [hs] at h; cases h
        | some r =>
          rw [hs] at h
          rcases r with ⟨sp, mp, env₁, off₀⟩
          dsimp only at h
          cases hm : matchFormAt form sp mp env₁ bytes off₀ with
          | none => rw [hm] at h; cases h
          | some res =>
            rw [hm] at h
            rcases res with ⟨env₂, len⟩
            dsimp only at h
            split at h
            · next hc =>
              simp only [Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact XedDecodes.mk hp (List.mem_of_getElem? hf) hs hm hc.1.1 hc.1.2 hc.2
            · cases h
  · cases h

end LeanQbe.T.Amd64.AsmV2
