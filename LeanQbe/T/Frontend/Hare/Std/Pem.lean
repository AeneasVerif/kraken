/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Bytes

/-!
# Verified Hare Standard Library: RFC 7468 `encoding::pem` (`Hare.Std.Pem`)

Verified RFC 7468 PEM framing scanner and strict RFC 4648 canonical Base64 payload decoder
compiled via `ClosedModule.toT_ok` (`<= std3`, `0` sorry, `0` unsafe, abort-free `A := False`):

1. **`pem_valid_label(s : []u8) : bool`** — RFC 7468 §3 non-empty label grammar
   (`labelchar *(["-" / SP] labelchar)`).
2. **`pem_next_span(src : []u8) : (PemSpan | done | invalid)`** — zero-allocation multi-block
   PEM framing parser matching exact `-----BEGIN <LABEL>-----` / `-----END <LABEL>-----`
   delimiters (with `\n` or `\r\n` endings and RFC 7468 §2 preamble text skipping).
3. **`pem_b64_decode(body : []u8, dst : []u8) : (size | invalid | dst_too_small)`** — strict
   RFC 7468 §2 / RFC 4648 §3.5 Base64 decoder ignoring ASCII whitespace, rejecting non-canonical
   unused trailing bits, rejecting trailing data after `=` padding, and checking `dst` capacity.
4. **Headline Mathematical Theorems (`<= std3`):**
   - `pemB64_roundtrip`: `pemB64DecodeSpec (b64EncodeSpec bs) = .ok bs`
   - `pemB64Decode_canonical`: for whitespace-free `s`, `pemB64DecodeSpec s = .ok bs →
     b64EncodeSpec bs = s` (strict Base64 non-malleability!)
   - `pemMod_toT_ok`: end-to-end `ClosedModule.toT_ok` compilation with `A := fun _ _ => False`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std.Pem

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open LeanQbe.T.Frontend.Hare.Std.Bytes
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Pure RFC 7468 & Strict RFC 4648 Base64 Specifications -/

/-- RFC 7468 §3 `labelchar = %x21-2C / %x2E-7E`. -/
def isPemLabelChar (b : UInt8) : Bool :=
  (0x21 ≤ b && b ≤ 0x2C) || (0x2E ≤ b && b ≤ 0x7E)

/-- Pure RFC 7468 §3 non-empty PEM label validation loop. -/
def pemValidLabelAux (bs : List UInt8) (prevSep : Bool) : Nat → Bool
  | 0 => !prevSep
  | k + 1 =>
      let b := bs.getD (bs.length - (k + 1)) 0
      if isPemLabelChar b then pemValidLabelAux bs false k
      else if (b == 0x20 || b == 0x2D) && !prevSep && k > 0 then pemValidLabelAux bs true k
      else false

/-- Pure RFC 7468 §3 PEM label validity predicate (`"PUBLIC KEY"`, `"CERTIFICATE"`, etc.). -/
def pemValidLabelSpec (bs : List UInt8) : Bool :=
  !bs.isEmpty && pemValidLabelAux bs true bs.length

/-- Pure line-end scanner: index of first `'\n'` (`0x0A`) at or after `off`, or `bs.length`. -/
def findEolSpec (bs : List UInt8) (off : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, i => i
    | d + 1, i =>
        if h : i < bs.length then
          if bs[i] == 0x0A then i else go d (i + 1)
        else i
  go (bs.length - off) off

/-- Strip at most one trailing `'\r'` (`0x0D`) from a line slice. -/
def stripCrSpec (line : List UInt8) : List UInt8 :=
  if h : 0 < line.length then
    if line[line.length - 1] == 0x0D then subBytes line 0 (line.length - 1) else line
  else line

/-- Exact 11-byte `"-----BEGIN "` prefix. -/
def pemBeginPrefix : List UInt8 :=
  [0x2D, 0x2D, 0x2D, 0x2D, 0x2D, 0x42, 0x45, 0x47, 0x49, 0x4E, 0x20]

/-- Exact 9-byte `"-----END "` prefix. -/
def pemEndPrefix : List UInt8 :=
  [0x2D, 0x2D, 0x2D, 0x2D, 0x2D, 0x45, 0x4E, 0x44, 0x20]

/-- Exact 5-byte `"-----"` suffix. -/
def pemDashes5 : List UInt8 := [0x2D, 0x2D, 0x2D, 0x2D, 0x2D]

/-- Zero-copy PEM block span offsets within the source slice. -/
structure PemSpanSpec where
  labelOff : Nat
  labelLen : Nat
  bodyOff : Nat
  bodyLen : Nat
  nextOff : Nat
  deriving DecidableEq, Repr

/-- Result of scanning for the next PEM block. -/
inductive PemNextResult where | block (sp : PemSpanSpec) | done | invalid
  deriving DecidableEq, Repr

/-- Loop 2 pure specification: find matching `-----END <LABEL>-----` starting at `pos`. -/
def pemScanEndSpec (bs : List UInt8) (labelOff labelLen bodyOff : Nat) :
    Nat → Nat → PemNextResult
  | 0, _ => .invalid
  | fuel + 1, pos =>
      if pos ≥ bs.length then .invalid
      else
        let eol := findEolSpec bs pos
        let nextPos := if eol < bs.length then eol + 1 else eol
        let line := stripCrSpec (subBytes bs pos eol)
        if pemEndPrefix.isPrefixOf line then
          if line.length ≥ 15 && pemDashes5.isSuffixOf line &&
              (subBytes bs labelOff (labelOff + labelLen) ==
                subBytes line 9 (line.length - 5)) then
            .block ⟨labelOff, labelLen, bodyOff, pos - bodyOff, nextPos⟩
          else .invalid
        else pemScanEndSpec bs labelOff labelLen bodyOff fuel nextPos

/-- Loop 1 pure specification: scan lines from `pos` for `-----BEGIN <LABEL>-----`. -/
def pemScanBeginSpec (bs : List UInt8) : Nat → Nat → PemNextResult
  | 0, _ => .done
  | fuel + 1, pos =>
      if pos ≥ bs.length then .done
      else
        let eol := findEolSpec bs pos
        let nextPos := if eol < bs.length then eol + 1 else eol
        let line := stripCrSpec (subBytes bs pos eol)
        if pemBeginPrefix.isPrefixOf line then
          if line.length ≥ 17 && pemDashes5.isSuffixOf line &&
              pemValidLabelSpec (subBytes line 11 (line.length - 5)) then
            let labelOff := pos + 11
            let labelLen := line.length - 16
            pemScanEndSpec bs labelOff labelLen nextPos (bs.length - nextPos + 1) nextPos
          else .invalid
        else pemScanBeginSpec bs fuel nextPos

/-- Pure RFC 7468 PEM next-block scanner specification. -/
def pemNextSpanSpec (bs : List UInt8) : PemNextResult :=
  pemScanBeginSpec bs (bs.length + 1) 0

/-- RFC 4648 standard Base64 character classifier:
`0..63` = sextet value, `64` = `'='`, `65` = ASCII whitespace, `255` = invalid. -/
def b64ValSpec (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5A then b - 0x41
  else if 0x61 ≤ b && b ≤ 0x7A then b - 0x61 + 26
  else if 0x30 ≤ b && b ≤ 0x39 then b - 0x30 + 52
  else if b == 0x2B then 62
  else if b == 0x2F then 63
  else if b == 0x3D then 64
  else if isAsciiWs b then 65
  else 255

/-- RFC 4648 standard Base64 sextet-to-ASCII encoder (`s < 64`). -/
def b64EncChar (s : UInt8) : UInt8 :=
  if s < 26 then 0x41 + s
  else if s < 52 then 0x61 + (s - 26)
  else if s < 62 then 0x30 + (s - 52)
  else if s == 62 then 0x2B
  else 0x2F

/-- Pure RFC 4648 standard Base64 encoder (for canonicality & round-trip proofs). -/
def b64EncodeSpec : List UInt8 → List UInt8
  | [] => []
  | [a] => [b64EncChar (a >>> 2), b64EncChar ((a &&& 0x03) <<< 4), 0x3D, 0x3D]
  | [a, b] =>
      [b64EncChar (a >>> 2), b64EncChar (((a &&& 0x03) <<< 4) ||| (b >>> 4)),
       b64EncChar ((b &&& 0x0F) <<< 2), 0x3D]
  | a :: b :: c :: rest =>
      b64EncChar (a >>> 2) :: b64EncChar (((a &&& 0x03) <<< 4) ||| (b >>> 4)) ::
      b64EncChar (((b &&& 0x0F) <<< 2) ||| (c >>> 6)) :: b64EncChar (c &&& 0x3F) ::
      b64EncodeSpec rest

/-- Skip ASCII whitespace starting at `pos` in `bs`. -/
def nextNonWsSpec (bs : List UInt8) (pos : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, i => i
    | d + 1, i => if h : i < bs.length then if isAsciiWs bs[i] then go d (i + 1) else i else i
  go (bs.length - pos) pos

/-- Result of strict RFC 7468 / RFC 4648 Base64 decoding. -/
inductive PemB64Result where | ok (out : List UInt8) | invalid deriving DecidableEq, Repr

/-- Pure strict RFC 4648 §3.5 Base64 decoder on a whitespace-free byte list. -/
def b64DecodeClean : List UInt8 → PemB64Result
  | [] => .ok []
  | x0 :: x1 :: x2 :: x3 :: rest =>
      let c0 := b64ValSpec x0; let c1 := b64ValSpec x1
      let c2 := b64ValSpec x2; let c3 := b64ValSpec x3
      if c0 ≥ 64 || c1 ≥ 64 then .invalid
      else if c2 < 64 && c3 < 64 then
        match b64DecodeClean rest with
        | .ok tail =>
            .ok (((c0 <<< 2) ||| (c1 >>> 4)) :: ((c1 <<< 4) ||| (c2 >>> 2)) ::
                 ((c2 <<< 6) ||| c3) :: tail)
        | .invalid => .invalid
      else if c2 < 64 && c3 == 64 then
        if (c2 &&& 0x03) != 0 || !rest.isEmpty then .invalid
        else .ok [(c0 <<< 2) ||| (c1 >>> 4), (c1 <<< 4) ||| (c2 >>> 2)]
      else if c2 == 64 && c3 == 64 then
        if (c1 &&& 0x0F) != 0 || !rest.isEmpty then .invalid
        else .ok [(c0 <<< 2) ||| (c1 >>> 4)]
      else .invalid
  | _ => .invalid

/-- Pure strict RFC 7468 / RFC 4648 Base64 decoder specification (ignoring ASCII whitespace). -/
def pemB64DecodeSpec (bs : List UInt8) : PemB64Result :=
  b64DecodeClean (bs.filter fun b => !isAsciiWs b)

/-! ## 2. Hare Core Types & PHOAS Definitions (`pemMod`) -/

abbrev errPemInvalid : HareTy := .alias "pem_invalid" (.err .void)
abbrev errPemDstSmall : HareTy := .alias "pem_dst_too_small" (.err .void)

abbrev PemSpanTy : HareTy :=
  .struct "pem_span" false
    [("label_off", .size), ("label_len", .size), ("body_off", .size),
     ("body_len", .size), ("next_off", .size)]

abbrev PemNextResTy : HareTy := .tagged [PemSpanTy, .done, errPemInvalid]
abbrev PemB64ResTy : HareTy := .tagged [.size, errPemInvalid, errPemDstSmall]

abbrev pemExports : List FnSig :=
  [([.slice .u8], .bool), ([.slice .u8], PemNextResTy), ([.slice .u8, .slice .u8], PemB64ResTy)]

def pemIsLabelCharBody {V L F} : Tup V [.u8] → Expr V L F .bool .bool
  | (b, ()) =>
      ((u8 0x21#8 <=ₕ .var b) &&ₕ (.var b <=ₕ u8 0x2C#8)) ||ₕ
        ((u8 0x2E#8 <=ₕ .var b) &&ₕ (.var b <=ₕ u8 0x7E#8))

def pemValidLabelBody {V L F} (fChar : F [.u8] .bool) :
    Tup V [.slice .u8] → Expr V L F .bool .bool
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      ifₕ (.var n ==ₕ size 0#64) thenₕ bool_ false
      elseₕ
        .loop (.mkTuple (.cons (size 0#64) (.cons (bool_ true) .nil)))
          fun _ lBrk st =>
            letₕ i := .projTuple .here (.var st);
            letₕ prevSep := .projTuple (.there .here) (.var st);
            ifₕ (.var i <ₕ .var n) thenₕ
              letₕ b := .sliceIndex (.var s) (.var i);
              ifₕ call1 fChar (.var b) thenₕ
                .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (bool_ false) .nil))
              elseₕ
                ifₕ (((.var b ==ₕ u8 0x20#8) ||ₕ (.var b ==ₕ u8 0x2D#8)) &&ₕ
                    (!ₕ .var prevSep) &&ₕ (.var i +ₕ size 1#64 <ₕ .var n)) thenₕ
                  .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (bool_ true) .nil))
                elseₕ Expr.break_ lBrk (bool_ false)
            elseₕ Expr.break_ lBrk (!ₕ .var prevSep)

def pemFindEolBody {V L F} : Tup V [.slice .u8, .size] → Expr V L F .size .size
  | (s, off, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.var off) fun _ lBrk i =>
        ifₕ (.var i <ₕ .var n) thenₕ
          ifₕ (.sliceIndex (.var s) (.var i) ==ₕ u8 0x0A#8) thenₕ Expr.break_ lBrk (.var i)
          elseₕ .var i +ₕ size 1#64
        elseₕ Expr.break_ lBrk (.var i)

def pemStripCrBody {V L F} : Tup V [.slice .u8] → Expr V L F (.slice .u8) (.slice .u8)
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      ifₕ (size 0#64 <ₕ .var n) thenₕ
        letₕ nm1 := .var n -ₕ size 1#64;
        ifₕ (.sliceIndex (.var s) (.var nm1) ==ₕ u8 0x0D#8) thenₕ
          .subslice (.var s) (size 0#64) (.var nm1)
        elseₕ .var s
      elseₕ .var s

def pemHasDashes5Body {V L F} : Tup V [.slice .u8, .size] → Expr V L F .bool .bool
  | (s, off, ()) =>
      letₕ n := .sliceLen (.var s);
      ifₕ (.var n <ₕ .var off) thenₕ bool_ false
      elseₕ ifₕ (.var n -ₕ .var off <ₕ size 5#64) thenₕ bool_ false
      elseₕ checkBytesAtExpr s off 0 pemDashes5

def pemHasPrefixBody {V L F} (pat : List UInt8) : Tup V [.slice .u8] → Expr V L F .bool .bool
  | (s, ()) =>
      ifₕ (.sliceLen (.var s) <ₕ size (BitVec.ofNat 64 pat.length)) thenₕ bool_ false
      elseₕ
        letₕ z := size 0#64;
        checkBytesAtExpr s z 0 pat

abbrev pemBrkInv {V L F t} (lBrk : L PemNextResTy) : Expr V L F PemNextResTy t :=
  Expr.break_ lBrk (.mkTagged (.there (.there .here)) (.const (t := errPemInvalid) ()))

abbrev b64BrkInv {V L F t} (lBrk : L PemB64ResTy) : Expr V L F PemB64ResTy t :=
  Expr.break_ lBrk (.mkTagged (.there .here) (.const (t := errPemInvalid) ()))

abbrev b64BrkSmall {V L F t} (lBrk : L PemB64ResTy) : Expr V L F PemB64ResTy t :=
  Expr.break_ lBrk (.mkTagged (.there (.there .here)) (.const (t := errPemDstSmall) ()))

def pemScanEndBody {V L F}
    (fEq : F [.slice .u8, .slice .u8] .bool) (fEol : F [.slice .u8, .size] .size)
    (fStrip : F [.slice .u8] (.slice .u8)) (fDash : F [.slice .u8, .size] .bool)
    (fEndPfx : F [.slice .u8] .bool) :
    Tup V [.slice .u8, .size, .size, .size] → Expr V L F PemNextResTy PemNextResTy
  | (s, labelOff, labelLen, bodyOff, ()) =>
      letₕ n := .sliceLen (.var s);
      letₕ wantLbl := .subslice (.var s) (.var labelOff) (.var labelOff +ₕ .var labelLen);
      .loop (.var bodyOff) fun _ lBrk pos =>
        ifₕ (.var pos <ₕ .var n) thenₕ
          letₕ eol := call2 fEol (.var s) (.var pos);
          letₕ nextPos := ifₕ (.var eol <ₕ .var n) thenₕ .var eol +ₕ size 1#64 elseₕ .var eol;
          letₕ line := call1 fStrip (.subslice (.var s) (.var pos) (.var eol));
          ifₕ call1 fEndPfx (.var line) thenₕ
            letₕ ln := .sliceLen (.var line);
            ifₕ (size 15#64 <=ₕ .var ln) thenₕ
              ifₕ call2 fDash (.var line) (.var ln -ₕ size 5#64) thenₕ
                letₕ endLbl := .subslice (.var line) (size 9#64) (.var ln -ₕ size 5#64);
                ifₕ call2 fEq (.var wantLbl) (.var endLbl) thenₕ
                  Expr.break_ lBrk (.mkTagged .here (.mkStruct "pem_span" false
                    (.cons (.var labelOff) (.cons (.var labelLen) (.cons (.var bodyOff)
                      (.cons (.var pos -ₕ .var bodyOff) (.cons (.var nextPos) .nil)))))))
                elseₕ pemBrkInv lBrk
              elseₕ pemBrkInv lBrk
            elseₕ pemBrkInv lBrk
          elseₕ .var nextPos
        elseₕ pemBrkInv lBrk

def pemNextSpanBody {V L F}
    (fValidLbl : F [.slice .u8] .bool) (fEol : F [.slice .u8, .size] .size)
    (fStrip : F [.slice .u8] (.slice .u8)) (fDash : F [.slice .u8, .size] .bool)
    (fBeginPfx : F [.slice .u8] .bool)
    (fScanEnd : F [.slice .u8, .size, .size, .size] PemNextResTy) :
    Tup V [.slice .u8] → Expr V L F PemNextResTy PemNextResTy
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (size 0#64) fun _ lBrk pos =>
        ifₕ (.var pos <ₕ .var n) thenₕ
          letₕ eol := call2 fEol (.var s) (.var pos);
          letₕ nextPos := ifₕ (.var eol <ₕ .var n) thenₕ .var eol +ₕ size 1#64 elseₕ .var eol;
          letₕ line := call1 fStrip (.subslice (.var s) (.var pos) (.var eol));
          ifₕ call1 fBeginPfx (.var line) thenₕ
            letₕ ln := .sliceLen (.var line);
            ifₕ (size 17#64 <=ₕ .var ln) thenₕ
              ifₕ call2 fDash (.var line) (.var ln -ₕ size 5#64) thenₕ
                letₕ lbl := .subslice (.var line) (size 11#64) (.var ln -ₕ size 5#64);
                ifₕ call1 fValidLbl (.var lbl) thenₕ
                  Expr.break_ lBrk (.call fScanEnd
                    (.cons (.var s) (.cons (.var pos +ₕ size 11#64)
                      (.cons (.var ln -ₕ size 16#64) (.cons (.var nextPos) .nil)))))
                elseₕ pemBrkInv lBrk
              elseₕ pemBrkInv lBrk
            elseₕ pemBrkInv lBrk
          elseₕ .var nextPos
        elseₕ Expr.break_ lBrk (.mkTagged (.there .here) Expr.doneLit)

def pemB64ValBody {V L F} : Tup V [.u8] → Expr V L F .u8 .u8
  | (b, ()) =>
      ifₕ ((u8 0x41#8 <=ₕ .var b) &&ₕ (.var b <=ₕ u8 0x5A#8)) thenₕ .var b -ₕ u8 0x41#8
      elseₕ ifₕ ((u8 0x61#8 <=ₕ .var b) &&ₕ (.var b <=ₕ u8 0x7A#8)) thenₕ
        (.var b -ₕ u8 0x61#8) +ₕ u8 26#8
      elseₕ ifₕ ((u8 0x30#8 <=ₕ .var b) &&ₕ (.var b <=ₕ u8 0x39#8)) thenₕ
        (.var b -ₕ u8 0x30#8) +ₕ u8 52#8
      elseₕ ifₕ (.var b ==ₕ u8 0x2B#8) thenₕ u8 62#8
      elseₕ ifₕ (.var b ==ₕ u8 0x2F#8) thenₕ u8 63#8
      elseₕ ifₕ (.var b ==ₕ u8 0x3D#8) thenₕ u8 64#8
      elseₕ ifₕ isAsciiWsExpr b thenₕ u8 65#8
      elseₕ u8 255#8

def pemNextNonWsBody {V L F} : Tup V [.slice .u8, .size] → Expr V L F .size .size
  | (s, off, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.var off) fun _ lBrk i =>
        ifₕ (.var i <ₕ .var n) thenₕ
          letₕ b := .sliceIndex (.var s) (.var i);
          ifₕ isAsciiWsExpr b thenₕ .var i +ₕ size 1#64
          elseₕ Expr.break_ lBrk (.var i)
        elseₕ Expr.break_ lBrk (.var i)

def pemB64DecodeBody {V L F}
    (fVal : F [.u8] .u8) (fNonWs : F [.slice .u8, .size] .size) :
    Tup V [.slice .u8, .slice .u8] → Expr V L F PemB64ResTy PemB64ResTy
  | (body, dst, ()) =>
      letₕ nb := .sliceLen (.var body);
      letₕ nd := .sliceLen (.var dst);
      .loop (.mkTuple (.cons (size 0#64) (.cons (size 0#64) .nil))) fun _ lBrk st =>
        letₕ pos := .projTuple .here (.var st);
        letₕ out := .projTuple (.there .here) (.var st);
        letₕ i0 := call2 fNonWs (.var body) (.var pos);
        ifₕ (.var i0 ==ₕ .var nb) thenₕ Expr.break_ lBrk (.mkTagged .here (.var out))
        elseₕ
          letₕ c0 := call1 fVal (.sliceIndex (.var body) (.var i0));
          letₕ i1 := call2 fNonWs (.var body) (.var i0 +ₕ size 1#64);
          ifₕ (.var i1 ==ₕ .var nb) thenₕ b64BrkInv lBrk
          elseₕ
            letₕ c1 := call1 fVal (.sliceIndex (.var body) (.var i1));
            letₕ i2 := call2 fNonWs (.var body) (.var i1 +ₕ size 1#64);
            ifₕ (.var i2 ==ₕ .var nb) thenₕ b64BrkInv lBrk
            elseₕ
              letₕ c2 := call1 fVal (.sliceIndex (.var body) (.var i2));
              letₕ i3 := call2 fNonWs (.var body) (.var i2 +ₕ size 1#64);
              ifₕ (.var i3 ==ₕ .var nb) thenₕ b64BrkInv lBrk
              elseₕ
                letₕ c3 := call1 fVal (.sliceIndex (.var body) (.var i3));
                ifₕ ((u8 64#8 <=ₕ .var c0) ||ₕ (u8 64#8 <=ₕ .var c1)) thenₕ b64BrkInv lBrk
                elseₕ ifₕ ((.var c2 <ₕ u8 64#8) &&ₕ (.var c3 <ₕ u8 64#8)) thenₕ
                  ifₕ (.var nd -ₕ .var out <ₕ size 3#64) thenₕ b64BrkSmall lBrk
                  elseₕ
                    letₕ o0 := bitOr (.var c0 <<ₕ u8 2#8) (.var c1 >>ₕ u8 4#8);
                    letₕ o1 := bitOr (.var c1 <<ₕ u8 4#8) (.var c2 >>ₕ u8 2#8);
                    letₕ o2 := bitOr (.var c2 <<ₕ u8 6#8) (.var c3);
                    .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
                    .sliceStore (.var dst) (.var out +ₕ size 1#64) (.var o1) ;ₕ
                    .sliceStore (.var dst) (.var out +ₕ size 2#64) (.var o2) ;ₕ
                    .mkTuple (.cons (.var i3 +ₕ size 1#64) (.cons (.var out +ₕ size 3#64) .nil))
                elseₕ ifₕ ((.var c2 <ₕ u8 64#8) &&ₕ (.var c3 ==ₕ u8 64#8)) thenₕ
                  ifₕ (bitAnd (.var c2) (u8 0x03#8) !=ₕ u8 0#8) thenₕ b64BrkInv lBrk
                  elseₕ ifₕ (call2 fNonWs (.var body) (.var i3 +ₕ size 1#64) <ₕ .var nb) thenₕ
                    b64BrkInv lBrk
                  elseₕ ifₕ (.var nd -ₕ .var out <ₕ size 2#64) thenₕ b64BrkSmall lBrk
                  elseₕ
                    letₕ o0 := bitOr (.var c0 <<ₕ u8 2#8) (.var c1 >>ₕ u8 4#8);
                    letₕ o1 := bitOr (.var c1 <<ₕ u8 4#8) (.var c2 >>ₕ u8 2#8);
                    .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
                    .sliceStore (.var dst) (.var out +ₕ size 1#64) (.var o1) ;ₕ
                    Expr.break_ lBrk (.mkTagged .here (.var out +ₕ size 2#64))
                elseₕ ifₕ ((.var c2 ==ₕ u8 64#8) &&ₕ (.var c3 ==ₕ u8 64#8)) thenₕ
                  ifₕ (bitAnd (.var c1) (u8 0x0F#8) !=ₕ u8 0#8) thenₕ b64BrkInv lBrk
                  elseₕ ifₕ (call2 fNonWs (.var body) (.var i3 +ₕ size 1#64) <ₕ .var nb) thenₕ
                    b64BrkInv lBrk
                  elseₕ ifₕ (.var nd -ₕ .var out <ₕ size 1#64) thenₕ b64BrkSmall lBrk
                  elseₕ
                    letₕ o0 := bitOr (.var c0 <<ₕ u8 2#8) (.var c1 >>ₕ u8 4#8);
                    .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
                    Expr.break_ lBrk (.mkTagged .here (.var out +ₕ size 1#64))
                elseₕ b64BrkInv lBrk

/-- Verified Hare Core `encoding::pem` stdlib module (`pem_valid_label`, `pem_next_span`,
`pem_b64_decode`). -/
def pemMod : ClosedModule pemExports :=
  fun _ _ _ =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := .bool) "pem_bytes_eq"
      bytesEqualBody fun fEq =>
    .letFn (as := [.u8]) (r := .bool) "pem_is_label_char" pemIsLabelCharBody fun fChar =>
    .letFn (as := [.slice .u8]) (r := .bool) "pem_valid_label"
      (pemValidLabelBody fChar) fun fValidLbl =>
    .letFn (as := [.slice .u8, .size]) (r := .size) "pem_find_eol" pemFindEolBody fun fEol =>
    .letFn (as := [.slice .u8]) (r := .slice .u8) "pem_strip_cr" pemStripCrBody fun fStrip =>
    .letFn (as := [.slice .u8, .size]) (r := .bool) "pem_has_dashes5"
      pemHasDashes5Body fun fDash =>
    .letFn (as := [.slice .u8]) (r := .bool) "pem_is_begin_prefix"
      (pemHasPrefixBody pemBeginPrefix) fun fBeginPfx =>
    .letFn (as := [.slice .u8]) (r := .bool) "pem_is_end_prefix"
      (pemHasPrefixBody pemEndPrefix) fun fEndPfx =>
    .letFn (as := [.slice .u8, .size, .size, .size]) (r := PemNextResTy) "pem_scan_end"
      (pemScanEndBody fEq fEol fStrip fDash fEndPfx) fun fScanEnd =>
    .letFn (as := [.slice .u8]) (r := PemNextResTy) "pem_next_span"
      (pemNextSpanBody fValidLbl fEol fStrip fDash fBeginPfx fScanEnd) fun fNextSpan =>
    .letFn (as := [.u8]) (r := .u8) "pem_b64_val" pemB64ValBody fun fVal =>
    .letFn (as := [.slice .u8, .size]) (r := .size) "pem_next_nonws"
      pemNextNonWsBody fun fNonWs =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := PemB64ResTy) "pem_b64_decode"
      (pemB64DecodeBody fVal fNonWs) fun fB64Dec =>
    .export_ (fValidLbl, fNextSpan, fB64Dec, ())

/-- Compiled `LeanQbe.T.Module` for `pemMod`. -/
def pemTMod : LeanQbe.T.Module := pemMod.toT

/-! ## 3. Exported Function Specifications (Total Abort-Freedom `A := False`) -/

def pemSpanToVal (sp : PemSpanSpec) : Val PemSpanTy :=
  (BitVec.ofNat 64 sp.labelOff, BitVec.ofNat 64 sp.labelLen, BitVec.ofNat 64 sp.bodyOff,
   BitVec.ofNat 64 sp.bodyLen, BitVec.ofNat 64 sp.nextOff, ())

def pemNextResultToVal : PemNextResult → Val PemNextResTy
  | .block sp => ValTagged.inj (ts := [PemSpanTy, .done, errPemInvalid]) .here (pemSpanToVal sp)
  | .done => ValTagged.inj (ts := [PemSpanTy, .done, errPemInvalid]) (.there .here) ()
  | .invalid => ValTagged.inj (ts := [PemSpanTy, .done, errPemInvalid]) (.there (.there .here)) ()

def pemValidLabelSpecFn : FnSpec [.slice .u8] .bool :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (pemValidLabelSpec bs) m

def pemNextSpanSpecFn : FnSpec [.slice .u8] PemNextResTy :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ Q (pemNextResultToVal (pemNextSpanSpec bs)) m

def pemB64DecodeSpecFn : FnSpec [.slice .u8, .slice .u8] PemB64ResTy :=
  fun (body, dst, ()) m Q _ =>
    ∃ (bs ds : List UInt8) (Rb Rd : Mem 64 → Prop),
      sliceBytes body bs Rb m ∧ sliceBytes dst ds Rd m ∧
      (∀ (i : Nat) (b : UInt8) (m' : Mem 64) (ds' : List UInt8),
        i < ds'.length → sliceBytes body bs Rb m' → sliceBytes dst ds' Rd m' →
        ∀ p : NonNullPtr, dst.data = some p →
          sliceBytes body bs Rb
            (LeanQbe.T.storeMem m' LeanQbe.T.i8 (p.addr + BitVec.ofNat 64 i) b.toBitVec)) ∧
      match pemB64DecodeSpec bs with
      | .invalid =>
          ∀ m' ds', sliceBytes dst ds' Rd m' →
            Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall]) (.there .here) ()) m' ∧
            (ds.length < bs.length →
              Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall])
                (.there (.there .here)) ()) m')
      | .ok out =>
          if out.length ≤ ds.length then
            ∀ m', sliceBytes dst (out ++ ds.drop out.length) Rd m' →
              Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall]) .here
                (BitVec.ofNat 64 out.length)) m'
          else
            ∀ m' ds', sliceBytes dst ds' Rd m' →
              Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall])
                (.there (.there .here)) ()) m'

/-- Combined export specification tuple for `pemMod`. -/
def pemSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) pemExports :=
  (pemValidLabelSpecFn, pemNextSpanSpecFn, pemB64DecodeSpecFn, ())

end

/-! ## 4. Mathematical Round-Trip & Canonicality Theorems (`<= std3`) -/

public section

private theorem b64Val_encChar (s : UInt8) (hs : s < 64) : b64ValSpec (b64EncChar s) = s := by
  cases s with | ofBitVec s => revert hs s; decide

private theorem b64EncChar_not_ws (s : UInt8) (hs : s < 64) : isAsciiWs (b64EncChar s) = false := by
  cases s with | ofBitVec s => revert hs s; decide

private theorem b64Val_lt64_encChar (c : UInt8) (hc : b64ValSpec c < 64) :
    b64EncChar (b64ValSpec c) = c := by
  cases c with | ofBitVec c => revert hc c; decide

private theorem b64Val_eq64_iff (c : UInt8) : b64ValSpec c = 64 ↔ c = 0x3D := by
  cases c with | ofBitVec c => revert c; decide

private theorem b64_lt64_of_shift (a : UInt8) :
    a >>> 2 < 64 ∧ ((a &&& 0x03) <<< 4) < 64 ∧ ((a &&& 0x0F) <<< 2) < 64 ∧ (a &&& 0x3F) < 64 := by
  cases a with | ofBitVec a => revert a; decide

private theorem b64_lt64_or1 (a b : UInt8) :
    (((a &&& 0x03) <<< 4) ||| (b >>> 4)) < 64 := by
  have ha : ((a &&& 0x03) <<< 4).toNat < 64 := (b64_lt64_of_shift a).2.1
  have hb : (b >>> 4).toNat < 64 :=
    Nat.lt_trans (by cases b with | ofBitVec b => revert b; decide : (b >>> 4).toNat < 16)
      (by decide)
  change ((a &&& 0x03) <<< 4).toNat ||| (b >>> 4).toNat < 64
  exact Nat.or_lt_two_pow (n := 6) ha hb

private theorem b64_lt64_or2 (b c : UInt8) :
    (((b &&& 0x0F) <<< 2) ||| (c >>> 6)) < 64 := by
  have hb : ((b &&& 0x0F) <<< 2).toNat < 64 := (b64_lt64_of_shift b).2.2.1
  have hc : (c >>> 6).toNat < 64 :=
    Nat.lt_trans (by cases c with | ofBitVec c => revert c; decide : (c >>> 6).toNat < 4)
      (by decide)
  change ((b &&& 0x0F) <<< 2).toNat ||| (c >>> 6).toNat < 64
  exact Nat.or_lt_two_pow (n := 6) hb hc

private theorem u8_lt64_hi_bits {x : UInt8} (hx : x < 64) :
    x.toBitVec[6] = false ∧ x.toBitVec[7] = false := by
  cases x with | ofBitVec x => revert hx x; decide

private theorem u8_eq_of_bits {x y : UInt8}
    (h : ∀ i (hi : i < 8), x.toBitVec[i] = y.toBitVec[i]) : x = y :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_getElem_eq h)

private theorem b64_pack1 (a : UInt8) :
    (((a >>> 2) <<< 2) ||| (((a &&& 0x03) <<< 4) >>> 4)) = a ∧
    (((a &&& 0x03) <<< 4) &&& 0x0F) = 0 := by
  cases a with | ofBitVec a => revert a; decide

private theorem b64_pack2 (a b : UInt8) :
    let s0 := a >>> 2; let s1 := ((a &&& 0x03) <<< 4) ||| (b >>> 4); let s2 := (b &&& 0x0F) <<< 2
    ((s0 <<< 2) ||| (s1 >>> 4)) = a ∧ ((s1 <<< 4) ||| (s2 >>> 2)) = b ∧ (s2 &&& 0x03) = 0 := by
  refine ⟨u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_,
      by cases b with | ofBitVec b => revert b; decide⟩ <;>
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem b64_pack3 (a b c : UInt8) :
    let s0 := a >>> 2; let s1 := ((a &&& 0x03) <<< 4) ||| (b >>> 4)
    let s2 := ((b &&& 0x0F) <<< 2) ||| (c >>> 6); let s3 := c &&& 0x3F
    ((s0 <<< 2) ||| (s1 >>> 4)) = a ∧ ((s1 <<< 4) ||| (s2 >>> 2)) = b ∧
    ((s2 <<< 6) ||| s3) = c := by
  refine ⟨u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_,
    u8_eq_of_bits fun i hi => ?_⟩ <;>
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem b64_unpack1 (c0 c1 : UInt8) (h0 : c0 < 64) (h1 : c1 < 64) (hp : (c1 &&& 0x0F) = 0) :
    let o0 := (c0 <<< 2) ||| (c1 >>> 4)
    o0 >>> 2 = c0 ∧ ((o0 &&& 0x03) <<< 4) = c1 := by
  have ⟨h06, h07⟩ := u8_lt64_hi_bits h0; have ⟨h16, h17⟩ := u8_lt64_hi_bits h1
  have hp0 : c1.toBitVec[0] = false ∧ c1.toBitVec[1] = false ∧
      c1.toBitVec[2] = false ∧ c1.toBitVec[3] = false := by
    cases c1 with | ofBitVec c1 => revert hp c1; decide
  refine ⟨u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_⟩
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h06, h07, h16, h17]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp [h16, h17, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]

private theorem b64_unpack2 (c0 c1 c2 : UInt8) (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64)
    (hp : (c2 &&& 0x03) = 0) :
    let o0 := (c0 <<< 2) ||| (c1 >>> 4); let o1 := (c1 <<< 4) ||| (c2 >>> 2)
    o0 >>> 2 = c0 ∧ (((o0 &&& 0x03) <<< 4) ||| (o1 >>> 4)) = c1 ∧
    ((o1 &&& 0x0F) <<< 2) = c2 := by
  have ⟨h06, h07⟩ := u8_lt64_hi_bits h0; have ⟨h16, h17⟩ := u8_lt64_hi_bits h1
  have ⟨h26, h27⟩ := u8_lt64_hi_bits h2
  have hp0 : c2.toBitVec[0] = false ∧ c2.toBitVec[1] = false := by
    cases c2 with | ofBitVec c2 => revert hp c2; decide
  refine ⟨u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_,
    u8_eq_of_bits fun i hi => ?_⟩
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h06, h07, h16, h17]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h16, h17, h26, h27]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h26, h27, hp0.1, hp0.2]

private theorem b64_unpack3 (c0 c1 c2 c3 : UInt8)
    (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (h3 : c3 < 64) :
    let o0 := (c0 <<< 2) ||| (c1 >>> 4); let o1 := (c1 <<< 4) ||| (c2 >>> 2)
    let o2 := (c2 <<< 6) ||| c3
    o0 >>> 2 = c0 ∧ (((o0 &&& 0x03) <<< 4) ||| (o1 >>> 4)) = c1 ∧
    (((o1 &&& 0x0F) <<< 2) ||| (o2 >>> 6)) = c2 ∧ (o2 &&& 0x3F) = c3 := by
  have ⟨h06, h07⟩ := u8_lt64_hi_bits h0; have ⟨h16, h17⟩ := u8_lt64_hi_bits h1
  have ⟨h26, h27⟩ := u8_lt64_hi_bits h2; have ⟨h36, h37⟩ := u8_lt64_hi_bits h3
  refine ⟨u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_,
    u8_eq_of_bits fun i hi => ?_, u8_eq_of_bits fun i hi => ?_⟩
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h06, h07, h16, h17]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h16, h17, h26, h27]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h26, h27, h36, h37]
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [h36, h37]

private theorem u8_not_ge_of_lt {x y : UInt8} (h : x < y) : ¬ (x ≥ y) :=
  fun hge => Nat.not_le.mpr h hge

private theorem b64EncodeSpec_no_ws :
    ∀ (bs : List UInt8) c, c ∈ b64EncodeSpec bs → isAsciiWs c = false
  | [], _, h => nomatch h
  | [a], _, hc => by
      simp only [b64EncodeSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift a).1
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift a).2.1
      · decide
      · decide
  | [a, b], _, hc => by
      simp only [b64EncodeSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift a).1
      · exact b64EncChar_not_ws _ (b64_lt64_or1 a b)
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift b).2.2.1
      · decide
  | a :: b :: c :: rest, x, hx => by
      simp only [b64EncodeSpec, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hr
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift a).1
      · exact b64EncChar_not_ws _ (b64_lt64_or1 a b)
      · exact b64EncChar_not_ws _ (b64_lt64_or2 b c)
      · exact b64EncChar_not_ws _ (b64_lt64_of_shift c).2.2.2
      · exact b64EncodeSpec_no_ws rest x hr

private theorem b64DecodeClean_encode (bs : List UInt8) :
    b64DecodeClean (b64EncodeSpec bs) = .ok bs := by
  match bs with
  | [] => rfl
  | [a] =>
      unfold b64EncodeSpec b64DecodeClean
      have h0 := (b64_lt64_of_shift a).1; have h1 := (b64_lt64_of_shift a).2.1
      have ⟨hp, hpad⟩ := b64_pack1 a
      simp [b64Val_encChar _ h0, b64Val_encChar _ h1, show b64ValSpec 0x3D = 64 from rfl,
        u8_not_ge_of_lt h0, u8_not_ge_of_lt h1, hp, hpad]
  | [a, b] =>
      unfold b64EncodeSpec b64DecodeClean
      have h0 := (b64_lt64_of_shift a).1; have h1 := b64_lt64_or1 a b
      have h2 := (b64_lt64_of_shift b).2.2.1; have ⟨hp0, hp1, hpad⟩ := b64_pack2 a b
      simp [b64Val_encChar _ h0, b64Val_encChar _ h1, b64Val_encChar _ h2,
        show b64ValSpec 0x3D = 64 from rfl, u8_not_ge_of_lt h0, u8_not_ge_of_lt h1,
        h2, hp0, hp1, hpad]
  | a :: b :: c :: rest =>
      unfold b64EncodeSpec b64DecodeClean
      have h0 := (b64_lt64_of_shift a).1; have h1 := b64_lt64_or1 a b
      have h2 := b64_lt64_or2 b c; have h3 := (b64_lt64_of_shift c).2.2.2
      have ⟨hp0, hp1, hp2⟩ := b64_pack3 a b c
      simp [b64Val_encChar _ h0, b64Val_encChar _ h1, b64Val_encChar _ h2, b64Val_encChar _ h3,
        u8_not_ge_of_lt h0, u8_not_ge_of_lt h1, h2, h3, hp0, hp1, hp2,
        b64DecodeClean_encode rest]

/-- **Headline RFC 4648 Base64 exact round-trip theorem (`<= std3`).** -/
theorem pemB64_roundtrip (bs : List UInt8) :
    pemB64DecodeSpec (b64EncodeSpec bs) = .ok bs := by
  unfold pemB64DecodeSpec
  rw [List.filter_eq_self.mpr (fun c hc => by simp [b64EncodeSpec_no_ws bs c hc])]
  exact b64DecodeClean_encode bs

private theorem b64DecodeClean_canonical (s out : List UInt8)
    (hdec : b64DecodeClean s = .ok out) : b64EncodeSpec out = s := by
  match s with
  | [] => cases hdec; rfl
  | [_] | [_, _] | [_, _, _] => cases hdec
  | x0 :: x1 :: x2 :: x3 :: rest =>
      unfold b64DecodeClean at hdec; dsimp only at hdec
      split at hdec; · cases hdec
      rename_i h01
      have hc0 : b64ValSpec x0 < 64 :=
        Nat.lt_of_not_le fun h => h01 (by simp [show b64ValSpec x0 ≥ 64 from h])
      have hc1 : b64ValSpec x1 < 64 :=
        Nat.lt_of_not_le fun h => h01 (by simp [show b64ValSpec x1 ≥ 64 from h])
      split at hdec
      · rename_i h23; simp only [Bool.and_eq_true, decide_eq_true_eq] at h23
        cases hr : b64DecodeClean rest with
        | invalid => rw [hr] at hdec; cases hdec
        | ok tail =>
            rw [hr] at hdec; cases hdec
            obtain ⟨u0, u1, u2, u3⟩ := b64_unpack3 _ _ _ _ hc0 hc1 h23.1 h23.2
            unfold b64EncodeSpec
            rw [u0, u1, u2, u3, b64DecodeClean_canonical rest tail hr, b64Val_lt64_encChar x0 hc0,
              b64Val_lt64_encChar x1 hc1, b64Val_lt64_encChar x2 h23.1,
              b64Val_lt64_encChar x3 h23.2]
      · split at hdec
        · rename_i h2p; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2p
          split at hdec; · cases hdec
          rename_i hnp; cases hdec
          have hpad : (b64ValSpec x2 &&& 0x03) = 0 :=
            Classical.byContradiction fun h => hnp (by simp [h])
          have hnil : rest = [] := by
            cases rest with | nil => rfl | cons _ _ => exact absurd (by simp) hnp
          subst hnil; obtain ⟨u0, u1, u2⟩ := b64_unpack2 _ _ _ hc0 hc1 h2p.1 hpad
          unfold b64EncodeSpec
          rw [u0, u1, u2, (b64Val_eq64_iff x3).mp h2p.2, b64Val_lt64_encChar x0 hc0,
            b64Val_lt64_encChar x1 hc1, b64Val_lt64_encChar x2 h2p.1]
        · split at hdec
          · rename_i h1p; simp only [Bool.and_eq_true, beq_iff_eq] at h1p
            split at hdec; · cases hdec
            rename_i hnp; cases hdec
            have hpad : (b64ValSpec x1 &&& 0x0F) = 0 :=
              Classical.byContradiction fun h => hnp (by simp [h])
            have hnil : rest = [] := by
              cases rest with | nil => rfl | cons _ _ => exact absurd (by simp) hnp
            subst hnil; obtain ⟨u0, u1⟩ := b64_unpack1 _ _ hc0 hc1 hpad
            unfold b64EncodeSpec
            rw [u0, u1, (b64Val_eq64_iff x2).mp h1p.1, (b64Val_eq64_iff x3).mp h1p.2,
              b64Val_lt64_encChar x0 hc0, b64Val_lt64_encChar x1 hc1]
          · cases hdec

/-- **Headline RFC 4648 Base64 strict canonicality theorem (`<= std3`).** -/
theorem pemB64Decode_canonical {s out : List UInt8}
    (hno : ∀ c ∈ s, isAsciiWs c = false)
    (hdec : pemB64DecodeSpec s = .ok out) : b64EncodeSpec out = s := by
  unfold pemB64DecodeSpec at hdec
  rw [List.filter_eq_self.mpr (fun c hc => by simp [hno c hc])] at hdec
  exact b64DecodeClean_canonical s out hdec

/-! ## 5. Internal Helper Specs & Well-Formedness (`pemMod_wf`) -/

private def pemIsLabelCharSpecFn : FnSpec [.u8] .bool :=
  fun (b, ()) m Q _ => Q (isPemLabelChar (UInt8.ofBitVec b)) m

private def pemFindEolSpecFn : FnSpec [.slice .u8, .size] .size :=
  fun (s, off, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ off.toNat ≤ bs.length ∧
      Q (BitVec.ofNat 64 (findEolSpec bs off.toNat)) m

private def pemStripCrSpecFn : FnSpec [.slice .u8] (.slice .u8) :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      ∀ s' : SliceVal, (∃ R', sliceBytes s' (stripCrSpec bs) R' m) → Q s' m

private def pemHasDashes5SpecFn : FnSpec [.slice .u8, .size] .bool :=
  fun (s, off, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      Q (decide (off.toNat + 5 ≤ bs.length) &&
          (subBytes bs off.toNat (off.toNat + 5) == pemDashes5)) m

private def pemHasPrefixSpecFn (pat : List UInt8) : FnSpec [.slice .u8] .bool :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ Q (pat.isPrefixOf bs) m

private def pemScanEndSpecFn : FnSpec [.slice .u8, .size, .size, .size] PemNextResTy :=
  fun (s, lblOff, lblLen, bodyOff, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ lblOff.toNat + lblLen.toNat ≤ bs.length ∧
      bodyOff.toNat ≤ bs.length ∧
      Q (pemNextResultToVal (pemScanEndSpec bs lblOff.toNat lblLen.toNat bodyOff.toNat
        (bs.length - bodyOff.toNat + 1) bodyOff.toNat)) m

private def pemB64ValSpecFn : FnSpec [.u8] .u8 :=
  fun (b, ()) m Q _ => Q (b64ValSpec (UInt8.ofBitVec b)).toBitVec m

private def pemNextNonWsSpecFn : FnSpec [.slice .u8, .size] .size :=
  fun (s, off, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧ off.toNat ≤ bs.length ∧
      Q (BitVec.ofNat 64 (nextNonWsSpec bs off.toNat)) m

local macro "hare_wf_pem" : tactic =>
  `(tactic| (
    (try dsimp only [Expr.seq, Expr.and_, Expr.or_, Expr.mkTagged, Expr.break_, Expr.doneLit,
      pemBrkInv, b64BrkInv, b64BrkSmall])
    repeat
      first
      | exact isAsciiWsExpr_wf (by simp [Tup.zip])
      | exact checkBytesAtExpr_wf (by simp [Tup.zip]) (by simp [Tup.zip]) _ _
      | exact ExprList.Wf.nil
      | refine ExprList.Wf.cons ?_ ?_
      | exact ExprFields.Wf.nil
      | refine ExprFields.Wf.cons ?_ ?_
      | exact Expr.Wf.const _
      | refine Expr.Wf.unop _ ?_
      | refine Expr.Wf.binop _ ?_ ?_
      | refine Expr.Wf.cast _ ?_
      | refine Expr.Wf.mkTuple ?_
      | refine Expr.Wf.projTuple _ ?_
      | refine Expr.Wf.mkStruct _ _ ?_
      | refine Expr.Wf.sliceLen ?_
      | refine Expr.Wf.sliceIndex ?_ ?_
      | refine Expr.Wf.sliceStore ?_ ?_ ?_
      | refine Expr.Wf.subslice ?_ ?_ ?_
      | refine Expr.Wf.let_ ?_ (fun _ _ => ?_)
      | refine Expr.Wf.if_ ?_ ?_ ?_
      | refine Expr.Wf.loop ?_ (fun _ _ _ _ _ _ => ?_)
      | refine Expr.Wf.jump (by simp) ?_
      | refine Expr.Wf.call (by simp) ?_
      | (refine Expr.Wf.var ?_; simp [Tup.zip])))

theorem pemMod_wf : pemMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂; unfold pemMod
  refine Module.Wf.letFn _ bytesEqualBody_wf fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemIsLabelCharBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemValidLabelBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by unfold pemFindEolBody; hare_wf_pem)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemStripCrBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by unfold pemHasDashes5Body; hare_wf_pem)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemHasPrefixBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemHasPrefixBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ => by
      unfold pemScanEndBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemNextSpanBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by unfold pemB64ValBody; hare_wf_pem) fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by unfold pemNextNonWsBody; hare_wf_pem)
      fun _ _ =>
    Module.Wf.letFn _ (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by unfold pemB64DecodeBody; hare_wf_pem)
      fun _ _ =>
    Module.Wf.export_ (TRel.cons (by simp) (TRel.cons (by simp) (TRel.cons (by simp) .nil)))

/-! ## 6. Per-Function WP Proofs (`A := False`) & `ClosedModule.toT_ok` (`<= std3`) -/

private theorem isPemLabelChar_ofBitVec (b : BitVec 8) :
    isPemLabelChar (UInt8.ofBitVec b) =
      (((0x21#8).ule b && b.ule 0x2C#8) || ((0x2E#8).ule b && b.ule 0x7E#8)) := by
  revert b; decide

private theorem pemIsLabelCharBody_wp :
    ∀ args m Q A, pemIsLabelCharSpecFn args m Q A → Func.wpBody pemIsLabelCharBody args m Q A := by
  rintro ⟨b, ⟨⟩⟩ m Q A hQ
  dsimp only [pemIsLabelCharSpecFn] at hQ; rw [isPemLabelChar_ofBitVec] at hQ
  unfold Func.wpBody pemIsLabelCharBody Expr.or_ Expr.and_
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  cases h1 : (0x21#8).ule b <;> cases h2 : b.ule 0x2C#8 <;>
    cases h3 : (0x2E#8).ule b <;> cases h4 : b.ule 0x7E#8 <;> simp_all

private theorem pemValidLabelBody_wp :
    ∀ args m Q A, pemValidLabelSpecFn args m Q A →
      Func.wpBody (pemValidLabelBody pemIsLabelCharSpecFn) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemValidLabelBody
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, ValTuple.ofTup]
  constructor
  · intro hzero
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by
      have : s.len = 0#64 := by simpa using hzero
      rw [← hlenS, this]; rfl)
    subst hnil; simpa [pemValidLabelSpec] using hQ
  · intro hnz
    have hlenPos : 0 < bs.length :=
      Nat.pos_of_ne_zero fun h0 => (by simpa using hnz : s.len ≠ 0#64)
        (BitVec.eq_of_toNat_eq (by rw [hlenS]; simpa using h0))
    have hneEmpty : bs.isEmpty = false := by cases bs <;> simp_all
    intro Inv hclosed
    have hinv : ∀ d (i : BitVec 64) (prevSep : Bool) (hid : i.toNat + d = bs.length),
        Q (pemValidLabelAux bs prevSep d) m → Inv (i, prevSep, ()) m := by
      intro d; induction d with
      | zero =>
          intro i prevSep hid hqd; apply hclosed
          simp only [vt_get_here, vt_get_there, UnOp.wp, UnOp.eval,
            List.length_nil, Nat.sub_self, unwind]
          have hult : i.ult s.len = false := by
            simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
          exact ⟨fun h => absurd h (by simp [hult]), fun _ => by simpa [pemValidLabelAux] using hqd⟩
      | succ d ih =>
          intro i prevSep hid hqd; apply hclosed
          simp only [vt_get_here, vt_get_there, HareCmp.evalBits, Expr.and_, Expr.or_,
            Expr.Wp, BinOp.wp, UnOp.wp, UnOp.eval, List.length_nil, Nat.sub_self, unwind]
          have hlt : i.toNat < s.len.toNat := by omega
          have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
          simp only [hlt, ↓reduceIte]
          obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
          refine ⟨p, _, hp, hload, ?_⟩
          let b := bs[i.toNat]'(by omega)
          have hgetD : bs.getD (bs.length - (d + 1)) 0 = b := by
            rw [show bs.length - (d + 1) = i.toNat by omega]
            have h1 : bs.getD i.toNat 0 = bs[i.toNat]?.getD 0 := rfl
            rw [h1, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hi' : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          refine ⟨fun v m' => v = isPemLabelChar b ∧ m' = m, fun _ _ => False,
            ⟨rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
          rintro _ m1 ⟨rfl, hm1⟩; rw [hm1]
          constructor
          · intro hlc
            unfold pemValidLabelAux at hqd; rw [hgetD] at hqd
            exact ih (i + 1#64) false (by omega) (by simpa [hlc] using hqd)
          · intro hnlc
            have hb20 : ((bs[i.toNat]'(by omega)).toBitVec == 0x20#8) = (b == 0x20) :=
              Bool.eq_iff_iff.mpr <| by
                simp only [beq_iff_eq]
                exact ⟨fun h => UInt8.toBitVec_inj.mp h, fun h => congrArg UInt8.toBitVec h⟩
            have hb2D : ((bs[i.toNat]'(by omega)).toBitVec == 0x2D#8) = (b == 0x2D) :=
              Bool.eq_iff_iff.mpr <| by
                simp only [beq_iff_eq]
                exact ⟨fun h => UInt8.toBitVec_inj.mp h, fun h => congrArg UInt8.toBitVec h⟩
            have hltN : ((i + 1#64).ult s.len) = decide (d > 0) :=
              Bool.eq_iff_iff.mpr <| by simp only [BitVec.ult, decide_eq_true_eq]; omega
            unfold pemValidLabelAux at hqd; rw [hgetD] at hqd
            simp only [hnlc, Bool.false_eq_true, ↓reduceIte] at hqd
            have hstep : ((b == 0x20 || b == 0x2D) && !prevSep && decide (d > 0)) = true →
                Inv (i + 1#64, true, ()) m := fun ht =>
              ih (i + 1#64) true (by omega) (by simpa [ht] using hqd)
            have hstop : ((b == 0x20 || b == 0x2D) && !prevSep && decide (d > 0)) = false →
                Q false m := fun hf => by simpa [hf] using hqd
            rw [hb20, hb2D, hltN]
            cases hb1 : (b == 0x20) <;> cases hb2 : (b == 0x2D) <;>
              cases prevSep <;> cases hd0 : decide (d > 0) <;>
              simp only [hb1, hb2, hd0, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
                Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
                forall_const, false_implies, true_and, and_true]
                at hstep hstop ⊢ <;>
              first | exact hstep | exact hstop
    exact hinv bs.length 0#64 true (by simp) (by simpa [pemValidLabelSpec, hneEmpty] using hQ)

private theorem findEolSpec_bounds {bs : List UInt8} {off : Nat} (hoff : off ≤ bs.length) :
    off ≤ findEolSpec bs off ∧ findEolSpec bs off ≤ bs.length := by
  unfold findEolSpec
  have go : ∀ d i, i + d = bs.length →
      i ≤ findEolSpec.go bs d i ∧ findEolSpec.go bs d i ≤ bs.length := by
    intro d; induction d with
    | zero => intro i hid; simp [findEolSpec.go]; omega
    | succ d ih =>
        intro i hid; unfold findEolSpec.go; have hi : i < bs.length := by omega
        simp only [hi, ↓reduceDIte]
        by_cases hlf : (bs[i] == 0x0A) = true
        · simp [hlf]; omega
        · simp only [hlf, Bool.false_eq_true, ↓reduceIte]; have := ih (i + 1) (by omega); omega
  exact go (bs.length - off) off (by omega)

private theorem findEolBody_wp :
    ∀ args m Q A, pemFindEolSpecFn args m Q A → Func.wpBody pemFindEolBody args m Q A := by
  rintro ⟨s, off, ⟨⟩⟩ m Q A ⟨bs, R, hs, hoffLe, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemFindEolBody; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (_ : i.toNat + d = bs.length),
      Q (BitVec.ofNat 64 (findEolSpec.go bs d i.toNat)) m → Inv i m := by
    intro d; induction d with
    | zero =>
        intro i hid hqd; apply hclosed; simp only [List.length_nil, Nat.sub_self, unwind]
        have hult : i.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
        have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
        exact ⟨fun h => absurd h (by simp [hult]),
          fun _ => by simpa [findEolSpec.go, hiBv] using hqd⟩
    | succ d ih =>
        intro i hid hqd; apply hclosed; simp only [List.length_nil, Nat.sub_self, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, fun heq => ?_, fun hne => ?_⟩
        · have hlf : (bs[i.toNat]'(by omega) == 0x0A) = true :=
            beq_iff_eq.mpr (UInt8.toBitVec_inj.mp (by simpa [IntTy.width] using heq))
          have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
          unfold findEolSpec.go at hqd
          simp only [show i.toNat < bs.length by omega, ↓reduceDIte, hlf, ↓reduceIte, hiBv] at hqd
          exact hqd
        · have hnlf : (bs[i.toNat]'(by omega) == 0x0A) = false := bool_eq_false_of_imp _ fun h =>
            (by simpa [IntTy.width] using hne : (bs[i.toNat]'(by omega)).toBitVec ≠ 0x0A#8)
              (congrArg UInt8.toBitVec (eq_of_beq h))
          have hi' : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          unfold findEolSpec.go at hqd
          simp only [show i.toNat < bs.length by omega, ↓reduceDIte, hnlf,
            Bool.false_eq_true, ↓reduceIte] at hqd
          exact ih (i + 1#64) (by omega) (by simpa [hi'] using hqd)
  exact hinv (bs.length - off.toNat) off (by omega) (by simpa [findEolSpec] using hQ)

private theorem pemStripCrBody_wp :
    ∀ args m Q A, pemStripCrSpecFn args m Q A → Func.wpBody pemStripCrBody args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody pemStripCrBody; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hpos
    have hgt : 0 < bs.length := by
      have : 0 < s.len.toNat := by simpa [BitVec.ult, IntTy.width] using hpos
      omega
    have hnm1 : (s.len - 1#64).toNat = bs.length - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    have hltm1 : (s.len - 1#64).toNat < s.len.toNat := by omega
    simp only [hltm1, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hltm1
    refine ⟨p, _, hp, hload, ?_, ?_⟩
    · intro hcr
      have hcrB : (bs[bs.length - 1]'(by omega) == 0x0D) = true := by
        have hbv : (bs[(s.len - 1#64).toNat]'(by omega)).toBitVec = 0x0D#8 := by
          simpa [IntTy.width] using hcr
        simp only [hnm1] at hbv; exact beq_iff_eq.mpr (UInt8.toBitVec_inj.mp hbv)
      have hbd : (0#64 : BitVec 64).toNat ≤ (s.len - 1#64).toNat ∧
          (s.len - 1#64).toNat ≤ s.len.toNat := ⟨Nat.zero_le _, by omega⟩
      simp only [hbd, and_self, ↓reduceIte]
      have hsub := sliceBytes_subslice hs (lo := 0#64) (hi := s.len - 1#64)
        (Nat.zero_le _) (by omega)
      cases hsd : s.data with
      | none =>
          have hs' := hs; unfold sliceBytes at hs'; rw [hsd] at hs'
          rcases hs' with ⟨_, rfl, _⟩; simp at hgt
      | some _ =>
          rw [hsd] at hsub; obtain ⟨R', hsb⟩ := hsub
          exact hQ _ ⟨R', by simpa [stripCrSpec, hgt, hcrB, hnm1] using hsb⟩
    · intro hncr
      have hncrB : (bs[bs.length - 1]'(by omega) == 0x0D) = false := bool_eq_false_of_imp _ fun h =>
        by have hbv : (bs[(s.len - 1#64).toNat]'(by omega)).toBitVec ≠ 0x0D#8 := by
            simpa [IntTy.width] using hncr
           simp only [hnm1] at hbv; exact hbv (congrArg UInt8.toBitVec (eq_of_beq h))
      exact hQ s ⟨R, by simpa [stripCrSpec, hgt, hncrB] using hs⟩
  · intro hnpos
    have hzero : ¬ 0 < bs.length := by
      have : ¬ 0 < s.len.toNat := by simpa [BitVec.ult, IntTy.width] using hnpos
      omega
    exact hQ s ⟨R, by simpa [stripCrSpec, hzero] using hs⟩

private theorem pemHasDashes5Body_wp :
    ∀ args m Q A, pemHasDashes5SpecFn args m Q A → Func.wpBody pemHasDashes5Body args m Q A := by
  rintro ⟨s, off, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody pemHasDashes5Body
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt; rw [Expr.Wp]
    have : s.len.toNat < off.toNat := by simpa [BitVec.ult, IntTy.width] using hlt
    simpa [show ¬ off.toNat + 5 ≤ bs.length by omega] using hQ
  · intro hnlt
    have hle : off.toNat ≤ s.len.toNat := by
      have : ¬ s.len.toNat < off.toNat := by simpa [BitVec.ult, IntTy.width] using hnlt
      omega
    have hsubNat : (s.len - off).toNat = bs.length - off.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hlenS]
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
    rw [Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
    constructor
    · intro hlt5; rw [Expr.Wp]
      have : (s.len - off).toNat < 5 := by simpa [BitVec.ult, IntTy.width] using hlt5
      simpa [show ¬ off.toNat + 5 ≤ bs.length by omega] using hQ
    · intro hnlt5
      have hge5 : off.toNat + 5 ≤ bs.length := by
        have : ¬ (s.len - off).toNat < 5 := by simpa [BitVec.ult, IntTy.width] using hnlt5
        omega
      refine checkBytesAtExpr_wp hs pemDashes5 0 (by simp [pemDashes5]; omega) ?_
      simpa [pemDashes5, hge5] using hQ

private theorem pemHasPrefixBody_wp (pat : List UInt8) (hpat : pat.length < 2 ^ 64) :
    ∀ args m Q A, pemHasPrefixSpecFn pat args m Q A →
      Func.wpBody (pemHasPrefixBody pat) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  have hpn : (BitVec.ofNat 64 pat.length).toNat = pat.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpat]
  unfold Func.wpBody pemHasPrefixBody
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt; rw [Expr.Wp]
    have hltN : bs.length < pat.length := by
      have : s.len.toNat < (BitVec.ofNat 64 pat.length).toNat := by
        simpa [BitVec.ult, IntTy.width] using hlt
      omega
    have hF : pat.isPrefixOf bs = false := bool_eq_false_of_imp _ fun h => by
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp h
      have := congrArg List.length ht; simp at this; omega
    rwa [hF] at hQ
  · intro hnlt
    have hge : pat.length ≤ bs.length := by
      have : ¬ s.len.toNat < (BitVec.ofNat 64 pat.length).toNat := by
        simpa [BitVec.ult, IntTy.width] using hnlt
      omega
    rw [Expr.Wp, Expr.Wp]
    refine checkBytesAtExpr_wp hs pat 0 (by simp; omega) ?_
    simpa [isPrefixOf_eq_subBytes pat bs hge] using hQ

private theorem pemDashes5_isSuffix_iff {line : List UInt8} (hge : 5 ≤ line.length) :
    pemDashes5.isSuffixOf line = (subBytes line (line.length - 5) line.length == pemDashes5) := by
  have hsub : subBytes line (line.length - 5) line.length = line.drop (line.length - 5) := by
    simp only [subBytes]; exact List.take_of_length_le (by simp)
  rw [hsub]; apply Bool.eq_iff_iff.mpr; rw [List.isSuffixOf_iff_suffix, beq_iff_eq]
  constructor
  · rintro ⟨t, rfl⟩; simp [pemDashes5]
  · intro hdrop
    refine ⟨line.take (line.length - 5), ?_⟩
    conv => rhs; rw [← List.take_append_drop (line.length - 5) line]
    rw [hdrop]

private theorem pemScanEndSpec_fuel_irrel (bs : List UInt8) (lo ll bo : Nat) :
    ∀ (f1 f2 pos : Nat), bs.length - pos < f1 → bs.length - pos < f2 →
      pemScanEndSpec bs lo ll bo f1 pos = pemScanEndSpec bs lo ll bo f2 pos
  | 0, _, _, h, _ | _, 0, _, _, h => by omega
  | f1 + 1, f2 + 1, pos, hf1, hf2 => by
      unfold pemScanEndSpec; by_cases hge : pos ≥ bs.length; · simp [hge]
      simp only [hge, ↓reduceIte]
      have := findEolSpec_bounds (bs := bs) (off := pos) (by omega)
      by_cases hp : pemEndPrefix.isPrefixOf (stripCrSpec (subBytes bs pos (findEolSpec bs pos)))
      · simp [hp]
      · simp only [hp]; by_cases he : findEolSpec bs pos < bs.length <;>
          simp only [he, ↓reduceIte] <;>
          exact pemScanEndSpec_fuel_irrel bs lo ll bo f1 f2 _ (by omega) (by omega)

private theorem pemScanBeginSpec_fuel_irrel (bs : List UInt8) :
    ∀ (f1 f2 pos : Nat), bs.length - pos < f1 → bs.length - pos < f2 →
      pemScanBeginSpec bs f1 pos = pemScanBeginSpec bs f2 pos
  | 0, _, _, h, _ | _, 0, _, _, h => by omega
  | f1 + 1, f2 + 1, pos, hf1, hf2 => by
      unfold pemScanBeginSpec; by_cases hge : pos ≥ bs.length; · simp [hge]
      simp only [hge, ↓reduceIte]
      have := findEolSpec_bounds (bs := bs) (off := pos) (by omega)
      by_cases hp : pemBeginPrefix.isPrefixOf (stripCrSpec (subBytes bs pos (findEolSpec bs pos)))
      · simp [hp]
      · simp only [hp]; by_cases he : findEolSpec bs pos < bs.length <;>
          simp only [he, ↓reduceIte] <;>
          exact pemScanBeginSpec_fuel_irrel bs f1 f2 _ (by omega) (by omega)

private theorem pemStepLine_wp {s : SliceVal} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {pos : BitVec 64} {Inv : Post .size} {Q : Post PemNextResTy} {A : AbortPost}
    {bodyK : Val .size → Val (.slice .u8) → Expr Val Label FnSpec PemNextResTy .size}
    (hs : sliceBytes s bs R m) (hlt : pos.toNat < bs.length)
    (hk :
      let eolN := findEolSpec bs pos.toNat
      let nextN := if eolN < bs.length then eolN + 1 else eolN
      let lineBs := stripCrSpec (subBytes bs pos.toNat eolN)
      ∀ lineS : SliceVal, (∃ Rl, sliceBytes lineS lineBs Rl m) →
        Expr.Wp [] Inv Q A (bodyK (BitVec.ofNat 64 nextN) lineS) m) :
    Expr.Wp [] Inv Q A
      (.let_ (call2 pemFindEolSpecFn (.var s) (.var pos)) fun eol =>
       .let_ (ifₕ (.var eol <ₕ .var s.len) thenₕ .var eol +ₕ size 1#64 elseₕ .var eol)
         fun nextPos =>
       .let_ (call1 pemStripCrSpecFn (.subslice (.var s) (.var pos) (.var eol))) fun line =>
       bodyK nextPos line) m := by
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  let eolN := findEolSpec bs pos.toNat
  have heolB := findEolSpec_bounds (bs := bs) (off := pos.toNat) (Nat.le_of_lt hlt)
  have heolNat : (BitVec.ofNat 64 eolN).toNat = eolN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let nextN := if eolN < bs.length then eolN + 1 else eolN
  rw [Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp]
  refine ⟨fun v m' => v = BitVec.ofNat 64 eolN ∧ m' = m, fun _ _ => False,
    ⟨bs, R, hs, Nat.le_of_lt hlt, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m1 ⟨rfl, hm1⟩; rw [hm1]
  have hAfter : ∀ nextPos : BitVec 64, nextPos = BitVec.ofNat 64 nextN →
      Expr.Wp [] Inv Q A
        (.let_ (call1 pemStripCrSpecFn (.subslice (.var s) (.var pos)
          (.var (BitVec.ofNat 64 eolN)))) fun line => bodyK nextPos line) m := by
    rintro _ rfl
    have hsub := subslice_wp_elim hs (lo := pos) (hi := BitVec.ofNat 64 eolN)
      (by omega) (by omega)
      (K := fun raw => .let_ (call1 pemStripCrSpecFn (.var raw)) fun line =>
        bodyK (BitVec.ofNat 64 nextN) line) fun raw ⟨Rr, hraw⟩ => by
        rw [Expr.Wp, Expr.Wp]; dsimp only [ExprList.Wp]; rw [Expr.Wp]
        let lineBs := stripCrSpec (subBytes bs pos.toNat eolN)
        refine ⟨fun lineS m' => (∃ Rl, sliceBytes lineS lineBs Rl m') ∧ m' = m, fun _ _ => False,
          ⟨subBytes bs pos.toNat eolN, Rr, by simpa [heolNat] using hraw,
            fun s' hs' => ⟨hs', rfl⟩⟩, ?_, fun _ _ h => h.elim⟩
        rintro lineS m2 ⟨hlin, hm2⟩; subst hm2; exact hk lineS hlin
    simpa only [Expr.Wp, ExprList.Wp] using hsub
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hltE
    have he : eolN < bs.length := by
      have : (BitVec.ofNat 64 eolN).toNat < s.len.toNat := by
        simpa [BitVec.ult, IntTy.width] using hltE
      omega
    rw [Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
    refine hAfter _ (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_add, heolNat, BitVec.toNat_ofNat]; simp [nextN, he]
  · intro hnltE
    have hne : ¬ eolN < bs.length := by
      have : ¬ (BitVec.ofNat 64 eolN).toNat < s.len.toNat := by
        simpa [BitVec.ult, IntTy.width] using hnltE
      omega
    rw [Expr.Wp]; exact hAfter _ (by simp [nextN, hne])

private theorem pemBoundaryLabel_wp {lineS : Val (.slice .u8)} {lineBs : List UInt8}
    {Rl : Mem 64 → Prop} {m : Mem 64} {Inv : Post .size} {Q : Post PemNextResTy} {A : AbortPost}
    (minLen pfxLen : Nat) (hmin : pfxLen + 5 ≤ minLen) (hmin64 : minLen < 2 ^ 64)
    {onLbl : Val .size → Val (.slice .u8) → Expr Val Label FnSpec PemNextResTy .size}
    {onInvalid : Expr Val Label FnSpec PemNextResTy .size}
    (hline : sliceBytes lineS lineBs Rl m)
    (hInv : ¬ (lineBs.length ≥ minLen ∧ pemDashes5.isSuffixOf lineBs = true) →
      Expr.Wp [] Inv Q A onInvalid m)
    (hOk : lineBs.length ≥ minLen → pemDashes5.isSuffixOf lineBs = true →
      ∀ lblS : SliceVal,
        (∃ Rlbl, sliceBytes lblS (subBytes lineBs pfxLen (lineBs.length - 5)) Rlbl m) →
        Expr.Wp [] Inv Q A (onLbl lineS.len lblS) m) :
    Expr.Wp [] Inv Q A
      (.let_ (.sliceLen (.var lineS)) fun ln =>
        ifₕ (.const (t := .size) (BitVec.ofNat 64 minLen) <=ₕ .var ln) thenₕ
          ifₕ call2 pemHasDashes5SpecFn (.var lineS) (.var ln -ₕ size 5#64) thenₕ
            .let_ (.subslice (.var lineS) (.const (t := .size) (BitVec.ofNat 64 pfxLen))
              (.var ln -ₕ size 5#64)) fun lbl => onLbl ln lbl
          elseₕ onInvalid
        elseₕ onInvalid) m := by
  have hlenLine := hline.1
  have hminNat : (BitVec.ofNat 64 minLen).toNat = minLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin64]
  have hpfxNat : (BitVec.ofNat 64 pfxLen).toNat = pfxLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hge
    have hMin : minLen ≤ lineBs.length := by
      have : (BitVec.ofNat 64 minLen).toNat ≤ lineS.len.toNat := by
        simpa [BitVec.ule, IntTy.width] using hge
      omega
    have hm5Nat : (lineS.len - 5#64).toNat = lineBs.length - 5 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    have hdashEq : (decide ((lineS.len - 5#64).toNat + 5 ≤ lineBs.length) &&
        (subBytes lineBs (lineS.len - 5#64).toNat
          ((lineS.len - 5#64).toNat + 5) == pemDashes5)) =
        pemDashes5.isSuffixOf lineBs := by
      rw [hm5Nat, show lineBs.length - 5 + 5 = lineBs.length by omega,
        pemDashes5_isSuffix_iff (by omega)]; simp
    rw [Expr.Wp, Expr.Wp]; dsimp only [ExprList.Wp]
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
    refine ⟨fun b m' => b = pemDashes5.isSuffixOf lineBs ∧ m' = m, fun _ _ => False,
      ⟨lineBs, Rl, hline, hdashEq, rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro _ m4 ⟨rfl, hm4⟩; rw [hm4]
    refine ⟨fun hD => ?_, fun hnD => hInv fun ⟨_, h⟩ => by simp [hnD] at h⟩
    have hsub := subslice_wp_elim hline (lo := BitVec.ofNat 64 pfxLen) (hi := lineS.len - 5#64)
      (by omega) (by omega) fun lblS ⟨Rlbl, hlbl⟩ =>
        hOk hMin hD lblS ⟨Rlbl, by simpa [hpfxNat, hm5Nat] using hlbl⟩
    simpa only [Expr.Wp, BinOp.wp] using hsub
  · intro hlt
    have hnot : ¬ lineBs.length ≥ minLen := by
      have : ¬ (BitVec.ofNat 64 minLen).toNat ≤ lineS.len.toNat := by
        simpa [BitVec.ule, IntTy.width] using hlt
      omega
    exact hInv fun ⟨h, _⟩ => hnot h

private theorem pemScanEndBody_wp :
    ∀ args m Q A, pemScanEndSpecFn args m Q A →
      Func.wpBody (pemScanEndBody bytesEqualSpecFn pemFindEolSpecFn pemStripCrSpecFn
        pemHasDashes5SpecFn (pemHasPrefixSpecFn pemEndPrefix)) args m Q A := by
  rintro ⟨s, lblOff, lblLen, bodyOff, ⟨⟩⟩ m Q A ⟨bs, R, hs, hlblLe, hboLe, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemScanEndBody; rw [Expr.Wp, Expr.Wp, Expr.Wp]
  refine subslice_add_wp_elim hs hlblLe fun wantLbl ⟨Rw, hwant⟩ => ?_
  rw [Expr.Wp, Expr.Wp]; intro Inv hclosed
  have hinv : ∀ d (pos : BitVec 64),
      bodyOff.toNat ≤ pos.toNat → pos.toNat ≤ bs.length → bs.length - pos.toNat ≤ d →
      Q (pemNextResultToVal (pemScanEndSpec bs lblOff.toNat lblLen.toNat bodyOff.toNat
        (bs.length - pos.toNat + 1) pos.toNat)) m → Inv pos m := by
    intro d; induction d with
    | zero =>
        intro pos _ hposLe hd hqp; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
        have hult : pos.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ pos.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
          unwind]
        unfold pemScanEndSpec at hqp
        simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
    | succ d ih =>
        intro pos hboP hposLe hd hqp; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
        by_cases hlt : pos.toNat < s.len.toNat
        · have hult : pos.ult s.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
          unfold pemScanEndSpec at hqp
          simp only [show ¬ pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp
          refine pemStepLine_wp (pos := pos) hs (by omega) fun lineS ⟨Rl, hline⟩ => ?_
          let eolN := findEolSpec bs pos.toNat
          have heolB := findEolSpec_bounds (bs := bs) (off := pos.toNat) hposLe
          let nextN := if eolN < bs.length then eolN + 1 else eolN
          let lineBs := stripCrSpec (subBytes bs pos.toNat eolN)
          have hnextB : (pos.toNat < nextN ∨ nextN = bs.length) ∧ nextN ≤ bs.length ∧
              pos.toNat ≤ nextN := by dsimp only [nextN, eolN]; split <;> omega
          have hnextNat : (BitVec.ofNat 64 nextN).toNat = nextN := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp]
          refine ⟨fun b m' => b = pemEndPrefix.isPrefixOf lineBs ∧ m' = m, fun _ _ => False,
            ⟨lineBs, Rl, hline, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
          rintro _ m3 ⟨rfl, hm3⟩; rw [hm3]; constructor
          · intro hIsEnd
            dsimp only [lineBs, eolN] at hIsEnd; simp only [hIsEnd, ↓reduceIte] at hqp
            refine pemBoundaryLabel_wp 15 9 (by decide) (by decide) hline (fun hbad => ?_)
              (fun h15 hD endLbl ⟨Re, hend⟩ => ?_)
            · dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil,
                Nat.sub_self, unwind]
              have hF : (decide (lineBs.length ≥ 15) && pemDashes5.isSuffixOf lineBs) = false :=
                bool_eq_false_of_imp _ fun h => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hbad h
              dsimp only [lineBs, eolN] at hF
              simp only [hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hqp; exact hqp
            · dsimp only [pemBrkInv, Expr.Wp, ExprList.Wp, ExprFields.Wp, BinOp.wp, Expr.mkTagged,
                CastOp.wp, List.length_nil, Nat.sub_self, unwind]
              refine ⟨fun b m' => b = (subBytes bs lblOff.toNat (lblOff.toNat + lblLen.toNat) ==
                  subBytes lineBs 9 (lineBs.length - 5)) ∧ m' = m, fun _ _ => False,
                ⟨_, _, Rw, Re, hwant, hend, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
              rintro _ m5 ⟨rfl, hm5⟩; rw [hm5]; constructor
              · intro hEqT
                dsimp only [lineBs, eolN] at h15 hD hEqT
                simp only [h15, hD, hEqT, decide_true, Bool.and_self, ↓reduceIte] at hqp
                have hblBv : pos - bodyOff = BitVec.ofNat 64 (pos.toNat - bodyOff.toNat) :=
                  BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hboP), BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)])
                have hlo : BitVec.ofNat 64 lblOff.toNat = lblOff := BitVec.eq_of_toNat_eq (by simp)
                have hll : BitVec.ofNat 64 lblLen.toNat = lblLen := BitVec.eq_of_toNat_eq (by simp)
                have hbo : BitVec.ofNat 64 bodyOff.toNat = bodyOff :=
                  BitVec.eq_of_toNat_eq (by simp)
                dsimp only [pemNextResultToVal, pemSpanToVal] at hqp
                rwa [hlo, hll, hbo, ← hblBv] at hqp
              · intro hEqF
                dsimp only [lineBs, eolN] at h15 hD hEqF
                simp only [h15, hD, hEqF, decide_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte] at hqp; exact hqp
          · intro hNotEnd
            dsimp only [lineBs, eolN] at hNotEnd
            simp only [hNotEnd, Bool.false_eq_true, ↓reduceIte] at hqp
            rw [pemScanEndSpec_fuel_irrel bs lblOff.toNat lblLen.toNat bodyOff.toNat
              (bs.length - pos.toNat) (bs.length - nextN + 1) nextN (by omega) (by omega)] at hqp
            exact ih (BitVec.ofNat 64 nextN) (by rw [hnextNat]; omega) (by rw [hnextNat]; omega)
              (by rw [hnextNat]; omega) (by simpa [hnextNat, nextN, eolN] using hqp)
        · have hult : pos.ult s.len = false := by simpa [BitVec.ult] using hlt
          refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
          dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
            unwind]
          unfold pemScanEndSpec at hqp
          simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
  exact hinv (bs.length - bodyOff.toNat) bodyOff (Nat.le_refl _) hboLe (Nat.le_refl _) hQ

private theorem pemNextSpanBody_wp :
    ∀ args m Q A, pemNextSpanSpecFn args m Q A →
      Func.wpBody (pemNextSpanBody pemValidLabelSpecFn pemFindEolSpecFn pemStripCrSpecFn
        pemHasDashes5SpecFn (pemHasPrefixSpecFn pemBeginPrefix) pemScanEndSpecFn) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemNextSpanBody
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; intro Inv hclosed
  have hinv : ∀ d (pos : BitVec 64),
      pos.toNat ≤ bs.length → bs.length - pos.toNat ≤ d →
      Q (pemNextResultToVal (pemScanBeginSpec bs (bs.length - pos.toNat + 1) pos.toNat)) m →
      Inv pos m := by
    intro d; induction d with
    | zero =>
        intro pos hposLe hd hqp; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
        have hult : pos.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ pos.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
        unfold pemScanBeginSpec at hqp
        simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
    | succ d ih =>
        intro pos hposLe hd hqp; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
        by_cases hlt : pos.toNat < s.len.toNat
        · have hult : pos.ult s.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
          unfold pemScanBeginSpec at hqp
          simp only [show ¬ pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp
          refine pemStepLine_wp (pos := pos) hs (by omega) fun lineS ⟨Rl, hline⟩ => ?_
          have hlenLine := hline.1
          let eolN := findEolSpec bs pos.toNat
          have heolB := findEolSpec_bounds (bs := bs) (off := pos.toNat) hposLe
          let nextN := if eolN < bs.length then eolN + 1 else eolN
          let lineBs := stripCrSpec (subBytes bs pos.toNat eolN)
          have hnextB : (pos.toNat < nextN ∨ nextN = bs.length) ∧ nextN ≤ bs.length := by
            dsimp only [nextN, eolN]; split <;> omega
          have hnextNat : (BitVec.ofNat 64 nextN).toNat = nextN := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hlineLenLe : lineBs.length ≤ eolN - pos.toNat := by
            dsimp only [lineBs, stripCrSpec]
            split
            · split
              · rw [subBytes_length (by omega) (by omega), subBytes_length (by omega) (by omega)]
                omega
              · rw [subBytes_length (by omega) (by omega)]; exact Nat.le_refl _
            · rw [subBytes_length (by omega) (by omega)]; exact Nat.le_refl _
          rw [Expr.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp]
          refine ⟨fun b m' => b = pemBeginPrefix.isPrefixOf lineBs ∧ m' = m, fun _ _ => False,
            ⟨lineBs, Rl, hline, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
          rintro _ m3 ⟨rfl, hm3⟩; rw [hm3]; constructor
          · intro hIsBeg
            dsimp only [lineBs, eolN] at hIsBeg; simp only [hIsBeg, ↓reduceIte] at hqp
            refine pemBoundaryLabel_wp 17 11 (by decide) (by decide) hline (fun hbad => ?_)
              (fun h17 hD lblS ⟨Rlbl, hlbl⟩ => ?_)
            · dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil,
                Nat.sub_self, unwind]
              have hF : (decide (lineBs.length ≥ 17) && pemDashes5.isSuffixOf lineBs) = false :=
                bool_eq_false_of_imp _ fun h => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hbad h
              dsimp only [lineBs, eolN] at hF
              simp only [hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hqp; exact hqp
            · dsimp only [pemBrkInv, Expr.Wp, ExprList.Wp, BinOp.wp, Expr.mkTagged, CastOp.wp,
                List.length_nil, Nat.sub_self, unwind]
              refine ⟨fun b m' => b = pemValidLabelSpec (subBytes lineBs 11 (lineBs.length - 5)) ∧
                  m' = m, fun _ _ => False, ⟨_, Rlbl, hlbl, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
              rintro _ m5 ⟨rfl, hm5⟩; rw [hm5]; constructor
              · intro hValT
                have h17' : 17 ≤ lineBs.length := h17
                have hlenLine' : lineS.len.toNat = lineBs.length := hlenLine
                have hlineLenLe' : lineBs.length ≤ eolN - pos.toNat := hlineLenLe
                dsimp only [lineBs, eolN] at h17 hD hValT
                simp only [h17, hD, hValT, decide_true, Bool.and_self, ↓reduceIte] at hqp
                have hloNat : (pos + 11#64).toNat = pos.toNat + 11 := by
                  rw [BitVec.toNat_add]; simp; omega
                have hllNat : (lineS.len - 16#64).toNat = lineBs.length - 16 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
                refine ⟨fun v m' => v = pemNextResultToVal
                    (pemScanEndSpec bs (pos.toNat + 11) (lineBs.length - 16) nextN
                      (bs.length - nextN + 1) nextN) ∧ m' = m,
                  fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
                · refine ⟨bs, R, hs, by rw [hloNat, hllNat]; omega,
                    by rw [hnextNat]; exact hnextB.2, ?_, rfl⟩
                  dsimp only [nextN, eolN] at hnextNat ⊢
                  simp only [hloNat, hllNat, hnextNat]
                · rintro _ m6 ⟨rfl, hm6⟩; rw [hm6]
                  change Q _ m; simpa [lineBs, nextN, eolN] using hqp
              · intro hValF
                dsimp only [lineBs, eolN] at h17 hD hValF
                simp only [h17, hD, hValF, decide_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte] at hqp; exact hqp
          · intro hNotBeg
            dsimp only [lineBs, eolN] at hNotBeg
            simp only [hNotBeg, Bool.false_eq_true, ↓reduceIte] at hqp
            rw [pemScanBeginSpec_fuel_irrel bs
              (bs.length - pos.toNat) (bs.length - nextN + 1) nextN (by omega) (by omega)] at hqp
            exact ih (BitVec.ofNat 64 nextN) (by rw [hnextNat]; omega) (by rw [hnextNat]; omega)
              (by simpa [hnextNat, nextN, eolN] using hqp)
        · have hult : pos.ult s.len = false := by simpa [BitVec.ult] using hlt
          refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
          dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
          unfold pemScanBeginSpec at hqp
          simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
  exact hinv bs.length 0#64 (Nat.zero_le _) (by simp) (by simpa [pemNextSpanSpec] using hQ)

private theorem b64Val_ofBitVec_eq (b : BitVec 8) :
    (b64ValSpec (UInt8.ofBitVec b)).toBitVec =
      (if ((0x41#8).ule b && b.ule 0x5A#8) then b - 0x41#8
       else if ((0x61#8).ule b && b.ule 0x7A#8) then (b - 0x61#8) + 26#8
       else if ((0x30#8).ule b && b.ule 0x39#8) then (b - 0x30#8) + 52#8
       else if b == 0x2B#8 then 62#8
       else if b == 0x2F#8 then 63#8
       else if b == 0x3D#8 then 64#8
       else if isAsciiWs (UInt8.ofBitVec b) then 65#8
       else 255#8) := by
  revert b; decide

private theorem pemB64ValBody_wp :
    ∀ args m Q A, pemB64ValSpecFn args m Q A → Func.wpBody pemB64ValBody args m Q A := by
  rintro ⟨b, ⟨⟩⟩ m Q A hQ
  dsimp only [pemB64ValSpecFn] at hQ; rw [b64Val_ofBitVec_eq] at hQ
  unfold Func.wpBody pemB64ValBody Expr.and_; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  have bA : ∀ (c1 c2 : Bool) (P1 P2 : Prop), ((c1 && c2) = true → P1) → ((c1 && c2) = false → P2) →
      (c1 = true → (c2 = true → P1) ∧ (c2 = false → P2)) ∧
      (c1 = false → (false = true → P1) ∧ (false = false → P2)) := by
    intro c1 c2 _ _ _ _; cases c1 <;> cases c2 <;> simp_all
  refine bA _ _ _ _ (fun h => by simpa [h] using hQ) (fun h => ?_)
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  refine bA _ _ _ _ (fun h => by simpa [h] using hQ) (fun h => ?_)
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  refine bA _ _ _ _ (fun h => by simpa [h] using hQ) (fun h => ?_)
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  refine ⟨fun h => by simpa [h] using hQ, fun h => ?_⟩
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  refine ⟨fun h => by simpa [h] using hQ, fun h => ?_⟩
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  refine ⟨fun h => by simpa [h] using hQ, fun h => ?_⟩
  simp only [h, Bool.false_eq_true, ↓reduceIte] at hQ
  exact isAsciiWsExpr_wp b m ⟨fun h => by simpa [h] using hQ, fun h => by simpa [h] using hQ⟩

private theorem pemNextNonWsBody_wp :
    ∀ args m Q A, pemNextNonWsSpecFn args m Q A → Func.wpBody pemNextNonWsBody args m Q A := by
  rintro ⟨s, off, ⟨⟩⟩ m Q A ⟨bs, R, hs, hoffLe, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemNextNonWsBody; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (_ : i.toNat + d = bs.length),
      Q (BitVec.ofNat 64 (nextNonWsSpec.go bs d i.toNat)) m → Inv i m := by
    intro d; induction d with
    | zero =>
        intro i hid hqd; apply hclosed; simp only [List.length_nil, Nat.sub_self, unwind]
        have hult : i.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
        simpa [nextNonWsSpec.go, hiBv] using hqd
    | succ d ih =>
        intro i hid hqd; apply hclosed; simp only [List.length_nil, Nat.sub_self, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, isAsciiWsExpr_wp _ m ⟨fun hws => ?_, fun hnws => ?_⟩⟩
        · have hi' : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          unfold nextNonWsSpec.go at hqd
          simp only [show i.toNat < bs.length by omega, ↓reduceDIte, hws, ↓reduceIte] at hqd
          exact ih (i + 1#64) (by omega) (by simpa [hi'] using hqd)
        · have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
          unfold nextNonWsSpec.go at hqd
          simp only [show i.toNat < bs.length by omega, ↓reduceDIte, hnws,
            Bool.false_eq_true, ↓reduceIte, hiBv] at hqd; exact hqd
  exact hinv (bs.length - off.toNat) off (by omega) (by simpa [nextNonWsSpec] using hQ)

private theorem filter_drop_nextNonWs (bs : List UInt8) :
    ∀ (d pos : Nat), pos + d = bs.length →
      pos ≤ nextNonWsSpec.go bs d pos ∧ nextNonWsSpec.go bs d pos ≤ bs.length ∧
      (bs.drop pos).filter (fun b => !isAsciiWs b) =
        if h : nextNonWsSpec.go bs d pos < bs.length then
          bs[nextNonWsSpec.go bs d pos] ::
            (bs.drop (nextNonWsSpec.go bs d pos + 1)).filter (fun b => !isAsciiWs b)
        else [] := by
  intro d; induction d with
  | zero =>
      intro pos hpd; unfold nextNonWsSpec.go
      exact ⟨Nat.le_refl _, by omega, by
        simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ pos), show ¬ pos < bs.length by omega]⟩
  | succ d ih =>
      intro pos hpd; have hlt : pos < bs.length := by omega
      unfold nextNonWsSpec.go; simp only [hlt, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hlt, List.filter_cons]
      by_cases hws : isAsciiWs bs[pos] = true
      · simp only [hws, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2, h3⟩ := ih (pos + 1) (by omega); exact ⟨by omega, h2, h3⟩
      · have hwsF : isAsciiWs bs[pos] = false := bool_eq_false_of_imp _ hws
        simp only [hwsF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
        exact ⟨Nat.le_refl _, by omega, trivial⟩

private theorem nextNonWs_filter (bs : List UInt8) (pos : Nat) (hpos : pos ≤ bs.length) :
    pos ≤ nextNonWsSpec bs pos ∧ nextNonWsSpec bs pos ≤ bs.length ∧
    (bs.drop pos).filter (fun b => !isAsciiWs b) =
      if h : nextNonWsSpec bs pos < bs.length then
        bs[nextNonWsSpec bs pos] ::
          (bs.drop (nextNonWsSpec bs pos + 1)).filter (fun b => !isAsciiWs b)
      else [] :=
  filter_drop_nextNonWs bs (bs.length - pos) pos (by omega)

private theorem list_set_append_drop (acc ds : List UInt8) (b : UInt8)
    (hlt : acc.length < ds.length) :
    (acc.reverse ++ ds.drop acc.length).set acc.length b =
      (b :: acc).reverse ++ ds.drop (acc.length + 1) := by
  rw [List.set_append]; simp only [List.length_reverse, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
    List.drop_eq_getElem_cons hlt, List.set_cons_zero, List.reverse_cons, List.append_assoc,
    List.singleton_append]

private theorem pemB64StoreStep {body dst : SliceVal} {bs ds : List UInt8}
    {Rb Rd : Mem 64 → Prop}
    (hdisj : ∀ (i : Nat) (b : UInt8) (m' : Mem 64) (ds' : List UInt8),
      i < ds'.length → sliceBytes body bs Rb m' → sliceBytes dst ds' Rd m' →
      ∀ p : NonNullPtr, dst.data = some p →
        sliceBytes body bs Rb
          (LeanQbe.T.storeMem m' LeanQbe.T.i8 (p.addr + BitVec.ofNat 64 i) b.toBitVec))
    {idx : BitVec 64} {acc : List UInt8} (b : UInt8) {mc : Mem 64}
    (hidxEq : idx.toNat = acc.length) (hltD : acc.length < ds.length)
    (hbm : sliceBytes body bs Rb mc)
    (hdm : sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc) :
    ∃ pd, dst.data = some pd ∧
      storeOkHare mc .u8 (pd.addr + BitVec.ofNat 64 (idx.toNat * HareTy.u8.stride)) b.toBitVec ∧
      let mnext := storeMemHare mc .u8
        (pd.addr + BitVec.ofNat 64 (idx.toNat * HareTy.u8.stride)) b.toBitVec
      sliceBytes body bs Rb mnext ∧
      sliceBytes dst ((b :: acc).reverse ++ ds.drop (acc.length + 1)) Rd mnext := by
  have hlenD : dst.len.toNat = ds.length := by have := hdm.1; simp at this; omega
  obtain ⟨pd, hpd, hok, hdm'⟩ := sliceBytes_store (i := idx) b.toBitVec hdm (by omega)
  have hmul : idx.toNat * HareTy.u8.stride = idx.toNat := Nat.mul_one _
  have hbm' : sliceBytes body bs Rb
      (storeMemHare mc .u8 (pd.addr + BitVec.ofNat 64 (idx.toNat * HareTy.u8.stride))
        b.toBitVec) := by
    change sliceBytes body bs Rb
      (LeanQbe.T.storeMem mc LeanQbe.T.i8
        (pd.addr + BitVec.ofNat 64 (idx.toNat * HareTy.u8.stride)) b.toBitVec)
    rw [hmul]; exact hdisj idx.toNat b mc _ (by simp; omega) hbm hdm pd hpd
  refine ⟨pd, hpd, hok, hbm', ?_⟩
  simpa [hidxEq, ui8_ofBitVec_toBitVec, list_set_append_drop acc ds b hltD] using hdm'

private theorem pemB64ReadChar_wp {body : SliceVal} {bs : List UInt8} {Rb : Mem 64 → Prop}
    {mc : Mem 64} {Inv : Post (.tuple [.size, .size])} {Q : Post PemB64ResTy} {A : AbortPost}
    {pos : BitVec 64} {onEnd : Expr Val Label FnSpec PemB64ResTy (.tuple [.size, .size])}
    {onChar : Val .size → Val .u8 → Expr Val Label FnSpec PemB64ResTy (.tuple [.size, .size])}
    (hbc : sliceBytes body bs Rb mc) (hpos : pos.toNat ≤ bs.length)
    (hEnd : nextNonWsSpec bs pos.toNat ≥ bs.length → Expr.Wp [] Inv Q A onEnd mc)
    (hChar : ∀ (hlt : nextNonWsSpec bs pos.toNat < bs.length),
      Expr.Wp [] Inv Q A (onChar (BitVec.ofNat 64 (nextNonWsSpec bs pos.toNat))
        (b64ValSpec (bs[nextNonWsSpec bs pos.toNat]'hlt)).toBitVec) mc) :
    Expr.Wp [] Inv Q A
      (.let_ (call2 pemNextNonWsSpecFn (.var body) (.var pos)) fun ik =>
       ifₕ (.var ik ==ₕ .var body.len) thenₕ onEnd
       elseₕ .let_ (call1 pemB64ValSpecFn (.sliceIndex (.var body) (.var ik))) fun ck =>
         onChar ik ck) mc := by
  have hlenB := hbc.1; have hboundB : bs.length < 2 ^ 64 := sliceBytes_len_lt hbc
  let iN := nextNonWsSpec bs pos.toNat
  have ⟨_, hiLe, _⟩ := nextNonWs_filter bs pos.toNat hpos
  have hiNat : (BitVec.ofNat 64 iN).toNat = iN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits]
  refine ⟨fun v m' => v = BitVec.ofNat 64 iN ∧ m' = mc, fun _ _ => False,
    ⟨bs, Rb, hbc, hpos, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m1 ⟨rfl, hm1⟩; rw [hm1]
  by_cases hE : iN ≥ bs.length
  · have hiEq : BitVec.ofNat 64 iN = body.len :=
      BitVec.eq_of_toNat_eq (by rw [hiNat, hlenB]; omega)
    exact ⟨fun _ => hEnd hE, fun h => absurd hiEq (by simpa using h)⟩
  · have hiLt : iN < bs.length := by omega
    have hiNe : BitVec.ofNat 64 iN ≠ body.len := fun he => by
      have := congrArg BitVec.toNat he; rw [hiNat, hlenB] at this; omega
    refine ⟨fun h => absurd (by simpa using h) hiNe, fun _ => ?_⟩
    have hiLtS : (BitVec.ofNat 64 iN).toNat < body.len.toNat := by omega
    simp only [hiLtS, ↓reduceIte]
    obtain ⟨p, hp, hload⟩ := sliceBytes_load hbc hiLtS
    refine ⟨p, _, hp, hload,
      fun v m' => v = (b64ValSpec (bs[iN]'hiLt)).toBitVec ∧ m' = mc, fun _ _ => False,
      ⟨by simp [hiNat], rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro _ m2 ⟨rfl, hm2⟩; rw [hm2]; exact hChar hiLt

private theorem pemB64ReadNext_wp {body : Val (.slice .u8)} {bs : List UInt8} {Rb : Mem 64 → Prop}
    {mc : Mem 64} {Inv : Post (.tuple [.size, .size])} {Q : Post PemB64ResTy} {A : AbortPost}
    {prev : Val .size} (nextN : Nat) (hnext : (prev + 1#64).toNat = nextN)
    {onEnd : Expr Val Label FnSpec PemB64ResTy (.tuple [.size, .size])}
    {onChar : Val .size → Val .u8 → Expr Val Label FnSpec PemB64ResTy (.tuple [.size, .size])}
    (hbc : sliceBytes body bs Rb mc) (hpos : nextN ≤ bs.length)
    (hEnd : nextNonWsSpec bs nextN ≥ bs.length → Expr.Wp [] Inv Q A onEnd mc)
    (hChar : ∀ (hlt : nextNonWsSpec bs nextN < bs.length),
      Expr.Wp [] Inv Q A (onChar (BitVec.ofNat 64 (nextNonWsSpec bs nextN))
        (b64ValSpec (bs[nextNonWsSpec bs nextN]'hlt)).toBitVec) mc) :
    Expr.Wp [] Inv Q A
      (.let_ (call2 pemNextNonWsSpecFn (.var body) (.var prev +ₕ size 1#64)) fun ik =>
       ifₕ (.var ik ==ₕ .var body.len) thenₕ onEnd
       elseₕ .let_ (call1 pemB64ValSpecFn (.sliceIndex (.var body) (.var ik))) fun ck =>
         onChar ik ck) mc := by
  have h := pemB64ReadChar_wp (pos := prev + 1#64) hbc (by rw [hnext]; exact hpos)
    (fun h => hEnd (by rwa [← hnext]))
    (fun hlt => by
      have hlt' : nextNonWsSpec bs nextN < bs.length := by rwa [← hnext]
      simpa only [hnext] using hChar hlt')
  simpa only [Expr.Wp, ExprList.Wp, BinOp.wp] using h

private theorem pemB64Pad_wp {body dst : Val (.slice .u8)} {bs ds acc : List UInt8}
    {Rb : Mem 64 → Prop} {mc : Mem 64} {Inv : Post (.tuple [.size, .size])}
    {Q : Post PemB64ResTy} {A : AbortPost} {i3 : Val .size} {i3N : Nat}
    {out : Val .size} (ck mask : UInt8) (need : Nat) (hneed64 : need < 2 ^ 64)
    {onStore : Expr Val Label FnSpec PemB64ResTy (.tuple [.size, .size])}
    (hbc : sliceBytes body bs Rb mc) (hi3p1 : (i3 + 1#64).toNat = i3N + 1)
    (hi3Le : i3N + 1 ≤ bs.length) (hremD : (dst.len - out).toNat = ds.length - acc.length)
    (hInv : ((ck &&& mask) != 0 || nextNonWsSpec bs (i3N + 1) < bs.length) = true →
      Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall]) (.there .here) ()) mc)
    (hSmall : (ck &&& mask) = 0 → ¬ nextNonWsSpec bs (i3N + 1) < bs.length →
      ds.length - acc.length < need →
      Q (ValTagged.inj (ts := [.size, errPemInvalid, errPemDstSmall])
        (.there (.there .here)) ()) mc)
    (hOk : (ck &&& mask) = 0 → ¬ nextNonWsSpec bs (i3N + 1) < bs.length →
      need ≤ ds.length - acc.length → Expr.Wp [] Inv Q A onStore mc) :
    Expr.Wp [] Inv Q A
      (ifₕ (bitAnd (.var ck.toBitVec) (u8 mask.toBitVec) !=ₕ u8 0#8) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (call2 pemNextNonWsSpecFn (.var body) (.var i3 +ₕ size 1#64) <ₕ
           .var body.len) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (.var dst.len -ₕ .var out <ₕ size (BitVec.ofNat 64 need)) thenₕ b64BrkSmall (0, Q)
       elseₕ onStore) mc := by
  have hlenB := hbc.1; have hboundB : bs.length < 2 ^ 64 := sliceBytes_len_lt hbc
  have hmaskEq : ((ck.toBitVec &&& mask.toBitVec) != 0#8) = ((ck &&& mask) != 0) :=
    Bool.eq_iff_iff.mpr <| by
      simp only [bne_iff_ne, ne_eq]
      exact ⟨fun h he => h (congrArg UInt8.toBitVec he), fun h he => h (UInt8.toBitVec_inj.mp he)⟩
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
  rw [Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]; rw [hmaskEq]
  by_cases hpad : (ck &&& mask) = 0
  · have hpadF : ((ck &&& mask) != 0) = false := by simp [hpad]
    refine ⟨fun h => absurd h (by simp [hpadF]), fun _ => ?_⟩
    let i4N := nextNonWsSpec bs (i3N + 1)
    have ⟨_, h4b, _⟩ := nextNonWs_filter bs (i3N + 1) hi3Le
    have hi4Nat : (BitVec.ofNat 64 i4N).toNat = i4N := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [ExprList.Wp]
    rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
    refine ⟨fun v m' => v = BitVec.ofNat 64 i4N ∧ m' = mc, fun _ _ => False,
      ⟨bs, Rb, hbc, by omega, by rw [hi3p1], rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro _ m9 ⟨rfl, hm9⟩; rw [hm9]
    by_cases htr : i4N < bs.length
    · have htrT : (BitVec.ofNat 64 i4N).ult body.len = true := by simp [BitVec.ult, hi4Nat]; omega
      refine ⟨fun _ => ?_, fun h => absurd h (by simp [htrT])⟩
      dsimp only [b64BrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
        unwind]
      dsimp only [i4N] at htr; exact hInv (by simp [htr])
    · have htrF : (BitVec.ofNat 64 i4N).ult body.len = false := by simp [BitVec.ult, hi4Nat]; omega
      refine ⟨fun h => absurd h (by simp [htrF]), fun _ => ?_⟩
      rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp]
      rw [Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
      refine ⟨fun hsm => ?_, fun hnsm => ?_⟩
      · have : (dst.len - out).toNat < (BitVec.ofNat 64 need).toNat := by
          simpa [BitVec.ult, IntTy.width] using hsm
        have : (BitVec.ofNat 64 need).toNat ≤ need := Nat.mod_le _ _
        dsimp only [b64BrkSmall, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
          unwind]
        exact hSmall hpad htr (by omega)
      · have : ¬ (dst.len - out).toNat < (BitVec.ofNat 64 need).toNat := by
          simpa [BitVec.ult, IntTy.width] using hnsm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed64] at this; exact hOk hpad htr (by omega)
  · have hpadT : ((ck &&& mask) != 0) = true := by simp [hpad]
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [hpadT])⟩
    dsimp only [b64BrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
    exact hInv (by simp [hpadT])

private theorem pemB64DecodeBody_wp :
    ∀ args m Q A, pemB64DecodeSpecFn args m Q A →
      Func.wpBody (pemB64DecodeBody pemB64ValSpecFn pemNextNonWsSpecFn) args m Q A := by
  rintro ⟨body, dst, ⟨⟩⟩ m Q A ⟨bs, ds, Rb, Rd, hbody0, hdst0, hdisj, hQ⟩
  have hlenB := hbody0.1; have hlenD := hdst0.1
  have hboundB : bs.length < 2 ^ 64 := sliceBytes_len_lt hbody0
  have hboundD : ds.length < 2 ^ 64 := sliceBytes_len_lt hdst0
  have hge64 : ∀ u : UInt8, (64#8).ule u.toBitVec = decide (u ≥ 64) := by
    intro ⟨u⟩; revert u; decide
  have hlt64 : ∀ u : UInt8, u.toBitVec.ult 64#8 = decide (u < 64) := by
    intro ⟨u⟩; revert u; decide
  have heq64 : ∀ u : UInt8, (u.toBitVec == 64#8) = (u == 64) := by
    intro ⟨u⟩; revert u; decide
  have hBvAdd : ∀ (x : BitVec 64) (a c : Nat), x.toNat = a → a + c < 2 ^ 64 →
      (x + BitVec.ofNat 64 c).toNat = a + c := fun x a c hx hb => by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega
  have hBvNat : ∀ (n : Nat), n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold Func.wpBody pemB64DecodeBody
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp,
    ExprList.Wp, Expr.Wp, ExprList.Wp, Expr.Wp, ExprList.Wp]; dsimp only [ValTuple.ofTup]
  intro Inv hclosed
  have hOnEnd : ∀ (pos out : BitVec 64) (acc : List UInt8) (mc : Mem 64),
      pos.toNat ≤ bs.length → nextNonWsSpec bs pos.toNat ≥ bs.length →
      out.toNat = acc.length → acc.length ≤ ds.length →
      sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc →
      (match b64DecodeClean ((bs.drop pos.toNat).filter fun b => !isAsciiWs b) with
       | .invalid => pemB64DecodeSpec bs = .invalid
       | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail)) →
      Expr.Wp [] Inv Q A (Expr.break_ (0, Q) (.mkTagged .here (.var out))) mc := by
    intro pos out acc mc hposLe hE houtEq haccLe hdc hrel
    dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
    have ⟨_, _, h0f⟩ := nextNonWs_filter bs pos.toNat hposLe
    simp only [show ¬ nextNonWsSpec bs pos.toNat < bs.length by omega, ↓reduceDIte] at h0f
    rw [h0f] at hrel; dsimp only [b64DecodeClean] at hrel; rw [hrel] at hQ
    simp only [List.append_nil, List.length_reverse, haccLe, ↓reduceIte] at hQ
    rw [show out = BitVec.ofNat 64 acc.length from
      BitVec.eq_of_toNat_eq (by rw [hBvNat _ (by omega), houtEq])]
    exact hQ mc hdc
  have hinv : ∀ d (pos out : BitVec 64) (acc : List UInt8) (mc : Mem 64),
      pos.toNat ≤ bs.length → bs.length - pos.toNat ≤ d →
      out.toNat = acc.length → acc.length ≤ pos.toNat → acc.length ≤ ds.length →
      sliceBytes body bs Rb mc →
      sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc →
      (match b64DecodeClean ((bs.drop pos.toNat).filter fun b => !isAsciiWs b) with
       | .invalid => pemB64DecodeSpec bs = .invalid
       | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail)) →
      Inv (pos, out, ()) mc := by
    intro d; induction d with
    | zero =>
        intro pos out acc mc hposLe hd houtEq _ haccLe hbc hdc hrel; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
        simp only [vt_get_here, vt_get_there]
        exact pemB64ReadChar_wp hbc hposLe
          (fun hE => hOnEnd pos out acc mc hposLe hE houtEq haccLe hdc hrel)
          (fun hlt => by have ⟨h0a, _, _⟩ := nextNonWs_filter bs pos.toNat hposLe; omega)
    | succ d ih =>
        intro pos out acc mc hposLe hd houtEq haccPos haccLe hbc hdc hrel; apply hclosed
        rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
        simp only [vt_get_here, vt_get_there]
        have ⟨h0a, _, h0f⟩ := nextNonWs_filter bs pos.toNat hposLe
        refine pemB64ReadChar_wp hbc hposLe
          (fun hE0 => hOnEnd pos out acc mc hposLe hE0 houtEq haccLe hdc hrel) (fun hi0Lt => ?_)
        let i0N := nextNonWsSpec bs pos.toNat
        have hi0p1 := hBvAdd (BitVec.ofNat 64 i0N) i0N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi0Lt, ↓reduceDIte] at h0f
        have hInvBrk : ∀ (t : PemB64Result), t = .invalid →
            (match t with
             | .invalid => pemB64DecodeSpec bs = .invalid
             | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail)) →
            Expr.Wp [] Inv Q A (b64BrkInv (0, Q)) mc := fun _ ht hr => by
          rw [ht] at hr; dsimp only at hr; rw [hr] at hQ
          dsimp only [b64BrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
            unwind]
          exact (hQ mc _ hdc).1
        have ⟨h1a, _, h1f⟩ := nextNonWs_filter bs (i0N + 1) (by omega)
        refine pemB64ReadNext_wp (i0N + 1) hi0p1 hbc (by omega) (fun hE1 =>
          hInvBrk _ (by simp only [show ¬ nextNonWsSpec bs (i0N + 1) < bs.length by omega,
            ↓reduceDIte] at h1f; rw [h0f, h1f]; rfl) hrel) (fun hi1Lt => ?_)
        let i1N := nextNonWsSpec bs (i0N + 1)
        have hi1p1 := hBvAdd (BitVec.ofNat 64 i1N) i1N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi1Lt, ↓reduceDIte] at h1f
        have ⟨h2a, _, h2f⟩ := nextNonWs_filter bs (i1N + 1) (by omega)
        refine pemB64ReadNext_wp (i1N + 1) hi1p1 hbc (by omega) (fun hE2 =>
          hInvBrk _ (by simp only [show ¬ nextNonWsSpec bs (i1N + 1) < bs.length by omega,
            ↓reduceDIte] at h2f; rw [h0f, h1f, h2f]; rfl) hrel) (fun hi2Lt => ?_)
        let i2N := nextNonWsSpec bs (i1N + 1)
        have hi2p1 := hBvAdd (BitVec.ofNat 64 i2N) i2N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi2Lt, ↓reduceDIte] at h2f
        have ⟨h3a, _, h3f⟩ := nextNonWs_filter bs (i2N + 1) (by omega)
        refine pemB64ReadNext_wp (i2N + 1) hi2p1 hbc (by omega) (fun hE3 =>
          hInvBrk _ (by simp only [show ¬ nextNonWsSpec bs (i2N + 1) < bs.length by omega,
            ↓reduceDIte] at h3f; rw [h0f, h1f, h2f, h3f]; rfl) hrel) (fun hi3Lt => ?_)
        let i3N := nextNonWsSpec bs (i2N + 1)
        have hi3p1 := hBvAdd (BitVec.ofNat 64 i3N) i3N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi3Lt, ↓reduceDIte] at h3f
        let c0 := b64ValSpec (bs[i0N]'hi0Lt); let c1 := b64ValSpec (bs[i1N]'hi1Lt)
        let c2 := b64ValSpec (bs[i2N]'hi2Lt); let c3 := b64ValSpec (bs[i3N]'hi3Lt)
        let restFilt := (bs.drop (i3N + 1)).filter fun b => !isAsciiWs b
        rw [h0f, h1f, h2f, h3f] at hrel; unfold b64DecodeClean at hrel; dsimp only at hrel
        have hfc0 : b64ValSpec (bs[nextNonWsSpec bs pos.toNat]'hi0Lt) = c0 := rfl
        have hfc1 : b64ValSpec (bs[nextNonWsSpec bs (i0N + 1)]'hi1Lt) = c1 := rfl
        have hfc2 : b64ValSpec (bs[nextNonWsSpec bs (i1N + 1)]'hi2Lt) = c2 := rfl
        have hfc3 : b64ValSpec (bs[nextNonWsSpec bs (i2N + 1)]'hi3Lt) = c3 := rfl
        have hfrf : ((bs.drop (nextNonWsSpec bs (i2N + 1) + 1)).filter
            fun b => !isAsciiWs b) = restFilt := rfl
        rw [hfc0, hfc1, hfc2, hfc3, hfrf] at hrel
        have hremD : (dst.len - out).toNat = ds.length - acc.length := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hlenD, houtEq]
        refine ifOr_wp (b1 := decide (c0 ≥ 64)) (b2 := decide (c1 ≥ 64))
          (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hge64 c0])
          (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hge64 c1])
          (fun h01T => hInvBrk _ (by simp [h01T]) hrel) (fun h01F => ?_)
        simp only [h01F, Bool.false_eq_true, ↓reduceIte] at hrel
        refine ifAnd_wp (b1 := decide (c2 < 64)) (b2 := decide (c3 < 64))
          (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hlt64 c2])
          (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hlt64 c3])
          (fun h23T => ?_) (fun h23F => ?_)
        · simp only [h23T, ↓reduceIte] at hrel
          let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4)
          let o1 : UInt8 := (c1 <<< 4) ||| (c2 >>> 2); let o2 : UInt8 := (c2 <<< 6) ||| c3
          dsimp only [b64BrkSmall, Expr.Wp, ExprList.Wp, Expr.seq, BinOp.wp, HareCmp.evalBits,
            Expr.mkTagged, CastOp.wp, ValTuple.ofTup, shlWp, shrWp, evalShlExact, evalShrExact,
            IntTy.isSigned, IntTy.width, List.length_nil, Nat.sub_self, unwind]
          refine ⟨fun hsm => ?_, fun hnsm => ?_⟩
          · have : (dst.len - out).toNat < 3 := by simpa [BitVec.ult] using hsm
            cases htr : b64DecodeClean restFilt with
            | invalid =>
                rw [htr] at hrel; dsimp only at hrel; rw [hrel] at hQ
                exact (hQ mc _ hdc).2 (by omega)
            | ok tail =>
                rw [htr] at hrel; dsimp only at hrel; rw [hrel] at hQ
                have hnl : ¬ (acc.reverse ++ ((c0 <<< 2) ||| (c1 >>> 4)) ::
                    ((c1 <<< 4) ||| (c2 >>> 2)) :: ((c2 <<< 6) ||| c3) :: tail).length ≤
                    ds.length := by simp; omega
                simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc
          · have : ¬ (dst.len - out).toNat < 3 := by simpa [BitVec.ult] using hnsm
            intro r1 h1 r2 h2 r3 h3 r4 h4 r5 h5
            rw [h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide)]
            have ho1 := hBvAdd out acc.length 1 houtEq (by omega)
            have ho2 := hBvAdd out acc.length 2 houtEq (by omega)
            have ho3 := hBvAdd out acc.length 3 houtEq (by omega)
            obtain ⟨pd0, hpd0, hok0, hbm1, hdm1⟩ :=
              pemB64StoreStep hdisj (idx := out) o0 houtEq (by omega) hbc hdc
            obtain ⟨pd1, hpd1, hok1, hbm2, hdm2⟩ :=
              pemB64StoreStep hdisj (idx := out + 1#64) o1 (by simpa using ho1)
                (by simp; omega) hbm1 hdm1
            obtain ⟨pd2, hpd2, hok2, hbm3, hdm3⟩ :=
              pemB64StoreStep hdisj (idx := out + 2#64) o2 (by simpa using ho2)
                (by simp; omega) hbm2 hdm2
            simp only [show out.toNat < dst.len.toNat by omega,
              show (out + 1#64).toNat < dst.len.toNat by omega,
              show (out + 2#64).toNat < dst.len.toNat by omega, ↓reduceIte]
            refine ⟨pd0, hpd0, hok0, pd1, hpd1, hok1, pd2, hpd2, hok2,
              ih (BitVec.ofNat 64 i3N + 1#64) (out + 3#64) (o2 :: o1 :: o0 :: acc) _
                (by omega) (by omega) (by simpa using ho3) (by rw [hi3p1]; simp; omega)
                (by simp; omega) hbm3 hdm3 ?_⟩
            rw [hi3p1]
            cases htr : b64DecodeClean restFilt with
            | invalid => rw [htr] at hrel; exact hrel
            | ok tail =>
                rw [htr] at hrel; dsimp only at hrel ⊢; simpa [List.append_assoc] using hrel
        · simp only [h23F, Bool.false_eq_true, ↓reduceIte] at hrel
          have ⟨_, _, h4f⟩ := nextNonWs_filter bs (i3N + 1) (by omega)
          have hrestEmpty : (!restFilt.isEmpty) =
              decide (nextNonWsSpec bs (i3N + 1) < bs.length) := by
            dsimp only [restFilt]; rw [h4f]
            by_cases h4 : nextNonWsSpec bs (i3N + 1) < bs.length <;> simp [h4]
          refine ifAnd_wp (b1 := decide (c2 < 64)) (b2 := (c3 == 64))
            (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [hlt64 c2])
            (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [heq64 c3])
            (fun h2pT => ?_) (fun h2pF => ?_)
          · simp only [h2pT, ↓reduceIte, hrestEmpty] at hrel
            let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4); let o1 : UInt8 := (c1 <<< 4) ||| (c2 >>> 2)
            refine pemB64Pad_wp c2 0x03 2 (by decide) hbc hi3p1 (by omega) hremD
              (fun hb => by
                simp only [hb, ↓reduceIte] at hrel; rw [hrel] at hQ; exact (hQ mc _ hdc).1)
              (fun hpad htr hsm => by
                simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte] at hrel; rw [hrel] at hQ
                have hnl : ¬ (acc.reverse ++
                    [(c0 <<< 2) ||| (c1 >>> 4), (c1 <<< 4) ||| (c2 >>> 2)]).length ≤
                    ds.length := by simp; omega
                simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc)
              (fun hpad htr hge => ?_)
            simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte] at hrel; rw [hrel] at hQ
            have hle2 : (acc.reverse ++
                [(c0 <<< 2) ||| (c1 >>> 4), (c1 <<< 4) ||| (c2 >>> 2)]).length ≤
                ds.length := by simp; omega
            simp only [hle2, ↓reduceIte] at hQ
            dsimp only [Expr.Wp, Expr.seq, BinOp.wp, Expr.mkTagged, CastOp.wp, shlWp, shrWp,
              evalShlExact, evalShrExact, IntTy.isSigned, IntTy.width, List.length_nil,
              Nat.sub_self, unwind]
            intro r1 h1 r2 h2 r3 h3 r4 h4
            rw [h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide)]
            have ho1 := hBvAdd out acc.length 1 houtEq (by omega)
            obtain ⟨pd0, hpd0, hok0, hbm1, hdm1⟩ :=
              pemB64StoreStep hdisj (idx := out) o0 houtEq (by omega) hbc hdc
            obtain ⟨pd1, hpd1, hok1, _, hdm2⟩ :=
              pemB64StoreStep hdisj (idx := out + 1#64) o1 (by simpa using ho1)
                (by simp; omega) hbm1 hdm1
            simp only [show out.toNat < dst.len.toNat by omega,
              show (out + 1#64).toNat < dst.len.toNat by omega, ↓reduceIte]
            refine ⟨pd0, hpd0, hok0, pd1, hpd1, hok1, ?_⟩
            rw [show out + 2#64 = BitVec.ofNat 64 (acc.reverse ++ [o0, o1]).length from
              BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, houtEq, BitVec.toNat_ofNat]; simp)]
            exact hQ _ (by simpa [List.append_assoc, o0, o1, Nat.add_assoc] using hdm2)
          · simp only [h2pF, Bool.false_eq_true, ↓reduceIte] at hrel
            refine ifAnd_wp (b1 := (c2 == 64)) (b2 := (c3 == 64))
              (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [heq64 c2])
              (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [heq64 c3])
              (fun h1pT => ?_) (fun h1pF => hInvBrk _ (by simp [h1pF]) hrel)
            simp only [h1pT, ↓reduceIte, hrestEmpty] at hrel
            let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4)
            refine pemB64Pad_wp c1 0x0F 1 (by decide) hbc hi3p1 (by omega) hremD
              (fun hb => by
                simp only [hb, ↓reduceIte] at hrel; rw [hrel] at hQ; exact (hQ mc _ hdc).1)
              (fun hpad htr hsm => by
                simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte] at hrel; rw [hrel] at hQ
                have hnl : ¬ (acc.reverse ++ [(c0 <<< 2) ||| (c1 >>> 4)]).length ≤
                    ds.length := by simp; omega
                simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc)
              (fun hpad htr hge => ?_)
            simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte] at hrel; rw [hrel] at hQ
            have hle1 : (acc.reverse ++ [(c0 <<< 2) ||| (c1 >>> 4)]).length ≤
                ds.length := by simp; omega
            simp only [hle1, ↓reduceIte] at hQ
            dsimp only [Expr.Wp, Expr.seq, BinOp.wp, Expr.mkTagged, CastOp.wp, shlWp, shrWp,
              evalShlExact, evalShrExact, IntTy.isSigned, IntTy.width, List.length_nil,
              Nat.sub_self, unwind]
            intro r1 h1 r2 h2; rw [h1 (by decide), h2 (by decide)]
            obtain ⟨pd0, hpd0, hok0, _, hdm1⟩ :=
              pemB64StoreStep hdisj (idx := out) o0 houtEq (by omega) hbc hdc
            simp only [show out.toNat < dst.len.toNat by omega, ↓reduceIte]
            refine ⟨pd0, hpd0, hok0, ?_⟩
            rw [show out + 1#64 = BitVec.ofNat 64 (acc.reverse ++ [o0]).length from
              BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, houtEq, BitVec.toNat_ofNat]; simp)]
            exact hQ _ (by simpa [List.append_assoc, o0] using hdm1)
  refine hinv bs.length 0#64 0#64 [] m (Nat.zero_le _) (by simp) (by simp) (Nat.zero_le _)
    (Nat.zero_le _) hbody0 (by simpa using hdst0) ?_
  dsimp only [BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero, List.reverse_nil, List.nil_append]
  cases h : b64DecodeClean (bs.filter fun b => !isAsciiWs b) <;> simp [pemB64DecodeSpec, h]

theorem pemMod_wp : pemMod.Wp pemSpecs := by
  unfold ClosedModule.Wp pemMod pemSpecs
  exact ⟨bytesEqualSpecFn, bytesEqualBody_wp,
    pemIsLabelCharSpecFn, pemIsLabelCharBody_wp,
    pemValidLabelSpecFn, pemValidLabelBody_wp,
    pemFindEolSpecFn, findEolBody_wp,
    pemStripCrSpecFn, pemStripCrBody_wp,
    pemHasDashes5SpecFn, pemHasDashes5Body_wp,
    pemHasPrefixSpecFn pemBeginPrefix, pemHasPrefixBody_wp pemBeginPrefix (by decide),
    pemHasPrefixSpecFn pemEndPrefix, pemHasPrefixBody_wp pemEndPrefix (by decide),
    pemScanEndSpecFn, pemScanEndBody_wp,
    pemNextSpanSpecFn, pemNextSpanBody_wp,
    pemB64ValSpecFn, pemB64ValBody_wp,
    pemNextNonWsSpecFn, pemNextNonWsBody_wp,
    pemB64DecodeSpecFn, pemB64DecodeBody_wp,
    trel_fnSpec_refl _⟩

/-- **Headline `ClosedModule.toT_ok` theorem for `Hare.Std.Pem` (`<= std3`, abort-free).** -/
theorem pemMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ pemTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        pemSpecs pemMod.exportSyms :=
  pemMod.toT_ok pemMod_wf pemMod_wp

end

end LeanQbe.T.Frontend.Hare.Std.Pem
