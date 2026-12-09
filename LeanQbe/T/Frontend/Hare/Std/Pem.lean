/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Pem.Spec
import LeanQbe.T.Logic.BitVec

/-!
# Verified Hare Standard Library: RFC 7468 `encoding::pem` (`Hare.Std.Pem`)

Verified Hare Core IR and weakest-precondition proofs (`A := False`) for RFC 7468 PEM framing
and strict RFC 4648 canonical Base64 payload decoding, compiled via `ClosedModule.toT_ok`
(`<= std3`, `0` sorry, `0` unsafe), re-exporting pure specifications and round-trip/canonicality
theorems from `LeanQbe.T.Frontend.Hare.Std.Pem.Spec`:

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

/-! ## 1. Hare Core Types & PHOAS Definitions (`pemMod`) -/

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

/-! ## 2. Exported Function Specifications (Total Abort-Freedom `A := False`) -/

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

/-! ## 3. Internal Helper Specs & Well-Formedness (`pemMod_wf`) -/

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

local macro "hare_mem" : tactic =>
  `(tactic| (
    (try dsimp only [Tup.zip])
    repeat first | exact .head _ | assumption | apply List.Mem.tail))

local macro "hare_wf_pem" : tactic =>
  `(tactic| (
    (try dsimp only [Expr.seq, Expr.and_, Expr.or_, Expr.mkTagged, Expr.break_, Expr.doneLit,
      pemBrkInv, b64BrkInv, b64BrkSmall])
    repeat
      first
      | exact isAsciiWsExpr_wf (by hare_mem)
      | exact checkBytesAtExpr_wf (by hare_mem) (by hare_mem) _ _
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
      | refine Expr.Wf.jump (by hare_mem) ?_
      | refine Expr.Wf.call (by hare_mem) ?_
      | refine Expr.Wf.var (by hare_mem)))

private theorem pemIsLabelCharBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.u8]) (xs₂ : Tup V₂ [.u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemIsLabelCharBody xs₁) (pemIsLabelCharBody xs₂) := by
  rcases xs₁ with ⟨b₁, ⟨⟩⟩; rcases xs₂ with ⟨b₂, ⟨⟩⟩
  unfold pemIsLabelCharBody; hare_wf_pem

private theorem pemValidLabelBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8] .bool} {f₂ : F₂ [.u8] .bool} (hf : ⟨([.u8], .bool), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemValidLabelBody f₁ xs₁) (pemValidLabelBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold pemValidLabelBody; hare_wf_pem

private theorem pemFindEolBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .size]) (xs₂ : Tup V₂ [.slice .u8, .size]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemFindEolBody xs₁) (pemFindEolBody xs₂) := by
  rcases xs₁ with ⟨s₁, o₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, o₂, ⟨⟩⟩
  unfold pemFindEolBody; hare_wf_pem

private theorem pemStripCrBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemStripCrBody xs₁) (pemStripCrBody xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold pemStripCrBody; hare_wf_pem

private theorem pemHasDashes5Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .size]) (xs₂ : Tup V₂ [.slice .u8, .size]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemHasDashes5Body xs₁) (pemHasDashes5Body xs₂) := by
  rcases xs₁ with ⟨s₁, o₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, o₂, ⟨⟩⟩
  unfold pemHasDashes5Body; hare_wf_pem

private theorem pemHasPrefixBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂} (pat : List UInt8)
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemHasPrefixBody pat xs₁) (pemHasPrefixBody pat xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold pemHasPrefixBody; hare_wf_pem

private theorem pemScanEndBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fEq₁ : F₁ [.slice .u8, .slice .u8] .bool} {fEq₂ : F₂ [.slice .u8, .slice .u8] .bool}
    (hfEq : ⟨([.slice .u8, .slice .u8], .bool), fEq₁, fEq₂⟩ ∈ Gf)
    {fEol₁ : F₁ [.slice .u8, .size] .size} {fEol₂ : F₂ [.slice .u8, .size] .size}
    (hfEol : ⟨([.slice .u8, .size], .size), fEol₁, fEol₂⟩ ∈ Gf)
    {fStrip₁ : F₁ [.slice .u8] (.slice .u8)} {fStrip₂ : F₂ [.slice .u8] (.slice .u8)}
    (hfStrip : ⟨([.slice .u8], .slice .u8), fStrip₁, fStrip₂⟩ ∈ Gf)
    {fDash₁ : F₁ [.slice .u8, .size] .bool} {fDash₂ : F₂ [.slice .u8, .size] .bool}
    (hfDash : ⟨([.slice .u8, .size], .bool), fDash₁, fDash₂⟩ ∈ Gf)
    {fPfx₁ : F₁ [.slice .u8] .bool} {fPfx₂ : F₂ [.slice .u8] .bool}
    (hfPfx : ⟨([.slice .u8], .bool), fPfx₁, fPfx₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8, .size, .size, .size])
    (xs₂ : Tup V₂ [.slice .u8, .size, .size, .size]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemScanEndBody fEq₁ fEol₁ fStrip₁ fDash₁ fPfx₁ xs₁)
      (pemScanEndBody fEq₂ fEol₂ fStrip₂ fDash₂ fPfx₂ xs₂) := by
  rcases xs₁ with ⟨s₁, lo₁, ll₁, bo₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, lo₂, ll₂, bo₂, ⟨⟩⟩
  unfold pemScanEndBody; hare_wf_pem

private theorem pemNextSpanBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fValid₁ : F₁ [.slice .u8] .bool} {fValid₂ : F₂ [.slice .u8] .bool}
    (hfValid : ⟨([.slice .u8], .bool), fValid₁, fValid₂⟩ ∈ Gf)
    {fEol₁ : F₁ [.slice .u8, .size] .size} {fEol₂ : F₂ [.slice .u8, .size] .size}
    (hfEol : ⟨([.slice .u8, .size], .size), fEol₁, fEol₂⟩ ∈ Gf)
    {fStrip₁ : F₁ [.slice .u8] (.slice .u8)} {fStrip₂ : F₂ [.slice .u8] (.slice .u8)}
    (hfStrip : ⟨([.slice .u8], .slice .u8), fStrip₁, fStrip₂⟩ ∈ Gf)
    {fDash₁ : F₁ [.slice .u8, .size] .bool} {fDash₂ : F₂ [.slice .u8, .size] .bool}
    (hfDash : ⟨([.slice .u8, .size], .bool), fDash₁, fDash₂⟩ ∈ Gf)
    {fPfx₁ : F₁ [.slice .u8] .bool} {fPfx₂ : F₂ [.slice .u8] .bool}
    (hfPfx : ⟨([.slice .u8], .bool), fPfx₁, fPfx₂⟩ ∈ Gf)
    {fScan₁ : F₁ [.slice .u8, .size, .size, .size] PemNextResTy}
    {fScan₂ : F₂ [.slice .u8, .size, .size, .size] PemNextResTy}
    (hfScan : ⟨([.slice .u8, .size, .size, .size], PemNextResTy), fScan₁, fScan₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemNextSpanBody fValid₁ fEol₁ fStrip₁ fDash₁ fPfx₁ fScan₁ xs₁)
      (pemNextSpanBody fValid₂ fEol₂ fStrip₂ fDash₂ fPfx₂ fScan₂ xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold pemNextSpanBody; hare_wf_pem

private theorem pemB64ValBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.u8]) (xs₂ : Tup V₂ [.u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemB64ValBody xs₁) (pemB64ValBody xs₂) := by
  rcases xs₁ with ⟨b₁, ⟨⟩⟩; rcases xs₂ with ⟨b₂, ⟨⟩⟩
  unfold pemB64ValBody; hare_wf_pem

private theorem pemNextNonWsBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .size]) (xs₂ : Tup V₂ [.slice .u8, .size]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemNextNonWsBody xs₁) (pemNextNonWsBody xs₂) := by
  rcases xs₁ with ⟨s₁, o₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, o₂, ⟨⟩⟩
  unfold pemNextNonWsBody; hare_wf_pem

private theorem pemB64DecodeBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fVal₁ : F₁ [.u8] .u8} {fVal₂ : F₂ [.u8] .u8}
    (hfVal : ⟨([.u8], .u8), fVal₁, fVal₂⟩ ∈ Gf)
    {fNonWs₁ : F₁ [.slice .u8, .size] .size} {fNonWs₂ : F₂ [.slice .u8, .size] .size}
    (hfNonWs : ⟨([.slice .u8, .size], .size), fNonWs₁, fNonWs₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8, .slice .u8]) (xs₂ : Tup V₂ [.slice .u8, .slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (pemB64DecodeBody fVal₁ fNonWs₁ xs₁) (pemB64DecodeBody fVal₂ fNonWs₂ xs₂) := by
  rcases xs₁ with ⟨b₁, d₁, ⟨⟩⟩; rcases xs₂ with ⟨b₂, d₂, ⟨⟩⟩
  unfold pemB64DecodeBody; hare_wf_pem

public theorem pemMod_wf : pemMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂; unfold pemMod
  refine Module.Wf.letFn _ bytesEqualBody_wf fun _ _ =>
    Module.Wf.letFn _ pemIsLabelCharBody_wf fun _ _ =>
    Module.Wf.letFn _ (pemValidLabelBody_wf (by hare_mem)) fun _ _ =>
    Module.Wf.letFn _ pemFindEolBody_wf fun _ _ =>
    Module.Wf.letFn _ pemStripCrBody_wf fun _ _ =>
    Module.Wf.letFn _ pemHasDashes5Body_wf fun _ _ =>
    Module.Wf.letFn _ (pemHasPrefixBody_wf _) fun _ _ =>
    Module.Wf.letFn _ (pemHasPrefixBody_wf _) fun _ _ =>
    Module.Wf.letFn _ (pemScanEndBody_wf (by hare_mem) (by hare_mem) (by hare_mem)
      (by hare_mem) (by hare_mem)) fun _ _ =>
    Module.Wf.letFn _ (pemNextSpanBody_wf (by hare_mem) (by hare_mem) (by hare_mem)
      (by hare_mem) (by hare_mem) (by hare_mem)) fun _ _ =>
    Module.Wf.letFn _ pemB64ValBody_wf fun _ _ =>
    Module.Wf.letFn _ pemNextNonWsBody_wf fun _ _ =>
    Module.Wf.letFn _ (pemB64DecodeBody_wf (by hare_mem) (by hare_mem)) fun _ _ =>
    Module.Wf.export_ (TRel.cons (by hare_mem) (TRel.cons (by hare_mem)
      (TRel.cons (by hare_mem) .nil)))

/-! ## 4. Per-Function WP Proofs (`A := False`) & `ClosedModule.toT_ok` (`<= std3`) -/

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
    subst hnil; rw [pemValidLabelSpec_eq] at hQ; exact hQ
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
          dsimp only [vt_get_here, vt_get_there, UnOp.wp, UnOp.eval,
            List.length_nil, Nat.sub_zero, unwind]
          have hult : i.ult s.len = false := by
            simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
          refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
          rw [pemValidLabelAux_zero] at hqd; exact hqd
      | succ d ih =>
          intro i prevSep hid hqd; apply hclosed
          dsimp only [vt_get_here, vt_get_there, HareCmp.evalBits, Expr.and_, Expr.or_,
            Expr.Wp, BinOp.wp, UnOp.wp, UnOp.eval, List.length_nil, Nat.sub_zero, unwind]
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
            rw [pemValidLabelAux_succ] at hqd; dsimp only at hqd
            rw [hgetD] at hqd; simp only [hlc, ↓reduceIte] at hqd
            exact ih (i + 1#64) false (by omega) hqd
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
            rw [pemValidLabelAux_succ] at hqd; dsimp only at hqd
            rw [hgetD] at hqd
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
    rw [pemValidLabelSpec_eq, hneEmpty] at hQ
    simp only [Bool.not_false, Bool.true_and] at hQ
    exact hinv bs.length 0#64 true (by simp) hQ

private theorem findEolBody_wp :
    ∀ args m Q A, pemFindEolSpecFn args m Q A → Func.wpBody pemFindEolBody args m Q A := by
  rintro ⟨s, off, ⟨⟩⟩ m Q A ⟨bs, R, hs, hoffLe, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemFindEolBody; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (_ : i.toNat + d = bs.length),
      Q (BitVec.ofNat 64 (findEolSpec bs i.toNat)) m → Inv i m := by
    intro d; induction d with
    | zero =>
        intro i hid hqd; apply hclosed; dsimp only [List.length_nil, Nat.sub_zero, unwind]
        have hult : i.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
        have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        rw [findEolSpec_of_ge (by omega), hiBv] at hqd; exact hqd
    | succ d ih =>
        intro i hid hqd; apply hclosed; dsimp only [List.length_nil, Nat.sub_zero, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        rw [findEolSpec_of_lt (by omega : i.toNat < bs.length)] at hqd
        refine ⟨p, _, hp, hload, fun heq => ?_, fun hne => ?_⟩
        · have hlf : (bs[i.toNat]'(by omega) == 0x0A) = true :=
            beq_iff_eq.mpr (UInt8.toBitVec_inj.mp (by simpa [IntTy.width] using heq))
          have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
          simp only [hlf, ↓reduceIte, hiBv] at hqd; exact hqd
        · have hnlf : (bs[i.toNat]'(by omega) == 0x0A) = false := bool_eq_false_of_imp _ fun h =>
            (by simpa [IntTy.width] using hne : (bs[i.toNat]'(by omega)).toBitVec ≠ 0x0A#8)
              (congrArg UInt8.toBitVec (eq_of_beq h))
          have hi' : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          simp only [hnlf, Bool.false_eq_true, ↓reduceIte] at hqd
          exact ih (i + 1#64) (by omega) (by simpa [hi'] using hqd)
  exact hinv (bs.length - off.toNat) off (by omega) hQ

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
          exact hQ _ ⟨R', by rw [stripCrSpec_eq]; simpa [hgt, hcrB, hnm1] using hsb⟩
    · intro hncr
      have hncrB : (bs[bs.length - 1]'(by omega) == 0x0D) = false := bool_eq_false_of_imp _ fun h =>
        by have hbv : (bs[(s.len - 1#64).toNat]'(by omega)).toBitVec ≠ 0x0D#8 := by
            simpa [IntTy.width] using hncr
           simp only [hnm1] at hbv; exact hbv (congrArg UInt8.toBitVec (eq_of_beq h))
      exact hQ s ⟨R, by
        rw [stripCrSpec_eq]; simp only [hgt, ↓reduceDIte, hncrB, Bool.false_eq_true, ↓reduceIte]
        exact hs⟩
  · intro hnpos
    have hzero : ¬ 0 < bs.length := by
      have : ¬ 0 < s.len.toNat := by simpa [BitVec.ult, IntTy.width] using hnpos
      omega
    exact hQ s ⟨R, by rw [stripCrSpec_eq]; simp only [hzero, ↓reduceDIte]; exact hs⟩

private theorem pemHasDashes5Body_wp :
    ∀ args m Q A, pemHasDashes5SpecFn args m Q A → Func.wpBody pemHasDashes5Body args m Q A := by
  rintro ⟨s, off, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody pemHasDashes5Body
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt
    have : s.len.toNat < off.toNat := by simpa [BitVec.ult, IntTy.width] using hlt
    simpa [show ¬ off.toNat + 5 ≤ bs.length by omega] using hQ
  · intro hnlt
    have hle : off.toNat ≤ s.len.toNat := by
      have : ¬ s.len.toNat < off.toNat := by simpa [BitVec.ult, IntTy.width] using hnlt
      omega
    have hsubNat : (s.len - off).toNat = bs.length - off.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hlenS]
    constructor
    · intro hlt5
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
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt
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
        let lineBs := stripCrSpec (subBytes bs pos.toNat eolN)
        refine ⟨fun lineS m' => (∃ Rl, sliceBytes lineS lineBs Rl m') ∧ m' = m, fun _ _ => False,
          ⟨subBytes bs pos.toNat eolN, Rr, by simpa [heolNat] using hraw,
            fun s' hs' => ⟨hs', rfl⟩⟩, ?_, fun _ _ h => h.elim⟩
        rintro lineS m2 ⟨hlin, hm2⟩; subst hm2; exact hk lineS hlin
    dsimp only [Expr.Wp, ExprList.Wp] at hsub ⊢; exact hsub
  constructor
  · intro hltE
    have he : eolN < bs.length := by
      have : (BitVec.ofNat 64 eolN).toNat < s.len.toNat := by
        simpa [HareCmp.evalBits, BitVec.ult, IntTy.width] using hltE
      omega
    refine hAfter _ (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_add, heolNat, BitVec.toNat_ofNat]; simp [nextN, he]
  · intro hnltE
    have hne : ¬ eolN < bs.length := by
      have : ¬ (BitVec.ofNat 64 eolN).toNat < s.len.toNat := by
        simpa [HareCmp.evalBits, BitVec.ult, IntTy.width] using hnltE
      omega
    exact hAfter _ (by simp [nextN, hne])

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
  constructor
  · intro hge
    have hMin : minLen ≤ lineBs.length := by
      have : (BitVec.ofNat 64 minLen).toNat ≤ lineS.len.toNat := by
        simpa [HareCmp.evalBits, BitVec.ule, IntTy.width] using hge
      omega
    have hm5Nat : (lineS.len - 5#64).toNat = lineBs.length - 5 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    have hdashEq : (decide ((lineS.len - 5#64).toNat + 5 ≤ lineBs.length) &&
        (subBytes lineBs (lineS.len - 5#64).toNat
          ((lineS.len - 5#64).toNat + 5) == pemDashes5)) =
        pemDashes5.isSuffixOf lineBs := by
      rw [hm5Nat, show lineBs.length - 5 + 5 = lineBs.length by omega,
        pemDashes5_isSuffix_iff (by omega)]; simp
    refine ⟨fun b m' => b = pemDashes5.isSuffixOf lineBs ∧ m' = m, fun _ _ => False,
      ⟨lineBs, Rl, hline, hdashEq, rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro _ m4 ⟨rfl, hm4⟩; rw [hm4]
    refine ⟨fun hD => ?_, fun hnD => hInv fun ⟨_, h⟩ => by simp [hnD] at h⟩
    have hsub := subslice_wp_elim hline (lo := BitVec.ofNat 64 pfxLen) (hi := lineS.len - 5#64)
      (by omega) (by omega) fun lblS ⟨Rlbl, hlbl⟩ =>
        hOk hMin hD lblS ⟨Rlbl, by simpa [hpfxNat, hm5Nat] using hlbl⟩
    dsimp only [Expr.Wp, BinOp.wp] at hsub ⊢; exact hsub
  · intro hlt
    have hnot : ¬ lineBs.length ≥ minLen := by
      have : ¬ (BitVec.ofNat 64 minLen).toNat ≤ lineS.len.toNat := by
        simpa [HareCmp.evalBits, BitVec.ule, IntTy.width] using hlt
      omega
    exact hInv fun ⟨h, _⟩ => hnot h

private theorem pemScanEndBody_wp :
    ∀ args m Q A, pemScanEndSpecFn args m Q A →
      Func.wpBody (pemScanEndBody bytesEqualSpecFn pemFindEolSpecFn pemStripCrSpecFn
        pemHasDashes5SpecFn (pemHasPrefixSpecFn pemEndPrefix)) args m Q A := by
  rintro ⟨s, lblOff, lblLen, bodyOff, ⟨⟩⟩ m Q A ⟨bs, R, hs, hlblLe, hboLe, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemScanEndBody
  refine subslice_add_wp_elim hs hlblLe fun wantLbl ⟨Rw, hwant⟩ => ?_
  intro Inv hclosed
  have hinv : ∀ d (pos : BitVec 64),
      bodyOff.toNat ≤ pos.toNat → pos.toNat ≤ bs.length → bs.length - pos.toNat ≤ d →
      Q (pemNextResultToVal (pemScanEndSpec bs lblOff.toNat lblLen.toNat bodyOff.toNat
        (bs.length - pos.toNat + 1) pos.toNat)) m → Inv pos m := by
    intro d; induction d with
    | zero =>
        intro pos _ hposLe hd hqp; apply hclosed
        have hult : pos.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ pos.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult]), fun _ => ?_⟩
        dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
          unwind]
        rw [pemScanEndSpec_succ] at hqp
        simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
    | succ d ih =>
        intro pos hboP hposLe hd hqp; apply hclosed
        by_cases hlt : pos.toNat < s.len.toNat
        · have hult : pos.ult s.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult])⟩
          rw [pemScanEndSpec_succ] at hqp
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
          refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult]), fun _ => ?_⟩
          dsimp only [pemBrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
            unwind]
          rw [pemScanEndSpec_succ] at hqp
          simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
  exact hinv (bs.length - bodyOff.toNat) bodyOff (Nat.le_refl _) hboLe (Nat.le_refl _) hQ

private theorem pemNextSpanBody_wp :
    ∀ args m Q A, pemNextSpanSpecFn args m Q A →
      Func.wpBody (pemNextSpanBody pemValidLabelSpecFn pemFindEolSpecFn pemStripCrSpecFn
        pemHasDashes5SpecFn (pemHasPrefixSpecFn pemBeginPrefix) pemScanEndSpecFn) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody pemNextSpanBody
  intro Inv hclosed
  have hinv : ∀ d (pos : BitVec 64),
      pos.toNat ≤ bs.length → bs.length - pos.toNat ≤ d →
      Q (pemNextResultToVal (pemScanBeginSpec bs (bs.length - pos.toNat + 1) pos.toNat)) m →
      Inv pos m := by
    intro d; induction d with
    | zero =>
        intro pos hposLe hd hqp; apply hclosed
        have hult : pos.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ pos.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult]), fun _ => ?_⟩
        dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
        rw [pemScanBeginSpec_succ] at hqp
        simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
    | succ d ih =>
        intro pos hposLe hd hqp; apply hclosed
        by_cases hlt : pos.toNat < s.len.toNat
        · have hult : pos.ult s.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult])⟩
          rw [pemScanBeginSpec_succ] at hqp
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
            have := stripCrSpec_length_le (subBytes bs pos.toNat eolN)
            rw [subBytes_length (by omega) (by omega)] at this
            exact this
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
          refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hult]), fun _ => ?_⟩
          dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
          rw [pemScanBeginSpec_succ] at hqp
          simp only [show pos.toNat ≥ bs.length by omega, ↓reduceIte] at hqp; exact hqp
  rw [pemNextSpanSpec_eq] at hQ
  exact hinv bs.length 0#64 (Nat.zero_le _) (by simp) hQ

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
      Q (BitVec.ofNat 64 (nextNonWsSpec bs i.toNat)) m → Inv i m := by
    intro d; induction d with
    | zero =>
        intro i hid hqd; apply hclosed; dsimp only [List.length_nil, Nat.sub_zero, unwind]
        have hult : i.ult s.len = false := by
          simpa [BitVec.ult] using (by omega : ¬ i.toNat < s.len.toNat)
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
        rw [nextNonWsSpec_of_ge (by omega), hiBv] at hqd; exact hqd
    | succ d ih =>
        intro i hid hqd; apply hclosed; dsimp only [List.length_nil, Nat.sub_zero, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        rw [nextNonWsSpec_of_lt (by omega : i.toNat < bs.length)] at hqd
        refine ⟨p, _, hp, hload, isAsciiWsExpr_wp _ m ⟨fun hws => ?_, fun hnws => ?_⟩⟩
        · have hi' : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          simp only [hws, ↓reduceIte] at hqd
          exact ih (i + 1#64) (by omega) (by simpa [hi'] using hqd)
        · have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
          simp only [hnws, Bool.false_eq_true, ↓reduceIte, hiBv] at hqd; exact hqd
  exact hinv (bs.length - off.toNat) off (by omega) hQ

private theorem list_set_append_drop (acc ds : List UInt8) (b : UInt8)
    (hlt : acc.length < ds.length) :
    (acc.reverse ++ ds.drop acc.length).set acc.length b =
      (b :: acc).reverse ++ ds.drop (acc.length + 1) := by
  rw [List.set_append]; simp only [List.length_reverse, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
    List.drop_eq_getElem_cons hlt, List.set_cons_zero, List.reverse_cons, List.append_assoc,
    List.singleton_append]

private theorem pemB64_sh2 : (BitVec.ofNat 8 2).toNat < IntTy.u8.width := by decide
private theorem pemB64_sh4 : (BitVec.ofNat 8 4).toNat < IntTy.u8.width := by decide
private theorem pemB64_sh6 : (BitVec.ofNat 8 6).toNat < IntTy.u8.width := by decide
private theorem pemB64_n2_64 : 2 < 2 ^ 64 := by decide
private theorem pemB64_n3_64 : 3 < 2 ^ 64 := by decide

private theorem pemB64_bv64_add_nat {out : Val .size} {a c : Nat}
    (hx : out.toNat = a) (hb : a + c < 2 ^ 64) :
    (out + BitVec.ofNat 64 c).toNat = a + c := by
  dsimp only [IntTy.width] at *
  rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega

private theorem pemB64_ge_of_not_ult {dstLen out : Val .size} {rem need : Nat}
    (hrem : (dstLen - out).toNat = rem)
    (hnsm : (dstLen - out).ult (BitVec.ofNat 64 need) = false)
    (hneed : need < 2 ^ 64) : need ≤ rem := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at hnsm
  dsimp only [IntTy.width] at hnsm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed] at hnsm; omega

private theorem pemB64_lt_of_ult {dstLen out : Val .size} {rem need : Nat}
    (hrem : (dstLen - out).toNat = rem)
    (hsm : (dstLen - out).ult (BitVec.ofNat 64 need) = true) :
    rem < need := by
  simp only [BitVec.ult, decide_eq_true_eq] at hsm
  dsimp only [IntTy.width] at hsm
  rw [BitVec.toNat_ofNat] at hsm
  exact Nat.lt_of_lt_of_le (hrem ▸ hsm) (Nat.mod_le _ _)

private theorem pemB64_step_bounds {dstLen out : Val .size} {accLen dsLen k need : Nat}
    (hlen : dstLen.toNat = dsLen) (hout : out.toNat = accLen)
    (hle : accLen ≤ dsLen) (hbound : dsLen < 2 ^ 64)
    (hge : need ≤ dsLen - accLen) (hk : k < need) :
    accLen + k < dsLen ∧
    (out + BitVec.ofNat 64 k).toNat < dstLen.toNat ∧
    (out + BitVec.ofNat 64 k).toNat = accLen + k := by
  have hklt : accLen + k < dsLen := by omega
  have h64 : accLen + k < 2 ^ 64 := by omega
  have hadd := pemB64_bv64_add_nat hout h64
  exact ⟨hklt, by rw [hlen, hadd]; exact hklt, hadd⟩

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
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp] at h ⊢; exact h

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
  by_cases hpad : (ck &&& mask) = 0
  · have hpadF : ((ck.toBitVec &&& mask.toBitVec) != 0#8) = false := by
      rw [hmaskEq]; simp [hpad]
    refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hpadF]), fun _ => ?_⟩
    let i4N := nextNonWsSpec bs (i3N + 1)
    have ⟨_, h4b, _⟩ := nextNonWs_filter bs (i3N + 1) hi3Le
    have hi4Nat : (BitVec.ofNat 64 i4N).toNat = i4N := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun v m' => v = BitVec.ofNat 64 i4N ∧ m' = mc, fun _ _ => False,
      ⟨bs, Rb, hbc, by omega, by rw [hi3p1], rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro _ m9 ⟨rfl, hm9⟩; rw [hm9]
    by_cases htr : i4N < bs.length
    · have htrT : (BitVec.ofNat 64 i4N).ult body.len = true := by simp [BitVec.ult, hi4Nat]; omega
      refine ⟨fun _ => ?_, fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [htrT])⟩
      dsimp only [b64BrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
        unwind]
      dsimp only [i4N] at htr; exact hInv (by simp [htr])
    · have htrF : (BitVec.ofNat 64 i4N).ult body.len = false := by simp [BitVec.ult, hi4Nat]; omega
      refine ⟨fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [htrF]), fun _ => ?_⟩
      refine ⟨fun hsm => ?_, fun hnsm => ?_⟩
      · have : (dst.len - out).toNat < (BitVec.ofNat 64 need).toNat := by
          simpa [HareCmp.evalBits, BitVec.ult, IntTy.width] using hsm
        have : (BitVec.ofNat 64 need).toNat ≤ need := Nat.mod_le _ _
        dsimp only [b64BrkSmall, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self,
          unwind]
        exact hSmall hpad htr (by omega)
      · have : ¬ (dst.len - out).toNat < (BitVec.ofNat 64 need).toNat := by
          simpa [HareCmp.evalBits, BitVec.ult, IntTy.width] using hnsm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed64] at this; exact hOk hpad htr (by omega)
  · have hpadT : ((ck.toBitVec &&& mask.toBitVec) != 0#8) = true := by
      rw [hmaskEq]; simp [hpad]
    refine ⟨fun _ => ?_, fun h => absurd h (by dsimp only [HareCmp.evalBits]; simp [hpadT])⟩
    dsimp only [b64BrkInv, Expr.Wp, Expr.mkTagged, CastOp.wp, List.length_nil, Nat.sub_self, unwind]
    exact hInv (by simp [hpad])

private theorem pemB64FullStep_wp {body dst : Val (.slice .u8)} {bs ds acc restFilt : List UInt8}
    {Rb Rd : Mem 64 → Prop} {mc : Mem 64}
    {Inv : Post (.tuple [.size, .size])} {Q : Post PemB64ResTy} {A : AbortPost}
    {i3 out : Val .size} {c0 c1 c2 c3 : UInt8}
    (hdisj : ∀ (i : Nat) (b : UInt8) (m' : Mem 64) (ds' : List UInt8),
      i < ds'.length → sliceBytes body bs Rb m' → sliceBytes dst ds' Rd m' →
      ∀ p : NonNullPtr, dst.data = some p →
        sliceBytes body bs Rb
          (LeanQbe.T.storeMem m' LeanQbe.T.i8 (p.addr + BitVec.ofNat 64 i) b.toBitVec))
    (hQ : match pemB64DecodeSpec bs with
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
                (.there (.there .here)) ()) m')
    (hbc : sliceBytes body bs Rb mc)
    (hdc : sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc)
    (hrel : match
        (match b64DecodeClean restFilt with
         | .ok tail =>
             PemB64Result.ok (((c0 <<< 2) ||| (c1 >>> 4)) :: ((c1 <<< 4) ||| (c2 >>> 2)) ::
               ((c2 <<< 6) ||| c3) :: tail)
         | .invalid => PemB64Result.invalid) with
      | .invalid => pemB64DecodeSpec bs = .invalid
      | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail))
    (haccLe : acc.length ≤ ds.length) (houtEq : out.toNat = acc.length)
    (hremD : (dst.len - out).toNat = ds.length - acc.length)
    (hboundD : ds.length < 2 ^ 64) (hacc4 : acc.length + 4 ≤ bs.length)
    (hcont : ∀ mnext,
      acc.length + 3 ≤ ds.length →
      sliceBytes body bs Rb mnext →
      sliceBytes dst
        ((((c2 <<< 6) ||| c3) :: ((c1 <<< 4) ||| (c2 >>> 2)) ::
          ((c0 <<< 2) ||| (c1 >>> 4)) :: acc).reverse ++ ds.drop (acc.length + 3)) Rd mnext →
      (match b64DecodeClean restFilt with
       | .invalid => pemB64DecodeSpec bs = .invalid
       | .ok tail =>
           pemB64DecodeSpec bs =
             .ok ((((c2 <<< 6) ||| c3) :: ((c1 <<< 4) ||| (c2 >>> 2)) ::
               ((c0 <<< 2) ||| (c1 >>> 4)) :: acc).reverse ++ tail)) →
      Inv (i3 + 1#64, out + 3#64, ()) mnext) :
    Expr.Wp [] Inv Q A
      (ifₕ (.var dst.len -ₕ .var out <ₕ size 3#64) thenₕ b64BrkSmall (0, Q)
       elseₕ
         letₕ o0 := bitOr (.var c0.toBitVec <<ₕ u8 2#8) (.var c1.toBitVec >>ₕ u8 4#8);
         letₕ o1 := bitOr (.var c1.toBitVec <<ₕ u8 4#8) (.var c2.toBitVec >>ₕ u8 2#8);
         letₕ o2 := bitOr (.var c2.toBitVec <<ₕ u8 6#8) (.var c3.toBitVec);
         .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
         .sliceStore (.var dst) (.var out +ₕ size 1#64) (.var o1) ;ₕ
         .sliceStore (.var dst) (.var out +ₕ size 2#64) (.var o2) ;ₕ
         .mkTuple (.cons (.var i3 +ₕ size 1#64) (.cons (.var out +ₕ size 3#64) .nil))) mc := by
  have hlenD := hdc.1
  simp only [List.length_append, List.length_reverse, List.length_drop,
    Nat.add_sub_cancel' haccLe] at hlenD
  let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4)
  let o1 : UInt8 := (c1 <<< 4) ||| (c2 >>> 2)
  let o2 : UInt8 := (c2 <<< 6) ||| c3
  dsimp only [b64BrkSmall, Expr.Wp, ExprList.Wp, Expr.seq, BinOp.wp, HareCmp.evalBits,
    Expr.mkTagged, CastOp.wp, ValTuple.ofTup, shlWp, shrWp, evalShlExact, evalShrExact,
    IntTy.isSigned, IntTy.width, List.length_nil, Nat.sub_self, unwind]
  refine ⟨fun hsm => ?_, fun hnsm => ?_⟩
  · have hlt : ds.length - acc.length < 3 := pemB64_lt_of_ult hremD hsm
    cases htr : b64DecodeClean restFilt with
    | invalid =>
        rw [htr] at hrel; dsimp only at hrel; rw [hrel] at hQ
        have hds : ds.length < bs.length := by clear hdisj hQ hbc hdc hrel hcont; omega
        exact (hQ mc _ hdc).2 hds
    | ok tail =>
        rw [htr] at hrel; dsimp only at hrel; rw [hrel] at hQ
        have hnl : ¬ (acc.reverse ++ o0 :: o1 :: o2 :: tail).length ≤ ds.length := by
          simp only [List.length_append, List.length_reverse, List.length_cons]
          clear hdisj hQ hbc hdc hrel hcont; omega
        dsimp only [o0, o1, o2] at hnl
        simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc
  · have hge3 : 3 ≤ ds.length - acc.length := pemB64_ge_of_not_ult hremD hnsm pemB64_n3_64
    have ⟨hs0, _, _⟩ :=
      pemB64_step_bounds hlenD houtEq haccLe hboundD hge3 (Nat.zero_lt_succ 2)
    have ⟨hs1, hd1, ho1⟩ :=
      pemB64_step_bounds hlenD houtEq haccLe hboundD hge3 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
    have ⟨hs2, hd2, ho2⟩ :=
      pemB64_step_bounds hlenD houtEq haccLe hboundD hge3 (Nat.lt_succ_self 2)
    have hs0' : acc.length < ds.length := hs0
    have hd0 : out.toNat < dst.len.toNat := by rw [houtEq, hlenD]; exact hs0'
    have h3acc : 3 + acc.length ≤ ds.length := Nat.add_le_of_le_sub haccLe hge3
    have hacc3 : acc.length + 3 ≤ ds.length := Nat.add_comm 3 acc.length ▸ h3acc
    have hlt3 : acc.length + 3 < 2 ^ 64 := Nat.lt_of_le_of_lt hacc3 hboundD
    have ho3 := pemB64_bv64_add_nat houtEq hlt3
    intro r1 h1 r2 h2 r3 h3 r4 h4 r5 h5
    rw [h1 pemB64_sh2, h2 pemB64_sh4, h3 pemB64_sh4, h4 pemB64_sh2, h5 pemB64_sh6]
    obtain ⟨pd0, hpd0, hok0, hbm1, hdm1⟩ :=
      pemB64StoreStep hdisj (idx := out) o0 houtEq hs0' hbc hdc
    obtain ⟨pd1, hpd1, hok1, hbm2, hdm2⟩ :=
      pemB64StoreStep hdisj (idx := out + 1#64) (acc := o0 :: acc) o1 ho1 hs1 hbm1 hdm1
    obtain ⟨pd2, hpd2, hok2, hbm3, hdm3⟩ :=
      pemB64StoreStep hdisj (idx := out + 2#64) (acc := o1 :: o0 :: acc) o2
        (ho2.trans (Nat.add_assoc _ 1 1).symm)
        (by rw [List.length_cons, List.length_cons, Nat.add_assoc]; exact hs2) hbm2 hdm2
    simp only [hd0, hd1, hd2, ↓reduceIte]
    refine ⟨pd0, hpd0, hok0, pd1, hpd1, hok1, pd2, hpd2, hok2,
      hcont _ hacc3 hbm3 hdm3 ?_⟩
    cases htr : b64DecodeClean restFilt with
    | invalid => rw [htr] at hrel; exact hrel
    | ok tail =>
        rw [htr] at hrel; dsimp only at hrel ⊢; simpa [o0, o1, o2, List.append_assoc] using hrel

private theorem pemB64Pad2_wp {body dst : Val (.slice .u8)} {bs ds acc : List UInt8}
    {Rb Rd : Mem 64 → Prop} {mc : Mem 64}
    {Inv : Post (.tuple [.size, .size])} {Q : Post PemB64ResTy} {A : AbortPost}
    {i3 out : Val .size} {i3N : Nat} {c0 c1 c2 : UInt8}
    (hdisj : ∀ (i : Nat) (b : UInt8) (m' : Mem 64) (ds' : List UInt8),
      i < ds'.length → sliceBytes body bs Rb m' → sliceBytes dst ds' Rd m' →
      ∀ p : NonNullPtr, dst.data = some p →
        sliceBytes body bs Rb
          (LeanQbe.T.storeMem m' LeanQbe.T.i8 (p.addr + BitVec.ofNat 64 i) b.toBitVec))
    (hQ : match pemB64DecodeSpec bs with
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
                (.there (.there .here)) ()) m')
    (hbc : sliceBytes body bs Rb mc)
    (hdc : sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc)
    (hrel : match
        (if (c2 &&& 0x03) != 0 || nextNonWsSpec bs (i3N + 1) < bs.length then
           PemB64Result.invalid
         else PemB64Result.ok [(c0 <<< 2) ||| (c1 >>> 4), (c1 <<< 4) ||| (c2 >>> 2)]) with
      | .invalid => pemB64DecodeSpec bs = .invalid
      | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail))
    (hi3p1 : (i3 + 1#64).toNat = i3N + 1) (hi3Le : i3N + 1 ≤ bs.length)
    (haccLe : acc.length ≤ ds.length) (houtEq : out.toNat = acc.length)
    (hremD : (dst.len - out).toNat = ds.length - acc.length) (hboundD : ds.length < 2 ^ 64) :
    Expr.Wp [] Inv Q A
      (ifₕ (bitAnd (.var c2.toBitVec) (u8 0x03#8) !=ₕ u8 0#8) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (call2 pemNextNonWsSpecFn (.var body) (.var i3 +ₕ size 1#64) <ₕ
           .var body.len) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (.var dst.len -ₕ .var out <ₕ size 2#64) thenₕ b64BrkSmall (0, Q)
       elseₕ
         letₕ o0 := bitOr (.var c0.toBitVec <<ₕ u8 2#8) (.var c1.toBitVec >>ₕ u8 4#8);
         letₕ o1 := bitOr (.var c1.toBitVec <<ₕ u8 4#8) (.var c2.toBitVec >>ₕ u8 2#8);
         .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
         .sliceStore (.var dst) (.var out +ₕ size 1#64) (.var o1) ;ₕ
         Expr.break_ (0, Q) (.mkTagged .here (.var out +ₕ size 2#64))) mc := by
  have hlenD := hdc.1
  simp only [List.length_append, List.length_reverse, List.length_drop,
    Nat.add_sub_cancel' haccLe] at hlenD
  let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4)
  let o1 : UInt8 := (c1 <<< 4) ||| (c2 >>> 2)
  refine pemB64Pad_wp c2 0x03 2 pemB64_n2_64 hbc hi3p1 hi3Le hremD
    (fun hb => by
      have hb' : ((c2 &&& 0x03) != 0 || nextNonWsSpec bs (i3N + 1) < bs.length) = true := by
        simpa using hb
      simp only [hb', ↓reduceIte] at hrel; rw [hrel] at hQ; exact (hQ mc _ hdc).1)
    (fun hpad htr hsm => by
      simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hrel
      rw [hrel] at hQ
      have hnl : ¬ (acc.reverse ++ [o0, o1]).length ≤ ds.length := by
        simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
        clear hdisj hQ hbc hdc hrel; omega
      dsimp only [o0, o1] at hnl
      simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc)
    (fun hpad htr hge => ?_)
  simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rw [hrel] at hQ
  have hle2 : (acc.reverse ++ [o0, o1]).length ≤ ds.length := by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    clear hdisj hQ hbc hdc hrel; omega
  dsimp only [o0, o1] at hle2
  simp only [hle2, ↓reduceIte] at hQ
  have ⟨hs0, _, _⟩ := pemB64_step_bounds hlenD houtEq haccLe hboundD hge (Nat.zero_lt_succ 1)
  have ⟨hs1, hd1, ho1⟩ := pemB64_step_bounds hlenD houtEq haccLe hboundD hge (Nat.lt_succ_self 1)
  have hs0' : acc.length < ds.length := hs0
  have hd0 : out.toNat < dst.len.toNat := by rw [houtEq, hlenD]; exact hs0'
  have h2acc : 2 + acc.length ≤ ds.length := Nat.add_le_of_le_sub haccLe hge
  have hacc2 : acc.length + 2 ≤ ds.length := Nat.add_comm 2 acc.length ▸ h2acc
  have hlt2 : acc.length + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt hacc2 hboundD
  have ho2 := pemB64_bv64_add_nat houtEq hlt2
  dsimp only [Expr.Wp, Expr.seq, BinOp.wp, Expr.mkTagged, CastOp.wp, shlWp, shrWp,
    evalShlExact, evalShrExact, IntTy.isSigned, IntTy.width, List.length_nil, Nat.sub_self, unwind]
  intro r1 h1 r2 h2 r3 h3 r4 h4
  rw [h1 pemB64_sh2, h2 pemB64_sh4, h3 pemB64_sh4, h4 pemB64_sh2]
  obtain ⟨pd0, hpd0, hok0, hbm1, hdm1⟩ :=
    pemB64StoreStep hdisj (idx := out) o0 houtEq hs0' hbc hdc
  obtain ⟨pd1, hpd1, hok1, _, hdm2⟩ :=
    pemB64StoreStep hdisj (idx := out + 1#64) (acc := o0 :: acc) o1 ho1 hs1 hbm1 hdm1
  simp only [hd0, hd1, ↓reduceIte]
  refine ⟨pd0, hpd0, hok0, pd1, hpd1, hok1, ?_⟩
  rw [show out + 2#64 = BitVec.ofNat 64 (acc.reverse ++ [o0, o1]).length from
    BitVec.eq_of_toNat_eq (by
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
        Nat.zero_add]
      rw [ho2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2])]
  exact hQ _ (by simpa [List.append_assoc, o0, o1, Nat.add_assoc] using hdm2)

private theorem pemB64Pad1_wp {body dst : Val (.slice .u8)} {bs ds acc : List UInt8}
    {Rb Rd : Mem 64 → Prop} {mc : Mem 64}
    {Inv : Post (.tuple [.size, .size])} {Q : Post PemB64ResTy} {A : AbortPost}
    {i3 out : Val .size} {i3N : Nat} {c0 c1 : UInt8}
    (hdisj : ∀ (i : Nat) (b : UInt8) (m' : Mem 64) (ds' : List UInt8),
      i < ds'.length → sliceBytes body bs Rb m' → sliceBytes dst ds' Rd m' →
      ∀ p : NonNullPtr, dst.data = some p →
        sliceBytes body bs Rb
          (LeanQbe.T.storeMem m' LeanQbe.T.i8 (p.addr + BitVec.ofNat 64 i) b.toBitVec))
    (hQ : match pemB64DecodeSpec bs with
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
                (.there (.there .here)) ()) m')
    (hbc : sliceBytes body bs Rb mc)
    (hdc : sliceBytes dst (acc.reverse ++ ds.drop acc.length) Rd mc)
    (hrel : match
        (if (c1 &&& 0x0F) != 0 || nextNonWsSpec bs (i3N + 1) < bs.length then
           PemB64Result.invalid
         else PemB64Result.ok [(c0 <<< 2) ||| (c1 >>> 4)]) with
      | .invalid => pemB64DecodeSpec bs = .invalid
      | .ok tail => pemB64DecodeSpec bs = .ok (acc.reverse ++ tail))
    (hi3p1 : (i3 + 1#64).toNat = i3N + 1) (hi3Le : i3N + 1 ≤ bs.length)
    (haccLe : acc.length ≤ ds.length) (houtEq : out.toNat = acc.length)
    (hremD : (dst.len - out).toNat = ds.length - acc.length) :
    Expr.Wp [] Inv Q A
      (ifₕ (bitAnd (.var c1.toBitVec) (u8 0x0F#8) !=ₕ u8 0#8) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (call2 pemNextNonWsSpecFn (.var body) (.var i3 +ₕ size 1#64) <ₕ
           .var body.len) thenₕ b64BrkInv (0, Q)
       elseₕ ifₕ (.var dst.len -ₕ .var out <ₕ size 1#64) thenₕ b64BrkSmall (0, Q)
       elseₕ
         letₕ o0 := bitOr (.var c0.toBitVec <<ₕ u8 2#8) (.var c1.toBitVec >>ₕ u8 4#8);
         .sliceStore (.var dst) (.var out) (.var o0) ;ₕ
         Expr.break_ (0, Q) (.mkTagged .here (.var out +ₕ size 1#64))) mc := by
  have hlenD := hdc.1
  simp only [List.length_append, List.length_reverse, List.length_drop,
    Nat.add_sub_cancel' haccLe] at hlenD
  let o0 : UInt8 := (c0 <<< 2) ||| (c1 >>> 4)
  refine pemB64Pad_wp c1 0x0F 1 (Nat.lt_trans (Nat.lt_succ_self 1) pemB64_n2_64) hbc hi3p1
    hi3Le hremD
    (fun hb => by
      have hb' : ((c1 &&& 0x0F) != 0 || nextNonWsSpec bs (i3N + 1) < bs.length) = true := by
        simpa using hb
      simp only [hb', ↓reduceIte] at hrel; rw [hrel] at hQ; exact (hQ mc _ hdc).1)
    (fun hpad htr hsm => by
      simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hrel
      rw [hrel] at hQ
      have hnl : ¬ (acc.reverse ++ [o0]).length ≤ ds.length := by
        simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
        clear hdisj hQ hbc hdc hrel; omega
      dsimp only [o0] at hnl
      simp only [hnl, ↓reduceIte] at hQ; exact hQ mc _ hdc)
    (fun hpad htr hge => ?_)
  simp only [hpad, htr, bne_self_eq_false, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rw [hrel] at hQ
  have hle1 : (acc.reverse ++ [o0]).length ≤ ds.length := by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    clear hdisj hQ hbc hdc hrel; omega
  dsimp only [o0] at hle1
  simp only [hle1, ↓reduceIte] at hQ
  have haccLt : acc.length < ds.length := by clear hdisj hQ hbc hdc hrel; omega
  have hd0 : out.toNat < dst.len.toNat := by clear hdisj hQ hbc hdc hrel; omega
  have h1acc : 1 + acc.length ≤ ds.length := Nat.add_le_of_le_sub haccLe hge
  have hacc1 : acc.length + 1 ≤ ds.length := Nat.add_comm 1 acc.length ▸ h1acc
  have hlt1 : acc.length + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hacc1
    (hlenD ▸ (dst.len.isLt : dst.len.toNat < 2 ^ 64))
  have ho1 := pemB64_bv64_add_nat houtEq hlt1
  dsimp only [Expr.Wp, Expr.seq, BinOp.wp, Expr.mkTagged, CastOp.wp, shlWp, shrWp,
    evalShlExact, evalShrExact, IntTy.isSigned, IntTy.width, List.length_nil, Nat.sub_self, unwind]
  intro r1 h1 r2 h2; rw [h1 pemB64_sh2, h2 pemB64_sh4]
  obtain ⟨pd0, hpd0, hok0, _, hdm1⟩ :=
    pemB64StoreStep hdisj (idx := out) o0 houtEq haccLt hbc hdc
  simp only [hd0, ↓reduceIte]
  refine ⟨pd0, hpd0, hok0, ?_⟩
  rw [show out + 1#64 = BitVec.ofNat 64 (acc.reverse ++ [o0]).length from
    BitVec.eq_of_toNat_eq (by
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      rw [ho1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1])]
  exact hQ _ (by simpa [List.append_assoc, o0] using hdm1)

private theorem pemB64DecodeBody_wp :
    ∀ args m Q A, pemB64DecodeSpecFn args m Q A →
      Func.wpBody (pemB64DecodeBody pemB64ValSpecFn pemNextNonWsSpecFn) args m Q A := by
  rintro ⟨body, dst, ⟨⟩⟩ m Q A ⟨bs, ds, Rb, Rd, hbody0, hdst0, hdisj, hQ⟩
  have hlenB := hbody0.1; have hlenD := hdst0.1
  have hboundB : bs.length < 2 ^ 64 := sliceBytes_len_lt hbody0
  have hboundD : ds.length < 2 ^ 64 := sliceBytes_len_lt hdst0
  have hge64 : ∀ u : UInt8, (64#8).ule u.toBitVec = decide (u ≥ 64) :=
    fun u => u8_ule_bv u 64 64#8 rfl
  have hlt64 : ∀ u : UInt8, u.toBitVec.ult 64#8 = decide (u < 64) :=
    fun u => u8_lt_bv u 64 64#8 rfl
  have heq64 : ∀ u : UInt8, (u.toBitVec == 64#8) = (u == 64) :=
    fun u => u8_beq_bv u 64 64#8 rfl
  have hBvAdd : ∀ (x : BitVec 64) (a c : Nat), x.toNat = a → a + c < 2 ^ 64 →
      (x + BitVec.ofNat 64 c).toNat = a + c := fun x a c hx hb => by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega
  have hBvNat : ∀ (n : Nat), n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold Func.wpBody pemB64DecodeBody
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
    rw [h0f, b64DecodeClean_nil] at hrel; rw [hrel] at hQ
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
        exact pemB64ReadChar_wp (pos := pos) hbc hposLe
          (fun hE => hOnEnd pos out acc mc hposLe hE houtEq haccLe hdc hrel)
          (fun hlt => by have ⟨h0a, _, _⟩ := nextNonWs_filter bs pos.toNat hposLe; omega)
    | succ d ih =>
        intro pos out acc mc hposLe hd houtEq haccPos haccLe hbc hdc hrel; apply hclosed
        have ⟨h0a, _, h0f⟩ := nextNonWs_filter bs pos.toNat hposLe
        refine pemB64ReadChar_wp (pos := pos) hbc hposLe
          (fun hE0 => hOnEnd pos out acc mc hposLe hE0 houtEq haccLe hdc hrel) (fun hi0Lt => ?_)
        dsimp only [vt_get_here, vt_get_there]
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
            ↓reduceDIte] at h1f; rw [h0f, h1f, b64DecodeClean_single]) hrel) (fun hi1Lt => ?_)
        let i1N := nextNonWsSpec bs (i0N + 1)
        have hi1p1 := hBvAdd (BitVec.ofNat 64 i1N) i1N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi1Lt, ↓reduceDIte] at h1f
        have ⟨h2a, _, h2f⟩ := nextNonWs_filter bs (i1N + 1) (by omega)
        refine pemB64ReadNext_wp (i1N + 1) hi1p1 hbc (by omega) (fun hE2 =>
          hInvBrk _ (by simp only [show ¬ nextNonWsSpec bs (i1N + 1) < bs.length by omega,
            ↓reduceDIte] at h2f; rw [h0f, h1f, h2f, b64DecodeClean_two]) hrel) (fun hi2Lt => ?_)
        let i2N := nextNonWsSpec bs (i1N + 1)
        have hi2p1 := hBvAdd (BitVec.ofNat 64 i2N) i2N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi2Lt, ↓reduceDIte] at h2f
        have ⟨h3a, _, h3f⟩ := nextNonWs_filter bs (i2N + 1) (by omega)
        refine pemB64ReadNext_wp (i2N + 1) hi2p1 hbc (by omega) (fun hE3 =>
          hInvBrk _ (by simp only [show ¬ nextNonWsSpec bs (i2N + 1) < bs.length by omega,
            ↓reduceDIte] at h3f; rw [h0f, h1f, h2f, h3f, b64DecodeClean_three]) hrel)
          (fun hi3Lt => ?_)
        let i3N := nextNonWsSpec bs (i2N + 1)
        have hi3p1 := hBvAdd (BitVec.ofNat 64 i3N) i3N 1 (hBvNat _ (by omega)) (by omega)
        simp only [hi3Lt, ↓reduceDIte] at h3f
        let c0 := b64ValSpec (bs[i0N]'hi0Lt); let c1 := b64ValSpec (bs[i1N]'hi1Lt)
        let c2 := b64ValSpec (bs[i2N]'hi2Lt); let c3 := b64ValSpec (bs[i3N]'hi3Lt)
        let restFilt := (bs.drop (i3N + 1)).filter fun b => !isAsciiWs b
        rw [h0f, h1f, h2f, h3f, b64DecodeClean_cons4] at hrel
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
          have ho3 : (out + 3#64).toNat = acc.length + 3 := by
            rw [BitVec.toNat_add, houtEq, BitVec.toNat_ofNat]
            clear hdisj hQ hbc hdc hrel hInvBrk h0f h1f h2f h3f hfrf; omega
          exact pemB64FullStep_wp hdisj hQ hbc hdc hrel haccLe houtEq hremD hboundD
            (by omega) fun mnext hle3 hbm3 hdm3 hrel' =>
              ih (BitVec.ofNat 64 i3N + 1#64) (out + 3#64)
                (((c2 <<< 6) ||| c3) :: ((c1 <<< 4) ||| (c2 >>> 2)) ::
                  ((c0 <<< 2) ||| (c1 >>> 4)) :: acc)
                mnext
                (by clear hdisj hQ hbc hdc hrel hInvBrk h0f h1f h2f h3f hfrf
                    rw [hi3p1]; omega)
                (by clear hdisj hQ hbc hdc hrel hInvBrk h0f h1f h2f h3f hfrf
                    rw [hi3p1]; omega)
                (by simpa using ho3)
                (by clear hdisj hQ hbc hdc hrel hInvBrk h0f h1f h2f h3f hfrf
                    rw [hi3p1]; simp; omega)
                hle3 hbm3 hdm3 (by rw [hi3p1]; exact hrel')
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
            exact pemB64Pad2_wp hdisj hQ hbc hdc hrel hi3p1 (by omega) haccLe houtEq hremD hboundD
          · simp only [h2pF, Bool.false_eq_true, ↓reduceIte] at hrel
            refine ifAnd_wp (b1 := (c2 == 64)) (b2 := (c3 == 64))
              (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [heq64 c2])
              (fun P hP => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rwa [heq64 c3])
              (fun h1pT => ?_) (fun h1pF => hInvBrk _ (by simp [h1pF]) hrel)
            simp only [h1pT, ↓reduceIte, hrestEmpty] at hrel
            exact pemB64Pad1_wp hdisj hQ hbc hdc hrel hi3p1 (by omega) haccLe houtEq hremD
  refine hinv bs.length 0#64 0#64 [] m (Nat.zero_le _) (by simp) (by simp) (Nat.zero_le _)
    (Nat.zero_le _) hbody0 (by simpa using hdst0) ?_
  dsimp only [BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero, List.reverse_nil, List.nil_append]
  rw [pemB64DecodeSpec_eq]
  cases h : b64DecodeClean (bs.filter fun b => !isAsciiWs b) <;> simp [h]

public theorem pemMod_wp : pemMod.Wp pemSpecs := by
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
public theorem pemMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ pemTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        pemSpecs pemMod.exportSyms :=
  pemMod.toT_ok pemMod_wf pemMod_wp

end LeanQbe.T.Frontend.Hare.Std.Pem
