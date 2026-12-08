/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Verified Hare Standard Library: `bytes` & Shared `[]u8` Slice Separation Logic (`Hare.Std.Bytes`)

Provides:
1. **Shared `[]u8` byte-slice separation-logic kit (`sliceBytes`, `sliceBytes_load`,
   `sliceBytes_subslice`, `sliceBytes_store`)** reused across `Hash`, `Pem`, and `Asn1`.
2. **Pure mathematical specifications** for zero-allocation byte-slice operations:
   - `bytesEqualSpec` (`equal`)
   - `bytesHasPrefixSpec` (`hasprefix`)
   - `bytesHasSuffixSpec` (`hassuffix`)
   - `bytesIndexByteSpec` (`index_byte`)
   - `bytesTrimWsSpec` (`trim_ws`, ASCII whitespace `' '`, `'\t'`, `'\r'`, `'\n'`)
   - `bytesTokenizeNextSpec` (`tokenize_next` returning `(tok, rest) | done`)
3. **Verified Hare Core PHOAS `bytesMod : ClosedModule`** compiled via `ClosedModule.toT_ok`
   (`<= std3`, `0` sorry, `0` unsafe) with **total abort-freedom (`A := fun _ _ => False`)**
   across arbitrary byte slices.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std.Bytes

open LeanQbe.T (Member Tup TRel ModuleOk bytes loadVal storeOk storeMem i8)
open LeanQbe.Bedrock2.Test (byte1)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

@[expose] public section

/-! ## 1. Shared `[]u8` Separation-Logic Predicate & Pure Helpers -/

/-- Contiguous slice of bytes `bs[lo..hi]` (`(bs.drop lo).take (hi - lo)`). -/
def subBytes (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (bs.drop lo).take (hi - lo)

/-- Contiguous byte-slice separation-logic predicate over `Kraken.Mem 64`.
Supports both `data = none` empty slices and non-null slices without 64-bit wrap-around. -/
def sliceBytes (s : SliceVal) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  s.len.toNat = bs.length ∧
  match s.data with
  | none => bs = [] ∧ R m
  | some p => p.addr.toNat + bs.length < 2 ^ 64 ∧ (bytes p.addr bs ⋆ R) m

/-- ASCII whitespace predicate (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
def isAsciiWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0D || b == 0x0A

/-- Pure specification of `bytes::equal`. -/
def bytesEqualSpec (a b : List UInt8) : Bool :=
  a == b

/-- Pure specification of `bytes::hasprefix`. -/
def bytesHasPrefixSpec (s pfx : List UInt8) : Bool :=
  pfx.isPrefixOf s

/-- Pure specification of `bytes::hassuffix`. -/
def bytesHasSuffixSpec (s sfx : List UInt8) : Bool :=
  sfx.isSuffixOf s

/-- Pure specification of `bytes::index_byte`. -/
def bytesIndexByteSpec (bs : List UInt8) (b : UInt8) : Option Nat :=
  bs.findIdx? (· == b)

/-- Pure index of the first non-whitespace byte (or `bs.length` if all whitespace). -/
def ltrimWsIdx (bs : List UInt8) : Nat :=
  (bs.findIdx? (fun b => !isAsciiWs b)).getD bs.length

/-- Pure exclusive end index after stripping trailing ASCII whitespace from `bs[lo..]`. -/
def rtrimWsIdx (bs : List UInt8) (lo : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => lo
    | k + 1 =>
        if k + 1 ≤ lo then lo
        else if h : k < bs.length then
          if isAsciiWs bs[k] then go k else k + 1
        else go k
  go bs.length

/-- Pure specification of `bytes::trim_ws`. -/
def bytesTrimWsSpec (bs : List UInt8) : List UInt8 :=
  let lo := ltrimWsIdx bs
  let hi := rtrimWsIdx bs lo
  subBytes bs lo hi

/-- Pure specification of one `bytes::tokenize_next` step over delimiter byte `delim`. -/
def bytesTokenizeNextSpec (bs : List UInt8) (delim : UInt8) :
    Option (List UInt8 × List UInt8) :=
  if bs.isEmpty then none
  else
    match bs.findIdx? (· == delim) with
    | some k => some (subBytes bs 0 k, subBytes bs (k + 1) bs.length)
    | none => some (bs, [])

/-! ## 2. Hare Core Types & PHOAS Definitions (`bytesMod`) -/

/-- Return type of `bytes_index_byte`: `(size | void)` matching upstream Hare `bytes::index`. -/
abbrev IndexResTy : HareTy := .tagged [.size, .void]

/-- Token step struct `{ tok: []u8, rest: []u8 }`. -/
abbrev TokenPairTy : HareTy :=
  .struct "token_pair" false [("tok", .slice .u8), ("rest", .slice .u8)]

/-- Return type of `bytes_tokenize_next`: `(TokenPair | done)`. -/
abbrev TokenResTy : HareTy := .tagged [TokenPairTy, .done]

/-- Export signatures of `bytesMod`. -/
abbrev bytesExports : List FnSig :=
  [ ([.slice .u8, .slice .u8], .bool)
  , ([.slice .u8, .slice .u8], .bool)
  , ([.slice .u8, .slice .u8], .bool)
  , ([.slice .u8, .u8], IndexResTy)
  , ([.slice .u8], .slice .u8)
  , ([.slice .u8, .u8], TokenResTy)
  ]

/-- Inline Hare predicate expression testing ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
def isAsciiWsExpr {V L F} {retTy : HareTy} (b : V .u8) : Expr V L F retTy .bool :=
  (.var b ==ₕ u8 0x20#8) ||ₕ (.var b ==ₕ u8 0x09#8) ||ₕ
    (.var b ==ₕ u8 0x0D#8) ||ₕ (.var b ==ₕ u8 0x0A#8)

def bytesEqualBody {V L F} :
    Tup V [.slice .u8, .slice .u8] → Expr V L F .bool .bool
  | (a, b, ()) =>
      letₕ na := .sliceLen (.var a);
      letₕ nb := .sliceLen (.var b);
      ifₕ (.var na !=ₕ .var nb) thenₕ bool_ false
      elseₕ
        .loop (size 0#64) fun _ lBrk i =>
          ifₕ (.var i <ₕ .var na) thenₕ
            letₕ ba := .sliceIndex (.var a) (.var i);
            letₕ bb := .sliceIndex (.var b) (.var i);
            ifₕ (.var ba !=ₕ .var bb) thenₕ
              Expr.break_ lBrk (bool_ false)
            elseₕ
              .var i +ₕ size 1#64
          elseₕ
            Expr.break_ lBrk (bool_ true)

def bytesHasPrefixBody {V L F} (fEqual : F [.slice .u8, .slice .u8] .bool) :
    Tup V [.slice .u8, .slice .u8] → Expr V L F .bool .bool
  | (s, pfx, ()) =>
      letₕ ns := .sliceLen (.var s);
      letₕ np := .sliceLen (.var pfx);
      ifₕ (.var ns <ₕ .var np) thenₕ bool_ false
      elseₕ
        letₕ head := .subslice (.var s) (size 0#64) (.var np);
        call2 fEqual (.var head) (.var pfx)

def bytesHasSuffixBody {V L F} (fEqual : F [.slice .u8, .slice .u8] .bool) :
    Tup V [.slice .u8, .slice .u8] → Expr V L F .bool .bool
  | (s, sfx, ()) =>
      letₕ ns := .sliceLen (.var s);
      letₕ nx := .sliceLen (.var sfx);
      ifₕ (.var ns <ₕ .var nx) thenₕ bool_ false
      elseₕ
        letₕ off := .var ns -ₕ .var nx;
        letₕ tail := .subslice (.var s) (.var off) (.var ns);
        call2 fEqual (.var tail) (.var sfx)

def bytesIndexByteBody {V L F} :
    Tup V [.slice .u8, .u8] → Expr V L F IndexResTy IndexResTy
  | (s, b, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (size 0#64) fun _ lBrk i =>
        ifₕ (.var i <ₕ .var n) thenₕ
          letₕ cur := .sliceIndex (.var s) (.var i);
          ifₕ (.var cur ==ₕ .var b) thenₕ
            Expr.break_ lBrk (.mkTagged .here (.var i))
          elseₕ
            .var i +ₕ size 1#64
        elseₕ
          Expr.break_ lBrk (.mkTagged (.there .here) Expr.voidLit)

def bytesTrimWsBody {V L F} :
    Tup V [.slice .u8] → Expr V L F (.slice .u8) (.slice .u8)
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      letₕ lo :=
        .loop (size 0#64) fun _ lBrk i =>
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ cur := .sliceIndex (.var s) (.var i);
            ifₕ isAsciiWsExpr cur thenₕ
              .var i +ₕ size 1#64
            elseₕ
              Expr.break_ lBrk (.var i)
          elseₕ
            Expr.break_ lBrk (.var i);
      letₕ hi :=
        .loop (.var n) fun _ lBrk j =>
          ifₕ (.var lo <ₕ .var j) thenₕ
            letₕ jm1 := .var j -ₕ size 1#64;
            letₕ cur := .sliceIndex (.var s) (.var jm1);
            ifₕ isAsciiWsExpr cur thenₕ
              .var jm1
            elseₕ
              Expr.break_ lBrk (.var j)
          elseₕ
            Expr.break_ lBrk (.var j);
      .subslice (.var s) (.var lo) (.var hi)

def bytesTokenizeNextBody {V L F} (fIndexByte : F [.slice .u8, .u8] IndexResTy) :
    Tup V [.slice .u8, .u8] → Expr V L F TokenResTy TokenResTy
  | (s, delim, ()) =>
      letₕ n := .sliceLen (.var s);
      ifₕ (.var n ==ₕ size 0#64) thenₕ
        .mkTagged (.there .here) Expr.doneLit
      elseₕ
        .match_ (call2 fIndexByte (.var s) (.var delim))
          (.cons (fun k =>
            letₕ tok := .subslice (.var s) (size 0#64) (.var k);
            letₕ rest := .subslice (.var s) (.var k +ₕ size 1#64) (.var n);
            .mkTagged .here (.mkStruct "token_pair" false
              (.cons (.var tok) (.cons (.var rest) .nil))))
            (.cons (fun _ =>
              letₕ empty := .subslice (.var s) (.var n) (.var n);
              .mkTagged .here (.mkStruct "token_pair" false
                (.cons (.var s) (.cons (.var empty) .nil))))
              .nil))

/-- Verified Hare Core `bytes` stdlib module (`equal`, `hasprefix`, `hassuffix`,
`index_byte`, `trim_ws`, `tokenize_next`). -/
def bytesMod : ClosedModule bytesExports :=
  fun _ _ _ =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := .bool) "bytes_equal"
      bytesEqualBody fun fEqual =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := .bool) "bytes_hasprefix"
      (bytesHasPrefixBody fEqual) fun fHasPrefix =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := .bool) "bytes_hassuffix"
      (bytesHasSuffixBody fEqual) fun fHasSuffix =>
    .letFn (as := [.slice .u8, .u8]) (r := IndexResTy) "bytes_index_byte"
      bytesIndexByteBody fun fIndexByte =>
    .letFn (as := [.slice .u8]) (r := .slice .u8) "bytes_trim_ws"
      bytesTrimWsBody fun fTrimWs =>
    .letFn (as := [.slice .u8, .u8]) (r := TokenResTy) "bytes_tokenize_next"
      (bytesTokenizeNextBody fIndexByte) fun fTokenizeNext =>
    .export_ (fEqual, fHasPrefix, fHasSuffix, fIndexByte, fTrimWs, fTokenizeNext, ())

/-- Compiled `LeanQbe.T.Module` for `bytesMod`. -/
def bytesTMod : LeanQbe.T.Module := bytesMod.toT

/-! ## 3. Exported Function Specifications (Total Abort-Freedom `A := False`) -/

def bytesEqualSpecFn : FnSpec [.slice .u8, .slice .u8] .bool :=
  fun (a, b, ()) m Q _ =>
    ∃ (as bs : List UInt8) (Ra Rb : Mem 64 → Prop),
      sliceBytes a as Ra m ∧ sliceBytes b bs Rb m ∧
      Q (bytesEqualSpec as bs) m

def bytesHasPrefixSpecFn : FnSpec [.slice .u8, .slice .u8] .bool :=
  fun (s, pfx, ()) m Q _ =>
    ∃ (ss ps : List UInt8) (Rs Rp : Mem 64 → Prop),
      sliceBytes s ss Rs m ∧ sliceBytes pfx ps Rp m ∧
      Q (bytesHasPrefixSpec ss ps) m

def bytesHasSuffixSpecFn : FnSpec [.slice .u8, .slice .u8] .bool :=
  fun (s, sfx, ()) m Q _ =>
    ∃ (ss xs : List UInt8) (Rs Rx : Mem 64 → Prop),
      sliceBytes s ss Rs m ∧ sliceBytes sfx xs Rx m ∧
      Q (bytesHasSuffixSpec ss xs) m

def bytesIndexByteSpecFn : FnSpec [.slice .u8, .u8] IndexResTy :=
  fun (s, b, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      match bytesIndexByteSpec bs (UInt8.ofBitVec b) with
      | some k => Q (ValTagged.inj (ts := [.size, .void]) .here (BitVec.ofNat 64 k)) m
      | none => Q (ValTagged.inj (ts := [.size, .void]) (.there .here) ()) m

def bytesTrimWsSpecFn : FnSpec [.slice .u8] (.slice .u8) :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      ∀ s' : SliceVal,
        (∃ R', sliceBytes s' (bytesTrimWsSpec bs) R' m) →
        Q s' m

def bytesTokenizeNextSpecFn : FnSpec [.slice .u8, .u8] TokenResTy :=
  fun (s, delim, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      match bytesTokenizeNextSpec bs (UInt8.ofBitVec delim) with
      | none => Q (ValTagged.inj (ts := [TokenPairTy, .done]) (.there .here) ()) m
      | some (tokBs, restBs) =>
          ∀ tokS restS : SliceVal,
            (∃ Rt, sliceBytes tokS tokBs Rt m) →
            (∃ Rr, sliceBytes restS restBs Rr m) →
            Q (ValTagged.inj (ts := [TokenPairTy, .done]) .here (tokS, restS, ())) m

/-- Combined export specification tuple for `bytesMod`. -/
def bytesSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) bytesExports :=
  ( bytesEqualSpecFn
  , bytesHasPrefixSpecFn
  , bytesHasSuffixSpecFn
  , bytesIndexByteSpecFn
  , bytesTrimWsSpecFn
  , bytesTokenizeNextSpecFn
  , ()
  )

/-- Inline constant-byte-sequence comparison at `s[off + k .. off + k + pat.length]`. -/
def checkBytesAtExpr {V L F} {r : HareTy} (s : V (.slice .u8)) (off : V .size) (k : Nat) :
    List UInt8 → Expr V L F r .bool
  | [] => bool_ true
  | [b] => .sliceIndex (.var s) (.var off +ₕ size (BitVec.ofNat 64 k)) ==ₕ u8 b.toBitVec
  | b :: b' :: rest =>
      (.sliceIndex (.var s) (.var off +ₕ size (BitVec.ofNat 64 k)) ==ₕ u8 b.toBitVec) &&ₕ
        checkBytesAtExpr s off (k + 1) (b' :: rest)

end

/-! ## 4. Shared `sliceBytes` Separation-Logic Lemmas -/

public section

theorem bitVec_ofNat_u8_toNat (b : UInt8) :
    BitVec.ofNat 8 b.toNat = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ui8_ofBitVec_toBitVec (b : UInt8) : UInt8.ofBitVec b.toBitVec = b := rfl

theorem bitVec_ofBitVec_u8 (x : BitVec 8) : (UInt8.ofBitVec x).toBitVec = x := rfl

theorem subBytes_length {bs : List UInt8} {lo hi : Nat}
    (hlo : lo ≤ hi) (hhi : hi ≤ bs.length) :
    (subBytes bs lo hi).length = hi - lo := by
  simp only [subBytes, List.length_take, List.length_drop]
  omega

theorem subBytes_getElem {bs : List UInt8} {lo hi i : Nat}
    (hlo : lo ≤ hi) (hhi : hi ≤ bs.length) (hi' : i < (subBytes bs lo hi).length) :
    (subBytes bs lo hi)[i] = bs[lo + i]'(by
      rw [subBytes_length hlo hhi] at hi'; omega) := by
  simp only [subBytes, List.getElem_take, List.getElem_drop]

theorem subBytes_full (bs : List UInt8) : subBytes bs 0 bs.length = bs := by
  simp [subBytes]

theorem subBytes_empty {bs : List UInt8} {lo : Nat} : subBytes bs lo lo = [] := by
  simp [subBytes]

theorem sliceBytes_len_lt {s : SliceVal} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : sliceBytes s bs R m) : bs.length < 2 ^ 64 := by
  have := h.1
  have := s.len.isLt
  omega

/-- Bounds-checked `[]u8` element load from `sliceBytes`. -/
theorem sliceBytes_load {s : SliceVal} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {i : BitVec 64} (hs : sliceBytes s bs R m) (hi : i.toNat < s.len.toNat) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      loadHare m .u8 (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.u8.stride)) =
        some (bs[i.toNat]'(by rw [← hs.1]; exact hi)).toBitVec := by
  rcases s with ⟨data, len, cap⟩
  rcases hs with ⟨hlen, hdata⟩
  dsimp only at hlen hdata hi ⊢
  have hlt : i.toNat < bs.length := by omega
  cases data with
  | none =>
      rcases hdata with ⟨rfl, _⟩
      simp at hlt
  | some p =>
      rcases hdata with ⟨hbound, hm⟩
      refine ⟨p, rfl, ?_⟩
      change loadVal m i8 (p.addr + BitVec.ofNat 64 (i.toNat * 1)) = _
      rw [Nat.mul_one, LeanQbe.T.load_bytes_at hlt (by omega) hm, bitVec_ofNat_u8_toNat]

/-- Bounds-checked `[]u8` subslice preserves `sliceBytes` on `subBytes bs lo hi`. -/
theorem sliceBytes_subslice {s : SliceVal} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {lo hi : BitVec 64} (hs : sliceBytes s bs R m)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ s.len.toNat) :
    match s.data with
    | none =>
        lo = 0#64 ∧ hi = 0#64 ∧
          ∃ R', sliceBytes ⟨none, 0#64, s.cap⟩ (subBytes bs lo.toNat hi.toNat) R' m
    | some p =>
        let addr' := p.addr + BitVec.ofNat 64 (lo.toNat * HareTy.u8.stride)
        ∃ R', sliceBytes ⟨nullablePtrOfAddr addr', hi - lo, s.cap - lo⟩
          (subBytes bs lo.toNat hi.toNat) R' m := by
  rcases s with ⟨data, len, cap⟩
  rcases hs with ⟨hlen, hdata⟩
  dsimp only at hlen hdata hhi ⊢
  have hhiB : hi.toNat ≤ bs.length := by omega
  cases data with
  | none =>
      rcases hdata with ⟨rfl, hR⟩
      have hlenZero : ([] : List UInt8).length = 0 := rfl
      have hhi0Nat : hi.toNat = 0 := by omega
      have hlo0Nat : lo.toNat = 0 := by omega
      have hlo0 : lo = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hlo0Nat)
      have hhi0 : hi = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hhi0Nat)
      refine ⟨hlo0, hhi0, R, ?_⟩
      subst hlo0; subst hhi0
      exact ⟨by simp [subBytes], rfl, hR⟩
  | some p =>
      rcases hdata with ⟨hbound, hm⟩
      have hpPos : 0 < p.addr.toNat :=
        Nat.pos_of_ne_zero fun h0 => p.ne_zero (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hmul : lo.toNat * HareTy.u8.stride = lo.toNat := Nat.mul_one _
      have haddrNat : (p.addr + BitVec.ofNat 64 lo.toNat).toNat = p.addr.toNat + lo.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hne0 : p.addr + BitVec.ofNat 64 lo.toNat ≠ 0#64 := by
        intro h0
        have h1 := congrArg BitVec.toNat h0
        rw [haddrNat] at h1
        simp at h1
        omega
      let p' : NonNullPtr := ⟨p.addr + BitVec.ofNat 64 lo.toNat, hne0⟩
      have hsplit : bs =
          bs.take lo.toNat ++ (subBytes bs lo.toNat hi.toNat ++ bs.drop hi.toNat) := by
        have h1 : bs.drop lo.toNat =
            (bs.drop lo.toNat).take (hi.toNat - lo.toNat) ++
              (bs.drop lo.toNat).drop (hi.toNat - lo.toNat) :=
          (List.take_append_drop (hi.toNat - lo.toNat) (bs.drop lo.toNat)).symm
        rw [List.drop_drop, Nat.add_sub_cancel' hlo] at h1
        calc bs = bs.take lo.toNat ++ bs.drop lo.toNat := (List.take_append_drop lo.toNat bs).symm
          _ = bs.take lo.toNat ++ (subBytes bs lo.toNat hi.toNat ++ bs.drop hi.toNat) := by
              unfold subBytes; rw [← h1]
      have hlenTake : (bs.take lo.toNat).length = lo.toNat :=
        List.length_take_of_le (by omega)
      have hlenSub : (subBytes bs lo.toNat hi.toNat).length = hi.toNat - lo.toNat :=
        subBytes_length hlo hhiB
      have heqBytes : bytes p.addr bs =
          (bytes p.addr (bs.take lo.toNat) ⋆
            (bytes p'.addr (subBytes bs lo.toNat hi.toNat) ⋆
              bytes (p'.addr + BitVec.ofNat 64 (hi.toNat - lo.toNat)) (bs.drop hi.toNat))) := by
        change Eq (bs.At p.addr) = _
        conv => lhs; rw [hsplit]
        rw [LeanQbe.T.eq_append_At p.addr (bs.take lo.toNat)
              (subBytes bs lo.toNat hi.toNat ++ bs.drop hi.toNat)
              (by simp [hlenTake, hlenSub]; omega),
            hlenTake,
            LeanQbe.T.eq_append_At (p.addr + BitVec.ofNat 64 lo.toNat)
              (subBytes bs lo.toNat hi.toNat) (bs.drop hi.toNat)
              (by simp [hlenSub]; omega),
            hlenSub]
        rfl
      have hm' : (bytes p'.addr (subBytes bs lo.toNat hi.toNat) ⋆
          (bytes p.addr (bs.take lo.toNat) ⋆
            bytes (p'.addr + BitVec.ofNat 64 (hi.toNat - lo.toNat)) (bs.drop hi.toNat) ⋆ R)) m := by
        rw [heqBytes] at hm
        exact LeanQbe.T.sep_cast hm (by ac_rfl)
      refine ⟨bytes p.addr (bs.take lo.toNat) ⋆
          bytes (p'.addr + BitVec.ofNat 64 (hi.toNat - lo.toNat)) (bs.drop hi.toNat) ⋆ R, ?_⟩
      dsimp only [sliceBytes]
      have hsubLen : (hi - lo).toNat = (subBytes bs lo.toNat hi.toNat).length := by
        rw [hlenSub, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlo)]
      rw [hmul, nullablePtrOfAddr]
      simp only [hne0, ↓reduceDIte]
      exact ⟨hsubLen, by rw [haddrNat, hlenSub]; omega, hm'⟩

private theorem list_set_split {α : Type} :
    ∀ (bs : List α) (k : Nat) (v : α), k < bs.length →
      bs.set k v = bs.take k ++ ([v] ++ bs.drop (k + 1))
  | [], _, _, h => by simp at h
  | _ :: tl, 0, v, _ => rfl
  | hd :: tl, k + 1, v, h => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (hd :: ·) (list_set_split tl k v (by simpa using h))

private theorem byte1_eq_bytes_u8 (a : BitVec 64) (u : UInt8) :
    byte1 a (u.toBitVec.setWidth 64) = bytes a [u] := by
  unfold byte1 bytes
  have hsw : (u.toBitVec.setWidth 64).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := u.toNat_lt; omega)]
    rfl
  rw [hsw, LeanQbe.T.toBytes_u8]

/-- Bounds-checked `[]u8` byte store updates `sliceBytes` at index `i`. -/
theorem sliceBytes_store {s : SliceVal} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {i : BitVec 64} (b : BitVec 8) (hs : sliceBytes s bs R m) (hi : i.toNat < s.len.toNat) :
    ∃ p : NonNullPtr,
      s.data = some p ∧
      storeOkHare m .u8 (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.u8.stride)) b ∧
      sliceBytes s (bs.set i.toNat (UInt8.ofBitVec b)) R
        (storeMemHare m .u8 (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.u8.stride)) b) := by
  rcases s with ⟨data, len, cap⟩
  rcases hs with ⟨hlen, hdata⟩
  dsimp only at hlen hdata hi ⊢
  have hlt : i.toNat < bs.length := by omega
  cases data with
  | none =>
      rcases hdata with ⟨rfl, _⟩
      simp at hlt
  | some p =>
      rcases hdata with ⟨hbound, hm⟩
      let a := p.addr + BitVec.ofNat 64 i.toNat
      have hsplit1 : bs = bs.take i.toNat ++ ([bs[i.toNat]] ++ bs.drop (i.toNat + 1)) := by
        rw [List.singleton_append, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have hsplit2 : bs.set i.toNat (UInt8.ofBitVec b) =
          bs.take i.toNat ++ ([UInt8.ofBitVec b] ++ bs.drop (i.toNat + 1)) :=
        list_set_split bs i.toNat (UInt8.ofBitVec b) hlt
      have hlenTake : (bs.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
      have hdecomp : ∀ (u : UInt8) (xs : List UInt8),
          xs = bs.take i.toNat ++ ([u] ++ bs.drop (i.toNat + 1)) →
          bytes p.addr xs =
            (byte1 a (u.toBitVec.setWidth 64) ⋆
              (bytes p.addr (bs.take i.toNat) ⋆
                bytes (a + 1#64) (bs.drop (i.toNat + 1)))) := by
        intro u xs hxs
        change Eq (xs.At p.addr) = _
        rw [hxs,
          LeanQbe.T.eq_append_At p.addr (bs.take i.toNat) ([u] ++ bs.drop (i.toNat + 1))
            (by simp [hlenTake]; omega),
          hlenTake,
          LeanQbe.T.eq_append_At a [u] (bs.drop (i.toNat + 1)) (by simp; omega),
          List.length_singleton]
        change (bytes p.addr (bs.take i.toNat) ⋆
            (bytes a [u] ⋆ bytes (a + 1#64) (bs.drop (i.toNat + 1)))) = _
        rw [← byte1_eq_bytes_u8 a u]
        ac_rfl
      have hmCell : (byte1 a (bs[i.toNat].toBitVec.setWidth 64) ⋆
          ((bytes p.addr (bs.take i.toNat) ⋆ bytes (a + 1#64) (bs.drop (i.toNat + 1))) ⋆ R)) m := by
        rw [hdecomp bs[i.toNat] bs hsplit1] at hm
        exact LeanQbe.T.sep_cast hm (by ac_rfl)
      obtain ⟨hok, hmAfter⟩ := LeanQbe.T.store_byte1 b hmCell
      have hmNew : (bytes p.addr (bs.set i.toNat (UInt8.ofBitVec b)) ⋆ R)
          (storeMem m i8 a b) := by
        rw [hdecomp (UInt8.ofBitVec b) (bs.set i.toNat (UInt8.ofBitVec b)) hsplit2]
        rw [bitVec_ofBitVec_u8]
        exact LeanQbe.T.sep_cast hmAfter (by ac_rfl)
      have hmul : i.toNat * HareTy.u8.stride = i.toNat := Nat.mul_one _
      refine ⟨p, rfl, ?_, ?_⟩
      · change storeOk m i8 (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.u8.stride))
        rw [hmul]; exact hok
      · refine ⟨by rw [List.length_set]; exact hlen, ?_⟩
        dsimp only
        refine ⟨by rw [List.length_set]; exact hbound, ?_⟩
        change (bytes p.addr (bs.set i.toNat (UInt8.ofBitVec b)) ⋆ R)
          (storeMem m i8 (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.u8.stride)) b)
        rw [hmul]; exact hmNew

/-! ## 5. Pure Specification Equivalence Helpers -/

private theorem bytesEqual_loop_iff {as bs : List UInt8} (hlen : as.length = bs.length) :
    ((as == bs) = true ↔ ∀ j (hj : j < as.length), as[j] = bs[j]'(by omega)) := by
  constructor
  · intro h j hj
    have heq : as = bs := eq_of_beq h
    subst heq; rfl
  · intro hall
    have heq : as = bs := List.ext_getElem hlen (fun i h1 _ => hall i h1)
    subst heq; simp

private theorem hasPrefix_iff_subBytes {ss ps : List UInt8} (hle : ps.length ≤ ss.length) :
    ps.isPrefixOf ss = (subBytes ss 0 ps.length == ps) := by
  have h1 : ps.isPrefixOf ss = true ↔ ps <+: ss := List.isPrefixOf_iff_prefix
  have h2 : (subBytes ss 0 ps.length == ps) = true ↔ ss.take ps.length = ps := by
    simp [subBytes]
  apply Bool.eq_iff_iff.mpr
  rw [h1, h2]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro htake
    refine ⟨ss.drop ps.length, ?_⟩
    conv => rhs; rw [← List.take_append_drop ps.length ss]
    rw [htake]

private theorem hasSuffix_iff_subBytes {ss xs : List UInt8} (hle : xs.length ≤ ss.length) :
    xs.isSuffixOf ss = (subBytes ss (ss.length - xs.length) ss.length == xs) := by
  have hsub : subBytes ss (ss.length - xs.length) ss.length = ss.drop (ss.length - xs.length) := by
    simp only [subBytes]
    exact List.take_of_length_le (by simp)
  rw [hsub]
  apply Bool.eq_iff_iff.mpr
  rw [List.isSuffixOf_iff_suffix, beq_iff_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hdrop
    refine ⟨ss.take (ss.length - xs.length), ?_⟩
    conv => rhs; rw [← List.take_append_drop (ss.length - xs.length) ss]
    rw [hdrop]

private theorem findIdx?_eq_of_prefix_ne {bs : List UInt8} {p : UInt8 → Bool} {k : Nat}
    (hk : k ≤ bs.length) (hpre : ∀ j (hj : j < k), p (bs[j]'(by omega)) = false) :
    bs.findIdx? p = ((bs.drop k).findIdx? p).map (· + k) := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
      cases bs with
      | nil => simp at hk
      | cons hd tl =>
          have hhd : p hd = false := hpre 0 (Nat.zero_lt_succ k)
          simp only [List.findIdx?_cons, hhd, Bool.false_eq_true, ↓reduceIte,
            List.drop_succ_cons]
          rw [ih (by simpa using hk) (fun j hj => hpre (j + 1) (by omega))]
          cases (tl.drop k).findIdx? p with
          | none => rfl
          | some m =>
              simp only [Option.map_some]
              exact congrArg some (by omega)

private theorem findIdx?_eq_some_of_hit {bs : List UInt8} {p : UInt8 → Bool} {k : Nat}
    (hk : k < bs.length) (hpre : ∀ j (hj : j < k), p (bs[j]'(by omega)) = false)
    (hhit : p bs[k] = true) :
    bs.findIdx? p = some k := by
  rw [findIdx?_eq_of_prefix_ne (Nat.le_of_lt hk) hpre]
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.findIdx?_cons, hhit, ↓reduceIte, Option.map_some, Nat.zero_add]

private theorem findIdx?_eq_none_of_all {bs : List UInt8} {p : UInt8 → Bool}
    (hall : ∀ j (hj : j < bs.length), p bs[j] = false) :
    bs.findIdx? p = none := by
  rw [findIdx?_eq_of_prefix_ne (Nat.le_refl bs.length) (fun j hj => hall j hj)]
  simp

private theorem rtrimWsIdx_go_eq {bs : List UInt8} {lo : Nat} :
    ∀ {k : Nat}, lo ≤ k → k ≤ bs.length →
      (∀ j, k ≤ j → (hj : j < bs.length) → isAsciiWs bs[j] = true) →
      rtrimWsIdx bs lo = rtrimWsIdx.go bs lo k := by
  intro k hlo hk hall
  unfold rtrimWsIdx
  have step : ∀ d, k + d ≤ bs.length →
      (∀ j, k ≤ j → (hj : j < bs.length) → isAsciiWs bs[j] = true) →
      rtrimWsIdx.go bs lo (k + d) = rtrimWsIdx.go bs lo k := by
    intro d hd ha
    induction d with
    | zero => rfl
    | succ d ih =>
        rw [Nat.add_succ]
        conv => lhs; unfold rtrimWsIdx.go
        have h1 : ¬ k + d + 1 ≤ lo := by omega
        have h2 : k + d < bs.length := by omega
        have hws : isAsciiWs bs[k + d] = true := ha (k + d) (by omega) h2
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hws]
        exact ih (by omega)
  have heq : k + (bs.length - k) = bs.length := by omega
  rw [← heq]
  exact step (bs.length - k) (by omega) hall

private theorem rtrimWsIdx_eq_of_stop {bs : List UInt8} {lo k : Nat}
    (hlo : lo < k) (hk : k ≤ bs.length)
    (hsuf : ∀ j, k ≤ j → (hj : j < bs.length) → isAsciiWs bs[j] = true)
    (hnon : isAsciiWs (bs[k - 1]'(by omega)) = false) :
    rtrimWsIdx bs lo = k := by
  rw [rtrimWsIdx_go_eq (by omega) hk hsuf]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  conv => lhs; unfold rtrimWsIdx.go
  have h1 : ¬ k' + 1 ≤ lo := by omega
  have h2 : k' < bs.length := by omega
  have hnon' : isAsciiWs bs[k'] = false := by simpa using hnon
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hnon', Bool.false_eq_true]

private theorem rtrimWsIdx_eq_lo {bs : List UInt8} {lo : Nat} (hlo : lo ≤ bs.length)
    (hsuf : ∀ j, lo ≤ j → (hj : j < bs.length) → isAsciiWs bs[j] = true) :
    rtrimWsIdx bs lo = lo := by
  rw [rtrimWsIdx_go_eq (Nat.le_refl lo) hlo hsuf]
  cases lo with
  | zero => rfl
  | succ m =>
      conv => lhs; unfold rtrimWsIdx.go
      simp

private theorem isAsciiWs_ofBitVec (b : BitVec 8) :
    isAsciiWs (UInt8.ofBitVec b) =
      ((b == 0x20#8) || (b == 0x09#8) || (b == 0x0D#8) || (b == 0x0A#8)) := by
  have h : ∀ (x : BitVec 8) (n : UInt8),
      (UInt8.ofBitVec x == n) = (x == n.toBitVec) := by
    intro x n
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro hx; rw [← hx]
    · intro hx; exact UInt8.toBitVec_inj.mp hx
  unfold isAsciiWs
  rw [h b 0x20, h b 0x09, h b 0x0D, h b 0x0A]
  rfl

theorem isAsciiWsExpr_wp {retTy : HareTy} {Q : Post .bool} {R : Post retTy} {A : AbortPost}
    (b : BitVec 8) (m : Mem 64) (hq : Q (isAsciiWs (UInt8.ofBitVec b)) m) :
    Expr.Wp [] Q R A (isAsciiWsExpr (V := Val) (L := Label) (F := FnSpec) b) m := by
  unfold isAsciiWsExpr Expr.or_
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  rw [isAsciiWs_ofBitVec] at hq
  cases hb1 : (b == 0x20#8) <;> cases hb2 : (b == 0x09#8) <;>
    cases hb3 : (b == 0x0D#8) <;> cases hb4 : (b == 0x0A#8) <;>
    simp_all

/-! ## 6. Per-Function Well-Formedness & WP Proofs (`<= std3`) -/

theorem vt_get_here {t : HareTy} {ts : List HareTy} (p : Val t × ValTuple ts) :
    ValTuple.get (ts := t :: ts) p .here = p.1 := rfl

theorem vt_get_there {t u : HareTy} {ts : List HareTy} (p : Val t × ValTuple ts)
    (m : Member u ts) :
    ValTuple.get (ts := t :: ts) p (.there m) = ValTuple.get p.2 m := rfl

theorem isAsciiWsExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (isAsciiWsExpr b₁) (isAsciiWsExpr b₂) := by
  unfold isAsciiWsExpr Expr.or_
  refine Expr.Wf.if_ (Expr.Wf.binop _ (.var hb) (.const _)) (.const _)
    (Expr.Wf.if_ (Expr.Wf.binop _ (.var hb) (.const _)) (.const _)
      (Expr.Wf.if_ (Expr.Wf.binop _ (.var hb) (.const _)) (.const _)
        (Expr.Wf.binop _ (.var hb) (.const _))))

theorem bytesEqualBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .slice .u8]) (xs₂ : Tup V₂ [.slice .u8, .slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesEqualBody xs₁) (bytesEqualBody xs₂) := by
  rcases xs₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases xs₂ with ⟨a₂, b₂, ⟨⟩⟩
  unfold bytesEqualBody; hare_wf

private theorem bytesHasPrefixBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.slice .u8, .slice .u8] .bool} {f₂ : F₂ [.slice .u8, .slice .u8] .bool}
    (hf : ⟨([.slice .u8, .slice .u8], .bool), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8, .slice .u8]) (xs₂ : Tup V₂ [.slice .u8, .slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesHasPrefixBody f₁ xs₁) (bytesHasPrefixBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, p₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, p₂, ⟨⟩⟩
  unfold bytesHasPrefixBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by simp [Tup.zip]))) (fun _ _ =>
    Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by simp [Tup.zip]))) (fun _ _ =>
      Expr.Wf.if_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip])))
        (.const _)
        (Expr.Wf.let_ (Expr.Wf.subslice (.var (by simp [Tup.zip])) (.const _)
            (.var (by simp [Tup.zip]))) (fun _ _ =>
          Expr.Wf.call hf (.cons (.var (by simp [Tup.zip]))
            (.cons (.var (by simp [Tup.zip])) .nil))))))

private theorem bytesHasSuffixBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.slice .u8, .slice .u8] .bool} {f₂ : F₂ [.slice .u8, .slice .u8] .bool}
    (hf : ⟨([.slice .u8, .slice .u8], .bool), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8, .slice .u8]) (xs₂ : Tup V₂ [.slice .u8, .slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesHasSuffixBody f₁ xs₁) (bytesHasSuffixBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, x₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, x₂, ⟨⟩⟩
  unfold bytesHasSuffixBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by simp [Tup.zip]))) (fun _ _ =>
    Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by simp [Tup.zip]))) (fun _ _ =>
      Expr.Wf.if_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip])))
        (.const _)
        (Expr.Wf.let_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip])))
          (fun _ _ =>
          Expr.Wf.let_ (Expr.Wf.subslice (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip]))
              (.var (by simp [Tup.zip]))) (fun _ _ =>
            Expr.Wf.call hf (.cons (.var (by simp [Tup.zip]))
              (.cons (.var (by simp [Tup.zip])) .nil)))))))

private theorem bytesIndexByteBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .u8]) (xs₂ : Tup V₂ [.slice .u8, .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesIndexByteBody xs₁) (bytesIndexByteBody xs₂) := by
  rcases xs₁ with ⟨s₁, b₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, b₂, ⟨⟩⟩
  unfold bytesIndexByteBody; hare_wf

private theorem bytesTrimWsBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesTrimWsBody xs₁) (bytesTrimWsBody xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold bytesTrimWsBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (Expr.Wf.var (by simp [Tup.zip]))) (fun n₁ n₂ => ?_)
  refine Expr.Wf.let_ (Expr.Wf.loop (.const _) (fun _ _ lB₁ lB₂ i₁ i₂ => ?_)) (fun lo₁ lo₂ => ?_)
  · refine Expr.Wf.if_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip]))) ?_
      (Expr.Wf.jump (by simp) (.var (by simp [Tup.zip])))
    refine Expr.Wf.let_ (Expr.Wf.sliceIndex (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip])))
      (fun c₁ c₂ => Expr.Wf.if_ (isAsciiWsExpr_wf (by simp [Tup.zip]))
        (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.const _))
        (Expr.Wf.jump (by simp) (.var (by simp [Tup.zip]))))
  · refine Expr.Wf.let_ (Expr.Wf.loop (.var (by simp [Tup.zip])) (fun _ _ lB₁ lB₂ j₁ j₂ => ?_))
      (fun hi₁ hi₂ => Expr.Wf.subslice (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip]))
        (.var (by simp [Tup.zip])))
    refine Expr.Wf.if_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip]))) ?_
      (Expr.Wf.jump (by simp) (.var (by simp [Tup.zip])))
    refine Expr.Wf.let_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.const _)) (fun jm₁ jm₂ =>
      Expr.Wf.let_ (Expr.Wf.sliceIndex (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip])))
        (fun c₁ c₂ => Expr.Wf.if_ (isAsciiWsExpr_wf (by simp [Tup.zip]))
          (.var (by simp [Tup.zip]))
          (Expr.Wf.jump (by simp) (.var (by simp [Tup.zip])))))

private theorem bytesTokenizeNextBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.slice .u8, .u8] IndexResTy} {f₂ : F₂ [.slice .u8, .u8] IndexResTy}
    (hf : ⟨([.slice .u8, .u8], IndexResTy), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8, .u8]) (xs₂ : Tup V₂ [.slice .u8, .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (bytesTokenizeNextBody f₁ xs₁) (bytesTokenizeNextBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, d₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, d₂, ⟨⟩⟩
  unfold bytesTokenizeNextBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by simp [Tup.zip]))) (fun _ _ =>
    Expr.Wf.if_ (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.const _))
      (Expr.Wf.cast _ (.const _))
      (Expr.Wf.match_
        (Expr.Wf.call hf (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))
        (.cons (fun _ _ =>
          Expr.Wf.let_ (Expr.Wf.subslice (.var (by simp [Tup.zip])) (.const _)
              (.var (by simp [Tup.zip]))) (fun _ _ =>
            Expr.Wf.let_ (Expr.Wf.subslice (.var (by simp [Tup.zip]))
                (Expr.Wf.binop _ (.var (by simp [Tup.zip])) (.const _))
                (.var (by simp [Tup.zip]))) (fun _ _ =>
              Expr.Wf.cast _ (Expr.Wf.mkStruct _ _
                (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil))))))
          (.cons (fun _ _ =>
            Expr.Wf.let_ (Expr.Wf.subslice (.var (by simp [Tup.zip]))
                (.var (by simp [Tup.zip])) (.var (by simp [Tup.zip]))) (fun _ _ =>
              Expr.Wf.cast _ (Expr.Wf.mkStruct _ _
                (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))))
            .nil))))

theorem bytesMod_wf : bytesMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold bytesMod
  refine Module.Wf.letFn _ bytesEqualBody_wf fun fEq₁ fEq₂ => ?_
  refine Module.Wf.letFn _ (bytesHasPrefixBody_wf (by simp)) fun fPfx₁ fPfx₂ => ?_
  refine Module.Wf.letFn _ (bytesHasSuffixBody_wf (by simp)) fun fSfx₁ fSfx₂ => ?_
  refine Module.Wf.letFn _ bytesIndexByteBody_wf fun fIdx₁ fIdx₂ => ?_
  refine Module.Wf.letFn _ bytesTrimWsBody_wf fun fTrim₁ fTrim₂ => ?_
  refine Module.Wf.letFn _ (bytesTokenizeNextBody_wf (by simp)) fun fTok₁ fTok₂ => ?_
  refine Module.Wf.export_ ?_
  exact TRel.cons (by simp) (TRel.cons (by simp) (TRel.cons (by simp)
    (TRel.cons (by simp) (TRel.cons (by simp) (TRel.cons (by simp) .nil)))))

theorem bytesEqualBody_wp :
    ∀ args m Q A, bytesEqualSpecFn args m Q A → Func.wpBody bytesEqualBody args m Q A := by
  rintro ⟨a, b, ⟨⟩⟩ m Q A ⟨as, bs, Ra, Rb, ha, hb, hQ⟩
  have hlenA := ha.1; have hlenB := hb.1
  unfold Func.wpBody bytesEqualBody
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hne
    have hlenNe : as.length ≠ bs.length := by
      have h1 : a.len ≠ b.len := by simpa using hne
      intro heq
      exact h1 (BitVec.eq_of_toNat_eq (by omega))
    have hfalse : bytesEqualSpec as bs = false := by
      unfold bytesEqualSpec
      cases h : (as == bs)
      · rfl
      · exact absurd (congrArg List.length (eq_of_beq h)) hlenNe
    rwa [hfalse] at hQ
  · intro heq
    have hlenEq : as.length = bs.length := by
      have h1 : a.len = b.len := by simpa using heq
      rw [← hlenA, ← hlenB, h1]
    intro Inv hclosed
    have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = as.length),
        (∀ j (hj : j < i.toNat), as[j]'(by omega) = bs[j]'(by omega)) →
        Inv i m := by
      intro d
      induction d with
      | zero =>
          intro i hid hpre
          apply hclosed
          have hnlt : ¬ i.toNat < a.len.toNat := by omega
          have hult : i.ult a.len = false := by simpa [BitVec.ult] using hnlt
          refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
          have htrue : bytesEqualSpec as bs = true :=
            (bytesEqual_loop_iff hlenEq).mpr (fun j hj => hpre j (by omega))
          rwa [htrue] at hQ
      | succ d ih =>
          intro i hid hpre
          apply hclosed
          have hlt : i.toNat < a.len.toNat := by omega
          have hltB : i.toNat < b.len.toNat := by omega
          have hult : i.ult a.len = true := by simpa [BitVec.ult] using hlt
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
          simp only [hlt, hltB, ↓reduceIte]
          obtain ⟨pa, hpa, hloadA⟩ := sliceBytes_load ha hlt
          obtain ⟨pb, hpb, hloadB⟩ := sliceBytes_load hb hltB
          refine ⟨pa, _, hpa, hloadA, pb, _, hpb, hloadB, ?_, ?_⟩
          · intro hdiff
            have hneByte : as[i.toNat]'(by omega) ≠ bs[i.toNat]'(by omega) := by
              have hbv : (as[i.toNat]'(by omega)).toBitVec ≠ (bs[i.toNat]'(by omega)).toBitVec := by
                simpa using hdiff
              intro he; exact hbv (congrArg UInt8.toBitVec he)
            have hfalse : bytesEqualSpec as bs = false := by
              unfold bytesEqualSpec
              cases h : (as == bs)
              · rfl
              · have heqL : as = bs := eq_of_beq h
                subst heqL; exact absurd rfl hneByte
            rwa [hfalse] at hQ
          · intro hsame
            have heqByte : as[i.toNat]'(by omega) = bs[i.toNat]'(by omega) := by
              have hbv : (as[i.toNat]'(by omega)).toBitVec = (bs[i.toNat]'(by omega)).toBitVec := by
                simpa using hsame
              exact UInt8.toBitVec_inj.mp hbv
            have hbound : as.length < 2 ^ 64 := sliceBytes_len_lt ha
            have hi' : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            refine ih (i + 1#64) (by omega) (fun j hj => ?_)
            by_cases hji : j = i.toNat
            · subst hji; exact heqByte
            · exact hpre j (by omega)
    exact hinv as.length 0#64 (by simp) (fun j hj => by simp at hj)

private theorem bytesHasPrefixBody_wp :
    ∀ args m Q A, bytesHasPrefixSpecFn args m Q A →
      Func.wpBody (bytesHasPrefixBody bytesEqualSpecFn) args m Q A := by
  rintro ⟨s, pfx, ⟨⟩⟩ m Q A ⟨ss, ps, Rs, Rp, hs, hp, hQ⟩
  have hlenS := hs.1; have hlenP := hp.1
  unfold Func.wpBody bytesHasPrefixBody
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt
    have hlenLt : ss.length < ps.length := by
      have : s.len.toNat < pfx.len.toNat := by simpa [BitVec.ult] using hlt
      omega
    have hfalse : bytesHasPrefixSpec ss ps = false := by
      unfold bytesHasPrefixSpec
      cases h : ps.isPrefixOf ss
      · rfl
      · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp h
        have := congrArg List.length ht
        simp at this; omega
    rwa [hfalse] at hQ
  · intro hnlt
    have hle : pfx.len.toNat ≤ s.len.toNat := by
      have : ¬ s.len.toNat < pfx.len.toNat := by simpa [BitVec.ult] using hnlt
      omega
    have hleL : ps.length ≤ ss.length := by omega
    have hbd : (0#64 : BitVec 64).toNat ≤ pfx.len.toNat ∧ pfx.len.toNat ≤ s.len.toNat :=
      ⟨Nat.zero_le _, hle⟩
    simp only [hbd, and_self, ↓reduceIte]
    have hsub := sliceBytes_subslice hs (lo := 0#64) (hi := pfx.len) (Nat.zero_le _) hle
    have hspecEq : bytesEqualSpec (subBytes ss 0 ps.length) ps = bytesHasPrefixSpec ss ps := by
      unfold bytesEqualSpec bytesHasPrefixSpec
      rw [hasPrefix_iff_subBytes hleL]
    cases hsd : s.data with
    | none =>
        rw [hsd] at hsub
        rcases hsub with ⟨_, hplen0, R', hsubBytes⟩
        refine ⟨trivial, hplen0, fun v m' => v = bytesHasPrefixSpec ss ps ∧ m' = m,
          fun _ _ => False, ?_, fun _ _ ⟨hv, hm⟩ => hm ▸ hv ▸ hQ, fun _ _ h => h.elim⟩
        refine ⟨subBytes ss 0 ps.length, ps, R', Rp, ?_, hp, ⟨hspecEq, rfl⟩⟩
        simpa [hlenP] using hsubBytes
    | some p =>
        rw [hsd] at hsub
        obtain ⟨R', hsubBytes⟩ := hsub
        refine ⟨fun v m' => v = bytesHasPrefixSpec ss ps ∧ m' = m,
          fun _ _ => False, ?_, fun _ _ ⟨hv, hm⟩ => hm ▸ hv ▸ hQ, fun _ _ h => h.elim⟩
        refine ⟨subBytes ss 0 ps.length, ps, R', Rp, ?_, hp, ⟨hspecEq, rfl⟩⟩
        simpa [hlenP] using hsubBytes

private theorem bytesHasSuffixBody_wp :
    ∀ args m Q A, bytesHasSuffixSpecFn args m Q A →
      Func.wpBody (bytesHasSuffixBody bytesEqualSpecFn) args m Q A := by
  rintro ⟨s, sfx, ⟨⟩⟩ m Q A ⟨ss, xs, Rs, Rx, hs, hx, hQ⟩
  have hlenS := hs.1; have hlenX := hx.1
  unfold Func.wpBody bytesHasSuffixBody
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro hlt
    have hlenLt : ss.length < xs.length := by
      have : s.len.toNat < sfx.len.toNat := by simpa [BitVec.ult] using hlt
      omega
    have hfalse : bytesHasSuffixSpec ss xs = false := by
      unfold bytesHasSuffixSpec
      cases h : xs.isSuffixOf ss
      · rfl
      · obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.mp h
        have := congrArg List.length ht
        simp at this; omega
    rwa [hfalse] at hQ
  · intro hnlt
    have hle : sfx.len.toNat ≤ s.len.toNat := by
      have : ¬ s.len.toNat < sfx.len.toNat := by simpa [BitVec.ult] using hnlt
      omega
    have hleL : xs.length ≤ ss.length := by omega
    have hoff : (s.len - sfx.len).toNat = ss.length - xs.length := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hlenS, hlenX]
    have hbd : (s.len - sfx.len).toNat ≤ s.len.toNat ∧ s.len.toNat ≤ s.len.toNat :=
      ⟨by omega, Nat.le_refl _⟩
    simp only [hbd, and_self, ↓reduceIte]
    have hsub := sliceBytes_subslice hs (lo := s.len - sfx.len) (hi := s.len)
      (by omega) (Nat.le_refl _)
    have hspecEq : bytesEqualSpec (subBytes ss (ss.length - xs.length) ss.length) xs =
        bytesHasSuffixSpec ss xs := by
      unfold bytesEqualSpec bytesHasSuffixSpec
      rw [hasSuffix_iff_subBytes hleL]
    cases hsd : s.data with
    | none =>
        rw [hsd] at hsub
        rcases hsub with ⟨hlo0, hhi0, R', hsubBytes⟩
        refine ⟨hlo0, hhi0, fun v m' => v = bytesHasSuffixSpec ss xs ∧ m' = m,
          fun _ _ => False, ?_, fun _ _ ⟨hv, hm⟩ => hm ▸ hv ▸ hQ, fun _ _ h => h.elim⟩
        refine ⟨subBytes ss (ss.length - xs.length) ss.length, xs, R', Rx, ?_, hx,
          ⟨hspecEq, rfl⟩⟩
        simpa [hoff, hlenS] using hsubBytes
    | some p =>
        rw [hsd] at hsub
        obtain ⟨R', hsubBytes⟩ := hsub
        refine ⟨fun v m' => v = bytesHasSuffixSpec ss xs ∧ m' = m,
          fun _ _ => False, ?_, fun _ _ ⟨hv, hm⟩ => hm ▸ hv ▸ hQ, fun _ _ h => h.elim⟩
        refine ⟨subBytes ss (ss.length - xs.length) ss.length, xs, R', Rx, ?_, hx,
          ⟨hspecEq, rfl⟩⟩
        simpa [hoff, hlenS] using hsubBytes

private theorem bytesIndexByteBody_wp :
    ∀ args m Q A, bytesIndexByteSpecFn args m Q A → Func.wpBody bytesIndexByteBody args m Q A := by
  rintro ⟨s, b, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody bytesIndexByteBody
  dsimp only [Expr.Wp]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      (∀ j (hj : j < i.toNat), (bs[j]'(by omega) == UInt8.ofBitVec b) = false) →
      Inv i m := by
    intro d
    induction d with
    | zero =>
        intro i hid hpre
        apply hclosed
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged, CastOp.wp, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by simpa [BitVec.ult] using hnlt
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        have hnone : bytesIndexByteSpec bs (UInt8.ofBitVec b) = none :=
          findIdx?_eq_none_of_all (fun j hj => hpre j (by omega))
        simpa [hnone, unwind] using hQ
    | succ d ih =>
        intro i hid hpre
        apply hclosed
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged, CastOp.wp, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, ?_, ?_⟩
        · intro heq
          have hhit : (bs[i.toNat]'(by omega) == UInt8.ofBitVec b) = true := by
            have hbv : (bs[i.toNat]'(by omega)).toBitVec = b := by simpa using heq
            simp [← hbv]
          have hsome : bytesIndexByteSpec bs (UInt8.ofBitVec b) = some i.toNat :=
            findIdx?_eq_some_of_hit (by omega) hpre hhit
          have hiEq : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
          simpa [hsome, hiEq, unwind] using hQ
        · intro hne
          have hmiss : (bs[i.toNat]'(by omega) == UInt8.ofBitVec b) = false := by
            have hbv : (bs[i.toNat]'(by omega)).toBitVec ≠ b := by simpa using hne
            cases h : (bs[i.toNat]'(by omega) == UInt8.ofBitVec b)
            · rfl
            · exact absurd (by rw [eq_of_beq h, bitVec_ofBitVec_u8]) hbv
          have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
          have hi' : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          refine ih (i + 1#64) (by omega) (fun j hj => ?_)
          by_cases hji : j = i.toNat
          · subst hji; exact hmiss
          · exact hpre j (by omega)
  exact hinv bs.length 0#64 (by simp) (fun j hj => by simp at hj)

private theorem bytesTrimWsBody_wp :
    ∀ args m Q A, bytesTrimWsSpecFn args m Q A → Func.wpBody bytesTrimWsBody args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody bytesTrimWsBody
  dsimp only [Expr.Wp]
  intro InvLo hclosedLo
  have hloLoop : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      (∀ j (hj : j < i.toNat), isAsciiWs (bs[j]'(by omega)) = true) →
      InvLo i m := by
    intro d
    induction d with
    | zero =>
        intro i hid hpre
        apply hclosedLo
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by simpa [BitVec.ult] using hnlt
        refine ⟨fun h => absurd h (by simp [hult]), fun _ => ?_⟩
        have hloEq : i.toNat = ltrimWsIdx bs := by
          unfold ltrimWsIdx
          have hnone := findIdx?_eq_none_of_all (bs := bs) (p := fun b => !isAsciiWs b)
            (fun j hj => by simp [hpre j (by omega)])
          rw [hnone]; simp; omega
        intro InvHi hclosedHi
        apply hclosedHi
        have hnlt2 : ¬ i.toNat < s.len.toNat := by omega
        have hult2 : i.ult s.len = false := by simpa [BitVec.ult] using hnlt2
        refine ⟨fun h => absurd h (by simp [hult2]), fun _ => ?_⟩
        have hhiEq : s.len.toNat = rtrimWsIdx bs (ltrimWsIdx bs) := by
          rw [← hloEq]
          have := rtrimWsIdx_eq_lo (bs := bs) (lo := i.toNat) (by omega)
            (fun j hj1 hj2 => by omega)
          omega
        have hbd : i.toNat ≤ s.len.toNat ∧ s.len.toNat ≤ s.len.toNat := ⟨by omega, Nat.le_refl _⟩
        simp only [hbd, and_self, ↓reduceIte]
        have hsub := sliceBytes_subslice hs (lo := i) (hi := s.len) (by omega) (Nat.le_refl _)
        cases hsd : s.data with
        | none =>
            rw [hsd] at hsub
            rcases hsub with ⟨h0, h1, R', hsb⟩
            refine ⟨h0, h1, hQ _ ⟨R', ?_⟩⟩
            dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb
        | some p =>
            rw [hsd] at hsub
            obtain ⟨R', hsb⟩ := hsub
            exact hQ _ ⟨R', by dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb⟩
    | succ d ih =>
        intro i hid hpre
        apply hclosedLo
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by simpa [BitVec.ult] using hlt
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult])⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, isAsciiWsExpr_wp _ m ?_⟩
        constructor
        · intro hws
          have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
          have hi' : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          refine ih (i + 1#64) (by omega) (fun j hj => ?_)
          by_cases hji : j = i.toNat
          · subst hji; exact hws
          · exact hpre j (by omega)
        · intro hnws
          have hloEq : i.toNat = ltrimWsIdx bs := by
            unfold ltrimWsIdx
            have hhit := findIdx?_eq_some_of_hit (bs := bs) (p := fun b => !isAsciiWs b)
              (k := i.toNat) (by omega)
              (fun j hj => by simp [hpre j hj]) (by simp [hnws])
            rw [hhit]; rfl
          intro InvHi hclosedHi
          have hhiLoop : ∀ e (j : BitVec 64),
              i.toNat + e = j.toNat →
              j.toNat ≤ bs.length →
              (∀ k, j.toNat ≤ k → (hk : k < bs.length) → isAsciiWs bs[k] = true) →
              InvHi j m := by
            intro e
            induction e with
            | zero =>
                intro j hje hjle hsuf
                apply hclosedHi
                have hnlt2 : ¬ i.toNat < j.toNat := by omega
                have hult2 : i.ult j = false := by simpa [BitVec.ult] using hnlt2
                refine ⟨fun h => absurd h (by simp [hult2]), fun _ => ?_⟩
                have hhiEq : j.toNat = rtrimWsIdx bs (ltrimWsIdx bs) := by
                  rw [← hloEq]
                  have heq : j.toNat = i.toNat := by omega
                  rw [heq, rtrimWsIdx_eq_lo (by omega) (fun k hk1 hk2 => hsuf k (by omega) hk2)]
                have hbd : i.toNat ≤ j.toNat ∧ j.toNat ≤ s.len.toNat := ⟨by omega, by omega⟩
                simp only [hbd, and_self, ↓reduceIte]
                have hsub := sliceBytes_subslice hs (lo := i) (hi := j) (by omega) (by omega)
                cases hsd : s.data with
                | none =>
                    rw [hsd] at hsub
                    rcases hsub with ⟨h0, h1, R', hsb⟩
                    refine ⟨h0, h1, hQ _ ⟨R', ?_⟩⟩
                    dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb
                | some p =>
                    rw [hsd] at hsub
                    obtain ⟨R', hsb⟩ := hsub
                    exact hQ _ ⟨R', by
                      dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb⟩
            | succ e ihe =>
                intro j hje hjle hsuf
                apply hclosedHi
                have hlt2 : i.toNat < j.toNat := by omega
                have hult2 : i.ult j = true := by simpa [BitVec.ult] using hlt2
                refine ⟨fun _ => ?_, fun h => absurd h (by simp [hult2])⟩
                have hjm1 : (j - 1#64).toNat = j.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
                have hltm1 : (j - 1#64).toNat < s.len.toNat := by omega
                simp only [hltm1, ↓reduceIte]
                obtain ⟨p2, hp2, hload2⟩ := sliceBytes_load hs hltm1
                refine ⟨p2, _, hp2, hload2, isAsciiWsExpr_wp _ m ?_⟩
                constructor
                · intro hws2
                  refine ihe (j - 1#64) (by omega) (by omega) (fun k hk1 hk2 => ?_)
                  by_cases hkj : k = j.toNat - 1
                  · subst hkj; simpa [hjm1] using hws2
                  · exact hsuf k (by omega) hk2
                · intro hnws2
                  have hhiEq : j.toNat = rtrimWsIdx bs (ltrimWsIdx bs) := by
                    rw [← hloEq]
                    exact (rtrimWsIdx_eq_of_stop (by omega) hjle hsuf
                      (by simpa [hjm1] using hnws2)).symm
                  have hbd : i.toNat ≤ j.toNat ∧ j.toNat ≤ s.len.toNat := ⟨by omega, by omega⟩
                  simp only [hbd, and_self, ↓reduceIte]
                  have hsub := sliceBytes_subslice hs (lo := i) (hi := j) (by omega) (by omega)
                  cases hsd : s.data with
                  | none =>
                      rw [hsd] at hsub
                      rcases hsub with ⟨h0, h1, R', hsb⟩
                      refine ⟨h0, h1, hQ _ ⟨R', ?_⟩⟩
                      dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb
                  | some p =>
                      rw [hsd] at hsub
                      obtain ⟨R', hsb⟩ := hsub
                      exact hQ _ ⟨R', by
                        dsimp only [bytesTrimWsSpec]; rw [← hhiEq, ← hloEq]; exact hsb⟩
          exact hhiLoop (bs.length - i.toNat) s.len (by omega) (by omega)
            (fun k hk1 hk2 => by omega)
  exact hloLoop bs.length 0#64 (by simp) (fun j hj => by simp at hj)

private theorem bytesTokenizeNextBody_wp :
    ∀ args m Q A, bytesTokenizeNextSpecFn args m Q A →
      Func.wpBody (bytesTokenizeNextBody bytesIndexByteSpecFn) args m Q A := by
  rintro ⟨s, delim, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody bytesTokenizeNextBody
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, Expr.mkTagged, CastOp.wp]
  constructor
  · intro hzero
    have hlen0 : bs.length = 0 := by
      have : s.len = 0#64 := by simpa using hzero
      rw [← hlenS, this]; rfl
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    simpa [bytesTokenizeNextSpec] using hQ
  · intro hnz
    have hlenPos : 0 < bs.length := by
      have hne0 : s.len ≠ 0#64 := by simpa using hnz
      exact Nat.pos_of_ne_zero fun h0 =>
        hne0 (BitVec.eq_of_toNat_eq (by rw [hlenS]; simpa using h0))
    have hnotEmpty : bs.isEmpty = false := by
      cases bs with
      | nil => simp at hlenPos
      | cons _ _ => rfl
    refine ⟨fun r m' => m' = m ∧
        match bytesIndexByteSpec bs (UInt8.ofBitVec delim) with
        | some k => r = ValTagged.inj (ts := [.size, .void]) .here (BitVec.ofNat 64 k)
        | none => r = ValTagged.inj (ts := [.size, .void]) (.there .here) (),
      fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
    · refine ⟨bs, R, hs, ?_⟩
      cases bytesIndexByteSpec bs (UInt8.ofBitVec delim) <;> exact ⟨rfl, rfl⟩
    · intro r m' ⟨hmEq, hr⟩
      subst hmEq
      unfold bytesTokenizeNextSpec at hQ
      simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte] at hQ
      unfold bytesIndexByteSpec at hr
      cases hidx : bs.findIdx? (· == UInt8.ofBitVec delim) with
      | some k =>
          rw [hidx] at hr hQ
          subst hr
          have hkLt : k < bs.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
          have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
          have hkNat : (BitVec.ofNat 64 k).toNat = k := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hk1Nat : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by
            rw [BitVec.toNat_add, hkNat]; simp; omega
          have hbd1 : (0#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 k).toNat ∧
              (BitVec.ofNat 64 k).toNat ≤ s.len.toNat := ⟨Nat.zero_le _, by omega⟩
          have hbd2 : (BitVec.ofNat 64 k + 1#64).toNat ≤ s.len.toNat ∧
              s.len.toNat ≤ s.len.toNat := ⟨by omega, Nat.le_refl _⟩
          change Expr.Wp [] Q Q A _ m'
          dsimp only [Expr.Wp, ExprFields.Wp, Expr.mkTagged, BinOp.wp, CastOp.wp]
          simp only [hbd1, hbd2, and_self, ↓reduceIte]
          have hsub1 := sliceBytes_subslice hs (lo := 0#64) (hi := BitVec.ofNat 64 k)
            (Nat.zero_le _) (by omega)
          have hsub2 := sliceBytes_subslice hs (lo := BitVec.ofNat 64 k + 1#64) (hi := s.len)
            (by omega) (Nat.le_refl _)
          cases hsd : s.data with
          | none =>
              have hs' := hs
              unfold sliceBytes at hs'
              rw [hsd] at hs'
              rcases hs' with ⟨_, rfl, _⟩
              simp at hlenPos
          | some p =>
              rw [hsd] at hsub1 hsub2
              obtain ⟨R1, hsb1⟩ := hsub1
              obtain ⟨R2, hsb2⟩ := hsub2
              exact hQ _ _ ⟨R1, by simpa [hkNat] using hsb1⟩
                ⟨R2, by simpa [hk1Nat, hlenS] using hsb2⟩
      | none =>
          rw [hidx] at hr hQ
          subst hr
          have hbd : s.len.toNat ≤ s.len.toNat ∧ s.len.toNat ≤ s.len.toNat :=
            ⟨Nat.le_refl _, Nat.le_refl _⟩
          change Expr.Wp [] Q Q A _ m'
          dsimp only [Expr.Wp, ExprFields.Wp, Expr.mkTagged, CastOp.wp]
          simp only [hbd, and_self, ↓reduceIte]
          have hsub := sliceBytes_subslice hs (lo := s.len) (hi := s.len)
            (Nat.le_refl _) (Nat.le_refl _)
          cases hsd : s.data with
          | none =>
              have hs' := hs
              unfold sliceBytes at hs'
              rw [hsd] at hs'
              rcases hs' with ⟨_, rfl, _⟩
              simp at hlenPos
          | some p =>
              rw [hsd] at hsub
              obtain ⟨R', hsb⟩ := hsub
              exact hQ s _ ⟨R, hs⟩ ⟨R', by simpa [subBytes_empty] using hsb⟩

/-- Reflexivity helper for `Module.Wp` export refinement across multi-function stdlib modules. -/
theorem trel_fnSpec_refl :
    ∀ {es : List FnSig} (fs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) es),
      TRel (fun _ spec f => ∀ args m Q A, spec args m Q A → f args m Q A) fs fs
  | [], () => .nil
  | _ :: _, (_, rest) => .cons (fun _ _ _ _ h => h) (trel_fnSpec_refl rest)

theorem bytesMod_wp : bytesMod.Wp bytesSpecs := by
  unfold ClosedModule.Wp bytesMod bytesSpecs
  exact ⟨bytesEqualSpecFn, bytesEqualBody_wp,
    bytesHasPrefixSpecFn, bytesHasPrefixBody_wp,
    bytesHasSuffixSpecFn, bytesHasSuffixBody_wp,
    bytesIndexByteSpecFn, bytesIndexByteBody_wp,
    bytesTrimWsSpecFn, bytesTrimWsBody_wp,
    bytesTokenizeNextSpecFn, bytesTokenizeNextBody_wp,
    trel_fnSpec_refl _⟩

/-- **Headline `ClosedModule.toT_ok` theorem for `Hare.Std.Bytes` (`<= std3`, abort-free).** -/
theorem bytesMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ bytesTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        bytesSpecs bytesMod.exportSyms :=
  bytesMod.toT_ok bytesMod_wf bytesMod_wp

/-! ## 7. Shared Parser WP Combinators (Reused by `Hare.Std.Pem` and `Hare.Std.Asn1`) -/

theorem bool_eq_false_of_imp (b : Bool) (h : b = true → False) : b = false := by
  match b with | false => rfl | true => exact (h rfl).elim

theorem isPrefixOf_eq_subBytes (pat bs : List UInt8) (hle : pat.length ≤ bs.length) :
    pat.isPrefixOf bs = (subBytes bs 0 pat.length == pat) := by
  apply Bool.eq_iff_iff.mpr; rw [List.isPrefixOf_iff_prefix, beq_iff_eq]
  simp only [subBytes, List.drop_zero, Nat.sub_zero]
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro ht
    refine ⟨bs.drop pat.length, ?_⟩
    rw [← ht, List.length_take_of_le hle]
    exact List.take_append_drop pat.length bs

theorem subBytes_cons_split {bs : List UInt8} {lo hi : Nat} (hlt : lo < hi)
    (hhi : hi ≤ bs.length) :
    subBytes bs lo hi = bs[lo]'(by omega) :: subBytes bs (lo + 1) hi := by
  have h1 : hi - lo = (hi - (lo + 1)) + 1 := by omega
  unfold subBytes; rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]

theorem checkBytesAtExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂ Γ Λ Φ r} {s₁ s₂ o₁ o₂}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Γ) (ho : ⟨.size, o₁, o₂⟩ ∈ Γ) :
    ∀ (k : Nat) (pat : List UInt8),
      Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂) Γ Λ Φ
        (checkBytesAtExpr (r := r) s₁ o₁ k pat) (checkBytesAtExpr (r := r) s₂ o₂ k pat)
  | _, [] => Expr.Wf.const _
  | _, [_] =>
      Expr.Wf.binop _
        (Expr.Wf.sliceIndex (Expr.Wf.var hs) (Expr.Wf.binop _ (Expr.Wf.var ho) (Expr.Wf.const _)))
        (Expr.Wf.const _)
  | k, _ :: b' :: rest =>
      Expr.Wf.if_
        (Expr.Wf.binop _
          (Expr.Wf.sliceIndex (Expr.Wf.var hs) (Expr.Wf.binop _ (Expr.Wf.var ho) (Expr.Wf.const _)))
          (Expr.Wf.const _))
        (checkBytesAtExpr_wf hs ho (k + 1) (b' :: rest))
        (Expr.Wf.const _)

theorem checkBytesAtExpr_wp {r : HareTy} {s : Val (.slice .u8)} {off : Val .size}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post .bool} {Rret : Post r}
    {A : AbortPost} (hs : sliceBytes s bs R m) :
    ∀ (pat : List UInt8) (k : Nat), off.toNat + k + pat.length ≤ bs.length →
      Q (subBytes bs (off.toNat + k) (off.toNat + k + pat.length) == pat) m →
      Expr.Wp [] Q Rret A (checkBytesAtExpr (r := r) s off k pat) m
  | [], k, _, hQ => by
      unfold checkBytesAtExpr; dsimp only [Expr.Wp]
      have hT : (subBytes bs (off.toNat + k) (off.toNat + k + ([] : List UInt8).length) == []) =
          true := by simp [subBytes]
      rwa [hT] at hQ
  | [b], k, hle, hQ => by
      have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
      have hidxNat : (off + BitVec.ofNat 64 k).toNat = off.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [IntTy.width]; omega
      have hltS : (off + BitVec.ofNat 64 k).toNat < s.len.toNat := by simp at hle; omega
      unfold checkBytesAtExpr; dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      simp only [hltS, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hltS
      refine ⟨p, _, hp, hload, ?_⟩
      have hsub : subBytes bs (off.toNat + k) (off.toNat + k + 1) =
          [bs[off.toNat + k]'(by omega)] := by
        rw [subBytes_cons_split (by omega) (by simpa using hle)]; simp [subBytes]
      have hget : bs[(off + BitVec.ofNat 64 k).toNat]'(by omega) =
          bs[off.toNat + k]'(by omega) := by congr 1
      have hbeq : ((bs[(off + BitVec.ofNat 64 k).toNat]'(by omega)).toBitVec == b.toBitVec) =
          (subBytes bs (off.toNat + k) (off.toNat + k + 1) == [b]) := Bool.eq_iff_iff.mpr <| by
        rw [hsub, hget]; simp only [beq_iff_eq, List.cons.injEq, and_true]
        exact ⟨UInt8.toBitVec_inj.mp, congrArg UInt8.toBitVec⟩
      rwa [hbeq]
  | b :: b' :: rest, k, hle, hQ => by
      have hlenS := hs.1; have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
      have hidxNat : (off + BitVec.ofNat 64 k).toNat = off.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [IntTy.width]; omega
      have hltS : (off + BitVec.ofNat 64 k).toNat < s.len.toNat := by simp at hle; omega
      unfold checkBytesAtExpr Expr.and_
      rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
      dsimp only [BinOp.wp, HareCmp.evalBits]
      simp only [hltS, ↓reduceIte]; obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hltS
      refine ⟨p, _, hp, hload, ?_, ?_⟩
      · intro hEq
        have hb : bs[off.toNat + k]'(by simp at hle; omega) = b := by
          have := UInt8.toBitVec_inj.mp (eq_of_beq hEq); simpa [hidxNat] using this
        refine checkBytesAtExpr_wp hs (b' :: rest) (k + 1) (by simp at hle ⊢; omega) ?_
        have hsub := subBytes_cons_split (bs := bs) (lo := off.toNat + k)
          (hi := off.toNat + k + (b :: b' :: rest).length) (by simp) hle
        rw [hsub, hb] at hQ
        have hEqL : (b :: subBytes bs (off.toNat + k + 1) (off.toNat + k + (b :: b' :: rest).length)
            == b :: b' :: rest) =
            (subBytes bs (off.toNat + (k + 1)) (off.toNat + (k + 1) + (b' :: rest).length)
              == b' :: rest) := Bool.eq_iff_iff.mpr <| by
          simp only [beq_iff_eq, List.cons.injEq, true_and]
          rw [show off.toNat + k + 1 = off.toNat + (k + 1) by omega,
            show off.toNat + k + (b :: b' :: rest).length =
              off.toNat + (k + 1) + (b' :: rest).length by simp; omega]
        rwa [hEqL] at hQ
      · intro hNe
        rw [Expr.Wp]
        have hneB : bs[off.toNat + k]'(by simp at hle; omega) ≠ b := fun he => by
          have hget : bs[(off + BitVec.ofNat 64 k).toNat]'(by omega) =
              bs[off.toNat + k]'(by simp at hle; omega) := by congr 1
          rw [hget, he] at hNe; simp at hNe
        have hsub := subBytes_cons_split (bs := bs) (lo := off.toNat + k)
          (hi := off.toNat + k + (b :: b' :: rest).length) (by simp) hle
        rw [hsub] at hQ
        have hF : (bs[off.toNat + k]'(by simp at hle; omega) ::
            subBytes bs (off.toNat + k + 1) (off.toNat + k + (b :: b' :: rest).length) ==
            b :: b' :: rest) = false := bool_eq_false_of_imp _ fun h => by
          have := eq_of_beq h; simp only [List.cons.injEq] at this; exact hneB this.1
        rwa [hF] at hQ

theorem subslice_wp_elim {t r : HareTy} {s : Val (.slice .u8)} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {lo hi : Val .size} {Inv : Post t} {Q : Post r}
    {A : AbortPost} {K : Val (.slice .u8) → Expr Val Label FnSpec r t}
    (hs : sliceBytes s bs R m) (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ≤ bs.length)
    (hK : ∀ sub : SliceVal, (∃ R', sliceBytes sub (subBytes bs lo.toNat hi.toNat) R' m) →
      Expr.Wp [] Inv Q A (K sub) m) :
    Expr.Wp [] Inv Q A (.let_ (.subslice (.var s) (.var lo) (.var hi)) K) m := by
  have hlenS := hs.1
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]
  have hbd : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat := ⟨hlo, by omega⟩
  simp only [hbd, and_self, ↓reduceIte]
  have hsub := sliceBytes_subslice hs (lo := lo) (hi := hi) hlo (by omega)
  cases hsd : s.data with
  | none =>
      rw [hsd] at hsub; rcases hsub with ⟨hlo0, hhi0, R', hsb⟩
      exact ⟨hlo0, hhi0, hK _ ⟨R', hsb⟩⟩
  | some p =>
      rw [hsd] at hsub; obtain ⟨R', hsb⟩ := hsub; exact hK _ ⟨R', hsb⟩

theorem subslice_add_wp_elim {t r : HareTy} {s : Val (.slice .u8)} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {lo len : Val .size} {Inv : Post t} {Q : Post r}
    {A : AbortPost} {K : Val (.slice .u8) → Expr Val Label FnSpec r t}
    (hs : sliceBytes s bs R m) (hle : lo.toNat + len.toNat ≤ bs.length)
    (hK : ∀ sub : SliceVal,
      (∃ R', sliceBytes sub (subBytes bs lo.toNat (lo.toNat + len.toNat)) R' m) →
      Expr.Wp [] Inv Q A (K sub) m) :
    Expr.Wp [] Inv Q A (.let_ (.subslice (.var s) (.var lo) (.var lo +ₕ .var len)) K) m := by
  have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  have hhiNat : (lo + len).toNat = lo.toNat + len.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by show lo.toNat + len.toNat < 2 ^ 64; omega)]
  have hsub := subslice_wp_elim hs (lo := lo) (hi := lo + len) (by omega) (by omega) (K := K)
    (fun sub ⟨R', hsb⟩ => hK sub ⟨R', by simpa [hhiNat] using hsb⟩)
  simpa only [Expr.Wp, BinOp.wp] using hsub

theorem ifOr_wp {t r : HareTy} {e1 e2 : Expr Val Label FnSpec r .bool}
    {et ef : Expr Val Label FnSpec r t} {Inv : Post t} {Q : Post r} {A : AbortPost} {m : Mem 64}
    {b1 b2 : Bool}
    (he1 : ∀ P : Post .bool, P b1 m → Expr.Wp [] P Q A e1 m)
    (he2 : ∀ P : Post .bool, P b2 m → Expr.Wp [] P Q A e2 m)
    (ht : (b1 || b2) = true → Expr.Wp [] Inv Q A et m)
    (hf : (b1 || b2) = false → Expr.Wp [] Inv Q A ef m) :
    Expr.Wp [] Inv Q A (ifₕ (e1 ||ₕ e2) thenₕ et elseₕ ef) m := by
  unfold Expr.or_; rw [Expr.Wp, Expr.Wp]
  refine he1 _ ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [Expr.Wp]; exact ⟨fun _ => ht (by simp [h1]), fun h => absurd h (by decide)⟩
  · refine he2 _ ⟨fun h2 => ht (by simp [h1, h2]), fun h2 => hf (by simp [h1, h2])⟩

theorem ifAnd_wp {t r : HareTy} {e1 e2 : Expr Val Label FnSpec r .bool}
    {et ef : Expr Val Label FnSpec r t} {Inv : Post t} {Q : Post r} {A : AbortPost} {m : Mem 64}
    {b1 b2 : Bool}
    (he1 : ∀ P : Post .bool, P b1 m → Expr.Wp [] P Q A e1 m)
    (he2 : ∀ P : Post .bool, P b2 m → Expr.Wp [] P Q A e2 m)
    (ht : (b1 && b2) = true → Expr.Wp [] Inv Q A et m)
    (hf : (b1 && b2) = false → Expr.Wp [] Inv Q A ef m) :
    Expr.Wp [] Inv Q A (ifₕ (e1 &&ₕ e2) thenₕ et elseₕ ef) m := by
  unfold Expr.and_; rw [Expr.Wp, Expr.Wp]
  refine he1 _ ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine he2 _ ⟨fun h2 => ht (by simp [h1, h2]), fun h2 => hf (by simp [h1, h2])⟩
  · rw [Expr.Wp]; exact ⟨fun h => absurd h (by decide), fun _ => hf (by simp [h1])⟩

/-- Exact constant-byte-sequence slice equality check (`s.len == pat.length && s[0..] == pat`). -/
def sliceEqConstExpr {V L F} {r : HareTy} (s : V (.slice .u8)) (pat : List UInt8) :
    Expr V L F r .bool :=
  ifₕ (.sliceLen (.var s) ==ₕ size (BitVec.ofNat 64 pat.length)) thenₕ
    letₕ z := size 0#64;
    checkBytesAtExpr s z 0 pat
  elseₕ bool_ false

theorem sliceEqConstExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂ Γ Λ Φ r} {s₁ s₂}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Γ) (pat : List UInt8) :
    Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂) Γ Λ Φ
      (sliceEqConstExpr (r := r) s₁ pat) (sliceEqConstExpr (r := r) s₂ pat) := by
  unfold sliceEqConstExpr
  exact Expr.Wf.if_ (Expr.Wf.binop _ (Expr.Wf.sliceLen (Expr.Wf.var hs)) (Expr.Wf.const _))
    (Expr.Wf.let_ (Expr.Wf.const _) fun _ _ =>
      checkBytesAtExpr_wf (by simp [hs]) (by simp) 0 pat)
    (Expr.Wf.const _)

theorem sliceEqConstExpr_wp {r : HareTy} {s : Val (.slice .u8)} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post .bool} {Rret : Post r} {A : AbortPost}
    (hs : sliceBytes s bs R m) (pat : List UInt8) (hpat : pat.length < 2 ^ 64)
    (hQ : Q (bs == pat) m) :
    Expr.Wp [] Q Rret A (sliceEqConstExpr (r := r) s pat) m := by
  have hlenS := hs.1
  have hpn : (BitVec.ofNat 64 pat.length).toNat = pat.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpat]
  unfold sliceEqConstExpr
  rw [Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp, Expr.Wp]; dsimp only [BinOp.wp, HareCmp.evalBits]
  constructor
  · intro heq
    have hlenEq : bs.length = pat.length := by
      have := congrArg BitVec.toNat (eq_of_beq heq); omega
    rw [Expr.Wp, Expr.Wp]
    refine checkBytesAtExpr_wp hs pat 0 (by simp; omega) ?_
    have hsub : subBytes bs 0 pat.length = bs := by simp [subBytes, ← hlenEq]
    simpa [hsub] using hQ
  · intro hne
    rw [Expr.Wp]
    have hneLen : bs.length ≠ pat.length := fun he => by
      have hbv : s.len = BitVec.ofNat 64 pat.length := BitVec.eq_of_toNat_eq (by omega)
      simp [hbv] at hne
    have hF : (bs == pat) = false := bool_eq_false_of_imp _ fun h =>
      hneLen (congrArg List.length (eq_of_beq h))
    rwa [hF] at hQ

theorem vs_get_here {nm : String} {t : HareTy} {fs : StructFields}
    (p : Val t × ValStruct fs) :
    ValStruct.get (fs := (nm, t) :: fs) p .here = p.1 := rfl

theorem vs_get_there {nm nm' : String} {t t' : HareTy} {fs : StructFields}
    (m : Member (nm', t') fs) (p : Val t × ValStruct fs) :
    ValStruct.get (fs := (nm, t) :: fs) p (.there m) = ValStruct.get p.2 m := rfl

theorem u8_bne_bv (a b : UInt8) (bv : BitVec 8) (h : b.toBitVec = bv := by rfl) :
    (a.toBitVec != bv) = (a != b) := by
  subst h; exact Bool.eq_iff_iff.mpr <| by
    simp only [bne_iff_ne, ne_eq]
    exact ⟨fun h he => h (congrArg UInt8.toBitVec he), fun h he => h (UInt8.toBitVec_inj.mp he)⟩

theorem u8_beq_bv (a b : UInt8) (bv : BitVec 8) (h : b.toBitVec = bv := by rfl) :
    (a.toBitVec == bv) = (a == b) := by
  subst h; exact Bool.eq_iff_iff.mpr <| by
    simp only [beq_iff_eq]
    exact ⟨UInt8.toBitVec_inj.mp, congrArg UInt8.toBitVec⟩

theorem u8_ule_bv (a b : UInt8) (bv : BitVec 8) (h : b.toBitVec = bv := by rfl) :
    bv.ule a.toBitVec = decide (a ≥ b) := by
  subst h
  exact Bool.eq_iff_iff.mpr <| by simp [BitVec.ule, UInt8.le_iff_toBitVec_le, BitVec.le_def]

theorem u8_ult_bv (a b : UInt8) (bv : BitVec 8) (h : b.toBitVec = bv := by rfl) :
    bv.ult a.toBitVec = decide (a > b) := by
  subst h
  exact Bool.eq_iff_iff.mpr <| by simp [BitVec.ult, UInt8.lt_iff_toBitVec_lt, BitVec.lt_def]

theorem u8_lt_bv (a b : UInt8) (bv : BitVec 8) (h : b.toBitVec = bv := by rfl) :
    a.toBitVec.ult bv = decide (a < b) := by
  subst h
  exact Bool.eq_iff_iff.mpr <| by simp [BitVec.ult, UInt8.lt_iff_toBitVec_lt, BitVec.lt_def]

theorem u8_shl1_bv (u : UInt8) (hu : u.toBitVec.toNat < 8) :
    (1#8 <<< u.toBitVec.toNat) = ((1 : UInt8) <<< u).toBitVec := by
  cases u with | ofBitVec u => revert hu u; decide

theorem bv64_eq_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) :=
  Bool.eq_iff_iff.mpr <| by
    simp only [beq_iff_eq]
    exact ⟨fun h => by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb] at this, fun h => by rw [h]⟩

theorem bv64_ne_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = (a != b) :=
  Bool.eq_iff_iff.mpr <| by
    simp only [bne_iff_ne, ne_eq]
    exact ⟨fun h he => h (by rw [he]), fun h he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb] at this)⟩

theorem evalIntCast_u8_toNat (dst : IntTy) (h : dst.width = 64) (b : UInt8) :
    (evalIntCast .u8 dst b.toBitVec).toNat = b.toNat := by
  cases dst <;> simp [IntTy.width] at h
  all_goals
    simp [evalIntCast, IntTy.isSigned, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64))]

end

end LeanQbe.T.Frontend.Hare.Std.Bytes
