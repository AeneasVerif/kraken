/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Ascii
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::hex` Module (`Hare.Std.Hex`)

Implements Hare's `encoding::hex` standard library package (`encodedlen`, `encode`, `decode`) in
verified Hare Core PHOAS with branchless constant-time arithmetic and zero `.rodata` lookup tables,
compiled via `ClosedModule.toT_ok <= std3` with zero runtime aborts (`A := fun _ _ => False`).

Proves exact round-trip (`decode (encode bs) = ok bs`) and strict lowercase canonicality
(`isLowerHex s → decode s = ok bs → encode bs = s`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Pure Hexadecimal Specification -/

/-- Encode low 4 bits (`0..15`) as lowercase ASCII hex byte `'0'..'9'`, `'a'..'f'`. -/
def hexNibbleChar (n : Nat) : UInt8 :=
  let d := n % 16
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

/-- Decode one ASCII hex byte (`'0'..'9'`, `'A'..'F'`, `'a'..'f'`) to `0..15`, else `none`. -/
def hexDecodeNibble (c : UInt8) : Option UInt8 :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (UInt8.ofNat (c.toNat - 48))
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (UInt8.ofNat (c.toNat - 55))
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (UInt8.ofNat (c.toNat - 87))
  else none

/-- Lowercase canonical hex digit predicate (`'0'..'9'` or `'a'..'f'`). -/
def hexIsLowerChar (c : UInt8) : Bool :=
  asciiIsDigitByte c || (97 ≤ c.toNat && c.toNat ≤ 102)

/-- Encode byte list `bs` to lowercase hexadecimal ASCII bytes (length `2 * bs.length`). -/
def hexEncodeBytes : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
      hexNibbleChar (b.toNat / 16) :: hexNibbleChar (b.toNat % 16) :: hexEncodeBytes bs

/-- Strict RFC 4648 base16 / hex decoder rejecting odd length or any non-hex byte. -/
def hexDecodeBytes : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest =>
      match hexDecodeNibble a, hexDecodeNibble b, hexDecodeBytes rest with
      | some hi, some lo, some tl => some (UInt8.ofNat (hi.toNat * 16 + lo.toNat) :: tl)
      | _, _, _ => none

/-- Full specification result for `hex_decode(dst, src)`. -/
inductive HexDecodeResult : Type
  | ok (decoded : List UInt8)
  | invalid
  | truncated
  deriving DecidableEq

/-- Pure functional semantics of `hex_decode(dst, src)`: rejects odd length or non-hex input with
`invalid`, then checks `dstLen < src.length / 2` returning `truncated`, otherwise `ok`. -/
def hexDecodePureSpec (dstLen : Nat) (src : List UInt8) : HexDecodeResult :=
  match hexDecodeBytes src with
  | none => .invalid
  | some out =>
      if dstLen < out.length then .truncated else .ok out

/-! ## 2. Branchless Constant-Time Hare Core `encoding::hex` AST (`hexMod`) -/

/-- Branchless CT expression mapping 4-bit nibble `e : .u8` (`0..15`) to `'0'..'9'`/`'a'..'f'`. -/
def hexNibbleCharExpr {V L F retTy} (e : Expr V L F retTy .u8) : Expr V L F retTy .u8 :=
  letₕ n := e;
  letₕ over9 := (Builders.bitAnd (.var n) (u8 0x0f#8) +ₕ u8 6#8) >>ₕ u32 4#32;
  letₕ adj := Builders.bitAnd (Builders.sub (u8 0#8) (.var over9)) (u8 39#8);
  Builders.bitAnd (.var n) (u8 0x0f#8) +ₕ u8 48#8 +ₕ .var adj

/-- Branchless CT expression decoding byte `e : .u8` into `u16` `(ok << 8) | nibble`. -/
def hexDecodeNibblePackedExpr {V L F retTy} (e : Expr V L F retTy .u8) :
    Expr V L F retTy .u16 :=
  letₕ x := .cast (.intCast .u8 .u16) e;
  letₕ xLo := Builders.bitOr (.var x) (u16 0x20#16);
  letₕ mDigit :=
    Builders.bitAnd (Builders.bitAnd (Builders.sub (u16 47#16) (.var x))
      (Builders.sub (.var x) (u16 58#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ mHex :=
    Builders.bitAnd (Builders.bitAnd (Builders.sub (u16 96#16) (.var xLo))
      (Builders.sub (.var xLo) (u16 103#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ okBit := Builders.bitOr (.var mDigit) (.var mHex);
  letₕ dMask := Builders.sub (u16 0#16) (.var mDigit);
  letₕ hMask := Builders.sub (u16 0#16) (.var mHex);
  letₕ nib := Builders.bitOr
    (Builders.bitAnd (.var dMask) (Builders.sub (.var x) (u16 48#16)))
    (Builders.bitAnd (.var hMask) (Builders.sub (.var xLo) (u16 87#16)));
  Builders.bitOr (.var okBit <<ₕ u32 8#32) (Builders.bitAnd (.var nib) (u16 0x0f#16))

/-- Result type of `hex_encode`: `(.size | errTruncated)`. -/
abbrev HexEncodeRetTy : HareTy := .tagged [.size, errTruncated]

/-- Result type of `hex_decode`: `(.size | errInvalid | errTruncated)`. -/
abbrev HexDecodeRetTy : HareTy := .tagged [.size, errInvalid, errTruncated]

/-- Hare Core body of `hex_encodedlen`. -/
def hexEncodedLenBody {V L F} (n : V .size) : Expr V L F .size .size :=
  .var n +ₕ .var n

/-- Hare Core body of `hex_encode(dst, src)`. -/
def hexEncodeBody {V L F} (dst src : V (.slice .u8)) :
    Expr V L F HexEncodeRetTy HexEncodeRetTy :=
  ifₕ ((.sliceLen (.var dst) >>ₕ u32 1#32) <ₕ .sliceLen (.var src)) thenₕ
    .mkTagged (.there .here) (.const (t := errTruncated) ())
  elseₕ
    Expr.forWhile (size 0#64)
      (fun i => .var i <ₕ .sliceLen (.var src))
      (fun cont _ i =>
        letₕ b := .sliceIndex (.var src) (.var i);
        letₕ hi := .var b >>ₕ u32 4#32;
        letₕ pos := .var i <<ₕ u32 1#32;
        .sliceStore (.var dst) (.var pos) (hexNibbleCharExpr (.var hi)) ;ₕ
        .sliceStore (.var dst) (.var pos +ₕ size 1#64) (hexNibbleCharExpr (.var b)) ;ₕ
        .jump cont (.var i +ₕ size 1#64))
      (fun _ => .mkTagged .here (.sliceLen (.var src) <<ₕ u32 1#32))

/-- Branchless validation loop checking every byte in `src` is valid ASCII hex. -/
def hexValidateExpr {V L F retTy} (src : V (.slice .u8)) : Expr V L F retTy .bool :=
  Expr.forWhile (size 0#64)
    (fun i => .var i <ₕ .sliceLen (.var src))
    (fun cont brk i =>
      letₕ raw := .sliceIndex (.var src) (.var i);
      letₕ p := hexDecodeNibblePackedExpr (.var raw);
      ifₕ Builders.cmp .eq (Builders.bitAnd (.var p) (u16 0x100#16)) (u16 0#16) thenₕ
        .jump brk (.const (t := .bool) false)
      elseₕ
        .jump cont (.var i +ₕ size 1#64))
    (fun _ => .const (t := .bool) true)

/-- Hare Core body of `hex_decode(dst, src)`. -/
def hexDecodeBody {V L F} (dst src : V (.slice .u8)) :
    Expr V L F HexDecodeRetTy HexDecodeRetTy :=
  ifₕ Builders.cmp .ne (Builders.bitAnd (.sliceLen (.var src)) (size 1#64)) (size 0#64) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ ifₕ (.unop .boolNot (hexValidateExpr src)) thenₕ
    .mkTagged (.there .here) (.const (t := errInvalid) ())
  elseₕ
    letₕ need := .sliceLen (.var src) >>ₕ u32 1#32;
    ifₕ (.sliceLen (.var dst) <ₕ .var need) thenₕ
      .mkTagged (.there (.there .here)) (.const (t := errTruncated) ())
    elseₕ
      Expr.forWhile (size 0#64)
        (fun i => .var i <ₕ .var need)
        (fun cont _ i =>
          letₕ sIdx := .var i <<ₕ u32 1#32;
          letₕ hiRaw := .sliceIndex (.var src) (.var sIdx);
          letₕ hiP := hexDecodeNibblePackedExpr (.var hiRaw);
          letₕ loRaw := .sliceIndex (.var src) (.var sIdx +ₕ size 1#64);
          letₕ loP := hexDecodeNibblePackedExpr (.var loRaw);
          letₕ hiN := .cast (.intCast .u16 .u8) (Builders.bitAnd (.var hiP) (u16 0x0f#16));
          letₕ loN := .cast (.intCast .u16 .u8) (Builders.bitAnd (.var loP) (u16 0x0f#16));
          letₕ byteVal := Builders.bitOr (.var hiN <<ₕ u32 4#32) (.var loN);
          .sliceStore (.var dst) (.var i) (.var byteVal) ;ₕ
          .jump cont (.var i +ₕ size 1#64))
        (fun _ => .mkTagged .here (.var need))

/-- Export signature list for `hexMod`. -/
abbrev hexExports : List FnSig :=
  [ ([.size], .size)
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)
  ]

/-- Verified Hare `encoding::hex` module (`encodedlen`, `encode`, `decode`). -/
def hexMod : ClosedModule hexExports :=
  fun _ _ _ =>
    .letFn (as := [.size]) (r := .size) "hex_encodedlen"
      (fun (n, ()) => hexEncodedLenBody n) fun fLen =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "hex_encode"
      (fun (dst, src, ()) => hexEncodeBody dst src) fun fEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "hex_decode"
      (fun (dst, src, ()) => hexDecodeBody dst src) fun fDec =>
    .export_ ( fLen, fEnc, fDec, () )

/-- Compiled QBE `LeanQbe.T.Module` for `hexMod`. -/
def hexTMod : LeanQbe.T.Module := hexMod.toT

/-- Specification of `hex_encodedlen` (`A := False`). -/
def hexEncodedLenSpec : FnSpec [.size] .size :=
  fun (n, ()) m Q _ => Q (n + n) m

/-- Specification of `hex_encode(dst, src)` (`A := False`). -/
def hexEncodeSpec : FnSpec [.slice .u8, .slice .u8] HexEncodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R,
      (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      if dbs.length < 2 * sbs.length then
        Q (ValTagged.inj (ts := [.size, errTruncated]) (.there .here) ()) m
      else
        ∀ m',
          (sliceBytes dst (hexEncodeBytes sbs ++ dbs.drop (2 * sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj (ts := [.size, errTruncated]) .here
            (BitVec.ofNat 64 (2 * sbs.length))) m'

/-- Specification of `hex_decode(dst, src)` (`A := False`). -/
def hexDecodeSpec : FnSpec [.slice .u8, .slice .u8] HexDecodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R,
      (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match hexDecodePureSpec dbs.length sbs with
      | .invalid =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there .here) ()) m
      | .truncated =>
          Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) (.there (.there .here)) ()) m
      | .ok out =>
          ∀ m',
            (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here
              (BitVec.ofNat 64 out.length)) m'

/-- Tuple of exported `hexMod` specifications. -/
abbrev hexSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) hexExports :=
  ( hexEncodedLenSpec, hexEncodeSpec, hexDecodeSpec, () )

end

/-! ## 3. Pure Hexadecimal Round-Trip & Strict Canonicality Theorems (`<= std3`) -/

public section

theorem hexEncodeBytes_length (bs : List UInt8) :
    (hexEncodeBytes bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [hexEncodeBytes, ih]; omega

theorem hexDecodeNibble_char (n : Nat) (hn : n < 16) :
    hexDecodeNibble (hexNibbleChar n) = some (UInt8.ofNat n) := by
  have h16 : ∀ i : Fin 16,
      hexDecodeNibble (hexNibbleChar i.1) = some (UInt8.ofNat i.1) := by
    decide
  exact h16 ⟨n, hn⟩

theorem hexNibbleChar_lower (n : Nat) (hn : n < 16) :
    hexIsLowerChar (hexNibbleChar n) = true := by
  unfold hexNibbleChar hexIsLowerChar asciiIsDigitByte
  have hmod : n % 16 = n := Nat.mod_eq_of_lt hn
  rw [hmod]
  by_cases hlt : n < 10
  · simp only [hlt, ↓reduceIte, UInt8.toNat_ofNat', Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    left; omega
  · simp only [hlt, ↓reduceIte, UInt8.toNat_ofNat', Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right; omega

theorem hexEncodeBytes_isLower (bs : List UInt8) :
    ∀ c ∈ hexEncodeBytes bs, hexIsLowerChar c = true := by
  induction bs with
  | nil => intro c hc; cases hc
  | cons b tl ih =>
      intro c hc
      have hb := b.toNat_lt
      simp only [hexEncodeBytes, List.mem_cons] at hc
      rcases hc with rfl | rfl | htl
      · exact hexNibbleChar_lower _ (by omega)
      · exact hexNibbleChar_lower _ (Nat.mod_lt _ (by decide))
      · exact ih c htl

theorem hexDecodeBytes_encodeBytes (bs : List UInt8) :
    hexDecodeBytes (hexEncodeBytes bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb := b.toNat_lt
      simp only [hexEncodeBytes, hexDecodeBytes]
      rw [hexDecodeNibble_char _ (by omega), hexDecodeNibble_char _ (Nat.mod_lt _ (by decide)), ih]
      simp only [UInt8.toNat_ofNat']
      have h1 : b.toNat / 16 % 256 = b.toNat / 16 := Nat.mod_eq_of_lt (by omega)
      have h2 : b.toNat % 16 % 256 = b.toNat % 16 := Nat.mod_eq_of_lt (by omega)
      have hcomb : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      rw [h1, h2, hcomb, UInt8.ofNat_toNat]

theorem forall_fin256 (P : Fin 256 → Prop)
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P ⟨hi.1 * 16 + lo.1, by omega⟩) :
    ∀ i : Fin 256, P i := by
  intro i
  have hdiv : i.1 / 16 < 16 := by omega
  have hmod : i.1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have heq : (⟨i.1 / 16 * 16 + i.1 % 16, by omega⟩ : Fin 256) = i := by
    apply Fin.ext; dsimp only; omega
  rw [← heq]
  exact h ⟨i.1 / 16, hdiv⟩ ⟨i.1 % 16, hmod⟩

private theorem hexNibbleChar_decode_of_lower (c d : UInt8)
    (hl : hexIsLowerChar c = true) (hd : hexDecodeNibble c = some d) :
    hexNibbleChar d.toNat = c := by
  have h256 : ∀ i : Fin 256,
      let x := UInt8.ofNat i.1
      hexIsLowerChar x = true → ∀ y, hexDecodeNibble x = some y → hexNibbleChar y.toNat = x := by
    intro i
    revert i
    exact forall_fin256 _ (by decide)
  have hc : UInt8.ofNat c.toNat = c := UInt8.ofNat_toNat
  have hf := h256 ⟨c.toNat, c.toNat_lt⟩
  dsimp only at hf
  rw [hc] at hf
  exact hf hl d hd

private theorem hexDecodeNibble_lt16 (c d : UInt8) (hd : hexDecodeNibble c = some d) :
    d.toNat < 16 := by
  unfold hexDecodeNibble at hd
  split at hd
  · next h =>
      simp only [Option.some.injEq] at hd; subst hd
      rw [UInt8.toNat_ofNat']; omega
  · split at hd
    · next h =>
        simp only [Option.some.injEq] at hd; subst hd
        rw [UInt8.toNat_ofNat']; omega
    · split at hd
      · next h =>
          simp only [Option.some.injEq] at hd; subst hd
          rw [UInt8.toNat_ofNat']; omega
      · cases hd

/-- Strict canonicality: any valid lowercase hex encoding of `bs` is identical to
`hexEncodeBytes bs`. -/
theorem hexEncodeBytes_of_decodeBytes_lower (s bs : List UInt8)
    (hl : ∀ c ∈ s, hexIsLowerChar c = true) (hd : hexDecodeBytes s = some bs) :
    hexEncodeBytes bs = s := by
  match s with
  | [] =>
      simp [hexDecodeBytes] at hd
      subst hd; rfl
  | [_] => simp [hexDecodeBytes] at hd
  | a :: b :: rest =>
      simp only [hexDecodeBytes] at hd
      cases ha : hexDecodeNibble a with
      | none => simp [ha] at hd
      | some hi =>
          cases hb : hexDecodeNibble b with
          | none => simp [ha, hb] at hd
          | some lo =>
              cases hr : hexDecodeBytes rest with
              | none => simp [ha, hb, hr] at hd
              | some tl =>
                  simp only [ha, hb, hr, Option.some.injEq] at hd
                  subst hd
                  have hhi16 := hexDecodeNibble_lt16 a hi ha
                  have hlo16 := hexDecodeNibble_lt16 b lo hb
                  have hbyte : (UInt8.ofNat (hi.toNat * 16 + lo.toNat)).toNat =
                      hi.toNat * 16 + lo.toNat := by
                    rw [UInt8.toNat_ofNat']; omega
                  have hca : hexNibbleChar hi.toNat = a :=
                    hexNibbleChar_decode_of_lower a hi (hl a (by simp)) ha
                  have hcb : hexNibbleChar lo.toNat = b :=
                    hexNibbleChar_decode_of_lower b lo (hl b (by simp)) hb
                  have hrec := hexEncodeBytes_of_decodeBytes_lower rest tl
                    (fun c hc => hl c (by simp [hc])) hr
                  simp only [hexEncodeBytes, hbyte,
                    show (hi.toNat * 16 + lo.toNat) / 16 = hi.toNat by omega,
                    show (hi.toNat * 16 + lo.toNat) % 16 = lo.toNat by omega, hca, hcb, hrec]

theorem hexDecodeBytes_length (s out : List UInt8) (hd : hexDecodeBytes s = some out) :
    s.length = 2 * out.length := by
  match s with
  | [] => simp [hexDecodeBytes] at hd; subst hd; rfl
  | [_] => simp [hexDecodeBytes] at hd
  | a :: b :: rest =>
      simp only [hexDecodeBytes] at hd
      cases ha : hexDecodeNibble a with
      | none => simp [ha] at hd
      | some hi =>
          cases hb : hexDecodeNibble b with
          | none => simp [ha, hb] at hd
          | some lo =>
              cases hr : hexDecodeBytes rest with
              | none => simp [ha, hb, hr] at hd
              | some tl =>
                  simp only [ha, hb, hr, Option.some.injEq] at hd
                  subst hd
                  have := hexDecodeBytes_length rest tl hr
                  simp [this]; omega

theorem hexDecodeBytes_isSome_iff (s : List UInt8) :
    (hexDecodeBytes s).isSome ↔
      s.length % 2 = 0 ∧ ∀ c ∈ s, (hexDecodeNibble c).isSome = true := by
  match s with
  | [] => simp [hexDecodeBytes]
  | [_] => simp [hexDecodeBytes]
  | a :: b :: rest =>
      have ih := hexDecodeBytes_isSome_iff rest
      simp only [hexDecodeBytes, List.length_cons, List.mem_cons]
      have hmod : (rest.length + 1 + 1) % 2 = 0 ↔ rest.length % 2 = 0 := by omega
      rw [hmod]
      cases ha : hexDecodeNibble a with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
          intro _ hall
          have := hall a (Or.inl rfl)
          simp [ha] at this
      | some hi =>
          cases hb : hexDecodeNibble b with
          | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
              intro _ hall
              have := hall b (Or.inr (Or.inl rfl))
              simp [hb] at this
          | some lo =>
              cases hr : hexDecodeBytes rest with
              | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
                  intro h1 h2
                  have hsome : (hexDecodeBytes rest).isSome = true :=
                    ih.mpr ⟨h1, fun c hc => h2 c (Or.inr (Or.inr hc))⟩
                  simp [hr] at hsome
              | some tl =>
                  have ⟨h1, h2⟩ := ih.mp (by simp [hr])
                  simp only [Option.isSome_some, true_iff]
                  refine ⟨h1, fun c hc => ?_⟩
                  rcases hc with rfl | rfl | hc'
                  · simp [ha]
                  · simp [hb]
                  · exact h2 c hc'

theorem list_take_succ {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          exact congrArg (x :: ·) (ih i' (by simpa using hi))

private theorem hexEncodeBytes_take_succ (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    hexEncodeBytes (bs.take (i + 1)) =
      hexEncodeBytes (bs.take i) ++
        [hexNibbleChar (bs[i].toNat / 16), hexNibbleChar (bs[i].toNat % 16)] := by
  rw [list_take_succ bs i hi]
  induction (bs.take i) with
  | nil => rfl
  | cons x xs ih => simp [hexEncodeBytes, ih]

private theorem hexDecodeBytes_pair (s out : List UInt8) (i : Nat)
    (hd : hexDecodeBytes s = some out) (hi : i < out.length) :
    ∃ a b hiN loN,
      2 * i + 1 < s.length ∧
      s[2 * i]'(by have := hexDecodeBytes_length s out hd; omega) = a ∧
      s[2 * i + 1]'(by have := hexDecodeBytes_length s out hd; omega) = b ∧
      hexDecodeNibble a = some hiN ∧ hexDecodeNibble b = some loN ∧
      out[i] = UInt8.ofNat (hiN.toNat * 16 + loN.toNat) := by
  match s with
  | [] => simp [hexDecodeBytes] at hd; subst hd; cases hi
  | [_] => simp [hexDecodeBytes] at hd
  | a :: b :: rest =>
      simp only [hexDecodeBytes] at hd
      cases ha : hexDecodeNibble a with
      | none => simp [ha] at hd
      | some hiN =>
          cases hb : hexDecodeNibble b with
          | none => simp [ha, hb] at hd
          | some loN =>
              cases hr : hexDecodeBytes rest with
              | none => simp [ha, hb, hr] at hd
              | some tl =>
                  simp only [ha, hb, hr, Option.some.injEq] at hd
                  subst hd
                  cases i with
                  | zero =>
                      exact ⟨a, b, hiN, loN, by simp, rfl, rfl, ha, hb, rfl⟩
                  | succ i' =>
                      obtain ⟨a', b', hi', lo', hlen', hs1, hs2, hda, hdb, hout⟩ :=
                        hexDecodeBytes_pair rest tl i' hr (by simpa using hi)
                      exact ⟨a', b', hi', lo', by simp; omega, hs1, hs2, hda, hdb, hout⟩

/-! ## 4. Bitvector Equivalence & `ClosedModule.toT_ok` Proofs (`<= std3`) -/

private theorem hexNibbleCharBV_eq (d : BitVec 8) :
    let n := d &&& 0x0f#8
    let over9 := (n + 6#8) >>> 4
    let adj := (0#8 - over9) &&& 39#8
    n + 48#8 + adj = (hexNibbleChar d.toNat).toBitVec := by
  have h16 : ∀ i : Fin 16,
      let v := BitVec.ofNat 8 i.1
      let n := v &&& 0x0f#8
      let over9 := (n + 6#8) >>> 4
      let adj := (0#8 - over9) &&& 39#8
      n + 48#8 + adj = (hexNibbleChar v.toNat).toBitVec := by
    decide
  have hlt16 : (d &&& 0x0f#8).toNat < 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hdm : d.toNat % 16 = (d &&& 0x0f#8).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 % 2 ^ 8 : Nat) = 15 by decide,
      Nat.and_two_pow_sub_one_eq_mod d.toNat 4]
  have hn16 : BitVec.ofNat 8 (d &&& 0x0f#8).toNat = d &&& 0x0f#8 := by simp
  have hf := h16 ⟨(d &&& 0x0f#8).toNat, hlt16⟩
  dsimp only at hf
  rw [hn16] at hf
  have hAndIdem : (d &&& 0x0f#8) &&& 0x0f#8 = d &&& 0x0f#8 := by
    rw [BitVec.and_assoc, show (0x0f#8 &&& 0x0f#8 : BitVec 8) = 0x0f#8 by decide]
  rw [hAndIdem] at hf
  exact hf.trans (congrArg UInt8.toBitVec (by unfold hexNibbleChar; rw [← hdm, Nat.mod_mod]))

private theorem hexDecodeNibblePackedBV_eq (b : BitVec 8) :
    let x := b.setWidth 16
    let xLo := x ||| 0x20#16
    let mDigit := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
    let mHex := (((96#16 - xLo) &&& (xLo - 103#16)) >>> 15) &&& 1#16
    let okBit := mDigit ||| mHex
    let dMask := 0#16 - mDigit
    let hMask := 0#16 - mHex
    let nib := (dMask &&& (x - 48#16)) ||| (hMask &&& (xLo - 87#16))
    let packed := (okBit <<< 8) ||| (nib &&& 0x0f#16)
    ((packed &&& 0x100#16) == 0#16) = !(hexDecodeNibble (UInt8.ofBitVec b)).isSome ∧
      ∀ d, hexDecodeNibble (UInt8.ofBitVec b) = some d →
        (packed &&& 0x0f#16).setWidth 8 = d.toBitVec := by
  have h256 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      let x := v.setWidth 16
      let xLo := x ||| 0x20#16
      let mDigit := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
      let mHex := (((96#16 - xLo) &&& (xLo - 103#16)) >>> 15) &&& 1#16
      let okBit := mDigit ||| mHex
      let dMask := 0#16 - mDigit
      let hMask := 0#16 - mHex
      let nib := (dMask &&& (x - 48#16)) ||| (hMask &&& (xLo - 87#16))
      let packed := (okBit <<< 8) ||| (nib &&& 0x0f#16)
      ((packed &&& 0x100#16) == 0#16) = !(hexDecodeNibble (UInt8.ofBitVec v)).isSome ∧
        (∀ d, hexDecodeNibble (UInt8.ofBitVec v) = some d →
          (packed &&& 0x0f#16).setWidth 8 = d.toBitVec) :=
    forall_fin256 _ (by decide)
  have hb : BitVec.ofNat 8 b.toNat = b := by simp
  simpa [hb] using h256 ⟨b.toNat, b.isLt⟩

private theorem hexNibbleCharExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (hexNibbleCharExpr (.var (V := Val) b)) m ↔
      Q (hexNibbleChar b.toNat).toBitVec m := by
  unfold hexNibbleCharExpr
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : (4#32 : BitVec 32).toNat < IntTy.u8.width := by decide
  have h4 : (4#32 : BitVec 32).toNat = 4 := rfl
  constructor
  · intro h
    have h1 := h (evalShrExact IntTy.u8 _ (4#32).toNat) (fun _ => rfl)
    unfold evalShrExact at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [h4] at h1
    rwa [hexNibbleCharBV_eq b] at h1
  · intro h r hr
    rw [hr hsh]
    unfold evalShrExact
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h4, hexNibbleCharBV_eq b]
    exact h

private theorem hexDecodeNibblePackedExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (hexDecodeNibblePackedExpr (.var (V := Val) b)) m ↔
      Q (let x := b.setWidth 16
         let xLo := x ||| 0x20#16
         let mDigit := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
         let mHex := (((96#16 - xLo) &&& (xLo - 103#16)) >>> 15) &&& 1#16
         let okBit := mDigit ||| mHex
         let dMask := 0#16 - mDigit
         let hMask := 0#16 - mHex
         let nib := (dMask &&& (x - 48#16)) ||| (hMask &&& (xLo - 87#16))
         (okBit <<< 8) ||| (nib &&& 0x0f#16)) m := by
  unfold hexDecodeNibblePackedExpr
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have hsh8 : (8#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  constructor
  · intro h
    have h1 := h (evalShrExact IntTy.u16 _ (15#32).toNat) (fun _ => rfl)
    have h2 := h1 (evalShrExact IntTy.u16 _ (15#32).toNat) (fun _ => rfl)
    have h3 := h2 (evalShlExact IntTy.u16 _ (8#32).toNat) (fun _ => rfl)
    unfold evalShrExact evalShlExact evalIntCast at h3
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width] at h3
    exact h3
  · intro h r1 hr1
    rw [hr1 hsh15]
    intro r2 hr2
    rw [hr2 hsh15]
    intro r3 hr3
    rw [hr3 hsh8]
    unfold evalShrExact evalShlExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    exact h

private theorem list_set_pair_append {α : Type} (xs : List α)
    (ys : List α) (hlen : 2 ≤ ys.length) (x1 x2 : α) :
    ((xs ++ ys).set xs.length x1).set (xs.length + 1) x2 =
      (xs ++ [x1, x2]) ++ ys.drop 2 := by
  cases ys with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
          simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append,
            List.nil_append]
          rw [List.set_append_right (s := xs) (i := xs.length) (h := Nat.le_refl _),
            Nat.sub_self, List.set_cons_zero]
          rw [List.set_append_right (s := xs) (i := xs.length + 1) (h := by omega),
            show xs.length + 1 - xs.length = 1 by omega, List.set_cons_succ, List.set_cons_zero]

theorem list_set_single_append {α : Type} (xs : List α) (ys : List α)
    (hlen : 1 ≤ ys.length) (x : α) :
    (xs ++ ys).set xs.length x = (xs ++ [x]) ++ ys.drop 1 := by
  cases ys with
  | nil => simp at hlen
  | cons a rest =>
      simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [List.set_append_right (s := xs) (i := xs.length) (h := Nat.le_refl _),
        Nat.sub_self, List.set_cons_zero]

private theorem bv64_shl1_toNat (i : BitVec 64) {bound : Nat}
    (hlt : 2 * i.toNat < bound) (hb : bound ≤ 2 ^ 64) :
    (i <<< (1#32).toNat).toNat = 2 * i.toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (i.toNat <<< 1) % 2 ^ 64 = 2 * i.toNat
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem hexValidateExpr_wp {retTy : HareTy} (src : SliceVal) (sbs : List UInt8)
    (R : _root_.Mem 64 → Prop) (m : _root_.Mem 64) (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .bool} {Rret : Post retTy} {A : AbortPost}
    (hQ : Q (sbs.all (fun c => (hexDecodeNibble c).isSome)) m) :
    Expr.Wp [] Q Rret A (hexValidateExpr src) m := by
  have hProps := sliceBytes_props_of_sep hm
  unfold hexValidateExpr
  dsimp only [Expr.forWhile, Expr.Wp, unwind]
  intro Inv hInd
  refine loop_inv_of_measure
    (st := .size)
    (fun i m' => m' = m ∧ i.toNat ≤ sbs.length ∧
      ∀ j, ∀ hj : j < sbs.length, j < i.toNat → (hexDecodeNibble sbs[j]).isSome = true)
    (fun i _ => sbs.length - i.toNat)
    Inv ?_ (s0 := 0#64) (m0 := m) ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  intro i m' ⟨hmEq, hle, hpre⟩ hRec
  subst hmEq
  apply hInd i m'
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult, unwind]
  rw [hProps.2.1]
  constructor
  · intro hltBV
    have hi : i.toNat < sbs.length := decide_eq_true_eq.mp hltBV
    simp only [hi, ↓reduceIte]
    obtain ⟨p, hp, hload⟩ := loadHare_sliceBytes hi hm
    refine ⟨p, sbs[i.toNat].toBitVec, hp, hload, ?_⟩
    rw [hexDecodeNibblePackedExpr_wp]
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
    have hPack := (hexDecodeNibblePackedBV_eq sbs[i.toNat].toBitVec).1
    change _ = !(hexDecodeNibble sbs[i.toNat]).isSome at hPack
    rw [hPack]
    constructor
    · intro hbad
      have hnot : (hexDecodeNibble sbs[i.toNat]).isSome = false := by simpa using hbad
      have hallFalse : sbs.all (fun c => (hexDecodeNibble c).isSome) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have := List.all_eq_true.mp ht sbs[i.toNat] (List.getElem_mem hi)
        simp [this] at hnot
      rw [hallFalse] at hQ
      exact hQ
    · intro hgood
      have hsome : (hexDecodeNibble sbs[i.toNat]).isSome = true := by simpa using hgood
      have hi1 := bv64_add_one_toNat i hi hProps.2.2
      refine hRec (i + 1#64) m' ⟨rfl, by omega, fun j hj hlt => ?_⟩ (by omega)
      by_cases hji : j < i.toNat
      · exact hpre j hj hji
      · have heq : j = i.toNat := by omega
        subst heq; exact hsome
  · intro hgeBV
    have hi : ¬ i.toNat < sbs.length := decide_eq_false_iff_not.mp hgeBV
    have heqLen : i.toNat = sbs.length := by omega
    have hallTrue : sbs.all (fun c => (hexDecodeNibble c).isSome) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact hpre j hj (by omega)
    rw [hallTrue] at hQ
    exact hQ

private theorem hexEncodeBody_wp {dst src : SliceVal} {m : _root_.Mem 64}
    {Q : Post HexEncodeRetTy} {A : AbortPost} (hspec : hexEncodeSpec (dst, src, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8, .slice .u8]) => hexEncodeBody x.1 x.2.1)
      (dst, src, PUnit.unit) m Q A := by
  obtain ⟨dbs, sbs, R, hm, hpost⟩ := hspec
  have hPd := sliceBytes_props_of_sep hm
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m :=
    LeanQbe.T.sep_cast hm (by ac_rfl)
  have hPs := sliceBytes_props_of_sep hmSrc
  unfold Func.wpBody hexEncodeBody
  dsimp only [Expr.Wp, Expr.mkTagged, BinOp.wp, shrWp, IntTy.isSigned, Expr.forWhile, unwind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by decide : (1#32 : BitVec 32).toNat < IntTy.size.width)]
  unfold evalShrExact
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
  have hrNat : (dst.len >>> (1#32).toNat).toNat = dbs.length / 2 := by
    rw [BitVec.toNat_ushiftRight, hPd.2.1, BitVec.toNat_ofNat]
    change dbs.length >>> 1 = dbs.length / 2
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [hrNat, hPs.2.1]
  constructor
  · intro hltBV
    have hlt2 : dbs.length < 2 * sbs.length := by
      have : dbs.length / 2 < sbs.length := decide_eq_true_eq.mp hltBV
      omega
    simp only [hlt2, ↓reduceIte] at hpost
    exact hpost
  · intro hgeBV
    have hge2 : ¬ dbs.length < 2 * sbs.length := by
      have : ¬ dbs.length / 2 < sbs.length := decide_eq_false_iff_not.mp hgeBV
      omega
    simp only [hge2, ↓reduceIte] at hpost
    have hLenInv : (BitVec.ofNat 64 (2 * sbs.length) : BitVec 64) =
        src.len <<< (1#32).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hPs.2.1, BitVec.toNat_ofNat]
      change (2 * sbs.length) % 2 ^ 64 = (sbs.length <<< 1) % 2 ^ 64
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
    have hshlCond : (1#32 : BitVec 32).toNat < IntTy.size.width := by decide
    intro Inv hInd
    refine loop_inv_of_measure
      (st := .size)
      (fun i m' => i.toNat ≤ sbs.length ∧
        ∃ dbsCur, dbsCur.length = dbs.length ∧
          (sliceBytes dst dbsCur ⋆ (sliceBytes src sbs ⋆ R)) m' ∧
          dbsCur = hexEncodeBytes (sbs.take i.toNat) ++ dbs.drop (2 * i.toNat))
      (fun i _ => sbs.length - i.toNat)
      Inv ?_ (s0 := 0#64) (m0 := m)
      ⟨Nat.zero_le _, dbs, rfl, hm, by simp [hexEncodeBytes]⟩
    intro i m' ⟨hile, dbsCur, hlenCur, hmCur, hcurEq⟩ hRec
    apply hInd i m'
    constructor
    · intro hltBV
      have hi : i.toNat < sbs.length := decide_eq_true_eq.mp hltBV
      simp only [hi, ↓reduceIte]
      have hmSrcCur : (sliceBytes src sbs ⋆ (sliceBytes dst dbsCur ⋆ R)) m' :=
        LeanQbe.T.sep_cast hmCur (by ac_rfl)
      obtain ⟨ps, hps, hlds⟩ := loadHare_sliceBytes hi hmSrcCur
      refine ⟨ps, sbs[i.toNat].toBitVec, hps, hlds, ?_⟩
      dsimp only [Expr.Wp, BinOp.wp, shrWp, shlWp, IntTy.isSigned]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro rSh hrSh
      rw [hrSh (by decide : (4#32 : BitVec 32).toNat < IntTy.u8.width)]
      intro rPos hrPos
      rw [hrPos (by decide : (1#32 : BitVec 32).toNat < IntTy.size.width)]
      unfold evalShlExact
      have hposNat : (i <<< (1#32).toNat).toNat = 2 * i.toNat :=
        bv64_shl1_toNat i (by omega) (Nat.le_of_lt hPd.2.2)
      have hi2Lt : 2 * i.toNat < dst.len.toNat := by omega
      have hi2Cur : 2 * i.toNat < dbsCur.length := by omega
      dsimp only [Expr.Wp, Expr.seq]
      simp only [show (i <<< (1#32).toNat).toNat < dst.len.toNat from hposNat ▸ hi2Lt,
        ↓reduceIte]
      rw [hexNibbleCharExpr_wp]
      have hc1Eq :
          (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec =
            (hexNibbleChar (sbs[i.toNat].toNat / 16)).toBitVec := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        change (hexNibbleChar (sbs[i.toNat].toNat >>> 4)).toBitVec = _
        rw [Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 by decide]
      obtain ⟨pd1, hpd1, hok1, hm1⟩ := store_sliceBytes
        (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec
        (hposNat ▸ hi2Cur) hmCur
      refine ⟨pd1, hpd1, hok1, ?_⟩
      have hpos1Nat : ((i <<< (1#32).toNat) + 1#64).toNat = 2 * i.toNat + 1 := by
        rw [BitVec.toNat_add, hposNat, BitVec.toNat_ofNat]
        change (2 * i.toNat + 1 % 2 ^ 64) % 2 ^ 64 = 2 * i.toNat + 1
        exact Nat.mod_eq_of_lt (by omega)
      have hi21Lt : 2 * i.toNat + 1 < dst.len.toNat := by omega
      have hi21Cur : ((i <<< (1#32).toNat) + 1#64).toNat <
          (dbsCur.set (i <<< (1#32).toNat).toNat (UInt8.ofBitVec
            (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec)).length := by
        rw [List.length_set]; omega
      dsimp only [Expr.Wp, BinOp.wp]
      simp only [show ((i <<< (1#32).toNat) + 1#64).toNat < dst.len.toNat from hpos1Nat ▸ hi21Lt,
        ↓reduceIte]
      rw [hexNibbleCharExpr_wp]
      obtain ⟨pd2, hpd2, hok2, hm2⟩ := store_sliceBytes
        (hexNibbleChar sbs[i.toNat].toBitVec.toNat).toBitVec hi21Cur hm1
      refine ⟨pd2, hpd2, hok2, ?_⟩
      have hc2Eq :
          (hexNibbleChar sbs[i.toNat].toBitVec.toNat).toBitVec =
            (hexNibbleChar (sbs[i.toNat].toNat % 16)).toBitVec :=
        congrArg UInt8.toBitVec (by simp [hexNibbleChar])
      have hDropLen : 2 ≤ (dbs.drop (2 * i.toNat)).length := by
        simp only [List.length_drop]; omega
      have hPrefLen : (hexEncodeBytes (sbs.take i.toNat)).length = 2 * i.toNat := by
        rw [hexEncodeBytes_length, List.length_take_of_le (by omega)]
      have hPair := list_set_pair_append (hexEncodeBytes (sbs.take i.toNat))
        (dbs.drop (2 * i.toNat)) hDropLen
        (UInt8.ofBitVec (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec)
        (UInt8.ofBitVec (hexNibbleChar sbs[i.toNat].toBitVec.toNat).toBitVec)
      rw [hPrefLen] at hPair
      have hStepEq :
          (dbsCur.set (i <<< (1#32).toNat).toNat
              (UInt8.ofBitVec
                (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec)).set
            (((i <<< (1#32).toNat) + 1#64).toNat)
            (UInt8.ofBitVec (hexNibbleChar sbs[i.toNat].toBitVec.toNat).toBitVec) =
            hexEncodeBytes (sbs.take (i.toNat + 1)) ++ dbs.drop (2 * (i.toNat + 1)) := by
        rw [hposNat, hpos1Nat, hcurEq, hPair]
        simp only [hc1Eq, hc2Eq, UInt8.ofBitVec_toBitVec,
          ← hexEncodeBytes_take_succ sbs i.toNat hi, List.drop_drop]
        rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega]
      have hi1 := bv64_add_one_toNat i hi hPs.2.2
      have hlen2 :
          ((dbsCur.set (i <<< (1#32).toNat).toNat
              (UInt8.ofBitVec
                (hexNibbleChar (sbs[i.toNat].toBitVec >>> (4#32).toNat).toNat).toBitVec)).set
            (((i <<< (1#32).toNat) + 1#64).toNat)
            (UInt8.ofBitVec (hexNibbleChar sbs[i.toNat].toBitVec.toNat).toBitVec)).length =
            dbs.length := by
        rw [List.length_set, List.length_set]; exact hlenCur
      refine hRec (i + 1#64) _ ⟨by omega, _, hlen2, hm2, by simpa [hi1] using hStepEq⟩ (by omega)
    · intro hgeBV
      have hi : ¬ i.toNat < sbs.length := decide_eq_false_iff_not.mp hgeBV
      have heqLen : i.toNat = sbs.length := by omega
      dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, BinOp.wp, shlWp, IntTy.isSigned, unwind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro rOut hrOut
      rw [hrOut hshlCond]
      unfold evalShlExact
      have hmFin : (sliceBytes dst (hexEncodeBytes sbs ++ dbs.drop (2 * sbs.length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' := by
        simpa [hcurEq, heqLen] using hmCur
      rw [← hLenInv]
      exact hpost m' hmFin

private theorem hexDecodeBody_wp {dst src : SliceVal} {m : _root_.Mem 64}
    {Q : Post HexDecodeRetTy} {A : AbortPost} (hspec : hexDecodeSpec (dst, src, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8, .slice .u8]) => hexDecodeBody x.1 x.2.1)
      (dst, src, PUnit.unit) m Q A := by
  obtain ⟨dbs, sbs, R, hm, hpost⟩ := hspec
  have hPd := sliceBytes_props_of_sep hm
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m :=
    LeanQbe.T.sep_cast hm (by ac_rfl)
  have hPs := sliceBytes_props_of_sep hmSrc
  unfold Func.wpBody hexDecodeBody
  dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, BinOp.wp, HareCmp.evalBits]
  have hParity : ((src.len &&& 1#64) != 0#64) = decide (sbs.length % 2 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    have handMod : (src.len &&& 1#64).toNat = sbs.length % 2 := by
      rw [BitVec.toNat_and, hPs.2.1, BitVec.toNat_ofNat, Nat.and_one_is_mod]
    constructor
    · intro hne h0
      exact hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat, handMod] using h0))
    · intro hne heq
      have := congrArg BitVec.toNat heq
      rw [handMod, BitVec.toNat_ofNat] at this
      exact hne this
  rw [hParity]
  constructor
  · intro hOddBV
    have hOdd : sbs.length % 2 ≠ 0 := decide_eq_true_eq.mp hOddBV
    have hNone : hexDecodeBytes sbs = none := by
      rw [← Option.not_isSome_iff_eq_none, hexDecodeBytes_isSome_iff]
      intro ⟨heven, _⟩; exact hOdd heven
    simpa [hexDecodePureSpec, hNone] using hpost
  · intro hEvenBV
    have hEven : sbs.length % 2 = 0 := by
      have := decide_eq_false_iff_not.mp hEvenBV; omega
    refine hexValidateExpr_wp src sbs (sliceBytes dst dbs ⋆ R) m hmSrc ?_
    dsimp only [UnOp.wp, UnOp.eval]
    constructor
    · intro hInvalidBV
      have hNotAll : sbs.all (fun c => (hexDecodeNibble c).isSome) = false := by
        simpa using hInvalidBV
      have hNone : hexDecodeBytes sbs = none := by
        rw [← Option.not_isSome_iff_eq_none, hexDecodeBytes_isSome_iff]
        intro ⟨_, hall⟩
        have ht : sbs.all (fun c => (hexDecodeNibble c).isSome) = true :=
          List.all_eq_true.mpr hall
        rw [ht] at hNotAll; cases hNotAll
      simpa [hexDecodePureSpec, hNone] using hpost
    · intro hValidBV
      have hAll : ∀ c ∈ sbs, (hexDecodeNibble c).isSome = true :=
        List.all_eq_true.mp (by simpa using hValidBV)
      have hSome : (hexDecodeBytes sbs).isSome = true :=
        (hexDecodeBytes_isSome_iff sbs).mpr ⟨hEven, hAll⟩
      obtain ⟨out, hdOut⟩ := Option.isSome_iff_exists.mp hSome
      have hLenOut := hexDecodeBytes_length sbs out hdOut
      dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro rNeed hrNeed
      rw [hrNeed (by decide : (1#32 : BitVec 32).toNat < IntTy.size.width)]
      unfold evalShrExact
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hneedNat : (src.len >>> (1#32).toNat).toNat = out.length := by
        rw [BitVec.toNat_ushiftRight, hPs.2.1, BitVec.toNat_ofNat]
        change sbs.length >>> 1 = out.length
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
      rw [hPd.2.1, hneedNat]
      constructor
      · intro hTruncBV
        have hTrunc : dbs.length < out.length := decide_eq_true_eq.mp hTruncBV
        simpa [hexDecodePureSpec, hdOut, hTrunc] using hpost
      · intro hFitBV
        have hFit : ¬ dbs.length < out.length := decide_eq_false_iff_not.mp hFitBV
        simp only [hexDecodePureSpec, hdOut, hFit, ↓reduceIte] at hpost
        have hOutEqBV : (src.len >>> (1#32).toNat) = BitVec.ofNat 64 out.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hneedNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [Expr.forWhile, Expr.Wp, unwind]
        intro Inv hInd
        refine loop_inv_of_measure
          (st := .size)
          (fun i m' => i.toNat ≤ out.length ∧
            ∃ dbsCur, dbsCur.length = dbs.length ∧
              (sliceBytes dst dbsCur ⋆ (sliceBytes src sbs ⋆ R)) m' ∧
              dbsCur = out.take i.toNat ++ dbs.drop i.toNat)
          (fun i _ => out.length - i.toNat)
          Inv ?_ (s0 := 0#64) (m0 := m)
          ⟨Nat.zero_le _, dbs, rfl, hm, by simp⟩
        intro i m' ⟨hile, dbsCur, hlenCur, hmCur, hcurEq⟩ hRec
        apply hInd i m'
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
        rw [hneedNat]
        constructor
        · intro hltBV
          have hi : i.toNat < out.length := decide_eq_true_eq.mp hltBV
          obtain ⟨a, b, hiN, loN, h2i1, hs1, hs2, hda, hdb, houtI⟩ :=
            hexDecodeBytes_pair sbs out i.toNat hdOut hi
          have hhi16 := hexDecodeNibble_lt16 a hiN hda
          have hlo16 := hexDecodeNibble_lt16 b loN hdb
          dsimp only [Expr.Wp, BinOp.wp, shlWp, IntTy.isSigned]
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro rS hrS
          rw [hrS (by decide : (1#32 : BitVec 32).toNat < IntTy.size.width)]
          unfold evalShlExact
          have hsIdxNat : (i <<< (1#32).toNat).toNat = 2 * i.toNat :=
            bv64_shl1_toNat i (by omega) (Nat.le_of_lt hPs.2.2)
          have hs1Lt : 2 * i.toNat < sbs.length := by omega
          have hs2Nat : ((i <<< (1#32).toNat) + 1#64).toNat = 2 * i.toNat + 1 := by
            rw [BitVec.toNat_add, hsIdxNat, BitVec.toNat_ofNat]
            change (2 * i.toNat + 1 % 2 ^ 64) % 2 ^ 64 = 2 * i.toNat + 1
            exact Nat.mod_eq_of_lt (by omega)
          have hmSrcCur : (sliceBytes src sbs ⋆ (sliceBytes dst dbsCur ⋆ R)) m' :=
            LeanQbe.T.sep_cast hmCur (by ac_rfl)
          simp only [show (i <<< (1#32).toNat).toNat < src.len.toNat from
            hPs.2.1 ▸ hsIdxNat ▸ hs1Lt, ↓reduceIte]
          obtain ⟨ps1, hps1, hlds1⟩ := loadHare_sliceBytes (hsIdxNat ▸ hs1Lt) hmSrcCur
          refine ⟨ps1, sbs[(i <<< (1#32).toNat).toNat].toBitVec, hps1, hlds1, ?_⟩
          rw [hexDecodeNibblePackedExpr_wp]
          dsimp only [Expr.Wp]
          simp only [show ((i <<< (1#32).toNat) + 1#64).toNat < src.len.toNat from
            hPs.2.1 ▸ hs2Nat ▸ h2i1, ↓reduceIte]
          obtain ⟨ps2, hps2, hlds2⟩ := loadHare_sliceBytes (hs2Nat ▸ h2i1) hmSrcCur
          refine ⟨ps2, sbs[((i <<< (1#32).toNat) + 1#64).toNat].toBitVec, hps2, hlds2, ?_⟩
          rw [hexDecodeNibblePackedExpr_wp]
          dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, shlWp, IntTy.isSigned]
          intro rSh4 hrSh4
          rw [hrSh4 (by decide : (4#32 : BitVec 32).toNat < IntTy.u8.width)]
          unfold evalIntCast
          simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
          have hPack1 := (hexDecodeNibblePackedBV_eq sbs[(i <<< (1#32).toNat).toNat].toBitVec).2 hiN
            (by simp only [hsIdxNat, hs1, UInt8.ofBitVec_toBitVec]; exact hda)
          have hPack2 := (hexDecodeNibblePackedBV_eq
            sbs[((i <<< (1#32).toNat) + 1#64).toNat].toBitVec).2 loN
            (by simp only [hs2Nat, hs2, UInt8.ofBitVec_toBitVec]; exact hdb)
          have hshl4 :
              (hiN.toBitVec <<< (4#32).toNat ||| loN.toBitVec) = out[i.toNat].toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [houtI]
            change (hiN.toBitVec <<< (4#32).toNat ||| loN.toBitVec).toNat =
              (UInt8.ofNat (hiN.toNat * 16 + loN.toNat)).toNat
            rw [UInt8.toNat_ofNat', BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
            change (hiN.toNat <<< 4 % 2 ^ 8 ||| loN.toNat) = (hiN.toNat * 16 + loN.toNat) % 256
            have hshift : hiN.toNat <<< 4 = hiN.toNat * 16 := by
              rw [Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide]
            rw [hshift, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hb16 : ∀ k1 : Fin 16, ∀ k2 : Fin 16, k1.1 * 16 ||| k2.1 = k1.1 * 16 + k2.1 := by
              decide
            exact hb16 ⟨hiN.toNat, hhi16⟩ ⟨loN.toNat, hlo16⟩
          have hiDstLt : i.toNat < dst.len.toNat := by omega
          have hiDstCur : i.toNat < dbsCur.length := by omega
          dsimp only [Expr.Wp, Expr.seq]
          simp only [hiDstLt, ↓reduceIte]
          rw [hPack1, hPack2, hshl4]
          obtain ⟨pd, hpd, hokd, hmd⟩ := store_sliceBytes out[i.toNat].toBitVec hiDstCur hmCur
          refine ⟨pd, hpd, hokd, ?_⟩
          rw [UInt8.ofBitVec_toBitVec] at hmd
          have hDropLen : 1 ≤ (dbs.drop i.toNat).length := by
            simp only [List.length_drop]; omega
          have hPrefLen : (out.take i.toNat).length = i.toNat :=
            List.length_take_of_le (by omega)
          have hSing := list_set_single_append (out.take i.toNat) (dbs.drop i.toNat)
            hDropLen out[i.toNat]
          rw [hPrefLen] at hSing
          have hStepEq : dbsCur.set i.toNat out[i.toNat] =
              out.take (i.toNat + 1) ++ dbs.drop (i.toNat + 1) := by
            rw [hcurEq, hSing, ← list_take_succ out i.toNat hi, List.drop_drop, Nat.add_comm]
          have hi1 := bv64_add_one_toNat i hi (by omega : out.length < 2 ^ 64)
          have hlen2 : (dbsCur.set i.toNat out[i.toNat]).length = dbs.length := by
            rw [List.length_set]; exact hlenCur
          refine hRec (i + 1#64) _ ⟨by omega, _, hlen2,
            hmd, by simpa [hi1] using hStepEq⟩ (by omega)
        · intro hgeBV
          have hi : ¬ i.toNat < out.length := decide_eq_false_iff_not.mp hgeBV
          have heqLen : i.toNat = out.length := by omega
          dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, unwind]
          have hmFin :
              (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' := by
            simpa [hcurEq, heqLen] using hmCur
          rw [hOutEqBV]
          exact hpost m' hmFin

private theorem hexNibbleCharExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (hexNibbleCharExpr e₁) (hexNibbleCharExpr e₂) :=
  .let_ he fun _ _ =>
  .let_ (.binop _ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _)) (.const _))
    fun _ _ =>
  .let_ (.binop _ (.binop _ (.const _) (.var (.head _))) (.const _)) fun _ _ =>
  .binop _ (.binop _ (.binop _ (.var (.tail _ (.tail _ (.head _)))) (.const _)) (.const _))
    (.var (.head _))

private theorem hexDecodeNibblePackedExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (hexDecodeNibblePackedExpr e₁) (hexDecodeNibblePackedExpr e₂) :=
  .let_ (.cast _ he) fun _ _ =>
  .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
  .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (.tail _ (.head _))))
      (.binop _ (.var (.tail _ (.head _))) (.const _))) (.const _)) (.const _)) fun _ _ =>
  .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (.tail _ (.head _))))
      (.binop _ (.var (.tail _ (.head _))) (.const _))) (.const _)) (.const _)) fun _ _ =>
  .let_ (.binop _ (.var (.tail _ (.head _))) (.var (.head _))) fun _ _ =>
  .let_ (.binop _ (.const _) (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
  .let_ (.binop _ (.const _) (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
  .let_ (.binop _
      (.binop _ (.var (.tail _ (.head _)))
        (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          (.const _)))
      (.binop _ (.var (.head _))
        (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          (.const _)))) fun _ _ =>
  .binop _ (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.const _))
    (.binop _ (.var (.head _)) (.const _))

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

private theorem hexEncodeBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (hexEncodeBody d₁ s₁) (hexEncodeBody d₂ s₂) := by
  unfold hexEncodeBody Expr.forWhile Expr.mkTagged Expr.seq
  refine .if_ (.binop _ (.binop _ (.sliceLen (.var hd)) (.const _)) (.sliceLen (.var hs)))
    (.cast _ (.const _)) ?_
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.sliceLen (.var (by hare_mem)))) ?_ ?_
  · refine .let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
      .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
      .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
      .let_ (.sliceStore (.var (by hare_mem)) (.var (.head _))
        (hexNibbleCharExpr_wf (.var (by hare_mem)))) fun _ _ =>
      .let_ (.sliceStore (.var (by hare_mem))
        (.binop _ (.var (by hare_mem)) (.const _))
        (hexNibbleCharExpr_wf (.var (by hare_mem)))) fun _ _ =>
      .jump (by simp) (.binop _ (.var (by hare_mem)) (.const _))
  · exact .jump (by simp) (.cast _ (.binop _ (.sliceLen (.var (by hare_mem))) (.const _)))

private theorem hexValidateExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (hexValidateExpr s₁) (hexValidateExpr s₂) := by
  unfold hexValidateExpr Expr.forWhile
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.var (.head _)) (.sliceLen (.var (by hare_mem)))) ?_
      (.jump (by simp) (.const _))
  refine .let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
    .let_ (hexDecodeNibblePackedExpr_wf (.var (.head _))) fun _ _ =>
    .if_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _))
      (.jump (by simp) (.const _))
      (.jump (by simp) (.binop _ (.var (by hare_mem)) (.const _)))

private theorem hexDecodeBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (hexDecodeBody d₁ s₁) (hexDecodeBody d₂ s₂) := by
  unfold hexDecodeBody Expr.forWhile Expr.mkTagged Expr.seq
  refine .if_ (.binop _ (.binop _ (.sliceLen (.var hs)) (.const _)) (.const _))
    (.cast _ (.const _))
    (.if_ (.unop _ (hexValidateExpr_wf hs)) (.cast _ (.const _)) ?_)
  refine .let_ (.binop _ (.sliceLen (.var hs)) (.const _)) fun _ _ =>
    .if_ (.binop _ (.sliceLen (.var (by hare_mem))) (.var (.head _)))
      (.cast _ (.const _)) ?_
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) ?_
    (.jump (by simp) (.cast _ (.var (by hare_mem))))
  refine .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
    .let_ (hexDecodeNibblePackedExpr_wf (.var (.head _))) fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem))
      (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (hexDecodeNibblePackedExpr_wf (.var (.head _))) fun _ _ =>
    .let_ (.cast _ (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.cast _ (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.var (.head _)))
      fun _ _ =>
    .let_ (.sliceStore (.var (by hare_mem)) (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
    .jump (by simp) (.binop _ (.var (by hare_mem)) (.const _))

/-- Well-formedness of `hexMod`. -/
theorem hexMod_wf : hexMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold hexMod
  refine .letFn _ (fun _ _ => by unfold hexEncodedLenBody; hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => hexEncodeBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => hexDecodeBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

/-- Total abort-free WP correctness of `hexMod` (`<= std3`). -/
theorem hexMod_wp : hexMod.Wp hexSpecs := by
  unfold ClosedModule.Wp hexMod
  dsimp only [Module.Wp]
  refine ⟨hexEncodedLenSpec, fun ⟨n, ()⟩ m Q A h => ?_, ?_⟩
  · unfold Func.wpBody hexEncodedLenBody
    dsimp only [Expr.Wp, BinOp.wp]
    exact h
  refine ⟨hexEncodeSpec, fun ⟨dst, src, ()⟩ m Q A h => hexEncodeBody_wp h, ?_⟩
  refine ⟨hexDecodeSpec, fun ⟨dst, src, ()⟩ m Q A h => hexDecodeBody_wp h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end compiler correctness for `hexMod` via `ClosedModule.toT_ok` (`<= std3`). -/
theorem hexMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ hexTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        hexSpecs hexMod.exportSyms :=
  hexMod.toT_ok hexMod_wf hexMod_wp

end

end LeanQbe.T.Frontend.Hare.Std
