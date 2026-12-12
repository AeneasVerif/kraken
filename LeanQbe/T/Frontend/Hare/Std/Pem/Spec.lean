/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Bytes
import LeanQbe.T.Frontend.Hare.Std.Base64.Spec
import LeanQbe.T.Logic.BvBitTactics

/-!
# RFC 7468 PEM & Strict RFC 4648 Base64 Mathematical Specifications (`Hare.Std.Pem.Spec`)

Pure mathematical specifications, structural/fuel-irrelevance lemmas, and headline RFC 4648
round-trip & strict canonicality theorems (`pemB64_roundtrip`, `pemB64Decode_canonical`, `<= std3`)
reused by `LeanQbe.T.Frontend.Hare.Std.Pem`.
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Frontend.Hare.Std.Pem

open LeanQbe.T.Frontend.Hare.Std (b64EncodeChar b64DecodeChar b64EncodeBytes b64DecodeBytes
  b64DecodeBytes_encodeBytes b64EncodeBytes_of_decodeBytes)
open LeanQbe.T.Frontend.Hare.Std.Bytes (subBytes subBytes_length isAsciiWs u8_beq_bv u8_ule_bv)

/-! ## 1. Public Framing Types & Constant Markers -/

@[expose] public section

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
  deriving DecidableEq

/-- Result of scanning for the next PEM block. -/
inductive PemNextResult where | block (sp : PemSpanSpec) | done | invalid
  deriving DecidableEq

/-- Result of strict RFC 7468 / RFC 4648 Base64 decoding. -/
inductive PemB64Result where | ok (out : List UInt8) | invalid deriving DecidableEq

end

/-! ## 2. Pure RFC 7468 & Strict RFC 4648 Specifications -/

public section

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
        if _h : i < bs.length then
          if bs[i] == 0x0A then i else go d (i + 1)
        else i
  go (bs.length - off) off

/-- Strip at most one trailing `'\r'` (`0x0D`) from a line slice. -/
def stripCrSpec (line : List UInt8) : List UInt8 :=
  if _h : 0 < line.length then
    if line[line.length - 1] == 0x0D then subBytes line 0 (line.length - 1) else line
  else line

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
private noncomputable def b64EncChar (s : UInt8) : UInt8 :=
  b64EncodeChar false s.toNat

/-- Pure RFC 4648 standard Base64 encoder (reusing `Base64.Spec.b64EncodeBytes`). -/
noncomputable def b64EncodeSpec : List UInt8 → List UInt8 :=
  b64EncodeBytes false true

/-- Skip ASCII whitespace starting at `pos` in `bs`. -/
noncomputable def nextNonWsSpec (bs : List UInt8) (pos : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, i => i
    | d + 1, i => if _h : i < bs.length then if isAsciiWs bs[i] then go d (i + 1) else i else i
  go (bs.length - pos) pos

/-- Pure strict RFC 4648 §3.5 Base64 decoder on a whitespace-free byte list. -/
noncomputable def b64DecodeClean (s : List UInt8) : PemB64Result :=
  match b64DecodeBytes false true s with
  | some out => .ok out
  | none => .invalid

/-- Pure strict RFC 7468 / RFC 4648 Base64 decoder specification (ignoring ASCII whitespace). -/
noncomputable def pemB64DecodeSpec (bs : List UInt8) : PemB64Result :=
  b64DecodeClean (bs.filter fun b => !isAsciiWs b)

end

/-! ## 3. O(1) BitVec Bridges, Spec Equations & Fuel Irrelevance -/

private theorem u8_decide_le (a b : UInt8) :
    decide (a ≤ b) = a.toBitVec.ule b.toBitVec :=
  Bool.eq_iff_iff.mpr <| by
    simp only [decide_eq_true_eq, UInt8.le_iff_toBitVec_le, BitVec.le_def, BitVec.ule]

public theorem isPemLabelChar_ofBitVec (b : BitVec 8) :
    isPemLabelChar (UInt8.ofBitVec b) =
      (((0x21#8).ule b && b.ule 0x2C#8) || ((0x2E#8).ule b && b.ule 0x7E#8)) := by
  let u := UInt8.ofBitVec b
  unfold isPemLabelChar
  change (((decide (0x21 ≤ u) && decide (u ≤ 0x2C)) ||
    (decide (0x2E ≤ u) && decide (u ≤ 0x7E)))) = _
  rw [u8_decide_le 0x21 u, u8_decide_le u 0x2C, u8_decide_le 0x2E u, u8_decide_le u 0x7E]
  rfl

public theorem b64Val_ofBitVec_eq (b : BitVec 8) :
    (b64ValSpec (UInt8.ofBitVec b)).toBitVec =
      (if ((0x41#8).ule b && b.ule 0x5A#8) then b - 0x41#8
       else if ((0x61#8).ule b && b.ule 0x7A#8) then (b - 0x61#8) + 26#8
       else if ((0x30#8).ule b && b.ule 0x39#8) then (b - 0x30#8) + 52#8
       else if b == 0x2B#8 then 62#8
       else if b == 0x2F#8 then 63#8
       else if b == 0x3D#8 then 64#8
       else if isAsciiWs (UInt8.ofBitVec b) then 65#8
       else 255#8) := by
  unfold b64ValSpec
  change (if decide (0x41 ≤ UInt8.ofBitVec b) && decide (UInt8.ofBitVec b ≤ 0x5A) then
         UInt8.ofBitVec b - 0x41
       else if decide (0x61 ≤ UInt8.ofBitVec b) && decide (UInt8.ofBitVec b ≤ 0x7A) then
         UInt8.ofBitVec b - 0x61 + 26
       else if decide (0x30 ≤ UInt8.ofBitVec b) && decide (UInt8.ofBitVec b ≤ 0x39) then
         UInt8.ofBitVec b - 0x30 + 52
       else if UInt8.ofBitVec b == 0x2B then 62
       else if UInt8.ofBitVec b == 0x2F then 63
       else if UInt8.ofBitVec b == 0x3D then 64
       else if isAsciiWs (UInt8.ofBitVec b) then 65
       else 255).toBitVec = _
  rw [u8_decide_le 0x41 (UInt8.ofBitVec b), u8_decide_le (UInt8.ofBitVec b) 0x5A,
    u8_decide_le 0x61 (UInt8.ofBitVec b), u8_decide_le (UInt8.ofBitVec b) 0x7A,
    u8_decide_le 0x30 (UInt8.ofBitVec b), u8_decide_le (UInt8.ofBitVec b) 0x39,
    ← u8_beq_bv (UInt8.ofBitVec b) 0x2B 0x2B#8 rfl,
    ← u8_beq_bv (UInt8.ofBitVec b) 0x2F 0x2F#8 rfl,
    ← u8_beq_bv (UInt8.ofBitVec b) 0x3D 0x3D#8 rfl]
  simp only [apply_ite UInt8.toBitVec]
  rfl

public theorem pemValidLabelSpec_eq (bs : List UInt8) :
    pemValidLabelSpec bs = (!bs.isEmpty && pemValidLabelAux bs true bs.length) := by
  dsimp only [pemValidLabelSpec]

public theorem pemValidLabelAux_zero (bs : List UInt8) (prevSep : Bool) :
    pemValidLabelAux bs prevSep 0 = !prevSep := by
  dsimp only [pemValidLabelAux]

public theorem pemValidLabelAux_succ (bs : List UInt8) (prevSep : Bool) (k : Nat) :
    pemValidLabelAux bs prevSep (k + 1) =
      let b := bs.getD (bs.length - (k + 1)) 0
      if isPemLabelChar b then pemValidLabelAux bs false k
      else if (b == 0x20 || b == 0x2D) && !prevSep && k > 0 then pemValidLabelAux bs true k
      else false := by
  dsimp only [pemValidLabelAux]

public theorem stripCrSpec_eq (line : List UInt8) :
    stripCrSpec line =
      if h : 0 < line.length then
        if line[line.length - 1] == 0x0D then subBytes line 0 (line.length - 1) else line
      else line := by
  dsimp only [stripCrSpec]

public theorem stripCrSpec_length_le (line : List UInt8) :
    (stripCrSpec line).length ≤ line.length := by
  dsimp only [stripCrSpec]
  by_cases h0 : 0 < line.length
  · simp only [h0, ↓reduceDIte]
    by_cases hcr : (line[line.length - 1] == 0x0D) = true
    · simp only [hcr, ↓reduceIte, subBytes_length (Nat.zero_le _) (Nat.sub_le _ _)]; omega
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h0, ↓reduceDIte]; exact Nat.le_refl _

private theorem findEolSpec_go_bounds (bs : List UInt8) :
    ∀ d i, i + d = bs.length →
      i ≤ findEolSpec.go bs d i ∧ findEolSpec.go bs d i ≤ bs.length
  | 0, i, hid => by dsimp only [findEolSpec.go]; omega
  | d + 1, i, hid => by
      dsimp only [findEolSpec.go]
      have hi : i < bs.length := by omega
      simp only [hi, ↓reduceDIte]
      by_cases hlf : (bs[i] == 0x0A) = true
      · simp only [hlf, ↓reduceIte]; omega
      · simp only [hlf, Bool.false_eq_true, ↓reduceIte]
        have := findEolSpec_go_bounds bs d (i + 1) (by omega)
        omega

public theorem findEolSpec_bounds {bs : List UInt8} {off : Nat} (hoff : off ≤ bs.length) :
    off ≤ findEolSpec bs off ∧ findEolSpec bs off ≤ bs.length :=
  findEolSpec_go_bounds bs (bs.length - off) off (by omega)

public theorem findEolSpec_of_ge {bs : List UInt8} {off : Nat} (hge : bs.length ≤ off) :
    findEolSpec bs off = off := by
  dsimp only [findEolSpec]
  rw [Nat.sub_eq_zero_of_le hge]
  dsimp only [findEolSpec.go]

public theorem findEolSpec_of_lt {bs : List UInt8} {off : Nat} (hlt : off < bs.length) :
    findEolSpec bs off = if bs[off] == 0x0A then off else findEolSpec bs (off + 1) := by
  dsimp only [findEolSpec]
  have hsub : bs.length - off = (bs.length - (off + 1)) + 1 := by omega
  rw [hsub]
  dsimp only [findEolSpec.go]
  simp only [hlt, ↓reduceDIte]

public theorem pemScanEndSpec_zero (bs : List UInt8) (lo ll bo pos : Nat) :
    pemScanEndSpec bs lo ll bo 0 pos = .invalid := by
  dsimp only [pemScanEndSpec]

public theorem pemScanEndSpec_succ (bs : List UInt8) (lo ll bo fuel pos : Nat) :
    pemScanEndSpec bs lo ll bo (fuel + 1) pos =
      if pos ≥ bs.length then .invalid
      else
        let eol := findEolSpec bs pos
        let nextPos := if eol < bs.length then eol + 1 else eol
        let line := stripCrSpec (subBytes bs pos eol)
        if pemEndPrefix.isPrefixOf line then
          if line.length ≥ 15 && pemDashes5.isSuffixOf line &&
              (subBytes bs lo (lo + ll) == subBytes line 9 (line.length - 5)) then
            .block ⟨lo, ll, bo, pos - bo, nextPos⟩
          else .invalid
        else pemScanEndSpec bs lo ll bo fuel nextPos := by
  dsimp only [pemScanEndSpec]

public theorem pemScanBeginSpec_zero (bs : List UInt8) (pos : Nat) :
    pemScanBeginSpec bs 0 pos = .done := by
  dsimp only [pemScanBeginSpec]

public theorem pemScanBeginSpec_succ (bs : List UInt8) (fuel pos : Nat) :
    pemScanBeginSpec bs (fuel + 1) pos =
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
        else pemScanBeginSpec bs fuel nextPos := by
  dsimp only [pemScanBeginSpec]

public theorem pemNextSpanSpec_eq (bs : List UInt8) :
    pemNextSpanSpec bs = pemScanBeginSpec bs (bs.length + 1) 0 := by
  dsimp only [pemNextSpanSpec]

public theorem pemScanEndSpec_fuel_irrel (bs : List UInt8) (lo ll bo : Nat) :
    ∀ (f1 f2 pos : Nat), bs.length - pos < f1 → bs.length - pos < f2 →
      pemScanEndSpec bs lo ll bo f1 pos = pemScanEndSpec bs lo ll bo f2 pos
  | 0, _, _, h, _ | _, 0, _, _, h => by omega
  | f1 + 1, f2 + 1, pos, hf1, hf2 => by
      dsimp only [pemScanEndSpec]
      by_cases hge : pos ≥ bs.length
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte]
        have heolB := findEolSpec_bounds (bs := bs) (off := pos) (by omega)
        by_cases hp : pemEndPrefix.isPrefixOf (stripCrSpec (subBytes bs pos (findEolSpec bs pos)))
        · simp only [hp, ↓reduceIte]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          by_cases he : findEolSpec bs pos < bs.length <;>
            simp only [he, ↓reduceIte] <;>
            exact pemScanEndSpec_fuel_irrel bs lo ll bo f1 f2 _ (by omega) (by omega)

public theorem pemScanBeginSpec_fuel_irrel (bs : List UInt8) :
    ∀ (f1 f2 pos : Nat), bs.length - pos < f1 → bs.length - pos < f2 →
      pemScanBeginSpec bs f1 pos = pemScanBeginSpec bs f2 pos
  | 0, _, _, h, _ | _, 0, _, _, h => by omega
  | f1 + 1, f2 + 1, pos, hf1, hf2 => by
      dsimp only [pemScanBeginSpec]
      by_cases hge : pos ≥ bs.length
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte]
        have heolB := findEolSpec_bounds (bs := bs) (off := pos) (by omega)
        by_cases hp : pemBeginPrefix.isPrefixOf (stripCrSpec (subBytes bs pos (findEolSpec bs pos)))
        · simp only [hp, ↓reduceIte]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          by_cases he : findEolSpec bs pos < bs.length <;>
            simp only [he, ↓reduceIte] <;>
            exact pemScanBeginSpec_fuel_irrel bs f1 f2 _ (by omega) (by omega)

private theorem filter_drop_nextNonWs (bs : List UInt8) :
    ∀ (d pos : Nat), pos + d = bs.length →
      pos ≤ nextNonWsSpec.go bs d pos ∧ nextNonWsSpec.go bs d pos ≤ bs.length ∧
      (bs.drop pos).filter (fun b => !isAsciiWs b) =
        if h : nextNonWsSpec.go bs d pos < bs.length then
          bs[nextNonWsSpec.go bs d pos] ::
            (bs.drop (nextNonWsSpec.go bs d pos + 1)).filter (fun b => !isAsciiWs b)
        else []
  | 0, pos, hpd => by
      dsimp only [nextNonWsSpec.go]
      exact ⟨Nat.le_refl _, by omega, by
        simp only [List.drop_eq_nil_of_le (by omega : bs.length ≤ pos), List.filter_nil,
          show ¬ pos < bs.length by omega, ↓reduceDIte]⟩
  | d + 1, pos, hpd => by
      have hlt : pos < bs.length := by omega
      dsimp only [nextNonWsSpec.go]; simp only [hlt, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hlt, List.filter_cons]
      by_cases hws : isAsciiWs bs[pos] = true
      · simp only [hws, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2, h3⟩ := filter_drop_nextNonWs bs d (pos + 1) (by omega)
        exact ⟨by omega, h2, h3⟩
      · have hwsF : isAsciiWs bs[pos] = false := Bytes.bool_eq_false_of_imp _ hws
        simp only [hwsF, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
        exact ⟨Nat.le_refl _, by omega, trivial⟩

public theorem nextNonWs_filter (bs : List UInt8) (pos : Nat) (hpos : pos ≤ bs.length) :
    pos ≤ nextNonWsSpec bs pos ∧ nextNonWsSpec bs pos ≤ bs.length ∧
    (bs.drop pos).filter (fun b => !isAsciiWs b) =
      if h : nextNonWsSpec bs pos < bs.length then
        bs[nextNonWsSpec bs pos] ::
          (bs.drop (nextNonWsSpec bs pos + 1)).filter (fun b => !isAsciiWs b)
      else [] :=
  filter_drop_nextNonWs bs (bs.length - pos) pos (by omega)

public theorem nextNonWsSpec_of_ge {bs : List UInt8} {pos : Nat} (hge : bs.length ≤ pos) :
    nextNonWsSpec bs pos = pos := by
  dsimp only [nextNonWsSpec]
  rw [Nat.sub_eq_zero_of_le hge]
  dsimp only [nextNonWsSpec.go]

public theorem nextNonWsSpec_of_lt {bs : List UInt8} {pos : Nat} (hlt : pos < bs.length) :
    nextNonWsSpec bs pos =
      if isAsciiWs bs[pos] then nextNonWsSpec bs (pos + 1) else pos := by
  dsimp only [nextNonWsSpec]
  have hsub : bs.length - pos = (bs.length - (pos + 1)) + 1 := by omega
  rw [hsub]
  dsimp only [nextNonWsSpec.go]
  simp only [hlt, ↓reduceDIte]

/-! ## 4. Shared Base64 Bit-Packing & Decoder Step Lemmas -/

private theorem u8_shl_or_of_lt (x y : UInt8) (k : Nat) (hk : k < 8) (hy : y.toNat < 2 ^ k) :
    (x <<< UInt8.ofNat k) ||| y = UInt8.ofNat ((x.toNat % 2 ^ (8 - k)) * 2 ^ k + y.toNat) := by
  apply UInt8.toNat.inj
  have hxpow : x.toNat * 2 ^ k % 2 ^ 8 = (x.toNat % 2 ^ (8 - k)) * 2 ^ k := by
    have h28 : (2 ^ 8 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [h28, Nat.mul_mod_mul_right]
  have hlt256 : (x.toNat % 2 ^ (8 - k)) * 2 ^ k + y.toNat < 256 := by
    have hmod : x.toNat % 2 ^ (8 - k) < 2 ^ (8 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h28 : 2 ^ (8 - k) * 2 ^ k = 256 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : (x.toNat % 2 ^ (8 - k) + 1) * 2 ^ k ≤ 256 := by
      calc (x.toNat % 2 ^ (8 - k) + 1) * 2 ^ k
          ≤ 2 ^ (8 - k) * 2 ^ k := Nat.mul_le_mul_right _ hmod
        _ = 256 := h28
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 256), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, hxpow,
    ← Nat.shiftLeft_eq, Nat.or_comm, LeanQbe.T.nat_or_shl y.toNat _ k hy,
    Nat.add_comm y.toNat _, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt256]

private theorem u8_and_two_pow_sub_one (c : UInt8) (k : Nat) (hk : k ≤ 8) :
    (c &&& UInt8.ofNat (2 ^ k - 1)).toNat = c.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 256 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [UInt8.toNat_and, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem b64ValSpec_eq_decodeChar (b : UInt8) :
    (b64ValSpec b < 64 → b64DecodeChar false b = some (b64ValSpec b)) ∧
    (∀ v, b64DecodeChar false b = some v → b64ValSpec b = v ∧ v < 64) ∧
    (b64ValSpec b = 64 ↔ b = 61) := by
  have hlt64 : ∀ n : Nat, n < 64 → UInt8.ofNat n < (64 : UInt8) := fun n hn =>
    UInt8.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hn)
  unfold b64ValSpec b64DecodeChar
  by_cases hU : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hU' : (0x41 ≤ b && b ≤ 0x5A) = true := by simp [UInt8.le_iff_toNat_le, hU]
    have h65 : (0x41 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr hU.1
    have heq : b - 0x41 = UInt8.ofNat (b.toNat - 65) := UInt8.toNat.inj (by
      rw [UInt8.toNat_sub_of_le b 0x41 h65, UInt8.toNat_ofNat']; change b.toNat - 65 = _; omega)
    simp only [hU', ↓reduceIte, hU, and_self, heq]
    refine ⟨fun _ => trivial, fun v hv => ?_,
      ⟨fun h => by
        have hn := congrArg UInt8.toNat h
        rw [UInt8.toNat_ofNat'] at hn; change (b.toNat - 65) % 256 = 64 at hn; omega,
       fun h => by subst h; simp at hU⟩⟩
    · simp only [Option.some.injEq] at hv
      subst hv
      exact ⟨rfl, hlt64 _ (by omega)⟩
  · have hU' : (0x41 ≤ b && b ≤ 0x5A) = false := by simp [UInt8.le_iff_toNat_le]; omega
    by_cases hL : 97 ≤ b.toNat ∧ b.toNat ≤ 122
    · have hL' : (0x61 ≤ b && b ≤ 0x7A) = true := by simp [UInt8.le_iff_toNat_le, hL]
      have h97 : (0x61 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr hL.1
      have heq : b - 0x61 + 26 = UInt8.ofNat (b.toNat - 71) := UInt8.toNat.inj (by
        rw [UInt8.toNat_add, UInt8.toNat_sub_of_le b 0x61 h97, UInt8.toNat_ofNat']
        change (b.toNat - 97 + 26) % 2 ^ 8 = _; omega)
      simp only [hU', hL', Bool.false_eq_true, ↓reduceIte, hU, hL, and_self, heq]
      refine ⟨fun _ => trivial, fun v hv => ?_,
        ⟨fun h => by
          have hn := congrArg UInt8.toNat h
          rw [UInt8.toNat_ofNat'] at hn; change (b.toNat - 71) % 256 = 64 at hn; omega,
         fun h => by subst h; simp at hL⟩⟩
      · simp only [Option.some.injEq] at hv
        subst hv
        exact ⟨rfl, hlt64 _ (by omega)⟩
    · have hL' : (0x61 ≤ b && b ≤ 0x7A) = false := by simp [UInt8.le_iff_toNat_le]; omega
      by_cases hD : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · have hD' : (0x30 ≤ b && b ≤ 0x39) = true := by simp [UInt8.le_iff_toNat_le, hD]
        have h48 : (0x30 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr hD.1
        have heq : b - 0x30 + 52 = UInt8.ofNat (b.toNat + 4) := UInt8.toNat.inj (by
          rw [UInt8.toNat_add, UInt8.toNat_sub_of_le b 0x30 h48, UInt8.toNat_ofNat']
          change (b.toNat - 48 + 52) % 2 ^ 8 = _; omega)
        simp only [hU', hL', hD', Bool.false_eq_true, ↓reduceIte, hU, hL, hD, and_self, heq]
        refine ⟨fun _ => trivial, fun v hv => ?_,
          ⟨fun h => by
            have hn := congrArg UInt8.toNat h
            rw [UInt8.toNat_ofNat'] at hn; change (b.toNat + 4) % 256 = 64 at hn; omega,
           fun h => by subst h; simp at hD⟩⟩
        · simp only [Option.some.injEq] at hv
          subst hv
          exact ⟨rfl, hlt64 _ (by omega)⟩
      · have hD' : (0x30 ≤ b && b ≤ 0x39) = false := by simp [UInt8.le_iff_toNat_le]; omega
        simp only [hU', hL', hD', Bool.false_eq_true, ↓reduceIte, hU, hL, hD]
        by_cases h43 : b = 43
        · subst h43
          exact ⟨fun _ => rfl, fun v hv => by cases hv; decide, ⟨by decide, by decide⟩⟩
        · by_cases h47 : b = 47
          · subst h47
            exact ⟨fun _ => rfl, fun v hv => by cases hv; decide, ⟨by decide, by decide⟩⟩
          · by_cases h61 : b = 61
            · subst h61
              exact ⟨fun h => absurd h (by decide), (fun _ hv => by cases hv),
                ⟨fun _ => rfl, fun _ => rfl⟩⟩
            · have hb43 : (b == 0x2B) = false := beq_false_of_ne h43
              have hb47 : (b == 0x2F) = false := beq_false_of_ne h47
              have hb61 : (b == 0x3D) = false := beq_false_of_ne h61
              simp only [hb43, hb47, hb61, Bool.false_eq_true, ↓reduceIte]
              split
              · exact ⟨fun h => absurd h (by decide), (fun _ hv => by cases hv),
                  ⟨fun h => absurd h (by decide), fun h => absurd h h61⟩⟩
              · exact ⟨fun h => absurd h (by decide), (fun _ hv => by cases hv),
                  ⟨fun h => absurd h (by decide), fun h => absurd h h61⟩⟩

public theorem pemB64DecodeSpec_eq (bs : List UInt8) :
    pemB64DecodeSpec bs = b64DecodeClean (bs.filter fun b => !isAsciiWs b) := by
  dsimp only [pemB64DecodeSpec]

public theorem b64DecodeClean_nil : b64DecodeClean [] = .ok [] := by
  dsimp only [b64DecodeClean, b64DecodeBytes, Option.bind]

public theorem b64DecodeClean_single (x0 : UInt8) : b64DecodeClean [x0] = .invalid := by
  dsimp only [b64DecodeClean, b64DecodeBytes, Option.bind]

private theorem b_ite_t {α : Sort _} (a b : α) : (if (true = true) then a else b) = a := by simp
private theorem b_ite_f {α : Sort _} (a b : α) : (if (false = true) then a else b) = b := by simp

public theorem b64DecodeClean_two (x0 x1 : UInt8) : b64DecodeClean [x0, x1] = .invalid := by
  dsimp only [b64DecodeClean, b64DecodeBytes, Option.bind]
  rw [b_ite_t]

public theorem b64DecodeClean_three (x0 x1 x2 : UInt8) :
    b64DecodeClean [x0, x1, x2] = .invalid := by
  dsimp only [b64DecodeClean, b64DecodeBytes, Option.bind]
  rw [b_ite_t]

private theorem b64DecodeClean_cons4_pack {c0 c1 c2 c3 : UInt8}
    (hc0 : c0 < 64) (hc1 : c1 < 64) (hc2 : c2 < 64) (hc3 : c3 < 64) :
    UInt8.ofNat (c0.toNat * 4 + c1.toNat / 16) = (c0 <<< 2) ||| (c1 >>> 4) ∧
    UInt8.ofNat (c1.toNat % 16 * 16 + c2.toNat / 4) = (c1 <<< 4) ||| (c2 >>> 2) ∧
    UInt8.ofNat (c2.toNat % 4 * 64 + c3.toNat) = (c2 <<< 6) ||| c3 := by
  have h0 : c0.toNat < 64 := hc0
  have h1 : c1.toNat < 64 := hc1
  have h2 : c2.toNat < 64 := hc2
  have h3 : c3.toNat < 64 := hc3
  have hs1 : (c1 >>> 4).toNat = c1.toNat / 16 := by
    rw [UInt8.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs2 : (c2 >>> 2).toNat = c2.toNat / 4 := by
    rw [UInt8.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_⟩
  · have e := u8_shl_or_of_lt c0 (c1 >>> 4) 2 (by decide)
      (by rw [hs1]; exact Nat.div_lt_of_lt_mul h1)
    rw [hs1, Nat.mod_eq_of_lt h0] at e
    exact e.symm
  · have e := u8_shl_or_of_lt c1 (c2 >>> 2) 4 (by decide)
      (by rw [hs2]; exact Nat.div_lt_of_lt_mul h2)
    rw [hs2] at e
    exact e.symm
  · have e := u8_shl_or_of_lt c2 c3 6 (by decide) h3
    exact e.symm

public theorem b64DecodeClean_cons4 (x0 x1 x2 x3 : UInt8) (rest : List UInt8) :
    let c0 := b64ValSpec x0; let c1 := b64ValSpec x1
    let c2 := b64ValSpec x2; let c3 := b64ValSpec x3
    b64DecodeClean (x0 :: x1 :: x2 :: x3 :: rest) =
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
      else .invalid := by
  dsimp only
  have hv0 := b64ValSpec_eq_decodeChar x0; have hv1 := b64ValSpec_eq_decodeChar x1
  have hv2 := b64ValSpec_eq_decodeChar x2; have hv3 := b64ValSpec_eq_decodeChar x3
  have hu8lt : ∀ {a b : UInt8}, ¬ b ≤ a → a < b := fun h =>
    UInt8.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (mt UInt8.le_iff_toNat_le.mpr h))
  dsimp only [b64DecodeClean, b64DecodeBytes, Option.bind]
  by_cases h01 : (64 : UInt8) ≤ b64ValSpec x0 ∨ (64 : UInt8) ≤ b64ValSpec x1
  · have h01b : (decide (b64ValSpec x0 ≥ 64) || decide (b64ValSpec x1 ≥ 64)) = true := by
      rcases h01 with h | h <;> simp [h]
    rw [h01b, b_ite_t]
    have hnone : b64DecodeChar false x0 = none ∨ b64DecodeChar false x1 = none := by
      rcases h01 with h | h
      · left; cases hd : b64DecodeChar false x0 with
        | none => rfl
        | some v =>
            have hlt := (hv0.2.1 v hd).2
            rw [← (hv0.2.1 v hd).1] at hlt
            exact absurd hlt (UInt8.not_lt.mpr h)
      · right; cases hd : b64DecodeChar false x1 with
        | none => rfl
        | some v =>
            have hlt := (hv1.2.1 v hd).2
            rw [← (hv1.2.1 v hd).1] at hlt
            exact absurd hlt (UInt8.not_lt.mpr h)
    by_cases hr : rest.isEmpty
    · have hrnil : rest = [] := List.isEmpty_iff.mp hr
      subst hrnil
      rw [List.isEmpty_nil, Bool.and_self, b_ite_t]
      by_cases hx2 : x2 = 61 <;> by_cases hx3 : x3 = 61
      · rw [hx2, hx3, beq_self_eq_true, Bool.and_self, b_ite_t]
        rcases hnone with h | h <;> rw [h]
        cases b64DecodeChar false x0 <;> rfl
      · rw [hx2, bne, beq_self_eq_true, beq_false_of_ne hx3, Bool.and_false, b_ite_f,
          Bool.not_true, Bool.false_and, b_ite_f]
        rcases hnone with h | h <;> rw [h]
        cases b64DecodeChar false x0 <;> rfl
      · rw [bne, beq_false_of_ne hx2, hx3, beq_self_eq_true, Bool.false_and, b_ite_f,
          Bool.not_false, Bool.and_self, b_ite_t]
        rcases hnone with h | h <;> rw [h]
        cases b64DecodeChar false x0 <;> rfl
      · rw [bne, beq_false_of_ne hx2, beq_false_of_ne hx3, Bool.and_false, b_ite_f,
          Bool.not_false, Bool.and_false, b_ite_f]
        rcases hnone with h | h <;> rw [h]
        cases b64DecodeChar false x0 <;> rfl
    · rw [Bool.eq_false_of_ne_true hr, Bool.false_and, b_ite_f]
      rcases hnone with h | h
      · rw [h]
      · rw [h]; cases b64DecodeChar false x0 <;> rfl
  · have hc0 : b64ValSpec x0 < 64 := hu8lt fun h => h01 (.inl h)
    have hc1 : b64ValSpec x1 < 64 := hu8lt fun h => h01 (.inr h)
    have h01b : (decide (b64ValSpec x0 ≥ 64) || decide (b64ValSpec x1 ≥ 64)) = false := by
      simp [UInt8.not_le.mpr hc0, UInt8.not_le.mpr hc1]
    have hd0 := hv0.1 hc0; have hd1 := hv1.1 hc1
    rw [h01b, b_ite_f, hd0, hd1]
    by_cases h23 : b64ValSpec x2 < 64 ∧ b64ValSpec x3 < 64
    · have h23b : (decide (b64ValSpec x2 < 64) && decide (b64ValSpec x3 < 64)) = true := by
        simp [h23.1, h23.2]
      have hd2 := hv2.1 h23.1; have hd3 := hv3.1 h23.2
      have hlt2 := UInt8.lt_iff_toNat_lt.mp h23.1
      have hlt3 := UInt8.lt_iff_toNat_lt.mp h23.2
      have hnat64 : (64 : UInt8).toNat = 64 := rfl
      have hx2 : x2 ≠ 61 := fun h => by
        have h64 := congrArg UInt8.toNat (hv2.2.2.mpr h); rw [hnat64] at h64 hlt2; omega
      have hx3 : x3 ≠ 61 := fun h => by
        have h64 := congrArg UInt8.toNat (hv3.2.2.mpr h); rw [hnat64] at h64 hlt3; omega
      have ⟨hp0, hp1, hp2⟩ := b64DecodeClean_cons4_pack hc0 hc1 h23.1 h23.2
      rw [h23b, b_ite_t, hd2, hd3]
      by_cases hr : rest.isEmpty
      · have hrnil : rest = [] := List.isEmpty_iff.mp hr
        subst hrnil
        rw [List.isEmpty_nil, Bool.and_self, b_ite_t, bne, beq_false_of_ne hx2,
          beq_false_of_ne hx3, Bool.and_false, b_ite_f, Bool.not_false, Bool.true_and, b_ite_f]
        dsimp only [b64DecodeBytes, Option.bind]
        rw [hp0, hp1, hp2]
      · rw [Bool.eq_false_of_ne_true hr, Bool.false_and, b_ite_f]
        cases b64DecodeBytes false true rest with
        | none => dsimp only
        | some _ => dsimp only; rw [hp0, hp1, hp2]
    · have h23b : (decide (b64ValSpec x2 < 64) && decide (b64ValSpec x3 < 64)) = false := by
        by_cases h2 : b64ValSpec x2 < 64
        · simp [h2, show ¬ b64ValSpec x3 < 64 from fun h => h23 ⟨h2, h⟩]
        · simp [h2]
      rw [h23b, b_ite_f]
      have hnone23 : b64DecodeChar false x2 = none ∨ b64DecodeChar false x3 = none := by
        by_cases h2 : b64ValSpec x2 < 64
        · right; have h3 : ¬ b64ValSpec x3 < 64 := fun h => h23 ⟨h2, h⟩
          cases hd : b64DecodeChar false x3 with
          | none => rfl
          | some v =>
              have hlt := (hv3.2.1 v hd).2
              rw [← (hv3.2.1 v hd).1] at hlt
              exact absurd hlt h3
        · left
          cases hd : b64DecodeChar false x2 with
          | none => rfl
          | some v =>
              have hlt := (hv2.2.1 v hd).2
              rw [← (hv2.2.1 v hd).1] at hlt
              exact absurd hlt h2
      by_cases h2p : b64ValSpec x2 < 64 ∧ b64ValSpec x3 = 64
      · have h2pb : (decide (b64ValSpec x2 < 64) && (b64ValSpec x3 == 64)) = true := by
          simp [h2p.1, h2p.2]
        have hx3 : x3 = 61 := hv3.2.2.mp h2p.2
        have hlt2 := UInt8.lt_iff_toNat_lt.mp h2p.1
        have hnat64 : (64 : UInt8).toNat = 64 := rfl
        have hx2 : x2 ≠ 61 := fun h => by
          have h64 := congrArg UInt8.toNat (hv2.2.2.mpr h); rw [hnat64] at h64 hlt2; omega
        have hd2 := hv2.1 h2p.1
        have hdec61 : b64DecodeChar false 61 = none := rfl
        have hmod : ((b64ValSpec x2).toNat % 4 == 0) = ((b64ValSpec x2 &&& 0x03) == 0) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          have ha := u8_and_two_pow_sub_one (b64ValSpec x2) 2 (by decide)
          have h03 : UInt8.ofNat (2 ^ 2 - 1) = (0x03 : UInt8) := rfl
          rw [h03] at ha
          exact ⟨fun h => UInt8.toNat.inj (by rw [ha, h]; rfl),
            fun h => by rw [← ha, h]; rfl⟩
        have ⟨hp0, hp1, _⟩ := b64DecodeClean_cons4_pack hc0 hc1 h2p.1 h2p.1
        rw [h2pb, b_ite_t]
        cases hr : rest.isEmpty
        · rw [Bool.false_and, b_ite_f, hd2, hx3, hdec61, Bool.not_false, Bool.or_true, b_ite_t]
        · rw [Bool.and_true, b_ite_t, hd2, hx3, bne, beq_false_of_ne hx2, beq_self_eq_true,
            Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_self, Bool.or_false,
            b_ite_f, b_ite_t]
          dsimp only
          rw [hp0, hp1, hmod, bne]
          cases ((b64ValSpec x2 &&& 0x03) == 0)
          · rw [Bool.not_false, b_ite_f, b_ite_t]
          · rw [Bool.not_true, b_ite_t, b_ite_f]
      · have h2pb : (decide (b64ValSpec x2 < 64) && (b64ValSpec x3 == 64)) = false := by
          by_cases h2 : b64ValSpec x2 < 64
          · simp [h2, beq_false_of_ne (fun h => h2p ⟨h2, h⟩)]
          · simp [h2]
        rw [h2pb, b_ite_f]
        by_cases h1p : b64ValSpec x2 = 64 ∧ b64ValSpec x3 = 64
        · have h1pb : ((b64ValSpec x2 == 64) && (b64ValSpec x3 == 64)) = true := by
            simp [h1p.1, h1p.2]
          have hx2 : x2 = 61 := hv2.2.2.mp h1p.1
          have hx3 : x3 = 61 := hv3.2.2.mp h1p.2
          have hdec61 : b64DecodeChar false 61 = none := rfl
          have hmod : ((b64ValSpec x1).toNat % 16 == 0) = ((b64ValSpec x1 &&& 0x0F) == 0) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            have ha := u8_and_two_pow_sub_one (b64ValSpec x1) 4 (by decide)
            have h0f : UInt8.ofNat (2 ^ 4 - 1) = (0x0F : UInt8) := rfl
            rw [h0f] at ha
            exact ⟨fun h => UInt8.toNat.inj (by rw [ha, h]; rfl),
              fun h => by rw [← ha, h]; rfl⟩
          have ⟨hp0, _, _⟩ := b64DecodeClean_cons4_pack hc0 hc1 hc0 hc0
          rw [h1pb, b_ite_t]
          cases hr : rest.isEmpty
          · rw [Bool.false_and, b_ite_f, hx2, hx3, hdec61, Bool.not_false, Bool.or_true, b_ite_t]
          · rw [Bool.and_true, b_ite_t, hx2, hx3, beq_self_eq_true, Bool.and_self, b_ite_t,
              Bool.not_true, Bool.or_false, bne]
            dsimp only
            rw [hp0, hmod]
            cases ((b64ValSpec x1 &&& 0x0F) == 0)
            · rw [Bool.not_false, b_ite_f, b_ite_t]
            · rw [Bool.not_true, b_ite_t, b_ite_f]
        · have h1pb : ((b64ValSpec x2 == 64) && (b64ValSpec x3 == 64)) = false := by
            by_cases h2 : b64ValSpec x2 = 64
            · simp [h2, beq_false_of_ne (fun h => h1p ⟨h2, h⟩)]
            · simp [beq_false_of_ne h2]
          rw [h1pb, b_ite_f]
          by_cases hr : rest.isEmpty
          · have hrnil : rest = [] := List.isEmpty_iff.mp hr
            subst hrnil
            rw [List.isEmpty_nil, Bool.and_self, b_ite_t]
            by_cases hx3 : x3 = 61
            · have hx2 : x2 ≠ 61 := fun h => h1p ⟨hv2.2.2.mpr h, hv3.2.2.mpr hx3⟩
              have hn2 : ¬ b64ValSpec x2 < 64 := fun h => h2p ⟨h, hv3.2.2.mpr hx3⟩
              have hd2None : b64DecodeChar false x2 = none := by
                cases hd : b64DecodeChar false x2 with
                | none => rfl
                | some v =>
                    have hlt := (hv2.2.1 v hd).2
                    rw [← (hv2.2.1 v hd).1] at hlt
                    exact absurd hlt hn2
              rw [hx3, bne, beq_false_of_ne hx2, beq_self_eq_true, Bool.false_and, b_ite_f,
                Bool.not_false, Bool.and_self, b_ite_t, hd2None]
            · rw [bne, beq_false_of_ne hx3, Bool.and_false, b_ite_f, Bool.and_false, b_ite_f]
              rcases hnone23 with h | h
              · rw [h]
              · rw [h]; cases b64DecodeChar false x2 <;> rfl
          · rw [Bool.eq_false_of_ne_true hr, Bool.false_and, b_ite_f]
            rcases hnone23 with h | h
            · rw [h]
            · rw [h]; cases b64DecodeChar false x2 <;> rfl

/-! ## 5. Headline RFC 4648 Base64 Round-Trip & Strict Canonicality (`<= std3`) -/

private theorem b64EncodeChar_not_ws (n : Nat) : isAsciiWs (b64EncodeChar false n) = false := by
  have hge43 : 43 ≤ (b64EncodeChar false n).toNat := by
    unfold b64EncodeChar
    have hd : n % 64 < 64 := Nat.mod_lt _ (by decide)
    dsimp only
    split
    · rw [UInt8.toNat_ofNat']; omega
    · split
      · rw [UInt8.toNat_ofNat']; omega
      · split
        · rw [UInt8.toNat_ofNat']; omega
        · split <;> decide
  unfold isAsciiWs
  refine Bool.eq_false_iff.mpr fun h => ?_
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> rw [beq_iff_eq.mp h] at hge43 <;> simp at hge43

private theorem b64EncodeBytes_no_ws :
    ∀ (bs : List UInt8) c, c ∈ b64EncodeBytes false true bs → isAsciiWs c = false
  | [], _, h => nomatch h
  | [_], _, hc => by
      dsimp only [b64EncodeBytes] at hc
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact (by decide : isAsciiWs 61 = false)
      · exact (by decide : isAsciiWs 61 = false)
  | [_, _], _, hc => by
      dsimp only [b64EncodeBytes] at hc
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact (by decide : isAsciiWs 61 = false)
  | _ :: _ :: _ :: rest, x, hx => by
      dsimp only [b64EncodeBytes] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hr
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeChar_not_ws _
      · exact b64EncodeBytes_no_ws rest x hr

/-- **Headline RFC 4648 Base64 exact round-trip theorem (`<= std3`).** -/
public theorem pemB64_roundtrip (bs : List UInt8) :
    pemB64DecodeSpec (b64EncodeSpec bs) = .ok bs := by
  dsimp only [pemB64DecodeSpec, b64DecodeClean, b64EncodeSpec]
  rw [List.filter_eq_self.mpr (fun c hc => by simp [b64EncodeBytes_no_ws bs c hc])]
  rw [b64DecodeBytes_encodeBytes false true bs]

/-- **Headline RFC 4648 Base64 strict canonicality theorem (`<= std3`).** -/
public theorem pemB64Decode_canonical {s out : List UInt8}
    (hno : ∀ c ∈ s, isAsciiWs c = false)
    (hdec : pemB64DecodeSpec s = .ok out) : b64EncodeSpec out = s := by
  dsimp only [pemB64DecodeSpec, b64DecodeClean] at hdec
  dsimp only [b64EncodeSpec]
  rw [List.filter_eq_self.mpr (fun c hc => by simp [hno c hc])] at hdec
  cases h : b64DecodeBytes false true s with
  | none => rw [h] at hdec; cases hdec
  | some xs =>
      rw [h] at hdec; dsimp only at hdec
      cases hdec
      exact b64EncodeBytes_of_decodeBytes false true s out h

end LeanQbe.T.Frontend.Hare.Std.Pem
