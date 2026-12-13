/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import Init.Omega

/-!
# Round-Trip & Alignment Lemmas for `Cpc.Wire.Format` & `Cpc.Wire.Opcodes` (`Cpc.Wire.FormatLemmas`)

Separated from `Format.lean` and `Opcodes.lean` so those core wire-layout modules remain 100%
theorem-free (`0` theorems, `0` `meta import`) for `[P-Ref]` and `[M1]` purity.
All theorems here are `<= std3` (`0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Alignment & Little-Endian Byte Packing Lemmas -/

public theorem align8_mod (n : Nat) : align8 n % 8 = 0 := by
  simp [align8]

public theorem align8_ge (n : Nat) : n ≤ align8 n := by
  simp only [align8]
  omega

public theorem align8_lt (n : Nat) : align8 n < n + 8 := by
  simp only [align8]
  omega

public theorem align8_idemp (n : Nat) : align8 (align8 n) = align8 n := by
  simp only [align8]
  omega

public theorem u32ToBytesLE_length (x : UInt32) : (u32ToBytesLE x).length = 4 := rfl

public theorem u32OfBytesLE?_toBytesLE (x : UInt32) : u32OfBytesLE? (u32ToBytesLE x) = some x := by
  dsimp only [u32OfBytesLE?, u32ToBytesLE]
  congr 1
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  dsimp
  grind

public theorem u64ToBytesLE_length (x : UInt64) : (u64ToBytesLE x).length = 8 := rfl

public theorem u64OfBytesLE?_toBytesLE (x : UInt64) : u64OfBytesLE? (u64ToBytesLE x) = some x := by
  have hlo := u32OfBytesLE?_toBytesLE x.toUInt32
  have hhi := u32OfBytesLE?_toBytesLE (x >>> 32).toUInt32
  dsimp only [u64OfBytesLE?, u64ToBytesLE, u32ToBytesLE, List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at hlo hhi
  rw [hlo, hhi]
  change some (x.toUInt32.toUInt64 ||| ((x >>> 32).toUInt32.toUInt64 <<< 32)) = some x
  congr 1
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  dsimp
  grind

/-! ## 2. Tag Round-Trip & Injectivity Lemmas -/

public theorem SortKind.ofUInt32?_toUInt32 (k : SortKind) :
    SortKind.ofUInt32? k.toUInt32 = some k := by
  cases k <;> rfl

public theorem SortKind.toUInt32_injective {a b : SortKind}
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have h' := congrArg SortKind.ofUInt32? h
  rw [SortKind.ofUInt32?_toUInt32, SortKind.ofUInt32?_toUInt32] at h'
  exact Option.some.inj h'

public theorem SymKind.ofUInt8?_toUInt8 (k : SymKind) :
    SymKind.ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

public theorem SymKind.toUInt8_injective {a b : SymKind}
    (h : a.toUInt8 = b.toUInt8) : a = b := by
  have h' := congrArg SymKind.ofUInt8? h
  rw [SymKind.ofUInt8?_toUInt8, SymKind.ofUInt8?_toUInt8] at h'
  exact Option.some.inj h'

public theorem ArityCode.ofUInt16?_toUInt16 (a : ArityCode) :
    ArityCode.ofUInt16? a.toUInt16 = some a := by
  cases a <;> rfl

public theorem ArityCode.toUInt16_injective {a b : ArityCode}
    (h : a.toUInt16 = b.toUInt16) : a = b := by
  have h' := congrArg ArityCode.ofUInt16? h
  rw [ArityCode.ofUInt16?_toUInt16, ArityCode.ofUInt16?_toUInt16] at h'
  exact Option.some.inj h'

public theorem ScopeEntry.toBytesLE_length (e : ScopeEntry) :
    e.toBytesLE.length = scopeEntryBytes := rfl

public theorem ScopeEntry.ofBytesLE?_toBytesLE (e : ScopeEntry) :
    ScopeEntry.ofBytesLE? e.toBytesLE = some e := by
  rcases e with ⟨h, s⟩
  have hh := u32OfBytesLE?_toBytesLE h
  have hs := u32OfBytesLE?_toBytesLE s
  dsimp only [ScopeEntry.ofBytesLE?, ScopeEntry.toBytesLE, u32ToBytesLE,
    List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at hh hs
  rw [hh, hs]
  rfl

/-! ## 3. 16-Byte Record & Header Round-Trip Lemmas -/

public theorem RawRecord.toBytesLE_length (r : RawRecord) :
    r.toBytesLE.length = recordBytes := rfl

public theorem RawRecord.ofBytesLE?_toBytesLE (r : RawRecord) :
    RawRecord.ofBytesLE? r.toBytesLE = some r := by
  rcases r with ⟨w0, w1, w2, w3⟩
  have h0 := u32OfBytesLE?_toBytesLE w0
  have h1 := u32OfBytesLE?_toBytesLE w1
  have h2 := u32OfBytesLE?_toBytesLE w2
  have h3 := u32OfBytesLE?_toBytesLE w3
  dsimp only [RawRecord.ofBytesLE?, RawRecord.toBytesLE, u32ToBytesLE,
    List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  rfl

public theorem SortRec.toBytesLE_length (r : SortRec) :
    r.toBytesLE.length = recordBytes := rfl

public theorem SortRec.ofRaw?_toRaw (r : SortRec) : SortRec.ofRaw? r.toRaw = some r := by
  rcases r with ⟨s, k, a, b⟩
  simp [SortRec.ofRaw?, SortRec.toRaw, SortKind.ofUInt32?_toUInt32]

public theorem SortRec.ofBytesLE?_toBytesLE (r : SortRec) :
    SortRec.ofBytesLE? r.toBytesLE = some r := by
  simp [SortRec.ofBytesLE?, SortRec.toBytesLE, RawRecord.ofBytesLE?_toBytesLE,
    SortRec.ofRaw?_toRaw]

public theorem SymRec.toBytesLE_length (r : SymRec) :
    r.toBytesLE.length = recordBytes := rfl

private theorem pack_u8_u24_lo (k : UInt8) (a : UInt32) :
    (k.toUInt32 ||| (a <<< 8)).toUInt8 = k := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem pack_u8_u24_hi (k : UInt8) (a : UInt32) (ha : a < 0x01000000) :
    (k.toUInt32 ||| (a <<< 8)) >>> 8 = a := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  dsimp
  rcases (show i < 24 ∨ (24 ≤ i ∧ i < 32) by omega) with h24 | ⟨h24a, h24b⟩
  · grind
  · have hanat : a.toNat < 2 ^ 24 := ha
    have hdiv : a.toNat / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hanat (Nat.pow_le_pow_right (by omega) h24a))
    have hbit : a.toBitVec.getLsbD i = false := by
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    grind

public theorem SymRec.ofRaw?_toRaw (r : SymRec) (ha : SymRec.arityValid r.arity = true) :
    SymRec.ofRaw? r.toRaw = some r := by
  rcases r with ⟨s, k, ar, rs, off⟩
  have har : ar < 0x01000000 := by simpa [SymRec.arityValid] using ha
  dsimp only [SymRec.ofRaw?, SymRec.toRaw]
  rw [pack_u8_u24_lo, pack_u8_u24_hi _ _ har, SymKind.ofUInt8?_toUInt8]
  rfl

public theorem SymRec.ofBytesLE?_toBytesLE (r : SymRec) (ha : SymRec.arityValid r.arity = true) :
    SymRec.ofBytesLE? r.toBytesLE = some r := by
  simp [SymRec.ofBytesLE?, SymRec.toBytesLE, RawRecord.ofBytesLE?_toBytesLE,
    SymRec.ofRaw?_toRaw r ha]

public theorem NodeRec.toBytesLE_length (r : NodeRec) :
    r.toBytesLE.length = recordBytes := rfl

private theorem pack_u16_u16_lo (lo hi : UInt16) :
    (lo.toUInt32 ||| (hi.toUInt32 <<< 16)).toUInt16 = lo := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_toUInt16, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt16.toBitVec_toUInt32, BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem pack_u16_u16_hi (lo hi : UInt16) :
    ((lo.toUInt32 ||| (hi.toUInt32 <<< 16)) >>> 16).toUInt16 = hi := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt16.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

public theorem NodeRec.ofRaw?_toRaw (r : NodeRec) : NodeRec.ofRaw? r.toRaw = some r := by
  rcases r with ⟨a0, a1, op, ar, sid⟩
  dsimp only [NodeRec.ofRaw?, NodeRec.toRaw]
  rw [pack_u16_u16_lo, pack_u16_u16_hi, ArityCode.ofUInt16?_toUInt16]
  rfl

public theorem NodeRec.ofBytesLE?_toBytesLE (r : NodeRec) :
    NodeRec.ofBytesLE? r.toBytesLE = some r := by
  simp [NodeRec.ofBytesLE?, NodeRec.toBytesLE, RawRecord.ofBytesLE?_toBytesLE,
    NodeRec.ofRaw?_toRaw]

public theorem StepHeader.toBytesLE_length (s : StepHeader) :
    s.toBytesLE.length = recordBytes := rfl

public theorem StepHeader.ofRaw_toRaw (s : StepHeader) : StepHeader.ofRaw s.toRaw = s := by
  rcases s with ⟨opc, fl, c, np, na⟩
  simp only [StepHeader.ofRaw, StepHeader.toRaw, pack_u16_u16_lo, pack_u16_u16_hi]

public theorem StepHeader.ofBytesLE?_toBytesLE (s : StepHeader) :
    StepHeader.ofBytesLE? s.toBytesLE = some s := by
  simp [StepHeader.ofBytesLE?, StepHeader.toBytesLE, RawRecord.ofBytesLE?_toBytesLE,
    StepHeader.ofRaw_toRaw]

public theorem ProbHeader.toWords_size (h : ProbHeader) : h.toWords.size = probHeaderWords := rfl

public theorem ProbHeader.ofWords?_toWords (h : ProbHeader) :
    ProbHeader.ofWords? h.toWords = some h := by
  cases h
  rfl

public theorem CertHeader.toWords_size (h : CertHeader) : h.toWords.size = certHeaderWords := rfl

public theorem CertHeader.ofWords?_toWords (h : CertHeader) :
    CertHeader.ofWords? h.toWords = some h := by
  cases h
  rfl

public theorem RomHeader.toWords_size (h : RomHeader) : h.toWords.size = romHeaderWords := rfl

public theorem RomHeader.ofWords?_toWords (h : RomHeader) :
    RomHeader.ofWords? h.toWords = some h := by
  cases h
  rfl

public theorem RomIndexEntry.toBytesLE_length (e : RomIndexEntry) :
    e.toBytesLE.length = romIndexEntryBytes := rfl

private theorem pack_u16_u8_u8_0 (a : UInt16) (b c : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 24)).toUInt16 = a := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_toUInt16, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt16.toBitVec_toUInt32, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem pack_u16_u8_u8_1 (a : UInt16) (b c : UInt8) :
    ((a.toUInt32 ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 24)) >>> 16).toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt16.toBitVec_toUInt32, UInt8.toBitVec_toUInt32,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

private theorem pack_u16_u8_u8_2 (a : UInt16) (b c : UInt8) :
    ((a.toUInt32 ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 24)) >>> 24).toUInt8 = c := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt16.toBitVec_toUInt32, UInt8.toBitVec_toUInt32,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  dsimp
  grind

public theorem RomIndexEntry.ofBytesLE?_toBytesLE (e : RomIndexEntry) :
    RomIndexEntry.ofBytesLE? e.toBytesLE = some e := by
  rcases e with ⟨off, len, np, nl⟩
  have hoff := u32OfBytesLE?_toBytesLE off
  have hw1 := u32OfBytesLE?_toBytesLE
    (len.toUInt32 ||| (np.toUInt32 <<< 16) ||| (nl.toUInt32 <<< 24))
  dsimp only [RomIndexEntry.ofBytesLE?, RomIndexEntry.toBytesLE, u32ToBytesLE,
    List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at hoff hw1
  rw [hoff, hw1]
  change some (RomIndexEntry.mk off
    (len.toUInt32 ||| (np.toUInt32 <<< 16) ||| (nl.toUInt32 <<< 24)).toUInt16
    ((len.toUInt32 ||| (np.toUInt32 <<< 16) ||| (nl.toUInt32 <<< 24)) >>> 16).toUInt8
    ((len.toUInt32 ||| (np.toUInt32 <<< 16) ||| (nl.toUInt32 <<< 24)) >>> 24).toUInt8) =
    some (RomIndexEntry.mk off len np nl)
  rw [pack_u16_u8_u8_0, pack_u16_u8_u8_1, pack_u16_u8_u8_2]

/-! ## 4. Opcode Round-Trip & Injectivity Lemmas (`Cpc.Wire.Opcodes`) -/

/-- Bounded 64-way boolean check that `dec` round-trips through `enc` on `[base, base + n)`. -/
private def checkUInt16Chunk {α : Type} (dec : UInt16 → Option α) (enc : α → UInt16)
    (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let u := UInt16.ofNat (base + k)
    (match dec u with | none => true | some op => enc op == u) &&
      checkUInt16Chunk dec enc base k

private theorem checkUInt16Chunk_spec {α : Type} (dec : UInt16 → Option α) (enc : α → UInt16)
    (base : Nat) :
    ∀ n, checkUInt16Chunk dec enc base n = true → ∀ k < n,
      let u := UInt16.ofNat (base + k)
      (match dec u with | none => true | some op => enc op == u) = true
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, h, k, hk => by
    dsimp only [checkUInt16Chunk] at h
    rw [Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkUInt16Chunk_spec dec enc base n h.2 k
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn)

private theorem checkUInt16Chunk_at {α : Type} (dec : UInt16 → Option α) (enc : α → UInt16)
    {u : UInt16} {op : α} (base n : Nat)
    (hok : checkUInt16Chunk dec enc base n = true)
    (hlo : base ≤ u.toNat) (hhi : u.toNat < base + n) (h : dec u = some op) :
    enc op = u := by
  have hk := checkUInt16Chunk_spec dec enc base n hok (u.toNat - base) (by omega)
  dsimp only at hk
  rw [show base + (u.toNat - base) = u.toNat by omega, UInt16.ofNat_toNat, h] at hk
  exact beq_iff_eq.mp hk

private theorem checkUInt16_lt256 {α : Type} (dec : UInt16 → Option α) (enc : α → UInt16)
    (hc0 : checkUInt16Chunk dec enc 0 64 = true)
    (hc1 : checkUInt16Chunk dec enc 64 64 = true)
    (hc2 : checkUInt16Chunk dec enc 128 64 = true)
    (hc3 : checkUInt16Chunk dec enc 192 64 = true)
    {u : UInt16} {op : α} (hlt : u.toNat < 256) (h : dec u = some op) :
    enc op = u := by
  by_cases h1 : u.toNat < 64
  · exact checkUInt16Chunk_at dec enc 0 64 hc0 (Nat.zero_le _) h1 h
  · by_cases h2 : u.toNat < 128
    · exact checkUInt16Chunk_at dec enc 64 64 hc1 (by omega) h2 h
    · by_cases h3 : u.toNat < 192
      · exact checkUInt16Chunk_at dec enc 128 64 hc2 (by omega) h3 h
      · exact checkUInt16Chunk_at dec enc 192 64 hc3 (by omega) hlt h

private theorem arr2GetD_none_of_ge {α : Type} {rows : Array (Array (Option α))} {n : Nat}
    (hle : rows.size ≤ n >>> 4) :
    (rows.getD (n >>> 4) (Array.mk [])).getD (n &&& 15) none = none := by
  have h1 : rows.getD (n >>> 4) (Array.mk []) = Array.mk [] := by
    dsimp only [Array.getD]; exact dite_eq_right (Nat.not_lt.mpr hle)
  rw [h1]; dsimp only [Array.getD]; exact dite_eq_right (Nat.not_lt_zero _)

public theorem NodeOp.ofUInt16?_eq_none_of_ge_256 {u : UInt16} (hu : 256 ≤ u.toNat) :
    NodeOp.ofUInt16? u = none :=
  arr2GetD_none_of_ge (Nat.le_trans (by decide : _ ≤ 16)
    (by rw [Nat.shiftRight_eq_div_pow]; change 16 ≤ u.toNat / 16; omega))

public theorem StepOp.ofUInt16?_eq_none_of_ge_256 {u : UInt16} (hu : 256 ≤ u.toNat) :
    StepOp.ofUInt16? u = none :=
  arr2GetD_none_of_ge (Nat.le_trans (by decide : _ ≤ 16)
    (by rw [Nat.shiftRight_eq_div_pow]; change 16 ≤ u.toNat / 16; omega))

public theorem NodeOp.ofUInt16?_toUInt16 (op : NodeOp) :
    NodeOp.ofUInt16? op.toUInt16 = some op := by
  cases op <;> rfl

public theorem NodeOp.toUInt16_of_ofUInt16? {u : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? u = some op) : op.toUInt16 = u := by
  by_cases hlt : u.toNat < 256
  · exact checkUInt16_lt256 NodeOp.ofUInt16? NodeOp.toUInt16 rfl rfl rfl rfl hlt h
  · rw [NodeOp.ofUInt16?_eq_none_of_ge_256 (Nat.le_of_not_lt hlt)] at h; cases h

public theorem NodeOp.toUInt16_injective {a b : NodeOp}
    (h : a.toUInt16 = b.toUInt16) : a = b := by
  have h' := congrArg NodeOp.ofUInt16? h
  rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h'
  exact Option.some.inj h'

public theorem StepOp.ofUInt16?_toUInt16 (op : StepOp) :
    StepOp.ofUInt16? op.toUInt16 = some op := by
  cases op <;> rfl

public theorem StepOp.toUInt16_of_ofUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u := by
  by_cases hlt : u.toNat < 256
  · exact checkUInt16_lt256 StepOp.ofUInt16? StepOp.toUInt16 rfl rfl rfl rfl hlt h
  · rw [StepOp.ofUInt16?_eq_none_of_ge_256 (Nat.le_of_not_lt hlt)] at h; cases h

public theorem StepOp.toUInt16_injective {a b : StepOp}
    (h : a.toUInt16 = b.toUInt16) : a = b := by
  have h' := congrArg StepOp.ofUInt16? h
  rw [StepOp.ofUInt16?_toUInt16, StepOp.ofUInt16?_toUInt16] at h'
  exact Option.some.inj h'

public theorem StepOp.ofUInt16?_zero : StepOp.ofUInt16? 0 = none := rfl

public theorem RareOp.ofUInt8?_toUInt8 (op : RareOp) :
    RareOp.ofUInt8? op.toUInt8 = some op := by
  cases op <;> rfl

public theorem RareOp.toUInt8_injective {a b : RareOp}
    (h : a.toUInt8 = b.toUInt8) : a = b := by
  have h' := congrArg RareOp.ofUInt8? h
  rw [RareOp.ofUInt8?_toUInt8, RareOp.ofUInt8?_toUInt8] at h'
  exact Option.some.inj h'

public theorem RareExprOp.ofUInt8?_toUInt8 (op : RareExprOp) :
    RareExprOp.ofUInt8? op.toUInt8 = some op := by
  cases op <;> rfl

public theorem RareRel.ofUInt8?_toUInt8 (r : RareRel) :
    RareRel.ofUInt8? r.toUInt8 = some r := by
  cases r <;> rfl

public theorem RareLitPred.ofUInt8?_toUInt8 (p : RareLitPred) :
    RareLitPred.ofUInt8? p.toUInt8 = some p := by
  cases p <;> rfl

public theorem RareBvxKind.ofUInt8?_toUInt8 (k : RareBvxKind) :
    RareBvxKind.ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

public theorem RareSortGuard.ofUInt8?_toUInt8 (g : RareSortGuard) :
    RareSortGuard.ofUInt8? g.toUInt8 = some g := by
  cases g <;> rfl

/-! ## 5. Zero-Explosion `LawfulBEq` & Control-Opcode Classification Lemmas -/

public theorem SortKind.beq_iff (a b : SortKind) : (a == b) = true ↔ a = b := by
  change (a.ctorIdx == b.ctorIdx) = true ↔ a = b
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← SortKind.ofNat_ctorIdx a, ← SortKind.ofNat_ctorIdx b, h],
    congrArg SortKind.ctorIdx⟩

public theorem SymKind.beq_iff (a b : SymKind) : (a == b) = true ↔ a = b := by
  change (a.ctorIdx == b.ctorIdx) = true ↔ a = b
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← SymKind.ofNat_ctorIdx a, ← SymKind.ofNat_ctorIdx b, h],
    congrArg SymKind.ctorIdx⟩

public theorem ArityCode.beq_iff (a b : ArityCode) : (a == b) = true ↔ a = b := by
  change (a.ctorIdx == b.ctorIdx) = true ↔ a = b
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← ArityCode.ofNat_ctorIdx a, ← ArityCode.ofNat_ctorIdx b, h],
    congrArg ArityCode.ctorIdx⟩

public theorem NodeOp.beq_iff (a b : NodeOp) : (a == b) = true ↔ a = b := by
  change (a.ctorIdx == b.ctorIdx) = true ↔ a = b
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← NodeOp.ofNat_ctorIdx a, ← NodeOp.ofNat_ctorIdx b, h],
    congrArg NodeOp.ctorIdx⟩

public theorem StepOp.beq_iff (a b : StepOp) : (a == b) = true ↔ a = b := by
  change (a.ctorIdx == b.ctorIdx) = true ↔ a = b
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← StepOp.ofNat_ctorIdx a, ← StepOp.ofNat_ctorIdx b, h],
    congrArg StepOp.ctorIdx⟩

public theorem StepOp.control_cases (opc : StepOp) :
    opc = .assume ∨ opc = .lemma ∨ opc = .push ∨ opc = .pop ∨
    ∀ {α : Type} (a l pu po dflt : α),
      (match opc with
       | .assume => a | .lemma => l | .push => pu | .pop => po | _ => dflt) = dflt := by
  cases opc with
  | assume => exact Or.inl rfl
  | lemma  => exact Or.inr (Or.inl rfl)
  | push   => exact Or.inr (Or.inr (Or.inl rfl))
  | pop    => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | _      => exact Or.inr (Or.inr (Or.inr (Or.inr (fun _ _ _ _ _ => rfl))))

end LeanQbe.T.Examples.Cpc.Wire
