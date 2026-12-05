/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64

/-!
# Per-Opcode Decode Projection Lemmas for `Pack64` (`0..111` + `255`)

Provides O(1) per-opcode projection lemmas (`dec_op*` for non-superop base opcodes in `0..111`,
`decodeWord_cold_bound`, `decodeWord_cold_ins`) plus `decodeBaseWord_of_decodeWord` linking
`decodeWord` to `SuperOpSpec.decodeBaseWord` for the 28 `BaseKind`s.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

private theorem decC_map_bound {consts : ByteArray} {idx : UInt8}
    {f : UInt64 → Instr} {ins : Instr} (h : (decC consts idx).map f = some ins) :
    idx.toNat * 8 + 8 ≤ consts.size := by
  cases hc : decC consts idx with
  | none => rw [hc] at h; cases h
  | some c => exact (decC_eq_some hc).1

private theorem decC_map_eq {consts : ByteArray} {idx : UInt8}
    {f : UInt64 → Instr} {ins : Instr} (h : (decC consts idx).map f = some ins) :
    ins = f (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le (decC_map_bound h))) := by
  cases hc : decC consts idx with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h; cases h
    exact congrArg f (decC_eq_some hc).2.symm

public theorem decodeWord_cold_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 255)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pimm words off hoff hsz).toNat < cold.size :=
  (decodeWord_cold_eq hop hdec).1

public theorem decodeWord_cold_ins {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 255)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    cold[(pimm words off hoff hsz).toNat]'(decodeWord_cold_bound hop hdec) = ins :=
  (decodeWord_cold_eq hop hdec).2

public theorem dec_op0 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 0)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jult (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jult (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op1 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 1)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jeqI (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words off
        hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jeqI (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words
      off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op3 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 3)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.juge (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.juge (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op4 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 4)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld4x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pimm words off hoff hsz).toUInt64 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld4x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pimm words off hoff hsz).toUInt64 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op6 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 6)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st4 (ps1 words off hoff hsz) (ps2 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op9 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 9)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.addM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.addM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op10 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 10)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.movI (ps1 words off hoff hsz) (pimm words off hoff hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.movI (ps1 words off hoff hsz) (pimm words off hoff hsz).toUInt64) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op11 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 11)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.addI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.addI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op12 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 12)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.lshrI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.lshrI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op13 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 13)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jnz (ps1 words off hoff hsz) (pimm words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jnz (ps1 words off hoff hsz) (pimm words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op16 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 16)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.mov (ps1 words off hoff hsz) (ps2 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.mov (ps1 words off hoff hsz) (ps2 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op17 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 17)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.addI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.addI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op18 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 18)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld8d (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld8d (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op21 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 21)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.shlI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff hsz)
        0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.shlI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff
      hsz) 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op22 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 22)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st4x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pimm words off hoff hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st4x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pimm words off hoff hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op25 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 25)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffff) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op26 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 26)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.andI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.andI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op27 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 27)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jneI (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words off
        hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jneI (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words
      off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op28 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 28)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld8 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld8 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffffffffffff) =
      some ins at hdec
  cases hdec; rfl

public theorem dec_op29 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 29)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.shlI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff hsz)
        0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.shlI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pb3 words off hoff
      hsz) 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op31 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 31)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.xorI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.xorI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op32 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 32)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.or (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz) :=
        by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.or (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op34_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 34)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb2 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jneI (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op34 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 34)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jneI (ps1 words off hoff hsz) (consts.ugetUInt64LE ((pb2 words off hoff
        hsz).toUSize * 8) (pack_u8_mul8_le (dec_op34_bound hop hdec))) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jneI (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op35 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 35)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jeq (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff hsz) :=
        by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jeq (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op37 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 37)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.trunc (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.trunc (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffff) = some
      ins at hdec
  cases hdec; rfl

public theorem dec_op39 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 39)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.subI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.subI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op41 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 41)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xff) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op42 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 42)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st8 (ps1 words off hoff hsz) (ps2 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st8 (ps1 words off hoff hsz) (ps2 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op44 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 44)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.xor (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz) :=
        by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.xor (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op45 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 45)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jmp (pimm words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jmp (pimm words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op46 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 46)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jne (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff hsz) :=
        by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jne (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op47 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 47)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.mulI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.mulI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op48 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 48)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.and (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz) :=
        by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.and (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op50_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 50)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb2 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jtst (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op50 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 50)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jtst (ps1 words off hoff hsz) (consts.ugetUInt64LE ((pb2 words off hoff
        hsz).toUSize * 8) (pack_u8_mul8_le (dec_op50_bound hop hdec))) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jtst (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op51 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 51)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.addM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.addM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op57 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 57)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.mulI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.mulI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op58 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 58)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.subI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.subI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op61 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 61)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jtst (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words off
        hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jtst (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words
      off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op65 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 65)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.subM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.subM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op66 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 66)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ld1x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pimm words off hoff hsz).toUInt64 0xff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ld1x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pimm words off hoff hsz).toUInt64 0xff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op67_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 67)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb2 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jeqI (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op67 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 67)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jeqI (ps1 words off hoff hsz) (consts.ugetUInt64LE ((pb2 words off hoff
        hsz).toUSize * 8) (pack_u8_mul8_le (dec_op67_bound hop hdec))) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jeqI (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op68 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 68)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.ret (ps1 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.ret (ps1 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op70 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 70)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.call (pimm words off hoff hsz) (ps1 words off hoff hsz) (ps2 words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.call (pimm words off hoff hsz) (ps1 words off hoff hsz) (ps2 words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op72 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 72)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jntst (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words off
        hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jntst (ps1 words off hoff hsz) (pb2 words off hoff hsz).toUInt64 (pimm words
      off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op74 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 74)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op75 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 75)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.orI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.orI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op77 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 77)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st1 (ps1 words off hoff hsz) (ps2 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op78 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 78)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op80 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 80)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.mulM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.mulM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op81 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 81)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.lshr (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz) 64
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.lshr (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op82_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 82)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb3 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.andI (ps1 words off hoff hsz) (ps2 words off hoff hsz) c)
      (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op82 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 82)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.andI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (consts.ugetUInt64LE ((pb3
        words off hoff hsz).toUSize * 8) (pack_u8_mul8_le (dec_op82_bound hop hdec))) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.andI (ps1 words off hoff hsz) (ps2 words off hoff hsz) c)
      (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op83 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 83)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.shlM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz) 64
        0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.shlM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op84 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 84)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.subM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        0xffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.subM (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) 0xffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op85 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 85)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.addc (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (ps4 words off hoff hsz) (ps5 words off hoff hsz) 64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.addc (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (ps4 words off hoff hsz) (ps5 words off hoff hsz) 64 0xffffffffffffffff) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op86_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 86)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb3 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.cmpI 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) c
      (pb4 words off hoff hsz)) (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op86 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 86)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (consts.ugetUInt64LE
        ((pb3 words off hoff hsz).toUSize * 8) (pack_u8_mul8_le (dec_op86_bound hop hdec))) (pb4
        words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.cmpI 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) c
      (pb4 words off hoff hsz)) (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op87_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 87)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb2 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.movI (ps1 words off hoff hsz) c) (decC consts (pb2 words off
      hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op87 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 87)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.movI (ps1 words off hoff hsz) (consts.ugetUInt64LE ((pb2 words off hoff
        hsz).toUSize * 8) (pack_u8_mul8_le (dec_op87_bound hop hdec))) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.movI (ps1 words off hoff hsz) c) (decC consts (pb2 words off
      hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op88 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 88)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 9 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 56 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 9 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 56) = some ins at hdec
  cases hdec; rfl

public theorem dec_op89 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 89)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.umulw (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (ps4 words off hoff hsz) 64 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.umulw (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (ps4 words off hoff hsz) 64 0xffffffffffffffff) = some ins at hdec
  cases hdec; rfl

public theorem dec_op90 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 90)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 0 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 0 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op91 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 91)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jvge (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jvge (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op92_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 92)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb3 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.orI (ps1 words off hoff hsz) (ps2 words off hoff hsz) c) (decC
      consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op92 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 92)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.orI (ps1 words off hoff hsz) (ps2 words off hoff hsz) (consts.ugetUInt64LE ((pb3
        words off hoff hsz).toUSize * 8) (pack_u8_mul8_le (dec_op92_bound hop hdec))) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.orI (ps1 words off hoff hsz) (ps2 words off hoff hsz) c) (decC
      consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op93 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 93)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.notM (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.notM (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xffffffffffffffff) =
      some ins at hdec
  cases hdec; rfl

public theorem dec_op94 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 94)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op95 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 95)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st8d (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st8d (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op96 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 96)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.trunc (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.trunc (ps1 words off hoff hsz) (ps2 words off hoff hsz) 0xff) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op97_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 97)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb2 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jntst (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op97 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 97)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jntst (ps1 words off hoff hsz) (consts.ugetUInt64LE ((pb2 words off hoff
        hsz).toUSize * 8) (pack_u8_mul8_le (dec_op97_bound hop hdec))) (pimm words off hoff hsz)
        := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.jntst (ps1 words off hoff hsz) c (pimm words off hoff hsz))
      (decC consts (pb2 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op98 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 98)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.jslt8 (ps1 words off hoff hsz) (pimm words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.jslt8 (ps1 words off hoff hsz) (pimm words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op99_bound {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 99)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb3 words off hoff hsz).toNat * 8 + 8 ≤ consts.size := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.cmpI 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) c
      (pb4 words off hoff hsz)) (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_bound hdec

public theorem dec_op99 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 99)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (consts.ugetUInt64LE
        ((pb3 words off hoff hsz).toUSize * 8) (pack_u8_mul8_le (dec_op99_bound hop hdec))) (pb4
        words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change Option.map (fun c => Instr.cmpI 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) c
      (pb4 words off hoff hsz)) (decC consts (pb3 words off hoff hsz)) = some ins at hdec
  exact decC_map_eq hdec

public theorem dec_op100 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 100)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 0 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 0 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op101 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 101)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 6 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 0 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 6 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 0) = some ins at hdec
  cases hdec; rfl

public theorem dec_op102 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 102)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.st1x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pimm words off hoff hsz).toUInt64 := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.st1x (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pimm words off hoff hsz).toUInt64) = some ins at hdec
  cases hdec; rfl

public theorem dec_op103 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 103)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.incjlt (ps1 words off hoff hsz) (ps2 words off hoff hsz)
        (pimm words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.incjlt (ps1 words off hoff hsz) (ps2 words off hoff hsz)
      (pimm words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op104 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 104)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 5 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op105 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 105)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op106 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 106)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 3 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 3 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op107 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 107)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.subb (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (ps4 words off hoff hsz) (ps5 words off hoff hsz) 0xffffffffffffffff := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.subb (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (ps4 words off hoff hsz) (ps5 words off hoff hsz) 0xffffffffffffffff) = some ins
      at hdec
  cases hdec; rfl

public theorem dec_op108 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 108)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 3 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 3 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op109 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 109)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmpI 4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
        hsz).toUInt64 (pb3 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmpI 4 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (pimm words off hoff
      hsz).toUInt64 (pb3 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op110 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 110)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 2 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

public theorem dec_op111 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hop : pb0 words hoff = 111)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = Instr.cmp 1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff hsz)
        (pb4 words off hoff hsz) := by
  unfold decodeWord at hdec; rw [hop] at hdec
  change some (Instr.cmp 1 (ps1 words off hoff hsz) (ps2 words off hoff hsz) (ps3 words off hoff
      hsz) (pb4 words off hoff hsz)) = some ins at hdec
  cases hdec; rfl

/-- If `words` decodes at byte `off` under `k.opcode`, it equals `decodeBaseWord k`. -/
public theorem decodeBaseWord_of_decodeWord {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {k : BaseKind} {ins : Instr} (hop : pb0 words hoff = k.opcode)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ins = decodeBaseWord k words off hoff hsz := by
  cases k <;>
    (dsimp only [BaseKind.opcode] at hop;
     first
     | exact dec_op0 hop hdec | exact dec_op1 hop hdec | exact dec_op3 hop hdec
     | exact dec_op4 hop hdec | exact dec_op6 hop hdec | exact dec_op9 hop hdec
     | exact dec_op10 hop hdec | exact dec_op11 hop hdec | exact dec_op12 hop hdec
     | exact dec_op13 hop hdec | exact dec_op16 hop hdec | exact dec_op17 hop hdec
     | exact dec_op21 hop hdec | exact dec_op25 hop hdec | exact dec_op26 hop hdec
     | exact dec_op27 hop hdec | exact dec_op28 hop hdec | exact dec_op29 hop hdec
     | exact dec_op32 hop hdec | exact dec_op41 hop hdec | exact dec_op42 hop hdec
     | exact dec_op45 hop hdec | exact dec_op66 hop hdec | exact dec_op74 hop hdec
     | exact dec_op77 hop hdec | exact dec_op78 hop hdec | exact dec_op88 hop hdec
     | exact dec_op107 hop hdec)

end LeanQbe.T.FastInterp
