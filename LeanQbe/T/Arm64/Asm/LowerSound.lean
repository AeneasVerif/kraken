module

public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Arm64.Asm.EmitElf
public import LeanQbe.T.Arm64.Asm.Decode
public import LeanQbe.T.Arm64.Asm.Roundtrip

/-!
# AArch64 M1 Lowering & Emission Soundness (`LowerSound`)
Constructive soundness & roundtrip proofs: `resolveInstr_wfM0`, `lowerDirectives_wf`,
`emitText_decode_insn`, `lowerDirectives_decode_insn`, `emitText_pool_sound`,
`emitText_reloc_sound`, and `toElf64Input_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken.AArch64
open LeanQbe.T.Asm

/-! ## 1. Little-Endian ByteArray Readers -/

/-- Total byte lookup returning `0` when out of bounds. -/
@[expose] public def byteAt (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then bs[i].toNat else 0

/-- Read a 32-bit little-endian `BitVec 32` word at byte offset `off`. -/
@[expose] public def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := byteAt bs off
  let b1 := byteAt bs (off + 1)
  let b2 := byteAt bs (off + 2)
  let b3 := byteAt bs (off + 3)
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

/-- Read a 64-bit little-endian `UInt64` word at byte offset `off`. -/
@[expose] public def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  let lo := readU32LE bs off
  let hi := readU32LE bs (off + 4)
  UInt64.ofNat (lo.toNat ||| (hi.toNat <<< 32))

/-! ## 2. `ByteArray` Push / Append Readback Lemmas -/

private theorem byteAt_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (hi : i < bs.size) : byteAt (bs.push b) i = byteAt bs i := by
  have hlt : i < (bs.push b).size := by rw [ByteArray.size_push]; exact Nat.lt_succ_of_lt hi
  simp only [byteAt, hlt, hi, ↓reduceDIte]; congr 1; exact Array.getElem_push_lt hi

private theorem byteAt_push_eq (bs : ByteArray) (b : UInt8) :
    byteAt (bs.push b) bs.size = b.toNat := by
  have hlt : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
  simp only [byteAt, hlt, ↓reduceDIte]; congr 1; exact Array.getElem_push_eq

private theorem readU32LE_push_lt (bs : ByteArray) (b : UInt8) {off : Nat} (h : off + 4 ≤ bs.size) :
    readU32LE (bs.push b) off = readU32LE bs off := by
  simp only [readU32LE]; rw [byteAt_push_lt bs b (by omega), byteAt_push_lt bs b (by omega),
    byteAt_push_lt bs b (by omega), byteAt_push_lt bs b (by omega)]

private theorem readU32LE_pushU32LE_lt (bs : ByteArray) (w : BitVec 32) {off : Nat}
    (h : off + 4 ≤ bs.size) : readU32LE (pushU32LE bs w) off = readU32LE bs off := by
  unfold pushU32LE
  iterate 3 rw [readU32LE_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
  exact readU32LE_push_lt _ _ h

private theorem size_pushU32LE (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).size = bs.size + 4 := by simp [pushU32LE, ByteArray.size_push]

private theorem size_pushU64LE (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by simp [pushU64LE, size_pushU32LE]

private theorem mod256_testBit (x i : Nat) :
    (x % 256).testBit i = (decide (i < 8) && x.testBit i) := by
  rw [(Nat.and_two_pow_sub_one_eq_mod x 8).symm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 8 <;> simp [hi]

private theorem testBit_shift_mod256 (x k i : Nat) (hlo : k ≤ i) (hhi : i < k + 8) :
    ((x >>> k) % 256).testBit (i - k) = x.testBit i := by
  rw [mod256_testBit, Nat.testBit_shiftRight]
  simp [show i - k < 8 by omega, show k + (i - k) = i by omega]

private theorem reassemble_u32_nat (n : Nat) :
    BitVec.ofNat 32
      (((UInt8.ofNat (n &&& 0xff)).toNat) |||
       (((UInt8.ofNat ((n >>> 8) &&& 0xff)).toNat) <<< 8) |||
       (((UInt8.ofNat ((n >>> 16) &&& 0xff)).toNat) <<< 16) |||
       (((UInt8.ofNat ((n >>> 24) &&& 0xff)).toNat) <<< 24)) = BitVec.ofNat 32 n := by
  have hff : ∀ x : Nat, (x &&& 0xff) % 2 ^ 8 = x % 256 := fun x => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
  have h0 : ∀ x i : Nat, 8 ≤ i → (x % 256).testBit i = false := fun x i hi => by
    rw [mod256_testBit]; simp [decide_eq_false (by omega : ¬ i < 8)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, UInt8.toNat_ofNat',
    Nat.testBit_or, Nat.testBit_shiftLeft, hff]
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · simp [show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
      mod256_testBit, h8]
  · rcases Nat.lt_or_ge i 16 with h16 | h16
    · rw [h0 _ _ h8, testBit_shift_mod256 n 8 i h8 h16]
      simp [h8, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
    · rcases Nat.lt_or_ge i 24 with h24 | h24
      · rw [h0 _ _ h8, h0 _ _ (by omega), testBit_shift_mod256 n 16 i h16 h24]
        simp [h8, h16, show ¬ 24 ≤ i by omega]
      · rw [h0 _ _ h8, h0 _ _ (by omega), h0 _ _ (by omega),
          testBit_shift_mod256 n 24 i h24 hi]; simp [h8, h16, h24]

private theorem readU32LE_push4 (bs : ByteArray) (b0 b1 b2 b3 : UInt8) :
    readU32LE ((((bs.push b0).push b1).push b2).push b3) bs.size = BitVec.ofNat 32
      (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)) := by
  unfold readU32LE
  have hs1 : (((bs.push b0).push b1).push b2).size = bs.size + 3 := by simp [ByteArray.size_push]
  have hs2 : ((bs.push b0).push b1).size = bs.size + 2 := by simp [ByteArray.size_push]
  have hs3 : (bs.push b0).size = bs.size + 1 := ByteArray.size_push
  rw [show byteAt ((((bs.push b0).push b1).push b2).push b3) bs.size = b0.toNat from by
        iterate 3 rw [byteAt_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        exact byteAt_push_eq _ _,
    show byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 1) = b1.toNat from by
        iterate 2 rw [byteAt_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [← hs3, byteAt_push_eq],
    show byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 2) = b2.toNat from by
        rw [byteAt_push_lt _ _ (by simp only [ByteArray.size_push]; omega), ← hs2, byteAt_push_eq],
    show byteAt ((((bs.push b0).push b1).push b2).push b3) (bs.size + 3) = b3.toNat from by
        rw [← hs1, byteAt_push_eq]]

private theorem readU32LE_pushU32LE_eq (bs : ByteArray) (w : BitVec 32) :
    readU32LE (pushU32LE bs w) bs.size = w := by
  unfold pushU32LE; rw [readU32LE_push4]
  simpa [BitVec.ofNat_toNat] using reassemble_u32_nat w.toNat

private theorem readU64LE_pushU64LE_lt (bs : ByteArray) (v : UInt64) {off : Nat}
    (h : off + 8 ≤ bs.size) : readU64LE (pushU64LE bs v) off = readU64LE bs off := by
  unfold pushU64LE readU64LE
  have hlo2 : off + 4 ≤ (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff))).size := by
    rw [size_pushU32LE]; omega
  rw [readU32LE_pushU32LE_lt _ _ hlo2, readU32LE_pushU32LE_lt _ _ (by omega),
    readU32LE_pushU32LE_lt _ _ (by rw [size_pushU32LE]; omega),
    readU32LE_pushU32LE_lt _ _ (by omega)]

private theorem readU64LE_pushU64LE_eq (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = v := by
  unfold pushU64LE readU64LE; dsimp only
  have hlo : readU32LE (pushU32LE (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff)))
      (BitVec.ofNat 32 (v.toNat >>> 32))) bs.size = BitVec.ofNat 32 (v.toNat &&& 0xffffffff) := by
    rw [readU32LE_pushU32LE_lt _ _ (by rw [size_pushU32LE]; exact Nat.le_refl _),
      readU32LE_pushU32LE_eq]
  have hhi : readU32LE (pushU32LE (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff)))
      (BitVec.ofNat 32 (v.toNat >>> 32))) (bs.size + 4) = BitVec.ofNat 32 (v.toNat >>> 32) := by
    have hsz : bs.size + 4 = (pushU32LE bs (BitVec.ofNat 32 (v.toNat &&& 0xffffffff))).size := by
      rw [size_pushU32LE]
    rw [hsz, readU32LE_pushU32LE_eq]
  rw [hlo, hhi]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hbv : (UInt64.ofNat ((BitVec.ofNat 32 (v.toNat &&& 0xffffffff)).toNat |||
      ((BitVec.ofNat 32 (v.toNat >>> 32)).toNat <<< 32))).toBitVec =
      BitVec.ofNat 64 ((BitVec.ofNat 32 (v.toNat &&& 0xffffffff)).toNat |||
        ((BitVec.ofNat 32 (v.toNat >>> 32)).toNat <<< 32)) := rfl
  have hmask : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
  have hlt32 : v.toNat &&& 0xffffffff < 2 ^ 32 := by
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hloN : (BitVec.ofNat 32 (v.toNat &&& 0xffffffff)).toNat = v.toNat &&& 0xffffffff := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt32
  have hhiN : (BitVec.ofNat 32 (v.toNat >>> 32)).toNat = v.toNat >>> 32 := by
    have hn : v.toNat < 2 ^ 64 := v.toBitVec.isLt
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)
  rw [hbv, BitVec.getLsbD_ofNat, hloN, hhiN]
  simp only [hiLt, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one]
    simp [h32, show decide (32 ≤ i) = false from decide_eq_false (by omega),
      BitVec.getLsbD_eq_getElem hiLt, BitVec.getElem_eq_testBit_toNat]
  · have hlo0 := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) h32))
    rw [hlo0, Nat.testBit_shiftRight, show 32 + (i - 32) = i by omega]
    simp [h32, BitVec.getLsbD_eq_getElem hiLt, BitVec.getElem_eq_testBit_toNat]

/-! ## 3. `emitInsns`, `emitPool`, and `emitText` Readback Theorems -/

private theorem emitInsns_size (insns : List LoweredInsn) (buf : ByteArray) :
    (emitInsns insns buf).size = buf.size + 4 * insns.length := by
  induction insns generalizing buf with
  | nil => simp [emitInsns]
  | cons _ _ ih => simp only [emitInsns, List.length_cons]; rw [ih, size_pushU32LE]; omega

private theorem readU32LE_emitInsns_lt (insns : List LoweredInsn) (buf : ByteArray) {off : Nat}
    (h : off + 4 ≤ buf.size) : readU32LE (emitInsns insns buf) off = readU32LE buf off := by
  induction insns generalizing buf with
  | nil => rfl
  | cons _ _ ih =>
    simp only [emitInsns]
    rw [ih _ (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt _ _ h]

private theorem readU32LE_emitInsns_at (insns : List LoweredInsn) (buf : ByteArray)
    (i : Nat) (hi : i < insns.length) :
    readU32LE (emitInsns insns buf) (buf.size + 4 * i) = encodeResolved insns[i].resolved := by
  induction insns generalizing buf i with
  | nil => contradiction
  | cons li _ ih =>
    cases i with
    | zero =>
      simp only [emitInsns, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [readU32LE_emitInsns_lt _ _ (by rw [size_pushU32LE]; exact Nat.le_refl _),
        readU32LE_pushU32LE_eq]
    | succ k =>
      simp only [emitInsns, List.length_cons] at hi ⊢
      have hpos : buf.size + 4 * (k + 1) =
          (pushU32LE buf (encodeResolved li.resolved)).size + 4 * k := by
        rw [size_pushU32LE]; omega
      rw [hpos, ih _ k (Nat.lt_of_succ_lt_succ hi)]; rfl

private theorem emitPool_size (vals : List UInt64) (buf : ByteArray) :
    (emitPool vals buf).size = buf.size + 8 * vals.length := by
  induction vals generalizing buf with
  | nil => simp [emitPool]
  | cons _ _ ih => simp only [emitPool, List.length_cons]; rw [ih, size_pushU64LE]; omega

private theorem readU32LE_emitPool_lt (vals : List UInt64) (buf : ByteArray) {off : Nat}
    (h : off + 4 ≤ buf.size) : readU32LE (emitPool vals buf) off = readU32LE buf off := by
  induction vals generalizing buf with
  | nil => rfl
  | cons _ _ ih =>
    simp only [emitPool]; rw [ih _ (by rw [size_pushU64LE]; omega)]
    unfold pushU64LE; dsimp only
    rw [readU32LE_pushU32LE_lt _ _ (by rw [size_pushU32LE]; omega),
      readU32LE_pushU32LE_lt _ _ h]

private theorem readU64LE_emitPool_lt (vals : List UInt64) (buf : ByteArray) {off : Nat}
    (h : off + 8 ≤ buf.size) : readU64LE (emitPool vals buf) off = readU64LE buf off := by
  induction vals generalizing buf with
  | nil => rfl
  | cons _ _ ih =>
    simp only [emitPool]
    rw [ih _ (by rw [size_pushU64LE]; omega), readU64LE_pushU64LE_lt _ _ h]

private theorem readU64LE_emitPool_at (vals : List UInt64) (buf : ByteArray) (s : Nat)
    (hs : s < vals.length) : readU64LE (emitPool vals buf) (buf.size + 8 * s) = vals[s] := by
  induction vals generalizing buf s with
  | nil => contradiction
  | cons v _ ih =>
    cases s with
    | zero =>
      simp only [emitPool, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [readU64LE_emitPool_lt _ _ (by rw [size_pushU64LE]; exact Nat.le_refl _),
        readU64LE_pushU64LE_eq]
    | succ k =>
      simp only [emitPool, List.length_cons] at hs ⊢
      have hpos : buf.size + 8 * (k + 1) = (pushU64LE buf v).size + 8 * k := by
        rw [size_pushU64LE]; omega
      rw [hpos, ih _ k (Nat.lt_of_succ_lt_succ hs)]; rfl

/-! ## 4. `resolveInstr_wfM0` Constructive Proof -/

private theorem normalizeLogicalImmVal_wf (w : RegWidth) (c : ConstExpr) (norm : BitVec 64)
    (h : normalizeLogicalImmVal w c = .ok norm) :
    (w = .W32 → norm.toNat < 2 ^ 32) ∧ (encodeLogicalImm w norm).isSome = true := by
  unfold normalizeLogicalImmVal at h
  cases hev : evalConstInt c with
  | error _ => simp [hev, bind, Except.bind] at h
  | ok v =>
    simp only [hev, bind, Except.bind] at h
    cases w <;> dsimp only at h
    · cases henc : encodeLogicalImm .W32 (((BitVec.ofInt 64 v).setWidth 32).setWidth 64) with
      | none => simp [henc] at h
      | some _ =>
        simp only [henc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; refine ⟨fun _ => ?_, by simp [henc]⟩
        simp only [BitVec.toNat_setWidth]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
          (by simpa using BitVec.isLt ((BitVec.ofInt 64 v).setWidth 32))
    · cases henc : encodeLogicalImm .W64 (BitVec.ofInt 64 v) with
      | none => simp [henc] at h
      | some _ =>
        simp only [henc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; exact ⟨fun hw => by contradiction, by simp [henc]⟩

private theorem resolveNatLt_lt (nm : String) (lim n : Nat) (bv : BitVec 6)
    (hlim : lim ≤ 32) (h : resolveNatLt nm lim n = .ok bv) : bv.toNat < 32 := by
  unfold resolveNatLt at h
  by_cases hg : n ≥ lim
  · simp [hg] at h
  · simp only [hg, ↓reduceIte, Except.ok.injEq] at h; subst h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 64), show n < 32 by omega]

private theorem resolveMemAddr_wf (scale : Nat) (a : AddrExpr) (ra : ResolvedMemAddr)
    (h : resolveMemAddr scale a = .ok ra) :
    match ra.off with
    | .uimm12 _ => True
    | .reg _ ext =>
      (scale = 1 → ext.amount = .E0) ∧
      (scale = 2 → ext.amount = .E0 ∨ ext.amount = .E1) ∧
      (scale = 4 → ext.amount = .E0 ∨ ext.amount = .E2) ∧
      (scale = 8 → ext.amount = .E0 ∨ ext.amount = .E3) := by
  unfold resolveMemAddr at h
  cases hoff : a.off with
  | imm ie =>
    rcases ie with ⟨imm, idx⟩
    cases idx with
    | some _ => simp [hoff] at h
    | none =>
      simp only [hoff, bind, Except.bind] at h
      cases hev : evalConstInt imm with
      | error _ => simp [hev] at h
      | ok _ =>
        simp only [hev] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq] at h; subst h; trivial
  | reg re =>
    rcases re with ⟨reg, ext⟩; simp only [hoff, bind, Except.bind] at h
    by_cases hw : (reg.w != expectedMemRegWidth ext.type) = true
    · simp [hw] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      have hif : ∀ (b : Bool) (e : String) (v : ResolvedMemAddr),
          (if b = true then match (throw e : Except String ResolvedMemAddr) with
            | Except.error err => Except.error err | Except.ok _ => Except.ok v
           else Except.ok v) = Except.ok ra → b = false ∧ v = ra := fun b e v hb => by
        cases b <;> simp at hb; exact ⟨rfl, hb⟩
      rcases hif _ _ _ h with ⟨hb, hok⟩; rw [← hok]; dsimp only
      rcases ext with ⟨_, extAmt⟩
      cases extAmt with
      | E0 => exact ⟨fun _ => rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩
      | E1 => exact ⟨fun h1 => (by subst h1; cases hb), fun _ => .inr rfl,
          fun h4 => (by subst h4; cases hb), fun h8 => (by subst h8; cases hb)⟩
      | E2 => exact ⟨fun h1 => (by subst h1; cases hb), fun h2 => (by subst h2; cases hb),
          fun _ => .inr rfl, fun h8 => (by subst h8; cases hb)⟩
      | E3 => exact ⟨fun h1 => (by subst h1; cases hb), fun h2 => (by subst h2; cases hb),
          fun h4 => (by subst h4; cases hb), fun _ => .inr rfl⟩

private theorem resolveShiftReg_wf {w : RegWidth} (allowRor : Bool) (sr : ShiftRegExpr w)
    (r : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
    (h : resolveShiftReg allowRor sr = .ok (r, sh, amt)) :
    (allowRor = false → sh ≠ .ROR) ∧ (w = .W32 → amt.toNat < 32) := by
  unfold resolveShiftReg resolveShiftAmt at h
  by_cases hror : (!allowRor && sr.shift == .ROR) = true
  · simp [hror, bind, Except.bind] at h
  · simp only [hror, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    by_cases hrange : (decide (sr.amount.toInt < 0) || decide (sr.amount.toInt ≥ w.bits)) = true
    · simp [hrange] at h
    · simp only [hrange, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      refine ⟨fun ha hsh => ?_, fun hw => ?_⟩
      · rw [ha, hsh] at hror
        exact absurd (rfl : (!(false) && (ShiftType.ROR == ShiftType.ROR)) = true) hror
      · cases hw; cases sr with
        | mk _ samt _ =>
          dsimp only at hrange ⊢; simp only [RegWidth.bits, MemWidth.bits] at hrange
          have h1 : ¬ (samt.toInt < 0) := fun hlt => hrange (by simp [hlt])
          have h2 : ¬ (samt.toInt ≥ 32) := fun hge => hrange (by simp [hge])
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : samt.toInt.toNat < 64)]; omega

private theorem bind_ok_wf {α : Type} (x : Except String α) (f : α → ResolvedInstr)
    (ri : ResolvedInstr) (hwf : ∀ a, x = Except.ok a → WfM0 (f a))
    (h : (x >>= fun a => Except.ok (f a)) = Except.ok ri) : WfM0 ri := by
  cases hx : x with
  | error _ => rw [hx] at h; cases h
  | ok a =>
    rw [hx] at h; simp only [bind, Except.bind, Except.ok.injEq] at h; subst h; exact hwf a hx

private theorem resolveInstr_tbz_wf (bit : Nat) (hlt64 : bit < 64) :
    let nw := if bit < 32 then RegWidth.W32 else RegWidth.W64
    (if nw == .W32 then (BitVec.ofNat 6 bit).toNat < 32
     else 32 ≤ (BitVec.ofNat 6 bit).toNat) := by
  have hbv : (BitVec.ofNat 6 bit).toNat = bit := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  by_cases h32 : bit < 32
  · simp only [h32, ↓reduceIte]; rw [hbv]; exact h32
  · simp only [h32, ↓reduceIte, show (RegWidth.W64 == RegWidth.W32) = false from rfl,
      Bool.false_eq_true]; rw [hbv]; omega

private theorem memAddr_ok_wf (scale : Nat) (a : AddrExpr) (f : ResolvedMemAddr → ResolvedInstr)
    (ri : ResolvedInstr)
    (hwf : ∀ ra : ResolvedMemAddr,
      (match ra.off with
       | .uimm12 _ => True
       | .reg _ ext =>
         (scale = 1 → ext.amount = .E0) ∧ (scale = 2 → ext.amount = .E0 ∨ ext.amount = .E1) ∧
         (scale = 4 → ext.amount = .E0 ∨ ext.amount = .E2) ∧
         (scale = 8 → ext.amount = .E0 ∨ ext.amount = .E3)) → WfM0 (f ra))
    (h : (do .ok (f (← resolveMemAddr scale a))) = .ok ri) : WfM0 ri :=
  bind_ok_wf _ _ _ (fun ra hra => hwf ra (resolveMemAddr_wf scale a ra hra)) h

private theorem bfm_ok_wf (nm1 nm2 : String) (w : RegWidth) (immr imms : Nat)
    (f : BitVec 6 → BitVec 6 → ResolvedInstr) (ri : ResolvedInstr)
    (hwf : ∀ b1 b2, (w = .W32 → b1.toNat < 32 ∧ b2.toNat < 32) → WfM0 (f b1 b2))
    (h : (do Except.ok (f (← resolveNatLt nm1 w.bits immr)
        (← resolveNatLt nm2 w.bits imms))) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  cases h1 : resolveNatLt nm1 w.bits immr with
  | error _ => rw [h1] at h; cases h
  | ok b1 =>
    rw [h1] at h
    cases h2 : resolveNatLt nm2 w.bits imms with
    | error _ => rw [h2] at h; cases h
    | ok b2 =>
      rw [h2] at h; injection h with hri; subst hri
      exact hwf b1 b2 (fun hw => by
        subst hw; exact ⟨resolveNatLt_lt nm1 32 immr b1 (Nat.le_refl 32) h1,
          resolveNatLt_lt nm2 32 imms b2 (Nat.le_refl 32) h2⟩)

private theorem tbz_ok_wf (nm errMsg : String) (resolveLabel : String → Except String Int)
    (r : XRegOrXzr) (bit : Nat) (tgt : ConstExpr)
    (mk : (nw : RegWidth) → RegOrZr nw → BitVec 6 → BitVec 14 → ResolvedInstr)
    (hwf : bit < 64 → ∀ imm14, WfM0 (mk (if bit < 32 then .W32 else .W64)
      (.low r (if bit < 32 then .W32 else .W64)) (BitVec.ofNat 6 bit) imm14)) (ri : ResolvedInstr)
    (h : (do
      if bit >= 64 then throw errMsg
      let imm14 ← resolveTargetImm nm 14 resolveLabel tgt
      Except.ok (mk (if bit < 32 then .W32 else .W64)
        (.low r (if bit < 32 then .W32 else .W64)) (BitVec.ofNat 6 bit) imm14)) = .ok ri) :
    WfM0 ri := by
  by_cases h64 : bit ≥ 64
  · simp [h64, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [h64, ↓reduceIte, bind, Except.bind] at h
    cases ht : resolveTargetImm nm 14 resolveLabel tgt with
    | error _ => rw [ht] at h; cases h
    | ok imm14 => rw [ht] at h; injection h with hri; subst hri; exact hwf (by omega) imm14

private theorem shiftReg_ok_wf {w : RegWidth} (allowRor : Bool) (sr : ShiftRegExpr w)
    (f : RegOrZr w → ShiftType → BitVec 6 → ResolvedInstr) (ri : ResolvedInstr)
    (hwf : ∀ r sh amt, (allowRor = false → sh ≠ .ROR) → (w = .W32 → amt.toNat < 32) →
      WfM0 (f r sh amt))
    (h : (do let (rm, sh, amt) ← resolveShiftReg allowRor sr; Except.ok (f rm sh amt)) = .ok ri) :
    WfM0 ri := by
  refine bind_ok_wf _ _ _ (fun res hres => ?_) h
  have hsr := resolveShiftReg_wf allowRor sr res.1 res.2.1 res.2.2 hres
  exact hwf res.1 res.2.1 res.2.2 hsr.1 hsr.2

private theorem litLoad_ok_wf (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int) (nm1 nm2 : String) (la : Literal)
    (f : BitVec 19 → ResolvedInstr) (ri : ResolvedInstr) (hwf : ∀ imm19, WfM0 (f imm19))
    (h : (match la with
      | .addr { label } => do Except.ok (f (← checkWordOffset nm1 19 (← resolveLabel label)))
      | .pool { expr } => do
          Except.ok (f (← checkWordOffset nm2 19 (← resolvePool expr)))) = .ok ri) :
    WfM0 ri := by
  cases la with
  | addr la' =>
    simp only [bind, Except.bind] at h
    cases hl : resolveLabel la'.label with
    | error _ => rw [hl] at h; cases h
    | ok _ => rw [hl] at h; exact bind_ok_wf _ _ _ (fun imm _ => hwf imm) h
  | pool lp =>
    simp only [bind, Except.bind] at h
    cases hp : resolvePool lp.expr with
    | error _ => rw [hp] at h; cases h
    | ok _ => rw [hp] at h; exact bind_ok_wf _ _ _ (fun imm _ => hwf imm) h

private theorem memAddr1_wf (a : AddrExpr) (f : ResolvedMemAddr → ResolvedInstr)
    (ri : ResolvedInstr) (hwf : ∀ ra : ResolvedMemAddr,
      (match ra.off with | .uimm12 _ => True | .reg _ e => e.amount = .E0) → WfM0 (f ra))
    (h : (do .ok (f (← resolveMemAddr 1 a))) = .ok ri) : WfM0 ri :=
  memAddr_ok_wf 1 a f ri (fun ra hra => hwf ra (by
    rcases ra with ⟨_, roff⟩; cases roff with | uimm12 _ => trivial | reg _ _ => exact hra.1 rfl)) h

private theorem memAddr2_wf (a : AddrExpr) (f : ResolvedMemAddr → ResolvedInstr)
    (ri : ResolvedInstr) (hwf : ∀ ra : ResolvedMemAddr, (match ra.off with
       | .uimm12 _ => True | .reg _ e => e.amount = .E0 ∨ e.amount = .E1) → WfM0 (f ra))
    (h : (do .ok (f (← resolveMemAddr 2 a))) = .ok ri) : WfM0 ri :=
  memAddr_ok_wf 2 a f ri (fun ra hra => hwf ra (by
    rcases ra with ⟨_, roff⟩
    cases roff with | uimm12 _ => trivial | reg _ _ => exact hra.2.1 rfl)) h

/-- Every `ResolvedInstr` returned by `resolveInstr` satisfies `WfM0`. -/
public theorem resolveInstr_wfM0
    (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int)
    (ins : Instr) (ri : ResolvedInstr)
    (h : resolveInstr resolveLabel resolvePool ins = .ok ri) : WfM0 ri := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e _ _ x => rcases x with ⟨_, _⟩ | _ <;>
      (dsimp only [resolveInstr] at h; refine bind_ok_wf _ _ _ (fun _ _ => ?_) h; exact trivial)
  | ADDS_e _ _ x => rcases x with ⟨_, _⟩ | _ <;>
      (dsimp only [resolveInstr] at h; refine bind_ok_wf _ _ _ (fun _ _ => ?_) h; exact trivial)
  | SUB_e _ _ x => rcases x with ⟨_, _⟩ | _ <;>
      (dsimp only [resolveInstr] at h; refine bind_ok_wf _ _ _ (fun _ _ => ?_) h; exact trivial)
  | SUBS_e _ _ x => rcases x with ⟨_, _⟩ | _ <;>
      (dsimp only [resolveInstr] at h; refine bind_ok_wf _ _ _ (fun _ _ => ?_) h; exact trivial)
  | SBFM rd rn immr imms =>
    dsimp only [resolveInstr] at h
    exact bfm_ok_wf "SBFM immr" "SBFM imms" w immr imms (.sbfm w rd rn) ri (fun _ _ h => h) h
  | UBFM rd rn immr imms =>
    dsimp only [resolveInstr] at h
    exact bfm_ok_wf "UBFM immr" "UBFM imms" w immr imms (.ubfm w rd rn) ri (fun _ _ h => h) h
  | EXTR _ _ _ lsb =>
    dsimp only [resolveInstr] at h; refine bind_ok_wf _ _ _ (fun b hb => ?_) h
    intro hw; subst hw; exact resolveNatLt_lt _ 32 lsb b (Nat.le_refl 32) hb
  | TBZ rt bit tgt =>
    dsimp only [resolveInstr] at h
    exact tbz_ok_wf "TBZ" _ resolveLabel _ bit tgt .tbz
      (fun hlt _ => resolveInstr_tbz_wf bit hlt) ri h
  | TBNZ rt bit tgt =>
    dsimp only [resolveInstr] at h
    exact tbz_ok_wf "TBNZ" _ resolveLabel _ bit tgt .tbnz
      (fun hlt _ => resolveInstr_tbz_wf bit hlt) ri h
  | LDR rt src =>
    cases src with
    | addr a =>
      dsimp only [resolveInstr] at h
      exact memAddr_ok_wf w.bytes a (fun ra => .ldr w rt (.addr ra)) ri (fun ra hra => by
        rcases ra with ⟨_, roff⟩; cases roff with
        | uimm12 _ => exact trivial
        | reg _ _ => cases w <;> first | exact hra.2.2.1 rfl | exact hra.2.2.2 rfl) h
    | lit la => cases la with
      | addr x =>
        dsimp only [resolveInstr] at h
        exact litLoad_ok_wf resolveLabel resolvePool "LDR lit" "LDR pool" (.addr x)
          (fun i => .ldr w rt (.lit i)) ri (fun _ => trivial) h
      | pool x =>
        dsimp only [resolveInstr] at h
        exact litLoad_ok_wf resolveLabel resolvePool "LDR lit" "LDR pool" (.pool x)
          (fun i => .ldr w rt (.lit i)) ri (fun _ => trivial) h
  | STR rt a =>
    dsimp only [resolveInstr] at h
    exact memAddr_ok_wf w.bytes a (.str w rt) ri (fun ra hra => by
      rcases ra with ⟨_, roff⟩; cases roff with
      | uimm12 _ => exact trivial
      | reg _ _ => cases w <;> first | exact hra.2.2.1 rfl | exact hra.2.2.2 rfl) h
  | LDRSW rt src =>
    cases src with
    | addr a =>
      dsimp only [resolveInstr] at h
      exact memAddr_ok_wf 4 a (fun ra => .ldrsw rt (.addr ra)) ri (fun ra hra => by
        rcases ra with ⟨_, roff⟩; cases roff <;> first | exact trivial | exact hra.2.2.1 rfl) h
    | lit la => cases la with
      | addr x =>
        dsimp only [resolveInstr] at h
        exact litLoad_ok_wf resolveLabel resolvePool "LDRSW lit" "LDRSW pool" (.addr x)
          (fun i => .ldrsw rt (.lit i)) ri (fun _ => trivial) h
      | pool x =>
        dsimp only [resolveInstr] at h
        exact litLoad_ok_wf resolveLabel resolvePool "LDRSW lit" "LDRSW pool" (.pool x)
          (fun i => .ldrsw rt (.lit i)) ri (fun _ => trivial) h
  | _ =>
    dsimp only [resolveInstr] at h
    first
    | (cases h; done)
    | (injection h with hri; subst hri; exact trivial)
    | (refine bind_ok_wf _ _ _ (fun n hn => ?_) h; exact normalizeLogicalImmVal_wf w _ n hn)
    | (refine memAddr1_wf _ _ ri (fun _ h0 => ?_) h; exact h0)
    | (refine memAddr2_wf _ _ ri (fun _ h0 => ?_) h; exact h0)
    | (refine shiftReg_ok_wf false _ _ ri (fun _ _ _ h1 h2 => ?_) h; exact ⟨h1 rfl, h2⟩)
    | (refine shiftReg_ok_wf true _ _ ri (fun _ _ _ _ h2 => ?_) h; exact h2)
    | (refine bind_ok_wf _ _ _ (fun _ _ => ?_) h; exact trivial)
    | (split at h <;> first | (cases h; done) | (injection h with hri; subst hri; exact trivial))

/-! ## 5. Signed Word-Offset Recovery & `LoweredModuleWf` -/

private theorem checkWordOffset19_delta (nm : String) (delta : Int) (imm19 : BitVec 19)
    (h : checkWordOffset nm 19 delta = .ok imm19) :
    (imm19.signExtend 64).toInt * 4 = delta := by
  unfold checkWordOffset checkSignedBits at h
  by_cases hmod : (delta % 4 != 0) = true
  · simp [hmod, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h; split at h
    · simp at h
    · next hrange =>
      simp only [Except.ok.injEq] at h; subst h
      have hmod0 : delta % 4 = 0 := by simpa using hmod
      have hloN : -Int.ofNat (1 <<< (19 - 1)) = (-262144 : Int) := rfl
      have hhiN : Int.ofNat (1 <<< (19 - 1) - 1) = (262143 : Int) := rfl
      rw [hloN, hhiN] at hrange
      have hlo : -(2 ^ 18 : Int) ≤ delta / 4 := by
        have : ¬ (delta / 4 < (-262144 : Int)) := fun hlt => hrange (by simp [decide_eq_true hlt])
        omega
      have hhi : delta / 4 < (2 ^ 18 : Int) := by
        have : ¬ (delta / 4 > (262143 : Int)) := fun hgt => hrange (by simp [decide_eq_true hgt])
        omega
      have htoInt : (BitVec.ofInt 19 (delta / 4)).toInt = delta / 4 := by
        rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
      rw [BitVec.toInt_signExtend_of_le (by omega), htoInt]; omega

/-- Per-instruction lowering invariant linking `LoweredInsn` to `poolEntries`, `poolStart`,
and `ElfReloc`. -/
@[expose] public def LoweredInsnWf (poolStart : Nat) (poolEntries : List UInt64)
    (li : LoweredInsn) : Prop :=
  WfM0 li.resolved ∧
  (∀ r, li.reloc? = some r →
    r.offset = li.offset ∧ r.addend = 0 ∧ !r.sym.isEmpty = true ∧
    ((r.kind = .aarch64Call26 ∧ li.resolved = .bl 0#26) ∨
     (r.kind = .aarch64Jump26 ∧ li.resolved = .b 0#26))) ∧
  (∀ slot, li.poolSlot? = some slot →
    slot < poolEntries.length ∧
    ∃ imm19 : BitVec 19,
      ((∃ w rt, li.resolved = .ldr w rt (.lit imm19)) ∨
       (∃ rt, li.resolved = .ldrsw rt (.lit imm19))) ∧
      (li.offset : Int) + (imm19.signExtend 64).toInt * 4 = (poolStart + 8 * slot : Int))

/-- Whole-module lowering invariant guaranteed by `lowerDirectives`, `lowerFn`,
`lowerDirModule`, and `lowerInstrModule`. -/
@[expose] public def LoweredModuleWf (lm : LoweredModule) : Prop :=
  lm.codeEnd = 4 * lm.insns.length ∧
  (lm.poolEntries = [] → lm.needPadWord = false ∧ lm.poolStart = lm.codeEnd) ∧
  (lm.poolEntries ≠ [] →
    lm.poolStart % 8 = 0 ∧
    lm.needPadWord = (lm.codeEnd % 8 != 0) ∧
    lm.poolStart = (if lm.codeEnd % 8 != 0 then lm.codeEnd + 4 else lm.codeEnd)) ∧
  (∀ (i : Nat) (hi : i < lm.insns.length),
    lm.insns[i].offset = 4 * i ∧
    LoweredInsnWf lm.poolStart lm.poolEntries lm.insns[i])

private theorem isPoolLoad_resolve_imm19 (resolveLabel : String → Except String Int)
    (delta : Int) (ins : Instr) (expr : ConstExpr) (ri : ResolvedInstr)
    (hpool : isPoolLoad ins = some expr)
    (hres : resolveInstr resolveLabel (fun _ => .ok delta) ins = .ok ri) :
    ∃ imm19 : BitVec 19,
      ((∃ w rt, ri = .ldr w rt (.lit imm19)) ∨ (∃ rt, ri = .ldrsw rt (.lit imm19))) ∧
      (imm19.signExtend 64).toInt * 4 = delta := by
  rcases ins with ⟨w, op⟩
  cases op with
  | LDR rt src =>
    cases src with
    | addr _ => simp [isPoolLoad] at hpool
    | lit la => cases la with
      | addr _ => simp [isPoolLoad] at hpool
      | pool _ =>
        simp only [resolveInstr, bind, Except.bind] at hres
        cases hc : checkWordOffset "LDR pool" 19 delta with
        | error _ => simp [hc] at hres
        | ok imm19 =>
          simp only [hc, Except.ok.injEq] at hres; subst hres
          exact ⟨imm19, .inl ⟨w, rt, rfl⟩, checkWordOffset19_delta _ delta imm19 hc⟩
  | LDRSW rt src =>
    cases src with
    | addr _ => simp [isPoolLoad] at hpool
    | lit la => cases la with
      | addr _ => simp [isPoolLoad] at hpool
      | pool _ =>
        simp only [resolveInstr, bind, Except.bind] at hres
        cases hc : checkWordOffset "LDRSW pool" 19 delta with
        | error _ => simp [hc] at hres
        | ok imm19 =>
          simp only [hc, Except.ok.injEq] at hres; subst hres
          exact ⟨imm19, .inr ⟨rt, rfl⟩, checkWordOffset19_delta _ delta imm19 hc⟩
  | _ => simp [isPoolLoad] at hpool

private theorem lowerOneInsn_none_pool_wf (resolveLabel : String → Except String Int)
    (poolVals : Array UInt64) (poolStart curPc : Nat) (ins : Instr) (li : LoweredInsn)
    (hres : (do
      let ri ← resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins
      .ok ({ offset := curPc, resolved := ri } : LoweredInsn)) = .ok li) :
    li.offset = curPc ∧ LoweredInsnWf poolStart poolVals.toList li := by
  simp only [bind, Except.bind] at hres
  cases hr : resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins with
  | error _ => simp [hr] at hres
  | ok ri =>
    simp only [hr, Except.ok.injEq] at hres; subst hres
    exact ⟨rfl, resolveInstr_wfM0 _ _ _ _ hr, fun _ h0 => by simp at h0, fun _ h0 => by simp at h0⟩

private theorem lowerOneInsn_pool_wf
    (resolveLabel : String → Except String Int) (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64) (poolStart curPc : Nat) (ins : Instr) (expr : ConstExpr)
    (li : LoweredInsn) (hpool : isPoolLoad ins = some expr)
    (hres : (do
      let v ← evalConstInt expr; let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      match lookupPool u with
      | none => .error "internal error: missing literal pool entry"
      | some slot =>
        if _h : slot < poolVals.size then
          if poolVals[slot] == u then
            let delta : Int := ((poolStart + slot * 8 : Nat) : Int) - (curPc : Int)
            let ri ← resolveInstr resolveLabel (fun _ => .ok delta) ins
            .ok ({ offset := curPc, resolved := ri, poolSlot? := some slot } : LoweredInsn)
          else .error "internal error: literal pool value mismatch"
        else .error "internal error: literal pool slot out of bounds") = .ok li) :
    li.offset = curPc ∧ LoweredInsnWf poolStart poolVals.toList li := by
  simp only [bind, Except.bind] at hres
  cases hev : evalConstInt expr with
  | error _ => simp [hev] at hres
  | ok v =>
    simp only [hev] at hres
    cases hl : lookupPool (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
    | none => simp [hl] at hres
    | some slot =>
      simp only [hl] at hres; split at hres
      · next hlt =>
        split at hres
        · cases hr : resolveInstr resolveLabel
              (fun _ => .ok (((poolStart + slot * 8 : Nat) : Int) - (curPc : Int))) ins with
          | error _ => rw [hr] at hres; cases hres
          | ok ri =>
            rw [hr] at hres; injection hres with hli; subst hli
            refine ⟨rfl, resolveInstr_wfM0 _ _ _ _ hr, fun _ h0 => by simp at h0, fun s hs => ?_⟩
            simp only [Option.some.injEq] at hs; subst hs
            rcases isPoolLoad_resolve_imm19 resolveLabel _ ins expr ri hpool hr with
              ⟨imm19, hkind, hdelta⟩
            exact ⟨by simpa using hlt, imm19, hkind, by dsimp only; omega⟩
        · simp at hres
      · simp at hres

private theorem lowerOneInsn_branch_wf
    (resolveLabel : String → Except String Int) (poolVals : Array UInt64) (poolStart curPc : Nat)
    (isGlobalOrExt : String → Bool) (errMsg sym : String) (ins : Instr) (kind : RelocKind)
    (res0 : ResolvedInstr) (hkRes : (kind = .aarch64Call26 ∧ res0 = .bl 0#26) ∨
      (kind = .aarch64Jump26 ∧ res0 = .b 0#26)) (hwf0 : WfM0 res0) (li : LoweredInsn)
    (h : (do
      if sym.isEmpty then throw errMsg
      if isGlobalOrExt sym then
        let r : ElfReloc := { offset := curPc, sym, kind, addend := 0 }
        Except.ok (LoweredInsn.mk curPc res0 false (some r) none)
      else
        let ri ← resolveInstr resolveLabel (fun _ => Except.error "unexpected pool expr") ins
        Except.ok (LoweredInsn.mk curPc ri false none none)) = .ok li) :
    li.offset = curPc ∧ LoweredInsnWf poolStart poolVals.toList li := by
  simp only [bind, Except.bind] at h
  by_cases hem : sym.isEmpty = true
  · simp [hem, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
    have hsym : !sym.isEmpty = true := by simpa using hem
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      refine ⟨rfl, hwf0, ?_, fun _ h0 => by simp at h0⟩
      intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl, hsym, hkRes⟩
    · exact lowerOneInsn_none_pool_wf resolveLabel poolVals poolStart curPc _ li h

private theorem lowerOneInsn_wf
    (isGlobalOrExt : String → Bool) (resolveLabel : String → Except String Int)
    (lookupPool : UInt64 → Option Nat) (poolVals : Array UInt64) (poolStart curPc : Nat)
    (ins : Instr) (li : LoweredInsn)
    (h : lowerOneInsn isGlobalOrExt resolveLabel lookupPool poolVals poolStart curPc ins = .ok li) :
    li.offset = curPc ∧ LoweredInsnWf poolStart poolVals.toList li := by
  unfold lowerOneInsn at h
  split at h
  · exact lowerOneInsn_branch_wf resolveLabel poolVals poolStart curPc isGlobalOrExt _ _
      _ .aarch64Jump26 (.b 0#26) (.inr ⟨rfl, rfl⟩) trivial li h
  · exact lowerOneInsn_branch_wf resolveLabel poolVals poolStart curPc isGlobalOrExt _ _
      _ .aarch64Call26 (.bl 0#26) (.inl ⟨rfl, rfl⟩) trivial li h
  · split at h
    · next expr hpool =>
      exact lowerOneInsn_pool_wf resolveLabel lookupPool poolVals poolStart curPc ins expr li
        hpool h
    · exact lowerOneInsn_none_pool_wf resolveLabel poolVals poolStart curPc ins li h

private theorem mkAlignNops_len (curPc count : Nat) :
    (mkAlignNops curPc count).length = count := by
  induction count generalizing curPc with | zero => rfl | succ _ ih => simp [mkAlignNops, ih]

private theorem mkAlignNops_wf (poolStart : Nat) (poolEntries : List UInt64)
    (curPc count k : Nat) (hk : k < (mkAlignNops curPc count).length) :
    (mkAlignNops curPc count)[k].offset = curPc + 4 * k ∧
    LoweredInsnWf poolStart poolEntries (mkAlignNops curPc count)[k] := by
  induction count generalizing curPc k with
  | zero => simp [mkAlignNops] at hk
  | succ m ih =>
    cases k with
    | zero =>
      simp only [mkAlignNops, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
      refine ⟨trivial, trivial, fun _ h0 => ?_, fun _ h0 => ?_⟩ <;> cases h0
    | succ k' =>
      have ih' := ih (curPc + 4) k' (by simpa [mkAlignNops, List.length_cons] using hk)
      simp only [mkAlignNops, List.getElem_cons_succ]; exact ⟨by rw [ih'.1]; omega, ih'.2⟩

private theorem lowerDirsAux_wf
    (isLoopHdr isGlobalOrExt : String → Bool) (resolveLabelAt : Nat → String → Except String Int)
    (lookupPool : UInt64 → Option Nat) (poolVals : Array UInt64) (poolStart codeEnd : Nat)
    (dirs : List Directive) (curPc : Nat) (acc out : List LoweredInsn)
    (hpc : curPc = 4 * acc.length)
    (hacc : ∀ (j : Nat) (hj : j < acc.length),
      acc[j].offset = 4 * (acc.length - 1 - j) ∧ LoweredInsnWf poolStart poolVals.toList acc[j])
    (h : lowerDirsAux isLoopHdr isGlobalOrExt resolveLabelAt lookupPool poolVals
      poolStart codeEnd curPc acc dirs = .ok out) :
    codeEnd = 4 * out.length ∧
    (∀ (i : Nat) (hi : i < out.length),
      out[i].offset = 4 * i ∧ LoweredInsnWf poolStart poolVals.toList out[i]) := by
  induction dirs generalizing curPc acc with
  | nil =>
    unfold lowerDirsAux at h
    by_cases hce : (curPc == codeEnd) = true
    · simp only [hce, ↓reduceIte, Except.ok.injEq] at h; subst h
      have hceq : curPc = codeEnd := by simpa using hce
      refine ⟨by rw [List.length_reverse]; omega, fun i hi => ?_⟩
      have hlen : i < acc.length := by simpa [List.length_reverse] using hi
      rw [List.getElem_reverse]; have ha := hacc (acc.length - 1 - i) (by omega)
      exact ⟨by rw [ha.1]; omega, ha.2⟩
    · simp [hce] at h
  | cons d rest ih =>
    unfold lowerDirsAux at h; dsimp only at h
    cases d with
    | label l =>
      dsimp only at h
      by_cases halign : (isLoopHdr l && (curPc % 16 != 0)) = true
      · simp only [halign, ↓reduceIte] at h
        let rem := curPc % 16; let nNops := (16 - rem) / 4; let nops := mkAlignNops curPc nNops
        have hremNe : rem ≠ 0 := by
          have hb : (curPc % 16 != 0) = true := (Bool.and_eq_true _ _ ▸ halign).2
          simpa [rem] using hb
        have hrem4 : rem % 4 = 0 := by dsimp only [rem]; rw [hpc]; omega
        have hpc' : curPc + 4 * nNops = 4 * (nops.reverse ++ acc).length := by
          rw [List.length_append, List.length_reverse, mkAlignNops_len]; omega
        refine ih (curPc + 4 * nNops) (nops.reverse ++ acc) hpc' ?_ h; intro j hj
        have hlenRev : nops.reverse.length = nNops := by rw [List.length_reverse, mkAlignNops_len]
        rw [List.length_append, hlenRev] at hj ⊢
        rcases Nat.lt_or_ge j nNops with hjn | hjn
        · have hjrev : j < (mkAlignNops curPc nNops).reverse.length := by
            rw [List.length_reverse, mkAlignNops_len]; exact hjn
          rw [List.getElem_append_left hjrev, List.getElem_reverse]
          have hnw := mkAlignNops_wf poolStart poolVals.toList curPc nNops (nNops - 1 - j)
            (by rw [mkAlignNops_len]; omega)
          have hgoal : (mkAlignNops curPc nNops).reverse[j].offset =
              4 * ((nNops + acc.length) - 1 - j) ∧
              LoweredInsnWf poolStart poolVals.toList (mkAlignNops curPc nNops).reverse[j] := by
            rw [List.getElem_reverse]; simp only [mkAlignNops_len]
            exact ⟨by rw [hnw.1, hpc]; omega, hnw.2⟩
          simpa [nops, List.getElem_reverse, hlenRev] using hgoal
        · rw [List.getElem_append_right (by rw [hlenRev]; exact hjn)]
          have ha := hacc (j - nops.reverse.length) (by rw [hlenRev]; omega)
          exact ⟨by rw [ha.1, hlenRev]; omega, ha.2⟩
      · simp only [halign, Bool.false_eq_true, ↓reduceIte] at h; exact ih curPc acc hpc hacc h
    | instr ins =>
      simp only [bind, Except.bind] at h
      cases hli : lowerOneInsn isGlobalOrExt (resolveLabelAt curPc) lookupPool poolVals
          poolStart curPc ins with
      | error _ => simp [hli] at h
      | ok li =>
        simp only [hli] at h
        have hliw := lowerOneInsn_wf isGlobalOrExt (resolveLabelAt curPc) lookupPool poolVals
          poolStart curPc ins li hli
        refine ih (curPc + 4) (li :: acc) (by simp only [List.length_cons]; omega) ?_ h
        intro j hj; cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.length_cons]
          exact ⟨by rw [hliw.1, hpc]; omega, hliw.2⟩
        | succ k =>
          simp only [List.getElem_cons_succ, List.length_cons] at hj ⊢
          have ha := hacc k (Nat.lt_of_succ_lt_succ hj); exact ⟨by rw [ha.1]; omega, ha.2⟩
    | byteArray _ => simp at h
    | word _ _ => simp at h

/-- Every `LoweredModule` returned by `lowerDirectives` satisfies `LoweredModuleWf`. -/
public theorem lowerDirectives_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) {bindDefinedGlobalsLocally : Bool} (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally = .ok lm) :
    LoweredModuleWf lm := by
  unfold lowerDirectives at h; simp only [bind, Except.bind] at h
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Arm64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  cases hp1 : runPass1 loopAlign loopHdrs dirs with
  | error _ => rw [hp1] at h; cases h
  | ok st =>
    rw [hp1] at h; dsimp only at h
    cases hg : buildGlobalSet globals st.labelsMap with
    | error _ => rw [hg] at h; cases h
    | ok _ =>
      rw [hg] at h; dsimp only at h; split at h
      · cases h
      · split at h
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have hw := lowerDirsAux_wf _ _ _ _ st.poolVals _ st.pc dirs 0 [] _ rfl
            (fun _ hj => by simp at hj) (by assumption)
          refine ⟨hw.1, ?_, ?_, hw.2⟩
          · intro hnil
            have hbe : st.poolVals.isEmpty = true := by
              cases hpv : st.poolVals with
              | mk xs => cases xs with | nil => rfl | cons _ _ => simp [hpv] at hnil
            simp [hbe]
          · intro hne
            have hbe : st.poolVals.isEmpty = false := by
              cases hpv : st.poolVals with
              | mk xs => cases xs with | nil => exact absurd (by simp [hpv]) hne | cons _ _ => rfl
            have hce4 : st.pc % 4 = 0 := by rw [hw.1]; omega
            simp only [hbe, Bool.not_false, Bool.true_and]; refine ⟨?_, trivial, trivial⟩
            by_cases h8 : st.pc % 8 = 0 <;> simp [h8] <;> omega

/-- Every `LoweredModule` returned by `lowerFn` satisfies `LoweredModuleWf`. -/
public theorem lowerFn_wf (n : String) (ds : List Directive) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerFn n ds la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirectives_wf _ _ la lm h

/-- Every `LoweredModule` returned by `lowerDirModule` satisfies `LoweredModuleWf`. -/
public theorem lowerDirModule_wf (fns : List (String × List Directive)) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerDirModule fns la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirectives_wf _ _ la lm h

/-- Every `LoweredModule` returned by `lowerInstrModule` satisfies `LoweredModuleWf`. -/
public theorem lowerInstrModule_wf (fns : List (String × List Instr)) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerInstrModule fns la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirModule_wf _ la lm h

/-! ## 6. Headline Soundness & Roundtrip Theorems -/

/-- Exact byte size of `emitText lm` under `LoweredModuleWf`. -/
public theorem emitText_size (lm : LoweredModule) (hwf : LoweredModuleWf lm) :
    (emitText lm).size = lm.poolStart + 8 * lm.poolEntries.length := by
  rcases hwf with ⟨hce, hnil, hne, _⟩; unfold emitText; rw [emitPool_size]
  have hcode : (emitInsns lm.insns ByteArray.empty).size = lm.codeEnd := by
    rw [emitInsns_size, ByteArray.size_empty, Nat.zero_add, hce]
  cases hp : lm.poolEntries with
  | nil => rcases hnil hp with ⟨hpad, hps⟩; simp [hpad, hps, hcode]
  | cons _ _ =>
    rcases hne (by rw [hp]; intro h0; contradiction) with ⟨_, hpad, hps⟩; rw [hpad, hps]
    by_cases hmod : lm.codeEnd % 8 != 0 <;> simp [hmod, size_pushU32LE, hcode]

private theorem emitText_readU32LE_insn (lm : LoweredModule) (i : Nat) (hi : i < lm.insns.length) :
    readU32LE (emitText lm) (4 * i) = encodeResolved lm.insns[i].resolved := by
  unfold emitText; let codeBuf := emitInsns lm.insns ByteArray.empty
  have hcbSz : codeBuf.size = 4 * lm.insns.length := by simp [codeBuf, emitInsns_size]
  have hlt : 4 * i + 4 ≤ codeBuf.size := by rw [hcbSz]; omega
  let padBuf := if lm.needPadWord then pushU32LE codeBuf 0#32 else codeBuf
  have hpbSz : 4 * i + 4 ≤ padBuf.size := by
    dsimp only [padBuf]; by_cases hnw : lm.needPadWord
    · simp only [hnw, ↓reduceIte, size_pushU32LE]; omega
    · simp only [hnw, Bool.false_eq_true, ↓reduceIte]; exact hlt
  have hpbRead : readU32LE padBuf (4 * i) = readU32LE codeBuf (4 * i) := by
    dsimp only [padBuf]; by_cases hnw : lm.needPadWord
    · simp only [hnw, ↓reduceIte]; exact readU32LE_pushU32LE_lt codeBuf 0#32 hlt
    · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
  rw [readU32LE_emitPool_lt _ _ hpbSz, hpbRead]
  simpa [codeBuf] using readU32LE_emitInsns_at lm.insns ByteArray.empty i hi

/-- Decoding any 4-byte instruction word in `emitText lm` via `Arm64.Asm.decode`
recovers the corresponding `LoweredInsn.resolved` verbatim. -/
public theorem emitText_decode_insn (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (i : Nat) (hi : i < lm.insns.length) :
    decode (readU32LE (emitText lm) (4 * i)) = some lm.insns[i].resolved := by
  rw [emitText_readU32LE_insn lm i hi]
  exact decode_encode_eq_some lm.insns[i].resolved (hwf.2.2.2 i hi).2.1

/-- End-to-end roundtrip: for any `lowerDirectives` output `lm`, decoding every 4-byte
word in `emitText lm` up to `lm.codeEnd` recovers every lowered `ResolvedInstr`. -/
public theorem lowerDirectives_decode_insn (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (i : Nat) (hi : i < lm.insns.length) :
    decode (readU32LE (emitText lm) (4 * i)) = some lm.insns[i].resolved :=
  emitText_decode_insn lm (lowerDirectives_wf globals dirs loopAlign lm h) i hi

/-- Literal-pool soundness: PC-relative `imm19` resolves to `lm.poolStart + 8 * slot`,
whose 64-bit word in `emitText lm` equals `lm.poolEntries[slot]`. -/
public theorem emitText_pool_sound (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (i : Nat) (hi : i < lm.insns.length) (slot : Nat)
    (hslot : lm.insns[i].poolSlot? = some slot) :
    ∃ (imm19 : BitVec 19) (hsl : slot < lm.poolEntries.length),
      ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit imm19)) ∨
       (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧
      lm.poolStart % 8 = 0 ∧
      (4 * i : Int) + (imm19.signExtend 64).toInt * 4 = (lm.poolStart + 8 * slot : Int) ∧
      readU64LE (emitText lm) (lm.poolStart + 8 * slot) = lm.poolEntries[slot] := by
  rcases hwf with ⟨hce, _, hne, hinsns⟩; rcases hinsns i hi with ⟨hoff, ⟨_, _, hpool⟩⟩
  rcases hpool slot hslot with ⟨hsl, imm19, hkind, hdelta⟩
  have hne' : lm.poolEntries ≠ [] := fun h0 => by rw [h0] at hsl; simp at hsl
  rcases hne hne' with ⟨halign, hpad, hps⟩
  refine ⟨imm19, hsl, hkind, halign, by rw [hoff] at hdelta; exact hdelta, ?_⟩
  unfold emitText; let codeBuf := emitInsns lm.insns ByteArray.empty
  let padBuf := if lm.needPadWord then pushU32LE codeBuf 0#32 else codeBuf
  have hpb : padBuf.size = lm.poolStart := by
    have hcb : codeBuf.size = lm.codeEnd := by simp [codeBuf, emitInsns_size, hce]
    dsimp only [padBuf]; rw [hpad, hps]
    by_cases hmod : lm.codeEnd % 8 != 0 <;> simp [hmod, size_pushU32LE, hcb]
  simpa [hpb] using readU64LE_emitPool_at lm.poolEntries padBuf slot hsl

/-- Relocation soundness: every reloc in `lm.relocs` is 4-byte aligned, in-bounds of
`[0, lm.codeEnd)`, has `addend = 0`, and holds zero-displacement `B` or `BL`. -/
public theorem emitText_reloc_sound (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (r : ElfReloc) (hr : r ∈ lm.relocs) :
    r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.codeEnd ∧ lm.codeEnd ≤ (emitText lm).size ∧
    r.addend = 0 ∧ !r.sym.isEmpty = true ∧
    ((r.kind = .aarch64Call26 ∧ readU32LE (emitText lm) r.offset = encodeResolved (.bl 0#26)) ∨
     (r.kind = .aarch64Jump26 ∧ readU32LE (emitText lm) r.offset = encodeResolved (.b 0#26))) := by
  simp only [LoweredModule.relocs, List.mem_filterMap] at hr
  rcases hr with ⟨li, hmem, hrel⟩; rcases List.getElem_of_mem hmem with ⟨i, hi, hli⟩; subst hli
  have hsz := emitText_size lm hwf; rcases hwf with ⟨hce, hnil, hne, hinsns⟩
  rcases hinsns i hi with ⟨hoff, ⟨_, hrelWf, _⟩⟩
  rcases hrelWf r hrel with ⟨hroff, hradd, hrsym, hkind⟩
  have hcodeEndLe : lm.codeEnd ≤ lm.poolStart := by
    cases hp : lm.poolEntries with
    | nil => rw [(hnil hp).2]; exact Nat.le_refl _
    | cons _ _ => rw [(hne (by rw [hp]; intro h0; contradiction)).2.2]; split <;> omega
  have hread : readU32LE (emitText lm) r.offset = encodeResolved lm.insns[i].resolved := by
    rw [hroff, hoff]; exact emitText_readU32LE_insn lm i hi
  refine ⟨by rw [hroff, hoff]; omega, by rw [hroff, hoff, hce]; omega,
    by rw [hsz]; omega, hradd, hrsym, ?_⟩
  rcases hkind with ⟨hk, hres⟩ | ⟨hk, hres⟩
  · left; exact ⟨hk, by rw [hread, hres]⟩
  · right; exact ⟨hk, by rw [hread, hres]⟩

/-- ELF64 input well-formedness: `toElf64Input lm exportSyms?` targets `EM_AARCH64`, carries `$x` at
`0` (and 8-byte aligned `$d` at `lm.poolStart` when literal pools are non-empty), and every
relocation is 4-byte aligned and strictly within `.text`. -/
public theorem toElf64Input_wf (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .aarch64 ∧ inp.text = emitText lm ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    (lm.poolEntries ≠ [] → inp.textAlign = 8 ∧ lm.poolStart % 8 = 0 ∧
      { name := "$d", textOff := lm.poolStart } ∈ inp.mapSyms) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) := by
  dsimp only [toElf64Input, mkElf64Input, buildMapSyms]
  refine ⟨rfl, rfl, by by_cases h : lm.poolEntries.isEmpty <;> simp [h], ?_, ?_⟩
  · intro hne
    have hbe : lm.poolEntries.isEmpty = false := by
      cases hpe : lm.poolEntries with | nil => exact absurd hpe hne | cons _ _ => rfl
    simp [hbe, (hwf.2.2.1 hne).1]
  · intro r hr; have hrs := emitText_reloc_sound lm hwf r hr
    exact ⟨hrs.1, Nat.le_trans hrs.2.1 hrs.2.2.1⟩

/-- Every defined symbol in `toElf64Input lm exportSyms?` is marked `STT_FUNC` (`isFunc = true`). -/
public theorem toElf64Input_syms_func (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) :
    ∀ s ∈ (toElf64Input lm exportSyms?).syms, s.isDefined = true → s.isFunc = true := by
  intro s hs hdef
  dsimp only [toElf64Input, mkElf64Input] at hs
  rcases List.mem_append.mp hs with hMem | hMem
  · clear hdef; dsimp only [collectDefinedSyms] at hMem
    suffices hAux : ∀ (isH : String → Bool) (ls : List LoweredLabel),
        s ∈ computeDefinedSymsAux lm.codeEnd isH ls → s.isFunc = true from
      hAux _ _ hMem
    intro isH ls hM
    induction ls with
    | nil => cases hM
    | cons lbl rest ih =>
      simp only [computeDefinedSymsAux, List.mem_cons] at hM
      rcases hM with rfl | hR; · rfl
      · exact ih hR
  · exfalso
    suffices hAux : ∀ (seen : Std.HashSet String) (acc : List ElfSymDef)
        (rs : List ElfReloc), (∀ a ∈ acc, a.isDefined = false) →
        s ∈ collectExternSymsAux seen acc rs → s.isDefined = false by
      have hf := hAux _ _ _ (fun _ h0 => by cases h0) hMem
      rw [hdef] at hf; cases hf
    intro seen acc rs hacc hM
    induction rs generalizing seen acc with
    | nil => exact hacc s (List.mem_reverse.mp hM)
    | cons r rest ih =>
      simp only [collectExternSymsAux] at hM
      split at hM
      · exact ih seen acc hacc hM
      · exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM

end LeanQbe.T.Arm64.Asm
