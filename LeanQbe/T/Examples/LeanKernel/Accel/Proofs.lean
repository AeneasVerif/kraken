/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Native.NatBytes

/-!
# Soundness, Codec Roundtrip, Total SFI Safety, & Equivalence Proofs (`Accel/Proofs`)

Core `<= std3` theorem suite for Shared Front Door `S0`:
1. **`SizedBytes` & `LeanQbe.T.Native.NatBytes` Bridge**:
   - `sizedBytesLen?_eq_some_iff`, `sizedBytesLen?_iff_native`,
     `encodeBytesNat_eq_native`, `decodeBytesNat?_eq_native`,
     `sizedBytesLen?_encodeBytesNat`, `decodeBytesNat?_encodeBytesNat`.
2. **`LQB0` Binary Wire Codec Roundtrip**:
   - `EncodableInstr`, `EncodableFn`, `EncodableMod`, and `decodeMod0_encodeMod0`.
3. **Unconditional Total SFI Safety (`sfiWrap_total_safe`)**:
   - `trapMod0_ok`, `sfiWrap_total_safe : ∀ p, ModuleOk (sfiWrap p)`,
     `sfiWrap_idempotent : ∀ p, sfiWrap (sfiWrap p) = sfiWrap p`.
4. **Exact Semantic Equivalence of `sfiWrap`**:
   - `sfiWrap_preserves_ok`, `sfiWrap_reflects_ok`, `sfiWrap_wp_iff`,
     `sfiWrap_preserves_ok_lqb0`, `sfiWrap_evalFuelFree_eq`.
5. **Unchecked Native Execution Memory & Call-Depth Safety**:
   - `initState_guardInv`, `guardInv_step_safe`,
     `moduleOk_execUnchecked_eq_safe`, `sfiWrap_execUnchecked_eq_safe`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

open LeanQbe.T.Native

/-! ## 0. Small Decidable Arithmetic & List Indexing Helpers -/

section BasicHelpers

private theorem ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

private theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

private theorem natShiftRight_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private theorem natShiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private theorem inBounds_iff (memLen addr width : Nat) :
    inBounds memLen addr width = true ↔ addr + width ≤ memLen := by
  unfold inBounds
  simp only [Bool.and_eq_true, ble_iff]
  omega

private theorem setNat_length (xs : List Nat) (i v : Nat) :
    (setNat xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setNat, ih]

private theorem sliceRegs_length (regs : List Nat) (start k : Nat) :
    (sliceRegs regs start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp [sliceRegs, ih]

private theorem getFn?_map (f : FlatFn0 → FlatFn0) (fns : List FlatFn0) (i : Nat) :
    getFn? (fns.map f) i = (getFn? fns i).map f := by
  induction fns generalizing i with
  | nil => rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

private theorem getInstr?_some_lt {code : List Instr0} {i : Nat} {ins : Instr0}
    (h : getInstr? code i = some ins) : i < code.length := by
  induction code generalizing i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero => simp
    | succ k => simp only [List.length_cons]; have := ih h; omega

private theorem getInstr?_lt_some {code : List Instr0} {i : Nat} (h : i < code.length) :
    ∃ ins, getInstr? code i = some ins := by
  induction code generalizing i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem getInstr?_append_left {xs ys : List Instr0} {i : Nat} (h : i < xs.length) :
    getInstr? (xs ++ ys) i = getInstr? xs i := by
  induction xs generalizing i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem getInstr?_append_right (xs ys : List Instr0) (i : Nat) :
    getInstr? (xs ++ ys) (xs.length + i) = getInstr? ys i := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, getInstr?]
    exact ih

private theorem fnsRegsOk_getFn {fns : List FlatFn0} (h : fnsRegsOk fns = true)
    {i : Nat} {fn : FlatFn0} (hf : getFn? fns i = some fn) :
    fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  induction fns generalizing i with
  | nil => cases hf
  | cons f rest ih =>
    simp only [fnsRegsOk, Bool.and_eq_true, ble_iff] at h
    cases i with
    | zero => cases hf; exact ⟨h.1.1, h.1.2⟩
    | succ k => exact ih h.2 hf

end BasicHelpers

/-! ## 1. Pure-`Nat` `SizedBytes` Codec & `LeanQbe.T.Native.NatBytes` Bridge -/

public section

private theorem sizedBytesLenAux_lt (n acc k : Nat) :
    sizedBytesLenAux n acc k < acc + 2 ^ k := by
  induction k generalizing acc with
  | zero => simp [sizedBytesLenAux]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [sizedBytesLenAux]
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      omega
    | succ m =>
      simp only [sizedBytesLenAux]
      have hstep : Nat.shiftLeft 1 k = 2 ^ k := by rw [natShiftLeft_eq, Nat.one_mul]
      rw [hstep]
      cases hc : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) with
      | true =>
        simp only [↓reduceIte]
        have h := ih (acc + 2 ^ k)
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h := ih acc
        rw [Nat.pow_succ, Nat.mul_two]
        omega

private theorem shiftRight_ge_one_iff {n L : Nat} (hval : Nat.shiftRight n (8 * L) = 1) (m : Nat) :
    1 ≤ Nat.shiftRight n (8 * m) ↔ m ≤ L := by
  rw [natShiftRight_eq] at hval ⊢
  have hpowL : 0 < 2 ^ (8 * L) := Nat.two_pow_pos _
  have hpowM : 0 < 2 ^ (8 * m) := Nat.two_pow_pos _
  have hlo : 2 ^ (8 * L) ≤ n := by
    have := (Nat.le_div_iff_mul_le hpowL).mp (Nat.le_of_eq hval.symm)
    omega
  have hhi : n < 2 ^ (8 * L + 1) := by
    have hlt2 : n / 2 ^ (8 * L) < 2 := by omega
    have := (Nat.div_lt_iff_lt_mul hpowL).mp hlt2
    rw [Nat.pow_succ]
    omega
  constructor
  · intro hge
    by_cases hle : m ≤ L
    · exact hle
    · have hlt : L < m := Nat.lt_of_not_ge hle
      have hexp : 8 * L + 1 ≤ 8 * m := by omega
      have hpowLe : 2 ^ (8 * L + 1) ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by decide) hexp
      have hzero : n / 2 ^ (8 * m) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi hpowLe)
      omega
  · intro hle
    have hpowLe : 2 ^ (8 * m) ≤ 2 ^ (8 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgeN : 1 * 2 ^ (8 * m) ≤ n := by omega
    exact (Nat.le_div_iff_mul_le hpowM).mpr hgeN

private theorem sizedBytesLenAux_eq (n L k acc : Nat)
    (hval : Nat.shiftRight n (8 * L) = 1) (hlo : acc ≤ L) (hhi : L < acc + 2 ^ k) :
    sizedBytesLenAux n acc k = L := by
  have hnpos : 0 < n := by
    rw [natShiftRight_eq] at hval
    cases n with
    | zero => simp at hval
    | succ _ => exact Nat.zero_lt_succ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  induction k generalizing acc with
  | zero =>
    simp only [sizedBytesLenAux]
    omega
  | succ k ih =>
    simp only [sizedBytesLenAux]
    have hstep : Nat.shiftLeft 1 k = 2 ^ k := by rw [natShiftLeft_eq, Nat.one_mul]
    rw [hstep]
    rw [Nat.pow_succ, Nat.mul_two] at hhi
    by_cases hcmp : acc + 2 ^ k ≤ L
    · have hble : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) = true :=
        (ble_iff _ _).mpr ((shiftRight_ge_one_iff hval _).mpr hcmp)
      rw [hble]
      exact ih (acc + 2 ^ k) hcmp (by omega)
    · have hble : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) = false := by
        cases hc : Nat.ble 1 (Nat.shiftRight (m + 1) (8 * (acc + 2 ^ k))) with
        | false => rfl
        | true =>
          exact absurd ((shiftRight_ge_one_iff hval _).mp ((ble_iff _ _).mp hc)) hcmp
      rw [hble]
      exact ih acc hlo (by omega)

/-- Exact characterization of `sizedBytesLen?`: length `L < 2^28` with sentinel at bit `8 * L`. -/
theorem sizedBytesLen?_eq_some_iff {n L : Nat} :
    sizedBytesLen? n = some L ↔ L < 2 ^ 28 ∧ Nat.shiftRight n (8 * L) = 1 := by
  unfold sizedBytesLen?
  dsimp only
  constructor
  · intro h
    cases hc : Nat.beq (Nat.shiftRight n (8 * sizedBytesLenAux n 0 28)) 1 with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases h
      have hlt := sizedBytesLenAux_lt n 0 28
      rw [Nat.zero_add] at hlt
      exact ⟨hlt, (beq_iff _ _).mp hc⟩
  · rintro ⟨hlt, hval⟩
    have haux : sizedBytesLenAux n 0 28 = L :=
      sizedBytesLenAux_eq n L 28 0 hval (Nat.zero_le L) (by omega)
    rw [haux, hval]
    rfl

/-- Exact bridge between pure-`Nat` `sizedBytesLen?` and `LeanQbe.T.Native.NatBytes`. -/
theorem sizedBytesLen?_iff_native {n L : Nat} :
    sizedBytesLen? n = some L ↔
      L < 2 ^ 28 ∧ LeanQbe.T.Native.IsEncodedBytes n ∧ LeanQbe.T.Native.byteLen n = L := by
  rw [sizedBytesLen?_eq_some_iff, LeanQbe.T.Native.isEncodedBytes_and_byteLen_iff_shiftRight]
  rfl

private theorem littleEndianNat_lt (bs : List Nat) :
    littleEndianNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [littleEndianNat]
  | cons b rest ih =>
    simp only [littleEndianNat, List.length_cons]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hb : b % 256 < 256 := Nat.mod_lt b (by decide)
    omega

theorem sizedBytesLen?_encodeBytesNat {bs : List Nat} (hlen : bs.length < 2 ^ 28) :
    sizedBytesLen? (encodeBytesNat bs) = some bs.length := by
  rw [sizedBytesLen?_eq_some_iff]
  refine ⟨hlen, ?_⟩
  unfold encodeBytesNat
  rw [natShiftLeft_eq, Nat.one_mul, natShiftRight_eq]
  have hlt := littleEndianNat_lt bs
  rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]

private theorem decodeBytesNatAux_add_pow (m c k : Nat) :
    decodeBytesNatAux (m + 2 ^ (8 * k) * c) k = decodeBytesNatAux m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [decodeBytesNatAux]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide)]
    rw [ih]

private theorem decodeBytesNatAux_littleEndianNat (bs : List Nat)
    (hbytes : ∀ b ∈ bs, b < 256) :
    decodeBytesNatAux (littleEndianNat bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b < 256 := hbytes b List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 256 := fun x hx => hbytes x (List.mem_cons_of_mem _ hx)
    simp only [littleEndianNat, List.length_cons, decodeBytesNatAux, Nat.mod_eq_of_lt hb]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [ih hrest]

theorem decodeBytesNat?_encodeBytesNat {bs : List Nat}
    (hbytes : ∀ b ∈ bs, b < 256) (hlen : bs.length < 2 ^ 28) :
    decodeBytesNat? (encodeBytesNat bs) = some bs := by
  unfold decodeBytesNat?
  rw [sizedBytesLen?_encodeBytesNat hlen]
  dsimp only
  congr 1
  unfold encodeBytesNat
  rw [natShiftLeft_eq, Nat.one_mul]
  have h1 : littleEndianNat bs + 2 ^ (8 * bs.length) =
      littleEndianNat bs + 2 ^ (8 * bs.length) * 1 := by omega
  rw [h1, decodeBytesNatAux_add_pow, decodeBytesNatAux_littleEndianNat bs hbytes]

private theorem littleEndianNat_map_u8 (bs : List UInt8) :
    littleEndianNat (bs.map UInt8.toNat) = LeanQbe.T.Native.littleEndian bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, littleEndianNat, LeanQbe.T.Native.littleEndian, ih]
    have hb : b.toNat < 256 := b.toFin.isLt
    rw [Nat.mod_eq_of_lt hb]

/-- Exact bit-for-bit equality between `encodeBytesNat` and `LeanQbe.T.Native.encodeBytes`. -/
theorem encodeBytesNat_eq_native (bs : List UInt8) :
    encodeBytesNat (bs.map UInt8.toNat) = LeanQbe.T.Native.encodeBytes bs := by
  unfold encodeBytesNat LeanQbe.T.Native.encodeBytes
  rw [littleEndianNat_map_u8, List.length_map, natShiftLeft_eq, Nat.one_mul]

private theorem decodeBytesNatAux_eq_map_native (n k : Nat) :
    decodeBytesNatAux n k = (LeanQbe.T.Native.decodeBytesAux n k).map UInt8.toNat := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [decodeBytesNatAux, LeanQbe.T.Native.decodeBytesAux, List.map_cons, ih]
    congr 1
    change n % 256 = (n % 256) % 256
    exact (Nat.mod_mod n 256).symm

/-- Exact bit-for-bit equality between `decodeBytesNat?` and `LeanQbe.T.Native.decodeBytes`. -/
theorem decodeBytesNat?_eq_native {n L : Nat} (h : sizedBytesLen? n = some L) :
    decodeBytesNat? n = some ((LeanQbe.T.Native.decodeBytes n).map UInt8.toNat) := by
  have hnat := (sizedBytesLen?_iff_native.mp h).2.2
  unfold decodeBytesNat? LeanQbe.T.Native.decodeBytes
  rw [h, hnat]
  dsimp only
  rw [decodeBytesNatAux_eq_map_native]

end

/-! ## 2. `LQB0` Binary Wire Codec Roundtrip (`decodeMod0_encodeMod0`) -/

@[expose] public section

def EncodableInstr (ins : Instr0) : Prop :=
  ins.op < 256 ∧ ins.dst < 256 ∧ ins.src1 < 256 ∧ ins.src2 < 256 ∧ ins.imm < u32Mod

def EncodableFn (fn : FlatFn0) : Prop :=
  fn.numArgs < 256 ∧ fn.numRegs < 256 ∧ fn.code.length < u32Mod ∧
  ∀ ins, ins ∈ fn.code → EncodableInstr ins

def EncodableMod (m : FlatMod0) : Prop :=
  m.outLen < u32Mod ∧ m.maxDepth < u32Mod ∧ m.fns.length < u32Mod ∧
  (∀ fn, fn ∈ m.fns → EncodableFn fn) ∧
  (encodeMod0Words m).length * 8 < 2 ^ 28

end

public section

private theorem pow2_64_succ (k : Nat) : 2 ^ (64 * (k + 1)) = u64Mod * 2 ^ (64 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

private theorem littleEndianWords_lt (ws : List Nat) :
    littleEndianWords ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => simp [littleEndianWords]
  | cons w rest ih =>
    simp only [littleEndianWords, List.length_cons, pow2_64_succ]
    have hw : w % u64Mod < u64Mod := Nat.mod_lt w (by decide)
    have hmul : u64Mod * littleEndianWords rest + u64Mod ≤ u64Mod * 2 ^ (64 * rest.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left u64Mod ih
    omega

private theorem littleEndianWords_append (xs ys : List Nat) :
    littleEndianWords (xs ++ ys) =
      littleEndianWords xs + 2 ^ (64 * xs.length) * littleEndianWords ys := by
  induction xs with
  | nil => simp [littleEndianWords]
  | cons w rest ih =>
    simp only [List.cons_append, littleEndianWords, List.length_cons, pow2_64_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem readWord64_encodeWords (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    readWord64 (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)) i =
      (ws[i]'hi) % u64Mod := by
  unfold readWord64
  rw [natShiftLeft_eq, Nat.one_mul, natShiftRight_eq]
  have hsplit : ws = ws.take i ++ (ws[i]'hi :: ws.drop (i + 1)) := by
    have h1 := (List.take_append_drop i ws).symm
    have h2 : ws.drop i = (ws[i]'hi) :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1
  have htakeLen : (ws.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpowEq : 2 ^ (64 * ws.length) =
      2 ^ (64 * i) * (u64Mod * 2 ^ (64 * (ws.length - (i + 1)))) := by
    have hexp : 64 * ws.length = 64 * i + (64 + 64 * (ws.length - (i + 1))) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_add]
  have hle : littleEndianWords ws =
      littleEndianWords (ws.take i) +
      2 ^ (64 * i) * ((ws[i]'hi % u64Mod) + u64Mod * littleEndianWords (ws.drop (i + 1))) := by
    conv => lhs; rw [hsplit]
    rw [littleEndianWords_append, htakeLen]
    rfl
  have hpreLt : littleEndianWords (ws.take i) < 2 ^ (64 * i) := by
    have := littleEndianWords_lt (ws.take i)
    rwa [htakeLen] at this
  rw [hle, hpowEq]
  have hcomb :
      littleEndianWords (ws.take i) +
        2 ^ (64 * i) * (ws[i] % u64Mod + u64Mod * littleEndianWords (ws.drop (i + 1))) +
        2 ^ (64 * i) * (u64Mod * 2 ^ (64 * (ws.length - (i + 1)))) =
      littleEndianWords (ws.take i) +
        2 ^ (64 * i) * (ws[i] % u64Mod +
          u64Mod * (littleEndianWords (ws.drop (i + 1)) + 2 ^ (64 * (ws.length - (i + 1))))) := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_assoc, ← Nat.mul_add]
  rw [hcomb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpreLt, Nat.zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem encodeInstr0_lt (ins : Instr0) : encodeInstr0 ins < u64Mod := by
  unfold encodeInstr0
  dsimp only [u64Mod, u32Mod]
  have h0 := Nat.mod_lt ins.op (by decide : 0 < 256)
  have h1 := Nat.mod_lt ins.dst (by decide : 0 < 256)
  have h2 := Nat.mod_lt ins.src1 (by decide : 0 < 256)
  have h3 := Nat.mod_lt ins.src2 (by decide : 0 < 256)
  have h4 := Nat.mod_lt ins.imm (by decide : 0 < 4294967296)
  omega

private theorem decodeInstr0_encodeInstr0 {ins : Instr0} (h : EncodableInstr ins) :
    decodeInstr0 (encodeInstr0 ins) = ins := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  dsimp only [u32Mod] at h4
  dsimp only at h0 h1 h2 h3 h4
  simp only [decodeInstr0, encodeInstr0, natShiftRight_eq, u32Mod,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.reducePow]
  congr 1 <;> omega

private theorem decodeInstrs_encode (ws : List Nat) (off : Nat) (code : List Instr0)
    (hsub : ∀ j (hj : j < code.length),
      ∃ hlt : off + j < ws.length, ws[off + j]'hlt = encodeInstr0 (code[j]'hj))
    (henc : ∀ ins ∈ code, EncodableInstr ins) :
    decodeInstrs (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)) off code.length =
      code := by
  induction code generalizing off with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.length_cons, decodeInstrs]
    have ⟨hlt0, hw0⟩ := hsub 0 (Nat.zero_lt_succ _)
    have h0 : off < ws.length := by omega
    have hw0' : ws[off]'h0 = encodeInstr0 ins := by simpa using hw0
    have hread : readWord64 (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)) off =
        encodeInstr0 ins := by
      rw [readWord64_encodeWords ws off h0, hw0', Nat.mod_eq_of_lt (encodeInstr0_lt ins)]
    rw [hread, decodeInstr0_encodeInstr0 (henc ins List.mem_cons_self)]
    congr 1
    apply ih (off + 1)
    · intro j hj
      have ⟨hltj, hwj⟩ := hsub (j + 1) (Nat.succ_lt_succ hj)
      refine ⟨by omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hwj
    · intro x hx; exact henc x (List.mem_cons_of_mem _ hx)

private theorem decodeFns_encode (ws : List Nat) (off : Nat) (fns : List FlatFn0)
    (hpre : ws.drop off = encodeFnsWords fns)
    (henc : ∀ fn ∈ fns, EncodableFn fn) :
    decodeFns (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)) off ws.length fns.length =
      some (fns, off + (encodeFnsWords fns).length) := by
  induction fns generalizing off with
  | nil => simp [decodeFns, encodeFnsWords]
  | cons fn rest ih =>
    have hfnEnc := henc fn List.mem_cons_self
    rcases hfnEnc with ⟨hArgs, hRegs, hCodeLen, hInsEnc⟩
    dsimp only [u32Mod] at hCodeLen
    have hrestEnc : ∀ f ∈ rest, EncodableFn f := fun f hf => henc f (List.mem_cons_of_mem _ hf)
    have hlenDrop : (ws.drop off).length = (encodeFnsWords (fn :: rest)).length :=
      congrArg List.length hpre
    rw [List.length_drop] at hlenDrop
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map] at hlenDrop
    have hoffLt : off < ws.length := by omega
    have hble1 : Nat.ble (off + 1) ws.length = true := (ble_iff _ _).mpr (by omega)
    have hhdrIdx : ws[off]'hoffLt =
        (fn.numArgs % 256) + 256 * (fn.numRegs % 256) + u32Mod * (fn.code.length % u32Mod) := by
      have h0 := congrArg (fun l => l[0]?) hpre
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hoffLt,
        encodeFnsWords, encodeFn0Words, List.cons_append, List.getElem?_cons_zero] at h0
      exact Option.some.inj h0
    have hhdrLt : ws[off]'hoffLt < u64Mod := by
      rw [hhdrIdx]
      dsimp only [u64Mod, u32Mod]
      have ha := Nat.mod_lt fn.numArgs (by decide : 0 < 256)
      have hr := Nat.mod_lt fn.numRegs (by decide : 0 < 256)
      have hc := Nat.mod_lt fn.code.length (by decide : 0 < 4294967296)
      omega
    have hreadHdr : readWord64 (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)) off =
        fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length := by
      rw [readWord64_encodeWords ws off hoffLt, Nat.mod_eq_of_lt hhdrLt, hhdrIdx]
      dsimp only [u32Mod]
      rw [Nat.mod_eq_of_lt hArgs, Nat.mod_eq_of_lt hRegs, Nat.mod_eq_of_lt hCodeLen]
    simp only [List.length_cons, decodeFns, hble1, ↓reduceIte, hreadHdr, natShiftRight_eq, u32Mod]
    have hNA : (fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length) % 256 =
        fn.numArgs := by omega
    have hNR : (fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length) / 2 ^ 8 % 256 =
        fn.numRegs := by omega
    have hResv : (fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length) / 2 ^ 16 % 65536 =
        0 := by omega
    have hCL : (fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length) / 2 ^ 32 %
        4294967296 = fn.code.length := by omega
    rw [hNA, hNR, hResv, hCL]
    have hcond : (Nat.beq 0 0 && Nat.ble fn.code.length (ws.length - (off + 1))) = true := by
      simp only [Bool.and_eq_true, beq_iff, ble_iff]
      exact ⟨trivial, by omega⟩
    simp only [hcond, ↓reduceIte]
    have hcode : decodeInstrs (littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length))
        (off + 1) fn.code.length = fn.code := by
      apply decodeInstrs_encode ws (off + 1) fn.code
      · intro j hj
        refine ⟨by omega, ?_⟩
        have hg := congrArg (fun l => l[j + 1]?) hpre
        rw [List.getElem?_drop] at hg
        simp only [encodeFnsWords, encodeFn0Words, List.cons_append,
          List.getElem?_cons_succ] at hg
        rw [List.getElem?_append_left (by simp [hj])] at hg
        have hidx : off + (j + 1) = off + 1 + j := by omega
        rw [hidx] at hg
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
          List.getElem?_eq_getElem hj] at hg
        exact Option.some.inj hg
      · exact hInsEnc
    rw [hcode]
    have hdropRest : ws.drop (off + 1 + fn.code.length) = encodeFnsWords rest := by
      have hd := congrArg (fun l => l.drop (fn.code.length + 1)) hpre
      rw [List.drop_drop] at hd
      simp only [encodeFnsWords, encodeFn0Words, List.cons_append, List.drop_succ_cons] at hd
      simp at hd
      have hidx : off + (fn.code.length + 1) = off + 1 + fn.code.length := by omega
      rw [← hidx]
      exact hd
    rw [ih (off + 1 + fn.code.length) hdropRest hrestEnc]
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]
    exact congrArg some (Prod.ext (congrArg (· :: rest) (by cases fn; rfl)) (by omega))

/-- Exact roundtrip theorem for the 64-bit word-aligned `LQB0` binary codec. -/
theorem decodeMod0_encodeMod0 {m : FlatMod0} (h : EncodableMod m) :
    decodeMod0 (encodeMod0 m) = some m := by
  rcases h with ⟨hOut, hDepth, hFnsLen, hFnsEnc, hBytesLt⟩
  dsimp only [u32Mod] at hOut hDepth hFnsLen
  let ws := encodeMod0Words m
  have hprog : encodeMod0 m = littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length) := rfl
  have hlen : sizedBytesLen? (encodeMod0 m) = some (ws.length * 8) := by
    rw [sizedBytesLen?_eq_some_iff]
    refine ⟨hBytesLt, ?_⟩
    rw [hprog, natShiftLeft_eq, Nat.one_mul, natShiftRight_eq]
    have h64 : 8 * (ws.length * 8) = 64 * ws.length := by omega
    rw [h64, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (littleEndianWords_lt ws)]
  unfold decodeMod0
  rw [hlen]
  dsimp only
  have hmod8 : Nat.beq (ws.length * 8 % 8) 0 = true := by
    rw [beq_iff]; exact Nat.mul_mod_left ws.length 8
  have hdiv8 : ws.length * 8 / 8 = ws.length := Nat.mul_div_left ws.length (by decide)
  have hwsLen : 2 ≤ ws.length := by simp [ws, encodeMod0Words]
  have hble2 : Nat.ble 2 ws.length = true := (ble_iff _ _).mpr hwsLen
  simp only [hmod8, ↓reduceIte, hdiv8, hble2]
  have hw0 : readWord64 (encodeMod0 m) 0 = lqb0Magic + 4294967296 * m.fns.length := by
    rw [hprog, readWord64_encodeWords ws 0 (by omega)]
    have h0 : ws[0]'(by omega) = lqb0Magic + u32Mod * (m.fns.length % u32Mod) := rfl
    rw [h0]
    dsimp only [u64Mod, u32Mod, lqb0Magic]
    rw [Nat.mod_eq_of_lt hFnsLen, Nat.mod_eq_of_lt (by omega)]
  have hw1 : readWord64 (encodeMod0 m) 1 = m.outLen + 4294967296 * m.maxDepth := by
    rw [hprog, readWord64_encodeWords ws 1 (by omega)]
    have h1 : ws[1]'(by omega) = (m.outLen % u32Mod) + u32Mod * (m.maxDepth % u32Mod) := rfl
    rw [h1]
    dsimp only [u64Mod, u32Mod]
    rw [Nat.mod_eq_of_lt hOut, Nat.mod_eq_of_lt hDepth, Nat.mod_eq_of_lt (by omega)]
  rw [hw0, hw1]
  simp only [natShiftRight_eq, u32Mod]
  have hMag : (lqb0Magic + 4294967296 * m.fns.length) % 4294967296 = lqb0Magic := by
    dsimp only [lqb0Magic]; omega
  have hNF : (lqb0Magic + 4294967296 * m.fns.length) / 2 ^ 32 % 4294967296 = m.fns.length := by
    dsimp only [lqb0Magic]; omega
  have hOL : (m.outLen + 4294967296 * m.maxDepth) % 4294967296 = m.outLen := by omega
  have hMD : (m.outLen + 4294967296 * m.maxDepth) / 2 ^ 32 % 4294967296 = m.maxDepth := by omega
  rw [hMag, hNF, hOL, hMD]
  have hMagEq : Nat.beq lqb0Magic lqb0Magic = true := (beq_iff _ _).mpr rfl
  simp only [hMagEq, ↓reduceIte]
  have hdrop2 : ws.drop 2 = encodeFnsWords m.fns := rfl
  rw [hprog, decodeFns_encode ws 2 m.fns hdrop2 hFnsEnc]
  have hend : 2 + (encodeFnsWords m.fns).length = ws.length := by
    simp [ws, encodeMod0Words]; omega
  simp [hend]

end

/-! ## 3. Unconditional Total SFI Safety (`sfiWrap_total_safe`, `sfiWrap_idempotent`) -/

section SfiWrapSafety

private def emitTotalLen (fns : List FlatFn0) (fn : FlatFn0) : List Instr0 → Nat
  | [] => 0
  | ins :: rest => emitLen fns fn ins + emitTotalLen fns fn rest

private theorem emitInstr_length (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : (emitInstr fns fn pm ins).length = emitLen fns fn ins := by
  unfold emitInstr emitLen
  cases hv : instrValidRaw fns fn ins with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, isGuardedOp]
    cases opKind ins.op <;> rfl

private theorem wrapCodeAux_length (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) :
    (wrapCodeAux fns fn pm code).length = emitTotalLen fns fn code + 1 := by
  induction code with
  | nil => rfl
  | cons ins rest ih =>
    simp only [wrapCodeAux, emitTotalLen, List.length_append, emitInstr_length, ih]
    omega

private theorem getInstr?_wrapCodeAux_last (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) :
    getInstr? (wrapCodeAux fns fn pm code) (emitTotalLen fns fn code) = some mkTrap := by
  induction code with
  | nil => rfl
  | cons ins rest ih =>
    simp only [wrapCodeAux, emitTotalLen]
    rw [← emitInstr_length fns fn pm ins, getInstr?_append_right]
    exact ih

private theorem buildPcMapAux_shift (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat)
    (code : List Instr0) (i : Nat) (hi : i ≤ code.length) :
    nthNat (buildPcMapAux fns fn acc code) i = acc + nthNat (buildPcMapAux fns fn 0 code) i := by
  induction code generalizing acc i with
  | nil =>
    cases i with
    | zero => simp [buildPcMapAux, nthNat]
    | succ k => simp at hi
  | cons ins rest ih =>
    cases i with
    | zero => simp [buildPcMapAux, nthNat]
    | succ k =>
      simp only [buildPcMapAux, nthNat]
      rw [ih (acc + emitLen fns fn ins) k (Nat.le_of_succ_le_succ hi)]
      rw [ih (0 + emitLen fns fn ins) k (Nat.le_of_succ_le_succ hi)]
      omega

private theorem pcMap_end (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat) (code : List Instr0) :
    nthNat (buildPcMapAux fns fn acc code) code.length = acc + emitTotalLen fns fn code := by
  induction code generalizing acc with
  | nil => simp [buildPcMapAux, nthNat, emitTotalLen]
  | cons ins rest ih =>
    simp only [List.length_cons, buildPcMapAux, nthNat, emitTotalLen]
    rw [ih (acc + emitLen fns fn ins)]
    omega

private theorem pcMap_step (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat) (code : List Instr0)
    {i : Nat} {ins : Instr0} (h : getInstr? code i = some ins) :
    nthNat (buildPcMapAux fns fn acc code) (i + 1) =
      nthNat (buildPcMapAux fns fn acc code) i + emitLen fns fn ins := by
  induction code generalizing acc i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero =>
      cases h
      cases rest <;> simp [buildPcMapAux, nthNat]
    | succ k =>
      simp only [buildPcMapAux, nthNat]
      exact ih (acc + emitLen fns fn x) h

private theorem getInstr?_wrapCodeAux_at_pcMap (fns : List FlatFn0) (fn : FlatFn0)
    (pm : List Nat) (code : List Instr0) {i : Nat} {ins : Instr0}
    (h : getInstr? code i = some ins) :
    ∀ k, k < (emitInstr fns fn pm ins).length →
      getInstr? (wrapCodeAux fns fn pm code) (nthNat (buildPcMapAux fns fn 0 code) i + k) =
        getInstr? (emitInstr fns fn pm ins) k := by
  induction code generalizing i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero =>
      cases h
      intro k hk
      simp only [buildPcMapAux, nthNat, Nat.zero_add, wrapCodeAux]
      exact getInstr?_append_left hk
    | succ j =>
      intro k hk
      have hjLt : j < rest.length := getInstr?_some_lt h
      have hshift := buildPcMapAux_shift fns fn (emitLen fns fn x) rest j (Nat.le_of_lt hjLt)
      simp only [buildPcMapAux, nthNat, wrapCodeAux, Nat.zero_add]
      rw [hshift, Nat.add_assoc, ← emitInstr_length fns fn pm x, getInstr?_append_right]
      exact ih h k hk

private theorem emitInstr_head_not_guarded (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) :
    ∃ hd, getInstr? (emitInstr fns fn pm ins) 0 = some hd ∧ isGuardedOp hd.op = false := by
  unfold emitInstr
  cases hv : instrValidRaw fns fn ins with
  | false => exact ⟨mkTrap, rfl, rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hk : opKind ins.op with
    | load | store => exact ⟨mkSfiCheckMem ins.src1 (memOpWidth ins.op), rfl, rfl⟩
    | call => exact ⟨mkSfiCheckDepth, rfl, rfl⟩
    | jmp | jnz =>
      exact ⟨{ ins with imm := nthNat pm ins.imm }, rfl, by simp [isGuardedOp, hk]⟩
    | constLo | constHi | mov | binOp | ret | checkMem | checkDepth | trap | bad =>
      exact ⟨ins, rfl, by simp [isGuardedOp, hk]⟩

private theorem getInstr?_wrapFn_pcMap_not_guarded (fns : List FlatFn0) (fn : FlatFn0)
    {t : Nat} (ht : t < fn.code.length) :
    ∃ tgt, getInstr? (wrapFn fns fn).code (nthNat (pcMap fns fn) t) = some tgt ∧
      isGuardedOp tgt.op = false := by
  obtain ⟨ins, hins⟩ := getInstr?_lt_some ht
  obtain ⟨hd, hhd, hng⟩ := emitInstr_head_not_guarded fns fn (pcMap fns fn) ins
  have hpos : 0 < (emitInstr fns fn (pcMap fns fn) ins).length := by
    rw [emitInstr_length]; unfold emitLen; split <;> omega
  have hget := getInstr?_wrapCodeAux_at_pcMap fns fn (pcMap fns fn) fn.code hins 0 hpos
  simp only [Nat.add_zero] at hget
  exact ⟨hd, hget.trans hhd, hng⟩

private theorem headerOk_wrapMod0 {p : FlatMod0} (h : headerOk p = true) :
    headerOk (wrapMod0 p) = true := by
  have hregs : ∀ fns, fnsRegsOk fns = true → fnsRegsOk (fns.map (wrapFn p.fns)) = true := by
    intro fns hr
    induction fns with
    | nil => rfl
    | cons f rest ih =>
      simp only [fnsRegsOk, Bool.and_eq_true] at hr
      simp only [List.map_cons, fnsRegsOk, wrapFn, Bool.and_eq_true]
      exact ⟨hr.1, ih hr.2⟩
  cases hf : p.fns with
  | nil => simp [headerOk, hf] at h
  | cons fn0 rest =>
    simp only [headerOk, hf, Bool.and_eq_true] at h
    have hr := hregs (fn0 :: rest) h.2
    rw [hf, List.map_cons] at hr
    simp only [wrapMod0, headerOk, hf, List.map_cons, Bool.and_eq_true]
    exact ⟨by simpa [wrapFn] using h.1, hr⟩

private theorem wrapFn_numRegs (fns : List FlatFn0) (fn : FlatFn0) :
    (wrapFn fns fn).numRegs = fn.numRegs := rfl

private theorem wrapFn_numArgs (fns : List FlatFn0) (fn : FlatFn0) :
    (wrapFn fns fn).numArgs = fn.numArgs := rfl

private theorem opKind_opSfiCheckMem : opKind opSfiCheckMem = .checkMem := rfl

private theorem opKind_opSfiCheckDepth : opKind opSfiCheckDepth = .checkDepth := rfl

private theorem opKind_opTrap : opKind opTrap = .trap := rfl

private theorem opKind_mkSfiCheckDepth :
    opKind mkSfiCheckDepth.op = .checkDepth := rfl

private theorem opKind_mkTrap :
    opKind mkTrap.op = .trap := rfl

private theorem codeOkAux_wrapCodeAux (p : FlatMod0) (fn : FlatFn0) :
    ∀ (pre suf : List Instr0),
      (wrapFn p.fns fn).code = pre ++ wrapCodeAux p.fns fn (pcMap p.fns fn) suf →
      codeOkAux (p.fns.map (wrapFn p.fns)) (wrapFn p.fns fn) pre.length
        (wrapCodeAux p.fns fn (pcMap p.fns fn) suf) = true := by
  intro pre suf hEq
  induction suf generalizing pre with
  | nil => rfl
  | cons ins rest ih =>
    have hnext : (wrapFn p.fns fn).code =
        (pre ++ emitInstr p.fns fn (pcMap p.fns fn) ins) ++
          wrapCodeAux p.fns fn (pcMap p.fns fn) rest := by
      simpa [wrapCodeAux, List.append_assoc] using hEq
    have hih := ih (pre ++ emitInstr p.fns fn (pcMap p.fns fn) ins) hnext
    simp only [wrapCodeAux]
    cases hv : instrValidRaw p.fns fn ins with
    | false =>
      simp only [emitInstr, hv, Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append]
        at hnext hih ⊢
      have hlen1 : (pre ++ [mkTrap]).length = pre.length + 1 := by simp
      rw [hlen1] at hih
      simpa [codeOkAux, instrValidRaw, guardAtOk, jumpTargetOk, mkTrap, mkInstr0,
        opKind_opTrap] using hih
    | true =>
      cases hk : opKind ins.op with
      | load =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen2 : (pre ++ [mkSfiCheckMem ins.src1 (memOpWidth ins.op), ins]).length =
            pre.length + 2 := by simp
        rw [hlen2] at hih
        have hprev : getInstr? (wrapFn p.fns fn).code pre.length =
            some (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) := by
          rw [hnext, List.append_assoc, ← Nat.add_zero pre.length, getInstr?_append_right]; rfl
        have ⟨hd, hs1⟩ : Nat.ble (ins.dst + 1) fn.numRegs = true ∧
            Nat.ble (ins.src1 + 1) fn.numRegs = true := by
          simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
        simp [codeOkAux, instrValidRaw, guardAtOk, jumpTargetOk, opKind_opSfiCheckMem,
          mkSfiCheckMem, mkInstr0, hk, wrapFn_numRegs, hd, hs1, hprev, hih]
      | store =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen2 : (pre ++ [mkSfiCheckMem ins.src1 (memOpWidth ins.op), ins]).length =
            pre.length + 2 := by simp
        rw [hlen2] at hih
        have hprev : getInstr? (wrapFn p.fns fn).code pre.length =
            some (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) := by
          rw [hnext, List.append_assoc, ← Nat.add_zero pre.length, getInstr?_append_right]; rfl
        have ⟨hs1, hs2⟩ : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
            Nat.ble (ins.src2 + 1) fn.numRegs = true := by
          simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
        simp [codeOkAux, instrValidRaw, guardAtOk, jumpTargetOk, opKind_opSfiCheckMem,
          mkSfiCheckMem, mkInstr0, hk, wrapFn_numRegs, hs1, hs2, hprev, hih]
      | call =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen2 : (pre ++ [mkSfiCheckDepth, ins]).length = pre.length + 2 := by simp
        rw [hlen2] at hih
        have hprev : getInstr? (wrapFn p.fns fn).code pre.length = some mkSfiCheckDepth := by
          rw [hnext, List.append_assoc, ← Nat.add_zero pre.length, getInstr?_append_right]; rfl
        have hvalidG : instrValidRaw (p.fns.map (wrapFn p.fns)) (wrapFn p.fns fn)
            mkSfiCheckDepth = true := rfl
        have hvalidW : instrValidRaw (p.fns.map (wrapFn p.fns)) (wrapFn p.fns fn) ins = true := by
          unfold instrValidRaw at hv ⊢
          simp only [hk, wrapFn_numRegs, getFn?_map] at hv ⊢
          cases hd : Nat.ble (ins.dst + 1) fn.numRegs with
          | false => simp [hd] at hv
          | true =>
            simp only [hd, ↓reduceIte] at hv ⊢
            cases hc : getFn? p.fns ins.imm with
            | none => simp [hc] at hv
            | some c => simpa [hc, Option.map, wrapFn_numArgs] using hv
        simp [codeOkAux, guardAtOk, jumpTargetOk, opKind_mkSfiCheckDepth, hk, hvalidG, hvalidW,
          hprev, hih]
      | jmp =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen1 : (pre ++ [{ ins with imm := nthNat (pcMap p.fns fn) ins.imm }]).length =
            pre.length + 1 := by simp
        rw [hlen1] at hih
        have himmLt : ins.imm < fn.code.length :=
          (ble_iff _ _).mp (by simpa [instrValidRaw, hk] using hv)
        obtain ⟨tgt, htgt, hng⟩ := getInstr?_wrapFn_pcMap_not_guarded p.fns fn himmLt
        have hwLt : Nat.ble (nthNat (pcMap p.fns fn) ins.imm + 1) (wrapFn p.fns fn).code.length =
            true := (ble_iff _ _).mpr (getInstr?_some_lt htgt)
        simp [codeOkAux, instrValidRaw, guardAtOk, jumpTargetOk, hk, hwLt, htgt, hng, hih]
      | jnz =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen1 : (pre ++ [{ ins with imm := nthNat (pcMap p.fns fn) ins.imm }]).length =
            pre.length + 1 := by simp
        rw [hlen1] at hih
        have ⟨hs1, himmB⟩ : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
            Nat.ble (ins.imm + 1) fn.code.length = true := by
          simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
        obtain ⟨tgt, htgt, hng⟩ :=
          getInstr?_wrapFn_pcMap_not_guarded p.fns fn ((ble_iff _ _).mp himmB)
        have hwLt : Nat.ble (nthNat (pcMap p.fns fn) ins.imm + 1) (wrapFn p.fns fn).code.length =
            true := (ble_iff _ _).mpr (getInstr?_some_lt htgt)
        simp [codeOkAux, instrValidRaw, guardAtOk, jumpTargetOk, hk, wrapFn_numRegs, hs1, hwLt,
          htgt, hng, hih]
      | constLo | constHi | mov | binOp | ret | checkMem | checkDepth | trap =>
        simp only [emitInstr, hv, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append] at hnext hih ⊢
        have hlen1 : (pre ++ [ins]).length = pre.length + 1 := by simp
        rw [hlen1] at hih
        have hvalidW : instrValidRaw (p.fns.map (wrapFn p.fns)) (wrapFn p.fns fn) ins = true := by
          simp only [instrValidRaw, hk, wrapFn_numRegs] at hv ⊢ <;> exact hv
        simp [codeOkAux, guardAtOk, jumpTargetOk, hk, hvalidW, hih]
      | bad => simp [instrValidRaw, hk] at hv

private theorem fnOkBool_wrapFn (p : FlatMod0) (fn : FlatFn0) :
    fnOkBool (p.fns.map (wrapFn p.fns)) (wrapFn p.fns fn) = true := by
  unfold fnOkBool
  simp only [Bool.and_eq_true]
  have hlen : (wrapFn p.fns fn).code.length = emitTotalLen p.fns fn fn.code + 1 :=
    wrapCodeAux_length p.fns fn (pcMap p.fns fn) fn.code
  have hlast : getInstr? (wrapFn p.fns fn).code ((wrapFn p.fns fn).code.length - 1) =
      some mkTrap := by
    rw [hlen, Nat.add_sub_cancel]
    exact getInstr?_wrapCodeAux_last p.fns fn (pcMap p.fns fn) fn.code
  refine ⟨⟨(ble_iff _ _).mpr (by omega), ?_⟩, codeOkAux_wrapCodeAux p fn [] fn.code rfl⟩
  rw [hlast]; rfl

private theorem fnsOkBool_wrapMod0 (p : FlatMod0) (fns : List FlatFn0) :
    fnsOkBool (p.fns.map (wrapFn p.fns)) (fns.map (wrapFn p.fns)) = true := by
  induction fns with
  | nil => rfl
  | cons fn rest ih =>
    simp only [List.map_cons, fnsOkBool, Bool.and_eq_true]
    exact ⟨fnOkBool_wrapFn p fn, ih⟩

end SfiWrapSafety

public section

theorem trapMod0_ok : ModuleOk trapMod0 := rfl

/-- **Unconditional Total Safety (`sfiWrap_total_safe`)**:
for EVERY `FlatMod0` `p` (even malformed, untrusted, or invoked under an inconsistent local
context `(h : False)` or `sorry`), `sfiWrap p` satisfies `ModuleOk (sfiWrap p)`. -/
theorem sfiWrap_total_safe (p : FlatMod0) : ModuleOk (sfiWrap p) := by
  unfold ModuleOk sfiWrap
  cases hok : moduleOkBool p with
  | true => simp [hok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hhdr : headerOk p with
    | true =>
      simp only [↓reduceIte, moduleOkBool, Bool.and_eq_true]
      exact ⟨headerOk_wrapMod0 hhdr, fnsOkBool_wrapMod0 p p.fns⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact trapMod0_ok

/-- `sfiWrap` is strictly idempotent (`sfiWrap (sfiWrap p) = sfiWrap p`). -/
theorem sfiWrap_idempotent (p : FlatMod0) : sfiWrap (sfiWrap p) = sfiWrap p := by
  have h : ∀ q, moduleOkBool q = true → sfiWrap q = q := fun q hq => by simp [sfiWrap, hq]
  exact h (sfiWrap p) (sfiWrap_total_safe p)

end

/-! ## 4. Exact Semantic Equivalence of `sfiWrap` (`preserves_ok`, `reflects_ok`, `evalFuelFree`) -/

section SfiWrapEquiv

private def mapPc (fns : List FlatFn0) (fnIdx pc : Nat) : Nat :=
  match getFn? fns fnIdx with
  | some fn => nthNat (pcMap fns fn) pc
  | none => 0

private def mapFrame (fns : List FlatFn0) (fr : Frame) : Frame :=
  { fr with pc := mapPc fns fr.fnIdx fr.pc }

private def mapState (p : FlatMod0) (st : ExecState) : ExecState :=
  { st with pc := mapPc p.fns st.fnIdx st.pc, frames := st.frames.map (mapFrame p.fns) }

private def StatePcBound (p : FlatMod0) (st : ExecState) : Prop :=
  (∀ fn, getFn? p.fns st.fnIdx = some fn → st.pc ≤ fn.code.length) ∧
  (∀ fr, fr ∈ st.frames → ∀ fn, getFn? p.fns fr.fnIdx = some fn → fr.pc ≤ fn.code.length)

private theorem pcMap_zero (fns : List FlatFn0) (fn : FlatFn0) :
    nthNat (pcMap fns fn) 0 = 0 := by
  unfold pcMap
  cases fn.code <;> rfl

private theorem stepInstr_stuck_of_invalid (m : FlatMod0) (fn : FlatFn0) (st : ExecState)
    (ins : Instr0) (h : instrValidRaw m.fns fn ins = false) :
    stepInstr m fn st ins = .stuck := by
  unfold instrValidRaw at h
  unfold stepInstr
  cases hk : opKind ins.op with
  | constLo | constHi | mov | binOp | load | store | jmp | jnz | ret | checkMem =>
    simp only [hk] at h ⊢; simp [h]
  | call =>
    simp only [hk] at h ⊢
    cases hd : Nat.ble (ins.dst + 1) fn.numRegs with
    | false => rfl
    | true =>
      simp only [hd, ↓reduceIte] at h ⊢
      cases hc : getFn? m.fns ins.imm with
      | none => rfl
      | some c => simp only [hc] at h ⊢; simp [h]
  | checkDepth | trap => simp only [hk] at h; cases h
  | bad => rfl

private theorem step_wrapMod0_sim (p : FlatMod0) (st : ExecState) (hb : StatePcBound p st) :
    match stepMod0 p st with
    | .halt rc mem' => stepMod0 (wrapMod0 p) (mapState p st) = .halt rc mem'
    | .stuck => stepMod0 (wrapMod0 p) (mapState p st) = .stuck
    | .cont st' =>
      StatePcBound p st' ∧
      (stepMod0 (wrapMod0 p) (mapState p st) = .cont (mapState p st') ∨
       ∃ stMid, stepMod0 (wrapMod0 p) (mapState p st) = .cont stMid ∧
         stepMod0 (wrapMod0 p) stMid = .cont (mapState p st')) := by
  unfold stepMod0
  cases hfn : getFn? p.fns st.fnIdx with
  | none => simp [mapState, wrapMod0, getFn?_map, hfn]
  | some fn =>
    dsimp only
    have hpcLe : st.pc ≤ fn.code.length := hb.1 fn hfn
    have hfnW : getFn? (wrapMod0 p).fns st.fnIdx = some (wrapFn p.fns fn) := by
      simp [wrapMod0, getFn?_map, hfn]
    have hmapFn : (mapState p st).fnIdx = st.fnIdx := rfl
    have hmapPc : (mapState p st).pc = nthNat (pcMap p.fns fn) st.pc := by
      simp [mapState, mapPc, hfn]
    have hmapRegs : (mapState p st).regs = st.regs := rfl
    have hmapMem : (mapState p st).mem = st.mem := rfl
    have hmapDepth : (mapState p st).remDepth = st.remDepth := rfl
    cases hins : getInstr? fn.code st.pc with
    | none =>
      dsimp only
      have hpcEq : st.pc = fn.code.length := by
        cases Nat.lt_or_ge st.pc fn.code.length with
        | inl hlt => obtain ⟨x, hx⟩ := getInstr?_lt_some hlt; rw [hx] at hins; cases hins
        | inr hge => omega
      have hwlast : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
          some mkTrap := by
        rw [hpcEq, pcMap, pcMap_end, Nat.zero_add]
        exact getInstr?_wrapCodeAux_last p.fns fn (pcMap p.fns fn) fn.code
      simp [hmapFn, hfnW, hmapPc, hwlast, stepInstr, opKind_mkTrap]
    | some ins =>
      dsimp only
      have hpcLt : st.pc < fn.code.length := getInstr?_some_lt hins
      have hnextStep : nthNat (pcMap p.fns fn) (st.pc + 1) =
          nthNat (pcMap p.fns fn) st.pc + emitLen p.fns fn ins :=
        pcMap_step p.fns fn 0 fn.code hins
      have hchunk := getInstr?_wrapCodeAux_at_pcMap p.fns fn (pcMap p.fns fn) fn.code hins
      have hpcB1 : StatePcBound p { st with pc := st.pc + 1 } :=
        ⟨fun f hf => by dsimp only; rw [hfn] at hf; cases hf; omega, hb.2⟩
      cases hv : instrValidRaw p.fns fn ins with
      | false =>
        have hst := stepInstr_stuck_of_invalid p fn st ins hv
        have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
            some mkTrap := by
          have := hchunk 0 (by simp [emitInstr, hv])
          simpa [wrapFn, pcMap, emitInstr, hv, getInstr?] using this
        rw [hst]
        simp [hmapFn, hfnW, hmapPc, hw0, stepInstr, opKind_mkTrap]
      | true =>
        cases hk : opKind ins.op with
        | constLo | constHi | mov | binOp =>
          have hcond : instrValidRaw p.fns fn ins = true := hv
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some ins := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 1 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [instrValidRaw, hk] at hcond
          simp only [stepInstr, hk, hcond, ↓reduceIte]
          refine ⟨⟨fun f hf => by dsimp only; rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inl ?_⟩
          simp [hfnW, hw0, hk, hcond, mapState, mapPc, hfn, hnextStep, hel, wrapFn_numRegs]
        | load =>
          have ⟨hd, hs1⟩ : Nat.ble (ins.dst + 1) fn.numRegs = true ∧
              Nat.ble (ins.src1 + 1) fn.numRegs = true := by
            simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hw1 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc + 1) =
              some ins := by
            have := hchunk 1 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 2 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [stepInstr, hk, hd, hs1, Bool.and_self, ↓reduceIte]
          cases hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod)
              (memOpWidth ins.op) with
          | false =>
            simp [hmapFn, hfnW, hmapPc, hmapRegs, hmapMem, hw0, opKind_opSfiCheckMem,
              mkSfiCheckMem, mkInstr0, wrapFn_numRegs, hs1, hib]
          | true =>
            refine ⟨⟨fun f hf => by dsimp only; rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inr ?_⟩
            refine ⟨{ mapState p st with pc := nthNat (pcMap p.fns fn) st.pc + 1 }, ?_, ?_⟩
            · simp [hmapFn, hfnW, hmapPc, hmapRegs, hmapMem, hw0, opKind_opSfiCheckMem,
                mkSfiCheckMem, mkInstr0, wrapFn_numRegs, hs1, hib]
            · simp [hfnW, hw1, hk, hd, hs1, hib, mapState, mapPc, hfn,
                hnextStep, hel, wrapFn_numRegs, Nat.add_assoc]
        | store =>
          have ⟨hs1, hs2⟩ : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
              Nat.ble (ins.src2 + 1) fn.numRegs = true := by
            simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hw1 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc + 1) =
              some ins := by
            have := hchunk 1 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 2 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [stepInstr, hk, hs1, hs2, Bool.and_self, ↓reduceIte]
          cases hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod)
              (memOpWidth ins.op) with
          | false =>
            simp [hmapFn, hfnW, hmapPc, hmapRegs, hmapMem, hw0, opKind_opSfiCheckMem,
              mkSfiCheckMem, mkInstr0, wrapFn_numRegs, hs1, hib]
          | true =>
            refine ⟨⟨fun f hf => by dsimp only; rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inr ?_⟩
            refine ⟨{ mapState p st with pc := nthNat (pcMap p.fns fn) st.pc + 1 }, ?_, ?_⟩
            · simp [hmapFn, hfnW, hmapPc, hmapRegs, hmapMem, hw0, opKind_opSfiCheckMem,
                mkSfiCheckMem, mkInstr0, wrapFn_numRegs, hs1, hib]
            · simp [hfnW, hw1, hk, hs1, hs2, hib, mapState, mapPc, hfn,
                hnextStep, hel, wrapFn_numRegs, Nat.add_assoc]
        | jmp =>
          have himm : Nat.ble (ins.imm + 1) fn.code.length = true := by
            simpa [instrValidRaw, hk] using hv
          obtain ⟨_, htgt, _⟩ := getInstr?_wrapFn_pcMap_not_guarded p.fns fn ((ble_iff _ _).mp himm)
          have hwimm : Nat.ble (nthNat (pcMap p.fns fn) ins.imm + 1) (wrapFn p.fns fn).code.length =
              true := (ble_iff _ _).mpr (getInstr?_some_lt htgt)
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some { ins with imm := nthNat (pcMap p.fns fn) ins.imm } := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have himmLt : ins.imm < fn.code.length := (ble_iff _ _).mp himm
          simp only [stepInstr, hk, himm, ↓reduceIte]
          refine ⟨⟨fun f hf => by dsimp only; rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inl ?_⟩
          simp [hfnW, hw0, hk, hwimm, mapState, mapPc, hfn]
        | jnz =>
          have ⟨hs1, himm⟩ : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
              Nat.ble (ins.imm + 1) fn.code.length = true := by
            simpa [instrValidRaw, hk, Bool.and_eq_true] using hv
          obtain ⟨_, htgt, _⟩ := getInstr?_wrapFn_pcMap_not_guarded p.fns fn ((ble_iff _ _).mp himm)
          have hwimm : Nat.ble (nthNat (pcMap p.fns fn) ins.imm + 1) (wrapFn p.fns fn).code.length =
              true := (ble_iff _ _).mpr (getInstr?_some_lt htgt)
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some { ins with imm := nthNat (pcMap p.fns fn) ins.imm } := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 1 := by simp [emitLen, hv, isGuardedOp, hk]
          have himmLt : ins.imm < fn.code.length := (ble_iff _ _).mp himm
          simp only [stepInstr, hk, hs1, himm, Bool.and_self, ↓reduceIte]
          cases hcz : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 with
          | true =>
            refine ⟨⟨fun f hf => by
              simp only [↓reduceIte]; rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inl ?_⟩
            simp [hfnW, hw0, hk, hs1, hwimm, hcz, mapState, mapPc, hfn,
              hnextStep, hel, wrapFn_numRegs]
          | false =>
            refine ⟨⟨fun f hf => by
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hfn] at hf; cases hf; omega, hb.2⟩, Or.inl ?_⟩
            simp [hfnW, hw0, hk, hs1, hwimm, hcz, mapState, mapPc, hfn, wrapFn_numRegs]
        | call =>
          have hdst : Nat.ble (ins.dst + 1) fn.numRegs = true := by
            simp only [instrValidRaw, hk] at hv
            cases hd : Nat.ble (ins.dst + 1) fn.numRegs <;> simp [hd] at hv; rfl
          obtain ⟨callee, hcal, hcalArgs⟩ : ∃ callee, getFn? p.fns ins.imm = some callee ∧
              (Nat.beq ins.src2 callee.numArgs &&
               Nat.ble (ins.src1 + ins.src2) fn.numRegs) = true := by
            simp only [instrValidRaw, hk, hdst, ↓reduceIte] at hv
            cases hc : getFn? p.fns ins.imm with
            | none => simp [hc] at hv
            | some c => rw [hc] at hv; exact ⟨c, rfl, hv⟩
          have hcalW : getFn? (wrapMod0 p).fns ins.imm = some (wrapFn p.fns callee) := by
            simp [wrapMod0, getFn?_map, hcal]
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some mkSfiCheckDepth := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hw1 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc + 1) =
              some ins := by
            have := hchunk 1 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 2 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [stepInstr, hk, hdst, hcal, hcalArgs, ↓reduceIte]
          cases hdep : Nat.ble 1 st.remDepth with
          | false =>
            simp [hmapFn, hfnW, hmapPc, hmapDepth, hw0, opKind_mkSfiCheckDepth, hdep]
          | true =>
            refine ⟨⟨fun f hf => Nat.zero_le _, ?_⟩, Or.inr ?_⟩
            · intro fr hfr
              rcases List.mem_cons.mp hfr with rfl | hmem
              · intro f hf; dsimp only; rw [hfn] at hf; cases hf; omega
              · exact hb.2 fr hmem
            · refine ⟨{ mapState p st with pc := nthNat (pcMap p.fns fn) st.pc + 1 }, ?_, ?_⟩
              · simp [hmapFn, hfnW, hmapPc, hmapDepth, hw0, opKind_mkSfiCheckDepth, hdep]
              · simp [hfnW, hw1, hk, hdst, hcalW, hcalArgs, hdep, mapState,
                  mapPc, hfn, hcal, hnextStep, hel, wrapFn_numRegs, wrapFn_numArgs, mapFrame,
                  pcMap_zero, Nat.add_assoc]
        | ret =>
          have hs1 : Nat.ble (ins.src1 + 1) fn.numRegs = true := by
            simpa [instrValidRaw, hk] using hv
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some ins := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          simp only [stepInstr, hk, hs1, ↓reduceIte]
          cases hfl : st.frames with
          | nil => simp [hfnW, hw0, hk, hs1, mapState, mapPc, hfn, hfl, wrapFn_numRegs]
          | cons fr rest =>
            refine ⟨⟨hb.2 fr (by simp [hfl]), fun f hf => hb.2 f (by simp [hfl, hf])⟩, Or.inl ?_⟩
            simp [hfnW, hw0, hk, hs1, mapState, mapPc, hfn, hfl, mapFrame, wrapFn_numRegs]
        | checkMem =>
          have hs1 : Nat.ble (ins.src1 + 1) fn.numRegs = true := by
            simpa [instrValidRaw, hk] using hv
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some ins := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 1 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [stepInstr, hk, hs1, Bool.true_and]
          cases hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm with
          | false => simp [hmapFn, hfnW, hmapPc, hmapRegs, hmapMem, hw0, hk, hs1, hib,
              wrapFn_numRegs]
          | true =>
            refine ⟨hpcB1, Or.inl ?_⟩
            simp [hfnW, hw0, hk, hs1, hib, mapState, mapPc, hfn, hnextStep, hel, wrapFn_numRegs]
        | checkDepth =>
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some ins := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          have hel : emitLen p.fns fn ins = 1 := by simp [emitLen, hv, isGuardedOp, hk]
          simp only [stepInstr, hk]
          cases hdep : Nat.ble 1 st.remDepth with
          | false => simp [hmapFn, hfnW, hmapPc, hmapDepth, hw0, hk, hdep]
          | true =>
            refine ⟨hpcB1, Or.inl ?_⟩
            simp [hfnW, hw0, hk, hdep, mapState, mapPc, hfn, hnextStep, hel]
        | trap =>
          have hw0 : getInstr? (wrapFn p.fns fn).code (nthNat (pcMap p.fns fn) st.pc) =
              some ins := by
            have := hchunk 0 (by simp [emitInstr, hv, hk])
            simpa [wrapFn, pcMap, emitInstr, hv, hk, getInstr?] using this
          simp [hmapFn, hfnW, hmapPc, hw0, stepInstr, hk]
        | bad => simp [instrValidRaw, hk] at hv

private theorem runSteps_wrapMod0_preserves (p : FlatMod0) :
    ∀ fuel st res, StatePcBound p st →
      runSteps p fuel st = .ok res →
      runSteps (wrapMod0 p) (2 * fuel) (mapState p st) = .ok res := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro st res hb hrun
    have hsim := step_wrapMod0_sim p st hb
    simp only [runSteps] at hrun
    cases hst : stepMod0 p st with
    | stuck => rw [hst] at hrun; cases hrun
    | halt rc mem' =>
      rw [hst] at hrun hsim
      cases hrun
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, runSteps, hsim]
    | cont st' =>
      rw [hst] at hrun hsim
      obtain ⟨hb', h1 | ⟨stMid, hm1, hm2⟩⟩ := hsim
      · have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, runSteps, h1]
        have hle := runSteps_mono (wrapMod0 p) (by omega : 2 * k ≤ 2 * k + 1) (mapState p st')
        rw [ih st' res hb' hrun] at hle
        exact hle.eq_ok
      · have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2]
        simp only [runSteps, hm1, hm2]
        exact ih st' res hb' hrun

private theorem runSteps_wrapMod0_reflects (p : FlatMod0) :
    ∀ fuel st res, StatePcBound p st →
      runSteps (wrapMod0 p) fuel (mapState p st) = .ok res →
      runSteps p fuel st = .ok res := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro st res hb hrun
    have hsim := step_wrapMod0_sim p st hb
    cases hst : stepMod0 p st with
    | stuck =>
      rw [hst] at hsim
      simp [runSteps, hsim] at hrun
    | halt rc mem' =>
      rw [hst] at hsim
      simp only [runSteps, hsim] at hrun
      cases hrun
      simp [runSteps, hst]
    | cont st' =>
      rw [hst] at hsim
      obtain ⟨hb', h1 | ⟨stMid, hm1, hm2⟩⟩ := hsim
      · simp only [runSteps, h1] at hrun
        simp only [runSteps, hst]
        exact ih st' res hb' hrun
      · simp only [runSteps, hm1] at hrun
        cases k with
        | zero => simp [runSteps] at hrun
        | succ k' =>
          simp only [runSteps, hm2] at hrun
          simp only [runSteps, hst]
          have hleW := runSteps_mono (wrapMod0 p) (Nat.le_succ k') (mapState p st')
          rw [hrun] at hleW
          exact ih st' res hb' hleW.eq_ok

private theorem initState_wrapMod0 (p : FlatMod0) (inBuf scrLen : Nat)
    (h : headerOk p = true) :
    match initState p inBuf scrLen with
    | none => initState (wrapMod0 p) inBuf scrLen = none
    | some (st0, inLen) =>
      StatePcBound p st0 ∧ initState (wrapMod0 p) inBuf scrLen = some (mapState p st0, inLen) := by
  have hw := headerOk_wrapMod0 h
  unfold initState
  rw [h, hw]
  cases hf : p.fns with
  | nil => simp [wrapMod0, hf]
  | cons fn0 rest =>
    simp only [wrapMod0, hf, List.map_cons, wrapFn]
    cases hs : sizedBytesLen? inBuf with
    | none => rfl
    | some inLen =>
      by_cases hlim : (Nat.ble inLen maxBufLen &&
          Nat.ble (inLen + p.outLen + scrLen) maxArenaLen) = true
      · simp only [hlim, ↓reduceIte]
        refine ⟨⟨fun f hf' => Nat.zero_le _, fun _ hm => nomatch hm⟩, ?_⟩
        simp [mapState, mapPc, hf, getFn?, pcMap_zero]
      · simp [hlim]

private theorem runSafeMod0_trapMod0_ne_ok (inBuf scrLen fuel : Nat) (res : Nat × Nat) :
    runSafeMod0 trapMod0 inBuf scrLen fuel ≠ .ok res := by
  intro h
  unfold runSafeMod0 at h
  cases hi : initState trapMod0 inBuf scrLen with
  | none => rw [hi] at h; cases h
  | some q =>
    obtain ⟨st0, inLen⟩ := q
    rw [hi] at h
    dsimp only at h
    unfold initState at hi
    have hhdr : headerOk trapMod0 = true := rfl
    rw [hhdr] at hi
    cases hs : sizedBytesLen? inBuf with
    | none => simp [trapMod0, hs] at hi
    | some il =>
      simp only [trapMod0, hs, ↓reduceIte] at hi
      cases hlim : (Nat.ble il maxBufLen && Nat.ble (il + 0 + scrLen) maxArenaLen) with
      | true =>
        simp only [hlim, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, _⟩ := hi
        cases fuel with
        | zero => simp [runSteps] at h
        | succ k => simp [runSteps, stepMod0, stepInstr, trapMod0, getFn?, getInstr?,
            opKind_mkTrap] at h
      | false =>
        simp only [hlim, Bool.false_eq_true, ↓reduceIte] at hi
        cases hi

end SfiWrapEquiv

public section

/-- **`sfiWrap_preserves_ok`**: any terminating `runSafeMod0` execution on `p` terminates with
the exact same `(rc, outBuf)` on `sfiWrap p` (with at most `2 * fuel` steps). -/
theorem sfiWrap_preserves_ok (p : FlatMod0) (inBuf scrLen fuel : Nat) (res : Nat × Nat)
    (h : runSafeMod0 p inBuf scrLen fuel = .ok res) :
    runSafeMod0 (sfiWrap p) inBuf scrLen (2 * fuel) = .ok res := by
  unfold sfiWrap
  cases hok : moduleOkBool p with
  | true =>
    simp only [↓reduceIte]
    have hle := runSafeMod0_mono p inBuf scrLen (by omega : fuel ≤ 2 * fuel)
    rw [h] at hle
    exact hle.eq_ok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hhdr : headerOk p with
    | true =>
      simp only [↓reduceIte]
      have hi := initState_wrapMod0 p inBuf scrLen hhdr
      unfold runSafeMod0 at h ⊢
      cases hinit : initState p inBuf scrLen with
      | none => rw [hinit] at h; cases h
      | some q =>
        obtain ⟨st0, inLen⟩ := q
        rw [hinit] at h hi
        dsimp only at h hi
        obtain ⟨hb, hinitW⟩ := hi
        rw [hinitW]
        dsimp only
        cases hst : runSteps p fuel st0 with
        | stuck => rw [hst] at h; cases h
        | outOfFuel => rw [hst] at h; cases h
        | ok r =>
          rw [hst] at h
          dsimp only at h
          cases h
          rw [runSteps_wrapMod0_preserves p fuel st0 r hb hst]
          rfl
    | false =>
      unfold runSafeMod0 initState at h
      simp [hhdr] at h

/-- **`sfiWrap_reflects_ok`**: any terminating execution on `sfiWrap p` (e.g. Mode S native JIT
or `CoreVM`) witnesses the exact same terminating execution on `p` (crucial for
`Kernel_accel ⊆ Kernel_0`). -/
theorem sfiWrap_reflects_ok (p : FlatMod0) (inBuf scrLen fuel : Nat) (res : Nat × Nat)
    (h : runSafeMod0 (sfiWrap p) inBuf scrLen fuel = .ok res) :
    runSafeMod0 p inBuf scrLen fuel = .ok res := by
  unfold sfiWrap at h
  cases hok : moduleOkBool p with
  | true => simpa [hok] using h
  | false =>
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
    cases hhdr : headerOk p with
    | true =>
      simp only [hhdr, ↓reduceIte] at h
      have hi := initState_wrapMod0 p inBuf scrLen hhdr
      unfold runSafeMod0 at h ⊢
      cases hinit : initState p inBuf scrLen with
      | none => rw [hinit] at hi; rw [hi] at h; cases h
      | some q =>
        obtain ⟨st0, inLen⟩ := q
        rw [hinit] at hi
        dsimp only at hi
        obtain ⟨hb, hinitW⟩ := hi
        rw [hinitW] at h
        dsimp only at h ⊢
        cases hst : runSteps (wrapMod0 p) fuel (mapState p st0) with
        | stuck => rw [hst] at h; cases h
        | outOfFuel => rw [hst] at h; cases h
        | ok r =>
          rw [hst] at h
          dsimp only at h
          cases h
          rw [runSteps_wrapMod0_reflects p fuel st0 r hb hst]
          rfl
    | false =>
      simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (runSafeMod0_trapMod0_ne_ok inBuf scrLen fuel res)

/-- Exact WP equivalence between `sfiWrap p` and `p`. -/
theorem sfiWrap_wp_iff (p : FlatMod0) (inBuf scrLen : Nat) (Q : Nat × Nat → Prop) :
    ModCallSpec (sfiWrap p) inBuf scrLen Q ↔ ModCallSpec p inBuf scrLen Q := by
  constructor
  · intro h
    obtain ⟨out, hq, fuel0, hok⟩ := runSafeMod0_total h
    have horig := sfiWrap_reflects_ok p inBuf scrLen fuel0 out (hok fuel0 (Nat.le_refl _))
    exact (runSafeMod0_complete horig).mono (fun _ heq => by rw [← heq]; exact hq)
  · intro h
    obtain ⟨out, hq, fuel0, hok⟩ := runSafeMod0_total h
    have hwrap := sfiWrap_preserves_ok p inBuf scrLen fuel0 out (hok fuel0 (Nat.le_refl _))
    exact (runSafeMod0_complete hwrap).mono (fun _ heq => by rw [← heq]; exact hq)

/-- Wire-level `runSafeLqb0` preservation for `sfiWrap` (fuel `2 ^ e` -> `2 ^ (e + 1)`). -/
theorem sfiWrap_preserves_ok_lqb0 {p : FlatMod0} (hp : EncodableMod p)
    (hw : EncodableMod (sfiWrap p)) {inBuf scrLen e : Nat} {res : Nat × Nat}
    (h : runSafeLqb0 (encodeMod0 p) inBuf scrLen (2 ^ e) = .ok res) :
    runSafeLqb0 (encodeMod0 (sfiWrap p)) inBuf scrLen (2 ^ (e + 1)) = .ok res := by
  unfold runSafeLqb0 at h ⊢
  rw [decodeMod0_encodeMod0 hp] at h
  rw [decodeMod0_encodeMod0 hw]
  have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact sfiWrap_preserves_ok p inBuf scrLen (2 ^ e) res h

/-- Exact fuel-free agreement between `evalFuelFree` on `p` and `evalFuelFree` on `sfiWrap p`. -/
theorem sfiWrap_evalFuelFree_eq {p : FlatMod0} (hp : EncodableMod p)
    (hw : EncodableMod (sfiWrap p)) (inBuf scrLen : Nat)
    (h : ∃ e, (runSafeLqb0 (encodeMod0 p) inBuf scrLen (2 ^ e)).isOk)
    (h' : ∃ e, (runSafeLqb0 (encodeMod0 (sfiWrap p)) inBuf scrLen (2 ^ e)).isOk) :
    evalFuelFree (encodeMod0 (sfiWrap p)) inBuf scrLen h' =
      evalFuelFree (encodeMod0 p) inBuf scrLen h := by
  obtain ⟨e, hrun⟩ := evalFuelFree_ok_witness (encodeMod0 p) inBuf scrLen h
  exact evalFuelFree_eq_of_runSafe (sfiWrap_preserves_ok_lqb0 hp hw hrun) h'

private theorem emitInstr_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : (emitInstr fns fn pm ins).length ≤ 2 := by
  unfold emitInstr
  split
  · decide
  · cases opKind ins.op <;> simp

private theorem wrapCodeAux_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    ∀ code, (wrapCodeAux fns fn pm code).length ≤ 2 * code.length + 1
  | [] => by simp [wrapCodeAux]
  | ins :: rest => by
    simp only [wrapCodeAux, List.length_append, List.length_cons]
    have h1 := emitInstr_length_le fns fn pm ins
    have h2 := wrapCodeAux_length_le fns fn pm rest
    omega

private theorem buildPcMapAux_nthNat_le (fns : List FlatFn0) (fn : FlatFn0) :
    ∀ code acc i, nthNat (buildPcMapAux fns fn acc code) i ≤ acc + 2 * code.length
  | [], acc, i => by
    cases i with
    | zero => simp [buildPcMapAux, nthNat]
    | succ _ => simp [buildPcMapAux, nthNat]
  | ins :: rest, acc, i => by
    cases i with
    | zero => simp [buildPcMapAux, nthNat]
    | succ i' =>
      simp only [buildPcMapAux, nthNat, List.length_cons]
      have h1 : emitLen fns fn ins ≤ 2 := by unfold emitLen; split <;> decide
      have h2 := buildPcMapAux_nthNat_le fns fn rest (acc + emitLen fns fn ins) i'
      omega

private theorem encodeFnsWords_wrap_length_le (allFns : List FlatFn0) :
    ∀ fns, (encodeFnsWords (fns.map (wrapFn allFns))).length ≤ 2 * (encodeFnsWords fns).length
  | [] => by simp [encodeFnsWords]
  | fn :: rest => by
    simp only [List.map_cons, encodeFnsWords, encodeFn0Words, wrapFn, List.length_append,
      List.length_cons, List.length_map]
    have h1 := wrapCodeAux_length_le allFns fn (pcMap allFns fn) fn.code
    have h2 := encodeFnsWords_wrap_length_le allFns rest
    omega

private theorem encodeMod0Words_wrap_length_le (p : FlatMod0) :
    (encodeMod0Words (wrapMod0 p)).length ≤ 2 * (encodeMod0Words p).length := by
  simp only [encodeMod0Words, wrapMod0, List.length_cons]
  have h := encodeFnsWords_wrap_length_le p.fns p.fns
  omega

private theorem fn_code_length_le_encodeFnsWords :
    ∀ {fns : List FlatFn0} {fn : FlatFn0}, fn ∈ fns → fn.code.length ≤ (encodeFnsWords fns).length
  | [], _, h => by cases h
  | f :: rest, fn, h => by
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]
    cases List.mem_cons.mp h with
    | inl heq => subst heq; omega
    | inr hmem =>
      have := fn_code_length_le_encodeFnsWords hmem
      omega

private theorem emitInstr_encodable {fns : List FlatFn0} {fn : FlatFn0} {ins x : Instr0}
    (hcodeLt : 2 * fn.code.length < u32Mod)
    (hins : EncodableInstr ins)
    (hx : x ∈ emitInstr fns fn (pcMap fns fn) ins) : EncodableInstr x := by
  unfold emitInstr at hx
  split at hx
  · simp only [List.mem_singleton] at hx; subst hx
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · rcases hins with ⟨hop, hdst, hs1, hs2, himm⟩
    cases hkind : opKind ins.op <;> rw [hkind] at hx <;> dsimp only at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨by simp [mkSfiCheckMem, mkInstr0, opSfiCheckMem],
          by simp [mkSfiCheckMem, mkInstr0], hs1, by simp [mkSfiCheckMem, mkInstr0], ?_⟩
        simp only [mkSfiCheckMem, mkInstr0, memOpWidth, u32Mod]; split <;> omega
      · exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨by simp [mkSfiCheckMem, mkInstr0, opSfiCheckMem],
          by simp [mkSfiCheckMem, mkInstr0], hs1, by simp [mkSfiCheckMem, mkInstr0], ?_⟩
        simp only [mkSfiCheckMem, mkInstr0, memOpWidth, u32Mod]; split <;> omega
      · exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx
      have hpc := buildPcMapAux_nthNat_le fns fn fn.code 0 ins.imm
      exact ⟨hop, hdst, hs1, hs2, by dsimp only [pcMap]; omega⟩
    · simp only [List.mem_singleton] at hx; subst hx
      have hpc := buildPcMapAux_nthNat_le fns fn fn.code 0 ins.imm
      exact ⟨hop, hdst, hs1, hs2, by dsimp only [pcMap]; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hop, hdst, hs1, hs2, himm⟩

private theorem wrapCodeAux_encodable {fns : List FlatFn0} {fn : FlatFn0}
    (hcodeLt : 2 * fn.code.length < u32Mod) :
    ∀ code, (∀ ins, ins ∈ code → EncodableInstr ins) →
      ∀ x, x ∈ wrapCodeAux fns fn (pcMap fns fn) code → EncodableInstr x
  | [], _, x, hx => by
    simp only [wrapCodeAux, List.mem_singleton] at hx; subst hx
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  | ins :: rest, hall, x, hx => by
    simp only [wrapCodeAux, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      exact emitInstr_encodable hcodeLt (hall ins (List.mem_cons_self ..)) h1
    | inr h2 =>
      exact wrapCodeAux_encodable hcodeLt rest (fun i hi => hall i (List.mem_cons_of_mem _ hi)) x h2

/-- Wire-size headroom lemma discharging `EncodableMod (sfiWrap p)` automatically whenever
`EncodableMod p` holds and `p` uses at most half of the 256 MB `LQB0` wire budget. -/
theorem encodableMod_sfiWrap_of_headroom {p : FlatMod0} (hp : EncodableMod p)
    (hhead : (encodeMod0Words p).length * 16 < 2 ^ 28) : EncodableMod (sfiWrap p) := by
  unfold sfiWrap
  by_cases hm : moduleOkBool p = true
  · simp only [hm, ↓reduceIte]; exact hp
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    by_cases hh : headerOk p = true
    · simp only [hh, ↓reduceIte]
      rcases hp with ⟨hOut, hDepth, hFnsLen, hFnsEnc, _⟩
      have hwrapWords := encodeMod0Words_wrap_length_le p
      refine ⟨hOut, hDepth, by simpa [wrapMod0] using hFnsLen, ?_, by omega⟩
      intro wfn hwfn
      simp only [wrapMod0, List.mem_map] at hwfn
      rcases hwfn with ⟨fn, hfnMem, rfl⟩
      rcases hFnsEnc fn hfnMem with ⟨hArgs, hRegs, _, hIns⟩
      have hcodeLe : fn.code.length ≤ (encodeMod0Words p).length := by
        have h1 := fn_code_length_le_encodeFnsWords hfnMem
        simp only [encodeMod0Words, List.length_cons]; omega
      have h2code : 2 * fn.code.length + 1 < u32Mod := by
        dsimp only [u32Mod]; omega
      refine ⟨hArgs, hRegs,
        Nat.lt_of_le_of_lt (wrapCodeAux_length_le p.fns fn (pcMap p.fns fn) fn.code) h2code,
        wrapCodeAux_encodable (by omega) fn.code hIns⟩
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, by decide, by decide, ?_, by decide⟩
      intro fn hfn
      simp only [trapMod0, List.mem_singleton] at hfn; subst hfn
      refine ⟨by decide, by decide, by decide, ?_⟩
      intro ins hins
      simp only [List.mem_singleton] at hins; subst hins
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end

/-! ## 5. Unchecked Native-Machine Memory & Call-Depth Safety (`ModuleOk` -> `GuardInv`) -/

section UncheckedSafety

private theorem codeOkAux_get {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (off : Nat) (suf : List Instr0),
      codeOkAux fns fn off suf = true →
      ∀ (k : Nat) (ins : Instr0), getInstr? suf k = some ins →
        instrValidRaw fns fn ins = true ∧
        guardAtOk fn.code (off + k) ins = true ∧
        jumpTargetOk fn.code ins = true := by
  intro off suf hok
  induction suf generalizing off with
  | nil => intro k ins h; cases h
  | cons x rest ih =>
    simp only [codeOkAux, Bool.and_eq_true] at hok
    intro k ins h
    cases k with
    | zero =>
      cases h
      simpa using ⟨hok.1.1.1, hok.1.1.2, hok.1.2⟩
    | succ j =>
      have := ih (off + 1) hok.2 j ins h
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem fnsOkBool_get {allFns fns : List FlatFn0} (h : fnsOkBool allFns fns = true)
    {i : Nat} {fn : FlatFn0} (hf : getFn? fns i = some fn) :
    fnOkBool allFns fn = true := by
  induction fns generalizing i with
  | nil => cases hf
  | cons f rest ih =>
    simp only [fnsOkBool, Bool.and_eq_true] at h
    cases i with
    | zero => cases hf; exact h.1
    | succ k => exact ih h.2 hf

private theorem moduleOk_getFn {m : FlatMod0} (hm : ModuleOk m) {i : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns i = some fn) :
    fnOkBool m.fns fn = true ∧ fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  unfold ModuleOk moduleOkBool at hm
  simp only [Bool.and_eq_true] at hm
  have hfnOk := fnsOkBool_get hm.2 hf
  have hhdr := hm.1
  cases hfs : m.fns with
  | nil => simp [headerOk, hfs] at hhdr
  | cons fn0 rest =>
    simp only [headerOk, hfs, Bool.and_eq_true] at hhdr
    rw [hfs] at hf hfnOk
    exact ⟨hfnOk, fnsRegsOk_getFn hhdr.2 hf⟩

private theorem fnOk_at {fns : List FlatFn0} {fn : FlatFn0} (hfn : fnOkBool fns fn = true)
    {pc : Nat} {ins : Instr0} (hi : getInstr? fn.code pc = some ins) :
    instrValidRaw fns fn ins = true ∧
    guardAtOk fn.code pc ins = true ∧
    jumpTargetOk fn.code ins = true := by
  unfold fnOkBool at hfn
  simp only [Bool.and_eq_true] at hfn
  have := codeOkAux_get 0 fn.code hfn.2 pc ins hi
  simpa using this

private theorem fnOk_next_exists {fns : List FlatFn0} {fn : FlatFn0} (hfn : fnOkBool fns fn = true)
    {pc : Nat} {ins : Instr0} (hi : getInstr? fn.code pc = some ins)
    (hnt : isTerminatorOp ins.op = false) :
    ∃ ins', getInstr? fn.code (pc + 1) = some ins' := by
  have hlt := getInstr?_some_lt hi
  unfold fnOkBool at hfn
  simp only [Bool.and_eq_true] at hfn
  by_cases hlast : pc = fn.code.length - 1
  · rw [← hlast, hi] at hfn
    dsimp only at hfn
    rw [hnt] at hfn
    exact absurd hfn.1.2 (by decide)
  · exact getInstr?_lt_some (by omega)

private theorem guardAtOk_next_not_guarded {code : List Instr0} {pc : Nat} {ins ins' : Instr0}
    (hi : getInstr? code pc = some ins)
    (hnext : guardAtOk code (pc + 1) ins' = true)
    (hnoMem : opKind ins.op ≠ .checkMem) (hnoDep : opKind ins.op ≠ .checkDepth) :
    isGuardedOp ins'.op = false := by
  unfold guardAtOk at hnext
  unfold isGuardedOp
  cases hk' : opKind ins'.op with
  | load | store =>
    simp only [hk', hi, decide_eq_true_eq] at hnext
    exact absurd (congrArg (fun x => opKind x.op) hnext) hnoMem
  | call =>
    simp only [hk', hi, decide_eq_true_eq] at hnext
    exact absurd (congrArg (fun x => opKind x.op) hnext) hnoDep
  | constLo | constHi | mov | binOp | jmp | jnz | ret | checkMem | checkDepth | trap | bad => rfl

private theorem guardAtOk_zero_not_guarded {code : List Instr0} {ins : Instr0}
    (hg : guardAtOk code 0 ins = true) : isGuardedOp ins.op = false := by
  unfold guardAtOk at hg
  unfold isGuardedOp
  cases hk : opKind ins.op with
  | load | store | call => simp [hk] at hg
  | constLo | constHi | mov | binOp | jmp | jnz | ret | checkMem | checkDepth | trap | bad => rfl

private theorem guardInv_of_not_guarded {m : FlatMod0} {fn : FlatFn0} {ins : Instr0}
    {st : ExecState} (hfn : getFn? m.fns st.fnIdx = some fn)
    (hins : getInstr? fn.code st.pc = some ins) (hng : isGuardedOp ins.op = false)
    (hr : st.regs.length = fn.numRegs) (hf : ∀ fr, fr ∈ st.frames → FrameOk m fr) :
    GuardInv m st := by
  refine ⟨fn, ins, hfn, hins, hr, hf, ?_, ?_⟩
  · intro hmem
    unfold isMemOp at hmem
    unfold isGuardedOp at hng
    cases hk : opKind ins.op <;> simp [hk] at hmem hng
  · intro hcall
    unfold isGuardedOp at hng
    simp [hcall] at hng

end UncheckedSafety

public section

/-- Every initial state of a `ModuleOk` module satisfies `GuardInv`. -/
theorem initState_guardInv {m : FlatMod0} (hm : ModuleOk m) {inBuf scrLen : Nat}
    {st0 : ExecState} {inLen : Nat} (hinit : initState m inBuf scrLen = some (st0, inLen)) :
    GuardInv m st0 := by
  unfold initState at hinit
  by_cases hhdr : headerOk m = true
  · simp only [hhdr, ↓reduceIte] at hinit
    cases hfs : m.fns with
    | nil => simp [hfs] at hinit
    | cons fn0 rest =>
      rw [hfs] at hinit
      cases hs : sizedBytesLen? inBuf with
      | none => simp [hs] at hinit
      | some il =>
        rw [hs] at hinit
        by_cases hlim : (Nat.ble il maxBufLen &&
            Nat.ble (il + m.outLen + scrLen) maxArenaLen) = true
        · simp only [hlim, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hinit
          obtain ⟨rfl, _⟩ := hinit
          have hfn0 : getFn? m.fns 0 = some fn0 := by simp [hfs, getFn?]
          obtain ⟨hfnOk, _, _⟩ := moduleOk_getFn hm hfn0
          have hclPos : 0 < fn0.code.length := by
            unfold fnOkBool at hfnOk
            simp only [Bool.and_eq_true, ble_iff] at hfnOk
            exact hfnOk.1.1
          obtain ⟨ins0, hins0⟩ := getInstr?_lt_some hclPos
          obtain ⟨_, hg0, _⟩ := fnOk_at hfnOk hins0
          have hnr6 : abiNumArgs ≤ fn0.numRegs := by
            simp only [headerOk, hfs, Bool.and_eq_true, ble_iff] at hhdr
            exact hhdr.1.2
          dsimp only [abiNumArgs] at hnr6 ⊢
          exact guardInv_of_not_guarded hfn0 hins0 (guardAtOk_zero_not_guarded hg0)
            (by simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_replicate]; omega)
            (fun _ hmem => nomatch hmem)
        · simp [hlim] at hinit
  · simp [hhdr] at hinit

/-- **Per-Step Total Safety & Unchecked Equivalence (`guardInv_step_safe`)**:
under `ModuleOk m` and `GuardInv m st`, the current instruction is strictly memory- and
call-depth-safe (`StepMemDepthSafe m st`), `stepUnchecked` equals `stepMod0`, and `GuardInv`
is preserved across every continuation step. -/
theorem guardInv_step_safe {m : FlatMod0} (hm : ModuleOk m) {st : ExecState}
    (hinv : GuardInv m st) :
    StepMemDepthSafe m st ∧
    stepUnchecked m st = stepMod0 m st ∧
    (∀ st', stepMod0 m st = .cont st' → GuardInv m st') := by
  obtain ⟨fn, ins, hfn, hins, hregsLen, hfrs, hmemOk, hdepOk⟩ := hinv
  obtain ⟨hfnOk, _, _⟩ := moduleOk_getFn hm hfn
  obtain ⟨hvalid, hguard, hjmp⟩ := fnOk_at hfnOk hins
  refine ⟨⟨fn, ins, hfn, hins, fun hmo => (inBounds_iff _ _ _).mp (hmemOk hmo), hdepOk⟩, ?_⟩
  unfold stepUnchecked stepMod0
  simp only [hfn, hins]
  cases hk : opKind ins.op with
  | constLo | constHi | mov | binOp =>
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    have hng := guardAtOk_next_not_guarded hins hg' (by simp [hk]) (by simp [hk])
    simp only [instrValidRaw, hk] at hvalid
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    exact guardInv_of_not_guarded hfn hins' hng (by simp [setNat_length, hregsLen]) hfrs
  | load =>
    have hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) =
        true := hmemOk (by simp [isMemOp, hk])
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    have hng := guardAtOk_next_not_guarded hins hg' (by simp [hk]) (by simp [hk])
    simp only [instrValidRaw, hk] at hvalid
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, hib, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    exact guardInv_of_not_guarded hfn hins' hng (by simp [setNat_length, hregsLen]) hfrs
  | store =>
    have hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) =
        true := hmemOk (by simp [isMemOp, hk])
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    have hng := guardAtOk_next_not_guarded hins hg' (by simp [hk]) (by simp [hk])
    simp only [instrValidRaw, hk] at hvalid
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, hib, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    exact guardInv_of_not_guarded hfn hins' hng hregsLen hfrs
  | jmp =>
    simp only [instrValidRaw, hk] at hvalid
    obtain ⟨tgt, htgt, hng⟩ : ∃ tgt, getInstr? fn.code ins.imm = some tgt ∧
        isGuardedOp tgt.op = false := by
      simp only [jumpTargetOk, hk] at hjmp
      cases hg : getInstr? fn.code ins.imm with
      | none => rw [hg] at hjmp; cases hjmp
      | some t => rw [hg] at hjmp; exact ⟨t, rfl, Bool.not_eq_true' _ |>.mp hjmp⟩
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    exact guardInv_of_not_guarded hfn htgt hng hregsLen hfrs
  | jnz =>
    simp only [instrValidRaw, hk] at hvalid
    obtain ⟨tgt, htgt, hngT⟩ : ∃ tgt, getInstr? fn.code ins.imm = some tgt ∧
        isGuardedOp tgt.op = false := by
      simp only [jumpTargetOk, hk] at hjmp
      cases hg : getInstr? fn.code ins.imm with
      | none => rw [hg] at hjmp; cases hjmp
      | some t => rw [hg] at hjmp; exact ⟨t, rfl, Bool.not_eq_true' _ |>.mp hjmp⟩
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    have hngF := guardAtOk_next_not_guarded hins hg' (by simp [hk]) (by simp [hk])
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    cases hcz : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 with
    | true =>
      simp only [↓reduceIte]
      exact guardInv_of_not_guarded hfn hins' hngF hregsLen hfrs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact guardInv_of_not_guarded hfn htgt hngT hregsLen hfrs
  | call =>
    have hdst : Nat.ble (ins.dst + 1) fn.numRegs = true := by
      simp only [instrValidRaw, hk] at hvalid
      cases hd : Nat.ble (ins.dst + 1) fn.numRegs <;> simp [hd] at hvalid; rfl
    obtain ⟨callee, hcal, hcalArgs⟩ : ∃ callee, getFn? m.fns ins.imm = some callee ∧
        (Nat.beq ins.src2 callee.numArgs && Nat.ble (ins.src1 + ins.src2) fn.numRegs) = true := by
      simp only [instrValidRaw, hk, hdst, ↓reduceIte] at hvalid
      cases hc : getFn? m.fns ins.imm with
      | none => simp [hc] at hvalid
      | some c => rw [hc] at hvalid; exact ⟨c, rfl, hvalid⟩
    have hdep : Nat.ble 1 st.remDepth = true := (ble_iff _ _).mpr (hdepOk hk)
    obtain ⟨hcalOk, hcalArLe, _⟩ := moduleOk_getFn hm hcal
    have hcalLen : 0 < callee.code.length := by
      unfold fnOkBool at hcalOk; simp only [Bool.and_eq_true, ble_iff] at hcalOk; exact hcalOk.1.1
    obtain ⟨cIns, hcIns⟩ := getInstr?_lt_some hcalLen
    obtain ⟨_, hcg, _⟩ := fnOk_at hcalOk hcIns
    obtain ⟨retIns, hretIns⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hrg, _⟩ := fnOk_at hfnOk hretIns
    have hrng := guardAtOk_next_not_guarded hins hrg (by simp [hk]) (by simp [hk])
    simp only [stepUncheckedInstr, stepInstr, hk, hdst, hcal, hcalArgs, hdep, ↓reduceIte]
    refine ⟨trivial, fun st' hst' => ?_⟩
    cases hst'
    have hsrc2Eq : ins.src2 = callee.numArgs :=
      (beq_iff _ _).mp (Bool.and_eq_true _ _ |>.mp hcalArgs).1
    refine guardInv_of_not_guarded hcal hcIns (guardAtOk_zero_not_guarded hcg) ?_ ?_
    · simp only [List.length_append, sliceRegs_length, List.length_replicate]; omega
    · intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hmem
      · exact ⟨fn, retIns, hfn, hretIns, hrng, (ble_iff _ _).mp hdst, hregsLen⟩
      · exact hfrs fr hmem
  | ret =>
    simp only [instrValidRaw, hk] at hvalid
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, ↓reduceIte]
    cases hfl : st.frames with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons fr rest =>
      refine ⟨rfl, fun st' hst' => ?_⟩
      cases hst'
      obtain ⟨ffn, fins, hffn, hfins, hfng, _, hfrLen⟩ := hfrs fr (by simp [hfl])
      exact guardInv_of_not_guarded hffn hfins hfng (by simp [setNat_length, hfrLen])
        (fun f hf => hfrs f (by simp [hfl, hf]))
  | checkMem =>
    simp only [instrValidRaw, hk] at hvalid
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    simp only [stepUncheckedInstr, stepInstr, hk, hvalid, Bool.true_and]
    cases hib : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm with
    | false => exact ⟨trivial, fun _ h => by cases h⟩
    | true =>
      refine ⟨trivial, fun st' hst' => ?_⟩
      cases hst'
      refine ⟨fn, ins', hfn, hins', hregsLen, hfrs, ?_, ?_⟩
      · intro hmo
        unfold isMemOp at hmo
        unfold guardAtOk at hg'
        cases hk' : opKind ins'.op with
        | load | store =>
          simp only [hk', hins, decide_eq_true_eq] at hg'
          have hsEq : ins.src1 = ins'.src1 := by rw [hg']; rfl
          have hiEq : ins.imm = memOpWidth ins'.op := by rw [hg']; rfl
          rwa [← hsEq, ← hiEq]
        | _ => simp [hk'] at hmo
      · intro hcall'
        unfold guardAtOk at hg'
        simp only [hcall', hins, decide_eq_true_eq] at hg'
        have := congrArg (fun x => opKind x.op) hg'
        rw [hk] at this
        cases this
  | checkDepth =>
    obtain ⟨ins', hins'⟩ := fnOk_next_exists hfnOk hins (by simp [isTerminatorOp, hk])
    obtain ⟨_, hg', _⟩ := fnOk_at hfnOk hins'
    simp only [stepUncheckedInstr, stepInstr, hk]
    cases hdep : Nat.ble 1 st.remDepth with
    | false => exact ⟨trivial, fun _ h => by cases h⟩
    | true =>
      refine ⟨trivial, fun st' hst' => ?_⟩
      cases hst'
      refine ⟨fn, ins', hfn, hins', hregsLen, hfrs, ?_, ?_⟩
      · intro hmo
        unfold isMemOp at hmo
        unfold guardAtOk at hg'
        cases hk' : opKind ins'.op with
        | load | store =>
          simp only [hk', hins, decide_eq_true_eq] at hg'
          have := congrArg (fun x => opKind x.op) hg'
          rw [hk] at this
          cases this
        | _ => simp [hk'] at hmo
      · intro _; exact (ble_iff _ _).mp hdep
  | trap => exact ⟨by simp [stepUncheckedInstr, stepInstr, hk], fun _ h => by
      simp [stepInstr, hk] at h⟩
  | bad => simp [instrValidRaw, hk] at hvalid

private theorem runStepsUnchecked_eq_safe {m : FlatMod0} (hm : ModuleOk m) :
    ∀ fuel st, GuardInv m st → runStepsUnchecked m fuel st = runSteps m fuel st := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro st hinv
    obtain ⟨_, heq, hpres⟩ := guardInv_step_safe hm hinv
    simp only [runStepsUnchecked, runSteps, heq]
    cases hstep : stepMod0 m st with
    | cont st' => exact ih st' (hpres st' hstep)
    | halt rc mem' => rfl
    | stuck => rfl

/-- **Unchecked Native Execution Equivalence for `ModuleOk` Modules**:
for any `m` satisfying `ModuleOk m`, raw unchecked execution (no bounds checks inside
`load`/`store`, no depth checks inside `call`) agrees identically with `runSafeMod0 m`. -/
theorem moduleOk_execUnchecked_eq_safe {m : FlatMod0} (hm : ModuleOk m)
    (inBuf scrLen fuel : Nat) :
    runUnchecked m inBuf scrLen fuel = runSafeMod0 m inBuf scrLen fuel := by
  unfold runUnchecked runSafeMod0
  cases hinit : initState m inBuf scrLen with
  | none => rfl
  | some q =>
    obtain ⟨st0, inLen⟩ := q
    dsimp only
    rw [runStepsUnchecked_eq_safe hm fuel st0 (initState_guardInv hm hinit)]
    rfl

/-- **Unconditional Mode-S Native Safety (`sfiWrap_execUnchecked_eq_safe`)**:
for EVERY `p : FlatMod0` (even under `(h : False)` or `sorry`), raw unchecked native execution of
`sfiWrap p` is 100% memory- & depth-safe and equals `runSafeMod0 (sfiWrap p)`. -/
theorem sfiWrap_execUnchecked_eq_safe (p : FlatMod0) (inBuf scrLen fuel : Nat) :
    runUnchecked (sfiWrap p) inBuf scrLen fuel = runSafeMod0 (sfiWrap p) inBuf scrLen fuel :=
  moduleOk_execUnchecked_eq_safe (sfiWrap_total_safe p) inBuf scrLen fuel

end

end LeanQbe.T.Examples.LeanKernel.Accel
