/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FeMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FieldOps

/-!
# Micro-Op VM (`exec_ops`), EC Programs, & Mixed Affine Add (`Verify1Bio.MicroVm`)

Symbolic verification over `Eventually verifyStep` of:
1. `exec_ops` (`0x8d4..0x93c`): generic interpreter over any 16-bit micro-op program `hs`
   terminated by `0xffff#16` operating on a 12-slot (`96`-word) workspace `ws`.
2. Algebraic specs of all 5 `.rodata` programs (`prog_qcheck`, `prog_dbl`, `prog_add_p1`,
   `prog_add_p2`, `prog_cmpx`) proved directly in `Fin p256` via `grobner`.
3. `point_add_aff_ws` (`0x940..0x9e0`): complete mixed Jacobian-affine point addition with
   optional negation (`negFlag ∈ {0, 1}`), handling `R = ∞`, `P = Q` (`prog_dbl`),
   `P = -Q` (`∞`), and general `H ≠ 0` (`prog_add_p2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. 12-Slot Workspace & `Fin p256` Montgomery-Decoded State -/

/-- Extract the 8-word slice of slot `i < 12` from a 96-word workspace `ws`. -/
def slotWords (ws : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  (ws.drop (8 * i)).take 8

/-- Unsigned integer value of slot `i`. -/
def slotVal (ws : List (BitVec 32)) (i : Nat) : Nat :=
  evalWords32 (slotWords ws i)

/-- Montgomery-decoded `Fin p256` field element held in slot `i`: `val(slot i) * R⁻¹ mod p256`. -/
noncomputable def slotM (ws : List (BitVec 32)) (i : Nat) : Fin p256 :=
  toFp (slotVal ws i) * toFp p256RInv

/-- Replace slot `i` in a 96-word workspace `ws` with an 8-word list `w`. -/
def setSlotWords (ws : List (BitVec 32)) (i : Nat) (w : List (BitVec 32)) : List (BitVec 32) :=
  ws.take (8 * i) ++ w ++ ws.drop (8 * (i + 1))

/-- Canonical Jacobian point represented by workspace slots `0, 1, 2`. -/
noncomputable def jacPtOfSlots (ws : List (BitVec 32)) : JacPt :=
  ⟨(slotM ws 0).val, (slotM ws 1).val, (slotM ws 2).val⟩

/-- Slot-2 zero-flag invariant: `slotVal ws 2 = 0` iff `slotM ws 2 = 0` (never a nonzero multiple
of `p256`). -/
def Slot2Clean (ws : List (BitVec 32)) : Prop :=
  slotVal ws 2 = 0 ∨ slotVal ws 2 % p256 ≠ 0

theorem slotWords_len {ws : List (BitVec 32)} {i : Nat} (hws : ws.length = 96) (hi : i < 12) :
    (slotWords ws i).length = 8 := by
  unfold slotWords
  rw [List.length_take_of_le (by rw [List.length_drop, hws]; omega)]

theorem setSlotWords_len {ws w : List (BitVec 32)} {i : Nat} (hws : ws.length = 96)
    (hw : w.length = 8) (hi : i < 12) :
    (setSlotWords ws i w).length = 96 := by
  unfold setSlotWords
  simp only [List.length_append, List.length_take_of_le (by omega : 8 * i ≤ ws.length), hw,
    List.length_drop, hws]
  omega

theorem slotWords_setSlotWords {ws w : List (BitVec 32)} {i j : Nat}
    (hws : ws.length = 96) (hw : w.length = 8) (hi : i < 12) (hj : j < 12) :
    slotWords (setSlotWords ws i w) j = if j = i then w else slotWords ws j := by
  unfold slotWords setSlotWords
  have htkL : (ws.take (8 * i)).length = 8 * i := List.length_take_of_le (by omega)
  by_cases heq : j = i
  · subst heq
    rw [ite_eq_left rfl, List.append_assoc,
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [ite_eq_right heq]
    have hsetL : (ws.take (8 * i) ++ w ++ ws.drop (8 * (i + 1))).length = 96 := by
      simp only [List.length_append, htkL, hw, List.length_drop, hws]; omega
    apply List.ext_getElem
    · rw [List.length_take_of_le (by rw [List.length_drop, hsetL]; omega),
        List.length_take_of_le (by rw [List.length_drop, hws]; omega)]
    · intro k hk _
      have hk8 : k < 8 := by
        rw [List.length_take_of_le (by rw [List.length_drop, hsetL]; omega)] at hk; exact hk
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hlt : j < i
      · rw [List.getElem_append_left (by simp only [List.length_append, htkL, hw]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
      · have hlen1 : (ws.take (8 * i) ++ w).length = 8 * (i + 1) := by
          simp only [List.length_append, htkL, hw]; omega
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1
        omega

theorem slotM_setSlotWords {ws w : List (BitVec 32)} {i j : Nat}
    (hws : ws.length = 96) (hw : w.length = 8) (hi : i < 12) (hj : j < 12) :
    slotM (setSlotWords ws i w) j =
      if j = i then toFp (evalWords32 w) * toFp p256RInv else slotM ws j := by
  unfold slotM slotVal
  rw [slotWords_setSlotWords hws hw hi hj]
  split <;> rfl

theorem wordsAt_ws_slice {wsPtr : BitVec 32} {ws : List (BitVec 32)} {i : Nat}
    (hws : ws.length = 96) (hi : i < 12) :
    WordsAt wsPtr ws =
      WordsAt (wsPtr + BitVec.ofNat 32 (32 * i)) (slotWords ws i) ⋆
      (WordsAt wsPtr (ws.take (8 * i)) ⋆
       WordsAt (wsPtr + BitVec.ofNat 32 (32 * (i + 1))) (ws.drop (8 * (i + 1)))) := by
  have h := wordsAt_slice_sep (base := wsPtr) (ws := ws) (off := 8 * i) (len := 8)
    (by omega) (by rw [hws]; decide)
  rw [show 4 * (8 * i) = 32 * i by omega, show 4 * (8 * i + 8) = 32 * (i + 1) by omega,
    show 8 * i + 8 = 8 * (i + 1) by omega] at h
  exact h

theorem wordsAt_ws_rejoin {wsPtr : BitVec 32} {ws w : List (BitVec 32)} {i : Nat}
    (hws : ws.length = 96) (hw : w.length = 8) (hi : i < 12) :
    WordsAt (wsPtr + BitVec.ofNat 32 (32 * i)) w ⋆
      (WordsAt wsPtr (ws.take (8 * i)) ⋆
       WordsAt (wsPtr + BitVec.ofNat 32 (32 * (i + 1))) (ws.drop (8 * (i + 1)))) =
      WordsAt wsPtr (setSlotWords ws i w) := by
  have h := wordsAt_ws_slice (wsPtr := wsPtr) (ws := setSlotWords ws i w) (i := i)
    (setSlotWords_len hws hw hi) hi
  have hslot : slotWords (setSlotWords ws i w) i = w := by
    rw [slotWords_setSlotWords hws hw hi hi, ite_eq_left rfl]
  have htkL : (ws.take (8 * i)).length = 8 * i := List.length_take_of_le (by omega)
  have htake : (setSlotWords ws i w).take (8 * i) = ws.take (8 * i) := by
    unfold setSlotWords
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_take, Nat.min_self]
  have hdrop : (setSlotWords ws i w).drop (8 * (i + 1)) = ws.drop (8 * (i + 1)) := by
    unfold setSlotWords
    have hl : (ws.take (8 * i) ++ w).length = 8 * (i + 1) := by
      simp only [List.length_append, htkL, hw]; omega
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  rw [hslot, htake, hdrop] at h
  exact h.symm

/-! ## 2. `Fin p256` Montgomery Identities -/

private theorem toFp_r_mul_rinv : toFp (2 ^ 256) * toFp p256RInv = 1 := by
  have h : (2 ^ 256 * p256RInv) % p256 = 1 := p256R_mul_RInv
  apply Fin.ext
  have hm : (toFp (2 ^ 256) * toFp p256RInv).val = (2 ^ 256 * p256RInv) % p256 := by
    change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = _
    rw [← Nat.mul_mod]
  rw [hm, h]
  rfl

theorem toFp_p256RInv_ne_zero : toFp p256RInv ≠ 0 := by
  intro h
  have h1 := toFp_r_mul_rinv
  rw [h, Fin.mul_zero] at h1
  exact absurd h1 (by decide)

theorem toFp_two_mul_inv2 : toFp 2 * toFp ((p256 + 1) / 2) = 1 := by
  apply Fin.ext
  change ((2 % p256) * (((p256 + 1) / 2) % p256)) % p256 = 1 % p256
  decide

theorem toFp_montMul (a b : Nat) :
    toFp (montMul a b) * toFp p256RInv =
      (toFp a * toFp p256RInv) * (toFp b * toFp p256RInv) := by
  have hmul : toFp (montMul a b) = toFp a * toFp b * toFp p256RInv := by
    unfold montMul
    apply Fin.ext
    change (((a * b * p256RInv) % p256) % p256) =
      ((((a % p256) * (b % p256)) % p256) * (p256RInv % p256)) % p256
    rw [Nat.mod_mod, Nat.mul_mod (a * b) p256RInv, Nat.mul_mod a b]
  rw [hmul]
  have hcomm : ∀ x y z w : Fin p256, x * y * z * w = x * z * (y * w) := by
    intro x y z w
    apply Fin.ext
    change (((x.val * y.val % p256) * z.val % p256) * w.val) % p256 =
      ((x.val * z.val % p256) * (y.val * w.val % p256)) % p256
    simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1
    have hI : ((x.val : Int) * y.val * z.val * w.val) = (x.val * z.val) * (y.val * w.val) := by
      grobner
    exact_mod_cast hI
  exact hcomm (toFp a) (toFp b) (toFp p256RInv) (toFp p256RInv)

theorem toFp_toMont_cancel (a : Nat) : toFp (toMont a) * toFp p256RInv = toFp a := by
  have h1 : toFp (toMont a) = toFp a * toFp (2 ^ 256) := by
    unfold toMont
    apply Fin.ext
    change (((a * 2 ^ 256) % p256) % p256) = ((a % p256) * (2 ^ 256 % p256)) % p256
    rw [Nat.mod_mod, Nat.mul_mod]
  rw [h1, Fin.mul_assoc, toFp_r_mul_rinv, Fin.mul_one]

theorem toFp_of_double_eq {x y : Nat} (h : (2 * x) % p256 = y % p256) :
    toFp x * toFp p256RInv = (toFp y * toFp p256RInv) * toFp ((p256 + 1) / 2) := by
  have h1 : toFp 2 * toFp x = toFp y := by
    apply Fin.ext
    change ((2 % p256) * (x % p256)) % p256 = y % p256
    rw [← Nat.mul_mod, h]
  have h2 : toFp x = toFp y * toFp ((p256 + 1) / 2) := by
    rw [← h1, Fin.mul_comm (toFp 2), Fin.mul_assoc, toFp_two_mul_inv2, Fin.mul_one]
  rw [h2, Fin.mul_assoc, Fin.mul_comm (toFp ((p256 + 1) / 2)), ← Fin.mul_assoc]

theorem slotM_eq_zero_iff {ws : List (BitVec 32)} {i : Nat} :
    slotM ws i = 0 ↔ slotVal ws i % p256 = 0 := by
  unfold slotM
  constructor
  · intro h
    have hne := toFp_p256RInv_ne_zero
    have hz : toFp (slotVal ws i) = 0 :=
      fp_mul_cancel hne (by rw [Fin.mul_zero, Fin.mul_comm, h])
    exact toFp_eq_zero_iff.mp hz
  · intro h
    rw [toFp_eq_zero_iff.mpr h, Fin.zero_mul]

/-! ## 3. Micro-Op Interpreter & `exec_ops` (`0x8d4..0x93c`) Specification -/

def mopOp (h : BitVec 16) : Nat := h.toNat / 4096
def mopDst (h : BitVec 16) : Nat := (h.toNat / 256) % 16
def mopS1 (h : BitVec 16) : Nat := (h.toNat / 16) % 16
def mopS2 (h : BitVec 16) : Nat := h.toNat % 16

def mopValid (h : BitVec 16) : Bool :=
  decide (mopDst h < 12 ∧ mopS1 h < 12 ∧ mopS2 h < 12)

def mopProgValid : List (BitVec 16) → Bool
  | [] => false
  | [h] => h == 0xffff#16
  | h :: rest => h != 0xffff#16 && mopValid h && mopProgValid rest

noncomputable def mopStepFp (st : Fin 12 → Fin p256) (h : BitVec 16) : Fin 12 → Fin p256 :=
  if h == 0xffff#16 then st
  else
    let d := mopDst h
    let s1 : Fin 12 := ⟨mopS1 h % 12, Nat.mod_lt _ (by decide)⟩
    let s2 : Fin 12 := ⟨mopS2 h % 12, Nat.mod_lt _ (by decide)⟩
    let df : Fin 12 := ⟨d % 12, Nat.mod_lt _ (by decide)⟩
    let v :=
      if mopOp h == 0 then st s1 * st s2
      else if mopOp h == 1 then st s1 + st s2
      else if mopOp h == 2 then st s1 - st s2
      else if mopOp h == 3 then st s1 * toFp ((p256 + 1) / 2)
      else st df
    fun i => if i.val == d then v else st i

noncomputable def mopEvalFp (hs : List (BitVec 16)) (st : Fin 12 → Fin p256) :
    Fin 12 → Fin p256 :=
  hs.foldl mopStepFp st

def mopStepFrozen (fr : Fin 12 → Bool) (h : BitVec 16) : Fin 12 → Bool :=
  if h = 0xffff#16 then fr
  else
    let d := mopDst h
    let isFr := decide (4 ≤ mopOp h)
    fun i => if i.val = d then isFr else fr i

def mopEvalFrozen (hs : List (BitVec 16)) (fr : Fin 12 → Bool) : Fin 12 → Bool :=
  hs.foldl mopStepFrozen fr

def mopTouches (hs : List (BitVec 16)) (slot : Nat) : Bool :=
  hs.any fun h => h != 0xffff#16 && mopDst h == slot

private theorem mop_decode_fields (h : BitVec 16) :
    let v := h.zeroExtend 32
    ((v.ushiftRight 8 &&& (15 : Int64).toBitVec.setWidth 32) <<< 5) = BitVec.ofNat 32 (32 *
      mopDst h) ∧
    ((v.ushiftRight 4 &&& (15 : Int64).toBitVec.setWidth 32) <<< 5) = BitVec.ofNat 32 (32 *
      mopS1 h) ∧
    ((v &&& (15 : Int64).toBitVec.setWidth 32) <<< 5) = BitVec.ofNat 32 (32 * mopS2 h) ∧
    v.ushiftRight 12 = BitVec.ofNat 32 (mopOp h) := by
  dsimp only [mopDst, mopS1, mopS2, mopOp]
  have hh := h.isLt
  have h15 : ((15 : Int64).toBitVec.setWidth 32).toNat = 15 := by decide
  have hv : (h.zeroExtend 32).toNat = h.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  have hush : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n := fun x n =>
    by
    change (x >>> n).toNat = x.toNat / 2 ^ n
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, hush, hv, h15, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, hush, hv, h15, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, hv, h15, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [hush, hv, BitVec.toNat_ofNat]
    omega

private theorem bv32_ffff_const :
    (((16 : Int64).toBitVec.setWidth 32 <<< 12).signExtend 32) +
      (-1 : Int64).toBitVec.setWidth 32 = 0x0000ffff#32 := by decide

private theorem zeroExtend_eq_ffff_iff (h : BitVec 16) :
    h.zeroExtend 32 = 0x0000ffff#32 ↔ h = 0xffff#16 := by
  constructor
  · intro heq
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat heq
    have hh := h.isLt
    have hf32 : (0x0000ffff#32 : BitVec 32).toNat = 65535 := rfl
    have hf16 : (0xffff#16 : BitVec 16).toNat = 65535 := rfl
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hf32] at h1
    rw [hf16]; omega
  · intro heq
    subst heq
    decide

theorem nonPartialOverlap_slots {wsPtr : BitVec 32} {i j : Nat}
    (hfit : wsPtr.toNat + 384 ≤ 2 ^ 32) (hi : i < 12) (hj : j < 12) :
    NonPartialOverlap (wsPtr + BitVec.ofNat 32 (32 * i))
      (wsPtr + BitVec.ofNat 32 (32 * j)) 8 := by
  have ha : (wsPtr + BitVec.ofNat 32 (32 * i)).toNat = wsPtr.toNat + 32 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : (wsPtr + BitVec.ofNat 32 (32 * j)).toNat = wsPtr.toNat + 32 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases heq : i = j
  · subst heq; exact Or.inl rfl
  · by_cases hlt : i < j
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

theorem framePreserved_slot {wsPtr : BitVec 32} {i : Nat} {F : Mem 32 → Prop}
    (hfit : wsPtr.toNat + 384 ≤ 2 ^ 32) (hi : i < 12) (hF : FramePreserved wsPtr 96 F) :
    FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 8 F := by
  have ha : (wsPtr + BitVec.ofNat 32 (32 * i)).toNat = wsPtr.toNat + 32 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact fun dm a v hFd hlo hhi => hF dm a v hFd (by omega) (by omega)

theorem bv32_sub16_m (sp : BitVec 32) :
    sp + (-16 : Int64).toBitVec.setWidth 32 = sp - 16#32 := by
  rw [show (-16 : Int64).toBitVec.setWidth 32 = -16#32 by decide]
  exact (BitVec.sub_eq_add_neg sp 16#32).symm

theorem bv32_sub16_add16_m (sp : BitVec 32) :
    sp - 16#32 + (16 : Int64).toBitVec.setWidth 32 = sp := by
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, show (-16#32 : BitVec 32) + 16#32 = 0#32 by decide, BitVec.add_zero]

theorem framePreserved_idx_m {base : BitVec 32} {n k : Nat} {F : Mem 32 → Prop}
    {dm : Mem 32} {v : Int} (hF : FramePreserved base n F) (hfit : base.toNat + 4 * n ≤ 2 ^ 32)
    (hk : k < n) (hFd : F dm) :
    F (Mem.storeInt dm (base + BitVec.ofNat 32 (4 * k)) 4 v) := by
  have ha : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hF dm _ v hFd (by rw [ha]; omega) (by rw [ha]; omega)

private theorem memHasHalfs_tail {dm : Mem 32} {p : BitVec 32} {h : BitVec 16}
    {rest : List (BitVec 16)} (hfit : 2 * (h :: rest).length ≤ 2 ^ 32)
    (hHas : MemHasHalfs dm p (h :: rest)) : MemHasHalfs dm (p + 2#32) rest := by
  rw [memHasHalfs_iff_bytes] at hHas ⊢
  rw [memHasBytes_iff (bs := halfs16ToBytes (h :: rest))
    (by rw [halfs16ToBytes_length]; exact hfit)] at hHas
  rw [memHasBytes_iff (bs := halfs16ToBytes rest)
    (by rw [halfs16ToBytes_length]; simp at hfit; omega)]
  intro i hi
  have hi2 : i < 2 * rest.length := by rwa [halfs16ToBytes_length] at hi
  have hget := hHas (2 + i) (by rw [halfs16ToBytes_length]; simp; omega)
  have ha : (p + 2#32) + BitVec.ofNat 32 i = p + BitVec.ofNat 32 (2 + i) := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha, hget]
  congr 1
  simp only [halfs16ToBytes]
  rw [List.getElem_append_right (by simp [u16ToLEBytes])]
  simp only [u16ToLEBytes, List.length_cons, List.length_nil, Nat.add_sub_cancel_left]

private theorem exec_ops_dispatch_ge1 {d1 : MachineData 32}
    {sp16 wsPtr : BitVec 32} {h : BitVec 16}
    {stkLo stkHi1 ws : List (BitVec 32)}
    {R Fall : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hloL : stkLo.length = 20) (hwsL : ws.length = 96)
    (hneFF : h ≠ 0xffff#16)
    (hdLt : mopDst h < 12) (hs1Lt : mopS1 h < 12) (hs2Lt : mopS2 h < 12)
    (hop0 : mopOp h ≠ 0) (hopLt16 : mopOp h < 16)
    (hwsAl : wsPtr.toNat % 4 = 0) (hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hFallSlot : FramePreserved (wsPtr + BitVec.ofNat 32 (32 * mopDst h)) 8 Fall)
    (hsp : d1.regs.get .x2 = sp16)
    (ha0 : d1.regs.get .x10 = wsPtr + BitVec.ofNat 32 (32 * mopDst h))
    (ha1 : d1.regs.get .x11 = wsPtr + BitVec.ofNat 32 (32 * mopS1 h))
    (ha2 : d1.regs.get .x12 = wsPtr + BitVec.ofNat 32 (32 * mopS2 h))
    (ha5 : d1.regs.get .x15 = BitVec.ofNat 32 (mopOp h))
    (hslotHas : ∀ s, s < 12 →
      MemHasWords d1.dmem (wsPtr + BitVec.ofNat 32 (32 * s)) (slotWords ws s))
    (hmemDst : d1.dmem =⋆
      WordsAt (wsPtr + BitVec.ofNat 32 (32 * mopDst h)) (slotWords ws (mopDst h)) ⋆
      ((WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
        WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1)))
          (ws.drop (8 * (mopDst h + 1)))) ⋆
       (WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt sp16 stkHi1 ⋆ R))))
    (hro1 : HasVerifyRodata d1.dmem) (hF1 : Fall d1.dmem)
    (hLoopCont : ∀ (dN : MachineData 32) (stkLoN out : List (BitVec 32)),
      stkLoN.length = 20 → out.length = 8 →
      toFp (evalWords32 out) * toFp p256RInv =
        mopStepFp (fun j => slotM ws j.val) h ⟨mopDst h, hdLt⟩ →
      (4 ≤ mopOp h → evalWords32 out < p256) →
      dN.regs.get .x2 = sp16 →
      (dN.dmem =⋆ WordsAt (sp16 - 80#32) stkLoN ⋆
        (WordsAt sp16 stkHi1 ⋆ (WordsAt wsPtr (setSlotWords ws (mopDst h) out) ⋆ R))) →
      Fall dN.dmem →
      Eventually verifyStep post ⟨dN, Int64.ofNat 0x8dc⟩) :
    Eventually verifyStep post ⟨d1, Int64.ofNat 0x910⟩ := by
  let dPtr := wsPtr + BitVec.ofNat 32 (32 * mopDst h)
  let s1Ptr := wsPtr + BitVec.ofNat 32 (32 * mopS1 h)
  let s2Ptr := wsPtr + BitVec.ofNat 32 (32 * mopS2 h)
  have hdPtrNat : dPtr.toNat = wsPtr.toNat + 32 * mopDst h := by
    simp only [dPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs1PtrNat : s1Ptr.toNat = wsPtr.toNat + 32 * mopS1 h := by
    simp only [s1Ptr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs2PtrNat : s2Ptr.toNat = wsPtr.toNat + 32 * mopS2 h := by
    simp only [s2Ptr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let wsRest : Mem 32 → Prop :=
    (WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
     WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1))) (ws.drop (8 * (mopDst h + 1)))) ⋆
    (WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt sp16 stkHi1 ⋆ R))
  have hrejoin : ∀ (dm : Mem 32) (out : List (BitVec 32)), out.length = 8 →
      (dm =⋆ WordsAt dPtr out ⋆ wsRest) →
      (dm =⋆ WordsAt (sp16 - 80#32) stkLo ⋆
        (WordsAt sp16 stkHi1 ⋆ (WordsAt wsPtr (setSlotWords ws (mopDst h) out) ⋆ R))) := by
    intro dm out hoL hm
    rw [← Std.ExtHashMap.sep_assoc, wordsAt_ws_rejoin hwsL hoL hdLt] at hm
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr (setSlotWords ws (mopDst h) out))
      (WordsAt (sp16 - 80#32) stkLo) (WordsAt sp16 stkHi1 ⋆ R)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr (setSlotWords ws (mopDst h) out))
      (WordsAt sp16 stkHi1) R
    rw [h1, h2] at hm
    exact hm
  refine verifyStep_alu (pc := 0x910) (sz := 2) (op := .ADDI .x14 .x0 (.int64 1))
    (by decide) rfl ?_
  refine verifyStep_beq (pc := 0x912) (sz := 4) (tgt := 0x92c) (rs1 := .x15) (rs2 := .x14)
    (off := 26) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  rw [ha5, bv32_pos1]
  by_cases hop1 : mopOp h = 1
  · rw [ite_eq_left (by rw [hop1])]
    refine verifyStep_jal (pc := 0x92c) (sz := 2) (tgt := 0x5f2) (rd := .x1) (off := -826)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (fe_add_spec (retPc := 0x92e)
      (dst := dPtr) (a := s1Ptr) (b := s2Ptr)
      (xs := slotWords ws (mopS1 h)) (ys := slotWords ws (mopS2 h))
      (slotWords_len hwsL hdLt) (slotWords_len hwsL hs1Lt) (slotWords_len hwsL hs2Lt)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (nonPartialOverlap_slots hwsFit hdLt hs1Lt)
      (nonPartialOverlap_slots hwsFit hdLt hs2Lt) hFallSlot
      (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1)
      (by vreg_norm; exact ha2) hmemDst hro1 hF1 (hslotHas _ hs1Lt)
      (hslotHas _ hs2Lt) fun d2 out hoL houtEq hsp2 _ hmem2 _ hF2 => ?_)
    refine verifyStep_jal (pc := 0x92e) (sz := 2) (tgt := 0x8dc) (rd := .x0) (off := -82)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine hLoopCont _ stkLo out hloL hoL ?_ (fun hge => by omega)
      (by vreg_norm; rw [hsp2]; vreg_norm; exact hsp) (hrejoin d2.dmem out hoL hmem2) hF2
    have hM : toFp (evalWords32 out) * toFp p256RInv =
        slotM ws (mopS1 h) + slotM ws (mopS2 h) := by
      have h1 : toFp (evalWords32 out) =
          toFp (fpAdd (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h))) := by
        apply Fin.ext
        change evalWords32 out % p256 =
          fpAdd (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h)) % p256
        dsimp only [slotVal]
        rw [houtEq]
        unfold fpAdd
        rw [Nat.mod_mod]
      rw [h1, toFp_add]
      unfold slotM
      grobner
    simpa [mopStepFp, hneFF, hop0, hop1, Nat.mod_eq_of_lt hs1Lt, Nat.mod_eq_of_lt hs2Lt] using hM
  · rw [ite_eq_right (by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hop1 h1)]
    refine verifyStep_alu (pc := 0x916) (sz := 2) (op := .ADDI .x14 .x0 (.int64 2))
      (by decide) rfl ?_
    refine verifyStep_beq (pc := 0x918) (sz := 4) (tgt := 0x930) (rs1 := .x15) (rs2 := .x14)
      (off := 24) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha5, show (2 : Int64).toBitVec.setWidth 32 = 2#32 by decide]
    by_cases hop2 : mopOp h = 2
    · rw [ite_eq_left (by rw [hop2])]
      refine verifyStep_jal (pc := 0x930) (sz := 2) (tgt := 0x60e) (rd := .x1) (off := -802)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (fe_sub_spec (retPc := 0x932)
        (dst := dPtr) (a := s1Ptr) (b := s2Ptr)
        (xs := slotWords ws (mopS1 h)) (ys := slotWords ws (mopS2 h))
        (slotWords_len hwsL hdLt) (slotWords_len hwsL hs1Lt) (slotWords_len hwsL hs2Lt)
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (nonPartialOverlap_slots hwsFit hdLt hs1Lt)
        (nonPartialOverlap_slots hwsFit hdLt hs2Lt) hFallSlot
        (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1)
        (by vreg_norm; exact ha2) hmemDst hro1 hF1 (hslotHas _ hs1Lt)
        (hslotHas _ hs2Lt) fun d2 out hoL houtEq hsp2 _ hmem2 _ hF2 => ?_)
      refine verifyStep_jal (pc := 0x932) (sz := 2) (tgt := 0x8dc) (rd := .x0) (off := -86)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine hLoopCont _ stkLo out hloL hoL ?_ (fun hge => by omega)
        (by vreg_norm; rw [hsp2]; vreg_norm; exact hsp) (hrejoin d2.dmem out hoL hmem2) hF2
      have hM : toFp (evalWords32 out) * toFp p256RInv =
          slotM ws (mopS1 h) - slotM ws (mopS2 h) := by
        have h1 : toFp (evalWords32 out) =
            toFp (fpSub (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h))) := by
          apply Fin.ext
          change evalWords32 out % p256 =
            fpSub (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h)) % p256
          dsimp only [slotVal]
          rw [houtEq]
          unfold fpSub
          rw [Nat.mod_mod]
        rw [h1, toFp_sub]
        unfold slotM
        grobner
      simpa [mopStepFp, hneFF, hop0, hop1, hop2,
        Nat.mod_eq_of_lt hs1Lt, Nat.mod_eq_of_lt hs2Lt] using hM
    · rw [ite_eq_right (by
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        exact hop2 h1)]
      refine verifyStep_alu (pc := 0x91c) (sz := 2) (op := .ADDI .x14 .x0 (.int64 3))
        (by decide) rfl ?_
      refine verifyStep_beq (pc := 0x91e) (sz := 4) (tgt := 0x934) (rs1 := .x15) (rs2 := .x14)
        (off := 22) (by decide) (by decide) (by decide) (by decide) ?_
      vreg_norm
      rw [ha5, show (3 : Int64).toBitVec.setWidth 32 = 3#32 by decide]
      by_cases hop3 : mopOp h = 3
      · rw [ite_eq_left (by rw [hop3])]
        refine verifyStep_jal (pc := 0x934) (sz := 2) (tgt := 0x62a) (rd := .x1) (off := -778)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine eventually_verifyStep_join (fe_halve_spec (retPc := 0x936)
          (dst := dPtr) (src := s1Ptr)
          (xs := slotWords ws (mopS1 h)) (slotWords_len hwsL hdLt) (slotWords_len hwsL hs1Lt)
          (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
          (nonPartialOverlap_slots hwsFit hdLt hs1Lt) hFallSlot
          (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1)
          hmemDst hro1 hF1 (hslotHas _ hs1Lt) fun d2 out hoL houtEq hsp2 _ hmem2 _ hF2 => ?_)
        refine verifyStep_jal (pc := 0x936) (sz := 2) (tgt := 0x8dc) (rd := .x0) (off := -90)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine hLoopCont _ stkLo out hloL hoL ?_ (fun hge => by omega)
          (by vreg_norm; rw [hsp2]; vreg_norm; exact hsp) (hrejoin d2.dmem out hoL hmem2) hF2
        have hM := toFp_of_double_eq houtEq
        simpa [mopStepFp, hneFF, hop0, hop1, hop2, hop3,
          Nat.mod_eq_of_lt hs1Lt, slotM, slotVal] using hM
      · rw [ite_eq_right (by
          intro heq
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          exact hop3 h1)]
        refine verifyStep_jal (pc := 0x922) (sz := 2) (tgt := 0x656) (rd := .x1) (off := -716)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine eventually_verifyStep_join (fe_freeze_spec (retPc := 0x924) (dst := dPtr)
          (slotWords_len hwsL hdLt) (by decide) (by decide) (by omega) (by omega) (by omega)
          hFallSlot (by vreg_norm) (by vreg_norm; exact ha0)
          hmemDst hro1 hF1 fun d2 out hoL houtEq hsp2 _ hmem2 _ hF2 => ?_)
        refine verifyStep_jal (pc := 0x924) (sz := 2) (tgt := 0x8dc) (rd := .x0) (off := -72)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine hLoopCont _ stkLo out hloL hoL ?_
          (fun _ => by rw [houtEq]; exact Nat.mod_lt _ (by decide))
          (by vreg_norm; rw [hsp2]; vreg_norm; exact hsp) (hrejoin d2.dmem out hoL hmem2) hF2
        have hM : toFp (evalWords32 out) * toFp p256RInv = slotM ws (mopDst h) := by
          have h1 : toFp (evalWords32 out) = toFp (slotVal ws (mopDst h)) := by
            apply Fin.ext
            change evalWords32 out % p256 = slotVal ws (mopDst h) % p256
            rw [houtEq, Nat.mod_mod]
            rfl
          rw [h1]
          rfl
        simpa [mopStepFp, hneFF, hop0, hop1, hop2, hop3, Nat.mod_eq_of_lt hdLt] using hM

private theorem exec_ops_loop {sp16 wsPtr : BitVec 32} {retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hspGe : 80 ≤ sp16.toNat) (hspAl : sp16.toNat % 4 = 0)
    (hwsAl : wsPtr.toNat % 4 = 0)
    (hspRo : 0x0d24 ≤ (sp16 - 80#32).toNat ∧ (sp16 - 80#32).toNat + 96 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hdisjWs_stk : (sp16 - 80#32).toNat + 96 ≤ wsPtr.toNat ∨
      wsPtr.toNat + 384 ≤ (sp16 - 80#32).toNat)
    (hFstk : FramePreserved (sp16 - 80#32) 24 F)
    (hFws : FramePreserved wsPtr 96 F) :
    ∀ (hs : List (BitVec 16)) (progPtr : BitVec 32) (d : MachineData 32)
      (stkLo stkHi ws : List (BitVec 32)) (fr : Fin 12 → Bool),
      mopProgValid hs = true →
      progPtr.toNat % 2 = 0 →
      0x0b9c ≤ progPtr.toNat ∧ progPtr.toNat + 2 * hs.length ≤ 0x0d24 →
      stkLo.length = 20 → ∀ (hhiL : stkHi.length = 4), ws.length = 96 →
      stkHi[0]'(by omega) = BitVec.ofNat 32 retPc →
      stkHi[1]'(by omega) = progPtr →
      stkHi[2]'(by omega) = wsPtr →
      (∀ i : Fin 12, fr i = true → slotVal ws i.val < p256) →
      d.regs.get .x2 = sp16 →
      (d.dmem =⋆ WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆ (WordsAt wsPtr ws ⋆ R))) →
      MemHasHalfs d.dmem progPtr hs → HasVerifyRodata d.dmem → F d.dmem →
      (∀ (d' : MachineData 32) (stkLo' stkHi' ws' : List (BitVec 32)),
        stkLo'.length = 20 → stkHi'.length = 4 → ws'.length = 96 →
        (∀ i : Fin 12, slotM ws' i.val = mopEvalFp hs (fun j => slotM ws j.val) i) →
        (∀ i : Fin 12, mopEvalFrozen hs fr i = true → slotVal ws' i.val < p256) →
        (∀ i : Fin 12, mopTouches hs i.val = false → slotWords ws' i.val = slotWords ws i.val) →
        d'.regs.get .x2 = sp16 + 16#32 →
        (d'.dmem =⋆ WordsAt (sp16 - 80#32) stkLo' ⋆
          (WordsAt sp16 stkHi' ⋆ (WordsAt wsPtr ws' ⋆ R))) →
        HasVerifyRodata d'.dmem → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x8dc⟩ := by
  have hsp80Nat : (sp16 - 80#32).toNat = sp16.toNat - 80 := by
    simp only [BitVec.toNat_sub, show (80#32 : BitVec 32).toNat = 80 by decide]
    have := sp16.isLt; omega
  have hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32 := by omega
  have hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32 := by omega
  have hFstkLo : FramePreserved (sp16 - 80#32) 20 F :=
    fun dm a v h h1 h2 => hFstk dm a v h h1 (by omega)
  have hFstkHi : FramePreserved sp16 4 F :=
    fun dm a v h h1 h2 => hFstk dm a v h (by omega) (by omega)
  intro hs
  induction hs with
  | nil => intro _ _ _ _ _ _ hv; simp [mopProgValid] at hv
  | cons h rest ih =>
    intro progPtr d stkLo stkHi ws fr hvalid hpAl hpRo hloL hhiL hwsL hRa hProg hWs
      hFr hsp hmem hHasH hro hFd hpost
    have hstkHas : MemHasWords d.dmem sp16 stkHi := by
      have hc := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 80#32) stkLo) (WordsAt sp16 stkHi)
        (WordsAt wsPtr ws ⋆ R)
      exact memHasWords_of_sep (hc ▸ hmem) (by rw [hhiL]; decide)
    have hmemH : MemHasU16 d.dmem progPtr h := by
      have := memHasHalfs_idx hHasH (by omega) (i := 0) (by simp)
      simpa using this
    refine verifyStep_lw (pc := 0x8dc) (sz := 2) (rd := .x14) (rs1 := .x2) (off := 4) (v := progPtr)
      (by decide)
      (by rw [hsp, bv32_pos4, ← hProg]
          exact memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 1) (by omega))
      (by rw [hsp, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
    refine verifyStep_lhu (pc := 0x8de) (sz := 4) (rd := .x15) (rs1 := .x14) (off := 0) (v := h)
      (by decide)
      (by vreg_norm; rw [bv32_add_zero_i64]; exact hmemH)
      (by vreg_norm; rw [bv32_add_zero_i64]; exact isAligned_w16_of_mod hpAl) ?_
    refine verifyStep_aluRun (pc := 0x8e2) (n := 2) (pcEnd := 0x8e6)
      (ops := [(0x8e2, .LUI .x13 (.int64 16)), (0x8e4, .ADDI .x13 .x13 (.int64 (-1)))])
      (by decide) ?_
    refine verifyStep_beq (pc := 0x8e6) (sz := 4) (tgt := 0x938) (rs1 := .x15) (rs2 := .x13)
      (off := 82) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [bv32_ffff_const]
    cases rest with
    | nil =>
      have hff : h = 0xffff#16 := by simpa [mopProgValid] using hvalid
      have hze : h.zeroExtend 32 = 0x0000ffff#32 := (zeroExtend_eq_ffff_iff h).mpr hff
      rw [ite_eq_left hze]
      refine verifyStep_lw (pc := 0x938) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
        (v := BitVec.ofNat 32 retPc) (by decide)
        (by vreg_norm; rw [hsp, bv32_add_zero_i64, ← hRa]
            simpa using memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 0) (by omega))
        (by vreg_norm; rw [hsp, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
      refine verifyStep_alu (pc := 0x93a) (sz := 2) (op := .ADDI .x2 .x2 (.int64 16))
        (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x93c) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm) hretEven hretLt ?_
      exact .done _ (hpost _ stkLo stkHi ws hloL hhiL hwsL
        (fun i => by simp [mopEvalFp, mopStepFp, hff])
        (fun i hfi => by simp [mopEvalFrozen, mopStepFrozen, hff] at hfi; exact hFr i hfi)
        (fun _ _ => rfl)
        (by vreg_norm; rw [hsp, show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide])
        hmem hro hFd)
    | cons h2 rest2 =>
      simp only [mopProgValid, Bool.and_eq_true, bne_iff_ne] at hvalid
      rcases hvalid with ⟨⟨hneFF, hmv⟩, hrestValid⟩
      have hneZe : h.zeroExtend 32 ≠ 0x0000ffff#32 := fun heq =>
        hneFF ((zeroExtend_eq_ffff_iff h).mp heq)
      rw [ite_eq_right hneZe]
      simp only [mopValid, decide_eq_true_eq] at hmv
      rcases hmv with ⟨hdLt, hs1Lt, hs2Lt⟩
      let progNext := progPtr + 2#32
      have hprogNextEq : progPtr + (2 : Int64).toBitVec.setWidth 32 = progNext := rfl
      have hprogNextNat : progNext.toNat = progPtr.toNat + 2 := by
        simp only [progNext, BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 by decide]
        omega
      have hHasRest : MemHasHalfs d.dmem progNext (h2 :: rest2) :=
        memHasHalfs_tail (by omega) hHasH
      let Fall : Mem 32 → Prop := fun dm =>
        F dm ∧ HasVerifyRodata dm ∧ MemHasHalfs dm progNext (h2 :: rest2)
      have hFallStkHi : FramePreserved sp16 4 Fall :=
        framePreserved_and hFstkHi <| framePreserved_and
          (framePreserved_rodata (by omega) (by omega))
          (framePreserved_hasHalfs hsp16Fit (by simp at hpRo ⊢; omega)
            (Or.inr (by simp at hpRo ⊢; omega)))
      have hFallStkLo : FramePreserved (sp16 - 80#32) 20 Fall :=
        framePreserved_and hFstkLo <| framePreserved_and
          (framePreserved_rodata hspRo.1 (by omega))
          (framePreserved_hasHalfs (by omega) (by simp at hpRo ⊢; omega)
            (Or.inr (by simp at hpRo ⊢; omega)))
      have hFallWs : FramePreserved wsPtr 96 Fall :=
        framePreserved_and hFws <| framePreserved_and
          (framePreserved_rodata hwsRo.1 hwsRo.2)
          (framePreserved_hasHalfs hwsFit (by simp at hpRo ⊢; omega)
            (Or.inr (by simp at hpRo ⊢; omega)))
      have hFallSlot : FramePreserved (wsPtr + BitVec.ofNat 32 (32 * mopDst h)) 8 Fall :=
        framePreserved_slot hwsFit hdLt hFallWs
      refine verifyStep_alu (pc := 0x8ea) (sz := 2) (op := .ADDI .x14 .x14 (.int64 2))
        (by decide) rfl ?_
      have hmemHi : d.dmem =⋆ WordsAt sp16 stkHi ⋆
          (WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt wsPtr ws ⋆ R)) := by
        have hc := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 80#32) stkLo) (WordsAt sp16 stkHi)
          (WordsAt wsPtr ws ⋆ R)
        exact hc ▸ hmem
      refine verifyStep_sw_wordsAt (pc := 0x8ec) (sz := 2) (rs2 := .x14) (rs1 := .x2) (off := 4)
        (base := sp16) (ws := stkHi) (i := 1) (by decide) hmemHi (by rw [hhiL]; decide) (by omega)
        (by vreg_norm; rw [hsp, bv32_pos4]) (aligned_base_idx (k := 1) hspAl (by omega)) ?_
      intro dm1 hdm1 hmem1Hi
      have hF1 : Fall dm1 := hdm1 ▸ framePreserved_idx_m hFallStkHi hsp16Fit (by decide)
        ⟨hFd, hro, hHasRest⟩
      rw [show (execAluOp 0x8ea _ (.ADDI .x14 .x14 (.int64 2))).get .x14 = progNext by
        vreg_norm; exact hprogNextEq] at hmem1Hi
      let stkHi1 := stkHi.set 1 progNext
      have hstkHi1L : stkHi1.length = 4 := by simp [stkHi1, hhiL]
      have hstkHas1 : MemHasWords dm1 sp16 stkHi1 :=
        memHasWords_of_sep hmem1Hi (by rw [hstkHi1L]; decide)
      refine verifyStep_lw (pc := 0x8ee) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 8) (v := wsPtr)
        (by decide)
        (by vreg_norm; rw [hsp, bv32_pos8]
            have hm := memHasWords_idx hstkHas1 (by rw [hstkHi1L]; decide) (i := 2) (by omega)
            simpa [stkHi1, hWs] using hm)
        (by vreg_norm; rw [hsp, bv32_pos8]; exact aligned_base_idx (k := 2) hspAl (by omega)) ?_
      refine verifyStep_aluRun (pc := 0x8f0) (n := 12) (pcEnd := 0x90e)
        (ops := [(0x8f0, .SRLI .x10 .x15 8), (0x8f4, .ANDI .x10 .x10 (.int64 15)),
          (0x8f6, .SLLI .x10 .x10 5), (0x8f8, .ADD .x10 .x10 .x13),
          (0x8fa, .SRLI .x11 .x15 4), (0x8fe, .ANDI .x11 .x11 (.int64 15)),
          (0x900, .SLLI .x11 .x11 5), (0x902, .ADD .x11 .x11 .x13),
          (0x904, .ANDI .x12 .x15 (.int64 15)), (0x908, .SLLI .x12 .x12 5),
          (0x90a, .ADD .x12 .x12 .x13), (0x90c, .SRLI .x15 .x15 12)]) (by decide) ?_
      have ⟨hDecD, hDecS1, hDecS2, hDecOp⟩ := mop_decode_fields h
      -- Slice destination slot `mopDst h` out of `ws`
      have hmemWs : dm1 =⋆ WordsAt wsPtr ws ⋆
          (WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt sp16 stkHi1 ⋆ R)) := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 80#32) stkLo) (WordsAt wsPtr ws) R
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi1) (WordsAt wsPtr ws)
          (WordsAt (sp16 - 80#32) stkLo ⋆ R)
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi1) (WordsAt (sp16 - 80#32) stkLo) R
        rw [h1, h2, h3] at hmem1Hi
        exact hmem1Hi
      have hwsHas : MemHasWords dm1 wsPtr ws := memHasWords_of_sep hmemWs (by rw [hwsL]; decide)
      have hslotHas : ∀ s (hs : s < 12),
          MemHasWords dm1 (wsPtr + BitVec.ofNat 32 (32 * s)) (slotWords ws s) := fun s hs => by
        have h1 := memHasWords_slice hwsHas (by rw [hwsL]; decide) (off := 8 * s) (len :=
          8) (by omega)
        simpa only [slotWords, show 4 * (8 * s) = 32 * s by omega] using h1
      let dPtr := wsPtr + BitVec.ofNat 32 (32 * mopDst h)
      let s1Ptr := wsPtr + BitVec.ofNat 32 (32 * mopS1 h)
      let s2Ptr := wsPtr + BitVec.ofNat 32 (32 * mopS2 h)
      have hdPtrNat : dPtr.toNat = wsPtr.toNat + 32 * mopDst h := by
        simp only [dPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hs1PtrNat : s1Ptr.toNat = wsPtr.toNat + 32 * mopS1 h := by
        simp only [s1Ptr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hs2PtrNat : s2Ptr.toNat = wsPtr.toNat + 32 * mopS2 h := by
        simp only [s2Ptr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      let wsRest : Mem 32 → Prop :=
        (WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
         WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1))) (ws.drop (8 * (mopDst h + 1)))) ⋆
        (WordsAt (sp16 - 80#32) stkLo ⋆ (WordsAt sp16 stkHi1 ⋆ R))
      have hmemDst : dm1 =⋆ WordsAt dPtr (slotWords ws (mopDst h)) ⋆ wsRest := by
        rw [wordsAt_ws_slice hwsL hdLt, Std.ExtHashMap.sep_assoc] at hmemWs
        exact hmemWs
      -- Common loop-back continuation after updating slot `mopDst h` with `out`
      have hLoopCont : ∀ (dN : MachineData 32) (stkLoN out : List (BitVec 32)),
          stkLoN.length = 20 → out.length = 8 →
          toFp (evalWords32 out) * toFp p256RInv =
            mopStepFp (fun j => slotM ws j.val) h ⟨mopDst h, hdLt⟩ →
          (4 ≤ mopOp h → evalWords32 out < p256) →
          dN.regs.get .x2 = sp16 →
          (dN.dmem =⋆ WordsAt (sp16 - 80#32) stkLoN ⋆
            (WordsAt sp16 stkHi1 ⋆ (WordsAt wsPtr (setSlotWords ws (mopDst h) out) ⋆ R))) →
          Fall dN.dmem →
          Eventually verifyStep post ⟨dN, Int64.ofNat 0x8dc⟩ := by
        intro dN stkLoN out hloNL hoL hResM hResFr hspN hmemN hFN
        let ws' := setSlotWords ws (mopDst h) out
        have hws'L : ws'.length = 96 := setSlotWords_len hwsL hoL hdLt
        have hslotM' : ∀ j : Fin 12, slotM ws' j.val = mopStepFp (fun i => slotM ws i.val) h j := by
          intro j
          rw [slotM_setSlotWords hwsL hoL hdLt j.isLt]
          have hneB : (h == 0xffff#16) = false := beq_false_of_ne hneFF
          unfold mopStepFp
          simp only [hneB, Bool.false_eq_true, ↓reduceIte]
          by_cases hji : j.val = mopDst h
          · rw [ite_eq_left hji, beq_iff_eq.mpr hji, ite_eq_left rfl]
            simpa only [mopStepFp, hneB, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true] using hResM
          · rw [ite_eq_right hji, beq_false_of_ne hji, ite_eq_right (by decide)]
        have hfr' : ∀ j : Fin 12, mopStepFrozen fr h j = true → slotVal ws' j.val < p256 := by
          intro j hfj
          unfold mopStepFrozen at hfj
          rw [ite_eq_right hneFF] at hfj
          by_cases hji : j.val = mopDst h
          · rw [ite_eq_left hji, decide_eq_true_eq] at hfj
            unfold slotVal
            rw [slotWords_setSlotWords hwsL hoL hdLt j.isLt, ite_eq_left hji]
            exact hResFr hfj
          · rw [ite_eq_right hji] at hfj
            unfold slotVal
            rw [slotWords_setSlotWords hwsL hoL hdLt j.isLt, ite_eq_right hji]
            exact hFr j hfj
        refine ih progNext dN stkLoN stkHi1 ws' (mopStepFrozen fr h) hrestValid (by omega)
          (by simp at hpRo ⊢; omega) hloNL hstkHi1L hws'L (by simp [stkHi1, hRa]) (by simp [stkHi1])
          (by simp [stkHi1, hWs]) hfr' hspN hmemN hFN.2.2 hFN.2.1 hFN.1
          fun d' stkLo' stkHi' ws'' hlo'L hhi'L hws''L hM'' hFr'' hTouch'' hsp' hmem' hro' hF' => ?_
        refine hpost d' stkLo' stkHi' ws'' hlo'L hhi'L hws''L ?_ ?_ ?_ hsp' hmem' hro' hF'
        · intro i
          rw [hM'' i]
          simp only [mopEvalFp, List.foldl_cons]
          have hfeq : (fun j : Fin 12 => slotM ws' j.val) = mopStepFp (fun j => slotM ws j.val) h :=
            funext hslotM'
          rw [hfeq]
        · intro i hfi
          exact hFr'' i (by simpa [mopEvalFrozen, List.foldl_cons] using hfi)
        · intro i hnt
          unfold mopTouches at hnt
          rw [List.any_cons, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hnt
          have hne : mopDst h ≠ i.val := hnt.1.resolve_left hneFF
          have hnt2 : mopTouches (h2 :: rest2) i.val = false := hnt.2
          rw [hTouch'' i hnt2, slotWords_setSlotWords hwsL hoL hdLt i.isLt,
            ite_eq_right (Ne.symm hne)]
      have hrejoin : ∀ (dm : Mem 32) (out : List (BitVec 32)), out.length = 8 →
          (dm =⋆ WordsAt dPtr out ⋆ wsRest) →
          (dm =⋆ WordsAt (sp16 - 80#32) stkLo ⋆
            (WordsAt sp16 stkHi1 ⋆ (WordsAt wsPtr (setSlotWords ws (mopDst h) out) ⋆ R))) := by
        intro dm out hoL hm
        rw [← Std.ExtHashMap.sep_assoc, wordsAt_ws_rejoin hwsL hoL hdLt] at hm
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr (setSlotWords ws (mopDst h) out))
          (WordsAt (sp16 - 80#32) stkLo) (WordsAt sp16 stkHi1 ⋆ R)
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr (setSlotWords ws (mopDst h) out))
          (WordsAt sp16 stkHi1) R
        rw [h1, h2] at hm
        exact hm
      have ha0Eq : BitVec.ofNat 32 (32 * mopDst h) + wsPtr = dPtr := BitVec.add_comm ..
      have ha1Eq : BitVec.ofNat 32 (32 * mopS1 h) + wsPtr = s1Ptr := BitVec.add_comm ..
      have ha2Eq : BitVec.ofNat 32 (32 * mopS2 h) + wsPtr = s2Ptr := BitVec.add_comm ..
      refine verifyStep_beq (pc := 0x90e) (sz := 2) (tgt := 0x926) (rs1 := .x15) (rs2 := .x0)
        (off := 24) (by decide) (by decide) (by decide) (by decide) ?_
      vreg_norm
      rw [hDecOp]
      have hopLt16 : mopOp h < 16 := by unfold mopOp; have := h.isLt; omega
      by_cases hop0 : mopOp h = 0
      · rw [ite_eq_left (by rw [hop0])]
        refine verifyStep_jal (pc := 0x926) (sz := 4) (tgt := 0x0f8) (rd := .x1) (off := -2094)
          (by decide) (by decide) (by decide) (by decide) ?_
        have hmemMul : dm1 =⋆ WordsAt (sp16 - 80#32) stkLo ⋆
          (WordsAt dPtr (slotWords ws (mopDst h)) ⋆
            ((WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
              WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1))) (ws.drop (8 * (mopDst h +
                1)))) ⋆
             (WordsAt sp16 stkHi1 ⋆ R))) := by
          dsimp only [wsRest] at hmemDst
          have h1 := Std.ExtHashMap.sep_comm_l
            (WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
             WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1))) (ws.drop (8 * (mopDst h + 1))))
            (WordsAt (sp16 - 80#32) stkLo) (WordsAt sp16 stkHi1 ⋆ R)
          have h2 := Std.ExtHashMap.sep_comm_l (WordsAt dPtr (slotWords ws (mopDst h)))
            (WordsAt (sp16 - 80#32) stkLo)
            ((WordsAt wsPtr (ws.take (8 * mopDst h)) ⋆
              WordsAt (wsPtr + BitVec.ofNat 32 (32 * (mopDst h + 1))) (ws.drop (8 * (mopDst h +
                1)))) ⋆
             (WordsAt sp16 stkHi1 ⋆ R))
          rw [h1, h2] at hmemDst
          exact hmemDst
        refine eventually_verifyStep_join (fe_mul_spec (retPc := 0x92a)
          (dst := dPtr) (a := s1Ptr) (b := s2Ptr)
          (aWs := slotWords ws (mopS1 h)) (bWs := slotWords ws (mopS2 h))
          (slotWords_len hwsL hs1Lt) (slotWords_len hwsL hs2Lt) (slotWords_len hwsL hdLt) hloL
          (by decide) (by decide) hspGe hspAl (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by rcases hdisjWs_stk with h | h <;> omega)
          (by rcases hdisjWs_stk with h | h <;> omega) hFallSlot hFallStkLo
          (by vreg_norm) (by vreg_norm; exact hsp)
          (by vreg_norm; rw [hDecD, ha0Eq]) (by vreg_norm; rw [hDecS1, ha1Eq])
          (by vreg_norm; rw [hDecS2, ha2Eq]) (hslotHas _ hs1Lt) (hslotHas _ hs2Lt)
          hmemMul hF1 fun d2 out stkLo2 hoL hlo2L houtEq hsp2 _ hmem2 hF2 => ?_)
        refine verifyStep_jal (pc := 0x92a) (sz := 2) (tgt := 0x8dc) (rd := .x0) (off := -78)
          (by decide) (by decide) (by decide) (by decide) ?_
        have hmem2Re : d2.dmem =⋆ WordsAt (sp16 - 80#32) stkLo2 ⋆
            (WordsAt sp16 stkHi1 ⋆ (WordsAt wsPtr (setSlotWords ws (mopDst h) out) ⋆ R)) := by
          rw [← Std.ExtHashMap.sep_assoc (WordsAt dPtr out),
            wordsAt_ws_rejoin hwsL hoL hdLt] at hmem2
          have hc := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr (setSlotWords ws (mopDst h) out))
            (WordsAt sp16 stkHi1) R
          rw [hc] at hmem2
          exact hmem2
        refine hLoopCont _ stkLo2 out hlo2L hoL ?_ (fun hge => by omega)
          (by vreg_norm; exact hsp2) hmem2Re hF2
        have hM : toFp (evalWords32 out) * toFp p256RInv =
            slotM ws (mopS1 h) * slotM ws (mopS2 h) := by
          have h1 : toFp (evalWords32 out) =
            toFp (montMul (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h))) := by
            apply Fin.ext
            change evalWords32 out % p256 = montMul (slotVal ws (mopS1 h)) (slotVal ws (mopS2 h)) %
              p256
            dsimp only [slotVal]
            rw [houtEq]
            unfold montMul p256MontMul
            rw [Nat.mod_mod]
          rw [h1, toFp_montMul]; rfl
        simpa [mopStepFp, hneFF, hop0, Nat.mod_eq_of_lt hs1Lt, Nat.mod_eq_of_lt hs2Lt] using hM
      · rw [ite_eq_right (by
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact hop0 h1)]
        exact exec_ops_dispatch_ge1 hloL hwsL hneFF hdLt hs1Lt hs2Lt hop0 hopLt16 hwsAl hwsFit
          hwsRo hFallSlot (by vreg_norm; exact hsp) (by vreg_norm; rw [hDecD, ha0Eq])
          (by vreg_norm; rw [hDecS1, ha1Eq]) (by vreg_norm; rw [hDecS2, ha2Eq])
          (by vreg_norm) hslotHas hmemDst hF1.2.1 hF1 hLoopCont

/-- Full specification of `exec_ops` (`0x8d4..0x93c`) on a 96-word workspace `ws` using
96 bytes of stack `[sp - 96, sp)` (`16 B` self + `80 B` `fe_mul`). -/
theorem exec_ops_spec {d : MachineData 32} {progPtr wsPtr sp : BitVec 32}
    {hs : List (BitVec 16)} {stkOld ws : List (BitVec 32)} {retPc : Nat}
    {fr : Fin 12 → Bool} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hvalid : mopProgValid hs = true) (hstkLen : stkOld.length = 24) (hwsLen : ws.length = 96)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hpAl : progPtr.toNat % 2 = 0)
    (hpRo : 0x0b9c ≤ progPtr.toNat ∧ progPtr.toNat + 2 * hs.length ≤ 0x0d24)
    (hspGe : 96 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0) (hwsAl : wsPtr.toNat % 4 = 0)
    (hspRo : 0x0d24 ≤ (sp - 96#32).toNat ∧ (sp - 96#32).toNat + 96 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hdisjWs_stk : (sp - 96#32).toNat + 96 ≤ wsPtr.toNat ∨
      wsPtr.toNat + 384 ≤ (sp - 96#32).toNat)
    (hFstk : FramePreserved (sp - 96#32) 24 F) (hFws : FramePreserved wsPtr 96 F)
    (hFr : ∀ i : Fin 12, fr i = true → slotVal ws i.val < p256)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = progPtr) (ha1 : d.regs.get .x11 = wsPtr)
    (hmem : d.dmem =⋆ WordsAt (sp - 96#32) stkOld ⋆ (WordsAt wsPtr ws ⋆ R))
    (hHasH : MemHasHalfs d.dmem progPtr hs) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' ws' : List (BitVec 32)),
      stk'.length = 24 → ws'.length = 96 →
      (∀ i : Fin 12, slotM ws' i.val = mopEvalFp hs (fun j => slotM ws j.val) i) →
      (∀ i : Fin 12, mopEvalFrozen hs fr i = true → slotVal ws' i.val < p256) →
      (∀ i : Fin 12, mopTouches hs i.val = false → slotWords ws' i.val = slotWords ws i.val) →
      d'.regs.get .x2 = sp →
      (d'.dmem =⋆ WordsAt (sp - 96#32) stk' ⋆ (WordsAt wsPtr ws' ⋆ R)) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x8d4⟩ := by
  let sp16 := sp - 16#32
  have hsp96Eq : sp16 - 80#32 = sp - 96#32 := by
    simp only [sp16, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have hsp16Nat : sp16.toNat = sp.toNat - 16 := by
    simp only [sp16, BitVec.toNat_sub, show (16#32 : BitVec 32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hsp96Nat : (sp - 96#32).toNat = sp.toNat - 96 := by
    simp only [BitVec.toNat_sub, show (96#32 : BitVec 32).toNat = 96 by decide]
    have := sp.isLt; omega
  have hsp16Al : sp16.toNat % 4 = 0 := by omega
  have hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hspAdd80 : sp - 96#32 + 80#32 = sp16 := by
    rw [← hsp96Eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-80#32 : BitVec 32) + 80#32 = 0#32 by decide, BitVec.add_zero]
  have hstkSplit : WordsAt (sp - 96#32) stkOld =
      WordsAt (sp - 96#32) (stkOld.take 20) ⋆ WordsAt sp16 (stkOld.drop 20) := by
    have h := WordsAt_append (sp - 96#32) (stkOld.take 20) (stkOld.drop 20) (by simp [hstkLen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 20 ≤ stkOld.length)] at h
    simpa [show BitVec.ofNat 32 (4 * 20) = 80#32 by decide, hspAdd80] using h
  rw [hstkSplit, Std.ExtHashMap.sep_assoc] at hmem
  have hmemHi : d.dmem =⋆ WordsAt sp16 (stkOld.drop 20) ⋆
      (WordsAt (sp - 96#32) (stkOld.take 20) ⋆ (WordsAt wsPtr ws ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 96#32) (stkOld.take 20))
      (WordsAt sp16 (stkOld.drop 20)) (WordsAt wsPtr ws ⋆ R)
    exact h ▸ hmem
  let Fall : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm ∧ MemHasHalfs dm progPtr hs
  have hFallHi : FramePreserved sp16 4 Fall :=
    framePreserved_and (fun dm a v h h1 h2 => hFstk dm a v h (by omega) (by omega)) <|
      framePreserved_and (framePreserved_rodata (by omega) (by omega))
        (framePreserved_hasHalfs hsp16Fit (by omega) (Or.inr (by omega)))
  refine verifyStep_alu (pc := 0x8d4) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-16)))
    (by decide) rfl ?_
  have hsp1 : (execAluOp 0x8d4 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x2 = sp16 := by
    vreg_norm; rw [hsp, bv32_sub16_m]
  refine verifyStep_sw_wordsAt (pc := 0x8d6) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 0)
    (base := sp16) (ws := stkOld.drop 20) (i := 0) (by decide) hmemHi (by simp [hstkLen])
    (by simp [hstkLen]) (by rw [hsp1, bv32_add_zero_i64]; simp)
    (aligned_base_idx (k := 0) hsp16Al (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hF1 : Fall dm1 := hdm1 ▸ framePreserved_idx_m hFallHi hsp16Fit (by decide) ⟨hFd, hro, hHasH⟩
  refine verifyStep_sw_wordsAt (pc := 0x8d8) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 4)
    (base := sp16) (i := 1) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos4]) (aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hF2 : Fall dm2 := hdm2 ▸ framePreserved_idx_m hFallHi hsp16Fit (by decide) hF1
  refine verifyStep_sw_wordsAt (pc := 0x8da) (sz := 2) (rs2 := .x11) (rs1 := .x2) (off := 8)
    (base := sp16) (i := 2) (by decide) hmem2 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos8]) (aligned_base_idx (k := 2) hsp16Al (by omega)) ?_
  intro dm3 hdm3 hmem3
  have hF3 : Fall dm3 := hdm3 ▸ framePreserved_idx_m hFallHi hsp16Fit (by decide) hF2
  have hra1 : (execAluOp 0x8d4 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x1 =
      BitVec.ofNat 32 retPc := by vreg_norm; exact hra
  have ha01 : (execAluOp 0x8d4 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x10 = progPtr := by
    vreg_norm; exact ha0
  have ha11 : (execAluOp 0x8d4 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x11 = wsPtr := by
    vreg_norm; exact ha1
  rw [hra1, ha01, ha11] at hmem3
  let stkHi0 := (((stkOld.drop 20).set 0 (BitVec.ofNat 32 retPc)).set 1 progPtr).set 2 wsPtr
  have hstkHi0L : stkHi0.length = 4 := by simp [stkHi0, hstkLen]
  have hmemLoop : dm3 =⋆ WordsAt (sp16 - 80#32) (stkOld.take 20) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws ⋆ R)) := by
    rw [hsp96Eq]
    have h := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt (sp -
      96#32) (stkOld.take 20))
      (WordsAt wsPtr ws ⋆ R)
    exact h ▸ hmem3
  refine exec_ops_loop (sp16 := sp16) (wsPtr := wsPtr) (retPc := retPc) hretEven hretLt
    (by omega) hsp16Al hwsAl (by rw [hsp96Eq]; exact hspRo) hwsRo
    (by rw [hsp96Eq]; exact hdisjWs_stk) (by rw [hsp96Eq]; exact hFstk) hFws hs progPtr _
    (stkOld.take 20) stkHi0 ws fr hvalid hpAl hpRo (by simp [hstkLen]) hstkHi0L hwsLen
    (by simp [stkHi0]) (by simp [stkHi0]) (by simp [stkHi0]) hFr hsp1 hmemLoop hF3.2.2 hF3.2.1
    hF3.1 fun d' stkLo' stkHi' ws' hlo'L hhi'L hws'L hM' hFr' hTouch' hsp' hmem' hro' hF' => ?_
  have hstkRe : WordsAt (sp - 96#32) stkLo' ⋆ WordsAt sp16 stkHi' =
      WordsAt (sp - 96#32) (stkLo' ++ stkHi') := by
    have h := WordsAt_append (sp - 96#32) stkLo' stkHi' (by simp [hlo'L, hhi'L])
    rw [hlo'L, show BitVec.ofNat 32 (4 * 20) = 80#32 by decide, hspAdd80] at h
    exact h.symm
  rw [hsp96Eq, ← Std.ExtHashMap.sep_assoc, hstkRe] at hmem'
  have hspBack : sp16 + 16#32 = sp := by
    have := bv32_sub16_add16_m sp
    rwa [show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide] at this
  exact hpost d' (stkLo' ++ stkHi') ws' (by simp [hlo'L, hhi'L]) hws'L hM' hFr' hTouch'
    (hsp'.trans hspBack) hmem' hro' hF'

/-! ## 4. Algebraic Specs of the 5 `.rodata` Micro-Op Programs -/

theorem progQcheck_valid : mopProgValid progQcheckHalfs = true := by decide
theorem progDbl_valid : mopProgValid progDblHalfs = true := by decide
theorem progAddP1_valid : mopProgValid progAddP1Halfs = true := by decide
theorem progAddP2_valid : mopProgValid progAddP2Halfs = true := by decide
theorem progCmpx_valid : mopProgValid progCmpxHalfs = true := by decide

private structure MopState where
  r0 : Fin p256
  r1 : Fin p256
  r2 : Fin p256
  r3 : Fin p256
  r4 : Fin p256
  r5 : Fin p256
  r6 : Fin p256
  r7 : Fin p256
  r8 : Fin p256
  r9 : Fin p256
  r10 : Fin p256
  r11 : Fin p256

private def MopState.ofFn (st : Fin 12 → Fin p256) : MopState :=
  ⟨st 0, st 1, st 2, st 3, st 4, st 5, st 6, st 7, st 8, st 9, st 10, st 11⟩

private def MopState.get (m : MopState) (i : Fin 12) : Fin p256 :=
  match i.val with
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3
  | 4 => m.r4 | 5 => m.r5 | 6 => m.r6 | 7 => m.r7
  | 8 => m.r8 | 9 => m.r9 | 10 => m.r10 | _ => m.r11

private def MopState.set (m : MopState) (d : Nat) (v : Fin p256) : MopState :=
  match d with
  | 0 => { m with r0 := v } | 1 => { m with r1 := v }
  | 2 => { m with r2 := v } | 3 => { m with r3 := v }
  | 4 => { m with r4 := v } | 5 => { m with r5 := v }
  | 6 => { m with r6 := v } | 7 => { m with r7 := v }
  | 8 => { m with r8 := v } | 9 => { m with r9 := v }
  | 10 => { m with r10 := v } | 11 => { m with r11 := v }
  | _ => m

private theorem MopState.get_ofFn (st : Fin 12 → Fin p256) :
    (MopState.ofFn st).get = st := by
  funext i
  rcases i with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals rfl

private theorem MopState.get_set (m : MopState) (d : Nat) (v : Fin p256) (i : Fin 12) :
    (m.set d v).get i = if i.val == d then v else m.get i := by
  rcases i with ⟨k, hk⟩
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    (rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega) <;>
    simp [MopState.set, MopState.get]

private noncomputable def mopStepState (m : MopState) (h : BitVec 16) : MopState :=
  if h == 0xffff#16 then m
  else
    let d := mopDst h
    let s1 : Fin 12 := ⟨mopS1 h % 12, Nat.mod_lt _ (by decide)⟩
    let s2 : Fin 12 := ⟨mopS2 h % 12, Nat.mod_lt _ (by decide)⟩
    let df : Fin 12 := ⟨d % 12, Nat.mod_lt _ (by decide)⟩
    let v :=
      if mopOp h == 0 then m.get s1 * m.get s2
      else if mopOp h == 1 then m.get s1 + m.get s2
      else if mopOp h == 2 then m.get s1 - m.get s2
      else if mopOp h == 3 then m.get s1 * toFp ((p256 + 1) / 2)
      else m.get df
    m.set d v

private theorem mopEvalFp_eq_state (hs : List (BitVec 16)) (m : MopState) :
    mopEvalFp hs m.get = (hs.foldl mopStepState m).get := by
  induction hs generalizing m with
  | nil => rfl
  | cons h rest ih =>
    simp only [mopEvalFp, List.foldl_cons]
    have hstep : mopStepFp m.get h = (mopStepState m h).get := by
      funext i
      unfold mopStepFp mopStepState
      by_cases hff : (h == 0xffff#16) = true
      · simp [hff]
      · simp only [hff]
        exact (MopState.get_set m (mopDst h) _ i).symm
    rw [hstep]
    exact ih (mopStepState m h)

private theorem mopEvalFp_ofFn (hs : List (BitVec 16)) (st : Fin 12 → Fin p256) :
    mopEvalFp hs st = (hs.foldl mopStepState (MopState.ofFn st)).get := by
  have h := mopEvalFp_eq_state hs (MopState.ofFn st)
  rwa [MopState.get_ofFn] at h

private theorem mopStepState_mul (m : MopState) (h : BitVec 16) (d s1 s2 : Nat)
    (hne : (h == 0xffff#16) = false) (hop : mopOp h = 0)
    (hd : mopDst h = d) (h1 : mopS1 h = s1) (h2 : mopS2 h = s2)
    (hs1 : s1 < 12) (hs2 : s2 < 12) :
    mopStepState m h = m.set d (m.get ⟨s1, hs1⟩ * m.get ⟨s2, hs2⟩) := by
  unfold mopStepState
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hop, hd, h1, h2, beq_self_eq_true,
    Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2]

private theorem mopStepState_add (m : MopState) (h : BitVec 16) (d s1 s2 : Nat)
    (hne : (h == 0xffff#16) = false) (hop : mopOp h = 1)
    (hd : mopDst h = d) (h1 : mopS1 h = s1) (h2 : mopS2 h = s2)
    (hs1 : s1 < 12) (hs2 : s2 < 12) :
    mopStepState m h = m.set d (m.get ⟨s1, hs1⟩ + m.get ⟨s2, hs2⟩) := by
  unfold mopStepState
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hop, hd, h1, h2,
    Nat.reduceBEq, beq_self_eq_true, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2]

private theorem mopStepState_sub (m : MopState) (h : BitVec 16) (d s1 s2 : Nat)
    (hne : (h == 0xffff#16) = false) (hop : mopOp h = 2)
    (hd : mopDst h = d) (h1 : mopS1 h = s1) (h2 : mopS2 h = s2)
    (hs1 : s1 < 12) (hs2 : s2 < 12) :
    mopStepState m h = m.set d (m.get ⟨s1, hs1⟩ - m.get ⟨s2, hs2⟩) := by
  unfold mopStepState
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hop, hd, h1, h2,
    Nat.reduceBEq, beq_self_eq_true, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2]

private theorem mopStepState_hlv (m : MopState) (h : BitVec 16) (d s1 : Nat)
    (hne : (h == 0xffff#16) = false) (hop : mopOp h = 3)
    (hd : mopDst h = d) (h1 : mopS1 h = s1) (hs1 : s1 < 12) :
    mopStepState m h = m.set d (m.get ⟨s1, hs1⟩ * toFp ((p256 + 1) / 2)) := by
  unfold mopStepState
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hop, hd, h1,
    Nat.reduceBEq, beq_self_eq_true, Nat.mod_eq_of_lt hs1]

private theorem mopStepState_frz (m : MopState) (h : BitVec 16) (d : Nat)
    (hne : (h == 0xffff#16) = false) (hop : mopOp h = 4)
    (hd : mopDst h = d) (hdt : d < 12) :
    mopStepState m h = m.set d (m.get ⟨d, hdt⟩) := by
  unfold mopStepState
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hop, hd, Nat.reduceBEq, Nat.mod_eq_of_lt hdt]

private theorem mopStepState_end (m : MopState) : mopStepState m 0xffff#16 = m := by
  unfold mopStepState; simp

theorem progQcheck_eval (st : Fin 12 → Fin p256) :
    mopEvalFp progQcheckHalfs st 0 = st 10 * st 10 ∧
    mopEvalFp progQcheckHalfs st 1 = st 9 * st 9 * st 9 - (st 9 + st 9 + st 9) + st 4 := by
  rw [mopEvalFp_ofFn]
  unfold progQcheckHalfs
  simp only [List.foldl_cons, List.foldl_nil]
  rw [mopStepState_mul _ 0x00aa#16 0 10 10 (by decide) (by decide) (by decide) (by decide) (by
    decide) (by decide) (by decide)]
  rw [mopStepState_frz _ 0x4000#16 0 (by decide) (by decide) (by decide) (by decide)]
  rw [mopStepState_mul _ 0x0199#16 1 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_mul _ 0x0119#16 1 1 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_add _ 0x1299#16 2 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_add _ 0x1229#16 2 2 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_sub _ 0x2112#16 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_add _ 0x1114#16 1 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rw [mopStepState_frz _ 0x4110#16 1 (by decide) (by decide) (by decide) (by decide)]
  rw [mopStepState_end]
  exact ⟨rfl, rfl⟩

theorem progQcheck_frozen :
    mopEvalFrozen progQcheckHalfs (fun _ => false) 0 = true ∧
    mopEvalFrozen progQcheckHalfs (fun _ => false) 1 = true := by decide

theorem progQcheck_untouched :
    mopTouches progQcheckHalfs 9 = false ∧ mopTouches progQcheckHalfs 10 = false ∧
    mopTouches progQcheckHalfs 11 = false ∧ mopTouches progQcheckHalfs 6 = false ∧
    mopTouches progQcheckHalfs 7 = false ∧ mopTouches progQcheckHalfs 8 = false := by decide

theorem toFp_val_self (a : Fin p256) : toFp a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

/-- `prog_dbl` computes `jacDouble` on slots `0, 1, 2` (exact match in `Fin p256`). -/
theorem progDbl_jacDouble (st : Fin 12 → Fin p256) :
    let P : JacPt := ⟨(st 0).val, (st 1).val, (st 2).val⟩
    let Q := jacDouble P
    mopEvalFp progDblHalfs st 0 = toFp Q.X ∧
    mopEvalFp progDblHalfs st 1 = toFp Q.Y ∧
    mopEvalFp progDblHalfs st 2 = toFp Q.Z := by
  dsimp only [jacDouble]
  rw [mopEvalFp_ofFn]
  let X := st 0
  let Y := st 1
  let Z := st 2
  let i2 := toFp ((p256 + 1) / 2)
  have h2i : (2 : Fin p256) * i2 = 1 := by
    have h := toFp_two_mul_inv2
    rwa [show toFp 2 = 2 by decide] at h
  let v1 := Y + Y
  let v2 := Z * Z
  let v3 := v1 * v1
  let v4 := Z * Y
  let z3 := v4 + v4
  let v6 := X + v2
  let v7 := X - v2
  let v8 := v7 + v7
  let v9 := v8 + v7
  let v10 := v3 * v3
  let M := v6 * v9
  let S := v3 * X
  let v13 := M * M
  let v14 := S + S
  let x3 := v13 - v14
  let v16 := S - x3
  let v17 := v16 * M
  let v18 := v10 * i2
  let y3 := v17 - v18
  have hfold : progDblHalfs.foldl mopStepState (MopState.ofFn st) =
      { MopState.ofFn st with r0 := x3, r1 := y3, r2 := z3, r5 := v17, r6 := v14, r7 := M, r8 :=
        v18 } := by
    unfold progDblHalfs
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mopStepState_add _ 0x1511#16 5 1 1 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0622#16 6 2 2 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0555#16 5 5 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0221#16 2 2 1 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_add _ 0x1222#16 2 2 2 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_add _ 0x1706#16 7 0 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2606#16 6 0 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_add _ 0x1866#16 8 6 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_add _ 0x1686#16 6 8 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0855#16 8 5 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0776#16 7 7 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0550#16 5 5 0 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0077#16 0 7 7 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_add _ 0x1655#16 6 5 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2006#16 0 0 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2550#16 5 5 0 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0557#16 5 5 7 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_hlv _ 0x3880#16 8 8 (by decide) (by decide) (by decide) (by decide) (by
      decide)]
    rw [mopStepState_sub _ 0x2158#16 1 5 8 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_end]
    rfl
  rw [hfold]
  change x3 = toFp (jacDouble ⟨(st 0).val, (st 1).val, (st 2).val⟩).X ∧
    y3 = toFp (jacDouble ⟨(st 0).val, (st 1).val, (st 2).val⟩).Y ∧
    z3 = toFp (jacDouble ⟨(st 0).val, (st 1).val, (st 2).val⟩).Z
  dsimp only [jacDouble, x3, y3, z3, v17, v18, v16, v14, v13, S, M, v10, v9, v8, v7, v6, v4, v3,
    v2, v1, X, Y, Z, i2]
  simp only [toFp_add, toFp_sub, toFp_mul, toFp_sqr, toFp_val_self]
  refine ⟨by grobner, by grobner, by grobner⟩

theorem progDbl_untouched :
    mopTouches progDblHalfs 3 = false ∧ mopTouches progDblHalfs 4 = false ∧
    mopTouches progDblHalfs 9 = false ∧ mopTouches progDblHalfs 10 = false ∧
    mopTouches progDblHalfs 11 = false := by decide

theorem progAddP1_eval (st : Fin 12 → Fin p256) :
    mopEvalFp progAddP1Halfs st 6 = st 3 * (st 2 * st 2) - st 0 ∧
    mopEvalFp progAddP1Halfs st 7 = st 4 * (st 2 * (st 2 * st 2)) - st 1 := by
  rw [mopEvalFp_ofFn]
  let z2 := st 2 * st 2
  let h6 := st 3 * z2 - st 0
  let r7 := st 2 * z2 * st 4 - st 1
  have hfold : progAddP1Halfs.foldl mopStepState (MopState.ofFn st) =
      { MopState.ofFn st with r5 := z2, r6 := h6, r7 := r7 } := by
    unfold progAddP1Halfs
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mopStepState_mul _ 0x0522#16 5 2 2 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0635#16 6 3 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2660#16 6 6 0 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_frz _ 0x4660#16 6 (by decide) (by decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0725#16 7 2 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0774#16 7 7 4 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2771#16 7 7 1 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_frz _ 0x4770#16 7 (by decide) (by decide) (by decide) (by decide)]
    rw [mopStepState_end]
    rfl
  rw [hfold]
  change h6 = st 3 * (st 2 * st 2) - st 0 ∧ r7 = st 4 * (st 2 * (st 2 * st 2)) - st 1
  dsimp only [h6, r7, z2]
  refine ⟨by grobner, by grobner⟩

theorem progAddP1_frozen :
    mopEvalFrozen progAddP1Halfs (fun _ => false) 6 = true ∧
    mopEvalFrozen progAddP1Halfs (fun _ => false) 7 = true := by decide

theorem progAddP1_untouched :
    mopTouches progAddP1Halfs 0 = false ∧ mopTouches progAddP1Halfs 1 = false ∧
    mopTouches progAddP1Halfs 2 = false ∧ mopTouches progAddP1Halfs 3 = false ∧
    mopTouches progAddP1Halfs 4 = false ∧ mopTouches progAddP1Halfs 9 = false ∧
    mopTouches progAddP1Halfs 10 = false ∧ mopTouches progAddP1Halfs 11 = false := by decide

/-- `prog_add_p2` computes `jacAdd P ⟨x2, y2, 1⟩` when `st 6 = H ≠ 0` and `st 7 = R_`. -/
theorem progAddP2_jacAdd (st : Fin 12 → Fin p256) (x2 y2 : Nat)
    (hZ1 : st 2 ≠ 0) (hH : st 6 = toFp x2 * st 2 ^ 2 - st 0)
    (hR : st 7 = toFp y2 * st 2 ^ 3 - st 1) (hHne : st 6 ≠ 0) :
    let P : JacPt := ⟨(st 0).val, (st 1).val, (st 2).val⟩
    let Q : JacPt := ⟨x2, y2, 1⟩
    let S := jacAdd P Q
    mopEvalFp progAddP2Halfs st 0 = toFp S.X ∧
    mopEvalFp progAddP2Halfs st 1 = toFp S.Y ∧
    mopEvalFp progAddP2Halfs st 2 = toFp S.Z := by
  have hZ1n : (st 2).val % p256 ≠ 0 := fun h0 => by
    have h1 := toFp_eq_zero_iff.mpr h0
    rw [toFp_val_self] at h1
    exact hZ1 h1
  have hHval : toFp (fpSub (fpMul x2 (fpSqr (st 2).val)) (fpMul (st 0).val (fpSqr 1))) = st 6 := by
    simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_val_self, hH]
    have h1 : toFp 1 = 1 := by decide
    rw [h1]; grobner
  have hHnat : fpSub (fpMul x2 (fpSqr (st 2).val)) (fpMul (st 0).val (fpSqr 1)) ≠ 0 := by
    intro h0
    rw [h0] at hHval
    exact hHne (by rw [← hHval]; decide)
  have hZ1b : ((st 2).val % p256 == 0) = false := beq_false_of_ne hZ1n
  have h1b : ((1 : Nat) % p256 == 0) = false := by decide
  have hHb : (fpSub (fpMul x2 (fpSqr (st 2).val)) (fpMul (st 0).val (fpSqr 1)) == 0) = false :=
    beq_false_of_ne hHnat
  rw [mopEvalFp_ofFn]
  let X1 := st 0
  let Y1 := st 1
  let Z1 := st 2
  let H := st 6
  let R_ := st 7
  let z3 := H * Z1
  let h2 := H * H
  let h3 := h2 * H
  let u1h2 := X1 * h2
  let x3 := R_ * R_ - h3 - u1h2 - u1h2
  let t6 := (u1h2 - x3) * R_
  let t8 := h3 * Y1
  let y3 := t6 - t8
  have hfold : progAddP2Halfs.foldl mopStepState (MopState.ofFn st) =
      { MopState.ofFn st with r0 := x3, r1 := y3, r2 := z3, r3 := u1h2, r5 := h2, r6 := t6, r8 :=
        t8 } := by
    unfold progAddP2Halfs
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mopStepState_mul _ 0x0262#16 2 6 2 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0566#16 5 6 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0856#16 8 5 6 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0305#16 3 0 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0077#16 0 7 7 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2008#16 0 0 8 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2003#16 0 0 3 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2003#16 0 0 3 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2630#16 6 3 0 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0667#16 6 6 7 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0881#16 8 8 1 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_sub _ 0x2168#16 1 6 8 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_end]
    rfl
  rw [hfold]
  change x3 = toFp (jacAdd ⟨(st 0).val, (st 1).val, (st 2).val⟩ ⟨x2, y2, 1⟩).X ∧
    y3 = toFp (jacAdd ⟨(st 0).val, (st 1).val, (st 2).val⟩ ⟨x2, y2, 1⟩).Y ∧
    z3 = toFp (jacAdd ⟨(st 0).val, (st 1).val, (st 2).val⟩ ⟨x2, y2, 1⟩).Z
  dsimp only [jacAdd]
  rw [ite_eq_right hZ1n, ite_eq_right (by decide : (1 : Nat) % p256 ≠ 0),
    ite_eq_right (fun h => hHnat h.1)]
  dsimp only [jacAddCore, x3, y3, z3, t6, t8, u1h2, h3, h2, X1, Y1, Z1, H, R_]
  simp only [toFp_sub, toFp_mul, toFp_sqr, toFp_val_self]
  have h1 : toFp 1 = 1 := by decide
  rw [h1]
  refine ⟨by grobner, by grobner, by grobner⟩

theorem progAddP2_untouched :
    mopTouches progAddP2Halfs 9 = false ∧ mopTouches progAddP2Halfs 10 = false ∧
    mopTouches progAddP2Halfs 11 = false := by decide

theorem progCmpx_eval (st : Fin 12 → Fin p256) :
    mopEvalFp progCmpxHalfs st 7 = st 11 * st 4 * (st 2 * st 2) := by
  rw [mopEvalFp_ofFn]
  have hfold : progCmpxHalfs.foldl mopStepState (MopState.ofFn st) =
      { MopState.ofFn st with
        r5 := st 2 * st 2, r6 := st 11 * st 4, r7 := st 11 * st 4 * (st 2 * st 2) } := by
    unfold progCmpxHalfs
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mopStepState_mul _ 0x0522#16 5 2 2 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x06b4#16 6 11 4 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_mul _ 0x0765#16 7 6 5 (by decide) (by decide) (by decide) (by decide) (by
      decide) (by decide) (by decide)]
    rw [mopStepState_frz _ 0x4770#16 7 (by decide) (by decide) (by decide) (by decide)]
    rw [mopStepState_end]
    rfl
  rw [hfold]
  rfl

theorem progCmpx_frozen :
    mopEvalFrozen progCmpxHalfs (fun _ => false) 7 = true := by decide

theorem progCmpx_untouched :
    mopTouches progCmpxHalfs 0 = false ∧ mopTouches progCmpxHalfs 1 = false ∧
    mopTouches progCmpxHalfs 2 = false ∧ mopTouches progCmpxHalfs 4 = false ∧
    mopTouches progCmpxHalfs 11 = false := by decide

theorem jacToAff_mk1 {x y : Nat} (hx : x < p256) (hy : y < p256) (h : (AffPt.pt x y).onCurve) :
    jacToAff ⟨x, y, 1⟩ = .pt x y := by
  have heq : ecdsaJacOfAff x y = ⟨x, y, 1⟩ := by
    unfold ecdsaJacOfAff
    simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    rw [ite_eq_right (fun ⟨_, hy0⟩ => onCurve_y_ne_zero h (by rw [hy0]; rfl))]
  rw [← heq]
  exact jacToAff_ofAff hx hy h

theorem jacPtOfSlots_onCurve_double {ws ws' : List (BitVec 32)}
    (hOn : (jacPtOfSlots ws).onCurve) (hZne : slotM ws 2 ≠ 0)
    (h0 : slotM ws' 0 = toFp (jacDouble (jacPtOfSlots ws)).X)
    (h1 : slotM ws' 1 = toFp (jacDouble (jacPtOfSlots ws)).Y)
    (h2 : slotM ws' 2 = toFp (jacDouble (jacPtOfSlots ws)).Z) :
    (jacPtOfSlots ws').onCurve ∧ Slot2Clean ws' ∧
    jacToAff (jacPtOfSlots ws') =
      affAdd (jacToAff (jacPtOfSlots ws)) (jacToAff (jacPtOfSlots ws)) := by
  have hDblOn : (jacDouble (jacPtOfSlots ws)).onCurve := jacDouble_onCurve hOn
  have hDblCan := hDblOn.1
  have hEq : jacPtOfSlots ws' = jacDouble (jacPtOfSlots ws) := by
    unfold jacPtOfSlots
    have hx : (slotM ws' 0).val = (jacDouble (jacPtOfSlots ws)).X := by
      rw [h0, toFp_val_of_lt hDblCan.1]
    have hy : (slotM ws' 1).val = (jacDouble (jacPtOfSlots ws)).Y := by
      rw [h1, toFp_val_of_lt hDblCan.2.1]
    have hz : (slotM ws' 2).val = (jacDouble (jacPtOfSlots ws)).Z := by
      rw [h2, toFp_val_of_lt hDblCan.2.2]
    cases hD : jacDouble (jacPtOfSlots ws) with
    | mk X Y Z =>
      rw [hD] at hx hy hz
      dsimp only at hx hy hz
      rw [hx, hy, hz]
      exact hD.symm
  have hZ0 : (jacPtOfSlots ws).Z % p256 ≠ 0 := by
    intro hz0
    have h1' := toFp_eq_zero_iff.mpr hz0
    exact hZne (by simpa [jacPtOfSlots, toFp_val_self] using h1')
  have hAffC := jacToAff_onCurve hOn
  rw [jacToAff_eq_pair hZ0] at hAffC
  have hyNe : toFp (jacPtOfSlots ws).Y ≠ 0 := by
    intro hy0
    have hpy : fpMul (jacPtOfSlots ws).Y
        (fpMul (fpSqr (fpInv (jacPtOfSlots ws).Z)) (fpInv (jacPtOfSlots ws).Z)) % p256 = 0 := by
      unfold fpMul
      rw [Nat.mod_mod, Nat.mul_mod, toFp_eq_zero_iff.mp hy0, Nat.zero_mul, Nat.zero_mod]
    exact onCurve_y_ne_zero hAffC hpy
  have hZ3ne : (jacDouble (jacPtOfSlots ws)).Z % p256 ≠ 0 := by
    intro hz3
    have hF0 : toFp (jacDouble (jacPtOfSlots ws)).Z = 0 := toFp_eq_zero_iff.mpr hz3
    dsimp only [jacDouble] at hF0
    simp only [toFp_sub, toFp_sqr, toFp_add] at hF0
    have h2yz : (2 : Fin p256) * toFp (jacPtOfSlots ws).Y * toFp (jacPtOfSlots ws).Z = 0 := by
      grobner
    have h2ne : (2 : Fin p256) ≠ 0 := by decide
    have h1' : toFp (jacPtOfSlots ws).Y * toFp (jacPtOfSlots ws).Z = 0 :=
      fp_mul_cancel h2ne (by rw [Fin.mul_zero, ← Fin.mul_assoc]; exact h2yz)
    have h2' : toFp (jacPtOfSlots ws).Z = 0 :=
      fp_mul_cancel hyNe (by rw [Fin.mul_zero]; exact h1')
    exact hZ0 (toFp_eq_zero_iff.mp h2')
  have hClean : Slot2Clean ws' := by
    right
    intro hz
    have hm0 : slotM ws' 2 = 0 := slotM_eq_zero_iff.mpr hz
    rw [h2] at hm0
    exact hZ3ne (toFp_eq_zero_iff.mp hm0)
  rw [hEq]
  exact ⟨hDblOn, hClean, jacDouble_toAff hOn⟩

theorem wordsAt_ws_slice2 {wsPtr : BitVec 32} {ws : List (BitVec 32)} {i : Nat}
    (hws : ws.length = 96) (hi : i + 1 < 12) :
    WordsAt wsPtr ws =
      WordsAt (wsPtr + BitVec.ofNat 32 (32 * i)) ((ws.drop (8 * i)).take 16) ⋆
      (WordsAt wsPtr (ws.take (8 * i)) ⋆
       WordsAt (wsPtr + BitVec.ofNat 32 (32 * (i + 2))) (ws.drop (8 * (i + 2)))) := by
  have h := wordsAt_slice_sep (base := wsPtr) (ws := ws) (off := 8 * i) (len := 16)
    (by omega) (by rw [hws]; decide)
  rw [show 4 * (8 * i) = 32 * i by omega, show 4 * (8 * i + 16) = 32 * (i + 2) by omega,
    show 8 * i + 16 = 8 * (i + 2) by omega] at h
  exact h

theorem set2Slots_eq (ws w0 w1 : List (BitVec 32)) (i : Nat)
    (hws : ws.length = 96) (hw0 : w0.length = 8) (_hw1 : w1.length = 8) (hi : i + 1 < 12) :
    ws.take (8 * i) ++ (w0 ++ w1) ++ ws.drop (8 * (i + 2)) =
      setSlotWords (setSlotWords ws i w0) (i + 1) w1 := by
  unfold setSlotWords
  have hl1 : (ws.take (8 * i)).length = 8 * i := List.length_take_of_le (by omega)
  have hl2 : (ws.take (8 * i) ++ w0).length = 8 * (i + 1) := by
    rw [List.length_append, hl1, hw0]; omega
  have htake1 : (ws.take (8 * i) ++ w0 ++ ws.drop (8 * (i + 1))).take (8 * (i + 1)) =
      ws.take (8 * i) ++ w0 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop1 : (ws.take (8 * i) ++ w0 ++ ws.drop (8 * (i + 1))).drop (8 * (i + 2)) =
      ws.drop (8 * (i + 2)) := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, hl2]
    congr 1; omega
  rw [htake1, hdrop1]
  simp only [List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
