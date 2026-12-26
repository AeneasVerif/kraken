/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Base

/-!
# Utility & Linear Field Subroutines of `ed25519_1core` (`Ed25519_1Bio.Core1Util`)

Assembly-level `Core1Pure` verification (with closed secret-independent PC traces) directly on
certified instruction slices of `ImageDataEd25519.ed25519_1core`:
1. Memory/FIFO helpers: `push8_x18`, `pop_comb_bits`, `zero_w`/`zero_w8`, `copy_w`/`copy_w8`,
`init_p`.
2. Prime-field linear ops (`p25519 = 2^255 - 19`, unrestricted 256-bit inputs, arbitrary aliasing):
   - `fe_add` & `fe_dbl` (0-mis32 Duff's-2x pre-fold, preserving `a0, a1, a2`),
   - `fe_sub` (0-mis32 Duff's-2x pre-fold, preserving `a0, a1, a2`),
   - `.Lfrz_cmov_call` & `fe_freeze` (canonical reduction `< p25519`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Certified Instruction Slices & 1-Shot Kernel Check -/

def core1Push8BodyBlk : List FastEntry := decodeRangeTree core1Tree 0x0dc 4
def core1PcbInitBlk : List FastEntry := decodeRangeTree core1Tree 0x414 2
def core1PcbBodyBlk : List FastEntry := decodeRangeTree core1Tree 0x418 7
def core1ZeroBodyBlk : List FastEntry := decodeRangeTree core1Tree 0x42e 3
def core1CopyBodyBlk : List FastEntry := decodeRangeTree core1Tree 0x82e 5
def core1InitPPreBlk : List FastEntry := decodeRangeTree core1Tree 0x816 4
def core1InitPBodyBlk : List FastEntry := decodeRangeTree core1Tree 0x81e 3
def core1InitPPostBlk : List FastEntry := decodeRangeTree core1Tree 0x826 2
def core1AddPreBlk : List FastEntry := decodeRangeTree core1Tree 0x008 15
def core1AddStep1Blk : List FastEntry := decodeRangeTree core1Tree 0x048 12
def core1AddFullBlk : List FastEntry := decodeRangeTree core1Tree 0x034 20
def core1AddPostBlk : List FastEntry := decodeRangeTree core1Tree 0x066 5
def core1AddSubRetBlk : List FastEntry := decodeRangeTree core1Tree 0x068 4
def core1SubPreBlk : List FastEntry := decodeRangeTree core1Tree 0x074 16
def core1SubStep1Blk : List FastEntry := decodeRangeTree core1Tree 0x0b6 12
def core1SubFullBlk : List FastEntry := decodeRangeTree core1Tree 0x0a2 20
def core1FrzPreBlk : List FastEntry := decodeRangeTree core1Tree 0x70a 9
def core1FrzPropBlk : List FastEntry := decodeRangeTree core1Tree 0x720 6
def core1FrzMidBlk : List FastEntry := decodeRangeTree core1Tree 0x730 3
def core1FrzP2Blk : List FastEntry := decodeRangeTree core1Tree 0x736 6
def core1FrzPreCmovBlk : List FastEntry := decodeRangeTree core1Tree 0x748 2
def core1FrzPostBlk : List FastEntry := decodeRangeTree core1Tree 0x750 4
def core1FrzCmovBlk : List FastEntry := decodeRangeTree core1Tree 0x75e 8

private def eqFastOp : FastOp → FastOp → Bool
  | .add a b c, .add a' b' c' | .sub a b c, .sub a' b' c' | .and_ a b c, .and_ a' b' c'
  | .or_ a b c, .or_ a' b' c' | .xor_ a b c, .xor_ a' b' c' | .sltu a b c, .sltu a' b' c'
  | .mul a b c, .mul a' b' c' | .mulh a b c, .mulh a' b' c' | .mulhsu a b c, .mulhsu a' b' c'
  | .mulhu a b c, .mulhu a' b' c' => (a == a') && (b == b') && (c == c')
  | .addi a b i, .addi a' b' i' | .andi a b i, .andi a' b' i' | .xori a b i, .xori a' b' i'
  | .sltiu a b i, .sltiu a' b' i' | .lw a b i, .lw a' b' i' | .sw a b i, .sw a' b' i'
  | .jalr a b i, .jalr a' b' i' | .beq a b i, .beq a' b' i' | .bne a b i, .bne a' b' i'
  | .bge a b i, .bge a' b' i' | .bltu a b i, .bltu a' b' i' => (a == a') && (b == b') && (i == i')
  | .slli a b s, .slli a' b' s' | .srli a b s, .srli a' b' s' | .srai a b s, .srai a' b' s' =>
    (a == a') && (b == b') && (s == s')
  | .lui a i, .lui a' i' | .jal a i, .jal a' i' => (a == a') && (i == i')
  | .fifoPop a f, .fifoPop a' f' => (a == a') && (f == f')
  | .fifoPush f a, .fifoPush f' a' => (f == f') && (a == a')
  | .readClk a, .readClk a' => a == a'
  | .pushClk f, .pushClk f' => f == f'
  | _, _ => false

private theorem sreg_beq_eq {a b : SReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)

private theorem eqFastOp_eq {a b : FastOp} (h : eqFastOp a b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | exact False.elim (Bool.false_ne_true h)
    | (simp only [eqFastOp, Bool.and_eq_true] at h
       try rcases h with ⟨⟨h1, h2⟩, h3⟩
       try rcases h with ⟨h1, h2⟩
       repeat (first
         | rw [sreg_beq_eq h] | rw [sreg_beq_eq h1]
         | rw [sreg_beq_eq h2] | rw [sreg_beq_eq h3])
       try simp_all)

private def listEqFastOp : List FastOp → List FastOp → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqFastOp x y && listEqFastOp xs ys
  | _, _ => false

private theorem listEqFastOp_eq {xs ys : List FastOp} (h : listEqFastOp xs ys = true) : xs = ys :=
    by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true h)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Bool.false_ne_true h)
    | cons y ys =>
      simp only [listEqFastOp, Bool.and_eq_true] at h
      rw [eqFastOp_eq h.1, ih h.2]

private noncomputable def checkBlockSpec (t : WordTree)
    (s : Nat × Nat × Nat × List FastOp) : Bool :=
  let (off, n, endOff, ops) := s
  let blk := decodeRangeTree t off n
  checkFastBlockTree t ed25519_1core.imageBytes blk &&
  checkStraightBlock blk off endOff &&
  listEqFastOp (stripNops (blk.map fun e => e.2.1)) ops

private theorem checkBlockSpec_sound {t off n endOff ops}
    (h : checkBlockSpec t (off, n, endOff, ops) = true) :
    checkFastBlockTree t ed25519_1core.imageBytes (decodeRangeTree t off n) = true ∧
    checkStraightBlock (decodeRangeTree t off n) off endOff = true ∧
    stripNops ((decodeRangeTree t off n).map fun e => e.2.1) = ops := by
  dsimp only [checkBlockSpec] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, listEqFastOp_eq h.2⟩

private def core1UtilBlockSpecs : List (Nat × Nat × Nat × List FastOp) := [
  (0x0dc, 4, 0x0e4,
    [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]),
  (0x414, 2, 0x418, [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32]),
  (0x418, 7, 0x428, [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
    .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32]),
  (0x42e, 3, 0x436, [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32]),
  (0x82e, 5, 0x838, [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
    .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32]),
  (0x816, 4, 0x81e, [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
    .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32]),
  (0x81e, 3, 0x824, [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32]),
  (0x826, 2, 0x82a, [.srli .x13 .x13 1, .sw .x13 .x10 4#32]),
  (0x008, 15, 0x032, [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .add .x15 .x13 .x14,
    .sltu .x5 .x15 .x14, .srli .x13 .x15 31, .slli .x5 .x5 1, .or_ .x5 .x5 .x13,
    .slli .x15 .x15 1, .addi .x9 .x0 19#32, .mul .x5 .x5 .x9, .srli .x15 .x15 1,
    .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
    .addi .x12 .x12 0xfffffffc#32, .addi .x8 .x0 4#32]),
  (0x048, 12, 0x064,
    [.lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
    .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
    .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32]),
  (0x034, 20, 0x064,
    [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
    .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 0#32, .add .x5 .x5 .x9,
    .lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
    .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
    .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32, .addi .x8 .x8 0xffffffff#32]),
  (0x066, 5, 0x070, [.add .x15 .x15 .x5, .sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
    .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]),
  (0x068, 4, 0x070, [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
    .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]),
  (0x074, 16, 0x0a0,
    [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14,
    .slli .x8 .x8 1, .srli .x9 .x13 31, .sub .x8 .x8 .x9, .addi .x9 .x0 19#32,
    .addi .x8 .x8 1#32, .mul .x8 .x8 .x9, .lui .x5 0x00080000#32, .or_ .x5 .x5 .x13,
    .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
    .addi .x12 .x12 0xfffffffc#32, .addi .x15 .x0 4#32]),
  (0x0b6, 12, 0x0d2,
    [.lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
    .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
    .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
      .addi .x15 .x15 0xffffffff#32]),
  (0x0a2, 20, 0x0d2,
    [.lw .x13 .x11 0#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 0#32,
    .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x8 .x8 .x9,
    .lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
    .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
    .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
      .addi .x15 .x15 0xffffffff#32]),
  (0x70a, 9, 0x720, [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10, .srai .x8 .x13 31,
    .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32, .addi .x9 .x0 8#32,
      .andi .x5 .x8 19#32]),
  (0x720, 6, 0x72e, [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
    .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32]),
  (0x730, 3, 0x736, [.addi .x5 .x0 19#32, .add .x15 .x0 .x10, .addi .x9 .x0 8#32]),
  (0x736, 6, 0x746, [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
    .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]),
  (0x748, 2, 0x74e, [.srai .x8 .x14 31, .add .x10 .x0 .x15]),
  (0x750, 4, 0x75a,
    [.slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 0xfffffffc#32, .add .x1 .x0 .x27]),
  (0x75e, 8, 0x770, [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14, .and_ .x15 .x15 .x8,
    .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32])]

private def core1UtilCtrlSpecs : List FastEntry := [
  (0x006, .add .x12 .x0 .x11, 2), (0x032, .jal .x0 0x00000016#32, 2),
  (0x064, .bne .x8 .x0 0xffffffd0#32, 2), (0x070, .jalr .x0 .x1 0#32, 2),
  (0x0a0, .jal .x0 0x00000016#32, 2), (0x0d2, .bne .x15 .x0 0xffffffd0#32, 2),
  (0x0d4, .sub .x15 .x5 .x8, 4), (0x0d8, .jal .x0 0xffffff90#32, 2),
  (0x0da, .addi .x9 .x0 8#32, 2), (0x0e4, .bne .x9 .x0 0xfffffff8#32, 2),
  (0x0e6, .jalr .x0 .x1 0#32, 2), (0x428, .bne .x8 .x0 0xfffffff0#32, 2),
  (0x42a, .jalr .x0 .x1 0#32, 2), (0x42c, .addi .x12 .x0 8#32, 2),
  (0x436, .bne .x12 .x0 0xfffffff8#32, 2), (0x438, .jalr .x0 .x1 0#32, 2),
  (0x72e, .bne .x9 .x0 0xfffffff2#32, 2), (0x746, .bne .x9 .x0 0xfffffff0#32, 2),
  (0x74e, .jal .x1 0x0000000e#32, 2), (0x75a, .jalr .x0 .x1 0#32, 2),
  (0x75c, .addi .x9 .x0 8#32, 2), (0x770, .bne .x9 .x0 0xffffffee#32, 2),
  (0x772, .jalr .x0 .x1 0#32, 2), (0x824, .bne .x9 .x0 0xfffffffa#32, 2),
  (0x82a, .jalr .x0 .x1 0#32, 2), (0x82c, .addi .x12 .x0 8#32, 2),
  (0x838, .bne .x12 .x0 0xfffffff6#32, 2), (0x83a, .jalr .x0 .x1 0#32, 2)]

/-- Single-pass kernel certificate for ALL 23 blocks + 28 control entries (~0.3s, builds `core1Tree`
ONCE). -/
private noncomputable def core1UtilAllCheck (t : WordTree) : Bool :=
  core1UtilBlockSpecs.all (checkBlockSpec t) &&
  checkFastBlockTree t ed25519_1core.imageBytes core1UtilCtrlSpecs

private theorem core1_util_all_ok : core1UtilAllCheck core1Tree = true := by decide +kernel

private theorem core1_util_blk_at (k : Nat) (hk : k < core1UtilBlockSpecs.length) :
    checkBlockSpec core1Tree core1UtilBlockSpecs[k] = true :=
  List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_util_all_ok).1 _ (List.getElem_mem hk)

private theorem core1_util_ctrl_at (k : Nat) (hk : k < core1UtilCtrlSpecs.length) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [core1UtilCtrlSpecs[k]] = true := by
  simp only [checkFastBlockTree, List.all_cons, List.all_nil, Bool.and_true]
  exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_util_all_ok).2 _ (List.getElem_mem hk)

private theorem core1_util_unpacked :
    (checkBlockSpec core1Tree (0x0dc, 4, 0x0e4,
      [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32,
      .addi .x9 .x9 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x414, 2, 0x418, [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32]) = true ∧
     checkBlockSpec core1Tree (0x418, 7, 0x428,
       [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
       .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x42e, 3, 0x436,
       [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x82e, 5, 0x838,
       [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
       .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x816, 4, 0x81e, [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
       .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32]) = true ∧
     checkBlockSpec core1Tree (0x81e, 3, 0x824,
       [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x826, 2, 0x82a, [.srli .x13 .x13 1, .sw .x13 .x10 4#32]) = true ∧
     checkBlockSpec core1Tree (0x008, 15, 0x032,
       [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .add .x15 .x13 .x14,
       .sltu .x5 .x15 .x14, .srli .x13 .x15 31, .slli .x5 .x5 1, .or_ .x5 .x5 .x13,
       .slli .x15 .x15 1, .addi .x9 .x0 19#32, .mul .x5 .x5 .x9, .srli .x15 .x15 1,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x8 .x0 4#32]) = true ∧
     checkBlockSpec core1Tree (0x048, 12, 0x064,
       [.lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
         .addi .x8 .x8 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x034, 20, 0x064,
       [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 0#32, .add .x5 .x5 .x9,
       .lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
         .addi .x8 .x8 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x066, 5, 0x070,
       [.add .x15 .x15 .x5, .sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]) = true ∧
     checkBlockSpec core1Tree (0x068, 4, 0x070, [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32]) = true ∧
     checkBlockSpec core1Tree (0x074, 16, 0x0a0,
       [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14,
       .slli .x8 .x8 1, .srli .x9 .x13 31, .sub .x8 .x8 .x9, .addi .x9 .x0 19#32,
       .addi .x8 .x8 1#32, .mul .x8 .x8 .x9, .lui .x5 0x00080000#32, .or_ .x5 .x5 .x13,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x15 .x0 4#32]) = true ∧
     checkBlockSpec core1Tree (0x0b6, 12, 0x0d2,
       [.lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
         .addi .x15 .x15 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x0a2, 20, 0x0d2,
       [.lw .x13 .x11 0#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 0#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x8 .x8 .x9,
       .lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
         .addi .x15 .x15 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x70a, 9, 0x720,
       [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10, .srai .x8 .x13 31,
       .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32, .addi .x9 .x0 8#32,
         .andi .x5 .x8 19#32]) = true ∧
     checkBlockSpec core1Tree (0x720, 6, 0x72e,
       [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
       .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x730, 3, 0x736,
       [.addi .x5 .x0 19#32, .add .x15 .x0 .x10, .addi .x9 .x0 8#32]) = true ∧
     checkBlockSpec core1Tree (0x736, 6, 0x746,
       [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
       .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]) = true ∧
     checkBlockSpec core1Tree (0x748, 2, 0x74e, [.srai .x8 .x14 31, .add .x10 .x0 .x15]) = true ∧
     checkBlockSpec core1Tree (0x750, 4, 0x75a,
       [.slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 0xfffffffc#32,
       .add .x1 .x0 .x27]) = true ∧
     checkBlockSpec core1Tree (0x75e, 8, 0x770,
       [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14, .and_ .x15 .x15 .x8,
       .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
         .addi .x9 .x9 0xffffffff#32]) = true) ∧
    (checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x006, .add .x12 .x0 .x11, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x032, .jal .x0 0x00000016#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x064, .bne .x8 .x0 0xffffffd0#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x070, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0a0, .jal .x0 0x00000016#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d2, .bne .x15 .x0 0xffffffd0#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d4, .sub .x15 .x5 .x8, 4)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d8, .jal .x0 0xffffff90#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0da, .addi .x9 .x0 8#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0e4, .bne .x9 .x0 0xfffffff8#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0e6, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x428, .bne .x8 .x0 0xfffffff0#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x42a, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x42c, .addi .x12 .x0 8#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x436, .bne .x12 .x0 0xfffffff8#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x438, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x72e, .bne .x9 .x0 0xfffffff2#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x746, .bne .x9 .x0 0xfffffff0#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x74e, .jal .x1 0x0000000e#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x75a, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x75c, .addi .x9 .x0 8#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x770, .bne .x9 .x0 0xffffffee#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x772, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x824, .bne .x9 .x0 0xfffffffa#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x82a, .jalr .x0 .x1 0#32, 2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x82c, .addi .x12 .x0 8#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x838, .bne .x12 .x0 0xfffffff6#32,
       2)] = true ∧
     checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x83a, .jalr .x0 .x1 0#32,
       2)] = true) :=
  ⟨⟨core1_util_blk_at 0 (by decide), core1_util_blk_at 1 (by decide),
    core1_util_blk_at 2 (by decide),
    core1_util_blk_at 3 (by decide), core1_util_blk_at 4 (by decide),
      core1_util_blk_at 5 (by decide),
    core1_util_blk_at 6 (by decide), core1_util_blk_at 7 (by decide),
      core1_util_blk_at 8 (by decide),
    core1_util_blk_at 9 (by decide), core1_util_blk_at 10 (by decide),
      core1_util_blk_at 11 (by decide),
    core1_util_blk_at 12 (by decide), core1_util_blk_at 13 (by decide),
      core1_util_blk_at 14 (by decide),
    core1_util_blk_at 15 (by decide), core1_util_blk_at 16 (by decide),
      core1_util_blk_at 17 (by decide),
    core1_util_blk_at 18 (by decide), core1_util_blk_at 19 (by decide),
      core1_util_blk_at 20 (by decide),
    core1_util_blk_at 21 (by decide), core1_util_blk_at 22 (by decide)⟩,
   ⟨core1_util_ctrl_at 0 (by decide), core1_util_ctrl_at 1 (by decide),
     core1_util_ctrl_at 2 (by decide),
    core1_util_ctrl_at 3 (by decide), core1_util_ctrl_at 4 (by decide),
      core1_util_ctrl_at 5 (by decide),
    core1_util_ctrl_at 6 (by decide), core1_util_ctrl_at 7 (by decide),
      core1_util_ctrl_at 8 (by decide),
    core1_util_ctrl_at 9 (by decide), core1_util_ctrl_at 10 (by decide),
      core1_util_ctrl_at 11 (by decide),
    core1_util_ctrl_at 12 (by decide), core1_util_ctrl_at 13 (by decide),
      core1_util_ctrl_at 14 (by decide),
    core1_util_ctrl_at 15 (by decide), core1_util_ctrl_at 16 (by decide),
      core1_util_ctrl_at 17 (by decide),
    core1_util_ctrl_at 18 (by decide), core1_util_ctrl_at 19 (by decide),
      core1_util_ctrl_at 20 (by decide),
    core1_util_ctrl_at 21 (by decide), core1_util_ctrl_at 22 (by decide),
      core1_util_ctrl_at 23 (by decide),
    core1_util_ctrl_at 24 (by decide), core1_util_ctrl_at 25 (by decide),
      core1_util_ctrl_at 26 (by decide),
    core1_util_ctrl_at 27 (by decide)⟩⟩

/-- Derived `WordTree` certificates for all 23 straight-line blocks in `Core1Util` (0ms!). -/
theorem core1_util_tree_cert :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1Push8BodyBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1PcbInitBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1PcbBodyBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1ZeroBodyBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1CopyBodyBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1InitPPreBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1InitPBodyBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1InitPPostBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1AddPreBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1AddStep1Blk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1AddFullBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1AddPostBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1AddSubRetBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1SubPreBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1SubStep1Blk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1SubFullBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzPreBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzPropBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzMidBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzP2Blk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzPreCmovBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzPostBlk = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1FrzCmovBlk = true :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22⟩ := core1_util_unpacked.1
  ⟨(checkBlockSpec_sound b0).1, (checkBlockSpec_sound b1).1, (checkBlockSpec_sound b2).1,
   (checkBlockSpec_sound b3).1, (checkBlockSpec_sound b4).1, (checkBlockSpec_sound b5).1,
   (checkBlockSpec_sound b6).1, (checkBlockSpec_sound b7).1, (checkBlockSpec_sound b8).1,
   (checkBlockSpec_sound b9).1, (checkBlockSpec_sound b10).1, (checkBlockSpec_sound b11).1,
   (checkBlockSpec_sound b12).1, (checkBlockSpec_sound b13).1, (checkBlockSpec_sound b14).1,
   (checkBlockSpec_sound b15).1, (checkBlockSpec_sound b16).1, (checkBlockSpec_sound b17).1,
   (checkBlockSpec_sound b18).1, (checkBlockSpec_sound b19).1, (checkBlockSpec_sound b20).1,
   (checkBlockSpec_sound b21).1, (checkBlockSpec_sound b22).1⟩

/-- Derived straight-line range certificates for all 23 blocks in `Core1Util` (0ms!). -/
theorem core1_util_straight_cert :
    checkStraightBlock core1Push8BodyBlk 0xdc 0xe4 = true ∧
    checkStraightBlock core1PcbInitBlk 0x414 0x418 = true ∧
    checkStraightBlock core1PcbBodyBlk 0x418 0x428 = true ∧
    checkStraightBlock core1ZeroBodyBlk 0x42e 0x436 = true ∧
    checkStraightBlock core1CopyBodyBlk 0x82e 0x838 = true ∧
    checkStraightBlock core1InitPPreBlk 0x816 0x81e = true ∧
    checkStraightBlock core1InitPBodyBlk 0x81e 0x824 = true ∧
    checkStraightBlock core1InitPPostBlk 0x826 0x82a = true ∧
    checkStraightBlock core1AddPreBlk 0x008 0x032 = true ∧
    checkStraightBlock core1AddStep1Blk 0x048 0x064 = true ∧
    checkStraightBlock core1AddFullBlk 0x034 0x064 = true ∧
    checkStraightBlock core1AddPostBlk 0x066 0x070 = true ∧
    checkStraightBlock core1AddSubRetBlk 0x068 0x070 = true ∧
    checkStraightBlock core1SubPreBlk 0x074 0x0a0 = true ∧
    checkStraightBlock core1SubStep1Blk 0x0b6 0x0d2 = true ∧
    checkStraightBlock core1SubFullBlk 0x0a2 0x0d2 = true ∧
    checkStraightBlock core1FrzPreBlk 0x70a 0x720 = true ∧
    checkStraightBlock core1FrzPropBlk 0x720 0x72e = true ∧
    checkStraightBlock core1FrzMidBlk 0x730 0x736 = true ∧
    checkStraightBlock core1FrzP2Blk 0x736 0x746 = true ∧
    checkStraightBlock core1FrzPreCmovBlk 0x748 0x74e = true ∧
    checkStraightBlock core1FrzPostBlk 0x750 0x75a = true ∧
    checkStraightBlock core1FrzCmovBlk 0x75e 0x770 = true :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22⟩ := core1_util_unpacked.1
  ⟨(checkBlockSpec_sound b0).2.1, (checkBlockSpec_sound b1).2.1, (checkBlockSpec_sound b2).2.1,
   (checkBlockSpec_sound b3).2.1, (checkBlockSpec_sound b4).2.1, (checkBlockSpec_sound b5).2.1,
   (checkBlockSpec_sound b6).2.1, (checkBlockSpec_sound b7).2.1, (checkBlockSpec_sound b8).2.1,
   (checkBlockSpec_sound b9).2.1, (checkBlockSpec_sound b10).2.1, (checkBlockSpec_sound b11).2.1,
   (checkBlockSpec_sound b12).2.1, (checkBlockSpec_sound b13).2.1, (checkBlockSpec_sound b14).2.1,
   (checkBlockSpec_sound b15).2.1, (checkBlockSpec_sound b16).2.1, (checkBlockSpec_sound b17).2.1,
   (checkBlockSpec_sound b18).2.1, (checkBlockSpec_sound b19).2.1, (checkBlockSpec_sound b20).2.1,
   (checkBlockSpec_sound b21).2.1, (checkBlockSpec_sound b22).2.1⟩

/-- Derived control-instruction certificates for all 28 steps in `Core1Util` (0ms!). -/
theorem core1_util_ctrl_cert :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x006, .add .x12 .x0 .x11, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x032, .jal .x0 0x00000016#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x064, .bne .x8 .x0 0xffffffd0#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x070, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0a0, .jal .x0 0x00000016#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d2, .bne .x15 .x0 0xffffffd0#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d4, .sub .x15 .x5 .x8, 4)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0d8, .jal .x0 0xffffff90#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0da, .addi .x9 .x0 8#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0e4, .bne .x9 .x0 0xfffffff8#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x0e6, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x428, .bne .x8 .x0 0xfffffff0#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x42a, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x42c, .addi .x12 .x0 8#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x436, .bne .x12 .x0 0xfffffff8#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x438, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x72e, .bne .x9 .x0 0xfffffff2#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x746, .bne .x9 .x0 0xfffffff0#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x74e, .jal .x1 0x0000000e#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x75a, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x75c, .addi .x9 .x0 8#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x770, .bne .x9 .x0 0xffffffee#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x772, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x824, .bne .x9 .x0 0xfffffffa#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x82a, .jalr .x0 .x1 0#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x82c, .addi .x12 .x0 8#32, 2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x838, .bne .x12 .x0 0xfffffff6#32,
      2)] = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [(0x83a, .jalr .x0 .x1 0#32, 2)] = true :=
  core1_util_unpacked.2

/-- Derived op-list certificates for all 23 blocks in `Core1Util` (0ms!). -/
theorem core1_util_ops_cert :
    stripNops (core1Push8BodyBlk.map fun e => e.2.1) =
      [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] ∧
    stripNops (core1PcbInitBlk.map fun e => e.2.1) =
      [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32] ∧
    stripNops (core1PcbBodyBlk.map fun e => e.2.1) =
      [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
       .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32] ∧
    stripNops (core1ZeroBodyBlk.map fun e => e.2.1) =
      [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32] ∧
    stripNops (core1CopyBodyBlk.map fun e => e.2.1) =
      [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
       .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32] ∧
    stripNops (core1InitPPreBlk.map fun e => e.2.1) =
      [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
       .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32] ∧
    stripNops (core1InitPBodyBlk.map fun e => e.2.1) =
      [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32] ∧
    stripNops (core1InitPPostBlk.map fun e => e.2.1) =
      [.srli .x13 .x13 1, .sw .x13 .x10 4#32] ∧
    stripNops (core1AddPreBlk.map fun e => e.2.1) =
      [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .add .x15 .x13 .x14,
       .sltu .x5 .x15 .x14, .srli .x13 .x15 31, .slli .x5 .x5 1, .or_ .x5 .x5 .x13,
       .slli .x15 .x15 1, .addi .x9 .x0 19#32, .mul .x5 .x5 .x9, .srli .x15 .x15 1,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x8 .x0 4#32] ∧
    stripNops (core1AddStep1Blk.map fun e => e.2.1) =
      [.lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
       .addi .x8 .x8 0xffffffff#32] ∧
    stripNops (core1AddFullBlk.map fun e => e.2.1) =
      [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 0#32, .add .x5 .x5 .x9,
       .lw .x13 .x11 4#32, .lw .x14 .x12 4#32, .add .x14 .x14 .x5, .add .x13 .x13 .x14,
       .sltu .x5 .x14 .x5, .sltu .x9 .x13 .x14, .sw .x13 .x10 4#32, .add .x5 .x5 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
       .addi .x8 .x8 0xffffffff#32] ∧
    stripNops (core1AddPostBlk.map fun e => e.2.1) =
      [.add .x15 .x15 .x5, .sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32] ∧
    stripNops (core1AddSubRetBlk.map fun e => e.2.1) =
      [.sw .x15 .x10 0#32, .addi .x10 .x10 0xffffffe4#32,
       .addi .x11 .x11 0xffffffe4#32, .addi .x12 .x12 0xffffffe4#32] ∧
    stripNops (core1SubPreBlk.map fun e => e.2.1) =
      [.lw .x13 .x11 28#32, .lw .x14 .x12 28#32, .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14,
       .slli .x8 .x8 1, .srli .x9 .x13 31, .sub .x8 .x8 .x9, .addi .x9 .x0 19#32,
       .addi .x8 .x8 1#32, .mul .x8 .x8 .x9, .lui .x5 0x00080000#32, .or_ .x5 .x5 .x13,
       .addi .x10 .x10 0xfffffffc#32, .addi .x11 .x11 0xfffffffc#32,
       .addi .x12 .x12 0xfffffffc#32, .addi .x15 .x0 4#32] ∧
    stripNops (core1SubStep1Blk.map fun e => e.2.1) =
      [.lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
       .addi .x15 .x15 0xffffffff#32] ∧
    stripNops (core1SubFullBlk.map fun e => e.2.1) =
      [.lw .x13 .x11 0#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 0#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x8 .x8 .x9,
       .lw .x13 .x11 4#32, .sltu .x9 .x13 .x8, .sub .x13 .x13 .x8, .lw .x14 .x12 4#32,
       .sltu .x8 .x13 .x14, .sub .x13 .x13 .x14, .sw .x13 .x10 4#32, .add .x8 .x8 .x9,
       .addi .x10 .x10 8#32, .addi .x11 .x11 8#32, .addi .x12 .x12 8#32,
       .addi .x15 .x15 0xffffffff#32] ∧
    stripNops (core1FrzPreBlk.map fun e => e.2.1) =
      [.add .x27 .x0 .x1, .lw .x13 .x10 28#32, .add .x15 .x0 .x10, .srai .x8 .x13 31,
       .slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 28#32,
       .addi .x9 .x0 8#32, .andi .x5 .x8 19#32] ∧
    stripNops (core1FrzPropBlk.map fun e => e.2.1) =
      [.lw .x13 .x15 0#32, .add .x13 .x13 .x5, .sltu .x5 .x13 .x5,
       .sw .x13 .x15 0#32, .addi .x15 .x15 4#32, .addi .x9 .x9 0xffffffff#32] ∧
    stripNops (core1FrzMidBlk.map fun e => e.2.1) =
      [.addi .x5 .x0 19#32, .add .x15 .x0 .x10, .addi .x9 .x0 8#32] ∧
    stripNops (core1FrzP2Blk.map fun e => e.2.1) =
      [.lw .x13 .x10 0#32, .add .x14 .x13 .x5, .sltu .x5 .x14 .x5,
       .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] ∧
    stripNops (core1FrzPreCmovBlk.map fun e => e.2.1) =
      [.srai .x8 .x14 31, .add .x10 .x0 .x15] ∧
    stripNops (core1FrzPostBlk.map fun e => e.2.1) =
      [.slli .x13 .x13 1, .srli .x13 .x13 1, .sw .x13 .x10 0xfffffffc#32, .add .x1 .x0 .x27] ∧
    stripNops (core1FrzCmovBlk.map fun e => e.2.1) =
      [.lw .x13 .x10 0#32, .fifoPop .x14 2, .xor_ .x15 .x13 .x14, .and_ .x15 .x15 .x8,
       .xor_ .x13 .x13 .x15, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
       .addi .x9 .x9 0xffffffff#32] :=
  let ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22⟩ := core1_util_unpacked.1
  ⟨(checkBlockSpec_sound b0).2.2, (checkBlockSpec_sound b1).2.2, (checkBlockSpec_sound b2).2.2,
   (checkBlockSpec_sound b3).2.2, (checkBlockSpec_sound b4).2.2, (checkBlockSpec_sound b5).2.2,
   (checkBlockSpec_sound b6).2.2, (checkBlockSpec_sound b7).2.2, (checkBlockSpec_sound b8).2.2,
   (checkBlockSpec_sound b9).2.2, (checkBlockSpec_sound b10).2.2, (checkBlockSpec_sound b11).2.2,
   (checkBlockSpec_sound b12).2.2, (checkBlockSpec_sound b13).2.2, (checkBlockSpec_sound b14).2.2,
   (checkBlockSpec_sound b15).2.2, (checkBlockSpec_sound b16).2.2, (checkBlockSpec_sound b17).2.2,
   (checkBlockSpec_sound b18).2.2, (checkBlockSpec_sound b19).2.2, (checkBlockSpec_sound b20).2.2,
   (checkBlockSpec_sound b21).2.2, (checkBlockSpec_sound b22).2.2⟩

/-! ## 2. Pure 32-Bit Prime-Field Arithmetic Lemmas -/

theorem feAdd_prefold_exact (a7 b7 : BitVec 32) :
    let s := a7 + b7
    let c := if s < b7 then 1#32 else 0#32
    let top := (c <<< 1) ||| (s >>> 31)
    let lo := (s <<< 1) >>> 1
    top.toNat ≤ 3 ∧ lo.toNat < 2 ^ 31 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    a7.toNat + b7.toNat = lo.toNat + 2 ^ 31 * top.toNat := by
  dsimp only
  have ha := a7.isLt; have hb := b7.isLt
  have h1 := bv32_add_carry a7 b7
  have hdisj : ((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1).toNat =
      2 * (if a7 + b7 < b7 then 1 else 0) := by
    split <;> decide
  have hs31 : ((a7 + b7) >>> 31).toNat = (a7 + b7).toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit : (a7 + b7).toNat / 2 ^ 31 = 0 ∨ (a7 + b7).toNat / 2 ^ 31 = 1 := by
    have := (a7 + b7).isLt; omega
  have htop : (((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)).toNat =
      2 * (if a7 + b7 < b7 then 1 else 0) + (a7 + b7).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_or, hdisj, hs31]
    by_cases hlt : a7 + b7 < b7 <;> rcases hbit with h | h <;> rw [h] <;> simp [hlt]
  have hlo : (((a7 + b7) <<< 1) >>> 1).toNat = (a7 + b7).toNat % 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have := (a7 + b7).isLt; omega
  have hmul : ((((if a7 + b7 <
    b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)) * 19#32).toNat =
      19 * (((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)).toNat := by
    rw [BitVec.toNat_mul, htop]; simp only [BitVec.toNat_ofNat]
    split <;> omega
  refine ⟨by rw [htop]; split <;> omega, by rw [hlo]; omega, hmul, ?_⟩
  rw [hlo, htop]; by_cases hlt : a7 + b7 < b7 <;> simp only [hlt, ↓reduceIte] at h1 ⊢ <;> omega

theorem feAdd_step_exact (x y cin : BitVec 32) (_hcin : cin.toNat ≤ 57) :
    let y' := y + cin
    let s := x + y'
    let cout := (if y' < cin then 1#32 else 0#32) + (if s < y' then 1#32 else 0#32)
    cout.toNat ≤ 2 ∧ s.toNat + 2 ^ 32 * cout.toNat = x.toNat + y.toNat + cin.toNat := by
  dsimp only
  have h1 := bv32_add_carry y cin
  have h2 := bv32_add_carry x (y + cin)
  have hc1 : (if y + cin < cin then 1#32 else 0#32).toNat = if y + cin < cin then 1 else 0 := by
    split <;> rfl
  have hc2 : (if x + (y + cin) < y + cin then 1#32 else 0#32).toNat =
      if x + (y + cin) < y + cin then 1 else 0 := by split <;> rfl
  have hsum : ((if y + cin < cin then 1#32 else 0#32) +
      (if x + (y + cin) < y + cin then 1#32 else 0#32)).toNat =
      (if y + cin < cin then 1 else 0) + (if x + (y + cin) < y + cin then 1 else 0) := by
    rw [BitVec.toNat_add, hc1, hc2]; split <;> split <;> omega
  rw [hsum]
  by_cases ha : y + cin < cin <;> by_cases hb : x + (y + cin) < y + cin <;>
    simp only [ha, hb, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem feSub_prefold_exact (a7 b7 : BitVec 32) :
    let br := if a7 < b7 then 1#32 else 0#32
    let d := a7 - b7
    let k := ((br <<< 1) - (d >>> 31)) + 1#32
    let t0 := (0x00080000#32 <<< 12) ||| d
    k.toNat ≤ 3 ∧ 2 ^ 31 ≤ t0.toNat ∧ (k * 19#32).toNat = 19 * k.toNat ∧
    (t0.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) + (k.toNat : Int) * 2 ^ 31 := by
  dsimp only
  have ha := a7.isLt; have hb := b7.isLt
  have hsub := bv32_sub_borrow a7 b7
  have hd31 : ((a7 - b7) >>> 31).toNat = (a7 - b7).toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ht0 : ((0x00080000#32 <<< 12) ||| (a7 - b7)).toNat =
      2 ^ 31 + (a7 - b7).toNat % 2 ^ 31 := by
    rw [BitVec.toNat_or, show (0x00080000#32 <<< 12).toNat = 2 ^ 31 by decide]
    have hlt := (a7 - b7).isLt
    have hb01 : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1 := by omega
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi : i = 31
    · subst hi
      have h31 : (2 ^ 31).testBit 31 = true := by rw [Nat.testBit_two_pow]; decide
      have hadd : (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31).testBit 31 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          show (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31) / 2 ^ 31 = 1 by omega]; decide
      rw [h31, Bool.true_or, hadd]
    · have h31 : (2 ^ 31).testBit i = false := by rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      rw [h31, Bool.false_or]
      by_cases hlt31 : i < 31
      · have hmod : (a7 - b7).toNat.testBit i = ((a7 - b7).toNat % 2 ^ 31).testBit i := by
          simp only [Nat.testBit_mod_two_pow, hlt31, decide_true, Bool.true_and]
        have hadd : (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31).testBit i =
          ((a7 - b7).toNat % 2 ^ 31).testBit i := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hd2 : 2 ^ 31 = 2 ^ i * 2 ^ (31 - i) := by rw [← Nat.pow_add]; congr 1; omega
          have hev : 2 ^ (31 - i) % 2 = 0 := by
            have : 31 - i = (30 - i) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          rw [hd2, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod,
            Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
        rw [hmod, hadd]
      · have hge32 : 32 ≤ i := by omega
        have h2le : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge32
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hbv31 : ((a7 - b7) >>> 31) = 0#32 ∨ ((a7 - b7) >>> 31) = 1#32 := by
    have : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1 := by
      have := (a7 - b7).isLt; omega
    rcases this with h0 | h1
    · left; apply BitVec.eq_of_toNat_eq; rw [hd31, h0]; rfl
    · right; apply BitVec.eq_of_toNat_eq; rw [hd31, h1]; rfl
  have hk : ((((if a7 < b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32).toNat =
      2 * (if a7 < b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31 := by
    by_cases h : a7 < b7
    · simp only [h, ↓reduceIte]
      rcases hbv31 with h0 | h1
      · rw [h0, show (a7 - b7).toNat / 2 ^ 31 = 0 by rw [← hd31, h0]; rfl]; decide
      · rw [h1, show (a7 - b7).toNat / 2 ^ 31 = 1 by rw [← hd31, h1]; rfl]; decide
    · simp only [h, ↓reduceIte]
      rcases hbv31 with h0 | h1
      · rw [h0, show (a7 - b7).toNat / 2 ^ 31 = 0 by rw [← hd31, h0]; rfl]; decide
      · rw [h1, show (a7 - b7).toNat / 2 ^ 31 = 1 by rw [← hd31, h1]; rfl]; decide
  have hmul : (((((if a7 <
    b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32) * 19#32).toNat =
      19 * ((((if a7 < b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32).toNat := by
    rw [BitVec.toNat_mul, hk]; simp only [BitVec.toNat_ofNat]
    have := (a7 - b7).isLt; split <;> omega
  have hlt := (a7 - b7).isLt
  refine ⟨by rw [hk]; split <;> omega, by rw [ht0]; omega, hmul, ?_⟩
  rw [ht0, hk]; by_cases hlt' : a7 < b7 <;> simp only [hlt', ↓reduceIte] at hsub ⊢ <;> omega

theorem feSub_step_exact (x y bin : BitVec 32) (_hbin : bin.toNat ≤ 57) :
    let b1 := if x < bin then 1#32 else 0#32
    let x1 := x - bin
    let b2 := if x1 < y then 1#32 else 0#32
    let d := x1 - y
    let bout := b2 + b1
    bout.toNat ≤ 2 ∧
    (d.toNat : Int) - 2 ^ 32 * (bout.toNat : Int) =
      (x.toNat : Int) - (y.toNat : Int) - (bin.toNat : Int) := by
  dsimp only
  have h1 := bv32_sub_borrow x bin
  have h2 := bv32_sub_borrow (x - bin) y
  have hb1 : (if x < bin then 1#32 else 0#32).toNat = if x < bin then 1 else 0 := by split <;> rfl
  have hb2 : (if x - bin < y then 1#32 else 0#32).toNat = if x - bin < y then 1 else 0 := by
    split <;> rfl
  have hsum : ((if x - bin < y then 1#32 else 0#32) + (if x < bin then 1#32 else 0#32)).toNat =
      (if x - bin < y then 1 else 0) + (if x < bin then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2]; split <;> split <;> omega
  rw [hsum]
  by_cases ha : x < bin <;> by_cases hb : x - bin < y <;>
    simp only [ha, hb, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem bv32_sshiftRight31_eq (x : BitVec 32) :
    BitVec.sshiftRight x 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hlt := x.isLt
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_decide x
  by_cases h : x.toNat < 2 ^ 31
  · simp only [h, ↓reduceIte]
    have hm : x.msb = false := by rw [hmsb]; simp [show ¬ 2 ^ 31 ≤ x.toNat by omega]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (31 + i < 32) by omega, hm]
  · simp only [h, ↓reduceIte]
    have hm : x.msb = true := by rw [hmsb]; simp [show 2 ^ 31 ≤ x.toNat by omega]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    have hones : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
      rw [this, BitVec.getLsbD_allOnes]; simp [hi]
    rw [hones]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (31 + i < 32) by omega, hm, hi]

theorem feFreeze_top_exact (x7 : BitVec 32) :
    (BitVec.sshiftRight x7 31 &&& 19#32).toNat = 19 * (x7.toNat / 2 ^ 31) ∧
    ((x7 <<< 1) >>> 1).toNat = x7.toNat % 2 ^ 31 := by
  have hlt := x7.isLt
  have hlo : ((x7 <<< 1) >>> 1).toNat = x7.toNat % 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, hlo⟩
  rw [bv32_sshiftRight31_eq]
  by_cases h : x7.toNat < 2 ^ 31
  · simp only [h, ↓reduceIte, show x7.toNat / 2 ^ 31 = 0 by omega]; decide
  · simp only [h, ↓reduceIte, show x7.toNat / 2 ^ 31 = 1 by omega]; decide

theorem bv32_cmov_ite (a b m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    a ^^^ ((a ^^^ b) &&& m) = if m = 0#32 then a else b := by
  rcases hm with rfl | rfl
  · simp
  · have hne : (0xffffffff#32 : BitVec 32) ≠ 0#32 := by decide
    rw [ite_eq_right_iff.mpr (fun hc => False.elim (hne hc))]
    rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes,
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem bv32_dec_ofNat (n i : Nat) (h : i < n) (_hn : n < 2 ^ 32) :
    BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem bv32_ofNat_ne_zero (k : Nat) (hk0 : 0 < k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

theorem bv32_lw_ready (w off : Nat) (hhi : 4 * w + off < 0x1000) (hal : off % 4 = 0) :
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat < 0x1000 ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).extractLsb' 0 2 = 0#2 := by
  have h1 : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat = 4 * w + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, h1, BitVec.toNat_ofNat]; omega

theorem bv32_sw_ready (w off : Nat) (hlo : ed25519_1core.imageBytes ≤ 4 * w + off)
    (hhi : 4 * w + off < 0x1000) (hal : off % 4 = 0) :
    ed25519_1core.imageBytes ≤ (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat < 0x1000 ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).extractLsb' 0 2 = 0#2 := by
  have h1 : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat = 4 * w + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hlw := bv32_lw_ready w off hhi hal
  exact ⟨by omega, hlw.1, hlw.2⟩

theorem f0_setFifo_0 (fs : FastState) (f : BioFifo) : (fs.setFifo 0 f).f0 = f := rfl
theorem f1_setFifo_0 (fs : FastState) (f : BioFifo) : (fs.setFifo 0 f).f1 = fs.f1 := rfl
theorem f2_setFifo_0 (fs : FastState) (f : BioFifo) : (fs.setFifo 0 f).f2 = fs.f2 := rfl
theorem f3_setFifo_0 (fs : FastState) (f : BioFifo) : (fs.setFifo 0 f).f3 = fs.f3 := rfl
theorem f0_setFifo_1 (fs : FastState) (f : BioFifo) : (fs.setFifo 1 f).f0 = fs.f0 := rfl
theorem f1_setFifo_1 (fs : FastState) (f : BioFifo) : (fs.setFifo 1 f).f1 = f := rfl
theorem f2_setFifo_1 (fs : FastState) (f : BioFifo) : (fs.setFifo 1 f).f2 = fs.f2 := rfl
theorem f3_setFifo_1 (fs : FastState) (f : BioFifo) : (fs.setFifo 1 f).f3 = fs.f3 := rfl
theorem f0_setFifo_2 (fs : FastState) (f : BioFifo) : (fs.setFifo 2 f).f0 = fs.f0 := rfl
theorem f1_setFifo_2 (fs : FastState) (f : BioFifo) : (fs.setFifo 2 f).f1 = fs.f1 := rfl
theorem f2_setFifo_2 (fs : FastState) (f : BioFifo) : (fs.setFifo 2 f).f2 = f := rfl
theorem f3_setFifo_2 (fs : FastState) (f : BioFifo) : (fs.setFifo 2 f).f3 = fs.f3 := rfl
theorem f0_setFifo_3 (fs : FastState) (f : BioFifo) : (fs.setFifo 3 f).f0 = fs.f0 := rfl
theorem f1_setFifo_3 (fs : FastState) (f : BioFifo) : (fs.setFifo 3 f).f1 = fs.f1 := rfl
theorem f2_setFifo_3 (fs : FastState) (f : BioFifo) : (fs.setFifo 3 f).f2 = fs.f2 := rfl
theorem f3_setFifo_3 (fs : FastState) (f : BioFifo) : (fs.setFifo 3 f).f3 = f := rfl
theorem getFifo_0 (fs : FastState) : fs.getFifo 0 = fs.f0 := rfl
theorem getFifo_1 (fs : FastState) : fs.getFifo 1 = fs.f1 := rfl
theorem getFifo_2 (fs : FastState) : fs.getFifo 2 = fs.f2 := rfl
theorem getFifo_3 (fs : FastState) : fs.getFifo 3 = fs.f3 := rfl

/-! ## 3. Utility Subroutines (`push8_x18`, `pop_comb_bits`, `zero_w`, `copy_w`, `init_p`) -/

/-- Closed PC trace of `push8_x18` (`0xda..0xe6`, 42 instructions). -/
def push8Pcs : List (BitVec 32) :=
  [0x000000da#32] ++
  (List.range 8).flatMap (fun _ => fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32]) ++
  [0x000000e6#32]

theorem core1_push8_x18_spec (cid : CoreId) (fs : FastState) (baseW : Nat) (retPc : BitVec 32)
    (hpc : fs.pc = 0x000000da#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * baseW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hb : baseW + 8 ≤ 1024) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid push8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      fs'.f2.entries = memSlice8 fs baseW ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (baseW + 8)) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f3 = fs.f3 ∧ fs'.mem = fs.mem := by
  have h1 := Core1Pure.of_step cid 0xda (.addi .x9 .x0 8#32) 2 fs
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.1
    rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1pc : fs1.pc = 0x000000dc#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1R : ∀ r, fs1.getR r = if r = .x9 then 8#32 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]
    rw [getR_with_pc, core1_getR_setR_ite]; simp [core1_getR_x0]
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h1f0 : fs1.f0 = fs.f0 := by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]
  have h1f1 : fs1.f1 = fs.f1 := by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]
  have h1f2 : fs1.f2 = fs.f2 := by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR]
  have h1f3 : fs1.f3 = fs.f3 := by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR]
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 8 ∧
    s.pc = BitVec.ofNat 32 (if i = 8 then 0xe6 else 0xdc) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (baseW + i)) ∧
    s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f2.entries = (List.range i).map (fun k => fs.mem (BitVec.ofNat 10 (baseW + k))) ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x11 = fs.getR .x11 ∧ s.getR .x12 = fs.getR .x12 ∧
    s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f3 = fs.f3 ∧ s.mem = fs.mem
  have hStep : ∀ i s, i < 8 → Inv i s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32]) s s' ∧ Inv (i + 1) s' :=
        by
    intro i s hiLt ⟨_, hspc, hs10, hs9, hsf2, hs2, hs1, hs11, hs12, hs26, hs27, hsf0, hsf1, hsf3,
      hsm⟩
    have hi8 : i ≠ 8 := by omega
    have hpc0 : s.pc = BitVec.ofNat 32 0xdc := by simpa [hi8] using hspc
    have hwr : s.f2.writable = true := by
      simp [BioFifo.writable, bioFifoDepth, hsf2]; omega
    have hbodyR : opsReady ed25519_1core.imageBytes
        [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32,
          .addi .x9 .x9 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, ?_, trivial, trivial, trivial⟩
      · rw [hs10]; exact bv32_lw_ready (baseW + i) 0 (by omega) rfl
      · rw [getFifo_2, f2_setR]; exact hwr
    have hB := Core1Pure.of_straight cid core1Push8BodyBlk 0xdc 0xe4 _ s
      core1_util_tree_cert.1
      core1_util_straight_cert.1 core1_util_ops_cert.1 hpc0 hbodyR
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32,
          .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (BitVec.ofNat 32 (4 * (baseW + i)) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (baseW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (baseW + i) 0 (by omega)
    have h10' : BitVec.ofNat 32 (4 * (baseW + i)) + 4#32 =
      BitVec.ofNat 32 (4 * (baseW + (i + 1))) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (baseW + i) 1 (by omega)
    have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (8 - (i + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (baseW + (i + 1)))
        else if r = .x14 then fs.mem (BitVec.ofNat 10 (baseW + i))
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs10, hs9, hidx, hsm,
        h10', h9']
    have hsmf2 : sm.f2.entries =
        (List.range (i + 1)).map (fun k => fs.mem (BitVec.ofNat 10 (baseW + k))) := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [f2_setR, f2_setFifo_2, getFifo_2, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hidx, hsm, BioFifo.push, hwr, hsf2, List.range_succ, List.map_append, List.map_cons,
          List.map_nil]
    have hsmm : sm.mem = fs.mem := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, mem_setFifo, hsm]
    have hsmf0 : sm.f0 = fs.f0 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, f0_setFifo_2, hsf0]
    have hsmf1 : sm.f1 = fs.f1 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_setFifo_2, hsf1]
    have hsmf3 : sm.f3 = fs.f3 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_setFifo_2, hsf3]
    have hBr := Core1Pure.of_step cid 0xe4 (.bne .x9 .x0 0xfffffff8#32) 2
      { sm with pc := BitVec.ofNat 32 0xe4 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x9 .x0 0xfffffff8#32) 2
      { sm with pc := BitVec.ofNat 32 0xe4 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0xe6 else 0xdc) } := by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hsmR .x9, core1_getR_x0]
      by_cases hlast : i + 1 = 8
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hne : BitVec.ofNat 32 (8 - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        rfl
    rw [hBrEq] at hBr
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0xe6 else 0xdc) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x10]; rfl,
      by rw [getR_with_pc, hsmR .x9]; rfl,
      by rw [f2_with_pc]; exact hsmf2,
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x11]; exact hs11,
      by rw [getR_with_pc, hsmR .x12]; exact hs12,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f0_with_pc]; exact hsmf0,
      by rw [f1_with_pc]; exact hsmf1,
      by rw [f3_with_pc]; exact hsmf3,
      by rw [mem_with_pc]; exact hsmm⟩
  -- Run 8 iterations (note `Inv i s` requires `i < 8` inside `hStep`, so restrict to `i < 8` via
  -- `Fin`-free bound)
  have hInv0 : Inv 0 fs1 := by
    refine ⟨by decide, h1pc, by rw [h1R .x10]; simpa using ha0, by rw [h1R .x9]; rfl,
      by rw [h1f2, hf2]; rfl, by rw [h1R .x2]; rfl, by rw [h1R .x1]; rfl,
      by rw [h1R .x11]; rfl, by rw [h1R .x12]; rfl, by rw [h1R .x26]; rfl, by rw [h1R .x27]; rfl,
      h1f0, h1f1, h1f3, h1m⟩
  -- Unroll induction via `Core1Pure.iter` (using `Inv' i s := i < 8 → Inv i s` or direct 8-step
  -- `Nat.rec`)
  have hIter : ∀ n, n ≤ 8 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32])) fs1 s' ∧
      Inv n s' := by
    intro n hn
    induction n with
    | zero => exact ⟨fs1, Core1Pure.refl cid fs1, hInv0⟩
    | succ k ih =>
      have ⟨sk, hexk, hik⟩ := ih (by omega)
      have ⟨sk1, hexk1, hik1⟩ := hStep k sk (by omega) hik
      refine ⟨sk1, ?_, hik1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexk.trans hexk1
  have ⟨fs2, hLoop, _, h2pc, h2x10, _, h2f2, h2x2, h2x1, h2x11, h2x12, h2x26, h2x27, h2f0, h2f1,
    h2f3, h2m⟩ :=
    hIter 8 (Nat.le_refl 8)
  have hRet := Core1Pure.of_step cid 0xe6 (.jalr .x0 .x1 0#32) 2 fs2
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.1
    rfl (by simpa using h2pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 fs2 = { fs2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [h2x1, hra, BitVec.add_zero, hretAl]; cases fs2; rfl
  rw [hRetEq] at hRet
  have hf2Slice : (List.range 8).map (fun k =>
    fs.mem (BitVec.ofNat 10 (baseW + k))) = memSlice8 fs baseW := by
    dsimp only [List.range, List.range.loop, List.map, memSlice8]; simp only [Nat.add_zero]
  exact ⟨{ fs2 with pc := retPc }, (h1.trans hLoop).trans hRet, rfl,
    by rw [f2_with_pc, h2f2, hf2Slice],
    h2x2, h2x1, h2x10, h2x11, h2x12, h2x26, h2x27, h2f0, h2f1, h2f3, h2m⟩

private def pcbAccVal (ws : List (BitVec 32)) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * pcbAccVal ws k + (ws.getD k 0#32).toNat / 2 ^ 31

/-- Closed PC trace of `pop_comb_bits` (`0x414..0x42a`, 35 instructions). -/
def popCombBitsPcs : List (BitVec 32) :=
  fastBlockPcs core1PcbInitBlk ++
  (List.range 4).flatMap (fun _ => fastBlockPcs core1PcbBodyBlk ++ [0x00000428#32]) ++
  [0x0000042a#32]

theorem core1_pop_comb_bits_spec (cid : CoreId) (fs : FastState)
    (w3 w2 w1 w0 : BitVec 32) (tail : List (BitVec 32)) (retPc : BitVec 32)
    (hpc : fs.pc = 0x00000414#32) (hra : fs.getR .x1 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hf0 : fs.f0.entries = w3 :: w2 :: w1 :: w0 :: tail) (htail : tail.length ≤ 4) :
    ∃ fs', Core1Pure cid popCombBitsPcs fs fs' ∧
      fs'.pc = retPc ∧
      fs'.getR .x13 = BitVec.ofNat 32
        ((w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
         (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)) ∧
      fs'.f0.entries = tail ++ [w3 <<< 1, w2 <<< 1, w1 <<< 1, w0 <<< 1] ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x11 = fs.getR .x11 ∧
      fs'.getR .x12 = fs.getR .x12 ∧ fs'.getR .x26 = fs.getR .x26 ∧
      fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧ fs'.mem = fs.mem := by
  have hInit := Core1Pure.of_straight cid core1PcbInitBlk 0x414 0x418 _ fs
    core1_util_tree_cert.2.1
    core1_util_straight_cert.2.1 core1_util_ops_cert.2.1 hpc ⟨trivial, trivial, trivial⟩
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32] fs := ⟨_, rfl⟩
  rw [← hs0] at hInit
  have hs0R : ∀ r, s0.getR r = if r = .x8 then 4#32 else if r = .x13 then 0#32 else fs.getR r :=
    fun r => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte]
    split <;> (try split) <;> rfl
  have hs0f0 : s0.f0.entries = w3 :: w2 :: w1 :: w0 :: tail := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, hf0]
  have hs0f1 : s0.f1 = fs.f1 := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR]
  have hs0f2 : s0.f2 = fs.f2 := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR]
  have hs0f3 : s0.f3 = fs.f3 := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR]
  have hs0m : s0.mem = fs.mem := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  let ws : List (BitVec 32) := [w3, w2, w1, w0]
  let sh1 : BitVec 32 → BitVec 32 := fun x => x <<< 1
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 4 ∧
    s.pc = BitVec.ofNat 32 (if i = 4 then 0x42a else 0x418) ∧
    s.getR .x8 = BitVec.ofNat 32 (4 - i) ∧
    s.getR .x13 = BitVec.ofNat 32 (pcbAccVal ws i) ∧
    s.f0.entries = ws.drop i ++ tail ++ (ws.take i).map sh1 ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x10 = fs.getR .x10 ∧ s.getR .x11 = fs.getR .x11 ∧
    s.getR .x12 = fs.getR .x12 ∧ s.getR .x26 = fs.getR .x26 ∧
    s.getR .x27 = fs.getR .x27 ∧
    s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3 ∧ s.mem = fs.mem
  have hAccLt : ∀ i, i ≤ 4 → pcbAccVal ws i < 2 ^ i := by
    intro i hi; induction i with
    | zero => simp [pcbAccVal]
    | succ k ih =>
      have : (ws.getD k 0#32).toNat / 2 ^ 31 ≤ 1 := by have := (ws.getD k 0#32).isLt; omega
      have := ih (by omega); simp only [pcbAccVal, Nat.pow_succ]; omega
  have hStep : ∀ i s, i < 4 → Inv i s →
      ∃ s', Core1Pure cid (fastBlockPcs core1PcbBodyBlk ++ [0x00000428#32]) s s' ∧ Inv (i + 1) s' :=
        by
    intro i s hiLt ⟨_, hspc, hs8, hs13, hsf0, hs2, hs1, hs10, hs11, hs12, hs26, hs27, hsf1, hsf2,
      hsf3, hsm⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x418 := by simp [show i ≠ 4 by omega] at hspc; exact hspc
    have hDrop : ws.drop i = ws.getD i 0#32 :: ws.drop (i + 1) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hTake : ws.take (i + 1) = ws.take i ++ [ws.getD i 0#32] := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hF0cons : s.f0.entries = ws.getD i 0#32 :: (ws.drop (i + 1) ++ tail ++
      (ws.take i).map sh1) := by
      rw [hsf0, hDrop]; simp [List.append_assoc]
    have hR0 : s.f0.readable = true := by simp [BioFifo.readable, hF0cons]
    have hW0 : (s.f0.pop.2).writable = true := by
      simp [BioFifo.writable, bioFifoDepth, BioFifo.pop, hF0cons]
      have : ws.length = 4 := rfl
      omega
    have hbodyR : opsReady ed25519_1core.imageBytes
        [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
         .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      simp only [getFifo_0, hR0, f0_setR, f0_setFifo_0, hW0, and_self]
    have hB := Core1Pure.of_straight cid core1PcbBodyBlk 0x418 0x428 _ s
      core1_util_tree_cert.2.2.1
      core1_util_straight_cert.2.2.1 core1_util_ops_cert.2.2.1 hpc0 hbodyR
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
         .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hpop : s.f0.pop = (ws.getD i 0#32, BioFifo.mk
        (ws.drop (i + 1) ++ tail ++ (ws.take i).map sh1) (ws.getD i 0#32)) := by
      simp [BioFifo.pop, hF0cons]
    have hW0' : (BioFifo.mk (ws.drop (i + 1) ++ tail ++
      (ws.take i).map sh1) (ws.getD i 0#32)).writable = true := by
      simpa [hpop] using hW0
    have h13' : (BitVec.ofNat 32 (pcbAccVal ws i) <<< 1) ||| ((ws.getD i 0#32) >>> 31) =
        BitVec.ofNat 32 (pcbAccVal ws (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have hlt := hAccLt i (by omega)
      have hb01 : (ws.getD i 0#32).toNat / 2 ^ 31 = 0 ∨ (ws.getD i 0#32).toNat / 2 ^ 31 = 1 := by
        have := (ws.getD i 0#32).isLt; omega
      have ha16 : pcbAccVal ws i < 16 :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : pcbAccVal ws i < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pcbAccVal ws i * 2 < 2 ^ 32), pcbAccVal]
      rcases hb01 with hb0 | hb1
      · rw [hb0, Nat.or_zero, Nat.add_zero, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      · rw [hb1]
        have heq : (pcbAccVal ws i * 2 ||| 1) = 2 * pcbAccVal ws i + 1 := by
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero => simp [Nat.testBit_zero]
          | succ m =>
            rw [Nat.testBit_or, show (1 : Nat).testBit (m + 1) = false by
              rw [Nat.testBit_lt_two_pow (by
                have : 2 ^ 1 ≤ 2 ^ (m + 1) :=
                  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m + 1); omega)],
              Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
            congr 1; omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
    have h8' : BitVec.ofNat 32 (4 - i) + 0xffffffff#32 = BitVec.ofNat 32 (4 - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x8 then BitVec.ofNat 32 (4 - (i + 1))
        else if r = .x13 then BitVec.ofNat 32 (pcbAccVal ws (i + 1))
        else if r = .x14 then ws.getD i 0#32 <<< 1
        else if r = .x15 then ws.getD i 0#32 >>> 31
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_0, hpop, core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs13,
        hs8, h13', h8']
      cases r <;> rfl
    have hsmf0 : sm.f0.entries = ws.drop (i + 1) ++ tail ++ (ws.take (i + 1)).map sh1 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_0, hpop, f0_setR, f0_setFifo_0, core1_getR_setR_ite, getR_setFifo,
        reduceCtorEq, ↓reduceIte, BioFifo.push, hW0', hTake, sh1,
        List.map_append, List.map_cons, List.map_nil]
      simp only [List.append_assoc]
    have hsmm : sm.mem = fs.mem := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR, mem_setFifo, hsm]
    have hsmf1 : sm.f1 = fs.f1 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_setFifo_0, hsf1]
    have hsmf2 : sm.f2 = fs.f2 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, f2_setFifo_0, hsf2]
    have hsmf3 : sm.f3 = fs.f3 := by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_setFifo_0, hsf3]
    have hBr := Core1Pure.of_step cid 0x428 (.bne .x8 .x0 0xfffffff0#32) 2
      { sm with pc := BitVec.ofNat 32 0x428 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x8 .x0 0xfffffff0#32) 2
      { sm with pc := BitVec.ofNat 32 0x428 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = 4 then 0x42a else 0x418) } := by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hsmR .x8, core1_getR_x0]
      by_cases hlast : i + 1 = 4
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sm; rfl
      · have hne : BitVec.ofNat 32 (4 - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        cases sm; rfl
    rw [hBrEq] at hBr
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 4 then 0x42a else 0x418) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x8]; rfl,
      by rw [getR_with_pc, hsmR .x13]; rfl,
      by rw [f0_with_pc]; exact hsmf0,
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x10]; exact hs10,
      by rw [getR_with_pc, hsmR .x11]; exact hs11,
      by rw [getR_with_pc, hsmR .x12]; exact hs12,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f1_with_pc]; exact hsmf1, by rw [f2_with_pc]; exact hsmf2,
      by rw [f3_with_pc]; exact hsmf3, by rw [mem_with_pc]; exact hsmm⟩
  have hInv0 : Inv 0 { s0 with pc := BitVec.ofNat 32 0x418 } := by
    refine ⟨by decide, rfl, by rw [getR_with_pc, hs0R .x8]; rfl,
      by rw [getR_with_pc, hs0R .x13]; rfl,
      by rw [f0_with_pc, hs0f0]; simp [ws],
      by rw [getR_with_pc, hs0R .x2]; rfl, by rw [getR_with_pc, hs0R .x1]; rfl,
      by rw [getR_with_pc, hs0R .x10]; rfl, by rw [getR_with_pc, hs0R .x11]; rfl,
      by rw [getR_with_pc, hs0R .x12]; rfl, by rw [getR_with_pc, hs0R .x26]; rfl,
      by rw [getR_with_pc, hs0R .x27]; rfl, hs0f1, hs0f2, hs0f3, hs0m⟩
  have hIter : ∀ n, n ≤ 4 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1PcbBodyBlk ++ [0x00000428#32]))
        { s0 with pc := BitVec.ofNat 32 0x418 } s' ∧ Inv n s' := by
    intro n hn; induction n with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv0⟩
    | succ k ih =>
      have ⟨sk, hexk, hik⟩ := ih (by omega)
      have ⟨sk1, hexk1, hik1⟩ := hStep k sk (by omega) hik
      refine ⟨sk1, ?_, hik1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexk.trans hexk1
  have ⟨fs2, hLoop, _, h2pc, _, h2x13, h2f0, h2x2, h2x1, h2x10, h2x11, h2x12, h2x26, h2x27, h2f1,
    h2f2, h2f3, h2m⟩ :=
    hIter 4 (Nat.le_refl 4)
  have hRet := Core1Pure.of_step cid 0x42a (.jalr .x0 .x1 0#32) 2 fs2
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl (by simpa using h2pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 fs2 = { fs2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [h2x1, hra, BitVec.add_zero, hretAl]; cases fs2; rfl
  rw [hRetEq] at hRet
  have hAcc4 : pcbAccVal ws 4 =
      (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
      (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31) := by
    dsimp only [pcbAccVal, ws, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    omega
  exact ⟨{ fs2 with pc := retPc }, (hInit.trans hLoop).trans hRet, rfl,
    by rw [getR_with_pc, h2x13, hAcc4],
    by rw [f0_with_pc, h2f0]; simp [ws, sh1],
    h2x2, h2x1, h2x10, h2x11, h2x12, h2x26, h2x27, h2f1, h2f2, h2f3, h2m⟩

/-- Closed PC trace of `zero_w` (`n ≥ 1` words) & `zero_w8`. -/
def zeroWPcs (n : Nat) : List (BitVec 32) :=
  (List.range n).flatMap (fun _ => fastBlockPcs core1ZeroBodyBlk ++ [0x00000436#32]) ++
  [0x00000438#32]

def zeroW8Pcs : List (BitVec 32) := [0x0000042c#32] ++ zeroWPcs 8

theorem core1_zero_w_spec (cid : CoreId) (fs : FastState) (baseW n : Nat) (retPc : BitVec 32)
    (hnPos : 0 < n) (hLo : 966 ≤ baseW) (hHi : baseW + n ≤ 1024)
    (hpc : fs.pc = 0x0000042e#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * baseW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 n)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid (zeroWPcs n) fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < n → fs'.mem (BitVec.ofNat 10 (baseW + k)) = 0#32) ∧
      (∀ a : BitVec 10, a.toNat < baseW ∨ baseW + n ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (baseW + n)) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ n ∧
    s.pc = BitVec.ofNat 32 (if i = n then 0x438 else 0x42e) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (baseW + i)) ∧
    s.getR .x12 = BitVec.ofNat 32 (n - i) ∧
    (∀ k, k < i → s.mem (BitVec.ofNat 10 (baseW + k)) = 0#32) ∧
    (∀ a : BitVec 10, a.toNat < baseW ∨ baseW + i ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x11 = fs.getR .x11 ∧ s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hStep : ∀ i s, i < n → Inv i s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1ZeroBodyBlk ++ [0x00000436#32]) s s' ∧ Inv (i + 1) s' := by
    intro i s hiLt ⟨_, hspc, hs10, hs12, hzm, hfm, hs2, hs1, hs11, hs26, hs27, hsf0, hsf1, hsf2,
      hsf3⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x42e := by simp [show i ≠ n by omega] at hspc; exact hspc
    have hReady : opsReady ed25519_1core.imageBytes
        [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, trivial, trivial, trivial⟩
      rw [hs10]
      exact bv32_sw_ready (baseW + i) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hB := Core1Pure.of_straight cid core1ZeroBodyBlk 0x42e 0x436 _ s
      core1_util_tree_cert.2.2.2.1
      core1_util_straight_cert.2.2.2.1 core1_util_ops_cert.2.2.2.1 hpc0 hReady
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (BitVec.ofNat 32 (4 * (baseW + i)) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (baseW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (baseW + i) 0 (by omega)
    have h10' : BitVec.ofNat 32 (4 * (baseW + i)) + 4#32 =
      BitVec.ofNat 32 (4 * (baseW + (i + 1))) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (baseW + i) 1 (by omega)
    have h12' : BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x12 then BitVec.ofNat 32 (n - (i + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (baseW + (i + 1)))
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte, hs10, hs12, h10',
        h12']
    have hsmM : ∀ a, sm.mem a = if a = BitVec.ofNat 10 (baseW + i) then 0#32 else s.mem a :=
      fun a => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_x0, hs10, hidx]
    have hBr := Core1Pure.of_step cid 0x436 (.bne .x12 .x0 0xfffffff8#32) 2
      { sm with pc := BitVec.ofNat 32 0x436 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x12 .x0 0xfffffff8#32) 2
      { sm with pc := BitVec.ofNat 32 0x436 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x438 else 0x42e) } := by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hsmR .x12, core1_getR_x0]
      by_cases hlast : i + 1 = n
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sm; rfl
      · have hne : BitVec.ofNat 32 (n - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        cases sm; rfl
    rw [hBrEq] at hBr
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x438 else 0x42e) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x10]; rfl,
      by rw [getR_with_pc, hsmR .x12]; rfl,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : BitVec.ofNat 10 (baseW + k) ≠ BitVec.ofNat 10 (baseW + i) := fun he => by
            have := congrArg BitVec.toNat he
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + k < 1024),
              Nat.mod_eq_of_lt (by omega : baseW + i < 1024)] at this; omega
          simp only [hne, ↓reduceIte]; exact hzm k (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ BitVec.ofNat 10 (baseW + i) := fun he => by
          subst he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + i < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]; exact hfm a (by omega),
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x11]; exact hs11,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        f0_writeMem, hsf0],
      by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        f1_writeMem, hsf1],
      by rw [f2_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        f2_writeMem, hsf2],
      by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        f3_writeMem, hsf3]⟩
  have hInv0 : Inv 0 fs :=
    ⟨Nat.zero_le n, by simp [show (0 : Nat) ≠ n by omega, hpc], by simpa using ha0,
     by simpa using ha2, fun _ hk => by omega, fun _ _ => rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hIter : ∀ k, k ≤ n → ∃ s',
      Core1Pure cid ((List.range k).flatMap (fun _ =>
        fastBlockPcs core1ZeroBodyBlk ++ [0x00000436#32])) fs s' ∧
      Inv k s' := by
    intro k hk; induction k with
    | zero => exact ⟨fs, Core1Pure.refl _ _, hInv0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := hStep m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨fs2, hLoop, _, h2pc, h2x10, _, h2zm, h2fm, h2x2, h2x1, h2x11, h2x26, h2x27, h2f0, h2f1,
    h2f2, h2f3⟩ :=
    hIter n (Nat.le_refl n)
  have hRet := Core1Pure.of_step cid 0x438 (.jalr .x0 .x1 0#32) 2 fs2
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl (by simpa using h2pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 fs2 = { fs2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [h2x1, hra, BitVec.add_zero, hretAl]; cases fs2; rfl
  rw [hRetEq] at hRet
  exact ⟨{ fs2 with pc := retPc }, hLoop.trans hRet, rfl,
    h2zm, h2fm, h2x2, h2x1, h2x10, h2x11, h2x26, h2x27, h2f0, h2f1, h2f2, h2f3⟩

theorem core1_zero_w8_spec (cid : CoreId) (fs : FastState) (baseW : Nat) (retPc : BitVec 32)
    (hLo : 966 ≤ baseW) (hHi : baseW + 8 ≤ 1024)
    (hpc : fs.pc = 0x0000042c#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * baseW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid zeroW8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < 8 → fs'.mem (BitVec.ofNat 10 (baseW + k)) = 0#32) ∧
      (∀ a : BitVec 10, a.toNat < baseW ∨ baseW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (baseW + 8)) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have h1 := Core1Pure.of_step cid 0x42c (.addi .x12 .x0 8#32) 2 fs
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x12 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1R : ∀ r, fs1.getR r = if r = .x12 then 8#32 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]; simp [core1_getR_x0]
  have h1pc : fs1.pc = 0x0000042e#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨fs', hZ, hpc', hzm, hfm, hx2, hx1, hx10, hx11, hx26, hx27, hf0, hf1, hf2, hf3⟩ :=
    core1_zero_w_spec cid fs1 baseW 8 retPc (by decide) hLo hHi h1pc
      (by rw [h1R .x10]; exact ha0) (by rw [h1R .x12]; rfl) (by rw [h1R .x1]; exact hra) hretAl
  refine ⟨fs', h1.trans hZ, hpc', hzm, fun a ha => (hfm a ha).trans (congrFun h1m a),
    hx2.trans (by rw [h1R .x2]; rfl), hx1.trans (by rw [h1R .x1]; rfl), hx10,
    hx11.trans (by rw [h1R .x11]; rfl), hx26.trans (by rw [h1R .x26]; rfl),
    hx27.trans (by rw [h1R .x27]; rfl),
    hf0.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]),
    hf1.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]),
    hf2.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR]),
    hf3.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR])⟩

/-- Closed PC trace of `copy_w` (`n ≥ 1` words) & `copy_w8`. -/
def copyWPcs (n : Nat) : List (BitVec 32) :=
  (List.range n).flatMap (fun _ => fastBlockPcs core1CopyBodyBlk ++ [0x00000838#32]) ++
  [0x0000083a#32]

def copyW8Pcs : List (BitVec 32) := [0x0000082c#32] ++ copyWPcs 8

theorem core1_copy_w_spec (cid : CoreId) (fs : FastState) (srcW dstW n : Nat) (retPc : BitVec 32)
    (hnPos : 0 < n) (hSrcHi : srcW + n ≤ 1024) (hDstLo : 966 ≤ dstW) (hDstHi : dstW + n ≤ 1024)
    (hDisj : srcW + n ≤ dstW ∨ dstW + n ≤ srcW)
    (hpc : fs.pc = 0x0000082e#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * srcW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 n)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid (copyWPcs n) fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < n → fs'.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (srcW + k))) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + n ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ n ∧
    s.pc = BitVec.ofNat 32 (if i = n then 0x83a else 0x82e) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (srcW + i)) ∧
    s.getR .x11 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
    s.getR .x12 = BitVec.ofNat 32 (n - i) ∧
    (∀ k, k < i → s.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (srcW + k))) ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + i ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hStep : ∀ i s, i < n → Inv i s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1CopyBodyBlk ++ [0x00000838#32]) s s' ∧ Inv (i + 1) s' := by
    intro i s hiLt ⟨_, hspc, hs10, hs11, hs12, hcm, hfm, hs2, hs1, hs26, hs27, hsf0, hsf1, hsf2,
      hsf3⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x82e := by simp [show i ≠ n by omega] at hspc; exact hspc
    have hReady : opsReady ed25519_1core.imageBytes
        [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
         .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, ?_, trivial, trivial, trivial, trivial⟩
      · rw [hs10]; exact bv32_lw_ready (srcW + i) 0 (by omega) rfl
      · rw [core1_getR_setR_ite]; simp only [reduceCtorEq, ↓reduceIte, hs11]
        exact bv32_sw_ready (dstW + i) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hB := Core1Pure.of_straight cid core1CopyBodyBlk 0x82e 0x838 _ s
      core1_util_tree_cert.2.2.2.2.1
      core1_util_straight_cert.2.2.2.2.1 core1_util_ops_cert.2.2.2.2.1 hpc0 hReady
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
         .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidxS : (BitVec.ofNat 32 (4 * (srcW + i)) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (srcW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (srcW + i) 0 (by omega)
    have hidxD : (BitVec.ofNat 32 (4 * (dstW + i)) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (dstW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
    have h10' : BitVec.ofNat 32 (4 * (srcW + i)) + 4#32 = BitVec.ofNat 32 (4 * (srcW + (i + 1))) :=
      by
      simpa [Nat.add_assoc] using bv32_ptr_add (srcW + i) 1 (by omega)
    have h11' : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
      by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have h12' : BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsrcEq : s.mem (BitVec.ofNat 10 (srcW + i)) = fs.mem (BitVec.ofNat 10 (srcW + i)) :=
      hfm _ (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : srcW + i < 1024)]
        omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x12 then BitVec.ofNat 32 (n - (i + 1))
        else if r = .x11 then BitVec.ofNat 32 (4 * (dstW + (i + 1)))
        else if r = .x10 then BitVec.ofNat 32 (4 * (srcW + (i + 1)))
        else if r = .x14 then fs.mem (BitVec.ofNat 10 (srcW + i))
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte,
        hs10, hs11, hs12, hidxS, hsrcEq, h10', h11', h12']
    have hsmM : ∀ a, sm.mem a =
        if a = BitVec.ofNat 10 (dstW + i) then fs.mem (BitVec.ofNat 10 (srcW + i)) else s.mem a :=
          fun a => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hs11, hidxS, hidxD, hsrcEq]
    have hBr := Core1Pure.of_step cid 0x838 (.bne .x12 .x0 0xfffffff6#32) 2
      { sm with pc := BitVec.ofNat 32 0x838 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x12 .x0 0xfffffff6#32) 2
      { sm with pc := BitVec.ofNat 32 0x838 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x83a else 0x82e) } := by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hsmR .x12, core1_getR_x0]
      by_cases hlast : i + 1 = n
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sm; rfl
      · have hne : BitVec.ofNat 32 (n - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        cases sm; rfl
    rw [hBrEq] at hBr
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x83a else 0x82e) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x10]; rfl,
      by rw [getR_with_pc, hsmR .x11]; rfl,
      by rw [getR_with_pc, hsmR .x12]; rfl,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
            have := congrArg BitVec.toNat he
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
              Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at this; omega
          simp only [hne, ↓reduceIte]; exact hcm k (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ BitVec.ofNat 10 (dstW + i) := fun he => by
          subst he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]; exact hfm a (by omega),
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        f0_writeMem, hsf0],
      by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        f1_writeMem, hsf1],
      by rw [f2_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        f2_writeMem, hsf2],
      by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        f3_writeMem, hsf3]⟩
  have hInv0 : Inv 0 fs :=
    ⟨Nat.zero_le n, by simp [show (0 : Nat) ≠ n by omega, hpc], by simpa using ha0,
     by simpa using ha1, by simpa using ha2, fun _ hk => by omega, fun _ _ => rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hIter : ∀ k, k ≤ n → ∃ s',
      Core1Pure cid ((List.range k).flatMap (fun _ =>
        fastBlockPcs core1CopyBodyBlk ++ [0x00000838#32])) fs s' ∧
      Inv k s' := by
    intro k hk; induction k with
    | zero => exact ⟨fs, Core1Pure.refl _ _, hInv0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := hStep m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨fs2, hLoop, _, h2pc, _, _, _, h2cm, h2fm, h2x2, h2x1, h2x26, h2x27, h2f0, h2f1, h2f2,
    h2f3⟩ :=
    hIter n (Nat.le_refl n)
  have hRet := Core1Pure.of_step cid 0x83a (.jalr .x0 .x1 0#32) 2 fs2
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rfl (by simpa using h2pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 fs2 = { fs2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [h2x1, hra, BitVec.add_zero, hretAl]; cases fs2; rfl
  rw [hRetEq] at hRet
  exact ⟨{ fs2 with pc := retPc }, hLoop.trans hRet, rfl,
    h2cm, h2fm, h2x2, h2x1, h2x26, h2x27, h2f0, h2f1, h2f2, h2f3⟩

theorem core1_copy_w8_spec (cid : CoreId) (fs : FastState) (srcW dstW : Nat) (retPc : BitVec 32)
    (hSrcHi : srcW + 8 ≤ 1024) (hDstLo : 966 ≤ dstW) (hDstHi : dstW + 8 ≤ 1024)
    (hDisj : srcW + 8 ≤ dstW ∨ dstW + 8 ≤ srcW)
    (hpc : fs.pc = 0x0000082c#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * srcW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * dstW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid copyW8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW = memSlice8 fs srcW ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have h1 := Core1Pure.of_step cid 0x82c (.addi .x12 .x0 8#32) 2 fs
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x12 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1R : ∀ r, fs1.getR r = if r = .x12 then 8#32 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]; simp [core1_getR_x0]
  have h1pc : fs1.pc = 0x0000082e#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨fs', hC, hpc', hcm, hfm, hx2, hx1, hx26, hx27, hf0, hf1, hf2, hf3⟩ :=
    core1_copy_w_spec cid fs1 srcW dstW 8 retPc (by decide) hSrcHi hDstLo hDstHi hDisj h1pc
      (by rw [h1R .x10]; exact ha0) (by rw [h1R .x11]; exact ha1) (by rw [h1R .x12]; rfl)
      (by rw [h1R .x1]; exact hra) hretAl
  have hSlice : memSlice8 fs' dstW = memSlice8 fs srcW := by
    have h0 := hcm 0 (by decide); simp only [Nat.add_zero] at h0
    simp only [memSlice8, h0, hcm 1 (by decide), hcm 2 (by decide), hcm 3 (by decide),
      hcm 4 (by decide), hcm 5 (by decide), hcm 6 (by decide), hcm 7 (by decide), h1m]
  refine ⟨fs', h1.trans hC, hpc', hSlice, fun a ha => (hfm a ha).trans (congrFun h1m a),
    hx2.trans (by rw [h1R .x2]; rfl), hx1.trans (by rw [h1R .x1]; rfl),
    hx26.trans (by rw [h1R .x26]; rfl), hx27.trans (by rw [h1R .x27]; rfl),
    hf0.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]),
    hf1.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]),
    hf2.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR]),
    hf3.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR])⟩

/-- Closed PC trace of `init_p` (`0x816..0x82a`, 31 instructions). -/
def initPPcs : List (BitVec 32) :=
  fastBlockPcs core1InitPPreBlk ++
  (List.range 6).flatMap (fun _ => fastBlockPcs core1InitPBodyBlk ++ [0x00000824#32]) ++
  fastBlockPcs core1InitPPostBlk ++
  [0x0000082a#32]

theorem core1_init_p_spec (cid : CoreId) (fs : FastState) (dstW : Nat) (retPc : BitVec 32)
    (hLo : 966 ≤ dstW) (hHi : dstW + 8 ≤ 1024)
    (hpc : fs.pc = 0x00000816#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid initPPcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW =
        [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
         0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] ∧
      memVal8 fs' dstW = p25519 ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hPreR : opsReady ed25519_1core.imageBytes
      [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
       .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32] fs := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial, trivial, trivial⟩
    rw [core1_getR_setR_ite]; simp only [reduceCtorEq, ↓reduceIte, ha0]
    exact bv32_sw_ready dstW 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hPre := Core1Pure.of_straight cid core1InitPPreBlk 0x816 0x81e _ fs
    core1_util_tree_cert.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.1 core1_util_ops_cert.2.2.2.2.2.1 hpc hPreR
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure
      [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
       .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32] fs := ⟨_, rfl⟩
  rw [← hs0] at hPre
  have hidx0 : (BitVec.ofNat 32 (4 * dstW) + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 dstW := by
    simpa [Nat.add_zero] using extractWordIdx_add dstW 0 (by omega)
  have hs0R : ∀ r, s0.getR r =
      if r = .x9 then 6#32 else if r = .x13 then 0xffffffff#32 else fs.getR r := fun r => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_getR_x0, reduceCtorEq, ↓reduceIte]
    split <;> (try split) <;> rfl
  have hs0M : ∀ a, s0.mem a = if a = BitVec.ofNat 10 dstW then 0xffffffed#32 else fs.mem a :=
    fun a => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, core1_getR_x0,
      reduceCtorEq, ↓reduceIte, ha0, hidx0]; rfl
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 6 ∧
    s.pc = BitVec.ofNat 32 (if i = 6 then 0x826 else 0x81e) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + i)) ∧
    s.getR .x9 = BitVec.ofNat 32 (6 - i) ∧
    s.getR .x13 = 0xffffffff#32 ∧
    s.mem (BitVec.ofNat 10 dstW) = 0xffffffed#32 ∧
    (∀ k, 1 ≤ k → k ≤ i → s.mem (BitVec.ofNat 10 (dstW + k)) = 0xffffffff#32) ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + i + 1 ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.getR .x2 = fs.getR .x2 ∧ s.getR .x1 = fs.getR .x1 ∧
    s.getR .x26 = fs.getR .x26 ∧ s.getR .x27 = fs.getR .x27 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hStep : ∀ i s, i < 6 → Inv i s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1InitPBodyBlk ++ [0x00000824#32]) s s' ∧ Inv (i + 1) s' :=
        by
    intro i s hiLt ⟨_, hspc, hs10, hs9, hs13, hm0, hmk, hfm, hs2, hs1, hs26, hs27, hsf0, hsf1, hsf2,
      hsf3⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x81e := by simp [show i ≠ 6 by omega] at hspc; exact hspc
    have h10' : BitVec.ofNat 32 (4 * (dstW + i)) + 4#32 = BitVec.ofNat 32 (4 * (dstW + (i + 1))) :=
      by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have hidx : (BitVec.ofNat 32 (4 * (dstW + (i + 1))) + 0#32).extractLsb' 2 10 =
        BitVec.ofNat 10 (dstW + (i + 1)) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + (i + 1)) 0 (by omega)
    have hReady : opsReady ed25519_1core.imageBytes
        [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32] s := by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨trivial, ?_, trivial, trivial⟩
      rw [core1_getR_setR_ite]; simp only [reduceCtorEq, ↓reduceIte, hs10, h10']
      exact bv32_sw_ready (dstW + (i + 1)) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hB := Core1Pure.of_straight cid core1InitPBodyBlk 0x81e 0x824 _ s
      core1_util_tree_cert.2.2.2.2.2.2.1
      core1_util_straight_cert.2.2.2.2.2.2.1 core1_util_ops_cert.2.2.2.2.2.2.1 hpc0 hReady
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have h9' : BitVec.ofNat 32 (6 - i) + 0xffffffff#32 = BitVec.ofNat 32 (6 - (i + 1)) := by
      exact bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (6 - (i + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + (i + 1)))
        else s.getR r := fun r => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte, hs10, hs9, h10', h9']
    have hsmM : ∀ a,
      sm.mem a = if a = BitVec.ofNat 10 (dstW + (i + 1)) then 0xffffffff#32 else s.mem a :=
      fun a => by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hs13, h10', hidx]
    have hBr := Core1Pure.of_step cid 0x824 (.bne .x9 .x0 0xfffffffa#32) 2
      { sm with pc := BitVec.ofNat 32 0x824 }
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x9 .x0 0xfffffffa#32) 2
      { sm with pc := BitVec.ofNat 32 0x824 } =
        { sm with pc := BitVec.ofNat 32 (if i + 1 = 6 then 0x826 else 0x81e) } := by
      dsimp only [execFastOp]
      rw [getR_with_pc, getR_with_pc, hsmR .x9, core1_getR_x0]
      by_cases hlast : i + 1 = 6
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sm; rfl
      · have hne : BitVec.ofNat 32 (6 - (i + 1)) ≠ 0#32 := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        cases sm; rfl
    rw [hBrEq] at hBr
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 6 then 0x826 else 0x81e) },
      hB.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hsmR .x10]; rfl,
      by rw [getR_with_pc, hsmR .x9]; rfl,
      by rw [getR_with_pc, hsmR .x13]; exact hs13,
      by
        rw [mem_with_pc, hsmM]
        have hne : BitVec.ofNat 10 dstW ≠ BitVec.ofNat 10 (dstW + (i + 1)) := fun he => by
          have := congrArg BitVec.toNat he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + (i + 1) < 1024)] at this; omega
        simp only [hne, ↓reduceIte]; exact hm0,
      fun k hk1 hki => by
        rw [mem_with_pc, hsmM]
        by_cases hkeq : k = i + 1
        · subst hkeq; simp
        · have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + (i + 1)) := fun he => by
            have := congrArg BitVec.toNat he
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
              Nat.mod_eq_of_lt (by omega : dstW + (i + 1) < 1024)] at this; omega
          simp only [hne, ↓reduceIte]; exact hmk k hk1 (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ BitVec.ofNat 10 (dstW + (i + 1)) := fun he => by
          subst he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + (i + 1) < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]; exact hfm a (by omega),
      by rw [getR_with_pc, hsmR .x2]; exact hs2,
      by rw [getR_with_pc, hsmR .x1]; exact hs1,
      by rw [getR_with_pc, hsmR .x26]; exact hs26,
      by rw [getR_with_pc, hsmR .x27]; exact hs27,
      by rw [f0_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        f0_writeMem, hsf0],
      by rw [f1_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        f1_writeMem, hsf1],
      by rw [f2_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        f2_writeMem, hsf2],
      by rw [f3_with_pc, hsm_eq]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        f3_writeMem, hsf3]⟩
  have hInv0 : Inv 0 { s0 with pc := BitVec.ofNat 32 0x81e } := by
    refine ⟨by decide, rfl, by rw [getR_with_pc, hs0R .x10]; simpa using ha0,
      by rw [getR_with_pc, hs0R .x9]; rfl, by rw [getR_with_pc, hs0R .x13]; rfl,
      by rw [mem_with_pc, hs0M]; simp, fun _ h1 h2 => by omega,
      fun a ha => by
        rw [mem_with_pc, hs0M]
        have hne : a ≠ BitVec.ofNat 10 dstW := fun he => by
          subst he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW < 1024)] at ha
          omega
        simp [hne],
      by rw [getR_with_pc, hs0R .x2]; rfl, by rw [getR_with_pc, hs0R .x1]; rfl,
      by rw [getR_with_pc, hs0R .x26]; rfl, by rw [getR_with_pc, hs0R .x27]; rfl,
      by rw [f0_with_pc, hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        f0_writeMem],
      by rw [f1_with_pc, hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        f1_writeMem],
      by rw [f2_with_pc, hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        f2_writeMem],
      by rw [f3_with_pc, hs0]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        f3_writeMem]⟩
  have hIter : ∀ k, k ≤ 6 → ∃ s',
      Core1Pure cid ((List.range k).flatMap (fun _ =>
        fastBlockPcs core1InitPBodyBlk ++ [0x00000824#32]))
        { s0 with pc := BitVec.ofNat 32 0x81e } s' ∧ Inv k s' := by
    intro k hk; induction k with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInv0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := hStep m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨s1, hLoop, _, h1pc, h1x10, _, h1x13, h1m0, h1mk, h1fm, h1x2, h1x1, h1x26, h1x27, h1f0, h1f1,
    h1f2, h1f3⟩ :=
    hIter 6 (Nat.le_refl 6)
  have hPostR : opsReady ed25519_1core.imageBytes [.srli .x13 .x13 1, .sw .x13 .x10 4#32] s1 := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial⟩
    rw [core1_getR_setR_ite]; simp only [reduceCtorEq, ↓reduceIte, h1x10]
    exact bv32_sw_ready (dstW + 6) 4 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hPost := Core1Pure.of_straight cid core1InitPPostBlk 0x826 0x82a _ s1
    core1_util_tree_cert.2.2.2.2.2.2.2.1
    core1_util_straight_cert.2.2.2.2.2.2.2.1 core1_util_ops_cert.2.2.2.2.2.2.2.1
      (by simpa using h1pc) hPostR
  obtain ⟨s2, hs2⟩ : ∃ x, x = execOpsPure [.srli .x13 .x13 1, .sw .x13 .x10 4#32] s1 := ⟨_, rfl⟩
  rw [← hs2] at hPost
  have hidx7 : (BitVec.ofNat 32 (4 * (dstW + 6)) + 4#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + 7) := by
    simpa [Nat.add_assoc] using extractWordIdx_add (dstW + 6) 1 (by omega)
  have hs2M : ∀ a, s2.mem a = if a = BitVec.ofNat 10 (dstW + 7) then 0x7fffffff#32 else s1.mem a :=
    fun a => by
    rw [hs2]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_mem_writeMem_ite, mem_setR, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h1x10, h1x13, hidx7]; rfl
  have hs2R : ∀ r, r ≠ .x13 → s2.getR r = s1.getR r := fun r hr => by
    rw [hs2]; dsimp only [execOpsPure, execOpPure]
    rw [getR_writeMem, getR_setR_ne _ .x13 r _ hr.symm]
  have hRet :=
    Core1Pure.of_step cid 0x82a (.jalr .x0 .x1 0#32) 2 { s2 with pc := BitVec.ofNat 32 0x82a }
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { s2 with pc := BitVec.ofNat 32 0x82a } =
      { s2 with pc := retPc } := by
    dsimp only [execFastOp]
    rw [getR_with_pc, hs2R .x1 (by decide), h1x1, hra, BitVec.add_zero, hretAl]; cases s2; rfl
  rw [hRetEq] at hRet
  have hne7 : ∀ k, k < 7 → BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + 7) :=
    fun k hk he => by
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
      Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at this; omega
  have hSlice : memSlice8 { s2 with pc := retPc } dstW =
      [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
       0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] := by
    have h0ne := hne7 0 (by decide); simp only [Nat.add_zero] at h0ne
    simp only [memSlice8, hs2M, h0ne, hne7 1 (by decide), hne7 2 (by decide),
      hne7 3 (by decide), hne7 4 (by decide), hne7 5 (by decide), hne7 6 (by decide), ↓reduceIte,
      h1m0, h1mk 1 (by decide) (by decide), h1mk 2 (by decide) (by decide),
        h1mk 3 (by decide) (by decide),
      h1mk 4 (by decide) (by decide), h1mk 5 (by decide) (by decide),
        h1mk 6 (by decide) (by decide)]
  have hPval : limbs32Val
      [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
       0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] = p25519 := by decide +kernel
  refine ⟨{ s2 with pc := retPc }, ((hPre.trans hLoop).trans hPost).trans hRet, rfl, hSlice,
    by rw [memVal8, hSlice, hPval],
    fun a ha => by
      rw [mem_with_pc, hs2M]
      have hne : a ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        subst he
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]; exact h1fm a (by omega),
    by rw [getR_with_pc, hs2R .x2 (by decide)]; exact h1x2,
    by rw [getR_with_pc, hs2R .x1 (by decide)]; exact h1x1,
    by rw [getR_with_pc, hs2R .x26 (by decide)]; exact h1x26,
    by rw [getR_with_pc, hs2R .x27 (by decide)]; exact h1x27,
    by rw [f0_with_pc, hs2]; dsimp only [execOpsPure, execOpPure]; simp only [f0_writeMem, f0_setR,
      h1f0],
    by rw [f1_with_pc, hs2]; dsimp only [execOpsPure, execOpPure]; simp only [f1_writeMem, f1_setR,
      h1f1],
    by rw [f2_with_pc, hs2]; dsimp only [execOpsPure, execOpPure]; simp only [f2_writeMem, f2_setR,
      h1f2],
    by rw [f3_with_pc, hs2]; dsimp only [execOpsPure, execOpPure]; simp only [f3_writeMem, f3_setR,
      h1f3]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
