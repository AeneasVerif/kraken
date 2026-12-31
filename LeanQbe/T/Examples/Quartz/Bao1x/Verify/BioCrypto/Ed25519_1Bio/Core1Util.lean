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

def core1UtilBlockSpecs : List (Nat × Nat × Nat × List FastOp) := [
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

def core1UtilCtrlSpecs : List FastEntry := [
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

theorem core1_util_blk_at (k : Nat) (hk : k < core1UtilBlockSpecs.length) :
    checkBlockSpec core1Tree core1UtilBlockSpecs[k] = true :=
  List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_util_all_ok).1 _ (List.getElem_mem hk)

theorem core1_util_ctrl_at (k : Nat) (hk : k < core1UtilCtrlSpecs.length) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [core1UtilCtrlSpecs[k]] = true := by
  simp only [checkFastBlockTree, List.all_cons, List.all_nil, Bool.and_true]
  exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp core1_util_all_ok).2 _ (List.getElem_mem hk)

private theorem core1_util_blk_sound (k : Nat) (hk : k < core1UtilBlockSpecs.length := by decide) :
    let s := core1UtilBlockSpecs[k]
    checkFastBlockTree core1Tree ed25519_1core.imageBytes
      (decodeRangeTree core1Tree s.1 s.2.1) = true ∧
    checkStraightBlock (decodeRangeTree core1Tree s.1 s.2.1) s.1 s.2.2.1 = true ∧
    stripNops ((decodeRangeTree core1Tree s.1 s.2.1).map fun e => e.2.1) = s.2.2.2 :=
  checkBlockSpec_sound (core1_util_blk_at k hk)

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
  ⟨(core1_util_blk_sound 0).1, (core1_util_blk_sound 1).1, (core1_util_blk_sound 2).1,
   (core1_util_blk_sound 3).1, (core1_util_blk_sound 4).1, (core1_util_blk_sound 5).1,
   (core1_util_blk_sound 6).1, (core1_util_blk_sound 7).1, (core1_util_blk_sound 8).1,
   (core1_util_blk_sound 9).1, (core1_util_blk_sound 10).1, (core1_util_blk_sound 11).1,
   (core1_util_blk_sound 12).1, (core1_util_blk_sound 13).1, (core1_util_blk_sound 14).1,
   (core1_util_blk_sound 15).1, (core1_util_blk_sound 16).1, (core1_util_blk_sound 17).1,
   (core1_util_blk_sound 18).1, (core1_util_blk_sound 19).1, (core1_util_blk_sound 20).1,
   (core1_util_blk_sound 21).1, (core1_util_blk_sound 22).1⟩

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
  ⟨(core1_util_blk_sound 0).2.1, (core1_util_blk_sound 1).2.1, (core1_util_blk_sound 2).2.1,
   (core1_util_blk_sound 3).2.1, (core1_util_blk_sound 4).2.1, (core1_util_blk_sound 5).2.1,
   (core1_util_blk_sound 6).2.1, (core1_util_blk_sound 7).2.1, (core1_util_blk_sound 8).2.1,
   (core1_util_blk_sound 9).2.1, (core1_util_blk_sound 10).2.1, (core1_util_blk_sound 11).2.1,
   (core1_util_blk_sound 12).2.1, (core1_util_blk_sound 13).2.1, (core1_util_blk_sound 14).2.1,
   (core1_util_blk_sound 15).2.1, (core1_util_blk_sound 16).2.1, (core1_util_blk_sound 17).2.1,
   (core1_util_blk_sound 18).2.1, (core1_util_blk_sound 19).2.1, (core1_util_blk_sound 20).2.1,
   (core1_util_blk_sound 21).2.1, (core1_util_blk_sound 22).2.1⟩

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
  ⟨core1_util_ctrl_at 0 (by decide), core1_util_ctrl_at 1 (by decide),
   core1_util_ctrl_at 2 (by decide), core1_util_ctrl_at 3 (by decide),
   core1_util_ctrl_at 4 (by decide), core1_util_ctrl_at 5 (by decide),
   core1_util_ctrl_at 6 (by decide), core1_util_ctrl_at 7 (by decide),
   core1_util_ctrl_at 8 (by decide), core1_util_ctrl_at 9 (by decide),
   core1_util_ctrl_at 10 (by decide), core1_util_ctrl_at 11 (by decide),
   core1_util_ctrl_at 12 (by decide), core1_util_ctrl_at 13 (by decide),
   core1_util_ctrl_at 14 (by decide), core1_util_ctrl_at 15 (by decide),
   core1_util_ctrl_at 16 (by decide), core1_util_ctrl_at 17 (by decide),
   core1_util_ctrl_at 18 (by decide), core1_util_ctrl_at 19 (by decide),
   core1_util_ctrl_at 20 (by decide), core1_util_ctrl_at 21 (by decide),
   core1_util_ctrl_at 22 (by decide), core1_util_ctrl_at 23 (by decide),
   core1_util_ctrl_at 24 (by decide), core1_util_ctrl_at 25 (by decide),
   core1_util_ctrl_at 26 (by decide), core1_util_ctrl_at 27 (by decide)⟩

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
  ⟨(core1_util_blk_sound 0).2.2, (core1_util_blk_sound 1).2.2, (core1_util_blk_sound 2).2.2,
   (core1_util_blk_sound 3).2.2, (core1_util_blk_sound 4).2.2, (core1_util_blk_sound 5).2.2,
   (core1_util_blk_sound 6).2.2, (core1_util_blk_sound 7).2.2, (core1_util_blk_sound 8).2.2,
   (core1_util_blk_sound 9).2.2, (core1_util_blk_sound 10).2.2, (core1_util_blk_sound 11).2.2,
   (core1_util_blk_sound 12).2.2, (core1_util_blk_sound 13).2.2, (core1_util_blk_sound 14).2.2,
   (core1_util_blk_sound 15).2.2, (core1_util_blk_sound 16).2.2, (core1_util_blk_sound 17).2.2,
   (core1_util_blk_sound 18).2.2, (core1_util_blk_sound 19).2.2, (core1_util_blk_sound 20).2.2,
   (core1_util_blk_sound 21).2.2, (core1_util_blk_sound 22).2.2⟩

theorem core1_util_straight (cid : CoreId) (k : Nat) (hk : k < core1UtilBlockSpecs.length)
    (off n endOff : Nat) (ops : List FastOp) (heq : core1UtilBlockSpecs[k] = (off, n, endOff, ops))
    (fs : FastState) (hpc : fs.pc = BitVec.ofNat 32 off)
    (hr : opsReady ed25519_1core.imageBytes ops fs) :
    Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n)) fs
      { execOpsPure ops fs with pc := BitVec.ofNat 32 endOff } := by
  have h := core1_util_blk_at k hk
  rw [heq] at h
  exact Core1Pure.of_blockSpec cid h fs hpc hr

theorem core1_util_ctrl (cid : CoreId) (k : Nat) (hk : k < core1UtilCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (heq : core1UtilCtrlSpecs[k] = (off, op, sz))
    (fs : FastState) (hCF : op.isClockFree = true)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Pure cid [BitVec.ofNat 32 off] fs (execFastOp cid {} op sz fs) := by
  have h := core1_util_ctrl_at k hk
  rw [heq] at h
  exact Core1Pure.of_step cid off op sz fs h hCF hpc hr

theorem execFastOp_bne_countdown (cid : CoreId) (r : SReg) (off : BitVec 32)
    (pcOff exitOff loopOff n i sz : Nat) (s : FastState)
    (hr : s.getR r = BitVec.ofNat 32 (n - (i + 1))) (hi : i < n) (hn : n < 2 ^ 32)
    (hFall : ((BitVec.ofNat 32 pcOff + BitVec.ofNat 32 sz) &&& ~~~1#32) =
      BitVec.ofNat 32 exitOff)
    (hTaken : ((BitVec.ofNat 32 pcOff + off) &&& ~~~1#32) = BitVec.ofNat 32 loopOff) :
    execFastOp cid {} (.bne r .x0 off) sz { s with pc := BitVec.ofNat 32 pcOff } =
      { s with pc := BitVec.ofNat 32 (if i + 1 = n then exitOff else loopOff) } := by
  dsimp only [execFastOp]
  rw [getR_with_pc, getR_with_pc, hr, core1_getR_x0]
  by_cases hlast : i + 1 = n
  · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hFall]
  · have hne : BitVec.ofNat 32 (n - (i + 1)) ≠ 0#32 := fun he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true, hTaken]

theorem execFastOp_jalr_ret (cid : CoreId) (sz : Nat) (s : FastState) (retPc : BitVec 32)
    (hra : s.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    execFastOp cid {} (.jalr .x0 .x1 0#32) sz s = { s with pc := retPc } := by
  dsimp only [execFastOp]
  rw [hra, BitVec.add_zero, hretAl]
  cases s
  rfl

/-! ## 2. Pure 32-Bit Prime-Field Arithmetic Lemmas -/

theorem feAdd_prefold_exact (a7 b7 : BitVec 32) :
    let s := a7 + b7
    let c := if s < b7 then 1#32 else 0#32
    let top := (c <<< 1) ||| (s >>> 31)
    let lo := (s <<< 1) >>> 1
    top.toNat ≤ 3 ∧ lo.toNat < 2 ^ 31 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    a7.toNat + b7.toNat = lo.toNat + 2 ^ 31 * top.toNat := by
  dsimp only
  have ha := a7.isLt
  have hb := b7.isLt
  have h1 := bv32_add_carry a7 b7
  have hdisj : ((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1).toNat =
      2 * (if a7 + b7 < b7 then 1 else 0) := by
    split <;> decide
  have hs31 : ((a7 + b7) >>> 31).toNat = (a7 + b7).toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit : (a7 + b7).toNat / 2 ^ 31 = 0 ∨ (a7 + b7).toNat / 2 ^ 31 = 1 := by
    have := (a7 + b7).isLt
    omega
  have htop : (((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)).toNat =
      2 * (if a7 + b7 < b7 then 1 else 0) + (a7 + b7).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_or, hdisj, hs31]
    by_cases hlt : a7 + b7 < b7 <;> rcases hbit with h | h <;> rw [h] <;> simp [hlt]
  have hlo : (((a7 + b7) <<< 1) >>> 1).toNat = (a7 + b7).toNat % 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have := (a7 + b7).isLt
    omega
  have hmul : ((((if a7 + b7 <
    b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)) * 19#32).toNat =
      19 * (((if a7 + b7 < b7 then 1#32 else 0#32) <<< 1) ||| ((a7 + b7) >>> 31)).toNat := by
    rw [BitVec.toNat_mul, htop]
    simp only [BitVec.toNat_ofNat]
    split <;> omega
  refine ⟨by
      rw [htop]
      split <;> omega,
    by
      rw [hlo]
      omega,
    hmul, ?_⟩
  rw [hlo, htop]
  by_cases hlt : a7 + b7 < b7 <;> simp only [hlt, ↓reduceIte] at h1 ⊢ <;> omega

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
    rw [BitVec.toNat_add, hc1, hc2]
    split <;> split <;> omega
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
  have ha := a7.isLt
  have hb := b7.isLt
  have hsub := bv32_sub_borrow a7 b7
  have hd31 : ((a7 - b7) >>> 31).toNat = (a7 - b7).toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ht0 : ((0x00080000#32 <<< 12) ||| (a7 - b7)).toNat =
      2 ^ 31 + (a7 - b7).toNat % 2 ^ 31 := by
    rw [BitVec.toNat_or, show (0x00080000#32 <<< 12).toNat = 2 ^ 31 by decide]
    have hlt := (a7 - b7).isLt
    have hb01 : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i = 31
    · subst hi
      have h31 : (2 ^ 31).testBit 31 = true := by
        rw [Nat.testBit_two_pow]
        decide
      have hadd : (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31).testBit 31 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          show (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31) / 2 ^ 31 = 1 by omega]
        decide
      rw [h31, Bool.true_or, hadd]
    · have h31 : (2 ^ 31).testBit i = false := by
        rw [Nat.testBit_two_pow]
        simp [Ne.symm hi]
      rw [h31, Bool.false_or]
      by_cases hlt31 : i < 31
      · have hmod : (a7 - b7).toNat.testBit i = ((a7 - b7).toNat % 2 ^ 31).testBit i := by
          simp only [Nat.testBit_mod_two_pow, hlt31, decide_true, Bool.true_and]
        have hadd : (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31).testBit i =
          ((a7 - b7).toNat % 2 ^ 31).testBit i := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hd2 : 2 ^ 31 = 2 ^ i * 2 ^ (31 - i) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have hev : 2 ^ (31 - i) % 2 = 0 := by
            have : 31 - i = (30 - i) + 1 := by omega
            rw [this, Nat.pow_succ]
            omega
          rw [hd2, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod,
            Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
        rw [hmod, hadd]
      · have hge32 : 32 ≤ i := by omega
        have h2le : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge32
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hbv31 : ((a7 - b7) >>> 31) = 0#32 ∨ ((a7 - b7) >>> 31) = 1#32 := by
    have : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1 := by
      have := (a7 - b7).isLt
      omega
    rcases this with h0 | h1
    · left
      apply BitVec.eq_of_toNat_eq
      rw [hd31, h0]
      rfl
    · right
      apply BitVec.eq_of_toNat_eq
      rw [hd31, h1]
      rfl
  have hk : ((((if a7 < b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32).toNat =
      2 * (if a7 < b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31 := by
    by_cases h : a7 < b7
    · simp only [h, ↓reduceIte]
      rcases hbv31 with h0 | h1
      · rw [h0, show (a7 - b7).toNat / 2 ^ 31 = 0 by
          rw [← hd31, h0]
          rfl]
        decide
      · rw [h1, show (a7 - b7).toNat / 2 ^ 31 = 1 by
          rw [← hd31, h1]
          rfl]
        decide
    · simp only [h, ↓reduceIte]
      rcases hbv31 with h0 | h1
      · rw [h0, show (a7 - b7).toNat / 2 ^ 31 = 0 by
          rw [← hd31, h0]
          rfl]
        decide
      · rw [h1, show (a7 - b7).toNat / 2 ^ 31 = 1 by
          rw [← hd31, h1]
          rfl]
        decide
  have hmul : (((((if a7 <
    b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32) * 19#32).toNat =
      19 * ((((if a7 < b7 then 1#32 else 0#32) <<< 1) - ((a7 - b7) >>> 31)) + 1#32).toNat := by
    rw [BitVec.toNat_mul, hk]
    simp only [BitVec.toNat_ofNat]
    have := (a7 - b7).isLt
    split <;> omega
  have hlt := (a7 - b7).isLt
  refine ⟨by
      rw [hk]
      split <;> omega,
    by
      rw [ht0]
      omega,
    hmul, ?_⟩
  rw [ht0, hk]
  by_cases hlt' : a7 < b7 <;> simp only [hlt', ↓reduceIte] at hsub ⊢ <;> omega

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
    rw [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> omega
  rw [hsum]
  by_cases ha : x < bin <;> by_cases hb : x - bin < y <;>
    simp only [ha, hb, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem bv32_sshiftRight31_eq (x : BitVec 32) :
    BitVec.sshiftRight x 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hlt := x.isLt
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_decide x
  by_cases h : x.toNat < 2 ^ 31
  · simp only [h, ↓reduceIte]
    have hm : x.msb = false := by
      rw [hmsb]
      simp [show ¬ 2 ^ 31 ≤ x.toNat by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (31 + i < 32) by omega, hm]
  · simp only [h, ↓reduceIte]
    have hm : x.msb = true := by
      rw [hmsb]
      simp [show 2 ^ 31 ≤ x.toNat by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    have hones : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
      rw [this, BitVec.getLsbD_allOnes]
      simp [hi]
    rw [hones]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (31 + i < 32) by omega, hm, hi]

theorem feFreeze_top_exact (x7 : BitVec 32) :
    (BitVec.sshiftRight x7 31 &&& 19#32).toNat = 19 * (x7.toNat / 2 ^ 31) ∧
    ((x7 <<< 1) >>> 1).toNat = x7.toNat % 2 ^ 31 := by
  have hlt := x7.isLt
  have hlo : ((x7 <<< 1) >>> 1).toNat = x7.toNat % 2 ^ 31 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨?_, hlo⟩
  rw [bv32_sshiftRight31_eq]
  by_cases h : x7.toNat < 2 ^ 31
  · simp only [h, ↓reduceIte, show x7.toNat / 2 ^ 31 = 0 by omega]
    decide
  · simp only [h, ↓reduceIte, show x7.toNat / 2 ^ 31 = 1 by omega]
    decide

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
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv32_ofNat_ne_zero (k : Nat) (hk0 : 0 < k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

theorem bv32_lw_ready (w off : Nat) (hhi : 4 * w + off < 0x1000) (hal : off % 4 = 0) :
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat < 0x1000 ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).extractLsb' 0 2 = 0#2 := by
  have h1 : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat = 4 * w + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, h1, BitVec.toNat_ofNat]
  omega

theorem bv32_sw_ready (w off : Nat) (hlo : ed25519_1core.imageBytes ≤ 4 * w + off)
    (hhi : 4 * w + off < 0x1000) (hal : off % 4 = 0) :
    ed25519_1core.imageBytes ≤ (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat < 0x1000 ∧
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).extractLsb' 0 2 = 0#2 := by
  have h1 : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 off).toNat = 4 * w + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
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
    (ha0 : fs.getR .x10 = w32 baseW)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hb : baseW + 8 ≤ 1024) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid push8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      fs'.f2.entries = memSlice8 fs baseW ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = w32 (baseW + 8) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f3 = fs.f3 ∧ fs'.mem = fs.mem := by
  have h1 := core1_util_ctrl cid 8 (by decide) 0xda (.addi .x9 .x0 8#32) 2 rfl fs rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1pc : fs1.pc = 0x000000dc#32 := by
    rw [hfs1]
    dsimp only [execFastOp]
    rw [hpc]
    rfl
  have h1R : ∀ r, fs1.getR r = if r = .x9 then 8#32 else fs.getR r := fun r => by
    rw [hfs1]
    dsimp only [execFastOp]
    rw [getR_with_pc, core1_getR_setR_ite]
    simp [core1_getR_x0]
  have h1m : fs1.mem = fs.mem := hfs1 ▸ execFastOp_mem_of_noMem _ _ _ _ fs rfl
  have h1f : FifosEq fs1 fs := hfs1 ▸ execFastOp_fifos_of_noFifo _ _ _ _ fs rfl
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 8 ∧ s.pc = BitVec.ofNat 32 (if i = 8 then 0xe6 else 0xdc) ∧
    s.getR .x10 = w32 (baseW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f2.entries = (List.range i).map (fun k => fs.mem (a10 (baseW + k))) ∧
    (∀ r ∈ [SReg.x2, .x1, .x11, .x12, .x26, .x27], s.getR r = fs.getR r) ∧
    F013Eq s fs ∧ s.mem = fs.mem
  have hInv0 : Inv 0 fs1 :=
    ⟨by decide, h1pc,
     by rw [h1R .x10]
        simpa using ha0,
     h1R .x9,
     by rw [h1f.2.2.1, hf2]
        rfl,
     fun r hr => by
       have hne : r ≠ .x9 := by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
       simpa [hne] using h1R r, h1f.f013, h1m⟩
  have ⟨fs2, hLoop, _, h2pc, h2x10, _, h2f2, h2R, h2f, h2m⟩ := core1_range_loop cid
    (fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32]) Inv 8 fs1 hInv0 fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs10, hs9, hsf2, hsR, hsf, hsm⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0xdc := by simpa [show i ≠ 8 by omega] using hspc
    have hwr : s.f2.writable = true := by
      simp [BioFifo.writable, bioFifoDepth, hsf2]
      omega
    have hB := core1_util_straight cid 0 (by decide) 0xdc 4 0xe4
      [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]
      rfl s hpc0 (by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, ?_, trivial, trivial, trivial⟩
      · rw [hs10]
        exact bv32_lw_ready (baseW + i) 0 (by omega) rfl
      · rw [getFifo_2, f2_setR]
        exact hwr)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32,
          .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (w32 (baseW + i) + 0#32).extractLsb' 2 10 = a10 (baseW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (baseW + i) 0 (by omega)
    have h10' : w32 (baseW + i) + 4#32 = w32 (baseW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (baseW + i) 1 (by omega)
    have h9' : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (8 - (i + 1))
        else if r = .x10 then w32 (baseW + (i + 1))
        else if r = .x14 then fs.mem (a10 (baseW + i)) else s.getR r := fun r => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs10, hs9, hidx, hsm,
        h10', h9']
    have hsmf2 : sm.f2.entries =
        (List.range (i + 1)).map (fun k => fs.mem (a10 (baseW + k))) := by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [f2_setR, f2_setFifo_2, getFifo_2, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hidx, hsm, BioFifo.push, hwr, hsf2, List.range_succ, List.map_append, List.map_cons,
        List.map_nil]
    have hBr := core1_util_ctrl cid 9 (by decide) 0xe4 (.bne .x9 .x0 0xfffffff8#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0xe4 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0xe6 0xdc 8 i 2 sm (hsmR .x9) hiLt (by decide) rfl rfl]
      at hBr
    have hsmF : F013Eq sm s := hsm_eq ▸ execOpsPure_f013_of_noFifo013 _ s rfl
    have hsmM : sm.mem = s.mem := hsm_eq ▸ execOpsPure_mem_of_noMem _ s rfl
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 8 then 0xe6 else 0xdc) }, hB.trans hBr,
      by omega, rfl, hsmR .x10, hsmR .x9, hsmf2, fun r hr => by
        rw [getR_with_pc, hsmR r]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [reduceCtorEq, ↓reduceIte]
          exact hsR _ (by simp),
      hsmF.trans hsf, hsmM.trans hsm⟩
  have hRet := core1_util_ctrl cid 10 (by decide) 0xe6 (.jalr .x0 .x1 0#32) 2 rfl fs2 rfl
    (by simpa using h2pc) trivial
  rw [execFastOp_jalr_ret _ _ _ _ ((h2R .x1 (by simp)).trans hra) hretAl] at hRet
  have hf2Slice : (List.range 8).map (fun k => fs.mem (a10 (baseW + k))) = memSlice8 fs baseW := by
    dsimp only [List.range, List.range.loop, List.map, memSlice8]
    simp only [Nat.add_zero]
  exact ⟨{ fs2 with pc := retPc }, (h1.trans hLoop).trans hRet, rfl,
    by rw [f2_with_pc, h2f2, hf2Slice],
    h2R .x2 (by simp), h2R .x1 (by simp), h2x10, h2R .x11 (by simp), h2R .x12 (by simp),
    h2R .x26 (by simp), h2R .x27 (by simp), h2f.1, h2f.2.1, h2f.2.2, h2m⟩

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
  have hInit := core1_util_straight cid 1 (by decide) 0x414 2 0x418
    [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32] rfl fs hpc (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 0#32, .addi .x8 .x0 4#32] fs := ⟨_, rfl⟩
  rw [← hs0] at hInit
  have hs0R : ∀ r, s0.getR r = if r = .x8 then 4#32 else if r = .x13 then 0#32 else fs.getR r :=
    fun r => by
    rw [hs0]
    dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte]
    split <;> (try split) <;> rfl
  have hs0f : FifosEq s0 fs := hs0 ▸ execOpsPure_fifos_of_noFifo _ fs rfl
  have hs0m : s0.mem = fs.mem := hs0 ▸ execOpsPure_mem_of_noMem _ fs rfl
  let ws : List (BitVec 32) := [w3, w2, w1, w0]
  let sh1 : BitVec 32 → BitVec 32 := fun x => x <<< 1
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 4 ∧ s.pc = BitVec.ofNat 32 (if i = 4 then 0x42a else 0x418) ∧
    s.getR .x8 = BitVec.ofNat 32 (4 - i) ∧ s.getR .x13 = BitVec.ofNat 32 (pcbAccVal ws i) ∧
    s.f0.entries = ws.drop i ++ tail ++ (ws.take i).map sh1 ∧
    (∀ r ∈ [SReg.x2, .x1, .x10, .x11, .x12, .x26, .x27], s.getR r = fs.getR r) ∧
    s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3 ∧ s.mem = fs.mem
  have hAccLt : ∀ i, i ≤ 4 → pcbAccVal ws i < 2 ^ i := by
    intro i hi
    induction i with
    | zero => simp [pcbAccVal]
    | succ k ih =>
      have : (ws.getD k 0#32).toNat / 2 ^ 31 ≤ 1 := by
        have := (ws.getD k 0#32).isLt
        omega
      have := ih (by omega)
      simp only [pcbAccVal, Nat.pow_succ]
      omega
  have hInv0 : Inv 0 { s0 with pc := BitVec.ofNat 32 0x418 } :=
    ⟨by decide, rfl, hs0R .x8, hs0R .x13,
     by
       rw [f0_with_pc, hs0f.1, hf0]
       simp [ws],
     fun r hr => by
       rw [getR_with_pc, hs0R r]
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
     hs0f.2.1, hs0f.2.2.1, hs0f.2.2.2, hs0m⟩
  have ⟨fs2, hLoop, _, h2pc, _, h2x13, h2f0, h2R, h2f1, h2f2, h2f3, h2m⟩ := core1_range_loop cid
    (fastBlockPcs core1PcbBodyBlk ++ [0x00000428#32]) Inv 4 { s0 with pc := BitVec.ofNat 32 0x418 }
    hInv0 fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs8, hs13, hsf0, hsR, hsf1, hsf2, hsf3, hsm⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x418 := by simpa [show i ≠ 4 by omega] using hspc
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hDrop : ws.drop i = ws.getD i 0#32 :: ws.drop (i + 1) := by
      rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
    have hTake : ws.take (i + 1) = ws.take i ++ [ws.getD i 0#32] := by
      rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
    have hF0cons : s.f0.entries = ws.getD i 0#32 :: (ws.drop (i + 1) ++ tail ++
      (ws.take i).map sh1) := by
      rw [hsf0, hDrop]
      simp [List.append_assoc]
    have hR0 : s.f0.readable = true := by simp [BioFifo.readable, hF0cons]
    have hW0 : (s.f0.pop.2).writable = true := by
      simp [BioFifo.writable, bioFifoDepth, BioFifo.pop, hF0cons]
      have : ws.length = 4 := rfl
      omega
    have hB := core1_util_straight cid 2 (by decide) 0x418 7 0x428
      [.fifoPop .x14 0, .slli .x13 .x13 1, .srli .x15 .x14 31, .slli .x14 .x14 1,
       .fifoPush 0 .x14, .or_ .x13 .x13 .x15, .addi .x8 .x8 0xffffffff#32] rfl s hpc0 (by
      dsimp only [opsReady, execOpPure, fastOpReady]
      simp only [getFifo_0, hR0, f0_setR, f0_setFifo_0, hW0, and_self])
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure [.fifoPop .x14 0, .slli .x13 .x13 1,
        .srli .x15 .x14 31, .slli .x14 .x14 1, .fifoPush 0 .x14, .or_ .x13 .x13 .x15,
        .addi .x8 .x8 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hpop : s.f0.pop = (ws.getD i 0#32, BioFifo.mk
        (ws.drop (i + 1) ++ tail ++ (ws.take i).map sh1) (ws.getD i 0#32)) := by
      simp [BioFifo.pop, hF0cons]
    have hW0' : (BioFifo.mk (ws.drop (i + 1) ++ tail ++
      (ws.take i).map sh1) (ws.getD i 0#32)).writable = true := by simpa [hpop] using hW0
    have h13' : (BitVec.ofNat 32 (pcbAccVal ws i) <<< 1) ||| ((ws.getD i 0#32) >>> 31) =
        BitVec.ofNat 32 (pcbAccVal ws (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have hlt := hAccLt i (by omega)
      have hb01 : (ws.getD i 0#32).toNat / 2 ^ 31 = 0 ∨ (ws.getD i 0#32).toNat / 2 ^ 31 = 1 := by
        have := (ws.getD i 0#32).isLt
        omega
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
          apply Nat.eq_of_testBit_eq
          intro k
          cases k with
          | zero => simp [Nat.testBit_zero]
          | succ m =>
            rw [Nat.testBit_or, show (1 : Nat).testBit (m + 1) = false by
              rw [Nat.testBit_lt_two_pow (by
                have : 2 ^ 1 ≤ 2 ^ (m + 1) :=
                  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m + 1)
                omega)],
              Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
            congr 1
            omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
    have h8' : BitVec.ofNat 32 (4 - i) + 0xffffffff#32 = BitVec.ofNat 32 (4 - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x8 then BitVec.ofNat 32 (4 - (i + 1))
        else if r = .x13 then BitVec.ofNat 32 (pcbAccVal ws (i + 1))
        else if r = .x14 then ws.getD i 0#32 <<< 1
        else if r = .x15 then ws.getD i 0#32 >>> 31 else s.getR r := fun r => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_0, hpop, core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hs13,
        hs8, h13', h8']
      cases r <;> rfl
    have hsmf0 : sm.f0.entries = ws.drop (i + 1) ++ tail ++ (ws.take (i + 1)).map sh1 := by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [getFifo_0, hpop, f0_setR, f0_setFifo_0, core1_getR_setR_ite, getR_setFifo,
        reduceCtorEq, ↓reduceIte, BioFifo.push, hW0', hTake, sh1,
        List.map_append, List.map_cons, List.map_nil]
      simp only [List.append_assoc]
    have hBr := core1_util_ctrl cid 11 (by decide) 0x428 (.bne .x8 .x0 0xfffffff0#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0x428 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0x42a 0x418 4 i 2 sm (hsmR .x8) hiLt (by decide) rfl rfl]
      at hBr
    have hsmM : sm.mem = s.mem := hsm_eq ▸ execOpsPure_mem_of_noMem _ s rfl
    refine ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 4 then 0x42a else 0x418) }, hB.trans hBr,
      by omega, rfl, hsmR .x8, hsmR .x13, hsmf0, fun r hr => ?_,
      by rw [f1_with_pc, hsm_eq]
         dsimp only [execOpsPure, execOpPure]
         simp only [f1_setR, f1_setFifo_0, hsf1],
      by rw [f2_with_pc, hsm_eq]
         dsimp only [execOpsPure, execOpPure]
         simp only [f2_setR, f2_setFifo_0, hsf2],
      by rw [f3_with_pc, hsm_eq]
         dsimp only [execOpsPure, execOpPure]
         simp only [f3_setR, f3_setFifo_0, hsf3],
      hsmM.trans hsm⟩
    rw [getR_with_pc, hsmR r]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [reduceCtorEq, ↓reduceIte]
      exact hsR _ (by simp)
  have hRet := core1_util_ctrl cid 12 (by decide) 0x42a (.jalr .x0 .x1 0#32) 2 rfl fs2 rfl
    (by simpa using h2pc) trivial
  rw [execFastOp_jalr_ret _ _ _ _ ((h2R .x1 (by simp)).trans hra) hretAl] at hRet
  have hAcc4 : pcbAccVal ws 4 =
      (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
      (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31) := by
    dsimp only [pcbAccVal, ws, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    omega
  exact ⟨{ fs2 with pc := retPc }, (hInit.trans hLoop).trans hRet, rfl,
    by rw [getR_with_pc, h2x13, hAcc4],
    by rw [f0_with_pc, h2f0]
       simp [ws, sh1],
    h2R .x2 (by simp), h2R .x1 (by simp), h2R .x10 (by simp), h2R .x11 (by simp),
    h2R .x12 (by simp), h2R .x26 (by simp), h2R .x27 (by simp), h2f1, h2f2, h2f3, h2m⟩

/-- Closed PC trace of `zero_w` (`n ≥ 1` words) & `zero_w8`. -/
def zeroWPcs (n : Nat) : List (BitVec 32) :=
  (List.range n).flatMap (fun _ => fastBlockPcs core1ZeroBodyBlk ++ [0x00000436#32]) ++
  [0x00000438#32]

def zeroW8Pcs : List (BitVec 32) := [0x0000042c#32] ++ zeroWPcs 8

theorem core1_zero_w_spec (cid : CoreId) (fs : FastState) (baseW n : Nat) (retPc : BitVec 32)
    (hnPos : 0 < n) (hLo : 966 ≤ baseW) (hHi : baseW + n ≤ 1024)
    (hpc : fs.pc = 0x0000042e#32)
    (ha0 : fs.getR .x10 = w32 baseW) (ha2 : fs.getR .x12 = BitVec.ofNat 32 n)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid (zeroWPcs n) fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < n → fs'.mem (a10 (baseW + k)) = 0#32) ∧
      MemFrameRange baseW (baseW + n) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = w32 (baseW + n) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs := by
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ n ∧ s.pc = BitVec.ofNat 32 (if i = n then 0x438 else 0x42e) ∧
    s.getR .x10 = w32 (baseW + i) ∧ s.getR .x12 = BitVec.ofNat 32 (n - i) ∧
    (∀ k, k < i → s.mem (a10 (baseW + k)) = 0#32) ∧ MemFrameRange baseW (baseW + i) s fs ∧
    RegsFrame [.x10, .x12] s fs ∧ FifosEq s fs
  have hInv0 : Inv 0 fs :=
    ⟨Nat.zero_le n, by simp [show (0 : Nat) ≠ n by omega, hpc], by simpa using ha0,
     by simpa using ha2, fun _ hk => by omega, fun _ _ => rfl, fun _ _ => rfl, FifosEq.refl fs⟩
  have ⟨fs2, hLoop, _, h2pc, h2x10, _, h2zm, h2fm, h2R, h2f⟩ := core1_range_loop cid
    (fastBlockPcs core1ZeroBodyBlk ++ [0x00000436#32]) Inv n fs hInv0 fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs10, hs12, hzm, hfm, hsR, hsf⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x42e := by simpa [show i ≠ n by omega] using hspc
    have hB := core1_util_straight cid 3 (by decide) 0x42e 3 0x436
      [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32] rfl s hpc0 (by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, trivial, trivial, trivial⟩
      rw [hs10]
      exact bv32_sw_ready (baseW + i) 0 (by
        rw [core1_imageBytes_eq]
        omega) (by omega) rfl)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.sw .x0 .x10 0#32, .addi .x10 .x10 4#32, .addi .x12 .x12 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidx : (w32 (baseW + i) + 0#32).extractLsb' 2 10 = a10 (baseW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (baseW + i) 0 (by omega)
    have h10' : w32 (baseW + i) + 4#32 = w32 (baseW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (baseW + i) 1 (by omega)
    have h12' : BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x12 then BitVec.ofNat 32 (n - (i + 1))
        else if r = .x10 then w32 (baseW + (i + 1)) else s.getR r := fun r => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte, hs10, hs12, h10',
        h12']
    have hsmM : ∀ a, sm.mem a = if a = a10 (baseW + i) then 0#32 else s.mem a := fun a => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_x0, hs10, hidx]
    have hBr := core1_util_ctrl cid 14 (by decide) 0x436 (.bne .x12 .x0 0xfffffff8#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0x436 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0x438 0x42e n i 2 sm (hsmR .x12) hiLt (by omega) rfl rfl]
      at hBr
    have hsmRF : RegsFrame [.x10, .x12] sm s := hsm_eq ▸ execOpsPure_getR_frame _ s _ rfl
    have hsmF : FifosEq sm s := hsm_eq ▸ execOpsPure_fifos_of_noFifo _ s rfl
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x438 else 0x42e) }, hB.trans hBr,
      by omega, rfl, hsmR .x10, hsmR .x12,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki
          simp
        · have hne : a10 (baseW + k) ≠ a10 (baseW + i) := bv10_ne (by omega) (by omega) (by omega)
          simp only [hne, ↓reduceIte]
          exact hzm k (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ a10 (baseW + i) := fun he => by
          subst he
          simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + i < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]
        exact hfm a (by omega),
      fun r hr => (hsmRF r hr).trans (hsR r hr), hsmF.trans hsf⟩
  have hRet := core1_util_ctrl cid 15 (by decide) 0x438 (.jalr .x0 .x1 0#32) 2 rfl fs2 rfl
    (by simpa using h2pc) trivial
  rw [execFastOp_jalr_ret _ _ _ _ ((h2R .x1 (by decide)).trans hra) hretAl] at hRet
  exact ⟨{ fs2 with pc := retPc }, hLoop.trans hRet, rfl, h2zm, h2fm,
    h2R .x2 (by decide), h2R .x1 (by decide), h2x10, h2R .x11 (by decide),
    h2R .x26 (by decide), h2R .x27 (by decide), h2f⟩

theorem core1_zero_w8_spec (cid : CoreId) (fs : FastState) (baseW : Nat) (retPc : BitVec 32)
    (hLo : 966 ≤ baseW) (hHi : baseW + 8 ≤ 1024)
    (hpc : fs.pc = 0x0000042c#32)
    (ha0 : fs.getR .x10 = w32 baseW)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid zeroW8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < 8 → fs'.mem (a10 (baseW + k)) = 0#32) ∧
      MemFrameRange baseW (baseW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = w32 (baseW + 8) ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs := by
  have h1 := core1_util_ctrl cid 13 (by decide) 0x42c (.addi .x12 .x0 8#32) 2 rfl fs rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x12 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1pc : fs1.pc = 0x0000042e#32 := by
    rw [hfs1]
    dsimp only [execFastOp]
    rw [hpc]
    rfl
  have h1m : fs1.mem = fs.mem := hfs1 ▸ execFastOp_mem_of_noMem _ _ _ _ fs rfl
  have h1f : FifosEq fs1 fs := hfs1 ▸ execFastOp_fifos_of_noFifo _ _ _ _ fs rfl
  have h1R (r : SReg) (h : r ≠ .x12) : fs1.getR r = fs.getR r := by
    rw [hfs1]
    exact execFastOp_getR_of_ne _ _ _ _ fs r (by simpa [FastOp.dstReg?] using h.symm)
  have ⟨fs', hZ, hpc', hzm, hfm, hx2, hx1, hx10, hx11, hx26, hx27, hf'⟩ :=
    core1_zero_w_spec cid fs1 baseW 8 retPc (by decide) hLo hHi h1pc
      ((h1R .x10 (by decide)).trans ha0)
      (by
        rw [hfs1]
        dsimp only [execFastOp]
        rw [getR_with_pc, getR_setR_same _ _ _ (by decide)]
        rfl)
      ((h1R .x1 (by decide)).trans hra) hretAl
  exact ⟨fs', h1.trans hZ, hpc', hzm, fun a ha => (hfm a ha).trans (congrFun h1m a),
    hx2.trans (h1R .x2 (by decide)), hx1.trans (h1R .x1 (by decide)), hx10,
    hx11.trans (h1R .x11 (by decide)), hx26.trans (h1R .x26 (by decide)),
    hx27.trans (h1R .x27 (by decide)), hf'.trans h1f⟩

/-- Closed PC trace of `copy_w` (`n ≥ 1` words) & `copy_w8`. -/
def copyWPcs (n : Nat) : List (BitVec 32) :=
  (List.range n).flatMap (fun _ => fastBlockPcs core1CopyBodyBlk ++ [0x00000838#32]) ++
  [0x0000083a#32]

def copyW8Pcs : List (BitVec 32) := [0x0000082c#32] ++ copyWPcs 8

theorem core1_copy_w_spec (cid : CoreId) (fs : FastState) (srcW dstW n : Nat) (retPc : BitVec 32)
    (hnPos : 0 < n) (hSrcHi : srcW + n ≤ 1024) (hDstLo : 966 ≤ dstW) (hDstHi : dstW + n ≤ 1024)
    (hDisj : srcW + n ≤ dstW ∨ dstW + n ≤ srcW)
    (hpc : fs.pc = 0x0000082e#32)
    (ha0 : fs.getR .x10 = w32 srcW) (ha1 : fs.getR .x11 = w32 dstW)
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 n)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid (copyWPcs n) fs fs' ∧
      fs'.pc = retPc ∧
      (∀ k, k < n → fs'.mem (a10 (dstW + k)) = fs.mem (a10 (srcW + k))) ∧
      MemFrameRange dstW (dstW + n) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs := by
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ n ∧ s.pc = BitVec.ofNat 32 (if i = n then 0x83a else 0x82e) ∧
    s.getR .x10 = w32 (srcW + i) ∧ s.getR .x11 = w32 (dstW + i) ∧
    s.getR .x12 = BitVec.ofNat 32 (n - i) ∧
    (∀ k, k < i → s.mem (a10 (dstW + k)) = fs.mem (a10 (srcW + k))) ∧
    MemFrameRange dstW (dstW + i) s fs ∧ RegsFrame [.x10, .x11, .x12, .x14] s fs ∧ FifosEq s fs
  have hInv0 : Inv 0 fs :=
    ⟨Nat.zero_le n, by simp [show (0 : Nat) ≠ n by omega, hpc], by simpa using ha0,
     by simpa using ha1, by simpa using ha2, fun _ hk => by omega, fun _ _ => rfl,
     fun _ _ => rfl, FifosEq.refl fs⟩
  have ⟨fs2, hLoop, _, h2pc, _, _, _, h2cm, h2fm, h2R, h2f⟩ := core1_range_loop cid
    (fastBlockPcs core1CopyBodyBlk ++ [0x00000838#32]) Inv n fs hInv0 fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs10, hs11, hs12, hcm, hfm, hsR, hsf⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x82e := by simpa [show i ≠ n by omega] using hspc
    have hB := core1_util_straight cid 4 (by decide) 0x82e 5 0x838
      [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32, .addi .x10 .x10 4#32,
       .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32] rfl s hpc0 (by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, ?_, trivial, trivial, trivial, trivial⟩
      · rw [hs10]
        exact bv32_lw_ready (srcW + i) 0 (by omega) rfl
      · rw [core1_getR_setR_ite]
        simp only [reduceCtorEq, ↓reduceIte, hs11]
        exact bv32_sw_ready (dstW + i) 0 (by
          rw [core1_imageBytes_eq]
          omega) (by omega) rfl)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure [.lw .x14 .x10 0#32, .sw .x14 .x11 0#32,
        .addi .x10 .x10 4#32, .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hidxS : (w32 (srcW + i) + 0#32).extractLsb' 2 10 = a10 (srcW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (srcW + i) 0 (by omega)
    have hidxD : (w32 (dstW + i) + 0#32).extractLsb' 2 10 = a10 (dstW + i) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + i) 0 (by omega)
    have h10' : w32 (srcW + i) + 4#32 = w32 (srcW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (srcW + i) 1 (by omega)
    have h11' : w32 (dstW + i) + 4#32 = w32 (dstW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have h12' : BitVec.ofNat 32 (n - i) + 0xffffffff#32 = BitVec.ofNat 32 (n - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsrcEq : s.mem (a10 (srcW + i)) = fs.mem (a10 (srcW + i)) :=
      hfm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : srcW + i < 1024)]
        omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x12 then BitVec.ofNat 32 (n - (i + 1))
        else if r = .x11 then w32 (dstW + (i + 1))
        else if r = .x10 then w32 (srcW + (i + 1))
        else if r = .x14 then fs.mem (a10 (srcW + i)) else s.getR r := fun r => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte,
        hs10, hs11, hs12, hidxS, hsrcEq, h10', h11', h12']
    have hsmM : ∀ a, sm.mem a = if a = a10 (dstW + i) then fs.mem (a10 (srcW + i)) else s.mem a :=
      fun a => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hs11, hidxS, hidxD, hsrcEq]
    have hBr := core1_util_ctrl cid 26 (by decide) 0x838 (.bne .x12 .x0 0xfffffff6#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0x838 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0x83a 0x82e n i 2 sm (hsmR .x12) hiLt (by omega) rfl rfl]
      at hBr
    have hsmRF : RegsFrame [.x10, .x11, .x12, .x14] sm s :=
      hsm_eq ▸ execOpsPure_getR_frame _ s _ rfl
    have hsmF : FifosEq sm s := hsm_eq ▸ execOpsPure_fifos_of_noFifo _ s rfl
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = n then 0x83a else 0x82e) }, hB.trans hBr,
      by omega, rfl, hsmR .x10, hsmR .x11, hsmR .x12,
      fun k hk => by
        rw [mem_with_pc, hsmM]
        by_cases hki : k = i
        · subst hki
          simp
        · have hne : a10 (dstW + k) ≠ a10 (dstW + i) := bv10_ne (by omega) (by omega) (by omega)
          simp only [hne, ↓reduceIte]
          exact hcm k (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ a10 (dstW + i) := fun he => by
          subst he
          simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + i < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]
        exact hfm a (by omega),
      fun r hr => (hsmRF r hr).trans (hsR r hr), hsmF.trans hsf⟩
  have hRet := core1_util_ctrl cid 27 (by decide) 0x83a (.jalr .x0 .x1 0#32) 2 rfl fs2 rfl
    (by simpa using h2pc) trivial
  rw [execFastOp_jalr_ret _ _ _ _ ((h2R .x1 (by decide)).trans hra) hretAl] at hRet
  exact ⟨{ fs2 with pc := retPc }, hLoop.trans hRet, rfl, h2cm, h2fm,
    h2R .x2 (by decide), h2R .x1 (by decide), h2R .x26 (by decide), h2R .x27 (by decide), h2f⟩

theorem core1_copy_w8_spec (cid : CoreId) (fs : FastState) (srcW dstW : Nat) (retPc : BitVec 32)
    (hSrcHi : srcW + 8 ≤ 1024) (hDstLo : 966 ≤ dstW) (hDstHi : dstW + 8 ≤ 1024)
    (hDisj : srcW + 8 ≤ dstW ∨ dstW + 8 ≤ srcW)
    (hpc : fs.pc = 0x0000082c#32)
    (ha0 : fs.getR .x10 = w32 srcW) (ha1 : fs.getR .x11 = w32 dstW)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid copyW8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW = memSlice8 fs srcW ∧
      MemFrameRange dstW (dstW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs := by
  have h1 := core1_util_ctrl cid 25 (by decide) 0x82c (.addi .x12 .x0 8#32) 2 rfl fs rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x12 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  have h1pc : fs1.pc = 0x0000082e#32 := by
    rw [hfs1]
    dsimp only [execFastOp]
    rw [hpc]
    rfl
  have h1m : fs1.mem = fs.mem := hfs1 ▸ execFastOp_mem_of_noMem _ _ _ _ fs rfl
  have h1f : FifosEq fs1 fs := hfs1 ▸ execFastOp_fifos_of_noFifo _ _ _ _ fs rfl
  have h1R (r : SReg) (h : r ≠ .x12) : fs1.getR r = fs.getR r := by
    rw [hfs1]
    exact execFastOp_getR_of_ne _ _ _ _ fs r (by simpa [FastOp.dstReg?] using h.symm)
  have ⟨fs', hC, hpc', hcm, hfm, hx2, hx1, hx26, hx27, hf'⟩ :=
    core1_copy_w_spec cid fs1 srcW dstW 8 retPc (by decide) hSrcHi hDstLo hDstHi hDisj h1pc
      ((h1R .x10 (by decide)).trans ha0) ((h1R .x11 (by decide)).trans ha1)
      (by
        rw [hfs1]
        dsimp only [execFastOp]
        rw [getR_with_pc, getR_setR_same _ _ _ (by decide)]
        rfl)
      ((h1R .x1 (by decide)).trans hra) hretAl
  have hSlice : memSlice8 fs' dstW = memSlice8 fs srcW := by
    have h0 := hcm 0 (by decide)
    simp only [Nat.add_zero] at h0
    simp only [memSlice8, h0, hcm 1 (by decide), hcm 2 (by decide), hcm 3 (by decide),
      hcm 4 (by decide), hcm 5 (by decide), hcm 6 (by decide), hcm 7 (by decide), h1m]
  exact ⟨fs', h1.trans hC, hpc', hSlice, fun a ha => (hfm a ha).trans (congrFun h1m a),
    hx2.trans (h1R .x2 (by decide)), hx1.trans (h1R .x1 (by decide)),
    hx26.trans (h1R .x26 (by decide)), hx27.trans (h1R .x27 (by decide)), hf'.trans h1f⟩

/-- Closed PC trace of `init_p` (`0x816..0x82a`, 31 instructions). -/
def initPPcs : List (BitVec 32) :=
  fastBlockPcs core1InitPPreBlk ++
  (List.range 6).flatMap (fun _ => fastBlockPcs core1InitPBodyBlk ++ [0x00000824#32]) ++
  fastBlockPcs core1InitPPostBlk ++
  [0x0000082a#32]

theorem core1_init_p_spec (cid : CoreId) (fs : FastState) (dstW : Nat) (retPc : BitVec 32)
    (hLo : 966 ≤ dstW) (hHi : dstW + 8 ≤ 1024)
    (hpc : fs.pc = 0x00000816#32)
    (ha0 : fs.getR .x10 = w32 dstW)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc) :
    ∃ fs', Core1Pure cid initPPcs fs fs' ∧
      fs'.pc = retPc ∧
      memSlice8 fs' dstW =
        [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
         0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] ∧
      memVal8 fs' dstW = p25519 ∧
      MemFrameRange dstW (dstW + 8) fs' fs ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs := by
  have hPre := core1_util_straight cid 5 (by decide) 0x816 4 0x81e
    [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
     .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32] rfl fs hpc (by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial, trivial, trivial⟩
    rw [core1_getR_setR_ite]
    simp only [reduceCtorEq, ↓reduceIte, ha0]
    exact bv32_sw_ready dstW 0 (by
      rw [core1_imageBytes_eq]
      omega) (by omega) rfl)
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 0xffffffed#32, .sw .x13 .x10 0#32,
      .addi .x13 .x0 0xffffffff#32, .addi .x9 .x0 6#32] fs := ⟨_, rfl⟩
  rw [← hs0] at hPre
  have hidx0 : (w32 dstW + 0#32).extractLsb' 2 10 = a10 dstW := by
    simpa [Nat.add_zero] using extractWordIdx_add dstW 0 (by omega)
  have hs0R : ∀ r, s0.getR r =
      if r = .x9 then 6#32 else if r = .x13 then 0xffffffff#32 else fs.getR r := fun r => by
    rw [hs0]
    dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, core1_getR_x0, reduceCtorEq, ↓reduceIte]
    split <;> (try split) <;> rfl
  have hs0M : ∀ a, s0.mem a = if a = a10 dstW then 0xffffffed#32 else fs.mem a := fun a => by
    rw [hs0]
    dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, core1_getR_x0,
      reduceCtorEq, ↓reduceIte, ha0, hidx0]
    rfl
  let Inv : Nat → FastState → Prop := fun i s =>
    i ≤ 6 ∧ s.pc = BitVec.ofNat 32 (if i = 6 then 0x826 else 0x81e) ∧
    s.getR .x10 = w32 (dstW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (6 - i) ∧
    s.getR .x13 = 0xffffffff#32 ∧ s.mem (a10 dstW) = 0xffffffed#32 ∧
    (∀ k, 1 ≤ k → k ≤ i → s.mem (a10 (dstW + k)) = 0xffffffff#32) ∧
    MemFrameRange dstW (dstW + i + 1) s fs ∧ RegsFrame [.x9, .x10, .x13] s fs ∧ FifosEq s fs
  have hs0RF : RegsFrame [.x9, .x10, .x13] s0 fs := hs0 ▸ execOpsPure_getR_frame _ fs _ rfl
  have hs0F : FifosEq s0 fs := hs0 ▸ execOpsPure_fifos_of_noFifo _ fs rfl
  have hInv0 : Inv 0 { s0 with pc := BitVec.ofNat 32 0x81e } :=
    ⟨by decide, rfl,
     by rw [getR_with_pc, hs0R .x10]
        simpa using ha0,
     hs0R .x9, hs0R .x13,
     by rw [mem_with_pc, hs0M]
        simp,
     fun _ h1 h2 => by omega,
     fun a ha => by
       rw [mem_with_pc, hs0M]
       have hne : a ≠ a10 dstW := fun he => by
         subst he
         simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW < 1024)] at ha
         omega
       simp [hne],
     hs0RF, hs0F⟩
  have ⟨s1, hLoop, _, h1pc, h1x10, _, h1x13, h1m0, h1mk, h1fm, h1R, h1f⟩ := core1_range_loop cid
    (fastBlockPcs core1InitPBodyBlk ++ [0x00000824#32]) Inv 6
    { s0 with pc := BitVec.ofNat 32 0x81e } hInv0 fun i s hiLt hI => by
    rcases hI with ⟨_, hspc, hs10, hs9, hs13, hm0, hmk, hfm, hsR, hsf⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x81e := by simpa [show i ≠ 6 by omega] using hspc
    have h10' : w32 (dstW + i) + 4#32 = w32 (dstW + (i + 1)) := by
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + i) 1 (by omega)
    have hidx : (w32 (dstW + (i + 1)) + 0#32).extractLsb' 2 10 = a10 (dstW + (i + 1)) := by
      simpa [Nat.add_zero] using extractWordIdx_add (dstW + (i + 1)) 0 (by omega)
    have hB := core1_util_straight cid 6 (by decide) 0x81e 3 0x824
      [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32] rfl s hpc0 (by
      dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨trivial, ?_, trivial, trivial⟩
      rw [core1_getR_setR_ite]
      simp only [reduceCtorEq, ↓reduceIte, hs10, h10']
      exact bv32_sw_ready (dstW + (i + 1)) 0 (by
        rw [core1_imageBytes_eq]
        omega) (by omega) rfl)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.addi .x10 .x10 4#32, .sw .x13 .x10 0#32, .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have h9' : BitVec.ofNat 32 (6 - i) + 0xffffffff#32 = BitVec.ofNat 32 (6 - (i + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hsmR : ∀ r, sm.getR r =
        if r = .x9 then BitVec.ofNat 32 (6 - (i + 1))
        else if r = .x10 then w32 (dstW + (i + 1)) else s.getR r := fun r => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte, hs10, hs9, h10', h9']
    have hsmM : ∀ a, sm.mem a = if a = a10 (dstW + (i + 1)) then 0xffffffff#32 else s.mem a :=
      fun a => by
      rw [hsm_eq]
      dsimp only [execOpsPure, execOpPure]
      simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs10, hs13, h10', hidx]
    have hBr := core1_util_ctrl cid 23 (by decide) 0x824 (.bne .x9 .x0 0xfffffffa#32) 2 rfl
      { sm with pc := BitVec.ofNat 32 0x824 } rfl rfl trivial
    rw [execFastOp_bne_countdown _ _ _ _ 0x826 0x81e 6 i 2 sm (hsmR .x9) hiLt (by decide) rfl rfl]
      at hBr
    have hsmRF : RegsFrame [.x9, .x10, .x13] sm s := hsm_eq ▸ execOpsPure_getR_frame _ s _ rfl
    have hsmF : FifosEq sm s := hsm_eq ▸ execOpsPure_fifos_of_noFifo _ s rfl
    exact ⟨{ sm with pc := BitVec.ofNat 32 (if i + 1 = 6 then 0x826 else 0x81e) }, hB.trans hBr,
      by omega, rfl, hsmR .x10, hsmR .x9, (hsmR .x13).trans hs13,
      by rw [mem_with_pc, hsmM]
         have hne : a10 dstW ≠ a10 (dstW + (i + 1)) := bv10_ne (by omega) (by omega) (by omega)
         simp only [hne, ↓reduceIte]
         exact hm0,
      fun k hk1 hki => by
        rw [mem_with_pc, hsmM]
        by_cases hkeq : k = i + 1
        · subst hkeq
          simp
        · have hne : a10 (dstW + k) ≠ a10 (dstW + (i + 1)) :=
            bv10_ne (by omega) (by omega) (by omega)
          simp only [hne, ↓reduceIte]
          exact hmk k hk1 (by omega),
      fun a ha => by
        rw [mem_with_pc, hsmM]
        have hne : a ≠ a10 (dstW + (i + 1)) := fun he => by
          subst he
          simp only [a10, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : dstW + (i + 1) < 1024)] at ha
          omega
        simp only [hne, ↓reduceIte]
        exact hfm a (by omega),
      fun r hr => (hsmRF r hr).trans (hsR r hr), hsmF.trans hsf⟩
  have hPost := core1_util_straight cid 7 (by decide) 0x826 2 0x82a
    [.srli .x13 .x13 1, .sw .x13 .x10 4#32] rfl s1 (by simpa using h1pc) (by
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial⟩
    rw [core1_getR_setR_ite]
    simp only [reduceCtorEq, ↓reduceIte, h1x10]
    exact bv32_sw_ready (dstW + 6) 4 (by
      rw [core1_imageBytes_eq]
      omega) (by omega) rfl)
  obtain ⟨s2, hs2⟩ : ∃ x, x = execOpsPure [.srli .x13 .x13 1, .sw .x13 .x10 4#32] s1 := ⟨_, rfl⟩
  rw [← hs2] at hPost
  have hidx7 : (w32 (dstW + 6) + 4#32).extractLsb' 2 10 = a10 (dstW + 7) := by
    simpa [Nat.add_assoc] using extractWordIdx_add (dstW + 6) 1 (by omega)
  have hs2M : ∀ a, s2.mem a = if a = a10 (dstW + 7) then 0x7fffffff#32 else s1.mem a := fun a => by
    rw [hs2]
    dsimp only [execOpsPure, execOpPure]
    simp only [core1_mem_writeMem_ite, mem_setR, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h1x10, h1x13, hidx7]
    rfl
  have hs2R : RegsFrame [.x13] s2 s1 := hs2 ▸ execOpsPure_getR_frame _ s1 _ rfl
  have hRet := core1_util_ctrl cid 24 (by decide) 0x82a (.jalr .x0 .x1 0#32) 2 rfl
    { s2 with pc := BitVec.ofNat 32 0x82a } rfl rfl trivial
  rw [execFastOp_jalr_ret _ _ { s2 with pc := BitVec.ofNat 32 0x82a } _
    ((getR_with_pc ..).trans ((hs2R .x1 (by decide)).trans ((h1R .x1 (by decide)).trans hra)))
    hretAl] at hRet
  have hne7 : ∀ k, k < 7 → a10 (dstW + k) ≠ a10 (dstW + 7) := fun k hk =>
    bv10_ne (by omega) (by omega) (by omega)
  have hSlice : memSlice8 { s2 with pc := retPc } dstW =
      [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
       0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] := by
    have h0ne := hne7 0 (by decide)
    simp only [Nat.add_zero] at h0ne
    simp only [memSlice8, hs2M, h0ne, hne7 1 (by decide), hne7 2 (by decide),
      hne7 3 (by decide), hne7 4 (by decide), hne7 5 (by decide), hne7 6 (by decide), ↓reduceIte,
      h1m0, h1mk 1 (by decide) (by decide), h1mk 2 (by decide) (by decide),
      h1mk 3 (by decide) (by decide), h1mk 4 (by decide) (by decide),
      h1mk 5 (by decide) (by decide), h1mk 6 (by decide) (by decide)]
  have hPval : limbs32Val
      [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
       0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32] = p25519 := by decide +kernel
  have hs2F : FifosEq s2 s1 := hs2 ▸ execOpsPure_fifos_of_noFifo _ s1 rfl
  exact ⟨{ s2 with pc := retPc }, ((hPre.trans hLoop).trans hPost).trans hRet, rfl, hSlice,
    by rw [memVal8, hSlice, hPval],
    fun a ha => by
      rw [mem_with_pc, hs2M]
      have hne : a ≠ a10 (dstW + 7) := fun he => by
        subst he
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact h1fm a (by omega),
    (hs2R .x2 (by decide)).trans (h1R .x2 (by decide)),
    (hs2R .x1 (by decide)).trans (h1R .x1 (by decide)),
    (hs2R .x26 (by decide)).trans (h1R .x26 (by decide)),
    (hs2R .x27 (by decide)).trans (h1R .x27 (by decide)),
    hs2F.trans h1f⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
