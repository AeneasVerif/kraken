/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.CbsCbb.ProofsCbs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc `wp` Proofs for Exact 48B BoringSSL `CBB` (`CbsCbb.ProofsCbb`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) separation-logic
contracts and `Func.wp` proofs for all `23` `CBB` functions of `cbsCbb_module`:
- `cbb_get_base`, `cbb_on_error`, `CBB_zero`, `CBB_init_fixed`, `CBB_cleanup`,
- iterative bottom-up `CBB_flush` (arbitrary-depth child chains & error poison latching),
- `CBB_discard_child`, `CBB_finish`, `CBB_data`, `CBB_len`,
- `CBB_reserve`, `CBB_did_write`, `CBB_add_space`, `CBB_add_bytes`,
- `CBB_add_u{8,16,24,32,64}`, `cbb_add_length_prefixed`, `CBB_add_u{8,16,24}_length_prefixed`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC

/-! ## 1. 48B `CBB` Separation-Logic Predicates & Pure Flush Specification -/

public section

/-- 16-byte header of a top-level root `CBB` (`is_child = 0`) at `p`.
Its 32-byte `cbb_buffer_st` lives separately at `p + 16#64` so active child `CBB`s can hold
`base = p + 16#64` without aliasing the root header. -/
@[expose] def cbbRootHdr (p childPtr : BitVec 64) : Mem 64 → Prop :=
  cell64 p childPtr ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7

/-- 48-byte memory footprint of a child `CBB` (`is_child = 1`) at `p`. -/
@[expose] def cbbChildSlot (p nextChild basePtr offset : BitVec 64)
    (pendLen : BitVec 8) : Mem 64 → Prop :=
  cell64 p nextChild ⋆ cell (t := i8) (p + 8#64) 1#8 ⋆ region (p + 9#64) 7 ⋆
  cell64 (p + 16#64) basePtr ⋆ cell64 (p + 24#64) offset ⋆
  cell (t := i8) (p + 32#64) pendLen ⋆ region (p + 33#64) 15

/-- Uniform `CBB` node view at `p` (excluding `cbb_buffer_st` at `basePtr`):
root (`isChild = false`) owns `[p, p+16)` with `basePtr = p + 16#64`;
child (`isChild = true`) owns `[p, p+48)` (`cbbChildSlot`). -/
@[expose] def cbbNode (isChild : Bool) (p nextChild basePtr offset : BitVec 64)
    (pendLen : BitVec 8) : Mem 64 → Prop :=
  if isChild then
    cbbChildSlot p nextChild basePtr offset pendLen
  else
    fun m => basePtr = p + 16#64 ∧ cbbRootHdr p nextChild m

/-- Descriptor for one active child `CBB` in a parent's pending child chain. -/
structure CbbChildLink where
  ptr : BitVec 64
  offset : BitVec 64
  pendLen : BitVec 8

/-- Head pointer of a child chain (`0#64` if empty). -/
@[expose] def cbbChainNext : List CbbChildLink → BitVec 64
  | [] => 0#64
  | c :: _ => c.ptr

/-- Separation-logic footprint of an active child chain all referencing `basePtr`. -/
@[expose] def cbbChain (basePtr : BitVec 64) : List CbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest => fun m =>
      c.ptr ≠ 0#64 ∧
      (cbbChildSlot c.ptr (cbbChainNext rest) basePtr c.offset c.pendLen ⋆
        cbbChain basePtr rest) m

/-- Memory footprint of flushed/invalidated child `CBB` slots (`region c.ptr 48` each). -/
@[expose] def cbbFlushedRegions : List CbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest => region c.ptr 48 ⋆ cbbFlushedRegions rest

/-- Memory footprint of a discarded `CBB` child chain: every descendant's `child` and `base`
pointers are cleared to `NULL` (`0#64`), eliminating stale grandchild pointers. -/
@[expose] def cbbDiscardedChain : List CbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest => cbbChildSlot c.ptr 0#64 0#64 c.offset c.pendLen ⋆ cbbDiscardedChain rest

/-- Pure single-child length-prefix patch on `bufBs`. -/
@[expose] def cbbFlushChildPure (bufBs : List UInt8) (baseLen baseCap : BitVec 64)
    (c : CbbChildLink) : Option (List UInt8) :=
  let off := c.offset.toNat
  let pend := c.pendLen.toNat
  if off + pend < 2 ^ 64 ∧ off + pend ≤ baseLen.toNat ∧ baseLen.toNat ≤ baseCap.toNat then
    let payloadLen := baseLen.toNat - (off + pend)
    if payloadLen < 256 ^ pend then
      some (bufBs.take off ++ encodeBE pend payloadLen ++ bufBs.drop (off + pend))
    else none
  else none

/-- Pure bottom-up flush of a `CBB` child chain (innermost child at tail flushed first). -/
@[expose] def cbbFlushChainPure (bufBs : List UInt8) (baseLen baseCap : BitVec 64) :
    List CbbChildLink → Option (List UInt8)
  | [] => some bufBs
  | c :: rest =>
    match cbbFlushChainPure bufBs baseLen baseCap rest with
    | none => none
    | some bufBs' => cbbFlushChildPure bufBs' baseLen baseCap c

end

/-! ## 2. Bitfield, Region, & Child-Chain Structural Lemmas (`<= std3`) -/

private theorem cbb_error_zero_iff (b : cbb_buffer_st) :
    ((b._bf_24 >>> 1#32) &&& 1#32 = 0#32) ↔ b.error = 0#1 := by
  have h := c0Bf_extract_shr (uBits := 32) (bitOff := 1) (w := 1) (by decide) (by decide)
    b._bf_24
  change ((b._bf_24 >>> BitVec.ofNat 32 1) &&& BitVec.ofNat 32 ((1 <<< 1) - 1) = 0#32) ↔ _
  rw [h]; change ((b.error).setWidth 32 = 0#32) ↔ b.error = 0#1
  constructor
  · intro hz; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have hlt := b.error.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  · intro h0; rw [h0]; rfl

private theorem bv32_set_bit1_one (u : BitVec 32) :
    (u &&& 4294967293#32) ||| 2#32 = c0BfSet 1 1 u 1#1 := by
  have hm1 : (4294967293#32 : BitVec 32) = ~~~((BitVec.allOnes 1).setWidth 32 <<< 1) := by decide
  have hm2 : (2#32 : BitVec 32) = (1#1).setWidth 32 <<< 1 := by decide
  rw [hm1, hm2]; rfl

private theorem mrg_reg_step (n1 n2 n : Nat) {a p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 n1) (hs : n1 + n2 = n) (hf : n ≤ 2 ^ 64)
    (h : (region a n1 ⋆ (region p n2 ⋆ R)) m) : (region a n ⋆ R) m := by
  have h' : ((region a n1 ⋆ region p n2) ⋆ R) m := by framecalc using h
  rwa [region_merge_of_sum hp hs hf] at h'

private theorem cbbNode_split_only (isChild : Bool) (p next basePtr offset : BitVec 64)
    (pendLen : BitVec 8) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (cbbNode isChild p next basePtr offset pendLen ⋆ R) m) :
    ∃ (Fc : Mem 64 → Prop),
      (cell64 p next ⋆ Fc ⋆ R) m ∧
      ∀ (next' : BitVec 64) (R' : Mem 64 → Prop) m',
        (cell64 p next' ⋆ Fc ⋆ R') m' →
        (cbbNode isChild p next' basePtr offset pendLen ⋆ R') m' := by
  cases isChild
  · simp only [cbbNode, Bool.false_eq_true, ↓reduceIte, cbbRootHdr] at hm ⊢
    obtain ⟨hbp, h1⟩ := sep_pure_l.mp hm
    exact ⟨cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7, by framecalc using h1,
      fun next' R' m' hm' => sep_pure_l.mpr ⟨hbp, by framecalc using hm'⟩⟩
  · simp only [cbbNode, ↓reduceIte, cbbChildSlot] at hm ⊢
    exact ⟨cell (t := i8) (p + 8#64) 1#8 ⋆ region (p + 9#64) 7 ⋆
      cell64 (p + 16#64) basePtr ⋆ cell64 (p + 24#64) offset ⋆
      cell (t := i8) (p + 32#64) pendLen ⋆ region (p + 33#64) 15,
      by framecalc using hm, fun next' R' m' hm' => by framecalc using hm'⟩

private theorem cbbNode_split_child (isChild : Bool) (p next basePtr offset : BitVec 64)
    (pendLen : BitVec 8) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (cbbNode isChild p next basePtr offset pendLen ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (cell64 p next ⋆ F) m ∧
      ∀ (next' : BitVec 64) m', (cell64 p next' ⋆ F) m' →
        (cbbNode isChild p next' basePtr offset pendLen ⋆ R) m' := by
  obtain ⟨Fc, hFc, hPost⟩ := cbbNode_split_only isChild p next basePtr offset pendLen R hm
  exact ⟨Fc ⋆ R, by framecalc using hFc,
    fun next' m' hm' => hPost next' R m' (by framecalc using hm')⟩

private theorem cbbChildSlot_to_region (p next basePtr off : BitVec 64) (pend : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbChildSlot p next basePtr off pend ⋆ R) m) : (region p 48 ⋆ R) m := by
  unfold cbbChildSlot at h
  have h0 : (region p 8 ⋆ (region (p + 8#64) 1 ⋆ (region (p + 9#64) 7 ⋆
      (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 1 ⋆ (region (p + 33#64) 15 ⋆ R))))))) m := by framecalc
  have h0 := mrg_reg_step 8 1 9 rfl rfl (by decide) h0
  have h0 := mrg_reg_step 9 7 16 rfl rfl (by decide) h0
  have h0 := mrg_reg_step 16 8 24 rfl rfl (by decide) h0
  have h0 := mrg_reg_step 24 8 32 rfl rfl (by decide) h0
  have h0 := mrg_reg_step 32 1 33 rfl rfl (by decide) h0
  exact mrg_reg_step 33 15 48 rfl rfl (by decide) h0

public theorem cbbRoot_to_region (p next : BitVec 64) (b : cbb_buffer_st)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbRootHdr p next ⋆ Eq (b.At (p + 16#64)) ⋆ R) m) : (region p 48 ⋆ R) m := by
  unfold cbbRootHdr at h
  have h0 : (region p 8 ⋆ (region (p + 8#64) 1 ⋆ (region (p + 9#64) 7 ⋆
      (region (p + 16#64) 32 ⋆ R)))) m := by framecalc
  have h0 := mrg_reg_step 8 1 9 rfl rfl (by decide) h0
  have h0 := mrg_reg_step 9 7 16 rfl rfl (by decide) h0
  exact mrg_reg_step 16 32 48 rfl rfl (by decide) h0

private theorem cbbChain_to_flushed (basePtr : BitVec 64) (xs : List CbbChildLink)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbChain basePtr xs ⋆ R) m) : (cbbFlushedRegions xs ⋆ R) m := by
  induction xs generalizing R m with
  | nil => exact h
  | cons c rest ih =>
    unfold cbbChain at h
    obtain ⟨_, hc⟩ := sep_pure_l.mp h
    have hreg := cbbChildSlot_to_region _ _ _ _ _ (m := m) (by framecalc using hc)
    have hih := ih (by framecalc using hreg : (cbbChain basePtr rest ⋆ (region c.ptr 48 ⋆ R)) m)
    dsimp only [cbbFlushedRegions]; framecalc using hih

private theorem cbbFlushedRegions_append (a b : List CbbChildLink) :
    cbbFlushedRegions (a ++ b) = (cbbFlushedRegions a ⋆ cbbFlushedRegions b) := by
  induction a with
  | nil => simp [cbbFlushedRegions, emp_sep]
  | cons c rest ih => simp only [List.cons_append, cbbFlushedRegions, ih, sep_assoc]

private theorem cbbDiscardedChain_snoc (done : List CbbChildLink) (c : CbbChildLink) :
    cbbDiscardedChain (done ++ [c]) =
      (cbbDiscardedChain done ⋆ cbbChildSlot c.ptr 0#64 0#64 c.offset c.pendLen) := by
  induction done with
  | nil => simp [cbbDiscardedChain, emp_sep, sep_emp]
  | cons d rest ih => simp only [List.cons_append, cbbDiscardedChain, ih, sep_assoc]

private theorem zero48_to_root (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (cbbRootHdr p 0#64 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R) m := by
  have hz1 : (List.replicate 48 (0 : UInt8)) =
      Int.toBytes 8 (0#64).toInt ++
      (Int.toBytes 1 (0#8).toInt ++
      (List.replicate 7 (0 : UInt8) ++
      ({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).toBytes)) := by decide
  rw [hz1, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hreg : ∀ m0, Eq ((List.replicate 7 (0 : UInt8)).At (p + 9#64)) m0 →
      region (p + 9#64) 7 m0 := fun _ h0 => h0 ▸ ⟨List.replicate 7 0, rfl, rfl⟩
  have h' : (Eq ((List.replicate 7 (0 : UInt8)).At (p + 9#64)) ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R)) m := by framecalc using h
  have h'' := sep_mono hreg h'
  unfold cbbRootHdr; framecalc using h''

private theorem zero48_to_child_prep (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7 ⋆
      cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
      Eq ((List.replicate 4 (0 : UInt8)).At (p + 32#64)) ⋆ region (p + 36#64) 12 ⋆ R) m := by
  have hz : (List.replicate 48 (0 : UInt8)) =
      Int.toBytes 8 (0#64).toInt ++
      (Int.toBytes 1 (0#8).toInt ++
      (List.replicate 7 (0 : UInt8) ++
      (Int.toBytes 8 (0#64).toInt ++
      (Int.toBytes 8 (0#64).toInt ++
      (List.replicate 4 (0 : UInt8) ++ List.replicate 12 (0 : UInt8)))))) := by decide
  rw [hz, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate,
    eq_append_At (p + 8#64 + 1#64 + 7#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64 + 7#64 + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64 + 7#64 + 8#64 + 8#64) _ _ (by decide),
    List.length_replicate] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hr7 : ∀ m0, Eq ((List.replicate 7 (0 : UInt8)).At (p + 9#64)) m0 →
      region (p + 9#64) 7 m0 := fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have hr12 : ∀ m0, Eq ((List.replicate 12 (0 : UInt8)).At (p + 36#64)) m0 →
      region (p + 36#64) 12 m0 := fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have h1 : (Eq ((List.replicate 7 (0 : UInt8)).At (p + 9#64)) ⋆
      (Eq ((List.replicate 12 (0 : UInt8)).At (p + 36#64)) ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ Eq ((List.replicate 4 (0 : UInt8)).At (p + 32#64)) ⋆ R))) m := by
    framecalc using h
  have h2 : (region (p + 9#64) 7 ⋆ (region (p + 36#64) 12 ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ Eq ((List.replicate 4 (0 : UInt8)).At (p + 32#64)) ⋆ R))) m :=
    sep_mono hr7 (sep_mono_r (fun _ x => sep_mono hr12 x) h1)
  framecalc using h2

private theorem child_tail4_clear_asn1 (lenLen : BitVec 8) :
    let pk : List UInt8 := Int.toBytes 1 lenLen.toInt ++ [0, 0, 0]
    let ld : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes pk)
    Int.toBytes 4 ((ld &&& 4294967039#32) ||| 0#32).toInt =
      Int.toBytes 1 lenLen.toInt ++ [0, 0, 0] := by
  intro pk ld
  have hld : ld = lenLen.setWidth 32 := by
    dsimp only [ld, pk]; rw [toBytes_1_bv8]
    simp only [Int.ofBytes, List.cons_append, List.nil_append, List.foldr,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt lenLen.isLt, UInt8.toNat_zero,
      Int.ofNat_zero, Int.zero_mul, Int.zero_add]
    apply BitVec.eq_of_toNat_eq
    have hlt := lenLen.isLt
    simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : lenLen.toNat < 2 ^ 32)]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  have hmask : (lenLen.setWidth 32 &&& 4294967039#32) ||| 0#32 = lenLen.setWidth 32 := by
    rw [BitVec.or_zero]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk8 : k < 8
    · have hb : (4294967039#32 : BitVec 32).getLsbD k = true := by revert k; decide
      simp [hk8, hb]
    · have hge : lenLen.getLsbD k = false := BitVec.getLsbD_of_ge lenLen k (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
        hge, Bool.false_and]
  rw [hld, hmask]
  rw [← hld]; exact FC.toBytes_ofInt_ofBytes_eq 4 pk (by simp [pk, Int.toBytes_length])

private theorem cbbFlushChildPure_length {bufBs bufBs' : List UInt8}
    {baseLen baseCap : BitVec 64} {c : CbbChildLink}
    (hlen : bufBs.length = baseCap.toNat)
    (hf : cbbFlushChildPure bufBs baseLen baseCap c = some bufBs') :
    bufBs'.length = baseCap.toNat := by
  unfold cbbFlushChildPure at hf; dsimp only at hf
  split at hf
  · rename_i hc1; split at hf
    · cases hf
      have hls := length_splice_eq bufBs
        (encodeBE c.pendLen.toNat (baseLen.toNat - (c.offset.toNat + c.pendLen.toNat)))
        c.offset.toNat (by rw [encodeBE_length]; omega)
      rw [encodeBE_length] at hls; rw [hls, hlen]
    · cases hf
  · cases hf

private theorem cbbFlushChainPure_length {bufBs bufBs' : List UInt8}
    {baseLen baseCap : BitVec 64} {chain : List CbbChildLink}
    (hlen : bufBs.length = baseCap.toNat)
    (hf : cbbFlushChainPure bufBs baseLen baseCap chain = some bufBs') :
    bufBs'.length = baseCap.toNat := by
  induction chain generalizing bufBs' with
  | nil => cases hf; exact hlen
  | cons c rest ih =>
    unfold cbbFlushChainPure at hf
    cases hrest : cbbFlushChainPure bufBs baseLen baseCap rest with
    | none => rw [hrest] at hf; cases hf
    | some mid => rw [hrest] at hf; exact cbbFlushChildPure_length (ih hrest) hf

private theorem cbbFlushChainPure_append_singleton (bufBs : List UInt8)
    (baseLen baseCap : BitVec 64) (pref : List CbbChildLink) (cLast : CbbChildLink) :
    cbbFlushChainPure bufBs baseLen baseCap (pref ++ [cLast]) =
      match cbbFlushChildPure bufBs baseLen baseCap cLast with
      | none => none
      | some bufBs' => cbbFlushChainPure bufBs' baseLen baseCap pref := by
  induction pref with
  | nil =>
    simp only [List.nil_append, cbbFlushChainPure]
    cases cbbFlushChildPure bufBs baseLen baseCap cLast <;> rfl
  | cons c rest ih =>
    simp only [List.cons_append, cbbFlushChainPure, ih]
    cases cbbFlushChildPure bufBs baseLen baseCap cLast <;> rfl

/-- Chain segment whose last element's `child` pointer equals `tailNext`. -/
private def cbbChainSeg (basePtr tailNext : BitVec 64) : List CbbChildLink → Mem 64 → Prop
  | [] => emp
  | [c] => fun m => c.ptr ≠ 0#64 ∧ cbbChildSlot c.ptr tailNext basePtr c.offset c.pendLen m
  | c :: c' :: rest => fun m =>
      c.ptr ≠ 0#64 ∧
      (cbbChildSlot c.ptr c'.ptr basePtr c.offset c.pendLen ⋆
        cbbChainSeg basePtr tailNext (c' :: rest)) m

private theorem cbbChainSeg_zero (basePtr : BitVec 64) (xs : List CbbChildLink) :
    cbbChainSeg basePtr 0#64 xs = cbbChain basePtr xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => funext m; simp only [cbbChainSeg, cbbChain, cbbChainNext, sep_emp]
    | cons c' rest' => funext m; simp only [cbbChainSeg, cbbChain, cbbChainNext, ih]

private theorem cbbChainSeg_to_flushed (basePtr tailNext : BitVec 64) (xs : List CbbChildLink)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cbbChainSeg basePtr tailNext xs ⋆ R) m) : (cbbFlushedRegions xs ⋆ R) m := by
  induction xs generalizing R m with
  | nil => exact h
  | cons c rest ih =>
    cases rest with
    | nil =>
      unfold cbbChainSeg at h
      obtain ⟨_, hc⟩ := sep_pure_l.mp h
      have h2 := cbbChildSlot_to_region _ _ _ _ _ hc
      dsimp only [cbbFlushedRegions]; framecalc using h2
    | cons c' rest' =>
      unfold cbbChainSeg at h
      obtain ⟨_, hc⟩ := sep_pure_l.mp h
      have h2 := cbbChildSlot_to_region _ _ _ _ _ (m := m) (by framecalc using hc)
      have h3 := ih (by sep_ac h2 : (cbbChainSeg basePtr tailNext (c' :: rest') ⋆
        (region c.ptr 48 ⋆ R)) m)
      dsimp only [cbbFlushedRegions] at h3 ⊢; sep_ac h3

private theorem cbbChainSeg_snoc (basePtr nextTail : BitVec 64)
    (pref : List CbbChildLink) (c : CbbChildLink) (hc : c.ptr ≠ 0#64) :
    (cbbChainSeg basePtr c.ptr pref ⋆
      cbbChildSlot c.ptr nextTail basePtr c.offset c.pendLen) =
    cbbChainSeg basePtr nextTail (pref ++ [c]) := by
  induction pref with
  | nil =>
    funext m; apply propext; simp only [cbbChainSeg, emp_sep, List.nil_append]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  | cons p ps ih =>
    cases ps with
    | nil =>
      funext m; apply propext
      simp only [cbbChainSeg, List.cons_append, List.nil_append, sep_pure_l, sep_pure_r]
      exact ⟨fun ⟨hp, h⟩ => ⟨hp, hc, h⟩, fun ⟨hp, _, h⟩ => ⟨hp, h⟩⟩
    | cons p2 ps' =>
      funext m; apply propext
      simp only [cbbChainSeg, List.cons_append, sep_pure_l]
      constructor
      · rintro ⟨hp, h1⟩
        refine ⟨hp, ?_⟩
        have h' : (cbbChildSlot p.ptr p2.ptr basePtr p.offset p.pendLen ⋆
            (cbbChainSeg basePtr c.ptr (p2 :: ps') ⋆
              cbbChildSlot c.ptr nextTail basePtr c.offset c.pendLen)) m := by framecalc using h1
        rwa [ih] at h'
      · rintro ⟨hp, h'⟩
        refine ⟨hp, ?_⟩
        rw [← List.cons_append, ← ih] at h'
        framecalc using h'

private def lastLinkPtr (fallback : BitVec 64) : List CbbChildLink → BitVec 64
  | [] => fallback
  | [c] => c.ptr
  | _ :: rest => lastLinkPtr fallback rest

private theorem lastLinkPtr_snoc (fb : BitVec 64) (pref : List CbbChildLink) (c : CbbChildLink) :
    lastLinkPtr fb (pref ++ [c]) = c.ptr := by
  induction pref with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons p2 ps' => simpa [lastLinkPtr] using ih

private theorem cbbChainSeg_extract_tail (basePtr tailNext : BitVec 64)
    (xs : List CbbChildLink) (pLast : CbbChildLink) (QN : Mem 64 → Prop) {m : Mem 64}
    (hm : (cbbChainSeg basePtr tailNext (xs ++ [pLast]) ⋆ QN) m) :
    pLast.ptr ≠ 0#64 ∧
    (cbbChainSeg basePtr pLast.ptr xs ⋆
      cbbChildSlot pLast.ptr tailNext basePtr pLast.offset pLast.pendLen ⋆ QN) m := by
  induction xs generalizing QN m with
  | nil =>
    simp only [List.nil_append, cbbChainSeg, emp_sep, sep_pure_l] at hm ⊢
    exact hm
  | cons a bs ih =>
    cases bs with
    | nil =>
      simp only [List.cons_append, List.nil_append, cbbChainSeg, sep_pure_l] at hm ⊢
      rcases hm with ⟨ha, h1⟩
      have h3 : ((fun m => pLast.ptr ≠ 0#64 ∧
          cbbChildSlot pLast.ptr tailNext basePtr pLast.offset pLast.pendLen m) ⋆
          (cbbChildSlot a.ptr pLast.ptr basePtr a.offset a.pendLen ⋆ QN)) m := by sep_ac h1
      rcases sep_pure_l.mp h3 with ⟨hp, h4⟩
      refine ⟨hp, ?_⟩
      rw [sep_assoc]; exact sep_pure_l.mpr ⟨ha, by sep_ac h4⟩
    | cons b bs' =>
      simp only [List.cons_append, cbbChainSeg, sep_pure_l] at hm ⊢
      rcases hm with ⟨ha, hrest⟩
      rw [← List.cons_append] at hrest
      obtain ⟨hp, h2⟩ := ih (cbbChildSlot a.ptr b.ptr basePtr a.offset a.pendLen ⋆ QN) (m := m)
        (by sep_ac hrest)
      refine ⟨hp, ?_⟩
      rw [sep_assoc]; exact sep_pure_l.mpr ⟨ha, by sep_ac h2⟩

private theorem cbbChain_pop_parent_write (isChild : Bool)
    (cbbPtr basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (pref : List CbbChildLink) (cLast : CbbChildLink) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (cbbNode isChild cbbPtr (cbbChainNext (pref ++ [cLast])) basePtr offset pendLen ⋆
      cbbChainSeg basePtr cLast.ptr pref ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (cell64 (lastLinkPtr cbbPtr pref) cLast.ptr ⋆ F) m ∧
      ∀ m', (cell64 (lastLinkPtr cbbPtr pref) 0#64 ⋆ F) m' →
        (cbbNode isChild cbbPtr (cbbChainNext pref) basePtr offset pendLen ⋆
          cbbChain basePtr pref ⋆ R) m' := by
  cases hrev : pref.reverse with
  | nil =>
    have hp : pref = [] := List.reverse_eq_nil_iff.mp hrev; subst hp
    simp only [List.nil_append, cbbChainNext, cbbChainSeg, cbbChain, sep_emp,
      lastLinkPtr] at hm ⊢
    obtain ⟨F, hF, hFpost⟩ :=
      cbbNode_split_child isChild cbbPtr cLast.ptr basePtr offset pendLen R hm
    exact ⟨F, hF, fun m' hm' => hFpost 0#64 m' hm'⟩
  | cons pLast initRev =>
    have hp : pref = initRev.reverse ++ [pLast] := by
      have := congrArg List.reverse hrev; simpa using this
    subst hp
    have hnextEq : cbbChainNext ((initRev.reverse ++ [pLast]) ++ [cLast]) =
        cbbChainNext (initRev.reverse ++ [pLast]) := by cases initRev.reverse <;> rfl
    rw [hnextEq] at hm; rw [lastLinkPtr_snoc]
    obtain ⟨hpNz, hmUnp⟩ := cbbChainSeg_extract_tail basePtr cLast.ptr initRev.reverse pLast
      (cbbNode isChild cbbPtr (cbbChainNext (initRev.reverse ++ [pLast])) basePtr offset pendLen ⋆
        R) (m := m)
      (by sep_ac hm)
    unfold cbbChildSlot at hmUnp
    refine ⟨cell (t := i8) (pLast.ptr + 8#64) 1#8 ⋆ region (pLast.ptr + 9#64) 7 ⋆
      cell64 (pLast.ptr + 16#64) basePtr ⋆ cell64 (pLast.ptr + 24#64) pLast.offset ⋆
      cell (t := i8) (pLast.ptr + 32#64) pLast.pendLen ⋆ region (pLast.ptr + 33#64) 15 ⋆
      cbbChainSeg basePtr pLast.ptr initRev.reverse ⋆
      cbbNode isChild cbbPtr (cbbChainNext (initRev.reverse ++ [pLast]))
        basePtr offset pendLen ⋆ R,
      by framecalc using hmUnp, fun m' hm' => ?_⟩
    have hpack : ((cbbChainSeg basePtr pLast.ptr initRev.reverse ⋆
        cbbChildSlot pLast.ptr 0#64 basePtr pLast.offset pLast.pendLen) ⋆
        (cbbNode isChild cbbPtr (cbbChainNext (initRev.reverse ++ [pLast]))
          basePtr offset pendLen ⋆ R)) m' := by unfold cbbChildSlot; framecalc using hm'
    rw [cbbChainSeg_snoc basePtr 0#64 initRev.reverse pLast hpNz, cbbChainSeg_zero] at hpack
    framecalc using hpack

/-! ## 3. FrameCalc Contracts (`Spec`) for All 23 `CBB` Functions -/

public section

@[expose] def cbbGetBaseSpec : Spec [i64] [i64] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ R) m ∧
    Q (basePtr, ()) m

@[expose] def cbbOnErrorSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    if basePtr = 0#64 then
      (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ R) m ∧
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ R) m' → Q () m'
    else
      ∃ (base : cbb_buffer_st),
        (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ Eq (base.At basePtr) ⋆ R) m ∧
        ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
          Eq ((base.set_error 1#1).At basePtr) ⋆ R) m' → Q () m'

@[expose] def cbbZeroSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (R : Mem 64 → Prop), (region cbbPtr 48 ⋆ R) m ∧
    ∀ m', (Eq ((List.replicate 48 (0 : UInt8)).At cbbPtr) ⋆ R) m' → Q () m'

@[expose] def cbbInitFixedSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, bufPtr, cap, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region cbbPtr 48 ⋆ R) m ∧
      ∀ m', (cbbRootHdr cbbPtr 0#64 ⋆
        Eq (({ buf := bufPtr, len := 0#64, cap := cap, _bf_24 := 0#32, _pad0 := 0#32 } :
          cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' → Q (1#32, ()) m'

@[expose] def cbbCleanupSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    if isChild then
      (cbbNode true cbbPtr nextChild basePtr offset pendLen ⋆ R) m ∧ Q () m
    else
      ∃ (base : cbb_buffer_st),
        (cbbRootHdr cbbPtr nextChild ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
        ∀ m', (cbbRootHdr cbbPtr nextChild ⋆
          Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' → Q () m'

@[expose] def cbbFlushSpec : Spec [i64] [i32] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (chain : List CbbChildLink) (R : Mem 64 → Prop),
    if basePtr = 0#64 then
      (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆ R) m ∧
      Q (0#32, ()) m
    else
      ∃ (base : cbb_buffer_st),
        if base.error ≠ 0#1 then
          (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆
            Eq (base.At basePtr) ⋆ R) m ∧
          Q (0#32, ()) m
        else
          ∃ (bufBs : List UInt8), bufBs.length = base.cap.toNat ∧
            (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆
              cbbChain basePtr chain ⋆ Eq (base.At basePtr) ⋆ Eq (bufBs.At base.buf) ⋆ R) m ∧
            match cbbFlushChainPure bufBs base.len base.cap chain with
            | some bufBs' =>
              ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                cbbFlushedRegions chain ⋆ Eq (base.At basePtr) ⋆
                Eq (bufBs'.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
            | none =>
              ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
                (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                  cbbFlushedRegions chain ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆
                  Eq (bufBs'.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbDiscardChildSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (chBasePtr : BitVec 64) (chain : List CbbChildLink) (R : Mem 64 → Prop),
    match chain with
    | [] =>
      (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ R) m ∧ Q () m
    | c0 :: rest =>
      if basePtr = 0#64 then
        (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
          cbbChain chBasePtr (c0 :: rest) ⋆ R) m ∧
        ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
          cbbDiscardedChain (c0 :: rest) ⋆ R) m' → Q () m'
      else
        ∃ (base : cbb_buffer_st),
          (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
            cbbChain chBasePtr (c0 :: rest) ⋆ Eq (base.At basePtr) ⋆ R) m ∧
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            cbbDiscardedChain (c0 :: rest) ⋆
            Eq (({ base with len := c0.offset } : cbb_buffer_st).At basePtr) ⋆ R) m' → Q () m'

@[expose] def cbbFinishSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, outLenPtr, ()) m Q _ =>
    ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
      (R : Mem 64 → Prop),
      if isChild then
        (cbbNode true cbbPtr nextChild basePtr offset pendLen ⋆ R) m ∧ Q (0#32, ()) m
      else
        ∃ (chain : List CbbChildLink) (base : cbb_buffer_st) (bufBs : List UInt8)
          (d0 l0 : BitVec 64),
          nextChild = cbbChainNext chain ∧ cbbPtr + 16#64 ≠ 0#64 ∧
          base.error = 0#1 ∧ bufBs.length = base.cap.toNat ∧
          let outDataMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr d0
          let outLenMem := if outLenPtr = 0#64 then emp else cell64 outLenPtr l0
          (cbbRootHdr cbbPtr (cbbChainNext chain) ⋆ cbbChain (cbbPtr + 16#64) chain ⋆
            Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆
            outDataMem ⋆ outLenMem ⋆ R) m ∧
          match cbbFlushChainPure bufBs base.len base.cap chain with
          | some bufBs' =>
            let outDataPost := if outDataPtr = 0#64 then emp else cell64 outDataPtr base.buf
            let outLenPost := if outLenPtr = 0#64 then emp else cell64 outLenPtr base.len
            ∀ m', (cbbRootHdr cbbPtr 0#64 ⋆ cbbFlushedRegions chain ⋆
              Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
              Eq (bufBs'.At base.buf) ⋆ outDataPost ⋆ outLenPost ⋆ R) m' → Q (1#32, ()) m'
          | none =>
            ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
              (cbbRootHdr cbbPtr 0#64 ⋆ cbbFlushedRegions chain ⋆
                Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆
                Eq (bufBs'.At base.buf) ⋆ outDataMem ⋆ outLenMem ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbDataSpec : Spec [i64] [i64] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    if isChild then
      if basePtr = 0#64 then
        (cbbChildSlot cbbPtr nextChild 0#64 offset pendLen ⋆ R) m ∧ Q (0#64, ()) m
      else
        ∃ (base : cbb_buffer_st),
          (cbbChildSlot cbbPtr nextChild basePtr offset pendLen ⋆ Eq (base.At basePtr) ⋆ R) m ∧
          let offOk := base.error = 0#1 ∧
            offset.toNat + pendLen.toNat < 2 ^ 64 ∧
            offset.toNat + pendLen.toNat ≤ base.len.toNat
          Q (if offOk then base.buf + (offset + pendLen.setWidth 64) else 0#64, ()) m
    else
      ∃ (base : cbb_buffer_st),
        (cbbRootHdr cbbPtr nextChild ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
        Q (if base.error = 0#1 then base.buf else 0#64, ()) m

@[expose] def cbbLenSpec : Spec [i64] [i64] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    if isChild then
      if basePtr = 0#64 then
        (cbbChildSlot cbbPtr nextChild 0#64 offset pendLen ⋆ R) m ∧ Q (0#64, ()) m
      else
        ∃ (base : cbb_buffer_st),
          (cbbChildSlot cbbPtr nextChild basePtr offset pendLen ⋆ Eq (base.At basePtr) ⋆ R) m ∧
          let offOk := base.error = 0#1 ∧
            offset.toNat + pendLen.toNat < 2 ^ 64 ∧
            offset.toNat + pendLen.toNat ≤ base.len.toNat
          Q (if offOk then base.len - (offset + pendLen.setWidth 64) else 0#64, ()) m
    else
      ∃ (base : cbb_buffer_st),
        (cbbRootHdr cbbPtr nextChild ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
        Q (if base.error = 0#1 then base.len else 0#64, ()) m

/-- Shared post-flush specification combinator for all auto-flushing `CBB` writer functions. -/
@[expose] def cbbWithFlush (cbbPtr : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (extraPre : Mem 64 → Prop)
    (cont : Bool → BitVec 64 → BitVec 64 → BitVec 8 → List CbbChildLink →
      cbb_buffer_st → List UInt8 → (Mem 64 → Prop) → Prop) : Prop :=
  ∃ (isChild : Bool) (basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (chain : List CbbChildLink) (R : Mem 64 → Prop),
    if basePtr = 0#64 then
      (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆
        extraPre ⋆ R) m ∧ Q (0#32, ()) m
    else
      ∃ (base : cbb_buffer_st),
        if base.error ≠ 0#1 then
          (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆
            Eq (base.At basePtr) ⋆ extraPre ⋆ R) m ∧ Q (0#32, ()) m
        else
          ∃ (bufBs : List UInt8), bufBs.length = base.cap.toNat ∧
            (cbbNode isChild cbbPtr (cbbChainNext chain) basePtr offset pendLen ⋆
              cbbChain basePtr chain ⋆ Eq (base.At basePtr) ⋆ Eq (bufBs.At base.buf) ⋆
              extraPre ⋆ R) m ∧
            match cbbFlushChainPure bufBs base.len base.cap chain with
            | some bufBs1 => cont isChild basePtr offset pendLen chain base bufBs1 R
            | none =>
              ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
                (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                  cbbFlushedRegions chain ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆
                  Eq (bufBs'.At base.buf) ⋆ extraPre ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbReserveSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, len, ()) m Q _ =>
    ∃ (out0 : BitVec 64),
      let outMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr out0
      cbbWithFlush cbbPtr m Q outMem fun isChild basePtr offset pendLen chain base bufBs1 R =>
        if base.len.toNat + len.toNat ≤ base.cap.toNat then
          let outPost := if outDataPtr = 0#64 then emp
            else cell64 outDataPtr (base.buf + base.len)
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq (base.At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ outPost ⋆ R) m' → Q (1#32, ()) m'
        else
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ outMem ⋆ R) m' →
            Q (0#32, ()) m'

@[expose] def cbbDidWriteSpec : Spec [i64, i64] [i32] := fun (cbbPtr, len, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (R : Mem 64 → Prop),
    if basePtr = 0#64 then
      (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ R) m ∧ Q (0#32, ()) m
    else
      ∃ (base : cbb_buffer_st),
        (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ Eq (base.At basePtr) ⋆ R) m ∧
        if base.error ≠ 0#1 then
          Q (0#32, ()) m
        else if nextChild = 0#64 ∧ base.len.toNat + len.toNat ≤ base.cap.toNat then
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            Eq (({ base with len := base.len + len } : cbb_buffer_st).At basePtr) ⋆ R) m' →
            Q (1#32, ()) m'
        else
          ∀ m', (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆
            Eq ((base.set_error 1#1).At basePtr) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddSpaceSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, len, ()) m Q _ =>
    ∃ (out0 : BitVec 64),
      let outMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr out0
      cbbWithFlush cbbPtr m Q outMem fun isChild basePtr offset pendLen chain base bufBs1 R =>
        if base.len.toNat + len.toNat ≤ base.cap.toNat then
          let outPost := if outDataPtr = 0#64 then emp
            else cell64 outDataPtr (base.buf + base.len)
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + len } : cbb_buffer_st).At basePtr) ⋆
            Eq (bufBs1.At base.buf) ⋆ outPost ⋆ R) m' → Q (1#32, ()) m'
        else
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ outMem ⋆ R) m' →
            Q (0#32, ()) m'

@[expose] def cbbAddBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    ∃ (dataBs : List UInt8), dataBs.length = len.toNat ∧
      cbbWithFlush cbbPtr m Q (Eq (dataBs.At dataPtr))
        fun isChild basePtr offset pendLen chain base bufBs1 R =>
        if base.len.toNat + len.toNat ≤ base.cap.toNat then
          let bufBs2 := bufBs1.take base.len.toNat ++ dataBs ++
            bufBs1.drop (base.len.toNat + len.toNat)
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + len } : cbb_buffer_st).At basePtr) ⋆
            Eq (bufBs2.At base.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
        else
          ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
            Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆
            Eq (dataBs.At dataPtr) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU8Spec : Spec [i64, i8] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  cbbWithFlush cbbPtr m Q emp fun isChild basePtr offset pendLen chain base bufBs1 R =>
    if base.len.toNat + 1 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ [UInt8.ofNat v.toNat] ++
        bufBs1.drop (base.len.toNat + 1)
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (({ base with len := base.len + 1#64 } : cbb_buffer_st).At basePtr) ⋆
        Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU16Spec : Spec [i64, i16] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  cbbWithFlush cbbPtr m Q emp fun isChild basePtr offset pendLen chain base bufBs1 R =>
    if base.len.toNat + 2 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ encodeU16BE v.toNat ++
        bufBs1.drop (base.len.toNat + 2)
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (({ base with len := base.len + 2#64 } : cbb_buffer_st).At basePtr) ⋆
        Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU24Spec : Spec [i64, i32] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  cbbWithFlush cbbPtr m Q emp fun isChild basePtr offset pendLen chain base bufBs1 R =>
    if v.toNat < 2 ^ 24 ∧ base.len.toNat + 3 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ encodeU24BE v.toNat ++
        bufBs1.drop (base.len.toNat + 3)
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (({ base with len := base.len + 3#64 } : cbb_buffer_st).At basePtr) ⋆
        Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU32Spec : Spec [i64, i32] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  cbbWithFlush cbbPtr m Q emp fun isChild basePtr offset pendLen chain base bufBs1 R =>
    if base.len.toNat + 4 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ encodeU32BE v.toNat ++
        bufBs1.drop (base.len.toNat + 4)
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (({ base with len := base.len + 4#64 } : cbb_buffer_st).At basePtr) ⋆
        Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU64Spec : Spec [i64, i64] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  cbbWithFlush cbbPtr m Q emp fun isChild basePtr offset pendLen chain base bufBs1 R =>
    if base.len.toNat + 8 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ encodeU64BE v.toNat ++
        bufBs1.drop (base.len.toNat + 8)
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (({ base with len := base.len + 8#64 } : cbb_buffer_st).At basePtr) ⋆
        Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddLenPrefixedSpec : Spec [i64, i64, i8] [i32] :=
  fun (cbbPtr, outPtr, lenLen, ()) m Q _ =>
    cbbWithFlush cbbPtr m Q (region outPtr 48)
      fun isChild basePtr offset pendLen chain base bufBs1 R =>
      if base.len.toNat + lenLen.toNat ≤ base.cap.toNat then
        let bufBs2 := bufBs1.take base.len.toNat ++ List.replicate lenLen.toNat 0 ++
          bufBs1.drop (base.len.toNat + lenLen.toNat)
        ∀ m', (cbbNode isChild cbbPtr outPtr basePtr offset pendLen ⋆
          cbbChildSlot outPtr 0#64 basePtr base.len lenLen ⋆ cbbFlushedRegions chain ⋆
          Eq (({ base with len := base.len + lenLen.setWidth 64 } : cbb_buffer_st).At basePtr) ⋆
          Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
      else
        ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
          Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆
          region outPtr 48 ⋆ R) m' → Q (0#32, ()) m'

@[expose] def cbbAddU8LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X => cbbAddLenPrefixedSpec (cbbPtr, outPtr, 1#8, ()) m Q X

@[expose] def cbbAddU16LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X => cbbAddLenPrefixedSpec (cbbPtr, outPtr, 2#8, ()) m Q X

@[expose] def cbbAddU24LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X => cbbAddLenPrefixedSpec (cbbPtr, outPtr, 3#8, ()) m Q X

end

/-! ## 4. Derived `wp` Helpers for Internal `CBB` Callees -/

private theorem sep_eq_buf {A B C D : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ Eq (bs₁.At p) ⋆ D ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ B ⋆ C ⋆ Eq (bs₂.At p) ⋆ D ⋆ R) m := heq ▸ hm

private theorem wp_call_has {Γ : Env} {f : Sym} {as bs rs : List Ty} {S : Spec as bs}
    (h : Γ.Has f S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, h (vals args) m _ X hs,
    fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem cbbFlushGuard_zero {Γ : Env} {k : Expr Val Cont [i32]}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} (hQ : Q (0#32, ()) m) :
    wp Γ Q X (Expr.let_ (op2 (.ne i32) (Arg.var 0#32) (Arg.imm 0#32)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) k (Expr.ret (Arg.imm 0#32, ()))) m := by
  sym => fsteps

private theorem cbbFlushGuard_one {Γ : Env} {k : Expr Val Cont [i32]}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} (hk : wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ (op2 (.ne i32) (Arg.var 1#32) (Arg.imm 0#32)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) k (Expr.ret (Arg.imm 0#32, ()))) m := by
  sym => fsteps; ftactic => exact hk

private theorem wp_cbb_flush_guard {Γ : Env} (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    {cbbPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {extraPre : Mem 64 → Prop} {k : Expr Val Cont [i32]}
    {cont : Bool → BitVec 64 → BitVec 64 → BitVec 8 → List CbbChildLink →
      cbb_buffer_st → List UInt8 → (Mem 64 → Prop) → Prop}
    (hpre : cbbWithFlush cbbPtr m Q extraPre cont)
    (hk : ∀ isChild basePtr offset pendLen chain base bufBs1 R m1,
      basePtr ≠ 0#64 → base.error = 0#1 → bufBs1.length = base.cap.toNat →
      (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
        cbbFlushedRegions chain ⋆ Eq (base.At basePtr) ⋆ Eq (bufBs1.At base.buf) ⋆
        extraPre ⋆ R) m1 →
      cont isChild basePtr offset pendLen chain base bufBs1 R →
      wp Γ Q X k m1) :
    wp Γ Q X (Expr.call "CBB_flush" (as := [i64]) (bs := [i32]) (Arg.var cbbPtr, ()) fun p =>
      Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0#32)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) k (Expr.ret (Arg.imm 0#32, ()))) m := by
  rcases hpre with ⟨isChild, basePtr, offset, pendLen, chain, R, hbody⟩
  refine wp_call_has hFlush ?_
  dsimp only [vals, Arg.val]
  refine ⟨isChild, basePtr, offset, pendLen, chain, extraPre ⋆ R, ?_⟩
  by_cases hnull : basePtr = 0#64
  · rw [ite_eq_left hnull] at hbody ⊢; rcases hbody with ⟨hm, hQ⟩
    exact ⟨by framecalc using hm, cbbFlushGuard_zero hQ⟩
  · rw [ite_eq_right hnull] at hbody ⊢; rcases hbody with ⟨base, hbase⟩
    refine ⟨base, ?_⟩
    by_cases herr : base.error ≠ 0#1
    · rw [ite_eq_left herr] at hbase ⊢; rcases hbase with ⟨hm, hQ⟩
      exact ⟨by framecalc using hm, cbbFlushGuard_zero hQ⟩
    · have herr0 : base.error = 0#1 := by
        cases h : base.error == 0#1
        · exfalso; exact herr (by intro h0; simp [h0] at h)
        · exact eq_of_beq h
      rw [ite_eq_right herr] at hbase ⊢; rcases hbase with ⟨bufBs, hbufL, hm, hmatch⟩
      refine ⟨bufBs, hbufL, by framecalc using hm, ?_⟩
      cases hfl : cbbFlushChainPure bufBs base.len base.cap chain with
      | none =>
        rw [hfl] at hmatch; intro bufBs' m' hbufL' hm'
        exact cbbFlushGuard_zero (hmatch bufBs' m' hbufL' (by framecalc using hm'))
      | some bufBs1 =>
        rw [hfl] at hmatch; intro m1 hm1
        have hbuf1L : bufBs1.length = base.cap.toNat := cbbFlushChainPure_length hbufL hfl
        exact cbbFlushGuard_one (hk isChild basePtr offset pendLen chain base bufBs1 R m1
          hnull herr0 hbuf1L (by framecalc using hm1) hmatch)

private def cbbOnErrorNonNullSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (isChild : Bool) (nextChild basePtr offset : BitVec 64) (pendLen : BitVec 8)
    (base : cbb_buffer_st) (R : Mem 64 → Prop),
    basePtr ≠ 0#64 ∧
    (cbbNode isChild cbbPtr nextChild basePtr offset pendLen ⋆ Eq (base.At basePtr) ⋆ R) m ∧
    ∀ m', (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
      Eq ((base.set_error 1#1).At basePtr) ⋆ R) m' → Q () m'

private theorem has_cbbOnError_nonNull {Γ : Env} (h : Γ.Has "cbb_on_error" cbbOnErrorSpec) :
    Γ.Has "cbb_on_error" cbbOnErrorNonNullSpec := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, base, R, hne, hm, hQ⟩
  refine h _ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, ?_⟩
  rw [ite_eq_right hne]; exact ⟨base, hm, hQ⟩

private def cbbCleanupRootSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (nextChild : BitVec 64) (base : cbb_buffer_st) (R : Mem 64 → Prop),
    (cbbRootHdr cbbPtr nextChild ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
    ∀ m', (cbbRootHdr cbbPtr nextChild ⋆
      Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' → Q () m'

private theorem has_cbbCleanup_root {Γ : Env} (h : Γ.Has "CBB_cleanup" cbbCleanupSpec) :
    Γ.Has "CBB_cleanup" cbbCleanupRootSpec := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨nextChild, base, R, hm, hQ⟩
  refine h _ m Q X ⟨false, nextChild, cbbPtr + 16#64, 0#64, 0#8, R, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨base, hm, hQ⟩

/-! ## 5. `CBB` Core `Func.wp` Proofs (`cbb_get_base` .. `CBB_len`) -/

public section

theorem cbb_get_base_wp (Γ : Env) :
    ∀ a m Q X, cbbGetBaseSpec a m Q X → Func.wp Γ cbb_get_base_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hm, hQ⟩
  unfold Func.wp cbb_get_base_body
  cases isChild
  · simp only [cbbNode, Bool.false_eq_true, ↓reduceIte, cbbRootHdr] at hm
    obtain ⟨hbp, hm1⟩ := sep_pure_l.mp hm; subst hbp; sym => fsteps
  · simp only [cbbNode, ↓reduceIte, cbbChildSlot] at hm; sym => fsteps

theorem cbb_on_error_wp (Γ : Env) (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbOnErrorSpec a m Q X → Func.wp Γ cbb_on_error_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp cbb_on_error_body
  by_cases hnull : basePtr = 0#64
  · rw [ite_eq_left hnull] at hbody; rcases hbody with ⟨hm, hQ⟩
    sym =>
      fsteps; fcall hGetBase
      ftactic =>
        obtain ⟨Fc, hFc, hFcPost⟩ := cbbNode_split_child isChild cbbPtr nextChild basePtr
          offset pendLen R hm
      fsteps
      tactic => exact hFcPost 0#64 _ (by framecalc)
  · rw [ite_eq_right hnull] at hbody; rcases hbody with ⟨base, hm, hQ⟩
    sym =>
      fsteps; fcall hGetBase
      ftactic =>
        obtain ⟨Fc, hmSplit, hFcPost⟩ := cbbNode_split_only isChild cbbPtr nextChild basePtr
          offset pendLen (Eq (base.At basePtr) ⋆ R) (m := m) (by framecalc using hm)
        clear hm
      fsteps
      tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one base._bf_24]
        simp only [sep_assoc]; refine hFcPost 0#64 _ _ ?_; framecalc

private theorem region8_to_cell64_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  obtain ⟨bs, hl, h1⟩ := region_sep_elim h
  exact ⟨BitVec.ofInt 64 (Int.ofBytes bs), sep_mono (FC.cell64_of_bytes a bs hl) h1⟩

theorem CBB_zero_wp (Γ : Env) :
    ∀ a m Q X, cbbZeroSpec a m Q X → Func.wp Γ CBB_zero_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp CBB_zero_body
  let split8 (a : BitVec 64) (n : Nat) (h : 8 + n ≤ 2 ^ 64) :=
    region_split_eq (a := a) (n1 := 8) (n2 := n) rfl h
  rw [split8 cbbPtr 40 (by decide), split8 (cbbPtr + 8#64) 32 (by decide),
    ptr_add_ofNat_assoc, split8 (cbbPtr + 16#64) 24 (by decide), ptr_add_ofNat_assoc,
    split8 (cbbPtr + 24#64) 16 (by decide), ptr_add_ofNat_assoc,
    split8 (cbbPtr + 32#64) 8 (by decide), ptr_add_ofNat_assoc] at hm
  obtain ⟨v0, hm⟩ := region8_to_cell64_sep (a := cbbPtr) (m := m) (by framecalc using hm)
  obtain ⟨v1, hm⟩ := region8_to_cell64_sep (a := cbbPtr + 8#64) (m := m) (by framecalc using hm)
  obtain ⟨v2, hm⟩ := region8_to_cell64_sep (a := cbbPtr + 16#64) (m := m) (by framecalc using hm)
  obtain ⟨v3, hm⟩ := region8_to_cell64_sep (a := cbbPtr + 24#64) (m := m) (by framecalc using hm)
  obtain ⟨v4, hm⟩ := region8_to_cell64_sep (a := cbbPtr + 32#64) (m := m) (by framecalc using hm)
  obtain ⟨v5, hm⟩ := region8_to_cell64_sep (a := cbbPtr + 40#64) (m := m) (by framecalc using hm)
  sym =>
    fsteps
    tactic =>
      have hrep8 : Int.toBytes 8 (0#64).toInt = List.replicate 8 (0 : UInt8) := rfl
      have h48 : List.replicate 48 (0 : UInt8) =
          List.replicate 8 0 ++ (List.replicate 8 0 ++ (List.replicate 8 0 ++
          (List.replicate 8 0 ++ (List.replicate 8 0 ++ List.replicate 8 0)))) := rfl
      rw [h48, eq_append_At cbbPtr _ _ (by decide), List.length_replicate,
        eq_append_At (cbbPtr + 8#64) _ _ (by decide), List.length_replicate,
        eq_append_At (cbbPtr + 8#64 + 8#64) _ _ (by decide), List.length_replicate,
        eq_append_At (cbbPtr + 8#64 + 8#64 + 8#64) _ _ (by decide), List.length_replicate,
        eq_append_At (cbbPtr + 8#64 + 8#64 + 8#64 + 8#64) _ _ (by decide), List.length_replicate]
      simp only [ptr_add_ofNat_assoc, ← hrep8]
      rename_i hmLast; framecalc using hmLast

theorem CBB_init_fixed_wp (Γ : Env) (hZero : Γ.Has "CBB_zero" cbbZeroSpec) :
    ∀ a m Q X, cbbInitFixedSpec a m Q X → Func.wp Γ CBB_init_fixed_body a m Q X := by
  rintro ⟨cbbPtr, bufPtr, cap, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp CBB_init_fixed_body
  sym =>
    fsteps; fcall hZero
    ftactic =>
      have hmRoot := zero48_to_root cbbPtr hm
      clear hm
      unfold cbbRootHdr at hmRoot hQ
    fsteps
    tactic =>
      have hz1 : ((0#32 : BitVec 32) &&& 4294967294#32) ||| 0#32 = 0#32 := by decide
      have hz2 : ((0#32 : BitVec 32) &&& 4294967293#32) ||| 0#32 = 0#32 := by decide
      simp only [hz1, hz2] at *; framecalc

theorem CBB_cleanup_wp (Γ : Env) :
    ∀ a m Q X, cbbCleanupSpec a m Q X → Func.wp Γ CBB_cleanup_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp CBB_cleanup_body
  cases isChild
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    rcases hbody with ⟨base, hm, hQ⟩
    unfold cbbRootHdr at hm hQ
    sym => fsteps; framecalc
  · simp only [↓reduceIte, cbbNode, cbbChildSlot] at hbody
    rcases hbody with ⟨hm, hQ⟩; sym => fsteps

private theorem cbb_add_bv_ok {len cap d : BitVec 64} (hok : len.toNat + d.toNat ≤ cap.toNat) :
    ¬ (len + d < len) ∧ ¬ (cap < len + d) ∧ (len + d).toNat = len.toNat + d.toNat := by
  have hcap := cap.isLt
  have hadd : (len + d).toNat = len.toNat + d.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [BitVec.lt_def, hadd]; omega, by rw [BitVec.lt_def, hadd]; omega, hadd⟩

private theorem cbb_add_bv_err {len cap d : BitVec 64}
    (hnok : ¬ (len.toNat + d.toNat ≤ cap.toNat)) (hnw : ¬ (len + d < len)) :
    cap < len + d := by
  have hcap := cap.isLt; have hlen := len.isLt; have hd := d.isLt
  rw [BitVec.lt_def] at hnw ⊢
  by_cases hov : len.toNat + d.toNat < 2 ^ 64
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt hov]; omega
  · exfalso; apply hnw
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem cbb_add_k_ok {len cap : BitVec 64} {n : Nat}
    (hok : len.toNat + n ≤ cap.toNat) :
    ¬ (len + BitVec.ofNat 64 n < len) ∧ ¬ (cap < len + BitVec.ofNat 64 n) ∧
    ∀ (k : Nat), k ≤ n → (len + BitVec.ofNat 64 k).toNat = len.toNat + k := by
  have hcap := cap.isLt
  have hadd : ∀ k ≤ n, (len + BitVec.ofNat 64 k).toNat = len.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [BitVec.lt_def, hadd n (Nat.le_refl _)]; omega,
    by rw [BitVec.lt_def, hadd n (Nat.le_refl _)]; omega, hadd⟩

private theorem cbb_add_k_err {len cap : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hnok : ¬ (len.toNat + n ≤ cap.toNat)) (hnw : ¬ (len + BitVec.ofNat 64 n < len)) :
    cap < len + BitVec.ofNat 64 n := by
  have hcap := cap.isLt; have hlen := len.isLt
  rw [BitVec.lt_def] at hnw ⊢
  by_cases hov : len.toNat + n < 2 ^ 64
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hov]; omega
  · exfalso; apply hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_step_lt {i lim : BitVec 64} (hlt : i < lim) :
    i.toNat < lim.toNat ∧ (i + 1).toNat = i.toNat + 1 ∧ (i + 1).toNat ≤ lim.toNat ∧
    lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  have hlim := lim.isLt; rw [BitVec.lt_def] at hlt
  have hi1 : (i + 1).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlt, hi1, by rw [hi1]; omega, by rw [hi1]; omega⟩

private theorem bv64_eq_of_le_not_lt {i lim : BitVec 64} (hle : i.toNat ≤ lim.toNat)
    (hnlt : ¬ (i < lim)) : i.toNat = lim.toNat := by
  rw [BitVec.lt_def] at hnlt; omega

private theorem bv64_dec_pos {rem : BitVec 64} (h : 0#64 < rem) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 ∧ (rem - 1#64).toNat = rem.toNat - 1 := by
  rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl] at h
  have hle1 : (1 : BitVec 64) ≤ rem := by
    rw [BitVec.le_def, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  have h1 : (rem - 1).toNat = rem.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le hle1, show (1 : BitVec 64).toNat = 1 from rfl]
  exact ⟨h, h1, h1⟩

theorem CBB_flush_wp (Γ : Env) (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec)
    (hOnErr : Γ.Has "cbb_on_error" cbbOnErrorSpec) :
    ∀ a m Q X, cbbFlushSpec a m Q X → Func.wp Γ CBB_flush_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, basePtr, offset, pendLen, origChain, R, hbody⟩
  unfold Func.wp CBB_flush_body
  by_cases hnull : basePtr = 0#64
  · rw [ite_eq_left hnull] at hbody; rcases hbody with ⟨hm, hQ⟩
    sym => fsteps; fcall hGetBase; fsteps
  · rw [ite_eq_right hnull] at hbody; rcases hbody with ⟨base, hbase⟩
    by_cases herr : base.error ≠ 0#1
    · rw [ite_eq_left herr] at hbase; rcases hbase with ⟨hm, hQ⟩
      have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
        fun h => herr ((cbb_error_zero_iff base).mp h)
      sym => fsteps; fcall hGetBase; fsteps
    · have herr0 : base.error = 0#1 := by
        cases h : base.error == 0#1
        · exfalso; exact herr (by intro h0; simp [h0] at h)
        · exact eq_of_beq h
      have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr0
      rw [ite_eq_right herr] at hbase
      rcases hbase with ⟨bufBs0, hbuf0L, hm0, hpost⟩
      let InvOuter : Nat → Tup Val [] → Mem 64 → Prop := fun n _ m' =>
        ∃ (remChain doneChain : List CbbChildLink) (curBuf : List UInt8),
          remChain.length = n ∧ remChain ++ doneChain = origChain ∧
          curBuf.length = base.cap.toNat ∧
          (cbbFlushChainPure bufBs0 base.len base.cap origChain =
            cbbFlushChainPure curBuf base.len base.cap remChain) ∧
          (cbbNode isChild cbbPtr (cbbChainNext remChain) basePtr offset pendLen ⋆
            cbbChain basePtr remChain ⋆ cbbFlushedRegions doneChain ⋆
            Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R) m'
      sym =>
        fsteps; fcall hGetBase; fsteps
        ftactic =>
          refine wp_loop_group InvOuter (fun J n _ m' ih hInv => ?_) (fun J hJ => ?_)
        · tactic =>
            rename_i remChain doneChain curBuf hremL hcat hcurL hflEq hmO
            have hfitBuf : curBuf.length ≤ 2 ^ 64 := hcurL ▸ Nat.le_of_lt base.cap.isLt
            cases remChain with
            | nil =>
              simp only [cbbChainNext, cbbChain, sep_emp, List.nil_append] at hcat hflEq hmO
              subst hcat; simp only [cbbFlushChainPure] at hflEq; rw [hflEq] at hpost
              obtain ⟨Fc, hFc, _⟩ := cbbNode_split_child isChild cbbPtr 0#64 basePtr offset pendLen
                (cbbFlushedRegions doneChain ⋆ Eq (base.toBytes.At basePtr) ⋆
                  Eq (curBuf.At base.buf) ⋆ R) (m := m') (by sep_ac hmO)
              exact (by sym => fsteps; tactic => exact hmO)
            | cons c0 rest0 =>
              simp only [cbbChainNext] at hmO
              have hc0Nz : c0.ptr ≠ 0#64 := by
                have h1 : (cbbChain basePtr (c0 :: rest0) ⋆
                    (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                      cbbFlushedRegions doneChain ⋆ Eq (base.toBytes.At basePtr) ⋆
                      Eq (curBuf.At base.buf) ⋆ R)) m' := by sep_ac hmO
                unfold cbbChain at h1; exact (sep_pure_l.mp h1).1
              obtain ⟨Fc, hFc, _⟩ := cbbNode_split_child isChild cbbPtr c0.ptr basePtr offset
                pendLen (cbbChain basePtr (c0 :: rest0) ⋆ cbbFlushedRegions doneChain ⋆
                  Eq (base.toBytes.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R) (m := m')
                (by sep_ac hmO)
              let InvWalk : Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
                fun k (parentPtr, curPtr, ()) mW =>
                  ∃ (pref suf : List CbbChildLink),
                    suf.length = k ∧ suf ≠ [] ∧ pref ++ suf = c0 :: rest0 ∧
                    parentPtr = lastLinkPtr cbbPtr pref ∧ curPtr = cbbChainNext suf ∧
                    (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                      cbbChainSeg basePtr curPtr pref ⋆ cbbChain basePtr suf ⋆
                      cbbFlushedRegions doneChain ⋆ Eq (base.At basePtr) ⋆
                      Eq (curBuf.At base.buf) ⋆ R) mW
              exact (by
                sym =>
                  fsteps
                  ftactic =>
                    refine wp_loop_group InvWalk
                      (fun JW k (pPtr, cPtr, ()) mW ihW hInvW => ?_) (fun JW hJW => ?_)
                  · tactic =>
                      rename_i pref suf hsufL hsufNe hpsEq hpEq hcEq hmW
                      rcases suf with _ | ⟨cCur, sufRest⟩
                      · exact absurd rfl hsufNe
                      · simp only [cbbChainNext] at hcEq; subst hcEq
                        have hmW' : (cbbChain basePtr (cCur :: sufRest) ⋆
                            (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                              cbbChainSeg basePtr cCur.ptr pref ⋆ cbbFlushedRegions doneChain ⋆
                              Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R)) mW := by
                          framecalc using hmW
                        unfold cbbChain at hmW'
                        obtain ⟨hcCurNz, hmCur0⟩ := sep_pure_l.mp hmW'
                        have hmCur : (cbbChildSlot cCur.ptr (cbbChainNext sufRest) basePtr
                            cCur.offset cCur.pendLen ⋆ cbbChain basePtr sufRest ⋆
                            cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                            cbbChainSeg basePtr cCur.ptr pref ⋆ cbbFlushedRegions doneChain ⋆
                            Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R) mW := by
                          sep_ac hmCur0
                        clear hmW hmW' hmCur0
                        cases sufRest with
                        | cons cNext sufTail =>
                          simp only [cbbChainNext] at hmCur
                          have hcNextNz : cNext.ptr ≠ 0#64 := by
                            have h1 : (cbbChain basePtr (cNext :: sufTail) ⋆
                                (cbbChildSlot cCur.ptr cNext.ptr basePtr cCur.offset cCur.pendLen ⋆
                                  cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                                  cbbChainSeg basePtr cCur.ptr pref ⋆ cbbFlushedRegions doneChain ⋆
                                  Eq (base.At basePtr) ⋆ Eq (curBuf.At base.buf) ⋆ R)) mW :=
                              by sep_ac hmCur
                            unfold cbbChain at h1; exact (sep_pure_l.mp h1).1
                          simp only [cbbChildSlot] at hmCur
                          exact (by
                            sym =>
                              fsteps
                              tactic =>
                                refine ihW (cNext :: sufTail).length (cCur.ptr, cNext.ptr, ()) mW
                                  (by simp only [List.length_cons] at hsufL ⊢; omega) ?_
                                refine ⟨pref ++ [cCur], cNext :: sufTail, rfl, List.cons_ne_nil _ _,
                                  by rw [List.append_assoc]; simpa using hpsEq,
                                  (lastLinkPtr_snoc cbbPtr pref cCur).symm, rfl, ?_⟩
                                have hsnoc := cbbChainSeg_snoc basePtr cNext.ptr pref cCur hcCurNz
                                have h1' : ((cbbChainSeg basePtr cCur.ptr pref ⋆
                                  cbbChildSlot cCur.ptr cNext.ptr basePtr cCur.offset cCur.pendLen)
                                  ⋆ (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                                    cbbChain basePtr (cNext :: sufTail) ⋆
                                    cbbFlushedRegions doneChain ⋆ Eq (base.At basePtr) ⋆
                                    Eq (curBuf.At base.buf) ⋆ R)) mW := by
                                  unfold cbbChildSlot; framecalc using hmCur
                                rw [hsnoc] at h1'; framecalc using h1')
                        | nil =>
                          simp only [cbbChainNext, cbbChain, sep_emp, cbbChildSlot] at hmCur
                          have hflStep := cbbFlushChainPure_append_singleton curBuf base.len
                            base.cap pref cCur
                          rw [hpsEq] at hflStep
                          have hpendNat : (cCur.pendLen.setWidth 64).toNat = cCur.pendLen.toNat :=
                            by rw [BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (Nat.lt_trans cCur.pendLen.isLt (by decide))]
                          by_cases hcond : cCur.offset.toNat + cCur.pendLen.toNat < 2 ^ 64 ∧
                              cCur.offset.toNat + cCur.pendLen.toNat ≤ base.len.toNat ∧
                              base.len.toNat ≤ base.cap.toNat
                          · obtain ⟨hnot1, hnot2, hcsNat⟩ :=
                              cbb_add_bv_ok (len := cCur.offset) (cap := base.len)
                                (d := cCur.pendLen.setWidth 64) (by rw [hpendNat]; exact hcond.2.1)
                            rw [hpendNat] at hcsNat
                            have hnot3 : ¬ (base.cap < base.len) := by
                              rw [BitVec.lt_def]; exact Nat.not_lt.mpr hcond.2.2
                            let origLen := base.len.toNat - (cCur.offset.toNat + cCur.pendLen.toNat)
                            let InvByte : Tup Val [i64, i64] → Mem 64 → Prop :=
                              fun (vLen, rem, ()) mB =>
                                rem.toNat ≤ cCur.pendLen.toNat ∧
                                vLen.toNat = origLen / 256 ^ (cCur.pendLen.toNat - rem.toNat) ∧
                                let bNow := curBuf.take (cCur.offset.toNat + rem.toNat) ++
                                  encodeBE (cCur.pendLen.toNat - rem.toNat) origLen ++
                                  curBuf.drop (cCur.offset.toNat + cCur.pendLen.toNat)
                                bNow.length = base.cap.toNat ∧
                                (cell64 cCur.ptr 0#64 ⋆ cell (t := i8) (cCur.ptr + 8#64) 1#8 ⋆
                                  region (cCur.ptr + 9#64) 7 ⋆ cell64 (cCur.ptr + 16#64) basePtr ⋆
                                  cell64 (cCur.ptr + 24#64) cCur.offset ⋆
                                  cell (t := i8) (cCur.ptr + 32#64) cCur.pendLen ⋆
                                  region (cCur.ptr + 33#64) 15 ⋆
                                  cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
                                  cbbChainSeg basePtr cCur.ptr pref ⋆ cbbFlushedRegions doneChain ⋆
                                  Eq (base.At basePtr) ⋆ Eq (bNow.At base.buf) ⋆ R) mB
                            exact (by
                              sym =>
                                fsteps
                                ftactic =>
                                  refine wp_loop_inv InvByte (fun (_, rem, ()) _ => rem.toNat)
                                    (fun JB hJB => ?_) (fun JB (vLen, rem, ()) mB hInvB ihB => ?_)
                                · fsteps
                                  tactic =>
                                    refine ⟨Nat.le_of_eq hpendNat, ?_, ?_, ?_⟩
                                    · simp only [hpendNat, Nat.sub_self, Nat.pow_zero, Nat.div_one,
                                        origLen]
                                      rw [BitVec.toNat_sub_of_le
                                        (by rw [BitVec.le_def, hcsNat]; exact hcond.2.1), hcsNat]
                                    · simp only [hpendNat, Nat.sub_self, encodeBE, List.append_nil,
                                        List.take_append_drop, hcurL]
                                    · simp only [hpendNat, Nat.sub_self, encodeBE, List.append_nil,
                                        List.take_append_drop]; framecalc
                                · ftactic => rename_i hremLe hvLenEq hbNowL hmB
                                  fsteps
                                  · tactic =>
                                      obtain ⟨hremPos, hrm1, _⟩ := bv64_dec_pos ‹0#64 < rem›
                                      rw [hrm1]; omega
                                  · tactic =>
                                      obtain ⟨hremPos, hrm1, hrm1'⟩ := bv64_dec_pos ‹0#64 < rem›
                                      have hoffRm : (cCur.offset + (rem - 1#64)).toNat =
                                          cCur.offset.toNat + (rem.toNat - 1) := by
                                        rw [(cbb_add_bv_ok (len := cCur.offset) (cap := base.len)
                                          (d := rem - 1#64) (by rw [hrm1']; omega)).2.2, hrm1']
                                      have hkSucc : cCur.pendLen.toNat - (rem - 1).toNat =
                                          (cCur.pendLen.toNat - rem.toNat) + 1 := by omega
                                      have hbyte : ((vLen &&& 0xff#64).setWidth 8).toNat =
                                          (origLen / 256 ^ (cCur.pendLen.toNat - rem.toNat)) %
                                            256 := by
                                        have hb := bv_byte_shr_and vLen 0 (by decide)
                                        simp only [BitVec.ushiftRight_zero, Nat.pow_zero,
                                          Nat.div_one, hvLenEq] at hb; exact hb
                                      refine ⟨by rw [hrm1]; omega, ?_, ?_, ?_⟩
                                      · rw [hkSucc, BitVec.toNat_ushiftRight,
                                          Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 from rfl,
                                          hvLenEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                                      · have hls := length_splice_eq curBuf
                                          (encodeBE (cCur.pendLen.toNat - (rem - 1).toNat) origLen)
                                          (cCur.offset.toNat + (rem - 1).toNat)
                                          (by rw [encodeBE_length]; omega)
                                        rw [encodeBE_length, show cCur.offset.toNat +
                                          (rem - 1).toNat + (cCur.pendLen.toNat -
                                          (rem - 1).toNat) = cCur.offset.toNat +
                                          cCur.pendLen.toNat by omega] at hls
                                        rw [hls, hcurL]
                                      · refine sep_eq_target (by framecalc) ?_
                                        fold_pk; rw [hoffRm, toBytes_1_bv8, hbyte, hkSucc, hrm1]
                                        have hlenPre : (curBuf.take
                                            (cCur.offset.toNat + rem.toNat)).length =
                                            cCur.offset.toNat + rem.toNat :=
                                          List.length_take_of_le (by omega)
                                        have htk : List.take (cCur.offset.toNat + (rem.toNat - 1))
                                            (curBuf.take (cCur.offset.toNat + rem.toNat) ++
                                            encodeBE (cCur.pendLen.toNat - rem.toNat) origLen ++
                                            curBuf.drop (cCur.offset.toNat + cCur.pendLen.toNat)) =
                                            curBuf.take (cCur.offset.toNat + (rem.toNat - 1)) := by
                                          rw [List.append_assoc,
                                            List.take_append_of_le_length (by omega),
                                            List.take_take, Nat.min_eq_left (by omega)]
                                        have hdp : List.drop
                                            (cCur.offset.toNat + (rem.toNat - 1) + 1)
                                            (curBuf.take (cCur.offset.toNat + rem.toNat) ++
                                            encodeBE (cCur.pendLen.toNat - rem.toNat) origLen ++
                                            curBuf.drop (cCur.offset.toNat + cCur.pendLen.toNat)) =
                                            encodeBE (cCur.pendLen.toNat - rem.toNat) origLen ++
                                            curBuf.drop (cCur.offset.toNat + cCur.pendLen.toNat) :=
                                          by rw [show cCur.offset.toNat + (rem.toNat - 1) + 1 =
                                            cCur.offset.toNat + rem.toNat by omega,
                                            List.append_assoc, List.drop_left' hlenPre]
                                        rw [htk, hdp, ← encodeBE_cons_step]
                                        simp only [List.append_assoc, List.cons_append,
                                          List.nil_append]
                                  · ftactic =>
                                      have hrem0 : rem.toNat = 0 := by
                                        have hnp : ¬ (0 < rem.toNat) := ‹¬ (0#64 < rem)›; omega
                                      simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                        at hvLenEq hbNowL hmB
                                      have hgePow : ¬ (origLen < 256 ^ cCur.pendLen.toNat) := by
                                        intro hlt
                                        have h0 : origLen / 256 ^ cCur.pendLen.toNat = 0 :=
                                          Nat.div_eq_of_lt hlt
                                        apply hc; apply BitVec.eq_of_toNat_eq
                                        rw [hvLenEq, h0]; rfl
                                      have hchNone : cbbFlushChildPure curBuf base.len base.cap
                                          cCur = none := by
                                        unfold cbbFlushChildPure; dsimp only
                                        rw [ite_eq_left hcond, ite_eq_right hgePow]
                                      rw [hchNone] at hflStep; rw [hflEq, hflStep] at hpost
                                    fcall (has_cbbOnError_nonNull hOnErr) using hmB; fsteps
                                    tactic =>
                                      rename_i mErr
                                      have hflCur := cbbChildSlot_to_region cCur.ptr 0#64 basePtr
                                        cCur.offset cCur.pendLen (m := mErr)
                                        (by unfold cbbChildSlot; framecalc using hm)
                                      have hflCur' : (cbbChainSeg basePtr cCur.ptr pref ⋆
                                          (region cCur.ptr 48 ⋆
                                            cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                                            cbbFlushedRegions doneChain ⋆
                                            Eq ((base.set_error 1#1).At basePtr) ⋆
                                            Eq ((curBuf.take cCur.offset.toNat ++
                                              encodeBE cCur.pendLen.toNat origLen ++
                                              curBuf.drop (cCur.offset.toNat +
                                                cCur.pendLen.toNat)).At base.buf) ⋆ R)) mErr := by
                                        framecalc using hflCur
                                      have hflPref := cbbChainSeg_to_flushed basePtr cCur.ptr pref
                                        (m := mErr) hflCur'
                                      have hflAll : (cbbFlushedRegions origChain ⋆
                                          cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                                          Eq ((base.set_error 1#1).At basePtr) ⋆
                                          Eq ((curBuf.take cCur.offset.toNat ++
                                            encodeBE cCur.pendLen.toNat origLen ++
                                            curBuf.drop (cCur.offset.toNat +
                                              cCur.pendLen.toNat)).At base.buf) ⋆ R) mErr := by
                                        rw [← hcat, ← hpsEq, cbbFlushedRegions_append,
                                          cbbFlushedRegions_append]
                                        dsimp only [cbbFlushedRegions]; framecalc using hflPref
                                      exact hpost _ mErr hbNowL (by framecalc using hflAll)
                                  · ftactic =>
                                      rename_i mCur0 pkCur hpkCur _ hmCur0
                                      have hrem0 : rem.toNat = 0 := by
                                        have hnp : ¬ (0 < rem.toNat) := ‹¬ (0#64 < rem)›; omega
                                      rw [hpkCur] at hmCur0
                                      simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                        at hvLenEq hbNowL hmCur0
                                      have hltPow : origLen < 256 ^ cCur.pendLen.toNat := by
                                        have h0 : origLen / 256 ^ cCur.pendLen.toNat = 0 := by
                                          rw [← hvLenEq, hc]; rfl
                                        exact (Nat.div_eq_zero_iff.mp h0).resolve_left
                                          (Nat.ne_of_gt (Nat.pow_pos (by decide)))
                                      have hchOk : cbbFlushChildPure curBuf base.len base.cap
                                          cCur = some (curBuf.take cCur.offset.toNat ++
                                            encodeBE cCur.pendLen.toNat origLen ++
                                            curBuf.drop
                                              (cCur.offset.toNat + cCur.pendLen.toNat)) := by
                                        unfold cbbFlushChildPure; dsimp only
                                        rw [ite_eq_left hcond, ite_eq_left hltPow]
                                      rw [hchOk] at hflStep
                                      have hmB' : (cbbNode isChild cbbPtr
                                          (cbbChainNext (pref ++ [cCur])) basePtr offset pendLen ⋆
                                          cbbChainSeg basePtr cCur.ptr pref ⋆
                                          (cell64 cCur.ptr 0#64 ⋆
                                            cell (t := i8) (cCur.ptr + 8#64) 1#8 ⋆
                                            region (cCur.ptr + 9#64) 7 ⋆
                                            cell64 (cCur.ptr + 16#64) 0#64 ⋆
                                            cell64 (cCur.ptr + 24#64) cCur.offset ⋆
                                            cell (t := i8) (cCur.ptr + 32#64) cCur.pendLen ⋆
                                            region (cCur.ptr + 33#64) 15 ⋆
                                            cbbFlushedRegions doneChain ⋆ Eq (base.At basePtr) ⋆
                                            Eq ((curBuf.take cCur.offset.toNat ++
                                              encodeBE cCur.pendLen.toNat origLen ++
                                              curBuf.drop (cCur.offset.toNat +
                                                cCur.pendLen.toNat)).At base.buf) ⋆ R)) mCur0 := by
                                        rw [hpsEq]; simp only [cbbChainNext]
                                        framecalc using hmCur0
                                      obtain ⟨Fpar, hFpar, hFparPost⟩ :=
                                        cbbChain_pop_parent_write isChild cbbPtr basePtr offset
                                          pendLen pref cCur _ hmB'
                                      rw [← hpEq] at hFpar hFparPost
                                      clear hmCur0 hmB' hmB
                                    fsteps
                                    tactic =>
                                      rename_i mPop hmPop
                                      have hpar := hFparPost mPop (by framecalc using hmPop)
                                      have hc0' : (cbbChildSlot cCur.ptr 0#64 0#64
                                          cCur.offset cCur.pendLen ⋆
                                          (cbbNode isChild cbbPtr (cbbChainNext pref)
                                            basePtr offset pendLen ⋆ cbbChain basePtr pref ⋆
                                          cbbFlushedRegions doneChain ⋆ Eq (base.At basePtr)
                                          ⋆ Eq ((curBuf.take cCur.offset.toNat ++
                                            encodeBE cCur.pendLen.toNat origLen ++
                                            curBuf.drop (cCur.offset.toNat +
                                              cCur.pendLen.toNat)).At base.buf) ⋆ R)) mPop := by
                                        unfold cbbChildSlot; framecalc using hpar
                                      have hregCur :=
                                        cbbChildSlot_to_region _ _ _ _ _ (m := mPop) hc0'
                                      refine ih pref.length () mPop
                                        (by rw [← hremL, ← hpsEq, List.length_append,
                                            List.length_singleton]; omega)
                                        ⟨pref, cCur :: doneChain, _, rfl,
                                          by rw [← hcat, ← hpsEq, List.append_assoc]; rfl,
                                          hbNowL, hflEq.trans hflStep, ?_⟩
                                      dsimp only [cbbFlushedRegions]; framecalc using hregCur)
                          · have hchNone : cbbFlushChildPure curBuf base.len base.cap cCur = none :=
                              by unfold cbbFlushChildPure; dsimp only; rw [ite_eq_right hcond]
                            rw [hchNone] at hflStep; rw [hflEq, hflStep] at hpost
                            have hdoErr : wp Γ Q X
                                (Expr.call "cbb_on_error" (as := [i64]) (bs := [])
                                  (Arg.var cbbPtr, ()) fun _ =>
                                    Expr.ret (rs := [i32]) (Arg.imm 0#32, PUnit.unit)) mW :=
                              by sym =>
                                  fcall (has_cbbOnError_nonNull hOnErr) using hmCur; fsteps
                                  tactic =>
                                    rename_i mErr
                                    have hflCur := cbbChildSlot_to_region cCur.ptr 0#64 basePtr
                                      cCur.offset cCur.pendLen (m := mErr)
                                      (by unfold cbbChildSlot; framecalc using hm)
                                    have hflCur' : (cbbChainSeg basePtr cCur.ptr pref ⋆
                                        (region cCur.ptr 48 ⋆
                                          cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                                          cbbFlushedRegions doneChain ⋆
                                          Eq ((base.set_error 1#1).At basePtr) ⋆
                                          Eq (curBuf.At base.buf) ⋆ R)) mErr := by
                                      framecalc using hflCur
                                    have hflPref := cbbChainSeg_to_flushed basePtr cCur.ptr pref
                                      (m := mErr) hflCur'
                                    have hflAll : (cbbFlushedRegions origChain ⋆
                                        cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
                                        Eq ((base.set_error 1#1).At basePtr) ⋆
                                        Eq (curBuf.At base.buf) ⋆ R) mErr := by
                                      rw [← hcat, ← hpsEq, cbbFlushedRegions_append,
                                        cbbFlushedRegions_append]
                                      dsimp only [cbbFlushedRegions]; framecalc using hflPref
                                    exact hpost curBuf mErr hcurL (by framecalc using hflAll)
                            by_cases h1 : cCur.offset + cCur.pendLen.setWidth 64 < cCur.offset
                            · exact (by sym => fsteps; ftactic => exact hdoErr)
                            · by_cases h2 : base.len < cCur.offset + cCur.pendLen.setWidth 64
                              · exact (by sym => fsteps; ftactic => exact hdoErr)
                              · have h3 : base.cap < base.len := by
                                  by_cases hle :
                                      cCur.offset.toNat + cCur.pendLen.toNat ≤ base.len.toNat
                                  · have := base.len.isLt; rw [BitVec.lt_def]; omega
                                  · exact False.elim (h2 (cbb_add_bv_err (len := cCur.offset)
                                      (cap := base.len) (d := cCur.pendLen.setWidth 64)
                                      (by rwa [hpendNat]) h1))
                                exact (by sym => fsteps; ftactic => exact hdoErr)
                  · fsteps
                    tactic =>
                      refine hJW (c0 :: rest0).length (cbbPtr, c0.ptr, ()) m' ?_
                      refine ⟨[], c0 :: rest0, rfl, List.cons_ne_nil _ _, rfl, rfl, rfl, ?_⟩
                      simp only [cbbChainSeg, sep_emp]; exact hmO)
        · fsteps
          tactic =>
            refine hJ origChain.length () m ⟨origChain, [], bufBs0, rfl, List.append_nil _,
              hbuf0L, rfl, ?_⟩
            simp only [cbbFlushedRegions]; framecalc

private c0_subexpr! cbbDiscardLoopSub from CBB_discard_child_body at
  [to_jnz, jnzF, to_group, body 0, to_group]

private theorem cbb_discard_loop_wp (Γ : Env) (chBasePtr : BitVec 64)
    (c0 : CbbChildLink) (rest : List CbbChildLink) (Floop : Mem 64 → Prop)
    (mClr : Mem 64) (Q : Post []) (X : XPost)
    (hmStart : (cbbChain chBasePtr (c0 :: rest) ⋆ Floop) mClr)
    (hQ : ∀ m', (cbbDiscardedChain (c0 :: rest) ⋆ Floop) m' → Q () m') :
    wp Γ Q X (cbbDiscardLoopSub c0.ptr) mClr := by
  let InvDisc : Nat → Tup Val [i64] → Mem 64 → Prop := fun k (curPtr, ()) mW =>
    ∃ (done suf : List CbbChildLink), suf.length = k ∧ done ++ suf = c0 :: rest ∧
      curPtr = cbbChainNext suf ∧ (cbbDiscardedChain done ⋆ cbbChain chBasePtr suf ⋆ Floop) mW
  unfold cbbDiscardLoopSub
  refine wp_loop_group InvDisc (fun J k (curPtr, ()) mW ihW hInv => ?_)
    (fun J hJ => by
      sym =>
        fsteps
        tactic =>
          refine hJ (c0 :: rest).length (c0.ptr, ()) mClr ⟨[], c0 :: rest, rfl, rfl, rfl, ?_⟩
          simp only [cbbDiscardedChain, emp_sep]; exact hmStart)
  rcases hInv with ⟨done, suf, hsufL, hdsEq, hcurEq, hmW⟩
  cases suf with
  | nil =>
    simp only [cbbChainNext, cbbChain, sep_emp, List.append_nil] at hcurEq hdsEq hmW
    subst hcurEq; rw [hdsEq] at hmW
    sym => fsteps; tactic => exact hmW
  | cons cCur sufRest =>
    simp only [cbbChainNext] at hcurEq; subst hcurEq
    have hmW' : (cbbChain chBasePtr (cCur :: sufRest) ⋆
        (cbbDiscardedChain done ⋆ Floop)) mW := by framecalc using hmW
    unfold cbbChain at hmW'
    obtain ⟨_, hmCur0⟩ := sep_pure_l.mp hmW'
    have hmCur : (cbbChildSlot cCur.ptr (cbbChainNext sufRest) chBasePtr
        cCur.offset cCur.pendLen ⋆ cbbChain chBasePtr sufRest ⋆
        cbbDiscardedChain done ⋆ Floop) mW := by sep_ac hmCur0
    clear hmW hmW' hmCur0
    simp only [cbbChildSlot] at hmCur
    sym =>
      fsteps
      tactic =>
        rename_i mNext hmNext
        refine ihW sufRest.length (cbbChainNext sufRest, ()) mNext
          (by simp only [List.length_cons] at hsufL; omega)
          ⟨done ++ [cCur], sufRest, rfl, by rw [List.append_assoc]; simpa using hdsEq,
            rfl, ?_⟩
        rw [cbbDiscardedChain_snoc]; unfold cbbChildSlot; framecalc using hmNext

theorem CBB_discard_child_wp (Γ : Env) (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbDiscardChildSpec a m Q X → Func.wp Γ CBB_discard_child_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, basePtr, offset, pendLen, chBasePtr, chain, R, hbody⟩
  unfold Func.wp CBB_discard_child_body
  cases chain with
  | nil =>
    rcases hbody with ⟨hm, hQ⟩
    obtain ⟨Fc, hFc, _⟩ := cbbNode_split_child isChild cbbPtr 0#64 basePtr offset pendLen R hm
    sym => fsteps
  | cons c0 rest =>
    dsimp only at hbody
    by_cases hbp : basePtr = 0#64
    · rw [ite_eq_left hbp] at hbody; rcases hbody with ⟨hm, hQ⟩
      have hc0Nz : c0.ptr ≠ 0#64 := by
        have h1 : (cbbChain chBasePtr (c0 :: rest) ⋆
            (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆ R)) m := by sep_ac hm
        unfold cbbChain at h1; exact (sep_pure_l.mp h1).1
      obtain ⟨Fc, hFc, hFcPost⟩ := cbbNode_split_only isChild cbbPtr c0.ptr basePtr
        offset pendLen (cbbChain chBasePtr (c0 :: rest) ⋆ R) (m := m) (by framecalc using hm)
      let Floop := cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ R
      sym =>
        fsteps; fcall hGetBase
        ftactic => clear hm
        fsteps
        ftactic =>
          rename_i mClr hmClr
          have hmStart : (cbbChain chBasePtr (c0 :: rest) ⋆ Floop) mClr := by
            have h1 := hFcPost 0#64 _ mClr (by framecalc using hmClr)
            dsimp only [Floop]; framecalc using h1
          have hlp := cbb_discard_loop_wp Γ chBasePtr c0 rest Floop mClr Q X hmStart
            fun m' hm' => hQ m' (by dsimp only [Floop] at hm'; framecalc using hm')
          unfold cbbDiscardLoopSub at hlp; exact hlp
    · rw [ite_eq_right hbp] at hbody; rcases hbody with ⟨base, hm, hQ⟩
      have hm0 : (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
          (cbbChain chBasePtr (c0 :: rest) ⋆ Eq (base.At basePtr) ⋆ R)) m := by framecalc using hm
      have hc0Nz : c0.ptr ≠ 0#64 := by
        have h1 : (cbbChain chBasePtr (c0 :: rest) ⋆
            (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
              Eq (base.At basePtr) ⋆ R)) m := by sep_ac hm
        unfold cbbChain at h1; exact (sep_pure_l.mp h1).1
      have hmUn : (cbbChildSlot c0.ptr (cbbChainNext rest) chBasePtr c0.offset c0.pendLen ⋆
          cbbChain chBasePtr rest ⋆ cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
          Eq (base.At basePtr) ⋆ R) m := by
        have h1 : (cbbChain chBasePtr (c0 :: rest) ⋆
            (cbbNode isChild cbbPtr c0.ptr basePtr offset pendLen ⋆
              Eq (base.At basePtr) ⋆ R)) m := by sep_ac hm
        unfold cbbChain at h1; sep_ac (sep_pure_l.mp h1).2
      obtain ⟨Fc, hFc, hFcPost⟩ := cbbNode_split_only isChild cbbPtr c0.ptr basePtr
        offset pendLen (cbbChildSlot c0.ptr (cbbChainNext rest) chBasePtr c0.offset c0.pendLen ⋆
          cbbChain chBasePtr rest ⋆ Eq (base.At basePtr) ⋆ R) (m := m) (by framecalc using hmUn)
      let base' : cbb_buffer_st := { base with len := c0.offset }
      let Floop := cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ Eq (base'.At basePtr) ⋆ R
      clear hm hmUn
      sym =>
        fsteps; fcall hGetBase
        ftactic =>
          clear hm0
          unfold cbbChildSlot at hFc
        fsteps
        ftactic =>
          rename_i mClr hmClr
          have hmStart : (cbbChain chBasePtr (c0 :: rest) ⋆ Floop) mClr := by
            have h1 := hFcPost 0#64
              (cbbChildSlot c0.ptr (cbbChainNext rest) chBasePtr c0.offset c0.pendLen ⋆
                cbbChain chBasePtr rest ⋆ Eq (base'.At basePtr) ⋆ R)
              mClr (by unfold cbbChildSlot; framecalc using hmClr)
            unfold cbbChain
            exact sep_pure_l.mpr ⟨hc0Nz, by dsimp only [Floop, base']; framecalc using h1⟩
          have hlp := cbb_discard_loop_wp Γ chBasePtr c0 rest Floop mClr Q X hmStart
            fun m' hm' => hQ m' (by dsimp only [Floop, base'] at hm'; framecalc using hm')
          unfold cbbDiscardLoopSub at hlp; exact hlp

theorem CBB_finish_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hCleanup : Γ.Has "CBB_cleanup" cbbCleanupSpec) :
    ∀ a m Q X, cbbFinishSpec a m Q X → Func.wp Γ CBB_finish_body a m Q X := by
  rintro ⟨cbbPtr, outDataPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp CBB_finish_body
  cases isChild
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    rcases hbody with ⟨chain, base, bufBs, d0, l0, hnc, hne16, herr0, hbufL, hm, hmatch⟩
    let outDataMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr d0
    let outLenMem := if outLenPtr = 0#64 then emp else cell64 outLenPtr l0
    change (cbbRootHdr cbbPtr (cbbChainNext chain) ⋆ cbbChain (cbbPtr + 16#64) chain ⋆
      Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆
      outDataMem ⋆ outLenMem ⋆ R) m at hm
    have hmFlush : cbbWithFlush cbbPtr m Q (outDataMem ⋆ outLenMem)
        (fun isC bPtr _ _ ch b bufBs1 R' =>
          isC = false ∧ bPtr = cbbPtr + 16#64 ∧ ch = chain ∧ b = base ∧ R' = R ∧
          match cbbFlushChainPure bufBs base.len base.cap chain with
          | some bufBs' => bufBs1 = bufBs' ∧
            let outDataPost := if outDataPtr = 0#64 then emp else cell64 outDataPtr base.buf
            let outLenPost := if outLenPtr = 0#64 then emp else cell64 outLenPtr base.len
            ∀ m', (cbbRootHdr cbbPtr 0#64 ⋆ cbbFlushedRegions chain ⋆
              Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
              Eq (bufBs'.At base.buf) ⋆ outDataPost ⋆ outLenPost ⋆ R) m' → Q (1#32, ()) m'
          | none => False) := by
      refine ⟨false, cbbPtr + 16#64, 0#64, 0#8, chain, R, ?_⟩
      rw [ite_eq_right hne16]; refine ⟨base, ?_⟩; rw [ite_eq_right (by simp [herr0])]
      refine ⟨bufBs, hbufL, ?_, ?_⟩
      · have hnode : (cbbNode false cbbPtr (cbbChainNext chain) (cbbPtr + 16#64) 0#64 0#8 ⋆
            (cbbChain (cbbPtr + 16#64) chain ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
              Eq (bufBs.At base.buf) ⋆ (outDataMem ⋆ outLenMem) ⋆ R)) m :=
          sep_pure_l.mpr ⟨rfl, by framecalc using hm⟩
        framecalc using hnode
      · cases hfl : cbbFlushChainPure bufBs base.len base.cap chain with
        | none =>
          rw [hfl] at hmatch; intro bufBs' m' hbufL' hm'
          simp only [cbbNode, Bool.false_eq_true, ↓reduceIte, sep_assoc] at hm'
          have h1 : (cbbRootHdr cbbPtr 0#64 ⋆ cbbFlushedRegions chain ⋆
              Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆
              outDataMem ⋆ outLenMem ⋆ R) m' := by
            have h0 := (sep_pure_l.mp hm').2
            framecalc using h0
          exact hmatch bufBs' m' hbufL' h1
        | some bufBs' =>
          rw [hfl] at hmatch; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmatch⟩
    have hmHdr : (cell64 cbbPtr (cbbChainNext chain) ⋆ cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆
        region (cbbPtr + 9#64) 7 ⋆ cbbChain (cbbPtr + 16#64) chain ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆
        outDataMem ⋆ outLenMem ⋆ R) m := by unfold cbbRootHdr at hm; framecalc using hm
    sym =>
      fsteps
      ftactic =>
        refine wp_cbb_flush_guard hFlush hmFlush fun isC bPtr _ _ ch b bufBs1 R' m1 _ _ _
            hm1 hok => ?_
        rcases hok with ⟨rfl, rfl, rfl, rfl, rfl, hok⟩
        cases hfl : cbbFlushChainPure bufBs b.len b.cap ch with
        | none => rw [hfl] at hok; exact False.elim hok
        | some bufBs' =>
          rw [hfl] at hok; rcases hok with ⟨rfl, hQ⟩
          simp only [cbbNode, Bool.false_eq_true, ↓reduceIte, sep_assoc] at hm1
          have hm1' : (cbbRootHdr cbbPtr 0#64 ⋆ cbbFlushedRegions ch ⋆
              Eq (b.At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At b.buf) ⋆
              outDataMem ⋆ outLenMem ⋆ R') m1 := by
            have h0 := (sep_pure_l.mp hm1).2
            framecalc using h0
          clear hm1
          by_cases hdNull : outDataPtr = 0#64 <;> by_cases hlNull : outLenPtr = 0#64 <;> (
            simp only [outDataMem, outLenMem, hdNull, hlNull, ↓reduceIte, sep_emp]
              at hm1' hQ
            exact (by
              sym => fsteps; fcall (has_cbbCleanup_root hCleanup); fsteps; framecalc))
  · simp only [↓reduceIte, cbbNode, cbbChildSlot] at hbody
    rcases hbody with ⟨hm, hQ⟩; sym => fsteps

theorem CBB_data_wp (Γ : Env) :
    ∀ a m Q X, cbbDataSpec a m Q X → Func.wp Γ CBB_data_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp CBB_data_body
  cases isChild
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    rcases hbody with ⟨base, hm, hQ⟩
    unfold cbbRootHdr at hm
    by_cases herr : base.error = 0#1
    · rw [ite_eq_left herr] at hQ
      have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr
      sym => fsteps
    · rw [ite_eq_right herr] at hQ
      have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
        fun h => herr ((cbb_error_zero_iff base).mp h)
      sym => fsteps
  · simp only [↓reduceIte] at hbody
    by_cases hnull : basePtr = 0#64
    · rw [ite_eq_left hnull] at hbody; rcases hbody with ⟨hm, hQ⟩
      unfold cbbChildSlot at hm; sym => fsteps
    · rw [ite_eq_right hnull] at hbody; rcases hbody with ⟨base, hm, hQ⟩
      unfold cbbChildSlot at hm
      by_cases herr : base.error = 0#1
      · have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr
        have hpendNat : (pendLen.setWidth 64).toNat = pendLen.toNat := by
          rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans pendLen.isLt (by decide))]
        by_cases hok : offset.toNat + pendLen.toNat < 2 ^ 64 ∧
            offset.toNat + pendLen.toNat ≤ base.len.toNat
        · rw [ite_eq_left ⟨herr, hok.1, hok.2⟩] at hQ
          obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok (len := offset) (cap := base.len)
            (d := pendLen.setWidth 64) (by rw [hpendNat]; exact hok.2)
          by_cases hz : offset + pendLen.setWidth 64 = 0#64
          · rw [hz, BitVec.add_zero] at hQ; sym => fsteps
          · sym => fsteps
        · rw [ite_eq_right (fun h => hok ⟨h.2.1, h.2.2⟩)] at hQ
          by_cases h1 : offset + pendLen.setWidth 64 < offset
          · sym => fsteps
          · have h2 : base.len < offset + pendLen.setWidth 64 := by
              refine cbb_add_bv_err (len := offset) (cap := base.len) (d := pendLen.setWidth 64)
                (fun hle => hok ⟨Nat.lt_of_le_of_lt (by rwa [hpendNat] at hle) base.len.isLt,
                  by rwa [hpendNat] at hle⟩) h1
            sym => fsteps
      · rw [ite_eq_right (fun h => herr h.1)] at hQ
        have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
          fun h => herr ((cbb_error_zero_iff base).mp h)
        sym => fsteps

theorem CBB_len_wp (Γ : Env) :
    ∀ a m Q X, cbbLenSpec a m Q X → Func.wp Γ CBB_len_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp CBB_len_body
  cases isChild
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    rcases hbody with ⟨base, hm, hQ⟩
    unfold cbbRootHdr at hm
    by_cases herr : base.error = 0#1
    · rw [ite_eq_left herr] at hQ
      have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr
      sym => fsteps
    · rw [ite_eq_right herr] at hQ
      have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
        fun h => herr ((cbb_error_zero_iff base).mp h)
      sym => fsteps
  · simp only [↓reduceIte] at hbody
    by_cases hnull : basePtr = 0#64
    · rw [ite_eq_left hnull] at hbody; rcases hbody with ⟨hm, hQ⟩
      unfold cbbChildSlot at hm; sym => fsteps
    · rw [ite_eq_right hnull] at hbody; rcases hbody with ⟨base, hm, hQ⟩
      unfold cbbChildSlot at hm
      by_cases herr : base.error = 0#1
      · have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr
        have hpendNat : (pendLen.setWidth 64).toNat = pendLen.toNat := by
          rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans pendLen.isLt (by decide))]
        by_cases hok : offset.toNat + pendLen.toNat < 2 ^ 64 ∧
            offset.toNat + pendLen.toNat ≤ base.len.toNat
        · rw [ite_eq_left ⟨herr, hok.1, hok.2⟩] at hQ
          obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok (len := offset) (cap := base.len)
            (d := pendLen.setWidth 64) (by rw [hpendNat]; exact hok.2)
          sym => fsteps
        · rw [ite_eq_right (fun h => hok ⟨h.2.1, h.2.2⟩)] at hQ
          by_cases h1 : offset + pendLen.setWidth 64 < offset
          · sym => fsteps
          · have h2 : base.len < offset + pendLen.setWidth 64 := by
              refine cbb_add_bv_err (len := offset) (cap := base.len) (d := pendLen.setWidth 64)
                (fun hle => hok ⟨Nat.lt_of_le_of_lt (by rwa [hpendNat] at hle) base.len.isLt,
                  by rwa [hpendNat] at hle⟩) h1
            sym => fsteps
      · rw [ite_eq_right (fun h => herr h.1)] at hQ
        have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
          fun h => herr ((cbb_error_zero_iff base).mp h)
        sym => fsteps

theorem CBB_reserve_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbReserveSpec a m Q X → Func.wp Γ CBB_reserve_body a m Q X := by
  rintro ⟨cbbPtr, outDataPtr, len, ⟨⟩⟩ m Q X ⟨out0, hpre⟩
  unfold Func.wp CBB_reserve_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  by_cases hok : base.len.toNat + len.toNat ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok hok
    by_cases hout : outDataPtr = 0#64
    · simp only [hout, ↓reduceIte, sep_emp] at hm1 hpost
      sym => fcall hGetBase; fsteps; framecalc
    · simp only [hout, ↓reduceIte] at hm1 hpost
      by_cases hlenZ : base.len = 0#64
      · sym => fcall hGetBase; fsteps; tactic => rw [hlenZ, BitVec.add_zero]; framecalc
      · sym => fcall hGetBase; fsteps; framecalc
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + len < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + len := cbb_add_bv_err hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_did_write_wp (Γ : Env) (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbDidWriteSpec a m Q X → Func.wp Γ CBB_did_write_body a m Q X := by
  rintro ⟨cbbPtr, len, ⟨⟩⟩ m Q X ⟨isChild, nextChild, basePtr, offset, pendLen, R, hbody⟩
  unfold Func.wp CBB_did_write_body
  by_cases hnull : basePtr = 0#64
  · rw [ite_eq_left hnull] at hbody; rcases hbody with ⟨hm, hQ⟩
    sym => fsteps; fcall hGetBase; fsteps
  · rw [ite_eq_right hnull] at hbody; rcases hbody with ⟨base, hm, hpost⟩
    by_cases herr : base.error ≠ 0#1
    · rw [ite_eq_left herr] at hpost
      have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
        fun h => herr ((cbb_error_zero_iff base).mp h)
      sym => fsteps; fcall hGetBase; fsteps
    · rw [ite_eq_right herr] at hpost
      have herr0 : base.error = 0#1 := by
        cases h : base.error == 0#1
        · exfalso; exact herr (by intro h0; simp [h0] at h)
        · exact eq_of_beq h
      have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr0
      obtain ⟨Fc, hmS, hFcPost⟩ := cbbNode_split_only isChild cbbPtr nextChild basePtr
        offset pendLen (Eq (base.At basePtr) ⋆ R) (m := m) (by framecalc using hm)
      by_cases hnc : nextChild ≠ 0#64
      · rw [ite_eq_right (by intro h; exact hnc h.1)] at hpost
        sym =>
          fsteps; fcall hGetBase
          ftactic => clear hm
          fsteps
          tactic =>
            simp only [sep_assoc]
            refine hFcPost nextChild _ _ ?_
            dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
      · have hnc0 : nextChild = 0#64 := Classical.not_not.mp hnc; subst hnc0
        by_cases hok : base.len.toNat + len.toNat ≤ base.cap.toNat
        · rw [ite_eq_left ⟨rfl, hok⟩] at hpost
          obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok hok
          sym =>
            fsteps; fcall hGetBase
            ftactic => clear hm
            fsteps
            tactic =>
              simp only [sep_assoc]; refine hFcPost 0#64 _ _ ?_; framecalc
        · rw [ite_eq_right (by omega)] at hpost
          by_cases h1' : base.len + len < base.len
          · sym =>
              fsteps; fcall hGetBase
              ftactic => clear hm
              fsteps
              tactic =>
                simp only [sep_assoc]
                refine hFcPost 0#64 _ _ ?_
                dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · have h2' : base.cap < base.len + len := cbb_add_bv_err hok h1'
            sym =>
              fsteps; fcall hGetBase
              ftactic => clear hm
              fsteps
              tactic =>
                simp only [sep_assoc]
                refine hFcPost 0#64 _ _ ?_
                dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_space_wp (Γ : Env) (hRes : Γ.Has "CBB_reserve" cbbReserveSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddSpaceSpec a m Q X → Func.wp Γ CBB_add_space_body a m Q X := by
  rintro ⟨cbbPtr, outDataPtr, len, ⟨⟩⟩ m Q X ⟨out0, hpre⟩
  unfold Func.wp CBB_add_space_body
  rcases hpre with ⟨isChild, basePtr, offset, pendLen, chain, R, hbody⟩
  refine wp_call_has hRes ?_
  dsimp only [vals, Arg.val]
  refine ⟨out0, isChild, basePtr, offset, pendLen, chain, R, ?_⟩
  by_cases hnull : basePtr = 0#64
  · rw [ite_eq_left hnull] at hbody ⊢; rcases hbody with ⟨hm, hQ⟩
    exact ⟨hm, by sym => fsteps⟩
  · rw [ite_eq_right hnull] at hbody ⊢; rcases hbody with ⟨base, hbase⟩
    refine ⟨base, ?_⟩
    by_cases herr : base.error ≠ 0#1
    · rw [ite_eq_left herr] at hbase ⊢; rcases hbase with ⟨hm, hQ⟩
      exact ⟨hm, by sym => fsteps⟩
    · rw [ite_eq_right herr] at hbase ⊢; rcases hbase with ⟨bufBs, hbufL, hm, hmatch⟩
      refine ⟨bufBs, hbufL, hm, ?_⟩
      cases hfl : cbbFlushChainPure bufBs base.len base.cap chain with
      | none =>
        simp only [hfl] at hmatch ⊢; intro bufBs' m' hbufL' hm'
        sym => fsteps; tactic => exact hmatch bufBs' m' hbufL' hm'
      | some bufBs1 =>
        simp only [hfl] at hmatch ⊢
        by_cases hok : base.len.toNat + len.toNat ≤ base.cap.toNat
        · rw [ite_eq_left hok] at hmatch ⊢; intro m1 hm1
          sym => fsteps; fcall hGetBase; fsteps; framecalc
        · rw [ite_eq_right hok] at hmatch ⊢; intro m1 hm1
          sym => fsteps; tactic => exact hm1

theorem CBB_add_bytes_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddBytesSpec a m Q X → Func.wp Γ CBB_add_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨dataBs, hdataL, hpre⟩
  unfold Func.wp CBB_add_bytes_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfitBuf : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  have hfitData : dataBs.length ≤ 2 ^ 64 := hdataL ▸ Nat.le_of_lt len.isLt
  by_cases hok : base.len.toNat + len.toNat ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok hok
    by_cases hz : len = 0#64
    · subst hz
      have hnil : dataBs = [] := List.eq_nil_of_length_eq_zero hdataL
      sym =>
        fcall hGetBase; fsteps
        tactic =>
          simp only [hnil, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
            List.append_nil, List.take_append_drop]
          framecalc
    · let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ len.toNat ∧
        (bufBs1.take base.len.toNat ++ dataBs.take i.toNat ++
          bufBs1.drop (base.len.toNat + i.toNat)).length = base.cap.toNat ∧
        (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
          Eq (base.At basePtr) ⋆
          Eq ((bufBs1.take base.len.toNat ++ dataBs.take i.toNat ++
            bufBs1.drop (base.len.toNat + i.toNat)).At base.buf) ⋆
          Eq (dataBs.At dataPtr) ⋆ R) m'
      sym =>
        fcall hGetBase; fsteps
        ftactic =>
          refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
        · fsteps
          tactic =>
            refine ⟨Nat.zero_le _, by simp [List.take_append_drop, hbufL], ?_⟩
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.append_nil,
              Nat.add_zero, List.take_append_drop]
            framecalc
        · fsteps
          · tactic => exact (bv64_step_lt ‹i < len›).2.2.2
          · tactic =>
              obtain ⟨hiLtLen, hi1Eq, hi1Le, _⟩ := bv64_step_lt ‹i < len›
              refine ⟨hi1Le, ?_, ?_⟩
              · simp only [List.length_append]
                rw [List.length_take_of_le (by omega),
                  List.length_take_of_le (by rw [hi1Eq, hdataL]; omega),
                  List.length_drop, hbufL, hi1Eq]
                omega
              · refine sep_eq_buf (by framecalc) ?_
                fold_pk
                have hiLt : i.toNat < dataBs.length := hdataL ▸ hiLtLen
                have hadd := (cbb_add_bv_ok (len := base.len) (cap := base.cap) (d := i)
                  (by omega)).2.2
                have h0 := FC.ofInt_ofBytes_singleton (dataBs[i.toNat]'hiLt)
                have hd1 : (dataBs.drop i.toNat).take 1 = [dataBs[i.toNat]'hiLt] :=
                  drop_take_1_getElem dataBs i.toNat hiLt
                rw [hadd]; simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
                simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
                have hst := list_write_step bufBs1 [] dataBs base.len.toNat i.toNat hiLt
                  (by simpa [hbufL, hdataL] using hok)
                simp only [List.nil_append, List.length_nil, Nat.add_zero] at hst
                rw [hi1Eq]
                simpa only [List.append_assoc] using hst
          · tactic =>
              have hiEq : i.toNat = len.toNat :=
                bv64_eq_of_le_not_lt ‹i.toNat ≤ len.toNat› ‹¬ (i < len)›
              have htk : dataBs.take i.toNat = dataBs := by rw [hiEq, ← hdataL, List.take_length]
              refine sep_eq_buf (by framecalc) ?_
              fold_pk; rw [htk, hiEq]
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + len < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + len := cbb_add_bv_err hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_u8_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddU8Spec a m Q X → Func.wp Γ CBB_add_u8_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wp CBB_add_u8_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfit : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  by_cases hok : base.len.toNat + 1 ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, _⟩ := cbb_add_k_ok hok
    sym =>
      fcall hGetBase; fsteps
      tactic =>
        refine sep_eq_target (by
          framecalc : ((cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + 1#64 } : cbb_buffer_st).At basePtr)) ⋆ _ ⋆ R) _) ?_
        fold_pk; rw [toBytes_1_bv8]
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + 1#64 < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + 1#64 := cbb_add_k_err (by decide) hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_u16_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddU16Spec a m Q X → Func.wp Γ CBB_add_u16_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wp CBB_add_u16_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfit : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  by_cases hok : base.len.toNat + 2 ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, hkadd⟩ := cbb_add_k_ok hok
    have hpos1 : (base.len + 1#64).toNat = base.len.toNat + 1 := hkadd 1 (by decide)
    have hpos2 : base.len.toNat + 2 ≤ bufBs1.length := by omega
    sym =>
      fcall hGetBase; fsteps
      tactic =>
        refine sep_eq_target (by
          framecalc : ((cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + 2#64 } : cbb_buffer_st).At basePtr)) ⋆ _ ⋆ R) _) ?_
        fold_pk; rw [hpos1]
        have hw := write_2_eq bufBs1 base.len.toNat
          (((v.setWidth 32 >>> 8) &&& 0xff#32).setWidth 8)
          ((v.setWidth 32 &&& 0xff#32).setWidth 8) hpos2
        rw [hw, encodeU16BE_bv16_bytes v]
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + 2#64 < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + 2#64 := cbb_add_k_err (by decide) hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_u24_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hOnErr : Γ.Has "cbb_on_error" cbbOnErrorSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddU24Spec a m Q X → Func.wp Γ CBB_add_u24_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wp CBB_add_u24_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfit : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  by_cases hv : 0xffffff#32 < v
  · rw [ite_eq_right (by rw [BitVec.lt_def] at hv; change 2 ^ 24 - 1 < v.toNat at hv; omega)]
      at hpost
    sym => fsteps; fcall (has_cbbOnError_nonNull hOnErr); fsteps; framecalc
  · have hvLt : v.toNat < 2 ^ 24 := by
      rw [BitVec.lt_def] at hv; change ¬ (2 ^ 24 - 1 < v.toNat) at hv; omega
    by_cases hok : base.len.toNat + 3 ≤ base.cap.toNat
    · rw [ite_eq_left ⟨hvLt, hok⟩] at hpost
      obtain ⟨hbv1, hbv2, hkadd⟩ := cbb_add_k_ok hok
      have hpos1 : (base.len + 1#64).toNat = base.len.toNat + 1 := hkadd 1 (by decide)
      have hpos2 : (base.len + 2#64).toNat = base.len.toNat + 2 := hkadd 2 (by decide)
      have hpos3 : base.len.toNat + 3 ≤ bufBs1.length := by omega
      sym =>
        fsteps; fcall hGetBase; fsteps
        tactic =>
          refine sep_eq_target (by
            framecalc : ((cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
              cbbFlushedRegions chain ⋆
              Eq (({ base with len := base.len + 3#64 } : cbb_buffer_st).At basePtr)) ⋆ _ ⋆ R) _)
            ?_
          fold_pk; simp only [hpos1, hpos2, Nat.add_assoc]
          have hw := write_3_eq bufBs1 base.len.toNat
            (((v >>> 16) &&& 0xff#32).setWidth 8) (((v >>> 8) &&& 0xff#32).setWidth 8)
            ((v &&& 0xff#32).setWidth 8) hpos3
          simpa only [Nat.add_assoc, encodeU24BE_bv32_bytes v] using hw
    · rw [ite_eq_right (by omega)] at hpost
      by_cases h1 : base.len + 3#64 < base.len
      · sym =>
          fsteps; fcall hGetBase; fsteps
          tactic => dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
      · have h2 : base.cap < base.len + 3#64 := cbb_add_k_err (by decide) hok h1
        sym =>
          fsteps; fcall hGetBase; fsteps
          tactic => dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_u32_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddU32Spec a m Q X → Func.wp Γ CBB_add_u32_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wp CBB_add_u32_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfit : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  by_cases hok : base.len.toNat + 4 ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, hkadd⟩ := cbb_add_k_ok hok
    have hpos1 : (base.len + 1#64).toNat = base.len.toNat + 1 := hkadd 1 (by decide)
    have hpos2 : (base.len + 2#64).toNat = base.len.toNat + 2 := hkadd 2 (by decide)
    have hpos3 : (base.len + 3#64).toNat = base.len.toNat + 3 := hkadd 3 (by decide)
    have hpos4 : base.len.toNat + 4 ≤ bufBs1.length := by omega
    sym =>
      fcall hGetBase; fsteps
      tactic =>
        refine sep_eq_target (by
          framecalc : ((cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + 4#64 } : cbb_buffer_st).At basePtr)) ⋆ _ ⋆ R) _) ?_
        fold_pk; simp only [hpos1, hpos2, hpos3, Nat.add_assoc]
        have hw := write_4_eq bufBs1 base.len.toNat
          (((v >>> 24) &&& 0xff#32).setWidth 8) (((v >>> 16) &&& 0xff#32).setWidth 8)
          (((v >>> 8) &&& 0xff#32).setWidth 8) ((v &&& 0xff#32).setWidth 8) hpos4
        simpa only [Nat.add_assoc, encodeU32BE_bv32_bytes v] using hw
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + 4#64 < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + 4#64 := cbb_add_k_err (by decide) hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem CBB_add_u64_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) :
    ∀ a m Q X, cbbAddU64Spec a m Q X → Func.wp Γ CBB_add_u64_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wp CBB_add_u64_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfit : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  by_cases hok : base.len.toNat + 8 ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, hkadd⟩ := cbb_add_k_ok hok
    have hpos1 : (base.len + 1#64).toNat = base.len.toNat + 1 := hkadd 1 (by decide)
    have hpos2 : (base.len + 2#64).toNat = base.len.toNat + 2 := hkadd 2 (by decide)
    have hpos3 : (base.len + 3#64).toNat = base.len.toNat + 3 := hkadd 3 (by decide)
    have hpos4 : (base.len + 4#64).toNat = base.len.toNat + 4 := hkadd 4 (by decide)
    have hpos5 : (base.len + 5#64).toNat = base.len.toNat + 5 := hkadd 5 (by decide)
    have hpos6 : (base.len + 6#64).toNat = base.len.toNat + 6 := hkadd 6 (by decide)
    have hpos7 : (base.len + 7#64).toNat = base.len.toNat + 7 := hkadd 7 (by decide)
    have hpos8 : base.len.toNat + 8 ≤ bufBs1.length := by omega
    sym =>
      fcall hGetBase; fsteps
      tactic =>
        refine sep_eq_target (by
          framecalc : ((cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆
            cbbFlushedRegions chain ⋆
            Eq (({ base with len := base.len + 8#64 } : cbb_buffer_st).At basePtr)) ⋆ _ ⋆ R) _) ?_
        fold_pk; simp only [hpos1, hpos2, hpos3, hpos4, hpos5, hpos6, hpos7, Nat.add_assoc]
        have hw := write_8_eq bufBs1 base.len.toNat
          (((v >>> 56) &&& 0xff#64).setWidth 8) (((v >>> 48) &&& 0xff#64).setWidth 8)
          (((v >>> 40) &&& 0xff#64).setWidth 8) (((v >>> 32) &&& 0xff#64).setWidth 8)
          (((v >>> 24) &&& 0xff#64).setWidth 8) (((v >>> 16) &&& 0xff#64).setWidth 8)
          (((v >>> 8) &&& 0xff#64).setWidth 8) ((v &&& 0xff#64).setWidth 8) hpos8
        simpa only [Nat.add_assoc, encodeU64BE_bv64_bytes v] using hw
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + 8#64 < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + 8#64 := cbb_add_k_err (by decide) hok h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

theorem cbb_add_length_prefixed_wp (Γ : Env) (hFlush : Γ.Has "CBB_flush" cbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" cbbGetBaseSpec) (hZero : Γ.Has "CBB_zero" cbbZeroSpec) :
    ∀ a m Q X, cbbAddLenPrefixedSpec a m Q X → Func.wp Γ cbb_add_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, lenLen, ⟨⟩⟩ m Q X hpre
  unfold Func.wp cbb_add_length_prefixed_body
  refine wp_cbb_flush_guard hFlush hpre fun isChild basePtr offset pendLen chain base bufBs1 R m1
      hne herr0 hbufL hm1 hpost => ?_
  have hfitBuf : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
  have hllNat : (lenLen.setWidth 64).toNat = lenLen.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lenLen.isLt (by decide))]
  by_cases hok : base.len.toNat + lenLen.toNat ≤ base.cap.toNat
  · rw [ite_eq_left hok] at hpost
    obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok (len := base.len) (cap := base.cap)
      (d := lenLen.setWidth 64) (by rwa [hllNat])
    let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
      i.toNat ≤ lenLen.toNat ∧
      (bufBs1.take base.len.toNat ++ List.replicate i.toNat 0 ++
        bufBs1.drop (base.len.toNat + i.toNat)).length = base.cap.toNat ∧
      (cbbNode isChild cbbPtr 0#64 basePtr offset pendLen ⋆ cbbFlushedRegions chain ⋆
        Eq (base.At basePtr) ⋆
        Eq ((bufBs1.take base.len.toNat ++ List.replicate i.toNat 0 ++
          bufBs1.drop (base.len.toNat + i.toNat)).At base.buf) ⋆
        region outPtr 48 ⋆ R) m'
    sym =>
      fcall hGetBase; fsteps
      ftactic =>
        refine wp_loop_inv Inv (fun (i, ()) _ => lenLen.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
      · fsteps
        tactic =>
          refine ⟨Nat.zero_le _, by simp [List.take_append_drop, hbufL], ?_⟩
          rw [show (0 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, List.append_nil,
            Nat.add_zero, List.take_append_drop]
          framecalc
      · fsteps
        · tactic =>
            have hltLL : i < lenLen.setWidth 64 := by
              rw [BitVec.lt_def, BitVec.toNat_setWidth]; assumption
            rw [← hllNat]; exact (bv64_step_lt hltLL).2.2.2
        · tactic =>
            have hltLL : i < lenLen.setWidth 64 := by
              rw [BitVec.lt_def, BitVec.toNat_setWidth]; assumption
            obtain ⟨hiLt, hi1, hi1Le, _⟩ := bv64_step_lt hltLL
            rw [hllNat] at hiLt hi1Le
            refine ⟨hi1Le, ?_, ?_⟩
            · have hls := length_splice_eq bufBs1 (List.replicate (i + 1).toNat 0) base.len.toNat
                (by rw [List.length_replicate, hbufL, hi1]; omega)
              simp only [List.length_replicate] at hls; rw [hls, hbufL]
            · refine sep_eq_buf (by framecalc) ?_
              fold_pk
              have hadd := (cbb_add_bv_ok (len := base.len) (cap := base.cap) (d := i)
                (by omega)).2.2
              rw [hadd, hi1]
              have hws := write_step_append bufBs1 (List.replicate i.toNat 0) base.len.toNat 0#8
                (by rw [List.length_replicate, hbufL]; omega)
              simp only [List.length_replicate] at hws
              rw [hws, show UInt8.ofNat (0#8).toNat = 0 from rfl, ← List.replicate_succ',
                Nat.add_assoc]
        · fcall hZero
          ftactic =>
            rename_i pkZ hpkZ _ _ mZ
            have hnltLL : ¬ (i < lenLen.setWidth 64) := by
              rw [BitVec.lt_def, BitVec.toNat_setWidth]; assumption
            have hiEq : i.toNat = lenLen.toNat :=
              hllNat ▸ bv64_eq_of_le_not_lt (hllNat.symm ▸ ‹i.toNat ≤ lenLen.toNat›) hnltLL
            have hmPrep := zero48_to_child_prep outPtr (m := mZ) (by framecalc using hm)
            clear hm
            obtain ⟨Fc, hmF, hFcPost⟩ := cbbNode_split_only isChild cbbPtr 0#64 basePtr
              offset pendLen (cell64 outPtr 0#64 ⋆ cell (t := i8) (outPtr + 8#64) 0#8 ⋆
                region (outPtr + 9#64) 7 ⋆ cell64 (outPtr + 16#64) 0#64 ⋆
                cell64 (outPtr + 24#64) 0#64 ⋆
                Eq ((List.replicate 4 (0 : UInt8)).At (outPtr + 32#64)) ⋆
                region (outPtr + 36#64) 12 ⋆ cbbFlushedRegions chain ⋆
                Eq (({ base with len := base.len + lenLen.setWidth 64 } :
                  cbb_buffer_st).At basePtr) ⋆
                Eq (pkZ.At base.buf) ⋆ R) (m := mZ)
              (by framecalc using hmPrep)
            clear hmPrep
          fsteps
          tactic =>
            rename_i pkT hpkT _ _ ldT _ _ mEnd hmEnd
            have htail := child_tail4_clear_asn1 lenLen
            dsimp only at htail
            have hpkEq : pkT = Int.toBytes 1 lenLen.toInt ++ [0, 0, 0] := hpkT
            have hldEq : ldT = BitVec.ofInt 32
                (Int.ofBytes (Int.toBytes 1 lenLen.toInt ++ [0, 0, 0])) := by
              dsimp only [ldT]; rw [hpkEq]
            have htailAt : Eq ((Int.toBytes 1 lenLen.toInt ++ [0, 0, 0]).At (outPtr + 32#64)) =
                (cell (t := i8) (outPtr + 32#64) lenLen ⋆
                  Eq (([0, 0, 0] : List UInt8).At (outPtr + 33#64))) := by
              rw [eq_append_At (outPtr + 32#64) _ _ (by simp [Int.toBytes_length]),
                Int.toBytes_length, ptr_add_ofNat_assoc, FC.cell_i8_eq_bytes]; rfl
            have h3 : ∀ m0, Eq (([0, 0, 0] : List UInt8).At (outPtr + 33#64)) m0 →
                region (outPtr + 33#64) 3 m0 := fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
            rw [hldEq, htail, htailAt, hpkZ, hiEq] at hmEnd
            have hx : (Eq (([0, 0, 0] : List UInt8).At (outPtr + 33#64)) ⋆
              (region (outPtr + 36#64) 12 ⋆
              (cell64 cbbPtr outPtr ⋆ Fc ⋆ cell64 outPtr 0#64 ⋆
              cell (t := i8) (outPtr + 8#64) 1#8 ⋆ region (outPtr + 9#64) 7 ⋆
              cell64 (outPtr + 16#64) basePtr ⋆ cell64 (outPtr + 24#64) base.len ⋆
              cell (t := i8) (outPtr + 32#64) lenLen ⋆ cbbFlushedRegions chain ⋆
              Eq (({ base with len := base.len + lenLen.setWidth 64 } :
                cbb_buffer_st).At basePtr) ⋆
              Eq ((bufBs1.take base.len.toNat ++ List.replicate lenLen.toNat 0 ++
                bufBs1.drop (base.len.toNat + lenLen.toNat)).At base.buf) ⋆ R))) mEnd := by
              framecalc using hmEnd
            have hy := sep_mono h3 hx
            have h15 := mrg_reg_step 3 12 15 (ptr_add_ofNat_assoc outPtr 33 3).symm rfl
              (by decide) hy
            simp only [sep_assoc]; refine hFcPost outPtr _ _ ?_
            unfold cbbChildSlot; framecalc using h15
  · rw [ite_eq_right hok] at hpost
    by_cases h1 : base.len + lenLen.setWidth 64 < base.len
    · sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
    · have h2 : base.cap < base.len + lenLen.setWidth 64 := cbb_add_bv_err (by rwa [hllNat]) h1
      sym => fcall hGetBase; fsteps; tactic =>
        dsimp [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

private theorem wp_add_lp_tail {Γ : Env}
    (hAddLP : Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec)
    {cbbPtr outPtr : Val i64} {ll : Val i8} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpre : cbbAddLenPrefixedSpec (cbbPtr, outPtr, ll, ()) m Q X) :
    wp Γ Q X (.call "cbb_add_length_prefixed" (as := [i64, i64, i8]) (bs := [i32])
      (Arg.var cbbPtr, Arg.var outPtr, Arg.var ll, ()) fun r =>
      Expr.ret (rs := [i32]) (Arg.var r.1, ())) m := by
  refine wp_call_has hAddLP ?_; dsimp only [vals, Arg.val]
  rwa [show (fun (r : Tup Val [i32]) m' =>
    wp Γ Q X (Expr.ret (rs := [i32]) (Arg.var r.1, ())) m') = Q by funext ⟨v, ⟨⟩⟩ m'; rfl]

theorem CBB_add_u8_length_prefixed_wp (Γ : Env)
    (hAddLP : Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec) :
    ∀ a m Q X, cbbAddU8LenPrefixedSpec a m Q X →
      Func.wp Γ CBB_add_u8_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X hpre; unfold Func.wp CBB_add_u8_length_prefixed_body
  sym => fsteps; ftactic => exact wp_add_lp_tail hAddLP hpre

theorem CBB_add_u16_length_prefixed_wp (Γ : Env)
    (hAddLP : Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec) :
    ∀ a m Q X, cbbAddU16LenPrefixedSpec a m Q X →
      Func.wp Γ CBB_add_u16_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X hpre; unfold Func.wp CBB_add_u16_length_prefixed_body
  sym => fsteps; ftactic => exact wp_add_lp_tail hAddLP hpre

theorem CBB_add_u24_length_prefixed_wp (Γ : Env)
    (hAddLP : Γ.Has "cbb_add_length_prefixed" cbbAddLenPrefixedSpec) :
    ∀ a m Q X, cbbAddU24LenPrefixedSpec a m Q X →
      Func.wp Γ CBB_add_u24_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X hpre; unfold Func.wp CBB_add_u24_length_prefixed_body
  sym => fsteps; ftactic => exact wp_add_lp_tail hAddLP hpre

end

end LeanQbe.T.Examples.Crypto.CbsCbb
