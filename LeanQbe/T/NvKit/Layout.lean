/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.NvKit.InterpPin
public import LeanQbe.T.NvKit.SigsCommon
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Parameterized Multi-Solver `C0/Byte` Layouts & Disjoint Multi-Slab Framing (`NvKit.Layout`)

Arch-free (`0` ISA/Kraken.X64/Kraken.AArch64 imports, `<= std3`) memory-layout combinators for
concurrent multi-solver C0 verification (`W9` inductive invariants, `SoC CEC`, multi-engine
orchestration):
- `SolverSlot` & `SolverByteLayout`: declarative `N`-buffer layout (`imm`, `work`, `mutBytes`)
  with automatic `align`-byte padding (`SolverByteLayout.mkAligned`), eliminating manual per-solver
  offset arithmetic and bespoke `Mem.At_append_sep` proofs.
- `SolverByteLayout.wslab_rel`, `SolverByteLayout.slabMem_rel`, `SolverByteLayout.mem_slots`,
  and `SolverByteLayout.post_slots_of_wslab`: generic separation-logic bridges between `WSlab` /
  `SlabMem` and starred `bytes` / `region` footprints before and after `USlabRun` execution.
- `MultiWSlab`: pairwise-disjoint multi-slab memory bundle (`MultiWSlab.Wf`, `MultiWSlab.Rel`,
  `MultiWSlab.loadBytes`, `MultiWSlab.toMem_rel`) supporting non-contiguous host virtual segments.
- `findSigByName` & `USlabRun.of_sym`: symbol-keyed `UTbl` lookup and `USlabRun` constructor
  decoupling multi-solver callers from positional `fnId` shifts.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.NvKit

open Std.ExtHashMap
open LeanQbe.T

public section

/-! ## 1. Declarative `SolverSlot` & `SolverByteLayout` -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- One typed byte/scratch slot in a parameterized multi-solver layout. -/
structure SolverSlot where
  init : List UInt8
  cap : Nat
  mutable : Bool
  padAfter : Nat := 0

/-- Parameterized multi-solver byte layout anchored at `base` inside a depth-`depth` tree. -/
structure SolverByteLayout where
  base : BitVec 64
  depth : Nat
  slots : List SolverSlot

/-- Bundle of pairwise-disjoint `WSlab` segments for non-contiguous multi-solver memory layouts. -/
structure MultiWSlab where
  slabs : List WSlab
end

@[inline] private def decEqStep {α β : Type _} [DecidableEq β] (f : α → β) (a b : α)
    (k : f a = f b → Decidable (a = b)) : Decidable (a = b) :=
  if h : f a = f b then k h else isFalse fun e => h (congrArg f e)

def decEqSolverSlot : DecidableEq SolverSlot := fun a b =>
  decEqStep SolverSlot.init a b fun h1 => decEqStep SolverSlot.cap a b fun h2 =>
  decEqStep SolverSlot.mutable a b fun h3 => decEqStep SolverSlot.padAfter a b fun h4 =>
    isTrue (by cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl)
instance : DecidableEq SolverSlot := decEqSolverSlot

def reprSolverSlot (s : SolverSlot) (_ : Nat) : Std.Format :=
  Std.Format.text "{ init := " ++ repr s.init ++ ", cap := " ++ repr s.cap ++
    ", mutable := " ++ repr s.mutable ++ ", padAfter := " ++ repr s.padAfter ++ " }"
instance : Repr SolverSlot := ⟨reprSolverSlot⟩

def decEqSolverByteLayout : DecidableEq SolverByteLayout := fun a b =>
  decEqStep SolverByteLayout.base a b fun h1 => decEqStep SolverByteLayout.depth a b fun h2 =>
  decEqStep SolverByteLayout.slots a b fun h3 =>
    isTrue (by cases a; cases b; cases h1; cases h2; cases h3; rfl)
instance : DecidableEq SolverByteLayout := decEqSolverByteLayout

def reprSolverByteLayout (L : SolverByteLayout) (_ : Nat) : Std.Format :=
  Std.Format.text "{ base := " ++ repr L.base ++ ", depth := " ++ repr L.depth ++
    ", slots := " ++ repr L.slots ++ " }"
instance : Repr SolverByteLayout := ⟨reprSolverByteLayout⟩

def reprMultiWSlab (ms : MultiWSlab) (_ : Nat) : Std.Format :=
  Std.Format.text "{ slabs := " ++ repr ms.slabs ++ " }"
instance : Repr MultiWSlab := ⟨reprMultiWSlab⟩

/-- Immutable byte-buffer slot (`bytes ptr bs`). -/
@[expose] def SolverSlot.imm (bs : List UInt8) (padAfter : Nat := 0) : SolverSlot :=
  { init := bs, cap := bs.length, mutable := false, padAfter := padAfter }
/-- Zero-initialized mutable scratch workspace slot (`region ptr cap`). -/
@[expose] def SolverSlot.work (cap : Nat) (padAfter : Nat := 0) : SolverSlot :=
  { init := [], cap := cap, mutable := true, padAfter := padAfter }
/-- Pre-populated mutable byte slot (`region ptr bs.length` initialized to `bs`). -/
@[expose] def SolverSlot.mutBytes (bs : List UInt8) (padAfter : Nat := 0) : SolverSlot :=
  { init := bs, cap := bs.length, mutable := true, padAfter := padAfter }
/-- Total byte span occupied by `s` including trailing alignment padding. -/
@[expose] def SolverSlot.span (s : SolverSlot) : Nat := s.cap + s.padAfter
/-- Well-formedness of a single `SolverSlot`: `init` fits within `cap`, with exact length when
immutable. -/
@[expose] def SolverSlot.Wf (s : SolverSlot) : Prop :=
  s.init.length ≤ s.cap ∧ (s.mutable = false → s.cap = s.init.length)
/-- Concrete initial byte image of `s` (`cap` payload bytes + `padAfter` zero bytes). -/
@[expose] def SolverSlot.toBytes (s : SolverSlot) : List UInt8 :=
  (s.init ++ List.replicate (s.cap - s.init.length) (0 : UInt8)) ++
    List.replicate s.padAfter (0 : UInt8)

theorem SolverSlot.toBytes_length {s : SolverSlot} (hs : s.Wf) : s.toBytes.length = s.span := by
  dsimp only [SolverSlot.toBytes, SolverSlot.span]
  rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate,
    Nat.add_sub_of_le hs.1]

/-- Separation-logic payload predicate for `s` at address `ptr` (`region` if mutable, `bytes`
if immutable). -/
@[expose] def SolverSlot.pred (s : SolverSlot) (ptr : BitVec 64) : Mem 64 → Prop :=
  if s.mutable then region ptr s.cap else bytes ptr s.init

/-- Padding-bytes needed to advance `cur` to the next multiple of `align` (`0` when `align ≤ 1`). -/
@[expose] def alignPadBytes (align cur : Nat) : Nat :=
  if align ≤ 1 then 0
  else
    let rem := cur % align
    if rem == 0 then 0 else align - rem

theorem alignPadBytes_lt {align cur : Nat} (ha : 1 < align) :
    alignPadBytes align cur < align := by
  unfold alignPadBytes
  rw [ite_eq_right (Nat.not_le_of_gt ha)]
  dsimp only
  by_cases h0 : cur % align = 0
  · rw [beq_iff_eq.mpr h0]; exact Nat.lt_trans Nat.zero_lt_one ha
  · rw [beq_false_of_ne h0]
    exact Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one ha) (Nat.pos_of_ne_zero h0)

theorem alignPadBytes_dvd {align cur : Nat} (ha : 0 < align) :
    (cur + alignPadBytes align cur) % align = 0 := by
  by_cases ha1 : align ≤ 1
  · rw [Nat.le_antisymm ha1 ha]; exact Nat.mod_one _
  · unfold alignPadBytes
    rw [ite_eq_right ha1]; dsimp only
    by_cases h0 : cur % align = 0
    · rw [beq_iff_eq.mpr h0]; change (cur + 0) % align = 0; rwa [Nat.add_zero]
    · rw [beq_false_of_ne h0]
      have hlt : cur % align < align := Nat.mod_lt cur ha
      have hsum : cur + (align - cur % align) = align * (cur / align + 1) := by
        calc cur + (align - cur % align)
            = align * (cur / align) + cur % align + (align - cur % align) :=
                congrArg (· + _) (Nat.div_add_mod cur align).symm
          _ = align * (cur / align) + (cur % align + (align - cur % align)) := Nat.add_assoc ..
          _ = align * (cur / align) + align := by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          _ = align * (cur / align + 1) := (Nat.mul_succ align (cur / align)).symm
      change (cur + (align - cur % align)) % align = 0
      rw [hsum, Nat.mul_mod_right]

/-- Align every slot in `slots` so that starting from `curAddr` (already a multiple of `align`),
every slot's base address is a multiple of `align`. Preserves slot count and indices 1-to-1. -/
@[expose] def alignSlotsAux (align curAddr : Nat) : List SolverSlot → List SolverSlot
  | [] => []
  | s :: rest =>
    let pad := alignPadBytes align (curAddr + s.cap)
    { s with padAfter := pad } :: alignSlotsAux align (curAddr + s.cap + pad) rest

/-- Build an `align`-byte-aligned `SolverByteLayout` from unaligned slot descriptions. -/
@[expose] def SolverByteLayout.mkAligned (base : BitVec 64) (depth align : Nat)
    (raw : List SolverSlot) : SolverByteLayout :=
  { base := base, depth := depth, slots := alignSlotsAux align base.toNat raw }

/-- Byte offset of slot `idx` from the start of `slots`. -/
@[expose] def slotsOffset : List SolverSlot → Nat → Nat
  | [], _ => 0
  | s :: rest, i => Nat.casesOn i 0 fun i' => s.span + slotsOffset rest i'

/-- Total byte span of `slots`. -/
@[expose] def slotsTotalLen : List SolverSlot → Nat
  | [] => 0
  | s :: rest => s.span + slotsTotalLen rest

/-- Concatenated initial byte image of `slots`. -/
@[expose] def slotsToBytes : List SolverSlot → List UInt8
  | [] => []
  | s :: rest => s.toBytes ++ slotsToBytes rest

namespace SolverByteLayout

/-- Byte offset of slot `i` relative to `L.base`. -/
@[expose] def slotOffset (L : SolverByteLayout) (i : Nat) : Nat := slotsOffset L.slots i
/-- Virtual 64-bit pointer of slot `i` (`L.base + slotOffset i`). -/
@[expose] def slotPtr (L : SolverByteLayout) (i : Nat) : BitVec 64 :=
  L.base + BitVec.ofNat 64 (L.slotOffset i)
/-- Total byte length of `L`. -/
@[expose] def totalLen (L : SolverByteLayout) : Nat := slotsTotalLen L.slots
/-- Full initial byte image of `L`. -/
@[expose] def toBytes (L : SolverByteLayout) : List UInt8 := slotsToBytes L.slots
/-- Initial `Mem 64` represented by `L`. -/
@[expose] def toMem (L : SolverByteLayout) : Mem 64 := L.toBytes.At L.base
/-- Initial `WSlab` (`NvKit.Shard`) constructed from `L`. -/
@[expose] def toSlab (L : SolverByteLayout) : WSlab :=
  WSlab.ofBytes L.base L.depth L.totalLen L.toBytes
/-- Initial `SlabMem` (`NvKit.InterpPin`) constructed from `L`. -/
@[expose] def toSlabMem (L : SolverByteLayout) : SlabMem :=
  { base := L.base, depth := 3 * (L.depth + 1), len := L.totalLen,
    tree := BTree.setBytesAux (3 * (L.depth + 1)) (BTree.zero (3 * (L.depth + 1))) 0 L.toBytes }

/-- Well-formedness of `L`: all slots well-formed, `totalLen` fits in `8^(depth+1)` and non-wrapping
64-bit address space. -/
@[expose] def Wf (L : SolverByteLayout) : Prop :=
  (∀ s ∈ L.slots, s.Wf) ∧
  L.totalLen ≤ 8 ^ (L.depth + 1) ∧
  L.base.toNat + L.totalLen < 2 ^ 64

/-- Computable boolean checker for `SolverByteLayout.Wf` (`by decide`). -/
@[expose] def checkWf (L : SolverByteLayout) : Bool :=
  L.slots.all (fun s => decide (s.init.length ≤ s.cap) && (s.mutable || s.cap == s.init.length)) &&
  decide (L.totalLen ≤ 8 ^ (L.depth + 1)) &&
  decide (L.base.toNat + L.totalLen < 2 ^ 64)

theorem wf_of_checkWf {L : SolverByteLayout} (h : L.checkWf = true) : L.Wf := by
  unfold SolverByteLayout.checkWf at h
  unfold SolverByteLayout.Wf SolverSlot.Wf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  refine ⟨fun s hs => ?_, h.1.2, h.2⟩
  obtain ⟨hle, hm⟩ := h.1.1 s hs
  refine ⟨hle, fun hmf => ?_⟩
  rcases hm with hmt | heq
  · rw [hmf] at hmt; cases hmt
  · exact heq

/-! ## 2. Offset, Alignment, `WSlab.Rel` & `SlabMem.Rel` Proofs -/

theorem alignSlotsAux_length (align cur : Nat) (xs : List SolverSlot) :
    (alignSlotsAux align cur xs).length = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons _ rest ih => exact congrArg Nat.succ (ih _)

theorem alignSlotsAux_wf (align cur : Nat) (xs : List SolverSlot)
    (hall : ∀ s ∈ xs, s.Wf) : ∀ s' ∈ alignSlotsAux align cur xs, s'.Wf := by
  induction xs generalizing cur with
  | nil => intro _ hm; cases hm
  | cons s rest ih =>
    intro s' hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact hall s List.mem_cons_self
    · exact ih _ (fun y hy => hall y (List.mem_cons_of_mem s hy)) s' hrest

private theorem alignSlotsAux_aligned {align : Nat} (ha : 0 < align)
    (cur : Nat) (xs : List SolverSlot) (i : Nat)
    (hcur : cur % align = 0) (hi : i < xs.length) :
    (cur + slotsOffset (alignSlotsAux align cur xs) i) % align = 0 := by
  induction xs generalizing cur i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons s rest ih =>
    cases i with
    | zero => change (cur + 0) % align = 0; rwa [Nat.add_zero]
    | succ i' =>
      let pad := alignPadBytes align (cur + s.cap)
      have hnext : (cur + s.cap + pad) % align = 0 := alignPadBytes_dvd (cur := cur + s.cap) ha
      have hrec := ih (cur + s.cap + pad) i' hnext (Nat.lt_of_succ_lt_succ hi)
      change (cur + (s.cap + pad + slotsOffset (alignSlotsAux align (cur + s.cap + pad) rest) i')) %
        align = 0
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact hrec

theorem slotsToBytes_length {xs : List SolverSlot} (hall : ∀ s ∈ xs, s.Wf) :
    (slotsToBytes xs).length = slotsTotalLen xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    change (s.toBytes ++ slotsToBytes rest).length = s.span + slotsTotalLen rest
    rw [List.length_append, SolverSlot.toBytes_length (hall s List.mem_cons_self),
      ih (fun y hy => hall y (List.mem_cons_of_mem s hy))]

theorem toBytes_length {L : SolverByteLayout} (hwf : L.Wf) :
    L.toBytes.length = L.totalLen :=
  slotsToBytes_length hwf.1

theorem slotsOffset_le_total (xs : List SolverSlot) (i : Nat) :
    slotsOffset xs i ≤ slotsTotalLen xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i' => exact Nat.add_le_add_left (ih i') s.span

theorem slotPtr_toNat {L : SolverByteLayout} (hwf : L.Wf) (i : Nat) :
    (L.slotPtr i).toNat = L.base.toNat + L.slotOffset i := by
  have hle : L.slotOffset i ≤ L.totalLen := slotsOffset_le_total L.slots i
  have hsum : L.base.toNat + L.slotOffset i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hwf.2.2
  have hoff : L.slotOffset i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum
  dsimp only [slotPtr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsum]

/-- Every slot in `SolverByteLayout.mkAligned` has an `align`-aligned 64-bit pointer whenever
`base` is `align`-aligned. -/
theorem mkAligned_slotPtr_aligned {base : BitVec 64} {depth align : Nat}
    {raw : List SolverSlot} (ha : 0 < align) (hbase : base.toNat % align = 0)
    (hwf : (mkAligned base depth align raw).Wf) {i : Nat} (hi : i < raw.length) :
    ((mkAligned base depth align raw).slotPtr i).toNat % align = 0 := by
  rw [slotPtr_toNat hwf]
  exact alignSlotsAux_aligned ha base.toNat raw i hbase hi

/-- Exact `WSlab.Rel` bridge for `L.toSlab` and `L.toMem` (`0` manual padding lemmas). -/
theorem wslab_rel {L : SolverByteLayout} (hwf : L.Wf) :
    L.toSlab.Rel L.toMem := by
  have hlen : L.toBytes.length = L.totalLen := L.toBytes_length hwf
  have hfit64 : L.totalLen ≤ M64 :=
    M64_eq.symm ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwf.2.2)
  have h := WSlab.ofBytes_rel L.base L.depth L.totalLen L.toBytes
    (hlen ▸ Nat.le_refl _) hwf.2.1 hfit64
  have hnil : List.replicate (L.totalLen - L.toBytes.length) (0 : UInt8) = [] := by
    rw [hlen, Nat.sub_self]; rfl
  rwa [hnil, List.append_nil] at h

private theorem pow8_eq_pow2 (k : Nat) : 8 ^ k = 2 ^ (3 * k) := by
  rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul]

/-- Exact `SlabMem.Rel` bridge for `L.toSlabMem` and `L.toMem` (`NvKit.InterpPin` compatible). -/
theorem slabMem_rel {L : SolverByteLayout} (hwf : L.Wf) :
    L.toSlabMem.Rel L.toMem := by
  let d := 3 * (L.depth + 1)
  have hd : L.totalLen ≤ 2 ^ d := pow8_eq_pow2 (L.depth + 1) ▸ hwf.2.1
  have hlen : L.toBytes.length = L.totalLen := L.toBytes_length hwf
  have hfit64 : L.totalLen ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwf.2.2)
  refine ⟨hd, hfit64, BTree.setBytesAux_wf (BTree.zero_wf d) 0 L.toBytes, fun p => ?_⟩
  dsimp only [toMem, toSlabMem]
  rw [get?_At L.toBytes L.base p (hlen.symm ▸ hfit64)]
  by_cases hlt : (p - L.base).toNat < L.totalLen
  · simp only [hlt, ↓reduceIte]
    have hlt' : (p - L.base).toNat < L.toBytes.length := hlen.symm ▸ hlt
    rw [List.getElem?_eq_getElem hlt']
    have hin := BTree.get_setBytesAux_in (BTree.zero_wf d) (off := 0)
      (k := (p - L.base).toNat) (bs := L.toBytes) (by rw [Nat.zero_add, hlen]; exact hd) hlt'
    rw [Nat.zero_add] at hin; rw [hin]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (hlen.symm ▸ Nat.not_lt.mp hlt)

/-! ## 3. Generic Separation-Logic Decomposition & Post-State Extraction -/

/-- Combined per-slot assertion starring payload (`bytes` or `region`) with its trailing pad. -/
def slotFullPred (s : SolverSlot) (ptr : BitVec 64) : Mem 64 → Prop :=
  s.pred ptr ⋆ region (ptr + BitVec.ofNat 64 s.cap) s.padAfter

/-- Starred separation-logic assertion across all slots (each with its trailing pad) from `ptr`. -/
def slotsFullPred : BitVec 64 → List SolverSlot → (Mem 64 → Prop)
  | _, [] => emp
  | ptr, s :: rest =>
    slotFullPred s ptr ⋆ slotsFullPred (ptr + BitVec.ofNat 64 s.span) rest

/-- Starred separation-logic payload conjunction across a list of `SolverSlot`s at `ptr`
(excluding alignment-pad slack, which is collected in `slotsPadsPred`). -/
@[expose] def slotsPred : BitVec 64 → List SolverSlot → (Mem 64 → Prop)
  | _, [] => emp
  | ptr, s :: rest =>
    s.pred ptr ⋆ slotsPred (ptr + BitVec.ofNat 64 s.span) rest

/-- Starred separation-logic conjunction of all trailing alignment-pad regions. -/
@[expose] def slotsPadsPred : BitVec 64 → List SolverSlot → (Mem 64 → Prop)
  | _, [] => emp
  | ptr, s :: rest =>
    region (ptr + BitVec.ofNat 64 s.cap) s.padAfter ⋆
      slotsPadsPred (ptr + BitVec.ofNat 64 s.span) rest

private theorem empty_At_eq_empty (ptr : BitVec 64) : ([] : List UInt8).At ptr = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  rw [get?_At [] ptr p (Nat.zero_le _), Std.ExtHashMap.getElem?_empty]; rfl

private theorem slotFullPred_of_split (ptr : BitVec 64) {s : SolverSlot}
    {pay pad : List UInt8} (hpay : pay.length = s.cap) (hpad : pad.length = s.padAfter)
    (hfit : s.span ≤ 2 ^ 64) (himm : s.mutable = false → pay = s.init) :
    slotFullPred s ptr ((pay ++ pad).At ptr) := by
  have hsp : (Eq (pay.At ptr) ⋆ Eq (pad.At (ptr + BitVec.ofNat 64 s.cap)))
      ((pay ++ pad).At ptr) := by
    have hEq := eq_append_At ptr pay pad (by rw [hpay, hpad]; exact hfit)
    rw [hpay] at hEq; exact hEq ▸ rfl
  have hpad_reg : (Eq (pay.At ptr) ⋆ region (ptr + BitVec.ofNat 64 s.cap) s.padAfter)
      ((pay ++ pad).At ptr) :=
    sep_mono_r (fun _ h => ⟨pad, hpad, h.symm⟩) hsp
  dsimp only [slotFullPred, SolverSlot.pred]
  cases hm : s.mutable
  · rw [ite_eq_right Bool.false_ne_true, ← himm hm]; exact hpad_reg
  · rw [ite_eq_left rfl]; exact sep_mono (fun _ h => ⟨pay, hpay, h.symm⟩) hpad_reg

private theorem slot_toBytes_sep (ptr : BitVec 64) {s : SolverSlot} (hs : s.Wf)
    (hfit : s.span ≤ 2 ^ 64) : slotFullPred s ptr (s.toBytes.At ptr) :=
  slotFullPred_of_split ptr
    (by rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hs.1])
    List.length_replicate hfit fun hm => by
      rw [hs.2 hm, Nat.sub_self]; exact List.append_nil _

private theorem slotsToBytes_full_sep (ptr : BitVec 64) (xs : List SolverSlot)
    (hall : ∀ s ∈ xs, s.Wf) (hfit : slotsTotalLen xs ≤ 2 ^ 64) :
    slotsFullPred ptr xs ((slotsToBytes xs).At ptr) := by
  induction xs generalizing ptr with
  | nil => dsimp only [slotsFullPred, slotsToBytes]; rw [empty_At_eq_empty, emp_iff]
  | cons s rest ih =>
    change s.span + slotsTotalLen rest ≤ 2 ^ 64 at hfit
    have hs := hall s List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.Wf := fun y hy => hall y (List.mem_cons_of_mem s hy)
    have hslen := SolverSlot.toBytes_length hs
    have hrlen := slotsToBytes_length hrest
    have hEq := eq_append_At ptr s.toBytes (slotsToBytes rest) (by rw [hslen, hrlen]; exact hfit)
    rw [hslen] at hEq
    have hsp : (Eq (s.toBytes.At ptr) ⋆
        Eq ((slotsToBytes rest).At (ptr + BitVec.ofNat 64 s.span)))
        ((slotsToBytes (s :: rest)).At ptr) := hEq ▸ rfl
    exact sep_mono_r (fun _ (h : (slotsToBytes rest).At _ = _) =>
        h ▸ ih (ptr + BitVec.ofNat 64 s.span) hrest (Nat.le_trans (Nat.le_add_left _ _) hfit))
      (sep_mono (fun _ (h : s.toBytes.At ptr = _) =>
        h ▸ slot_toBytes_sep ptr hs (Nat.le_trans (Nat.le_add_right _ _) hfit)) hsp)

private theorem slotsFullPred_eq_pred_sep_pads (ptr : BitVec 64) (xs : List SolverSlot) :
    slotsFullPred ptr xs = (slotsPred ptr xs ⋆ slotsPadsPred ptr xs) := by
  induction xs generalizing ptr with
  | nil => exact (Std.ExtHashMap.sep_emp emp).symm
  | cons s rest ih =>
    dsimp only [slotsFullPred, slotFullPred, slotsPred, slotsPadsPred]
    rw [ih (ptr + BitVec.ofNat 64 s.span), sep_assoc (s.pred ptr),
      ← sep_assoc (region (ptr + BitVec.ofNat 64 s.cap) s.padAfter),
      sep_comm (region (ptr + BitVec.ofNat 64 s.cap) s.padAfter)
        (slotsPred (ptr + BitVec.ofNat 64 s.span) rest),
      sep_assoc (slotsPred (ptr + BitVec.ofNat 64 s.span) rest), ← sep_assoc (s.pred ptr)]

/-- Generic initial-memory separation-logic decomposition: `L.toMem` decomposes into
`(slotsPred L.base L.slots ⋆ slotsPadsPred L.base L.slots)` with zero manual offset proofs. -/
theorem mem_slots {L : SolverByteLayout} (hwf : L.Wf) :
    (slotsPred L.base L.slots ⋆ slotsPadsPred L.base L.slots) L.toMem := by
  rw [← slotsFullPred_eq_pred_sep_pads]
  exact slotsToBytes_full_sep L.base L.slots hwf.1
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwf.2.2))

/-- Computable guard verifying that all immutable slots in `xs` retained their exact initial
bytes inside post-state `s'` starting at `off`. -/
@[expose] def checkImmSlotsAux (s' : WSlab) : Nat → List SolverSlot → Bool
  | _, [] => true
  | off, s :: rest =>
    let okHere :=
      if s.mutable then true
      else decide (WTree.getBytesAux s'.depth s'.tree off s.cap = s.init)
    okHere && checkImmSlotsAux s' (off + s.span) rest

/-- Check that every immutable slot in `L` is preserved in post-state `s'`. -/
@[expose] def checkPostImm (L : SolverByteLayout) (s' : WSlab) : Bool :=
  checkImmSlotsAux s' 0 L.slots

private theorem slice_slotFullPred (s' : WSlab) (ptr : BitVec 64) (off : Nat)
    {s : SolverSlot} (_hs : s.Wf) (hfit : s.span ≤ 2 ^ 64)
    (hok : (if s.mutable then true
      else decide (WTree.getBytesAux s'.depth s'.tree off s.cap = s.init)) = true) :
    slotFullPred s ptr ((WTree.getBytesAux s'.depth s'.tree off s.span).At ptr) := by
  have hcat : WTree.getBytesAux s'.depth s'.tree off s.span =
      WTree.getBytesAux s'.depth s'.tree off s.cap ++
        WTree.getBytesAux s'.depth s'.tree (off + s.cap) s.padAfter :=
    WTree.getBytesAux_add s'.depth s'.tree s.cap s.padAfter off
  rw [hcat]
  exact slotFullPred_of_split ptr (WTree.getBytesAux_length ..) (WTree.getBytesAux_length ..) hfit
    fun hm => by rw [hm, ite_eq_right Bool.false_ne_true] at hok; exact of_decide_eq_true hok

private theorem post_slots_full_aux (s' : WSlab) (ptr : BitVec 64) (off : Nat)
    (xs : List SolverSlot) (hall : ∀ s ∈ xs, s.Wf) (hfit : slotsTotalLen xs ≤ 2 ^ 64)
    (hok : checkImmSlotsAux s' off xs = true) :
    slotsFullPred ptr xs ((WTree.getBytesAux s'.depth s'.tree off (slotsTotalLen xs)).At ptr) := by
  induction xs generalizing ptr off with
  | nil =>
    dsimp only [slotsFullPred, slotsTotalLen, WTree.getBytesAux]
    rw [empty_At_eq_empty, emp_iff]
  | cons s rest ih =>
    change s.span + slotsTotalLen rest ≤ 2 ^ 64 at hfit
    dsimp only [checkImmSlotsAux] at hok
    rcases (Bool.and_eq_true _ _).mp hok with ⟨hok1, hok2⟩
    have hs := hall s List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.Wf := fun y hy => hall y (List.mem_cons_of_mem s hy)
    change slotsFullPred ptr (s :: rest)
      ((WTree.getBytesAux s'.depth s'.tree off (s.span + slotsTotalLen rest)).At ptr)
    rw [WTree.getBytesAux_add s'.depth s'.tree s.span (slotsTotalLen rest) off]
    have hl1 := WTree.getBytesAux_length s'.depth s'.tree s.span off
    have hl2 := WTree.getBytesAux_length s'.depth s'.tree (slotsTotalLen rest) (off + s.span)
    have hEq := eq_append_At ptr (WTree.getBytesAux s'.depth s'.tree off s.span)
      (WTree.getBytesAux s'.depth s'.tree (off + s.span) (slotsTotalLen rest))
      (by rw [hl1, hl2]; exact hfit)
    rw [hl1] at hEq
    have hsp : (Eq ((WTree.getBytesAux s'.depth s'.tree off s.span).At ptr) ⋆
        Eq ((WTree.getBytesAux s'.depth s'.tree (off + s.span) (slotsTotalLen rest)).At
          (ptr + BitVec.ofNat 64 s.span)))
        ((WTree.getBytesAux s'.depth s'.tree off s.span ++
          WTree.getBytesAux s'.depth s'.tree (off + s.span) (slotsTotalLen rest)).At ptr) :=
      hEq ▸ rfl
    exact sep_mono_r (fun _ (h : (WTree.getBytesAux ..).At _ = _) =>
        h ▸ ih (ptr + BitVec.ofNat 64 s.span) (off + s.span) hrest
          (Nat.le_trans (Nat.le_add_left _ _) hfit) hok2)
      (sep_mono (fun _ (h : (WTree.getBytesAux ..).At ptr = _) =>
        h ▸ slice_slotFullPred s' ptr off hs (Nat.le_trans (Nat.le_add_right _ _) hfit) hok1) hsp)

/-- Generic post-state separation-logic reconstruction after `USlabRun`: if `s'.Rel m'` with
matching `(base, len)` and `L.checkPostImm s' = true`, then `m'` decomposes back into
`(slotsPred L.base L.slots ⋆ slotsPadsPred L.base L.slots) m'`. -/
theorem post_slots_of_wslab {L : SolverByteLayout} {s' : WSlab} {m' : Mem 64}
    (hwf : L.Wf) (hrel : s'.Rel m') (hbase : s'.base = L.base.toNat)
    (hlen : s'.len = L.totalLen) (himm : L.checkPostImm s' = true) :
    (slotsPred L.base L.slots ⋆ slotsPadsPred L.base L.slots) m' := by
  have hm_eq : m' = (WTree.getBytesAux s'.depth s'.tree 0 L.totalLen).At L.base := by
    have h := WSlab.mem_eq_of_rel hrel
    rw [hbase, hlen, BitVec.ofNat_toNat] at h
    exact h
  rw [hm_eq, ← slotsFullPred_eq_pred_sep_pads]
  exact post_slots_full_aux s' L.base 0 L.slots hwf.1
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwf.2.2)) himm

/-- Extract the post-state byte slice of slot `i` (`len ≤ s.cap`) directly from `WSlab.Rel`. -/
theorem post_slot_loadBytes {L : SolverByteLayout} {s' : WSlab} {m' : Mem 64}
    (_hwf : L.Wf) (hrel : s'.Rel m') (_hbase : s'.base = L.base.toNat)
    (_hlen : s'.len = L.totalLen) {i len : Nat} {bs : List UInt8}
    (hl : s'.loadBytes (L.slotPtr i) len = some bs) :
    m'.loadBytes (L.slotPtr i) len = some bs :=
  WSlab.loadBytes_eq hrel hl

end SolverByteLayout

/-! ## 4. Pairwise-Disjoint Multi-Slab Memory (`MultiWSlab`) -/

/-- Non-overlapping linear byte intervals `[b1, b1 + l1)` and `[b2, b2 + l2)`. -/
@[expose] def DisjointSlabRange (s1 s2 : WSlab) : Prop :=
  s1.base + s1.len ≤ s2.base ∨ s2.base + s2.len ≤ s1.base

instance : DecidableRel DisjointSlabRange :=
  fun s1 s2 => inferInstanceAs (Decidable (s1.base + s1.len ≤ s2.base ∨ s2.base + s2.len ≤ s1.base))

namespace MultiWSlab

/-- Well-formedness of a `MultiWSlab`: every segment fits strictly below `M64` and within
`8^(depth+1)`, has a well-formed `WTree`, and segments are pairwise disjoint. -/
@[expose] def Wf (ms : MultiWSlab) : Prop :=
  (∀ s ∈ ms.slabs,
    s.base + s.len < M64 ∧ s.len ≤ 8 ^ (s.depth + 1) ∧ WTree.Wf s.depth s.tree) ∧
  ms.slabs.Pairwise DisjointSlabRange

/-- Computable boolean checker for `MultiWSlab.Wf` (`by decide`). -/
@[expose] def checkWf (ms : MultiWSlab) : Bool :=
  ms.slabs.all (fun s =>
    decide (s.base + s.len < M64) && decide (s.len ≤ 8 ^ (s.depth + 1)) &&
    WTree.wfCheck s.depth s.tree) &&
  decide (ms.slabs.Pairwise DisjointSlabRange)

/-- Concrete `Mem 64` of a single `WSlab`. -/
@[expose] def slabToMem (s : WSlab) : Mem 64 :=
  (WTree.getBytesAux s.depth s.tree 0 s.len).At (BitVec.ofNat 64 s.base)
/-- Disjoint union `Mem 64` across all segments of `ms`. -/
def toMemAux : List WSlab → Mem 64
  | [] => ∅
  | s :: rest => (slabToMem s).union (toMemAux rest)
@[expose] def toMem (ms : MultiWSlab) : Mem 64 := toMemAux ms.slabs
/-- Starred separation-logic assertion across all segments in `slabs`. -/
def slabsMemPred : List WSlab → (Mem 64 → Prop)
  | [] => emp
  | s :: rest => Eq (slabToMem s) ⋆ slabsMemPred rest
/-- Exact `Mem 64` relation for `MultiWSlab`: `ms.Wf` and `slabsMemPred ms.slabs m`. -/
@[expose] def Rel (ms : MultiWSlab) (m : Mem 64) : Prop := ms.Wf ∧ slabsMemPred ms.slabs m
/-- Read `n` bytes at virtual address `a` from whichever segment of `ms` contains `[a, a+n)`. -/
@[expose] def loadBytes (ms : MultiWSlab) (a : BitVec 64) (n : Nat) : Option (List UInt8) :=
  ms.slabs.findSome? fun s => s.loadBytes a n

theorem wslab_rel_slabToMem {s : WSlab}
    (hfit : s.base + s.len < M64) (hd : s.len ≤ 8 ^ (s.depth + 1))
    (ht : WTree.Wf s.depth s.tree) :
    s.Rel (slabToMem s) := by
  have hb : s.base < M64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit
  have hl64 : s.len ≤ M64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  let bs := WTree.getBytesAux s.depth s.tree 0 s.len
  have hbs_len : bs.length = s.len := WTree.getBytesAux_length s.depth s.tree s.len 0
  refine ⟨hb, hd, hl64, ht, fun p => ?_⟩
  dsimp only [slabToMem]
  rw [get?_At bs (BitVec.ofNat 64 s.base) p (hbs_len.symm ▸ M64_eq ▸ hl64)]
  by_cases hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len
  · rw [ite_eq_left hlt, List.getElem?_eq_getElem (hbs_len.symm ▸ hlt)]
    simp only [bs, WTree.getBytesAux_eq_map, List.getElem_map, List.getElem_range, Nat.zero_add]
  · rw [ite_eq_right hlt]
    exact List.getElem?_eq_none (hbs_len.symm ▸ Nat.not_lt.mp hlt)

private theorem slabToMem_get?_some_range {s : WSlab} (hfit : s.base + s.len < M64)
    {p : BitVec 64} {v : UInt8} (h : (slabToMem s)[p]? = some v) :
    s.base ≤ p.toNat ∧ p.toNat < s.base + s.len := by
  dsimp only [slabToMem] at h
  let bs := WTree.getBytesAux s.depth s.tree 0 s.len
  have hbs_len : bs.length = s.len := WTree.getBytesAux_length s.depth s.tree s.len 0
  have hb_lt : s.base < 2 ^ 64 := M64_eq ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit
  have hl_le : s.len ≤ 2 ^ 64 :=
    M64_eq ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  rw [get?_At bs (BitVec.ofNat 64 s.base) p (hbs_len.symm ▸ hl_le)] at h
  have hbase_toNat : (BitVec.ofNat 64 s.base).toNat = s.base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
  by_cases hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len
  · rw [BitVec.toNat_sub, hbase_toNat] at hlt
    rw [M64_eq] at hfit
    by_cases hge : s.base ≤ p.toNat
    · have hmod : (2 ^ 64 - s.base + p.toNat) % 2 ^ 64 = p.toNat - s.base := by
        have h1 : 2 ^ 64 - s.base + p.toNat = 2 ^ 64 + (p.toNat - s.base) := by
          rw [← Nat.sub_add_comm (Nat.le_of_lt hb_lt), Nat.add_sub_assoc hge]
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt)]
      rw [hmod] at hlt
      exact ⟨hge, Nat.add_sub_of_le hge ▸ Nat.add_lt_add_left hlt s.base⟩
    · have hlt_pb : p.toNat < s.base := Nat.lt_of_not_ge hge
      have hmod_lt : 2 ^ 64 - s.base + p.toNat < 2 ^ 64 :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlt_pb _) (Nat.sub_add_cancel (Nat.le_of_lt hb_lt))
      rw [Nat.mod_eq_of_lt hmod_lt] at hlt
      have hge_len : s.len ≤ 2 ^ 64 - s.base + p.toNat :=
        Nat.le_trans (Nat.le_sub_of_add_le' (Nat.le_of_lt hfit)) (Nat.le_add_right _ _)
      exact absurd (Nat.lt_of_le_of_lt hge_len hlt) (Nat.lt_irrefl _)
  · rw [List.getElem?_eq_none (hbs_len.symm ▸ Nat.not_lt.mp hlt)] at h; cases h

private theorem toMemAux_get?_some_mem {xs : List WSlab} {p : BitVec 64} {v : UInt8}
    (h : (toMemAux xs)[p]? = some v) : ∃ s ∈ xs, ∃ w, (slabToMem s)[p]? = some w := by
  induction xs generalizing v with
  | nil => rw [toMemAux, Std.ExtHashMap.getElem?_empty] at h; cases h
  | cons s rest ih =>
    dsimp only [toMemAux] at h
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at h
    cases hr : (toMemAux rest)[p]? with
    | some w =>
      obtain ⟨s', hm, w', hw'⟩ := ih hr
      exact ⟨s', List.mem_cons_of_mem s hm, w', hw'⟩
    | none =>
      rw [hr, Option.none_or] at h
      exact ⟨s, List.mem_cons_self, v, h⟩

private theorem toMemAux_slabsMemPred {xs : List WSlab}
    (hall : ∀ s ∈ xs, s.base + s.len < M64 ∧ s.len ≤ 8 ^ (s.depth + 1) ∧ WTree.Wf s.depth s.tree)
    (hpw : xs.Pairwise DisjointSlabRange) :
    slabsMemPred xs (toMemAux xs) := by
  induction xs with
  | nil => dsimp only [slabsMemPred, toMemAux]; rw [emp_iff]
  | cons s rest ih =>
    rw [List.pairwise_cons] at hpw
    dsimp only [slabsMemPred, toMemAux]
    rw [sep_iff]
    have hs_fit := (hall s List.mem_cons_self).1
    have hrest_all : ∀ y ∈ rest, y.base + y.len < M64 ∧ y.len ≤ 8 ^ (y.depth + 1) ∧
        WTree.Wf y.depth y.tree := fun y hy => hall y (List.mem_cons_of_mem s hy)
    have hinter : (slabToMem s).inter (toMemAux rest) = ∅ := by
      apply Std.ExtHashMap.ext_getElem?; intro p
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
      by_cases hp2 : p ∈ toMemAux rest
      · rw [ite_eq_left hp2]
        cases h1 : (slabToMem s)[p]? with
        | none => rfl
        | some _ =>
          exfalso
          obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp2)
          obtain ⟨hb1, hlt1⟩ := slabToMem_get?_some_range hs_fit h1
          obtain ⟨s', hs'_mem, _, hw⟩ := toMemAux_get?_some_mem h2
          obtain ⟨hb2, hlt2⟩ := slabToMem_get?_some_range (hrest_all s' hs'_mem).1 hw
          rcases hpw.1 s' hs'_mem with h12 | h21
          · exact absurd (Nat.lt_of_lt_of_le hlt1 (Nat.le_trans h12 hb2)) (Nat.lt_irrefl _)
          · exact absurd (Nat.lt_of_lt_of_le hlt2 (Nat.le_trans h21 hb1)) (Nat.lt_irrefl _)
      · rw [ite_eq_right hp2]
    exact ⟨slabToMem s, toMemAux rest, rfl, hinter, rfl, ih hrest_all hpw.2⟩

/-- Every well-formed `MultiWSlab` relates cleanly to its disjoint-union `Mem 64`. -/
theorem toMem_rel {ms : MultiWSlab} (hwf : ms.Wf) :
    ms.Rel ms.toMem :=
  ⟨hwf, toMemAux_slabsMemPred hwf.1 hwf.2⟩

private theorem mapM_id_some_getElem? (xs : List (Option UInt8)) (bs : List UInt8)
    (hmap : xs.mapM id = some bs) (i : Nat) (hi : i < xs.length) :
    ∃ b, xs[i]? = some (some b) := by
  induction xs generalizing bs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x rest ih =>
    cases x with
    | none => simp only [List.mapM_cons, id_eq] at hmap; cases hmap
    | some b0 =>
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind] at hmap
      cases hm' : rest.mapM id with
      | none => rw [hm'] at hmap; cases hmap
      | some bs' =>
        cases i with
        | zero => exact ⟨b0, rfl⟩
        | succ j => exact ih bs' hm' j (Nat.lt_of_succ_lt_succ hi)

private theorem inter_empty_none_right {m1 m2 : Mem 64} (hinter : m1.inter m2 = ∅)
    {k : BitVec 64} {v : UInt8} (h1 : m1[k]? = some v) : m2[k]? = none := by
  cases h2 : m2[k]? with
  | none => rfl
  | some _ =>
    exfalso
    have hk2 : k ∈ m2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl)
    have hi := congrArg (·[k]?) hinter
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_inter, ite_eq_left hk2, h1,
      Std.ExtHashMap.getElem?_empty] at hi
    cases hi

private theorem loadBytes_mem_of_sep {m1 m2 m : Mem 64}
    (hunion : m1.union m2 = m) (hinter : m1.inter m2 = ∅)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (hl : m1.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  subst hunion
  rw [mem_loadBytes_def] at hl ⊢
  have hcongr : ((List.range n).map fun i => (m1.union m2).get? (a + BitVec.ofNat 64 i)) =
      ((List.range n).map fun i => m1.get? (a + BitVec.ofNat 64 i)) := by
    apply List.map_congr_left; intro i hi
    have hi_lt : i < n := List.mem_range.mp hi
    have hi' : i < ((List.range n).map fun j => m1.get? (a + BitVec.ofNat 64 j)).length := by
      rw [List.length_map, List.length_range]; exact hi_lt
    obtain ⟨b, hb⟩ := mapM_id_some_getElem? _ _ hl i hi'
    rw [List.getElem?_map, List.getElem?_range hi_lt, Option.map_some, Option.some.injEq] at hb
    rw [Std.ExtHashMap.get?_eq_getElem?] at hb ⊢
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, inter_empty_none_right hinter hb,
      Option.none_or, Std.ExtHashMap.get?_eq_getElem?]
  rwa [hcongr]

private theorem loadBytes_mem_of_sep_right {m1 m2 m : Mem 64}
    (hunion : m1.union m2 = m) (hinter : m1.inter m2 = ∅)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (hl : m2.loadBytes a n = some bs) :
    m.loadBytes a n = some bs := by
  have hunion' : m2.union m1 = m := by
    subst hunion
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union]
    cases h1 : m1[k]? with
    | none => rw [Option.none_or, Option.or_none]
    | some _ => rw [inter_empty_none_right hinter h1]; rfl
  have hinter' : m2.inter m1 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
    by_cases hk1 : k ∈ m1
    · rw [ite_eq_left hk1]
      obtain ⟨_, hv1⟩ := Option.isSome_iff_exists.mp
        (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk1)
      exact inter_empty_none_right hinter hv1
    · rw [ite_eq_right hk1]
  exact loadBytes_mem_of_sep hunion' hinter' hl

private theorem findSome_loadBytes_eq {xs : List WSlab} {m : Mem 64}
    (hall : ∀ s ∈ xs, s.base + s.len < M64 ∧ s.len ≤ 8 ^ (s.depth + 1) ∧ WTree.Wf s.depth s.tree)
    (hsep : slabsMemPred xs m) {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : (xs.findSome? fun s => s.loadBytes a n) = some bs) :
    m.loadBytes a n = some bs := by
  induction xs generalizing m with
  | nil => cases h
  | cons s rest ih =>
    dsimp only [slabsMemPred] at hsep
    rcases sep_iff.mp hsep with ⟨m1, m2, hunion, hinter, hm1, hrest_sep⟩
    have hm1' : m1 = slabToMem s := hm1.symm
    subst hm1'
    dsimp only [List.findSome?] at h
    have hs := hall s List.mem_cons_self
    cases hl1 : s.loadBytes a n with
    | some bs1 =>
      rw [hl1] at h; cases h
      exact loadBytes_mem_of_sep hunion hinter
        (WSlab.loadBytes_eq (wslab_rel_slabToMem hs.1 hs.2.1 hs.2.2) hl1)
    | none =>
      rw [hl1] at h
      exact loadBytes_mem_of_sep_right hunion hinter
        (ih (fun y hy => hall y (List.mem_cons_of_mem s hy)) hrest_sep h)

/-- Soundness of `MultiWSlab.loadBytes` against `Mem.loadBytes` for any `ms.Rel m`. -/
theorem loadBytes_eq {ms : MultiWSlab} {m : Mem 64} (hrel : ms.Rel m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : ms.loadBytes a n = some bs) :
    m.loadBytes a n = some bs :=
  findSome_loadBytes_eq hrel.1.1 hrel.2 hl

theorem wf_of_checkWf {ms : MultiWSlab} (h : ms.checkWf = true) : ms.Wf := by
  unfold checkWf at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun s hs => ?_, h.2⟩
  obtain ⟨⟨hfit, hd⟩, htw⟩ := h.1 s hs
  exact ⟨hfit, hd, WTree.wf_of_wfCheck htw⟩

/-- Build a `MultiWSlab` directly from a list of parameterized `SolverByteLayout`s. -/
@[expose] def ofLayouts (ls : List SolverByteLayout) : MultiWSlab :=
  { slabs := ls.map SolverByteLayout.toSlab }

/-- Update concurrent solver segment `idx` inside `ms` to post-state `s'`. -/
@[expose] def setSlab (ms : MultiWSlab) (idx : Nat) (s' : WSlab) : MultiWSlab :=
  { slabs := ms.slabs.set idx s' }

private theorem pairwise_set_same_range (xs : List WSlab) (idx : Nat) (s s' : WSlab)
    (hget : xs[idx]? = some s) (hb : s'.base = s.base) (hl : s'.len = s.len)
    (hpw : xs.Pairwise DisjointSlabRange) :
    (xs.set idx s').Pairwise DisjointSlabRange := by
  induction xs generalizing idx with
  | nil => cases hget
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases hget
      rw [List.set_cons_zero, List.pairwise_cons]
      rw [List.pairwise_cons] at hpw
      refine ⟨fun y hy => ?_, hpw.2⟩
      rcases hpw.1 y hy with h1 | h2
      · exact Or.inl (by dsimp only [DisjointSlabRange] at *; rw [hb, hl]; exact h1)
      · exact Or.inr (by rw [hb]; exact h2)
    | succ idx' =>
      rw [List.getElem?_cons_succ] at hget
      rw [List.set_cons_succ, List.pairwise_cons]
      rw [List.pairwise_cons] at hpw
      refine ⟨fun y hy => ?_, ih idx' hget hpw.2⟩
      rcases List.mem_or_eq_of_mem_set hy with hy_orig | rfl
      · exact hpw.1 y hy_orig
      · rcases hpw.1 s (List.mem_of_getElem? hget) with h1 | h2
        · exact Or.inl (by rw [hb]; exact h1)
        · exact Or.inr (by rw [hb, hl]; exact h2)

/-- Concurrent multi-solver segment update: replacing segment `idx` (`s ↦ s'`) with identical
`(base, len)` and valid `WTree` preserves `MultiWSlab.Wf` and `MultiWSlab.Rel` across all
disjoint solver workspaces. -/
theorem setSlab_rel {ms : MultiWSlab} (hwf : ms.Wf) {idx : Nat} {s s' : WSlab}
    (hget : ms.slabs[idx]? = some s)
    (hbase : s'.base = s.base) (hlen : s'.len = s.len)
    (hd' : s'.len ≤ 8 ^ (s'.depth + 1)) (ht' : WTree.Wf s'.depth s'.tree) :
    (ms.setSlab idx s').Rel (ms.setSlab idx s').toMem := by
  have hs_fit := (hwf.1 s (List.mem_of_getElem? hget)).1
  have hwf' : (ms.setSlab idx s').Wf := by
    refine ⟨fun y hy => ?_, pairwise_set_same_range ms.slabs idx s s' hget hbase hlen hwf.2⟩
    rcases List.mem_or_eq_of_mem_set hy with hy_orig | rfl
    · exact hwf.1 y hy_orig
    · exact ⟨by rw [hbase, hlen]; exact hs_fit, hd', ht'⟩
  exact toMem_rel hwf'

end MultiWSlab

/-! ## 5. Symbol-Keyed `UTbl` Lookup & `USlabRun.of_sym` -/

/-- Find the first signature entry with symbol name `sym`, returning `(fnId, as, bs)`. -/
@[expose] def findSigByName (sym : Sym) : List SigEntry → Nat → Option (Nat × List Ty × List Ty)
  | [], _ => none
  | e :: rest, idx =>
    if e.1 == sym then some (idx, e.2.1, e.2.2)
    else findSigByName sym rest (idx + 1)

theorem findSigByName_getElem? {sym : Sym} {sigs : List SigEntry} {idx fnId : Nat}
    {as bs : List Ty} (h : findSigByName sym sigs idx = some (fnId, as, bs)) :
    idx ≤ fnId ∧ sigs[fnId - idx]? = some (sym, as, bs) := by
  induction sigs generalizing idx with
  | nil => cases h
  | cons e rest ih =>
    rcases e with ⟨f, as0, bs0⟩
    dsimp only [findSigByName] at h
    by_cases heq : f = sym
    · subst heq
      rw [beq_self_eq_true, ite_eq_left rfl] at h
      rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
    · rw [beq_false_of_ne heq, ite_eq_right Bool.false_ne_true] at h
      obtain ⟨hle, hget⟩ := ih h
      refine ⟨Nat.le_of_succ_le hle, ?_⟩
      have hsub : fnId - idx = (fnId - (idx + 1)) + 1 := by
        rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hle)]
      rw [hsub, List.getElem?_cons_succ]
      exact hget

/-- Symbol-keyed constructor for `USlabRun`: resolves `(fnId, as, bs)` from `f : Sym` via
`findSigByName` so multi-solver callers remain invariant under upstream C0 function insertions. -/
theorem USlabRun.of_sym {M : Module} {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {cache : List UCallMemo}
    (hcache : ∀ e ∈ cache, ∀ g as bs, sigs[e.fnId]? = some (g, as, bs) →
      USlabRun M g as bs e.args e.memIn e.rets e.memOut)
    {fuel fnId : Nat} {f : Sym} {as bs : List Ty} {uf : UFlat}
    {xs rets : List Nat} {s s' : WSlab}
    (hname : findSigByName f sigs 0 = some (fnId, as, bs))
    (hl : UTbl.get tblD utbl fnId = some uf)
    (hrun : interpUMemo tblD utbl cache fuel [] (pushListRev xs []) uf s = some (rets, s')) :
    USlabRun M f as bs xs s rets s' := by
  obtain ⟨_, hsig⟩ := findSigByName_getElem? hname
  rw [Nat.sub_zero] at hsig
  exact USlabRun.of_interpUMemo htbl hcache hsig hl hrun

end
end LeanQbe.T.NvKit
