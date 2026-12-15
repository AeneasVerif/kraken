/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Containers.Src.Arena
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `Arena` Specifications & LIFO Mark/Reset Model (`Std/Containers/Spec/Arena.lean`)

Pure mathematical model, separation-logic predicates (`Arena.At`, `AfterMarkMem`), LIFO
mark/reset structural lemmas, and `XFree` (`XPost := fun _ _ _ _ => False`) contracts for all
`5` Extended C0 functions in `c0_arena_fns`:
- `c0_arena_init`, `c0_arena_alloc`, `c0_arena_mark`, `c0_arena_reset`, `c0_arena_free`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Std.Containers.Spec.Arena

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.Arena

public section

c0_header_record_bytes! [C0Arena, C0ArenaChunk] "c0_std_arena.h"

end

@[expose] public section

/-! ## 1. Constants & Alignment Arithmetic -/

def arenaDefaultCap : Nat := 4096
def arenaMinCap : Nat := 64
def arenaMaxAlloc : Nat := 0xFFFFFFFFFFFFFFC0
def arenaChunkHdrBytes : Nat := 32
def arenaHdrBytes : Nat := 16

/-- Clamped 16B-aligned chunk capacity computed by `c0_arena_init`. -/
def arenaClampCap (req : BitVec 64) : BitVec 64 :=
  let d0 := if req < 64#64 then 4096#64 else req
  let d1 := if 0xFFFFFFFFFFFFFFC0#64 < d0 then 0xFFFFFFFFFFFFFFC0#64 else d0
  (d1 + 15#64) &&& (~~~ 15#64)

/-- Aligned allocation size `asz` computed by `c0_arena_alloc` for `sz <= arenaMaxAlloc`. -/
def arenaAlignUp (sz : BitVec 64) : BitVec 64 :=
  if sz = 0#64 then 16#64 else (sz + 15#64) &&& (~~~ 15#64)

/-- Valid clamped default chunk capacity invariant. -/
def dcapWf (dcap : BitVec 64) : Prop :=
  arenaMinCap ≤ dcap.toNat ∧ dcap.toNat ≤ arenaMaxAlloc ∧ dcap.toNat % 16 = 0

/-! ## 2. Chunk Model, `AllocMap` Tracking & Spatial Predicates -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- Ghost metadata for one `C0Alloc`-backed `C0ArenaChunk`. -/
structure ArenaChunk where
  ptr      : BitVec 64
  used     : Nat
  cap      : Nat
  allocCap : Nat
  pad      : BitVec 64 := 0#64
end

/-- Well-formedness of one chunk backed by `c0_malloc(h, 32 + cap)`. -/
def ArenaChunk.Wf (c : ArenaChunk) : Prop :=
  c.ptr ≠ 0#64 ∧
  c.ptr.toNat % 16 = 0 ∧
  32 + c.cap ≤ c.allocCap ∧
  c.used ≤ c.cap ∧
  c.used % 16 = 0 ∧
  c.cap % 16 = 0 ∧
  c.allocCap % 16 = 0 ∧
  c.ptr.toNat + c.allocCap < 2 ^ 64

/-- Linked-list head address for a list of chunks (`0#64` when empty). -/
def chunkHeadPtr : List ArenaChunk → BitVec 64
  | [] => 0#64
  | c :: _ => c.ptr

/-- Header record + unused free tail owned by `Arena` for chunk `c`. -/
def chunkOwnMem (nxt : BitVec 64) (c : ArenaChunk) : Mem 64 → Prop :=
  bytes c.ptr
    ({ next := nxt
       used := BitVec.ofNat 64 c.used
       cap := BitVec.ofNat 64 c.cap
       _pad := c.pad } : C0ArenaChunk).toBytes ⋆
  region (c.ptr + BitVec.ofNat 64 (32 + c.used)) (c.allocCap - 32 - c.used)

/-- Iterated chunk ownership from head to oldest tail chunk. -/
def chunksOwnMem : List ArenaChunk → Mem 64 → Prop
  | [] => emp
  | c :: rest => chunkOwnMem (chunkHeadPtr rest) c ⋆ chunksOwnMem rest

/-- Spatial representation of `C0Arena` at `a` plus all chunk headers & unused tails. -/
def Arena.At (a : BitVec 64) (chunks : List ArenaChunk) (dcap : BitVec 64) : Mem 64 → Prop :=
  bytes a ({ head := chunkHeadPtr chunks, chunk_cap := dcap } : C0Arena).toBytes ⋆
    chunksOwnMem chunks

/-- All chunk blocks sit disjointly in `live` and satisfy `ArenaChunk.Wf`. -/
def Arena.LiveWf (chunks : List ArenaChunk) (live : AllocMap) : Prop :=
  (∀ c ∈ chunks, c.Wf ∧ live c.ptr = some c.allocCap) ∧
  (chunks.map ArenaChunk.ptr).Nodup

/-- Combined well-formedness invariant for an arena with default capacity `dcap`. -/
def Arena.Wf (chunks : List ArenaChunk) (dcap : BitVec 64) (live : AllocMap) : Prop :=
  dcapWf dcap ∧ Arena.LiveWf chunks live

/-- Remove a prefix of popped chunks from `live`. -/
def eraseChunks (live : AllocMap) : List ArenaChunk → AllocMap
  | [] => live
  | c :: rest => eraseChunks (live.erase c.ptr) rest

/-- Head chunk can service `asz` bytes directly without allocating a new chunk. -/
def Arena.CanBump (chunks : List ArenaChunk) (asz : Nat) : Prop :=
  ∃ c rest, chunks = c :: rest ∧ asz ≤ c.cap - c.used

/-- Result chunk list on fast-path bump allocation. -/
def arenaBumpHead (chunks : List ArenaChunk) (asz : Nat) : List ArenaChunk :=
  List.casesOn chunks [] fun c rest => { c with used := c.used + asz } :: rest

/-! ## 3. LIFO Mark / Reset Predicates -/

/-- Valid LIFO checkpoint `(mc, mu)` relative to `chunks`. -/
def MarkValid (chunks : List ArenaChunk) (mc mu : BitVec 64) : Prop :=
  (mc = 0#64 ∧ mu = 0#64) ∨
  (∃ pre c suf, chunks = pre ++ c :: suf ∧ c.ptr = mc ∧ mu.toNat ≤ c.used ∧ mu.toNat % 16 = 0)

/-- Prefix of chunks strictly above `mc` (all chunks freed on rewind to `mc`). -/
def takeUntilMark (mc : BitVec 64) : List ArenaChunk → List ArenaChunk
  | [] => []
  | c :: rest => if c.ptr = mc then [] else c :: takeUntilMark mc rest

/-- Suffix starting at `mc` (`[]` when `mc = 0#64` on a non-zero-ptr list). -/
def dropUntilMark (mc : BitVec 64) : List ArenaChunk → List ArenaChunk
  | [] => []
  | c :: rest => if c.ptr = mc then c :: rest else dropUntilMark mc rest

/-- Payload slice `[32 + markUsed, 32 + c.used)` allocated inside chunk `c` since `mark`. -/
def chunkUsedTail (c : ArenaChunk) (markUsed : Nat) : Mem 64 → Prop :=
  region (c.ptr + BitVec.ofNat 64 (32 + markUsed)) (c.used - markUsed)

/-- Full used payload slices `[32, 32 + c.used)` across a list of chunks. -/
def chunksFullUsed : List ArenaChunk → Mem 64 → Prop
  | [] => emp
  | c :: rest => region (c.ptr + 32#64) c.used ⋆ chunksFullUsed rest

/-- Exact union of all payload regions allocated after LIFO mark `(mc, mu)`. -/
def AfterMarkMem (chunks : List ArenaChunk) (mc mu : BitVec 64) : Mem 64 → Prop :=
  List.casesOn (dropUntilMark mc chunks) (chunksFullUsed chunks) fun c _ =>
    chunksFullUsed (takeUntilMark mc chunks) ⋆ chunkUsedTail c mu.toNat

/-- Resulting chunk list after `c0_arena_reset(..., mc, mu)`. -/
def resetChunks (chunks : List ArenaChunk) (mc mu : BitVec 64) : List ArenaChunk :=
  match dropUntilMark mc chunks with
  | [] => []
  | c :: suf => { c with used := mu.toNat } :: suf

/-! ## 4. Function Specifications (`XPost := fun _ _ _ _ => False`) -/

/-- `c0_arena_init(a, chunk_cap) -> ()`. -/
def c0ArenaInitSpec : Spec [i64, i64] [] :=
  fun (a, req, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region a arenaHdrBytes ⋆ R) m ∧
      ∀ m', (Arena.At a [] (arenaClampCap req) ⋆ R) m' → Q () m'

/-- `c0_arena_alloc(h, a, sz) -> p`. -/
def c0ArenaAllocSpec : Spec [i64, i64, i64] [i64] :=
  fun (h, a, sz, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (chunks : List ArenaChunk) (dcap : BitVec 64) (R : Mem 64 → Prop),
      Arena.Wf chunks dcap live ∧
      (AllocHeapInv h poolBase poolCap live ⋆ Arena.At a chunks dcap ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          (arenaMaxAlloc < sz.toNat ∨
           (sz.toNat ≤ arenaMaxAlloc ∧
            ¬ Arena.CanBump chunks (arenaAlignUp sz).toNat ∧
            32 + max dcap.toNat (arenaAlignUp sz).toNat < 2 ^ 64 ∧
            MayOom h poolBase poolCap live (32 + max dcap.toNat (arenaAlignUp sz).toNat))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ Arena.At a chunks dcap ⋆ R) m') ∨
         (sz.toNat ≤ arenaMaxAlloc ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
          sz.toNat ≤ (arenaAlignUp sz).toNat ∧
          (∃ (chunks' : List ArenaChunk) (live' : AllocMap),
            Arena.Wf chunks' dcap live' ∧
            ((chunks' = arenaBumpHead chunks (arenaAlignUp sz).toNat ∧ live' = live ∧
              ∃ c rest, chunks = c :: rest ∧
                (arenaAlignUp sz).toNat ≤ c.cap - c.used ∧
                p = c.ptr + BitVec.ofNat 64 (32 + c.used)) ∨
             (∃ blk allocCap,
                let ccap := max dcap.toNat (arenaAlignUp sz).toNat
                live blk = none ∧
                live' = live.insert blk allocCap ∧
                p = blk + 32#64 ∧
                chunks' =
                  { ptr := blk, used := (arenaAlignUp sz).toNat, cap := ccap,
                    allocCap := allocCap, pad := 0#64 } :: chunks)) ∧
            (∀ q, (∀ blk ∈ chunks'.map ArenaChunk.ptr, q ≠ blk) → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              Arena.At a chunks' dcap ⋆
              region p (arenaAlignUp sz).toNat ⋆ R) m'))) →
        Q (p, ()) m'

/-- `c0_arena_mark(a) -> (mc, mu)`. -/
def c0ArenaMarkSpec : Spec [i64] [i64, i64] :=
  fun (a, ()) m Q _ =>
    ∃ (chunks : List ArenaChunk) (dcap : BitVec 64) (live : AllocMap) (R : Mem 64 → Prop),
      Arena.Wf chunks dcap live ∧
      (Arena.At a chunks dcap ⋆ R) m ∧
      ∀ mc mu,
        MarkValid chunks mc mu →
        AfterMarkMem chunks mc mu = emp →
        resetChunks chunks mc mu = chunks →
        takeUntilMark mc chunks = [] →
        (mc = match chunks with | [] => 0#64 | c :: _ => c.ptr) →
        (mu = match chunks with | [] => 0#64 | c :: _ => BitVec.ofNat 64 c.used) →
        (Arena.At a chunks dcap ⋆ R) m →
        Q (mc, mu, ()) m

/-- `c0_arena_reset(h, a, mark_chunk, mark_used) -> ()`. -/
def c0ArenaResetSpec : Spec [i64, i64, i64, i64] [] :=
  fun (h, a, mc, mu, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (chunks : List ArenaChunk) (dcap : BitVec 64) (R : Mem 64 → Prop),
      Arena.Wf chunks dcap live ∧
      MarkValid chunks mc mu ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        Arena.At a chunks dcap ⋆
        AfterMarkMem chunks mc mu ⋆ R) m ∧
      ∀ m',
        let popped := takeUntilMark mc chunks
        let chunks' := resetChunks chunks mc mu
        let live' := eraseChunks live popped
        (Arena.Wf chunks' dcap live' ∧
         (∀ q, (∀ c ∈ popped, q ≠ c.ptr) → live' q = live q) ∧
         (AllocHeapInv h poolBase poolCap live' ⋆ Arena.At a chunks' dcap ⋆ R) m') →
        Q () m'

/-- `c0_arena_free(h, a) -> ()`. -/
def c0ArenaFreeSpec : Spec [i64, i64] [] :=
  fun (h, a, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (chunks : List ArenaChunk) (dcap : BitVec 64) (R : Mem 64 → Prop),
      Arena.Wf chunks dcap live ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        Arena.At a chunks dcap ⋆
        AfterMarkMem chunks 0#64 0#64 ⋆ R) m ∧
      ∀ m',
        let live' := eraseChunks live chunks
        ((∀ q, (∀ c ∈ chunks, q ≠ c.ptr) → live' q = live q) ∧
         (AllocHeapInv h poolBase poolCap live' ⋆ Arena.At a [] dcap ⋆ R) m') →
        Q () m'

/-! ## 5. Specification Table -/

def e_c0_arena_init : SpecEntry :=
  { name := "c0_arena_init", as := [i64, i64], rs := [], spec := c0ArenaInitSpec }
def e_c0_arena_alloc : SpecEntry :=
  { name := "c0_arena_alloc", as := [i64, i64, i64], rs := [i64], spec := c0ArenaAllocSpec }
def e_c0_arena_mark : SpecEntry :=
  { name := "c0_arena_mark", as := [i64], rs := [i64, i64], spec := c0ArenaMarkSpec }
def e_c0_arena_reset : SpecEntry :=
  { name := "c0_arena_reset", as := [i64, i64, i64, i64], rs := [], spec := c0ArenaResetSpec }
def e_c0_arena_free : SpecEntry :=
  { name := "c0_arena_free", as := [i64, i64], rs := [], spec := c0ArenaFreeSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_arena_fns` (`5` functions). -/
def specs : List SpecEntry :=
  [e_c0_arena_init, e_c0_arena_alloc, e_c0_arena_mark, e_c0_arena_reset, e_c0_arena_free]

end

/-! ## 6. Non-Exposed Instances & Pure Lemmas -/

public section

instance : Inhabited ArenaChunk := ⟨⟨0#64, 0, 0, 0, 0#64⟩⟩

@[inline] private def decEqStep {α β : Type _} [DecidableEq β] (f : α → β) (a b : α)
    (k : f a = f b → Decidable (a = b)) : Decidable (a = b) :=
  if h : f a = f b then k h else isFalse fun e => h (congrArg f e)

def decEqArenaChunk : DecidableEq ArenaChunk := fun a b =>
  decEqStep ArenaChunk.ptr a b fun h1 => decEqStep ArenaChunk.used a b fun h2 =>
  decEqStep ArenaChunk.cap a b fun h3 => decEqStep ArenaChunk.allocCap a b fun h4 =>
  decEqStep ArenaChunk.pad a b fun h5 =>
    isTrue (by cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; rfl)
instance : DecidableEq ArenaChunk := decEqArenaChunk

theorem c0ArenaInitSpec_xfree : Spec.XFree c0ArenaInitSpec := fun _ _ _ _ _ h => h
theorem c0ArenaAllocSpec_xfree : Spec.XFree c0ArenaAllocSpec := fun _ _ _ _ _ h => h
theorem c0ArenaMarkSpec_xfree : Spec.XFree c0ArenaMarkSpec := fun _ _ _ _ _ h => h
theorem c0ArenaResetSpec_xfree : Spec.XFree c0ArenaResetSpec := fun _ _ _ _ _ h => h
theorem c0ArenaFreeSpec_xfree : Spec.XFree c0ArenaFreeSpec := fun _ _ _ _ _ h => h

theorem has_c0_arena_init {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_arena_init" c0ArenaInitSpec :=
  h.has (e := e_c0_arena_init) (List.mem_of_getElem? (i := 0) rfl) c0ArenaInitSpec_xfree
theorem has_c0_arena_alloc {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_arena_alloc" c0ArenaAllocSpec :=
  h.has (e := e_c0_arena_alloc) (List.mem_of_getElem? (i := 1) rfl) c0ArenaAllocSpec_xfree
theorem has_c0_arena_mark {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_arena_mark" c0ArenaMarkSpec :=
  h.has (e := e_c0_arena_mark) (List.mem_of_getElem? (i := 2) rfl) c0ArenaMarkSpec_xfree
theorem has_c0_arena_reset {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_arena_reset" c0ArenaResetSpec :=
  h.has (e := e_c0_arena_reset) (List.mem_of_getElem? (i := 3) rfl) c0ArenaResetSpec_xfree
theorem has_c0_arena_free {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_arena_free" c0ArenaFreeSpec :=
  h.has (e := e_c0_arena_free) (List.mem_of_getElem? (i := 4) rfl) c0ArenaFreeSpec_xfree

theorem align16_toNat (x : BitVec 64) (hx : x.toNat + 15 < 2 ^ 64) :
    ((x + 15#64) &&& (~~~ 15#64)).toNat = x.toNat + 15 - (x.toNat + 15) % 16 := by
  have h15 : (15#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := rfl
  rw [h15, LeanQbe.T.FC.Wnf.toNat_and_not_two_pow_sub_one, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (x.toNat + 15) % 2 ^ 64 - (x.toNat + 15) % 2 ^ 64 % 16 = _
  rw [Nat.mod_eq_of_lt hx]

private theorem align16_nat_props {x : Nat} (hle : x ≤ arenaMaxAlloc) :
    let a := x + 15 - (x + 15) % 16
    x + 15 < 2 ^ 64 ∧ x ≤ a ∧ a ≤ arenaMaxAlloc ∧ a % 16 = 0 := by
  have hlt64 : x + 15 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 15) (Nat.le_of_ble_eq_true rfl)
  have hmul : x + 15 - (x + 15) % 16 = 16 * ((x + 15) / 16) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod (x + 15) 16).symm
  have hmod : (x + 15 - (x + 15) % 16) % 16 = 0 := by
    rw [hmul, Nat.mul_mod_right]
  have hge : x ≤ x + 15 - (x + 15) % 16 := by
    have hr : (x + 15) % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.le_of_ble_eq_true rfl))
    rw [Nat.add_sub_assoc hr]
    exact Nat.le_add_right x _
  have hmax : x + 15 - (x + 15) % 16 ≤ arenaMaxAlloc := by
    rw [hmul]
    have hdiv : (x + 15) / 16 ≤ (arenaMaxAlloc + 15) / 16 :=
      Nat.div_le_div_right (Nat.add_le_add_right hle 15)
    exact Nat.le_trans (Nat.mul_le_mul_left 16 hdiv) (Nat.le_of_ble_eq_true rfl)
  exact ⟨hlt64, hge, hmax, hmod⟩

theorem arenaClampCap_wf (req : BitVec 64) : dcapWf (arenaClampCap req) := by
  unfold dcapWf arenaClampCap arenaMinCap; dsimp only
  let d0 : BitVec 64 := if req < 64#64 then 4096#64 else req
  have hd0 : 64 ≤ d0.toNat := by
    dsimp [d0]; by_cases h : req < 64#64
    · rw [ite_eq_left h]; exact Nat.le_of_ble_eq_true rfl
    · rw [ite_eq_right h]; exact Nat.le_of_not_lt fun hlt => h (BitVec.lt_def.mpr hlt)
  let d1 : BitVec 64 := if 0xFFFFFFFFFFFFFFC0#64 < d0 then 0xFFFFFFFFFFFFFFC0#64 else d0
  have hd1_lo : 64 ≤ d1.toNat := by
    dsimp [d1]; by_cases h : 0xFFFFFFFFFFFFFFC0#64 < d0
    · rw [ite_eq_left h]; exact Nat.le_of_ble_eq_true rfl
    · rw [ite_eq_right h]; exact hd0
  have hd1_hi : d1.toNat ≤ arenaMaxAlloc := by
    dsimp [d1]; by_cases h : 0xFFFFFFFFFFFFFFC0#64 < d0
    · rw [ite_eq_left h]; exact Nat.le_refl _
    · rw [ite_eq_right h]; exact Nat.le_of_not_lt fun hlt => h (BitVec.lt_def.mpr hlt)
  have ⟨hlt64, hge, hmax, hmod⟩ := align16_nat_props hd1_hi
  change 64 ≤ ((d1 + 15#64) &&& ~~~15#64).toNat ∧
    ((d1 + 15#64) &&& ~~~15#64).toNat ≤ arenaMaxAlloc ∧
    ((d1 + 15#64) &&& ~~~15#64).toNat % 16 = 0
  rw [align16_toNat d1 hlt64]; exact ⟨Nat.le_trans hd1_lo hge, hmax, hmod⟩

theorem arenaAlignUp_wf {sz : BitVec 64} (hle : sz.toNat ≤ arenaMaxAlloc) :
    let a := (arenaAlignUp sz).toNat
    16 ≤ a ∧ a ≤ arenaMaxAlloc ∧ a % 16 = 0 ∧ sz.toNat ≤ a := by
  unfold arenaAlignUp
  by_cases h0 : sz = 0#64
  · subst h0; rw [ite_eq_left rfl]
    exact ⟨Nat.le_refl _, Nat.le_of_ble_eq_true rfl, rfl, Nat.zero_le _⟩
  · have hpos : 0 < sz.toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
    rw [ite_eq_right h0]
    have ⟨hlt64, hge, hmax, hmod⟩ := align16_nat_props hle
    rw [align16_toNat sz hlt64]
    have hmul : sz.toNat + 15 - (sz.toNat + 15) % 16 = 16 * ((sz.toNat + 15) / 16) :=
      Nat.sub_eq_of_eq_add (Nat.div_add_mod (sz.toNat + 15) 16).symm
    exact ⟨hmul ▸ Nat.le_mul_of_pos_right 16
      (Nat.div_pos (Nat.add_le_add_right hpos 15) (Nat.le_of_ble_eq_true rfl)), hmax, hmod, hge⟩

theorem Arena.empty_to_region (a : BitVec 64) (dcap : BitVec 64) :
    ∀ m, Arena.At a [] dcap m → region a arenaHdrBytes m := by
  intro m hm
  unfold Arena.At chunksOwnMem at hm
  rw [sep_emp] at hm
  have hr := bytes_to_region hm
  rwa [C0Arena.toBytes_length] at hr

theorem eraseChunks_ne {live : AllocMap} {xs : List ArenaChunk} {q : BitVec 64}
    (hne : ∀ c ∈ xs, q ≠ c.ptr) : eraseChunks live xs q = live q := by
  induction xs generalizing live with
  | nil => rfl
  | cons c rest ih =>
    have hc : q ≠ c.ptr := hne c List.mem_cons_self
    exact (ih (fun d hd => hne d (List.mem_cons_of_mem c hd))).trans (AllocMap.erase_ne _ hc)

theorem eraseChunks_none_of_mem {live : AllocMap} {xs : List ArenaChunk} {q : BitVec 64}
    (hnodup : (xs.map ArenaChunk.ptr).Nodup) (hq : q ∈ xs.map ArenaChunk.ptr) :
    eraseChunks live xs q = none := by
  induction xs generalizing live with
  | nil => exact absurd hq List.not_mem_nil
  | cons c rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp (List.map_cons ▸ hq) with rfl | hmem
    · rw [eraseChunks, eraseChunks_ne (fun d hd heq =>
        hnodup.1 (List.mem_map.mpr ⟨d, hd, heq.symm⟩)), AllocMap.erase_self]
    · exact ih hnodup.2 hmem

theorem eraseChunks_append {live : AllocMap} (xs ys : List ArenaChunk) :
    eraseChunks live (xs ++ ys) = eraseChunks (eraseChunks live xs) ys := by
  induction xs generalizing live with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem eraseChunks_liveWf {chunks pre suf : List ArenaChunk} {live : AllocMap}
    (hwf : Arena.LiveWf chunks live) (hsplit : chunks = pre ++ suf) :
    Arena.LiveWf suf (eraseChunks live pre) := by
  subst hsplit
  have hnodup := hwf.2
  rw [List.map_append, List.nodup_append] at hnodup
  refine ⟨fun c hc => ?_, hnodup.2.1⟩
  obtain ⟨hcwf, hclive⟩ := hwf.1 c (List.mem_append.mpr (Or.inr hc))
  refine ⟨hcwf, ?_⟩
  rw [eraseChunks_ne]
  · exact hclive
  · intro p hp heq
    exact hnodup.2.2 c.ptr (heq ▸ List.mem_map_of_mem hp) c.ptr (List.mem_map_of_mem hc) rfl

theorem MarkValid.nil : MarkValid [] 0#64 0#64 :=
  Or.inl ⟨rfl, rfl⟩

theorem takeUntilMark_of_split {pre : List ArenaChunk} {c : ArenaChunk} {suf : List ArenaChunk}
    (hnodup : ((pre ++ c :: suf).map ArenaChunk.ptr).Nodup) :
    takeUntilMark c.ptr (pre ++ c :: suf) = pre := by
  induction pre with
  | nil => exact ite_eq_left rfl
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    have hne : x.ptr ≠ c.ptr := fun heq =>
      hnodup.1 (List.mem_map.mpr ⟨c, List.mem_append_right xs List.mem_cons_self, heq.symm⟩)
    change (if x.ptr = c.ptr then [] else x :: takeUntilMark c.ptr (xs ++ c :: suf)) = x :: xs
    rw [ite_eq_right hne, ih hnodup.2]

theorem dropUntilMark_of_split {pre : List ArenaChunk} {c : ArenaChunk} {suf : List ArenaChunk}
    (hnodup : ((pre ++ c :: suf).map ArenaChunk.ptr).Nodup) :
    dropUntilMark c.ptr (pre ++ c :: suf) = c :: suf := by
  induction pre with
  | nil => exact ite_eq_left rfl
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    have hne : x.ptr ≠ c.ptr := fun heq =>
      hnodup.1 (List.mem_map.mpr ⟨c, List.mem_append_right xs List.mem_cons_self, heq.symm⟩)
    change (if x.ptr = c.ptr then x :: (xs ++ c :: suf)
      else dropUntilMark c.ptr (xs ++ c :: suf)) = _
    rw [ite_eq_right hne]; exact ih hnodup.2

theorem takeUntilMark_zero {chunks : List ArenaChunk} (hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64) :
    takeUntilMark 0#64 chunks = chunks := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    change (if c.ptr = 0#64 then [] else c :: takeUntilMark 0#64 rest) = c :: rest
    rw [ite_eq_right (hnz c List.mem_cons_self), ih fun d hd => hnz d (List.mem_cons_of_mem c hd)]

theorem dropUntilMark_zero {chunks : List ArenaChunk} (hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64) :
    dropUntilMark 0#64 chunks = [] := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    change (if c.ptr = 0#64 then c :: rest else dropUntilMark 0#64 rest) = []
    rw [ite_eq_right (hnz c List.mem_cons_self)]
    exact ih fun d hd => hnz d (List.mem_cons_of_mem c hd)

private theorem region_chunk_used_split (c : ArenaChunk) {mu asz : Nat}
    (hmu : mu ≤ c.used) (hfit : 32 + c.used + asz ≤ 2 ^ 64) :
    region (c.ptr + BitVec.ofNat 64 (32 + mu)) (c.used + asz - mu) =
      (region (c.ptr + BitVec.ofNat 64 (32 + mu)) (c.used - mu) ⋆
        region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz) := by
  have hle64 : c.used + asz - mu ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ 32) _) hfit)
  rw [region_split_eq (n1 := c.used - mu) (n2 := asz) (Nat.sub_add_comm hmu).symm hle64,
    ptr_add_ofNat_assoc, Nat.add_assoc, Nat.add_sub_of_le hmu]

theorem MarkValid.bumpHead {chunks : List ArenaChunk} {mc mu : BitVec 64} {asz : Nat}
    (hm : MarkValid chunks mc mu) : MarkValid (arenaBumpHead chunks asz) mc mu := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, c, suf, hsp, hptr, hle, h16⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases chunks with _ | ⟨hd, tl⟩
    · cases pre <;> cases hsp
    · cases pre with
      | nil =>
        rcases List.cons.inj hsp with ⟨rfl, rfl⟩
        exact Or.inr ⟨[], { hd with used := hd.used + asz }, tl, rfl, hptr,
          Nat.le_trans hle (Nat.le_add_right _ _), h16⟩
      | cons p ps =>
        rcases List.cons.inj hsp with ⟨rfl, rfl⟩
        exact Or.inr ⟨{ hd with used := hd.used + asz } :: ps, c, suf, rfl, hptr, hle, h16⟩

theorem MarkValid.pushChunk {chunks : List ArenaChunk} {mc mu : BitVec 64} (nc : ArenaChunk) :
    MarkValid chunks mc mu → MarkValid (nc :: chunks) mc mu := by
  rintro (⟨rfl, rfl⟩ | ⟨pre, c, suf, hsp, hptr, hle, h16⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨nc :: pre, c, suf, congrArg (nc :: ·) hsp, hptr, hle, h16⟩

theorem AfterMarkMem.bumpHead {chunks : List ArenaChunk} {c : ArenaChunk}
    {rest : List ArenaChunk} {mc mu : BitVec 64} {live : AllocMap} {asz : Nat}
    (hwf : Arena.LiveWf chunks live) (hm : MarkValid chunks mc mu)
    (hc : chunks = c :: rest) (hfit : c.used + asz ≤ c.cap) :
    AfterMarkMem (arenaBumpHead chunks asz) mc mu =
      (AfterMarkMem chunks mc mu ⋆ region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz) := by
  subst hc
  have hcwf := (hwf.1 c List.mem_cons_self).1
  have h16_used : 32 + c.used + asz ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_assoc 32 c.used asz ▸ Nat.add_le_add_left hfit 32)
      (Nat.le_trans hcwf.2.2.1 (Nat.le_trans (Nat.le_add_left _ c.ptr.toNat)
        (Nat.le_of_lt hcwf.2.2.2.2.2.2.2)))
  have hsp0 : region (c.ptr + 32#64) (c.used + asz) =
      (region (c.ptr + 32#64) c.used ⋆ region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz) := by
    have h := region_chunk_used_split c (mu := 0) (Nat.zero_le _) h16_used
    rwa [Nat.add_zero, Nat.sub_zero, Nat.sub_zero] at h
  let c' : ArenaChunk := { c with used := c.used + asz }
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, mcC, suf, hsp, hptr, hle, _⟩
  · have hnz := fun d hd => (hwf.1 d hd).1.1
    have hnz' : ∀ d ∈ c' :: rest, d.ptr ≠ 0#64 := fun d hd =>
      (List.mem_cons.mp hd).elim (· ▸ hcwf.1) (fun ht => hnz d (List.mem_cons_of_mem c ht))
    unfold AfterMarkMem arenaBumpHead; dsimp only
    rw [dropUntilMark_zero hnz, dropUntilMark_zero hnz']
    change (region (c.ptr + 32#64) (c.used + asz) ⋆ chunksFullUsed rest) =
      ((region (c.ptr + 32#64) c.used ⋆ chunksFullUsed rest) ⋆
        region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz)
    rw [hsp0]; ac_rfl
  · subst hptr
    cases pre with
    | nil =>
      rcases List.cons.inj hsp with ⟨rfl, rfl⟩
      have hnd1 : (([] ++ c :: rest).map ArenaChunk.ptr).Nodup := hwf.2
      have hnd2 : (([] ++ c' :: rest).map ArenaChunk.ptr).Nodup := hwf.2
      unfold AfterMarkMem arenaBumpHead; dsimp only
      rw [show dropUntilMark c.ptr (c :: rest) = c :: rest from dropUntilMark_of_split hnd1,
        show takeUntilMark c.ptr (c :: rest) = [] from takeUntilMark_of_split hnd1,
        show dropUntilMark c.ptr (c' :: rest) = c' :: rest from dropUntilMark_of_split hnd2,
        show takeUntilMark c.ptr (c' :: rest) = [] from takeUntilMark_of_split hnd2]
      change (emp ⋆ region (c.ptr + BitVec.ofNat 64 (32 + mu.toNat)) (c.used + asz - mu.toNat)) =
        ((emp ⋆ region (c.ptr + BitVec.ofNat 64 (32 + mu.toNat)) (c.used - mu.toNat)) ⋆
          region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz)
      rw [region_chunk_used_split c hle h16_used]; ac_rfl
    | cons p ps =>
      rcases List.cons.inj hsp with ⟨rfl, rfl⟩
      have hnd1 : (((c :: ps) ++ mcC :: suf).map ArenaChunk.ptr).Nodup := hwf.2
      have hnd2 : (((c' :: ps) ++ mcC :: suf).map ArenaChunk.ptr).Nodup := hwf.2
      have hd1 : dropUntilMark mcC.ptr (c :: ps.append (mcC :: suf)) = mcC :: suf :=
        dropUntilMark_of_split hnd1
      have ht1 : takeUntilMark mcC.ptr (c :: ps.append (mcC :: suf)) = c :: ps :=
        takeUntilMark_of_split hnd1
      have hd2 : dropUntilMark mcC.ptr (c' :: ps.append (mcC :: suf)) = mcC :: suf :=
        dropUntilMark_of_split hnd2
      have ht2 : takeUntilMark mcC.ptr (c' :: ps.append (mcC :: suf)) = c' :: ps :=
        takeUntilMark_of_split hnd2
      unfold AfterMarkMem arenaBumpHead; dsimp only; rw [hd1, ht1, hd2, ht2]
      change ((region (c.ptr + 32#64) (c.used + asz) ⋆ chunksFullUsed ps) ⋆
          chunkUsedTail mcC mu.toNat) =
        (((region (c.ptr + 32#64) c.used ⋆ chunksFullUsed ps) ⋆ chunkUsedTail mcC mu.toNat) ⋆
          region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz)
      rw [hsp0]; ac_rfl

theorem AfterMarkMem.pushChunk {chunks : List ArenaChunk} {mc mu : BitVec 64}
    {live : AllocMap} (nc : ArenaChunk)
    (hwf : Arena.LiveWf (nc :: chunks) live) (hm : MarkValid chunks mc mu) :
    AfterMarkMem (nc :: chunks) mc mu =
      (AfterMarkMem chunks mc mu ⋆ region (nc.ptr + 32#64) nc.used) := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, mcC, suf, hsp, hptr, _, _⟩
  · have hnz := fun d hd => (hwf.1 d hd).1.1
    unfold AfterMarkMem
    rw [dropUntilMark_zero hnz, dropUntilMark_zero fun d hd => hnz d (List.mem_cons_of_mem nc hd)]
    change (region (nc.ptr + 32#64) nc.used ⋆ chunksFullUsed chunks) =
      (chunksFullUsed chunks ⋆ region (nc.ptr + 32#64) nc.used)
    ac_rfl
  · subst hptr
    have hnd1 := hwf.2
    have hnd2 : ((pre ++ mcC :: suf).map ArenaChunk.ptr).Nodup := by
      have h1 := hnd1
      rw [hsp, List.map_cons, List.nodup_cons] at h1
      exact h1.2
    have hsp' : nc :: chunks = (nc :: pre) ++ mcC :: suf := congrArg (nc :: ·) hsp
    unfold AfterMarkMem
    rw [hsp, dropUntilMark_of_split hnd2, takeUntilMark_of_split hnd2,
      ← hsp, hsp', dropUntilMark_of_split (hsp' ▸ hnd1),
      takeUntilMark_of_split (hsp' ▸ hnd1)]
    change ((region (nc.ptr + 32#64) nc.used ⋆ chunksFullUsed pre) ⋆ chunkUsedTail mcC mu.toNat) =
      ((chunksFullUsed pre ⋆ chunkUsedTail mcC mu.toNat) ⋆ region (nc.ptr + 32#64) nc.used)
    ac_rfl

theorem specs_sigs : specs.map SpecEntry.sig = c0_arena_fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

end

end LeanQbe.T.Std.Containers.Spec.Arena
