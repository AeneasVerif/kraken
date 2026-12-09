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

/-- Ghost metadata for one `C0Alloc`-backed `C0ArenaChunk`. -/
structure ArenaChunk where
  ptr      : BitVec 64
  used     : Nat
  cap      : Nat
  allocCap : Nat
  pad      : BitVec 64 := 0#64
  deriving Inhabited, DecidableEq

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
  match chunks with
  | [] => []
  | c :: rest => { c with used := c.used + asz } :: rest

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
  match dropUntilMark mc chunks with
  | [] => chunksFullUsed chunks
  | c :: _ => chunksFullUsed (takeUntilMark mc chunks) ⋆ chunkUsedTail c mu.toNat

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
  [ e_c0_arena_init
  , e_c0_arena_alloc
  , e_c0_arena_mark
  , e_c0_arena_reset
  , e_c0_arena_free
  ]

end

/-! ## 6. Pure Lemmas (`Arena`, Alignment, & Mark/Reset Composition) -/

public section

theorem c0ArenaInitSpec_xfree : Spec.XFree c0ArenaInitSpec := fun _ _ _ _ _ h => h
theorem c0ArenaAllocSpec_xfree : Spec.XFree c0ArenaAllocSpec := fun _ _ _ _ _ h => h
theorem c0ArenaMarkSpec_xfree : Spec.XFree c0ArenaMarkSpec := fun _ _ _ _ _ h => h
theorem c0ArenaResetSpec_xfree : Spec.XFree c0ArenaResetSpec := fun _ _ _ _ _ h => h
theorem c0ArenaFreeSpec_xfree : Spec.XFree c0ArenaFreeSpec := fun _ _ _ _ _ h => h

theorem has_c0_arena_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_arena_init" c0ArenaInitSpec :=
  h.has (e := e_c0_arena_init) (List.mem_of_getElem? (i := 0) rfl) c0ArenaInitSpec_xfree

theorem has_c0_arena_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_arena_alloc" c0ArenaAllocSpec :=
  h.has (e := e_c0_arena_alloc) (List.mem_of_getElem? (i := 1) rfl) c0ArenaAllocSpec_xfree

theorem has_c0_arena_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_arena_mark" c0ArenaMarkSpec :=
  h.has (e := e_c0_arena_mark) (List.mem_of_getElem? (i := 2) rfl) c0ArenaMarkSpec_xfree

theorem has_c0_arena_reset {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_arena_reset" c0ArenaResetSpec :=
  h.has (e := e_c0_arena_reset) (List.mem_of_getElem? (i := 3) rfl) c0ArenaResetSpec_xfree

theorem has_c0_arena_free {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_arena_free" c0ArenaFreeSpec :=
  h.has (e := e_c0_arena_free) (List.mem_of_getElem? (i := 4) rfl) c0ArenaFreeSpec_xfree

theorem align16_toNat (x : BitVec 64) (hx : x.toNat + 15 < 2 ^ 64) :
    ((x + 15#64) &&& (~~~ 15#64)).toNat = x.toNat + 15 - (x.toNat + 15) % 16 := by
  have h15 : (15#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := rfl
  rw [h15, LeanQbe.T.FC.Wnf.toNat_and_not_two_pow_sub_one, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hm : (2 ^ 4 - 1) % 2 ^ 64 = 15 := by decide
  have hp : (2 : Nat) ^ 4 = 16 := by decide
  rw [hm, hp, Nat.mod_eq_of_lt hx]

theorem arenaClampCap_wf (req : BitVec 64) : dcapWf (arenaClampCap req) := by
  unfold dcapWf arenaClampCap arenaMinCap arenaMaxAlloc
  dsimp only
  let d0 : BitVec 64 := if req < 64#64 then 4096#64 else req
  have hd0 : 64 ≤ d0.toNat := by
    dsimp [d0]
    by_cases h : req < 64#64
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]
      simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h
      have h64 : 64 % 2 ^ 64 = 64 := rfl
      omega
  let d1 : BitVec 64 := if 0xFFFFFFFFFFFFFFC0#64 < d0 then 0xFFFFFFFFFFFFFFC0#64 else d0
  have hd1_lo : 64 ≤ d1.toNat := by
    dsimp [d1]
    by_cases h : 0xFFFFFFFFFFFFFFC0#64 < d0
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; exact hd0
  have hd1_hi : d1.toNat ≤ 0xFFFFFFFFFFFFFFC0 := by
    dsimp [d1]
    by_cases h : 0xFFFFFFFFFFFFFFC0#64 < d0
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]
      simp only [BitVec.lt_def] at h
      have hmax : (0xFFFFFFFFFFFFFFC0#64 : BitVec 64).toNat = 0xFFFFFFFFFFFFFFC0 := by decide
      omega
  change 64 ≤ ((d1 + 15#64) &&& ~~~15#64).toNat ∧
    ((d1 + 15#64) &&& ~~~15#64).toNat ≤ 0xFFFFFFFFFFFFFFC0 ∧
    ((d1 + 15#64) &&& ~~~15#64).toNat % 16 = 0
  rw [align16_toNat d1 (by omega)]
  omega

theorem arenaAlignUp_wf {sz : BitVec 64} (hle : sz.toNat ≤ arenaMaxAlloc) :
    let a := (arenaAlignUp sz).toNat
    16 ≤ a ∧ a ≤ arenaMaxAlloc ∧ a % 16 = 0 ∧ sz.toNat ≤ a := by
  unfold arenaAlignUp arenaMaxAlloc at *
  by_cases h0 : sz = 0#64
  · subst h0; simp only [↓reduceIte]; refine ⟨by decide, by decide, by decide, by decide⟩
  · have hnz : 1 ≤ sz.toNat := by
      have : sz.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    simp only [h0, ↓reduceIte]
    rw [align16_toNat sz (by omega)]
    omega

theorem Arena.empty_to_region (a : BitVec 64) (dcap : BitVec 64) :
    ∀ m, Arena.At a [] dcap m → region a arenaHdrBytes m := by
  intro m hm
  unfold Arena.At chunksOwnMem at hm
  rw [sep_emp] at hm
  have h16 : arenaHdrBytes = 16 := rfl
  rw [h16]
  simpa [C0Arena.toBytes_length] using bytes_to_region hm

theorem eraseChunks_ne {live : AllocMap} {xs : List ArenaChunk} {q : BitVec 64}
    (hne : ∀ c ∈ xs, q ≠ c.ptr) : eraseChunks live xs q = live q := by
  induction xs generalizing live with
  | nil => rfl
  | cons c rest ih =>
    simp only [eraseChunks]
    have hc : q ≠ c.ptr := hne c List.mem_cons_self
    rw [ih (fun d hd => hne d (List.mem_cons_of_mem c hd)), AllocMap.erase_ne _ hc]

theorem eraseChunks_none_of_mem {live : AllocMap} {xs : List ArenaChunk} {q : BitVec 64}
    (hnodup : (xs.map ArenaChunk.ptr).Nodup) (hq : q ∈ xs.map ArenaChunk.ptr) :
    eraseChunks live xs q = none := by
  induction xs generalizing live with
  | nil => simp at hq
  | cons c rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup hq
    simp only [eraseChunks]
    rcases hq with rfl | hmem
    · rw [eraseChunks_ne (fun d hd heq => hnodup.1 (List.mem_map.mpr ⟨d, hd, heq.symm⟩)),
        AllocMap.erase_self]
    · exact ih hnodup.2 hmem

theorem eraseChunks_append {live : AllocMap} (xs ys : List ArenaChunk) :
    eraseChunks live (xs ++ ys) = eraseChunks (eraseChunks live xs) ys := by
  induction xs generalizing live with
  | nil => rfl
  | cons c rest ih => exact ih

theorem eraseChunks_liveWf {chunks pre suf : List ArenaChunk} {live : AllocMap}
    (hwf : Arena.LiveWf chunks live) (hsplit : chunks = pre ++ suf) :
    Arena.LiveWf suf (eraseChunks live pre) := by
  subst hsplit
  have hnodup := hwf.2
  rw [List.map_append, List.nodup_append] at hnodup
  refine ⟨fun c hc => ?_, hnodup.2.1⟩
  have hmem : c ∈ pre ++ suf := List.mem_append.mpr (Or.inr hc)
  obtain ⟨hcwf, hclive⟩ := hwf.1 c hmem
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
  | nil => simp [takeUntilMark]
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    have hne : x.ptr ≠ c.ptr := fun heq => hnodup.1 (by simp [heq])
    simp only [List.cons_append, takeUntilMark, ite_eq_right hne]
    congr 1
    exact ih hnodup.2

theorem dropUntilMark_of_split {pre : List ArenaChunk} {c : ArenaChunk} {suf : List ArenaChunk}
    (hnodup : ((pre ++ c :: suf).map ArenaChunk.ptr).Nodup) :
    dropUntilMark c.ptr (pre ++ c :: suf) = c :: suf := by
  induction pre with
  | nil => simp [dropUntilMark]
  | cons x xs ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    have hne : x.ptr ≠ c.ptr := fun heq => hnodup.1 (by simp [heq])
    simp only [List.cons_append, dropUntilMark, ite_eq_right hne]
    exact ih hnodup.2

theorem takeUntilMark_zero {chunks : List ArenaChunk}
    (hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64) :
    takeUntilMark 0#64 chunks = chunks := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    have h1 := hnz c List.mem_cons_self
    simp only [takeUntilMark, ite_eq_right h1]
    congr 1
    exact ih fun d hd => hnz d (List.mem_cons_of_mem c hd)

theorem dropUntilMark_zero {chunks : List ArenaChunk}
    (hnz : ∀ c ∈ chunks, c.ptr ≠ 0#64) :
    dropUntilMark 0#64 chunks = [] := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    have h1 := hnz c List.mem_cons_self
    simp only [dropUntilMark, ite_eq_right h1]
    exact ih fun d hd => hnz d (List.mem_cons_of_mem c hd)

private theorem region_chunk_used_split (c : ArenaChunk) {mu asz : Nat}
    (hmu : mu ≤ c.used) (hfit : 32 + c.used + asz ≤ 2 ^ 64) :
    region (c.ptr + BitVec.ofNat 64 (32 + mu)) (c.used + asz - mu) =
      (region (c.ptr + BitVec.ofNat 64 (32 + mu)) (c.used - mu) ⋆
        region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz) := by
  rw [region_split_eq (n1 := c.used - mu) (n2 := asz) (by omega) (by omega)]
  have hp : c.ptr + BitVec.ofNat 64 (32 + mu) + BitVec.ofNat 64 (c.used - mu) =
      c.ptr + BitVec.ofNat 64 (32 + c.used) := by
    rw [ptr_add_ofNat_assoc, show 32 + mu + (c.used - mu) = 32 + c.used by omega]
  rw [hp]

theorem MarkValid.bumpHead {chunks : List ArenaChunk} {mc mu : BitVec 64} {asz : Nat}
    (hm : MarkValid chunks mc mu) :
    MarkValid (arenaBumpHead chunks asz) mc mu := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, c, suf, hsp, hptr, hle, h16⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases chunks with _ | ⟨hd, tl⟩
    · simp at hsp
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨hc_eq, htl_eq⟩
        rw [← hc_eq] at hptr hle
        exact Or.inr ⟨[], { hd with used := hd.used + asz }, tl, by rw [htl_eq]; rfl, hptr,
          by dsimp; omega, h16⟩
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at hsp
        rcases hsp with ⟨hp_eq, htl_eq⟩
        exact Or.inr ⟨{ hd with used := hd.used + asz } :: ps, c, suf,
          by rw [htl_eq]; rfl, hptr, hle, h16⟩

theorem MarkValid.pushChunk {chunks : List ArenaChunk} {mc mu : BitVec 64} (nc : ArenaChunk) :
    MarkValid chunks mc mu → MarkValid (nc :: chunks) mc mu := by
  rintro (⟨rfl, rfl⟩ | ⟨pre, c, suf, hsp, hptr, hle, h16⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨nc :: pre, c, suf, by rw [hsp]; rfl, hptr, hle, h16⟩

theorem AfterMarkMem.bumpHead {chunks : List ArenaChunk} {c : ArenaChunk}
    {rest : List ArenaChunk} {mc mu : BitVec 64} {live : AllocMap} {asz : Nat}
    (hwf : Arena.LiveWf chunks live) (hm : MarkValid chunks mc mu)
    (hc : chunks = c :: rest) (hfit : c.used + asz ≤ c.cap) :
    AfterMarkMem (arenaBumpHead chunks asz) mc mu =
      (AfterMarkMem chunks mc mu ⋆ region (c.ptr + BitVec.ofNat 64 (32 + c.used)) asz) := by
  subst hc
  have hcwf := (hwf.1 c List.mem_cons_self).1
  have h16_used : 32 + c.used + asz ≤ 2 ^ 64 := by
    have hca := hcwf.2.2.1
    have hlt := hcwf.2.2.2.2.2.2.2
    omega
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, mcC, suf, hsp, hptr, hle, _⟩
  · have hnz := fun d hd => (hwf.1 d hd).1.1
    simp only [AfterMarkMem, arenaBumpHead]
    rw [dropUntilMark_zero hnz, dropUntilMark_zero fun d hd => by
      rcases List.mem_cons.mp hd with rfl | ht
      · exact hcwf.1
      · exact hnz d (List.mem_cons_of_mem c ht)]
    simp only [chunksFullUsed]
    have hsp0 := region_chunk_used_split c (mu := 0) (Nat.zero_le _) h16_used
    simp only [Nat.add_zero, Nat.sub_zero] at hsp0
    rw [show c.ptr + 32#64 = c.ptr + BitVec.ofNat 64 32 from rfl, hsp0]
    ac_rfl
  · subst hptr
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsp
      rcases hsp with ⟨hc_eq, hrest_eq⟩
      have hc_ptr : c.ptr = mcC.ptr := by rw [hc_eq]
      have hmu : mu.toNat ≤ c.used := by rw [hc_eq]; exact hle
      have hnd1 : (([] ++ c :: rest).map ArenaChunk.ptr).Nodup := hwf.2
      have hnd2 : (([] ++ { c with used := c.used + asz } :: rest).map
          ArenaChunk.ptr).Nodup := hwf.2
      simp only [AfterMarkMem, arenaBumpHead]
      rw [← hc_ptr]
      conv => rhs; rw [show c :: rest = [] ++ c :: rest from rfl,
        dropUntilMark_of_split hnd1, takeUntilMark_of_split hnd1]
      have hptr2 : c.ptr = ({ c with used := c.used + asz } : ArenaChunk).ptr := rfl
      conv =>
        lhs
        rw [hptr2, show { c with used := c.used + asz } :: rest =
          [] ++ { c with used := c.used + asz } :: rest from rfl,
          dropUntilMark_of_split hnd2, takeUntilMark_of_split hnd2]
      simp only [chunksFullUsed, chunkUsedTail]
      rw [region_chunk_used_split c hmu h16_used]
      ac_rfl
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hsp
      rcases hsp with ⟨hc_eq, hrest_eq⟩
      have hsp1 : c :: rest = (c :: ps) ++ mcC :: suf := by rw [hrest_eq]; rfl
      have hsp2 : { c with used := c.used + asz } :: rest =
          ({ c with used := c.used + asz } :: ps) ++ mcC :: suf := by rw [hrest_eq]; rfl
      have hnd1 : (((c :: ps) ++ mcC :: suf).map ArenaChunk.ptr).Nodup := by
        rw [← hsp1]; exact hwf.2
      have hnd2 : ((({ c with used := c.used + asz } :: ps) ++ mcC :: suf).map
          ArenaChunk.ptr).Nodup := by
        simpa [List.map_append] using hnd1
      simp only [AfterMarkMem, arenaBumpHead]
      conv => rhs; rw [hsp1, dropUntilMark_of_split hnd1, takeUntilMark_of_split hnd1]
      conv => lhs; rw [hsp2, dropUntilMark_of_split hnd2, takeUntilMark_of_split hnd2]
      simp only [chunksFullUsed]
      have hsp0 := region_chunk_used_split c (mu := 0) (Nat.zero_le _) h16_used
      simp only [Nat.add_zero, Nat.sub_zero] at hsp0
      rw [show c.ptr + 32#64 = c.ptr + BitVec.ofNat 64 32 from rfl, hsp0]
      ac_rfl

theorem AfterMarkMem.pushChunk {chunks : List ArenaChunk} {mc mu : BitVec 64}
    {live : AllocMap} (nc : ArenaChunk)
    (hwf : Arena.LiveWf (nc :: chunks) live) (hm : MarkValid chunks mc mu) :
    AfterMarkMem (nc :: chunks) mc mu =
      (AfterMarkMem chunks mc mu ⋆ region (nc.ptr + 32#64) nc.used) := by
  have hnc_nz := (hwf.1 nc List.mem_cons_self).1.1
  rcases hm with ⟨rfl, rfl⟩ | ⟨pre, mcC, suf, hsp, hptr, _, _⟩
  · have hnz := fun d hd => (hwf.1 d hd).1.1
    simp only [AfterMarkMem]
    rw [dropUntilMark_zero hnz, dropUntilMark_zero fun d hd => hnz d (List.mem_cons_of_mem nc hd)]
    simp only [chunksFullUsed]
    ac_rfl
  · subst hptr
    have hnd1 := hwf.2
    have hnd2 : ((pre ++ mcC :: suf).map ArenaChunk.ptr).Nodup := by
      have h1 := hnd1
      rw [hsp, List.map_cons, List.nodup_cons] at h1
      exact h1.2
    have hsp' : nc :: chunks = (nc :: pre) ++ mcC :: suf := by rw [hsp]; rfl
    simp only [AfterMarkMem]
    rw [hsp, dropUntilMark_of_split hnd2, takeUntilMark_of_split hnd2,
      ← hsp, hsp', dropUntilMark_of_split (hsp' ▸ hnd1),
      takeUntilMark_of_split (hsp' ▸ hnd1)]
    simp only [chunksFullUsed]
    ac_rfl

theorem specs_sigs : specs.map SpecEntry.sig = c0_arena_fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

end

end LeanQbe.T.Std.Containers.Spec.Arena
