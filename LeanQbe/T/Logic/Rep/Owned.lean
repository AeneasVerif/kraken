/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Resource-Indexed RAII Ownership, Move Linearity & `dyn_buffer` (`Logic.Rep.Owned`)

Zero-meta representation-polymorphic RAII ownership bundle and allocator-backed container contracts
across all three C++0 ABI classes (`.regHandle`, `.sroa`, `.memOnly`):
* `LiveAllocMap`: abstract live-allocation map (`BitVec 64 → Option Nat`, definitionally equal to
  `Std.Alloc.Spec.AllocMap`) with `insert`/`erase` zero-leak algebra.
* `OwnedRep α ρ`: resource-indexed RAII representation (`rep`, `res`, `wf`, `movedVal`, `dropRel`,
  `wf_moved`, `drop_moved_noop`, `copyRel?`, `copyStep`), POD lifting (`BytesRep.toOwned`),
  conditional-move gating (`condOwned`, `condDropRel`), multi-ABI contracts (`dtorValSpec`,
  `dtorMemSpec`, `moveRegSpec`, `movePtrSpec`, `copyRegSpec`, `copyPtrSpec`, `moveAssignSpec`),
  LIFO scope unwinding (`RaiiStack`, `AllocChain`), and reverse array element teardown
  (`dropArrayRel`).
* Multi-ABI `OwnedRep` instances & contracts: `.regHandle i64` `scopedCounterOwnedRep`, 4-GPR
  `.sroa` `dynBufOwnedRep` (`dyn_buffer<T>`), and 48B `.memOnly` `memDynBufOwnedRep`, with reusable
  `DynBufPayload` slot-carving, `dynBuf{New,PushSroa,PopSroa,ClearSroa,PushPtr,GetPtr}Spec`,
  `dynBufWf_*`/`dynBufArgPred_*`/`discharge_dynBuf_dtor_c0_free`, and `c0_calloc`/`c0_free`
  region-collapse theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Core Proof Helpers Required by `@[expose]` Constructors -/

public section

theorem wf_moved_dynBuf {α : Type} (R : BytesRep α) (live : BitVec 64 → Option Nat)
    (buf : BitVec 64) (cap bufCap : Nat) (xs : List α)
    (hm : buf = 0#64 ∧ cap = 0 ∧ bufCap = 0 ∧ xs = []) :
    xs.length ≤ cap ∧ cap < 2 ^ 64 ∧
      (if buf = 0#64 then cap = 0 ∧ bufCap = 0 ∧ xs = []
       else 0 < cap ∧ R.size * cap ≤ bufCap ∧
            buf.toNat + bufCap < 2 ^ 64 ∧ live buf = some bufCap) := by
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨Nat.le_refl 0, by decide, by simp⟩

theorem drop_moved_dynBuf (live : BitVec 64 → Option Nat) (buf : BitVec 64)
    (h0 : buf = 0#64) :
    live = (if buf = 0#64 then live else fun q => if q = buf then none else live q) := by
  simp [h0]

theorem wf_moved_scopedCounter (pCnt : BitVec 64) (hp : pCnt ≠ 0#64)
    (k : Nat) (active : Bool) (hm : active = false) :
    pCnt ≠ 0#64 ∧ (active = true → 0 < k) := by
  subst hm
  exact ⟨hp, fun h => nomatch h⟩

theorem drop_moved_scopedCounter (k : Nat) (active : Bool) (hm : active = false) :
    k = (if active then k - 1 else k) := by
  simp [hm]

end

/-! ## 2. Exposed RAII Structures, Multi-ABI Contracts & `dyn_buffer` Specifications -/

@[expose] public section

/-- Abstract live-allocation map (`live p = some cap`), definitionally `Std.Alloc.Spec.AllocMap`.
-/
abbrev LiveAllocMap : Type := BitVec 64 → Option Nat

def LiveAllocMap.empty : LiveAllocMap :=
  fun _ => none

def LiveAllocMap.insert (L : LiveAllocMap) (p : BitVec 64) (cap : Nat) : LiveAllocMap :=
  fun q => if q = p then some cap else L q

def LiveAllocMap.erase (L : LiveAllocMap) (p : BitVec 64) : LiveAllocMap :=
  fun q => if q = p then none else L q

/-- RAII ownership representation over logical type `α` and ambient resource state `ρ`. -/
structure OwnedRep (α ρ : Type) where
  rep             : Rep α
  res             : ρ → Mem 64 → Prop
  wf              : ρ → α → Prop
  movedVal        : α → Prop
  dropRel         : ρ → α → ρ → Prop
  wf_moved        : ∀ r a, movedVal a → wf r a
  drop_moved_noop : ∀ r a, movedVal a → dropRel r a r
  copyRel?        : Option (ρ → α → ρ → α → Prop) := none

/-- Lift any POD `BytesRep α` to a trivial resource-free `OwnedRep α Unit`. -/
def BytesRep.toOwned {α : Type} (R : BytesRep α) : OwnedRep α Unit where
  rep := R.toRep
  res := fun _ => emp
  wf := fun _ _ => True
  movedVal := fun _ => True
  dropRel := fun _ _ _ => True
  wf_moved := fun _ _ _ => trivial
  drop_moved_noop := fun _ _ _ => trivial
  copyRel? := some (fun _ a _ a' => a' = a)

/-- Spatial ownership gated by C++0's conditional-move alive flag (`bool __cpp_alive_x`). -/
def OwnedRep.condOwned {α ρ : Type} (O : OwnedRep α ρ) (alive : Bool)
    (vs : Tup Val O.rep.abi.valTys) (a : α) : Mem 64 → Prop :=
  if alive then O.rep.argPred vs a else emp

/-- Copy transition relation extracted from `O.copyRel?` (`False` when non-copyable). -/
def OwnedRep.copyStep {α ρ : Type} (O : OwnedRep α ρ)
    (r : ρ) (a : α) (r' : ρ) (a' : α) : Prop :=
  match O.copyRel? with
  | some rel => rel r a r' a'
  | none     => False

/-- Resource drop transition gated by conditional-move alive flag (`alive = false` is a no-op). -/
def OwnedRep.condDropRel {α ρ : Type} (O : OwnedRep α ρ) (alive : Bool)
    (r : ρ) (a : α) (r' : ρ) : Prop :=
  if alive then O.dropRel r a r' else r' = r

/-- Contract for value/SROA destructor `~T` (`__dtor__{val,sroa}` or `void destroy(T &&)`). -/
def OwnedRep.dtorValSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec O.rep.abi.valTys [] :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ r' m', O.dropRel r a r' → (O.res r' ⋆ R_fr) m' → Q () m'

/-- Contract for in-place pointer destructor `~T(T * this)` (`__dtor__mem`): releases owned
resources via `O.dropRel` and decays `O.rep.atPtr p a` to uninitialized `region p O.rep.size`. -/
def OwnedRep.dtorMemSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ O.rep.atPtr p a ⋆ R_fr) m ∧
      ∀ r' m', O.dropRel r a r' → (O.res r' ⋆ region p O.rep.size ⋆ R_fr) m' → Q () m'

/-- Contract for linear register/SROA move `T(T && other)` (`.regHandle`/`.sroa`, zero resource
mutation). -/
def OwnedRep.moveRegSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec O.rep.abi.valTys O.rep.abi.valTys :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ vs' m', (O.res r ⋆ O.rep.argPred vs' a ⋆ R_fr) m' → Q vs' m'

/-- Contract for in-place pointer move `move_into(T * dst, T * src)` (`.memOnly` relocation):
transfers `a` from `pSrc` into `region pDst O.rep.size`, leaving `pSrc` in `O.movedVal` with zero
resource mutation. -/
def OwnedRep.movePtrSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec [i64, i64] [] :=
  fun (pDst, pSrc, ()) m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ region pDst O.rep.size ⋆ O.rep.atPtr pSrc a ⋆ R_fr) m ∧
      ∀ aMoved m',
        O.movedVal aMoved →
        (O.res r ⋆ O.rep.atPtr pDst a ⋆ O.rep.atPtr pSrc aMoved ⋆ R_fr) m' →
        Q () m'

/-- Contract for register/SROA copy `T copy(T src)` via `O.copyStep` (preserving source `a`
while producing copy `a'` in registers `vs'`). -/
def OwnedRep.copyRegSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec O.rep.abi.valTys O.rep.abi.valTys :=
  fun vs m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ O.rep.argPred vs a ⋆ R_fr) m ∧
      ∀ r' a' vs' m',
        O.copyStep r a r' a' →
        O.wf r' a →
        O.wf r' a' →
        (O.res r' ⋆ O.rep.argPred vs a ⋆ O.rep.argPred vs' a' ⋆ R_fr) m' →
        Q vs' m'

/-- Contract for in-place pointer copy `copy_into(T * dst, const T * src)`: constructs copy `a'`
at `region pDst O.rep.size` via `O.copyStep` while preserving `O.rep.atPtr pSrc a`. -/
def OwnedRep.copyPtrSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec [i64, i64] [] :=
  fun (pDst, pSrc, ()) m Q _ =>
    ∃ (r : ρ) (a : α) (R_fr : Mem 64 → Prop),
      O.wf r a ∧
      (O.res r ⋆ region pDst O.rep.size ⋆ O.rep.atPtr pSrc a ⋆ R_fr) m ∧
      ∀ r' a' m',
        O.copyStep r a r' a' →
        O.wf r' a →
        O.wf r' a' →
        (O.res r' ⋆ O.rep.atPtr pDst a' ⋆ O.rep.atPtr pSrc a ⋆ R_fr) m' →
        Q () m'

/-- Contract for `T& operator=(T&&)` (`move_assign(T * dst, T * src)`): drops existing LHS
`aDst` via `O.dropRel` before moving `aSrc` from `pSrc` into `pDst`, leaving `pSrc` in
`O.movedVal` and returning `pDst`. -/
def OwnedRep.moveAssignSpec {α ρ : Type} (O : OwnedRep α ρ) :
    Spec [i64, i64] [i64] :=
  fun (pDst, pSrc, ()) m Q _ =>
    ∃ (r : ρ) (aDst aSrc : α) (R_fr : Mem 64 → Prop),
      O.wf r aDst ∧
      O.wf r aSrc ∧
      (O.res r ⋆ O.rep.atPtr pDst aDst ⋆ O.rep.atPtr pSrc aSrc ⋆ R_fr) m ∧
      ∀ r' aMoved m',
        O.dropRel r aDst r' →
        O.movedVal aMoved →
        (O.res r' ⋆ O.rep.atPtr pDst aSrc ⋆ O.rep.atPtr pSrc aMoved ⋆ R_fr) m' →
        Q (pDst, ()) m'

/-- Heterogeneous lexical scope stack of live RAII objects (unwound head-first in LIFO reverse
declaration order, matching `ClassRaii.insertRaiiDtors`). -/
inductive RaiiStack (ρ : Type) : Type 1
  | nil  : RaiiStack ρ
  | cons : {α : Type} → (O : OwnedRep α ρ) → α → (Mem 64 → Prop) → RaiiStack ρ → RaiiStack ρ

/-- Concatenate two `RaiiStack` scopes (`top` unwinds before `bottom`). -/
def RaiiStack.append {ρ : Type} : RaiiStack ρ → RaiiStack ρ → RaiiStack ρ
  | .nil, ys => ys
  | .cons O a P rest, ys => .cons O a P (rest.append ys)

/-- Combined spatial separation predicate of all owned objects on `RaiiStack`. -/
def RaiiStack.mem {ρ : Type} : RaiiStack ρ → Mem 64 → Prop
  | .nil => emp
  | .cons _ _ P rest => P ⋆ rest.mem

/-- Conjunction of `O.wf r a` invariants across all objects on `RaiiStack`. -/
def RaiiStack.wf {ρ : Type} (r : ρ) : RaiiStack ρ → Prop
  | .nil => True
  | .cons O a _ rest => O.wf r a ∧ rest.wf r

/-- True when every slot on `RaiiStack` has been moved out (`O.movedVal a`). -/
def RaiiStack.allMoved {ρ : Type} : RaiiStack ρ → Prop
  | .nil => True
  | .cons O a _ rest => O.movedVal a ∧ rest.allMoved

/-- LIFO scope-exit unwinding relation (head object drops first, then tail). -/
def RaiiStack.unwindRel {ρ : Type} : ρ → RaiiStack ρ → ρ → Prop
  | r, .nil, r' => r' = r
  | r, .cons O a _ rest, r' => ∃ r₁, O.dropRel r a r₁ ∧ rest.unwindRel r₁ r'

/-- Inductive witness that allocating `st : RaiiStack ρ` from base resource `r₀` reaches `rₙ`
via per-entry transitions whose `O.dropRel` deterministically restores the pre-push resource. -/
inductive RaiiStack.AllocChain {ρ : Type} : ρ → RaiiStack ρ → ρ → Prop
  | nil {r : ρ} : RaiiStack.AllocChain r .nil r
  | cons {α : Type} {O : OwnedRep α ρ} {a : α} {P : Mem 64 → Prop}
      {rest : RaiiStack ρ} {r₀ r₁ r₂ : ρ} :
      RaiiStack.AllocChain r₀ rest r₁ →
      O.dropRel r₂ a r₁ →
      (∀ r', O.dropRel r₂ a r' → r' = r₁) →
      RaiiStack.AllocChain r₀ (.cons O a P rest) r₂

/-- Sequential drop relation along a list in head-to-tail order. -/
inductive DropSeqRel {α ρ : Type} (O : OwnedRep α ρ) : ρ → List α → ρ → Prop
  | nil {r : ρ} : DropSeqRel O r [] r
  | cons {r r₁ r₂ : ρ} {x : α} {xs : List α} :
      O.dropRel r x r₁ → DropSeqRel O r₁ xs r₂ → DropSeqRel O r (x :: xs) r₂

/-- Reverse-order array element teardown (`xs[n-1]` down to `xs[0]`). -/
def OwnedRep.dropArrayRel {α ρ : Type} (O : OwnedRep α ρ) (r : ρ) (xs : List α) (r' : ρ) : Prop :=
  DropSeqRel O r xs.reverse r'

/-- `.regHandle i64` `OwnedRep` for an 8-byte RAII counter guard (`ScopedCounter`) tracking active
leases in a 32-bit counter cell at non-null `pCnt`. -/
def scopedCounterOwnedRep (pCnt : BitVec 64) (hp : pCnt ≠ 0#64) : OwnedRep Bool Nat where
  rep := {
    size := 8
    align := 8
    abi := .regHandle i64
    atPtr := fun p active => cell64 p (if active then pCnt else 0#64)
    argPred := fun vs active => pureSep (vs.1 = if active then pCnt else 0#64)
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := Nat.dvd_refl 8
    memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h
  }
  res := fun k => cell (t := i32) pCnt (BitVec.ofNat 32 k)
  wf := fun k active => pCnt ≠ 0#64 ∧ (active = true → 0 < k)
  movedVal := fun active => active = false
  dropRel := fun k active k' => k' = (if active then k - 1 else k)
  wf_moved := wf_moved_scopedCounter pCnt hp
  drop_moved_noop := drop_moved_scopedCounter
  copyRel? := none

/-- Logical state of an allocator-backed dynamic buffer `dyn_buffer<T>`. -/
structure DynBufState (α : Type) where
  buf    : BitVec 64
  cap    : Nat
  bufCap : Nat
  xs     : List α

/-- Backing heap payload of `dyn_buffer<T>`: `emp` when null, else `arrayBy` prefix + trailing
usable capacity `region` up to `st.bufCap`. -/
def DynBufPayload {α : Type} (R : BytesRep α) (st : DynBufState α) : Mem 64 → Prop :=
  if st.buf = 0#64 then emp
  else
    arrayBy R.toRep st.buf st.xs ⋆
      region (st.buf + BitVec.ofNat 64 (R.size * st.xs.length))
        (st.bufCap - R.size * st.xs.length)

/-- 32-byte 4-field `cell64` header of `dyn_buffer<T>` (`m_heap, m_data, m_len, m_cap`). -/
def dynBufHdrCells {α : Type} (h : BitVec 64) (p : BitVec 64) (st : DynBufState α) :
    Mem 64 → Prop :=
  cell64 p h ⋆
    cell64 (p + 8#64) st.buf ⋆
    cell64 (p + 16#64) (BitVec.ofNat 64 st.xs.length) ⋆
    cell64 (p + 24#64) (BitVec.ofNat 64 st.cap)

/-- Pure well-formedness linking `DynBufState α` to `live : LiveAllocMap`. -/
def DynBufWf {α : Type} (R : BytesRep α) (live : LiveAllocMap) (st : DynBufState α) : Prop :=
  st.xs.length ≤ st.cap ∧
  st.cap < 2 ^ 64 ∧
  (if st.buf = 0#64 then st.cap = 0 ∧ st.bufCap = 0 ∧ st.xs = []
   else 0 < st.cap ∧ R.size * st.cap ≤ st.bufCap ∧
        st.buf.toNat + st.bufCap < 2 ^ 64 ∧ live st.buf = some st.bufCap)

/-- Spatial in-memory predicate of `dyn_buffer<T>` at `p`. -/
def dynBufAtPtr {α : Type} (R : BytesRep α) (h : BitVec 64)
    (p : BitVec 64) (st : DynBufState α) : Mem 64 → Prop :=
  dynBufHdrCells h p st ⋆ DynBufPayload R st

/-- Spatial SROA 4-register argument predicate of `dyn_buffer<T>`. -/
def dynBufArgPred {α : Type} (R : BytesRep α) (h : BitVec 64)
    (vs : Tup Val [i64, i64, i64, i64]) (st : DynBufState α) : Mem 64 → Prop :=
  pureSep (vs.1 = h ∧ vs.2.1 = st.buf ∧
    vs.2.2.1 = BitVec.ofNat 64 st.xs.length ∧
    vs.2.2.2.1 = BitVec.ofNat 64 st.cap) ⋆
  DynBufPayload R st

/-- 4-GPR `.sroa [i64, i64, i64, i64]` `OwnedRep` for `dyn_buffer<T>` over any `BytesRep α` and
allocator invariant `heapInv : LiveAllocMap → Mem 64 → Prop`. -/
def dynBufOwnedRep {α : Type} (R : BytesRep α) (h : BitVec 64)
    (heapInv : LiveAllocMap → Mem 64 → Prop) :
    OwnedRep (DynBufState α) LiveAllocMap where
  rep := {
    size := 32
    align := 8
    abi := .sroa [i64, i64, i64, i64]
    atPtr := dynBufAtPtr R h
    argPred := dynBufArgPred R h
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := ⟨4, rfl⟩
    memOnly_argPred := fun hm _ _ => nomatch_sroa_memOnly hm
  }
  res := heapInv
  wf := DynBufWf R
  movedVal := fun st => st.buf = 0#64 ∧ st.cap = 0 ∧ st.bufCap = 0 ∧ st.xs = []
  dropRel := fun live st live' =>
    live' = (if st.buf = 0#64 then live else live.erase st.buf)
  wf_moved := fun live st hm => wf_moved_dynBuf R live st.buf st.cap st.bufCap st.xs hm
  drop_moved_noop := fun live st hm => drop_moved_dynBuf live st.buf hm.1
  copyRel? := none

/-- Logical model of 48-byte `.memOnly` RAII buffer `MemDynBuf<T>`. -/
structure MemDynBufState (α : Type) where
  core : DynBufState α
  tag0 : BitVec 64
  tag1 : BitVec 64

/-- 48-byte 6-field `cell64` header of `.memOnly` `MemDynBuf<T>`. -/
def memDynBufHdrCells {α : Type} (h : BitVec 64) (p : BitVec 64) (st : MemDynBufState α) :
    Mem 64 → Prop :=
  dynBufHdrCells h p st.core ⋆
    cell64 (p + 32#64) st.tag0 ⋆
    cell64 (p + 40#64) st.tag1

/-- Spatial in-memory predicate of 48-byte `.memOnly` `MemDynBuf<T>` at `p`. -/
def memDynBufAtPtr {α : Type} (R : BytesRep α) (h : BitVec 64)
    (p : BitVec 64) (st : MemDynBufState α) : Mem 64 → Prop :=
  memDynBufHdrCells h p st ⋆ DynBufPayload R st.core

/-- 48-byte `.memOnly` `OwnedRep` for `MemDynBuf<T>` exercising `dtorMemSpec` and `movePtrSpec`. -/
def memDynBufOwnedRep {α : Type} (R : BytesRep α) (h : BitVec 64)
    (heapInv : LiveAllocMap → Mem 64 → Prop) :
    OwnedRep (MemDynBufState α) LiveAllocMap where
  rep := {
    size := 48
    align := 8
    abi := .memOnly
    atPtr := memDynBufAtPtr R h
    argPred := fun vs st => memDynBufAtPtr R h vs.1 st
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := ⟨6, rfl⟩
    memOnly_argPred := memOnly_argPred_refl (memDynBufAtPtr R h)
  }
  res := heapInv
  wf := fun live st => DynBufWf R live st.core
  movedVal := fun st =>
    st.core.buf = 0#64 ∧ st.core.cap = 0 ∧ st.core.bufCap = 0 ∧ st.core.xs = []
  dropRel := fun live st live' =>
    live' = (if st.core.buf = 0#64 then live else live.erase st.core.buf)
  wf_moved := fun live st hm =>
    wf_moved_dynBuf R live st.core.buf st.core.cap st.core.bufCap st.core.xs hm
  drop_moved_noop := fun live st hm => drop_moved_dynBuf live st.core.buf hm.1
  copyRel? := none

/-- Polymorphic contract for `dyn_buffer<T>(void * heap, u64 cap)` returning 4 SROA registers
(covers `cap = 0`, OOM `buf = 0`, and successful allocation `live.insert buf bufCap`). -/
def dynBufNewSpec {α : Type} (R : BytesRep α)
    (heapInv : BitVec 64 → LiveAllocMap → Mem 64 → Prop) :
    Spec [i64, i64] [i64, i64, i64, i64] :=
  fun (h, capW, ()) m Q _ =>
    ∃ (live : LiveAllocMap) (R_fr : Mem 64 → Prop),
      (heapInv h live ⋆ R_fr) m ∧
      ∀ r m',
        (∃ (st : DynBufState α) (live' : LiveAllocMap),
          st.xs = [] ∧
          DynBufWf R live' st ∧
          ((st.buf = 0#64 ∧ st.cap = 0 ∧ st.bufCap = 0 ∧ live' = live) ∨
           (st.buf ≠ 0#64 ∧ st.cap = capW.toNat ∧ live st.buf = none ∧
            live' = live.insert st.buf st.bufCap)) ∧
          (heapInv h live' ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred r st ⋆ R_fr) m') →
        Q r m'

/-- Polymorphic contract for SROA value-chaining `dyn_buffer<T>::push` (`(b, v) ↦ b'`). -/
def dynBufPushSroaSpec {α : Type} (R : BytesRep α)
    (heapInv : BitVec 64 → LiveAllocMap → Mem 64 → Prop) :
    Spec ([i64, i64, i64, i64] ++ R.abi.valTys) [i64, i64, i64, i64] :=
  fun args m Q _ =>
    let (bArgs, vArgs) := Tup.split (as := [i64, i64, i64, i64]) args
    let h := bArgs.1
    ∃ (live : LiveAllocMap) (st : DynBufState α) (v : α) (R_fr : Mem 64 → Prop),
      DynBufWf R live st ∧
      (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs st ⋆
        R.argPred vArgs v ⋆ R_fr) m ∧
      ∀ bArgs' m',
        let st' : DynBufState α :=
          { st with xs := if st.xs.length < st.cap then st.xs ++ [v] else st.xs }
        (DynBufWf R live st' ∧
          (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs' st' ⋆
            R.argPred vArgs v ⋆ R_fr) m') →
        Q bArgs' m'

/-- Polymorphic contract for SROA value-chaining `dyn_buffer<T>::pop` (`b ↦ b'`). -/
def dynBufPopSroaSpec {α : Type} (R : BytesRep α)
    (heapInv : BitVec 64 → LiveAllocMap → Mem 64 → Prop) :
    Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun bArgs m Q _ =>
    let h := bArgs.1
    ∃ (live : LiveAllocMap) (st : DynBufState α) (R_fr : Mem 64 → Prop),
      DynBufWf R live st ∧
      (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs st ⋆ R_fr) m ∧
      ∀ bArgs' m',
        let st' : DynBufState α :=
          { st with xs := if 0 < st.xs.length then st.xs.dropLast else st.xs }
        (DynBufWf R live st' ∧
          (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs' st' ⋆
            R_fr) m') →
        Q bArgs' m'

/-- Polymorphic contract for SROA value-chaining `dyn_buffer<T>::clear` (`b ↦ b'`, `xs ↦ []`).
-/
def dynBufClearSroaSpec {α : Type} (R : BytesRep α)
    (heapInv : BitVec 64 → LiveAllocMap → Mem 64 → Prop) :
    Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun bArgs m Q _ =>
    let h := bArgs.1
    ∃ (live : LiveAllocMap) (st : DynBufState α) (R_fr : Mem 64 → Prop),
      DynBufWf R live st ∧
      (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs st ⋆ R_fr) m ∧
      ∀ bArgs' m',
        let st' : DynBufState α := { st with xs := [] }
        (DynBufWf R live st' ∧
          (heapInv h live ⋆ (dynBufOwnedRep R h (heapInv h)).rep.argPred bArgs' st' ⋆
            R_fr) m') →
        Q bArgs' m'

/-- Polymorphic contract for pointer-receiver `dyn_buffer<T>::push` (`b->push(v)` /
`b->push_ref(v)`) across `.regHandle`, `.sroa`, and `.memOnly` element types `R`. -/
def dynBufPushPtrSpec {α : Type} (R : BytesRep α) (h : BitVec 64)
    (heapInv : LiveAllocMap → Mem 64 → Prop) :
    Spec (i64 :: R.abi.valTys) [.bool] :=
  fun args m Q _ =>
    let pBuf := args.1
    let vArgs := args.2
    let O := dynBufOwnedRep R h heapInv
    ∃ (live : LiveAllocMap) (st : DynBufState α) (v : α) (R_fr : Mem 64 → Prop),
      DynBufWf R live st ∧
      (heapInv live ⋆ O.rep.atPtr pBuf st ⋆ R.argPred vArgs v ⋆ R_fr) m ∧
      ∀ ok m',
        let st' : DynBufState α :=
          { st with xs := if st.xs.length < st.cap then st.xs ++ [v] else st.xs }
        (ok = decide (st.xs.length < st.cap) ∧
          DynBufWf R live st' ∧
          (heapInv live ⋆ O.rep.atPtr pBuf st' ⋆ R.argPred vArgs v ⋆ R_fr) m') →
        Q (ok, ()) m'

/-- Polymorphic contract for pointer-receiver `dyn_buffer<T>::get` / `get_out` across all ABIs. -/
def dynBufGetPtrSpec {α : Type} (R : BytesRep α) (h : BitVec 64)
    (heapInv : LiveAllocMap → Mem 64 → Prop) :
    Spec (i64 :: i64 :: R.abi.outParamTys) R.abi.retTys :=
  fun args m Q _ =>
    let pBuf := args.1
    let idx := args.2.1
    let outs := args.2.2
    let O := dynBufOwnedRep R h heapInv
    ∃ (live : LiveAllocMap) (st : DynBufState α) (R_fr : Mem 64 → Prop),
      DynBufWf R live st ∧
      idx.toNat < st.xs.length ∧
      (heapInv live ⋆ O.rep.atPtr pBuf st ⋆ R.toRep.outSlot outs ⋆ R_fr) m ∧
      ∀ r m',
        R.toRep.retPost (R.toRep.outPtrOf outs)
          (fun a => pureSep (st.xs[idx.toNat]? = some a) ⋆
            heapInv live ⋆ O.rep.atPtr pBuf st ⋆ R_fr) r m' →
        Q r m'

end

/-! ## 3. Zero-Meta `LiveAllocMap`, `RaiiStack`, and `DynBufPayload` Kernel Theorems -/

public section

@[simp] theorem LiveAllocMap.insert_self (L : LiveAllocMap) (p : BitVec 64) (cap : Nat) :
    (L.insert p cap) p = some cap := by
  simp [LiveAllocMap.insert]

@[simp] theorem LiveAllocMap.insert_ne (L : LiveAllocMap) {p q : BitVec 64} (h : q ≠ p)
    (cap : Nat) : (L.insert p cap) q = L q := by
  simp [LiveAllocMap.insert, h]

@[simp] theorem LiveAllocMap.erase_self (L : LiveAllocMap) (p : BitVec 64) :
    (L.erase p) p = none := by
  simp [LiveAllocMap.erase]

@[simp] theorem LiveAllocMap.erase_ne (L : LiveAllocMap) {p q : BitVec 64} (h : q ≠ p) :
    (L.erase p) q = L q := by
  simp [LiveAllocMap.erase, h]

theorem LiveAllocMap.erase_insert_of_none {L : LiveAllocMap} {p : BitVec 64} {cap : Nat}
    (h : L p = none) : (L.insert p cap).erase p = L := by
  funext q
  by_cases hq : q = p <;> simp [LiveAllocMap.erase, LiveAllocMap.insert, hq, h]

theorem LiveAllocMap.erase_two_lifo_of_none {L : LiveAllocMap} {p₁ p₂ : BitVec 64}
    {c₁ c₂ : Nat} (h₁ : L p₁ = none) (h₂ : (L.insert p₁ c₁) p₂ = none) :
    (((L.insert p₁ c₁).insert p₂ c₂).erase p₂).erase p₁ = L := by
  rw [LiveAllocMap.erase_insert_of_none h₂, LiveAllocMap.erase_insert_of_none h₁]

@[simp] theorem OwnedRep.condOwned_true {α ρ : Type} (O : OwnedRep α ρ)
    (vs : Tup Val O.rep.abi.valTys) (a : α) :
    O.condOwned true vs a = O.rep.argPred vs a :=
  rfl

@[simp] theorem OwnedRep.condOwned_false {α ρ : Type} (O : OwnedRep α ρ)
    (vs : Tup Val O.rep.abi.valTys) (a : α) :
    O.condOwned false vs a = emp :=
  rfl

@[simp] theorem OwnedRep.condDropRel_true {α ρ : Type} (O : OwnedRep α ρ)
    (r : ρ) (a : α) (r' : ρ) :
    O.condDropRel true r a r' ↔ O.dropRel r a r' :=
  Iff.rfl

@[simp] theorem OwnedRep.condDropRel_false {α ρ : Type} (O : OwnedRep α ρ)
    (r : ρ) (a : α) (r' : ρ) :
    O.condDropRel false r a r' ↔ r' = r :=
  Iff.rfl

theorem RaiiStack.wf_of_allMoved {ρ : Type} (r : ρ) :
    (st : RaiiStack ρ) → st.allMoved → st.wf r
  | .nil, _ => trivial
  | .cons O a _ rest, ⟨hm, hrest⟩ => ⟨O.wf_moved r a hm, rest.wf_of_allMoved r hrest⟩

theorem RaiiStack.unwind_allMoved_refl {ρ : Type} (r : ρ) :
    (st : RaiiStack ρ) → st.allMoved → st.unwindRel r r
  | .nil, _ => rfl
  | .cons O a _ rest, ⟨hm, hrest⟩ =>
    ⟨r, O.drop_moved_noop r a hm, rest.unwind_allMoved_refl r hrest⟩

theorem RaiiStack.unwind_two_lifo {ρ : Type} {α₁ α₂ : Type}
    (O₁ : OwnedRep α₁ ρ) (O₂ : OwnedRep α₂ ρ)
    (a₁ : α₁) (a₂ : α₂) (P₁ P₂ : Mem 64 → Prop)
    {r₀ r₁ r₂ : ρ} (h₂ : O₂.dropRel r₀ a₂ r₁) (h₁ : O₁.dropRel r₁ a₁ r₂) :
    (RaiiStack.cons O₂ a₂ P₂ (.cons O₁ a₁ P₁ .nil)).unwindRel r₀ r₂ :=
  ⟨r₁, h₂, ⟨r₂, h₁, rfl⟩⟩

theorem RaiiStack.unwind_cons {ρ α : Type} (O : OwnedRep α ρ) (a : α) (P : Mem 64 → Prop)
    (rest : RaiiStack ρ) {r₀ r₁ r₂ : ρ}
    (hHead : O.dropRel r₀ a r₁) (hTail : rest.unwindRel r₁ r₂) :
    (RaiiStack.cons O a P rest).unwindRel r₀ r₂ :=
  ⟨r₁, hHead, hTail⟩

theorem RaiiStack.unwind_append {ρ : Type} (xs ys : RaiiStack ρ) {r₀ r₁ r₂ : ρ}
    (h₁ : xs.unwindRel r₀ r₁) (h₂ : ys.unwindRel r₁ r₂) :
    (xs.append ys).unwindRel r₀ r₂ := by
  induction xs generalizing r₀ with
  | nil =>
    cases h₁
    exact h₂
  | cons O a P rest ih =>
    rcases h₁ with ⟨rm, hDrop, hRest⟩
    exact ⟨rm, hDrop, ih hRest⟩

theorem RaiiStack.unwind_of_allocChain {ρ : Type} {st : RaiiStack ρ} {r₀ rₙ : ρ}
    (h : RaiiStack.AllocChain r₀ st rₙ) : st.unwindRel rₙ r₀ := by
  induction h with
  | nil => rfl
  | cons _ hDrop _ ih => exact ⟨_, hDrop, ih⟩

theorem RaiiStack.zero_leak_of_alloc_unwind {ρ : Type} {st : RaiiStack ρ} {r₀ rₙ r' : ρ}
    (hChain : RaiiStack.AllocChain r₀ st rₙ) (hUnwind : st.unwindRel rₙ r') :
    r' = r₀ := by
  induction hChain generalizing r' with
  | nil => exact hUnwind
  | cons _ _ hDet ih =>
    rcases hUnwind with ⟨rm, hDrop, hTail⟩
    rw [hDet rm hDrop] at hTail
    exact ih hTail

theorem RaiiStack.allocChain_moved {ρ α : Type} (O : OwnedRep α ρ) (a : α)
    (P : Mem 64 → Prop) {rest : RaiiStack ρ} {r₀ r₁ : ρ}
    (hRest : RaiiStack.AllocChain r₀ rest r₁)
    (hm : O.movedVal a) (hDet : ∀ r', O.dropRel r₁ a r' → r' = r₁) :
    RaiiStack.AllocChain r₀ (.cons O a P rest) r₁ :=
  .cons hRest (O.drop_moved_noop r₁ a hm) hDet

theorem DropSeqRel.append {α ρ : Type} {O : OwnedRep α ρ}
    {xs ys : List α} {r₀ r₁ r₂ : ρ}
    (h₁ : DropSeqRel O r₀ xs r₁) (h₂ : DropSeqRel O r₁ ys r₂) :
    DropSeqRel O r₀ (xs ++ ys) r₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hd _ ih => exact .cons hd (ih h₂)

theorem DropSeqRel.allMoved_refl {α ρ : Type} (O : OwnedRep α ρ) (r : ρ) :
    (xs : List α) → (∀ x ∈ xs, O.movedVal x) → DropSeqRel O r xs r
  | [], _ => .nil
  | x :: xs, hm =>
    .cons (O.drop_moved_noop r x (hm x (.head xs)))
      (DropSeqRel.allMoved_refl O r xs (fun y hy => hm y (.tail x hy)))

@[simp] theorem OwnedRep.dropArrayRel_nil {α ρ : Type} (O : OwnedRep α ρ) (r : ρ) :
    O.dropArrayRel r [] r :=
  .nil

theorem OwnedRep.dropArrayRel_snoc {α ρ : Type} (O : OwnedRep α ρ)
    {xs : List α} {x : α} {r₀ r₁ r₂ : ρ}
    (hLast : O.dropRel r₀ x r₁) (hPrefix : O.dropArrayRel r₁ xs r₂) :
    O.dropArrayRel r₀ (xs ++ [x]) r₂ := by
  dsimp only [OwnedRep.dropArrayRel] at hPrefix ⊢
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact .cons hLast hPrefix

theorem OwnedRep.dropArrayRel_allMoved_refl {α ρ : Type} (O : OwnedRep α ρ)
    (r : ρ) (xs : List α) (hm : ∀ x ∈ xs, O.movedVal x) :
    O.dropArrayRel r xs r :=
  DropSeqRel.allMoved_refl O r xs.reverse (fun x hx => hm x (List.mem_reverse.mp hx))

theorem DynBufWf.buf_ne_zero_of_lt {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) (hlt : st.xs.length < st.cap) :
    st.buf ≠ 0#64 := by
  intro h0
  rcases hwf with ⟨_, _, hif⟩
  simp only [h0, ↓reduceIte] at hif
  omega

theorem DynBufWf.len_toNat {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) :
    (BitVec.ofNat 64 st.xs.length).toNat = st.xs.length := by
  have hlt : st.xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hwf.1 hwf.2.1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem DynBufWf.cap_toNat {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) :
    (BitVec.ofNat 64 st.cap).toNat = st.cap := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.2.1]

theorem DynBufWf.fits {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) (hne : st.buf ≠ 0#64) :
    R.toRep.Fits st.buf st.cap := by
  rcases hwf with ⟨_, _, hif⟩
  simp only [hne, ↓reduceIte] at hif
  rcases hif with ⟨_, hmul, haddr, _⟩
  exact ⟨by omega, by omega⟩

theorem DynBufWf.fits_xs {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) :
    R.toRep.Fits st.buf st.xs.length := by
  by_cases h0 : st.buf = 0#64
  · rcases hwf with ⟨_, _, hif⟩
    simp only [h0, ↓reduceIte] at hif
    rcases hif with ⟨_, _, hxs⟩
    simp [Rep.Fits, h0, hxs]
  · exact (hwf.fits h0).mono_le hwf.1

theorem DynBufWf.slot_ptr_eq {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) (hlt : st.xs.length < st.cap) :
    st.buf + BitVec.ofNat 64 st.xs.length * BitVec.ofNat 64 R.size =
      st.buf + BitVec.ofNat 64 (R.size * st.xs.length) := by
  have hne := hwf.buf_ne_zero_of_lt hlt
  have hfits := hwf.fits hne
  have htn := hwf.len_toNat
  have hptr := hfits.ptr_index_eq (i := BitVec.ofNat 64 st.xs.length) (by rw [htn]; exact hlt)
  rwa [htn] at hptr

theorem DynBufWf.push {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (v : α) (hwf : DynBufWf R live st) (hlt : st.xs.length < st.cap) :
    DynBufWf R live { st with xs := st.xs ++ [v] } := by
  have hne := hwf.buf_ne_zero_of_lt hlt
  rcases hwf with ⟨_, hcap, hif⟩
  simp only [hne, ↓reduceIte] at hif
  dsimp only [DynBufWf]
  refine ⟨by rw [List.length_append, List.length_singleton]; omega, hcap, ?_⟩
  simp only [hne, ↓reduceIte]
  exact hif

private theorem list_length_dropLast_le {α : Type} (xs : List α) :
    xs.dropLast.length ≤ xs.length := by
  rw [List.length_dropLast]
  exact Nat.sub_le xs.length 1

theorem DynBufWf.pop {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) :
    DynBufWf R live { st with xs := st.xs.dropLast } := by
  rcases hwf with ⟨hlen, hcap, hif⟩
  refine ⟨Nat.le_trans (list_length_dropLast_le st.xs) hlen, hcap, ?_⟩
  by_cases hb : st.buf = 0#64
  · simp only [hb, ↓reduceIte] at hif ⊢
    rcases hif with ⟨hc, hbc, hxs⟩
    exact ⟨hc, hbc, by simp [hxs]⟩
  · simp only [hb, ↓reduceIte] at hif ⊢
    exact hif

theorem DynBufWf.clear {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) :
    DynBufWf R live { st with xs := [] } := by
  rcases hwf with ⟨_, hcap, hif⟩
  refine ⟨Nat.zero_le st.cap, hcap, ?_⟩
  by_cases hb : st.buf = 0#64
  · simp only [hb, ↓reduceIte] at hif ⊢
    exact ⟨hif.1, hif.2.1, trivial⟩
  · simp only [hb, ↓reduceIte] at hif ⊢
    exact hif

theorem dynBufWf_moved_empty {α : Type} (R : BytesRep α) (live : LiveAllocMap) :
    DynBufWf R live { buf := 0#64, cap := 0, bufCap := 0, xs := [] } :=
  wf_moved_dynBuf R live 0#64 0 0 [] ⟨rfl, rfl, rfl, rfl⟩

theorem dynBufWf_of_calloc {α : Type} (R : BytesRep α) (live : LiveAllocMap)
    {p : BitVec 64} {cap bufCap : Nat}
    (hne : p ≠ 0#64) (hcapPos : 0 < cap) (hcapLt : cap < 2 ^ 64)
    (hsz : cap * R.size ≤ bufCap) (haddr : p.toNat + bufCap < 2 ^ 64) :
    DynBufWf R (live.insert p bufCap) { buf := p, cap := cap, bufCap := bufCap, xs := [] } := by
  refine ⟨Nat.zero_le cap, hcapLt, ?_⟩
  simp only [hne, ↓reduceIte, LiveAllocMap.insert_self]
  exact ⟨hcapPos, Nat.mul_comm R.size cap ▸ hsz, haddr, trivial⟩

theorem buf_ne_zero_of_idx {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} {k : Nat} (hwf : DynBufWf R live st) (hk : k < st.xs.length) :
    st.buf ≠ 0#64 := fun h0 => by
  rcases hwf with ⟨_, _, hif⟩
  simp only [h0, ↓reduceIte] at hif
  rw [hif.2.2] at hk
  exact Nat.not_lt_zero k hk

theorem dynBufArgPred_moved_intro {α : Type} (R : BytesRep α) (h : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : F m) :
    (dynBufArgPred R h (h, 0#64, 0#64, 0#64, ())
      { buf := 0#64, cap := 0, bufCap := 0, xs := [] } ⋆ F) m := by
  dsimp only [dynBufArgPred, DynBufPayload]
  rw [sep_assoc, pureSep_sep_l]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [↓reduceIte, emp_sep]; exact hm

theorem extract_dynBufArgPred {α : Type} {R : BytesRep α} {h : BitVec 64}
    {vs : Tup Val [i64, i64, i64, i64]} {st : DynBufState α}
    {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ dynBufArgPred R h vs st ⋆ B) m) :
    (vs.1 = h ∧ vs.2.1 = st.buf ∧ vs.2.2.1 = BitVec.ofNat 64 st.xs.length ∧
      vs.2.2.2.1 = BitVec.ofNat 64 st.cap) ∧
    (A ⋆ DynBufPayload R st ⋆ B) m := by
  dsimp only [dynBufArgPred] at hm
  rw [← sep_assoc A, sep_comm A (pureSep _), sep_assoc (pureSep _), sep_assoc (pureSep _),
    pureSep_sep_l] at hm
  exact ⟨hm.1, hm.2⟩

theorem DynBufPayload.of_zero_bytes {α : Type} (R : BytesRep α)
    {buf : BitVec 64} {cap bufCap : Nat} (hne : buf ≠ 0#64) {m : Mem 64}
    (hm : bytes buf (List.replicate bufCap 0) m) :
    DynBufPayload R { buf := buf, cap := cap, bufCap := bufCap, xs := [] } m := by
  dsimp only [DynBufPayload]
  simp only [hne, ↓reduceIte, arrayBy_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero,
    Nat.sub_zero, emp_sep]
  exact ⟨List.replicate bufCap 0, List.length_replicate, hm.symm⟩

theorem DynBufPayload.of_zero_bytes_frame {α : Type} (R : BytesRep α)
    {buf : BitVec 64} {cap bufCap : Nat} (hne : buf ≠ 0#64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes buf (List.replicate bufCap 0) ⋆ F) m) :
    (DynBufPayload R { buf := buf, cap := cap, bufCap := bufCap, xs := [] } ⋆ F) m :=
  sep_mono (fun _ => DynBufPayload.of_zero_bytes R hne) hm

theorem dynBufArgPred_alloc_intro {α : Type} (R : BytesRep α) (h p capW : BitVec 64)
    (bufCap : Nat) (hne : p ≠ 0#64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p (List.replicate bufCap 0) ⋆ F) m) :
    (dynBufArgPred R h (h, p, 0#64, capW, ())
      { buf := p, cap := capW.toNat, bufCap := bufCap, xs := [] } ⋆ F) m := by
  have hmPay : (DynBufPayload R
      { buf := p, cap := capW.toNat, bufCap := bufCap, xs := [] } ⋆ F) m :=
    DynBufPayload.of_zero_bytes_frame R hne hm
  dsimp only [dynBufArgPred]
  rw [sep_assoc, pureSep_sep_l]
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, hmPay⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem DynBufPayload.to_region {α : Type} (R : BytesRep α) {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) (hne : st.buf ≠ 0#64)
    {m : Mem 64} (hm : DynBufPayload R st m) :
    region st.buf st.bufCap m ∧ live st.buf = some st.bufCap := by
  rcases hwf with ⟨hle, _, hif⟩
  simp only [hne, ↓reduceIte] at hif
  rcases hif with ⟨_, hcapBytes, haddr, hlive⟩
  dsimp only [DynBufPayload] at hm
  simp only [hne, ↓reduceIte] at hm
  have hxLe : R.size * st.xs.length ≤ st.bufCap :=
    Nat.le_trans (Nat.mul_le_mul_left R.size hle) hcapBytes
  have hbcFit : st.bufCap ≤ 2 ^ 64 := by omega
  have hxFit : R.size * st.xs.length ≤ 2 ^ 64 := Nat.le_trans hxLe hbcFit
  have hmReg : (region st.buf (R.size * st.xs.length) ⋆
      region (st.buf + BitVec.ofNat 64 (R.size * st.xs.length))
        (st.bufCap - R.size * st.xs.length)) m :=
    sep_mono (fun _ => arrayBy_to_region R hxFit) hm
  rw [← region_split_add st.buf (R.size * st.xs.length)
      (st.bufCap - R.size * st.xs.length) (by omega),
    Nat.add_sub_of_le hxLe] at hmReg
  exact ⟨hmReg, hlive⟩

theorem DynBufPayload.to_region_frame {α : Type} (R : BytesRep α) {live : LiveAllocMap}
    {st : DynBufState α} (hwf : DynBufWf R live st) (hne : st.buf ≠ 0#64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (DynBufPayload R st ⋆ F) m) :
    (region st.buf st.bufCap ⋆ F) m ∧ live st.buf = some st.bufCap := by
  obtain ⟨m₁, m₂, hu, hd, hp, hf⟩ := sep_iff.mp hm
  obtain ⟨hreg, hlive⟩ := DynBufPayload.to_region R hwf hne hp
  exact ⟨sep_iff.mpr ⟨m₁, m₂, hu, hd, hreg, hf⟩, hlive⟩

theorem discharge_dynBuf_dtor_c0_free {α : Type} (R : BytesRep α)
    (heapInv : LiveAllocMap → Mem 64 → Prop)
    {Γ : Env} {X : XPost} {Q : Post []} {h : BitVec 64}
    {live : LiveAllocMap} {st : DynBufState α} {R_fr : Mem 64 → Prop} {m : Mem 64}
    (hFree : ∀ (cap : Nat),
      live st.buf = some cap →
      (heapInv live ⋆ region st.buf cap ⋆ R_fr) m →
      (∀ m', (heapInv (live.erase st.buf) ⋆ R_fr) m' → Q () m') →
      Γ "c0_free" [i64, i64] [] (h, st.buf, ()) m Q X)
    (hwf : DynBufWf R live st) (hne : st.buf ≠ 0#64)
    (hm : (heapInv live ⋆ DynBufPayload R st ⋆ R_fr) m)
    (hQ : ∀ live' m',
      live' = (if st.buf = 0#64 then live else live.erase st.buf) →
      (heapInv live' ⋆ R_fr) m' → Q () m') :
    Γ "c0_free" [i64, i64] [] (h, st.buf, ()) m Q X := by
  rw [sep_comm (heapInv live), sep_assoc] at hm
  obtain ⟨hmReg, hlive⟩ := DynBufPayload.to_region_frame R hwf hne hm
  have hmFree : (heapInv live ⋆ region st.buf st.bufCap ⋆ R_fr) m := by
    rw [← sep_assoc, sep_comm (region st.buf st.bufCap)] at hmReg
    exact hmReg
  exact hFree st.bufCap hlive hmFree fun m' hm' =>
    hQ (live.erase st.buf) m' (by simp [hne]) hm'

theorem DynBufPayload.open_push_slot_frame {α : Type} (R : BytesRep α) {live : LiveAllocMap}
    {st : DynBufState α} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : DynBufWf R live st) (hlt : st.xs.length < st.cap)
    (hm : (DynBufPayload R st ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (st.buf + BitVec.ofNat 64 (R.size * st.xs.length)) slot ⋆
        (arrayBy R.toRep st.buf st.xs ⋆
          region (st.buf + BitVec.ofNat 64 (R.size * (st.xs.length + 1)))
            (st.bufCap - R.size * (st.xs.length + 1)) ⋆ F)) m := by
  have hne := hwf.buf_ne_zero_of_lt hlt
  rcases hwf with ⟨_, _, hif⟩
  simp only [hne, ↓reduceIte] at hif
  rcases hif with ⟨_, hcapBytes, haddr, _⟩
  dsimp only [DynBufPayload] at hm
  simp only [hne, ↓reduceIte] at hm
  have h1 : R.size * (st.xs.length + 1) ≤ st.bufCap :=
    Nat.le_trans (Nat.mul_le_mul_left R.size hlt) hcapBytes
  have hrem : st.bufCap - R.size * st.xs.length =
      R.size + (st.bufCap - R.size * (st.xs.length + 1)) := by
    rw [Nat.mul_add, Nat.mul_one] at h1 ⊢
    omega
  have hremFit : R.size + (st.bufCap - R.size * (st.xs.length + 1)) ≤ 2 ^ 64 := by omega
  have hmSplit : (region (st.buf + BitVec.ofNat 64 (R.size * st.xs.length)) R.size ⋆
      (arrayBy R.toRep st.buf st.xs ⋆
        region (st.buf + BitVec.ofNat 64 (R.size * (st.xs.length + 1)))
          (st.bufCap - R.size * (st.xs.length + 1)) ⋆ F)) m := by
    rw [hrem, region_split_add _ R.size _ hremFit, BitVec.add_assoc, ← BitVec.ofNat_add,
      show R.size * st.xs.length + R.size = R.size * (st.xs.length + 1) by
        rw [Nat.mul_add, Nat.mul_one]] at hm
    exact sep_cast hm (by ac_rfl)
  exact R.of_region_frame hmSplit hSurj

theorem DynBufPayload.close_push_slot_frame {α : Type} (R : BytesRep α) {live : LiveAllocMap}
    {st : DynBufState α} {v : α} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : DynBufWf R live st) (hlt : st.xs.length < st.cap)
    (hm : (R.atPtr (st.buf + BitVec.ofNat 64 (R.size * st.xs.length)) v ⋆
      (arrayBy R.toRep st.buf st.xs ⋆
        region (st.buf + BitVec.ofNat 64 (R.size * (st.xs.length + 1)))
          (st.bufCap - R.size * (st.xs.length + 1)) ⋆ F)) m) :
    (DynBufPayload R { st with xs := st.xs ++ [v] } ⋆ F) m := by
  have hne := hwf.buf_ne_zero_of_lt hlt
  dsimp only [DynBufPayload]
  simp only [hne, ↓reduceIte, List.length_append, List.length_singleton]
  rw [arrayBy_append_singleton]
  exact sep_cast hm (by ac_rfl)

theorem region48_open_cells6_frame {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ F) m) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
      ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
          cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) ⋆ F) m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_arrayBy_frame BytesRep.u64 6 (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  refine ⟨w0, w1, w2, w3, w4, w5, ?_⟩
  have heq : arrayBy Rep.u64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
    dsimp only [arrayBy, BytesRep.u64, BytesRep.scalar, Ty.bytes]
    simp only [BitVec.add_assoc, sep_emp]
    ac_rfl
  rwa [heq] at harr

theorem cells6_to_region48_frame {p : BitVec 64} {w0 w1 w2 w3 w4 w5 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) ⋆ F) m) :
    (region p 48 ⋆ F) m := by
  have heq : arrayBy Rep.u64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
    dsimp only [arrayBy, BytesRep.u64, BytesRep.scalar, Ty.bytes]
    simp only [BitVec.add_assoc, sep_emp]
    ac_rfl
  rw [← heq] at hm
  exact arrayBy_to_region_frame BytesRep.u64
    (xs := [w0, w1, w2, w3, w4, w5])
    (by change 8 * 6 ≤ 2 ^ 64; decide) hm

end

end LeanQbe.T.Rep
