/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL `CBB` Builder (`Spec.Crypto.Bytestring.Cbb`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `14` functions in `Src/Crypto/Bytestring/Cbb.lean` (`crypto/bytestring/cbb.cc`):
- `bsslCbbInitFixedSpec` (`bssl_cbb_init_fixed`)
- `bsslCbbGetBaseSpec` (`cbb_get_base`), `bsslCbbOnErrorSpec` (`cbb_on_error`)
- `bsslCbbFlushSpec` (`bssl_cbb_flush`), `bsslCbbDiscardChildSpec` (`bssl_cbb_discard_child`)
- `bsslCbbAddLenPrefixedSpec` (`cbb_add_length_prefixed`),
  `bsslCbbAddU{8,16,24}LenPrefixedSpec` (`bssl_cbb_add_u{8,16,24}_length_prefixed`)
- `bsslCbbAddBytesSpec` (`bssl_cbb_add_bytes`)
- `bsslCbbAddU{8,16,24}Spec` (`bssl_cbb_add_u{8,16,24}`)
- `bsslCbbFinishSpec` (`bssl_cbb_finish`)

Key strengthening properties:
1. Supports BOTH root `CBB`s (`is_child = 0`) AND active/detached child `CBB`s (`is_child = 1`)
   via `CbbKind`, with arbitrary-depth nested child chains (`List BsslCbbChildLink`).
2. Eliminates spatial `region 0#64 1` from `add_u{8,16,24}` using pure `nullReserved ro m1` gated
   strictly on the success branch.
3. Covers every reject path (`cbb = 0`, detached `base = 0`, `base.error ≠ 0`, `is_child ≠ 0` in
   `finish`, corrupt/ASN.1 child in `flush`, null `data`/`buf`, `v ≥ 2^24`, and capacity overflow)
   without demanding unneeded heap cells, and connects to `Ref.CbbSpec` via `cbbToRef`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, `CBB` Spatial Predicates, & `Ref.CbbSpec` Bridge -/

/-- Big-endian `k`-byte wire encoding of `v` (definitionally equal to `Crypto.CbsCbb.encodeBE`). -/
def encodeBE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => encodeBE k (v / 256) ++ [UInt8.ofNat (v % 256)]

/-- Pure null-address reservation predicate guaranteeing non-empty `.stackalloc` allocations return
a non-null pointer (`p ≠ 0#64`) without polluting the spatial heap with `region 0#64 1`. -/
def nullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-- Read-only byte slice readable from either frame `R` (disjoint from the mutated `CBB` buffer)
or disjoint `.rodata` `ro.mem`. -/
def FrameOrRoReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
    (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- 16-byte root `CBB` header (`is_child = 0`); its 32B `cbb_buffer_st` lives at `p + 16`. -/
def bsslCbbRootHdr (p nextChild : BitVec 64) : Mem 64 → Prop :=
  cell64 p nextChild ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7

/-- General 48-byte child `CBB` slot parameterized by `isChild`, `basePtr`, `offset`, `pendLen`,
and `asn1` bit (`_bf_17 := asn1.setWidth 8`). -/
def bsslCbbChildSlotRaw (p nextChild : BitVec 64) (isChild : BitVec 8)
    (basePtr offset : BitVec 64) (pendLen : BitVec 8) (asn1 : BitVec 1) : Mem 64 → Prop :=
  cell64 p nextChild ⋆ cell (t := i8) (p + 8#64) isChild ⋆ region (p + 9#64) 7 ⋆
  Eq (({ base := basePtr, offset := offset, pending_len_len := pendLen,
         _bf_17 := asn1.setWidth 8, _pad0 := 0#48 } : cbb_child_st).At (p + 16#64)) ⋆
  region (p + 40#64) 8

/-- Well-formed 48-byte child `CBB` slot (`is_child = 1`, `pending_is_asn1 = 0`). -/
def bsslCbbChildSlot (p nextChild basePtr offset : BitVec 64)
    (pendLen : BitVec 8) : Mem 64 → Prop :=
  bsslCbbChildSlotRaw p nextChild 1#8 basePtr offset pendLen 0#1

/-- Distinguishes a root `CBB` (`is_child = 0`, inline `cbb_buffer_st` at `cbbPtr + 16`) from a
child `CBB` (`is_child = 1`, `cbb_child_st` at `cbbPtr + 16` referencing `st.base`). -/
inductive CbbKind where
  | root
  | child (st : cbb_child_st)

/-- Effective `cbb_buffer_st *` address returned by `cbb_get_base(cbb)`. -/
def CbbKind.basePtr (cbbPtr : BitVec 64) : CbbKind → BitVec 64
  | .root => cbbPtr + 16#64
  | .child st => st.base

/-- Head-node spatial footprint of `cbb` (16B header for `.root`, full 48B slot for `.child`),
always disjoint from the shared `cbb_buffer_st` at `kind.basePtr cbbPtr`. -/
def CbbHeadMem (cbbPtr nextChild : BitVec 64) : CbbKind → Mem 64 → Prop
  | .root => bsslCbbRootHdr cbbPtr nextChild
  | .child st =>
    cell64 cbbPtr nextChild ⋆ cell (t := i8) (cbbPtr + 8#64) 1#8 ⋆
    region (cbbPtr + 9#64) 7 ⋆ Eq (st.At (cbbPtr + 16#64)) ⋆ region (cbbPtr + 40#64) 8

/-- Descriptor of one pending child `CBB` node in a `CBB` child chain. Defaults (`isChild := 1#8`,
`asn1 := 0#1`, `baseOverride? := none`) represent a well-formed non-ASN.1 child pointing to the
owning `cbb_buffer_st`; overriding them covers corrupt/ASN.1 child error paths in `flush`. -/
structure BsslCbbChildLink where
  ptr : BitVec 64
  offset : BitVec 64
  pendLen : BitVec 8
  isChild : BitVec 8 := 1#8
  asn1 : BitVec 1 := 0#1
  baseOverride? : Option (BitVec 64) := none
  deriving DecidableEq, Repr

/-- Stored `u.child.base` pointer of child link `c` relative to expected `basePtr`. -/
def BsslCbbChildLink.effBase (c : BsslCbbChildLink) (basePtr : BitVec 64) : BitVec 64 :=
  c.baseOverride?.getD basePtr

/-- Head `child` pointer of a child chain (`0#64` if empty, outermost child's pointer otherwise). -/
def cbbChainNext : List BsslCbbChildLink → BitVec 64
  | [] => 0#64
  | c :: _ => c.ptr

/-- Spatial footprint of an active child chain `[c₁, ..., cₖ]` (outermost `c₁` to innermost `cₖ`),
enforcing nonzero pointers and pairwise separation across arbitrary nesting depth `k ≥ 0`. -/
def CbbChildChainMem (basePtr : BitVec 64) : List BsslCbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest =>
    fun (m : Mem 64) => c.ptr ≠ 0#64 ∧
      (bsslCbbChildSlotRaw c.ptr (cbbChainNext rest) c.isChild (c.effBase basePtr)
        c.offset c.pendLen c.asn1 ⋆ CbbChildChainMem basePtr rest) m

/-- Detached child slots after a successful `bssl_cbb_flush`: every child has `child = 0#64` and
`u.child.base = 0#64`. -/
def CbbChildChainDetached : List BsslCbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest =>
    bsslCbbChildSlotRaw c.ptr 0#64 c.isChild 0#64 c.offset c.pendLen c.asn1 ⋆
      CbbChildChainDetached rest

/-- Post-discard child slots after `bssl_cbb_discard_child`: clears `child = 0#64` on every node
and clears `u.child.base = 0#64` on every node with `isChild ≠ 0#8`. -/
def CbbChildChainDiscarded (basePtr : BitVec 64) : List BsslCbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest =>
    let b' := if c.isChild ≠ 0#8 then 0#64 else c.effBase basePtr
    bsslCbbChildSlotRaw c.ptr 0#64 c.isChild b' c.offset c.pendLen c.asn1 ⋆
      CbbChildChainDiscarded basePtr rest

/-- Post-error child-slot ownership when `bssl_cbb_flush` fails midway through a child chain: each
slot retains its 48B `cbb_child_st` layout with `next` either preserved or cleared to `0#64` and
`base` either preserved or cleared to `0#64`. -/
def CbbChildChainFailMem (basePtr : BitVec 64) : List BsslCbbChildLink → Mem 64 → Prop
  | [] => emp
  | c :: rest =>
    (fun (m : Mem 64) => ∃ (next' base' : BitVec 64),
      (next' = 0#64 ∨ next' = cbbChainNext rest) ∧
      (base' = 0#64 ∨ base' = c.effBase basePtr) ∧
      bsslCbbChildSlotRaw c.ptr next' c.isChild base' c.offset c.pendLen c.asn1 m) ⋆
    CbbChildChainFailMem basePtr rest

/-- Pure single-child big-endian length-prefix backpatch matching `bssl_cbb_flush`'s inner step. -/
def bsslCbbFlushOnePure (bufBs : List UInt8) (basePtr baseLen baseCap : BitVec 64)
    (c : BsslCbbChildLink) : Option (List UInt8) :=
  if c.isChild ≠ 0#8 ∧ c.effBase basePtr = basePtr ∧ c.asn1 = 0#1 then
    let off := c.offset.toNat
    let pend := c.pendLen.toNat
    if off + pend < 2 ^ 64 ∧ off + pend ≤ baseLen.toNat ∧ baseLen.toNat ≤ baseCap.toNat then
      let payloadLen := baseLen.toNat - (off + pend)
      if payloadLen < 256 ^ pend then
        some (bufBs.take off ++ encodeBE pend payloadLen ++ bufBs.drop (off + pend))
      else none
    else none
  else none

/-- Flush children in innermost-first order (`children.reverse`), backpatching each header. -/
def bsslCbbFlushRevPure (bufBs : List UInt8) (basePtr baseLen baseCap : BitVec 64) :
    List BsslCbbChildLink → Option (List UInt8)
  | [] => some bufBs
  | c :: rest =>
    match bsslCbbFlushOnePure bufBs basePtr baseLen baseCap c with
    | some bufBs' => bsslCbbFlushRevPure bufBs' basePtr baseLen baseCap rest
    | none => none

/-- Bottom-up pure flush of a child chain `[c₁, ..., cₖ]` (outermost `c₁` to innermost `cₖ`),
backpatching `cₖ, ..., c₁` in exact `bssl_cbb_flush` execution order. -/
def bsslCbbFlushChainPure (bufBs : List UInt8) (basePtr baseLen baseCap : BitVec 64)
    (children : List BsslCbbChildLink) : Option (List UInt8) :=
  bsslCbbFlushRevPure bufBs basePtr baseLen baseCap children.reverse

/-- Pure refinement projection from concrete `CBB` memory state (`base`, backing bytes `bufBs`,
and active child chain) to `Ref.CbbSpec` (exact for depth `≤ 1` chains). -/
def cbbToRef (base : cbb_buffer_st) (bufBs : List UInt8)
    (children : List BsslCbbChildLink) : CbbSpec :=
  { buf := bufBs.take base.len.toNat
    cap := base.cap.toNat
    err := base.error != 0#1
    pendingChild? := children.head?.map fun c => (c.offset.toNat, c.pendLen.toNat) }

/-! ## 2. Initialization, Internal Helpers, Flush, & Discard (`5` functions) -/

/-- Specification of `bssl_cbb_init_fixed(cbb, buf, cap)`: rejects `cbb = 0`, otherwise zeroes
`region cbbPtr 48` and initializes a root `CBB` refining `CbbSpec.initFixed cap.toNat`. -/
def bsslCbbInitFixedSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, bufPtr, cap, ()) m Q _ =>
    if cbbPtr = 0#64 then Q (0#32, ()) m
    else ∃ (R : Mem 64 → Prop), (region cbbPtr 48 ⋆ R) m ∧
      ∀ m',
        (bsslCbbRootHdr cbbPtr 0#64 ⋆
          Eq (({ buf := bufPtr, len := 0#64, cap := cap,
                 _bf_24 := 0#32, _pad0 := 0#32 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' →
        Q (1#32, ()) m'

/-- Specification of static helper `cbb_get_base(cbb)`: returns `kind.basePtr cbbPtr` (`cbb + 16`
for `.root`, `st.base` for `.child st`) without mutating memory. -/
def bsslCbbGetBaseSpec : Spec [i64] [i64] :=
  fun (cbbPtr, ()) m Q _ =>
    ∃ (kind : CbbKind) (nextChild : BitVec 64) (R : Mem 64 → Prop),
      (CbbHeadMem cbbPtr nextChild kind ⋆ R) m ∧ Q (kind.basePtr cbbPtr, ()) m

/-- Specification of static helper `cbb_on_error(cbb)`: latches `base.error = 1#1` (if
`basePtr ≠ 0#64`) and clears `cbb->child = 0#64` for both root and child `CBB`s. -/
def bsslCbbOnErrorSpec : Spec [i64] [] :=
  fun (cbbPtr, ()) m Q _ =>
    ∃ (kind : CbbKind) (nextChild : BitVec 64) (R : Mem 64 → Prop),
      let basePtr := kind.basePtr cbbPtr
      if basePtr = 0#64 then
        (CbbHeadMem cbbPtr nextChild kind ⋆ R) m ∧
        ∀ m', (CbbHeadMem cbbPtr 0#64 kind ⋆ R) m' → Q () m'
      else
        ∃ (base : cbb_buffer_st),
          (CbbHeadMem cbbPtr nextChild kind ⋆ Eq (base.At basePtr) ⋆ R) m ∧
          ∀ m',
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆ R) m' →
            Q () m'

/-- Specification of `bssl_cbb_flush(cbb)`: supports root and child `CBB`s (`CbbKind`), null
`cbb`, detached `base = 0`, sticky `base.error ≠ 0`, child-free fast path (requiring no `bufBs`),
and arbitrary-depth child chains `[c₁, ..., cₖ]` backpatched bottom-up via
`bsslCbbFlushChainPure` (latching `base.error = 1#1` and clearing `cbb->child = 0#64` on error). -/
def bsslCbbFlushSpec : Spec [i64] [i32] :=
  fun (cbbPtr, ()) m Q _ =>
    if cbbPtr = 0#64 then Q (0#32, ()) m
    else ∃ (kind : CbbKind) (children : List BsslCbbChildLink) (R : Mem 64 → Prop),
      let basePtr := kind.basePtr cbbPtr
      if basePtr = 0#64 then
        (CbbHeadMem cbbPtr (cbbChainNext children) kind ⋆ R) m ∧ Q (0#32, ()) m
      else ∃ (base : cbb_buffer_st),
        if base.error ≠ 0#1 then
          (CbbHeadMem cbbPtr (cbbChainNext children) kind ⋆ Eq (base.At basePtr) ⋆ R) m ∧
          Q (0#32, ()) m
        else match children with
        | [] =>
          (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m ∧ Q (1#32, ()) m
        | c :: rest =>
          ∃ (bufBs : List UInt8), bufBs.length = base.cap.toNat ∧
            (CbbHeadMem cbbPtr c.ptr kind ⋆ CbbChildChainMem basePtr (c :: rest) ⋆
              Eq (base.At basePtr) ⋆ Eq (bufBs.At base.buf) ⋆ R) m ∧
            match bsslCbbFlushChainPure bufBs basePtr base.len base.cap (c :: rest) with
            | some bufBs' =>
              ∀ m',
                (CbbHeadMem cbbPtr 0#64 kind ⋆ CbbChildChainDetached (c :: rest) ⋆
                  Eq (base.At basePtr) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m' →
                Q (1#32, ()) m'
            | none =>
              ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
                (CbbHeadMem cbbPtr 0#64 kind ⋆ CbbChildChainFailMem basePtr (c :: rest) ⋆
                  Eq ((base.set_error 1#1).At basePtr) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m' →
                Q (0#32, ()) m'

/-- Specification of `bssl_cbb_discard_child(cbb)`: supports root and child `CBB`s (`CbbKind`),
null `cbb`, detached `base = 0`, `base.error ≠ 0`, empty child list, and arbitrary-depth child
chains `c :: rest` (rewinding `base.len := c.offset` when `c.isChild ≠ 0` and detaching all
descendants). Never dereferences `base.buf`. -/
def bsslCbbDiscardChildSpec : Spec [i64] [] :=
  fun (cbbPtr, ()) m Q _ =>
    if cbbPtr = 0#64 then Q () m
    else ∃ (kind : CbbKind) (children : List BsslCbbChildLink) (R : Mem 64 → Prop),
      let basePtr := kind.basePtr cbbPtr
      if basePtr = 0#64 then
        (CbbHeadMem cbbPtr (cbbChainNext children) kind ⋆ R) m ∧ Q () m
      else ∃ (base : cbb_buffer_st),
        if base.error ≠ 0#1 then
          (CbbHeadMem cbbPtr (cbbChainNext children) kind ⋆ Eq (base.At basePtr) ⋆ R) m ∧ Q () m
        else match children with
        | [] =>
          (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m ∧ Q () m
        | c :: rest =>
          (CbbHeadMem cbbPtr c.ptr kind ⋆ CbbChildChainMem basePtr (c :: rest) ⋆
            Eq (base.At basePtr) ⋆ R) m ∧
          let base' : cbb_buffer_st :=
            if c.isChild ≠ 0#8 then { base with len := c.offset } else base
          ∀ m',
            (CbbHeadMem cbbPtr 0#64 kind ⋆ CbbChildChainDiscarded basePtr (c :: rest) ⋆
              Eq (base'.At basePtr) ⋆ R) m' →
            Q () m'

/-! ## 3. Flush-Then-Continue Combinator & Mutators (`9` functions) -/

/-- Sequential flush-then-continue combinator (`if (cbb == nullptr || !bssl_cbb_flush(cbb))
return 0; ...`): runs `bsslCbbFlushSpec` and invokes `cont m1` only on post-flush states where
`bssl_cbb_flush` returned `1#32`. -/
def bsslCbbFlushThen (cbbPtr : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (cont : Mem 64 → Prop) : Prop :=
  bsslCbbFlushSpec (cbbPtr, ()) m
    (fun r m1 => if r.1 = 0#32 then Q (0#32, ()) m1 else cont m1)
    (fun _ _ _ _ => False)

/-- Specification of static helper `cbb_add_length_prefixed(cbb, out_contents, len_len)`:
supports both root and child `CBB`s (enabling arbitrary child nesting!), flushes active children,
rejects null `cbb`/`out_contents`/`base.buf` or capacity overflow (latching `base.error = 1#1` on
overflow without touching `out_contents`), and on success reserves `len_len` zero bytes and
initializes `region outPtr 48` as an active child slot linked from `cbb->child`. -/
def bsslCbbAddLenPrefixedSpec : Spec [i64, i64, i8] [i32] :=
  fun (cbbPtr, outPtr, lenLen, ()) m Q _ =>
    if cbbPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else bsslCbbFlushThen cbbPtr m Q fun m1 =>
      ∃ (kind : CbbKind) (base : cbb_buffer_st),
        let basePtr := kind.basePtr cbbPtr
        basePtr ≠ 0#64 ∧
        if base.buf = 0#64 then
          (∃ R, (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m1) ∧ Q (0#32, ()) m1
        else if base.len.toNat + lenLen.toNat ≤ base.cap.toNat then
          ∃ (bufBs : List UInt8) (R : Mem 64 → Prop), bufBs.length = base.cap.toNat ∧
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆
              Eq (bufBs.At base.buf) ⋆ region outPtr 48 ⋆ R) m1 ∧
            let bufBs' :=
              bufBs.take base.len.toNat ++ List.replicate lenLen.toNat (0 : UInt8) ++
                bufBs.drop (base.len.toNat + lenLen.toNat)
            let base' : cbb_buffer_st := { base with len := base.len + lenLen.setWidth 64 }
            ∀ m2,
              (CbbHeadMem cbbPtr outPtr kind ⋆
                bsslCbbChildSlot outPtr 0#64 basePtr base.len lenLen ⋆
                Eq (base'.At basePtr) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m2 →
              Q (1#32, ()) m2
        else
          ∃ (R : Mem 64 → Prop),
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m1 ∧
            ∀ m2,
              (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆ R) m2 →
              Q (0#32, ()) m2

/-- Specification of `bssl_cbb_add_u8_length_prefixed(cbb, out_contents)` (1-byte length prefix,
root or child `CBB`). -/
def bsslCbbAddU8LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X =>
    bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 1#8, ()) m Q X

/-- Specification of `bssl_cbb_add_u16_length_prefixed(cbb, out_contents)` (2-byte length prefix,
root or child `CBB`). -/
def bsslCbbAddU16LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X =>
    bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 2#8, ()) m Q X

/-- Specification of `bssl_cbb_add_u24_length_prefixed(cbb, out_contents)` (3-byte length prefix,
root or child `CBB`). -/
def bsslCbbAddU24LenPrefixedSpec : Spec [i64, i64] [i32] :=
  fun (cbbPtr, outPtr, ()) m Q X =>
    bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 3#8, ()) m Q X

/-- Specification of `bssl_cbb_add_bytes(cbb, data, len)`: supports both root and child `CBB`s,
flushes active children, gates `dataBs` (`FrameOrRoReadable`, RAM or `.rodata`) and `bufBs`
strictly on the non-empty success branch (`len > 0 ∧ data ≠ 0 ∧ base.buf ≠ 0 ∧ len fits`),
accepts `len = 0` with `base.len ≤ base.cap` (even null `data`/`buf`), and latches
`base.error = 1#1` on null-pointer or capacity overflow without touching `data` or `base.buf`. -/
def bsslCbbAddBytesSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    bsslCbbFlushThen cbbPtr m Q fun m1 =>
      ∃ (kind : CbbKind) (base : cbb_buffer_st),
        let basePtr := kind.basePtr cbbPtr
        basePtr ≠ 0#64 ∧
        if (0 < len.toNat ∧ (dataPtr = 0#64 ∨ base.buf = 0#64)) ∨
           ¬ (base.len.toNat + len.toNat ≤ base.cap.toNat) then
          ∃ (R : Mem 64 → Prop),
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m1 ∧
            ∀ m2,
              (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆ R) m2 →
              Q (0#32, ()) m2
        else if len = 0#64 then
          (∃ R, (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m1) ∧ Q (1#32, ()) m1
        else
          ∃ (bufBs dataBs : List UInt8) (R : Mem 64 → Prop),
            bufBs.length = base.cap.toNat ∧ dataBs.length = len.toNat ∧
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆
              Eq (bufBs.At base.buf) ⋆ R) m1 ∧
            FrameOrRoReadable ro m1 R dataPtr dataBs ∧
            let bufBs' :=
              bufBs.take base.len.toNat ++ dataBs ++ bufBs.drop (base.len.toNat + len.toNat)
            let base' : cbb_buffer_st := { base with len := base.len + len }
            ∀ m2,
              (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base'.At basePtr) ⋆
                Eq (bufBs'.At base.buf) ⋆ R) m2 →
              Q (1#32, ()) m2

/-- Shared post-flush contract for `bssl_cbb_add_u{8,16,24}` appending fixed big-endian byte list
`bs` (with value-range predicate `okVal`), supporting root and child `CBB`s and requiring pure
`nullReserved ro m1` only on the success branch (zero spatial `region 0#64 1`). -/
def bsslCbbAddFixedBytes (ro : RoState) (okVal : Prop) [Decidable okVal] (bs : List UInt8)
    (cbbPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  bsslCbbFlushThen cbbPtr m Q fun m1 =>
    ∃ (kind : CbbKind) (base : cbb_buffer_st),
      let basePtr := kind.basePtr cbbPtr
      basePtr ≠ 0#64 ∧
      if okVal ∧ base.buf ≠ 0#64 ∧ base.len.toNat + bs.length ≤ base.cap.toNat then
        nullReserved ro m1 ∧
        ∃ (bufBs : List UInt8) (R : Mem 64 → Prop), bufBs.length = base.cap.toNat ∧
          (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆
            Eq (bufBs.At base.buf) ⋆ R) m1 ∧
          let bufBs' :=
            bufBs.take base.len.toNat ++ bs ++ bufBs.drop (base.len.toNat + bs.length)
          let base' : cbb_buffer_st :=
            { base with len := base.len + BitVec.ofNat 64 bs.length }
          ∀ m2,
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base'.At basePtr) ⋆
              Eq (bufBs'.At base.buf) ⋆ R) m2 →
            Q (1#32, ()) m2
      else
        ∃ (R : Mem 64 → Prop),
          (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At basePtr) ⋆ R) m1 ∧
          ∀ m2,
            (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq ((base.set_error 1#1).At basePtr) ⋆ R) m2 →
            Q (0#32, ()) m2

/-- Specification of `bssl_cbb_add_u8(cbb, v)`: appends `[UInt8.ofNat v.toNat]` to a root or child
`CBB`, refining `Ref.CbbSpec.addU8` without spatial `region 0#64 1`. -/
def bsslCbbAddU8Spec (ro : RoState) : Spec [i64, i8] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    bsslCbbAddFixedBytes ro True [UInt8.ofNat v.toNat] cbbPtr m Q

/-- Specification of `bssl_cbb_add_u16(cbb, v)`: appends `encodeU16BE v.toNat` to a root or child
`CBB`, refining `Ref.CbbSpec.addU16` without spatial `region 0#64 1`. -/
def bsslCbbAddU16Spec (ro : RoState) : Spec [i64, i16] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    bsslCbbAddFixedBytes ro True (encodeU16BE v.toNat) cbbPtr m Q

/-- Specification of `bssl_cbb_add_u24(cbb, v)`: rejects `v ≥ 2^24` (latching `base.error = 1#1`),
otherwise appends `encodeU24BE v.toNat` to a root or child `CBB`, refining `Ref.CbbSpec.addU24`
without spatial `region 0#64 1`. -/
def bsslCbbAddU24Spec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (cbbPtr, v, ()) m Q _ =>
    bsslCbbAddFixedBytes ro (v.toNat < 2 ^ 24) (encodeU24BE v.toNat) cbbPtr m Q

/-- Specification of `bssl_cbb_finish(cbb, out_data, out_len)`:
- Rejects `cbb = 0#64` or `cbb->is_child ≠ 0#8` without touching `base`, `buf`, `out_data`, or
  `out_len`.
- Flushes arbitrary-depth pending children (rejecting `base.error ≠ 0` or flush failure without
  touching `out_data`/`out_len`).
- On success, stores `base.buf` / `base.len` into non-null `region outDataPtr 8` /
  `region outLenPtr 8`, clears `cbb->u.base.buf := 0#64`, and returns `1#32`, refining
  `Ref.CbbSpec.finish`. -/
def bsslCbbFinishSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, outLenPtr, ()) m Q _ =>
    if cbbPtr = 0#64 then Q (0#32, ()) m
    else
      (∃ (ic : BitVec 8) (R : Mem 64 → Prop), ic ≠ 0#8 ∧
        (cell (t := i8) (cbbPtr + 8#64) ic ⋆ R) m ∧ Q (0#32, ()) m) ∨
      ((∃ R0, (cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆ R0) m) ∧
        bsslCbbFlushThen cbbPtr m Q fun m1 =>
          ∃ (base : cbb_buffer_st) (R : Mem 64 → Prop),
            let outDataPre := if outDataPtr = 0#64 then emp else region outDataPtr 8
            let outLenPre := if outLenPtr = 0#64 then emp else region outLenPtr 8
            let outDataPost := if outDataPtr = 0#64 then emp else cell64 outDataPtr base.buf
            let outLenPost := if outLenPtr = 0#64 then emp else cell64 outLenPtr base.len
            (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
              outDataPre ⋆ outLenPre ⋆ R) m1 ∧
            ∀ m2,
              (bsslCbbRootHdr cbbPtr 0#64 ⋆
                Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
                outDataPost ⋆ outLenPost ⋆ R) m2 →
              Q (1#32, ()) m2)

/-! ## 4. Canonical `SpecEntry` Table (`Src/Crypto/Bytestring/Cbb.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `14` functions in `Src.Crypto.Bytestring.Cbb` 1-to-1.
-/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_cbb_init_fixed", [i64, i64, i64], [i32], bsslCbbInitFixedSpec, true⟩
  , ⟨"cbb_get_base", [i64], [i64], bsslCbbGetBaseSpec, true⟩
  , ⟨"cbb_on_error", [i64], [], bsslCbbOnErrorSpec, true⟩
  , ⟨"bssl_cbb_flush", [i64], [i32], bsslCbbFlushSpec, true⟩
  , ⟨"bssl_cbb_discard_child", [i64], [], bsslCbbDiscardChildSpec, true⟩
  , ⟨"cbb_add_length_prefixed", [i64, i64, i8], [i32], bsslCbbAddLenPrefixedSpec, true⟩
  , ⟨"bssl_cbb_add_u8_length_prefixed", [i64, i64], [i32], bsslCbbAddU8LenPrefixedSpec, true⟩
  , ⟨"bssl_cbb_add_u16_length_prefixed", [i64, i64], [i32], bsslCbbAddU16LenPrefixedSpec, true⟩
  , ⟨"bssl_cbb_add_u24_length_prefixed", [i64, i64], [i32], bsslCbbAddU24LenPrefixedSpec, true⟩
  , ⟨"bssl_cbb_add_bytes", [i64, i64, i64], [i32], bsslCbbAddBytesSpec ro, true⟩
  , ⟨"bssl_cbb_add_u8", [i64, i8], [i32], bsslCbbAddU8Spec ro, true⟩
  , ⟨"bssl_cbb_add_u16", [i64, i16], [i32], bsslCbbAddU16Spec ro, true⟩
  , ⟨"bssl_cbb_add_u24", [i64, i32], [i32], bsslCbbAddU24Spec ro, true⟩
  , ⟨"bssl_cbb_finish", [i64, i64, i64], [i32], bsslCbbFinishSpec, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
