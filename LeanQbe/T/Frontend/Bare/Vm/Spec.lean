/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Rom

/-!
# Universal Verified `BareVM` Pure Specification (`Frontend.Bare.Vm.Spec`)

Pure, architecture-free (`0` FrameCalc/ISA imports, `<= std3`) definitions and foundational lemmas
for the universal `"BAR1"` BARE (`draft-devault-bare-15`) virtual machine and 24-byte `TapeNode`
codec:

1. **Flat 24-Byte (`3 × u64`) `TapeNode` Codec (`encodeTapeNode`, `encodeTapeNodes`)**:
   Self-describing pre-order flat tape format enabling single-pass, stack-free linear encoding.
2. **Wire-Slice Injectivity & Total Preorder (`sliceLe`, `noAdjDupSlices`)**:
   Proves `decodeKeyAt_eq_iff_extract_eq` for all 13 legal `KeyTy`s and proves that sorting key
   wire-slice descriptors by `sliceLe` and checking adjacent equality is equivalent to
   `hasNoDupsB (kvs.map Prod.fst)` (`<= std3`).
3. **ROM Invariants, Binary Search, & Type Reconstruction (`romToResolvedTy?_wf`)**:
   Proves that every node `tid < r.nodes.size` of a well-formed `r : BareRom` reconstructs a
   well-formed `ResolvedTy`, and binary-search `romEnumHasTagB` / `romUnionFindTag?` agree with
   `Bare.Denote`'s linear lookups.
4. **Abstract Iterative Stack Machine (`VmFrame`, `stackWeight`, `vmStep`, `vmRunFuel`,
   `vmRunAt`, `vmRunExact`)**:
   Exact pure model matched step-by-step by C0 `BareVM`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare.Vm

open LeanQbe.T.Frontend.Bare

/-! ## 1. Flat 24-Byte (`3 × u64`) `TapeNode` Format & Linear Encoder -/

def tapeKindUint : UInt64 := 0
def tapeKindInt : UInt64 := 1
def tapeKindFixedScalar : UInt64 := 2
def tapeKindBool : UInt64 := 3
def tapeKindVoid : UInt64 := 4
def tapeKindStr : UInt64 := 5
def tapeKindDataVar : UInt64 := 6
def tapeKindDataFixed : UInt64 := 7
def tapeKindEnum : UInt64 := 8
def tapeKindOpt : UInt64 := 9
def tapeKindListVar : UInt64 := 10
def tapeKindListFixed : UInt64 := 11
def tapeKindMap : UInt64 := 12
def tapeKindUnion : UInt64 := 13
def tapeKindStruct : UInt64 := 14

/-- One 24-byte (`3 × u64`) flat pre-order decoded BARE tape node. -/
structure TapeNode where
  kind : UInt64
  a    : UInt64
  b    : UInt64

/-- Encode one `TapeNode` into canonical BARE wire bytes (referencing `wire` for zero-copy
`str`/`data`/`data[N]` payloads). -/
def encodeTapeNode (wire : ByteArray) (n : TapeNode) : Option ByteArray :=
  if n.kind == tapeKindUint then some (encodeUint n.b)
  else if n.kind == tapeKindInt then some (encodeInt (Int64.ofUInt64 n.b))
  else if n.kind == tapeKindFixedScalar then
    if n.a == 1 then some (encodeFixedLE 1 (n.b.toNat % 256))
    else if n.a == 2 then some (encodeFixedLE 2 (n.b.toNat % 65536))
    else if n.a == 4 then some (encodeFixedLE 4 (n.b.toNat % 4294967296))
    else if n.a == 8 then some (encodeFixedLE 8 n.b.toNat)
    else none
  else if n.kind == tapeKindBool then
    if n.b == 0 then some [0].toByteArray
    else if n.b == 1 then some [1].toByteArray
    else none
  else if n.kind == tapeKindVoid then some ByteArray.empty
  else if n.kind == tapeKindStr || n.kind == tapeKindDataVar then
    if n.a.toNat + n.b.toNat ≤ wire.size then
      some (encodeUint n.b ++ wire.extract n.a.toNat (n.a.toNat + n.b.toNat))
    else none
  else if n.kind == tapeKindDataFixed then
    if n.a.toNat + n.b.toNat ≤ wire.size then
      some (wire.extract n.a.toNat (n.a.toNat + n.b.toNat))
    else none
  else if n.kind == tapeKindEnum then some (encodeUint n.b)
  else if n.kind == tapeKindOpt then
    if n.a == 0 then some [0].toByteArray
    else if n.a == 1 then some [1].toByteArray
    else none
  else if n.kind == tapeKindListVar then some (encodeUint n.b)
  else if n.kind == tapeKindListFixed then some ByteArray.empty
  else if n.kind == tapeKindMap then some (encodeUint n.b)
  else if n.kind == tapeKindUnion then some (encodeUint n.b)
  else if n.kind == tapeKindStruct then some ByteArray.empty
  else none

/-- Linear single-pass canonical BARE encoder over a flat `List TapeNode`. -/
def encodeTapeNodes (wire : ByteArray) : List TapeNode → Option ByteArray
  | [] => some ByteArray.empty
  | n :: rest =>
    match encodeTapeNode wire n with
    | some b1 =>
      match encodeTapeNodes wire rest with
      | some b2 => some (b1 ++ b2)
      | none => none
    | none => none

/-- Serialize one `TapeNode` as `3` little-endian `u64` words (24 bytes). -/
def tapeNodeToBytes (n : TapeNode) : ByteArray :=
  encodeU64 n.kind ++ encodeU64 n.a ++ encodeU64 n.b

/-- Serialize a list of `TapeNode`s into a contiguous 24-byte-strided byte array. -/
def tapeNodesToBytes : List TapeNode → ByteArray
  | [] => ByteArray.empty
  | n :: rest => tapeNodeToBytes n ++ tapeNodesToBytes rest

/-- Decode one 24-byte `TapeNode` starting at byte offset `pos`. -/
def decodeTapeNodeAt (bs : ByteArray) (pos : Nat) : Option (TapeNode × Nat) :=
  match decodeU64At bs pos with
  | some (k, p1) =>
    match decodeU64At bs p1 with
    | some (a, p2) =>
      match decodeU64At bs p2 with
      | some (b, p3) => some (⟨k, a, b⟩, p3)
      | none => none
    | none => none
  | none => none

/-- Decode `n` sequential 24-byte `TapeNode`s starting at byte offset `pos`. -/
def decodeTapeNodesAt : Nat → ByteArray → Nat → Option (List TapeNode × Nat)
  | 0, bs, pos => if pos ≤ bs.size then some ([], pos) else none
  | k + 1, bs, pos =>
    match decodeTapeNodeAt bs pos with
    | some (node, mid) =>
      match decodeTapeNodesAt k bs mid with
      | some (rest, endPos) => some (node :: rest, endPos)
      | none => none
    | none => none

/-- Decode a whole 24-byte-strided byte array into a `List TapeNode`. -/
def decodeTapeBytes (bs : ByteArray) : Option (List TapeNode) :=
  if bs.size % 24 == 0 then
    (decodeTapeNodesAt (bs.size / 24) bs 0).map Prod.fst
  else none

/-! ## 2. Wire-Slice Preorder & Duplicate-Key Specification -/

/-- Extract a wire slice `(off, len)` from `wire`. -/
def wireSlice (wire : ByteArray) (d : Nat × Nat) : ByteArray :=
  wire.extract d.1 (d.1 + d.2)

/-- Lexicographical byte-list comparison `≤` for equal-length slices. -/
def lexBytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat > b.toNat then false
    else lexBytesLe as bs

/-- Total preorder on wire slices: compare length first, then lexicographical bytes. -/
def sliceLe (wire : ByteArray) (d1 d2 : Nat × Nat) : Bool :=
  if d1.2 < d2.2 then true
  else if d1.2 > d2.2 then false
  else lexBytesLe (wireSlice wire d1).data.toList (wireSlice wire d2).data.toList

/-- Check that no two adjacent descriptors in a sorted list denote equal wire slices. -/
def noAdjDupSlices (wire : ByteArray) : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | d1 :: d2 :: rest =>
    (wireSlice wire d1 != wireSlice wire d2) && noAdjDupSlices wire (d2 :: rest)

/-! ## 3. Abstract Universal `BareVM` Stack Machine & Termination Measure -/

/-- Work-stack frame kinds matching C0 `BareVM` 4-word (`32`-byte) stack frames. -/
inductive VmFrame : Type where
  | val (tid : Nat)
  | list (elemTid : Nat) (rem : Nat)
  | struct_ (structTid : Nat) (fieldOff : Nat) (rem : Nat)
  | map (mapTid : Nat) (fieldOff : Nat) (rem : Nat) (keyBase : Nat)

/-- Pure leaf evaluator matching C0 `bare_validate_leaf` + `bare_emit_leaf_tape`. -/
def vmEvalLeaf (r : BareRom) (n : RomNode) (wire : ByteArray) (pos : Nat) :
    Option (Nat × TapeNode) :=
  if n.opc == opUint then
    match decodeUintAt wire pos with
    | some (v, ep) => some (ep, ⟨tapeKindUint, 0, v⟩)
    | none => none
  else if n.opc == opInt then
    match decodeUintAt wire pos with
    | some (u, ep) => some (ep, ⟨tapeKindInt, 0, (zigzagDecode u).toUInt64⟩)
    | none => none
  else if n.opc == opFixed then
    if pos + n.b.toNat ≤ wire.size then
      if n.flags == fixedFlagData then
        some (pos + n.b.toNat, ⟨tapeKindDataFixed, UInt64.ofNat pos, n.b⟩)
      else
        match decodeFixedLEAt n.b.toNat wire pos with
        | some (v, ep) => some (ep, ⟨tapeKindFixedScalar, n.b, UInt64.ofNat v⟩)
        | none => none
    else none
  else if n.opc == opBool then
    if h : pos < wire.size then
      if wire[pos] == 0 then some (pos + 1, ⟨tapeKindBool, 0, 0⟩)
      else if wire[pos] == 1 then some (pos + 1, ⟨tapeKindBool, 0, 1⟩)
      else none
    else none
  else if n.opc == opVoid then
    if pos ≤ wire.size then some (pos, ⟨tapeKindVoid, 0, 0⟩) else none
  else if n.opc == opStr then
    match decodeUintAt wire pos with
    | some (len, dp) =>
      if dp + len.toNat ≤ wire.size then
        if utf8ValidSlice wire dp len.toNat then
          some (dp + len.toNat, ⟨tapeKindStr, UInt64.ofNat dp, len⟩)
        else none
      else none
    | none => none
  else if n.opc == opDataVar then
    match decodeUintAt wire pos with
    | some (len, dp) =>
      if dp + len.toNat ≤ wire.size then
        some (dp + len.toNat, ⟨tapeKindDataVar, UInt64.ofNat dp, len⟩)
      else none
    | none => none
  else if n.opc == opEnum then
    match decodeUintAt wire pos with
    | some (tag, ep) =>
      if romEnumHasTagB r n tag then some (ep, ⟨tapeKindEnum, 0, tag⟩) else none
    | none => none
  else none

/-- Depth-indexed weight ensuring every single VM iteration strictly decreases `stackWeight`. -/
def depthWeight (B : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (B + 2) * (depthWeight B d + 1) + 2

/-- Depth of a ROM node in `r`. -/
def nodeDepth (r : BareRom) (tid : Nat) : Nat :=
  romNodeDepth r.nodes r.tags r.fields tid

/-- Weight of a single `VmFrame` parameterized by bound `B = wire.size + r.fields.size + 2`. -/
def frameWeight (B : Nat) (r : BareRom) : VmFrame → Nat
  | .val tid => depthWeight B (nodeDepth r tid)
  | .list elemTid rem => rem * (depthWeight B (nodeDepth r elemTid) + 1) + 1
  | .struct_ stid _ rem => rem * (depthWeight B (nodeDepth r stid - 1) + 1) + 1
  | .map mtid _ rem _ => rem * (depthWeight B (nodeDepth r mtid - 1) + 1) + 1

/-- Total `Nat` termination measure over the VM work stack. -/
def stackWeight (B : Nat) (r : BareRom) : List VmFrame → Nat
  | [] => 0
  | f :: fs => frameWeight B r f + stackWeight B r fs

/-- One step of the abstract `BareVM` stack machine. -/
def vmStep (r : BareRom) (wire : ByteArray) (pos : Nat) (ks : List (Nat × Nat))
    (frames : List VmFrame) :
    Option (Nat × List (Nat × Nat) × List VmFrame × Option TapeNode) :=
  match frames with
  | [] => none
  | .val tid :: rest =>
    if htid : tid < r.nodes.size then
      let n := r.nodes[tid]
      if n.opc == opOpt then
        if hpos : pos < wire.size then
          if wire[pos] == 0 then
            some (pos + 1, ks, rest, some ⟨tapeKindOpt, 0, 0⟩)
          else if wire[pos] == 1 then
            some (pos + 1, ks, .val n.a.toNat :: rest, some ⟨tapeKindOpt, 1, 0⟩)
          else none
        else none
      else if n.opc == opListVar then
        match decodeUintAt wire pos with
        | some (cnt, ip) =>
          if cnt.toNat ≤ wire.size - ip then
            some (ip, ks, .list n.a.toNat cnt.toNat :: rest, some ⟨tapeKindListVar, 0, cnt⟩)
          else none
        | none => none
      else if n.opc == opListFixed then
        if n.b.toNat ≤ wire.size - pos then
          some (pos, ks, .list n.a.toNat n.b.toNat :: rest, some ⟨tapeKindListFixed, 0, n.b⟩)
        else none
      else if n.opc == opMap then
        match decodeUintAt wire pos with
        | some (cnt, ip) =>
          if cnt.toNat ≤ wire.size - ip then
            some (ip, ks, .map tid n.a.toNat cnt.toNat ks.length :: rest,
              some ⟨tapeKindMap, 0, cnt⟩)
          else none
        | none => none
      else if n.opc == opUnion then
        match decodeUintAt wire pos with
        | some (tag, ap) =>
          match romUnionFindTag? r n tag with
          | some armTid =>
            some (ap, ks, .val armTid :: rest, some ⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩)
          | none => none
        | none => none
      else if n.opc == opStruct then
        some (pos, ks, .struct_ tid n.a.toNat n.b.toNat :: rest,
          some ⟨tapeKindStruct, 0, n.b⟩)
      else
        match vmEvalLeaf r n wire pos with
        | some (ep, tn) => some (ep, ks, rest, some tn)
        | none => none
    else none
  | .list elemTid rem :: rest =>
    match rem with
    | 0 => some (pos, ks, rest, none)
    | k + 1 => some (pos, ks, .val elemTid :: .list elemTid k :: rest, none)
  | .struct_ stid foff rem :: rest =>
    match rem with
    | 0 => some (pos, ks, rest, none)
    | k + 1 =>
      if h : foff < r.fields.size then
        some (pos, ks, .val r.fields[foff].toNat :: .struct_ stid (foff + 1) k :: rest, none)
      else none
  | .map mtid foff rem kbase :: rest =>
    match rem with
    | 0 =>
      let mapKeys := ks.drop kbase
      if hasNoDupsB (mapKeys.map (wireSlice wire)) then
        some (pos, ks.take kbase, rest, none)
      else none
    | k + 1 =>
      if hbd : foff + 1 < r.fields.size then
        let ktid := (r.fields[foff]'(Nat.lt_of_succ_lt hbd)).toNat
        let vtid := r.fields[foff + 1].toNat
        if hk : ktid < r.nodes.size then
          match vmEvalLeaf r r.nodes[ktid] wire pos with
          | some (kend, ktn) =>
            some (kend, ks ++ [(pos, kend - pos)],
              .val vtid :: .map mtid foff k kbase :: rest, some ktn)
          | none => none
        else none
      else none

/-- Fuel-bounded execution of `vmStep`. -/
def vmRunFuel (r : BareRom) (wire : ByteArray) :
    Nat → Nat → List (Nat × Nat) → List VmFrame → Option (Nat × List TapeNode)
  | _, pos, _, [] => some (pos, [])
  | 0, _, _, _ :: _ => none
  | fuel + 1, pos, ks, fs =>
    match vmStep r wire pos ks fs with
    | none => none
    | some (pos', ks', fs', tn?) =>
      match vmRunFuel r wire fuel pos' ks' fs' with
      | none => none
      | some (endPos, restTape) =>
        match tn? with
        | some tn => some (endPos, tn :: restTape)
        | none => some (endPos, restTape)

/-- Fuel-free VM execution starting from `[.val tid]` at byte offset `pos`. -/
def vmRunAt (r : BareRom) (wire : ByteArray) (tid pos : Nat) : Option (Nat × List TapeNode) :=
  let B := wire.size + r.fields.size + 2
  vmRunFuel r wire (stackWeight B r [.val tid] + 1) pos [] [.val tid]

/-- Exact whole-message VM execution starting at offset `0` and rejecting trailing bytes. -/
def vmRunExact (r : BareRom) (wire : ByteArray) (tid : Nat) : Option (List TapeNode) :=
  match vmRunAt r wire tid 0 with
  | some (endPos, tape) => if endPos == wire.size then some tape else none
  | none => none

/-- Exact depth bound per frame (strictly increasing downwards on the work stack). -/
def frameDepthBound (r : BareRom) : VmFrame → Nat
  | .val tid => nodeDepth r tid
  | .list elemTid _ => nodeDepth r elemTid + 1
  | .struct_ stid _ _ => nodeDepth r stid
  | .map mtid _ _ _ => nodeDepth r mtid

/-- Strict depth ordering on a work stack (`frames.length ≤ maxDepth + 1`). -/
def StackDepthOk (r : BareRom) : List VmFrame → Prop
  | [] => True
  | [_] => True
  | f1 :: f2 :: rest =>
    frameDepthBound r f1 < frameDepthBound r f2 ∧ StackDepthOk r (f2 :: rest)

end LeanQbe.T.Frontend.Bare.Vm

end
public section

namespace LeanQbe.T.Frontend.Bare.Vm

open LeanQbe.T.Frontend.Bare

deriving instance DecidableEq, Repr, Inhabited for TapeNode, VmFrame

/-! ## 4. `BareRom` Invariants & Binary Search Equivalences (`<= std3`) -/

private theorem nat_add1_add (a b : Nat) : a + 1 + b = a + (b + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 b]
private theorem nat_add2_mul2 (a b : Nat) : a + 2 + 2 * b = a + 2 * (b + 1) := by
  rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
private theorem nat_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem nat_sub_succ_add1 {a b : Nat} (h : b < a) : a - (b + 1) + 1 = a - b := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem nat_off_add_lt {off idx cnt sz : Nat} (h1 : off + cnt ≤ sz) (h2 : idx < cnt) :
    off + idx < sz := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 off) h1
private theorem nat_off_mul2_1_lt {off idx cnt sz : Nat}
    (h1 : off + 2 * cnt ≤ sz) (h2 : idx < cnt) : off + 2 * idx + 1 < sz := by
  have h3 : 2 * idx + 2 ≤ 2 * cnt := Nat.mul_succ 2 idx ▸ Nat.mul_le_mul_left 2 h2
  exact Nat.lt_of_lt_of_le (Nat.add_assoc off (2 * idx) 1 ▸ Nat.add_lt_add_left h3 off) h1
private theorem nat_off_mul2_lt {off idx cnt sz : Nat}
    (h1 : off + 2 * cnt ≤ sz) (h2 : idx < cnt) : off + 2 * idx < sz :=
  Nat.lt_of_succ_lt (nat_off_mul2_1_lt h1 h2)
private theorem bsearch_mid_lt {lo hi : Nat} (hlt : lo < hi) : lo + (hi - lo) / 2 < hi := by
  have h := Nat.add_lt_add_left (Nat.div_lt_self (Nat.sub_pos_of_lt hlt) (Nat.lt_succ_self 1)) lo
  rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at h
private theorem bsearch_left_sub_lt {lo hi : Nat} (hlt : lo < hi) :
    lo + (hi - lo) / 2 - lo < hi - lo :=
  Nat.add_sub_cancel_left lo _ ▸ Nat.div_lt_self (Nat.sub_pos_of_lt hlt) (Nat.lt_succ_self 1)
private theorem bsearch_right_sub_lt {lo hi : Nat} (hlt : lo < hi) :
    hi - (lo + (hi - lo) / 2 + 1) < hi - lo :=
  Nat.sub_lt_sub_left hlt (Nat.lt_succ_of_le (Nat.le_add_right lo _))
private theorem nat_eq_of_not_lt_gt {a b : Nat} (h1 : ¬ a < b) (h2 : ¬ a > b) : a = b :=
  Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
private theorem u64_lt_of_not_lt_ne {a b : UInt64} (hne : b ≠ a) (hnl : ¬ (b < a)) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnl)
    (fun h => hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))

theorem allRomNodesWfB_at {nodes : Array RomNode} {tags : Array UInt64} {fields : Array UInt32} :
    ∀ k tid, (htid : tid < k) → (hk : k ≤ nodes.size) →
      allRomNodesWfB nodes tags fields k = true →
      romNodeWfB nodes tags fields tid (nodes[tid]'(Nat.lt_of_lt_of_le htid hk)) = true
  | 0, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, tid, hlt, hsz, hall => by
    dsimp only [allRomNodesWfB] at hall
    simp only [Bool.and_eq_true] at hall
    have hk : k < nodes.size := hsz
    by_cases heq : tid = k
    · subst heq; simp only [hk, ↓reduceDIte] at hall; exact hall.1
    · exact allRomNodesWfB_at k tid (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq)
        (Nat.le_of_lt hsz) hall.2

theorem romWf_node {r : BareRom} (hwf : r.Wf) {tid : Nat} (htid : tid < r.nodes.size) :
    romNodeWfB r.nodes r.tags r.fields tid r.nodes[tid] = true := by
  dsimp only [BareRom.Wf, romWfB] at hwf
  simp only [Bool.and_eq_true] at hwf
  exact allRomNodesWfB_at r.nodes.size tid htid (Nat.le_refl _) hwf.1.2

theorem allRomNodesDepthLeB_at {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {lim : Nat} :
    ∀ k tid, (htid : tid < k) →
      allRomNodesDepthLeB nodes tags fields lim k = true →
      romNodeDepth nodes tags fields tid ≤ lim
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, tid, hlt, hall => by
    dsimp only [allRomNodesDepthLeB] at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    by_cases heq : tid = k
    · subst heq; exact hall.1
    · exact allRomNodesDepthLeB_at k tid (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq) hall.2

theorem strictlySortedU64SliceAux_step {tags : Array UInt64} {off k idx : Nat} {prev : UInt64}
    (h : strictlySortedU64SliceAux tags off k idx prev = true) :
    (∀ i, idx ≤ i → i < idx + k → (hi : i < tags.size) → prev < tags[i]'hi) ∧
    (∀ i j, idx ≤ i → i < j → j < idx + k → (hi : i < tags.size) → (hj : j < tags.size) →
      tags[i]'hi < tags[j]'hj) := by
  induction k generalizing idx prev with
  | zero =>
    exact ⟨fun _ h1 h2 _ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
      fun _ _ h1 h2 h3 _ _ => absurd (Nat.lt_trans (Nat.lt_of_le_of_lt h1 h2) h3) (Nat.lt_irrefl _)⟩
  | succ k ih =>
    dsimp only [strictlySortedU64SliceAux] at h
    by_cases hidx : idx < tags.size
    · simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hgt, hmono⟩ := ih h.2
      refine ⟨fun i hi1 hi2 hi => ?_, fun i j hi hij hj hi' hj' => ?_⟩
      · by_cases heq : i = idx
        · subst heq; exact h.1
        · exact UInt64.lt_trans h.1 (hgt i (Nat.lt_of_le_of_ne hi1 (Ne.symm heq))
            (nat_add1_add idx k ▸ hi2) hi)
      · by_cases heq : i = idx
        · subst heq; exact hgt j hij (nat_add1_add i k ▸ hj) hj'
        · exact hmono i j (Nat.lt_of_le_of_ne hi (Ne.symm heq)) hij (nat_add1_add idx k ▸ hj)
            hi' hj'
    · simp only [hidx, ↓reduceDIte] at h; cases h

theorem strictlySortedU64SliceB_props {tags : Array UInt64} {off cnt : Nat}
    (h : strictlySortedU64SliceB tags off cnt = true) :
    1 ≤ cnt ∧ off + cnt ≤ tags.size ∧
    ∀ i j, i < j → j < cnt → (hi : off + i < tags.size) → (hj : off + j < tags.size) →
      tags[off + i]'hi < tags[off + j]'hj := by
  cases cnt with
  | zero => dsimp only [strictlySortedU64SliceB] at h; cases h
  | succ k =>
    dsimp only [strictlySortedU64SliceB] at h
    by_cases hbd : off + (k + 1) ≤ tags.size
    · simp only [hbd, ↓reduceDIte] at h
      obtain ⟨hgt, hmono⟩ := strictlySortedU64SliceAux_step h
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), hbd, fun i j hij hj hi' hj' => ?_⟩
      have hjLt : off + j < off + 1 + k := nat_add1_add off k ▸ Nat.add_lt_add_left hj off
      by_cases hi0 : i = 0
      · subst hi0; simpa using hgt (off + j) (Nat.add_le_add_left hij off) hjLt hj'
      · exact hmono (off + i) (off + j) (Nat.add_le_add_left (Nat.pos_of_ne_zero hi0) off)
          (Nat.add_lt_add_left hij off) hjLt hi' hj'
    · simp only [hbd, ↓reduceDIte] at h; cases h

theorem romEnumSearch_iff {tags : Array UInt64} {off cnt : Nat} {target : UInt64}
    (hbd : off + cnt ≤ tags.size)
    (hmono : ∀ i j, i < j → j < cnt → (hi : off + i < tags.size) → (hj : off + j < tags.size) →
      tags[off + i]'hi < tags[off + j]'hj) :
    ∀ lo hi, lo ≤ hi → hi ≤ cnt →
      (romEnumSearch tags off target lo hi = true ↔
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ ∃ hidx : off + idx < tags.size,
          tags[off + idx]'hidx = target) := by
  intro lo hi hle hhi
  induction hdiff : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind d ih =>
    unfold romEnumSearch
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      let mid := lo + (hi - lo) / 2
      have hmid_lo : lo ≤ mid := Nat.le_add_right lo _
      have hmid_hi : mid < hi := bsearch_mid_lt hlt
      have hmid_bd : off + (lo + (hi - lo) / 2) < tags.size :=
        nat_off_add_lt hbd (Nat.lt_of_lt_of_le hmid_hi hhi)
      simp only [hmid_bd, ↓reduceDIte]
      by_cases heq : target = tags[off + (lo + (hi - lo) / 2)]'hmid_bd
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte, true_iff]
        exact ⟨mid, hmid_lo, hmid_hi, hmid_bd, heq.symm⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        by_cases htv : target < tags[off + (lo + (hi - lo) / 2)]'hmid_bd
        · simp only [htv, ↓reduceIte]
          rw [ih (mid - lo) (hdiff ▸ bsearch_left_sub_lt hlt) lo mid hmid_lo
            (Nat.le_trans (Nat.le_of_lt hmid_hi) hhi) rfl]
          refine ⟨fun ⟨idx, h1, h2, h3, h4⟩ => ⟨idx, h1, Nat.lt_trans h2 hmid_hi, h3, h4⟩,
            fun ⟨idx, h1, h2, h3, h4⟩ => ⟨idx, h1, ?_, h3, h4⟩⟩
          by_cases hcm : idx < mid
          · exact hcm
          · by_cases hce : idx = mid
            · subst hce; exact absurd h4.symm heq
            · have hltm := hmono mid idx (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hcm) (Ne.symm hce))
                (Nat.lt_of_lt_of_le h2 hhi) hmid_bd h3
              rw [h4] at hltm
              exact absurd (UInt64.lt_trans htv hltm) (UInt64.lt_irrefl target)
        · simp only [htv, ↓reduceIte]
          have hvlt : tags[off + mid]'hmid_bd < target := u64_lt_of_not_lt_ne heq htv
          rw [ih (hi - (mid + 1)) (hdiff ▸ bsearch_right_sub_lt hlt) (mid + 1) hi hmid_hi hhi rfl]
          refine ⟨fun ⟨idx, h1, h2, h3, h4⟩ =>
              ⟨idx, Nat.le_trans hmid_lo (Nat.le_of_succ_le h1), h2, h3, h4⟩,
            fun ⟨idx, h1, h2, h3, h4⟩ => ⟨idx, ?_, h2, h3, h4⟩⟩
          by_cases hcm : mid + 1 ≤ idx
          · exact hcm
          · by_cases hce : idx = mid
            · subst hce; exact absurd h4.symm heq
            · have hltm := hmono idx mid
                (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_not_le hcm)) hce)
                (Nat.lt_of_lt_of_le hmid_hi hhi) h3 hmid_bd
              rw [h4] at hltm
              exact absurd (UInt64.lt_trans hltm hvlt) (UInt64.lt_irrefl target)
    · simp only [hlt, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨idx, h1, h2, _, _⟩; exact hlt (Nat.lt_of_le_of_lt h1 h2)

theorem collectEnumTags_any_iff {tags : Array UInt64} {off cnt : Nat} {target : UInt64}
    (hbd : off + cnt ≤ tags.size) :
    ∀ k, k ≤ cnt →
      ((collectEnumTags tags off cnt k).any (fun p => p.2 == target) = true ↔
        ∃ idx, k ≤ idx ∧ idx < cnt ∧ ∃ hidx : off + idx < tags.size,
          tags[off + idx]'hidx = target) := by
  intro k hk
  induction hdiff : cnt - k using Nat.strongRecOn generalizing k with
  | ind d ih =>
    unfold collectEnumTags
    by_cases hlt : k < cnt
    · have hidx : off + k < tags.size := nat_off_add_lt hbd hlt
      simp only [hlt, hidx, ↓reduceDIte, List.any_cons, Bool.or_eq_true, beq_iff_eq]
      rw [ih (cnt - (k + 1)) (hdiff ▸ nat_sub_succ_lt hlt) (k + 1) hlt rfl]
      refine ⟨?_, ?_⟩
      · rintro (heq | ⟨idx, h1, h2, h3, h4⟩)
        · exact ⟨k, Nat.le_refl _, hlt, hidx, heq⟩
        · exact ⟨idx, Nat.le_of_succ_le h1, h2, h3, h4⟩
      · rintro ⟨idx, h1, h2, h3, h4⟩
        by_cases heq : idx = k
        · subst heq; exact Or.inl h4
        · exact Or.inr ⟨idx, Nat.lt_of_le_of_ne h1 (Ne.symm heq), h2, h3, h4⟩
    · simp only [hlt, ↓reduceDIte, List.any_nil, Bool.false_eq_true, false_iff]
      rintro ⟨idx, h1, h2, _, _⟩; exact hlt (Nat.lt_of_le_of_lt h1 h2)

theorem romEnumHasTagB_iff_collect {r : BareRom} {node : RomNode} {tag : UInt64}
    (hopc : node.opc = opEnum)
    (hsort : strictlySortedU64SliceB r.tags node.a.toNat node.b.toNat = true) :
    romEnumHasTagB r node tag =
      (collectEnumTags r.tags node.a.toNat node.b.toNat 0).any (fun p => p.2 == tag) := by
  obtain ⟨_, hbd, hmono⟩ := strictlySortedU64SliceB_props hsort
  apply Bool.eq_iff_iff.mpr
  dsimp only [romEnumHasTagB]
  rw [hopc, ite_eq_left (by decide)]
  rw [romEnumSearch_iff hbd hmono 0 node.b.toNat (Nat.zero_le _) (Nat.le_refl _),
      collectEnumTags_any_iff hbd 0 (Nat.zero_le _)]

/-! ### Union Sorted Arm Slices & Binary Search Equivalence -/

theorem unionArmsSliceAux_step {tags : Array UInt64} {tid k idx : Nat} {prev : UInt64}
    (h : unionArmsSliceAux tags tid k idx prev = true) :
    (∀ j, j < k → idx + 2 * j + 1 < tags.size) ∧
    (∀ j, j < k → (h1 : idx + 2 * j < tags.size) → (h2 : idx + 2 * j + 1 < tags.size) →
      prev < tags[idx + 2 * j]'h1 ∧
      (tags[idx + 2 * j + 1]'h2 >>> 32) = 0 ∧
      (tags[idx + 2 * j + 1]'h2 &&& 0xFFFFFFFF).toNat < tid) ∧
    (∀ i j, i < j → j < k → (hi : idx + 2 * i < tags.size) → (hj : idx + 2 * j < tags.size) →
      tags[idx + 2 * i]'hi < tags[idx + 2 * j]'hj) := by
  induction k generalizing idx prev with
  | zero =>
    exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hj _ _ => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ hj _ _ => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    dsimp only [unionArmsSliceAux] at h
    by_cases hidx : idx + 1 < tags.size
    · simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hbd, hgt, hmono⟩ := ih h.2
      refine ⟨fun j hj => ?_, fun j hj h1 h2 => ?_, fun i j hij hj hi' hj' => ?_⟩
      · cases j with
        | zero => exact hidx
        | succ j' =>
          exact congrArg (· + 1) (nat_add2_mul2 idx j') ▸ hbd j' (Nat.lt_of_succ_lt_succ hj)
      · cases j with
        | zero => exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
        | succ j' =>
          have he1 := nat_add2_mul2 idx j'
          have hs := hgt j' (Nat.lt_of_succ_lt_succ hj) (he1.symm ▸ h1)
            (congrArg (· + 1) he1.symm ▸ h2)
          have hs' : tags[idx]'(Nat.lt_of_succ_lt hidx) < tags[idx + 2 * (j' + 1)]'h1 ∧
              (tags[idx + 2 * (j' + 1) + 1]'h2 >>> 32) = 0 ∧
              (tags[idx + 2 * (j' + 1) + 1]'h2 &&& 0xFFFFFFFF).toNat < tid := by
            simpa only [he1] using hs
          exact ⟨UInt64.lt_trans h.1.1.1 hs'.1, hs'.2.1, hs'.2.2⟩
      · cases i with
        | zero =>
          cases j with
          | zero => exact absurd hij (Nat.lt_irrefl _)
          | succ j' =>
            have hj'lt := Nat.lt_of_succ_lt_succ hj
            have h2 := hbd j' hj'lt
            have hs := (hgt j' hj'lt (Nat.lt_of_succ_lt h2) h2).1
            simpa only [nat_add2_mul2 idx j', Nat.mul_zero, Nat.add_zero] using hs
        | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
            have he1 := nat_add2_mul2 idx i'
            have he2 := nat_add2_mul2 idx j'
            have hm := hmono i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
              (he1.symm ▸ hi') (he2.symm ▸ hj')
            simpa only [he1, he2] using hm
    · simp only [hidx, ↓reduceDIte] at h; cases h

theorem unionArmsSliceB_props {tags : Array UInt64} {off cnt tid : Nat}
    (h : unionArmsSliceB tags off cnt tid = true) :
    1 ≤ cnt ∧ off + 2 * cnt ≤ tags.size ∧
    (∀ j, j < cnt → (h2 : off + 2 * j + 1 < tags.size) →
      (tags[off + 2 * j + 1]'h2 >>> 32) = 0 ∧
      (tags[off + 2 * j + 1]'h2 &&& 0xFFFFFFFF).toNat < tid) ∧
    (∀ i j, i < j → j < cnt → (hi : off + 2 * i < tags.size) → (hj : off + 2 * j < tags.size) →
      tags[off + 2 * i]'hi < tags[off + 2 * j]'hj) := by
  cases cnt with
  | zero => dsimp only [unionArmsSliceB] at h; cases h
  | succ k =>
    dsimp only [unionArmsSliceB] at h
    by_cases hbd : off + 2 * (k + 1) ≤ tags.size
    · simp only [hbd, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨_, hgt, hmono⟩ := unionArmsSliceAux_step h.2
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), hbd, fun j hj h2 => ?_,
        fun i j hij hj hi' hj' => ?_⟩
      · cases j with
        | zero => exact h.1
        | succ j' =>
          have he2 := nat_add2_mul2 off j'
          have h2' : off + 2 + 2 * j' + 1 < tags.size := congrArg (· + 1) he2.symm ▸ h2
          have hs := hgt j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt h2') h2'
          simpa only [he2] using hs.2
      · cases i with
        | zero =>
          cases j with
          | zero => exact absurd hij (Nat.lt_irrefl _)
          | succ j' =>
            have he1 := nat_add2_mul2 off j'
            have h2' : off + 2 + 2 * j' + 1 < tags.size :=
              congrArg (· + 1) he1.symm ▸ nat_off_mul2_1_lt hbd hj
            have hs := (hgt j' (Nat.lt_of_succ_lt_succ hj) (he1.symm ▸ hj') h2').1
            simpa only [he1, Nat.mul_zero, Nat.add_zero] using hs
        | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
            have he1 := nat_add2_mul2 off i'
            have he2 := nat_add2_mul2 off j'
            have hm := hmono i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
              (he1.symm ▸ hi') (he2.symm ▸ hj')
            simpa only [he1, he2] using hm
    · simp only [hbd, ↓reduceDIte] at h; cases h

theorem romUnionSearch_eq_some_iff {tags : Array UInt64} {off cnt : Nat} {target : UInt64}
    (hbd : off + 2 * cnt ≤ tags.size)
    (hmono : ∀ i j, i < j → j < cnt → (hi : off + 2 * i < tags.size) →
      (hj : off + 2 * j < tags.size) → tags[off + 2 * i]'hi < tags[off + 2 * j]'hj) :
    ∀ lo hi armTid, lo ≤ hi → hi ≤ cnt →
      (romUnionSearch tags off target lo hi = some armTid ↔
        ∃ idx, lo ≤ idx ∧ idx < hi ∧ ∃ h1 : off + 2 * idx < tags.size,
          ∃ h2 : off + 2 * idx + 1 < tags.size,
            tags[off + 2 * idx]'h1 = target ∧
            (tags[off + 2 * idx + 1]'h2 &&& 0xFFFFFFFF).toNat = armTid) := by
  intro lo hi armTid hle hhi
  induction hdiff : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind d ih =>
    unfold romUnionSearch
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      let mid := lo + (hi - lo) / 2
      have hmid_lo : lo ≤ mid := Nat.le_add_right lo _
      have hmid_hi : mid < hi := bsearch_mid_lt hlt
      have hmid_cnt : mid < cnt := Nat.lt_of_lt_of_le hmid_hi hhi
      have hmid_bd : off + 2 * (lo + (hi - lo) / 2) + 1 < tags.size :=
        nat_off_mul2_1_lt hbd hmid_cnt
      have hmid_bd0 : off + 2 * (lo + (hi - lo) / 2) < tags.size := Nat.lt_of_succ_lt hmid_bd
      simp only [hmid_bd, ↓reduceDIte]
      by_cases heq : target = tags[off + 2 * (lo + (hi - lo) / 2)]'hmid_bd0
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte, Option.some.injEq]
        refine ⟨fun ha => ⟨mid, hmid_lo, hmid_hi, hmid_bd0, hmid_bd, heq.symm, ha⟩,
          fun ⟨idx, h1, h2, hbd1, hbd2, ht, ha⟩ => ?_⟩
        have hidx_eq : idx = mid := by
          by_cases hlt1 : idx < mid
          · have hm := hmono idx mid hlt1 hmid_cnt hbd1 hmid_bd0
            rw [ht, heq] at hm; exact absurd hm (UInt64.lt_irrefl _)
          · by_cases hlt2 : mid < idx
            · have hm := hmono mid idx hlt2 (Nat.lt_of_lt_of_le h2 hhi) hmid_bd0 hbd1
              rw [ht, heq] at hm; exact absurd hm (UInt64.lt_irrefl _)
            · exact nat_eq_of_not_lt_gt hlt1 hlt2
        subst hidx_eq; exact ha
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        by_cases htv : target < tags[off + 2 * (lo + (hi - lo) / 2)]'hmid_bd0
        · simp only [htv, ↓reduceIte]
          rw [ih (mid - lo) (hdiff ▸ bsearch_left_sub_lt hlt) lo mid hmid_lo
            (Nat.le_of_lt hmid_cnt) rfl]
          refine ⟨fun ⟨idx, h1, h2, h3, h4, ht, ha⟩ =>
              ⟨idx, h1, Nat.lt_trans h2 hmid_hi, h3, h4, ht, ha⟩,
            fun ⟨idx, h1, h2, h3, h4, ht, ha⟩ => ⟨idx, h1, ?_, h3, h4, ht, ha⟩⟩
          by_cases hcm : idx < mid
          · exact hcm
          · by_cases hce : idx = mid
            · subst hce; exact absurd ht.symm heq
            · have hltm := hmono mid idx (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hcm) (Ne.symm hce))
                (Nat.lt_of_lt_of_le h2 hhi) hmid_bd0 h3
              rw [ht] at hltm
              exact absurd (UInt64.lt_trans htv hltm) (UInt64.lt_irrefl target)
        · simp only [htv, ↓reduceIte]
          have hvlt : tags[off + 2 * mid]'hmid_bd0 < target := u64_lt_of_not_lt_ne heq htv
          rw [ih (hi - (mid + 1)) (hdiff ▸ bsearch_right_sub_lt hlt) (mid + 1) hi hmid_hi hhi rfl]
          refine ⟨fun ⟨idx, h1, h2, h3, h4, ht, ha⟩ =>
              ⟨idx, Nat.le_trans hmid_lo (Nat.le_of_succ_le h1), h2, h3, h4, ht, ha⟩,
            fun ⟨idx, h1, h2, h3, h4, ht, ha⟩ => ⟨idx, ?_, h2, h3, h4, ht, ha⟩⟩
          by_cases hcm : mid + 1 ≤ idx
          · exact hcm
          · by_cases hce : idx = mid
            · subst hce; exact absurd ht.symm heq
            · have hltm := hmono idx mid
                (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_not_le hcm)) hce)
                hmid_cnt h3 hmid_bd0
              rw [ht] at hltm
              exact absurd (UInt64.lt_trans hltm hvlt) (UInt64.lt_irrefl target)
    · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff]
      rintro ⟨idx, h1, h2, _⟩; exact hlt (Nat.lt_of_le_of_lt h1 h2)

/-! ### Struct Field Slice Properties & `maxDepth` Monotonicity -/

theorem structFieldsSliceAux_props {fields : Array UInt32} {nodes : Array RomNode} {tid : Nat} :
    ∀ k idx,
      structFieldsSliceAux fields nodes tid k idx = true →
      ∀ j, j < k → (hj : idx + j < fields.size) →
        let ftid := (fields[idx + j]'hj).toNat
        ftid < tid ∧ ∃ hn : ftid < nodes.size, nodes[ftid].opc ≠ opVoid
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, idx, h, j, hj, hbd => by
    dsimp only [structFieldsSliceAux] at h
    by_cases hidx : idx < fields.size
    · simp only [hidx, ↓reduceDIte] at h
      by_cases hlt : fields[idx].toNat < tid
      · simp only [hlt, ↓reduceDIte] at h
        by_cases hn : fields[idx].toNat < nodes.size
        · simp only [hn, ↓reduceDIte, Bool.and_eq_true, bne_iff_ne] at h
          cases j with
          | zero => exact ⟨hlt, hn, h.1⟩
          | succ j' =>
            have heq := nat_add1_add idx j'
            have hr := structFieldsSliceAux_props k (idx + 1) h.2 j'
              (Nat.lt_of_succ_lt_succ hj) (heq.symm ▸ hbd)
            simpa only [heq] using hr
        · simp only [hn, ↓reduceDIte] at h; cases h
      · simp only [hlt, ↓reduceDIte] at h; cases h
    · simp only [hidx, ↓reduceDIte] at h; cases h

theorem structFieldsSliceB_props {fields : Array UInt32} {nodes : Array RomNode}
    {off cnt tid : Nat} (h : structFieldsSliceB fields nodes off cnt tid = true) :
    1 ≤ cnt ∧ off + cnt ≤ fields.size ∧
    ∀ j, j < cnt → (hj : off + j < fields.size) →
      let ftid := (fields[off + j]'hj).toNat
      ftid < tid ∧ ∃ hn : ftid < nodes.size, nodes[ftid].opc ≠ opVoid := by
  dsimp only [structFieldsSliceB] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, structFieldsSliceAux_props cnt off h.2⟩

theorem maxUnionDepth_ge {nodes : Array RomNode} {tags : Array UInt64} {fields : Array UInt32}
    {tid off : Nat} :
    ∀ cnt j, j < cnt → (hidx : off + 2 * j + 1 < tags.size) →
      let armTid := (tags[off + 2 * j + 1]'hidx &&& 0xFFFFFFFF).toNat
      armTid < tid →
      romNodeDepth nodes tags fields armTid ≤ maxUnionDepth nodes tags fields tid off cnt
  | 0, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, hidx, hlt => by
    unfold maxUnionDepth
    by_cases heq : j = k
    · subst heq; simp only [hidx, hlt, ↓reduceDIte]; exact Nat.le_max_left _ _
    · exact Nat.le_trans
        (maxUnionDepth_ge k j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) heq) hidx hlt)
        (Nat.le_max_right _ _)

theorem maxStructDepth_ge {nodes : Array RomNode} {tags : Array UInt64} {fields : Array UInt32}
    {tid off : Nat} :
    ∀ cnt j, j < cnt → (hidx : off + j < fields.size) →
      let ftid := (fields[off + j]'hidx).toNat
      ftid < tid →
      romNodeDepth nodes tags fields ftid ≤ maxStructDepth nodes tags fields tid off cnt
  | 0, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, hidx, hlt => by
    unfold maxStructDepth
    by_cases heq : j = k
    · subst heq; simp only [hidx, hlt, ↓reduceDIte]; exact Nat.le_max_left _ _
    · exact Nat.le_trans
        (maxStructDepth_ge k j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) heq) hidx hlt)
        (Nat.le_max_right _ _)

/-! ## 5. Total Type Reconstruction `romToResolvedTy?_wf` (`<= std3`) -/

private theorem nat_toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl : (Nat.repr a).toList = (Nat.repr b).toList := congrArg String.toList h
  rw [Nat.toList_repr, Nat.toList_repr] at hl
  have hp := congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl
  rwa [Nat.ofDigitChars_ten_toDigits, Nat.ofDigitChars_ten_toDigits] at hp

private theorem prefix_nat_ne {pfx : String} {a b : Nat} (hne : a ≠ b) :
    pfx ++ toString a ≠ pfx ++ toString b := by
  intro h
  have hc := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at hc
  exact hne (nat_toString_inj (String.ext hc))

private theorem hasNoDupsB_of_strictly_sorted_enum {tags : Array UInt64} {off cnt : Nat}
    (hbd : off + cnt ≤ tags.size)
    (hmono : ∀ i j, i < j → j < cnt → (hi : off + i < tags.size) → (hj : off + j < tags.size) →
      tags[off + i]'hi < tags[off + j]'hj) :
    ∀ k, k ≤ cnt →
      hasNoDupsB ((collectEnumTags tags off cnt k).map Prod.fst) = true ∧
      hasNoDupsB ((collectEnumTags tags off cnt k).map Prod.snd) = true := by
  intro k hk
  induction hdiff : cnt - k using Nat.strongRecOn generalizing k with
  | ind d ih =>
    rw [collectEnumTags.eq_def]
    by_cases hlt : k < cnt
    · have hidx : off + k < tags.size := nat_off_add_lt hbd hlt
      simp only [hlt, hidx, ↓reduceDIte, List.map_cons, hasNoDupsB, Bool.and_eq_true,
        Bool.not_eq_true']
      have hrec := ih (cnt - (k + 1)) (hdiff ▸ nat_sub_succ_lt hlt) (k + 1) hlt rfl
      refine ⟨⟨?_, hrec.1⟩, ⟨?_, hrec.2⟩⟩
      · have hnc : ∀ m, m ≤ cnt → k < m →
            ((collectEnumTags tags off cnt m).map Prod.fst).contains s!"V{k}" = false := by
          intro m hm hkm
          induction hdm : cnt - m using Nat.strongRecOn generalizing m with
          | ind dm ihm =>
            rw [collectEnumTags.eq_def]
            by_cases hmlt : m < cnt
            · have hmidx : off + m < tags.size := nat_off_add_lt hbd hmlt
              simp only [hmlt, hmidx, ↓reduceDIte, List.map_cons, List.contains_cons,
                Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              refine ⟨prefix_nat_ne (pfx := "V") (Nat.ne_of_lt hkm),
                ihm (cnt - (m + 1)) (hdm ▸ nat_sub_succ_lt hmlt) (m + 1) hmlt
                  (Nat.lt_succ_of_lt hkm) rfl⟩
            · simp only [hmlt, ↓reduceDIte]; rfl
        exact hnc (k + 1) hlt (Nat.lt_succ_self k)
      · have hnc : ∀ m, m ≤ cnt → k < m →
            ((collectEnumTags tags off cnt m).map Prod.snd).contains
              (tags[off + k]'hidx) = false := by
          intro m hm hkm
          induction hdm : cnt - m using Nat.strongRecOn generalizing m with
          | ind dm ihm =>
            rw [collectEnumTags.eq_def]
            by_cases hmlt : m < cnt
            · have hmidx : off + m < tags.size := nat_off_add_lt hbd hmlt
              simp only [hmlt, hmidx, ↓reduceDIte, List.map_cons, List.contains_cons,
                Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              refine ⟨fun heq => UInt64.lt_irrefl _ (heq ▸ hmono k m hkm hmlt hidx hmidx),
                ihm (cnt - (m + 1)) (hdm ▸ nat_sub_succ_lt hmlt) (m + 1) hmlt
                  (Nat.lt_succ_of_lt hkm) rfl⟩
            · simp only [hmlt, ↓reduceDIte]; rfl
        exact hnc (k + 1) hlt (Nat.lt_succ_self k)
    · simp only [hlt, ↓reduceDIte, List.map_nil]; exact ⟨rfl, rfl⟩

private theorem collectUnionArms_tags_map_eq {r : BareRom} {tid off cnt : Nat}
    (hbd : off + 2 * cnt ≤ r.tags.size) :
    ∀ k arms, k ≤ cnt →
      collectUnionArms r tid off cnt k = some arms →
      arms.length = cnt - k ∧
      ∀ j, (hj : j < arms.length) → (ht : off + 2 * (k + j) < r.tags.size) →
        arms[j].1 = r.tags[off + 2 * (k + j)]'ht := by
  intro k arms hk h
  induction hdiff : cnt - k using Nat.strongRecOn generalizing k arms with
  | ind d ih =>
    rw [collectUnionArms.eq_def] at h
    by_cases hlt : k < cnt
    · have hidx : off + 2 * k + 1 < r.tags.size := nat_off_mul2_1_lt hbd hlt
      simp only [hlt, hidx, ↓reduceDIte] at h
      by_cases hlt' : (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat < tid
      · simp only [hlt', ↓reduceDIte] at h
        cases ht1 : romToResolvedTy? r (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat with
        | none => rw [ht1] at h; cases h
        | some ty =>
          cases ht2 : collectUnionArms r tid off cnt (k + 1) with
          | none => rw [ht1, ht2] at h; cases h
          | some rest =>
            rw [ht1, ht2] at h
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨hlen, hget⟩ := ih (cnt - (k + 1)) (hdiff ▸ nat_sub_succ_lt hlt)
              (k + 1) rest hlt ht2 rfl
            refine ⟨by rw [← hdiff]; simp only [List.length_cons, hlen, nat_sub_succ_add1 hlt],
              fun j hj ht => ?_⟩
            cases j with
            | zero => rfl
            | succ j' =>
              have heq := nat_add1_add k j'
              have ht' : off + 2 * (k + 1 + j') < r.tags.size :=
                congrArg (fun x => off + 2 * x) heq.symm ▸ ht
              simpa only [List.getElem_cons_succ, heq] using
                hget j' (Nat.lt_of_succ_lt_succ hj) ht'
      · rw [dite_eq_right (fun hlt => absurd hlt hlt')] at h; cases h
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h; subst h
      exact ⟨by rw [← hdiff, List.length_nil, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)],
        fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩

private theorem hasNoDupsB_of_strictly_sorted_u64 (xs : List UInt64)
    (hmono : ∀ i j, (hi : i < j) → (hj : j < xs.length) → xs[i]'(Nat.lt_trans hi hj) < xs[j]'hj) :
    hasNoDupsB xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rw [Bool.eq_false_iff]; intro hc
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hc)
      have hlt := hmono 0 (j + 1) (Nat.zero_lt_succ j) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      exact UInt64.lt_irrefl x (hget ▸ hlt)
    · exact ih fun i j hij hj =>
        hmono (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)

private theorem collectStructFields_names_nodup {r : BareRom} {tid off cnt : Nat} :
    ∀ k fs, k ≤ cnt →
      collectStructFields r tid off cnt k = some fs →
      fs.length = cnt - k ∧
      ∀ j, (hj : j < fs.length) → fs[j].1 = s!"f{k + j}" := by
  intro k fs hk h
  induction hdiff : cnt - k using Nat.strongRecOn generalizing k fs with
  | ind d ih =>
    rw [collectStructFields.eq_def] at h
    by_cases hlt : k < cnt
    · simp only [hlt, ↓reduceDIte] at h
      by_cases hidx : off + k < r.fields.size
      · simp only [hidx, ↓reduceDIte] at h
        by_cases hflt : r.fields[off + k].toNat < tid
        · simp only [hflt, ↓reduceDIte] at h
          cases ht1 : romToResolvedTy? r r.fields[off + k].toNat with
          | none => rw [ht1] at h; cases h
          | some ty =>
            cases ht2 : collectStructFields r tid off cnt (k + 1) with
            | none => rw [ht1, ht2] at h; cases h
            | some rest =>
              rw [ht1, ht2] at h
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hlen, hget⟩ := ih (cnt - (k + 1)) (hdiff ▸ nat_sub_succ_lt hlt)
                (k + 1) rest hlt ht2 rfl
              refine ⟨by rw [← hdiff]; simp only [List.length_cons, hlen, nat_sub_succ_add1 hlt],
                fun j hj => ?_⟩
              cases j with
              | zero => rfl
              | succ j' =>
                have heq := nat_add1_add k j'
                simpa only [List.getElem_cons_succ, heq] using hget j' (Nat.lt_of_succ_lt_succ hj)
        · simp only [hflt, ↓reduceDIte] at h; cases h
      · simp only [hidx, ↓reduceDIte] at h; cases h
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h; subst h
      exact ⟨by rw [← hdiff, List.length_nil, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)],
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

private theorem hasNoDupsB_indexed_fnames (k n : Nat) (xs : List String)
    (hlen : xs.length = n) (hget : ∀ j, (hj : j < xs.length) → xs[j]'hj = s!"f{k + j}") :
    hasNoDupsB xs = true := by
  induction n generalizing k xs with
  | zero => cases xs with | nil => rfl | cons _ _ => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      simp only [hasNoDupsB, Bool.and_eq_true, Bool.not_eq_true']
      have hx : x = s!"f{k}" := Nat.add_zero k ▸ hget 0 (Nat.zero_lt_succ _)
      constructor
      · rw [Bool.eq_false_iff]; intro hc
        obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hc)
        have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ] at h1
        rw [hgj, hx] at h1
        exact prefix_nat_ne (pfx := "f")
          (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ j))) h1
      · exact ih (k + 1) rest (Nat.succ.inj hlen) fun j hj => by
          have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
          simpa only [List.getElem_cons_succ, (nat_add1_add k j).symm] using h1

private theorem dite_bool_true {p : Prop} [Decidable p] {f : p → Bool}
    (h : (if hp : p then f hp else false) = true) : ∃ hp : p, f hp = true := by
  by_cases hp : p
  · exact ⟨hp, by simp only [hp, ↓reduceDIte] at h; exact h⟩
  · simp only [hp, ↓reduceDIte] at h; cases h

private theorem nodeIsKeyB_false_of_opc {n : RomNode}
    (h : n.opc ≠ opUint ∧ n.opc ≠ opInt ∧ n.opc ≠ opBool ∧
      n.opc ≠ opStr ∧ n.opc ≠ opEnum ∧ n.opc ≠ opFixed) :
    nodeIsKeyB n = false := by
  dsimp only [nodeIsKeyB]
  simp only [beq_false_of_ne h.1, beq_false_of_ne h.2.1, beq_false_of_ne h.2.2.1,
    beq_false_of_ne h.2.2.2.1, beq_false_of_ne h.2.2.2.2.1, beq_false_of_ne h.2.2.2.2.2,
    Bool.false_and, Bool.or_self]

private theorem nodeIsKeyB_false_fixed {n : RomNode}
    (h5 : n.opc = opFixed) (hf1 : n.flags ≠ fixedFlagUint) (hf2 : n.flags ≠ fixedFlagSint) :
    nodeIsKeyB n = false := by
  dsimp only [nodeIsKeyB]
  rw [h5]
  simp only [show (opFixed == opUint) = false from rfl, show (opFixed == opInt) = false from rfl,
    show (opFixed == opBool) = false from rfl, show (opFixed == opStr) = false from rfl,
    show (opFixed == opEnum) = false from rfl, show (opFixed == opFixed) = true from rfl,
    beq_false_of_ne hf1, beq_false_of_ne hf2,
    Bool.or_self, Bool.true_and, Bool.false_and]

private theorem romToResolvedTy?_fixed_step {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (h6 : r.nodes[tid].opc = opFixed) :
    romToResolvedTy? r tid =
      if r.nodes[tid].flags == fixedFlagUint then
        if r.nodes[tid].b == 1 then some .u8 else if r.nodes[tid].b == 2 then some .u16
        else if r.nodes[tid].b == 4 then some .u32
        else if r.nodes[tid].b == 8 then some .u64 else none
      else if r.nodes[tid].flags == fixedFlagSint then
        if r.nodes[tid].b == 1 then some .i8 else if r.nodes[tid].b == 2 then some .i16
        else if r.nodes[tid].b == 4 then some .i32
        else if r.nodes[tid].b == 8 then some .i64 else none
      else if r.nodes[tid].flags == fixedFlagFloat then
        if r.nodes[tid].b == 4 then some .f32 else if r.nodes[tid].b == 8 then some .f64 else none
      else if r.nodes[tid].flags == fixedFlagData then
        some (.data (some r.nodes[tid].b)) else none := by
  rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte]
  rw [h6]
  repeat rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]

private theorem romToResolvedTy?_wf_fixed {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (hnode : romNodeWfB r.nodes r.tags r.fields tid r.nodes[tid] = true)
    (h6 : r.nodes[tid].opc = opFixed) :
    ∃ ty : ResolvedTy,
      romToResolvedTy? r tid = some ty ∧ ty.Wf ∧
      (ty.isVoidB = (r.nodes[tid].opc == opVoid)) ∧
      (nodeIsKeyB r.nodes[tid] = true → ∃ k : KeyTy, ty.asKeyTy? = some k ∧ k.wfB = true) := by
  dsimp only [romNodeWfB] at hnode
  rw [h6, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hnode
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
  rcases hnode with ⟨⟨⟨_, hb1⟩, _⟩, hfl⟩
  by_cases hfu : r.nodes[tid].flags = fixedFlagUint
  · rw [hfu, ite_eq_left (by decide)] at hfl; simp only [Bool.or_eq_true, beq_iff_eq] at hfl
    have hstep := romToResolvedTy?_fixed_step htid h6; rw [hfu] at hstep
    rcases hfl with ((hb | hb) | hb) | hb
    · exact ⟨.u8, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
        by rw [h6]; rfl, fun _ => ⟨.u8, rfl, rfl⟩⟩
    · exact ⟨.u16, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
        by rw [h6]; rfl, fun _ => ⟨.u16, rfl, rfl⟩⟩
    · exact ⟨.u32, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
        by rw [h6]; rfl, fun _ => ⟨.u32, rfl, rfl⟩⟩
    · exact ⟨.u64, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
        by rw [h6]; rfl, fun _ => ⟨.u64, rfl, rfl⟩⟩
  · by_cases hfs : r.nodes[tid].flags = fixedFlagSint
    · rw [hfs, ite_eq_left (by decide)] at hfl; simp only [Bool.or_eq_true, beq_iff_eq] at hfl
      have hstep := romToResolvedTy?_fixed_step htid h6; rw [hfs] at hstep
      rcases hfl with ((hb | hb) | hb) | hb
      · exact ⟨.i8, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
          by rw [h6]; rfl, fun _ => ⟨.i8, rfl, rfl⟩⟩
      · exact ⟨.i16, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
          by rw [h6]; rfl, fun _ => ⟨.i16, rfl, rfl⟩⟩
      · exact ⟨.i32, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
          by rw [h6]; rfl, fun _ => ⟨.i32, rfl, rfl⟩⟩
      · exact ⟨.i64, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
          by rw [h6]; rfl, fun _ => ⟨.i64, rfl, rfl⟩⟩
    · have hfus : (r.nodes[tid].flags == fixedFlagUint ||
          r.nodes[tid].flags == fixedFlagSint) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hfu, hfs⟩
      have hnk : nodeIsKeyB r.nodes[tid] = true → False := fun hk => by
        rw [nodeIsKeyB_false_fixed h6 hfu hfs] at hk; cases hk
      rw [ite_eq_right (by rw [hfus]; decide)] at hfl
      by_cases hff : r.nodes[tid].flags = fixedFlagFloat
      · rw [hff, ite_eq_left (by decide)] at hfl; simp only [Bool.or_eq_true, beq_iff_eq] at hfl
        have hstep := romToResolvedTy?_fixed_step htid h6; rw [hff] at hstep
        rcases hfl with hb | hb
        · exact ⟨.f32, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
            by rw [h6]; rfl, fun hk => (hnk hk).elim⟩
        · exact ⟨.f64, by rw [hstep, hb]; rfl, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
            by rw [h6]; rfl, fun hk => (hnk hk).elim⟩
      · rw [ite_eq_right hff] at hfl
        have hbnz : (r.nodes[tid].b != 0) = true :=
          bne_iff_ne.mpr fun hz => by rw [hz] at hb1; contradiction
        refine ⟨.data (some r.nodes[tid].b), ?_,
          by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; exact hbnz,
          by rw [h6]; rfl, fun hk => (hnk hk).elim⟩
        rw [romToResolvedTy?_fixed_step htid h6, beq_false_of_ne hfu, beq_false_of_ne hfs,
          beq_false_of_ne hff, hfl]
        simp only [Bool.false_eq_true, ↓reduceIte]

/-- Every node `tid` of a well-formed `"BAR1"` ROM reconstructs a well-formed `ResolvedTy`,
preserving voidness and map-key legality (`<= std3`). -/
theorem romToResolvedTy?_wf {r : BareRom} (hwf : r.Wf) :
    ∀ tid, (htid : tid < r.nodes.size) →
      ∃ ty : ResolvedTy,
        romToResolvedTy? r tid = some ty ∧ ty.Wf ∧
        (ty.isVoidB = (r.nodes[tid].opc == opVoid)) ∧
        (nodeIsKeyB r.nodes[tid] = true → ∃ k : KeyTy, ty.asKeyTy? = some k ∧ k.wfB = true) := by
  intro tid
  induction tid using Nat.strongRecOn with
  | ind tid ih =>
    intro htid
    have hnode := romWf_node hwf htid
    by_cases h0 : r.nodes[tid].opc = opUint
    · exact ⟨.uint, by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h0]; rfl,
        by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def], by rw [h0]; rfl, fun _ => ⟨.uint, rfl, rfl⟩⟩
    · by_cases h1 : r.nodes[tid].opc = opInt
      · exact ⟨.int, by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h1]; rfl,
          by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def], by rw [h1]; rfl, fun _ => ⟨.int, rfl, rfl⟩⟩
      · by_cases h2 : r.nodes[tid].opc = opBool
        · exact ⟨.bool, by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h2]; rfl,
            by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
            by rw [h2]; rfl, fun _ => ⟨.bool, rfl, rfl⟩⟩
        · by_cases h3 : r.nodes[tid].opc = opStr
          · exact ⟨.str, by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h3]; rfl,
              by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def],
              by rw [h3]; rfl, fun _ => ⟨.str, rfl, rfl⟩⟩
          · by_cases h4 : r.nodes[tid].opc = opDataVar
            · exact ⟨.data none,
                by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h4]; rfl,
                by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def], by rw [h4]; rfl,
                fun hk => by rw [nodeIsKeyB_false_of_opc (by rw [h4]; decide)] at hk; cases hk⟩
            · by_cases h5 : r.nodes[tid].opc = opVoid
              · exact ⟨.void,
                  by rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h5]; rfl,
                  by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def], by rw [h5]; rfl,
                  fun hk => by rw [nodeIsKeyB_false_of_opc (by rw [h5]; decide)] at hk; cases hk⟩
              · by_cases h6 : r.nodes[tid].opc = opFixed
                · exact romToResolvedTy?_wf_fixed htid hnode h6
                · dsimp only [romNodeWfB] at hnode
                  by_cases h7 : r.nodes[tid].opc = opEnum
                  · rw [h7] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
                    rw [ite_eq_left (by decide)] at hnode; simp only [Bool.and_eq_true] at hnode
                    obtain ⟨hcnt1, hbd, hmono⟩ := strictlySortedU64SliceB_props hnode.2
                    have hnd := hasNoDupsB_of_strictly_sorted_enum hbd hmono 0 (Nat.zero_le _)
                    have hne : (collectEnumTags r.tags r.nodes[tid].a.toNat
                        r.nodes[tid].b.toNat 0).isEmpty = false := by
                      rw [collectEnumTags.eq_def]
                      have h0lt : 0 < r.nodes[tid].b.toNat := hcnt1
                      have h0bd : r.nodes[tid].a.toNat + 0 < r.tags.size := nat_off_add_lt hbd hcnt1
                      simp only [h0lt, h0bd, ↓reduceDIte, List.isEmpty_cons]
                    refine ⟨.enum (collectEnumTags r.tags r.nodes[tid].a.toNat
                        r.nodes[tid].b.toNat 0),
                      ?_, by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                             simp only [Bool.and_eq_true, Bool.not_eq_true']
                             exact ⟨⟨hne, hnd.1⟩, hnd.2⟩,
                      by rw [h7]; rfl,
                      fun _ => ⟨.enum (collectEnumTags r.tags r.nodes[tid].a.toNat
                          r.nodes[tid].b.toNat 0), rfl, by
                        dsimp only [KeyTy.wfB]; simp only [Bool.and_eq_true, Bool.not_eq_true']
                        exact ⟨⟨hne, hnd.1⟩, hnd.2⟩⟩⟩
                    rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h7]
                    (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                    simp only [hbd, ↓reduceIte]
                  · by_cases h8 : r.nodes[tid].opc = opOpt
                    · rw [h8] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
                      rw [ite_eq_left (by decide)] at hnode; simp only [Bool.and_eq_true] at hnode
                      obtain ⟨halt, hopt2⟩ := dite_bool_true hnode.2
                      obtain ⟨habd, hnv0⟩ := dite_bool_true hopt2
                      simp only [bne_iff_ne] at hnv0
                      obtain ⟨ity, hity, hiwf, hivoid, _⟩ := ih r.nodes[tid].a.toNat halt habd
                      have hnv : ity.isVoidB = false := hivoid ▸ beq_false_of_ne hnv0
                      refine ⟨.optional ity, ?_,
                        by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                           simp only [Bool.and_eq_true, Bool.not_eq_true']; exact ⟨hnv, hiwf⟩,
                        by rw [h8]; rfl,
                        fun hk => by
                          rw [nodeIsKeyB_false_of_opc (by rw [h8]; decide)] at hk; cases hk⟩
                      rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h8]
                      (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                      simp only [halt, ↓reduceDIte, hity, Option.map_some]
                    · by_cases h9 : r.nodes[tid].opc = opListVar
                      · rw [h9] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
                        rw [ite_eq_left (by decide)] at hnode; simp only [Bool.and_eq_true] at hnode
                        obtain ⟨halt, hopt2⟩ := dite_bool_true hnode.2
                        obtain ⟨habd, hnv0⟩ := dite_bool_true hopt2
                        simp only [bne_iff_ne] at hnv0
                        obtain ⟨ety, hety, hewf, hevoid, _⟩ := ih r.nodes[tid].a.toNat halt habd
                        have hnv : ety.isVoidB = false := hevoid ▸ beq_false_of_ne hnv0
                        refine ⟨.list ety none, ?_,
                          by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                             simp only [Bool.and_eq_true, Bool.not_eq_true']
                             exact ⟨⟨hnv, hewf⟩, trivial⟩,
                          by rw [h9]; rfl,
                          fun hk => by
                            rw [nodeIsKeyB_false_of_opc (by rw [h9]; decide)] at hk; cases hk⟩
                        rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h9]
                        (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                        simp only [halt, ↓reduceDIte, hety, Option.map_some]
                      · by_cases h10 : r.nodes[tid].opc = opListFixed
                        · rw [h10] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
                          rw [ite_eq_left (by decide)] at hnode
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
                          have hb1 := hnode.1.1.2
                          obtain ⟨halt, hopt2⟩ := dite_bool_true hnode.2
                          obtain ⟨habd, hnv0⟩ := dite_bool_true hopt2
                          simp only [bne_iff_ne] at hnv0
                          obtain ⟨ety, hety, hewf, hevoid, _⟩ := ih r.nodes[tid].a.toNat halt habd
                          have hnv : ety.isVoidB = false := hevoid ▸ beq_false_of_ne hnv0
                          have hbnz : (r.nodes[tid].b != 0) = true :=
                            bne_iff_ne.mpr fun hz => by rw [hz] at hb1; contradiction
                          refine ⟨.list ety (some r.nodes[tid].b), ?_,
                            by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                               simp only [Bool.and_eq_true, Bool.not_eq_true']
                               exact ⟨⟨hnv, hewf⟩, hbnz⟩,
                            by rw [h10]; rfl,
                            fun hk => by
                              rw [nodeIsKeyB_false_of_opc (by rw [h10]; decide)] at hk
                              cases hk⟩
                          rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte, h10]
                          (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                          simp only [halt, ↓reduceDIte, hety, Option.map_some]
                        · by_cases h11 : r.nodes[tid].opc = opMap
                          · rw [h11] at hnode
                            repeat rw [ite_eq_right (by decide)] at hnode
                            rw [ite_eq_left (by decide)] at hnode
                            simp only [Bool.and_eq_true] at hnode
                            obtain ⟨hbd, hm1⟩ := dite_bool_true hnode.2
                            obtain ⟨hklt, hm2⟩ := dite_bool_true hm1
                            obtain ⟨hvlt, hm3⟩ := dite_bool_true hm2
                            obtain ⟨hkbd, hm4⟩ := dite_bool_true hm3
                            obtain ⟨hvbd, hm5⟩ := dite_bool_true hm4
                            simp only [Bool.and_eq_true, bne_iff_ne] at hm5
                            rcases hm5 with ⟨hkIs, hvnv0⟩
                            have hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size :=
                              Nat.lt_of_succ_le hbd
                            obtain ⟨kty, hkty, _, _, hkey⟩ :=
                              ih (r.fields[r.nodes[tid].a.toNat]'(Nat.lt_of_succ_lt hbd1)).toNat
                                hklt hkbd
                            obtain ⟨vty, hvty, hvwf, hvvoid, _⟩ :=
                              ih (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat hvlt hvbd
                            obtain ⟨k, hkas, hkwf⟩ := hkey hkIs
                            have hvnv : vty.isVoidB = false := by
                              rw [hvvoid]; exact beq_false_of_ne hvnv0
                            refine ⟨.map k vty, ?_,
                              by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                                 simp only [Bool.and_eq_true, Bool.not_eq_true']
                                 exact ⟨⟨hkwf, hvnv⟩, hvwf⟩,
                              by rw [h11]; rfl,
                              fun hk => by
                                rw [nodeIsKeyB_false_of_opc (by rw [h11]; decide)] at hk
                                cases hk⟩
                            rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte]
                            rw [h11]; (repeat rw [ite_eq_right (by decide)])
                            rw [ite_eq_left (by decide)]
                            simp only [hbd1, hklt, hvlt, ↓reduceDIte, hkty, hvty, hkas,
                              Option.map_some]
                          · by_cases h12 : r.nodes[tid].opc = opUnion
                            · rw [h12] at hnode
                              repeat rw [ite_eq_right (by decide)] at hnode
                              rw [ite_eq_left (by decide)] at hnode
                              simp only [Bool.and_eq_true] at hnode
                              obtain ⟨hcnt1, hbd, harms, hmono⟩ := unionArmsSliceB_props hnode.2
                              have hcoll : ∀ k, k ≤ r.nodes[tid].b.toNat →
                                  ∃ arms, collectUnionArms r tid r.nodes[tid].a.toNat
                                    r.nodes[tid].b.toNat k = some arms ∧
                                    ResolvedTy.wfB.wfArmList arms = true := by
                                intro k hk
                                induction hdiff : r.nodes[tid].b.toNat - k using
                                    Nat.strongRecOn generalizing k with
                                | ind d ihc =>
                                  rw [collectUnionArms.eq_def]
                                  by_cases hlt : k < r.nodes[tid].b.toNat
                                  · have hidx : r.nodes[tid].a.toNat + 2 * k + 1 < r.tags.size :=
                                      nat_off_mul2_1_lt hbd hlt
                                    have halt := (harms k hlt hidx).2
                                    obtain ⟨aty, haty, hawf, _, _⟩ :=
                                      ih _ halt (Nat.lt_trans halt htid)
                                    obtain ⟨rest, hrest, hrwf⟩ := ihc
                                      (r.nodes[tid].b.toNat - (k + 1))
                                      (hdiff ▸ nat_sub_succ_lt hlt) (k + 1) hlt rfl
                                    refine ⟨(r.tags[r.nodes[tid].a.toNat + 2 * k]'(Nat.lt_of_succ_lt
                                        hidx), aty) :: rest,
                                      by simp only [hlt, hidx, halt, ↓reduceDIte, haty, hrest],
                                      by rw [ResolvedTy.wfB.wfArmList.eq_def]
                                         simp only [Bool.and_eq_true]; exact ⟨hawf, hrwf⟩⟩
                                  · refine ⟨[], by simp only [hlt, ↓reduceDIte],
                                      by rw [ResolvedTy.wfB.wfArmList.eq_def]⟩
                              obtain ⟨arms, harmsEq, harmsWf⟩ := hcoll 0 (Nat.zero_le _)
                              obtain ⟨hlen, htagAt⟩ :=
                                collectUnionArms_tags_map_eq hbd 0 arms (Nat.zero_le _) harmsEq
                              rw [Nat.sub_zero] at hlen
                              have hne : arms.isEmpty = false := by
                                cases arms with
                                | nil => exact absurd (hlen ▸ hcnt1) (Nat.not_lt_zero _)
                                | cons _ _ => rfl
                              have hnd : hasNoDupsB (arms.map Prod.fst) = true := by
                                apply hasNoDupsB_of_strictly_sorted_u64
                                intro i j hij hj
                                simp only [List.length_map] at hj; simp only [List.getElem_map]
                                have hjB : j < r.nodes[tid].b.toNat := hlen ▸ hj
                                have hiB : i < r.nodes[tid].b.toNat := Nat.lt_trans hij hjB
                                have hiT : r.nodes[tid].a.toNat + 2 * (0 + i) < r.tags.size := by
                                  rw [Nat.zero_add]; exact nat_off_mul2_lt hbd hiB
                                have hjT : r.nodes[tid].a.toNat + 2 * (0 + j) < r.tags.size := by
                                  rw [Nat.zero_add]; exact nat_off_mul2_lt hbd hjB
                                rw [htagAt i (Nat.lt_trans hij hj) hiT, htagAt j hj hjT]
                                simpa only [Nat.zero_add] using hmono i j hij hjB
                                  (nat_off_mul2_lt hbd hiB) (nat_off_mul2_lt hbd hjB)
                              refine ⟨.union arms, ?_,
                                by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                                   rw [ResolvedTy.wfB.wfUnionArmsB.eq_def]
                                   simp only [Bool.and_eq_true, Bool.not_eq_true']
                                   exact ⟨⟨hne, hnd⟩, harmsWf⟩,
                                by rw [h12]; rfl,
                                fun hk => by
                                  rw [nodeIsKeyB_false_of_opc (by rw [h12]; decide)] at hk
                                  cases hk⟩
                              rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte]
                              rw [h12]; (repeat rw [ite_eq_right (by decide)])
                              rw [ite_eq_left (by decide)]
                              simp only [harmsEq, Option.map_some]
                            · by_cases h13 : r.nodes[tid].opc = opStruct
                              · rw [h13] at hnode
                                repeat rw [ite_eq_right (by decide)] at hnode
                                rw [ite_eq_left (by decide)] at hnode
                                simp only [Bool.and_eq_true] at hnode
                                obtain ⟨hcnt1, hbd, hfs⟩ := structFieldsSliceB_props hnode.2
                                have hcoll : ∀ k, k ≤ r.nodes[tid].b.toNat →
                                    ∃ fs, collectStructFields r tid r.nodes[tid].a.toNat
                                      r.nodes[tid].b.toNat k = some fs ∧
                                      ResolvedTy.wfB.wfFieldList fs = true := by
                                  intro k hk
                                  induction hdiff : r.nodes[tid].b.toNat - k using
                                      Nat.strongRecOn generalizing k with
                                  | ind d ihc =>
                                    rw [collectStructFields.eq_def]
                                    by_cases hlt : k < r.nodes[tid].b.toNat
                                    · have hidx : r.nodes[tid].a.toNat + k < r.fields.size :=
                                        nat_off_add_lt hbd hlt
                                      obtain ⟨flt, fbd, fnv⟩ := hfs k hlt hidx
                                      obtain ⟨fty, hfty, hfwf, hfvoid, _⟩ := ih _ flt fbd
                                      have hfnv : fty.isVoidB = false := by
                                        rw [hfvoid]; exact beq_false_of_ne fnv
                                      obtain ⟨rest, hrest, hrwf⟩ := ihc
                                        (r.nodes[tid].b.toNat - (k + 1))
                                        (hdiff ▸ nat_sub_succ_lt hlt) (k + 1) hlt rfl
                                      refine ⟨(s!"f{k}", fty) :: rest,
                                        by simp only [hlt, hidx, flt, ↓reduceDIte, hfty, hrest],
                                        by rw [ResolvedTy.wfB.wfFieldList.eq_def]
                                           simp only [Bool.and_eq_true, Bool.not_eq_true']
                                           exact ⟨⟨hfnv, hfwf⟩, hrwf⟩⟩
                                    · refine ⟨[], by simp only [hlt, ↓reduceDIte],
                                        by rw [ResolvedTy.wfB.wfFieldList.eq_def]⟩
                                obtain ⟨fs, hfsEq, hfsWf⟩ := hcoll 0 (Nat.zero_le _)
                                obtain ⟨hlen, hnameAt⟩ :=
                                  collectStructFields_names_nodup 0 fs (Nat.zero_le _) hfsEq
                                rw [Nat.sub_zero] at hlen
                                have hne : fs.isEmpty = false := by
                                  cases fs with
                                  | nil => exact absurd (hlen ▸ hcnt1) (Nat.not_lt_zero _)
                                  | cons _ _ => rfl
                                have hnd : hasNoDupsB (fs.map Prod.fst) = true := by
                                  apply hasNoDupsB_indexed_fnames 0 r.nodes[tid].b.toNat
                                    (fs.map Prod.fst) (by rw [List.length_map, hlen])
                                  intro j hj; simp only [List.length_map] at hj
                                  simp only [List.getElem_map]; simpa using hnameAt j hj
                                refine ⟨.struct fs, ?_,
                                  by rw [ResolvedTy.Wf, ResolvedTy.wfB.eq_def]; dsimp only
                                     rw [ResolvedTy.wfB.wfStructFieldsB.eq_def]
                                     simp only [Bool.and_eq_true, Bool.not_eq_true']
                                     exact ⟨⟨hne, hnd⟩, hfsWf⟩,
                                  by rw [h13]; rfl,
                                  fun hk => by
                                    rw [nodeIsKeyB_false_of_opc (by rw [h13]; decide)] at hk
                                    cases hk⟩
                                rw [romToResolvedTy?.eq_def]; simp only [htid, ↓reduceDIte]
                                rw [h13]; (repeat rw [ite_eq_right (by decide)])
                                rw [ite_eq_left (by decide)]
                                simp only [hfsEq, Option.map_some]
                              · simp only [beq_false_of_ne h0, beq_false_of_ne h1,
                                  beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
                                  beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
                                  beq_false_of_ne h8, beq_false_of_ne h9, beq_false_of_ne h10,
                                  beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h13,
                                  Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hnode

/-! ## 6. Wire-Slice Injectivity & Sorted Duplicate-Key Equivalence (`<= std3`) -/

/-- Exact wire-slice injectivity for all 13 legal BARE `map` key types (`<= std3`). -/
theorem decodeKeyAt_eq_iff_extract_eq {k : KeyTy} {bs : ByteArray}
    {p1 q1 p2 q2 : Nat} {v1 v2 : BareVal}
    (h1 : decodeKeyAt k bs p1 = some (v1, q1))
    (h2 : decodeKeyAt k bs p2 = some (v2, q2)) :
    v1 = v2 ↔ bs.extract p1 q1 = bs.extract p2 q2 := by
  obtain ⟨hwt1, _, _, hex1⟩ := encodeKey_of_decodeKeyAt h1
  obtain ⟨hwt2, _, _, hex2⟩ := encodeKey_of_decodeKeyAt h2
  rw [hex1, hex2]
  constructor
  · intro heq; rw [heq]
  · intro henc
    have hd1 := decodeKeyAt_encodeKey_append hwt1 ByteArray.empty ByteArray.empty
    have hd2 := decodeKeyAt_encodeKey_append hwt2 ByteArray.empty ByteArray.empty
    rw [henc, hd2] at hd1; simp only [Option.some.injEq, Prod.mk.injEq] at hd1; exact hd1.1.symm

theorem hasNoDupsB_iff_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), hasNoDupsB xs = true ↔ xs.Nodup
  | [] => by dsimp only [hasNoDupsB]; simp only [true_iff]; exact List.nodup_nil
  | x :: xs => by
    dsimp only [hasNoDupsB]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons,
      hasNoDupsB_iff_nodup xs]
    constructor
    · rintro ⟨hc, hn⟩
      exact ⟨fun hm => (by have h := List.contains_iff_mem.mpr hm; rw [h] at hc; cases hc), hn⟩
    · rintro ⟨hm, hn⟩
      exact ⟨Bool.eq_false_iff.mpr (fun hc => hm (List.contains_iff_mem.mp hc)), hn⟩

theorem lexBytesLe_refl : ∀ (xs : List UInt8), lexBytesLe xs xs = true
  | [] => rfl
  | x :: xs => by
    dsimp only [lexBytesLe]
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]
    exact lexBytesLe_refl xs

theorem lexBytesLe_total : ∀ (xs ys : List UInt8),
    xs.length = ys.length → lexBytesLe xs ys = true ∨ lexBytesLe ys xs = true
  | [], [], _ => Or.inl rfl
  | a :: as, b :: bs, hlen => by
    dsimp only [lexBytesLe]
    by_cases h1 : a.toNat < b.toNat
    · exact Or.inl (by simp only [h1, ↓reduceIte])
    · by_cases h2 : b.toNat < a.toNat
      · exact Or.inr (by simp only [h2, ↓reduceIte])
      · simp only [h1, h2, ↓reduceIte]
        exact lexBytesLe_total as bs (Nat.succ.inj hlen)

theorem lexBytesLe_trans : ∀ (xs ys zs : List UInt8),
    xs.length = ys.length → ys.length = zs.length →
    lexBytesLe xs ys = true → lexBytesLe ys zs = true → lexBytesLe xs zs = true
  | [], [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, h1, h2, hab, hbc => by
    dsimp only [lexBytesLe] at hab hbc ⊢
    by_cases hlt1 : a.toNat < b.toNat
    · by_cases hlt2 : b.toNat < c.toNat
      · simp only [Nat.lt_trans hlt1 hlt2, ↓reduceIte]
      · by_cases hgt2 : b.toNat > c.toNat
        · simp only [hlt2, hgt2, ↓reduceIte] at hbc; cases hbc
        · simp only [Nat.lt_of_lt_of_le hlt1 (Nat.le_of_not_lt hgt2), ↓reduceIte]
    · by_cases hgt1 : a.toNat > b.toNat
      · simp only [hlt1, hgt1, ↓reduceIte] at hab; cases hab
      · simp only [hlt1, hgt1, ↓reduceIte] at hab
        by_cases hlt2 : b.toNat < c.toNat
        · simp only [Nat.lt_of_le_of_lt (Nat.le_of_not_lt hgt1) hlt2, ↓reduceIte]
        · by_cases hgt2 : b.toNat > c.toNat
          · simp only [hlt2, hgt2, ↓reduceIte] at hbc; cases hbc
          · simp only [hlt2, hgt2, ↓reduceIte] at hbc
            have heq : a.toNat = c.toNat :=
              (nat_eq_of_not_lt_gt hlt1 hgt1).trans (nat_eq_of_not_lt_gt hlt2 hgt2)
            rw [heq, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]
            exact lexBytesLe_trans as bs cs (Nat.succ.inj h1) (Nat.succ.inj h2) hab hbc

theorem lexBytesLe_antisymm : ∀ (xs ys : List UInt8),
    xs.length = ys.length →
    lexBytesLe xs ys = true → lexBytesLe ys xs = true → xs = ys
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, hlen, hab, hba => by
    dsimp only [lexBytesLe] at hab hba
    by_cases hlt1 : a.toNat < b.toNat
    · rw [ite_eq_right (Nat.not_lt_of_gt hlt1), ite_eq_left hlt1] at hba; cases hba
    · by_cases hgt1 : a.toNat > b.toNat
      · simp only [hlt1, hgt1, ↓reduceIte] at hab; cases hab
      · have heq : a = b := UInt8.toNat.inj (nat_eq_of_not_lt_gt hlt1 hgt1)
        subst heq
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)] at hab hba
        rw [lexBytesLe_antisymm as bs (Nat.succ.inj hlen) hab hba]

theorem wireSlice_size_of_le {wire : ByteArray} {d : Nat × Nat} (h : d.1 + d.2 ≤ wire.size) :
    (wireSlice wire d).data.toList.length = d.2 := by
  change (wire.extract d.1 (d.1 + d.2)).size = d.2
  rw [ByteArray.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]

theorem sliceLe_total {wire : ByteArray} {d1 d2 : Nat × Nat}
    (h1 : d1.1 + d1.2 ≤ wire.size) (h2 : d2.1 + d2.2 ≤ wire.size) :
    sliceLe wire d1 d2 = true ∨ sliceLe wire d2 d1 = true := by
  unfold sliceLe
  by_cases hlt : d1.2 < d2.2
  · exact Or.inl (by simp [hlt])
  · by_cases hgt : d1.2 > d2.2
    · exact Or.inr (by simp [hgt])
    · have heq := nat_eq_of_not_lt_gt hlt hgt
      simp only [hlt, hgt, ↓reduceIte]
      exact lexBytesLe_total _ _ (by rw [wireSlice_size_of_le h1, wireSlice_size_of_le h2, heq])

theorem sliceLe_trans {wire : ByteArray} {d1 d2 d3 : Nat × Nat}
    (h1 : d1.1 + d1.2 ≤ wire.size) (h2 : d2.1 + d2.2 ≤ wire.size) (h3 : d3.1 + d3.2 ≤ wire.size)
    (hab : sliceLe wire d1 d2 = true) (hbc : sliceLe wire d2 d3 = true) :
    sliceLe wire d1 d3 = true := by
  unfold sliceLe at hab hbc ⊢
  by_cases h12 : d1.2 < d2.2
  · by_cases h23 : d2.2 < d3.2
    · simp [Nat.lt_trans h12 h23]
    · by_cases hgt23 : d2.2 > d3.2
      · simp [h23, hgt23] at hbc
      · simp [Nat.lt_of_lt_of_le h12 (Nat.le_of_not_lt hgt23)]
  · by_cases hgt12 : d1.2 > d2.2
    · simp [h12, hgt12] at hab
    · simp only [h12, hgt12, ↓reduceIte] at hab
      by_cases h23 : d2.2 < d3.2
      · simp [Nat.lt_of_le_of_lt (Nat.le_of_not_lt hgt12) h23]
      · by_cases hgt23 : d2.2 > d3.2
        · simp [h23, hgt23] at hbc
        · simp only [h23, hgt23, ↓reduceIte] at hbc
          have he12 := nat_eq_of_not_lt_gt h12 hgt12
          have he23 := nat_eq_of_not_lt_gt h23 hgt23
          rw [he12, he23, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]
          exact lexBytesLe_trans _ _ _
            (by rw [wireSlice_size_of_le h1, wireSlice_size_of_le h2, he12])
            (by rw [wireSlice_size_of_le h2, wireSlice_size_of_le h3, he23]) hab hbc

theorem sliceLe_antisymm {wire : ByteArray} {d1 d2 : Nat × Nat}
    (h1 : d1.1 + d1.2 ≤ wire.size) (h2 : d2.1 + d2.2 ≤ wire.size)
    (hab : sliceLe wire d1 d2 = true) (hba : sliceLe wire d2 d1 = true) :
    wireSlice wire d1 = wireSlice wire d2 := by
  unfold sliceLe at hab hba
  by_cases h12 : d1.2 < d2.2
  · rw [ite_eq_right (Nat.not_lt_of_gt h12), ite_eq_left h12] at hba; cases hba
  · by_cases hgt12 : d1.2 > d2.2
    · simp [h12, hgt12] at hab
    · have he12 := nat_eq_of_not_lt_gt h12 hgt12
      rw [he12, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)] at hab hba
      exact ByteArray.ext (Array.ext' (lexBytesLe_antisymm _ _
        (by rw [wireSlice_size_of_le h1, wireSlice_size_of_le h2, he12]) hab hba))

theorem sliceLe_refl_of_eq {wire : ByteArray} {d1 d2 : Nat × Nat}
    (h1 : d1.1 + d1.2 ≤ wire.size) (h2 : d2.1 + d2.2 ≤ wire.size)
    (heq : wireSlice wire d1 = wireSlice wire d2) : sliceLe wire d1 d2 = true := by
  have hlen : d1.2 = d2.2 := by
    have h := congrArg (fun ba : ByteArray => ba.data.toList.length) heq
    rwa [wireSlice_size_of_le h1, wireSlice_size_of_le h2] at h
  unfold sliceLe
  rw [hlen, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), heq]
  exact lexBytesLe_refl _

theorem noAdjDupSlices_iff_nodup {wire : ByteArray} :
    ∀ (ds : List (Nat × Nat)),
      (∀ d ∈ ds, d.1 + d.2 ≤ wire.size) →
      ds.Pairwise (fun a b => sliceLe wire a b = true) →
      (noAdjDupSlices wire ds = true ↔ (ds.map (wireSlice wire)).Nodup)
  | [], _, _ => by
    dsimp only [noAdjDupSlices]; simp only [true_iff, List.map_nil]; exact List.nodup_nil
  | [_], _, _ => by
    dsimp only [noAdjDupSlices]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self]
  | d1 :: d2 :: rest, hbd, hpw => by
    dsimp only [noAdjDupSlices]
    simp only [Bool.and_eq_true, bne_iff_ne]
    rw [List.map_cons, List.nodup_cons]
    have hpw_tail := (List.pairwise_cons.mp hpw).2
    have hle12 : sliceLe wire d1 d2 = true := (List.pairwise_cons.mp hpw).1 d2 List.mem_cons_self
    have hbd1 : d1.1 + d1.2 ≤ wire.size := hbd d1 List.mem_cons_self
    have hbd2 : d2.1 + d2.2 ≤ wire.size := hbd d2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hbd_tail : ∀ d ∈ d2 :: rest, d.1 + d.2 ≤ wire.size :=
      fun d hd => hbd d (List.mem_cons_of_mem _ hd)
    rw [noAdjDupSlices_iff_nodup (d2 :: rest) hbd_tail hpw_tail]
    constructor
    · rintro ⟨hne12, hnodup⟩
      refine ⟨?_, hnodup⟩
      intro hmem
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hmem
      rcases hmem with heq | ⟨dk, hdk, hslice⟩
      · exact hne12 heq
      · have hle2k : sliceLe wire d2 dk = true := (List.pairwise_cons.mp hpw_tail).1 dk hdk
        have hbdk : dk.1 + dk.2 ≤ wire.size :=
          hbd dk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdk))
        have hlek1 : sliceLe wire dk d1 = true := sliceLe_refl_of_eq hbdk hbd1 hslice
        have hle21 : sliceLe wire d2 d1 = true := sliceLe_trans hbd2 hbdk hbd1 hle2k hlek1
        exact hne12 (sliceLe_antisymm hbd1 hbd2 hle12 hle21)
    · rintro ⟨hnotmem, hnodup⟩
      exact ⟨fun heq => hnotmem (by simp [heq]), hnodup⟩

theorem noAdjDupSlices_perm_iff {wire : ByteArray} {orig sorted : List (Nat × Nat)}
    (hperm : orig.Perm sorted)
    (hbd : ∀ d ∈ orig, d.1 + d.2 ≤ wire.size)
    (hpw : sorted.Pairwise (fun a b => sliceLe wire a b = true)) :
    noAdjDupSlices wire sorted = hasNoDupsB (orig.map (wireSlice wire)) := by
  have hbd' : ∀ d ∈ sorted, d.1 + d.2 ≤ wire.size := fun d hd => hbd d (hperm.mem_iff.mpr hd)
  apply Bool.eq_iff_iff.mpr
  rw [noAdjDupSlices_iff_nodup sorted hbd' hpw, hasNoDupsB_iff_nodup]
  exact (hperm.map (wireSlice wire)).nodup_iff.symm

/-! ## 7. Tape Codec, Depth Weight, & Stack Bound Lemmas (`<= std3`) -/

theorem encodeTapeNodes_append (wire : ByteArray) (xs ys : List TapeNode) :
    encodeTapeNodes wire (xs ++ ys) =
      match encodeTapeNodes wire xs, encodeTapeNodes wire ys with
      | some a, some b => some (a ++ b)
      | _, _ => none := by
  induction xs with
  | nil =>
    dsimp only [List.nil_append, encodeTapeNodes]
    cases h : encodeTapeNodes wire ys with
    | none => rfl
    | some b => dsimp only; rw [ByteArray.empty_append]
  | cons x rest ih =>
    dsimp only [List.cons_append, encodeTapeNodes]
    cases hx : encodeTapeNode wire x with
    | none => rfl
    | some bx =>
      dsimp only; rw [ih]
      cases hr : encodeTapeNodes wire rest with
      | none => rfl
      | some br =>
        dsimp only
        cases hy : encodeTapeNodes wire ys with
        | none => rfl
        | some by_ => dsimp only; rw [ByteArray.append_assoc]

theorem depthWeight_pos (B : Nat) : ∀ d, 1 ≤ depthWeight B d
  | 0 => Nat.le_refl 1
  | _ + 1 => Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)

theorem depthWeight_mono (B : Nat) : ∀ {d1 d2}, d1 ≤ d2 → depthWeight B d1 ≤ depthWeight B d2
  | 0, 0, _ => Nat.le_refl _
  | 0, d2 + 1, _ => depthWeight_pos B (d2 + 1)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left (B + 2)
      (Nat.add_le_add_right (depthWeight_mono B (Nat.le_of_succ_le_succ h)) 1)) 2

theorem depthWeight_lt_of_lt (B : Nat) {d1 d2 : Nat} (h : d1 < d2) :
    depthWeight B d1 < depthWeight B d2 := by
  cases d2 with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ d2' =>
    have h1 : depthWeight B d2' + 1 ≤ (B + 2) * (depthWeight B d2' + 1) := by
      have hm := Nat.mul_le_mul_right (depthWeight B d2' + 1)
        (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 B))
      rwa [Nat.one_mul] at hm
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans (depthWeight_mono B (Nat.le_of_lt_succ h)) (Nat.le_trans (Nat.le_succ _) h1))
      (Nat.lt_add_of_pos_right Nat.zero_lt_two)

theorem stackDepthOk_length_le {r : BareRom} :
    ∀ fs, StackDepthOk r fs → (∀ f ∈ fs, frameDepthBound r f ≤ r.maxDepth.toNat) →
      fs.length ≤ r.maxDepth.toNat + 1 := by
  have haux : ∀ fs lo lim, StackDepthOk r fs →
      (∀ f ∈ fs, lo ≤ frameDepthBound r f ∧ frameDepthBound r f ≤ lim) →
      fs.length ≤ lim + 1 - lo := by
    intro fs
    induction fs with
    | nil => intro _ _ _ _; exact Nat.zero_le _
    | cons f rest ih =>
      intro lo lim hok hbd
      cases rest with
      | nil =>
        have hf := hbd f List.mem_cons_self
        exact Nat.le_sub_of_add_le
          (Nat.add_comm 1 lo ▸ Nat.succ_le_succ (Nat.le_trans hf.1 hf.2))
      | cons f2 tl =>
        rcases hok with ⟨hlt, hok2⟩
        have hf1 := hbd f List.mem_cons_self
        have hrec := ih (lo + 1) lim hok2 fun g hg => by
          have hg0 := hbd g (List.mem_cons_of_mem _ hg)
          have hge : frameDepthBound r f2 ≤ frameDepthBound r g := by
            clear ih hbd hf1 hlt
            induction tl generalizing f2 with
            | nil =>
              simp only [List.mem_singleton] at hg; subst hg; exact Nat.le_refl _
            | cons f3 tl' ih2 =>
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact Nat.le_refl _
              · rcases hok2 with ⟨hlt23, hok3⟩
                exact Nat.le_trans (Nat.le_of_lt hlt23) (ih2 f3 hok3 hg')
          exact ⟨Nat.le_trans (Nat.lt_of_le_of_lt hf1.1 hlt) hge, hg0.2⟩
        exact nat_sub_succ_add1 (Nat.lt_succ_of_le (Nat.le_trans hf1.1 hf1.2)) ▸
          Nat.succ_le_succ hrec
  intro fs hok hle
  simpa using haux fs 0 r.maxDepth.toNat hok (fun f hf => ⟨Nat.zero_le _, hle f hf⟩)

end LeanQbe.T.Frontend.Bare.Vm

end
