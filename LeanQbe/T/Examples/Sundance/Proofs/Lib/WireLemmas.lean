/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import Init.Omega

/-!
# Pure Roundtrip, Alignment & Disambiguation Lemmas for `Sundance.Ref.Wire` (`WireLemmas`)

Separated from `Sundance/Ref/Wire.lean` to strictly obey Firewall Rule `[P-Ref]` (`0` theorems
in `Ref/`). All proofs are `<= std3` (`0` sorry, `0` unsafe, `0` tactic-lib public imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref

/-! ## 1. Opcode-Strict Routing & `"BVP1"` Magic-Collision Disambiguation -/

/-- Routing `(k.toOpcFlags)` always recovers `some k` strictly from `(opc, flags)`. -/
public theorem routeAuxSubKind_toOpcFlags (k : AuxSubKind) :
    routeAuxSubKind k.toOpcFlags.1 k.toOpcFlags.2 = some k := by
  cases k <;> rfl

/-- `AuxSubKind.toOpcFlags` is injective across all 8 sub-checker routes. -/
public theorem auxSubKind_toOpcFlags_injective {a b : AuxSubKind}
    (h : a.toOpcFlags = b.toOpcFlags) : a = b := by
  have h1 := congrArg (fun p => routeAuxSubKind p.1 p.2) h
  rw [routeAuxSubKind_toOpcFlags, routeAuxSubKind_toOpcFlags] at h1
  exact Option.some.inj h1

/-- **Critical `"BVP1"` Magic-Byte Disambiguation Theorem:**
`StepOp.subBvp` (`0x0085`) ALWAYS routes to 64-bit `GrindCheckers.BvPoly` (`.bvp1_64`) and
`StepOp.subArt` (`0x0088`) ALWAYS routes to 32-bit `Bitblast` (`.bvp1_32`), with distinct
routes, independent of the shared `"BVP1"` (`0x31505642`) payload magic. -/
public theorem bvp1_magic_disambiguated_by_opc :
    routeAuxSubKind StepOp.subBvp.toUInt16 0 = some .bvp1_64 ∧
    routeAuxSubKind StepOp.subArt.toUInt16 0 = some .bvp1_32 ∧
    AuxSubKind.bvp1_64 ≠ AuxSubKind.bvp1_32 :=
  ⟨rfl, rfl, by decide⟩

/-- `StepOp.subLia` (`0x0087`) partitions cleanly into Phase-1 active B&B (`flags = 0`) and
reserved `GrindCheckers.Cutsat` (`flags = 1`), failing closed on all other flags. -/
public theorem subLia_flags_partition (flags : UInt16) :
    (flags = 0 →
      routeAuxSubKind StepOp.subLia.toUInt16 flags = some .liaBb ∧
      AuxSubKind.liaBb.isActivePhase1 = true) ∧
    (flags = 1 →
      routeAuxSubKind StepOp.subLia.toUInt16 flags = some .liaCutsat ∧
      AuxSubKind.liaCutsat.isActivePhase1 = false) ∧
    (flags ≠ 0 → flags ≠ 1 →
      routeAuxSubKind StepOp.subLia.toUInt16 flags = none) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro rfl; exact ⟨rfl, rfl⟩
  · intro h0 h1
    unfold routeAuxSubKind
    rw [StepOp.ofUInt16?_toUInt16]
    unfold routeAuxSubKind.match_1
    unfold routeAuxSubKind._sparseCasesOn_1 routeAuxSubKind._sparseCasesOn_2
    dsimp only
    rw [dite_eq_right h0, dite_eq_right h1]

/-! ## 2. `LitMapEntry` & `BbTreeNode` Exact Byte Roundtrips -/

public theorem litMapEntry_toBytesLE_length (e : LitMapEntry) :
    e.toBytesLE.length = litMapEntryBytes := rfl

public theorem litMapEntry_ofBytesLE?_toBytesLE (e : LitMapEntry) :
    LitMapEntry.ofBytesLE? e.toBytesLE = some e := by
  rcases e with ⟨v, t⟩
  have hv := u32OfBytesLE?_toBytesLE v
  have ht := u32OfBytesLE?_toBytesLE t
  dsimp only [LitMapEntry.ofBytesLE?, LitMapEntry.toBytesLE, u32ToBytesLE,
    List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at hv ht
  rw [hv, ht]
  rfl

public theorem bbNodeTag_ofUInt32?_toUInt32 (t : BbNodeTag) :
    BbNodeTag.ofUInt32? t.toUInt32 = some t := by
  cases t <;> rfl

public theorem bbNodeTag_toUInt32_injective {a b : BbNodeTag}
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have h' := congrArg BbNodeTag.ofUInt32? h
  rw [bbNodeTag_ofUInt32?_toUInt32, bbNodeTag_ofUInt32?_toUInt32] at h'
  exact Option.some.inj h'

public theorem bbTreeNode_toBytesLE_length (n : BbTreeNode) :
    n.toBytesLE.length = bbNodeBytes := rfl

public theorem bbTreeNode_ofBytesLE?_toBytesLE (n : BbTreeNode) :
    BbTreeNode.ofBytesLE? n.toBytesLE = some n := by
  rcases n with ⟨tag, w1, w2, w3, w4, w5⟩
  have h0 := u32OfBytesLE?_toBytesLE tag.toUInt32
  have h1 := u32OfBytesLE?_toBytesLE w1
  have h2 := u32OfBytesLE?_toBytesLE w2
  have h3 := u32OfBytesLE?_toBytesLE w3
  have h4 := u32OfBytesLE?_toBytesLE w4
  have h5 := u32OfBytesLE?_toBytesLE w5
  dsimp only [BbTreeNode.ofBytesLE?, BbTreeNode.toBytesLE, u32ToBytesLE,
    List.cons_append, List.nil_append]
  dsimp only [u32ToBytesLE] at h0 h1 h2 h3 h4 h5
  rw [h0, h1, h2, h3, h4, h5]
  dsimp only [bind, Option.bind]
  rw [bbNodeTag_ofUInt32?_toUInt32]

/-! ## 3. Padding, Slice, and Array Roundtrip Lemmas -/

public theorem pad8_length_eq_align8 (bs : List UInt8) :
    (pad8 bs).length = align8 bs.length := by
  unfold pad8 align8
  by_cases h : bs.length % 8 = 0
  · simp [h]; omega
  · simp [h]; omega

public theorem pad8_length_mod8 (bs : List UInt8) :
    (pad8 bs).length % 8 = 0 := by
  rw [pad8_length_eq_align8]
  exact align8_mod bs.length

public theorem pad8_length_ge (bs : List UInt8) :
    bs.length ≤ (pad8 bs).length := by
  rw [pad8_length_eq_align8]
  exact align8_ge bs.length

public theorem encodeU32List_length (ws : List UInt32) :
    (encodeU32List ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [encodeU32List, List.flatMap_cons, List.length_append, u32ToBytesLE_length,
      List.length_cons]
    simp only [encodeU32List] at ih
    omega

public theorem decodeU32ListAux_encode (ws acc : List UInt32) :
    decodeU32ListAux ws.length (encodeU32List ws) acc = some (acc.reverse ++ ws) := by
  induction ws generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons w ws ih =>
    have hw := u32OfBytesLE?_toBytesLE w
    rw [List.length_cons, encodeU32List, List.flatMap_cons]
    dsimp only [u32ToBytesLE] at hw ⊢
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    dsimp only [decodeU32ListAux]
    rw [hw]
    dsimp only
    have hih := ih (w :: acc)
    dsimp only [encodeU32List] at hih
    rw [hih, List.reverse_cons, List.append_assoc]
    rfl

public theorem encodeU64List_length (ws : List UInt64) :
    (encodeU64List ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [encodeU64List, List.flatMap_cons, List.length_append, u64ToBytesLE_length,
      List.length_cons]
    simp only [encodeU64List] at ih
    omega

public theorem decodeU64ListAux_encode (ws acc : List UInt64) :
    decodeU64ListAux ws.length (encodeU64List ws) acc = some (acc.reverse ++ ws) := by
  induction ws generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons w ws ih =>
    have hw := u64OfBytesLE?_toBytesLE w
    rw [List.length_cons, encodeU64List, List.flatMap_cons]
    dsimp only [u64ToBytesLE, u32ToBytesLE, List.cons_append, List.nil_append] at hw ⊢
    repeat rw [List.cons_append]
    dsimp only [decodeU64ListAux]
    rw [hw]
    dsimp only
    have hih := ih (w :: acc)
    dsimp only [encodeU64List] at hih
    rw [hih, List.reverse_cons, List.append_assoc]
    rfl

public theorem encodeLitMap_length (entries : Array LitMapEntry) :
    (encodeLitMap entries).length = litMapEntryBytes * entries.size := by
  unfold encodeLitMap
  have h : ∀ l : List LitMapEntry, (l.flatMap LitMapEntry.toBytesLE).length =
      litMapEntryBytes * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, litMapEntry_toBytesLE_length,
        List.length_cons, ih]
      simp [litMapEntryBytes]
      omega
  simpa using h entries.toList

private theorem decodeLitMapAux_flatMap (es acc : List LitMapEntry) :
    decodeLitMapAux es.length (es.flatMap LitMapEntry.toBytesLE) acc =
      some (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons e es ih =>
    have hlen : e.toBytesLE.length = litMapEntryBytes := litMapEntry_toBytesLE_length e
    have hge : ¬ (e.toBytesLE ++ es.flatMap LitMapEntry.toBytesLE).length < litMapEntryBytes := by
      simp [hlen]
    have htake : (e.toBytesLE ++ es.flatMap LitMapEntry.toBytesLE).take litMapEntryBytes =
        e.toBytesLE := by
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have hdrop : (e.toBytesLE ++ es.flatMap LitMapEntry.toBytesLE).drop litMapEntryBytes =
        es.flatMap LitMapEntry.toBytesLE := by
      rw [← hlen, List.drop_left]
    rw [List.length_cons, List.flatMap_cons]
    dsimp only [decodeLitMapAux]
    rw [ite_eq_right hge, htake, hdrop, litMapEntry_ofBytesLE?_toBytesLE]
    dsimp only
    rw [ih (e :: acc), List.reverse_cons, List.append_assoc]
    rfl

public theorem decodeLitMap?_encodeLitMap (entries : Array LitMapEntry) :
    decodeLitMap? (encodeLitMap entries) 0 entries.size = some entries := by
  unfold decodeLitMap? sliceBytes
  have hlen := encodeLitMap_length entries
  have hle : 0 + litMapEntryBytes * entries.size ≤ (encodeLitMap entries).length := by omega
  split
  · simp only [List.drop_zero, ← hlen, List.take_length]
    unfold encodeLitMap
    have hsz : entries.toList.length = entries.size := Array.length_toList
    rw [← hsz, decodeLitMapAux_flatMap]
    simp
  · omega

public theorem encodeBbTree_length (nodes : Array BbTreeNode) :
    (encodeBbTree nodes).length = bbNodeBytes * nodes.size := by
  unfold encodeBbTree
  have h : ∀ l : List BbTreeNode, (l.flatMap BbTreeNode.toBytesLE).length =
      bbNodeBytes * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.flatMap_cons, List.length_append, bbTreeNode_toBytesLE_length,
        List.length_cons, ih]
      simp [bbNodeBytes]
      omega
  simpa using h nodes.toList

private theorem decodeBbTreeAux_flatMap (ns acc : List BbTreeNode) :
    decodeBbTreeAux ns.length (ns.flatMap BbTreeNode.toBytesLE) acc =
      some (acc.reverse ++ ns) := by
  induction ns generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons n ns ih =>
    have hlen : n.toBytesLE.length = bbNodeBytes := bbTreeNode_toBytesLE_length n
    have hge : ¬ (n.toBytesLE ++ ns.flatMap BbTreeNode.toBytesLE).length < bbNodeBytes := by
      simp [hlen]
    have htake : (n.toBytesLE ++ ns.flatMap BbTreeNode.toBytesLE).take bbNodeBytes =
        n.toBytesLE := by
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have hdrop : (n.toBytesLE ++ ns.flatMap BbTreeNode.toBytesLE).drop bbNodeBytes =
        ns.flatMap BbTreeNode.toBytesLE := by
      rw [← hlen, List.drop_left]
    rw [List.length_cons, List.flatMap_cons]
    dsimp only [decodeBbTreeAux]
    rw [ite_eq_right hge, htake, hdrop, bbTreeNode_ofBytesLE?_toBytesLE]
    dsimp only
    rw [ih (n :: acc), List.reverse_cons, List.append_assoc]
    rfl

public theorem decodeBbTree?_encodeBbTree (nodes : Array BbTreeNode) :
    decodeBbTree? (encodeBbTree nodes) 0 nodes.size = some nodes := by
  unfold decodeBbTree? sliceBytes
  have hlen := encodeBbTree_length nodes
  have hle : 0 + bbNodeBytes * nodes.size ≤ (encodeBbTree nodes).length := by omega
  split
  · simp only [List.drop_zero, ← hlen, List.take_length]
    unfold encodeBbTree
    have hsz : nodes.toList.length = nodes.size := Array.length_toList
    rw [← hsz, decodeBbTreeAux_flatMap]
    simp
  · omega

/-! ## 4. `SundanceWorkLayout` 8-Byte Alignment & Disjointness Bounds -/

public theorem workLayout_aligned (nSteps maxDepth maxLits subWorkBytes : Nat) :
    let lay := computeSundanceWorkLayout nSteps maxDepth maxLits subWorkBytes
    lay.factOff % 8 = 0 ∧
    lay.scopeOff % 8 = 0 ∧
    lay.litMapOff % 8 = 0 ∧
    lay.subWorkOff % 8 = 0 ∧
    lay.totalBytes % 8 = 0 := by
  dsimp [computeSundanceWorkLayout, sundanceStateHeaderBytes, cpcStateHeaderBytes]
  exact ⟨by decide, align8_mod _, align8_mod _, align8_mod _, align8_mod _⟩

public theorem workLayout_ordered (nSteps maxDepth maxLits subWorkBytes : Nat) :
    let lay := computeSundanceWorkLayout nSteps maxDepth maxLits subWorkBytes
    sundanceStateHeaderBytes = lay.factOff ∧
    lay.factOff + nSteps * 4 ≤ lay.scopeOff ∧
    lay.scopeOff + maxDepth * scopeEntryBytes ≤ lay.litMapOff ∧
    lay.litMapOff + maxLits * litMapEntryBytes ≤ lay.subWorkOff ∧
    lay.subWorkOff + subWorkBytes ≤ lay.totalBytes := by
  dsimp [computeSundanceWorkLayout]
  exact ⟨rfl, align8_ge _, align8_ge _, align8_ge _, align8_ge _⟩

end LeanQbe.T.Examples.Sundance.Proofs.Lib
