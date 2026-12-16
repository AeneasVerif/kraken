/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.Spec

/-!
# Universal Verified `BareVM` Refinement Against `Bare.Denote` (`Frontend.Bare.Vm.SpecRefine`)

Pure, architecture-free (`0` FrameCalc/ISA imports, `<= std3`) refinement proofs connecting the
abstract `"BAR1"` stack machine (`Vm.Spec`) directly to merged `BARE-1` `Bare.Denote`:

1. `vmEvalLeaf_refines_decodeAt`: every leaf opcode (`uint`, `int`, `u8..u64`, `i8..i64`, `f32`,
   `f64`, `data[N]`, `bool`, `void`, `str`, `data`, `enum`) matches `Bare.Denote.decodeAt` and
   emits a `TapeNode` encoding the exact consumed wire slice.
2. `vmRunFuel_val_refines`, `vmRunAt_refines_decodeAt`, `vmRunExact_refines_decodeExact`:
   exact bidirectional soundness, completeness, and flat-tape wire identity
   (`encodeTapeNodes wire tape = some wire`, `decodeExact ty wire = some v`, `encode ty v = wire`).
3. `VmStateWf` & `vmStep_wf_and_weight`: proves tight stack-depth (`≤ maxDepth + 1`), key-stack
   (`≤ pos ≤ wire.size`), in-bounds slice descriptors, and strict single-`Nat` `stackWeight`
   decrease on every `vmStep` (used directly by `ProofsVm.lean`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare.Vm

open LeanQbe.T.Frontend.Bare

/-- Well-formedness of one `VmFrame` relative to `(r, wire)`. -/
def FrameWf (r : BareRom) (wire : ByteArray) : VmFrame → Prop
  | .val tid => tid < r.nodes.size
  | .list elemTid rem =>
    ∃ h : elemTid < r.nodes.size, r.nodes[elemTid].opc ≠ opVoid ∧ rem ≤ wire.size
  | .struct_ stid foff rem =>
    ∃ hst : stid < r.nodes.size,
      r.nodes[stid].opc = opStruct ∧
      r.nodes[stid].a.toNat ≤ foff ∧
      foff + rem = r.nodes[stid].a.toNat + r.nodes[stid].b.toNat ∧
      foff + rem ≤ r.fields.size
  | .map mtid foff rem _ =>
    ∃ hmt : mtid < r.nodes.size,
      r.nodes[mtid].opc = opMap ∧
      r.nodes[mtid].a.toNat = foff ∧
      foff + 2 ≤ r.fields.size ∧
      rem ≤ wire.size

/-- Monotone `keyBase` ordering for nested `.map` frames (`outerBase ≤ innerBase ≤ ks.length`). -/
def StackKeysOk : Nat → List VmFrame → Prop
  | _, [] => True
  | klen, .map _ _ _ kb :: rest => kb ≤ klen ∧ StackKeysOk kb rest
  | klen, _ :: rest => StackKeysOk klen rest

/-- Full VM runtime state invariant preserved by every `vmStep`. -/
def VmStateWf (r : BareRom) (wire : ByteArray) (pos : Nat)
    (ks : List (Nat × Nat)) (fs : List VmFrame) : Prop :=
  pos ≤ wire.size ∧
  ks.length ≤ pos ∧
  (∀ d ∈ ks, d.1 + d.2 ≤ pos) ∧
  StackDepthOk r fs ∧
  StackKeysOk ks.length fs ∧
  (∀ f ∈ fs, FrameWf r wire f ∧ frameDepthBound r f ≤ r.maxDepth.toNat)

end LeanQbe.T.Frontend.Bare.Vm

end

public section

namespace LeanQbe.T.Frontend.Bare.Vm

open LeanQbe.T.Frontend.Bare

private theorem encodeTapeNodes_nil_extract (wire : ByteArray) (p : Nat) :
    encodeTapeNodes wire [] = some (wire.extract p p) := by
  dsimp only [encodeTapeNodes]
  simp

private theorem encodeTapeNodes_singleton {wire : ByteArray} {tn : TapeNode} {bs : ByteArray}
    (h : encodeTapeNode wire tn = some bs) :
    encodeTapeNodes wire [tn] = some bs := by
  dsimp only [encodeTapeNodes]
  rw [h]
  simp only []
  exact congrArg some ByteArray.append_empty

private theorem encodeTapeNodes_cons {wire : ByteArray} {tn : TapeNode} {tl : List TapeNode}
    {b1 b2 : ByteArray}
    (h1 : encodeTapeNode wire tn = some b1) (h2 : encodeTapeNodes wire tl = some b2) :
    encodeTapeNodes wire (tn :: tl) = some (b1 ++ b2) := by
  dsimp only [encodeTapeNodes]
  rw [h1, h2]

private theorem vmRunFuel_step_none {r : BareRom} {wire : ByteArray}
    {fuel pos : Nat} {ks : List (Nat × Nat)} {f : VmFrame} {rest : List VmFrame}
    (hstep : vmStep r wire pos ks (f :: rest) = none) :
    vmRunFuel r wire (fuel + 1) pos ks (f :: rest) = none := by
  dsimp only [vmRunFuel]
  rw [hstep]

private theorem dite_bool_true' {P : Prop} [Decidable P] {f : P → Bool}
    (h : (if hp : P then f hp else false) = true) : ∃ hp : P, f hp = true := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; exact Bool.noConfusion h

private theorem romNodeWfB_optOrList {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} (htid : tid < nodes.size)
    (hnode : romNodeWfB nodes tags fields tid nodes[tid] = true)
    (hopc : nodes[tid].opc = opOpt ∨ nodes[tid].opc = opListVar ∨
      nodes[tid].opc = opListFixed) :
    nodes[tid].a.toNat < tid ∧ ∃ habd : nodes[tid].a.toNat < nodes.size,
      (nodes[nodes[tid].a.toNat]'habd).opc ≠ opVoid := by
  dsimp only [romNodeWfB] at hnode
  rcases hopc with h | h | h <;>
    (rw [h] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode);
     rw [ite_eq_left (by decide)] at hnode)
  all_goals
    simp only [Bool.and_eq_true] at hnode
    obtain ⟨halt, hopt2⟩ := dite_bool_true' hnode.2
    obtain ⟨habd, hnv⟩ := dite_bool_true' hopt2
    exact ⟨halt, habd, bne_iff_ne.mp hnv⟩

private theorem nat_lt_of_add2_le {a sz : Nat} (h : a + 2 ≤ sz) : a < sz :=
  Nat.lt_of_succ_lt (Nat.lt_of_succ_le h)
private theorem nat_sub_succ_lt' {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem nat_off_mul2_1_lt' {off idx cnt sz : Nat}
    (h1 : off + 2 * cnt ≤ sz) (h2 : idx < cnt) : off + 2 * idx + 1 < sz := by
  have h3 : 2 * idx + 2 ≤ 2 * cnt := Nat.mul_succ 2 idx ▸ Nat.mul_le_mul_left 2 h2
  exact Nat.lt_of_lt_of_le (Nat.add_assoc off (2 * idx) 1 ▸ Nat.add_lt_add_left h3 off) h1
private theorem nat_weight_step_lt {cnt B w : Nat} (hcnt : cnt ≤ B) :
    cnt * (w + 1) + 1 < (B + 2) * (w + 1) + 2 :=
  Nat.lt_succ_of_le (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_trans hcnt (Nat.le_add_right B 2))) 1)
private theorem nat_sw_step_le {w1 w2 k r : Nat} (hw : w1 ≤ w2) :
    w1 + ((k * (w2 + 1) + 1) + r) + 1 ≤ (k + 1) * (w2 + 1) + 1 + r := by
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc w1, Nat.add_right_comm _ r 1]
  have h1 : w1 + (k * (w2 + 1) + 1) + 1 ≤ k * (w2 + 1) + (w2 + 1) + 1 := by
    rw [Nat.add_comm w1, Nat.add_assoc (k * (w2 + 1)) 1 w1, Nat.add_comm 1 w1]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hw 1) _) 1
  exact Nat.add_le_add_right h1 r
private theorem nat_fuel_step {a b r f : Nat} (h1 : a < b) (h2 : b + r ≤ f + 1) : a + r ≤ f :=
  Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_add a r ▸ Nat.add_le_add_right h1 r) h2)
private theorem nat_fuel_pop {w r f : Nat} (hw : 1 ≤ w) (hf : w + r ≤ f + 1) : r ≤ f := by
  have h := Nat.add_le_add_right hw r
  rw [Nat.add_comm] at h; exact Nat.le_of_succ_le_succ (Nat.le_trans h hf)
private theorem nat_le_B_wire {a w f : Nat} (h : a ≤ w) : a ≤ w + f + 2 :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_right w f) (Nat.le_add_right _ 2))
private theorem nat_le_B_fields {a w f : Nat} (h : a ≤ f) : a ≤ w + f + 2 :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_left f w) (Nat.le_add_right _ 2))
private theorem nat_u64_toNat_le {p sz : Nat} (h1 : p ≤ sz) (h2 : sz < 2 ^ 64) :
    (UInt64.ofNat p).toNat = p := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 h2)]
private theorem nat_lt_1_add {a b : Nat} (h : a ≤ b) : a < 1 + b :=
  Nat.add_comm 1 b ▸ Nat.lt_succ_of_le h
private theorem nat_pos_of_add_le {a b f : Nat} (ha : 1 ≤ a) (hf : a + b ≤ f) : 1 ≤ f :=
  Nat.le_trans ha (Nat.le_trans (Nat.le_add_right a b) hf)
private theorem nat_sub1_add1 {a : Nat} (h : 1 ≤ a) : a = a - 1 + 1 :=
  (Nat.sub_add_cancel h).symm
private theorem nat_add1_lt_sub {a b c : Nat} (h : a + (b + 1) = c) : a < c := by
  rw [← h]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ b)
private theorem nat_add_succ_comm (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]

private theorem romNodeWfB_map_props {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} (htid : tid < nodes.size)
    (hnode : romNodeWfB nodes tags fields tid nodes[tid] = true)
    (hMap : nodes[tid].opc = opMap) :
    ∃ hbd : nodes[tid].a.toNat + 2 ≤ fields.size,
      (fields[nodes[tid].a.toNat]'(nat_lt_of_add2_le hbd)).toNat < tid ∧
      (fields[nodes[tid].a.toNat + 1]'(Nat.lt_of_succ_le hbd)).toNat < tid ∧
      ∃ hkbd : (fields[nodes[tid].a.toNat]'(nat_lt_of_add2_le hbd)).toNat < nodes.size,
        nodeIsKeyB (nodes[(fields[nodes[tid].a.toNat]'(nat_lt_of_add2_le hbd)).toNat]'hkbd) = true ∧
        ∃ hvbd : (fields[nodes[tid].a.toNat + 1]'(Nat.lt_of_succ_le hbd)).toNat < nodes.size,
          (nodes[(fields[nodes[tid].a.toNat + 1]'(Nat.lt_of_succ_le hbd)).toNat]'hvbd).opc ≠
            opVoid := by
  dsimp only [romNodeWfB] at hnode
  rw [hMap] at hnode
  (repeat rw [ite_eq_right (by decide)] at hnode); rw [ite_eq_left (by decide)] at hnode
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hbd, hm1⟩ := dite_bool_true' hnode.2
  obtain ⟨hklt, hm2⟩ := dite_bool_true' hm1
  obtain ⟨hvlt, hm3⟩ := dite_bool_true' hm2
  obtain ⟨hkbd, hm4⟩ := dite_bool_true' hm3
  obtain ⟨hvbd, hm5⟩ := dite_bool_true' hm4
  simp only [Bool.and_eq_true, bne_iff_ne] at hm5
  exact ⟨hbd, hklt, hvlt, hkbd, hm5.1, hvbd, hm5.2⟩

private theorem romNodeWfB_union_props {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} (htid : tid < nodes.size)
    (hnode : romNodeWfB nodes tags fields tid nodes[tid] = true)
    (hUni : nodes[tid].opc = opUnion) :
    1 ≤ nodes[tid].b.toNat ∧
    nodes[tid].a.toNat + 2 * nodes[tid].b.toNat ≤ tags.size ∧
    (∀ j, j < nodes[tid].b.toNat → (h2 : nodes[tid].a.toNat + 2 * j + 1 < tags.size) →
      tags[nodes[tid].a.toNat + 2 * j + 1]'h2 >>> 32 = 0 ∧
      (tags[nodes[tid].a.toNat + 2 * j + 1]'h2 &&& 0xFFFFFFFF).toNat < tid) ∧
    (∀ i j, i < j → j < nodes[tid].b.toNat →
      (hi : nodes[tid].a.toNat + 2 * i < tags.size) →
      (hj : nodes[tid].a.toNat + 2 * j < tags.size) →
      tags[nodes[tid].a.toNat + 2 * i]'hi < tags[nodes[tid].a.toNat + 2 * j]'hj) := by
  dsimp only [romNodeWfB] at hnode
  rw [hUni] at hnode
  (repeat rw [ite_eq_right (by decide)] at hnode); rw [ite_eq_left (by decide)] at hnode
  simp only [Bool.and_eq_true] at hnode
  exact unionArmsSliceB_props hnode.2

private theorem romNodeWfB_struct_props {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} (htid : tid < nodes.size)
    (hnode : romNodeWfB nodes tags fields tid nodes[tid] = true)
    (hStr : nodes[tid].opc = opStruct) :
    1 ≤ nodes[tid].b.toNat ∧
    nodes[tid].a.toNat + nodes[tid].b.toNat ≤ fields.size ∧
    (∀ j, j < nodes[tid].b.toNat → (hj : nodes[tid].a.toNat + j < fields.size) →
      (fields[nodes[tid].a.toNat + j]'hj).toNat < tid ∧
      ∃ hn : (fields[nodes[tid].a.toNat + j]'hj).toNat < nodes.size,
        nodes[(fields[nodes[tid].a.toNat + j]'hj).toNat].opc ≠ opVoid) := by
  dsimp only [romNodeWfB] at hnode
  rw [hStr] at hnode
  (repeat rw [ite_eq_right (by decide)] at hnode); rw [ite_eq_left (by decide)] at hnode
  simp only [Bool.and_eq_true] at hnode
  exact structFieldsSliceB_props hnode.2

private theorem nodeDepth_optOrList {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (hopc : r.nodes[tid].opc = opOpt ∨ r.nodes[tid].opc = opListVar ∨
      r.nodes[tid].opc = opListFixed)
    (halt : r.nodes[tid].a.toNat < tid) :
    nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
  dsimp only [nodeDepth]
  rw [romNodeDepth.eq_def]
  simp only [htid, ↓reduceDIte]
  have hcond : (r.nodes[tid].opc == opOpt || r.nodes[tid].opc == opListVar ||
      r.nodes[tid].opc == opListFixed) = true := by
    rcases hopc with h | h | h <;> rw [h] <;> rfl
  rw [ite_eq_left (by rw [hcond])]
  simp only [halt, ↓reduceDIte]

private theorem nodeDepth_map {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (hMap : r.nodes[tid].opc = opMap)
    (hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size)
    (hklt : (r.fields[r.nodes[tid].a.toNat]'(Nat.lt_of_succ_lt hbd1)).toNat < tid)
    (hvlt : r.fields[r.nodes[tid].a.toNat + 1].toNat < tid) :
    nodeDepth r tid =
      1 + max (nodeDepth r (r.fields[r.nodes[tid].a.toNat]'(Nat.lt_of_succ_lt hbd1)).toNat)
              (nodeDepth r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat) := by
  dsimp only [nodeDepth]
  rw [romNodeDepth.eq_def]
  simp only [htid, ↓reduceDIte]
  rw [hMap, ite_eq_right (by decide), ite_eq_left (by decide)]
  simp only [hbd1, hklt, hvlt, ↓reduceDIte]

private theorem nodeDepth_union {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (hUni : r.nodes[tid].opc = opUnion) :
    nodeDepth r tid =
      1 + maxUnionDepth r.nodes r.tags r.fields tid
        r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
  dsimp only [nodeDepth]
  rw [romNodeDepth.eq_def]
  simp only [htid, ↓reduceDIte]
  rw [hUni]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]; rfl

private theorem nodeDepth_struct {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (hStr : r.nodes[tid].opc = opStruct) :
    nodeDepth r tid =
      1 + maxStructDepth r.nodes r.tags r.fields tid
        r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
  dsimp only [nodeDepth]
  rw [romNodeDepth.eq_def]
  simp only [htid, ↓reduceDIte]
  rw [hStr]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]; rfl

private theorem romToResolvedTy?_fixed_step {r : BareRom} {tid : Nat} (htid : tid < r.nodes.size)
    (h2 : r.nodes[tid].opc = opFixed) :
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
  rw [h2]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]

private theorem romToResolvedTy?_opt_inv {r : BareRom} {tid : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (hOpt : r.nodes[tid].opc = opOpt)
    (halt : r.nodes[tid].a.toNat < tid) (hty : romToResolvedTy? r tid = some ty) :
    ∃ ity, romToResolvedTy? r r.nodes[tid].a.toNat = some ity ∧ ty = .optional ity := by
  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
  rw [hOpt] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
  rw [ite_eq_left (by decide)] at hty
  simp only [halt, ↓reduceDIte] at hty
  cases h : romToResolvedTy? r r.nodes[tid].a.toNat with
  | none => rw [h] at hty; cases hty
  | some ity => rw [h] at hty; cases hty; exact ⟨ity, rfl, rfl⟩

private theorem romToResolvedTy?_listVar_inv {r : BareRom} {tid : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (hLV : r.nodes[tid].opc = opListVar)
    (halt : r.nodes[tid].a.toNat < tid) (hty : romToResolvedTy? r tid = some ty) :
    ∃ ety, romToResolvedTy? r r.nodes[tid].a.toNat = some ety ∧ ty = .list ety none := by
  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
  rw [hLV] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
  rw [ite_eq_left (by decide)] at hty
  simp only [halt, ↓reduceDIte] at hty
  cases h : romToResolvedTy? r r.nodes[tid].a.toNat with
  | none => rw [h] at hty; cases hty
  | some ety => rw [h] at hty; cases hty; exact ⟨ety, rfl, rfl⟩

private theorem romToResolvedTy?_listFixed_inv {r : BareRom} {tid : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (hLF : r.nodes[tid].opc = opListFixed)
    (halt : r.nodes[tid].a.toNat < tid) (hty : romToResolvedTy? r tid = some ty) :
    ∃ ety, romToResolvedTy? r r.nodes[tid].a.toNat = some ety ∧
      ty = .list ety (some r.nodes[tid].b) := by
  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
  rw [hLF] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
  rw [ite_eq_left (by decide)] at hty
  simp only [halt, ↓reduceDIte] at hty
  cases h : romToResolvedTy? r r.nodes[tid].a.toNat with
  | none => rw [h] at hty; cases hty
  | some ety => rw [h] at hty; cases hty; exact ⟨ety, rfl, rfl⟩

private theorem romToResolvedTy?_union_inv {r : BareRom} {tid : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (hUni : r.nodes[tid].opc = opUnion)
    (hty : romToResolvedTy? r tid = some ty) :
    ∃ arms, collectUnionArms r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 = some arms ∧
      ty = .union arms := by
  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
  rw [hUni] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
  rw [ite_eq_left (by decide)] at hty
  cases h : collectUnionArms r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 with
  | none => rw [h] at hty; cases hty
  | some arms => rw [h] at hty; cases hty; exact ⟨arms, rfl, rfl⟩

private theorem romToResolvedTy?_struct_inv {r : BareRom} {tid : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (hStr : r.nodes[tid].opc = opStruct)
    (hty : romToResolvedTy? r tid = some ty) :
    ∃ fs, collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 = some fs ∧
      ty = .struct fs := by
  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
  rw [hStr] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
  rw [ite_eq_left (by decide)] at hty
  cases h : collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 with
  | none => rw [h] at hty; cases hty
  | some fs => rw [h] at hty; cases hty; exact ⟨fs, rfl, rfl⟩

/-! ## 1. Leaf Opcode Refinement (`vmEvalLeaf_refines_decodeAt`) -/

private theorem vmEvalLeaf_fixed_scalar {r : BareRom} {tid k : Nat} {ty : ResolvedTy}
    (htid : tid < r.nodes.size) (h2 : r.nodes[tid].opc = opFixed)
    (hkb : r.nodes[tid].b.toNat = k) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hnfd : r.nodes[tid].flags ≠ fixedFlagData)
    (wire : ByteArray) (pos : Nat)
    (hdec : ∀ ep v, decodeFixedLEAt k wire pos = some (v, ep) →
      ∃ bv, decodeAt ty wire pos = some (bv, ep))
    (hnone : decodeFixedLEAt k wire pos = none → decodeAt ty wire pos = none) :
    (∀ ep tn, vmEvalLeaf r r.nodes[tid] wire pos = some (ep, tn) →
      pos ≤ ep ∧ ep ≤ wire.size ∧
      encodeTapeNode wire tn = some (wire.extract pos ep) ∧
      ∃ v, decodeAt ty wire pos = some (v, ep)) ∧
    (vmEvalLeaf r r.nodes[tid] wire pos = none → decodeAt ty wire pos = none) := by
  have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
      if pos + k ≤ wire.size then
        match decodeFixedLEAt k wire pos with
        | some (v, ep) => some (ep, ⟨tapeKindFixedScalar, r.nodes[tid].b, UInt64.ofNat v⟩)
        | none => none
      else none := by
    dsimp only [vmEvalLeaf]
    rw [h2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [hkb, beq_false_of_ne hnfd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hvmEq]
  constructor
  · intro ep tn hvm
    by_cases hbd : pos + k ≤ wire.size
    · simp only [hbd, ↓reduceIte] at hvm
      cases hd : decodeFixedLEAt k wire pos with
      | none => simp [hd] at hvm
      | some p =>
        rcases p with ⟨v, ep'⟩
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at hvm
        rcases hvm with ⟨rfl, rfl⟩
        obtain ⟨rfl, hle, hvlt, hex⟩ := encodeFixedLE_of_decodeFixedLEAt hd
        obtain ⟨bv, hbv⟩ := hdec _ _ hd
        refine ⟨Nat.le_add_right pos k, hle, ?_, ⟨bv, hbv⟩⟩
        have hnb : r.nodes[tid].b = UInt64.ofNat k := hkb ▸ UInt64.ofNat_toNat.symm
        have hv64 : (UInt64.ofNat v).toNat = v := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          rcases hk with rfl | rfl | rfl | rfl
          · exact Nat.lt_trans hvlt (by decide)
          · exact Nat.lt_trans hvlt (by decide)
          · exact Nat.lt_trans hvlt (by decide)
          · exact hvlt
        dsimp only [encodeTapeNode]
        (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
        rw [hnb, hv64]
        rcases hk with rfl | rfl | rfl | rfl <;>
          simp only [Nat.mod_eq_of_lt hvlt, hex, ↓reduceIte,
            show (UInt64.ofNat 1 == 1) = true from rfl,
            show (UInt64.ofNat 2 == 1) = false from rfl,
            show (UInt64.ofNat 2 == 2) = true from rfl,
            show (UInt64.ofNat 4 == 1) = false from rfl,
            show (UInt64.ofNat 4 == 2) = false from rfl,
            show (UInt64.ofNat 4 == 4) = true from rfl,
            show (UInt64.ofNat 8 == 1) = false from rfl,
            show (UInt64.ofNat 8 == 2) = false from rfl,
            show (UInt64.ofNat 8 == 4) = false from rfl,
            show (UInt64.ofNat 8 == 8) = true from rfl,
            Bool.false_eq_true]
    · simp [hbd] at hvm
  · intro hvm
    by_cases hbd : pos + k ≤ wire.size
    · simp only [hbd, ↓reduceIte] at hvm
      cases hd : decodeFixedLEAt k wire pos with
      | none => exact hnone hd
      | some p => simp [hd] at hvm
    · apply hnone
      cases hd : decodeFixedLEAt k wire pos with
      | none => rfl
      | some p =>
        rcases p with ⟨v, ep⟩
        obtain ⟨rfl, hle, _, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
        exact absurd hle hbd

private theorem vmEvalLeaf_fixed_refines {r : BareRom} (hwf : r.Wf) {tid : Nat}
    (htid : tid < r.nodes.size) {ty : ResolvedTy} (hty : romToResolvedTy? r tid = some ty)
    (h2 : r.nodes[tid].opc = opFixed)
    (wire : ByteArray) (hw64 : wire.size < 2 ^ 64) (pos : Nat) :
    (∀ ep tn, vmEvalLeaf r r.nodes[tid] wire pos = some (ep, tn) →
      pos ≤ ep ∧ ep ≤ wire.size ∧
      encodeTapeNode wire tn = some (wire.extract pos ep) ∧
      ∃ v, decodeAt ty wire pos = some (v, ep)) ∧
    (vmEvalLeaf r r.nodes[tid] wire pos = none → decodeAt ty wire pos = none) := by
  have hnode := romWf_node hwf htid
  dsimp only [romNodeWfB] at hnode
  rw [h2] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
  rw [ite_eq_left (by decide)] at hnode
  simp only [Bool.and_eq_true] at hnode
  rcases hnode with ⟨_, hfl⟩
  by_cases hfu : r.nodes[tid].flags = fixedFlagUint
  · simp only [hfu, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.or_eq_true,
      beq_iff_eq] at hfl
    have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hfu]; decide
    rcases hfl with ((hb | hb) | hb) | hb
    · have htyEq : ty = .u8 := by
        rw [romToResolvedTy?_fixed_step htid h2, hfu, hb] at hty; cases hty; rfl
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inl rfl) hnfd wire pos
        (fun _ v hd => ⟨.u8 (UInt8.ofNat v),
          by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU8At]; rw [hd]; rfl⟩)
        (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU8At]; rw [hd]; rfl)
    · have htyEq : ty = .u16 := by
        rw [romToResolvedTy?_fixed_step htid h2, hfu, hb] at hty; cases hty; rfl
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inl rfl)) hnfd wire pos
        (fun _ v hd => ⟨.u16 (UInt16.ofNat v),
          by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU16At]; rw [hd]; rfl⟩)
        (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU16At]; rw [hd]; rfl)
    · have htyEq : ty = .u32 := by
        rw [romToResolvedTy?_fixed_step htid h2, hfu, hb] at hty; cases hty; rfl
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
        wire pos
        (fun _ v hd => ⟨.u32 (UInt32.ofNat v),
          by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU32At]; rw [hd]; rfl⟩)
        (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU32At]; rw [hd]; rfl)
    · have htyEq : ty = .u64 := by
        rw [romToResolvedTy?_fixed_step htid h2, hfu, hb] at hty; cases hty; rfl
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
        wire pos
        (fun _ v hd => ⟨.u64 (UInt64.ofNat v),
          by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU64At]; rw [hd]; rfl⟩)
        (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeU64At]; rw [hd]; rfl)
  · by_cases hfs : r.nodes[tid].flags = fixedFlagSint
    · simp only [hfs, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.or_eq_true,
        beq_iff_eq] at hfl
      have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hfs]; decide
      rcases hfl with ((hb | hb) | hb) | hb
      · have htyEq : ty = .i8 := by
          rw [romToResolvedTy?_fixed_step htid h2, hfs, hb] at hty; cases hty; rfl
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inl rfl) hnfd wire pos
          (fun _ v hd => ⟨.i8 (Int8.ofUInt8 (UInt8.ofNat v)),
            by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI8At, decodeU8At]
               rw [hd]; rfl⟩)
          (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI8At, decodeU8At]
                        rw [hd]; rfl)
      · have htyEq : ty = .i16 := by
          rw [romToResolvedTy?_fixed_step htid h2, hfs, hb] at hty; cases hty; rfl
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inl rfl)) hnfd wire pos
          (fun _ v hd => ⟨.i16 (Int16.ofUInt16 (UInt16.ofNat v)),
            by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI16At, decodeU16At]
               rw [hd]; rfl⟩)
          (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI16At, decodeU16At]
                        rw [hd]; rfl)
      · have htyEq : ty = .i32 := by
          rw [romToResolvedTy?_fixed_step htid h2, hfs, hb] at hty; cases hty; rfl
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
          wire pos
          (fun _ v hd => ⟨.i32 (Int32.ofUInt32 (UInt32.ofNat v)),
            by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI32At, decodeU32At]
               rw [hd]; rfl⟩)
          (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI32At, decodeU32At]
                        rw [hd]; rfl)
      · have htyEq : ty = .i64 := by
          rw [romToResolvedTy?_fixed_step htid h2, hfs, hb] at hty; cases hty; rfl
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
          wire pos
          (fun _ v hd => ⟨.i64 (Int64.ofUInt64 (UInt64.ofNat v)),
            by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI64At, decodeU64At]
               rw [hd]; rfl⟩)
          (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeI64At, decodeU64At]
                        rw [hd]; rfl)
    · simp only [beq_false_of_ne hfu, beq_false_of_ne hfs, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hfl
      by_cases hff : r.nodes[tid].flags = fixedFlagFloat
      · simp only [hff, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
        have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hff]; decide
        rcases hfl with hb | hb
        · have htyEq : ty = .f32 := by
            rw [romToResolvedTy?_fixed_step htid h2, beq_false_of_ne hfu, beq_false_of_ne hfs,
              hff, hb] at hty
            cases hty; rfl
          subst htyEq
          exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
            wire pos
            (fun _ v hd => ⟨.f32 (UInt32.ofNat v),
              by rw [decodeAt.eq_def]; dsimp only [decodeU32At]; rw [hd]; rfl⟩)
            (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeU32At]; rw [hd]; rfl)
        · have htyEq : ty = .f64 := by
            rw [romToResolvedTy?_fixed_step htid h2, beq_false_of_ne hfu, beq_false_of_ne hfs,
              hff, hb] at hty
            cases hty; rfl
          subst htyEq
          exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
            wire pos
            (fun _ v hd => ⟨.f64 (UInt64.ofNat v),
              by rw [decodeAt.eq_def]; dsimp only [decodeU64At]; rw [hd]; rfl⟩)
            (fun hd => by rw [decodeAt.eq_def]; dsimp only [decodeU64At]; rw [hd]; rfl)
      · simp only [beq_false_of_ne hff, Bool.false_eq_true, ↓reduceIte] at hfl
        have htyEq : ty = .data (some r.nodes[tid].b) := by
          rw [romToResolvedTy?_fixed_step htid h2, beq_false_of_ne hfu, beq_false_of_ne hfs,
            beq_false_of_ne hff, hfl] at hty
          cases hty; rfl
        subst htyEq
        have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
            if pos + r.nodes[tid].b.toNat ≤ wire.size then
              some (pos + r.nodes[tid].b.toNat,
                ⟨tapeKindDataFixed, UInt64.ofNat pos, r.nodes[tid].b⟩)
            else none := by
          dsimp only [vmEvalLeaf]
          rw [h2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
          simp only [hfl, ↓reduceIte]
        rw [hvmEq]
        constructor
        · intro ep tn hvm
          by_cases hbd : pos + r.nodes[tid].b.toNat ≤ wire.size
          · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
            rcases hvm with ⟨rfl, rfl⟩
            have hpos64 := nat_u64_toNat_le (Nat.le_trans (Nat.le_add_right pos _) hbd) hw64
            refine ⟨Nat.le_add_right pos _, hbd, ?_,
              ⟨.data (wire.extract pos (pos + r.nodes[tid].b.toNat)),
                by rw [decodeAt.eq_def]; dsimp only; simp only [hbd, ↓reduceIte]⟩⟩
            dsimp only [encodeTapeNode]
            (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
            simp only [hpos64, hbd, ↓reduceIte]
          · simp [hbd] at hvm
        · intro hvm
          by_cases hbd : pos + r.nodes[tid].b.toNat ≤ wire.size
          · simp [hbd] at hvm
          · rw [decodeAt.eq_def]; dsimp only; simp only [hbd, ↓reduceIte]

theorem vmEvalLeaf_refines_decodeAt {r : BareRom} (hwf : r.Wf) {tid : Nat}
    (htid : tid < r.nodes.size) {ty : ResolvedTy} (hty : romToResolvedTy? r tid = some ty)
    (hleaf : r.nodes[tid].opc ≠ opOpt ∧ r.nodes[tid].opc ≠ opListVar ∧
      r.nodes[tid].opc ≠ opListFixed ∧ r.nodes[tid].opc ≠ opMap ∧
      r.nodes[tid].opc ≠ opUnion ∧ r.nodes[tid].opc ≠ opStruct)
    (wire : ByteArray) (hw64 : wire.size < 2 ^ 64) (pos : Nat) :
    (∀ ep tn, vmEvalLeaf r r.nodes[tid] wire pos = some (ep, tn) →
      pos ≤ ep ∧ ep ≤ wire.size ∧
      encodeTapeNode wire tn = some (wire.extract pos ep) ∧
      ∃ v, decodeAt ty wire pos = some (v, ep)) ∧
    (vmEvalLeaf r r.nodes[tid] wire pos = none → decodeAt ty wire pos = none) := by
  have hnode := romWf_node hwf htid
  rcases hleaf with ⟨hnOpt, hnLV, hnLF, hnMap, hnUni, hnStr⟩
  by_cases h0 : r.nodes[tid].opc = opUint
  · have htyEq : ty = .uint := by
      rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
      rw [h0, ite_eq_left (by decide)] at hty; cases hty; rfl
    subst htyEq
    constructor
    · intro ep tn hvm
      dsimp only [vmEvalLeaf] at hvm; rw [h0, ite_eq_left (by decide)] at hvm
      cases hd : decodeUintAt wire pos with
      | none => rw [hd] at hvm; cases hvm
      | some p =>
        rcases p with ⟨v, ep'⟩
        rw [hd] at hvm; dsimp only at hvm
        simp only [Option.some.injEq, Prod.mk.injEq] at hvm; rcases hvm with ⟨rfl, rfl⟩
        obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
        exact ⟨Nat.le_of_lt hlt, hle,
          by dsimp only [encodeTapeNode]; rw [ite_eq_left (by decide), hex],
          ⟨.uint v, by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; rfl⟩⟩
    · intro hvm
      dsimp only [vmEvalLeaf] at hvm; rw [h0, ite_eq_left (by decide)] at hvm
      cases hd : decodeUintAt wire pos with
      | none => rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; rfl
      | some p => rw [hd] at hvm; cases hvm
  · by_cases h1 : r.nodes[tid].opc = opInt
    · have htyEq : ty = .int := by
        rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
        rw [h1, ite_eq_right (by decide), ite_eq_left (by decide)] at hty; cases hty; rfl
      subst htyEq
      constructor
      · intro ep tn hvm
        dsimp only [vmEvalLeaf] at hvm
        rw [h1, ite_eq_right (by decide), ite_eq_left (by decide)] at hvm
        cases hd : decodeUintAt wire pos with
        | none => rw [hd] at hvm; cases hvm
        | some p =>
          rcases p with ⟨u, ep'⟩
          rw [hd] at hvm; dsimp only at hvm
          simp only [Option.some.injEq, Prod.mk.injEq] at hvm; rcases hvm with ⟨rfl, rfl⟩
          obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
          have hzz : encodeInt (Int64.ofUInt64 (zigzagDecode u).toUInt64) = encodeUint u := by
            have hof : Int64.ofUInt64 (zigzagDecode u).toUInt64 = zigzagDecode u := by
              cases zigzagDecode u; rfl
            rw [hof, encodeInt, zigzagEncode_zigzagDecode]
          exact ⟨Nat.le_of_lt hlt, hle,
            by dsimp only [encodeTapeNode]
               rw [ite_eq_right (by decide), ite_eq_left (by decide), hzz, hex],
            ⟨.int (zigzagDecode u),
              by rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeIntAt]; rw [hd]; rfl⟩⟩
      · intro hvm
        dsimp only [vmEvalLeaf] at hvm
        rw [h1, ite_eq_right (by decide), ite_eq_left (by decide)] at hvm
        cases hd : decodeUintAt wire pos with
        | none => rw [decodeAt.eq_def]; dsimp only [decodeKeyAt, decodeIntAt]; rw [hd]; rfl
        | some p => rw [hd] at hvm; cases hvm
    · by_cases h2 : r.nodes[tid].opc = opFixed
      · exact vmEvalLeaf_fixed_refines hwf htid hty h2 wire hw64 pos
      · by_cases h3 : r.nodes[tid].opc = opBool
        · have htyEq : ty = .bool := by
            rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
            rw [h3] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
            rw [ite_eq_left (by decide)] at hty; cases hty; rfl
          subst htyEq
          have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
              if h : pos < wire.size then
                if wire[pos] == 0 then some (pos + 1, ⟨tapeKindBool, 0, 0⟩)
                else if wire[pos] == 1 then some (pos + 1, ⟨tapeKindBool, 0, 1⟩)
                else none
              else none := by
            dsimp only [vmEvalLeaf]
            rw [h3]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
          constructor
          · intro ep tn hvm
            rw [hvmEq] at hvm
            by_cases hpos : pos < wire.size
            · simp only [hpos, ↓reduceDIte] at hvm
              by_cases hb0 : wire[pos] = 0
              · simp only [beq_iff_eq.mpr hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                rcases hvm with ⟨rfl, rfl⟩
                refine ⟨Nat.le_succ pos, hpos, ?_, ⟨.bool false, by
                  rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]
                  simp only [hpos, ↓reduceDIte, hb0, beq_self_eq_true, ↓reduceIte]⟩⟩
                rw [ByteArray.extract_add_one hpos, hb0]
                dsimp only [encodeTapeNode]
                (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                rfl
              · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hvm
                by_cases hb1 : wire[pos] = 1
                · simp only [beq_iff_eq.mpr hb1, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at hvm
                  rcases hvm with ⟨rfl, rfl⟩
                  refine ⟨Nat.le_succ pos, hpos, ?_, ⟨.bool true, by
                    rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]
                    simp only [hpos, ↓reduceDIte, hb1]
                    rw [ite_eq_right (by decide), ite_eq_left (by decide)]⟩⟩
                  rw [ByteArray.extract_add_one hpos, hb1]
                  dsimp only [encodeTapeNode]
                  (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                  rfl
                · simp [beq_false_of_ne hb1] at hvm
            · simp [hpos] at hvm
          · intro hvm
            rw [hvmEq] at hvm
            by_cases hpos : pos < wire.size
            · simp only [hpos, ↓reduceDIte] at hvm
              by_cases hb0 : wire[pos] = 0
              · simp [beq_iff_eq.mpr hb0] at hvm
              · by_cases hb1 : wire[pos] = 1
                · simp [beq_false_of_ne hb0, beq_iff_eq.mpr hb1] at hvm
                · rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]
                  simp only [hpos, ↓reduceDIte, beq_false_of_ne hb0, beq_false_of_ne hb1,
                    Bool.false_eq_true, ↓reduceIte]
            · rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]
              simp only [hpos, ↓reduceDIte]
        · by_cases h4 : r.nodes[tid].opc = opVoid
          · have htyEq : ty = .void := by
              rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
              rw [h4] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
              rw [ite_eq_left (by decide)] at hty; cases hty; rfl
            subst htyEq
            have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
                if pos ≤ wire.size then some (pos, ⟨tapeKindVoid, 0, 0⟩) else none := by
              dsimp only [vmEvalLeaf]
              rw [h4]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
            constructor
            · intro ep tn hvm
              rw [hvmEq] at hvm
              by_cases hle : pos ≤ wire.size
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                rcases hvm with ⟨rfl, rfl⟩
                refine ⟨Nat.le_refl _, hle, ?_, ⟨.void, by
                  rw [decodeAt.eq_def]; dsimp only; simp only [hle, ↓reduceIte]⟩⟩
                dsimp only [encodeTapeNode]
                (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                simp
              · simp [hle] at hvm
            · intro hvm
              rw [hvmEq] at hvm
              by_cases hle : pos ≤ wire.size
              · simp [hle] at hvm
              · rw [decodeAt.eq_def]; dsimp only; simp only [hle, ↓reduceIte]
          · by_cases h5 : r.nodes[tid].opc = opStr
            · have htyEq : ty = .str := by
                rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
                rw [h5] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
                rw [ite_eq_left (by decide)] at hty; cases hty; rfl
              subst htyEq
              constructor
              · intro ep tn hvm
                dsimp only [vmEvalLeaf] at hvm
                rw [h5] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                rw [ite_eq_left (by decide)] at hvm
                cases hd : decodeUintAt wire pos with
                | none => rw [hd] at hvm; cases hvm
                | some p =>
                  rcases p with ⟨len, dp⟩; rw [hd] at hvm; dsimp only at hvm
                  by_cases hbd : dp + len.toNat ≤ wire.size
                  · simp only [hbd, ↓reduceIte] at hvm
                    by_cases hu : utf8ValidSlice wire dp len.toNat = true
                    · simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                      rcases hvm with ⟨rfl, rfl⟩
                      obtain ⟨hlt, _, hexLen⟩ := encodeUint_of_decodeUintAt hd
                      have hdp64 := nat_u64_toNat_le (Nat.le_trans (Nat.le_add_right dp _) hbd) hw64
                      have hvb : utf8ValidBytes (wire.extract dp (dp + len.toNat)) = true := by
                        simp only [utf8ValidSlice, Bool.and_eq_true] at hu; exact hu.2
                      rw [utf8ValidBytes_eq_isSome_fromUTF8?] at hvb
                      cases hs : String.fromUTF8? (wire.extract dp (dp + len.toNat)) with
                      | none => rw [hs] at hvb; cases hvb
                      | some s =>
                        refine ⟨Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right dp _), hbd, ?_,
                          ⟨.str s, by
                            rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]
                            rw [hd]; dsimp only; simp only [hbd, ↓reduceIte]; rw [hs]⟩⟩
                        rw [ByteArray.extract_eq_extract_append_extract dp (Nat.le_of_lt hlt)
                            (Nat.le_add_right dp _), hexLen]
                        dsimp only [encodeTapeNode]
                        (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                        simp only [hdp64, hbd, ↓reduceIte]
                    · have huf : utf8ValidSlice wire dp len.toNat = false :=
                        Bool.eq_false_iff.mpr hu
                      simp [huf] at hvm
                  · simp [hbd] at hvm
              · intro hvm
                dsimp only [vmEvalLeaf] at hvm
                rw [h5] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                rw [ite_eq_left (by decide)] at hvm
                cases hd : decodeUintAt wire pos with
                | none => rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]
                | some p =>
                  rcases p with ⟨len, dp⟩; rw [hd] at hvm; dsimp only at hvm
                  by_cases hbd : dp + len.toNat ≤ wire.size
                  · simp only [hbd, ↓reduceIte] at hvm
                    by_cases hu : utf8ValidSlice wire dp len.toNat = true
                    · simp [hu] at hvm
                    · have huf : utf8ValidSlice wire dp len.toNat = false :=
                        Bool.eq_false_iff.mpr hu
                      have hvbf : utf8ValidBytes (wire.extract dp (dp + len.toNat)) = false := by
                        simp only [utf8ValidSlice, decide_eq_true hbd, Bool.true_and] at huf
                        exact huf
                      have hnone : String.fromUTF8? (wire.extract dp (dp + len.toNat)) = none := by
                        have := utf8ValidBytes_eq_isSome_fromUTF8?
                          (wire.extract dp (dp + len.toNat))
                        rw [hvbf] at this
                        cases hs : String.fromUTF8? (wire.extract dp (dp + len.toNat)) with
                        | none => rfl | some s => rw [hs] at this; cases this
                      rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; dsimp only
                      simp only [hbd, ↓reduceIte]; rw [hnone]
                  · rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; dsimp only
                    simp only [hbd, ↓reduceIte]
            · by_cases h6 : r.nodes[tid].opc = opDataVar
              · have htyEq : ty = .data none := by
                  rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
                  rw [h6] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
                  rw [ite_eq_left (by decide)] at hty; cases hty; rfl
                subst htyEq
                constructor
                · intro ep tn hvm
                  dsimp only [vmEvalLeaf] at hvm
                  rw [h6] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                  rw [ite_eq_left (by decide)] at hvm
                  cases hd : decodeUintAt wire pos with
                  | none => rw [hd] at hvm; cases hvm
                  | some p =>
                    rcases p with ⟨len, dp⟩; rw [hd] at hvm; dsimp only at hvm
                    by_cases hbd : dp + len.toNat ≤ wire.size
                    · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                      rcases hvm with ⟨rfl, rfl⟩
                      obtain ⟨hlt, _, hexLen⟩ := encodeUint_of_decodeUintAt hd
                      have hdp64 := nat_u64_toNat_le (Nat.le_trans (Nat.le_add_right dp _) hbd) hw64
                      refine ⟨Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right dp _), hbd, ?_,
                        ⟨.data (wire.extract dp (dp + len.toNat)), by
                          rw [decodeAt.eq_def]; dsimp only; rw [hd]; dsimp only
                          simp only [hbd, ↓reduceIte]⟩⟩
                      rw [ByteArray.extract_eq_extract_append_extract dp (Nat.le_of_lt hlt)
                          (Nat.le_add_right dp _), hexLen]
                      dsimp only [encodeTapeNode]
                      (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                      simp only [hdp64, hbd, ↓reduceIte]
                    · simp [hbd] at hvm
                · intro hvm
                  dsimp only [vmEvalLeaf] at hvm
                  rw [h6] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                  rw [ite_eq_left (by decide)] at hvm
                  cases hd : decodeUintAt wire pos with
                  | none => rw [decodeAt.eq_def]; dsimp only; rw [hd]
                  | some p =>
                    rcases p with ⟨len, dp⟩; rw [hd] at hvm; dsimp only at hvm
                    by_cases hbd : dp + len.toNat ≤ wire.size
                    · simp [hbd] at hvm
                    · rw [decodeAt.eq_def]; dsimp only; rw [hd]; dsimp only
                      simp only [hbd, ↓reduceIte]
              · by_cases h7 : r.nodes[tid].opc = opEnum
                · dsimp only [romNodeWfB] at hnode
                  rw [h7] at hnode; (repeat rw [ite_eq_right (by decide)] at hnode)
                  rw [ite_eq_left (by decide)] at hnode
                  simp only [Bool.and_eq_true] at hnode
                  obtain ⟨_, hbd, _⟩ := strictlySortedU64SliceB_props hnode.2
                  have htyEq : ty = .enum (collectEnumTags r.tags r.nodes[tid].a.toNat
                      r.nodes[tid].b.toNat 0) := by
                    rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
                    rw [h7] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
                    rw [ite_eq_left (by decide)] at hty
                    simp only [hbd, ↓reduceIte, Option.some.injEq] at hty; exact hty.symm
                  subst htyEq
                  have heqTag := fun tag => romEnumHasTagB_iff_collect h7 hnode.2 (tag := tag)
                  constructor
                  · intro ep tn hvm
                    dsimp only [vmEvalLeaf] at hvm
                    rw [h7] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                    rw [ite_eq_left (by decide)] at hvm
                    cases hd : decodeUintAt wire pos with
                    | none => rw [hd] at hvm; cases hvm
                    | some p =>
                      rcases p with ⟨tag, ep'⟩; rw [hd] at hvm; dsimp only at hvm
                      by_cases hhas : romEnumHasTagB r r.nodes[tid] tag = true
                      · simp only [hhas, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                        rcases hvm with ⟨rfl, rfl⟩
                        obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
                        have hany : (collectEnumTags r.tags r.nodes[tid].a.toNat
                            r.nodes[tid].b.toNat 0).any (fun p => p.2 == tag) = true := by
                          rw [← heqTag tag]; exact hhas
                        refine ⟨Nat.le_of_lt hlt, hle, ?_, ⟨.enum tag, by
                          rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; dsimp only
                          simp only [hany, ↓reduceIte]⟩⟩
                        dsimp only [encodeTapeNode]
                        (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                        rw [hex]
                      · simp [Bool.eq_false_iff.mpr hhas] at hvm
                  · intro hvm
                    dsimp only [vmEvalLeaf] at hvm
                    rw [h7] at hvm; (repeat rw [ite_eq_right (by decide)] at hvm)
                    rw [ite_eq_left (by decide)] at hvm
                    cases hd : decodeUintAt wire pos with
                    | none => rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]
                    | some p =>
                      rcases p with ⟨tag, ep'⟩; rw [hd] at hvm; dsimp only at hvm
                      by_cases hhas : romEnumHasTagB r r.nodes[tid] tag = true
                      · simp [hhas] at hvm
                      · have hanyf : (collectEnumTags r.tags r.nodes[tid].a.toNat
                            r.nodes[tid].b.toNat 0).any (fun p => p.2 == tag) = false := by
                          rw [← heqTag tag]; exact Bool.eq_false_iff.mpr hhas
                        rw [decodeAt.eq_def]; dsimp only [decodeKeyAt]; rw [hd]; dsimp only
                        simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
                · dsimp only [romNodeWfB] at hnode
                  simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                    beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                    beq_false_of_ne h6, beq_false_of_ne h7,
                    beq_false_of_ne hnOpt, beq_false_of_ne hnLV, beq_false_of_ne hnLF,
                    beq_false_of_ne hnMap, beq_false_of_ne hnUni, beq_false_of_ne hnStr,
                    Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hnode

/-! ## 2. Aggregate Step Helpers & Full `vmRunFuel` Refinement (`<= std3`) -/

private theorem decodeKeyAt_eq_decodeAt_toResolvedTy (k : KeyTy) (bs : ByteArray) (pos : Nat) :
    decodeAt k.toResolvedTy bs pos = decodeKeyAt k bs pos := by
  cases k <;> (rw [decodeAt.eq_def]; rfl)

private theorem asKeyTy?_toResolvedTy {t : ResolvedTy} {k : KeyTy} (h : t.asKeyTy? = some k) :
    k.toResolvedTy = t := by
  cases t <;> dsimp only [ResolvedTy.asKeyTy?] at h <;> cases h <;> rfl

private theorem romUnion_decodeArms_iff {r : BareRom} {tid off cnt : Nat} {tag : UInt64}
    (hbd : off + 2 * cnt ≤ r.tags.size)
    (hmono : ∀ i j, i < j → j < cnt → (hi : off + 2 * i < r.tags.size) →
      (hj : off + 2 * j < r.tags.size) → r.tags[off + 2 * i]'hi < r.tags[off + 2 * j]'hj)
    {arms : List (UInt64 × ResolvedTy)}
    (hcoll : collectUnionArms r tid off cnt 0 = some arms) (wire : ByteArray) (pos : Nat) :
    (∀ armTid, romUnionSearch r.tags off tag 0 cnt = some armTid →
      ∃ ty, romToResolvedTy? r armTid = some ty ∧
        decodeUnionArms tag arms wire pos =
          (decodeAt ty wire pos).map fun p => (.union tag p.1, p.2)) ∧
    (romUnionSearch r.tags off tag 0 cnt = none →
      decodeUnionArms tag arms wire pos = none) := by
  have hwalk : ∀ k xs, k ≤ cnt → collectUnionArms r tid off cnt k = some xs →
      (∀ idx armTid, k ≤ idx → idx < cnt →
        (h1 : off + 2 * idx < r.tags.size) → (h2 : off + 2 * idx + 1 < r.tags.size) →
        r.tags[off + 2 * idx]'h1 = tag →
        (r.tags[off + 2 * idx + 1]'h2 &&& 0xFFFFFFFF).toNat = armTid →
        ∃ ty, romToResolvedTy? r armTid = some ty ∧
          decodeUnionArms tag xs wire pos =
            (decodeAt ty wire pos).map fun p => (.union tag p.1, p.2)) ∧
      ((∀ idx, k ≤ idx → idx < cnt → (h1 : off + 2 * idx < r.tags.size) →
          r.tags[off + 2 * idx]'h1 ≠ tag) →
        decodeUnionArms tag xs wire pos = none) := by
    intro k xs hk hx
    induction hdiff : cnt - k using Nat.strongRecOn generalizing k xs with
    | ind d ih =>
      rw [collectUnionArms.eq_def] at hx
      by_cases hlt : k < cnt
      · have hidx : off + 2 * k + 1 < r.tags.size := nat_off_mul2_1_lt' hbd hlt
        simp only [hlt, hidx, ↓reduceDIte] at hx
        by_cases hlt' : (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat < tid
        · simp only [hlt', ↓reduceDIte] at hx
          cases ht1 : romToResolvedTy? r (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat with
          | none => rw [ht1] at hx; cases hx
          | some ty =>
            cases ht2 : collectUnionArms r tid off cnt (k + 1) with
            | none => rw [ht1, ht2] at hx; cases hx
            | some rest =>
              rw [ht1, ht2] at hx; dsimp only at hx; simp only [Option.some.injEq] at hx; subst hx
              obtain ⟨ihHit, ihMiss⟩ :=
                ih (cnt - (k + 1)) (hdiff ▸ nat_sub_succ_lt' hlt) (k + 1) rest hlt ht2 rfl
              constructor
              · intro idx armTid hkidx hidxlt h1 h2 htag harm
                rw [decodeUnionArms.eq_def]
                by_cases heq : idx = k
                · subst heq
                  simp only [htag, beq_self_eq_true, ↓reduceIte]
                  refine ⟨ty, by simpa [← harm] using ht1, ?_⟩
                  cases decodeAt ty wire pos <;> rfl
                · have hltK : k < idx := Nat.lt_of_le_of_ne hkidx (Ne.symm heq)
                  have hltTag := hmono k idx hltK hidxlt (Nat.lt_of_succ_lt hidx) h1
                  rw [htag] at hltTag
                  have hneTag : r.tags[off + 2 * k]'(Nat.lt_of_succ_lt hidx) ≠ tag :=
                    fun he => by rw [he] at hltTag; exact UInt64.lt_irrefl _ hltTag
                  simp only [beq_false_of_ne hneTag, Bool.false_eq_true, ↓reduceIte]
                  exact ihHit idx armTid hltK hidxlt h1 h2 htag harm
              · intro hnone
                rw [decodeUnionArms.eq_def]
                have hneTag := hnone k (Nat.le_refl _) hlt (Nat.lt_of_succ_lt hidx)
                simp only [beq_false_of_ne hneTag, Bool.false_eq_true, ↓reduceIte]
                exact ihMiss fun idx h1 h2 h3 => hnone idx (Nat.le_of_succ_le h1) h2 h3
        · rw [dite_eq_right (fun h => absurd h hlt')] at hx; cases hx
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hx; subst hx
        exact ⟨fun _ _ h1 h2 _ _ _ _ => absurd (Nat.lt_of_le_of_lt h1 h2) hlt,
          fun _ => by rw [decodeUnionArms.eq_def]⟩
  obtain ⟨hHit, hMiss⟩ := hwalk 0 arms (Nat.zero_le _) hcoll
  constructor
  · intro armTid hsearch
    obtain ⟨idx, h1, h2, hbd1, hbd2, htag, harm⟩ :=
      (romUnionSearch_eq_some_iff hbd hmono 0 cnt armTid (Nat.zero_le _) (Nat.le_refl _)).mp hsearch
    exact hHit idx armTid h1 h2 hbd1 hbd2 htag harm
  · intro hnone
    apply hMiss
    intro idx h1 h2 hbd1 htag
    have hbd2 := nat_off_mul2_1_lt' hbd h2
    have hs := (romUnionSearch_eq_some_iff hbd hmono 0 cnt
      (r.tags[off + 2 * idx + 1]'hbd2 &&& 0xFFFFFFFF).toNat
      (Nat.zero_le _) (Nat.le_refl _)).mpr ⟨idx, h1, h2, hbd1, hbd2, htag, rfl⟩
    rw [hnone] at hs; cases hs

private theorem hasNoDupsB_keys_iff_slices {k : KeyTy} {wire : ByteArray} :
    ∀ (kvs : List (BareVal × BareVal)) (ks : List (Nat × Nat)),
      kvs.length = ks.length →
      (∀ i, (hi : i < kvs.length) → (hks : i < ks.length) →
        ∃ q, decodeKeyAt k wire (ks[i]'hks).1 = some (kvs[i].1, q) ∧
          q = (ks[i]'hks).1 + (ks[i]'hks).2) →
      hasNoDupsB (ks.map (wireSlice wire)) = hasNoDupsB (kvs.map Prod.fst)
  | [], [], _, _ => rfl
  | (kv, vv) :: kvs, d :: ds, hlen, hdec => by
    simp only [List.map_cons, hasNoDupsB]
    have hlen' : kvs.length = ds.length := Nat.succ.inj hlen
    have hdec' : ∀ i, (hi : i < kvs.length) → (hds : i < ds.length) →
        ∃ q, decodeKeyAt k wire (ds[i]'hds).1 = some (kvs[i].1, q) ∧
          q = (ds[i]'hds).1 + (ds[i]'hds).2 :=
      fun i hi hds => hdec (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hds)
    rw [hasNoDupsB_keys_iff_slices kvs ds hlen' hdec']
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_exists_mem_beq, beq_iff_eq, List.mem_map]
    obtain ⟨q0, hd0, hq0⟩ := hdec 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hd0 hq0
    constructor
    · rintro ⟨s, ⟨d', hd', rfl⟩, hsEq⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
      have hjK : j < kvs.length := hlen' ▸ hj
      obtain ⟨qj, hdj, hqj⟩ := hdec' j hjK hj
      have hvEq : kv = kvs[j].1 :=
        (decodeKeyAt_eq_iff_extract_eq hd0 hdj).mpr (by simpa [wireSlice, hq0, hqj] using hsEq)
      exact ⟨kvs[j].1, ⟨kvs[j], List.getElem_mem hjK, rfl⟩, hvEq⟩
    · rintro ⟨v', ⟨⟨k', v2⟩, hmem, rfl⟩, hvEq⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hjD : j < ds.length := hlen'.symm ▸ hj
      obtain ⟨qj, hdj, hqj⟩ := hdec' j hj hjD
      have hkEq : kvs[j].1 = k' := by rw [hget]
      rw [hkEq] at hdj
      have hsEq := (decodeKeyAt_eq_iff_extract_eq hd0 hdj).mp hvEq
      refine ⟨wireSlice wire (ds[j]'hjD), ⟨ds[j]'hjD, List.getElem_mem hjD, rfl⟩, ?_⟩
      simpa [wireSlice, hq0, hqj] using hsEq
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private theorem vmRunFuel_step_continue {r : BareRom} {wire : ByteArray}
    {fuel pos : Nat} {ks : List (Nat × Nat)} {fs : List VmFrame}
    {pos' : Nat} {ks' : List (Nat × Nat)} {fs' : List VmFrame} {tn? : Option TapeNode}
    (hne : fs ≠ []) (hstep : vmStep r wire pos ks fs = some (pos', ks', fs', tn?)) :
    vmRunFuel r wire (fuel + 1) pos ks fs =
      match vmRunFuel r wire fuel pos' ks' fs' with
      | none => none
      | some (ep, rest) => some (ep, match tn? with | some tn => tn :: rest | none => rest) := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    dsimp only [vmRunFuel]
    simp only [hstep]
    cases vmRunFuel r wire fuel pos' ks' fs' with
    | none => rfl | some p => cases tn? <;> rfl

private theorem romNode_list_weight_lt (B : Nat) {r : BareRom} {tid elemTid cnt : Nat}
    (hdep : nodeDepth r tid = 1 + nodeDepth r elemTid) (hcnt : cnt ≤ B) :
    frameWeight B r (.list elemTid cnt) < depthWeight B (nodeDepth r tid) := by
  dsimp only [frameWeight]; rw [hdep, Nat.add_comm 1]; exact nat_weight_step_lt hcnt

private theorem romNode_struct_weight_lt (B : Nat) {r : BareRom} {tid off cnt : Nat}
    (hdep : 1 ≤ nodeDepth r tid) (hcnt : cnt ≤ B) :
    frameWeight B r (.struct_ tid off cnt) < depthWeight B (nodeDepth r tid) := by
  dsimp only [frameWeight]; conv => rhs; rw [nat_sub1_add1 hdep]
  exact nat_weight_step_lt hcnt

private theorem romNode_map_weight_lt (B : Nat) {r : BareRom} {tid off cnt kbase : Nat}
    (hdep : 1 ≤ nodeDepth r tid) (hcnt : cnt ≤ B) :
    frameWeight B r (.map tid off cnt kbase) < depthWeight B (nodeDepth r tid) := by
  dsimp only [frameWeight]; conv => rhs; rw [nat_sub1_add1 hdep]
  exact nat_weight_step_lt hcnt

/-- Inductive step helper for `.list` frames. -/
private theorem vmRunFuel_list_aux {r : BareRom} {wire : ByteArray} {elemTid : Nat}
    {ety : ResolvedTy} {ks : List (Nat × Nat)} {rest : List VmFrame}
    (hElem : ∀ (p : Nat), p ≤ wire.size → ∀ (rest' : List VmFrame) (f : Nat),
      stackWeight (wire.size + r.fields.size + 2) r (.val elemTid :: rest') ≤ f →
      match decodeAt ety wire p with
      | some (_, mid) =>
        ∃ em, p ≤ mid ∧ mid ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p mid) ∧
          ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest' ≤ f2 ∧
            vmRunFuel r wire f p ks (.val elemTid :: rest') =
              (vmRunFuel r wire f2 mid ks rest').map fun (ep, tl) => (ep, em ++ tl)
      | none => vmRunFuel r wire f p ks (.val elemTid :: rest') = none) :
    ∀ cnt p f, p ≤ wire.size →
      stackWeight (wire.size + r.fields.size + 2) r (.list elemTid cnt :: rest) ≤ f →
      match decodeListAt ety cnt wire p with
      | some (_, ep) =>
        ∃ em, p ≤ ep ∧ ep ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p ep) ∧
          ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest ≤ f2 ∧
            vmRunFuel r wire f p ks (.list elemTid cnt :: rest) =
              (vmRunFuel r wire f2 ep ks rest).map fun (e, tl) => (e, em ++ tl)
      | none => vmRunFuel r wire f p ks (.list elemTid cnt :: rest) = none := by
  intro cnt
  induction cnt with
  | zero =>
    intro p f hple hf
    have hf1 : 1 ≤ f := nat_pos_of_add_le (Nat.le_add_left 1 _) hf
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    have hstep : vmStep r wire p ks (.list elemTid 0 :: rest) = some (p, ks, rest, none) := rfl
    have hdec0 : decodeListAt ety 0 wire p = some ([], p) := by
      dsimp only [decodeListAt, decodeListLoop]; simp only [hple, ↓reduceIte]
    rw [hdec0]
    refine ⟨[], Nat.le_refl _, hple, encodeTapeNodes_nil_extract wire p, f1, Nat.le_succ f1,
      nat_fuel_pop (Nat.le_add_left 1 _) hf, ?_⟩
    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
    cases vmRunFuel r wire f1 p ks rest <;> rfl
  | succ k ihk =>
    intro p f hple hf
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val elemTid :: .list elemTid k :: rest) + 1 ≤
        stackWeight (wire.size + r.fields.size + 2) r (.list elemTid (k + 1) :: rest) :=
      nat_sw_step_le (Nat.le_refl _)
    have hf1 : 1 ≤ f := Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_trans hswNext hf)
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    have hstep : vmStep r wire p ks (.list elemTid (k + 1) :: rest) =
        some (p, ks, .val elemTid :: .list elemTid k :: rest, none) := rfl
    have hhead := hElem p hple (.list elemTid k :: rest) f1
      (Nat.le_of_succ_le_succ (Nat.le_trans hswNext hf))
    dsimp only [decodeListAt, decodeListLoop]
    cases hd1 : decodeAt ety wire p with
    | none =>
      rw [hd1] at hhead; dsimp only at hhead ⊢
      rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hhead]
    | some p1 =>
      rcases p1 with ⟨x, mid⟩; rw [hd1] at hhead; dsimp only at hhead ⊢
      obtain ⟨em1, hle1, hmidLe, henc1, f2, hf2le, hf2sw, hrun1⟩ := hhead
      have htail := ihk mid f2 hmidLe hf2sw
      dsimp only [decodeListAt] at htail
      cases hd2 : decodeListLoop (decodeAt ety) k wire mid with
      | none =>
        rw [hd2] at htail; dsimp only at htail ⊢
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, htail]; rfl
      | some p2 =>
        rcases p2 with ⟨xs, ep⟩; rw [hd2] at htail; dsimp only at htail ⊢
        obtain ⟨em2, hle2, hepLe, henc2, f3, hf3le, hf3sw, hrun2⟩ := htail
        refine ⟨em1 ++ em2, Nat.le_trans hle1 hle2, hepLe, ?_, f3,
          Nat.le_trans (Nat.le_trans hf3le hf2le) (Nat.le_succ f1), hf3sw, ?_⟩
        · rw [encodeTapeNodes_append, henc1, henc2,
            ByteArray.extract_eq_extract_append_extract mid hle1 hle2]
        · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, hrun2]
          cases vmRunFuel r wire f3 ep ks rest with
          | none => rfl | some res => simp [List.append_assoc]

/-- Inductive step helper for `.map` frames. -/
private theorem vmRunFuel_map_aux {r : BareRom} (hwf : r.Wf) {wire : ByteArray}
    (hw64 : wire.size < 2 ^ 64) {tid foff ktid vtid : Nat}
    {k : KeyTy} {kty vty : ResolvedTy}
    {ks : List (Nat × Nat)} {rest : List VmFrame}
    (hbd1 : foff + 1 < r.fields.size)
    (hktid : (r.fields[foff]'(Nat.lt_of_succ_lt hbd1)).toNat = ktid)
    (hvtid : r.fields[foff + 1].toNat = vtid)
    (hkbd : ktid < r.nodes.size) (hkty : romToResolvedTy? r ktid = some kty)
    (hkas : kty.asKeyTy? = some k)
    (hkLeaf : r.nodes[ktid].opc ≠ opOpt ∧ r.nodes[ktid].opc ≠ opListVar ∧
      r.nodes[ktid].opc ≠ opListFixed ∧ r.nodes[ktid].opc ≠ opMap ∧
      r.nodes[ktid].opc ≠ opUnion ∧ r.nodes[ktid].opc ≠ opStruct)
    (hvdep : nodeDepth r vtid ≤ nodeDepth r tid - 1)
    (hVal : ∀ (p : Nat), p ≤ wire.size → ∀ (ks' : List (Nat × Nat))
      (rest' : List VmFrame) (f : Nat),
      stackWeight (wire.size + r.fields.size + 2) r (.val vtid :: rest') ≤ f →
      match decodeAt vty wire p with
      | some (_, mid) =>
        ∃ em, p ≤ mid ∧ mid ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p mid) ∧
          ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest' ≤ f2 ∧
            vmRunFuel r wire f p ks' (.val vtid :: rest') =
              (vmRunFuel r wire f2 mid ks' rest').map fun (ep, tl) => (ep, em ++ tl)
      | none => vmRunFuel r wire f p ks' (.val vtid :: rest') = none) :
    ∀ cnt p acc f, p ≤ wire.size →
      stackWeight (wire.size + r.fields.size + 2) r (.map tid foff cnt ks.length :: rest) ≤ f →
      match decodeMapAt k vty cnt wire p with
      | some (kvs, ep) =>
        ∃ (em : List TapeNode) (newKs : List (Nat × Nat)),
          p ≤ ep ∧ ep ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p ep) ∧
          kvs.length = newKs.length ∧
          (∀ i, (hi : i < kvs.length) → (hnk : i < newKs.length) →
            ∃ q, decodeKeyAt k wire (newKs[i]'hnk).1 = some (kvs[i].1, q) ∧
              q = (newKs[i]'hnk).1 + (newKs[i]'hnk).2) ∧
          (if hasNoDupsB ((acc ++ newKs).map (wireSlice wire)) then
            ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest ≤ f2 ∧
              vmRunFuel r wire f p (ks ++ acc) (.map tid foff cnt ks.length :: rest) =
                (vmRunFuel r wire f2 ep ks rest).map fun (e, tl) => (e, em ++ tl)
           else
            vmRunFuel r wire f p (ks ++ acc) (.map tid foff cnt ks.length :: rest) = none)
      | none => vmRunFuel r wire f p (ks ++ acc) (.map tid foff cnt ks.length :: rest) = none := by
  have hkRes : ∀ p, decodeAt kty wire p = decodeKeyAt k wire p := fun p => by
    rw [← asKeyTy?_toResolvedTy hkas, decodeKeyAt_eq_decodeAt_toResolvedTy]
  intro cnt
  induction cnt with
  | zero =>
    intro p acc f hple hf
    have hf1 : 1 ≤ f := nat_pos_of_add_le (Nat.le_add_left 1 _) hf
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    have hdec0 : decodeMapAt k vty 0 wire p = some ([], p) := by
      dsimp only [decodeMapAt, decodeMapLoop]; simp only [hple, ↓reduceIte]
    rw [hdec0]
    refine ⟨[], [], Nat.le_refl _, hple, encodeTapeNodes_nil_extract wire p, rfl,
      fun _ hi _ => by simp at hi, ?_⟩
    have hdrop : (ks ++ acc).drop ks.length = acc := List.drop_left
    have htake : (ks ++ acc).take ks.length = ks := List.take_left
    simp only [List.append_nil]
    by_cases hnd : hasNoDupsB (acc.map (wireSlice wire)) = true
    · simp only [hnd, ↓reduceIte]
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff 0 ks.length :: rest) =
          some (p, ks, rest, none) := by
        dsimp only [vmStep]; simp only [hdrop, htake, hnd, ↓reduceIte]
      refine ⟨f1, Nat.le_succ f1, nat_fuel_pop (Nat.le_add_left 1 _) hf, ?_⟩
      rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
      cases vmRunFuel r wire f1 p ks rest <;> rfl
    · have hndf := Bool.eq_false_iff.mpr hnd
      simp only [hndf, Bool.false_eq_true, ↓reduceIte]
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff 0 ks.length :: rest) = none := by
        dsimp only [vmStep]; simp only [hdrop, hndf, Bool.false_eq_true, ↓reduceIte]
      exact vmRunFuel_step_none hstep
  | succ m ihm =>
    intro p acc f hple hf
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val vtid :: .map tid foff m ks.length :: rest) + 1 ≤
        stackWeight (wire.size + r.fields.size + 2) r
          (.map tid foff (m + 1) ks.length :: rest) :=
      nat_sw_step_le (depthWeight_mono (wire.size + r.fields.size + 2) hvdep)
    have hf1 : 1 ≤ f := Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_trans hswNext hf)
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    obtain ⟨hlSome, hlNone⟩ := vmEvalLeaf_refines_decodeAt hwf hkbd hkty hkLeaf wire hw64 p
    dsimp only [decodeMapAt, decodeMapLoop]
    cases hkl : vmEvalLeaf r r.nodes[ktid] wire p with
    | none =>
      have hkd : decodeKeyAt k wire p = none := by rw [← hkRes p]; exact hlNone hkl
      rw [hkd]; dsimp only
      have hstep : vmStep r wire p (ks ++ acc)
          (.map tid foff (m + 1) ks.length :: rest) = none := by
        dsimp only [vmStep]; simp only [hbd1, hktid, hkbd, hkl, ↓reduceDIte]
      exact vmRunFuel_step_none hstep
    | some pk =>
      rcases pk with ⟨kend, ktn⟩
      obtain ⟨hpke, hkeLe, hencK, kv, hkd0⟩ := hlSome kend ktn hkl
      have hkd : decodeKeyAt k wire p = some (kv, kend) := by rw [← hkRes p]; exact hkd0
      rw [hkd]; dsimp only
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff (m + 1) ks.length :: rest) =
          some (kend, ks ++ (acc ++ [(p, kend - p)]),
            .val vtid :: .map tid foff m ks.length :: rest, some ktn) := by
        dsimp only [vmStep]
        simp only [hbd1, hktid, hvtid, hkbd, hkl, ↓reduceDIte, List.append_assoc]
      have hval := hVal kend hkeLe (ks ++ (acc ++ [(p, kend - p)]))
        (.map tid foff m ks.length :: rest) f1 (Nat.le_of_succ_le_succ (Nat.le_trans hswNext hf))
      cases hdv : decodeAt vty wire kend with
      | none =>
        rw [hdv] at hval; dsimp only at hval ⊢
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hval]
      | some pv =>
        rcases pv with ⟨vv, mid2⟩; rw [hdv] at hval; dsimp only at hval ⊢
        obtain ⟨emV, hleV, hmid2Le, hencV, f2, hf2le, hf2sw, hrunV⟩ := hval
        have htail := ihm mid2 (acc ++ [(p, kend - p)]) f2 hmid2Le hf2sw
        dsimp only [decodeMapAt] at htail
        cases hdm : decodeMapLoop k (decodeAt vty) m wire mid2 with
        | none =>
          rw [hdm] at htail; dsimp only at htail ⊢
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrunV, htail]; rfl
        | some pm =>
          rcases pm with ⟨restKvs, ep⟩; rw [hdm] at htail; dsimp only at htail ⊢
          obtain ⟨emR, newKsR, hleR, hepLe, hencR, hlenR, hdecR, htailRun⟩ := htail
          refine ⟨ktn :: (emV ++ emR), (p, kend - p) :: newKsR,
            Nat.le_trans hpke (Nat.le_trans hleV hleR), hepLe, ?_, by simp [hlenR], ?_, ?_⟩
          · rw [ByteArray.extract_eq_extract_append_extract kend hpke (Nat.le_trans hleV hleR),
              ByteArray.extract_eq_extract_append_extract mid2 hleV hleR]
            have hvr : encodeTapeNodes wire (emV ++ emR) =
                some (wire.extract kend mid2 ++ wire.extract mid2 ep) := by
              rw [encodeTapeNodes_append, hencV, hencR]
            exact encodeTapeNodes_cons hencK hvr
          · intro i hi hnk
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero]
              exact ⟨kend, hkd, (Nat.add_sub_of_le hpke).symm⟩
            | succ i' =>
              simpa using hdecR i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hnk)
          · have hassoc : acc ++ (p, kend - p) :: newKsR = acc ++ [(p, kend - p)] ++ newKsR := by
              simp
            rw [hassoc]
            by_cases hnd :
                hasNoDupsB ((acc ++ [(p, kend - p)] ++ newKsR).map (wireSlice wire)) = true
            · simp only [hnd, ↓reduceIte] at htailRun ⊢
              obtain ⟨f3, hf3le, hf3sw, hrunR⟩ := htailRun
              refine ⟨f3, Nat.le_trans (Nat.le_trans hf3le hf2le) (Nat.le_succ f1), hf3sw, ?_⟩
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrunV, hrunR]
              cases vmRunFuel r wire f3 ep ks rest with
              | none => rfl | some res => simp [List.append_assoc]
            · simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte] at htailRun ⊢
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrunV, htailRun]; rfl

/-- Inductive step helper for `.struct_` frames. -/
private theorem vmRunFuel_struct_aux {r : BareRom} {wire : ByteArray} {tid : Nat}
    (htid : tid < r.nodes.size)
    (hdep : nodeDepth r tid = 1 + maxStructDepth r.nodes r.tags r.fields tid
      r.nodes[tid].a.toNat r.nodes[tid].b.toNat)
    (hbd : r.nodes[tid].a.toNat + r.nodes[tid].b.toNat ≤ r.fields.size)
    (hfs : ∀ j, j < r.nodes[tid].b.toNat → (hj : r.nodes[tid].a.toNat + j < r.fields.size) →
      (r.fields[r.nodes[tid].a.toNat + j]'hj).toNat < tid ∧
      ∃ hn : (r.fields[r.nodes[tid].a.toNat + j]'hj).toNat < r.nodes.size,
        r.nodes[(r.fields[r.nodes[tid].a.toNat + j]'hj).toNat].opc ≠ opVoid)
    {ks : List (Nat × Nat)} {rest : List VmFrame}
    (ih : ∀ m, m < tid → (hm : m < r.nodes.size) →
      ∀ {ty : ResolvedTy}, romToResolvedTy? r m = some ty →
      ∀ p, p ≤ wire.size → ∀ (rest' : List VmFrame) (f : Nat),
      stackWeight (wire.size + r.fields.size + 2) r (.val m :: rest') ≤ f →
      match decodeAt ty wire p with
      | some (_, mid) =>
        ∃ em, p ≤ mid ∧ mid ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p mid) ∧
          ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest' ≤ f2 ∧
            vmRunFuel r wire f p ks (.val m :: rest') =
              (vmRunFuel r wire f2 mid ks rest').map fun (ep, tl) => (ep, em ++ tl)
      | none => vmRunFuel r wire f p ks (.val m :: rest') = none) :
    ∀ rem k fs' p f, k + rem = r.nodes[tid].b.toNat → p ≤ wire.size →
      collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat k = some fs' →
      stackWeight (wire.size + r.fields.size + 2) r
        (.struct_ tid (r.nodes[tid].a.toNat + k) rem :: rest) ≤ f →
      match decodeStructFields fs' wire p with
      | some (_, ep) =>
        ∃ em, p ≤ ep ∧ ep ≤ wire.size ∧
          encodeTapeNodes wire em = some (wire.extract p ep) ∧
          ∃ f2, f2 ≤ f ∧ stackWeight (wire.size + r.fields.size + 2) r rest ≤ f2 ∧
            vmRunFuel r wire f p ks (.struct_ tid (r.nodes[tid].a.toNat + k) rem :: rest) =
              (vmRunFuel r wire f2 ep ks rest).map fun (e, tl) => (e, em ++ tl)
      | none =>
        vmRunFuel r wire f p ks (.struct_ tid (r.nodes[tid].a.toNat + k) rem :: rest) = none := by
  intro rem
  induction rem with
  | zero =>
    intro k fs' p f hkr hple hcf hf
    have hnk : ¬ (k < r.nodes[tid].b.toNat) := Nat.not_lt_of_ge (Nat.le_of_eq hkr.symm)
    rw [collectStructFields.eq_def] at hcf; simp only [hnk, ↓reduceDIte, Option.some.injEq] at hcf
    subst hcf
    have hf1 : 1 ≤ f := nat_pos_of_add_le (Nat.le_add_left 1 _) hf
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    have hstep : vmStep r wire p ks (.struct_ tid (r.nodes[tid].a.toNat + k) 0 :: rest) =
        some (p, ks, rest, none) := rfl
    have hdec0 : decodeStructFields [] wire p = some ([], p) := by
      rw [decodeStructFields.eq_def]; simp only [hple, ↓reduceIte]
    rw [hdec0]
    refine ⟨[], Nat.le_refl _, hple, encodeTapeNodes_nil_extract wire p, f1, Nat.le_succ f1,
      nat_fuel_pop (Nat.le_add_left 1 _) hf, ?_⟩
    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
    cases vmRunFuel r wire f1 p ks rest <;> rfl
  | succ m ihm =>
    intro k fs' p f hkr hple hcf hf
    have hklt : k < r.nodes[tid].b.toNat := nat_add1_lt_sub hkr
    have hfidx : r.nodes[tid].a.toNat + k < r.fields.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hklt _) hbd
    obtain ⟨flt, fbd, _⟩ := hfs k hklt hfidx
    have hfdep : nodeDepth r (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ≤
        nodeDepth r tid - 1 := by
      rw [hdep, Nat.add_sub_cancel_left]
      exact maxStructDepth_ge (nodes := r.nodes) (tags := r.tags) (fields := r.fields)
        (tid := tid) (off := r.nodes[tid].a.toNat) r.nodes[tid].b.toNat k hklt hfidx flt
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ::
          .struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest) + 1 ≤
        stackWeight (wire.size + r.fields.size + 2) r
          (.struct_ tid (r.nodes[tid].a.toNat + k) (m + 1) :: rest) :=
      nat_sw_step_le (depthWeight_mono (wire.size + r.fields.size + 2) hfdep)
    have hf1 : 1 ≤ f := Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_trans hswNext hf)
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, nat_sub1_add1 hf1⟩
    rw [collectStructFields.eq_def] at hcf
    simp only [hklt, hfidx, flt, ↓reduceDIte] at hcf
    cases hft : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat with
    | none => rw [hft] at hcf; cases hcf
    | some fty =>
      cases hfr : collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat (k + 1) with
      | none => rw [hft, hfr] at hcf; cases hcf
      | some restFs =>
        rw [hft, hfr] at hcf; dsimp only at hcf; simp only [Option.some.injEq] at hcf; subst hcf
        have hstep : vmStep r wire p ks (.struct_ tid (r.nodes[tid].a.toNat + k) (m + 1) :: rest) =
            some (p, ks, .val (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ::
              .struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest, none) := by
          dsimp only [vmStep]; simp only [hfidx, ↓reduceDIte]
        have hhead := ih _ flt fbd hft p hple
          (.struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest) f1
          (Nat.le_of_succ_le_succ (Nat.le_trans hswNext hf))
        rw [decodeStructFields.eq_def]; dsimp only
        cases hd1 : decodeAt fty wire p with
        | none =>
          rw [hd1] at hhead; dsimp only at hhead ⊢
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hhead]
        | some p1 =>
          rcases p1 with ⟨fv, mid⟩; rw [hd1] at hhead; dsimp only at hhead ⊢
          obtain ⟨em1, hle1, hmidLe, henc1, f2, hf2le, hf2sw, hrun1⟩ := hhead
          have hadd : r.nodes[tid].a.toNat + (k + 1) = r.nodes[tid].a.toNat + k + 1 :=
            (Nat.add_assoc _ _ _).symm
          have htail := ihm (k + 1) restFs mid f2 (nat_add_succ_comm k m ▸ hkr) hmidLe hfr
            (by simpa [hadd] using hf2sw)
          rw [hadd] at htail
          cases hd2 : decodeStructFields restFs wire mid with
          | none =>
            rw [hd2] at htail; dsimp only at htail ⊢
            rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, htail]; rfl
          | some p2 =>
            rcases p2 with ⟨vs, ep⟩; rw [hd2] at htail; dsimp only at htail ⊢
            obtain ⟨em2, hle2, hepLe, henc2, f3, hf3le, hf3sw, hrun2⟩ := htail
            refine ⟨em1 ++ em2, Nat.le_trans hle1 hle2, hepLe, ?_, f3,
              Nat.le_trans (Nat.le_trans hf3le hf2le) (Nat.le_succ f1), hf3sw, ?_⟩
            · rw [encodeTapeNodes_append, henc1, henc2,
                ByteArray.extract_eq_extract_append_extract mid hle1 hle2]
            · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, hrun2]
              cases vmRunFuel r wire f3 ep ks rest with
              | none => rfl | some res => simp [List.append_assoc]

private theorem vmRunFuel_val_map_case {r : BareRom} (hwf : r.Wf) {wire : ByteArray}
    (hw64 : wire.size < 2 ^ 64) {tid : Nat} (htid : tid < r.nodes.size)
    {ty : ResolvedTy} (hty : romToResolvedTy? r tid = some ty)
    (hMap : r.nodes[tid].opc = opMap)
    (pos : Nat) (ks : List (Nat × Nat)) (rest : List VmFrame) (fuel' : Nat)
    (hfuel : stackWeight (wire.size + r.fields.size + 2) r (.val tid :: rest) ≤ fuel' + 1)
    (ih : ∀ m, m < tid → (hm : m < r.nodes.size) →
      ∀ {ty' : ResolvedTy}, romToResolvedTy? r m = some ty' →
      ∀ p, p ≤ wire.size → ∀ ks' rest' f,
      stackWeight (wire.size + r.fields.size + 2) r (.val m :: rest') ≤ f →
      match decodeAt ty' wire p with
      | some (_, midPos) =>
        ∃ emitted : List TapeNode,
          p ≤ midPos ∧ midPos ≤ wire.size ∧
          encodeTapeNodes wire emitted = some (wire.extract p midPos) ∧
          ∃ fuel2 : Nat, fuel2 ≤ f ∧
            stackWeight (wire.size + r.fields.size + 2) r rest' ≤ fuel2 ∧
            vmRunFuel r wire f p ks' (.val m :: rest') =
              (vmRunFuel r wire fuel2 midPos ks' rest').map fun (ep, tl) => (ep, emitted ++ tl)
      | none => vmRunFuel r wire f p ks' (.val m :: rest') = none) :
    match decodeAt ty wire pos with
    | some (_, midPos) =>
      ∃ emitted : List TapeNode,
        pos ≤ midPos ∧ midPos ≤ wire.size ∧
        encodeTapeNodes wire emitted = some (wire.extract pos midPos) ∧
        ∃ fuel2 : Nat, fuel2 ≤ fuel' + 1 ∧
          stackWeight (wire.size + r.fields.size + 2) r rest ≤ fuel2 ∧
          vmRunFuel r wire (fuel' + 1) pos ks (.val tid :: rest) =
            (vmRunFuel r wire fuel2 midPos ks rest).map fun (ep, tl) => (ep, emitted ++ tl)
    | none => vmRunFuel r wire (fuel' + 1) pos ks (.val tid :: rest) = none := by
  let B := wire.size + r.fields.size + 2
  have hnode := romWf_node hwf htid
  obtain ⟨hfbd, hklt, hvlt, hkbd, hkIs, hvbd, _⟩ := romNodeWfB_map_props htid hnode hMap
  have hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size := Nat.lt_of_succ_le hfbd
  have hbd0 : r.nodes[tid].a.toNat < r.fields.size := Nat.lt_of_succ_lt hbd1
  have hdep := nodeDepth_map htid hMap hbd1 hklt hvlt
  have htyUnfold : ∃ k kty vty,
      romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat]'hbd0).toNat = some kty ∧
      romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat = some vty ∧
      kty.asKeyTy? = some k ∧ ty = .map k vty := by
    rw [romToResolvedTy?.eq_def] at hty; simp only [htid, ↓reduceDIte] at hty
    rw [hMap] at hty; (repeat rw [ite_eq_right (by decide)] at hty)
    rw [ite_eq_left (by decide)] at hty
    simp only [hbd1, hklt, hvlt, ↓reduceDIte] at hty
    cases hkr : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat]'hbd0).toNat with
    | none => rw [hkr] at hty; cases hty
    | some kty =>
      cases hvr : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat with
      | none => rw [hkr, hvr] at hty; cases hty
      | some vty =>
        rw [hkr, hvr] at hty; dsimp only at hty
        cases hka : kty.asKeyTy? with
        | none => rw [hka] at hty; cases hty
        | some k => rw [hka] at hty; cases hty; exact ⟨k, kty, vty, rfl, rfl, hka, rfl⟩
  obtain ⟨k, kty, vty, hkty, hvty, hkas, rfl⟩ := htyUnfold
  have hkLeaf : r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opOpt ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opListVar ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opListFixed ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opMap ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opUnion ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'hbd0).toNat].opc ≠ opStruct := by
    dsimp only [nodeIsKeyB] at hkIs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs
    rcases hkIs with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
  rw [decodeAt.eq_def]; dsimp only
  cases hd : decodeUintAt wire pos with
  | none =>
    dsimp only
    have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
      dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
      rw [hMap]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
      rw [hd]
    exact vmRunFuel_step_none hstep
  | some p =>
    rcases p with ⟨cnt, ip⟩; dsimp only
    obtain ⟨hlt, hipLe, hexCnt⟩ := encodeUint_of_decodeUintAt hd
    by_cases hbd : cnt.toNat ≤ wire.size - ip
    · simp only [hbd, ↓reduceIte]
      have hstep : vmStep r wire pos ks (.val tid :: rest) =
          some (ip, ks, .map tid r.nodes[tid].a.toNat cnt.toNat ks.length :: rest,
            some ⟨tapeKindMap, 0, cnt⟩) := by
        dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
        rw [hMap]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
        rw [hd]; simp only [hbd, ↓reduceIte]
      have hWlt := romNode_map_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
        (cnt := cnt.toNat) (kbase := ks.length) (hdep ▸ Nat.le_add_right 1 _)
        (nat_le_B_wire (Nat.le_trans hbd (Nat.sub_le _ _)))
      have hM := vmRunFuel_map_aux hwf hw64 hbd1 rfl rfl hkbd hkty hkas hkLeaf
        (by rw [hdep, Nat.add_sub_cancel_left]; exact Nat.le_max_right _ _)
        (fun p hp ks' r' f hf => ih _ hvlt hvbd hvty p hp ks' r' f hf)
        cnt.toNat ip [] fuel' hipLe (nat_fuel_step hWlt hfuel)
      simp only [List.append_nil, List.nil_append] at hM
      dsimp only [decodeMapAt] at hM
      cases hdm : decodeMapLoop k (decodeAt vty) cnt.toNat wire ip with
      | none =>
        rw [hdm] at hM; dsimp only at hM ⊢
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hM]
      | some q =>
        rcases q with ⟨kvs, ep⟩; rw [hdm] at hM; dsimp only at hM ⊢
        obtain ⟨em, newKs, hle1, hepLe, henc, hlen, hdecKs, hMrun⟩ := hM
        rw [hasNoDupsB_keys_iff_slices kvs newKs hlen hdecKs] at hMrun
        by_cases hnd : hasNoDupsB (kvs.map Prod.fst) = true
        · simp only [hnd, ↓reduceIte] at hMrun ⊢
          obtain ⟨f2, hf2le, hf2sw, hrun⟩ := hMrun
          refine ⟨⟨tapeKindMap, 0, cnt⟩ :: em, Nat.le_trans (Nat.le_of_lt hlt) hle1, hepLe, ?_,
            f2, Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
          · rw [ByteArray.extract_eq_extract_append_extract ip (Nat.le_of_lt hlt) hle1, hexCnt]
            have htn : encodeTapeNode wire ⟨tapeKindMap, 0, cnt⟩ = some (encodeUint cnt) := by
              dsimp only [encodeTapeNode]
              (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
            exact encodeTapeNodes_cons htn henc
          · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
            cases vmRunFuel r wire f2 ep ks rest <;> rfl
        · simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte] at hMrun ⊢
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hMrun]
    · simp only [hbd, ↓reduceIte]
      have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
        dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
        rw [hMap]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
        rw [hd]; simp only [hbd, ↓reduceIte]
      exact vmRunFuel_step_none hstep

/-- Core compositional refinement of `vmRunFuel` against `Bare.Denote.decodeAt` (`<= std3`). -/
theorem vmRunFuel_val_refines {r : BareRom} (hwf : r.Wf) (wire : ByteArray)
    (hw64 : wire.size < 2 ^ 64) :
    ∀ tid, (htid : tid < r.nodes.size) →
      ∀ {ty : ResolvedTy}, romToResolvedTy? r tid = some ty →
        ∀ (pos : Nat), pos ≤ wire.size →
        ∀ (ks : List (Nat × Nat)) (rest : List VmFrame) (fuel : Nat),
        stackWeight (wire.size + r.fields.size + 2) r (.val tid :: rest) ≤ fuel →
        (match decodeAt ty wire pos with
         | some (_, midPos) =>
           ∃ emitted : List TapeNode,
             pos ≤ midPos ∧ midPos ≤ wire.size ∧
             encodeTapeNodes wire emitted = some (wire.extract pos midPos) ∧
             ∃ fuel' : Nat, fuel' ≤ fuel ∧
               stackWeight (wire.size + r.fields.size + 2) r rest ≤ fuel' ∧
               vmRunFuel r wire fuel pos ks (.val tid :: rest) =
                 (vmRunFuel r wire fuel' midPos ks rest).map fun (ep, tl) => (ep, emitted ++ tl)
         | none =>
           vmRunFuel r wire fuel pos ks (.val tid :: rest) = none) := by
  let B := wire.size + r.fields.size + 2
  intro tid
  induction tid using Nat.strongRecOn with
  | ind tid ih =>
    intro htid ty hty pos hposLe ks rest fuel hfuel
    have hnode := romWf_node hwf htid
    have hWpos : 1 ≤ depthWeight B (nodeDepth r tid) := depthWeight_pos B _
    have hSW : stackWeight B r (.val tid :: rest) =
        depthWeight B (nodeDepth r tid) + stackWeight B r rest := rfl
    have hfuel1 : 1 ≤ fuel := nat_pos_of_add_le hWpos hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, nat_sub1_add1 hfuel1⟩
    by_cases hOpt : r.nodes[tid].opc = opOpt
    · obtain ⟨halt, habd, _⟩ := romNodeWfB_optOrList htid hnode (Or.inl hOpt)
      have hdep := nodeDepth_optOrList htid (Or.inl hOpt) halt
      obtain ⟨ity, hity, rfl⟩ := romToResolvedTy?_opt_inv htid hOpt halt hty
      have hWlt : depthWeight B (nodeDepth r r.nodes[tid].a.toNat) <
          depthWeight B (nodeDepth r tid) :=
        depthWeight_lt_of_lt B (hdep ▸ nat_lt_1_add (Nat.le_refl _))
      by_cases hpos : pos < wire.size
      · by_cases hb0 : wire[pos] = 0
        · have hstep : vmStep r wire pos ks (.val tid :: rest) =
              some (pos + 1, ks, rest, some ⟨tapeKindOpt, 0, 0⟩) := by
            dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
            rw [hOpt, ite_eq_left (by decide)]
            simp only [hpos, ↓reduceDIte, hb0, beq_self_eq_true, ↓reduceIte]
          have hdec : decodeAt (.optional ity) wire pos = some (.optional none, pos + 1) := by
            rw [decodeAt.eq_def]; dsimp only
            simp only [hpos, ↓reduceDIte, hb0, beq_self_eq_true, ↓reduceIte]
          rw [hdec]
          refine ⟨[⟨tapeKindOpt, 0, 0⟩], Nat.le_succ pos, hpos, ?_, fuel', Nat.le_succ fuel',
            nat_fuel_pop hWpos hfuel, ?_⟩
          · rw [ByteArray.extract_add_one hpos, hb0]
            have htn : encodeTapeNode wire ⟨tapeKindOpt, 0, 0⟩ = some [0].toByteArray := by
              dsimp only [encodeTapeNode]
              (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]; rfl
            exact encodeTapeNodes_singleton htn
          · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
            cases vmRunFuel r wire fuel' (pos + 1) ks rest <;> rfl
        · by_cases hb1 : wire[pos] = 1
          · have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (pos + 1, ks, .val r.nodes[tid].a.toNat :: rest,
                  some ⟨tapeKindOpt, 1, 0⟩) := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hOpt, ite_eq_left (by decide)]
              simp only [hpos, ↓reduceDIte, hb1]
              rw [ite_eq_right (by decide), ite_eq_left (by decide)]
            have hinner := ih r.nodes[tid].a.toNat halt habd hity (pos + 1) hpos ks rest fuel'
              (nat_fuel_step hWlt hfuel)
            rw [decodeAt.eq_def]; dsimp only
            simp only [hpos, ↓reduceDIte, beq_false_of_ne hb0, Bool.false_eq_true,
              ↓reduceIte, beq_iff_eq.mpr hb1]
            cases hd : decodeAt ity wire (pos + 1) with
            | none =>
              rw [hd] at hinner; dsimp only at hinner ⊢
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hinner]
            | some p =>
              rcases p with ⟨v, midPos⟩; rw [hd] at hinner; dsimp only at hinner ⊢
              obtain ⟨em, hle1, hle2, henc, f2, hf2le, hf2sw, hrun⟩ := hinner
              refine ⟨⟨tapeKindOpt, 1, 0⟩ :: em, Nat.le_trans (Nat.le_succ pos) hle1, hle2, ?_,
                f2, Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
              · rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (Nat.le_succ pos) hle1,
                  ByteArray.extract_add_one hpos, hb1]
                have htn : encodeTapeNode wire ⟨tapeKindOpt, 1, 0⟩ = some [1].toByteArray := by
                  dsimp only [encodeTapeNode]
                  (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]; rfl
                exact encodeTapeNodes_cons htn henc
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 midPos ks rest <;> rfl
          · have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hOpt, ite_eq_left (by decide)]
              simp only [hpos, ↓reduceDIte, beq_false_of_ne hb0, beq_false_of_ne hb1,
                Bool.false_eq_true, ↓reduceIte]
            rw [show decodeAt (.optional ity) wire pos = none by
              rw [decodeAt.eq_def]; dsimp only
              simp only [hpos, ↓reduceDIte, beq_false_of_ne hb0, beq_false_of_ne hb1,
                Bool.false_eq_true, ↓reduceIte]]
            exact vmRunFuel_step_none hstep
      · have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
          dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
          rw [hOpt, ite_eq_left (by decide)]; simp only [hpos, ↓reduceDIte]
        rw [show decodeAt (.optional ity) wire pos = none by
          rw [decodeAt.eq_def]; dsimp only; simp only [hpos, ↓reduceDIte]]
        exact vmRunFuel_step_none hstep
    · by_cases hLV : r.nodes[tid].opc = opListVar
      · obtain ⟨halt, habd, _⟩ := romNodeWfB_optOrList htid hnode (Or.inr (Or.inl hLV))
        have hdep := nodeDepth_optOrList htid (Or.inr (Or.inl hLV)) halt
        obtain ⟨ety, hety, rfl⟩ := romToResolvedTy?_listVar_inv htid hLV halt hty
        rw [decodeAt.eq_def]; dsimp only
        cases hd : decodeUintAt wire pos with
        | none =>
          dsimp only
          have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
            dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
            rw [hLV, ite_eq_right (by decide), ite_eq_left (by decide)]; rw [hd]
          exact vmRunFuel_step_none hstep
        | some p =>
          rcases p with ⟨cnt, ip⟩; dsimp only
          obtain ⟨hlt, hipLe, hexCnt⟩ := encodeUint_of_decodeUintAt hd
          by_cases hbd : cnt.toNat ≤ wire.size - ip
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (ip, ks, .list r.nodes[tid].a.toNat cnt.toNat :: rest,
                  some ⟨tapeKindListVar, 0, cnt⟩) := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hLV, ite_eq_right (by decide), ite_eq_left (by decide)]
              rw [hd]; simp only [hbd, ↓reduceIte]
            have hWlt := romNode_list_weight_lt B hdep (cnt := cnt.toNat)
              (nat_le_B_wire (Nat.le_trans hbd (Nat.sub_le _ _)))
            have hL := vmRunFuel_list_aux (r := r) (wire := wire) (elemTid := r.nodes[tid].a.toNat)
              (ety := ety) (ks := ks) (rest := rest)
              (fun p hp r' f hf => ih _ halt habd hety p hp ks r' f hf)
              cnt.toNat ip fuel' hipLe (nat_fuel_step hWlt hfuel)
            dsimp only [decodeListAt] at hL
            cases hdl : decodeListLoop (decodeAt ety) cnt.toNat wire ip with
            | none =>
              rw [hdl] at hL; dsimp only at hL ⊢
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hL]
            | some q =>
              rcases q with ⟨xs, ep⟩; rw [hdl] at hL; dsimp only at hL ⊢
              obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hL
              refine ⟨⟨tapeKindListVar, 0, cnt⟩ :: em, Nat.le_trans (Nat.le_of_lt hlt) hle1, hepLe,
                ?_, f2, Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
              · rw [ByteArray.extract_eq_extract_append_extract ip (Nat.le_of_lt hlt) hle1, hexCnt]
                have htn : encodeTapeNode wire ⟨tapeKindListVar, 0, cnt⟩ =
                    some (encodeUint cnt) := by
                  dsimp only [encodeTapeNode]
                  (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                exact encodeTapeNodes_cons htn henc
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 ep ks rest <;> rfl
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hLV, ite_eq_right (by decide), ite_eq_left (by decide)]
              rw [hd]; simp only [hbd, ↓reduceIte]
            exact vmRunFuel_step_none hstep
      · by_cases hLF : r.nodes[tid].opc = opListFixed
        · obtain ⟨halt, habd, _⟩ := romNodeWfB_optOrList htid hnode (Or.inr (Or.inr hLF))
          have hdep := nodeDepth_optOrList htid (Or.inr (Or.inr hLF)) halt
          obtain ⟨ety, hety, rfl⟩ := romToResolvedTy?_listFixed_inv htid hLF halt hty
          rw [decodeAt.eq_def]; dsimp only
          by_cases hbd : r.nodes[tid].b.toNat ≤ wire.size - pos
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (pos, ks, .list r.nodes[tid].a.toNat r.nodes[tid].b.toNat :: rest,
                  some ⟨tapeKindListFixed, 0, r.nodes[tid].b⟩) := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hLF, ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_left (by decide)]
              simp only [hbd, ↓reduceIte]
            have hWlt := romNode_list_weight_lt B hdep (cnt := r.nodes[tid].b.toNat)
              (nat_le_B_wire (Nat.le_trans hbd (Nat.sub_le _ _)))
            have hL := vmRunFuel_list_aux (r := r) (wire := wire) (elemTid := r.nodes[tid].a.toNat)
              (ety := ety) (ks := ks) (rest := rest)
              (fun p hp r' f hf => ih _ halt habd hety p hp ks r' f hf)
              r.nodes[tid].b.toNat pos fuel' hposLe (nat_fuel_step hWlt hfuel)
            dsimp only [decodeListAt] at hL
            cases hdl : decodeListLoop (decodeAt ety) r.nodes[tid].b.toNat wire pos with
            | none =>
              rw [hdl] at hL; dsimp only at hL ⊢
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hL]
            | some q =>
              rcases q with ⟨xs, ep⟩; rw [hdl] at hL; dsimp only at hL ⊢
              obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hL
              refine ⟨⟨tapeKindListFixed, 0, r.nodes[tid].b⟩ :: em, hle1, hepLe, ?_, f2,
                Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
              · have htn : encodeTapeNode wire ⟨tapeKindListFixed, 0, r.nodes[tid].b⟩ =
                    some ByteArray.empty := by
                  dsimp only [encodeTapeNode]
                  (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                rw [encodeTapeNodes_cons htn henc, ByteArray.empty_append]
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 ep ks rest <;> rfl
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
              rw [hLF, ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_left (by decide)]
              simp only [hbd, ↓reduceIte]
            exact vmRunFuel_step_none hstep
        · by_cases hMap : r.nodes[tid].opc = opMap
          · exact vmRunFuel_val_map_case hwf hw64 htid hty hMap pos ks rest fuel' hfuel ih
          · by_cases hUni : r.nodes[tid].opc = opUnion
            · obtain ⟨hcnt1, hbd, harms, hmono⟩ := romNodeWfB_union_props htid hnode hUni
              obtain ⟨arms, hcoll, rfl⟩ := romToResolvedTy?_union_inv htid hUni hty
              have hdep := nodeDepth_union htid hUni
              rw [decodeAt.eq_def]; dsimp only
              cases hd : decodeUintAt wire pos with
              | none =>
                dsimp only
                have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                  dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
                  rw [hUni]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                  rw [hd]
                exact vmRunFuel_step_none hstep
              | some p =>
                rcases p with ⟨tag, ap⟩; dsimp only
                obtain ⟨hlt, hapLe, hexTag⟩ := encodeUint_of_decodeUintAt hd
                obtain ⟨hHit, hMiss⟩ := romUnion_decodeArms_iff hbd hmono hcoll wire ap
                have hfindEq : romUnionFindTag? r r.nodes[tid] tag =
                    romUnionSearch r.tags r.nodes[tid].a.toNat tag 0 r.nodes[tid].b.toNat := by
                  dsimp only [romUnionFindTag?]; rw [hUni, ite_eq_left (by decide)]
                cases hs : romUnionSearch r.tags r.nodes[tid].a.toNat tag 0
                    r.nodes[tid].b.toNat with
                | none =>
                  rw [hMiss hs]; dsimp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                    dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
                    rw [hUni]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                    rw [hd]; dsimp only; rw [hfindEq, hs]
                  exact vmRunFuel_step_none hstep
                | some armTid =>
                  obtain ⟨idx, _, hidxlt, _, hbd2, _, harmEq⟩ :=
                    (romUnionSearch_eq_some_iff hbd hmono 0 r.nodes[tid].b.toNat armTid
                      (Nat.zero_le _) (Nat.le_refl _)).mp hs
                  have harmLt : armTid < tid := by rw [← harmEq]; exact (harms idx hidxlt hbd2).2
                  have harmBd : armTid < r.nodes.size := Nat.lt_trans harmLt htid
                  have harmDep : nodeDepth r armTid < nodeDepth r tid := by
                    rw [hdep]
                    have hge := maxUnionDepth_ge (nodes := r.nodes) (tags := r.tags)
                      (fields := r.fields) (tid := tid) (off := r.nodes[tid].a.toNat)
                      r.nodes[tid].b.toNat idx hidxlt hbd2 (harmEq ▸ harmLt)
                    exact nat_lt_1_add (harmEq ▸ hge)
                  have hWlt := depthWeight_lt_of_lt B harmDep
                  obtain ⟨aty, haty, hdecArm⟩ := hHit armTid hs
                  rw [hdecArm]
                  have hstep : vmStep r wire pos ks (.val tid :: rest) =
                      some (ap, ks, .val armTid :: rest,
                        some ⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩) := by
                    dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
                    rw [hUni]; (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                    rw [hd]; dsimp only; rw [hfindEq, hs]
                  have hA := ih armTid harmLt harmBd haty ap hapLe ks rest fuel'
                    (nat_fuel_step hWlt hfuel)
                  cases hda : decodeAt aty wire ap with
                  | none =>
                    rw [hda] at hA; dsimp only at hA; simp only [Option.map_none]
                    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hA]
                  | some q =>
                    rcases q with ⟨pay, ep⟩; rw [hda] at hA; dsimp only at hA
                    simp only [Option.map_some]
                    obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hA
                    refine ⟨⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩ :: em,
                      Nat.le_trans (Nat.le_of_lt hlt) hle1, hepLe, ?_, f2,
                      Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
                    · rw [ByteArray.extract_eq_extract_append_extract ap (Nat.le_of_lt hlt) hle1,
                        hexTag]
                      have htn : encodeTapeNode wire ⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩ =
                          some (encodeUint tag) := by
                        dsimp only [encodeTapeNode]
                        (repeat rw [ite_eq_right (by decide)]); rw [ite_eq_left (by decide)]
                      exact encodeTapeNodes_cons htn henc
                    · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                      cases vmRunFuel r wire f2 ep ks rest <;> rfl
            · by_cases hStr : r.nodes[tid].opc = opStruct
              · obtain ⟨hcnt1, hbd, hfs⟩ := romNodeWfB_struct_props htid hnode hStr
                obtain ⟨fs, hcoll, rfl⟩ := romToResolvedTy?_struct_inv htid hStr hty
                have hdep := nodeDepth_struct htid hStr
                have hstep : vmStep r wire pos ks (.val tid :: rest) =
                    some (pos, ks, .struct_ tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat :: rest,
                      some ⟨tapeKindStruct, 0, r.nodes[tid].b⟩) := by
                  dsimp only [vmStep]; simp only [htid, ↓reduceDIte]
                  rw [hStr]; (repeat rw [ite_eq_right (by decide)])
                  try rw [ite_eq_left (by decide)]
                have hWlt := romNode_struct_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                  (cnt := r.nodes[tid].b.toNat) (hdep ▸ Nat.le_add_right 1 _)
                  (nat_le_B_fields (Nat.le_trans (Nat.le_add_left _ _) hbd))
                have hS := vmRunFuel_struct_aux htid hdep hbd hfs
                  (fun m hm hmbd _ hty' p hp r' f hf => ih m hm hmbd hty' p hp ks r' f hf)
                  r.nodes[tid].b.toNat 0 fs pos fuel' (Nat.zero_add _) hposLe hcoll
                  (by rw [Nat.add_zero]; exact nat_fuel_step hWlt hfuel)
                simp only [Nat.add_zero] at hS
                rw [decodeAt.eq_def]; dsimp only
                cases hds : decodeStructFields fs wire pos with
                | none =>
                  rw [hds] at hS; dsimp only at hS ⊢
                  rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hS]
                | some q =>
                  rcases q with ⟨vs, ep⟩; rw [hds] at hS; dsimp only at hS ⊢
                  obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hS
                  refine ⟨⟨tapeKindStruct, 0, r.nodes[tid].b⟩ :: em, hle1, hepLe, ?_, f2,
                    Nat.le_trans hf2le (Nat.le_succ fuel'), hf2sw, ?_⟩
                  · have htn : encodeTapeNode wire ⟨tapeKindStruct, 0, r.nodes[tid].b⟩ =
                        some ByteArray.empty := by
                      dsimp only [encodeTapeNode]
                      (repeat rw [ite_eq_right (by decide)]); try rw [ite_eq_left (by decide)]
                    rw [encodeTapeNodes_cons htn henc, ByteArray.empty_append]
                  · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                    cases vmRunFuel r wire f2 ep ks rest <;> rfl
              · have hleaf : r.nodes[tid].opc ≠ opOpt ∧ r.nodes[tid].opc ≠ opListVar ∧
                    r.nodes[tid].opc ≠ opListFixed ∧ r.nodes[tid].opc ≠ opMap ∧
                    r.nodes[tid].opc ≠ opUnion ∧ r.nodes[tid].opc ≠ opStruct :=
                  ⟨hOpt, hLV, hLF, hMap, hUni, hStr⟩
                obtain ⟨hlSome, hlNone⟩ :=
                  vmEvalLeaf_refines_decodeAt hwf htid hty hleaf wire hw64 pos
                cases hlv : vmEvalLeaf r r.nodes[tid] wire pos with
                | none =>
                  rw [hlNone hlv]; dsimp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                    dsimp only [vmStep]
                    simp only [htid, ↓reduceDIte, beq_false_of_ne hOpt, beq_false_of_ne hLV,
                      beq_false_of_ne hLF, beq_false_of_ne hMap, beq_false_of_ne hUni,
                      beq_false_of_ne hStr, Bool.false_eq_true, ↓reduceIte, hlv]
                  exact vmRunFuel_step_none hstep
                | some pl =>
                  rcases pl with ⟨ep, tn⟩
                  obtain ⟨hle, hepLe, henc, v, hdec⟩ := hlSome ep tn hlv
                  rw [hdec]; dsimp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) =
                      some (ep, ks, rest, some tn) := by
                    dsimp only [vmStep]
                    simp only [htid, ↓reduceDIte, beq_false_of_ne hOpt, beq_false_of_ne hLV,
                      beq_false_of_ne hLF, beq_false_of_ne hMap, beq_false_of_ne hUni,
                      beq_false_of_ne hStr, Bool.false_eq_true, ↓reduceIte, hlv]
                  refine ⟨[tn], hle, hepLe, encodeTapeNodes_singleton henc, fuel',
                    Nat.le_succ fuel', nat_fuel_pop hWpos hfuel, ?_⟩
                  rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
                  cases vmRunFuel r wire fuel' ep ks rest <;> rfl

/-! ## 3. Master Prefix & Whole-Message Equivalence Theorems (`<= std3`) -/

/-- Master prefix refinement theorem (`<= std3`): `vmRunAt` refines `Bare.Denote.decodeAt`
bidirectionally and emits a flat `TapeNode` list encoding the exact consumed wire slice
`= Bare.Denote.encode ty v`. -/
theorem vmRunAt_refines_decodeAt {r : BareRom} (hwf : r.Wf) {tid : Nat}
    (htid : tid < r.nodes.size) {ty : ResolvedTy} (hty : romToResolvedTy? r tid = some ty)
    (wire : ByteArray) (hw64 : wire.size < 2 ^ 64) (pos : Nat) (hposLe : pos ≤ wire.size) :
    (∀ endPos tape, vmRunAt r wire tid pos = some (endPos, tape) →
      pos ≤ endPos ∧ endPos ≤ wire.size ∧
      encodeTapeNodes wire tape = some (wire.extract pos endPos) ∧
      ∃ v, decodeAt ty wire pos = some (v, endPos) ∧
        encodeTapeNodes wire tape = some (encode ty v)) ∧
    (vmRunAt r wire tid pos = none ↔ decodeAt ty wire pos = none) := by
  obtain ⟨ty', hty', htyWf, _, _⟩ := romToResolvedTy?_wf hwf tid htid
  rw [hty, Option.some.injEq] at hty'; subst hty'
  have href := vmRunFuel_val_refines hwf wire hw64 tid htid hty pos hposLe [] []
    (stackWeight (wire.size + r.fields.size + 2) r [.val tid] + 1) (Nat.le_succ _)
  dsimp only [vmRunAt]
  cases hd : decodeAt ty wire pos with
  | none =>
    rw [hd] at href; dsimp only at href
    exact ⟨fun _ _ h => (by rw [href] at h; cases h), ⟨fun _ => rfl, fun _ => href⟩⟩
  | some p =>
    rcases p with ⟨v, ep⟩; rw [hd] at href; dsimp only at href
    obtain ⟨em, hle, hepLe, henc, f2, _, _, hrun⟩ := href
    have hvm : vmRunFuel r wire (stackWeight (wire.size + r.fields.size + 2) r [.val tid] + 1)
        pos [] [.val tid] = some (ep, em) := by
      rw [hrun]; cases f2 <;> dsimp only [vmRunFuel] <;> simp
    obtain ⟨_, _, _, hexEnc⟩ := encode_of_decodeAt ty wire pos ep v htyWf hd
    constructor
    · intro endPos tape hEq
      rw [hvm, Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      exact ⟨hle, hepLe, henc, ⟨v, rfl, by rw [← hexEnc]; exact henc⟩⟩
    · rw [hvm]; simp

/-- Master whole-message equivalence (`<= std3`): `vmRunExact r wire tid` succeeds iff
`Bare.Denote.decodeExact ty wire` succeeds, and the emitted flat `TapeNode` list re-encodes
bit-identically to `wire = Bare.Denote.encode ty v`. -/
theorem vmRunExact_refines_decodeExact {r : BareRom} (hwf : r.Wf) {tid : Nat}
    (htid : tid < r.nodes.size) {ty : ResolvedTy} (hty : romToResolvedTy? r tid = some ty)
    (wire : ByteArray) (hw64 : wire.size < 2 ^ 64) :
    (∀ tape, vmRunExact r wire tid = some tape →
      encodeTapeNodes wire tape = some wire ∧
      ∃ v, decodeExact ty wire = some v ∧ encode ty v = wire) ∧
    (vmRunExact r wire tid = none ↔ decodeExact ty wire = none) := by
  obtain ⟨ty', hty', htyWf, _, _⟩ := romToResolvedTy?_wf hwf tid htid
  rw [hty, Option.some.injEq] at hty'; subst hty'
  obtain ⟨hSome, hNone⟩ := vmRunAt_refines_decodeAt hwf htid hty wire hw64 0 (Nat.zero_le _)
  dsimp only [vmRunExact, decodeExact]
  cases hvm : vmRunAt r wire tid 0 with
  | none =>
    rw [hNone.mp hvm]; exact ⟨fun _ h => (by cases h), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | some p =>
    rcases p with ⟨ep, tape⟩
    obtain ⟨_, hepLe, henc, v, hd, _⟩ := hSome ep tape hvm
    rw [hd]; dsimp only
    by_cases heq : ep = wire.size
    · subst heq
      have hexFull : wire.extract 0 wire.size = wire := by simp
      rw [hexFull] at henc
      obtain ⟨_, _, _, hexEnc⟩ := encode_of_decodeAt ty wire 0 wire.size v htyWf hd
      rw [hexFull] at hexEnc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      exact ⟨fun t ht => by subst ht; exact ⟨henc, v, rfl, hexEnc.symm⟩, by simp⟩
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ h => (by cases h), trivial⟩

/-! ## 4. Per-Step Invariant Preservation & Strict `stackWeight` Decrease (`<= std3`) -/

private theorem vmEvalLeaf_pos_le {r : BareRom} (hwf : r.Wf) {tid : Nat}
    (htid : tid < r.nodes.size) {wire : ByteArray} (hw64 : wire.size < 2 ^ 64) {pos ep : Nat}
    {tn : TapeNode}
    (hleaf : r.nodes[tid].opc ≠ opOpt ∧ r.nodes[tid].opc ≠ opListVar ∧
      r.nodes[tid].opc ≠ opListFixed ∧ r.nodes[tid].opc ≠ opMap ∧
      r.nodes[tid].opc ≠ opUnion ∧ r.nodes[tid].opc ≠ opStruct)
    (h : vmEvalLeaf r r.nodes[tid] wire pos = some (ep, tn)) :
    pos ≤ ep ∧ ep ≤ wire.size ∧ (r.nodes[tid].opc ≠ opVoid → pos < ep) := by
  obtain ⟨ty, hty, _, hvoid, _⟩ := romToResolvedTy?_wf hwf tid htid
  obtain ⟨hlSome, _⟩ := vmEvalLeaf_refines_decodeAt hwf htid hty hleaf wire hw64 pos
  obtain ⟨hle, hepLe, _, v, hdec⟩ := hlSome ep tn h
  refine ⟨hle, hepLe, fun hnv => ?_⟩
  have tyWf : ty.Wf := by
    obtain ⟨ty', hty', hw', _, _⟩ := romToResolvedTy?_wf hwf tid htid
    rw [hty, Option.some.injEq] at hty'; exact hty' ▸ hw'
  obtain ⟨hwt, _, _, hex⟩ := encode_of_decodeAt ty wire pos ep v tyWf hdec
  have hneVoid : ty ≠ .void := by
    intro hv; subst hv; dsimp only [ResolvedTy.isVoidB] at hvoid
    exact hnv (beq_iff_eq.mp hvoid.symm)
  have hmpos : 1 ≤ ty.minWireBytes := minWireBytes_pos_of_ne_void tyWf hneVoid
  have hmle : ty.minWireBytes ≤ (encode ty v).size := minWireBytes_le_encode ty v tyWf hwt
  rw [← hex, ByteArray.size_extract, Nat.min_eq_left hepLe] at hmle
  exact Nat.lt_of_sub_pos (Nat.le_trans hmpos hmle)

/-- Every `vmStep` preserves `VmStateWf` (tight stack depth `≤ maxDepth + 1`, `ks.length ≤ pos`,
in-bounds key slices) and strictly decreases `stackWeight` by `≥ 1` (`<= std3`). -/
theorem vmStep_wf_and_weight {r : BareRom} (hwf : r.Wf) {wire : ByteArray}
    (hw64 : wire.size < 2 ^ 64) {pos pos' : Nat}
    {ks ks' : List (Nat × Nat)} {fs fs' : List VmFrame} {tn? : Option TapeNode}
    (hst : VmStateWf r wire pos ks fs)
    (hstep : vmStep r wire pos ks fs = some (pos', ks', fs', tn?)) :
    VmStateWf r wire pos' ks' fs' ∧
    stackWeight (wire.size + r.fields.size + 2) r fs' <
      stackWeight (wire.size + r.fields.size + 2) r fs := by
  rcases hst with ⟨hposLe, hksLen, hksBd, hdepOk, hkeysOk, hfsWf⟩
  let B := wire.size + r.fields.size + 2
  have htailDepth : ∀ (f0 : VmFrame) (tl : List VmFrame),
      StackDepthOk r (f0 :: tl) → StackDepthOk r tl := fun _ tl h => by
    cases tl with | nil => trivial | cons _ _ => exact h.2
  have hreplaceDepth : ∀ (f0 f1 : VmFrame) (tl : List VmFrame),
      StackDepthOk r (f0 :: tl) → frameDepthBound r f1 ≤ frameDepthBound r f0 →
      StackDepthOk r (f1 :: tl) := fun _ _ tl h hle => by
    cases tl with | nil => trivial | cons _ _ => exact ⟨Nat.lt_of_le_of_lt hle h.1, h.2⟩
  cases fs with
  | nil => dsimp only [vmStep] at hstep; cases hstep
  | cons f rest =>
    have hfWf := (hfsWf f List.mem_cons_self).1
    have hfDepLe := (hfsWf f List.mem_cons_self).2
    have hrestWf : ∀ g ∈ rest, FrameWf r wire g ∧ frameDepthBound r g ≤ r.maxDepth.toNat :=
      fun g hg => hfsWf g (List.mem_cons_of_mem _ hg)
    cases f with
    | val tid =>
      have htid : tid < r.nodes.size := hfWf
      have hnode := romWf_node hwf htid
      have hWpos := depthWeight_pos B (nodeDepth r tid)
      dsimp only [vmStep] at hstep
      simp only [htid, ↓reduceDIte] at hstep
      by_cases hOpt : r.nodes[tid].opc = opOpt
      · obtain ⟨halt, habd, _⟩ := romNodeWfB_optOrList htid hnode (Or.inl hOpt)
        have hdep := nodeDepth_optOrList htid (Or.inl hOpt) halt
        rw [hOpt, ite_eq_left (by decide)] at hstep
        by_cases hpos : pos < wire.size
        · simp only [hpos, ↓reduceDIte] at hstep
          by_cases hb0 : wire[pos] = 0
          · simp only [beq_iff_eq.mpr hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, _⟩
            refine ⟨⟨hpos, Nat.le_trans hksLen (Nat.le_succ pos),
              fun d hd => Nat.le_trans (hksBd d hd) (Nat.le_succ pos),
              htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, Nat.lt_add_of_pos_left hWpos⟩
          · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hb1 : wire[pos] = 1
            · simp only [beq_iff_eq.mpr hb1, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hdepLt : nodeDepth r r.nodes[tid].a.toNat < nodeDepth r tid :=
                hdep ▸ nat_lt_1_add (Nat.le_refl _)
              refine ⟨⟨hpos, Nat.le_trans hksLen (Nat.le_succ pos),
                fun d hd => Nat.le_trans (hksBd d hd) (Nat.le_succ pos),
                hreplaceDepth _ _ _ hdepOk (Nat.le_of_lt hdepLt), hkeysOk, ?_⟩,
                Nat.add_lt_add_right (depthWeight_lt_of_lt B hdepLt) _⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hgr
              · exact ⟨habd, Nat.le_trans (Nat.le_of_lt hdepLt) hfDepLe⟩
              · exact hrestWf g hgr
            · simp [beq_false_of_ne hb1] at hstep
        · simp [hpos] at hstep
      · rw [beq_false_of_ne hOpt, ite_eq_right (by decide)] at hstep
        by_cases hLV : r.nodes[tid].opc = opListVar
        · obtain ⟨halt, habd, hnv⟩ := romNodeWfB_optOrList htid hnode (Or.inr (Or.inl hLV))
          have hdep := nodeDepth_optOrList htid (Or.inr (Or.inl hLV)) halt
          rw [hLV, ite_eq_left (by decide)] at hstep
          cases hd : decodeUintAt wire pos with
          | none => rw [hd] at hstep; cases hstep
          | some p =>
            rcases p with ⟨cnt, ip⟩; rw [hd] at hstep; dsimp only at hstep
            obtain ⟨hlt, hipLe, _⟩ := encodeUint_of_decodeUintAt hd
            by_cases hbd : cnt.toNat ≤ wire.size - ip
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hcntW : cnt.toNat ≤ wire.size := Nat.le_trans hbd (Nat.sub_le _ _)
              have hdepEq : frameDepthBound r (.list r.nodes[tid].a.toNat cnt.toNat) =
                  frameDepthBound r (.val tid) := by
                dsimp only [frameDepthBound]; rw [hdep, Nat.add_comm]
              refine ⟨⟨hipLe, Nat.le_trans hksLen (Nat.le_of_lt hlt),
                fun d hd => Nat.le_trans (hksBd d hd) (Nat.le_of_lt hlt),
                hreplaceDepth _ _ _ hdepOk (Nat.le_of_eq hdepEq), hkeysOk, ?_⟩,
                Nat.add_lt_add_right (romNode_list_weight_lt B hdep (nat_le_B_wire hcntW)) _⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hgr
              · exact ⟨⟨habd, hnv, hcntW⟩, hdepEq.symm ▸ hfDepLe⟩
              · exact hrestWf g hgr
            · simp [hbd] at hstep
        · rw [beq_false_of_ne hLV, ite_eq_right (by decide)] at hstep
          by_cases hLF : r.nodes[tid].opc = opListFixed
          · obtain ⟨halt, habd, hnv⟩ := romNodeWfB_optOrList htid hnode (Or.inr (Or.inr hLF))
            have hdep := nodeDepth_optOrList htid (Or.inr (Or.inr hLF)) halt
            rw [hLF, ite_eq_left (by decide)] at hstep
            by_cases hbd : r.nodes[tid].b.toNat ≤ wire.size - pos
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hcntW : r.nodes[tid].b.toNat ≤ wire.size := Nat.le_trans hbd (Nat.sub_le _ _)
              have hdepEq : frameDepthBound r (.list r.nodes[tid].a.toNat r.nodes[tid].b.toNat) =
                  frameDepthBound r (.val tid) := by
                dsimp only [frameDepthBound]; rw [hdep, Nat.add_comm]
              refine ⟨⟨hposLe, hksLen, hksBd,
                hreplaceDepth _ _ _ hdepOk (Nat.le_of_eq hdepEq), hkeysOk, ?_⟩,
                Nat.add_lt_add_right (romNode_list_weight_lt B hdep (nat_le_B_wire hcntW)) _⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hgr
              · exact ⟨⟨habd, hnv, hcntW⟩, hdepEq.symm ▸ hfDepLe⟩
              · exact hrestWf g hgr
            · simp [hbd] at hstep
          · rw [beq_false_of_ne hLF, ite_eq_right (by decide)] at hstep
            by_cases hMap : r.nodes[tid].opc = opMap
            · obtain ⟨hfbd, hklt, hvlt, hkbd, _, hvbd, _⟩ := romNodeWfB_map_props htid hnode hMap
              have hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size := Nat.lt_of_succ_le hfbd
              have hdep := nodeDepth_map htid hMap hbd1 hklt hvlt
              rw [hMap, ite_eq_left (by decide)] at hstep
              cases hd : decodeUintAt wire pos with
              | none => rw [hd] at hstep; cases hstep
              | some p =>
                rcases p with ⟨cnt, ip⟩; rw [hd] at hstep; dsimp only at hstep
                obtain ⟨hlt, hipLe, _⟩ := encodeUint_of_decodeUintAt hd
                by_cases hbd : cnt.toNat ≤ wire.size - ip
                · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, _⟩
                  have hcntW : cnt.toNat ≤ wire.size := Nat.le_trans hbd (Nat.sub_le _ _)
                  have hWlt := romNode_map_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                    (cnt := cnt.toNat) (kbase := ks.length) (hdep ▸ Nat.le_add_right 1 _)
                    (nat_le_B_wire hcntW)
                  refine ⟨⟨hipLe, Nat.le_trans hksLen (Nat.le_of_lt hlt),
                    fun d hd => Nat.le_trans (hksBd d hd) (Nat.le_of_lt hlt),
                    hreplaceDepth _ _ _ hdepOk (Nat.le_refl _), ⟨Nat.le_refl _, hkeysOk⟩, ?_⟩,
                    Nat.add_lt_add_right hWlt _⟩
                  intro g hg
                  rcases List.mem_cons.mp hg with rfl | hgr
                  · exact ⟨⟨htid, hMap, rfl, hfbd, hcntW⟩, hfDepLe⟩
                  · exact hrestWf g hgr
                · simp [hbd] at hstep
            · rw [beq_false_of_ne hMap, ite_eq_right (by decide)] at hstep
              by_cases hUni : r.nodes[tid].opc = opUnion
              · obtain ⟨_, hbd, harms, hmono⟩ := romNodeWfB_union_props htid hnode hUni
                have hdep := nodeDepth_union htid hUni
                rw [hUni, ite_eq_left (by decide)] at hstep
                cases hd : decodeUintAt wire pos with
                | none => rw [hd] at hstep; cases hstep
                | some p =>
                  rcases p with ⟨tag, ap⟩; rw [hd] at hstep; dsimp only at hstep
                  obtain ⟨hlt, hapLe, _⟩ := encodeUint_of_decodeUintAt hd
                  cases hf : romUnionFindTag? r r.nodes[tid] tag with
                  | none => rw [hf] at hstep; cases hstep
                  | some armTid =>
                    rw [hf] at hstep; dsimp only at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl, _⟩
                    dsimp only [romUnionFindTag?] at hf
                    rw [hUni, ite_eq_left (by decide)] at hf
                    obtain ⟨idx, _, hidxlt, _, hbd2, _, harmEq⟩ :=
                      (romUnionSearch_eq_some_iff hbd hmono 0 r.nodes[tid].b.toNat armTid
                        (Nat.zero_le _) (Nat.le_refl _)).mp hf
                    have harmLt : armTid < tid := by rw [← harmEq]; exact (harms idx hidxlt hbd2).2
                    have harmBd : armTid < r.nodes.size := Nat.lt_trans harmLt htid
                    have harmDep : nodeDepth r armTid < nodeDepth r tid := by
                      rw [hdep]
                      have hge := maxUnionDepth_ge (nodes := r.nodes) (tags := r.tags)
                        (fields := r.fields) (tid := tid) (off := r.nodes[tid].a.toNat)
                        r.nodes[tid].b.toNat idx hidxlt hbd2 (harmEq ▸ harmLt)
                      exact nat_lt_1_add (harmEq ▸ hge)
                    refine ⟨⟨hapLe, Nat.le_trans hksLen (Nat.le_of_lt hlt),
                      fun d hd => Nat.le_trans (hksBd d hd) (Nat.le_of_lt hlt),
                      hreplaceDepth _ _ _ hdepOk (Nat.le_of_lt harmDep), hkeysOk, ?_⟩,
                      Nat.add_lt_add_right (depthWeight_lt_of_lt B harmDep) _⟩
                    intro g hg
                    rcases List.mem_cons.mp hg with rfl | hgr
                    · exact ⟨harmBd, Nat.le_trans (Nat.le_of_lt harmDep) hfDepLe⟩
                    · exact hrestWf g hgr
              · rw [beq_false_of_ne hUni, ite_eq_right (by decide)] at hstep
                by_cases hStr : r.nodes[tid].opc = opStruct
                · obtain ⟨_, hbd, _⟩ := romNodeWfB_struct_props htid hnode hStr
                  have hdep := nodeDepth_struct htid hStr
                  rw [hStr, ite_eq_left (by decide)] at hstep
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, _⟩
                  have hWlt := romNode_struct_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                    (cnt := r.nodes[tid].b.toNat) (hdep ▸ Nat.le_add_right 1 _)
                    (nat_le_B_fields (Nat.le_trans (Nat.le_add_left _ _) hbd))
                  refine ⟨⟨hposLe, hksLen, hksBd,
                    hreplaceDepth _ _ _ hdepOk (Nat.le_refl _), hkeysOk, ?_⟩,
                    Nat.add_lt_add_right hWlt _⟩
                  intro g hg
                  rcases List.mem_cons.mp hg with rfl | hgr
                  · exact ⟨⟨htid, hStr, Nat.le_refl _, rfl, hbd⟩, hfDepLe⟩
                  · exact hrestWf g hgr
                · rw [beq_false_of_ne hStr, ite_eq_right (by decide)] at hstep
                  have hleaf : r.nodes[tid].opc ≠ opOpt ∧ r.nodes[tid].opc ≠ opListVar ∧
                      r.nodes[tid].opc ≠ opListFixed ∧ r.nodes[tid].opc ≠ opMap ∧
                      r.nodes[tid].opc ≠ opUnion ∧ r.nodes[tid].opc ≠ opStruct :=
                    ⟨hOpt, hLV, hLF, hMap, hUni, hStr⟩
                  cases hlv : vmEvalLeaf r r.nodes[tid] wire pos with
                  | none => rw [hlv] at hstep; cases hstep
                  | some pl =>
                    rcases pl with ⟨ep, tn⟩
                    rw [hlv] at hstep; dsimp only at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl, _⟩
                    obtain ⟨hle, hepLe, _⟩ := vmEvalLeaf_pos_le hwf htid hw64 hleaf hlv
                    exact ⟨⟨hepLe, Nat.le_trans hksLen hle,
                      fun d hd => Nat.le_trans (hksBd d hd) hle,
                      htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, Nat.lt_add_of_pos_left hWpos⟩
    | list elemTid rem =>
      obtain ⟨hebd, hnv, hremLe⟩ := hfWf
      cases rem with
      | zero =>
        dsimp only [vmStep] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        exact ⟨⟨hposLe, hksLen, hksBd, htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩,
          Nat.lt_add_of_pos_left (Nat.le_add_left 1 _)⟩
      | succ k =>
        dsimp only [vmStep] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        refine ⟨⟨hposLe, hksLen, hksBd,
          ⟨Nat.lt_succ_self _, hreplaceDepth _ _ _ hdepOk (Nat.le_refl _)⟩, hkeysOk, ?_⟩,
          Nat.lt_of_succ_le (nat_sw_step_le (Nat.le_refl _))⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg1
        · exact ⟨hebd, Nat.le_trans (Nat.le_succ _) hfDepLe⟩
        · rcases List.mem_cons.mp hg1 with rfl | hgr
          · exact ⟨⟨hebd, hnv, Nat.le_of_succ_le hremLe⟩, hfDepLe⟩
          · exact hrestWf g hgr
    | struct_ stid foff rem =>
      obtain ⟨hst, hStr, hfoGe, hsum, hbd⟩ := hfWf
      have hnode := romWf_node hwf hst
      obtain ⟨_, hbdS, hfs⟩ := romNodeWfB_struct_props hst hnode hStr
      have hdep := nodeDepth_struct hst hStr
      cases rem with
      | zero =>
        dsimp only [vmStep] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        exact ⟨⟨hposLe, hksLen, hksBd, htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩,
          Nat.lt_add_of_pos_left (Nat.le_add_left 1 _)⟩
      | succ k =>
        have hfidx : foff < r.fields.size :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hbd
        dsimp only [vmStep] at hstep
        simp only [hfidx, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        have hjEq : r.nodes[stid].a.toNat + (foff - r.nodes[stid].a.toNat) = foff :=
          Nat.add_sub_of_le hfoGe
        have hjlt : foff - r.nodes[stid].a.toNat < r.nodes[stid].b.toNat := by
          have h1 : r.nodes[stid].a.toNat + (foff - r.nodes[stid].a.toNat) <
              r.nodes[stid].a.toNat + r.nodes[stid].b.toNat := by
            rw [hjEq, ← hsum]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)
          exact Nat.lt_of_add_lt_add_left h1
        have hjIdx : r.nodes[stid].a.toNat + (foff - r.nodes[stid].a.toNat) < r.fields.size :=
          hjEq.symm ▸ hfidx
        obtain ⟨flt, fbd, _⟩ := hfs (foff - r.nodes[stid].a.toNat) hjlt hjIdx
        have hfbd' : (r.fields[foff]'hfidx).toNat < r.nodes.size := by simpa [hjEq] using fbd
        have hfdep : nodeDepth r (r.fields[foff]'hfidx).toNat < nodeDepth r stid := by
          rw [hdep]
          have hge := maxStructDepth_ge (nodes := r.nodes) (tags := r.tags) (fields := r.fields)
            (tid := stid) (off := r.nodes[stid].a.toNat) r.nodes[stid].b.toNat
            (foff - r.nodes[stid].a.toNat) hjlt hjIdx flt
          simp only [hjEq] at hge; exact nat_lt_1_add hge
        have hWle := depthWeight_mono B (Nat.le_sub_one_of_lt hfdep)
        refine ⟨⟨hposLe, hksLen, hksBd,
          ⟨hfdep, hreplaceDepth _ _ _ hdepOk (Nat.le_refl _)⟩, hkeysOk, ?_⟩,
          Nat.lt_of_succ_le (nat_sw_step_le hWle)⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg1
        · exact ⟨hfbd', Nat.le_trans (Nat.le_of_lt hfdep) hfDepLe⟩
        · rcases List.mem_cons.mp hg1 with rfl | hgr
          · exact ⟨⟨hst, hStr, Nat.le_trans hfoGe (Nat.le_succ _),
              nat_add_succ_comm foff k ▸ hsum, nat_add_succ_comm foff k ▸ hbd⟩, hfDepLe⟩
          · exact hrestWf g hgr
    | map mtid foff rem kbase =>
      obtain ⟨hmt, hMap, hfoEq, hbd2, hremLe⟩ := hfWf
      rcases hkeysOk with ⟨hkbLe, hkeysRest⟩
      have hnode := romWf_node hwf hmt
      obtain ⟨_, hklt, hvlt, hkbd, hkIs, hvbd, _⟩ := romNodeWfB_map_props hmt hnode hMap
      have hbd1 : foff + 1 < r.fields.size := Nat.lt_of_succ_le hbd2
      have hbd0 : foff < r.fields.size := Nat.lt_of_succ_lt hbd1
      have hbd1m : r.nodes[mtid].a.toNat + 1 < r.fields.size := hfoEq.symm ▸ hbd1
      have hdep := nodeDepth_map hmt hMap hbd1m hklt hvlt
      cases rem with
      | zero =>
        dsimp only [vmStep] at hstep
        by_cases hnd : hasNoDupsB ((ks.drop kbase).map (wireSlice wire)) = true
        · simp only [hnd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, _⟩
          have htakeLen : (ks.take kbase).length = kbase := List.length_take_of_le hkbLe
          exact ⟨⟨hposLe, by rw [htakeLen]; exact Nat.le_trans hkbLe hksLen,
            fun d hd => hksBd d (List.mem_of_mem_take hd),
            htailDepth _ _ hdepOk, by rw [htakeLen]; exact hkeysRest, hrestWf⟩,
            Nat.lt_add_of_pos_left (Nat.le_add_left 1 _)⟩
        · have hndf := Bool.eq_false_iff.mpr hnd
          simp only [hndf, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      | succ k =>
        have hkbd' : (r.fields[foff]'hbd0).toNat < r.nodes.size := by simpa [hfoEq] using hkbd
        have hvbd' : (r.fields[foff + 1]'hbd1).toNat < r.nodes.size := by simpa [hfoEq] using hvbd
        have hkIs' : nodeIsKeyB r.nodes[(r.fields[foff]'hbd0).toNat] = true := by
          simpa [hfoEq] using hkIs
        have hkLeaf : r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opOpt ∧
            r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opListVar ∧
            r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opListFixed ∧
            r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opMap ∧
            r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opUnion ∧
            r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opStruct := by
          dsimp only [nodeIsKeyB] at hkIs'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs'
          rcases hkIs' with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
        have hkNv : r.nodes[(r.fields[foff]'hbd0).toNat].opc ≠ opVoid := by
          dsimp only [nodeIsKeyB] at hkIs'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs'
          rcases hkIs' with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
        dsimp only [vmStep] at hstep
        simp only [hbd1, hkbd', ↓reduceDIte] at hstep
        cases hlv : vmEvalLeaf r r.nodes[(r.fields[foff]'hbd0).toNat] wire pos with
        | none => rw [hlv] at hstep; cases hstep
        | some pk =>
          rcases pk with ⟨kend, ktn⟩
          rw [hlv] at hstep; dsimp only at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, _⟩
          obtain ⟨hle, hkeLe, hltPos⟩ := vmEvalLeaf_pos_le hwf hkbd' hw64 hkLeaf hlv
          have hposLt : pos < kend := hltPos hkNv
          have hvdep : nodeDepth r (r.fields[foff + 1]'hbd1).toNat < nodeDepth r mtid := by
            rw [hdep]; simp only [hfoEq]; exact nat_lt_1_add (Nat.le_max_right _ _)
          have hWle := depthWeight_mono B (Nat.le_sub_one_of_lt hvdep)
          refine ⟨⟨hkeLe,
            (by rw [List.length_append, List.length_singleton]
                exact Nat.le_trans (Nat.succ_le_succ hksLen) hposLt), ?_,
            ⟨hvdep, hreplaceDepth _ _ _ hdepOk (Nat.le_refl _)⟩,
            ⟨(by rw [List.length_append, List.length_singleton]
                 exact Nat.le_trans hkbLe (Nat.le_succ _)), hkeysRest⟩, ?_⟩,
            Nat.lt_of_succ_le (nat_sw_step_le hWle)⟩
          · intro d hd
            rcases List.mem_append.mp hd with hdk | hds
            · exact Nat.le_trans (hksBd d hdk) hle
            · simp only [List.mem_singleton] at hds; subst hds
              exact Nat.le_of_eq (Nat.add_sub_of_le hle)
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg1
            · exact ⟨hvbd', Nat.le_trans (Nat.le_of_lt hvdep) hfDepLe⟩
            · rcases List.mem_cons.mp hg1 with rfl | hgr
              · exact ⟨⟨hmt, hMap, hfoEq, hbd2, Nat.le_of_succ_le hremLe⟩, hfDepLe⟩
              · exact hrestWf g hgr

end LeanQbe.T.Frontend.Bare.Vm

end
