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
    unfold vmEvalLeaf
    simp only [h2, hkb, beq_false_of_ne hnfd]
    have h0 : (opFixed == opUint) = false := by decide
    have h1 : (opFixed == opInt) = false := by decide
    have h3 : (opFixed == opFixed) = true := by decide
    simp only [h0, h1, h3, Bool.false_eq_true, ↓reduceIte]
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
        refine ⟨by omega, hle, ?_, ⟨bv, hbv⟩⟩
        have hnb : r.nodes[tid].b = UInt64.ofNat k := by
          rw [← hkb]; exact UInt64.ofNat_toNat.symm
        have hv64 : (UInt64.ofNat v).toNat = v := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          rcases hk with rfl | rfl | rfl | rfl <;> omega
        unfold encodeTapeNode
        rcases hk with rfl | rfl | rfl | rfl <;>
          simp [hnb, hv64, hex, Nat.mod_eq_of_lt hvlt,
            tapeKindFixedScalar, tapeKindUint, tapeKindInt]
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
        omega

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
  unfold romNodeWfB at hnode
  simp [h2, opFixed, opUint, opInt, opBool, opStr, opDataVar, opVoid] at hnode
  rcases hnode with ⟨_, hfl⟩
  by_cases hfu : r.nodes[tid].flags = fixedFlagUint
  · simp [hfu, fixedFlagUint] at hfl
    have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hfu]; decide
    rcases hfl with ((hb | hb) | hb) | hb
    · have htyEq : ty = .u8 := by
        unfold romToResolvedTy? at hty
        simp [htid, h2, hfu, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
          fixedFlagUint] at hty; exact hty.symm
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inl rfl) hnfd wire pos
        (fun _ v hd => ⟨.u8 (UInt8.ofNat v), by simp [decodeAt, decodeKeyAt, decodeU8At, hd]⟩)
        (fun hd => by simp [decodeAt, decodeKeyAt, decodeU8At, hd])
    · have htyEq : ty = .u16 := by
        unfold romToResolvedTy? at hty
        simp [htid, h2, hfu, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
          fixedFlagUint] at hty; exact hty.symm
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inl rfl)) hnfd wire pos
        (fun _ v hd => ⟨.u16 (UInt16.ofNat v), by simp [decodeAt, decodeKeyAt, decodeU16At, hd]⟩)
        (fun hd => by simp [decodeAt, decodeKeyAt, decodeU16At, hd])
    · have htyEq : ty = .u32 := by
        unfold romToResolvedTy? at hty
        simp [htid, h2, hfu, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
          fixedFlagUint] at hty; exact hty.symm
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
        wire pos
        (fun _ v hd => ⟨.u32 (UInt32.ofNat v), by simp [decodeAt, decodeKeyAt, decodeU32At, hd]⟩)
        (fun hd => by simp [decodeAt, decodeKeyAt, decodeU32At, hd])
    · have htyEq : ty = .u64 := by
        unfold romToResolvedTy? at hty
        simp [htid, h2, hfu, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
          fixedFlagUint] at hty; exact hty.symm
      subst htyEq
      exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
        wire pos
        (fun _ v hd => ⟨.u64 (UInt64.ofNat v), by simp [decodeAt, decodeKeyAt, decodeU64At, hd]⟩)
        (fun hd => by simp [decodeAt, decodeKeyAt, decodeU64At, hd])
  · by_cases hfs : r.nodes[tid].flags = fixedFlagSint
    · simp [hfs, fixedFlagSint, fixedFlagUint] at hfl
      have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hfs]; decide
      rcases hfl with ((hb | hb) | hb) | hb
      · have htyEq : ty = .i8 := by
          unfold romToResolvedTy? at hty
          simp [htid, h2, hfs, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            fixedFlagUint, fixedFlagSint] at hty; exact hty.symm
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inl rfl) hnfd wire pos
          (fun _ v hd => ⟨.i8 (Int8.ofUInt8 (UInt8.ofNat v)),
            by simp [decodeAt, decodeKeyAt, decodeI8At, decodeU8At, hd]⟩)
          (fun hd => by simp [decodeAt, decodeKeyAt, decodeI8At, decodeU8At, hd])
      · have htyEq : ty = .i16 := by
          unfold romToResolvedTy? at hty
          simp [htid, h2, hfs, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            fixedFlagUint, fixedFlagSint] at hty; exact hty.symm
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inl rfl)) hnfd wire pos
          (fun _ v hd => ⟨.i16 (Int16.ofUInt16 (UInt16.ofNat v)),
            by simp [decodeAt, decodeKeyAt, decodeI16At, decodeU16At, hd]⟩)
          (fun hd => by simp [decodeAt, decodeKeyAt, decodeI16At, decodeU16At, hd])
      · have htyEq : ty = .i32 := by
          unfold romToResolvedTy? at hty
          simp [htid, h2, hfs, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            fixedFlagUint, fixedFlagSint] at hty; exact hty.symm
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
          wire pos
          (fun _ v hd => ⟨.i32 (Int32.ofUInt32 (UInt32.ofNat v)),
            by simp [decodeAt, decodeKeyAt, decodeI32At, decodeU32At, hd]⟩)
          (fun hd => by simp [decodeAt, decodeKeyAt, decodeI32At, decodeU32At, hd])
      · have htyEq : ty = .i64 := by
          unfold romToResolvedTy? at hty
          simp [htid, h2, hfs, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            fixedFlagUint, fixedFlagSint] at hty; exact hty.symm
        subst htyEq
        exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
          wire pos
          (fun _ v hd => ⟨.i64 (Int64.ofUInt64 (UInt64.ofNat v)),
            by simp [decodeAt, decodeKeyAt, decodeI64At, decodeU64At, hd]⟩)
          (fun hd => by simp [decodeAt, decodeKeyAt, decodeI64At, decodeU64At, hd])
    · simp [hfu, hfs] at hfl
      by_cases hff : r.nodes[tid].flags = fixedFlagFloat
      · simp [hff, fixedFlagFloat] at hfl
        have hnfd : r.nodes[tid].flags ≠ fixedFlagData := by rw [hff]; decide
        rcases hfl with hb | hb
        · have htyEq : ty = .f32 := by
            unfold romToResolvedTy? at hty
            simp [htid, h2, hff, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
              fixedFlagUint, fixedFlagSint, fixedFlagFloat] at hty; exact hty.symm
          subst htyEq
          exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inl rfl))) hnfd
            wire pos
            (fun _ v hd => ⟨.f32 (UInt32.ofNat v), by simp [decodeAt, decodeU32At, hd]⟩)
            (fun hd => by simp [decodeAt, decodeU32At, hd])
        · have htyEq : ty = .f64 := by
            unfold romToResolvedTy? at hty
            simp [htid, h2, hff, hb, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
              fixedFlagUint, fixedFlagSint, fixedFlagFloat] at hty; exact hty.symm
          subst htyEq
          exact vmEvalLeaf_fixed_scalar htid h2 (by simp [hb]) (Or.inr (Or.inr (Or.inr rfl))) hnfd
            wire pos
            (fun _ v hd => ⟨.f64 (UInt64.ofNat v), by simp [decodeAt, decodeU64At, hd]⟩)
            (fun hd => by simp [decodeAt, decodeU64At, hd])
      · simp [hff] at hfl
        have htyEq : ty = .data (some r.nodes[tid].b) := by
          unfold romToResolvedTy? at hty
          simp [htid, h2, hfl, opFixed, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            fixedFlagUint, fixedFlagSint, fixedFlagFloat, fixedFlagData] at hty; exact hty.symm
        subst htyEq
        have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
            if pos + r.nodes[tid].b.toNat ≤ wire.size then
              some (pos + r.nodes[tid].b.toNat,
                ⟨tapeKindDataFixed, UInt64.ofNat pos, r.nodes[tid].b⟩)
            else none := by
          unfold vmEvalLeaf; simp [h2, hfl, opFixed, opUint, opInt]
        rw [hvmEq]
        constructor
        · intro ep tn hvm
          by_cases hbd : pos + r.nodes[tid].b.toNat ≤ wire.size
          · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
            rcases hvm with ⟨rfl, rfl⟩
            have hpos64 : (UInt64.ofNat pos).toNat = pos := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            refine ⟨by omega, hbd, ?_,
              ⟨.data (wire.extract pos (pos + r.nodes[tid].b.toNat)), by simp [decodeAt, hbd]⟩⟩
            simp [encodeTapeNode, hpos64, hbd, tapeKindDataFixed, tapeKindUint, tapeKindInt,
              tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr, tapeKindDataVar]
          · simp [hbd] at hvm
        · intro hvm
          by_cases hbd : pos + r.nodes[tid].b.toNat ≤ wire.size
          · simp [hbd] at hvm
          · simp [decodeAt, hbd]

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
      unfold romToResolvedTy? at hty; simp [htid, h0] at hty; exact hty.symm
    subst htyEq
    constructor
    · intro ep tn hvm
      unfold vmEvalLeaf at hvm; simp only [h0, beq_self_eq_true, ↓reduceIte] at hvm
      cases hd : decodeUintAt wire pos with
      | none => simp [hd] at hvm
      | some p =>
        rcases p with ⟨v, ep'⟩
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at hvm; rcases hvm with ⟨rfl, rfl⟩
        obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
        exact ⟨by omega, hle, by simp [encodeTapeNode, tapeKindUint, hex],
          ⟨.uint v, by simp [decodeAt, decodeKeyAt, hd]⟩⟩
    · intro hvm
      unfold vmEvalLeaf at hvm; simp only [h0, beq_self_eq_true, ↓reduceIte] at hvm
      cases hd : decodeUintAt wire pos with
      | none => simp [decodeAt, decodeKeyAt, hd]
      | some p => simp [hd] at hvm
  · by_cases h1 : r.nodes[tid].opc = opInt
    · have htyEq : ty = .int := by
        unfold romToResolvedTy? at hty; simp [htid, h1, opInt, opUint] at hty; exact hty.symm
      subst htyEq
      constructor
      · intro ep tn hvm
        unfold vmEvalLeaf at hvm
        simp [h1, opInt, opUint] at hvm
        cases hd : decodeUintAt wire pos with
        | none => simp [hd] at hvm
        | some p =>
          rcases p with ⟨u, ep'⟩
          simp only [hd] at hvm; rcases hvm with ⟨rfl, rfl⟩
          obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
          have hzz : encodeInt (Int64.ofUInt64 (zigzagDecode u).toUInt64) = encodeUint u := by
            have hof : Int64.ofUInt64 (zigzagDecode u).toUInt64 = zigzagDecode u := by
              cases zigzagDecode u; rfl
            rw [hof, encodeInt, zigzagEncode_zigzagDecode]
          exact ⟨by omega, hle, by simp [encodeTapeNode, tapeKindInt, tapeKindUint, hzz, hex],
            ⟨.int (zigzagDecode u), by simp [decodeAt, decodeKeyAt, decodeIntAt, hd]⟩⟩
      · intro hvm
        unfold vmEvalLeaf at hvm
        simp [h1, opInt, opUint] at hvm
        cases hd : decodeUintAt wire pos with
        | none => simp [decodeAt, decodeKeyAt, decodeIntAt, hd]
        | some p => simp [hd] at hvm
    · by_cases h2 : r.nodes[tid].opc = opFixed
      · exact vmEvalLeaf_fixed_refines hwf htid hty h2 wire hw64 pos
      · by_cases h3 : r.nodes[tid].opc = opBool
        · have htyEq : ty = .bool := by
            unfold romToResolvedTy? at hty
            simp [htid, h3, opBool, opUint, opInt] at hty; exact hty.symm
          subst htyEq
          have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
              if h : pos < wire.size then
                if wire[pos] == 0 then some (pos + 1, ⟨tapeKindBool, 0, 0⟩)
                else if wire[pos] == 1 then some (pos + 1, ⟨tapeKindBool, 0, 1⟩)
                else none
              else none := by
            unfold vmEvalLeaf
            simp only [h3]
            have c0 : (opBool == opUint) = false := by decide
            have c1 : (opBool == opInt) = false := by decide
            have c2 : (opBool == opFixed) = false := by decide
            have c3 : (opBool == opBool) = true := by decide
            simp only [c0, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro ep tn hvm
            rw [hvmEq] at hvm
            by_cases hpos : pos < wire.size
            · simp only [hpos, ↓reduceDIte] at hvm
              by_cases hb0 : wire[pos] = 0
              · simp only [beq_iff_eq.mpr hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                rcases hvm with ⟨rfl, rfl⟩
                refine ⟨by omega, hpos, ?_,
                  ⟨.bool false, by simp [decodeAt, decodeKeyAt, hpos, hb0]⟩⟩
                rw [ByteArray.extract_add_one hpos, hb0]
                simp [encodeTapeNode, tapeKindBool, tapeKindUint, tapeKindInt, tapeKindFixedScalar]
              · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hvm
                by_cases hb1 : wire[pos] = 1
                · simp only [beq_iff_eq.mpr hb1, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at hvm
                  rcases hvm with ⟨rfl, rfl⟩
                  refine ⟨by omega, hpos, ?_,
                    ⟨.bool true, by simp [decodeAt, decodeKeyAt, hpos, hb1]⟩⟩
                  rw [ByteArray.extract_add_one hpos, hb1]
                  simp [encodeTapeNode, tapeKindBool, tapeKindUint, tapeKindInt,
                    tapeKindFixedScalar]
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
                · simp [decodeAt, decodeKeyAt, hpos, beq_false_of_ne hb0, beq_false_of_ne hb1]
            · simp [decodeAt, decodeKeyAt, hpos]
        · by_cases h4 : r.nodes[tid].opc = opVoid
          · have htyEq : ty = .void := by
              unfold romToResolvedTy? at hty
              simp [htid, h4, opVoid, opUint, opInt, opBool] at hty; exact hty.symm
            subst htyEq
            have hvmEq : vmEvalLeaf r r.nodes[tid] wire pos =
                if pos ≤ wire.size then some (pos, ⟨tapeKindVoid, 0, 0⟩) else none := by
              unfold vmEvalLeaf
              simp only [h4]
              have c0 : (opVoid == opUint) = false := by decide
              have c1 : (opVoid == opInt) = false := by decide
              have c2 : (opVoid == opFixed) = false := by decide
              have c3 : (opVoid == opBool) = false := by decide
              have c4 : (opVoid == opVoid) = true := by decide
              simp only [c0, c1, c2, c3, c4, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro ep tn hvm
              rw [hvmEq] at hvm
              by_cases hle : pos ≤ wire.size
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvm
                rcases hvm with ⟨rfl, rfl⟩
                refine ⟨Nat.le_refl _, hle, ?_, ⟨.void, by simp [decodeAt, hle]⟩⟩
                simp [encodeTapeNode, tapeKindVoid, tapeKindUint, tapeKindInt, tapeKindFixedScalar,
                  tapeKindBool]
              · simp [hle] at hvm
            · intro hvm
              rw [hvmEq] at hvm
              by_cases hle : pos ≤ wire.size
              · simp [hle] at hvm
              · simp [decodeAt, hle]
          · by_cases h5 : r.nodes[tid].opc = opStr
            · have htyEq : ty = .str := by
                unfold romToResolvedTy? at hty
                simp [htid, h5, opStr, opUint, opInt, opBool, opVoid] at hty; exact hty.symm
              subst htyEq
              constructor
              · intro ep tn hvm
                unfold vmEvalLeaf at hvm
                simp [h5, opStr, opUint, opInt, opFixed, opBool, opVoid] at hvm
                cases hd : decodeUintAt wire pos with
                | none => simp [hd] at hvm
                | some p =>
                  rcases p with ⟨len, dp⟩; simp only [hd] at hvm
                  by_cases hbd : dp + len.toNat ≤ wire.size
                  · simp only [hbd, ↓reduceIte] at hvm
                    by_cases hu : utf8ValidSlice wire dp len.toNat = true
                    · simp only [hu, ↓reduceIte] at hvm
                      rcases hvm with ⟨rfl, rfl⟩
                      obtain ⟨hlt, _, hexLen⟩ := encodeUint_of_decodeUintAt hd
                      have hdp64 : (UInt64.ofNat dp).toNat = dp := by
                        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                      have hvb : utf8ValidBytes (wire.extract dp (dp + len.toNat)) = true := by
                        simp only [utf8ValidSlice, Bool.and_eq_true] at hu; exact hu.2
                      rw [utf8ValidBytes_eq_isSome_fromUTF8?] at hvb
                      cases hs : String.fromUTF8? (wire.extract dp (dp + len.toNat)) with
                      | none => simp [hs] at hvb
                      | some s =>
                        refine ⟨by omega, hbd, ?_,
                          ⟨.str s, by simp [decodeAt, decodeKeyAt, hd, hbd, hs]⟩⟩
                        rw [ByteArray.extract_eq_extract_append_extract dp (by omega) (by omega),
                          hexLen]
                        simp [encodeTapeNode, hdp64, hbd, tapeKindStr, tapeKindUint, tapeKindInt,
                          tapeKindFixedScalar, tapeKindBool, tapeKindVoid]
                    · have huf : utf8ValidSlice wire dp len.toNat = false :=
                        Bool.eq_false_iff.mpr hu
                      simp [huf] at hvm
                  · simp [hbd] at hvm
              · intro hvm
                unfold vmEvalLeaf at hvm
                simp [h5, opStr, opUint, opInt, opFixed, opBool, opVoid] at hvm
                cases hd : decodeUintAt wire pos with
                | none => simp [decodeAt, decodeKeyAt, hd]
                | some p =>
                  rcases p with ⟨len, dp⟩; simp only [hd] at hvm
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
                        | none => rfl | some s => simp [hs] at this
                      simp [decodeAt, decodeKeyAt, hd, hbd, hnone]
                  · simp [decodeAt, decodeKeyAt, hd, hbd]
            · by_cases h6 : r.nodes[tid].opc = opDataVar
              · have htyEq : ty = .data none := by
                  unfold romToResolvedTy? at hty
                  simp [htid, h6, opDataVar, opUint, opInt, opBool, opVoid, opStr] at hty
                  exact hty.symm
                subst htyEq
                constructor
                · intro ep tn hvm
                  unfold vmEvalLeaf at hvm
                  simp [h6, opDataVar, opUint, opInt, opFixed, opBool, opVoid, opStr] at hvm
                  cases hd : decodeUintAt wire pos with
                  | none => simp [hd] at hvm
                  | some p =>
                    rcases p with ⟨len, dp⟩; simp only [hd] at hvm
                    by_cases hbd : dp + len.toNat ≤ wire.size
                    · simp only [hbd, ↓reduceIte] at hvm
                      rcases hvm with ⟨rfl, rfl⟩
                      obtain ⟨hlt, _, hexLen⟩ := encodeUint_of_decodeUintAt hd
                      have hdp64 : (UInt64.ofNat dp).toNat = dp := by
                        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                      refine ⟨by omega, hbd, ?_,
                        ⟨.data (wire.extract dp (dp + len.toNat)), by simp [decodeAt, hd, hbd]⟩⟩
                      rw [ByteArray.extract_eq_extract_append_extract dp (by omega) (by omega),
                        hexLen]
                      simp [encodeTapeNode, hdp64, hbd, tapeKindDataVar, tapeKindUint, tapeKindInt,
                        tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr]
                    · simp [hbd] at hvm
                · intro hvm
                  unfold vmEvalLeaf at hvm
                  simp [h6, opDataVar, opUint, opInt, opFixed, opBool, opVoid, opStr] at hvm
                  cases hd : decodeUintAt wire pos with
                  | none => simp [decodeAt, hd]
                  | some p =>
                    rcases p with ⟨len, dp⟩; simp only [hd] at hvm
                    by_cases hbd : dp + len.toNat ≤ wire.size
                    · simp [hbd] at hvm
                    · simp [decodeAt, hd, hbd]
              · by_cases h7 : r.nodes[tid].opc = opEnum
                · unfold romNodeWfB at hnode
                  simp [h7, opEnum, opUint, opInt, opBool, opStr, opDataVar, opVoid,
                    opFixed] at hnode
                  obtain ⟨_, hbd, _⟩ := strictlySortedU64SliceB_props hnode.2
                  have htyEq : ty = .enum (collectEnumTags r.tags r.nodes[tid].a.toNat
                      r.nodes[tid].b.toNat 0) := by
                    unfold romToResolvedTy? at hty
                    simp [htid, h7, hbd, opEnum, opUint, opInt, opBool, opVoid, opStr, opDataVar,
                      opFixed] at hty; exact hty.symm
                  subst htyEq
                  have heqTag := fun tag => romEnumHasTagB_iff_collect h7 hnode.2 (tag := tag)
                  constructor
                  · intro ep tn hvm
                    unfold vmEvalLeaf at hvm
                    simp [h7, opEnum, opUint, opInt, opFixed, opBool, opVoid, opStr,
                      opDataVar] at hvm
                    cases hd : decodeUintAt wire pos with
                    | none => simp [hd] at hvm
                    | some p =>
                      rcases p with ⟨tag, ep'⟩; simp only [hd] at hvm
                      by_cases hhas : romEnumHasTagB r r.nodes[tid] tag = true
                      · simp only [hhas, ↓reduceIte] at hvm
                        rcases hvm with ⟨rfl, rfl⟩
                        obtain ⟨hlt, hle, hex⟩ := encodeUint_of_decodeUintAt hd
                        have hany : (collectEnumTags r.tags r.nodes[tid].a.toNat
                            r.nodes[tid].b.toNat 0).any (fun p => p.2 == tag) = true := by
                          rw [← heqTag tag]; exact hhas
                        refine ⟨by omega, hle, ?_,
                          ⟨.enum tag, by simp [decodeAt, decodeKeyAt, hd, hany]⟩⟩
                        simp [encodeTapeNode, hex, tapeKindEnum, tapeKindUint, tapeKindInt,
                          tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                          tapeKindDataVar, tapeKindDataFixed]
                      · simp [Bool.eq_false_iff.mpr hhas] at hvm
                  · intro hvm
                    unfold vmEvalLeaf at hvm
                    simp [h7, opEnum, opUint, opInt, opFixed, opBool, opVoid, opStr,
                      opDataVar] at hvm
                    cases hd : decodeUintAt wire pos with
                    | none => simp [decodeAt, decodeKeyAt, hd]
                    | some p =>
                      rcases p with ⟨tag, ep'⟩; simp only [hd] at hvm
                      by_cases hhas : romEnumHasTagB r r.nodes[tid] tag = true
                      · simp [hhas] at hvm
                      · have hanyf : (collectEnumTags r.tags r.nodes[tid].a.toNat
                            r.nodes[tid].b.toNat 0).any (fun p => p.2 == tag) = false := by
                          rw [← heqTag tag]; exact Bool.eq_false_iff.mpr hhas
                        simp [decodeAt, decodeKeyAt, hd, hanyf]
                · unfold romNodeWfB at hnode
                  simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                    beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                    beq_false_of_ne h6, beq_false_of_ne h7,
                    beq_false_of_ne hnOpt, beq_false_of_ne hnLV, beq_false_of_ne hnLF,
                    beq_false_of_ne hnMap, beq_false_of_ne hnUni, beq_false_of_ne hnStr] at hnode

/-! ## 2. Aggregate Step Helpers & Full `vmRunFuel` Refinement (`<= std3`) -/

private theorem decodeKeyAt_eq_decodeAt_toResolvedTy (k : KeyTy) (bs : ByteArray) (pos : Nat) :
    decodeAt k.toResolvedTy bs pos = decodeKeyAt k bs pos := by
  cases k <;> simp [KeyTy.toResolvedTy, decodeAt.eq_def]

private theorem asKeyTy?_toResolvedTy {t : ResolvedTy} {k : KeyTy} (h : t.asKeyTy? = some k) :
    k.toResolvedTy = t := by
  cases t <;> simp [ResolvedTy.asKeyTy?] at h <;> subst h <;> rfl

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
      unfold collectUnionArms at hx
      by_cases hlt : k < cnt
      · have hidx : off + 2 * k + 1 < r.tags.size := by omega
        simp only [hlt, hidx, ↓reduceDIte] at hx
        by_cases hlt' : (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat < tid
        · simp only [hlt', ↓reduceDIte] at hx
          cases ht1 : romToResolvedTy? r (r.tags[off + 2 * k + 1]'hidx &&& 0xFFFFFFFF).toNat with
          | none => rw [ht1] at hx; cases hx
          | some ty =>
            cases ht2 : collectUnionArms r tid off cnt (k + 1) with
            | none => rw [ht1, ht2] at hx; cases hx
            | some rest =>
              rw [ht1, ht2] at hx; simp only [Option.some.injEq] at hx; subst hx
              obtain ⟨ihHit, ihMiss⟩ :=
                ih (cnt - (k + 1)) (by omega) (k + 1) rest (by omega) ht2 rfl
              constructor
              · intro idx armTid hkidx hidxlt h1 h2 htag harm
                unfold decodeUnionArms
                by_cases heq : idx = k
                · subst heq
                  simp only [htag, beq_self_eq_true, ↓reduceIte]
                  refine ⟨ty, by simpa [← harm] using ht1, ?_⟩
                  cases decodeAt ty wire pos <;> rfl
                · have hltTag := hmono k idx (by omega) hidxlt (by omega) h1
                  rw [htag] at hltTag
                  have hneTag : r.tags[off + 2 * k]'(by omega) ≠ tag :=
                    fun he => by rw [he] at hltTag; exact UInt64.lt_irrefl _ hltTag
                  simp only [beq_false_of_ne hneTag, Bool.false_eq_true, ↓reduceIte]
                  exact ihHit idx armTid (by omega) hidxlt h1 h2 htag harm
              · intro hnone
                unfold decodeUnionArms
                have hneTag := hnone k (Nat.le_refl _) hlt (by omega)
                simp only [beq_false_of_ne hneTag, Bool.false_eq_true, ↓reduceIte]
                exact ihMiss fun idx h1 h2 h3 => hnone idx (by omega) h2 h3
        · rw [dite_eq_right (fun h => absurd h hlt')] at hx; cases hx
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hx; subst hx
        exact ⟨fun _ _ _ _ _ _ _ _ => by omega, fun _ => by rw [decodeUnionArms]⟩
  obtain ⟨hHit, hMiss⟩ := hwalk 0 arms (Nat.zero_le _) hcoll
  constructor
  · intro armTid hsearch
    obtain ⟨idx, h1, h2, hbd1, hbd2, htag, harm⟩ :=
      (romUnionSearch_eq_some_iff hbd hmono 0 cnt armTid (Nat.zero_le _) (Nat.le_refl _)).mp hsearch
    exact hHit idx armTid h1 h2 hbd1 hbd2 htag harm
  · intro hnone
    apply hMiss
    intro idx h1 h2 hbd1 htag
    have hs := (romUnionSearch_eq_some_iff hbd hmono 0 cnt
      (r.tags[off + 2 * idx + 1]'(by omega) &&& 0xFFFFFFFF).toNat
      (Nat.zero_le _) (Nat.le_refl _)).mpr ⟨idx, h1, h2, hbd1, by omega, htag, rfl⟩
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
    have hlen' : kvs.length = ds.length := by simp at hlen; omega
    have hdec' : ∀ i, (hi : i < kvs.length) → (hds : i < ds.length) →
        ∃ q, decodeKeyAt k wire (ds[i]'hds).1 = some (kvs[i].1, q) ∧
          q = (ds[i]'hds).1 + (ds[i]'hds).2 :=
      fun i hi hds => hdec (i + 1) (by simp; omega) (by simp; omega)
    rw [hasNoDupsB_keys_iff_slices kvs ds hlen' hdec']
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_exists_mem_beq, beq_iff_eq, List.mem_map]
    obtain ⟨q0, hd0, hq0⟩ := hdec 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hd0 hq0
    constructor
    · rintro ⟨s, ⟨d', hd', rfl⟩, hsEq⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
      obtain ⟨qj, hdj, hqj⟩ := hdec' j (by omega) hj
      have hvEq : kv = kvs[j].1 :=
        (decodeKeyAt_eq_iff_extract_eq hd0 hdj).mpr (by simpa [wireSlice, hq0, hqj] using hsEq)
      exact ⟨kvs[j].1, ⟨kvs[j], List.getElem_mem (by omega), rfl⟩, hvEq⟩
    · rintro ⟨v', ⟨⟨k', v2⟩, hmem, rfl⟩, hvEq⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      obtain ⟨qj, hdj, hqj⟩ := hdec' j hj (by omega)
      have hkEq : kvs[j].1 = k' := by rw [hget]
      rw [hkEq] at hdj
      have hsEq := (decodeKeyAt_eq_iff_extract_eq hd0 hdj).mp hvEq
      refine ⟨wireSlice wire (ds[j]'(by omega)),
        ⟨ds[j]'(by omega), List.getElem_mem (by omega), rfl⟩, ?_⟩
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
    simp only [vmRunFuel, hstep]
    cases vmRunFuel r wire fuel pos' ks' fs' with
    | none => rfl | some p => cases tn? <;> rfl

private theorem romNode_list_weight_lt (B : Nat) {r : BareRom} {tid elemTid cnt : Nat}
    (hdep : nodeDepth r tid = 1 + nodeDepth r elemTid) (hcnt : cnt ≤ B) :
    frameWeight B r (.list elemTid cnt) < depthWeight B (nodeDepth r tid) := by
  simp only [frameWeight, hdep, Nat.add_comm 1, depthWeight]
  have hmul : cnt * (depthWeight B (nodeDepth r elemTid) + 1) ≤
      B * (depthWeight B (nodeDepth r elemTid) + 1) := Nat.mul_le_mul_right _ hcnt
  have hdist : (B + 2) * (depthWeight B (nodeDepth r elemTid) + 1) =
      B * (depthWeight B (nodeDepth r elemTid) + 1) +
      2 * (depthWeight B (nodeDepth r elemTid) + 1) := Nat.add_mul B 2 _
  have := depthWeight_pos B (nodeDepth r elemTid)
  omega

private theorem romNode_struct_weight_lt (B : Nat) {r : BareRom} {tid off cnt : Nat}
    (hdep : 1 ≤ nodeDepth r tid) (hcnt : cnt ≤ B) :
    frameWeight B r (.struct_ tid off cnt) < depthWeight B (nodeDepth r tid) := by
  have hd : nodeDepth r tid = (nodeDepth r tid - 1) + 1 := by omega
  simp only [frameWeight]
  conv => rhs; rw [hd]; unfold depthWeight
  have hmul : cnt * (depthWeight B (nodeDepth r tid - 1) + 1) ≤
      B * (depthWeight B (nodeDepth r tid - 1) + 1) := Nat.mul_le_mul_right _ hcnt
  have hdist : (B + 2) * (depthWeight B (nodeDepth r tid - 1) + 1) =
      B * (depthWeight B (nodeDepth r tid - 1) + 1) +
      2 * (depthWeight B (nodeDepth r tid - 1) + 1) := Nat.add_mul B 2 _
  have := depthWeight_pos B (nodeDepth r tid - 1)
  omega

private theorem romNode_map_weight_lt (B : Nat) {r : BareRom} {tid off cnt kbase : Nat}
    (hdep : 1 ≤ nodeDepth r tid) (hcnt : cnt ≤ B) :
    frameWeight B r (.map tid off cnt kbase) < depthWeight B (nodeDepth r tid) := by
  have hd : nodeDepth r tid = (nodeDepth r tid - 1) + 1 := by omega
  simp only [frameWeight]
  conv => rhs; rw [hd]; unfold depthWeight
  have hmul : cnt * (depthWeight B (nodeDepth r tid - 1) + 1) ≤
      B * (depthWeight B (nodeDepth r tid - 1) + 1) := Nat.mul_le_mul_right _ hcnt
  have hdist : (B + 2) * (depthWeight B (nodeDepth r tid - 1) + 1) =
      B * (depthWeight B (nodeDepth r tid - 1) + 1) +
      2 * (depthWeight B (nodeDepth r tid - 1) + 1) := Nat.add_mul B 2 _
  have := depthWeight_pos B (nodeDepth r tid - 1)
  omega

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
    have hf1 : 1 ≤ f := by simp [stackWeight, frameWeight] at hf; omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    have hstep : vmStep r wire p ks (.list elemTid 0 :: rest) = some (p, ks, rest, none) := rfl
    have hdec0 : decodeListAt ety 0 wire p = some ([], p) := by rw [decodeListAt]; simp [hple]
    rw [hdec0]
    refine ⟨[], Nat.le_refl _, hple, by simp [encodeTapeNodes], f1, by omega,
      by simp [stackWeight, frameWeight] at hf; omega, ?_⟩
    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
    cases vmRunFuel r wire f1 p ks rest <;> rfl
  | succ k ihk =>
    intro p f hple hf
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val elemTid :: .list elemTid k :: rest) + 1 =
        stackWeight (wire.size + r.fields.size + 2) r (.list elemTid (k + 1) :: rest) := by
      simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega
    have hf1 : 1 ≤ f := by omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    have hstep : vmStep r wire p ks (.list elemTid (k + 1) :: rest) =
        some (p, ks, .val elemTid :: .list elemTid k :: rest, none) := rfl
    have hhead := hElem p hple (.list elemTid k :: rest) f1 (by omega)
    rw [decodeListAt]
    cases hd1 : decodeAt ety wire p with
    | none =>
      rw [hd1] at hhead; simp only
      rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hhead]
    | some p1 =>
      rcases p1 with ⟨x, mid⟩; rw [hd1] at hhead; simp only
      obtain ⟨em1, hle1, hmidLe, henc1, f2, hf2le, hf2sw, hrun1⟩ := hhead
      have htail := ihk mid f2 hmidLe hf2sw
      cases hd2 : decodeListAt ety k wire mid with
      | none =>
        rw [hd2] at htail; simp only
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, htail]; rfl
      | some p2 =>
        rcases p2 with ⟨xs, ep⟩; rw [hd2] at htail; simp only
        obtain ⟨em2, hle2, hepLe, henc2, f3, hf3le, hf3sw, hrun2⟩ := htail
        refine ⟨em1 ++ em2, by omega, hepLe, ?_, f3, by omega, hf3sw, ?_⟩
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
    (hktid : (r.fields[foff]'(by omega)).toNat = ktid)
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
    have hf1 : 1 ≤ f := by simp [stackWeight, frameWeight] at hf; omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    have hdec0 : decodeMapAt k vty 0 wire p = some ([], p) := by rw [decodeMapAt]; simp [hple]
    rw [hdec0]
    refine ⟨[], [], Nat.le_refl _, hple, by simp [encodeTapeNodes], rfl,
      fun _ hi _ => by simp at hi, ?_⟩
    have hdrop : (ks ++ acc).drop ks.length = acc := List.drop_left
    have htake : (ks ++ acc).take ks.length = ks := List.take_left
    simp only [List.append_nil]
    by_cases hnd : hasNoDupsB (acc.map (wireSlice wire)) = true
    · simp only [hnd, ↓reduceIte]
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff 0 ks.length :: rest) =
          some (p, ks, rest, none) := by unfold vmStep; simp [hdrop, htake, hnd]
      refine ⟨f1, by omega, by simp [stackWeight, frameWeight] at hf; omega, ?_⟩
      rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
      cases vmRunFuel r wire f1 p ks rest <;> rfl
    · have hndf := Bool.eq_false_iff.mpr hnd
      simp only [hndf, Bool.false_eq_true, ↓reduceIte]
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff 0 ks.length :: rest) = none := by
        unfold vmStep; simp [hdrop, hndf]
      unfold vmRunFuel; rw [hstep]
  | succ m ihm =>
    intro p acc f hple hf
    have hWle := depthWeight_mono (wire.size + r.fields.size + 2) hvdep
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val vtid :: .map tid foff m ks.length :: rest) + 1 ≤
        stackWeight (wire.size + r.fields.size + 2) r
          (.map tid foff (m + 1) ks.length :: rest) := by
      simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega
    have hf1 : 1 ≤ f := by omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    obtain ⟨hlSome, hlNone⟩ := vmEvalLeaf_refines_decodeAt hwf hkbd hkty hkLeaf wire hw64 p
    rw [decodeMapAt]
    cases hkl : vmEvalLeaf r r.nodes[ktid] wire p with
    | none =>
      have hkd : decodeKeyAt k wire p = none := by rw [← hkRes p]; exact hlNone hkl
      rw [hkd]; simp only
      have hstep : vmStep r wire p (ks ++ acc)
          (.map tid foff (m + 1) ks.length :: rest) = none := by
        unfold vmStep; simp [hbd1, hktid, hkbd, hkl]
      unfold vmRunFuel; rw [hstep]
    | some pk =>
      rcases pk with ⟨kend, ktn⟩
      obtain ⟨hpke, hkeLe, hencK, kv, hkd0⟩ := hlSome kend ktn hkl
      have hkd : decodeKeyAt k wire p = some (kv, kend) := by rw [← hkRes p]; exact hkd0
      rw [hkd]; simp only
      have hstep : vmStep r wire p (ks ++ acc) (.map tid foff (m + 1) ks.length :: rest) =
          some (kend, ks ++ (acc ++ [(p, kend - p)]),
            .val vtid :: .map tid foff m ks.length :: rest, some ktn) := by
        unfold vmStep; simp [hbd1, hktid, hvtid, hkbd, hkl, List.append_assoc]
      have hval := hVal kend hkeLe (ks ++ (acc ++ [(p, kend - p)]))
        (.map tid foff m ks.length :: rest) f1 (by omega)
      cases hdv : decodeAt vty wire kend with
      | none =>
        rw [hdv] at hval; simp only
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hval]
      | some pv =>
        rcases pv with ⟨vv, mid2⟩; rw [hdv] at hval; simp only
        obtain ⟨emV, hleV, hmid2Le, hencV, f2, hf2le, hf2sw, hrunV⟩ := hval
        have htail := ihm mid2 (acc ++ [(p, kend - p)]) f2 hmid2Le hf2sw
        cases hdm : decodeMapAt k vty m wire mid2 with
        | none =>
          rw [hdm] at htail; simp only
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrunV, htail]; rfl
        | some pm =>
          rcases pm with ⟨restKvs, ep⟩; rw [hdm] at htail; simp only
          obtain ⟨emR, newKsR, hleR, hepLe, hencR, hlenR, hdecR, htailRun⟩ := htail
          refine ⟨ktn :: (emV ++ emR), (p, kend - p) :: newKsR, by omega, hepLe, ?_,
            by simp [hlenR], ?_, ?_⟩
          · rw [ByteArray.extract_eq_extract_append_extract kend hpke (by omega),
              ByteArray.extract_eq_extract_append_extract mid2 hleV hleR]
            simp [encodeTapeNodes, encodeTapeNodes_append, hencK, hencV, hencR]
          · intro i hi hnk
            cases i with
            | zero => simp only [List.getElem_cons_zero]; exact ⟨kend, hkd, by omega⟩
            | succ i' => simpa using hdecR i' (by simp at hi; omega) (by simp at hnk; omega)
          · have hassoc : acc ++ (p, kend - p) :: newKsR = acc ++ [(p, kend - p)] ++ newKsR := by
              simp
            rw [hassoc]
            by_cases hnd :
                hasNoDupsB ((acc ++ [(p, kend - p)] ++ newKsR).map (wireSlice wire)) = true
            · simp only [hnd, ↓reduceIte] at htailRun ⊢
              obtain ⟨f3, hf3le, hf3sw, hrunR⟩ := htailRun
              refine ⟨f3, by omega, hf3sw, ?_⟩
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
    have hnk : ¬ (k < r.nodes[tid].b.toNat) := by omega
    unfold collectStructFields at hcf; simp only [hnk, ↓reduceDIte, Option.some.injEq] at hcf
    subst hcf
    have hf1 : 1 ≤ f := by simp [stackWeight, frameWeight] at hf; omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    have hstep : vmStep r wire p ks (.struct_ tid (r.nodes[tid].a.toNat + k) 0 :: rest) =
        some (p, ks, rest, none) := rfl
    have hdec0 : decodeStructFields [] wire p = some ([], p) := by
      rw [decodeStructFields]; simp [hple]
    rw [hdec0]
    refine ⟨[], Nat.le_refl _, hple, by simp [encodeTapeNodes], f1, by omega,
      by simp [stackWeight, frameWeight] at hf; omega, ?_⟩
    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
    cases vmRunFuel r wire f1 p ks rest <;> rfl
  | succ m ihm =>
    intro k fs' p f hkr hple hcf hf
    have hklt : k < r.nodes[tid].b.toNat := by omega
    have hfidx : r.nodes[tid].a.toNat + k < r.fields.size := by omega
    obtain ⟨flt, fbd, _⟩ := hfs k hklt hfidx
    have hfdep : nodeDepth r (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ≤
        nodeDepth r tid - 1 := by
      rw [hdep]
      have hge := maxStructDepth_ge (nodes := r.nodes) (tags := r.tags) (fields := r.fields)
        (tid := tid) (off := r.nodes[tid].a.toNat) r.nodes[tid].b.toNat k hklt hfidx flt
      simp only [nodeDepth] at hge ⊢; omega
    have hWle := depthWeight_mono (wire.size + r.fields.size + 2) hfdep
    have hswNext : stackWeight (wire.size + r.fields.size + 2) r
        (.val (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ::
          .struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest) + 1 ≤
        stackWeight (wire.size + r.fields.size + 2) r
          (.struct_ tid (r.nodes[tid].a.toNat + k) (m + 1) :: rest) := by
      simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega
    have hf1 : 1 ≤ f := by omega
    obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
    unfold collectStructFields at hcf
    simp only [hklt, hfidx, flt, ↓reduceDIte] at hcf
    cases hft : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat with
    | none => rw [hft] at hcf; cases hcf
    | some fty =>
      cases hfr : collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat (k + 1) with
      | none => rw [hft, hfr] at hcf; cases hcf
      | some restFs =>
        rw [hft, hfr] at hcf; simp only [Option.some.injEq] at hcf; subst hcf
        have hstep : vmStep r wire p ks (.struct_ tid (r.nodes[tid].a.toNat + k) (m + 1) :: rest) =
            some (p, ks, .val (r.fields[r.nodes[tid].a.toNat + k]'hfidx).toNat ::
              .struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest, none) := by
          unfold vmStep; simp [hfidx]
        have hhead := ih _ flt fbd hft p hple
          (.struct_ tid (r.nodes[tid].a.toNat + k + 1) m :: rest) f1 (by omega)
        rw [decodeStructFields]
        cases hd1 : decodeAt fty wire p with
        | none =>
          rw [hd1] at hhead; simp only
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hhead]
        | some p1 =>
          rcases p1 with ⟨fv, mid⟩; rw [hd1] at hhead; simp only
          obtain ⟨em1, hle1, hmidLe, henc1, f2, hf2le, hf2sw, hrun1⟩ := hhead
          have hadd : r.nodes[tid].a.toNat + (k + 1) = r.nodes[tid].a.toNat + k + 1 := by omega
          have htail := ihm (k + 1) restFs mid f2 (by omega) hmidLe hfr
            (by simpa [hadd] using hf2sw)
          rw [hadd] at htail
          cases hd2 : decodeStructFields restFs wire mid with
          | none =>
            rw [hd2] at htail; simp only
            rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun1, htail]; rfl
          | some p2 =>
            rcases p2 with ⟨vs, ep⟩; rw [hd2] at htail; simp only
            obtain ⟨em2, hle2, hepLe, henc2, f3, hf3le, hf3sw, hrun2⟩ := htail
            refine ⟨em1 ++ em2, by omega, hepLe, ?_, f3, by omega, hf3sw, ?_⟩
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
  unfold romNodeWfB at hnode
  simp [hMap, opMap, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
    opOpt, opListVar, opListFixed] at hnode
  obtain ⟨hfbd, hklt, hvlt, ⟨hkbd, hkIs⟩, ⟨hvbd, _⟩⟩ := hnode.2
  have hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size := by omega
  have hdep : nodeDepth r tid =
      1 + max (nodeDepth r (r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat)
              (nodeDepth r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat) := by
    unfold nodeDepth; rw [romNodeDepth]
    simp [htid, hMap, hbd1, hklt, hvlt, opMap, opOpt, opListVar, opListFixed]
  have htyUnfold : ∃ k kty vty,
      romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat = some kty ∧
      romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat = some vty ∧
      kty.asKeyTy? = some k ∧ ty = .map k vty := by
    unfold romToResolvedTy? at hty
    simp [htid, hMap, hbd1, hklt, hvlt, opMap, opUint, opInt, opBool, opVoid, opStr,
      opDataVar, opFixed, opEnum, opOpt, opListVar, opListFixed] at hty
    cases hkr : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat with
    | none => simp [hkr] at hty
    | some kty =>
      cases hvr : romToResolvedTy? r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat with
      | none => simp [hkr, hvr] at hty
      | some vty =>
        simp [hkr, hvr] at hty
        rcases hty with ⟨k, hka, rfl⟩
        exact ⟨k, kty, vty, rfl, rfl, hka, rfl⟩
  obtain ⟨k, kty, vty, hkty, hvty, hkas, rfl⟩ := htyUnfold
  have hkLeaf : r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opOpt ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opListVar ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opListFixed ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opMap ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opUnion ∧
      r.nodes[(r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat].opc ≠ opStruct := by
    unfold nodeIsKeyB at hkIs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs
    rcases hkIs with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
  rw [decodeAt]
  cases hd : decodeUintAt wire pos with
  | none =>
    simp only
    have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
      unfold vmStep; simp [htid, hMap, opMap, opOpt, opListVar, opListFixed, hd]
    unfold vmRunFuel; rw [hstep]
  | some p =>
    rcases p with ⟨cnt, ip⟩; simp only
    obtain ⟨hlt, hipLe, hexCnt⟩ := encodeUint_of_decodeUintAt hd
    by_cases hbd : cnt.toNat ≤ wire.size - ip
    · simp only [hbd, ↓reduceIte]
      have hstep : vmStep r wire pos ks (.val tid :: rest) =
          some (ip, ks, .map tid r.nodes[tid].a.toNat cnt.toNat ks.length :: rest,
            some ⟨tapeKindMap, 0, cnt⟩) := by
        unfold vmStep; simp [htid, hMap, opMap, opOpt, opListVar, opListFixed, hd, hbd]
      have hWlt := romNode_map_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
        (cnt := cnt.toNat) (kbase := ks.length) (by rw [hdep]; omega) (by dsimp [B]; omega)
      have hM := vmRunFuel_map_aux hwf hw64 hbd1 rfl rfl hkbd hkty hkas hkLeaf
        (by rw [hdep]; omega) (fun p hp ks' r' f hf => ih _ hvlt hvbd hvty p hp ks' r' f hf)
        cnt.toNat ip [] fuel' hipLe
        (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
            change stackWeight B r
              (.map tid r.nodes[tid].a.toNat cnt.toNat ks.length :: rest) ≤ fuel'
            simp only [stackWeight] at hfuel ⊢; rw [frameWeight] at hfuel; omega)
      simp only [List.append_nil, List.nil_append] at hM
      cases hdm : decodeMapAt k vty cnt.toNat wire ip with
      | none =>
        rw [hdm] at hM; simp only
        rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hM]
      | some q =>
        rcases q with ⟨kvs, ep⟩; rw [hdm] at hM; simp only
        obtain ⟨em, newKs, hle1, hepLe, henc, hlen, hdecKs, hMrun⟩ := hM
        rw [hasNoDupsB_keys_iff_slices kvs newKs hlen hdecKs] at hMrun
        by_cases hnd : hasNoDupsB (kvs.map Prod.fst) = true
        · simp only [hnd, ↓reduceIte] at hMrun ⊢
          obtain ⟨f2, hf2le, hf2sw, hrun⟩ := hMrun
          refine ⟨⟨tapeKindMap, 0, cnt⟩ :: em, by omega, hepLe, ?_, f2, by omega, hf2sw, ?_⟩
          · rw [ByteArray.extract_eq_extract_append_extract ip (by omega) hle1, hexCnt]
            simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindMap, tapeKindUint,
              tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
              tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt,
              tapeKindListVar, tapeKindListFixed]
          · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
            cases vmRunFuel r wire f2 ep ks rest <;> rfl
        · simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte] at hMrun ⊢
          rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hMrun]
    · simp only [hbd, ↓reduceIte]
      have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
        unfold vmStep; simp [htid, hMap, opMap, opOpt, opListVar, opListFixed, hd, hbd]
      unfold vmRunFuel; rw [hstep]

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
    have hfuel1 : 1 ≤ fuel := by change stackWeight B r (.val tid :: rest) ≤ fuel at hfuel; omega
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    by_cases hOpt : r.nodes[tid].opc = opOpt
    · unfold romNodeWfB at hnode
      simp [hOpt, opOpt, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum] at hnode
      obtain ⟨halt, habd, _⟩ := hnode.2
      have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
        unfold nodeDepth; rw [romNodeDepth]; simp [htid, hOpt, halt, opOpt]
      have htyUnfold : ∃ ity, romToResolvedTy? r r.nodes[tid].a.toNat = some ity ∧
          ty = .optional ity := by
        unfold romToResolvedTy? at hty
        simp [htid, hOpt, halt, opOpt, opUint, opInt, opBool, opVoid, opStr, opDataVar,
          opFixed, opEnum] at hty
        rcases hty with ⟨ity, hity, rfl⟩
        exact ⟨ity, hity, rfl⟩
      obtain ⟨ity, hity, rfl⟩ := htyUnfold
      have hWlt : depthWeight B (nodeDepth r r.nodes[tid].a.toNat) + 1 ≤
          depthWeight B (nodeDepth r tid) := by
        rw [hdep]
        have := depthWeight_lt_of_lt B
          (show nodeDepth r r.nodes[tid].a.toNat < 1 + nodeDepth r r.nodes[tid].a.toNat by omega)
        omega
      by_cases hpos : pos < wire.size
      · by_cases hb0 : wire[pos] = 0
        · have hstep : vmStep r wire pos ks (.val tid :: rest) =
              some (pos + 1, ks, rest, some ⟨tapeKindOpt, 0, 0⟩) := by
            unfold vmStep; simp [htid, hOpt, hpos, hb0]
          have hdec : decodeAt (.optional ity) wire pos = some (.optional none, pos + 1) := by
            rw [decodeAt]; simp [hpos, hb0]
          rw [hdec]
          refine ⟨[⟨tapeKindOpt, 0, 0⟩], by omega, hpos, ?_, fuel', by omega,
            by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
               change stackWeight B r rest ≤ fuel'
               rw [hSW] at hfuel; omega, ?_⟩
          · rw [ByteArray.extract_add_one hpos, hb0]
            simp [encodeTapeNodes, encodeTapeNode, tapeKindOpt, tapeKindUint, tapeKindInt,
              tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr, tapeKindDataVar,
              tapeKindDataFixed, tapeKindEnum]
          · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep]
            cases vmRunFuel r wire fuel' (pos + 1) ks rest <;> rfl
        · by_cases hb1 : wire[pos] = 1
          · have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (pos + 1, ks, .val r.nodes[tid].a.toNat :: rest,
                  some ⟨tapeKindOpt, 1, 0⟩) := by
              unfold vmStep; simp [htid, hOpt, hpos, hb1]
            have hinner := ih r.nodes[tid].a.toNat halt habd hity (pos + 1) hpos ks rest fuel'
              (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                  change stackWeight B r (.val r.nodes[tid].a.toNat :: rest) ≤ fuel'
                  rw [hSW] at hfuel; simp only [stackWeight, frameWeight]; omega)
            rw [decodeAt]; simp only [hpos, ↓reduceDIte, beq_false_of_ne hb0, Bool.false_eq_true,
              ↓reduceIte, beq_iff_eq.mpr hb1]
            cases hd : decodeAt ity wire (pos + 1) with
            | none =>
              rw [hd] at hinner; simp only
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hinner]
            | some p =>
              rcases p with ⟨v, midPos⟩; rw [hd] at hinner; simp only
              obtain ⟨em, hle1, hle2, henc, f2, hf2le, hf2sw, hrun⟩ := hinner
              refine ⟨⟨tapeKindOpt, 1, 0⟩ :: em, by omega, hle2, ?_, f2, by omega, hf2sw, ?_⟩
              · rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (by omega) hle1,
                  ByteArray.extract_add_one hpos, hb1]
                simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindOpt, tapeKindUint,
                  tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                  tapeKindDataVar, tapeKindDataFixed, tapeKindEnum]
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 midPos ks rest <;> rfl
          · have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              unfold vmStep; simp [htid, hOpt, hpos, beq_false_of_ne hb0, beq_false_of_ne hb1]
            rw [show decodeAt (.optional ity) wire pos = none by
              rw [decodeAt]; simp [hpos, beq_false_of_ne hb0, beq_false_of_ne hb1]]
            unfold vmRunFuel; rw [hstep]
      · have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
          unfold vmStep; simp [htid, hOpt, hpos]
        rw [show decodeAt (.optional ity) wire pos = none by rw [decodeAt]; simp [hpos]]
        unfold vmRunFuel; rw [hstep]
    · by_cases hLV : r.nodes[tid].opc = opListVar
      · unfold romNodeWfB at hnode
        simp [hLV, opListVar, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
          opOpt] at hnode
        obtain ⟨halt, habd, _⟩ := hnode.2
        have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
          unfold nodeDepth; rw [romNodeDepth]; simp [htid, hLV, halt, opListVar, opOpt]
        have htyUnfold : ∃ ety, romToResolvedTy? r r.nodes[tid].a.toNat = some ety ∧
            ty = .list ety none := by
          unfold romToResolvedTy? at hty
          simp [htid, hLV, halt, opListVar, opUint, opInt, opBool, opVoid, opStr, opDataVar,
            opFixed, opEnum, opOpt] at hty
          rcases hty with ⟨ety, hety, rfl⟩
          exact ⟨ety, hety, rfl⟩
        obtain ⟨ety, hety, rfl⟩ := htyUnfold
        rw [decodeAt]
        cases hd : decodeUintAt wire pos with
        | none =>
          simp only
          have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
            unfold vmStep; simp [htid, hLV, opListVar, opOpt, hd]
          unfold vmRunFuel; rw [hstep]
        | some p =>
          rcases p with ⟨cnt, ip⟩; simp only
          obtain ⟨hlt, hipLe, hexCnt⟩ := encodeUint_of_decodeUintAt hd
          by_cases hbd : cnt.toNat ≤ wire.size - ip
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (ip, ks, .list r.nodes[tid].a.toNat cnt.toNat :: rest,
                  some ⟨tapeKindListVar, 0, cnt⟩) := by
              unfold vmStep; simp [htid, hLV, opListVar, opOpt, hd, hbd]
            have hWlt := romNode_list_weight_lt B hdep (cnt := cnt.toNat) (by dsimp [B]; omega)
            have hL := vmRunFuel_list_aux (r := r) (wire := wire) (elemTid := r.nodes[tid].a.toNat)
              (ety := ety) (ks := ks) (rest := rest)
              (fun p hp r' f hf => ih _ halt habd hety p hp ks r' f hf)
              cnt.toNat ip fuel' hipLe
              (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                  change stackWeight B r (.list r.nodes[tid].a.toNat cnt.toNat :: rest) ≤ fuel'
                  simp only [stackWeight] at hfuel ⊢; rw [frameWeight] at hfuel; omega)
            cases hdl : decodeListAt ety cnt.toNat wire ip with
            | none =>
              rw [hdl] at hL; simp only
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hL]
            | some q =>
              rcases q with ⟨xs, ep⟩; rw [hdl] at hL; simp only
              obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hL
              refine ⟨⟨tapeKindListVar, 0, cnt⟩ :: em, by omega, hepLe, ?_, f2, by omega,
                hf2sw, ?_⟩
              · rw [ByteArray.extract_eq_extract_append_extract ip (by omega) hle1, hexCnt]
                simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindListVar, tapeKindUint,
                  tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                  tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt]
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 ep ks rest <;> rfl
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              unfold vmStep; simp [htid, hLV, opListVar, opOpt, hd, hbd]
            unfold vmRunFuel; rw [hstep]
      · by_cases hLF : r.nodes[tid].opc = opListFixed
        · unfold romNodeWfB at hnode
          simp [hLF, opListFixed, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
            opEnum, opOpt, opListVar] at hnode
          obtain ⟨halt, habd, _⟩ := hnode.2
          have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
            unfold nodeDepth; rw [romNodeDepth]
            simp [htid, hLF, halt, opListFixed, opOpt, opListVar]
          have htyUnfold : ∃ ety, romToResolvedTy? r r.nodes[tid].a.toNat = some ety ∧
              ty = .list ety (some r.nodes[tid].b) := by
            unfold romToResolvedTy? at hty
            simp [htid, hLF, halt, opListFixed, opUint, opInt, opBool, opVoid, opStr,
              opDataVar, opFixed, opEnum, opOpt, opListVar] at hty
            rcases hty with ⟨ety, hety, rfl⟩
            exact ⟨ety, hety, rfl⟩
          obtain ⟨ety, hety, rfl⟩ := htyUnfold
          rw [decodeAt]
          by_cases hbd : r.nodes[tid].b.toNat ≤ wire.size - pos
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) =
                some (pos, ks, .list r.nodes[tid].a.toNat r.nodes[tid].b.toNat :: rest,
                  some ⟨tapeKindListFixed, 0, r.nodes[tid].b⟩) := by
              unfold vmStep; simp [htid, hLF, opListFixed, opOpt, opListVar, hbd]
            have hWlt := romNode_list_weight_lt B hdep (cnt := r.nodes[tid].b.toNat)
              (by dsimp [B]; omega)
            have hL := vmRunFuel_list_aux (r := r) (wire := wire) (elemTid := r.nodes[tid].a.toNat)
              (ety := ety) (ks := ks) (rest := rest)
              (fun p hp r' f hf => ih _ halt habd hety p hp ks r' f hf)
              r.nodes[tid].b.toNat pos fuel' hposLe
              (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                  change stackWeight B r (.list r.nodes[tid].a.toNat
                    r.nodes[tid].b.toNat :: rest) ≤ fuel'
                  simp only [stackWeight] at hfuel ⊢; rw [frameWeight] at hfuel; omega)
            cases hdl : decodeListAt ety r.nodes[tid].b.toNat wire pos with
            | none =>
              rw [hdl] at hL; simp only
              rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hL]
            | some q =>
              rcases q with ⟨xs, ep⟩; rw [hdl] at hL; simp only
              obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hL
              refine ⟨⟨tapeKindListFixed, 0, r.nodes[tid].b⟩ :: em, hle1, hepLe, ?_, f2,
                by omega, hf2sw, ?_⟩
              · simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindListFixed, tapeKindUint,
                  tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                  tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt, tapeKindListVar]
              · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                cases vmRunFuel r wire f2 ep ks rest <;> rfl
          · simp only [hbd, ↓reduceIte]
            have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
              unfold vmStep; simp [htid, hLF, opListFixed, opOpt, opListVar, hbd]
            unfold vmRunFuel; rw [hstep]
        · by_cases hMap : r.nodes[tid].opc = opMap
          · exact vmRunFuel_val_map_case hwf hw64 htid hty hMap pos ks rest fuel' hfuel ih
          · by_cases hUni : r.nodes[tid].opc = opUnion
            · unfold romNodeWfB at hnode
              simp [hUni, opUnion, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
                opEnum, opOpt, opListVar, opListFixed, opMap] at hnode
              obtain ⟨hcnt1, hbd, harms, hmono⟩ := unionArmsSliceB_props hnode.2
              have htyUnfold : ∃ arms,
                  collectUnionArms r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 = some arms ∧
                  ty = .union arms := by
                unfold romToResolvedTy? at hty
                simp [htid, hUni, opUnion, opUint, opInt, opBool, opVoid, opStr, opDataVar,
                  opFixed, opEnum, opOpt, opListVar, opListFixed, opMap] at hty
                rcases hty with ⟨arms, hcoll, rfl⟩
                exact ⟨arms, hcoll, rfl⟩
              obtain ⟨arms, hcoll, rfl⟩ := htyUnfold
              have hdep : nodeDepth r tid =
                  1 + maxUnionDepth r.nodes r.tags r.fields tid
                    r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
                unfold nodeDepth; rw [romNodeDepth]
                simp [htid, hUni, opUnion, opOpt, opListVar, opListFixed, opMap]
              rw [decodeAt]
              cases hd : decodeUintAt wire pos with
              | none =>
                simp only
                have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                  unfold vmStep
                  simp [htid, hUni, opUnion, opOpt, opListVar, opListFixed, opMap, hd]
                unfold vmRunFuel; rw [hstep]
              | some p =>
                rcases p with ⟨tag, ap⟩; simp only
                obtain ⟨hlt, hapLe, hexTag⟩ := encodeUint_of_decodeUintAt hd
                obtain ⟨hHit, hMiss⟩ := romUnion_decodeArms_iff hbd hmono hcoll wire ap
                have hfindEq : romUnionFindTag? r r.nodes[tid] tag =
                    romUnionSearch r.tags r.nodes[tid].a.toNat tag 0 r.nodes[tid].b.toNat := by
                  simp [romUnionFindTag?, hUni]
                cases hs : romUnionSearch r.tags r.nodes[tid].a.toNat tag 0
                    r.nodes[tid].b.toNat with
                | none =>
                  rw [hMiss hs]; simp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                    unfold vmStep
                    simp [htid, hUni, opUnion, opOpt, opListVar, opListFixed, opMap,
                      hd, hfindEq, hs]
                  unfold vmRunFuel; rw [hstep]
                | some armTid =>
                  obtain ⟨idx, _, hidxlt, _, hbd2, _, harmEq⟩ :=
                    (romUnionSearch_eq_some_iff hbd hmono 0 r.nodes[tid].b.toNat armTid
                      (Nat.zero_le _) (Nat.le_refl _)).mp hs
                  have harmLt : armTid < tid := by rw [← harmEq]; exact (harms idx hidxlt hbd2).2
                  have harmBd : armTid < r.nodes.size := by omega
                  have harmDep : nodeDepth r armTid < nodeDepth r tid := by
                    rw [hdep]
                    have hge := maxUnionDepth_ge (nodes := r.nodes) (tags := r.tags)
                      (fields := r.fields) (tid := tid) (off := r.nodes[tid].a.toNat)
                      r.nodes[tid].b.toNat idx hidxlt hbd2 (by rw [harmEq]; exact harmLt)
                    simp only [nodeDepth, ← harmEq] at hge ⊢; omega
                  have hWlt := depthWeight_lt_of_lt B harmDep
                  obtain ⟨aty, haty, hdecArm⟩ := hHit armTid hs
                  rw [hdecArm]
                  have hstep : vmStep r wire pos ks (.val tid :: rest) =
                      some (ap, ks, .val armTid :: rest,
                        some ⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩) := by
                    unfold vmStep
                    simp [htid, hUni, opUnion, opOpt, opListVar, opListFixed, opMap,
                      hd, hfindEq, hs]
                  have hA := ih armTid harmLt harmBd haty ap hapLe ks rest fuel'
                    (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                        change stackWeight B r (.val armTid :: rest) ≤ fuel'
                        rw [hSW] at hfuel; simp only [stackWeight, frameWeight]; omega)
                  cases hda : decodeAt aty wire ap with
                  | none =>
                    rw [hda] at hA; simp only [Option.map_none]
                    rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hA]
                  | some q =>
                    rcases q with ⟨pay, ep⟩; rw [hda] at hA; simp only [Option.map_some]
                    obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hA
                    refine ⟨⟨tapeKindUnion, UInt64.ofNat armTid, tag⟩ :: em, by omega, hepLe,
                      ?_, f2, by omega, hf2sw, ?_⟩
                    · rw [ByteArray.extract_eq_extract_append_extract ap (by omega) hle1, hexTag]
                      simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindUnion, tapeKindUint,
                        tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                        tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt,
                        tapeKindListVar, tapeKindListFixed, tapeKindMap]
                    · rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hrun]
                      cases vmRunFuel r wire f2 ep ks rest <;> rfl
            · by_cases hStr : r.nodes[tid].opc = opStruct
              · unfold romNodeWfB at hnode
                simp [hStr, opStruct, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
                  opEnum, opOpt, opListVar, opListFixed, opMap, opUnion] at hnode
                obtain ⟨hcnt1, hbd, hfs⟩ := structFieldsSliceB_props hnode.2
                have htyUnfold : ∃ fs,
                    collectStructFields r tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat 0 =
                      some fs ∧ ty = .struct fs := by
                  unfold romToResolvedTy? at hty
                  simp [htid, hStr, opStruct, opUint, opInt, opBool, opVoid, opStr, opDataVar,
                    opFixed, opEnum, opOpt, opListVar, opListFixed, opMap, opUnion] at hty
                  rcases hty with ⟨fs, hcoll, rfl⟩
                  exact ⟨fs, hcoll, rfl⟩
                obtain ⟨fs, hcoll, rfl⟩ := htyUnfold
                have hdep : nodeDepth r tid =
                    1 + maxStructDepth r.nodes r.tags r.fields tid
                      r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
                  unfold nodeDepth; rw [romNodeDepth]
                  simp [htid, hStr, opStruct, opOpt, opListVar, opListFixed, opMap, opUnion]
                have hstep : vmStep r wire pos ks (.val tid :: rest) =
                    some (pos, ks, .struct_ tid r.nodes[tid].a.toNat r.nodes[tid].b.toNat :: rest,
                      some ⟨tapeKindStruct, 0, r.nodes[tid].b⟩) := by
                  unfold vmStep
                  simp [htid, hStr, opStruct, opOpt, opListVar, opListFixed, opMap, opUnion]
                have hWlt := romNode_struct_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                  (cnt := r.nodes[tid].b.toNat) (by rw [hdep]; omega) (by dsimp [B]; omega)
                have hS := vmRunFuel_struct_aux htid hdep hbd hfs
                  (fun m hm hmbd _ hty' p hp r' f hf => ih m hm hmbd hty' p hp ks r' f hf)
                  r.nodes[tid].b.toNat 0 fs pos fuel' (by omega) hposLe hcoll
                  (by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                      change stackWeight B r
                        (.struct_ tid (r.nodes[tid].a.toNat + 0) r.nodes[tid].b.toNat :: rest) ≤
                        fuel'
                      simp only [Nat.add_zero, stackWeight] at hfuel ⊢; rw [frameWeight] at hfuel
                      omega)
                simp only [Nat.add_zero] at hS
                rw [decodeAt]
                cases hds : decodeStructFields fs wire pos with
                | none =>
                  rw [hds] at hS; simp only
                  rw [vmRunFuel_step_continue (List.cons_ne_nil _ _) hstep, hS]
                | some q =>
                  rcases q with ⟨vs, ep⟩; rw [hds] at hS; simp only
                  obtain ⟨em, hle1, hepLe, henc, f2, hf2le, hf2sw, hrun⟩ := hS
                  refine ⟨⟨tapeKindStruct, 0, r.nodes[tid].b⟩ :: em, hle1, hepLe, ?_, f2,
                    by omega, hf2sw, ?_⟩
                  · simp [encodeTapeNodes, encodeTapeNode, henc, tapeKindStruct, tapeKindUint,
                      tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid, tapeKindStr,
                      tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt,
                      tapeKindListVar, tapeKindListFixed, tapeKindMap, tapeKindUnion]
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
                  rw [hlNone hlv]; simp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) = none := by
                    unfold vmStep
                    simp [htid, beq_false_of_ne hOpt, beq_false_of_ne hLV,
                      beq_false_of_ne hLF, beq_false_of_ne hMap, beq_false_of_ne hUni,
                      beq_false_of_ne hStr, hlv]
                  unfold vmRunFuel; rw [hstep]
                | some pl =>
                  rcases pl with ⟨ep, tn⟩
                  obtain ⟨hle, hepLe, henc, v, hdec⟩ := hlSome ep tn hlv
                  rw [hdec]; simp only
                  have hstep : vmStep r wire pos ks (.val tid :: rest) =
                      some (ep, ks, rest, some tn) := by
                    unfold vmStep
                    simp [htid, beq_false_of_ne hOpt, beq_false_of_ne hLV,
                      beq_false_of_ne hLF, beq_false_of_ne hMap, beq_false_of_ne hUni,
                      beq_false_of_ne hStr, hlv]
                  refine ⟨[tn], hle, hepLe, by simp [encodeTapeNodes, henc], fuel', by omega,
                    by change stackWeight B r (.val tid :: rest) ≤ _ at hfuel
                       change stackWeight B r rest ≤ fuel'
                       rw [hSW] at hfuel; omega, ?_⟩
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
  unfold vmRunAt
  cases hd : decodeAt ty wire pos with
  | none =>
    rw [hd] at href
    exact ⟨fun _ _ h => (by rw [href] at h; cases h), ⟨fun _ => rfl, fun _ => href⟩⟩
  | some p =>
    rcases p with ⟨v, ep⟩; rw [hd] at href
    obtain ⟨em, hle, hepLe, henc, f2, _, _, hrun⟩ := href
    have hvm : vmRunFuel r wire (stackWeight (wire.size + r.fields.size + 2) r [.val tid] + 1)
        pos [] [.val tid] = some (ep, em) := by
      rw [hrun]; cases f2 <;> simp [vmRunFuel]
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
  unfold vmRunExact decodeExact
  cases hvm : vmRunAt r wire tid 0 with
  | none =>
    rw [hNone.mp hvm]; exact ⟨fun _ h => (by cases h), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | some p =>
    rcases p with ⟨ep, tape⟩
    obtain ⟨_, hepLe, henc, v, hd, _⟩ := hSome ep tape hvm
    rw [hd]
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
    intro hv; subst hv; simp [ResolvedTy.isVoidB] at hvoid; exact hnv hvoid
  have hmpos : 1 ≤ ty.minWireBytes := minWireBytes_pos_of_ne_void tyWf hneVoid
  have hmle : ty.minWireBytes ≤ (encode ty v).size := minWireBytes_le_encode ty v tyWf hwt
  rw [← hex, ByteArray.size_extract] at hmle
  omega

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
  | nil => simp [vmStep] at hstep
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
      unfold vmStep at hstep
      simp only [htid, ↓reduceDIte] at hstep
      by_cases hOpt : r.nodes[tid].opc = opOpt
      · unfold romNodeWfB at hnode
        simp [hOpt, opOpt, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
          opEnum] at hnode
        obtain ⟨halt, habd, _⟩ := hnode.2
        have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
          unfold nodeDepth; rw [romNodeDepth]; simp [htid, hOpt, halt, opOpt]
        simp only [hOpt, beq_self_eq_true, ↓reduceIte] at hstep
        by_cases hpos : pos < wire.size
        · simp only [hpos, ↓reduceDIte] at hstep
          by_cases hb0 : wire[pos] = 0
          · simp only [beq_iff_eq.mpr hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, _⟩
            refine ⟨⟨hpos, by omega, fun d hd => by have := hksBd d hd; omega,
              htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, ?_⟩
            change stackWeight B r rest < stackWeight B r (.val tid :: rest)
            simp only [stackWeight, frameWeight]; omega
          · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hb1 : wire[pos] = 1
            · simp only [beq_iff_eq.mpr hb1, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hWlt := depthWeight_lt_of_lt B
                (show nodeDepth r r.nodes[tid].a.toNat < nodeDepth r tid by omega)
              refine ⟨⟨hpos, by omega, fun d hd => by have := hksBd d hd; omega,
                hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound]; omega), hkeysOk, ?_⟩, ?_⟩
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | hgr
                · exact ⟨habd, by simp [frameDepthBound] at hfDepLe ⊢; omega⟩
                · exact hrestWf g hgr
              · change stackWeight B r (.val r.nodes[tid].a.toNat :: rest) <
                  stackWeight B r (.val tid :: rest)
                simp only [stackWeight, frameWeight]; omega
            · simp [beq_false_of_ne hb1] at hstep
        · simp [hpos] at hstep
      · simp only [beq_false_of_ne hOpt, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hLV : r.nodes[tid].opc = opListVar
        · unfold romNodeWfB at hnode
          simp [hLV, opListVar, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
            opOpt] at hnode
          obtain ⟨halt, habd, hnv⟩ := hnode.2
          have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
            unfold nodeDepth; rw [romNodeDepth]; simp [htid, hLV, halt, opListVar, opOpt]
          simp only [hLV, beq_self_eq_true, ↓reduceIte] at hstep
          cases hd : decodeUintAt wire pos with
          | none => simp [hd] at hstep
          | some p =>
            rcases p with ⟨cnt, ip⟩; simp only [hd] at hstep
            obtain ⟨hlt, hipLe, _⟩ := encodeUint_of_decodeUintAt hd
            by_cases hbd : cnt.toNat ≤ wire.size - ip
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hWlt := romNode_list_weight_lt B hdep (cnt := cnt.toNat) (by dsimp [B]; omega)
              refine ⟨⟨hipLe, by omega, fun d hd => by have := hksBd d hd; omega,
                hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound, hdep]; omega), hkeysOk,
                ?_⟩, ?_⟩
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | hgr
                · exact ⟨⟨habd, hnv, by omega⟩, by simp [frameDepthBound, hdep] at hfDepLe ⊢; omega⟩
                · exact hrestWf g hgr
              · change frameWeight B r _ + stackWeight B r rest <
                  depthWeight B (nodeDepth r tid) + stackWeight B r rest
                omega
            · simp [hbd] at hstep
        · simp only [beq_false_of_ne hLV, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hLF : r.nodes[tid].opc = opListFixed
          · unfold romNodeWfB at hnode
            simp [hLF, opListFixed, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
              opEnum, opOpt, opListVar] at hnode
            obtain ⟨halt, habd, hnv⟩ := hnode.2
            have hdep : nodeDepth r tid = 1 + nodeDepth r r.nodes[tid].a.toNat := by
              unfold nodeDepth; rw [romNodeDepth]
              simp [htid, hLF, halt, opListFixed, opOpt, opListVar]
            simp only [hLF, beq_self_eq_true, ↓reduceIte] at hstep
            by_cases hbd : r.nodes[tid].b.toNat ≤ wire.size - pos
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, _⟩
              have hWlt := romNode_list_weight_lt B hdep (cnt := r.nodes[tid].b.toNat)
                (by dsimp [B]; omega)
              refine ⟨⟨hposLe, hksLen, hksBd,
                hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound, hdep]; omega), hkeysOk,
                ?_⟩, ?_⟩
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | hgr
                · exact ⟨⟨habd, hnv, by omega⟩, by simp [frameDepthBound, hdep] at hfDepLe ⊢; omega⟩
                · exact hrestWf g hgr
              · change frameWeight B r _ + stackWeight B r rest <
                  depthWeight B (nodeDepth r tid) + stackWeight B r rest
                omega
            · simp [hbd] at hstep
          · simp only [beq_false_of_ne hLF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hMap : r.nodes[tid].opc = opMap
            · unfold romNodeWfB at hnode
              simp [hMap, opMap, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
                opOpt, opListVar, opListFixed] at hnode
              obtain ⟨hfbd, hklt, hvlt, ⟨hkbd, _⟩, ⟨hvbd, _⟩⟩ := hnode.2
              have hbd1 : r.nodes[tid].a.toNat + 1 < r.fields.size := by omega
              have hdep : nodeDepth r tid =
                  1 + max (nodeDepth r (r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat)
                          (nodeDepth r (r.fields[r.nodes[tid].a.toNat + 1]'hbd1).toNat) := by
                unfold nodeDepth; rw [romNodeDepth]
                simp [htid, hMap, hbd1, hklt, hvlt, opMap, opOpt, opListVar, opListFixed]
              simp only [hMap, beq_self_eq_true, ↓reduceIte] at hstep
              cases hd : decodeUintAt wire pos with
              | none => simp [hd] at hstep
              | some p =>
                rcases p with ⟨cnt, ip⟩; simp only [hd] at hstep
                obtain ⟨hlt, hipLe, _⟩ := encodeUint_of_decodeUintAt hd
                by_cases hbd : cnt.toNat ≤ wire.size - ip
                · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, _⟩
                  have hWlt := romNode_map_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                    (cnt := cnt.toNat) (kbase := ks.length) (by rw [hdep]; omega)
                    (by dsimp [B]; omega)
                  refine ⟨⟨hipLe, by omega, fun d hd => by have := hksBd d hd; omega,
                    hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound]),
                    ⟨Nat.le_refl _, hkeysOk⟩, ?_⟩, ?_⟩
                  · intro g hg
                    rcases List.mem_cons.mp hg with rfl | hgr
                    · exact ⟨⟨htid, hMap, rfl, hfbd, by omega⟩,
                        by simpa [frameDepthBound] using hfDepLe⟩
                    · exact hrestWf g hgr
                  · change frameWeight B r _ + stackWeight B r rest <
                      depthWeight B (nodeDepth r tid) + stackWeight B r rest
                    omega
                · simp [hbd] at hstep
            · simp only [beq_false_of_ne hMap, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases hUni : r.nodes[tid].opc = opUnion
              · unfold romNodeWfB at hnode
                simp [hUni, opUnion, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
                  opEnum, opOpt, opListVar, opListFixed, opMap] at hnode
                obtain ⟨_, hbd, harms, hmono⟩ := unionArmsSliceB_props hnode.2
                have hdep : nodeDepth r tid =
                    1 + maxUnionDepth r.nodes r.tags r.fields tid
                      r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
                  unfold nodeDepth; rw [romNodeDepth]
                  simp [htid, hUni, opUnion, opOpt, opListVar, opListFixed, opMap]
                simp only [hUni, beq_self_eq_true, ↓reduceIte] at hstep
                cases hd : decodeUintAt wire pos with
                | none => simp [hd] at hstep
                | some p =>
                  rcases p with ⟨tag, ap⟩; simp only [hd] at hstep
                  obtain ⟨hlt, hapLe, _⟩ := encodeUint_of_decodeUintAt hd
                  cases hf : romUnionFindTag? r r.nodes[tid] tag with
                  | none => simp [hf] at hstep
                  | some armTid =>
                    simp only [hf, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl, _⟩
                    simp only [romUnionFindTag?, hUni, beq_self_eq_true, ↓reduceIte] at hf
                    obtain ⟨idx, _, hidxlt, _, hbd2, _, harmEq⟩ :=
                      (romUnionSearch_eq_some_iff hbd hmono 0 r.nodes[tid].b.toNat armTid
                        (Nat.zero_le _) (Nat.le_refl _)).mp hf
                    have harmLt : armTid < tid := by rw [← harmEq]; exact (harms idx hidxlt hbd2).2
                    have harmBd : armTid < r.nodes.size := by omega
                    have harmDep : nodeDepth r armTid < nodeDepth r tid := by
                      rw [hdep]
                      have hge := maxUnionDepth_ge (nodes := r.nodes) (tags := r.tags)
                        (fields := r.fields) (tid := tid) (off := r.nodes[tid].a.toNat)
                        r.nodes[tid].b.toNat idx hidxlt hbd2 (by rw [harmEq]; exact harmLt)
                      simp only [nodeDepth, ← harmEq] at hge ⊢; omega
                    have hWlt := depthWeight_lt_of_lt B harmDep
                    refine ⟨⟨hapLe, by omega, fun d hd => by have := hksBd d hd; omega,
                      hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound]; omega), hkeysOk,
                      ?_⟩, ?_⟩
                    · intro g hg
                      rcases List.mem_cons.mp hg with rfl | hgr
                      · exact ⟨harmBd, by simp [frameDepthBound] at hfDepLe ⊢; omega⟩
                      · exact hrestWf g hgr
                    · change stackWeight B r (.val armTid :: rest) <
                        stackWeight B r (.val tid :: rest)
                      simp only [stackWeight, frameWeight]; omega
              · simp only [beq_false_of_ne hUni, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hStr : r.nodes[tid].opc = opStruct
                · unfold romNodeWfB at hnode
                  simp [hStr, opStruct, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
                    opEnum, opOpt, opListVar, opListFixed, opMap, opUnion] at hnode
                  obtain ⟨_, hbd, _⟩ := structFieldsSliceB_props hnode.2
                  have hdep : nodeDepth r tid =
                      1 + maxStructDepth r.nodes r.tags r.fields tid
                        r.nodes[tid].a.toNat r.nodes[tid].b.toNat := by
                    unfold nodeDepth; rw [romNodeDepth]
                    simp [htid, hStr, opStruct, opOpt, opListVar, opListFixed, opMap, opUnion]
                  simp only [hStr, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, _⟩
                  have hWlt := romNode_struct_weight_lt B (tid := tid) (off := r.nodes[tid].a.toNat)
                    (cnt := r.nodes[tid].b.toNat) (by rw [hdep]; omega) (by dsimp [B]; omega)
                  refine ⟨⟨hposLe, hksLen, hksBd,
                    hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound]), hkeysOk, ?_⟩, ?_⟩
                  · intro g hg
                    rcases List.mem_cons.mp hg with rfl | hgr
                    · exact ⟨⟨htid, hStr, Nat.le_refl _, rfl, hbd⟩,
                        by simpa [frameDepthBound] using hfDepLe⟩
                    · exact hrestWf g hgr
                  · change frameWeight B r _ + stackWeight B r rest <
                      depthWeight B (nodeDepth r tid) + stackWeight B r rest
                    omega
                · simp only [beq_false_of_ne hStr, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hleaf : r.nodes[tid].opc ≠ opOpt ∧ r.nodes[tid].opc ≠ opListVar ∧
                      r.nodes[tid].opc ≠ opListFixed ∧ r.nodes[tid].opc ≠ opMap ∧
                      r.nodes[tid].opc ≠ opUnion ∧ r.nodes[tid].opc ≠ opStruct :=
                    ⟨hOpt, hLV, hLF, hMap, hUni, hStr⟩
                  cases hlv : vmEvalLeaf r r.nodes[tid] wire pos with
                  | none => simp [hlv] at hstep
                  | some pl =>
                    rcases pl with ⟨ep, tn⟩
                    simp only [hlv, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl, _⟩
                    obtain ⟨hle, hepLe, _⟩ := vmEvalLeaf_pos_le hwf htid hw64 hleaf hlv
                    refine ⟨⟨hepLe, by omega, fun d hd => by have := hksBd d hd; omega,
                      htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, ?_⟩
                    change stackWeight B r rest < stackWeight B r (.val tid :: rest)
                    simp only [stackWeight, frameWeight]; omega
    | list elemTid rem =>
      obtain ⟨hebd, hnv, hremLe⟩ := hfWf
      cases rem with
      | zero =>
        simp only [vmStep, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        refine ⟨⟨hposLe, hksLen, hksBd, htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, ?_⟩
        simp only [stackWeight, frameWeight]; omega
      | succ k =>
        simp only [vmStep, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        refine ⟨⟨hposLe, hksLen, hksBd,
          ⟨by simp [frameDepthBound], hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound])⟩,
          hkeysOk, ?_⟩, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg1
          · exact ⟨hebd, by simp [frameDepthBound] at hfDepLe ⊢; omega⟩
          · rcases List.mem_cons.mp hg1 with rfl | hgr
            · exact ⟨⟨hebd, hnv, by omega⟩, hfDepLe⟩
            · exact hrestWf g hgr
        · simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega
    | struct_ stid foff rem =>
      obtain ⟨hst, hStr, hfoGe, hsum, hbd⟩ := hfWf
      have hnode := romWf_node hwf hst
      unfold romNodeWfB at hnode
      simp [hStr, opStruct, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
        opOpt, opListVar, opListFixed, opMap, opUnion] at hnode
      obtain ⟨_, hbdS, hfs⟩ := structFieldsSliceB_props hnode.2
      have hdep : nodeDepth r stid =
          1 + maxStructDepth r.nodes r.tags r.fields stid
            r.nodes[stid].a.toNat r.nodes[stid].b.toNat := by
        unfold nodeDepth; rw [romNodeDepth]
        simp [hst, hStr, opStruct, opOpt, opListVar, opListFixed, opMap, opUnion]
      cases rem with
      | zero =>
        simp only [vmStep, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        refine ⟨⟨hposLe, hksLen, hksBd, htailDepth _ _ hdepOk, hkeysOk, hrestWf⟩, ?_⟩
        simp only [stackWeight, frameWeight]; omega
      | succ k =>
        have hfidx : foff < r.fields.size := by omega
        simp only [vmStep, hfidx, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, _⟩
        have hjlt : foff - r.nodes[stid].a.toNat < r.nodes[stid].b.toNat := by omega
        have hjEq : r.nodes[stid].a.toNat + (foff - r.nodes[stid].a.toNat) = foff := by omega
        obtain ⟨flt, fbd, _⟩ := hfs (foff - r.nodes[stid].a.toNat) hjlt (by omega)
        have hfbd' : (r.fields[foff]'hfidx).toNat < r.nodes.size := by simpa [hjEq] using fbd
        have hfdep : nodeDepth r (r.fields[foff]'hfidx).toNat < nodeDepth r stid := by
          rw [hdep]
          have hge := maxStructDepth_ge (nodes := r.nodes) (tags := r.tags) (fields := r.fields)
            (tid := stid) (off := r.nodes[stid].a.toNat) r.nodes[stid].b.toNat
            (foff - r.nodes[stid].a.toNat) hjlt (by omega) flt
          simp only [hjEq, nodeDepth] at hge ⊢; omega
        have hWle := depthWeight_mono B (show nodeDepth r (r.fields[foff]'hfidx).toNat ≤
          nodeDepth r stid - 1 by omega)
        refine ⟨⟨hposLe, hksLen, hksBd,
          ⟨by simp [frameDepthBound]; exact hfdep,
            hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound])⟩,
          hkeysOk, ?_⟩, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg1
          · exact ⟨hfbd', by simp [frameDepthBound] at hfDepLe ⊢; omega⟩
          · rcases List.mem_cons.mp hg1 with rfl | hgr
            · exact ⟨⟨hst, hStr, by omega, by omega, by omega⟩, hfDepLe⟩
            · exact hrestWf g hgr
        · change stackWeight B r _ < stackWeight B r _
          simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega
    | map mtid foff rem kbase =>
      obtain ⟨hmt, hMap, hfoEq, hbd2, hremLe⟩ := hfWf
      rcases hkeysOk with ⟨hkbLe, hkeysRest⟩
      have hnode := romWf_node hwf hmt
      unfold romNodeWfB at hnode
      simp [hMap, opMap, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
        opOpt, opListVar, opListFixed] at hnode
      obtain ⟨_, hklt, hvlt, ⟨hkbd, hkIs⟩, ⟨hvbd, _⟩⟩ := hnode.2
      have hbd1 : foff + 1 < r.fields.size := by omega
      have hdep : nodeDepth r mtid =
          1 + max (nodeDepth r (r.fields[r.nodes[mtid].a.toNat]'(by omega)).toNat)
                  (nodeDepth r (r.fields[r.nodes[mtid].a.toNat + 1]'(by omega)).toNat) := by
        unfold nodeDepth; rw [romNodeDepth]
        simp [hmt, hMap, show r.nodes[mtid].a.toNat + 1 < r.fields.size by omega, hklt, hvlt,
          opMap, opOpt, opListVar, opListFixed]
      cases rem with
      | zero =>
        unfold vmStep at hstep
        by_cases hnd : hasNoDupsB ((ks.drop kbase).map (wireSlice wire)) = true
        · simp only [hnd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, _⟩
          have htakeLen : (ks.take kbase).length = kbase := List.length_take_of_le hkbLe
          refine ⟨⟨hposLe, by omega, fun d hd => hksBd d (List.mem_of_mem_take hd),
            htailDepth _ _ hdepOk, by rw [htakeLen]; exact hkeysRest, hrestWf⟩, ?_⟩
          simp only [stackWeight, frameWeight]; omega
        · have hndf := Bool.eq_false_iff.mpr hnd
          simp only [hndf, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      | succ k =>
        have hkbd' : (r.fields[foff]'(by omega)).toNat < r.nodes.size := by simpa [hfoEq] using hkbd
        have hvbd' : (r.fields[foff + 1]'hbd1).toNat < r.nodes.size := by simpa [hfoEq] using hvbd
        have hkLeaf : r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opOpt ∧
            r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opListVar ∧
            r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opListFixed ∧
            r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opMap ∧
            r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opUnion ∧
            r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opStruct := by
          have hkIs' : nodeIsKeyB r.nodes[(r.fields[foff]'(by omega)).toNat] = true := by
            simpa [hfoEq] using hkIs
          unfold nodeIsKeyB at hkIs'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs'
          rcases hkIs' with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
        have hkNv : r.nodes[(r.fields[foff]'(by omega)).toNat].opc ≠ opVoid := by
          have hkIs' : nodeIsKeyB r.nodes[(r.fields[foff]'(by omega)).toNat] = true := by
            simpa [hfoEq] using hkIs
          unfold nodeIsKeyB at hkIs'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkIs'
          rcases hkIs' with (((((he | he) | he) | he) | he) | ⟨⟨he, _⟩, _⟩) <;> rw [he] <;> decide
        unfold vmStep at hstep
        simp only [hbd1, hkbd', ↓reduceDIte] at hstep
        cases hlv : vmEvalLeaf r r.nodes[(r.fields[foff]'(by omega)).toNat] wire pos with
        | none => simp [hlv] at hstep
        | some pk =>
          rcases pk with ⟨kend, ktn⟩
          simp only [hlv, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, _⟩
          obtain ⟨hle, hkeLe, hltPos⟩ := vmEvalLeaf_pos_le hwf hkbd' hw64 hkLeaf hlv
          have hposLt : pos < kend := hltPos hkNv
          have hvdep : nodeDepth r (r.fields[foff + 1]'hbd1).toNat < nodeDepth r mtid := by
            rw [hdep]; simp only [hfoEq]; omega
          have hWle := depthWeight_mono B
            (show nodeDepth r (r.fields[foff + 1]'hbd1).toNat ≤ nodeDepth r mtid - 1 by omega)
          refine ⟨⟨hkeLe, by simp; omega, ?_,
            ⟨by simp [frameDepthBound]; exact hvdep,
              hreplaceDepth _ _ _ hdepOk (by simp [frameDepthBound])⟩,
            ⟨by simp; omega, hkeysRest⟩, ?_⟩, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with hdk | hds
            · have := hksBd d hdk; omega
            · simp only [List.mem_singleton] at hds; subst hds; omega
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg1
            · exact ⟨hvbd', by simp [frameDepthBound] at hfDepLe ⊢; omega⟩
            · rcases List.mem_cons.mp hg1 with rfl | hgr
              · exact ⟨⟨hmt, hMap, hfoEq, hbd2, by omega⟩, hfDepLe⟩
              · exact hrestWf g hgr
          · change stackWeight B r _ < stackWeight B r _
            simp only [stackWeight, frameWeight, Nat.add_mul, Nat.one_mul]; omega

end LeanQbe.T.Frontend.Bare.Vm

end
