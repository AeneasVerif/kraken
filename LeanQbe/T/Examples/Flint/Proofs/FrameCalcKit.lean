/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.MonoPool
public import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.Ca
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.CaCert
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FLINT / BigNum FrameCalc Automation Kit (`Flint/Proofs/FrameCalcKit.lean`)

Domain-specific registration and monotonicity kit connecting `Std.BigNum`, `Mag`, `Arf`, `Arb`,
`Acb`, `FmpzPoly`, `FmpqPoly`, `Qqbar`, `Ca`, and `CaCert` to the generic `FrameCalcExt` tactics
(`fcall!`, `fcall_nz`, `pool_mono`, `pool_mono_heap`, `fbranch`, `bv_norm`, `fwhile_vars`,
`fjoin_vars`, `fjoin_fwd`, `fjoin_elif`, `fjoin_bool`, `Pair64At`, `bundle_frame`):
* `MonoState` instances for `PoolState`, `ArenaState`, and `CaCtxRef`.
* Monotonicity theorems & `MonoHeap` instances for `BigInt.Denotes`, `BigIntListDenotes`,
  `BigRat.{At,AtRat}`, `ArfWord.Wf`, `ArfAt`, `ArbAt`, `AcbAt`, `FmpzPolyAt`, `FmpqPolyAt`,
  `QqbarAt`, and `QqbarIsoIntervalAt`.
* Registers all `BigNum`/`Flint` spatial predicates as protected heads in `C0Stepper` and heavy
  heads in `C0Grind`, and wires all monotone relations/predicates into `MonoPool`'s BFS closer.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. `MonoState` & Monotonicity Theorems (`<= std3`) -/

public section

theorem caCtxExtends_refl (c : CaCtxRef) : caCtxExtends c c :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem caCtxExtends_trans {a b c : CaCtxRef}
    (h1 : caCtxExtends a b) (h2 : caCtxExtends b c) : caCtxExtends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

instance : MonoState PoolState where
  Extends := PoolState.Extends
  refl := PoolState.Extends.refl
  trans := PoolState.Extends.trans

instance : MonoState ArenaState where
  Extends := ArenaState.Extends
  refl := ArenaState.Extends.refl
  trans := ArenaState.Extends.trans

instance : MonoState CaCtxRef where
  Extends := caCtxExtends
  refl := caCtxExtends_refl
  trans := caCtxExtends_trans

theorem PoolState.Extends.limbs_len {st st' : PoolState} (h : st.Extends st') :
    st'.limbs.length = st.limbs.length := h.2.2.1

theorem PoolState.Extends.scratch_len {st st' : PoolState} (h : st.Extends st') :
    st'.scratch.length = st.scratch.length := h.2.2.2.1

theorem ArenaState.Extends.bufPtr_eq {a b : ArenaState} (h : a.Extends b) :
    b.bufPtr = a.bufPtr := h.1

theorem ArenaState.Extends.cap_eq {a b : ArenaState} (h : a.Extends b) :
    b.cap = a.cap := h.2.1

theorem BigRat.AtRat.mono {st st' : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hExt : st.Extends st') (h : BigRat.AtRat st p q m) :
    BigRat.AtRat st' p q m :=
  BigRat.At.mono hExt h

theorem ArfWord.Wf.mono {st st' : PoolState} {mant exp spec : BitVec 64} {v : ArfVal}
    (hExt : st.Extends st') (h : ArfWord.Wf st mant exp spec v) :
    ArfWord.Wf st' mant exp spec v := by
  cases v with
  | finite q =>
    obtain ⟨hs, z, hden, hz0, hlo, hhi, hq⟩ := h
    exact ⟨hs, z, BigInt.Denotes.mono hExt hden, hz0, hlo, hhi, hq⟩
  | posInf => exact h
  | negInf => exact h
  | nan => exact h

theorem ArfAt.mono {st st' : PoolState} {p : BitVec 64} {v : ArfVal} {m : Mem 64}
    (hExt : st.Extends st') (h : ArfAt st p v m) : ArfAt st' p v m := by
  obtain ⟨mant, exp, spec, hwf, hcells⟩ := h
  exact ⟨mant, exp, spec, ArfWord.Wf.mono hExt hwf, hcells⟩

theorem ArbAt.mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (h : ArbAt st p v m) : ArbAt st' p v m := by
  obtain ⟨mv, rv, hrel, hsep⟩ := h
  exact ⟨mv, rv, hrel, sep_mono (fun _ ha => ArfAt.mono hExt ha) hsep⟩

private theorem sep_mono2 {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 : (P' ⋆ Q) m := sep_mono hp h
  rw [sep_comm] at h1 ⊢
  exact sep_mono hq h1

theorem AcbAt.mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (h : AcbAt st p v m) : AcbAt st' p v m :=
  sep_mono2 (fun _ ha => ArbAt.mono hExt ha) (fun _ hb => ArbAt.mono hExt hb) h

theorem QqbarAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hExt : st.Extends st') (h : QqbarAt st p P z m) : QqbarAt st' p P z m := by
  obtain ⟨enc, hne, hev, hcon, hsep⟩ := h
  exact ⟨enc, hne, hev, hcon,
    sep_mono2 (fun _ hp => FmpzPolyAt.mono hExt hp) (fun _ ha => AcbAt.mono hExt ha) hsep⟩

theorem QqbarIsoAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hExt : st.Extends st') (h : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  obtain ⟨enc, hne, hev, hcon, huniq, hsep⟩ := h
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_mono2 (fun _ hp => FmpzPolyAt.mono hExt hp) (fun _ ha => AcbAt.mono hExt ha) hsep⟩

theorem QqbarIsoArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {xs : List (FmpzPoly × CComplex)} {m : Mem 64},
      QqbarIsoArrayAt st p xs m → QqbarIsoArrayAt st' p xs m
  | _, [], _, hm => hm
  | _, (_, _) :: _, _, hm =>
    sep_mono2 (fun _ h1 => QqbarIsoAt.mono hExt h1) (fun _ h2 => QqbarIsoArrayAt.mono hExt h2) hm

theorem QqbarIsoIntervalAt.mono {st st' : PoolState} {p : BitVec 64} {lo hi : Rat} {m : Mem 64}
    (hExt : st.Extends st') (h : QqbarIsoIntervalAt st p lo hi m) :
    QqbarIsoIntervalAt st' p lo hi m :=
  sep_mono2 (fun _ ha => BigRat.AtRat.mono hExt ha) (fun _ hb => BigRat.AtRat.mono hExt hb) h

theorem QqbarIsoIntervalArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {xs : List (Rat × Rat)} {m : Mem 64},
      QqbarIsoIntervalArrayAt st p xs m → QqbarIsoIntervalArrayAt st' p xs m
  | _, [], _, hm => hm
  | _, (_, _) :: _, _, hm =>
    sep_mono2 (fun _ h1 => QqbarIsoIntervalAt.mono hExt h1)
      (fun _ h2 => QqbarIsoIntervalArrayAt.mono hExt h2) hm

theorem WithDom.mono {S : Type _} [MonoState S] {H : S → Mem 64 → Prop} [MonoHeap H]
    {D : BitVec 64 → Prop} {s s' : S} {m : Mem 64}
    (hExt : MonoState.Extends s s') (h : WithDom (H s) D m) :
    WithDom (H s') D m :=
  ⟨MonoHeap.mono hExt h.1, h.2⟩

theorem QqbarUnaryRest.mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {m : Mem 64} (hExt : st.Extends st')
    (h : QqbarUnaryRest st resPtr xPtr Px zx m) : QqbarUnaryRest st' resPtr xPtr Px zx m := by
  unfold QqbarUnaryRest at h ⊢
  by_cases heq : resPtr = xPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact h
  · simp only [heq, ↓reduceIte] at h ⊢; exact QqbarIsoAt.mono hExt h

instance {S : Type _} [MonoState S] (H : S → Mem 64 → Prop) [MonoHeap H]
    (D : BitVec 64 → Prop) : MonoHeap (fun s => WithDom (H s) D) where
  mono hExt h := WithDom.mono hExt h

instance (p : BitVec 64) (q : BigRat) : MonoHeap (fun st : PoolState => BigRat.At st p q) where
  mono hExt h := BigRat.At.mono hExt h

instance (p : BitVec 64) (q : Rat) : MonoHeap (fun st : PoolState => BigRat.AtRat st p q) where
  mono hExt h := BigRat.AtRat.mono hExt h

instance (p : BitVec 64) (v : ArfVal) : MonoHeap (fun st : PoolState => ArfAt st p v) where
  mono hExt h := ArfAt.mono hExt h

instance (p : BitVec 64) (v : ArbVal) : MonoHeap (fun st : PoolState => ArbAt st p v) where
  mono hExt h := ArbAt.mono hExt h

instance (p : BitVec 64) (v : AcbVal) : MonoHeap (fun st : PoolState => AcbAt st p v) where
  mono hExt h := AcbAt.mono hExt h

instance (p : BitVec 64) (P : FmpzPoly) : MonoHeap (fun st : PoolState => FmpzPolyAt st p P) where
  mono hExt h := FmpzPolyAt.mono hExt h

instance (p : BitVec 64) (P : FmpzPoly) (alloc : Nat) :
    MonoHeap (fun st : PoolState => FmpzPolyAtCap st p P alloc) where
  mono hExt h := FmpzPolyAtCap.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpzPoly) :
    MonoHeap (fun st : PoolState => FmpzPolyUnaryRest st resPtr aPtr A) where
  mono hExt h := FmpzPolyUnaryRest.mono hExt h

instance (resPtr aPtr bPtr : BitVec 64) (A B : FmpzPoly) :
    MonoHeap (fun st : PoolState => FmpzPolyBinRest st resPtr aPtr bPtr A B) where
  mono hExt h := FmpzPolyBinRest.mono hExt h

instance (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex) :
    MonoHeap (fun st : PoolState => QqbarUnaryRest st resPtr xPtr Px zx) where
  mono hExt h := QqbarUnaryRest.mono hExt h

instance (p : BitVec 64) (P : FmpqPoly) : MonoHeap (fun st : PoolState => FmpqPolyAt st p P) where
  mono hExt h := FmpqPolyAt.mono hExt h

instance (p : BitVec 64) (M : FmpqMat) : MonoHeap (fun st : PoolState => FmpqMatAt st p M) where
  mono hExt h := FmpqMatAt.mono hExt h

instance (p : BitVec 64) (P : FmpzMpoly) :
    MonoHeap (fun st : PoolState => FmpzMpolyAt st p P) where
  mono hExt h := FmpzMpolyAt.mono hExt h

instance (p : BitVec 64) (P : FmpzPoly) (z : CComplex) :
    MonoHeap (fun st : PoolState => QqbarAt st p P z) where
  mono hExt h := QqbarAt.mono hExt h

instance (p : BitVec 64) (P : FmpzPoly) (z : CComplex) :
    MonoHeap (fun st : PoolState => QqbarIsoAt st p P z) where
  mono hExt h := QqbarIsoAt.mono hExt h

instance (p : BitVec 64) (xs : List (FmpzPoly × CComplex)) :
    MonoHeap (fun st : PoolState => QqbarIsoArrayAt st p xs) where
  mono hExt h := QqbarIsoArrayAt.mono hExt h

instance (p : BitVec 64) (xs : List (Rat × Rat)) :
    MonoHeap (fun st : PoolState => QqbarIsoIntervalArrayAt st p xs) where
  mono hExt h := QqbarIsoIntervalArrayAt.mono hExt h

/-! ## 2. Shared `cmpInt64`, `decodeBiList`, & `MagAt`/`Pair64At` Bridges (`<= std3`) -/

theorem cmpInt64_eq_zero_iff_kit (a b : Int) : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem cmpInt64_lt_zero_iff_kit (a b : Int) : BitVec.slt (cmpInt64 a b) 0#64 = true ↔ a < b := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

theorem cmpInt64_gt_zero_iff_kit (a b : Int) : BitVec.slt 0#64 (cmpInt64 a b) = true ↔ b < a := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

theorem cmpInt64_sle_zero_false_kit {a : Int} (h : BitVec.sle (cmpInt64 a 0) 0#64 = false) :
    0 < a := by
  unfold cmpInt64 at h
  by_cases h1 : a < 0
  · simp [h1] at h
  · by_cases h2 : 0 < a
    · exact h2
    · simp [h1, h2] at h

theorem cmpInt64_slt_zero_false_kit {a : Int} (h : BitVec.slt (cmpInt64 a 0) 0#64 = false) :
    0 ≤ a := by
  unfold cmpInt64 at h
  by_cases h1 : a < 0
  · simp [h1] at h
  · omega

theorem cmpInt64_sge_zero_false_kit {a b : Int} (h : BitVec.sle 0#64 (cmpInt64 a b) = false) :
    a < b := by
  unfold cmpInt64 at h
  by_cases h1 : a < b
  · exact h1
  · by_cases h2 : b < a
    · simp [h1, h2] at h
    · simp [h1, h2] at h

theorem cmpInt64_toInt_lt_zero {a b : Int} (h : (cmpInt64 a b).toInt < 0) : a < b :=
  (cmpInt64_lt_zero_iff_kit a b).mp ((bv_slt_true_iff _ _).mpr h)

theorem cmpInt64_toInt_gt_zero {a b : Int} (h : 0 < (cmpInt64 a b).toInt) : b < a :=
  (cmpInt64_gt_zero_iff_kit a b).mp ((bv_slt_true_iff _ _).mpr h)

theorem cmpInt64_toInt_nonneg {a : Int} (h : 0 ≤ (cmpInt64 a 0).toInt) : 0 ≤ a :=
  cmpInt64_slt_zero_false_kit ((bv_slt_false_iff _ _).mpr h)

theorem decodeBiList_of4 {ws : List (BitVec 64)} {p0 p1 p2 p3 p4 : Nat} {z1 z2 z3 z4 : Int}
    (h1 : decodeBiAt ws p0 = some (z1, p1))
    (h2 : decodeBiAt ws p1 = some (z2, p2))
    (h3 : decodeBiAt ws p2 = some (z3, p3))
    (h4 : decodeBiAt ws p3 = some (z4, p4)) :
    decodeBiList ws p0 4 = some ([z1, z2, z3, z4], p4) := by
  simp only [decodeBiList]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]

theorem magSlot_eq_pair64Slot (p : BitVec 64) : MagSlot p = Pair64Slot p := rfl

theorem magAt_eq_pair64At (p : BitVec 64) (v : Option Rat) :
    MagAt p v =
      Pair64At (fun man exp val => MagWord.Wf man exp ∧ MagWord.val man exp = val) p v := by
  funext m; unfold MagAt Pair64At
  exact propext ⟨fun ⟨a, b, hw, hv, hm⟩ => ⟨a, b, ⟨hw, hv⟩, hm⟩,
    fun ⟨a, b, ⟨hw, hv⟩, hm⟩ => ⟨a, b, hw, hv, hm⟩⟩

theorem magSlot_store_pair_kit {p : BitVec 64} (man exp : BitVec 64)
    (hwf : MagWord.Wf man exp) {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagSlot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p man) i64 (p + 8#64) ∧
    (MagAt p (MagWord.val man exp) ⋆ R)
      (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp) := by
  rw [magSlot_eq_pair64Slot] at hm
  rw [magAt_eq_pair64At]
  exact Pair64Slot.store_pair ⟨hwf, rfl⟩ hm

end

/-! ## 3. `C0Stepper` / `C0Grind` / `MonoPool` Registrations -/

meta section

open Lean

private def isFlintBigNumSpatialHead (n : Name) : Bool :=
  match n with
  | ``BiPool.At | ``BiPool.LimbsAt | ``BigInt.At
  | ``BigRat.At | ``BigRat.AtRat | ``BigRat.Slot
  | ``QDelta.At | ``QDelta.AtRat | ``QDelta.Slot
  | ``MagAt | ``MagSlot | ``Pair64At | ``Pair64Slot
  | ``ArbCtxAt | ``ArfAt | ``ArfSlot | ``ArbAt | ``ArbSlot | ``AcbAt | ``AcbSlot
  | ``MemDom | ``WithDom
  | ``FlintArenaAt | ``FlintPolyCtxAt | ``BigRatArrayAt | ``BigRatSlotsAt
  | ``FmpzPolyHdrSlot | ``FmpzPolyBufAt | ``FmpzPolySlotCap
  | ``FmpzPolyRawAtCap | ``FmpzPolyAtCap
  | ``FmpzPolyRawAt | ``FmpzPolyAt | ``FmpzPolyEmptySlot | ``FmpzPolySlot
  | ``FmpzPolyUnaryRest | ``FmpzPolyUnaryPre | ``FmpzPolyUnaryPost | ``FmpzPolyUnaryFail
  | ``FmpzPolyBinRest | ``FmpzPolyBinPre | ``FmpzPolyBinPost | ``FmpzPolyBinFail
  | ``FmpqPolyRawAt | ``FmpqPolyAt | ``FmpqPolyEmptySlot | ``FmpqPolySlot | ``FmpqPolySlotCap
  | ``FmpqMatAt | ``FmpzMpolyAt | ``FmpzMpolySlotCap
  | ``QqbarAt | ``QqbarSlot | ``QqbarHdrSlot | ``QqbarCtxAt | ``QqbarIsoIntervalAt
  | ``QqbarUnaryRest | ``QqbarUnaryPre | ``QqbarUnaryPost | ``QqbarUnaryFail
  | ``QqbarIsoAt | ``QqbarEmptySlot | ``QqbarIsoArrayAt | ``QqbarEmptySlotsAt | ``QqbarSlotsAt
  | ``QqbarIsoIntervalArrayAt | ``QqbarIsoIntervalSlotsAt
  | ``CaExtAt | ``CaFieldAt | ``CaAt | ``CaSlot
  | ``CaArrayAt | ``CaPolyAt | ``CaMatAt | ``CaCtxAt =>
    true
  | _ => false

private def isFlintBigNumHeavyHead (n : Name) : Bool :=
  isFlintBigNumSpatialHead n ||
  match n with
  | ``PoolState | ``PoolState.Wf | ``PoolState.Extends
  | ``ArenaState | ``ArenaState.Wf | ``ArenaState.Extends
  | ``ArenaState.Delta | ``ArenaState.Conserves | ``inRange
  | ``BigInt.Denotes | ``BigIntListDenotes | ``FmpzPolyReads
  | ``ArfWord.Wf | ``MagWord.Wf
  | ``caCtxExtends => true
  | _ => false

initialize FC.registerProtectedSpatialHead isFlintBigNumSpatialHead
initialize LeanQbe.T.C0Grind.registerHeavyHead isFlintBigNumHeavyHead

initialize FC.Ext.registerMonoExtRel {
  relName := ``PoolState.Extends
  reflThm := ``PoolState.Extends.refl
  transThm := ``PoolState.Extends.trans
}

initialize FC.Ext.registerMonoExtRel {
  relName := ``ArenaState.Extends
  reflThm := ``ArenaState.Extends.refl
  transThm := ``ArenaState.Extends.trans
}

initialize FC.Ext.registerMonoExtRel {
  relName := ``caCtxExtends
  reflThm := ``caCtxExtends_refl
  transThm := ``caCtxExtends_trans
}

initialize FC.Ext.registerMonoPred {
  predName := ``BigInt.Denotes
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``BigInt.Denotes.mono
}

initialize FC.Ext.registerMonoPred {
  predName := ``BigIntListDenotes
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``BigIntListDenotes.mono
}

initialize FC.Ext.registerMonoPred {
  predName := ``FmpzPolyReads
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyReads.mono
}

initialize FC.Ext.registerMonoPred {
  predName := ``ArfWord.Wf
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``ArfWord.Wf.mono
}

initialize FC.Ext.registerMonoConstPred {
  predName := ``BigInt.Denotes
  stateArgIdx := 0
  handleArgIdx := 1
  handleVal := 1
  valArgIdx := 2
  ctorThm := ``BigInt.Denotes.zero
}

initialize FC.Ext.registerMonoConstPred {
  predName := ``BigInt.Denotes
  stateArgIdx := 0
  handleArgIdx := 1
  handleVal := 3
  valArgIdx := 2
  ctorThm := ``BigInt.Denotes.one
}

initialize FC.Ext.registerMonoEq {
  extRelName := ``PoolState.Extends
  eqThm := ``PoolState.Extends.limbs_len
}

initialize FC.Ext.registerMonoEq {
  extRelName := ``PoolState.Extends
  eqThm := ``PoolState.Extends.scratch_len
}

initialize FC.Ext.registerMonoEq {
  extRelName := ``ArenaState.Extends
  eqThm := ``ArenaState.Extends.bufPtr_eq
}

initialize FC.Ext.registerMonoEq {
  extRelName := ``ArenaState.Extends
  eqThm := ``ArenaState.Extends.cap_eq
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``BigRat.At
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``BigRat.At.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``BigRat.AtRat
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``BigRat.AtRat.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``ArfAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``ArfAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``ArbAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``ArbAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``AcbAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``AcbAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyAtCap
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyAtCap.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyUnaryRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyUnaryRest.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyBinRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyBinRest.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarUnaryRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarUnaryRest.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpqPolyAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpqPolyAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarIsoIntervalArrayAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarIsoIntervalArrayAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpqMatAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpqMatAt.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzMpolyAt
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzMpolyAt.mono
}

end

end LeanQbe.T.Examples.Flint.Proofs
