/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Separation Logic, `MultiHeapInv`, `lk_dec`, & Extern Helpers (`UnivAddDeclCoreWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) foundation for
`SingleFile/UnivAddDeclCoreWp*.lean`:

1. **Exact-Domain Separation Logic & `MultiHeapInv` Unique-Decomposition:**
   - `sep_cell64_replace`, `sep_hdr_replace`, `sep_dom_eq_cancel`,
   - `multiHeapInv_det_split`: unique `(regs, live, mF)` extraction from
     `(MultiHeapInv rt regs live ⋆ Eq mF) m`,
   - `lkRtMetaMem_det_split`, `lkEnvFullMem_det_split`, `lkEnvSlots_det_split`,
   - `lkLiveHeapInvCore` update/alloc/same-live transition lemmas.
2. **`lk_dec` Preservation (`lkDecNonFreeSpec` + `LkWorklistDrop` / `LkWorklistDropOomSafe`):**
   - Sticky-drop RC band laws (`lkRcIsStickyDrop`), `lkDecRc1_never_zero`,
   - `lkWorklistDrop_sticky_and_rev` & `lkWorklistDropOomSafe_sticky_and_rev`: simultaneous
     reverse monotonicity (`LkHeapLeCap H' H`) and forward sticky-drop survival (`StickySurvives`).
3. **Concrete C0-Faithful Specs for `lkAddDeclIndFullExterns` & `lkFullLayer3Base` Unwrappers:**
   - `lkExprCheckStructuralSpec`, `lkEnvUpdateCleanSingleSpec`, `lkEnvFindRtLocalSpec`,
   - `AddDeclCoreExtCompat`, `canonicalAddDeclCoreExt`,
   - `lkFullLayer3Base_unwrap_extern`, `lkFullLayer3Base_enter_extern`,
     `lkFullLayer3Base_unwrap_expr_eqv`, `lkFullLayer3Base_enter_expr_eqv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp5
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact-Domain Separation Logic & `MultiHeapInv` Unique-Decomposition -/

/-- Exact-domain separation cancellation: if `m = m1 ∪ mR1 = m2 ∪ mR2` (both disjoint) and
`m1` and `m2` have the exact same key domain, then `m1 = m2` and `mR1 = mR2`. -/
theorem sep_dom_eq_cancel {m m1 m2 mR1 mR2 : Mem 64}
    (h1 : (Eq m1 ⋆ Eq mR1) m) (h2 : (Eq m2 ⋆ Eq mR2) m)
    (hdom : ∀ k : BitVec 64, k ∈ m1 ↔ k ∈ m2) : m1 = m2 ∧ mR1 = mR2 := by
  obtain ⟨_, _, hu1, hd1, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp h2
  have hm12 : m1 = m2 := by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      have hnr1 : k ∉ mR1 := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hr⟩)
      have hnr2 : k ∉ mR2 := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk2, hr⟩)
      have e1 : m[k]? = m1[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnr1, Option.none_or]
      have e2 : m[k]? = m2[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnr2, Option.none_or]
      exact e1.symm.trans e2
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      rw [Std.ExtHashMap.getElem?_eq_none hk, Std.ExtHashMap.getElem?_eq_none hk2]
  have hmR12 : mR1 = mR2 := by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    by_cases hk : k ∈ m1
    · have hk2 : k ∈ m2 := (hdom k).mp hk
      have hnr1 : k ∉ mR1 := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hr⟩)
      have hnr2 : k ∉ mR2 := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk2, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnr1, Std.ExtHashMap.getElem?_eq_none hnr2]
    · have hk2 : k ∉ m2 := fun h => hk ((hdom k).mpr h)
      have e1 : m[k]? = mR1[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk, Option.or_none]
      have e2 : m[k]? = mR2[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk2, Option.or_none]
      exact e1.symm.trans e2
  exact ⟨hm12, hmR12⟩

/-- Exact separation-logic frame-update lemma for any 64-bit cell (cf. `sep_cell32_replace`). -/
theorem sep_cell64_replace {P : Mem 64 → Prop} {p v1 oldV v2 : BitVec 64}
    {m mw mR : Mem 64}
    (hP : (P ⋆ cell64 p v1) m)
    (hm : (cell64 p oldV ⋆ Eq mR) m)
    (hmw : (cell64 p v2 ⋆ Eq mR) mw) :
    (P ⋆ cell64 p v2) mw := by
  obtain ⟨mP, mC1, hu1, hd1, hPmP, hC1⟩ := sep_iff.mp hP
  obtain ⟨mC0, mR0, hu0, hd0, hC0, hR0⟩ := sep_iff.mp hm
  obtain ⟨mC2, mR2, hu2, hd2, hC2, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hdom : ∀ k : BitVec 64, k ∈ mC1 ↔ k ∈ mC0 := by
    intro k
    have e1 : mC1 = (scalarToBytes i64 v1).At p := hC1.symm
    have e0 : mC0 = (scalarToBytes i64 oldV).At p := hC0.symm
    rw [e1, e0, mem_At_iff, mem_At_iff, scalarToBytes_length i64 v1, scalarToBytes_length i64 oldV]
  have h1' : (Eq mC1 ⋆ Eq mP) m := by
    rw [sep_comm]; exact sep_iff.mpr ⟨mP, mC1, hu1, hd1, rfl, rfl⟩
  have h0' : (Eq mC0 ⋆ Eq mR) m := sep_iff.mpr ⟨mC0, mR, hu0, hd0, rfl, rfl⟩
  have hmPR : mP = mR := (sep_dom_eq_cancel h1' h0' hdom).2
  subst hmPR
  have hcomm : (Eq mP ⋆ cell64 p v2) mw := by
    rw [sep_comm]; exact sep_iff.mpr ⟨mC2, mP, hu2, hd2, hC2, rfl⟩
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp hcomm
  subst hA
  exact sep_iff.mpr ⟨mP, mB, huA, hdA, hPmP, hB⟩

/-- Exact separation-logic frame-update lemma for an 8-byte `LeanObjHdr` cell. -/
theorem sep_hdr_replace {P : Mem 64 → Prop} {p : BitVec 64} {h1 hOld h2 : LeanObjHdr}
    {m mw mR : Mem 64}
    (hP : (P ⋆ LeanObjHdr.bytesRep.atPtr p h1) m)
    (hm : (LeanObjHdr.bytesRep.atPtr p hOld ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ Eq mR) mw) :
    (P ⋆ LeanObjHdr.bytesRep.atPtr p h2) mw :=
  sep_cell64_replace hP hm hmw

/-- Tightening helper: tighten any frame `R` in `(P ⋆ R) m` into `Eq mR` with `R mR`. -/
theorem sep_tighten_r {P R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ R) m) :
    ∃ mR : Mem 64, (P ⋆ Eq mR) m ∧ R mR := by
  obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp h
  exact ⟨mR, sep_iff.mpr ⟨mP, mR, hu, hd, hP, rfl⟩, hR⟩

/-- Singleton-predicate uniqueness of `Eq m1 ⋆ Eq m2` inside the same memory `m`. -/
private theorem sep_mem_dom_of_union {m1 m2 m : Mem 64}
    (h : (Eq m1 ⋆ Eq m2) m) (k : BitVec 64) : k ∈ m ↔ k ∈ m1 ∨ k ∈ m2 := by
  obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]

/-- Exact byte-domain predicate: `P` has fixed byte domain `D : BitVec 64 → Prop`. -/
@[expose] def HasFixedDom (P : Mem 64 → Prop) (D : BitVec 64 → Prop) : Prop :=
  ∀ m, P m → ∀ k : BitVec 64, k ∈ m ↔ D k

theorem hasFixedDom_emp : HasFixedDom emp (fun _ => False) := by
  intro m hm k; rw [emp_iff] at hm; subst hm; simp

theorem hasFixedDom_bytes (p : BitVec 64) (bs : List UInt8) :
    HasFixedDom (bytes p bs) (fun k => ∃ i < bs.length, k = p + BitVec.ofNat 64 i) := by
  intro m hm k; have e : m = bs.At p := hm.symm; rw [e, mem_At_iff]

theorem hasFixedDom_cell {t : Ty} (p : BitVec 64) (v : Val t) :
    HasFixedDom (cell (t := t) p v) (fun k => ∃ i < t.bytes, k = p + BitVec.ofNat 64 i) := by
  intro m hm k
  have e : m = (scalarToBytes t v).At p := hm.symm
  rw [e, mem_At_iff, scalarToBytes_length]

theorem hasFixedDom_cell64 (p v : BitVec 64) :
    HasFixedDom (cell64 p v) (fun k => ∃ i < 8, k = p + BitVec.ofNat 64 i) :=
  hasFixedDom_cell (t := i64) p v

theorem hasFixedDom_region (p : BitVec 64) (n : Nat) :
    HasFixedDom (region p n) (fun k => ∃ i < n, k = p + BitVec.ofNat 64 i) := by
  intro m ⟨bs, hl, heq⟩ k; rw [heq, mem_At_iff, hl]

theorem hasFixedDom_sep {P1 P2 : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (h1 : HasFixedDom P1 D1) (h2 : HasFixedDom P2 D2) :
    HasFixedDom (P1 ⋆ P2) (fun k => D1 k ∨ D2 k) := by
  intro m hm k
  obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, h1 m1 hm1 k, h2 m2 hm2 k]

theorem hasFixedDom_array {t : Ty} (p : BitVec 64) (xs : List (Val t)) :
    HasFixedDom (array (t := t) p xs)
      (fun k => ∃ i < xs.length, ∃ j < t.bytes,
        k = p + BitVec.ofNat 64 (i * t.bytes) + BitVec.ofNat 64 j) := by
  induction xs generalizing p with
  | nil =>
    intro m hm k; rw [array_nil, emp_iff] at hm; subst hm; simp
  | cons x xs ih =>
    intro m hm k
    rw [array_cons] at hm
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      hasFixedDom_cell p x m1 hm1 k, ih (p + BitVec.ofNat 64 t.bytes) m2 hm2 k]
    constructor
    · rintro (⟨j, hj, hk⟩ | ⟨i, hi, j, hj, hk⟩)
      · exact ⟨0, Nat.zero_lt_succ _, j, hj, by simpa using hk⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, j, hj, ?_⟩
        rwa [BitVec.add_assoc p, ← BitVec.ofNat_add,
          show t.bytes + i * t.bytes = (i + 1) * t.bytes by
            rw [Nat.succ_mul, Nat.add_comm]] at hk
    · rintro ⟨i, hi, j, hj, hk⟩
      cases i with
      | zero => left; exact ⟨j, hj, by simpa using hk⟩
      | succ idx =>
        right
        refine ⟨idx, Nat.lt_of_succ_lt_succ hi, j, hj, ?_⟩
        rwa [BitVec.add_assoc p, ← BitVec.ofNat_add,
          show t.bytes + idx * t.bytes = (idx + 1) * t.bytes by
            rw [Nat.succ_mul, Nat.add_comm]]

theorem hasFixedDom_array64 (p : BitVec 64) (xs : List (BitVec 64)) :
    HasFixedDom (array64 p xs)
      (fun k => ∃ i < xs.length, ∃ j < 8,
        k = p + BitVec.ofNat 64 (i * 8) + BitVec.ofNat 64 j) := by
  induction xs generalizing p with
  | nil => intro m hm k; rw [array64_nil, emp_iff] at hm; subst hm; simp
  | cons x xs ih =>
    intro m hm k; rw [array64_cons] at hm
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
      hasFixedDom_cell64 p x m1 hm1 k, ih (p + 8#64) m2 hm2 k]
    constructor
    · rintro (⟨j, hj, hk⟩ | ⟨i, hi, j, hj, hk⟩)
      · exact ⟨0, Nat.zero_lt_succ _, j, hj, by simpa using hk⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, j, hj, ?_⟩
        rwa [BitVec.add_assoc p, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, show 8 + i * 8 = (i + 1) * 8 by omega] at hk
    · rintro ⟨i, hi, j, hj, hk⟩
      cases i with
      | zero => left; exact ⟨j, hj, by simpa using hk⟩
      | succ idx =>
        right; refine ⟨idx, Nat.lt_of_succ_lt_succ hi, j, hj, ?_⟩
        rwa [BitVec.add_assoc p, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, show 8 + idx * 8 = (idx + 1) * 8 by omega]

/-- Generic unique-decomposition lemma for any fixed-domain predicate `P`. -/
theorem sep_fixedDom_cancel {P1 P2 : Mem 64 → Prop} {D : BitVec 64 → Prop}
    {m mR1 mR2 : Mem 64}
    (hD1 : HasFixedDom P1 D) (hD2 : HasFixedDom P2 D)
    (h1 : (P1 ⋆ Eq mR1) m) (h2 : (P2 ⋆ Eq mR2) m) : mR1 = mR2 := by
  obtain ⟨m1, _, hu1, hd1, hm1, rfl⟩ := sep_iff.mp h1
  obtain ⟨m2, _, hu2, hd2, hm2, rfl⟩ := sep_iff.mp h2
  exact (sep_dom_eq_cancel
    (sep_iff.mpr ⟨m1, mR1, hu1, hd1, rfl, rfl⟩)
    (sep_iff.mpr ⟨m2, mR2, hu2, hd2, rfl, rfl⟩)
    (fun k => (hD1 m1 hm1 k).trans (hD2 m2 hm2 k).symm)).2

private theorem array64_getElem_up {p : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (array64 p xs ⋆ F) m) :
    ∀ (i : Nat) (hi : i < xs.length), UpCell64 m (p + BitVec.ofNat 64 (i * 8)) xs[i] := by
  induction xs generalizing p F with
  | nil => intro _ hi; cases hi
  | cons x xs ih =>
    intro i hi
    rw [array64_cons, sep_assoc] at h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]; exact ⟨_, h⟩
    | succ j =>
      rw [sep_comm (cell64 p x), sep_assoc] at h
      have h1 := ih (p := p + 8#64) (F := F ⋆ cell64 p x) h j (Nat.lt_of_succ_lt_succ hi)
      have ha : p + 8#64 + BitVec.ofNat 64 (j * 8) = p + BitVec.ofNat 64 ((j + 1) * 8) := by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, show 8 + j * 8 = (j + 1) * 8 by omega]
      simpa [ha] using h1

private theorem array64_det {p : BitVec 64} {xs ys : List (BitVec 64)} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (hlen : xs.length = ys.length)
    (h1 : (array64 p xs ⋆ F1) m) (h2 : (array64 p ys ⋆ F2) m) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  exact upCell64_det (array64_getElem_up h1 i hi1) (array64_getElem_up h2 i hi2)

private theorem bytes_det {p : BitVec 64} {b1 b2 : List UInt8} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (hlen : b1.length = b2.length) (hfit : b1.length ≤ 2 ^ 64)
    (h1 : (bytes p b1 ⋆ F1) m) (h2 : (bytes p b2 ⋆ F2) m) : b1 = b2 := by
  have l1 := loadBytes_sep_At hfit h1
  have l2 := loadBytes_sep_At (hlen ▸ hfit) h2
  rw [← hlen, l1] at l2
  exact Option.some.inj l2

private theorem pageMetaArray_getElem_bytes {a : BitVec 64} {ps : List C0PageMeta}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (pageMetaArray a ps ⋆ F) m) :
    ∀ (i : Nat) (hi : i < ps.length),
      ∃ R, (bytes (a + BitVec.ofNat 64 (i * 48)) ps[i].toBytes ⋆ R) m := by
  induction ps generalizing a F with
  | nil => intro _ hi; cases hi
  | cons x xs ih =>
    intro i hi
    dsimp only [pageMetaArray, pageMetaCell] at h
    rw [sep_assoc] at h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]; exact ⟨_, h⟩
    | succ j =>
      rw [sep_comm (bytes a x.toBytes), sep_assoc] at h
      have h1 := ih (a := a + 48#64) (F := F ⋆ bytes a x.toBytes) h j (Nat.lt_of_succ_lt_succ hi)
      have ha : a + 48#64 + BitVec.ofNat 64 (j * 48) = a + BitVec.ofNat 64 ((j + 1) * 48) := by
        rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
          ← BitVec.ofNat_add, show 48 + j * 48 = (j + 1) * 48 by omega]
      simpa [ha] using h1

private theorem pageMetaArray_det {a : BitVec 64} {p1 p2 : List C0PageMeta}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : p1.length = p2.length)
    (h1 : (pageMetaArray a p1 ⋆ F1) m) (h2 : (pageMetaArray a p2 ⋆ F2) m) : p1 = p2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  obtain ⟨R1, hm1⟩ := pageMetaArray_getElem_bytes h1 i hi1
  obtain ⟨R2, hm2⟩ := pageMetaArray_getElem_bytes h2 i hi2
  have hl1 : p1[i].toBytes.length = 48 := C0PageMeta.toBytes_length _
  have hl2 : p2[i].toBytes.length = 48 := C0PageMeta.toBytes_length _
  exact C0PageMeta.toBytes_inj (bytes_det (hl1.trans hl2.symm) (by omega) hm1 hm2)

private theorem hasFixedDom_pageMetaArray (a : BitVec 64) (ps : List C0PageMeta) :
    ∃ D, HasFixedDom (pageMetaArray a ps) D := by
  induction ps generalizing a with
  | nil => exact ⟨_, hasFixedDom_emp⟩
  | cons p ps ih =>
    obtain ⟨D', hD'⟩ := ih (a + 48#64)
    exact ⟨_, hasFixedDom_sep (hasFixedDom_bytes a p.toBytes) hD'⟩

private theorem hasFixedDom_slabSlots (base : BitVec 64) (stride : Nat) (bm : BitVec 256)
    (n : Nat) : ∃ D, HasFixedDom (slabSlots base stride bm n) D := by
  induction n with
  | zero => exact ⟨_, hasFixedDom_emp⟩
  | succ k ih =>
    obtain ⟨Dk, hDk⟩ := ih
    by_cases hb : bm.getLsbD k = true
    · exact ⟨_, by
        dsimp only [slabSlots]; rw [ite_eq_left hb]
        exact hasFixedDom_sep hDk (hasFixedDom_region _ _)⟩
    · exact ⟨_, by
        dsimp only [slabSlots]; rw [ite_eq_right hb]
        exact hasFixedDom_sep hDk hasFixedDom_emp⟩

private theorem hasFixedDom_pageMem (dataBase : BitVec 64) (i : Nat) (pm : C0PageMeta) :
    ∃ D, HasFixedDom (pageMem dataBase i pm) D := by
  dsimp only [pageMem]
  split
  · exact ⟨_, hasFixedDom_region _ _⟩
  · split
    · obtain ⟨Ds, hDs⟩ := hasFixedDom_slabSlots _ _ _ _
      exact ⟨_, hasFixedDom_sep hDs (hasFixedDom_region _ _)⟩
    · exact ⟨_, hasFixedDom_emp⟩

private theorem hasFixedDom_dataPagesMem (dataBase : BitVec 64) (pages : List C0PageMeta)
    (n : Nat) : ∃ D, HasFixedDom (dataPagesMem dataBase pages n) D := by
  induction n with
  | zero => exact ⟨_, hasFixedDom_emp⟩
  | succ k ih =>
    obtain ⟨Dk, hDk⟩ := ih
    obtain ⟨Dp, hDp⟩ := hasFixedDom_pageMem dataBase k (pages.getD k default)
    exact ⟨_, hasFixedDom_sep hDk hDp⟩

private theorem hasFixedDom_heapMem (st : HeapState) :
    ∃ D, HasFixedDom (heapMem st) D := by
  obtain ⟨Dpm, hDpm⟩ := hasFixedDom_pageMetaArray st.metaAddr st.pages
  obtain ⟨Ddp, hDdp⟩ := hasFixedDom_dataPagesMem st.dataBase st.pages st.pages.length
  exact ⟨_, hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_region _ _) (hasFixedDom_bytes _ _))
      (hasFixedDom_array _ _)) (hasFixedDom_array _ _)) (hasFixedDom_cell _ _)) hDpm) hDdp)
    (hasFixedDom_region _ _)⟩

private theorem allocHeapInv_det_state {h base : BitVec 64} {cap : Nat}
    {live1 live2 : AllocMap} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (AllocHeapInv h base cap live1 ⋆ F1) m)
    (h2 : (AllocHeapInv h base cap live2 ⋆ F2) m) :
    live1 = live2 ∧
    ∃ st1 st2 : HeapState,
      AllocWf st1 h base cap ∧ AllocWf st2 h base cap ∧
      st1.poolBase = st2.poolBase ∧ st1.poolCap = st2.poolCap ∧
      st1.hdr = st2.hdr ∧ st1.pages = st2.pages ∧
      st1.buddyHeads.length = st2.buddyHeads.length ∧
      st1.slabHeads.length = st2.slabHeads.length ∧
      (heapMem st1 ⋆ F1) m ∧ (heapMem st2 ⋆ F2) m := by
  obtain ⟨m1, mF1, hu1, hd1, ⟨st1, hwf1, hlv1, hm1⟩, hF1⟩ := sep_iff.mp h1
  obtain ⟨m2, mF2, hu2, hd2, ⟨st2, hwf2, hlv2, hm2⟩, hF2⟩ := sep_iff.mp h2
  have h1' : (heapMem st1 ⋆ F1) m := sep_iff.mpr ⟨m1, mF1, hu1, hd1, hm1, hF1⟩
  have h2' : (heapMem st2 ⋆ F2) m := sep_iff.mpr ⟨m2, mF2, hu2, hd2, hm2, hF2⟩
  have hL1 := hwf1.1.1; have hL2 := hwf2.1.1
  have hpb : st1.poolBase = st2.poolBase := hL1.1.trans hL2.1.symm
  have hpc : st1.poolCap = st2.poolCap := hL1.2.1.trans hL2.2.1.symm
  have hha : st1.hdrAddr = st2.hdrAddr := hL1.2.2.2.2.1.symm.trans hL2.2.2.2.2.1
  have hB1 : ∃ R, (bytes st1.hdrAddr st1.hdr.toBytes ⋆ R) m := by
    dsimp only [heapMem] at h1'
    have t := h1'; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (region st1.poolBase st1.prefixPad), sep_assoc] at t; exact ⟨_, t⟩
  have hB2 : ∃ R, (bytes st1.hdrAddr st2.hdr.toBytes ⋆ R) m := by
    dsimp only [heapMem] at h2'; rw [← hha] at h2'
    have t := h2'; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (region st2.poolBase st2.prefixPad), sep_assoc] at t; exact ⟨_, t⟩
  obtain ⟨R1, hr1⟩ := hB1; obtain ⟨R2, hr2⟩ := hB2
  have hhdr : st1.hdr = st2.hdr :=
    C0HeapHdr.toBytes_inj (bytes_det
      ((C0HeapHdr.toBytes_length _).trans (C0HeapHdr.toBytes_length _).symm)
      (by rw [C0HeapHdr.toBytes_length]; decide) hr1 hr2)
  have hma : st1.metaAddr = st2.metaAddr := by
    dsimp only [HeapState.metaAddr]; rw [hhdr]
  have hplen : st1.pages.length = st2.pages.length := by
    rw [hL1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp only [HeapState.numPages]; rw [hhdr]
  have hP1 : ∃ R, (pageMetaArray st1.metaAddr st1.pages ⋆ R) m := by
    dsimp only [heapMem] at h1'
    have t := h1'
    rw [sep_assoc, sep_assoc, sep_comm _ (pageMetaArray st1.metaAddr st1.pages), sep_assoc] at t
    exact ⟨_, t⟩
  have hP2 : ∃ R, (pageMetaArray st1.metaAddr st2.pages ⋆ R) m := by
    dsimp only [heapMem] at h2'; rw [← hma] at h2'
    have t := h2'
    rw [sep_assoc, sep_assoc, sep_comm _ (pageMetaArray st1.metaAddr st2.pages), sep_assoc] at t
    exact ⟨_, t⟩
  obtain ⟨Rp1, hp1⟩ := hP1; obtain ⟨Rp2, hp2⟩ := hP2
  have hpages : st1.pages = st2.pages := pageMetaArray_det hplen hp1 hp2
  have hlive : live1 = live2 := by
    rw [← hlv1, ← hlv2]; funext p
    unfold HeapState.liveAt HeapState.dataBase HeapState.dataEnd
    simp only [hhdr, hpages]
  exact ⟨hlive, st1, st2, hwf1, hwf2, hpb, hpc, hhdr, hpages,
    hL1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hL2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    hL1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hL2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, h1', h2'⟩

private theorem heapMem_dom_eq {st1 st2 : HeapState}
    (hpb : st1.poolBase = st2.poolBase) (hpc : st1.poolCap = st2.poolCap)
    (hhdr : st1.hdr = st2.hdr) (hpages : st1.pages = st2.pages)
    (hb : st1.buddyHeads.length = st2.buddyHeads.length)
    (hs : st1.slabHeads.length = st2.slabHeads.length)
    {m1 m2 : Mem 64} (hm1 : heapMem st1 m1) (hm2 : heapMem st2 m2) :
    ∀ k : BitVec 64, k ∈ m1 ↔ k ∈ m2 := by
  have hD : ∀ (st : HeapState) (m : Mem 64), heapMem st m →
      ∀ k : BitVec 64, k ∈ m ↔
        (((((((∃ i < initPad st.poolBase, k = st.poolBase + BitVec.ofNat 64 i) ∨
          (∃ i < 80,
            k = st.poolBase + BitVec.ofNat 64 (initPad st.poolBase) + BitVec.ofNat 64 i)) ∨
          (∃ i < st.buddyHeads.length, ∃ j < 4,
            k = st.poolBase + BitVec.ofNat 64 (initPad st.poolBase) + 80#64 +
              BitVec.ofNat 64 (i * 4) + BitVec.ofNat 64 j)) ∨
          (∃ i < st.slabHeads.length, ∃ j < 4,
            k = st.poolBase + BitVec.ofNat 64 (initPad st.poolBase) + 176#64 +
              BitVec.ofNat 64 (i * 4) + BitVec.ofNat 64 j)) ∨
          (∃ i < 4,
            k = st.poolBase + BitVec.ofNat 64 (initPad st.poolBase) + 268#64 +
              BitVec.ofNat 64 i)) ∨
          (∃ mpm, pageMetaArray st.hdr.meta_ptr st.pages mpm ∧ k ∈ mpm)) ∨
          (∃ mdp, dataPagesMem st.hdr.data_base st.pages st.pages.length mdp ∧ k ∈ mdp)) ∨
          (∃ i < st.poolCap -
              (initPad st.poolBase + heapBytes + pageStride * st.hdr.num_pages.toNat),
            k = st.hdr.data_end + BitVec.ofNat 64 i) := by
    intro st m hm k
    obtain ⟨mA, mT, huT, _, hmA, hmT⟩ := sep_iff.mp hm
    obtain ⟨mB, mDp, huDp, _, hmB, hmDp⟩ := sep_iff.mp hmA
    obtain ⟨mC, mPm, huPm, _, hmC, hmPm⟩ := sep_iff.mp hmB
    obtain ⟨mD, mFl, huFl, _, hmD, hmFl⟩ := sep_iff.mp hmC
    obtain ⟨mE, mSl, huSl, _, hmE, hmSl⟩ := sep_iff.mp hmD
    obtain ⟨mF, mBu, huBu, _, hmF, hmBu⟩ := sep_iff.mp hmE
    obtain ⟨mPr, mHd, huHd, _, hmPr, hmHd⟩ := sep_iff.mp hmF
    obtain ⟨Dpm, hDpm⟩ := hasFixedDom_pageMetaArray st.metaAddr st.pages
    obtain ⟨Ddp, hDdp⟩ := hasFixedDom_dataPagesMem st.dataBase st.pages st.pages.length
    have heqPm : (k ∈ mPm) ↔ ∃ mpm, pageMetaArray st.hdr.meta_ptr st.pages mpm ∧ k ∈ mpm :=
      ⟨fun hk => ⟨mPm, hmPm, hk⟩,
       fun ⟨m', hm', hk⟩ => (hDpm mPm hmPm k).mpr ((hDpm m' hm' k).mp hk)⟩
    have heqDp : (k ∈ mDp) ↔ ∃ mdp, dataPagesMem st.hdr.data_base st.pages st.pages.length mdp ∧
        k ∈ mdp :=
      ⟨fun hk => ⟨mDp, hmDp, hk⟩,
       fun ⟨m', hm', hk⟩ => (hDdp mDp hmDp k).mpr ((hDdp m' hm' k).mp hk)⟩
    rw [← huT, ← huDp, ← huPm, ← huFl, ← huSl, ← huBu, ← huHd]
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rw [hasFixedDom_region _ _ mPr hmPr k, hasFixedDom_bytes _ _ mHd hmHd k,
      C0HeapHdr.toBytes_length, hasFixedDom_array (t := i32) _ _ mBu hmBu k,
      hasFixedDom_array (t := i32) _ _ mSl hmSl k, hasFixedDom_cell (t := i32) _ _ mFl hmFl k,
      heqPm, heqDp, hasFixedDom_region _ _ mT hmT k]
    rfl
  intro k
  rw [hD st1 m1 hm1 k, hD st2 m2 hm2 k, hpb, hpc, hhdr, hpages, hb, hs]

private theorem regionsMem_det_split :
    ∀ {r1 r2 : List RegionEntry} {m1 m2 mF1 mF2 m : Mem 64},
      r1.length = r2.length →
      (∀ i (h1 : i < r1.length) (h2 : i < r2.length),
        (r1[i]'h1).h = (r2[i]'h2).h ∧ (r1[i]'h1).base = (r2[i]'h2).base ∧
        (r1[i]'h1).cap = (r2[i]'h2).cap) →
      regionsMem r1 m1 → regionsMem r2 m2 →
      (Eq m1 ⋆ Eq mF1) m → (Eq m2 ⋆ Eq mF2) m →
      r1 = r2 ∧ (∀ k : BitVec 64, k ∈ m1 ↔ k ∈ m2)
  | [], [], m1, m2, _, _, _, _, _, hm1, hm2, _, _ => by
    dsimp only [regionsMem] at hm1 hm2
    rw [emp_iff] at hm1 hm2; subst hm1; subst hm2; exact ⟨rfl, fun _ => Iff.rfl⟩
  | _ :: _, [], _, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | [], _ :: _, _, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | a :: as, b :: bs, m1, m2, mF1, mF2, m, hl, hgeom, hm1, hm2, hs1, hs2 => by
    dsimp only [regionsMem] at hm1 hm2
    obtain ⟨ma, mas, hua, hda, ha, has⟩ := sep_iff.mp hm1
    obtain ⟨mb, mbs, hub, hdb, hb, hbs⟩ := sep_iff.mp hm2
    have hg0 := hgeom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rcases a with ⟨ha0, ba0, ca0, la0⟩; rcases b with ⟨hb0, bb0, cb0, lb0⟩
    rcases hg0 with ⟨rfl, rfl, rfl⟩
    have hA1 : (AllocHeapInv ha0 ba0 ca0 la0 ⋆ (Eq mas ⋆ Eq mF1)) m := by
      have t : ((AllocHeapInv ha0 ba0 ca0 la0 ⋆ Eq mas) ⋆ Eq mF1) m := by
        obtain ⟨_, _, hu1, hd1, rfl, rfl⟩ := sep_iff.mp hs1
        exact sep_iff.mpr ⟨m1, mF1, hu1, hd1, sep_iff.mpr ⟨ma, mas, hua, hda, ha, rfl⟩, rfl⟩
      rwa [sep_assoc] at t
    have hA2 : (AllocHeapInv ha0 ba0 ca0 lb0 ⋆ (Eq mbs ⋆ Eq mF2)) m := by
      have t : ((AllocHeapInv ha0 ba0 ca0 lb0 ⋆ Eq mbs) ⋆ Eq mF2) m := by
        obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hs2
        exact sep_iff.mpr ⟨m2, mF2, hu2, hd2, sep_iff.mpr ⟨mb, mbs, hub, hdb, hb, rfl⟩, rfl⟩
      rwa [sep_assoc] at t
    obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      allocHeapInv_det_state hA1 hA2
    have hdomA : ∀ k : BitVec 64, k ∈ ma ↔ k ∈ mb := by
      -- Direct domain comparison via `ha` and `hb`
      have hd12 : ∀ stA stB : HeapState, AllocWf stA ha0 ba0 ca0 → AllocWf stB ha0 ba0 ca0 →
          (heapMem stA ⋆ (Eq mas ⋆ Eq mF1)) m → (heapMem stB ⋆ (Eq mbs ⋆ Eq mF2)) m →
          stA.poolBase = stB.poolBase ∧ stA.poolCap = stB.poolCap ∧
          stA.hdr = stB.hdr ∧ stA.pages = stB.pages ∧
          stA.buddyHeads.length = stB.buddyHeads.length ∧
          stA.slabHeads.length = stB.slabHeads.length := by
        intro stA stB hwfA hwfB hAm hBm
        have hLA := hwfA.1.1; have hLB := hwfB.1.1
        have hha' : stA.hdrAddr = stB.hdrAddr := hLA.2.2.2.2.1.symm.trans hLB.2.2.2.2.1
        have hBA : ∃ R, (bytes stA.hdrAddr stA.hdr.toBytes ⋆ R) m := by
          dsimp only [heapMem] at hAm
          have t := hAm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
            sep_assoc, sep_comm (region stA.poolBase stA.prefixPad), sep_assoc] at t; exact ⟨_, t⟩
        have hBB : ∃ R, (bytes stA.hdrAddr stB.hdr.toBytes ⋆ R) m := by
          dsimp only [heapMem] at hBm; rw [← hha'] at hBm
          have t := hBm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
            sep_assoc, sep_comm (region stB.poolBase stB.prefixPad), sep_assoc] at t; exact ⟨_, t⟩
        obtain ⟨RA, hRA⟩ := hBA; obtain ⟨RB, hRB⟩ := hBB
        have hhAB : stA.hdr = stB.hdr := C0HeapHdr.toBytes_inj (bytes_det
          ((C0HeapHdr.toBytes_length _).trans (C0HeapHdr.toBytes_length _).symm)
          (by rw [C0HeapHdr.toBytes_length]; decide) hRA hRB)
        have hma' : stA.metaAddr = stB.metaAddr := by dsimp only [HeapState.metaAddr]; rw [hhAB]
        have hpl' : stA.pages.length = stB.pages.length := by
          rw [hLA.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLB.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          dsimp only [HeapState.numPages]; rw [hhAB]
        have hPA : ∃ R, (pageMetaArray stA.metaAddr stA.pages ⋆ R) m := by
          dsimp only [heapMem] at hAm
          have t := hAm; rw [sep_assoc, sep_assoc,
            sep_comm _ (pageMetaArray stA.metaAddr stA.pages), sep_assoc] at t; exact ⟨_, t⟩
        have hPB : ∃ R, (pageMetaArray stA.metaAddr stB.pages ⋆ R) m := by
          dsimp only [heapMem] at hBm; rw [← hma'] at hBm
          have t := hBm; rw [sep_assoc, sep_assoc,
            sep_comm _ (pageMetaArray stA.metaAddr stB.pages), sep_assoc] at t; exact ⟨_, t⟩
        obtain ⟨RpA, hRpA⟩ := hPA; obtain ⟨RpB, hRpB⟩ := hPB
        exact ⟨hLA.1.trans hLB.1.symm, hLA.2.1.trans hLB.2.1.symm, hhAB,
          pageMetaArray_det hpl' hRpA hRpB,
          hLA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hLB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
          hLA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hLB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩
      rcases ha with ⟨stA, hwfA, _, hmA⟩
      rcases hb with ⟨stB, hwfB, _, hmB⟩
      have hAm : (heapMem stA ⋆ (Eq mas ⋆ Eq mF1)) m := by
        obtain ⟨_, _, hu1, hd1, rfl, rfl⟩ := sep_iff.mp hs1
        have t : ((heapMem stA ⋆ Eq mas) ⋆ Eq mF1) m :=
          sep_iff.mpr ⟨m1, mF1, hu1, hd1, sep_iff.mpr ⟨ma, mas, hua, hda, hmA, rfl⟩, rfl⟩
        rwa [sep_assoc] at t
      have hBm : (heapMem stB ⋆ (Eq mbs ⋆ Eq mF2)) m := by
        obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hs2
        have t : ((heapMem stB ⋆ Eq mbs) ⋆ Eq mF2) m :=
          sep_iff.mpr ⟨m2, mF2, hu2, hd2, sep_iff.mpr ⟨mb, mbs, hub, hdb, hmB, rfl⟩, rfl⟩
        rwa [sep_assoc] at t
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd12 stA stB hwfA hwfB hAm hBm
      exact heapMem_dom_eq e1 e2 e3 e4 e5 e6 hmA hmB
    have hRest1 : (Eq mas ⋆ (Eq ma ⋆ Eq mF1)) m := by
      obtain ⟨_, _, hu1, hd1, rfl, rfl⟩ := sep_iff.mp hs1
      have t : ((Eq ma ⋆ Eq mas) ⋆ Eq mF1) m :=
        sep_iff.mpr ⟨m1, mF1, hu1, hd1, sep_iff.mpr ⟨ma, mas, hua, hda, rfl, rfl⟩, rfl⟩
      rw [sep_comm (Eq ma) (Eq mas), sep_assoc] at t; exact t
    have hRest2 : (Eq mbs ⋆ (Eq mb ⋆ Eq mF2)) m := by
      obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hs2
      have t : ((Eq mb ⋆ Eq mbs) ⋆ Eq mF2) m :=
        sep_iff.mpr ⟨m2, mF2, hu2, hd2, sep_iff.mpr ⟨mb, mbs, hub, hdb, rfl, rfl⟩, rfl⟩
      rw [sep_comm (Eq mb) (Eq mbs), sep_assoc] at t; exact t
    obtain ⟨_, mR1, huR1, hdR1, rfl, hR1⟩ := sep_iff.mp hRest1
    obtain ⟨_, mR2, huR2, hdR2, rfl, hR2⟩ := sep_iff.mp hRest2
    have ih := regionsMem_det_split (Nat.succ.inj hl)
      (fun i hi1 hi2 => hgeom (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      has hbs (sep_iff.mpr ⟨mas, mR1, huR1, hdR1, rfl, rfl⟩)
      (sep_iff.mpr ⟨mbs, mR2, huR2, hdR2, rfl, rfl⟩)
    refine ⟨congrArg _ ih.1, fun k => ?_⟩
    rw [← hua, ← hub, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff, hdomA k, ih.2 k]

/-- **Unique-Decomposition Theorem for `MultiHeapInv`**: inside any memory `m`, `MultiHeapInv rt`
uniquely determines `(regs, live)` AND its exact complement `mF`! -/
theorem multiHeapInv_det_split {rt : BitVec 64} {regs1 regs2 : List RegionEntry}
    {live1 live2 : AllocMap} {mF1 mF2 m : Mem 64}
    (h1 : (MultiHeapInv rt regs1 live1 ⋆ Eq mF1) m)
    (h2 : (MultiHeapInv rt regs2 live2 ⋆ Eq mF2) m) :
    regs1 = regs2 ∧ live1 = live2 ∧ mF1 = mF2 := by
  obtain ⟨m1, _, hu1, hd1, ⟨st1, hwf1, rfl, rfl, hm1⟩, rfl⟩ := sep_iff.mp h1
  obtain ⟨m2, _, hu2, hd2, ⟨st2, hwf2, rfl, rfl, hm2⟩, rfl⟩ := sep_iff.mp h2
  have hM1 : (mheapMem rt st1 ⋆ Eq mF1) m := sep_iff.mpr ⟨m1, mF1, hu1, hd1, hm1, rfl⟩
  have hM2 : (mheapMem rt st2 ⋆ Eq mF2) m := sep_iff.mpr ⟨m2, mF2, hu2, hd2, hm2, rfl⟩
  have hlenEq : st1.regs.length = st2.regs.length := by
    have c1 : UpCell64 m rt (BitVec.ofNat 64 st1.regs.length) := by
      dsimp only [mheapMem] at hM1
      have t := hM1; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
    have c2 : UpCell64 m rt (BitVec.ofNat 64 st2.regs.length) := by
      dsimp only [mheapMem] at hM2
      have t := hM2; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
    have he := congrArg BitVec.toNat (upCell64_det c1 c2)
    have hl1 := hwf1.1; have hl2 := hwf2.1; unfold mheapMaxRegions at hl1 hl2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at he
    exact he
  have hh1 : ∃ R, (array64 (rt + 16#64) st1.heaps ⋆ R) m := by
    dsimp only [mheapMem] at hM1
    have t := hM1
    rw [sep_assoc, sep_assoc, sep_assoc, sep_comm _ (array64 (rt + 16#64) st1.heaps),
      sep_assoc] at t
    exact ⟨_, t⟩
  have hh2 : ∃ R, (array64 (rt + 16#64) st2.heaps ⋆ R) m := by
    dsimp only [mheapMem] at hM2
    have t := hM2
    rw [sep_assoc, sep_assoc, sep_assoc, sep_comm _ (array64 (rt + 16#64) st2.heaps),
      sep_assoc] at t
    exact ⟨_, t⟩
  have hb1 : ∃ R, (array64 (rt + 528#64) st1.bases ⋆ R) m := by
    dsimp only [mheapMem] at hM1
    have t := hM1
    rw [sep_assoc, sep_assoc, sep_comm _ (array64 (rt + 528#64) st1.bases), sep_assoc] at t
    exact ⟨_, t⟩
  have hb2 : ∃ R, (array64 (rt + 528#64) st2.bases ⋆ R) m := by
    dsimp only [mheapMem] at hM2
    have t := hM2
    rw [sep_assoc, sep_assoc, sep_comm _ (array64 (rt + 528#64) st2.bases), sep_assoc] at t
    exact ⟨_, t⟩
  have he1 : ∃ R, (array64 (rt + 1040#64) st1.ends ⋆ R) m := by
    dsimp only [mheapMem] at hM1
    have t := hM1
    rw [sep_assoc, sep_comm _ (array64 (rt + 1040#64) st1.ends), sep_assoc] at t
    exact ⟨_, t⟩
  have he2 : ∃ R, (array64 (rt + 1040#64) st2.ends ⋆ R) m := by
    dsimp only [mheapMem] at hM2
    have t := hM2
    rw [sep_assoc, sep_comm _ (array64 (rt + 1040#64) st2.ends), sep_assoc] at t
    exact ⟨_, t⟩
  obtain ⟨Rh1, hrh1⟩ := hh1; obtain ⟨Rh2, hrh2⟩ := hh2
  obtain ⟨Rb1, hrb1⟩ := hb1; obtain ⟨Rb2, hrb2⟩ := hb2
  obtain ⟨Re1, hre1⟩ := he1; obtain ⟨Re2, hre2⟩ := he2
  have hHeaps : st1.heaps = st2.heaps :=
    array64_det (hwf1.2.1.trans hwf2.2.1.symm) hrh1 hrh2
  have hBases : st1.bases = st2.bases :=
    array64_det (hwf1.2.2.1.trans hwf2.2.2.1.symm) hrb1 hrb2
  have hEnds : st1.ends = st2.ends :=
    array64_det (hwf1.2.2.2.1.trans hwf2.2.2.2.1.symm) hre1 hre2
  have hGeom : ∀ i (hi1 : i < st1.regs.length) (hi2 : i < st2.regs.length),
      (st1.regs[i]'hi1).h = (st2.regs[i]'hi2).h ∧
      (st1.regs[i]'hi1).base = (st2.regs[i]'hi2).base ∧
      (st1.regs[i]'hi1).cap = (st2.regs[i]'hi2).cap := by
    intro i hi1 hi2
    have w1 := hwf1.2.2.2.2.2.2.2 i hi1; have w2 := hwf2.2.2.2.2.2.2.2 i hi2
    have hhEq : (st1.regs[i]'hi1).h = (st2.regs[i]'hi2).h := by
      rw [← w1.2.1, ← w2.2.1, hHeaps]
    have hbEq : (st1.regs[i]'hi1).base = (st2.regs[i]'hi2).base := by
      rw [← w1.2.2.1, ← w2.2.2.1, hBases]
    have heEq : (st1.regs[i]'hi1).base + BitVec.ofNat 64 (st1.regs[i]'hi1).cap =
        (st2.regs[i]'hi2).base + BitVec.ofNat 64 (st2.regs[i]'hi2).cap := by
      rw [← w1.2.2.2, ← w2.2.2.2, hEnds]
    rw [hbEq] at heEq
    have hc1 := w1.1.2.2.2.1; have hc2 := w2.1.2.2.2.1
    rw [hbEq] at hc1
    have htn := congrArg BitVec.toNat heEq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    exact ⟨hhEq, hbEq, by omega⟩
  -- Split off header arrays from `regionsMem`
  obtain ⟨mHdr1, mReg1, huR1, hdR1, hHdr1, hReg1⟩ := sep_iff.mp hm1
  obtain ⟨mHdr2, mReg2, huR2, hdR2, hHdr2, hReg2⟩ := sep_iff.mp hm2
  have hDomHdr : ∀ k : BitVec 64, k ∈ mHdr1 ↔ k ∈ mHdr2 := by
    have hD1 := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 rt (BitVec.ofNat 64 st1.regs.length))
      (hasFixedDom_cell64 (rt + 8#64) (BitVec.ofNat 64 st1.active)))
      (hasFixedDom_array64 (rt + 16#64) st1.heaps))
      (hasFixedDom_array64 (rt + 528#64) st1.bases))
      (hasFixedDom_array64 (rt + 1040#64) st1.ends)
    have hD2 := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 rt (BitVec.ofNat 64 st2.regs.length))
      (hasFixedDom_cell64 (rt + 8#64) (BitVec.ofNat 64 st2.active)))
      (hasFixedDom_array64 (rt + 16#64) st2.heaps))
      (hasFixedDom_array64 (rt + 528#64) st2.bases))
      (hasFixedDom_array64 (rt + 1040#64) st2.ends)
    intro k; rw [hD1 mHdr1 hHdr1 k, hD2 mHdr2 hHdr2 k, hHeaps, hBases, hEnds]
  have hRegSep1 : (Eq mReg1 ⋆ (Eq mHdr1 ⋆ Eq mF1)) m := by
    have t : ((Eq mHdr1 ⋆ Eq mReg1) ⋆ Eq mF1) m :=
      sep_iff.mpr ⟨m1, mF1, hu1, hd1, sep_iff.mpr ⟨mHdr1, mReg1, huR1, hdR1, rfl, rfl⟩, rfl⟩
    rw [sep_comm (Eq mHdr1) (Eq mReg1), sep_assoc] at t; exact t
  have hRegSep2 : (Eq mReg2 ⋆ (Eq mHdr2 ⋆ Eq mF2)) m := by
    have t : ((Eq mHdr2 ⋆ Eq mReg2) ⋆ Eq mF2) m :=
      sep_iff.mpr ⟨m2, mF2, hu2, hd2, sep_iff.mpr ⟨mHdr2, mReg2, huR2, hdR2, rfl, rfl⟩, rfl⟩
    rw [sep_comm (Eq mHdr2) (Eq mReg2), sep_assoc] at t; exact t
  obtain ⟨_, mA1, huA1, hdA1, rfl, _⟩ := sep_iff.mp hRegSep1
  obtain ⟨_, mA2, huA2, hdA2, rfl, _⟩ := sep_iff.mp hRegSep2
  obtain ⟨hRegs, hDomReg⟩ := regionsMem_det_split hlenEq hGeom hReg1 hReg2
    (sep_iff.mpr ⟨mReg1, mA1, huA1, hdA1, rfl, rfl⟩)
    (sep_iff.mpr ⟨mReg2, mA2, huA2, hdA2, rfl, rfl⟩)
  have hDomM : ∀ k : BitVec 64, k ∈ m1 ↔ k ∈ m2 := by
    intro k; rw [← huR1, ← huR2, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff, hDomHdr k, hDomReg k]
  have hmFEq := (sep_dom_eq_cancel
    (sep_iff.mpr ⟨m1, mF1, hu1, hd1, rfl, rfl⟩)
    (sep_iff.mpr ⟨m2, mF2, hu2, hd2, rfl, rfl⟩) hDomM).2
  exact ⟨hRegs, congrArg multiLive hRegs, hmFEq⟩

theorem hasFixedDom_lkRtMetaMem (rt : BitVec 64) (rm : LkRtMeta) :
    HasFixedDom (lkRtMetaMem rt rm)
      (fun k =>
        (((((∃ i < 8, k = rt + 1552#64 + BitVec.ofNat 64 i) ∨
          (∃ i < 8, k = rt + 1560#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = rt + 1568#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = rt + 1576#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = rt + 1584#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = rt + 1592#64 + BitVec.ofNat 64 i)) := by
  dsimp only [lkRtMetaMem]
  exact hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_cell64 _ _) (hasFixedDom_cell64 _ _)) (hasFixedDom_cell64 _ _))
    (hasFixedDom_cell64 _ _)) (hasFixedDom_cell64 _ _)) (hasFixedDom_cell64 _ _)

theorem lkRtMetaMem_det_split {rt : BitVec 64} {rm1 rm2 : LkRtMeta} {mF1 mF2 m : Mem 64}
    (h1 : (lkRtMetaMem rt rm1 ⋆ Eq mF1) m) (h2 : (lkRtMetaMem rt rm2 ⋆ Eq mF2) m) :
    mF1 = mF2 :=
  sep_fixedDom_cancel (hasFixedDom_lkRtMetaMem rt rm1) (hasFixedDom_lkRtMetaMem rt rm2) h1 h2

theorem hasFixedDom_lkEnvFullMem (p es cap len tombs : BitVec 64) (qi tl : BitVec 32)
    (ver upEnv upGen : BitVec 64) :
    HasFixedDom (lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen)
      (fun k =>
        ((((((((∃ i < 8, k = p + BitVec.ofNat 64 i) ∨
          (∃ i < 8, k = p + 8#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = p + 16#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = p + 24#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 4, k = p + 32#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 4, k = p + 36#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = p + 40#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = p + 48#64 + BitVec.ofNat 64 i)) ∨
          (∃ i < 8, k = p + 56#64 + BitVec.ofNat 64 i)) := by
  dsimp only [lkEnvFullMem, lkEnvStructMem]
  exact hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 p es) (hasFixedDom_cell64 (p + 8#64) cap))
      (hasFixedDom_cell64 (p + 16#64) len)) (hasFixedDom_cell64 (p + 24#64) tombs))
      (hasFixedDom_cell (t := i32) (p + 32#64) qi)) (hasFixedDom_cell (t := i32) (p + 36#64) tl))
      (hasFixedDom_cell64 (p + 40#64) ver)) (hasFixedDom_cell64 (p + 48#64) upEnv))
      (hasFixedDom_cell64 (p + 56#64) upGen)

theorem hasFixedDom_lkEnvSlots (base : BitVec 64) (slots : List LkEnvSlot) :
    HasFixedDom (lkEnvSlots base slots)
      (fun k => ∃ i < slots.length,
        (((∃ j < 8, k = base + BitVec.ofNat 64 (i * 32) + BitVec.ofNat 64 j) ∨
          (∃ j < 8, k = base + BitVec.ofNat 64 (i * 32) + 8#64 + BitVec.ofNat 64 j)) ∨
          (∃ j < 8, k = base + BitVec.ofNat 64 (i * 32) + 16#64 + BitVec.ofNat 64 j)) ∨
          (∃ j < 8, k = base + BitVec.ofNat 64 (i * 32) + 24#64 + BitVec.ofNat 64 j)) := by
  induction slots generalizing base with
  | nil => intro m hm k; dsimp only [lkEnvSlots] at hm; rw [emp_iff] at hm; subst hm; simp
  | cons s ss ih =>
    intro m hm k
    dsimp only [lkEnvSlots, LkEnvSlot.atPtr] at hm
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hm
    have hS := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 base s.name) (hasFixedDom_cell64 (base + 8#64) s.hash))
      (hasFixedDom_cell64 (base + 16#64) s.cinfo)) (hasFixedDom_cell64 (base + 24#64) s.state)
      m1 hm1 k
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, hS,
      ih (base + 32#64) m2 hm2 k]
    constructor
    · rintro (h0 | ⟨i, hi, hki⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using h0⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rwa [BitVec.add_assoc base, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add, show 32 + i * 32 = (i + 1) * 32 by omega] at hki
    · rintro ⟨i, hi, hki⟩
      cases i with
      | zero => left; simpa using hki
      | succ idx =>
        right; refine ⟨idx, Nat.lt_of_succ_lt_succ hi, ?_⟩
        rwa [BitVec.add_assoc base, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add, show 32 + idx * 32 = (idx + 1) * 32 by omega]

theorem lkEnvSlots_det_split {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {mF1 mF2 m : Mem 64} (hlen : s1.length = s2.length)
    (h1 : (lkEnvSlots base s1 ⋆ Eq mF1) m) (h2 : (lkEnvSlots base s2 ⋆ Eq mF2) m) :
    mF1 = mF2 := by
  have hD1 := hasFixedDom_lkEnvSlots base s1
  have hD2 := hasFixedDom_lkEnvSlots base s2
  rw [hlen] at hD1
  exact sep_fixedDom_cancel hD1 hD2 h1 h2

/-! ### `LkLiveHeapInvCore` Transition Lemmas (`same_live`, `update_hdr`, `alloc`, `rehash`) -/

/-- Preserving `LkLiveHeapInvCore rt H` whenever `MultiHeapInv rt regs live` transitions to
`MultiHeapInv rt regs' live` with unchanged `live` and unchanged complement `Eq mR`. -/
theorem lkLiveHeapInvCore_same_live {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hcore : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    (LkLiveHeapInvCore rt H ⋆ F) m' := by
  obtain ⟨mC, mF, huCF, hdCF, ⟨regs0, live0, rm, addrs, hnd, hdom, hwf, hmC⟩, hFmF⟩ :=
    sep_iff.mp hcore
  have h1 : (MultiHeapInv rt regs0 live0 ⋆
      ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq mF)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm) ⋆
        lkHeapObjsMem H addrs) ⋆ Eq mF) m :=
      sep_iff.mpr ⟨mC, mF, huCF, hdCF, hmC, rfl⟩
    rw [sep_assoc (MultiHeapInv rt regs0 live0), sep_assoc (MultiHeapInv rt regs0 live0)] at t
    exact t
  obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmR0 hm
  obtain ⟨mMH', _, hu', hd', hMH', rfl⟩ := sep_iff.mp hm'
  obtain ⟨mMeta, _, huMF, hdMF, hMeta, rfl⟩ := sep_iff.mp hP0
  have hTop : ((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm ⋆
      lkHeapObjsMem H addrs) ⋆ F) m' := by
    have t : (MultiHeapInv rt regs' live0 ⋆
        ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F)) m' :=
      sep_iff.mpr ⟨mMH', mR0, hu', hd', hMH', sep_iff.mpr ⟨mMeta, mF, huMF, hdMF, hMeta, hFmF⟩⟩
    rw [← sep_assoc (MultiHeapInv rt regs' live0), ← sep_assoc (MultiHeapInv rt regs' live0)] at t
    exact t
  obtain ⟨mC', mF'', huC', hdC', hC', hF''⟩ := sep_iff.mp hTop
  exact sep_iff.mpr ⟨mC', mF'', huC', hdC', ⟨regs', live0, rm, addrs, hnd, hdom, hwf, hC'⟩, hF''⟩

private theorem lkHeapObjsMem_replace_hdr {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {rc' : BitVec 32} :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m mw mR : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o →
      (lkHeapObjsMem H addrs ⋆ F) m →
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m →
      (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw →
      (lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) addrs ⋆ F) mw
  | [], _, _, _, _, _, hmem, _, _, _, _ => by cases hmem
  | a :: as, F, m, mw, mR, hnd, hmem, ho, hsep, hm, hmw => by
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hsep ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hsep
      have hneList : ∀ q ∈ as, q ≠ p := fun q hq heq => hnd'.1 (heq ▸ hq)
      have hRestEq : lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) as =
          lkHeapObjsMem H as := by
        clear hsep hm hmw hnd hmem hnd'
        induction as with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [lkHeapObjsMem]
          rw [LkHeapMap.insert, ite_eq_right (hneList x List.mem_cons_self),
            ih (fun q hq => hneList q (List.mem_cons_of_mem _ hq))]
      rw [LkHeapMap.insert, ite_eq_left rfl, hRestEq]
      dsimp only [LkHeapObj.atPtr] at hsep ⊢
      have h1 : (((o.pay.atPtr p o.cap ⋆ lkHeapObjsMem H as) ⋆ F) ⋆
          LeanObjHdr.bytesRep.atPtr p o.hdr) m := by
        rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p o.hdr)]
        simpa only [sep_assoc] using hsep
      have h2 := sep_hdr_replace h1 hm hmw
      rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' })] at h2
      simpa only [sep_assoc] using h2
    · have hne : a ≠ p := fun heq => hnd'.1 (heq ▸ hmem')
      rw [LkHeapMap.insert, ite_eq_right hne]
      let Pa := match H a with | some o => o.atPtr a | none => fun _ => False
      have hsep' : (lkHeapObjsMem H as ⋆ (Pa ⋆ F)) m := by
        change ((Pa ⋆ lkHeapObjsMem H as) ⋆ F) m at hsep
        rw [sep_comm Pa (lkHeapObjsMem H as), sep_assoc] at hsep
        exact hsep
      have hsub := lkHeapObjsMem_replace_hdr hnd'.2 hmem' ho hsep' hm hmw
      rw [← sep_assoc, sep_comm (lkHeapObjsMem _ as) Pa] at hsub
      exact hsub

/-- Updating `o.hdr.rc` in place (for `lk_inc` or non-freeing `lk_dec`) preserves
`LkLiveHeapInvCore rt H` with any separated frame `F`, producing `H' = H.insert p { o with rc' }`
satisfying `H ⊆_heap H'`. -/
theorem lkLiveHeapInvCore_update_rc {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {rc' : BitVec 32} {F : Mem 64 → Prop} {m mw mR : Mem 64}
    (ho : H p = some o) (hrc' : rc' ≠ 0#32)
    (hcore : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw) :
    (LkLiveHeapInvCore rt (H.insert p { o with hdr := { o.hdr with rc := rc' } }) ⋆ F) mw := by
  obtain ⟨mC, mF, huCF, hdCF, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hmC⟩, hFmF⟩ :=
    sep_iff.mp hcore
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  let Pmh := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm
  have h1 : (lkHeapObjsMem H addrs ⋆ (Pmh ⋆ F)) m := by
    have t : ((Pmh ⋆ lkHeapObjsMem H addrs) ⋆ F) m :=
      sep_iff.mpr ⟨mC, mF, huCF, hdCF, hmC, hFmF⟩
    rw [sep_comm Pmh (lkHeapObjsMem H addrs), sep_assoc] at t
    exact t
  have h2 := lkHeapObjsMem_replace_hdr (rc' := rc') hnd hmem ho h1 hm hmw
  rw [← sep_assoc, sep_comm (lkHeapObjsMem _ addrs) Pmh] at h2
  obtain ⟨mC', mF', hu', hd', hmC', hF'⟩ := sep_iff.mp h2
  refine sep_iff.mpr ⟨mC', mF', hu', hd', ⟨regs, live, rm, addrs, hnd, ?_, ?_, hmC'⟩, hF'⟩
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, hmem]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have w := hwf q o ho
      have hpayWf : o.pay.Wf { o.hdr with rc := rc' } o.cap := by
        cases hp : o.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
      have hcsWf : LkObjCsSzWf { o with hdr := { o.hdr with rc := rc' } } := by
        intro objs sc hp; exact w.2.2.2.2.2.2.1 objs sc hp
      exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1, hpayWf, hcsWf, w.2.2.2.2.2.2.2⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq hq

private theorem lkHeapObjsMem_insert_fresh {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {addrs : List (BitVec 64)} (hni : p ∉ addrs) :
    lkHeapObjsMem (H.insert p o) (p :: addrs) = (o.atPtr p ⋆ lkHeapObjsMem H addrs) := by
  dsimp only [lkHeapObjsMem]; rw [LkHeapMap.insert, ite_eq_left rfl]; congr 1
  induction addrs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ p := fun h => hni (h ▸ List.mem_cons_self)
    dsimp only [lkHeapObjsMem]
    rw [LkHeapMap.insert, ite_eq_right hne, ih (fun h => hni (List.mem_cons_of_mem _ h))]

/-- Fresh object allocation (`live p = none`, `o.hdr.rc ≠ 0`, `o.pay.Wf`, `LkObjCsSzWf`,
no `mpzBuf`) extends `LkLiveHeapInvCore rt H` to `LkLiveHeapInvCore rt (H.insert p o)` while
preserving any separated frame `F` and yielding `H ⊆_heap H.insert p o`. -/
theorem lkLiveHeapInvCore_alloc_obj {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm rm' : LkRtMeta}
    {F : Mem 64 → Prop} {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hrc : o.hdr.rc ≠ 0#32) (hwfO : o.pay.Wf o.hdr o.cap) (hcsO : LkObjCsSzWf o)
    (hmpz : o.pay.mpzBuf? = none) (hfresh : live p = none)
    (hcore : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm' ⋆
      o.atPtr p ⋆ Eq mR) m') :
    H p = none ∧ (LkLiveHeapInvCore rt (H.insert p o) ⋆ F) m' := by
  obtain ⟨mC, mF, huCF, hdCF, ⟨regs0, live0, rm0, addrs, hnd, hdom, hwf, hmC⟩, hFmF⟩ :=
    sep_iff.mp hcore
  have h1 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ (lkHeapObjsMem H addrs ⋆ Eq mF))) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
        lkHeapObjsMem H addrs) ⋆ Eq mF) m :=
      sep_iff.mpr ⟨mC, mF, huCF, hdCF, hmC, rfl⟩
    simpa only [sep_assoc] using t
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r h1
  have hmS : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ Eq mR)) m := by
    simpa only [sep_assoc] using hm
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r hmS
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA0 hmA1
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hPA0
  have rflR : mR0 = mR := lkRtMetaMem_det_split hmR0 hPA1
  subst rflR
  have hHnone : H p = none := by
    cases hhp : H p with
    | none => rfl
    | some o0 =>
      have hl := (hwf p o0 hhp).2.2.2.2.1; rw [hfresh] at hl; cases hl
  have hni : p ∉ addrs := fun hm => by
    obtain ⟨o0, ho0⟩ := (hdom p).mpr hm; rw [hHnone] at ho0; cases ho0
  refine ⟨hHnone, ?_⟩
  obtain ⟨mObs, _, huOF, hdOF, hObs, rfl⟩ := sep_iff.mp hPR0
  have hStep : ((MultiHeapInv rt regs' (live0.insert p o.cap) ⋆ lkRtMetaMem rt rm' ⋆
      (o.atPtr p ⋆ lkHeapObjsMem H addrs)) ⋆ F) m' := by
    have hm'R : (MultiHeapInv rt regs' (live0.insert p o.cap) ⋆
        (lkRtMetaMem rt rm' ⋆ (o.atPtr p ⋆ Eq mR0))) m' := by
      simpa only [sep_assoc] using hm'
    obtain ⟨m1', m2', hu1', hd1', h1', h2'⟩ := sep_iff.mp hm'R
    obtain ⟨m3', m4', hu3', hd3', h3', h4'⟩ := sep_iff.mp h2'
    obtain ⟨m5', _, hu5', hd5', h5', rfl⟩ := sep_iff.mp h4'
    have hComb : (MultiHeapInv rt regs' (live0.insert p o.cap) ⋆
        (lkRtMetaMem rt rm' ⋆ ((o.atPtr p ⋆ lkHeapObjsMem H addrs) ⋆ F))) m' := by
      have hOF : (lkHeapObjsMem H addrs ⋆ F) mR0 := sep_iff.mpr ⟨mObs, mF, huOF, hdOF, hObs, hFmF⟩
      have h56 : (o.atPtr p ⋆ (lkHeapObjsMem H addrs ⋆ F)) m4' :=
        sep_iff.mpr ⟨m5', mR0, hu5', hd5', h5', hOF⟩
      rw [← sep_assoc] at h56
      exact sep_iff.mpr ⟨m1', m2', hu1', hd1', h1', sep_iff.mpr ⟨m3', m4', hu3', hd3', h3', h56⟩⟩
    simpa only [sep_assoc] using hComb
  rw [← lkHeapObjsMem_insert_fresh hni] at hStep
  obtain ⟨mC', mF', hu', hd', hmC', hF'⟩ := sep_iff.mp hStep
  refine sep_iff.mpr ⟨mC', mF', hu', hd', ⟨regs', live0.insert p o.cap, rm', p :: addrs,
    List.nodup_cons.mpr ⟨hni, hnd⟩, ?_, ?_, hmC'⟩, hF'⟩
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact ⟨hp0, hpns, hpal, hrc, AllocMap.insert_self live0 q o.cap, hwfO, hcsO,
        fun _ _ h => by rw [hmpz] at h; cases h⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      have w := hwf q oq hq
      exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
        by rw [AllocMap.insert_ne _ hqp]; exact w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
        fun mpD lcap hmp =>
          let hm0 := w.2.2.2.2.2.2.2 mpD lcap hmp
          have hmpNe : mpD ≠ p := fun heq => by rw [heq, hfresh] at hm0; cases hm0.2.2
          ⟨hm0.1, hm0.2.1, by rw [AllocMap.insert_ne _ hmpNe]; exact hm0.2.2⟩⟩


/-! ## 4. `lk_dec` Preservation (`lkDecRc1`, Sticky-Drop, `LkWorklistDrop` & `OomSafe`) -/

theorem lkRcIsStickyDrop_ne_zero {rc : BitVec 32} (h : lkRcIsStickyDrop rc = true) :
    rc ≠ 0#32 := by
  unfold lkRcIsStickyDrop at h; simp only [decide_eq_true_eq] at h
  intro hz; subst hz; simp at h

theorem lkRcIsStickyDrop_not_lastRef {rc : BitVec 32} (h : lkRcIsStickyDrop rc = true) :
    lkRcIsLastRef rc = false := by
  unfold lkRcIsStickyDrop at h; simp only [decide_eq_true_eq] at h
  have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
  have hlm : lkRcLastMt.toNat = 0xFFFFFFFF := rfl
  unfold lkRcIsLastRef; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨fun he => by subst he; simp at h, fun he => by rw [he, hlm, hsd] at h; omega⟩

theorem lkRcIsStickyDrop_decRc1_eq {hdr : LeanObjHdr} (h : lkRcIsStickyDrop hdr.rc = true) :
    lkDecRc1 hdr = hdr := by
  unfold lkRcIsStickyDrop at h; simp only [decide_eq_true_eq] at h
  unfold lkDecRc1
  have h1 : ¬ (1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31) := by omega
  have h2 : ¬ (lkRcStickyDrop.toNat < hdr.rc.toNat ∧ hdr.rc.toNat < 0xFFFFFFFF) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

theorem lkRcIsStickyDrop_incRcN {hdr : LeanObjHdr} {n : Nat}
    (h : lkRcIsStickyDrop hdr.rc = true) : lkRcIsStickyDrop (lkIncRcN hdr n).rc = true := by
  unfold lkRcIsStickyDrop at h ⊢; simp only [decide_eq_true_eq] at h ⊢
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ hdr.rc = 0#32
  · rw [ite_eq_left h1]; exact h
  rw [ite_eq_right h1, ite_eq_right (by omega : ¬ hdr.rc.toNat < 2 ^ 31)]
  by_cases h2 : hdr.rc.toNat ≤ lkRcSticky.toNat
  · rw [ite_eq_left h2]; exact h
  rw [ite_eq_right h2]
  by_cases h3 : n < hdr.rc.toNat - lkRcSticky.toNat
  · rw [ite_eq_left h3]; dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ite_eq_right h3]; dsimp only; omega

theorem lkDecRc1_never_zero {hdr : LeanObjHdr} (hne : hdr.rc ≠ 0#32) :
    (lkDecRc1 hdr).rc ≠ 0#32 := by
  unfold lkDecRc1
  by_cases h1 : 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31
  · rw [ite_eq_left h1]; dsimp only
    intro hz; have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
    omega
  rw [ite_eq_right h1]
  by_cases h2 : lkRcStickyDrop.toNat < hdr.rc.toNat ∧ hdr.rc.toNat < 0xFFFFFFFF
  · rw [ite_eq_left h2]; dsimp only
    intro hz; have ht := congrArg BitVec.toNat hz
    have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
    omega
  rw [ite_eq_right h2]; exact hne

/-- Heap-preservation with exact capacity preservation (`LkHeapLe` + `o'.cap = o.cap`). -/
@[expose] def LkHeapLeCap (H H' : LkHeapMap) : Prop :=
  ∀ p o, H p = some o →
    ∃ o', H' p = some o' ∧ o'.cap = o.cap ∧
      o'.pay = o.pay ∧ o'.hdr.tag = o.hdr.tag ∧
      o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz

theorem LkHeapLeCap.refl (H : LkHeapMap) : LkHeapLeCap H H :=
  fun _ o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl⟩

theorem LkHeapLeCap.trans {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapLeCap H1 H2) (h23 : LkHeapLeCap H2 H3) : LkHeapLeCap H1 H3 := by
  intro p o h1
  obtain ⟨o2, h2, hc2, hp2, ht2, ho2, hcs2⟩ := h12 p o h1
  obtain ⟨o3, h3, hc3, hp3, ht3, ho3, hcs3⟩ := h23 p o2 h2
  exact ⟨o3, h3, hc3.trans hc2, hp3.trans hp2, ht3.trans ht2, ho3.trans ho2, hcs3.trans hcs2⟩

theorem LkHeapLeCap.to_heapLe {H H' : LkHeapMap} (h : LkHeapLeCap H H') : H ⊆_heap H' := by
  intro p o _ ho; obtain ⟨o', ho', _, hp, ht, hoth, hcs⟩ := h p o ho
  exact ⟨o', ho', hp, ht, hoth, hcs⟩

theorem LkHeapLeCap.csSzWf {H H' : LkHeapMap} (h : LkHeapLeCap H' H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    ∀ p o', H' p = some o' → LkObjCsSzWf o' := by
  intro p o' ho' objs sc hpay
  obtain ⟨o, ho, hcap, hp, _, _, hcsEq⟩ := h p o' ho'
  have w := hcs p o ho objs sc (hp ▸ hpay)
  rw [← hcap, ← hcsEq]; exact w

/-- Exact sticky-drop survival predicate: every sticky-drop object in `H` remains identical in
`H'`. -/
@[expose] def StickySurvives (H H' : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → lkRcIsStickyDrop o.hdr.rc = true → H' p = some o

theorem StickySurvives.refl (H : LkHeapMap) : StickySurvives H H := fun _ _ h _ => h

theorem StickySurvives.trans {H1 H2 H3 : LkHeapMap}
    (h12 : StickySurvives H1 H2) (h23 : StickySurvives H2 H3) : StickySurvives H1 H3 :=
  fun p o h1 hs => h23 p o (h12 p o h1 hs) hs

private theorem lkDecChildStep_sticky_and_rev {H Hq H' Hq' : LkHeapMap} {Hp : LkPersistMap}
    {Q Q' : List (BitVec 64)} {c : BitVec 64}
    (hstep : lkDecChildStep H Hq Hp Q c = some (H', Q', Hq')) :
    LkHeapLeCap H' H ∧ StickySurvives H H' := by
  unfold lkDecChildStep at hstep
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at hstep; injection hstep with hp; cases hp
    exact ⟨LkHeapLeCap.refl H, StickySurvives.refl H⟩
  rw [ite_eq_right h0] at hstep
  cases hpc : Hp c with
  | some _ =>
    rw [hpc] at hstep; injection hstep with hp; cases hp
    exact ⟨LkHeapLeCap.refl H, StickySurvives.refl H⟩
  | none =>
    rw [hpc] at hstep
    cases hhc : H c with
    | none => rw [hhc] at hstep; cases hstep
    | some eo =>
      rw [hhc] at hstep; dsimp only at hstep
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at hstep; injection hstep with hp; cases hp
        refine ⟨fun p o hp => ?_, fun p o hp hst => ?_⟩
        · by_cases hpc' : p = c
          · subst hpc'; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc', ↓reduceIte] at hp
            exact ⟨o, hp, rfl, rfl, rfl, rfl, rfl⟩
        · have hne : p ≠ c := fun he => by
            subst he; rw [hhc] at hp; injection hp with heq; subst heq
            rw [lkRcIsStickyDrop_not_lastRef hst] at hlr; cases hlr
          simp [LkHeapMap.erase, hne, hp]
      · rw [ite_eq_right hlr] at hstep; injection hstep with hp; cases hp
        refine ⟨fun p o hp => ?_, fun p o hp hst => ?_⟩
        · unfold LkHeapMap.decSharedAt at hp; rw [hhc] at hp
          by_cases hpc' : p = c
          · subst hpc'; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            have hfl : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧ (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
                (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
              unfold lkDecRc1; split
              · exact ⟨rfl, rfl, rfl⟩
              · split <;> exact ⟨rfl, rfl, rfl⟩
            exact ⟨eo, hhc, rfl, rfl, hfl.1.symm, hfl.2.1.symm, hfl.2.2.symm⟩
          · simp only [LkHeapMap.insert, hpc', ↓reduceIte] at hp
            exact ⟨o, hp, rfl, rfl, rfl, rfl, rfl⟩
        · unfold LkHeapMap.decSharedAt; rw [hhc]
          by_cases hpc' : p = c
          · subst hpc'; rw [hhc] at hp; injection hp with heq; subst heq
            simp [LkHeapMap.insert, lkRcIsStickyDrop_decRc1_eq hst]
          · simp [LkHeapMap.insert, hpc', hp]

private theorem lkDecChildrenSteps_sticky_and_rev {Hp : LkPersistMap} :
    ∀ {cs : List (BitVec 64)} {H Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)},
      lkDecChildrenSteps Hp H Q Hq cs = some (H', Q', Hq') →
      LkHeapLeCap H' H ∧ StickySurvives H H'
  | [], _, _, _, _, _, _, h => by
    unfold lkDecChildrenSteps at h; injection h with hp; cases hp
    exact ⟨LkHeapLeCap.refl _, StickySurvives.refl _⟩
  | c :: cs, H, Hq, H', Hq', Q, Q', h => by
    unfold lkDecChildrenSteps at h
    cases hs : lkDecChildStep H Hq Hp Q c with
    | none => rw [hs] at h; cases h
    | some st =>
      rcases st with ⟨H1, Q1, Hq1⟩; rw [hs] at h
      obtain ⟨r1, s1⟩ := lkDecChildStep_sticky_and_rev hs
      obtain ⟨r2, s2⟩ := lkDecChildrenSteps_sticky_and_rev h
      exact ⟨r2.trans r1, s1.trans s2⟩

private theorem lkWorklistDropN_sticky_and_rev {Hp : LkPersistMap} :
    ∀ {steps : Nat} {cur : BitVec 64} {o_cur : LkHeapObj} {H Hq H_end : LkHeapMap}
      {Q : List (BitVec 64)} {maxStack : Nat},
      LkWorklistDropN Hp steps cur o_cur H Q Hq maxStack H_end →
      LkHeapLeCap H_end H ∧ StickySurvives H H_end
  | _, _, _, _, _, _, _, _, .done hcs => lkDecChildrenSteps_sticky_and_rev hcs
  | _, _, _, _, _, _, _, _, .step hcs _ _ hrest =>
    let ⟨r1, s1⟩ := lkDecChildrenSteps_sticky_and_rev hcs
    let ⟨r2, s2⟩ := lkWorklistDropN_sticky_and_rev hrest
    ⟨r2.trans r1, s1.trans s2⟩

/-- Simultaneous reverse monotonicity (`LkHeapLeCap H_end H`) and exact sticky-drop survival
(`StickySurvives H H_end`) for `LkWorklistDrop` (freeing a `rc = 1` temporary `p`). -/
theorem lkWorklistDrop_sticky_and_rev {Hp : LkPersistMap} {p : BitVec 64} {eo : LkHeapObj}
    {H H_end : LkHeapMap} {maxStack : Nat}
    (hp : H p = some eo) (hlr : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDrop Hp p eo (H.erase p) [] LkHeapMap.empty maxStack H_end) :
    LkHeapLeCap H_end H ∧ StickySurvives H H_end := by
  obtain ⟨steps, hdn⟩ := hdrop
  obtain ⟨hr, hs⟩ := lkWorklistDropN_sticky_and_rev hdn
  have herRev : LkHeapLeCap (H.erase p) H := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.erase] at hq
    · simp only [LkHeapMap.erase, hqp, ↓reduceIte] at hq
      exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl⟩
  have herSurv : StickySurvives H (H.erase p) := fun q o hq hst => by
    have hne : q ≠ p := fun he => by
      subst he; rw [hp] at hq; injection hq with heq; subst heq
      rw [lkRcIsStickyDrop_not_lastRef hst] at hlr; cases hlr
    simp [LkHeapMap.erase, hne, hq]
  exact ⟨hr.trans herRev, herSurv.trans hs⟩

private theorem lkDecChildOomPost_mono {H Hq : LkHeapMap} {Hp : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildOomPost H Hq Hp Q c P1)
    (himp : ∀ H1 Q1 Hq1, LkHeapLeCap H1 H → StickySurvives H H1 → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildOomPost H Hq Hp Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; exact himp H Q Hq (LkHeapLeCap.refl H) (StickySurvives.refl H) h
  rw [ite_eq_right h0] at h ⊢
  cases hpc : Hp c with
  | some _ =>
    simp only [hpc] at h ⊢
    exact himp H Q Hq (LkHeapLeCap.refl H) (StickySurvives.refl H) h
  | none =>
    simp only [hpc] at h ⊢
    cases hhc : H c with
    | none => simp only [hhc] at h ⊢
    | some eo =>
      simp only [hhc] at h ⊢
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at h ⊢
        refine ⟨himp _ _ _ ?_ ?_ h.1, himp _ _ _ ?_ ?_ h.2⟩
        · intro q o hq; by_cases hqc : q = c
          · subst hqc; simp [LkHeapMap.erase] at hq
          · simp only [LkHeapMap.erase, hqc, ↓reduceIte] at hq
            exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl⟩
        · intro q o hq hst
          have hne : q ≠ c := fun he => by
            subst he; rw [hhc] at hq; injection hq with heq; subst heq
            rw [lkRcIsStickyDrop_not_lastRef hst] at hlr; cases hlr
          simp [LkHeapMap.erase, hne, hq]
        · intro q o hq; by_cases hqc : q = c
          · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact ⟨eo, hhc, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
            exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl⟩
        · intro q o hq hst
          have hne : q ≠ c := fun he => by
            subst he; rw [hhc] at hq; injection hq with heq; subst heq
            rw [lkRcIsStickyDrop_not_lastRef hst] at hlr; cases hlr
          simp [LkHeapMap.insert, hne, hq]
      · rw [ite_eq_right hlr] at h ⊢
        refine himp _ _ _ ?_ ?_ h
        · intro q o hq; unfold LkHeapMap.decSharedAt at hq; rw [hhc] at hq
          by_cases hqc : q = c
          · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
            have hfl : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧ (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
                (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
              unfold lkDecRc1; split
              · exact ⟨rfl, rfl, rfl⟩
              · split <;> exact ⟨rfl, rfl, rfl⟩
            exact ⟨eo, hhc, rfl, rfl, hfl.1.symm, hfl.2.1.symm, hfl.2.2.symm⟩
          · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
            exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl⟩
        · intro q o hq hst; unfold LkHeapMap.decSharedAt; rw [hhc]
          by_cases hqc : q = c
          · subst hqc; rw [hhc] at hq; injection hq with heq; subst heq
            simp [LkHeapMap.insert, lkRcIsStickyDrop_decRc1_eq hst]
          · simp [LkHeapMap.insert, hqc, hq]

private theorem lkDecChildrenOomPost_mono {Hp : LkPersistMap} :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkDecChildrenOomPost Hp H Q Hq cs P1 →
      (∀ H1 Q1 Hq1, LkHeapLeCap H1 H → StickySurvives H H1 → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) →
      LkDecChildrenOomPost Hp H Q Hq cs P2
  | [], _, _, _, _, _, h, himp => himp _ _ _ (LkHeapLeCap.refl _) (StickySurvives.refl _) h
  | _ :: _, _, _, _, _, _, h, himp =>
    lkDecChildOomPost_mono h fun _ _ _ hr1 hs1 hrest =>
      lkDecChildrenOomPost_mono hrest fun _ _ _ hr2 hs2 hp =>
        himp _ _ _ (hr2.trans hr1) (hs1.trans hs2) hp

private theorem lkWorklistDropOomSafe_strengthen {Hp : LkPersistMap} :
    ∀ {steps : Nat} {PostH : LkHeapMap → Prop} {cur : BitVec 64} {o_cur : LkHeapObj}
      {H Hq : LkHeapMap} {Q : List (BitVec 64)},
      LkWorklistDropOomSafe Hp PostH steps cur o_cur H Q Hq →
      LkWorklistDropOomSafe Hp
        (fun H' => PostH H' ∧ LkHeapLeCap H' H ∧ StickySurvives H H')
        steps cur o_cur H Q Hq
  | 0, _, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono h fun _ _ _ hr hs ⟨hq, hqe, hp⟩ => ⟨hq, hqe, hp, hr, hs⟩
  | _ + 1, _, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono h fun _ _ _ hr hs hbr => by
      rcases hbr with ⟨hq, hqe, hp⟩ | ⟨Q1', nxt, o_nxt, rfl, hqn, hrest⟩
      · exact Or.inl ⟨hq, hqe, hp, hr, hs⟩
      · right; refine ⟨Q1', nxt, o_nxt, rfl, hqn, ?_⟩
        have hs1 := lkWorklistDropOomSafe_strengthen hrest
        clear hrest
        revert hs1
        -- Monotonicity of PostH in LkWorklistDropOomSafe
        have hPostMono : ∀ {k : Nat} {P1 P2 : LkHeapMap → Prop} {c0 : BitVec 64} {oc0 : LkHeapObj}
            {H0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)},
            (∀ H', P1 H' → P2 H') →
            LkWorklistDropOomSafe Hp P1 k c0 oc0 H0 Q0 Hq0 →
            LkWorklistDropOomSafe Hp P2 k c0 oc0 H0 Q0 Hq0 := by
          intro k; induction k with
          | zero =>
            intro _ _ _ _ _ _ _ himp h0
            exact lkDecChildrenOomPost_mono h0 fun _ _ _ _ _ ⟨a, b, c⟩ => ⟨a, b, himp _ c⟩
          | succ k' ih =>
            intro _ _ _ _ _ _ _ himp h0
            exact lkDecChildrenOomPost_mono h0 fun _ _ _ _ _ hbr' => by
              rcases hbr' with ⟨a, b, c⟩ | ⟨q', nx, onx, e, hq', hr'⟩
              · exact Or.inl ⟨a, b, himp _ c⟩
              · exact Or.inr ⟨q', nx, onx, e, hq', ih himp hr'⟩
        exact hPostMono fun _ ⟨hp', hr', hs'⟩ => ⟨hp', hr'.trans hr, hs.trans hs'⟩

/-- Strengthen `LkWorklistDropOomSafe` with simultaneous reverse monotonicity (`LkHeapLeCap H' H`)
and exact sticky-drop survival (`StickySurvives H H'`). -/
theorem lkWorklistDropOomSafe_sticky_and_rev {Hp : LkPersistMap} {PostH : LkHeapMap → Prop}
    {steps : Nat} {p : BitVec 64} {eo : LkHeapObj} {H : LkHeapMap}
    (hp : H p = some eo) (hlr : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDropOomSafe Hp PostH steps p eo (H.erase p) [] LkHeapMap.empty) :
    LkWorklistDropOomSafe Hp
      (fun H' => PostH H' ∧ LkHeapLeCap H' H ∧ StickySurvives H H')
      steps p eo (H.erase p) [] LkHeapMap.empty := by
  have herRev : LkHeapLeCap (H.erase p) H := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.erase] at hq
    · simp only [LkHeapMap.erase, hqp, ↓reduceIte] at hq
      exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl⟩
  have herSurv : StickySurvives H (H.erase p) := fun q o hq hst => by
    have hne : q ≠ p := fun he => by
      subst he; rw [hp] at hq; injection hq with heq; subst heq
      rw [lkRcIsStickyDrop_not_lastRef hst] at hlr; cases hlr
    simp [LkHeapMap.erase, hne, hq]
  have h1 := lkWorklistDropOomSafe_strengthen hdrop
  have hPostMono : ∀ {k : Nat} {P1 P2 : LkHeapMap → Prop} {c0 : BitVec 64} {oc0 : LkHeapObj}
      {H0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)},
      (∀ H', P1 H' → P2 H') →
      LkWorklistDropOomSafe Hp P1 k c0 oc0 H0 Q0 Hq0 →
      LkWorklistDropOomSafe Hp P2 k c0 oc0 H0 Q0 Hq0 := by
    intro k; induction k with
    | zero =>
      intro _ _ _ _ _ _ _ himp h0
      exact lkDecChildrenOomPost_mono h0 fun _ _ _ _ _ ⟨a, b, c⟩ => ⟨a, b, himp _ c⟩
    | succ k' ih =>
      intro _ _ _ _ _ _ _ himp h0
      exact lkDecChildrenOomPost_mono h0 fun _ _ _ _ _ hbr' => by
        rcases hbr' with ⟨a, b, c⟩ | ⟨q', nx, onx, e, hq', hr'⟩
        · exact Or.inl ⟨a, b, himp _ c⟩
        · exact Or.inr ⟨q', nx, onx, e, hq', ih himp hr'⟩
  exact hPostMono (fun _ ⟨hp', hr', hs'⟩ => ⟨hp', hr'.trans herRev, herSurv.trans hs'⟩) h1

/-! ## 3. Concrete C0-Faithful Specs for `lkAddDeclIndFullExterns` & Layer-3 Unwrappers -/

/-- Concrete C0-faithful spec for `lk_expr_check_structural(rt, e)` (`Env/Environment.lean:1025`):
allocates/frees only temporary `vis`/`stk` inside `MultiHeapInv rt regs live`, preserving `live`
and the entire complement `Eq mR` via `SameRegionsGeom regs regs'`. -/
@[expose] def lkExprCheckStructuralSpec : Spec [i64, i64] [i32] :=
  fun (rt, _e, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m1 : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m1 →
        Q (rc, ()) m1

/-- Concrete C0-faithful spec for `lk_env_update_clean_single(rt, pool, env, cinfo)`
(`Env/Std3CleanCacheC0.lean:1139`): runs read-only/scratch `MultiHeapInv` checks (`live` & `Eq mR`
preserved) and either returns `0#32` or tail-calls `Env.Std3CleanCacheWp.lkEnvSetEntryCleanSpec`.
-/
@[expose] def lkEnvUpdateCleanSingleSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, _cinfo, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      ∀ (regs' : List RegionEntry) (m1 : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m1 →
        Q (0#32, ()) m1 ∨
        ∃ nm : BitVec 64,
          lkEnvSetEntryCleanSpec (pool, env, nm, ()) m1 Q (fun _ _ _ _ => False)

/-- Concrete C0-faithful local-env spec for `lk_env_find_rt(rt, pool, env, name)`
(`Env/Environment.lean:622`) on strictly local `LkEnv` (`upstream_env = 0#64`): read-only linear
probe matching `lkEnvFindRawSpec`. -/
@[expose] def lkEnvFindRtLocalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, pool, env, name, ()) m Q _ =>
    lkEnvFindRawSpec (pool, env, name, ()) m Q (fun _ _ _ _ => False)

/-- Concrete `Γext` contract for the 3 externs called by non-inductive `lk_env_add_decl` inside
`lkAddDeclIndFullMod`: `lk_expr_check_structural`, `lk_env_update_clean_single`, and
`lk_env_find_rt`. -/
structure AddDeclCoreExtCompat (Γext : Env) : Prop where
  struct_sound :
    ∀ {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      Γext "lk_expr_check_structural" t2 [i32] (rt, e, ()) m Q (fun _ _ _ _ => False) →
      ∃ Q', lkExprCheckStructuralSpec (rt, e, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m'
  clean_upd_sound :
    ∀ {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      Γext "lk_env_update_clean_single" t4 [i32] (rt, pool, env, ci, ()) m Q
        (fun _ _ _ _ => False) →
      ∃ Q', lkEnvUpdateCleanSingleSpec (rt, pool, env, ci, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m'
  find_rt_sound :
    ∀ {rt pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      Γext "lk_env_find_rt" t4 t1 (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False) →
      ∃ Q', lkEnvFindRtLocalSpec (rt, pool, env, nm, ()) m Q' (fun _ _ _ _ => False) ∧
        ∀ r m', Q' r m' → Q r m'
  struct_enter :
    ∀ {rt e : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      lkExprCheckStructuralSpec (rt, e, ()) m Q (fun _ _ _ _ => False) →
      Γext "lk_expr_check_structural" t2 [i32] (rt, e, ()) m Q (fun _ _ _ _ => False)
  clean_upd_enter :
    ∀ {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      lkEnvUpdateCleanSingleSpec (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False) →
      Γext "lk_env_update_clean_single" t4 [i32] (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False)
  find_rt_enter :
    ∀ {rt pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      lkEnvFindRtLocalSpec (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False) →
      Γext "lk_env_find_rt" t4 t1 (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False)

/-- Canonical `Γext` satisfying `AddDeclCoreExtCompat` unconditionally! -/
@[expose] def canonicalAddDeclCoreExt : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = "lk_expr_check_structural" ∧ as = [i64, i64] ∧ bs = [i32] then
      lkExprCheckStructuralSpec (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = "lk_env_update_clean_single" ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
      lkEnvUpdateCleanSingleSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else if h3 : f = "lk_env_find_rt" ∧ as = [i64, i64, i64, i64] ∧ bs = [i64] then
      lkEnvFindRtLocalSpec (h3.2.1 ▸ xs) m (h3.2.2 ▸ Q) X
    else False

theorem canonicalAddDeclCoreExt_compat : AddDeclCoreExtCompat canonicalAddDeclCoreExt where
  struct_sound h := by
    dsimp only [canonicalAddDeclCoreExt] at h; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at h
    exact ⟨_, h, fun _ _ hx => hx⟩
  clean_upd_sound h := by
    dsimp only [canonicalAddDeclCoreExt] at h
    rw [dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_left ⟨rfl, rfl, rfl⟩] at h
    exact ⟨_, h, fun _ _ hx => hx⟩
  find_rt_sound h := by
    dsimp only [canonicalAddDeclCoreExt] at h
    rw [dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_left ⟨rfl, rfl, rfl⟩] at h
    exact ⟨_, h, fun _ _ hx => hx⟩
  struct_enter h := by
    dsimp only [canonicalAddDeclCoreExt]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  clean_upd_enter h := by
    dsimp only [canonicalAddDeclCoreExt]
    rw [dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h
  find_rt_enter h := by
    dsimp only [canonicalAddDeclCoreExt]
    rw [dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_right (by intro hx; exact absurd hx.1 (by decide)),
      dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h

private theorem ofTable_notin_base :
    ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      f ∉ tbl.map (·.name) → Env.ofTable tbl f as bs xs m0 Q0 X0 → False
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, _, _, hni, Or.inl ⟨⟨h1, _, _⟩, _⟩ => hni (by simp [h1])
  | _ :: _, _, _, _, _, _, _, _, hni, Or.inr ⟨_, h2⟩ =>
      ofTable_notin_base (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

private theorem ofTable_app_or_base :
    ∀ {t1 t2 : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
      {m0 : Mem 64} {Q0 : Post bs} {X0 : XPost},
      Env.ofTable (t1 ++ t2) f as bs xs m0 Q0 X0 →
      Env.ofTable t1 f as bs xs m0 Q0 X0 ∨ Env.ofTable t2 f as bs xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, _, h => Or.inr h
  | _ :: _, _, _, _, _, _, _, _, _, Or.inl h1 => Or.inl (Or.inl h1)
  | _ :: _, _, _, _, _, _, _, _, _, Or.inr ⟨hne, h2⟩ =>
      match ofTable_app_or_base h2 with
      | Or.inl h1' => Or.inl (Or.inr ⟨hne, h1'⟩)
      | Or.inr h2' => Or.inr h2'

private theorem ofTable_at_base :
    ∀ {pre post : List SpecEntry} {e : SpecEntry} {xs : Tup Val e.as} {m0 : Mem 64}
      {Q0 : Post e.rs} {X0 : XPost}, e.name ∉ pre.map (·.name) →
      Env.ofTable (pre ++ e :: post) e.name e.as e.rs xs m0 Q0 X0 → e.eff xs m0 Q0 X0
  | [], _, _, _, _, _, _, _, Or.inl ⟨⟨_, _, _⟩, hc⟩ => hc
  | [], _, _, _, _, _, _, _, Or.inr ⟨hne, _⟩ => False.elim (hne ⟨rfl, rfl, rfl⟩)
  | _ :: _, _, _, _, _, _, _, hni, Or.inl ⟨⟨h1, _, _⟩, _⟩ => False.elim (hni (by simp [h1]))
  | _ :: _, _, _, _, _, _, _, hni, Or.inr ⟨_, h2⟩ =>
      ofTable_at_base (fun hm => hni (List.mem_cons_of_mem _ hm)) h2

/-- Generic unwrapper for any extern `f ∉ lkAddDeclIndFullFns.map Fn.name` inside
`cSpec (lkFullLayer3Base Γext Ψ ro)`. -/
theorem lkFullLayer3Base_unwrap_extern {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (h1 : f ∉ lkCoreFullCertSpecs.map (·.name))
    (h2 : f ∉ lkStd3CleanFlagsCertSpecs.map (·.name))
    (h3 : f ∉ lkLocalCtxValidateCertSpecs.map (·.name))
    (h4 : f ∉ lkQuotBuildCertSpecs.map (·.name))
    (h5 : f ∉ lkAddDeclChecksCertSpecs.map (·.name))
    (h6 : f ∉ lkIndWp4CertSpecs.map (·.name))
    (hI : f ∉ lkIndOwnNames)
    (hI4 : f ∉ lkIndWp4CertMod.fns.map Fn.name)
    (hN : f ∉ lkIndNested_fns.map Fn.name)
    (hCall : cSpec (lkFullLayer3Base Γext Ψ ro) f as bs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post bs, Γext f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  rcases hCall with ⟨Q0, ⟨Q1, X1, hL2, hQ1, hX1⟩, hQ0⟩
  have rflX1 : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst rflX1
  have hL1 : ∃ Q2 : Post bs,
      lkFullLayer1Env Γext Ψ ro f as bs xs m Q2 (fun _ _ _ _ => False) ∧
      ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL2 with h1' | hNest
    · exact ⟨Q1, h1', fun _ _ hx => hx⟩
    · dsimp only [lkIndNestedAllEnv] at hNest
      have hniN : f ∉ (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; exact hN
      rw [Env.InductiveNestedWp2.envFold_notin _ _ f as bs hniN] at hNest
      rcases hNest with ⟨Q2, ⟨_, h1'⟩, hQ2⟩; exact ⟨Q2, h1', hQ2⟩
  rcases hL1 with ⟨Q2, h1', hQ2⟩
  have hB0 : ∃ Q3 : Post bs,
      lkFullBase0Env Γext f as bs xs m Q3 (fun _ _ _ _ => False) ∧
      ∀ r m', Q3 r m' → Q2 r m' := by
    rcases h1' with hb0 | hInd
    · exact ⟨Q2, hb0, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hInd
      have hniI : f ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; exact hI
      rw [Env.InductiveWp5.envFold_notin _ _ f as bs hniI] at hInd
      dsimp only [lkIndBaseEnv] at hInd
      rw [ite_eq_right hI, ite_eq_right hI4] at hInd
      rcases hInd with ⟨Q3, hb0, hQ3⟩; exact ⟨Q3, hb0, hQ3⟩
  rcases hB0 with ⟨Q3, hb0, hQ3⟩
  rcases hb0 with hc | he | hl | hq | ha | hi | ⟨_, hExt⟩
  · exact False.elim (ofTable_notin_base h1 hc)
  · exact False.elim (ofTable_notin_base h2 he)
  · exact False.elim (ofTable_notin_base h3 hl)
  · exact False.elim (ofTable_notin_base h4 hq)
  · exact False.elim (ofTable_notin_base h5 ha)
  · exact False.elim (ofTable_notin_base h6 hi)
  · exact ⟨Q3, hExt, fun r m' h => hQ0 r m' (hQ1 r m' (hQ2 r m' (hQ3 r m' h)))⟩

/-- Generic entry into `cSpec (lkFullLayer3Base Γext Ψ ro)` for any extern
`f ∉ lkAddDeclIndFullFns`. -/
theorem lkFullLayer3Base_enter_extern {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hni : f ∉ lkAddDeclIndFullFns.map Fn.name)
    (hExt : Γext f as bs xs m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base Γext Ψ ro) f as bs xs m Q (fun _ _ _ _ => False) :=
  ⟨Q, ⟨Q, fun _ _ _ _ => False,
    Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hni, hExt⟩))))))),
    fun _ _ hx => hx, fun _ _ _ _ hf => hf⟩, fun _ _ hx => hx⟩

/-- Unwrap `cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv"` directly to `lkExprEqvSpec`. -/
theorem lkFullLayer3Base_unwrap_expr_eqv {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool a b : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hCall : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32]
      (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32],
      lkExprEqvSpec (rt, pool, a, b, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hCall with ⟨Q0, ⟨Q1, X1, hL2, hQ1, hX1⟩, hQ0⟩
  have rflX1 : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst rflX1
  have hL1 : ∃ Q2 : Post [i32],
      lkFullLayer1Env Γext Ψ ro "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q2
        (fun _ _ _ _ => False) ∧ ∀ r m', Q2 r m' → Q1 r m' := by
    rcases hL2 with h1 | hN
    · exact ⟨Q1, h1, fun _ _ hx => hx⟩
    · dsimp only [lkIndNestedAllEnv] at hN
      have hniN : "lk_expr_eqv" ∉ (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndNestedAllSteps (Ψ ro)).map (·.fn.name) = lkIndNested_fns.map Fn.name := by
          change (lkIndNestedAllSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveNestedWp2.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [Env.InductiveNestedWp2.envFold_notin _ _ "lk_expr_eqv" t4 [i32] hniN] at hN
      rcases hN with ⟨Q2, ⟨_, h1⟩, hQ2⟩; exact ⟨Q2, h1, hQ2⟩
  rcases hL1 with ⟨Q2, h1, hQ2⟩
  have hB0 : ∃ Q3 : Post [i32],
      lkFullBase0Env Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q3
        (fun _ _ _ _ => False) ∧ ∀ r m', Q3 r m' → Q2 r m' := by
    rcases h1 with hb0 | hI
    · exact ⟨Q2, hb0, fun _ _ hx => hx⟩
    · dsimp only [lkIndFullEnv] at hI
      have hniI : "lk_expr_eqv" ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := by
        have hEq : (lkIndSteps (Ψ ro)).map (·.fn.name) = lkIndOwnNames := by
          change (lkIndSteps (Ψ ro)).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
          rw [← List.map_map]; rfl
        rw [hEq]; decide
      rw [Env.InductiveWp5.envFold_notin _ _ "lk_expr_eqv" t4 [i32] hniI] at hI
      dsimp only [lkIndBaseEnv] at hI
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hI
      rcases hI with ⟨Q3, hb0, hQ3⟩; exact ⟨Q3, hb0, hQ3⟩
  rcases hB0 with ⟨Q3, hb0, hQ3⟩
  rcases hb0 with hc | he | hl | hq | ha | hi | ⟨hni, _⟩
  · dsimp only [lkCoreFullCertEnv, lkCoreFullCertSpecs] at hc
    rcases ofTable_app_or_base hc with h1234 | h5
    · rcases ofTable_app_or_base h1234 with h123 | h4
      · rcases ofTable_app_or_base h123 with h12 | h3
        · rcases ofTable_app_or_base h12 with h1' | h2'
          · exact False.elim (ofTable_notin_base (by decide) h1')
          · exact False.elim (ofTable_notin_base (by decide) h2')
        · have hsp : lkCoreAlgBaseSpecs = lkCoreAlgBaseSpecs.take 26 ++
              ⟨"lk_expr_eqv", t4, [i32], lkExprEqvSpec, false⟩ ::
                lkCoreAlgBaseSpecs.drop 27 := rfl
          rw [hsp] at h3
          exact ⟨Q3, ofTable_at_base (by decide) h3,
            fun r m' h => hQ0 r m' (hQ1 r m' (hQ2 r m' (hQ3 r m' h)))⟩
      · exact False.elim (ofTable_notin_base (by decide) h4)
    · exact False.elim (ofTable_notin_base (by decide) h5)
  · exact False.elim (ofTable_notin_base (by decide) he)
  · exact False.elim (ofTable_notin_base (by decide) hl)
  · exact False.elim (ofTable_notin_base (by decide) hq)
  · exact False.elim (ofTable_notin_base (by decide) ha)
  · exact False.elim (ofTable_notin_base (by decide) hi)
  · exact False.elim (hni (by decide))

/-- Enter `cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv"` directly from `lkExprEqvSpec`. -/
theorem lkFullLayer3Base_enter_expr_eqv {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool a b : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkExprEqvSpec (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32]
      (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hSat : lkCoreFullCertEnv.Sat lkCoreFullCertSpecs :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkCoreFullCertMod_checkAcyclicTrie
      (by have h' := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h'))
  have hMem : ⟨"lk_expr_eqv", t4, [i32], lkExprEqvSpec, false⟩ ∈ lkCoreFullCertSpecs := by
    dsimp only [lkCoreFullCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_of_getElem? (i := 26) rfl)))
  have hCore := Env.Sat.has_of_noExit_false hSat hMem rfl (rt, pool, a, b, ()) m Q
    (fun _ _ _ _ => False) h
  exact ⟨Q, ⟨Q, fun _ _ _ _ => False, Or.inl (Or.inl (Or.inl hCore)),
    fun _ _ hx => hx, fun _ _ _ _ hf => hf⟩, fun _ _ hx => hx⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sep_dom_eq_cancel
#assert_std3 sep_cell64_replace
#assert_std3 sep_hdr_replace
#assert_std3 sep_tighten_r
#assert_std3 HasFixedDom
#assert_std3 hasFixedDom_emp
#assert_std3 hasFixedDom_bytes
#assert_std3 hasFixedDom_cell
#assert_std3 hasFixedDom_cell64
#assert_std3 hasFixedDom_region
#assert_std3 hasFixedDom_sep
#assert_std3 hasFixedDom_array
#assert_std3 hasFixedDom_array64
#assert_std3 sep_fixedDom_cancel
#assert_std3 multiHeapInv_det_split
#assert_std3 hasFixedDom_lkRtMetaMem
#assert_std3 lkRtMetaMem_det_split
#assert_std3 hasFixedDom_lkEnvFullMem
#assert_std3 hasFixedDom_lkEnvSlots
#assert_std3 lkEnvSlots_det_split
#assert_std3 lkLiveHeapInvCore_same_live
#assert_std3 lkLiveHeapInvCore_update_rc
#assert_std3 lkLiveHeapInvCore_alloc_obj
#assert_std3 lkRcIsStickyDrop_ne_zero
#assert_std3 lkRcIsStickyDrop_not_lastRef
#assert_std3 lkRcIsStickyDrop_decRc1_eq
#assert_std3 lkRcIsStickyDrop_incRcN
#assert_std3 lkDecRc1_never_zero
#assert_std3 LkHeapLeCap
#assert_std3 LkHeapLeCap.refl
#assert_std3 LkHeapLeCap.trans
#assert_std3 LkHeapLeCap.to_heapLe
#assert_std3 LkHeapLeCap.csSzWf
#assert_std3 StickySurvives
#assert_std3 StickySurvives.refl
#assert_std3 StickySurvives.trans
#assert_std3 lkWorklistDrop_sticky_and_rev
#assert_std3 lkWorklistDropOomSafe_sticky_and_rev
#assert_std3 lkExprCheckStructuralSpec
#assert_std3 lkEnvUpdateCleanSingleSpec
#assert_std3 lkEnvFindRtLocalSpec
#assert_std3 AddDeclCoreExtCompat
#assert_std3 canonicalAddDeclCoreExt
#assert_std3 canonicalAddDeclCoreExt_compat
#assert_std3 lkFullLayer3Base_unwrap_extern
#assert_std3 lkFullLayer3Base_enter_extern
#assert_std3 lkFullLayer3Base_unwrap_expr_eqv
#assert_std3 lkFullLayer3Base_enter_expr_eqv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
