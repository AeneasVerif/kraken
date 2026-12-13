/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeAcbCore
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import Init.Omega

/-!
# Leaf `Spec.roLiftMask` Bridges & Byte-Copy Builders (`Proofs/CaDepsBridgeAcbArith.lean`)

Companion module to `CaDepsBridgeAcb.lean` containing:
* Byte-copy & `RoCfg` builders (`copyBytesAt`, `acbReads_copy_at`, `bigRatReads_copy_at`,
  `acbReads_pair_copy`, `acbSlot_ne_acbAt`).
* All `67` leaf `Spec.Le (Spec.roLiftMask S mask) S` bridges for `BigNumOom`, `Mag`, `ArfOom`,
  `ArbFull`, and `AcbFull`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC

/-! ## 2. Byte-Copy Builders, `loadVal_ro_arg`, & `roLift_sep_ext` -/

@[expose] public def copyBytesAt (mR : Mem 64) (pR pC : BitVec 64) (sz : Nat) : Mem 64 :=
  ((List.range sz).map (fun j => (mR[pR + BitVec.ofNat 64 j]?).getD 0)).At pC

private theorem copyBytesAt_dom (mR : Mem 64) (pR pC : BitVec 64) (sz : Nat) :
    ∀ k, k ∈ copyBytesAt mR pR pC sz ↔ inByteIv pC sz k := fun k => by
  unfold copyBytesAt; rw [mem_At_iff, List.length_map, List.length_range]; rfl

private theorem copyBytesAt_getElem? {mR : Mem 64} {pR pC : BitVec 64} {sz : Nat}
    (hsz : sz ≤ 2 ^ 64) (hmap : ∀ j < sz, (mR[pR + BitVec.ofNat 64 j]?).isSome)
    {j : Nat} (hj : j < sz) :
    (copyBytesAt mR pR pC sz)[pC + BitVec.ofNat 64 j]? = mR[pR + BitVec.ofNat 64 j]? := by
  let bs := (List.range sz).map (fun i => (mR[pR + BitVec.ofNat 64 i]?).getD 0)
  have hlen : bs.length = sz := by simp [bs]
  change (bs.At pC)[pC + BitVec.ofNat 64 j]? = _
  rw [← get?_eq_getElem?, get?_At_idx bs pC j (by omega) (by omega),
    List.getElem?_eq_getElem (by omega)]
  simp only [bs, List.getElem_map, List.getElem_range]
  have hs := hmap j hj
  cases h : mR[pR + BitVec.ofNat 64 j]? with
  | none => simp [h] at hs
  | some b => rfl

private theorem loadVal_copyBytesAt {mR : Mem 64} {pR pC : BitVec 64} {sz off : Nat}
    (hsz : sz ≤ 2 ^ 64) (hmap : ∀ j < sz, (mR[pR + BitVec.ofNat 64 j]?).isSome)
    (hle : off + 8 ≤ sz) :
    loadVal (copyBytesAt mR pR pC sz) i64 (pC + BitVec.ofNat 64 off) =
      loadVal mR i64 (pR + BitVec.ofNat 64 off) := by
  have hb : Mem.loadBytes (copyBytesAt mR pR pC sz) (pC + BitVec.ofNat 64 off) 8 =
      Mem.loadBytes mR (pR + BitVec.ofNat 64 off) 8 := by
    rw [mem_loadBytes_def, mem_loadBytes_def]; congr 1
    apply List.map_congr_left; intro j hj
    have hjlt : j < 8 := List.mem_range.mp hj
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, get?_eq_getElem?, get?_eq_getElem?]
    exact copyBytesAt_getElem? hsz hmap (by omega)
  have hbytes : i64.bytes = 8 := rfl
  simp only [loadVal, mem_loadInt_def, hbytes, hb]

private theorem loadVal_memSub {mSub m : Mem 64} (hsub : memSub mSub m) {t : Ty} {a : BitVec 64}
    {v : Val t} (hl : loadVal mSub t a = some v) : loadVal m t a = some v := by
  rw [loadVal, Option.bind_eq_some_iff] at hl ⊢
  obtain ⟨i, hi, hv⟩ := hl; refine ⟨i, ?_, hv⟩
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨bs, hbs, rfl⟩ := hi; refine ⟨bs, ?_, rfl⟩
  have hbytes : ∀ j ∈ List.range t.bytes, m.get? (a + BitVec.ofNat 64 j) =
      mSub.get? (a + BitVec.ofNat 64 j) := by
    intro j hj
    have hmem := Mem.mem_of_loadBytes hbs (List.mem_range.mp hj)
    rw [get?_eq_getElem?, get?_eq_getElem?]
    cases h : mSub[a + BitVec.ofNat 64 j]? with
    | none => exact absurd (mem_iff_isSome_getElem?.mp hmem) (by simp [h])
    | some b => exact hsub _ _ h
  rw [mem_loadBytes_def] at hbs ⊢
  rwa [List.map_congr_left hbytes]

private theorem memSub_union_left {a b m : Mem 64} (hd : a.inter b = ∅)
    (hsub : memSub (a.union b) m) : memSub a m := fun k v hk =>
  hsub k v (by
    have hnb : k ∉ b := not_mem_of_inter_empty hd (mem_iff_isSome_getElem?.mpr (by simp [hk]))
    rw [union_eq, getElem?_union, getElem?_eq_none hnb]; exact hk)

private theorem memSub_union_right {a b m : Mem 64}
    (hsub : memSub (a.union b) m) : memSub b m := fun k v hk =>
  hsub k v (by rw [union_eq, getElem?_union, hk]; rfl)

private theorem le_pow64_of_le256 {n : Nat} (hn : n ≤ 256) : n ≤ 2 ^ 64 := by
  have h64 := pow64_eq_256_mul_pow56_pub
  have hp : 0 < 2 ^ 56 := Nat.pow_pos (by decide)
  omega

private theorem mem_split_of_memSub {mSub m : Mem 64} (hsub : memSub mSub m) :
    ∃ mRest : Mem 64, mSub.union mRest = m ∧ mSub.inter mRest = ∅ := by
  let mRest := m.filter (fun k _ => !mSub.contains k)
  have hmemR : ∀ k, k ∈ mRest ↔ k ∈ m ∧ k ∉ mSub := fun k => by
    have hcf : mSub.contains k = false ↔ k ∉ mSub := by
      rw [← Bool.not_eq_true, contains_iff_mem]
    simp only [mRest, mem_filter, getKey_eq, Bool.not_eq_true', hcf]
    exact ⟨fun ⟨h, hnd⟩ => ⟨h, hnd⟩, fun ⟨h, hnd⟩ => ⟨h, hnd⟩⟩
  refine ⟨mRest, ?_, eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff] at hk; exact ((hmemR k).mp hk.2).2 hk.1⟩
  apply ext_getElem?; intro k
  rw [union_eq, getElem?_union]
  by_cases h : k ∈ mSub
  · have hnr : k ∉ mRest := fun hr => ((hmemR k).mp hr).2 h
    rw [getElem?_eq_none hnr, Option.none_or]
    cases hs : mSub[k]? with
    | none => exact absurd (mem_iff_isSome_getElem?.mp h) (by simp [hs])
    | some v => exact (hsub k v hs).symm
  · rw [getElem?_eq_none h, Option.or_none]
    dsimp only [mRest]; rw [getElem?_filter]
    have hcf : mSub.contains k = false := by
      rw [← Bool.not_eq_true, contains_iff_mem]; exact h
    simp only [getKey_eq, hcf, Bool.not_false]
    cases m[k]? <;> rfl

private theorem arfAt_of_array64_3 {st : PoolState} {pR pC : BitVec 64} {v : ArfVal}
    {mSub mR mC : Mem 64} {w0 w1 w2 : BitVec 64}
    (hsub : memSub mSub mR) (haR : (ArfAt st pR v ⋆ emp) mSub)
    (hld0 : loadVal mC i64 pC = loadVal mR i64 pR)
    (hld1 : loadVal mC i64 (pC + 8#64) = loadVal mR i64 (pR + 8#64))
    (hld2 : loadVal mC i64 (pC + 16#64) = loadVal mR i64 (pR + 16#64))
    (harr : (array64 pC [w0, w1, w2] ⋆ emp) mC) : ArfAt st pC v mC := by
  obtain ⟨m0, e0, s0, hwf, hc⟩ := arfAt_unpack haR
  have r0 := loadVal_memSub hsub (loadVal_cell64 (a := pR) (by framecalc using hc))
  have r1 := loadVal_memSub hsub (loadVal_cell64 (a := pR + 8#64) (by framecalc using hc))
  have r2 := loadVal_memSub hsub (loadVal_cell64 (a := pR + 16#64) (by framecalc using hc))
  have c0 : loadVal mC i64 pC = some w0 := by
    have h := loadVal_array64 (xs := [w0, w1, w2]) (i := 0) (by simp) harr
    simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using h
  have c1 : loadVal mC i64 (pC + 8#64) = some w1 := by
    have h := loadVal_array64 (xs := [w0, w1, w2]) (i := 1) (by simp) harr
    simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using h
  have c2 : loadVal mC i64 (pC + 16#64) = some w2 := by
    have h := loadVal_array64 (xs := [w0, w1, w2]) (i := 2) (by simp) harr
    simpa [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using h
  have eq0 : w0 = m0 := Option.some.inj (c0.symm.trans (hld0.trans r0))
  have eq1 : w1 = e0 := Option.some.inj (c1.symm.trans (hld1.trans r1))
  have eq2 : w2 = s0 := Option.some.inj (c2.symm.trans (hld2.trans r2))
  subst eq0; subst eq1; subst eq2
  rw [sep_emp] at harr; simp only [array64_cons, array64_nil, BitVec.add_assoc] at harr
  exact ⟨w0, w1, w2, hwf, by framecalc using harr⟩

private theorem magAt_of_array64_2 {pR pC : BitVec 64} {v : Option Rat}
    {mSub mR mC : Mem 64} {w0 w1 : BitVec 64}
    (hsub : memSub mSub mR) (hmR : (MagAt pR v ⋆ emp) mSub)
    (hld0 : loadVal mC i64 pC = loadVal mR i64 pR)
    (hld1 : loadVal mC i64 (pC + 8#64) = loadVal mR i64 (pR + 8#64))
    (harr : (array64 pC [w0, w1] ⋆ emp) mC) : MagAt pC v mC := by
  obtain ⟨m0, e0, hwf, hv, r0, r1, _⟩ := magAt_load_pair_ops hmR
  have r0' := loadVal_memSub hsub r0; have r1' := loadVal_memSub hsub r1
  have c0 : loadVal mC i64 pC = some w0 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 0) (by simp) harr
    simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using h
  have c1 : loadVal mC i64 (pC + 8#64) = some w1 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 1) (by simp) harr
    simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using h
  have eq0 : w0 = m0 := Option.some.inj (c0.symm.trans (hld0.trans r0'))
  have eq1 : w1 = e0 := Option.some.inj (c1.symm.trans (hld1.trans r1'))
  subst eq0; subst eq1
  rw [sep_emp] at harr; simp only [array64_cons, array64_nil] at harr
  exact ⟨w0, w1, hwf, hv, by framecalc using harr⟩

private theorem arbAt_of_array64_5 {st : PoolState} {pR pC : BitVec 64} {v : ArbVal}
    {mSub mR mC : Mem 64} {ws : List (BitVec 64)} (hlen : ws.length = 5)
    (hsub : memSub mSub mR) (haR : ArbAt st pR v mSub)
    (hld : ∀ i < 5, loadVal mC i64 (pC + BitVec.ofNat 64 (8 * i)) =
      loadVal mR i64 (pR + BitVec.ofNat 64 (8 * i)))
    (harr : array64 pC ws mC) : ArbAt st pC v mC := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨mv, rv, hrel, hsep⟩ := haR
  obtain ⟨m1, m2, huR, hdR, hfR, hmR⟩ := sep_iff.mp hsep
  have hsub1 : memSub m1 mR := memSub_union_left hdR (huR ▸ hsub)
  have hsub2 : memSub m2 mR := memSub_union_right (huR ▸ hsub)
  change array64 pC ([w0, w1, w2] ++ [w3, w4]) mC at harr
  rw [array64_append] at harr
  obtain ⟨mc1, mc2, huC, hdC, hc1, hc2⟩ := sep_iff.mp harr
  have hfr1 : ∀ i < 3, loadVal mc1 i64 (pC + BitVec.ofNat 64 (8 * i)) =
      loadVal mC i64 (pC + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    have hl := loadVal_array64 (xs := [w0, w1, w2]) (i := i) (by simpa using hi)
      (by rwa [sep_emp] : (array64 pC [w0, w1, w2] ⋆ emp) mc1)
    exact hl.trans (loadVal_frame (sep_iff.mpr ⟨mc1, mc2, huC, hdC, rfl, rfl⟩) hl).symm
  have hfr2 : ∀ i < 2, loadVal mc2 i64 (pC + 24#64 + BitVec.ofNat 64 (8 * i)) =
      loadVal mC i64 (pC + 24#64 + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    have hl := loadVal_array64 (xs := [w3, w4]) (i := i) (by simpa using hi)
      (by rwa [sep_emp] : (array64 (pC + 24#64) [w3, w4] ⋆ emp) mc2)
    have hf := loadVal_frame (sep_iff.mpr ⟨mc2, mc1, by
      rw [union_comm_of_disjoint mc2 mc1 (disjoint_symm hdC), huC], disjoint_symm hdC, rfl, rfl⟩) hl
    exact hl.trans hf.symm
  have harf : ArfAt st pC mv mc1 :=
    arfAt_of_array64_3 hsub1 (by rwa [sep_emp])
      (by have h := (hfr1 0 (by decide)).trans (hld 0 (by decide))
          simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using h)
      (by simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using
            (hfr1 1 (by decide)).trans (hld 1 (by decide)))
      (by simpa [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using
            (hfr1 2 (by decide)).trans (hld 2 (by decide)))
      (by rwa [sep_emp])
  have hmag : MagAt (pC + 24#64) rv mc2 :=
    magAt_of_array64_2 hsub2 (by rwa [sep_emp])
      (by have h0 : loadVal mc2 i64 (pC + 24#64) = loadVal mC i64 (pC + 24#64) := by
            simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using hfr2 0 (by decide)
          have h3 : loadVal mC i64 (pC + 24#64) = loadVal mR i64 (pR + 24#64) := by
            simpa [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] using hld 3 (by decide)
          exact h0.trans h3)
      (by have h1 : loadVal mc2 i64 (pC + 24#64 + 8#64) = loadVal mC i64 (pC + 24#64 + 8#64) := by
            simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using hfr2 1 (by decide)
          have h4 : loadVal mC i64 (pC + 32#64) = loadVal mR i64 (pR + 32#64) := by
            simpa [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl] using hld 4 (by decide)
          have heC : pC + 24#64 + 8#64 = pC + 32#64 := by rw [BitVec.add_assoc]; rfl
          have heR : pR + 24#64 + 8#64 = pR + 32#64 := by rw [BitVec.add_assoc]; rfl
          rw [heC] at h1; rw [heC, heR]; exact h1.trans h4)
      (by rwa [sep_emp])
  have hsepC : (ArfAt st pC mv ⋆ MagAt (pC + 24#64) rv) mC :=
    sep_iff.mpr ⟨mc1, mc2, huC, hdC, harf, hmag⟩
  cases v with
  | ball _ => exact ⟨mv, rv, hrel, hsepC⟩
  | indet => exact ⟨mv, rv, hrel, hsepC⟩

public theorem acbReads_copy_at {st : PoolState} {mR : Mem 64} {pR pC : BitVec 64} {v : AcbVal}
    (hr : AcbReads st mR pR v) :
    let mC := copyBytesAt mR pR pC 80
    AcbAt st pC v mC ∧ (∀ k, k ∈ mC ↔ inByteIv pC 80 k) ∧
    (∀ j < 80, mC[pC + BitVec.ofNat 64 j]? = mR[pR + BitVec.ofNat 64 j]? ∧
      (mR[pR + BitVec.ofNat 64 j]?).isSome) := by
  obtain ⟨mSub, hsub, hAt⟩ := hr
  have hmap : ∀ j < 80, (mR[pR + BitVec.ofNat 64 j]?).isSome := fun j hj => by
    have hm : pR + BitVec.ofNat 64 j ∈ mSub := (acbAt_dom hAt _).mpr ⟨j, hj, rfl⟩
    cases h : mSub[pR + BitVec.ofNat 64 j]? with
    | none => exact absurd (mem_iff_isSome_getElem?.mp hm) (by simp [h])
    | some b => rw [hsub _ _ h]; rfl
  have h80 : (80 : Nat) ≤ 2 ^ 64 := le_pow64_of_le256 (by decide)
  have hreg : region pC (8 * 10) (copyBytesAt mR pR pC 80) := ⟨_, by simp, rfl⟩
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 10 h80 hreg
  have hl1 : (ws.take 5).length = 5 := by simp [hwlen]
  have hl2 : (ws.drop 5).length = 5 := by simp [hwlen]
  rw [← List.take_append_drop 5 ws, array64_append, hl1] at harr
  obtain ⟨mc1, mc2, huC, hdC, ha1, ha2⟩ := sep_iff.mp harr
  obtain ⟨mr1, mr2, huR, hdR, hAt1, hAt2⟩ := sep_iff.mp hAt
  have hsub1 := memSub_union_left hdR (huR ▸ hsub)
  have hsub2 := memSub_union_right (huR ▸ hsub)
  have hldAll : ∀ off, off + 8 ≤ 80 →
      loadVal (copyBytesAt mR pR pC 80) i64 (pC + BitVec.ofNat 64 off) =
        loadVal mR i64 (pR + BitVec.ofNat 64 off) := fun off hoff =>
    loadVal_copyBytesAt h80 hmap hoff
  have hArb1 : ArbAt st pC v.1 mc1 :=
    arbAt_of_array64_5 hl1 hsub1 hAt1 (fun i hi => by
      have hl := loadVal_array64 (xs := ws.take 5) (i := i) (by omega)
        (by rwa [sep_emp] : (array64 pC (ws.take 5) ⋆ emp) mc1)
      have hf := loadVal_frame (sep_iff.mpr ⟨mc1, mc2, huC, hdC, rfl, rfl⟩) hl
      exact hl.trans (hf.symm.trans (hldAll (8 * i) (by omega)))) ha1
  have hArb2 : ArbAt st (pC + 40#64) v.2 mc2 :=
    arbAt_of_array64_5 hl2 hsub2 hAt2 (fun i hi => by
      have hl := loadVal_array64 (xs := ws.drop 5) (i := i) (by omega)
        (by rwa [sep_emp] : (array64 (pC + 40#64) (ws.drop 5) ⋆ emp) mc2)
      have hf := loadVal_frame (sep_iff.mpr ⟨mc2, mc1, by
        rw [union_comm_of_disjoint mc2 mc1 (disjoint_symm hdC), huC],
        disjoint_symm hdC, rfl, rfl⟩) hl
      have heC : pC + 40#64 + BitVec.ofNat 64 (8 * i) = pC + BitVec.ofNat 64 (40 + 8 * i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have heR : pR + 40#64 + BitVec.ofNat 64 (8 * i) = pR + BitVec.ofNat 64 (40 + 8 * i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [heC] at hl hf; rw [heC, heR]
      exact hl.trans (hf.symm.trans (hldAll (40 + 8 * i) (by omega)))) ha2
  exact ⟨sep_iff.mpr ⟨mc1, mc2, huC, hdC, hArb1, hArb2⟩, copyBytesAt_dom mR pR pC 80,
    fun j hj => ⟨copyBytesAt_getElem? h80 hmap hj, hmap j hj⟩⟩

public theorem bigRatReads_copy_at {st : PoolState} {mR : Mem 64} {pR pC : BitVec 64} {q : Rat}
    (hr : BigRatReads st mR pR q) :
    let mC := copyBytesAt mR pR pC 16
    BigRat.AtRat st pC q mC ∧ (∀ k, k ∈ mC ↔ inByteIv pC 16 k) ∧
    (∀ j < 16, mC[pC + BitVec.ofNat 64 j]? = mR[pR + BitVec.ofNat 64 j]? ∧
      (mR[pR + BitVec.ofNat 64 j]?).isSome) := by
  obtain ⟨mSub, hsub, hAt⟩ := hr
  have hmap : ∀ j < 16, (mR[pR + BitVec.ofNat 64 j]?).isSome := fun j hj => by
    have hm : pR + BitVec.ofNat 64 j ∈ mSub := (bigRatAtRat_dom hAt _).mpr ⟨j, hj, rfl⟩
    cases h : mSub[pR + BitVec.ofNat 64 j]? with
    | none => exact absurd (mem_iff_isSome_getElem?.mp hm) (by simp [h])
    | some b => rw [hsub _ _ h]; rfl
  have h16 : (16 : Nat) ≤ 2 ^ 64 := le_pow64_of_le256 (by decide)
  have hreg : region pC (8 * 2) (copyBytesAt mR pR pC 16) := ⟨_, by simp, rfl⟩
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 2 h16 hreg
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hwlen
  obtain ⟨hn, hd, hc, hdn, hdd⟩ := hAt
  have r0 := loadVal_memSub hsub (loadVal_cell64 (a := pR) (by framecalc using hc))
  have r1 := loadVal_memSub hsub (loadVal_cell64 (a := pR + 8#64) (by framecalc using hc))
  have c0 : loadVal (copyBytesAt mR pR pC 16) i64 pC = some w0 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 0) (by simp)
      (by rwa [sep_emp] : (array64 pC [w0, w1] ⋆ emp) _)
    simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using h
  have c1 : loadVal (copyBytesAt mR pR pC 16) i64 (pC + 8#64) = some w1 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 1) (by simp)
      (by rwa [sep_emp] : (array64 pC [w0, w1] ⋆ emp) _)
    simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using h
  have l0 : loadVal (copyBytesAt mR pR pC 16) i64 pC = loadVal mR i64 pR := by
    simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using
      loadVal_copyBytesAt (pC := pC) h16 hmap (off := 0) (by decide)
  have l1 : loadVal (copyBytesAt mR pR pC 16) i64 (pC + 8#64) = loadVal mR i64 (pR + 8#64) :=
    loadVal_copyBytesAt (pC := pC) h16 hmap (off := 8) (by decide)
  have eq0 : w0 = hn := Option.some.inj (c0.symm.trans (l0.trans r0))
  have eq1 : w1 = hd := Option.some.inj (c1.symm.trans (l1.trans r1))
  subst eq0; subst eq1
  simp only [array64_cons, array64_nil] at harr
  exact ⟨⟨w0, w1, by framecalc using harr, hdn, hdd⟩, copyBytesAt_dom mR pR pC 16,
    fun j hj => ⟨copyBytesAt_getElem? h16 hmap hj, hmap j hj⟩⟩

public theorem acbReads_pair_copy {st : PoolState} {mW mR : Mem 64} {x y p1 p2 : BitVec 64}
    {vx vy : AcbVal} (hx : AcbReads st mR x vx) (hy : AcbReads st mR y vy)
    (h1W : ∀ r < 256, p1 + BitVec.ofNat 64 r ∉ mW)
    (h2W : ∀ r < 256, p2 + BitVec.ofNat 64 r ∉ mW)
    (h12 : ∀ r1 < 256, ∀ r2 < 256, p1 + BitVec.ofNat 64 r1 ≠ p2 + BitVec.ofNat 64 r2) :
    let mC1 := (copyBytesAt mR x p1 80).union (copyBytesAt mR y (p1 + 80#64) 80)
    let mC2 := (copyBytesAt mR x p2 80).union (copyBytesAt mR y (p2 + 80#64) 80)
    let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, x, 80⟩, ⟨p1 + 80#64, p2 + 80#64, y, 80⟩]⟩
    cfg.Wf ∧ mW.inter mC1 = ∅ ∧ mW.inter mC2 = ∅ ∧
    (AcbAt st p1 vx ⋆ AcbAt st (p1 + 80#64) vy) mC1 ∧
    (AcbAt st p2 vx ⋆ AcbAt st (p2 + 80#64) vy) mC2 ∧
    (∀ k, k ∈ mC1 ↔ inByteIv p1 80 k ∨ inByteIv (p1 + 80#64) 80 k) := by
  intro mC1 mC2 cfg
  obtain ⟨hx1, hdX1, hgX1⟩ := acbReads_copy_at (pC := p1) hx
  obtain ⟨hy1, hdY1, hgY1⟩ := acbReads_copy_at (pC := p1 + 80#64) hy
  obtain ⟨hx2, hdX2, hgX2⟩ := acbReads_copy_at (pC := p2) hx
  obtain ⟨hy2, hdY2, hgY2⟩ := acbReads_copy_at (pC := p2 + 80#64) hy
  have hneOff : ∀ (p : BitVec 64) (i j : Nat), i < 80 → j < 80 →
      p + BitVec.ofNat 64 i ≠ p + 80#64 + BitVec.ofNat 64 j := fun p i j hi hj heq => by
    have h64 := pow64_eq_256_mul_pow56_pub
    have hp : 0 < 2 ^ 56 := Nat.pow_pos (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
    have hc : BitVec.ofNat 64 i = BitVec.ofNat 64 (80 + j) := by
      have h := congrArg (fun u => u - p) heq
      simpa only [BitVec.add_comm p, BitVec.add_sub_cancel] using h
    have ht := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hdXY1 : (copyBytesAt mR x p1 80).inter (copyBytesAt mR y (p1 + 80#64) 80) = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff, hdX1 k, hdY1 k] at hk
      obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, h2⟩⟩ := hk; exact hneOff p1 i j hi hj h2
  have hdXY2 : (copyBytesAt mR x p2 80).inter (copyBytesAt mR y (p2 + 80#64) 80) = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun k hk => by
      rw [inter_eq, mem_inter_iff, hdX2 k, hdY2 k] at hk
      obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, h2⟩⟩ := hk; exact hneOff p2 i j hi hj h2
  have hdom1 : ∀ k, k ∈ mC1 ↔ inByteIv p1 80 k ∨ inByteIv (p1 + 80#64) 80 k := fun k => by
    dsimp only [mC1]; rw [union_eq, mem_union_iff, hdX1 k, hdY1 k]
  have hdom2 : ∀ k, k ∈ mC2 ↔ inByteIv p2 80 k ∨ inByteIv (p2 + 80#64) 80 k := fun k => by
    dsimp only [mC2]; rw [union_eq, mem_union_iff, hdX2 k, hdY2 k]
  have hin160 : ∀ p k, (inByteIv p 80 k ∨ inByteIv (p + 80#64) 80 k) → inByteIv p 160 k := by
    intro p k h; rw [show (160 : Nat) = 80 + 80 by decide, inByteIv_split]; exact h
  have hdW1 : mW.inter mC1 = ∅ := eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, hdom1 k] at hk
    obtain ⟨r, hr, rfl⟩ := hin160 p1 k hk.2; exact h1W r (by omega) hk.1
  have hdW2 : mW.inter mC2 = ∅ := eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, hdom2 k] at hk
    obtain ⟨r, hr, rfl⟩ := hin160 p2 k hk.2; exact h2W r (by omega) hk.1
  have hd12 : mC1.inter mC2 = ∅ := eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, hdom1 k, hdom2 k] at hk
    obtain ⟨r1, hr1, hEq1⟩ := hin160 p1 k hk.1; obtain ⟨r2, hr2, hEq2⟩ := hin160 p2 k hk.2
    exact h12 r1 (by omega) r2 (by omega) (hEq1.symm.trans hEq2)
  have hwfCfg : cfg.Wf := ⟨hd12, fun e he j hj => by
    simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hny1 : p1 + BitVec.ofNat 64 j ∉ copyBytesAt mR y (p1 + 80#64) 80 := fun hm => by
        obtain ⟨i, hi, hEq⟩ := (hdY1 _).mp hm; exact hneOff p1 j i hj hi hEq
      have hny2 : p2 + BitVec.ofNat 64 j ∉ copyBytesAt mR y (p2 + 80#64) 80 := fun hm => by
        obtain ⟨i, hi, hEq⟩ := (hdY2 _).mp hm; exact hneOff p2 j i hj hi hEq
      have hu1 : mC1[p1 + BitVec.ofNat 64 j]? =
          (copyBytesAt mR x p1 80)[p1 + BitVec.ofNat 64 j]? := by
        dsimp only [mC1]; rw [union_eq, getElem?_union, getElem?_eq_none hny1, Option.none_or]
      have hu2 : mC2[p2 + BitVec.ofNat 64 j]? =
          (copyBytesAt mR x p2 80)[p2 + BitVec.ofNat 64 j]? := by
        dsimp only [mC2]; rw [union_eq, getElem?_union, getElem?_eq_none hny2, Option.none_or]
      rw [hu1, hu2]; exact ⟨(hgX1 j hj).1, (hgX2 j hj).1, (hgX1 j hj).2⟩
    · have hy1j := hgY1 j hj; have hy2j := hgY2 j hj
      have hu1 : mC1[p1 + 80#64 + BitVec.ofNat 64 j]? = mR[y + BitVec.ofNat 64 j]? := by
        dsimp only [mC1]; rw [union_eq, getElem?_union, hy1j.1]
        cases h : mR[y + BitVec.ofNat 64 j]? with
        | none => simp [h] at hy1j | some b => rfl
      have hu2 : mC2[p2 + 80#64 + BitVec.ofNat 64 j]? = mR[y + BitVec.ofNat 64 j]? := by
        dsimp only [mC2]; rw [union_eq, getElem?_union, hy2j.1]
        cases h : mR[y + BitVec.ofNat 64 j]? with
        | none => simp [h] at hy2j | some b => rfl
      exact ⟨hu1, hu2, hy1j.2⟩⟩
  exact ⟨hwfCfg, hdW1, hdW2, sep_iff.mpr ⟨_, _, rfl, hdXY1, hx1, hy1⟩,
    sep_iff.mpr ⟨_, _, rfl, hdXY2, hx2, hy2⟩, hdom1⟩

private theorem roNone_eq {cfg : RoCfg} {x1 x2 xR : BitVec 64}
    (h : (x1 = xR ∧ x2 = xR) ∨ ∃ sz e, (none : Option Nat) = some sz ∧ e ∈ cfg.entries ∧
      sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e) : xR = x1 ∧ xR = x2 :=
  h.elim (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩) (fun ⟨_, _, hc, _⟩ => nomatch hc)

private theorem roLift_sep_ext {bs : List Ty} {D : BitVec 64 → Prop}
    {A1 A2 R1 R2 : Mem 64 → Prop} {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {Q P1 P2 : Post bs}
    (hQ : ∀ r (mW' : Mem 64), mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
      mW'.inter cfg.mC2 = ∅ → P1 r (mW'.union cfg.mC1) → P2 r (mW'.union cfg.mC2) →
      Q r (mW'.union cfg.mR))
    (hD1 : ∀ m0, A1 m0 → ∀ k, k ∈ m0 ↔ D k) (hD2 : ∀ m0, A2 m0 → ∀ k, k ∈ m0 ↔ D k)
    (hm1 : (A1 ⋆ R1) (mW.union cfg.mC1)) (hm2 : (A2 ⋆ R2) (mW.union cfg.mC2)) :
    ∃ R : Mem 64 → Prop, (A1 ⋆ R) (mW.union cfg.mR) ∧
      ∀ (B : Mem 64 → Prop) (r : Tup Val bs) (m' : Mem 64),
        (∀ m0, B m0 → ∀ k, k ∈ m0 ↔ D k) → (B ⋆ R) m' →
        (∀ (mW' : Mem 64), m' = mW'.union cfg.mR → mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
          mW'.inter cfg.mC2 = ∅ → (B ⋆ R1) (mW'.union cfg.mC1) →
          (B ⋆ R2) (mW'.union cfg.mC2) →
          P1 r (mW'.union cfg.mC1) ∧ P2 r (mW'.union cfg.mC2)) → Q r m' := by
  obtain ⟨_, _, _, _, _, hF1, _, _, _, hsepR, hrec⟩ :=
    roLift_sep_split hdR hd1 hd2 hwf.1 hD1 hD2 hm1 hm2
  refine ⟨Eq _, sep_mono (fun _ h => by subst h; exact hF1) hsepR, fun B r m' hDB hm' hStep => ?_⟩
  obtain ⟨mA, mB, hu, hdS, hA, hB⟩ := sep_iff.mp hm'
  obtain ⟨mW', rfl, hdR', hd1', hd2', hm1', hm2'⟩ :=
    hrec mA m' (hDB mA hA) (sep_iff.mpr ⟨mA, mB, hu, hdS, rfl, hB⟩)
  obtain ⟨hp1, hp2⟩ := hStep mW' rfl hdR' hd1' hd2'
    (sep_mono (fun _ h => by subst h; exact hA) hm1')
    (sep_mono (fun _ h => by subst h; exact hA) hm2')
  exact hQ r mW' hdR' hd1' hd2' hp1 hp2

private theorem roLift_sep_ext2 {bs : List Ty} {D : BitVec 64 → Prop}
    {A1 A2 R1 R2 : Mem 64 → Prop} {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {Q P1 P2 : Post bs}
    (hQ : ∀ r (mW' : Mem 64), mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
      mW'.inter cfg.mC2 = ∅ → P1 r (mW'.union cfg.mC1) → P2 r (mW'.union cfg.mC2) →
      Q r (mW'.union cfg.mR))
    (hm1 : (A1 ⋆ R1) (mW.union cfg.mC1)) (hm2 : (A2 ⋆ R2) (mW.union cfg.mC2))
    (hD1 : ∀ m0, A1 m0 → ∀ k, k ∈ m0 ↔ D k) (hD2 : ∀ m0, A2 m0 → ∀ k, k ∈ m0 ↔ D k) :
    ∃ R : Mem 64 → Prop, (A1 ⋆ R) (mW.union cfg.mR) ∧
      ∀ (B : Mem 64 → Prop) (r : Tup Val bs) (m' : Mem 64),
        (B ⋆ R) m' → (∀ m0, B m0 → ∀ k, k ∈ m0 ↔ D k) →
        (∀ (mW' : Mem 64), m' = mW'.union cfg.mR → mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
          mW'.inter cfg.mC2 = ∅ → (B ⋆ R1) (mW'.union cfg.mC1) →
          (B ⋆ R2) (mW'.union cfg.mC2) →
          P1 r (mW'.union cfg.mC1) ∧ P2 r (mW'.union cfg.mC2)) → Q r m' := by
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ hD1 hD2 hm1 hm2
  exact ⟨R, hmR, fun B r m' hm' hDB hC => hStep B r m' hDB hm' hC⟩

private theorem loadVal_ro_arg {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {mOpt : Option Nat} {x1 x2 xR : BitVec 64} {off : Nat} {v1 v2 : BitVec 64}
    (harg : (x1 = xR ∧ x2 = xR) ∨ ∃ (sz : Nat) (e : RoEntry),
      mOpt = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e)
    (hoff : ∀ sz, mOpt = some sz → off + 8 ≤ sz)
    (hl1 : loadVal (mW.union cfg.mC1) i64 (x1 + BitVec.ofNat 64 off) = some v1)
    (hl2 : loadVal (mW.union cfg.mC2) i64 (x2 + BitVec.ofNat 64 off) = some v2) :
    v1 = v2 ∧ loadVal (mW.union cfg.mR) i64 (xR + BitVec.ofNat 64 off) = some v1 := by
  rcases harg with ⟨rfl, rfl⟩ | ⟨sz, e, hm, heMem, hle, hp1, hp2, hpR⟩
  · obtain ⟨hlW, hv⟩ := loadVal_of_two_disjoint_ro hd1 hd2 hwf.1 hl1 hl2
    exact ⟨hv, loadVal_frame (sep_iff.mpr ⟨mW, cfg.mR, rfl, hdR, rfl, rfl⟩) hlW⟩
  · subst hp1; subst hp2; subst hpR
    have hoffSz : off + i64.bytes ≤ e.sz := by
      have := hoff sz hm; change off + 8 ≤ e.sz; omega
    obtain ⟨h1, h2⟩ := loadVal_ro_entry hwf heMem hdR hd1 hd2 (t := i64) (off := off) hoffSz
    rw [h1] at hl1; rw [h2] at hl2
    exact ⟨Option.some.inj (hl1.symm.trans hl2), hl1⟩

private theorem loadVal_ro_arg0 {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {mOpt : Option Nat} {x1 x2 xR : BitVec 64} {v1 v2 : BitVec 64}
    (harg : (x1 = xR ∧ x2 = xR) ∨ ∃ (sz : Nat) (e : RoEntry),
      mOpt = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e)
    (hoff : ∀ sz, mOpt = some sz → 8 ≤ sz)
    (hl1 : loadVal (mW.union cfg.mC1) i64 x1 = some v1)
    (hl2 : loadVal (mW.union cfg.mC2) i64 x2 = some v2) :
    v1 = v2 ∧ loadVal (mW.union cfg.mR) i64 xR = some v1 := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 0) (fun sz h => by have := hoff sz h; omega)
      (by simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using hl1)
      (by simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using hl2)

private theorem loadVal_to_isSome {m : Mem 64} {a v : BitVec 64} (hl : loadVal m i64 a = some v) :
    ∀ j < 8, (m[a + BitVec.ofNat 64 j]?).isSome := by
  intro j hj
  rw [loadVal, Option.bind_eq_some_iff] at hl; obtain ⟨i, hi, _⟩ := hl
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi; obtain ⟨bs, hbs, _⟩ := hi
  exact mem_iff_isSome_getElem?.mp (Mem.mem_of_loadBytes hbs hj)

private theorem magAt_sep_of_loadVal {m : Mem 64} {p xm xe : BitVec 64}
    (hwf : MagWord.Wf xm xe) (hl0 : loadVal m i64 p = some xm)
    (hl1 : loadVal m i64 (p + 8#64) = some xe) :
    ∃ R : Mem 64 → Prop, (MagAt p (MagWord.val xm xe) ⋆ R) m := by
  have h16 : (16 : Nat) ≤ 2 ^ 64 := le_pow64_of_le256 (by decide)
  have hmap : ∀ j < 16, (m[p + BitVec.ofNat 64 j]?).isSome := fun j hj => by
    by_cases h8 : j < 8
    · exact loadVal_to_isSome hl0 j h8
    · have h := loadVal_to_isSome hl1 (j - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at h
  have hsub : memSub (copyBytesAt m p p 16) m := fun k v hk => by
    obtain ⟨j, hj, rfl⟩ :=
      (copyBytesAt_dom m p p 16 k).mp (mem_iff_isSome_getElem?.mpr (by simp [hk]))
    rw [← copyBytesAt_getElem? h16 hmap hj]; exact hk
  obtain ⟨mRest, hu, hd⟩ := mem_split_of_memSub hsub
  have hreg : region p (8 * 2) (copyBytesAt m p p 16) := ⟨_, by simp, rfl⟩
  obtain ⟨ws, hwlen, harr⟩ := region_to_array64 2 h16 hreg
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hwlen
  have c0 : loadVal (copyBytesAt m p p 16) i64 p = some w0 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 0) (by simp)
      (by rwa [sep_emp] : (array64 p [w0, w1] ⋆ emp) _)
    simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using h
  have c1 : loadVal (copyBytesAt m p p 16) i64 (p + 8#64) = some w1 := by
    have h := loadVal_array64 (xs := [w0, w1]) (i := 1) (by simp)
      (by rwa [sep_emp] : (array64 p [w0, w1] ⋆ emp) _)
    simpa [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] using h
  have l0 : loadVal (copyBytesAt m p p 16) i64 p = loadVal m i64 p := by
    simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using
      loadVal_copyBytesAt (pC := p) h16 hmap (off := 0) (by decide)
  have l1 : loadVal (copyBytesAt m p p 16) i64 (p + 8#64) = loadVal m i64 (p + 8#64) :=
    loadVal_copyBytesAt (pC := p) h16 hmap (off := 8) (by decide)
  have eq0 : w0 = xm := Option.some.inj (c0.symm.trans (l0.trans hl0))
  have eq1 : w1 = xe := Option.some.inj (c1.symm.trans (l1.trans hl1))
  subst eq0; subst eq1; simp only [array64_cons, array64_nil] at harr
  exact ⟨Eq mRest, sep_iff.mpr ⟨_, mRest, hu, hd, ⟨w0, w1, hwf, rfl, by framecalc using harr⟩, rfl⟩⟩

private theorem rat_eq_zero_of_dyadic {z : Int} {e : Int} (h : dyadicVal z e = 0) : z = 0 := by
  rw [dyadicVal_eq_mul_zpow] at h
  rcases Rat.mul_eq_zero.mp h with hz | hpow
  · exact Rat.intCast_inj.mp hz
  · exact False.elim (Rat.ne_of_gt (Rat.zpow_pos (n := e) (by decide : (0 : Rat) < 2)) hpow)

private theorem isInlineInt_zero : isInlineInt 0 := by unfold isInlineInt; omega

private theorem arfAt_st_indep_special {st1 st2 : PoolState} {p : BitVec 64} {v : ArfVal}
    {m : Mem 64} (hv : v = .finite 0 ∨ v = .posInf ∨ v = .negInf ∨ v = .nan)
    (h : ArfAt st1 p v m) : ArfAt st2 p v m := by
  obtain ⟨man, exp, sp, hwf, hc⟩ := h; refine ⟨man, exp, sp, ?_, hc⟩
  rcases hv with rfl | rfl | rfl | rfl
  · obtain ⟨hsp, z, hden, hz0, hlo, hhi, hq⟩ := hwf
    have hz : z = 0 := rat_eq_zero_of_dyadic hq.symm; subst hz
    have hman : man = encodeInline 0 :=
      hden.elim (fun h => h.2) (fun h => absurd isInlineInt_zero h.1)
    exact ⟨hsp, 0, Or.inl ⟨isInlineInt_zero, hman⟩, hz0, hlo, hhi, hq⟩
  · exact hwf
  · exact hwf
  · exact hwf

private theorem arbAt_st_indep_zero {st1 st2 : PoolState} {p : BitVec 64} {m : Mem 64}
    (h : ArbAt st1 p (.ball (RatBall.point 0)) m) : ArbAt st2 p (.ball (RatBall.point 0)) m := by
  obtain ⟨mv, rv, ⟨rfl, rfl⟩, hsep⟩ := h; obtain ⟨m1, m2, hu, hd, hf, hm⟩ := sep_iff.mp hsep
  exact ⟨.finite 0, some 0, ⟨rfl, rfl⟩,
    sep_iff.mpr ⟨m1, m2, hu, hd, arfAt_st_indep_special (Or.inl rfl) hf, hm⟩⟩

private theorem acbAt_st_indep_zero {st1 st2 : PoolState} {p : BitVec 64} {m : Mem 64}
    (h : AcbAt st1 p (.ball (RatBall.point 0), .ball (RatBall.point 0)) m) :
    AcbAt st2 p (.ball (RatBall.point 0), .ball (RatBall.point 0)) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arbAt_st_indep_zero h1, arbAt_st_indep_zero h2⟩

private theorem arfWord_isZero_iff {st : PoolState} {man exp sp : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st man exp sp v) : v = .finite 0 ↔ sp = 0#64 ∧ man = encodeInline 0 := by
  constructor
  · rintro rfl; obtain ⟨hsp, z, hden, _, _, _, hq⟩ := hwf
    have hz : z = 0 := rat_eq_zero_of_dyadic hq.symm; subst hz
    exact ⟨hsp, hden.elim (fun h => h.2) (fun h => absurd isInlineInt_zero h.1)⟩
  · rintro ⟨hsp, hman⟩
    cases v with
    | finite q =>
      obtain ⟨_, z, hden, _, _, _, rfl⟩ := hwf
      have hz : z = 0 := BigInt.Denotes.eq_unique hden (hman ▸ Or.inl ⟨isInlineInt_zero, rfl⟩)
      subst hz; rw [dyadicVal_eq_mul_zpow]; simp
    | posInf => exact absurd (hwf.1.symm.trans hsp) (by decide)
    | negInf => exact absurd (hwf.1.symm.trans hsp) (by decide)
    | nan => exact absurd (hwf.1.symm.trans hsp) (by decide)

private theorem arfWord_isFinite_iff {st : PoolState} {man exp sp : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st man exp sp v) : (∃ q, v = .finite q) ↔ sp = 0#64 := by
  cases v with
  | finite q => exact ⟨fun _ => hwf.1, fun _ => ⟨q, rfl⟩⟩
  | posInf => exact ⟨(fun ⟨_, h⟩ => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩
  | negInf => exact ⟨(fun ⟨_, h⟩ => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩
  | nan => exact ⟨(fun ⟨_, h⟩ => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩

private theorem arfWord_isNan_iff {st : PoolState} {man exp sp : BitVec 64} {v : ArfVal}
    (hwf : ArfWord.Wf st man exp sp v) : v = .nan ↔ sp = 3#64 := by
  cases v with
  | nan => exact ⟨fun _ => hwf.1, fun _ => rfl⟩
  | finite _ => exact ⟨(fun h => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩
  | posInf => exact ⟨(fun h => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩
  | negInf => exact ⟨(fun h => nomatch h), fun h => absurd (hwf.1.symm.trans h) (by decide)⟩

private theorem arbVal_isFinite_iff {st : PoolState} {m e s mm me : BitVec 64} {mv : ArfVal}
    {vx : ArbVal} (hwf : ArfWord.Wf st m e s mv)
    (hrel : match vx with
      | .ball b => mv = .finite b.mid ∧ MagWord.val mm me = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ MagWord.val mm me = none) :
    vx.isFinite = true ↔ s = 0#64 ∧ mm ≠ magInfMan := by
  cases vx with
  | ball b =>
    simp only [ArbVal.isFinite, true_iff]
    exact ⟨(arfWord_isFinite_iff hwf).mp ⟨b.mid, hrel.1⟩,
      fun h => by have := hrel.2; simp [MagWord.val, h] at this⟩
  | indet =>
    simp only [ArbVal.isFinite, Bool.false_eq_true, false_iff]
    rintro ⟨hs, hm⟩
    rcases hrel with hnf | hrn
    · obtain ⟨q, hq⟩ := (arfWord_isFinite_iff hwf).mpr hs; exact hnf q hq
    · simp [MagWord.val, hm] at hrn; split at hrn <;> cases hrn

private theorem arbVal_isExactZero_iff {st : PoolState} {m e s mm me : BitVec 64} {mv : ArfVal}
    {vx : ArbVal} (hwf : ArfWord.Wf st m e s mv) (hmw : MagWord.Wf mm me)
    (hrel : match vx with
      | .ball b => mv = .finite b.mid ∧ MagWord.val mm me = some b.rad
      | .indet => (∀ q, mv ≠ .finite q) ∨ MagWord.val mm me = none) :
    vx.isExactZero = true ↔ s = 0#64 ∧ m = encodeInline 0 ∧ mm = 0#64 := by
  have hmag0 : MagWord.val mm me = some 0 ↔ mm = 0#64 := by
    constructor
    · intro h; unfold MagWord.val at h
      by_cases hinf : mm = magInfMan; · simp [hinf] at h
      by_cases hz : mm = 0#64; · exact hz
      simp only [hinf, hz, ↓reduceIte, Option.some.injEq] at h
      exfalso
      rcases hmw with ⟨h0, _⟩ | ⟨hi, _⟩ | ⟨hlo, _, _, _⟩
      · exact hz h0
      · exact hinf hi
      · have := rat_eq_zero_of_dyadic h; unfold magLimbMin at hlo; omega
    · intro h; simp [MagWord.val, h, magInfMan]
  cases vx with
  | indet =>
    simp only [ArbVal.isExactZero, Bool.false_eq_true, false_iff]
    rintro ⟨hs, hm, hmm⟩
    rcases hrel with hnf | hrn
    · obtain ⟨q, hq⟩ := (arfWord_isFinite_iff hwf).mpr hs; exact hnf q hq
    · rw [hmag0.mpr hmm] at hrn; cases hrn
  | ball b =>
    simp only [ArbVal.isExactZero, decide_eq_true_eq]
    constructor
    · rintro ⟨hm0, hr0⟩
      have h1 := (arfWord_isZero_iff hwf).mp (hm0 ▸ hrel.1)
      exact ⟨h1.1, h1.2, hmag0.mp (hr0 ▸ hrel.2)⟩
    · rintro ⟨hs, hm, hmm⟩
      exact ⟨ArfVal.finite.inj (hrel.1.symm.trans ((arfWord_isZero_iff hwf).mpr ⟨hs, hm⟩)),
        Option.some.inj (hrel.2.symm.trans (hmag0.mpr hmm))⟩

private theorem arbReads_ro_arg {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {st1 st2 : PoolState} {x1 x2 xR : BitVec 64} {vx1 vx2 : ArbVal}
    (harg : (x1 = xR ∧ x2 = xR) ∨ ∃ (sz : Nat) (e : RoEntry),
      some 40 = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e)
    (hr1 : ArbReads st1 (mW.union cfg.mC1) x1 vx1)
    (hr2 : ArbReads st2 (mW.union cfg.mC2) x2 vx2) :
    ArbReads st1 (mW.union cfg.mR) xR vx1 ∧ vx1.isFinite = vx2.isFinite ∧
    vx1.isExactZero = vx2.isExactZero ∧ (st1 = st2 → vx1 = vx2) := by
  obtain ⟨mv1, rv1, hrel1, ⟨m1, e1, s1, hwf1, lm1, le1, ls1⟩, ⟨Rm1, hm1⟩⟩ := hr1
  obtain ⟨mv2, rv2, hrel2, ⟨m2, e2, s2, hwf2, lm2, le2, ls2⟩, ⟨Rm2, hm2⟩⟩ := hr2
  obtain ⟨mm1, me1, hmw1, rfl, lmm1, lme1, _⟩ := magAt_load_pair_ops hm1
  obtain ⟨mm2, me2, hmw2, rfl, lmm2, lme2, _⟩ := magAt_load_pair_ops hm2
  obtain ⟨rfl, lmR⟩ := loadVal_ro_arg0 hwf hdR hd1 hd2 harg (fun _ h => by cases h; decide) lm1 lm2
  obtain ⟨rfl, leR⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 8)
    (fun _ h => by cases h; decide) le1 le2
  obtain ⟨rfl, lsR⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 16)
    (fun _ h => by cases h; decide) ls1 ls2
  obtain ⟨rfl, lmmR⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 24)
    (fun _ h => by cases h; decide) lmm1 lmm2
  have h32 : ∀ p : BitVec 64, p + 24#64 + 8#64 = p + BitVec.ofNat 64 32 := fun p => by
    rw [BitVec.add_assoc]; rfl
  rw [h32] at lme1 lme2
  obtain ⟨rfl, lmeR⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 32)
    (fun _ h => by cases h; decide) lme1 lme2
  rw [← h32] at lmeR
  have hmagR : MagReads (mW.union cfg.mR) (xR + 24#64) (MagWord.val mm1 me1) :=
    magAt_sep_of_loadVal hmw1 lmmR lmeR
  have harfR : ArfReads st1 (mW.union cfg.mR) xR mv1 := ⟨m1, e1, s1, hwf1, lmR, leR, lsR⟩
  have hArbR : ArbReads st1 (mW.union cfg.mR) xR vx1 := by
    cases vx1 <;> exact ⟨mv1, _, hrel1, harfR, hmagR⟩
  refine ⟨hArbR,
    Bool.eq_iff_iff.mpr
      ((arbVal_isFinite_iff hwf1 hrel1).trans (arbVal_isFinite_iff hwf2 hrel2).symm),
    Bool.eq_iff_iff.mpr ((arbVal_isExactZero_iff hwf1 hmw1 hrel1).trans
      (arbVal_isExactZero_iff hwf2 hmw2 hrel2).symm), fun hst => ?_⟩
  subst hst; have hmv := arfWord_wf_unique hwf1 hwf2; subst hmv
  exact arbReads_unique hArbR (by cases vx2 <;> exact ⟨mv1, _, hrel2, harfR, hmagR⟩)

private theorem arfReads_of_arbAt_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨mv, rv, hrel, ⟨ma, ea, sa, hwf, l0, l1, l2⟩, ⟨Rm, hmag⟩⟩ := arbReads_of_arbAt_self h1
  have hfr := sep_iff.mpr ⟨m1, m2, rfl, hd, rfl, rfl⟩
  have hrf : ArfReads st (m1.union m2) p mv :=
    ⟨ma, ea, sa, hwf, loadVal_frame hfr l0, loadVal_frame hfr l1, loadVal_frame hfr l2⟩
  have hrm : MagReads (m1.union m2) (p + 24#64) rv :=
    ⟨Rm ⋆ Eq m2, by
      have h0 : ((MagAt (p + 24#64) rv ⋆ Rm) ⋆ Eq m2) (m1.union m2) :=
        sep_iff.mpr ⟨m1, m2, rfl, hd, hmag, rfl⟩
      framecalc using h0⟩
  cases v <;> exact ⟨mv, rv, hrel, hrf, hrm⟩

private theorem arfReads_of_arfAt_sep {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : ArfReads st m p v := by
  obtain ⟨man, exp, sp, hwf, hc⟩ := arfAt_unpack hm
  exact ⟨man, exp, sp, hwf, loadVal_cell64 (by framecalc using hc),
    loadVal_cell64 (by framecalc using hc), loadVal_cell64 (by framecalc using hc)⟩

private theorem arfReads_ro_arg {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {st1 st2 : PoolState} {x1 x2 xR : BitVec 64} {vx1 vx2 : ArfVal}
    (harg : (x1 = xR ∧ x2 = xR) ∨ ∃ (sz : Nat) (e : RoEntry),
      some 24 = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e)
    (hr1 : ArfReads st1 (mW.union cfg.mC1) x1 vx1)
    (hr2 : ArfReads st2 (mW.union cfg.mC2) x2 vx2) :
    ArfReads st1 (mW.union cfg.mR) xR vx1 ∧ (vx1 = .finite 0 ↔ vx2 = .finite 0) ∧
    ((∃ q, vx1 = .finite q) ↔ (∃ q, vx2 = .finite q)) ∧ (vx1 = .nan ↔ vx2 = .nan) ∧
    (st1 = st2 → vx1 = vx2) := by
  obtain ⟨m1, e1, s1, hwf1, l01, l11, l21⟩ := hr1
  obtain ⟨m2, e2, s2, hwf2, l02, l12, l22⟩ := hr2
  obtain ⟨rfl, l0R⟩ := loadVal_ro_arg0 hwf hdR hd1 hd2 harg (fun _ h => by cases h; decide) l01 l02
  obtain ⟨rfl, l1R⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 8)
    (fun _ h => by cases h; decide) l11 l12
  obtain ⟨rfl, l2R⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 16)
    (fun _ h => by cases h; decide) l21 l22
  exact ⟨⟨m1, e1, s1, hwf1, l0R, l1R, l2R⟩,
    (arfWord_isZero_iff hwf1).trans (arfWord_isZero_iff hwf2).symm,
    (arfWord_isFinite_iff hwf1).trans (arfWord_isFinite_iff hwf2).symm,
    (arfWord_isNan_iff hwf1).trans (arfWord_isNan_iff hwf2).symm,
    fun hst => by subst hst; exact arfWord_wf_unique hwf1 hwf2⟩

private theorem acbAt_ro_arg {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {st1 st2 : PoolState} {z1 z2 zR : BitVec 64} {vz1 vz2 : AcbVal} {R1 R2 : Mem 64 → Prop}
    (harg : (z1 = zR ∧ z2 = zR) ∨ ∃ (sz : Nat) (e : RoEntry),
      some 80 = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 z1 z2 zR e)
    (h1 : (AcbAt st1 z1 vz1 ⋆ R1) (mW.union cfg.mC1))
    (h2 : (AcbAt st2 z2 vz2 ⋆ R2) (mW.union cfg.mC2)) :
    (∃ mSub : Mem 64, memSub mSub (mW.union cfg.mR) ∧ AcbAt st1 zR vz1 mSub ∧
      (∀ k, k ∈ mSub ↔ inByteIv zR 80 k)) ∧
    vz1.isFinite = vz2.isFinite ∧ vz1.isExactZero = vz2.isExactZero ∧ vz1.isReal = vz2.isReal ∧
    (st1 = st2 → vz1 = vz2) := by
  have hu1 := acbAt_unpack h1; have hu2 := acbAt_unpack h2
  have hargA : (z1 = zR ∧ z2 = zR) ∨ ∃ (sz : Nat) (e : RoEntry),
      some 40 = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 z1 z2 zR e := by
    rcases harg with h | ⟨sz, e, hsz, hm, hle, hv⟩
    · exact Or.inl h
    · cases Option.some.inj hsz; exact Or.inr ⟨40, e, rfl, hm, by omega, hv⟩
  have hr1a : ArbReads st1 (mW.union cfg.mC1) z1 vz1.1 :=
    arfReads_of_arbAt_sep (by framecalc using hu1 : (ArbAt st1 z1 vz1.1 ⋆ _) _)
  have hr2a : ArbReads st2 (mW.union cfg.mC2) z2 vz2.1 :=
    arfReads_of_arbAt_sep (by framecalc using hu2 : (ArbAt st2 z2 vz2.1 ⋆ _) _)
  obtain ⟨_, hfin1, hz1, heq1⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hargA hr1a hr2a
  let cfg40 : RoCfg := ⟨cfg.mC1, cfg.mC2, cfg.mR,
    cfg.entries.map (fun e => ⟨e.pC1 + 40#64, e.pC2 + 40#64, e.pR + 40#64, e.sz - 40⟩)⟩
  have hwf40 : cfg40.Wf := ⟨hwf.1, fun e' he' j hj => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    dsimp only at hj ⊢
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using hwf.2 e he (40 + j) (by omega)⟩
  have hargB' : (z1 + 40#64 = zR + 40#64 ∧ z2 + 40#64 = zR + 40#64) ∨
      ∃ (sz : Nat) (e : RoEntry), some 40 = some sz ∧ e ∈ cfg40.entries ∧ sz ≤ e.sz ∧
        ValRelEntry i64 (z1 + 40#64) (z2 + 40#64) (zR + 40#64) e := by
    rcases harg with ⟨rfl, rfl⟩ | ⟨sz, e, hsz, hm, hle, hp1, hp2, hpR⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · cases Option.some.inj hsz
      exact Or.inr ⟨40, ⟨e.pC1 + 40#64, e.pC2 + 40#64, e.pR + 40#64, e.sz - 40⟩, rfl,
        List.mem_map_of_mem hm, by dsimp only; omega, by simp [ValRelEntry, hp1, hp2, hpR]⟩
  have hr1b : ArbReads st1 (mW.union cfg.mC1) (z1 + 40#64) vz1.2 :=
    arfReads_of_arbAt_sep (by framecalc using hu1 : (ArbAt st1 (z1 + 40#64) vz1.2 ⋆ _) _)
  have hr2b : ArbReads st2 (mW.union cfg.mC2) (z2 + 40#64) vz2.2 :=
    arfReads_of_arbAt_sep (by framecalc using hu2 : (ArbAt st2 (z2 + 40#64) vz2.2 ⋆ _) _)
  obtain ⟨_, hfin2, hz2, heq2⟩ := arbReads_ro_arg hwf40 hdR hd1 hd2 hargB' hr1b hr2b
  have hsubR : ∃ mSub : Mem 64, memSub mSub (mW.union cfg.mR) ∧ AcbAt st1 zR vz1 mSub ∧
      (∀ k, k ∈ mSub ↔ inByteIv zR 80 k) := by
    rcases harg with ⟨hz1, hz2⟩ | ⟨sz, e, hsz, heMem, hle, hp1, hp2, hpR⟩
    · subst z1; subst z2
      obtain ⟨mF, _, _, _, hDF, hF1, _, _, _, hsepR, _⟩ :=
        roLift_sep_split hdR hd1 hd2 hwf.1 (D := inByteIv zR 80)
          (fun _ => acbAt_dom) (fun _ => acbAt_dom) h1 h2
      obtain ⟨_, mRest, huR, hdFR, rfl, rfl⟩ := sep_iff.mp hsepR
      exact ⟨mF, memSub_union_left hdFR (by rw [huR]; exact fun _ _ h => h), hF1, hDF⟩
    · cases Option.some.inj hsz; subst hp1; subst hp2; subst hpR
      obtain ⟨m1, mR1, hu1, hd1', hA1, _⟩ := sep_iff.mp h1
      obtain ⟨hAtC, hdomC, hgetC⟩ := acbReads_copy_at (pC := e.pR)
        ⟨m1, memSub_union_left hd1' (by rw [hu1]; exact fun _ _ h => h), hA1⟩
      have hsubCopy : memSub (copyBytesAt (mW.union cfg.mC1) e.pC1 e.pR 80) (mW.union cfg.mR) := by
        intro k v hk
        obtain ⟨j, hj, rfl⟩ := (hdomC k).mp (mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl))
        have h1j := (hgetC j hj).1; rw [hk] at h1j
        have hwfj := hwf.2 e heMem j (by omega)
        rw [union_eq, getElem?_union, hwfj.1] at h1j
        have hmr : cfg.mR[e.pR + BitVec.ofNat 64 j]? = some v := by
          cases hm : cfg.mR[e.pR + BitVec.ofNat 64 j]? with
          | none => simp [hm] at hwfj
          | some b => rw [hm] at h1j; have hv := Option.some.inj h1j; subst hv; rfl
        rw [union_eq, getElem?_union, hmr]; rfl
      exact ⟨copyBytesAt (mW.union cfg.mC1) e.pC1 e.pR 80, hsubCopy, hAtC, hdomC⟩
  exact ⟨hsubR, by simp [AcbVal.isFinite, hfin1, hfin2],
    by simp [AcbVal.isExactZero, hz1, hz2], by simp [AcbVal.isReal, hz2],
    fun hst => Prod.ext (heq1 hst) (heq2 hst)⟩

/-! ## 3. Leaf `Spec.Le (Spec.roLiftMask S mask) S` Bridges -/

private theorem biPoolAt_dom_ext {pool : BitVec 64} {st st' : PoolState} {m : Mem 64}
    (hExt : st.Extends st') (hm : BiPool.At pool st' m) :
    ∀ k, k ∈ m ↔ biPoolDom pool st.limbsPtr st.scratchPtr st.limbs.length st.scratch.length k :=
  fun k => by rw [biPoolAt_dom hm k, hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1]

private theorem arbCtxPtrs_dom_ext {ctx pool scr : BitVec 64} {st st' : PoolState} {cap : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : ArbCtxPtrs ctx pool st' scr cap m) :
    ∀ k, k ∈ m ↔ arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length
      st.scratch.length k := fun k => by
  rw [arbCtxPtrs_dom hm k, hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1]

private theorem acbCtxPtrs_dom_ext {ctx pool scr : BitVec 64} {st st' : PoolState} {cap : Nat}
    {m : Mem 64} (hExt : st.Extends st') (hm : AcbCtxPtrs ctx pool st' scr cap m) :
    ∀ k, k ∈ m ↔ arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length
      st.scratch.length k := fun k => by
  rw [acbCtxPtrs_dom hm k, hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1]

public theorem roLift_bi_is_neg :
    Spec.Le (Spec.roLiftMask biIsNegSpec (caAcbCalleeMask "bi_is_neg")) biIsNegSpec := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, ⟨⟩⟩, ⟨p2, a2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, _⟩, ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩,
    ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  have := BigInt.Denotes.eq_unique hd1' hd2'; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, z1, R, hwf1, hd1', hmR, hQ _ mW hdR hd1 hd2 hP1 hP2⟩

public theorem roLift_bi_cmp :
    Spec.Le (Spec.roLiftMask biCmpSpec (caAcbCalleeMask "bi_cmp")) biCmpSpec := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, b1, ⟨⟩⟩, ⟨p2, a2, b2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, hb, _⟩, ⟨st1, za1, zb1, R1, hwf1, hda1, hdb1, hm1, hP1⟩,
    ⟨st2, za2, zb2, R2, hwf2, hda2, hdb2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  obtain ⟨rfl, rfl⟩ := roNone_eq hb
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  have := BigInt.Denotes.eq_unique hda1 hda2; subst this
  have := BigInt.Denotes.eq_unique hdb1 hdb2; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, za1, zb1, R, hwf1, hda1, hdb1, hmR, hQ _ mW hdR hd1 hd2 hP1 hP2⟩

public theorem roLift_bi_from_i64 :
    Spec.Le (Spec.roLiftMask (biFromI64Spec.or biFromI64OomSpec) (caAcbCalleeMask "bi_from_i64"))
      (biFromI64Spec.or biFromI64OomSpec) := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hx
  rcases hs1 with ⟨st1, R1, hwf1, hb1, hm1, hP1⟩ | ⟨st1, R1, hwf1, hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, R2, hwf2, hb2, hm2, hP2⟩ | ⟨st2, R2, hwf2, hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
     (fun _ => biPoolAt_dom) hm1 hm2)
  · exact Or.inl ⟨st1, R, hwf1, hb1, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inl ⟨st1, R, hwf1, hb1, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he (Or.inr hd) m2⟩)⟩
  · exact Or.inl ⟨st1, R, hwf1, hb2, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he (Or.inr hd) m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inr ⟨st1, R, hwf1, hmR, fun res st' m' hw he hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 res st' _ hw he hd m1, hP2 res st' _ hw he hd m2⟩)⟩

public theorem roLift_bi_neg :
    Spec.Le (Spec.roLiftMask (biNegSpec.or biNegOomSpec) (caAcbCalleeMask "bi_neg"))
      (biNegSpec.or biNegOomSpec) := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, ⟨⟩⟩, ⟨p2, a2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  rcases hs1 with ⟨st1, za1, R1, hwf1, hd1', hb1, hm1, hP1⟩ |
    ⟨st1, za1, R1, hwf1, hd1', hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, za2, R2, hwf2, hd2', hb2, hm2, hP2⟩ |
    ⟨st2, za2, R2, hwf2, hd2', hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hz := BigInt.Denotes.eq_unique hd1' hd2'; subst hz
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
     (fun _ => biPoolAt_dom) hm1 hm2)
  · exact Or.inl ⟨st1, za1, R, hwf1, hd1', hb1, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inl ⟨st1, za1, R, hwf1, hd1', hb1, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he (Or.inr hd) m2⟩)⟩
  · exact Or.inl ⟨st1, za1, R, hwf1, hd1', hb2, hmR, fun res st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he (Or.inr hd) m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inr ⟨st1, za1, R, hwf1, hd1', hmR, fun res st' m' hw he hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 res st' _ hw he hd m1, hP2 res st' _ hw he hd m2⟩)⟩

public theorem roLift_bi_bin {f : Int → Int → Int} {cost : Nat → Nat → Nat}
    {scrReq : Nat → Nat → Nat} {Sbud Soom : Spec [i64, i64, i64] [i64]}
    (hBud : Sbud = fun (pool, a, b, ()) m Q _ =>
      ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
        biLimbs za ≤ biOpLimbLimit ∧ biLimbs zb ≤ biOpLimbLimit ∧
        cost (biLimbs za) (biLimbs zb) ≤ st.freeLimbs ∧
        scrReq (biLimbs za) (biLimbs zb) ≤ st.scratch.length ∧ (BiPool.At pool st ⋆ R) m ∧
        ∀ res st' m', st'.Wf → st.Extends st' →
          st'.len ≤ st.len + cost (biLimbs za) (biLimbs zb) → res ≠ 0#64 →
          BigInt.Denotes st' res (f za zb) → (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m')
    (hOom : Soom = fun (pool, a, b, ()) m Q _ =>
      ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧ (BiPool.At pool st ⋆ R) m ∧
        ∀ res st' m', st'.Wf → st.Extends st' →
          (res = 0#64 ∨ BigInt.Denotes st' res (f za zb)) →
          (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    Spec.Le (Spec.roLiftMask (Sbud.or Soom) [none, none, none]) (Sbud.or Soom) := by
  subst hBud; subst hOom
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, b1, ⟨⟩⟩, ⟨p2, a2, b2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, hb, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  obtain ⟨rfl, rfl⟩ := roNone_eq hb
  rcases hs1 with ⟨st1, za1, zb1, R1, hwf1, hda1, hdb1, l1, l2, l3, l4, hm1, hP1⟩ |
    ⟨st1, za1, zb1, R1, hwf1, hda1, hdb1, hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, za2, zb2, R2, hwf2, hda2, hdb2, r1, r2, r3, r4, hm2, hP2⟩ |
    ⟨st2, za2, zb2, R2, hwf2, hda2, hdb2, hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hza := BigInt.Denotes.eq_unique hda1 hda2; subst hza
   have hzb := BigInt.Denotes.eq_unique hdb1 hdb2; subst hzb
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
     (fun _ => biPoolAt_dom) hm1 hm2)
  · exact Or.inl ⟨st1, za1, zb1, R, hwf1, hda1, hdb1, l1, l2, l3, l4, hmR,
      fun res st' m' hw he hl hnz hd hm' =>
        hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
          (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inl ⟨st1, za1, zb1, R, hwf1, hda1, hdb1, l1, l2, l3, l4, hmR,
      fun res st' m' hw he hl hnz hd hm' =>
        hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
          (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hd m1, hP2 res st' _ hw he (Or.inr hd) m2⟩)⟩
  · exact Or.inl ⟨st1, za1, zb1, R, hwf1, hda1, hdb1, r1, r2, r3, r4, hmR,
      fun res st' m' hw he hl hnz hd hm' =>
        hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
          (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he (Or.inr hd) m1, hP2 res st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inr ⟨st1, za1, zb1, R, hwf1, hda1, hdb1, hmR, fun res st' m' hw he hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 res st' _ hw he hd m1, hP2 res st' _ hw he hd m2⟩)⟩

public theorem roLift_bi_divmod :
    Spec.Le (Spec.roLiftMask (biDivModSpec.or biDivModOomSpec) (caAcbCalleeMask "bi_divmod"))
      (biDivModSpec.or biDivModOomSpec) := by
  rintro ⟨pool, a, b, remOut, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, b1, r1, ⟨⟩⟩, ⟨p2, a2, b2, r2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, hb, hr, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  obtain ⟨rfl, rfl⟩ := roNone_eq hb; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  rcases hs1 with ⟨st1, za1, zb1, o1, R1, hwf1, hda1, hdb1, l1, l2, l3, l4, hm1, hz1, hP1⟩ |
    ⟨st1, za1, zb1, o1, R1, hwf1, hda1, hdb1, hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, za2, zb2, o2, R2, hwf2, hda2, hdb2, r1, r2, r3, r4, hm2, hz2, hP2⟩ |
    ⟨st2, za2, zb2, o2, R2, hwf2, hda2, hdb2, hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hza := BigInt.Denotes.eq_unique hda1 hda2; subst hza
   have hzb := BigInt.Denotes.eq_unique hdb1 hdb2; subst hzb
   let D : BitVec 64 → Prop := fun k =>
     biPoolDom pool st1.limbsPtr st1.scratchPtr st1.limbs.length st1.scratch.length k ∨
       (remOut ≠ 0#64 ∧ inByteIv remOut 8 k)
   have hD : ∀ {st0 : PoolState} {w : BitVec 64} {m0 : Mem 64}, st1.Extends st0 →
       (BiPool.At pool st0 ⋆ optCell64 remOut w) m0 → ∀ k, k ∈ m0 ↔ D k :=
     fun hE h => sep_dom (fun _ => biPoolAt_dom_ext hE) (fun _ => optCell64_dom) h
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
     (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ optCell64 remOut o1) ⋆ R1) _)
     (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ optCell64 remOut o2) ⋆ R2) _)
     (fun _ => hD (PoolState.Extends.refl st1)) (fun _ => hD (PoolState.Extends.refl st1))
   have hmR' : (BiPool.At pool st1 ⋆ optCell64 remOut o1 ⋆ R) (mW.union cfg.mR) := by
     framecalc using hmR)
  · exact Or.inl ⟨st1, za1, zb1, o1, R, hwf1, hda1, hdb1, l1, l2, l3, l4, hmR',
      fun hz => hQ _ mW hdR hd1 hd2 (hz1 hz) (hz2 hz),
      fun hzb qh rh st' m' hw he hl hnz hqd hrm hm' =>
        hStep (BiPool.At pool st' ⋆ optCell64 remOut rh) (qh, ()) m' (by framecalc using hm')
          (fun _ => hD he) (fun _ _ _ _ _ m1 m2 =>
            ⟨hP1 hzb qh rh st' _ hw he hl hnz hqd hrm (by framecalc using m1),
             hP2 hzb qh rh st' _ hw he hl hnz hqd hrm (by framecalc using m2)⟩)⟩
  · exact Or.inl ⟨st1, za1, zb1, o1, R, hwf1, hda1, hdb1, l1, l2, l3, l4, hmR',
      fun hz => hQ _ mW hdR hd1 hd2 (hz1 hz)
        (hP2 0#64 o2 st1 _ hwf1 (PoolState.Extends.refl st1) (Or.inl rfl) hm2),
      fun hzb qh rh st' m' hw he hl hnz hqd hrm hm' =>
        hStep (BiPool.At pool st' ⋆ optCell64 remOut rh) (qh, ()) m' (by framecalc using hm')
          (fun _ => hD he) (fun _ _ _ _ _ m1 m2 =>
            ⟨hP1 hzb qh rh st' _ hw he hl hnz hqd hrm (by framecalc using m1),
             hP2 qh rh st' _ hw he (Or.inr ⟨hzb, hqd, hrm⟩) (by framecalc using m2)⟩)⟩
  · exact Or.inl ⟨st1, za1, zb1, o1, R, hwf1, hda1, hdb1, r1, r2, r3, r4, hmR',
      fun hz => hQ _ mW hdR hd1 hd2
        (hP1 0#64 o1 st1 _ hwf1 (PoolState.Extends.refl st1) (Or.inl rfl) hm1) (hz2 hz),
      fun hzb qh rh st' m' hw he hl hnz hqd hrm hm' =>
        hStep (BiPool.At pool st' ⋆ optCell64 remOut rh) (qh, ()) m' (by framecalc using hm')
          (fun _ => hD he) (fun _ _ _ _ _ m1 m2 =>
            ⟨hP1 qh rh st' _ hw he (Or.inr ⟨hzb, hqd, hrm⟩) (by framecalc using m1),
             hP2 hzb qh rh st' _ hw he hl hnz hqd hrm (by framecalc using m2)⟩)⟩
  · exact Or.inr ⟨st1, za1, zb1, o1, R, hwf1, hda1, hdb1, hmR',
      fun qh rh st' m' hw he hres hm' =>
        hStep (BiPool.At pool st' ⋆ optCell64 remOut rh) (qh, ()) m' (by framecalc using hm')
          (fun _ => hD he) (fun _ _ _ _ _ m1 m2 =>
            ⟨hP1 qh rh st' _ hw he hres (by framecalc using m1),
             hP2 qh rh st' _ hw he hres (by framecalc using m2)⟩)⟩

/-! ### 3B. `Mag` Leaf Bridges (`17` Functions) -/

private theorem roLift_mag_ro2 {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {x1 x2 xR xm1 xe1 xm2 xe2 : BitVec 64}
    (harg : (x1 = xR ∧ x2 = xR) ∨ ∃ (sz : Nat) (e : RoEntry),
      some 16 = some sz ∧ e ∈ cfg.entries ∧ sz ≤ e.sz ∧ ValRelEntry i64 x1 x2 xR e)
    (l01 : loadVal (mW.union cfg.mC1) i64 x1 = some xm1)
    (l11 : loadVal (mW.union cfg.mC1) i64 (x1 + 8#64) = some xe1)
    (l02 : loadVal (mW.union cfg.mC2) i64 x2 = some xm2)
    (l12 : loadVal (mW.union cfg.mC2) i64 (x2 + 8#64) = some xe2) :
    xm1 = xm2 ∧ xe1 = xe2 ∧ loadVal (mW.union cfg.mR) i64 xR = some xm1 ∧
    loadVal (mW.union cfg.mR) i64 (xR + 8#64) = some xe1 := by
  obtain ⟨rfl, l0R⟩ := loadVal_ro_arg0 hwf hdR hd1 hd2 harg (fun _ h => by cases h; decide) l01 l02
  obtain ⟨rfl, l1R⟩ := loadVal_ro_arg hwf hdR hd1 hd2 harg (off := 8)
    (fun _ h => by cases h; decide) l11 l12
  exact ⟨rfl, rfl, l0R, l1R⟩

public theorem roLift_mag_const {v : Option Rat} {S : Spec [i64] []}
    (hS : S = fun (z, ()) m Q _ => ∃ R, (MagSlot z ⋆ R) m ∧ ∀ m', (MagAt z v ⋆ R) m' → Q () m') :
    Spec.Le (Spec.roLiftMask S [none]) S := by
  subst hS
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, ⟨⟩⟩, ⟨z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, _⟩, ⟨R1, hm1, hP1⟩, ⟨R2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨R, hmR, fun m' hm' => hStep (MagAt z v) () m' (fun _ => magAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ m1, hP2 _ m2⟩)⟩

public theorem roLift_mag_pred {f : Option Rat → BitVec 64} {S : Spec [i64] [i64]}
    (hS : S = fun (x, ()) m Q _ => ∃ v R, (MagAt x v ⋆ R) m ∧ Q (f v, ()) m) :
    Spec.Le (Spec.roLiftMask S [some 16]) S := by
  subst hS
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, ⟨v1, R1, hm1, hP1⟩, ⟨v2, R2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨m1, e1, hw1, rfl, l01, l11, _⟩ := magAt_load_pair_ops hm1
  obtain ⟨m2, e2, _, rfl, l02, l12, _⟩ := magAt_load_pair_ops hm2
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hx l01 l11 l02 l12
  obtain ⟨R, hmR⟩ := magAt_sep_of_loadVal hw1 l0R l1R
  exact ⟨MagWord.val m1 e1, R, hmR, hQ _ mW hdR hd1 hd2 hP1 hP2⟩

public theorem roLift_mag_un2 {P : Option Rat → Option Rat → Prop} {S : Spec [i64, i64] []}
    (hS : S = fun (z, x, ()) m Q _ =>
      ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
        loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧ MagWord.Wf xm xe ∧
        (MagSlot z ⋆ R) m ∧ ∀ vz m', P (MagWord.val xm xe) vz → (MagAt z vz ⋆ R) m' → Q () m') :
    Spec.Le (Spec.roLiftMask S [none, some 16]) S := by
  subst hS
  rintro ⟨z, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, ⟨⟩⟩, ⟨z2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, _⟩, ⟨m1, e1, R1, l01, l11, hw1, hm1, hP1⟩,
    ⟨m2, e2, R2, l02, l12, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hx l01 l11 l02 l12
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨m1, e1, R, l0R, l1R, hw1, hmR, fun vz m' hp hm' =>
    hStep (MagAt z vz) () m' (fun _ => magAt_dom) hm'
      (fun _ _ _ _ _ m1 m2 => ⟨hP1 vz _ hp m1, hP2 vz _ hp m2⟩)⟩

public theorem roLift_mag_set :
    Spec.Le (Spec.roLiftMask magSetSpec (caAcbCalleeMask "mag_set")) magSetSpec := by
  rintro ⟨z, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, ⟨⟩⟩, ⟨z2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, _⟩, ⟨m1, e1, R1, l01, l11, hw1, hm1, hP1⟩,
    ⟨m2, e2, R2, l02, l12, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hx l01 l11 l02 l12
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨m1, e1, R, l0R, l1R, hw1, hmR, fun m' hm' =>
    hStep (MagAt z _) () m' (fun _ => magAt_dom) hm' (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ m1, hP2 _ m2⟩)⟩

public theorem roLift_mag_ui {P : BitVec 64 → Option Rat → Prop} {S : Spec [i64, i64] []}
    (hS : S = fun (z, x, ()) m Q _ =>
      ∃ R, (MagSlot z ⋆ R) m ∧ ∀ v m', P x v → (MagAt z v ⋆ R) m' → Q () m') :
    Spec.Le (Spec.roLiftMask S [none, none]) S := by
  subst hS
  rintro ⟨z, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, ⟨⟩⟩, ⟨z2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, _⟩, ⟨R1, hm1, hP1⟩, ⟨R2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz; obtain ⟨rfl, rfl⟩ := roNone_eq hx
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨R, hmR, fun v m' hp hm' => hStep (MagAt z v) () m' (fun _ => magAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 v _ hp m1, hP2 v _ hp m2⟩)⟩

public theorem roLift_mag_set_ui :
    Spec.Le (Spec.roLiftMask magSetUiSpec (caAcbCalleeMask "mag_set_ui")) magSetUiSpec := by
  rintro ⟨z, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, ⟨⟩⟩, ⟨z2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, _⟩, ⟨R1, hm1, hP1⟩, ⟨R2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz; obtain ⟨rfl, rfl⟩ := roNone_eq hx
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨R, hmR, fun v m' hl h0 hm' => hStep (MagAt z v) () m' (fun _ => magAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 v _ hl h0 m1, hP2 v _ hl h0 m2⟩)⟩

public theorem roLift_mag_set_ui_2exp_si :
    Spec.Le (Spec.roLiftMask magSetUi2ExpSiSpec (caAcbCalleeMask "mag_set_ui_2exp_si"))
      magSetUi2ExpSiSpec := by
  rintro ⟨z, x, e, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, e1, ⟨⟩⟩, ⟨z2, x2, e2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, he, _⟩, ⟨R1, hm1, hP1⟩, ⟨R2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz; obtain ⟨rfl, rfl⟩ := roNone_eq hx
  obtain ⟨rfl, rfl⟩ := roNone_eq he
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨R, hmR, fun v m' hl h0 hm' => hStep (MagAt z v) () m' (fun _ => magAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 v _ hl h0 m1, hP2 v _ hl h0 m2⟩)⟩

public theorem roLift_mag_un_param {P : Option Rat → BitVec 64 → Option Rat → Prop}
    {S : Spec [i64, i64, i64] []}
    (hS : S = fun (z, x, e, ()) m Q _ =>
      ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
        loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧ MagWord.Wf xm xe ∧
        (MagSlot z ⋆ R) m ∧ ∀ vz m', P (MagWord.val xm xe) e vz → (MagAt z vz ⋆ R) m' → Q () m') :
    Spec.Le (Spec.roLiftMask S [none, some 16, none]) S := by
  subst hS
  rintro ⟨z, x, e, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, e1, ⟨⟩⟩, ⟨z2, x2, e2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, he, _⟩, ⟨m1, k1, R1, l01, l11, hw1, hm1, hP1⟩,
    ⟨m2, k2, R2, l02, l12, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz; obtain ⟨rfl, rfl⟩ := roNone_eq he
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hx l01 l11 l02 l12
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨m1, k1, R, l0R, l1R, hw1, hmR, fun vz m' hp hm' =>
    hStep (MagAt z vz) () m' (fun _ => magAt_dom) hm'
      (fun _ _ _ _ _ m1 m2 => ⟨hP1 vz _ hp m1, hP2 vz _ hp m2⟩)⟩

public theorem roLift_mag_bin_param {P : Option Rat → Option Rat → Option Rat → Prop}
    {S : Spec [i64, i64, i64] []}
    (hS : S = fun (z, x, y, ()) m Q _ =>
      ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
        loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
        loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
        MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧ (MagSlot z ⋆ R) m ∧
        ∀ vz m', P (MagWord.val xm xe) (MagWord.val ym ye) vz → (MagAt z vz ⋆ R) m' → Q () m') :
    Spec.Le (Spec.roLiftMask S [none, some 16, some 16]) S := by
  subst hS
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, x1, y1, ⟨⟩⟩, ⟨z2, x2, y2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, hx, hy, _⟩,
    ⟨xm1, xe1, ym1, ye1, R1, lx01, lx11, ly01, ly11, hwx1, hwy1, hm1, hP1⟩,
    ⟨xm2, xe2, ym2, ye2, R2, lx02, lx12, ly02, ly12, _, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨rfl, rfl, lx0R, lx1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hx lx01 lx11 lx02 lx12
  obtain ⟨rfl, rfl, ly0R, ly1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hy ly01 ly11 ly02 ly12
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨xm1, xe1, ym1, ye1, R, lx0R, lx1R, ly0R, ly1R, hwx1, hwy1, hmR, fun vz m' hp hm' =>
    hStep (MagAt z vz) () m' (fun _ => magAt_dom) hm'
      (fun _ _ _ _ _ m1 m2 => ⟨hP1 vz _ hp m1, hP2 vz _ hp m2⟩)⟩

/-! ### 3C. `ArfOom` Leaf Bridges (`18` Functions) -/

public theorem roLift_arb_ctx_alloc :
    Spec.Le (Spec.roLiftMask arbCtxAllocSpec (caAcbCalleeMask "arb_ctx_alloc"))
      arbCtxAllocSpec := by
  rintro ⟨ctx, bytes, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨c1, b1, ⟨⟩⟩, ⟨c2, b2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hc, hb, _⟩, ⟨pool1, scr1, cap1, R1, hc1, hp1, hf1, hm1, hP1⟩,
    ⟨pool2, scr2, cap2, R2, hc2, _, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hb
  have hpool := cell64_eq_both hd1 hd2 hwf.1 (a := ctx)
    (by framecalc using hm1) (by framecalc using hm2); subst hpool
  have hscr := cell64_eq_both hd1 hd2 hwf.1 (a := ctx + 8#64)
    (by framecalc using hm1) (by framecalc using hm2); subst hscr
  have hcapB := cell64_eq_both hd1 hd2 hwf.1 (a := ctx + 16#64)
    (by framecalc using hm1) (by framecalc using hm2)
  have hcap : cap1 = cap2 := by
    have ht := congrArg BitVec.toNat hcapB
    have h64 : (2 ^ 64 : Nat) = 64 * 2 ^ 58 := by
      have h0 : (64 : Nat) = 6 + 58 := by decide
      have h2 : (2 : Nat) ^ 6 = 64 := by decide
      calc (2 ^ 64 : Nat) = 2 ^ (6 + 58) := congrArg (2 ^ ·) h0
        _ = 2 ^ 6 * 2 ^ 58 := Nat.pow_add 2 6 58
        _ = 64 * 2 ^ 58 := congrArg (· * 2 ^ 58) h2
    have hpos : 0 < 2 ^ 58 := Nat.pow_pos (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  subst hcap
  have h24 : ∀ k, inByteIv ctx 24 k ↔
      inByteIv ctx 8 k ∨ inByteIv (ctx + 8#64) 8 k ∨ inByteIv (ctx + 16#64) 8 k := fun k => by
    rw [show (24 : Nat) = 8 + (8 + 8) by decide]; simp only [inByteIv_split, BitVec.add_assoc]; rfl
  have hD0 : ∀ m0, (cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) scr1 ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap1) ⋆ region scr1 cap1) m0 →
      ∀ k, k ∈ m0 ↔ inByteIv ctx 24 k ∨ inByteIv scr1 cap1 k := fun m0 hm0 k => by
    have h1 := sep_dom (fun _ h => sep_dom (fun _ h => sep_dom (fun _ => cell64_dom)
      (fun _ => cell64_dom) h) (fun _ => cell64_dom) h) (fun _ => region_dom)
      (by framecalc using hm0 : (((cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) scr1) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 cap1)) ⋆ region scr1 cap1) m0) k
    rw [h24 k]; grind
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 : ((cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) scr1 ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap1) ⋆ region scr1 cap1) ⋆ R1) _)
    (by framecalc using hm2 : ((cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) scr1 ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap1) ⋆ region scr1 cap1) ⋆ R2) _) hD0 hD0
  refine ⟨pool1, scr1, cap1, R, hc1, hp1, hf1, by framecalc using hmR, fun ret m' hres => ?_⟩
  rcases hres with ⟨hret, hm'⟩ | ⟨hret, hnz, hal, hm'⟩
  · subst ret
    exact hStep (cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) scr1 ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap1) ⋆ region scr1 cap1)
      (0#64, ()) m' (by framecalc using hm') hD0 (fun _ _ _ _ _ m1 m2 =>
      ⟨hP1 0#64 _ (Or.inl ⟨rfl, by framecalc using m1⟩),
       hP2 0#64 _ (Or.inl ⟨rfl, by framecalc using m2⟩)⟩)
  · subst ret
    let al := (((if bytes.toNat = 0 then 8 else bytes.toNat) + 7) / 8) * 8
    have hDA : ∀ m0, (cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) (scr1 + BitVec.ofNat 64 al) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap1 - al)) ⋆ region scr1 al ⋆
        region (scr1 + BitVec.ofNat 64 al) (cap1 - al)) m0 →
        ∀ k, k ∈ m0 ↔ inByteIv ctx 24 k ∨ inByteIv scr1 cap1 k := fun m0 hA k => by
      have h1 := sep_dom (fun _ h => sep_dom (fun _ h => sep_dom (fun _ => cell64_dom)
        (fun _ => cell64_dom) h) (fun _ => cell64_dom) h)
        (fun _ h => sep_dom (fun _ => region_dom) (fun _ => region_dom) h)
        (by framecalc using hA : (((cell64 ctx pool1 ⋆
          cell64 (ctx + 8#64) (scr1 + BitVec.ofNat 64 al)) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap1 - al))) ⋆
          (region scr1 al ⋆ region (scr1 + BitVec.ofNat 64 al) (cap1 - al))) m0) k
      have hsp : inByteIv scr1 al k ∨ inByteIv (scr1 + BitVec.ofNat 64 al) (cap1 - al) k ↔
          inByteIv scr1 cap1 k := by rw [← inByteIv_split, Nat.add_sub_cancel' hal]
      rw [h24 k, ← hsp]; grind
    exact hStep (cell64 ctx pool1 ⋆ cell64 (ctx + 8#64) (scr1 + BitVec.ofNat 64 al) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap1 - al)) ⋆ region scr1 al ⋆
        region (scr1 + BitVec.ofNat 64 al) (cap1 - al))
      (scr1, ()) m' (by framecalc using hm') hDA (fun _ _ _ _ _ m1 m2 =>
      ⟨hP1 scr1 _ (Or.inr ⟨rfl, hnz, hal, by framecalc using m1⟩),
       hP2 scr1 _ (Or.inr ⟨rfl, hnz, hal, by framecalc using m2⟩)⟩)

public theorem roLift_arf_bi_bitlen :
    Spec.Le (Spec.roLiftMask arfBiBitlenSpec (caAcbCalleeMask "arf_bi_bitlen"))
      arfBiBitlenSpec := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, ⟨⟩⟩, ⟨p2, a2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, _⟩, ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩,
    ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  have := BigInt.Denotes.eq_unique hd1' hd2'; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, z1, R, hwf1, hd1', hmR, hQ _ mW hdR hd1 hd2 hP1 hP2⟩

public theorem roLift_arf_bi_top64 :
    Spec.Le (Spec.roLiftMask arfBiTop64Spec (caAcbCalleeMask "arf_bi_top64")) arfBiTop64Spec := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, ⟨⟩⟩, ⟨p2, a2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, _⟩, ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩,
    ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  have := BigInt.Denotes.eq_unique hd1' hd2'; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, z1, R, hwf1, hd1', hmR, fun t s hz hnz =>
    hQ _ mW hdR hd1 hd2 (hP1 t s hz hnz) (hP2 t s hz hnz)⟩

public theorem roLift_arf_bi_shl :
    Spec.Le (Spec.roLiftMask (arfBiShlSpec.or arfBiShlOomSpec) (caAcbCalleeMask "arf_bi_shl"))
      (arfBiShlSpec.or arfBiShlOomSpec) := by
  rintro ⟨pool, a, sh, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, s1, ⟨⟩⟩, ⟨p2, a2, s2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, hs, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  obtain ⟨rfl, rfl⟩ := roNone_eq hs
  rcases hs1 with ⟨st1, z1, R1, hwf1, hd1', hb1, hm1, hP1⟩ | ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, z2, R2, hwf2, hd2', hb2, hm2, hP2⟩ | ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hz := BigInt.Denotes.eq_unique hd1' hd2'; subst hz
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
     (fun _ => biPoolAt_dom) hm1 hm2)
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR, fun res st' m' hw he hl hnz hsh hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hsh hd m1, hP2 res st' _ hw he hl hnz hsh hd m2⟩)⟩
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR, fun res st' m' hw he hl hnz hsh hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hl hnz hsh hd m1, hP2 res st' _ hw he hsh hd m2⟩)⟩
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb2, hmR, fun res st' m' hw he hl hnz hsh hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res st' _ hw he hsh hd m1, hP2 res st' _ hw he hl hnz hsh hd m2⟩)⟩
  · exact Or.inr ⟨st1, z1, R, hwf1, hd1', hmR, fun res st' m' hw he hsh hd hm' =>
      hStep (BiPool.At pool st') (res, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 res st' _ hw he hsh hd m1, hP2 res st' _ hw he hsh hd m2⟩)⟩

public theorem roLift_arf_bi_shr_rnd :
    Spec.Le (Spec.roLiftMask (arfBiShrRndSpec.or arfBiShrRndOomSpec)
      (caAcbCalleeMask "arf_bi_shr_rnd")) (arfBiShrRndSpec.or arfBiShrRndOomSpec) := by
  rintro ⟨pool, a, sh, rnd, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, a1, s1, r1, ⟨⟩⟩, ⟨p2, a2, s2, r2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hp, ha, hs, hr, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq ha
  obtain ⟨rfl, rfl⟩ := roNone_eq hs; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  rcases hs1 with ⟨st1, z1, R1, hwf1, hd1', hb1, hm1, hP1⟩ | ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, z2, R2, hwf2, hd2', hb2, hm2, hP2⟩ | ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hz := BigInt.Denotes.eq_unique hd1' hd2'; subst hz
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
     (fun _ => biPoolAt_dom) hm1 hm2)
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR, fun res inx st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, inx, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res inx st' _ hw he hl hnz hd m1, hP2 res inx st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR, fun res inx st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, inx, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res inx st' _ hw he hl hnz hd m1, hP2 res inx st' _ hw he hd m2⟩)⟩
  · exact Or.inl ⟨st1, z1, R, hwf1, hd1', hb2, hmR, fun res inx st' m' hw he hl hnz hd hm' =>
      hStep (BiPool.At pool st') (res, inx, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 =>
          ⟨hP1 res inx st' _ hw he hd m1, hP2 res inx st' _ hw he hl hnz hd m2⟩)⟩
  · exact Or.inr ⟨st1, z1, R, hwf1, hd1', hmR, fun res inx st' m' hw he hd hm' =>
      hStep (BiPool.At pool st') (res, inx, ()) m' (fun _ => biPoolAt_dom_ext he) hm'
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 res inx st' _ hw he hd m1, hP2 res inx st' _ hw he hd m2⟩)⟩

public theorem roLift_arf_const_special {v : ArfVal}
    (hv : v = .finite 0 ∨ v = .posInf ∨ v = .negInf ∨ v = .nan) :
    Spec.Le (Spec.roLiftMask (arfConstSetSpec v) [none]) (arfConstSetSpec v) := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, ⟨st1, R1, hwf1, hm1, hP1⟩, ⟨st2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hx
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => arfSlot_dom)
    (fun _ => arfSlot_dom) hm1 hm2
  exact ⟨st1, R, hwf1, hmR, fun m' hm' =>
    hStep (ArfAt st1 x v) () m' (fun _ => arfAt_dom) hm' (fun _ _ _ _ _ m1 m2 =>
      ⟨hP1 _ m1, hP2 _ (sep_mono (fun _ => arfAt_st_indep_special hv) m2)⟩)⟩

private theorem arfIsZero_le_reads :
    Spec.Le (arfIsZeroSpec.or arfIsZeroReadsSpec) arfIsZeroReadsSpec :=
  fun _ _ _ _ h =>
    h.elim (fun ⟨st, vx, _, hwf, hm, hQ⟩ => ⟨st, vx, hwf, arfReads_of_arfAt_sep hm, hQ⟩) id

private theorem arfIsFinite_le_reads :
    Spec.Le (arfIsFiniteSpec.or arfIsFiniteReadsSpec) arfIsFiniteReadsSpec :=
  fun _ _ _ _ h =>
    h.elim (fun ⟨st, vx, _, hwf, hm, hQ⟩ => ⟨st, vx, hwf, arfReads_of_arfAt_sep hm, hQ⟩) id

private theorem arfIsNan_le_reads : Spec.Le (arfIsNanSpec.or arfIsNanReadsSpec) arfIsNanReadsSpec :=
  fun _ _ _ _ h =>
    h.elim (fun ⟨st, vx, _, hwf, hm, hQ⟩ => ⟨st, vx, hwf, arfReads_of_arfAt_sep hm, hQ⟩) id

private theorem arfSgn_le_reads : Spec.Le (arfSgnSpec.or arfSgnReadsSpec) arfSgnReadsSpec := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X (⟨st, vx, R, hwf, hm, hQ⟩ | h)
  · exact ⟨st, vx, ArfAt st x vx ⋆ R, hwf,
      arfReads_of_arfAt_sep (by framecalc using hm : (ArfAt st x vx ⋆ _) m),
      by framecalc using hm, hQ⟩
  · exact h

private theorem arfGetMag_le_reads :
    Spec.Le (arfGetMagSpec.or arfGetMagReadsSpec) arfGetMagReadsSpec := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X (⟨st, vx, R, hwf, hm, hQ⟩ | h)
  · exact ⟨st, vx, ArfAt st x vx ⋆ R, hwf,
      arfReads_of_arfAt_sep (by framecalc using hm : (ArfAt st x vx ⋆ _) m),
      by framecalc using hm, fun vr m' hl _ hm' => hQ vr m' hl (by framecalc using hm')⟩
  · exact h

private theorem arfGetMagLower_le_reads :
    Spec.Le (arfGetMagLowerSpec.or arfGetMagLowerReadsSpec) arfGetMagLowerReadsSpec := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X (⟨st, vx, R, hwf, hm, hQ⟩ | h)
  · exact ⟨st, vx, ArfAt st x vx ⋆ R, hwf,
      arfReads_of_arfAt_sep (by framecalc using hm : (ArfAt st x vx ⋆ _) m),
      by framecalc using hm, fun vr m' hl hm' => hQ vr m' hl (by framecalc using hm')⟩
  · exact h

private theorem arfCmpAbsMag_le_reads :
    Spec.Le (arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec) arfCmpAbsMagReadsSpec := by
  rintro ⟨pool, x, mp, ⟨⟩⟩ m Q X (⟨st, vx, vm, R, hwf, hm, hQ⟩ | h)
  · exact ⟨st, vx, vm, ArfAt st x vx ⋆ MagAt mp vm ⋆ R, hwf,
      arfReads_of_arfAt_sep (by framecalc using hm : (ArfAt st x vx ⋆ _) m),
      ⟨BiPool.At pool st ⋆ ArfAt st x vx ⋆ R, by framecalc using hm⟩,
      by framecalc using hm, hQ⟩
  · exact h

public theorem roLift_arf_is_zero :
    Spec.Le (Spec.roLiftMask (arfIsZeroSpec.or arfIsZeroReadsSpec) (caAcbCalleeMask "arf_is_zero"))
      (arfIsZeroSpec.or arfIsZeroReadsSpec) := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨st1, vx1, hwf1, hr1, hP1⟩ := arfIsZero_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, _, hr2, hP2⟩ := arfIsZero_le_reads _ _ _ _ hs2
  obtain ⟨hrR, hzIff, _, _, _⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have hite : (if vx1 = .finite 0 then (1#64 : BitVec 64) else 0#64) =
      (if vx2 = .finite 0 then 1#64 else 0#64) := by
    by_cases h : vx1 = .finite 0 <;> simp [h, hzIff.mp, mt hzIff.mpr]
  exact Or.inr ⟨st1, vx1, hwf1, hrR, hQ _ mW hdR hd1 hd2 hP1 (hite ▸ hP2)⟩

public theorem roLift_arf_is_finite :
    Spec.Le (Spec.roLiftMask (arfIsFiniteSpec.or arfIsFiniteReadsSpec)
      (caAcbCalleeMask "arf_is_finite")) (arfIsFiniteSpec.or arfIsFiniteReadsSpec) := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨st1, vx1, hwf1, hr1, hP1⟩ := arfIsFinite_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, _, hr2, hP2⟩ := arfIsFinite_le_reads _ _ _ _ hs2
  obtain ⟨hrR, _, hfinIff, _, _⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  let tag : ArfVal → BitVec 64 := fun v => match v with | .finite _ => 1#64 | _ => 0#64
  have hres : tag vx1 = tag vx2 := by
    cases vx1 with
    | finite q1 => obtain ⟨q2, rfl⟩ := hfinIff.mp ⟨q1, rfl⟩; rfl
    | posInf => cases vx2 with
      | finite q2 => obtain ⟨_, h⟩ := hfinIff.mpr ⟨q2, rfl⟩; cases h
      | _ => rfl
    | negInf => cases vx2 with
      | finite q2 => obtain ⟨_, h⟩ := hfinIff.mpr ⟨q2, rfl⟩; cases h
      | _ => rfl
    | nan => cases vx2 with
      | finite q2 => obtain ⟨_, h⟩ := hfinIff.mpr ⟨q2, rfl⟩; cases h
      | _ => rfl
  exact Or.inr ⟨st1, vx1, hwf1, hrR,
    hQ _ mW hdR hd1 hd2 hP1 (by change P2 (tag vx1, ()) _; rw [hres]; exact hP2)⟩

public theorem roLift_arf_is_nan :
    Spec.Le (Spec.roLiftMask (arfIsNanSpec.or arfIsNanReadsSpec) (caAcbCalleeMask "arf_is_nan"))
      (arfIsNanSpec.or arfIsNanReadsSpec) := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨st1, vx1, hwf1, hr1, hP1⟩ := arfIsNan_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, _, hr2, hP2⟩ := arfIsNan_le_reads _ _ _ _ hs2
  obtain ⟨hrR, _, _, hnanIff, _⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have hite : (if vx1 = .nan then (1#64 : BitVec 64) else 0#64) =
      (if vx2 = .nan then 1#64 else 0#64) := by
    by_cases h : vx1 = .nan <;> simp [h, hnanIff.mp, mt hnanIff.mpr]
  exact Or.inr ⟨st1, vx1, hwf1, hrR, hQ _ mW hdR hd1 hd2 hP1 (hite ▸ hP2)⟩

public theorem roLift_arf_sgn :
    Spec.Le (Spec.roLiftMask (arfSgnSpec.or arfSgnReadsSpec) (caAcbCalleeMask "arf_sgn"))
      (arfSgnSpec.or arfSgnReadsSpec) := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩ := arfSgn_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩ := arfSgn_le_reads _ _ _ _ hs2
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, _, hvEq⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact Or.inr ⟨st1, vx1, R, hwf1, hrR, hmR, hQ _ mW hdR hd1 hd2 hP1 hP2⟩

public theorem roLift_arf_get_mag :
    Spec.Le (Spec.roLiftMask (arfGetMagSpec.or arfGetMagReadsSpec)
      (caAcbCalleeMask "arf_get_mag")) (arfGetMagSpec.or arfGetMagReadsSpec) := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, r1, x1, ⟨⟩⟩, ⟨p2, r2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hr, hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩ := arfGetMag_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩ := arfGetMag_le_reads _ _ _ _ hs2
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, _, hvEq⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ MagSlot res) ⋆ R1) _)
    (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ MagSlot res) ⋆ R2) _)
    (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magSlot_dom) h)
    (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magSlot_dom) h)
  exact Or.inr ⟨st1, vx1, R, hwf1, hrR, by framecalc using hmR, fun vr m' hle hinf hm' =>
    hStep (BiPool.At pool st1 ⋆ MagAt res vr) () m' (by framecalc using hm')
      (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magAt_dom) h)
      (fun _ _ _ _ _ m1 m2 =>
        ⟨hP1 vr _ hle hinf (by framecalc using m1), hP2 vr _ hle hinf (by framecalc using m2)⟩)⟩

public theorem roLift_arf_get_mag_lower :
    Spec.Le (Spec.roLiftMask (arfGetMagLowerSpec.or arfGetMagLowerReadsSpec)
      (caAcbCalleeMask "arf_get_mag_lower")) (arfGetMagLowerSpec.or arfGetMagLowerReadsSpec) := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, r1, x1, ⟨⟩⟩, ⟨p2, r2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hr, hx, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩ := arfGetMagLower_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩ := arfGetMagLower_le_reads _ _ _ _ hs2
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, _, hvEq⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ MagSlot res) ⋆ R1) _)
    (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ MagSlot res) ⋆ R2) _)
    (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magSlot_dom) h)
    (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magSlot_dom) h)
  exact Or.inr ⟨st1, vx1, R, hwf1, hrR, by framecalc using hmR, fun vr m' hle hm' =>
    hStep (BiPool.At pool st1 ⋆ MagAt res vr) () m' (by framecalc using hm')
      (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => magAt_dom) h)
      (fun _ _ _ _ _ m1 m2 =>
        ⟨hP1 vr _ hle (by framecalc using m1), hP2 vr _ hle (by framecalc using m2)⟩)⟩

public theorem roLift_arf_cmp_abs_mag :
    Spec.Le (Spec.roLiftMask (arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec)
      (caAcbCalleeMask "arf_cmp_abs_mag")) (arfCmpAbsMagSpec.or arfCmpAbsMagReadsSpec) := by
  rintro ⟨pool, x, mp, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, m1, ⟨⟩⟩, ⟨p2, x2, m2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, hmp, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨st1, vx1, vm1, R1, hwf1, hr1, ⟨Rm1, hmr1⟩, hm1, hP1⟩ := arfCmpAbsMag_le_reads _ _ _ _ hs1
  obtain ⟨st2, vx2, vm2, R2, hwf2, hr2, ⟨Rm2, hmr2⟩, hm2, hP2⟩ := arfCmpAbsMag_le_reads _ _ _ _ hs2
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, _, hvEq⟩ := arfReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨mm1, me1, hmw1, rfl, l01, l11, _⟩ := magAt_load_pair_ops hmr1
  obtain ⟨mm2, me2, _, rfl, l02, l12, _⟩ := magAt_load_pair_ops hmr2
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 hmp l01 l11 l02 l12
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact Or.inr ⟨st1, vx1, MagWord.val mm1 me1, R, hwf1, hrR,
    magAt_sep_of_loadVal hmw1 l0R l1R, hmR, fun rc hc =>
      hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc hc) (hP2 rc hc)⟩

private theorem arfLimbsLe_of_both {st : PoolState} {p : BitVec 64} {b : Nat}
    {mW mR mC1 mC2 : Mem 64} {v : ArfVal} {R1 R2 : Mem 64 → Prop}
    (hdR : mW.inter mR = ∅) (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅)
    (h12 : mC1.inter mC2 = ∅)
    (h1 : (ArfAt st p v ⋆ R1) (mW.union mC1)) (h2 : (ArfAt st p v ⋆ R2) (mW.union mC2))
    (hl : ArfLimbsLe st (mW.union mR) p b) :
    ArfLimbsLe st (mW.union mC1) p b ∧ ArfLimbsLe st (mW.union mC2) p b := by
  obtain ⟨ma1, e1, s1, _, hc1⟩ := arfAt_unpack h1
  obtain ⟨ma2, e2, s2, _, hc2⟩ := arfAt_unpack h2
  have l1 : loadVal (mW.union mC1) i64 p = some ma1 :=
    loadVal_cell64 (a := p) (v := ma1) (R := cell64 (p + 8#64) e1 ⋆ cell64 (p + 16#64) s1 ⋆ R1)
      (by framecalc using hc1)
  have l2 : loadVal (mW.union mC2) i64 p = some ma2 :=
    loadVal_cell64 (a := p) (v := ma2) (R := cell64 (p + 8#64) e2 ⋆ cell64 (p + 16#64) s2 ⋆ R2)
      (by framecalc using hc2)
  obtain ⟨lW, rfl⟩ := loadVal_of_two_disjoint_ro hd1 hd2 h12 l1 l2
  have lR := loadVal_frame (sep_iff.mpr ⟨mW, mR, rfl, hdR, rfl, rfl⟩) lW
  exact ⟨fun m h z hd => hl m (Option.some.inj (h.symm.trans l1) ▸ lR) z hd,
    fun m h z hd => hl m (Option.some.inj (h.symm.trans l2) ▸ lR) z hd⟩

public theorem roLift_arf_set_si :
    Spec.Le (Spec.roLiftMask (arfSetSiSpec.or arfSetSiOomSpec) (caAcbCalleeMask "arf_set_si"))
      (arfSetSiSpec.or arfSetSiOomSpec) := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, r1, v1, ⟨⟩⟩, ⟨p2, r2, v2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hr, hv, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hv
  rcases hs1 with ⟨st1, R1, hwf1, hb1, hm1, hP1⟩ | ⟨st1, R1, hwf1, hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, R2, hwf2, hb2, hm2, hP2⟩ | ⟨st2, R2, hwf2, hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   let D : BitVec 64 → Prop := fun k =>
     biPoolDom pool st1.limbsPtr st1.scratchPtr st1.limbs.length st1.scratch.length k ∨
       inByteIv res 24 k
   have hDS : ∀ {st0 : PoolState} {m0 : Mem 64}, st1.Extends st0 →
       (BiPool.At pool st0 ⋆ ArfSlot res) m0 → ∀ k, k ∈ m0 ↔ D k :=
     fun hE h => sep_dom (fun _ => biPoolAt_dom_ext hE) (fun _ => arfSlot_dom) h
   have hDA : ∀ {st0 : PoolState} {v0 : ArfVal} {m0 : Mem 64}, st1.Extends st0 →
       (BiPool.At pool st0 ⋆ ArfAt st0 res v0) m0 → ∀ k, k ∈ m0 ↔ D k :=
     fun hE h => sep_dom (fun _ => biPoolAt_dom_ext hE) (fun _ => arfAt_dom) h
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
     (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ ArfSlot res) ⋆ R1) _)
     (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ ArfSlot res) ⋆ R2) _)
     (fun _ => hDS (PoolState.Extends.refl st1)) (fun _ => hDS (PoolState.Extends.refl st1))
   have hmR' : (BiPool.At pool st1 ⋆ ArfSlot res ⋆ R) (mW.union cfg.mR) := by framecalc using hmR)
  · refine Or.inl ⟨st1, R, hwf1, hb1, hmR', fun rc st' m' h01 hw he hl => ⟨fun h1 hlb hm' =>
      hStep (BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat))) (1#64, ()) m'
        (by framecalc using hm') (fun _ => hDA he)
        (fun mW' heq hdR' hd1' hd2' m1 m2 =>
          let ⟨l1, l2⟩ := arfLimbsLe_of_both (v := .finite (v.toInt : Rat))
            hdR' hd1' hd2' hwf.1
            (by framecalc using m1 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R1)) (mW'.union cfg.mC1))
            (by framecalc using m2 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R2)) (mW'.union cfg.mC2))
            (heq ▸ hlb)
          ⟨(hP1 rc st' _ h01 hw he hl).1 h1 l1 (by framecalc using m1),
           (hP2 rc st' _ h01 hw he hl).1 h1 l2 (by framecalc using m2)⟩),
      fun h0 hm' => hStep (BiPool.At pool st' ⋆ ArfSlot res) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he hl).2 h0 (by framecalc using m1),
          (hP2 rc st' _ h01 hw he hl).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inl ⟨st1, R, hwf1, hb1, hmR', fun rc st' m' h01 hw he hl => ⟨fun h1 hlb hm' =>
      hStep (BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat))) (1#64, ()) m'
        (by framecalc using hm') (fun _ => hDA he)
        (fun mW' heq hdR' hd1' hd2' m1 m2 =>
          let ⟨l1, _⟩ := arfLimbsLe_of_both (v := .finite (v.toInt : Rat))
            hdR' hd1' hd2' hwf.1
            (by framecalc using m1 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R1)) (mW'.union cfg.mC1))
            (by framecalc using m2 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R2)) (mW'.union cfg.mC2))
            (heq ▸ hlb)
          ⟨(hP1 rc st' _ h01 hw he hl).1 h1 l1 (by framecalc using m1),
           (hP2 rc st' _ h01 hw he).1 h1 (by framecalc using m2)⟩),
      fun h0 hm' => hStep (BiPool.At pool st' ⋆ ArfSlot res) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he hl).2 h0 (by framecalc using m1),
          (hP2 rc st' _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inl ⟨st1, R, hwf1, hb2, hmR', fun rc st' m' h01 hw he hl => ⟨fun h1 hlb hm' =>
      hStep (BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat))) (1#64, ()) m'
        (by framecalc using hm') (fun _ => hDA he)
        (fun mW' heq hdR' hd1' hd2' m1 m2 =>
          let ⟨_, l2⟩ := arfLimbsLe_of_both (v := .finite (v.toInt : Rat))
            hdR' hd1' hd2' hwf.1
            (by framecalc using m1 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R1)) (mW'.union cfg.mC1))
            (by framecalc using m2 :
              (ArfAt st' res _ ⋆ (BiPool.At pool st' ⋆ R2)) (mW'.union cfg.mC2))
            (heq ▸ hlb)
          ⟨(hP1 rc st' _ h01 hw he).1 h1 (by framecalc using m1),
           (hP2 rc st' _ h01 hw he hl).1 h1 l2 (by framecalc using m2)⟩),
      fun h0 hm' => hStep (BiPool.At pool st' ⋆ ArfSlot res) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he).2 h0 (by framecalc using m1),
          (hP2 rc st' _ h01 hw he hl).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inr ⟨st1, R, hwf1, hmR', fun rc st' m' h01 hw he => ⟨fun h1 hm' =>
      hStep (BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat))) (1#64, ()) m'
        (by framecalc using hm') (fun _ => hDA he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he).1 h1 (by framecalc using m1),
          (hP2 rc st' _ h01 hw he).1 h1 (by framecalc using m2)⟩),
      fun h0 hm' => hStep (BiPool.At pool st' ⋆ ArfSlot res) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he).2 h0 (by framecalc using m1),
          (hP2 rc st' _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩

public theorem roLift_arf_set_round_fmpz_err :
    Spec.Le (Spec.roLiftMask (arfSetRoundFmpzErrSpec.or arfSetRoundFmpzErrOomSpec)
      (caAcbCalleeMask "arf_set_round_fmpz_err"))
      (arfSetRoundFmpzErrSpec.or arfSetRoundFmpzErrOomSpec) := by
  rintro ⟨pool, res, err, zH, e, prec, ⟨⟩⟩ m Q X
    ⟨cfg, mW, ⟨p1, r1, er1, z1, e1, pr1, ⟨⟩⟩, ⟨p2, r2, er2, z2, e2, pr2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hp, hr, her, hz, he, hpr, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq her; obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨rfl, rfl⟩ := roNone_eq he; obtain ⟨rfl, rfl⟩ := roNone_eq hpr
  rcases hs1 with ⟨st1, z1, R1, hwf1, hd1', hb1, hm1, hP1⟩ | ⟨st1, z1, R1, hwf1, hd1', hm1, hP1⟩ <;>
  rcases hs2 with ⟨st2, z2, R2, hwf2, hd2', hb2, hm2, hP2⟩ | ⟨st2, z2, R2, hwf2, hd2', hm2, hP2⟩ <;>
  (have hst := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
     (by framecalc using hm1) (by framecalc using hm2); subst hst
   have hze := BigInt.Denotes.eq_unique hd1' hd2'; subst hze
   let D : BitVec 64 → Prop := fun k =>
     (biPoolDom pool st1.limbsPtr st1.scratchPtr st1.limbs.length st1.scratch.length k ∨
       inByteIv res 24 k) ∨ inByteIv err 16 k
   have hDS : ∀ {st0 : PoolState} {m0 : Mem 64}, st1.Extends st0 →
       ((BiPool.At pool st0 ⋆ ArfSlot res) ⋆ MagSlot err) m0 → ∀ k, k ∈ m0 ↔ D k :=
     fun hE h => sep_dom (fun _ h1 => sep_dom (fun _ => biPoolAt_dom_ext hE)
       (fun _ => arfSlot_dom) h1) (fun _ => magSlot_dom) h
   have hDA : ∀ {st0 : PoolState} {vr : ArfVal} {er : Option Rat} {m0 : Mem 64}, st1.Extends st0 →
       ((BiPool.At pool st0 ⋆ ArfAt st0 res vr) ⋆ MagAt err er) m0 → ∀ k, k ∈ m0 ↔ D k :=
     fun hE h => sep_dom (fun _ h1 => sep_dom (fun _ => biPoolAt_dom_ext hE)
       (fun _ => arfAt_dom) h1) (fun _ => magAt_dom) h
   obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
     (by framecalc using hm1 : (((BiPool.At pool st1 ⋆ ArfSlot res) ⋆ MagSlot err) ⋆ R1) _)
     (by framecalc using hm2 : (((BiPool.At pool st1 ⋆ ArfSlot res) ⋆ MagSlot err) ⋆ R2) _)
     (fun _ => hDS (PoolState.Extends.refl st1)) (fun _ => hDS (PoolState.Extends.refl st1))
   have hmR' : (BiPool.At pool st1 ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) (mW.union cfg.mR) := by
     framecalc using hmR)
  · refine Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR',
      fun rc st' vr er m' h01 hw he hl => ⟨fun h1 hc hlb hm' =>
        hStep ((BiPool.At pool st' ⋆ ArfAt st' res vr) ⋆ MagAt err er) (1#64, ()) m'
          (by framecalc using hm') (fun _ => hDA he)
          (fun mW' heq hdR' hd1' hd2' m1 m2 =>
            let ⟨l1, l2⟩ := arfLimbsLe_of_both (v := vr) hdR' hd1' hd2' hwf.1
              (by framecalc using m1 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R1)) (mW'.union cfg.mC1))
              (by framecalc using m2 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R2)) (mW'.union cfg.mC2))
              (heq ▸ hlb)
            ⟨(hP1 rc st' vr er _ h01 hw he hl).1 h1 hc l1 (by framecalc using m1),
             (hP2 rc st' vr er _ h01 hw he hl).1 h1 hc l2 (by framecalc using m2)⟩),
      fun h0 hm' => hStep ((BiPool.At pool st' ⋆ ArfSlot res) ⋆ MagSlot err) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr er _ h01 hw he hl).2 h0 (by framecalc using m1),
          (hP2 rc st' vr er _ h01 hw he hl).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inl ⟨st1, z1, R, hwf1, hd1', hb1, hmR',
      fun rc st' vr er m' h01 hw he hl => ⟨fun h1 hc hlb hm' =>
        hStep ((BiPool.At pool st' ⋆ ArfAt st' res vr) ⋆ MagAt err er) (1#64, ()) m'
          (by framecalc using hm') (fun _ => hDA he)
          (fun mW' heq hdR' hd1' hd2' m1 m2 =>
            let ⟨l1, _⟩ := arfLimbsLe_of_both (v := vr) hdR' hd1' hd2' hwf.1
              (by framecalc using m1 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R1)) (mW'.union cfg.mC1))
              (by framecalc using m2 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R2)) (mW'.union cfg.mC2))
              (heq ▸ hlb)
            ⟨(hP1 rc st' vr er _ h01 hw he hl).1 h1 hc l1 (by framecalc using m1),
             (hP2 rc st' vr er _ h01 hw he).1 h1 hc (by framecalc using m2)⟩),
      fun h0 hm' => hStep ((BiPool.At pool st' ⋆ ArfSlot res) ⋆ MagSlot err) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr er _ h01 hw he hl).2 h0 (by framecalc using m1),
          (hP2 rc st' vr er _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inl ⟨st1, z1, R, hwf1, hd1', hb2, hmR',
      fun rc st' vr er m' h01 hw he hl => ⟨fun h1 hc hlb hm' =>
        hStep ((BiPool.At pool st' ⋆ ArfAt st' res vr) ⋆ MagAt err er) (1#64, ()) m'
          (by framecalc using hm') (fun _ => hDA he)
          (fun mW' heq hdR' hd1' hd2' m1 m2 =>
            let ⟨_, l2⟩ := arfLimbsLe_of_both (v := vr) hdR' hd1' hd2' hwf.1
              (by framecalc using m1 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R1)) (mW'.union cfg.mC1))
              (by framecalc using m2 :
                (ArfAt st' res vr ⋆ (BiPool.At pool st' ⋆ MagAt err er ⋆ R2)) (mW'.union cfg.mC2))
              (heq ▸ hlb)
            ⟨(hP1 rc st' vr er _ h01 hw he).1 h1 hc (by framecalc using m1),
             (hP2 rc st' vr er _ h01 hw he hl).1 h1 hc l2 (by framecalc using m2)⟩),
      fun h0 hm' => hStep ((BiPool.At pool st' ⋆ ArfSlot res) ⋆ MagSlot err) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr er _ h01 hw he).2 h0 (by framecalc using m1),
          (hP2 rc st' vr er _ h01 hw he hl).2 h0 (by framecalc using m2)⟩)⟩⟩
  · refine Or.inr ⟨st1, z1, R, hwf1, hd1', hmR', fun rc st' vr er m' h01 hw he => ⟨fun h1 hc hm' =>
      hStep ((BiPool.At pool st' ⋆ ArfAt st' res vr) ⋆ MagAt err er) (1#64, ()) m'
        (by framecalc using hm') (fun _ => hDA he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr er _ h01 hw he).1 h1 hc (by framecalc using m1),
          (hP2 rc st' vr er _ h01 hw he).1 h1 hc (by framecalc using m2)⟩),
      fun h0 hm' => hStep ((BiPool.At pool st' ⋆ ArfSlot res) ⋆ MagSlot err) (0#64, ()) m'
        (by framecalc using hm') (fun _ => hDS he)
        (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr er _ h01 hw he).2 h0 (by framecalc using m1),
          (hP2 rc st' vr er _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩

/-! ### 3D. `ArbFull` & `AcbFull` Leaf Bridges (`24` Functions) -/

private theorem arbUnaryPre_dom {st : PoolState} {res x : BitVec 64} {vx : ArbVal} {m : Mem 64}
    (hm : ArbUnaryPre st res x vx m) :
    ∀ k, k ∈ m ↔ (if res = x then inByteIv res 40 k else inByteIv res 40 k ∨ inByteIv x 40 k) := by
  unfold ArbUnaryPre at hm; by_cases h : res = x
  · simp only [h, ↓reduceIte] at hm ⊢; exact arbAt_dom hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact sep_dom (fun _ => arbSlot_dom) (fun _ => arbAt_dom) hm

private theorem arbUnaryPost_dom {st : PoolState} {res x : BitVec 64} {vr vx : ArbVal} {m : Mem 64}
    (hm : (ArbAt st res vr ⋆ ArbUnaryRest st res x vx) m) :
    ∀ k, k ∈ m ↔ (if res = x then inByteIv res 40 k else inByteIv res 40 k ∨ inByteIv x 40 k) := by
  unfold ArbUnaryRest at hm; by_cases h : res = x
  · simp only [h, ↓reduceIte, sep_emp] at hm ⊢; exact arbAt_dom hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact sep_dom (fun _ => arbAt_dom) (fun _ => arbAt_dom) hm

private theorem arbUnaryFail_dom {st : PoolState} {res x : BitVec 64} {vx : ArbVal} {m : Mem 64}
    (hm : (ArbSlot res ⋆ ArbUnaryRest st res x vx) m) :
    ∀ k, k ∈ m ↔ (if res = x then inByteIv res 40 k else inByteIv res 40 k ∨ inByteIv x 40 k) := by
  unfold ArbUnaryRest at hm; by_cases h : res = x
  · simp only [h, ↓reduceIte, sep_emp] at hm ⊢; exact arbSlot_dom hm
  · simp only [h, ↓reduceIte] at hm ⊢; exact sep_dom (fun _ => arbSlot_dom) (fun _ => arbAt_dom) hm

private theorem arbUnaryPre_eq_both {mW mC1 mC2 : Mem 64} {st : PoolState} {res x : BitVec 64}
    {vx1 vx2 : ArbVal} {R1 R2 : Mem 64 → Prop}
    (hd1 : mW.inter mC1 = ∅) (hd2 : mW.inter mC2 = ∅) (h12 : mC1.inter mC2 = ∅)
    (h1 : (ArbUnaryPre st res x vx1 ⋆ R1) (mW.union mC1))
    (h2 : (ArbUnaryPre st res x vx2 ⋆ R2) (mW.union mC2)) : vx1 = vx2 := by
  unfold ArbUnaryPre at h1 h2; by_cases h : res = x
  · simp only [h, ↓reduceIte] at h1 h2; exact arbAt_eq_both hd1 hd2 h12 h1 h2
  · simp only [h, ↓reduceIte] at h1 h2
    exact arbAt_eq_both hd1 hd2 h12 (by framecalc using h1) (by framecalc using h2)

public theorem roLift_arb_is_finite :
    Spec.Le (Spec.roLiftMask arbIsFiniteFullSpec (caAcbCalleeMask "arb_is_finite"))
      arbIsFiniteFullSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, ⟨st1, vx1, hwf1, hr1, hP1⟩, ⟨st2, vx2, _, hr2, hP2⟩, hQ, _⟩
  obtain ⟨hrR, hfin, _, _⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  exact ⟨st1, vx1, hwf1, hrR, hQ _ mW hdR hd1 hd2 hP1 (hfin ▸ hP2)⟩

public theorem roLift_arb_zero :
    Spec.Le (Spec.roLiftMask arbZeroSpec (caAcbCalleeMask "arb_zero")) arbZeroSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, ⟨st1, R1, hwf1, hm1, hP1⟩, ⟨st2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hx
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => arbSlot_dom)
    (fun _ => arbSlot_dom) hm1 hm2
  exact ⟨st1, R, hwf1, hmR, fun m' hm' => hStep _ () m' (fun _ => arbAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ m1, hP2 _ (sep_mono (fun _ => arbAt_st_indep_zero) m2)⟩)⟩

public theorem roLift_arb_set_si :
    Spec.Le (Spec.roLiftMask arbSetSiFullSpec (caAcbCalleeMask "arb_set_si")) arbSetSiFullSpec := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, r1, v1, ⟨⟩⟩, ⟨p2, r2, v2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hr, hv, _⟩, ⟨st1, R1, hwf1, hm1, hP1⟩,
    ⟨st2, R2, hwf2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hv
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  let D : BitVec 64 → Prop := fun k =>
    biPoolDom pool st1.limbsPtr st1.scratchPtr st1.limbs.length st1.scratch.length k ∨
      inByteIv res 40 k
  have hDS : ∀ {st0 : PoolState} {m0 : Mem 64}, st1.Extends st0 →
      (BiPool.At pool st0 ⋆ ArbSlot res) m0 → ∀ k, k ∈ m0 ↔ D k :=
    fun hE h => sep_dom (fun _ => biPoolAt_dom_ext hE) (fun _ => arbSlot_dom) h
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ ArbSlot res) ⋆ R1) _)
    (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ ArbSlot res) ⋆ R2) _)
    (fun _ => hDS (PoolState.Extends.refl st1)) (fun _ => hDS (PoolState.Extends.refl st1))
  refine ⟨st1, R, hwf1, by framecalc using hmR, fun rc st' m' h01 hw he => ⟨fun h1 hm' =>
    hStep (BiPool.At pool st' ⋆ ArbAt st' res (.ball (RatBall.point (v.toInt : Rat))))
      (1#64, ()) m' (by framecalc using hm')
      (fun _ h => sep_dom (fun _ => biPoolAt_dom_ext he) (fun _ => arbAt_dom) h)
      (fun _ _ _ _ _ m1 m2 =>
        ⟨(hP1 rc st' _ h01 hw he).1 h1 (by framecalc using m1),
         (hP2 rc st' _ h01 hw he).1 h1 (by framecalc using m2)⟩),
    fun h0 hm' => hStep (BiPool.At pool st' ⋆ ArbSlot res) (0#64, ()) m'
      (by framecalc using hm') (fun _ => hDS he)
      (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' _ h01 hw he).2 h0 (by framecalc using m1),
        (hP2 rc st' _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩

private theorem roLift_arb_ctx_un_core {cfg : RoCfg} (hwf : cfg.Wf) {mW : Mem 64}
    (hdR : mW.inter cfg.mR = ∅) (hd1 : mW.inter cfg.mC1 = ∅) (hd2 : mW.inter cfg.mC2 = ∅)
    {ctx res x pool1 pool2 scr1 scr2 : BitVec 64} {st1 st2 : PoolState} {cap1 cap2 : Nat}
    {vx1 vx2 : ArbVal} {R1 R2 : Mem 64 → Prop} {Q P1 P2 : Post [i64]}
    (hwf1 : st1.Wf) (hwf2 : st2.Wf)
    (hQ : ∀ r (mW' : Mem 64), mW'.inter cfg.mR = ∅ → mW'.inter cfg.mC1 = ∅ →
      mW'.inter cfg.mC2 = ∅ → P1 r (mW'.union cfg.mC1) → P2 r (mW'.union cfg.mC2) →
      Q r (mW'.union cfg.mR))
    (hm1 : (ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbUnaryPre st1 res x vx1 ⋆ R1) (mW.union cfg.mC1))
    (hm2 : (ArbCtxPtrs ctx pool2 st2 scr2 cap2 ⋆ ArbUnaryPre st2 res x vx2 ⋆ R2)
      (mW.union cfg.mC2)) :
    pool1 = pool2 ∧ scr1 = scr2 ∧ cap1 = cap2 ∧ st1 = st2 ∧ vx1 = vx2 ∧
    ∃ R : Mem 64 → Prop,
      (ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbUnaryPre st1 res x vx1 ⋆ R) (mW.union cfg.mR) ∧
      (∀ (st' : PoolState) (vr : ArbVal) (m' : Mem 64), st1.Extends st' →
        (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbAt st' res vr ⋆
          ArbUnaryRest st' res x vx1 ⋆ R) m' →
        (∀ m1', (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbAt st' res vr ⋆
          ArbUnaryRest st' res x vx1 ⋆ R1) m1' → P1 (1#64, ()) m1') →
        (∀ m2', (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbAt st' res vr ⋆
          ArbUnaryRest st' res x vx1 ⋆ R2) m2' → P2 (1#64, ()) m2') → Q (1#64, ()) m') ∧
      (∀ (st' : PoolState) (m' : Mem 64), st1.Extends st' →
        (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbSlot res ⋆ ArbUnaryRest st' res x vx1 ⋆ R) m' →
        (∀ m1', (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbSlot res ⋆
          ArbUnaryRest st' res x vx1 ⋆ R1) m1' → P1 (0#64, ()) m1') →
        (∀ m2', (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbSlot res ⋆
          ArbUnaryRest st' res x vx1 ⋆ R2) m2' → P2 (0#64, ()) m2') → Q (0#64, ()) m') := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := arbCtxPtrs_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2)
  have hvx := arbUnaryPre_eq_both hd1 hd2 hwf.1 (by framecalc using hm1) (by framecalc using hm2)
  subst hvx
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 :
      ((ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbUnaryPre st1 res x vx1) ⋆ R1) _)
    (by framecalc using hm2 :
      ((ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbUnaryPre st1 res x vx1) ⋆ R2) _)
    (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom) (fun _ => arbUnaryPre_dom) h)
    (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom) (fun _ => arbUnaryPre_dom) h)
  refine ⟨rfl, rfl, rfl, rfl, rfl, R, by framecalc using hmR,
    fun st' vr m' he hm' hP1 hP2 =>
      hStep (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ (ArbAt st' res vr ⋆ ArbUnaryRest st' res x vx1))
        (1#64, ()) m' (by framecalc using hm')
        (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom_ext he) (fun _ => arbUnaryPost_dom) h)
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ (by framecalc using m1), hP2 _ (by framecalc using m2)⟩),
    fun st' m' he hm' hP1 hP2 =>
      hStep (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ (ArbSlot res ⋆ ArbUnaryRest st' res x vx1))
        (0#64, ()) m' (by framecalc using hm')
        (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom_ext he) (fun _ => arbUnaryFail_dom) h)
        (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ (by framecalc using m1), hP2 _ (by framecalc using m2)⟩)⟩

public theorem roLift_arb_set_round :
    Spec.Le (Spec.roLiftMask arbSetRoundFullSpec (caAcbCalleeMask "arb_set_round"))
      arbSetRoundFullSpec := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨c1, r1, x1, p1, ⟨⟩⟩, ⟨c2, r2, x2, p2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hc, hr, hx, hp, _⟩,
    ⟨pool1, scr1, st1, cap1, vx1, R1, hwf1, hm1, hP1⟩,
    ⟨pool2, scr2, st2, cap2, vx2, R2, hwf2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hx; obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, R, hmR, hOk, hFail⟩ :=
    roLift_arb_ctx_un_core hwf hdR hd1 hd2 hwf1 hwf2 hQ hm1 hm2
  exact ⟨pool1, scr1, st1, cap1, vx1, R, hwf1, hmR, fun rc st' vr m' h01 hw he =>
    ⟨fun h1 hinc hfin hm' => hOk st' vr m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).1 h1 hinc hfin m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).1 h1 hinc hfin m2),
     fun h0 hm' => hFail st' m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).2 h0 m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).2 h0 m2)⟩⟩

public theorem roLift_arb_unary_full (B : Option Nat) (P : CReal → Prop) (f : CReal → CReal)
    (certDom : Bool) :
    Spec.Le (Spec.roLiftMask (arbUnaryFullSpec B P f certDom) [none, none, none, none])
      (arbUnaryFullSpec B P f certDom) := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨c1, r1, x1, p1, ⟨⟩⟩, ⟨c2, r2, x2, p2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hc, hr, hx, hp, _⟩,
    ⟨pool1, scr1, st1, cap1, vx1, R1, hwf1, hB1, hm1, hP1⟩,
    ⟨pool2, scr2, st2, cap2, vx2, R2, hwf2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hx; obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, R, hmR, hOk, hFail⟩ :=
    roLift_arb_ctx_un_core hwf hdR hd1 hd2 hwf1 hwf2 hQ hm1 hm2
  exact ⟨pool1, scr1, st1, cap1, vx1, R, hwf1, hB1, hmR, fun rc st' vr m' h01 hw he =>
    ⟨fun h1 hinc hdom hm' => hOk st' vr m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).1 h1 hinc hdom m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).1 h1 hinc hdom m2),
     fun h0 hm' => hFail st' m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).2 h0 m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).2 h0 m2)⟩⟩

public theorem roLift_arb_scalar_si {P : ArbVal → BitVec 64 → ArbVal → Prop}
    {S : Spec [i64, i64, i64, i64, i64] [i64]}
    (hS : S = fun (ctx, res, x, c, _prec, ()) m Q _ =>
      ∃ (pool scr : BitVec 64) (st : PoolState) (cap : Nat) (vx : ArbVal) (R : Mem 64 → Prop),
        st.Wf ∧ (ArbCtxPtrs ctx pool st scr cap ⋆ ArbUnaryPre st res x vx ⋆ R) m ∧
        ∀ rc st' vr m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          (rc = 1#64 → P vx c vr → (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbAt st' res vr ⋆
            ArbUnaryRest st' res x vx ⋆ R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbSlot res ⋆
            ArbUnaryRest st' res x vx ⋆ R) m' → Q (0#64, ()) m')) :
    Spec.Le (Spec.roLiftMask S [none, none, none, none, none]) S := by
  subst hS
  rintro ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X
    ⟨cfg, mW, ⟨c1, r1, x1, k1, p1, ⟨⟩⟩, ⟨c2, r2, x2, k2, p2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hc, hr, hx, hk, hp, _⟩,
    ⟨pool1, scr1, st1, cap1, vx1, R1, hwf1, hm1, hP1⟩,
    ⟨pool2, scr2, st2, cap2, vx2, R2, hwf2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hx; obtain ⟨rfl, rfl⟩ := roNone_eq hk
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, R, hmR, hOk, hFail⟩ :=
    roLift_arb_ctx_un_core hwf hdR hd1 hd2 hwf1 hwf2 hQ hm1 hm2
  exact ⟨pool1, scr1, st1, cap1, vx1, R, hwf1, hmR, fun rc st' vr m' h01 hw he =>
    ⟨fun h1 hp hm' => hOk st' vr m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).1 h1 hp m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).1 h1 hp m2),
     fun h0 hm' => hFail st' m' he hm'
      (fun _ m1 => (hP1 rc st' vr _ h01 hw he).2 h0 m1)
      (fun _ m2 => (hP2 rc st' vr _ h01 hw he).2 h0 m2)⟩⟩

public theorem roLift_arb_const_full (B : Nat) (c : CReal) :
    Spec.Le (Spec.roLiftMask (arbConstFullSpec B c) [none, none, none]) (arbConstFullSpec B c) := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨c1, r1, p1, ⟨⟩⟩, ⟨c2, r2, p2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hc, hr, hp, _⟩, ⟨pool1, scr1, st1, cap1, R1, hwf1, hB1, hm1, hP1⟩,
    ⟨pool2, scr2, st2, cap2, R2, hwf2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := arbCtxPtrs_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2)
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
    (by framecalc using hm1 : ((ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbSlot res) ⋆ R1) _)
    (by framecalc using hm2 : ((ArbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ ArbSlot res) ⋆ R2) _)
    (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom) (fun _ => arbSlot_dom) h)
    (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom) (fun _ => arbSlot_dom) h)
  refine ⟨pool1, scr1, st1, cap1, R, hwf1, hB1, by framecalc using hmR,
    fun rc st' vr m' h01 hw he => ⟨fun h1 hc hm' =>
      hStep (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbAt st' res vr) (1#64, ()) m'
        (by framecalc using hm')
        (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom_ext he) (fun _ => arbAt_dom) h)
        (fun _ _ _ _ _ m1 m2 =>
          ⟨(hP1 rc st' vr _ h01 hw he).1 h1 hc (by framecalc using m1),
           (hP2 rc st' vr _ h01 hw he).1 h1 hc (by framecalc using m2)⟩),
      fun h0 hm' => hStep (ArbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ ArbSlot res) (0#64, ()) m'
        (by framecalc using hm')
        (fun _ h => sep_dom (fun _ => arbCtxPtrs_dom_ext he) (fun _ => arbSlot_dom) h)
        (fun _ _ _ _ _ m1 m2 =>
          ⟨(hP1 rc st' vr _ h01 hw he).2 h0 (by framecalc using m1),
           (hP2 rc st' vr _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩

public theorem roLift_arb_is_zero :
    Spec.Le (Spec.roLiftMask arbIsZeroFullSpec (caAcbCalleeMask "arb_is_zero"))
      arbIsZeroFullSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨x1, ⟨⟩⟩, ⟨x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hx, _⟩, ⟨st1, vx1, hwf1, hr1, hP1⟩, ⟨st2, vx2, _, hr2, hP2⟩, hQ, _⟩
  obtain ⟨hrR, _, hzEq, _⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have hiff : (∃ b : RatBall, vx1 = .ball b ∧ b.mid = 0 ∧ b.rad = 0) ↔
      (∃ b : RatBall, vx2 = .ball b ∧ b.mid = 0 ∧ b.rad = 0) := by
    have h1 : (∃ b : RatBall, vx1 = .ball b ∧ b.mid = 0 ∧ b.rad = 0) ↔ vx1.isExactZero = true := by
      cases vx1 <;> simp [ArbVal.isExactZero]
    have h2 : (∃ b : RatBall, vx2 = .ball b ∧ b.mid = 0 ∧ b.rad = 0) ↔ vx2.isExactZero = true := by
      cases vx2 <;> simp [ArbVal.isExactZero]
    rw [h1, h2, hzEq]
  exact ⟨st1, vx1, hwf1, hrR, fun rc h01 hrc =>
    hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hrc) (hP2 rc h01 (hrc.trans hiff))⟩

private theorem roLift_arb_pool_reads {P : ArbVal → BitVec 64 → Prop} {S : Spec [i64, i64] [i64]}
    (hS : S = fun (pool, x, ()) m Q _ =>
      ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
        st.Wf ∧ ArbReads st m x vx ∧ (BiPool.At pool st ⋆ R) m ∧
        ∀ rc, P vx rc → Q (rc, ()) m) :
    Spec.Le (Spec.roLiftMask S [none, some 40]) S := by
  subst hS
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩,
    ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, hvEq⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, vx1, R, hwf1, hrR, hmR, fun rc hp =>
    hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc hp) (hP2 rc hp)⟩

public theorem roLift_arb_contains_zero :
    Spec.Le (Spec.roLiftMask arbContainsZeroFullSpec (caAcbCalleeMask "arb_contains_zero"))
      arbContainsZeroFullSpec := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩,
    ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, hvEq⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, vx1, R, hwf1, hrR, hmR, fun rc h01 hiff =>
    hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hiff) (hP2 rc h01 hiff)⟩

public theorem roLift_arb_is_positive :
    Spec.Le (Spec.roLiftMask arbIsPositiveFullSpec (caAcbCalleeMask "arb_is_positive"))
      arbIsPositiveFullSpec := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩,
    ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, hvEq⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, vx1, R, hwf1, hrR, hmR, fun rc h01 hiff hpos =>
    hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hiff hpos) (hP2 rc h01 hiff hpos)⟩

public theorem roLift_arb_is_negative :
    Spec.Le (Spec.roLiftMask arbIsNegativeFullSpec (caAcbCalleeMask "arb_is_negative"))
      arbIsNegativeFullSpec := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, ⟨⟩⟩, ⟨p2, x2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, _⟩, ⟨st1, vx1, R1, hwf1, hr1, hm1, hP1⟩,
    ⟨st2, vx2, R2, hwf2, hr2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrR, _, _, hvEq⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hr1 hr2
  have := hvEq rfl; subst this
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, vx1, R, hwf1, hrR, hmR, fun rc h01 hiff hneg =>
    hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hiff hneg) (hP2 rc h01 hiff hneg)⟩

public theorem roLift_arb_cmp_prec :
    Spec.Le (Spec.roLiftMask arbCmpPrecFullSpec (caAcbCalleeMask "arb_cmp_prec"))
      arbCmpPrecFullSpec := by
  rintro ⟨pool, x, y, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, x1, y1, ⟨⟩⟩, ⟨p2, x2, y2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hx, hy, _⟩, ⟨st1, vx1, vy1, R1, hwf1, hrx1, hry1, hm1, hP1⟩,
    ⟨st2, vx2, vy2, R2, hwf2, hrx2, hry2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨hrxR, _, _, _⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hx hrx1 hrx2
  obtain ⟨hryR, _, _, _⟩ := arbReads_ro_arg hwf hdR hd1 hd2 hy hry1 hry2
  obtain ⟨R, hmR, _⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => biPoolAt_dom)
    (fun _ => biPoolAt_dom) hm1 hm2
  exact ⟨st1, vx1, vy1, R, hwf1, hrxR, hryR, hmR, fun p hlo hhi =>
    hQ (p, ()) mW hdR hd1 hd2 (hP1 p hlo hhi) (hP2 p hlo hhi)⟩

public theorem roLift_arb_mag_expm1_upper :
    Spec.Le (Spec.roLiftMask arbMagExpm1UpperFullSpec (caAcbCalleeMask "arb_mag_expm1_upper"))
      arbMagExpm1UpperFullSpec := by
  rintro ⟨res, r, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨res1, r1, ⟨⟩⟩, ⟨res2, r2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hres, hr, _⟩, ⟨vr1, R1, ⟨Rm1, hmr1⟩, hm1, hP1⟩,
    ⟨vr2, R2, ⟨Rm2, hmr2⟩, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hres; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨m1, e1, hw1, rfl, l01, l11, _⟩ := magAt_load_pair_ops hmr1
  obtain ⟨m2, e2, _, rfl, l02, l12, _⟩ := magAt_load_pair_ops hmr2
  obtain ⟨rfl, rfl, l0R, l1R⟩ := roLift_mag_ro2 hwf hdR hd1 hd2 (Or.inl ⟨rfl, rfl⟩) l01 l11 l02 l12
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => magSlot_dom)
    (fun _ => magSlot_dom) hm1 hm2
  exact ⟨MagWord.val m1 e1, R, magAt_sep_of_loadVal hw1 l0R l1R, hmR, fun vres m' hle hinf hm' =>
    hStep (MagAt res vres) () m' (fun _ => magAt_dom) hm'
      (fun _ _ _ _ _ m1 m2 => ⟨hP1 vres _ hle hinf m1, hP2 vres _ hle hinf m2⟩)⟩

public theorem roLift_acb_is_finite :
    Spec.Le (Spec.roLiftMask acbIsFiniteFullSpec (caAcbCalleeMask "acb_is_finite"))
      acbIsFiniteFullSpec := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, ⟨⟩⟩, ⟨z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, _⟩, ⟨st1, vz1, R1, hwf1, hm1, hP1⟩,
    ⟨st2, vz2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨⟨mSub, hsub, hAt, _⟩, hfin, _, _, _⟩ := acbAt_ro_arg hwf hdR hd1 hd2 hz hm1 hm2
  obtain ⟨mRest, hu, hd⟩ := mem_split_of_memSub hsub
  exact ⟨st1, vz1, Eq mRest, hwf1, sep_iff.mpr ⟨mSub, mRest, hu, hd, hAt, rfl⟩,
    hQ _ mW hdR hd1 hd2 hP1 (hfin ▸ hP2)⟩

public theorem roLift_acb_is_zero :
    Spec.Le (Spec.roLiftMask acbIsZeroFullSpec (caAcbCalleeMask "acb_is_zero"))
      acbIsZeroFullSpec := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, ⟨⟩⟩, ⟨z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, _⟩, ⟨st1, vz1, R1, hwf1, hm1, hP1⟩,
    ⟨st2, vz2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨⟨mSub, hsub, hAt, _⟩, _, hzero, _, _⟩ := acbAt_ro_arg hwf hdR hd1 hd2 hz hm1 hm2
  obtain ⟨mRest, hu, hd⟩ := mem_split_of_memSub hsub
  exact ⟨st1, vz1, Eq mRest, hwf1, sep_iff.mpr ⟨mSub, mRest, hu, hd, hAt, rfl⟩,
    hQ _ mW hdR hd1 hd2 hP1 (hzero ▸ hP2)⟩

public theorem roLift_acb_is_real :
    Spec.Le (Spec.roLiftMask acbIsRealFullSpec (caAcbCalleeMask "acb_is_real"))
      acbIsRealFullSpec := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, ⟨⟩⟩, ⟨z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, _⟩, ⟨st1, vz1, R1, hwf1, hm1, hP1⟩,
    ⟨st2, vz2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨⟨mSub, hsub, hAt, _⟩, _, _, hreal, _⟩ := acbAt_ro_arg hwf hdR hd1 hd2 hz hm1 hm2
  obtain ⟨mRest, hu, hd⟩ := mem_split_of_memSub hsub
  exact ⟨st1, vz1, Eq mRest, hwf1, sep_iff.mpr ⟨mSub, mRest, hu, hd, hAt, rfl⟩,
    hQ _ mW hdR hd1 hd2 hP1 (hreal ▸ hP2)⟩

public theorem roLift_acb_zero :
    Spec.Le (Spec.roLiftMask acbZeroFullSpec (caAcbCalleeMask "acb_zero")) acbZeroFullSpec := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨z1, ⟨⟩⟩, ⟨z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hz, _⟩, ⟨st1, R1, hwf1, hm1, hP1⟩, ⟨st2, R2, _, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hz
  obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext hwf hdR hd1 hd2 hQ (fun _ => acbSlot_dom)
    (fun _ => acbSlot_dom) hm1 hm2
  exact ⟨st1, R, hwf1, hmR, fun m' hm' => hStep _ () m' (fun _ => acbAt_dom) hm'
    (fun _ _ _ _ _ m1 m2 => ⟨hP1 _ m1, hP2 _ (sep_mono (fun _ => acbAt_st_indep_zero) m2)⟩)⟩

public theorem roLift_acb_contains_zero :
    Spec.Le (Spec.roLiftMask acbContainsZeroFullSpec (caAcbCalleeMask "acb_contains_zero"))
      acbContainsZeroFullSpec := by
  rintro ⟨pool, z, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨p1, z1, ⟨⟩⟩, ⟨p2, z2, ⟨⟩⟩, P1, P2, _, _,
    hwf, rfl, hdR, hd1, hd2, ⟨hp, hz, _⟩, ⟨st1, vz1, R1, hwf1, hm1, hP1⟩,
    ⟨st2, vz2, R2, hwf2, hm2, hP2⟩, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hp
  have := biPoolAt_eq_both hd1 hd2 hwf.1 hwf1 hwf2
    (by framecalc using hm1) (by framecalc using hm2); subst this
  obtain ⟨⟨mSub, hsub, hAtZ, hdomZ⟩, _, _, _, hvEq⟩ := acbAt_ro_arg hwf hdR hd1 hd2 hz
    (by framecalc using hm1) (by framecalc using hm2)
  have := hvEq rfl; subst this
  rcases hz with ⟨hz1, hz2⟩ | ⟨sz, e, hsz, heMem, hle, hp1, hp2, hpR⟩
  · subst z1; subst z2
    obtain ⟨R, hmR, _⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
      (by framecalc using hm1 : ((BiPool.At pool st1 ⋆ AcbAt st1 z vz1) ⋆ R1) _)
      (by framecalc using hm2 : ((BiPool.At pool st1 ⋆ AcbAt st1 z vz1) ⋆ R2) _)
      (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => acbAt_dom) h)
      (fun _ h => sep_dom (fun _ => biPoolAt_dom) (fun _ => acbAt_dom) h)
    exact ⟨st1, vz1, R, hwf1, by framecalc using hmR,
      fun rc h01 hcz => hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hcz) (hP2 rc h01 hcz)⟩
  · cases Option.some.inj hsz; subst hp1; subst hp2; subst hpR
    obtain ⟨mP, mW_rest, huW, hdPW, _, hPAt, _, _, _, _, _⟩ :=
      roLift_sep_split hdR hd1 hd2 hwf.1 (fun _ => biPoolAt_dom) (fun _ => biPoolAt_dom)
        (by framecalc using hm1 : (BiPool.At pool st1 ⋆ _) _)
        (by framecalc using hm2 : (BiPool.At pool st1 ⋆ _) _)
    have hsubMR : memSub mSub cfg.mR := fun k v hk => by
      obtain ⟨j, hj, rfl⟩ := (hdomZ k).mp (mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl))
      have hwfj := hwf.2 e heMem j (by omega)
      have h1 := hsub _ v hk; rw [union_eq, getElem?_union] at h1
      cases hr : cfg.mR[e.pR + BitVec.ofNat 64 j]? with
      | none => simp [hr] at hwfj | some b => rw [hr] at h1; exact h1
    obtain ⟨mR_rest, huR, hdZR⟩ := mem_split_of_memSub hsubMR
    have h12 : ((BiPool.At pool st1 ⋆ Eq mW_rest) ⋆ (AcbAt st1 e.pR vz1 ⋆ Eq mR_rest))
        (mW.union cfg.mR) := sep_iff.mpr ⟨mW, cfg.mR, rfl, hdR,
      sep_iff.mpr ⟨mP, mW_rest, huW, hdPW, hPAt, rfl⟩,
      sep_iff.mpr ⟨mSub, mR_rest, huR, hdZR, hAtZ, rfl⟩⟩
    exact ⟨st1, vz1, Eq mW_rest ⋆ Eq mR_rest, hwf1, by framecalc using h12,
      fun rc h01 hcz => hQ (rc, ()) mW hdR hd1 hd2 (hP1 rc h01 hcz) (hP2 rc h01 hcz)⟩

public theorem acbSlot_ne_acbAt {st : PoolState} {p q : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbSlot p ⋆ AcbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨m12, _, _, _, h12, _⟩ :=
    sep_iff.mp (by framecalc using hm : ((AcbSlot p ⋆ AcbAt st p v) ⋆ R) m)
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  exact not_mem_of_inter_empty hd12 ((acbSlot_dom h1 p).mpr ⟨0, by decide, by simp⟩)
    ((acbAt_dom h2 p).mpr ⟨0, by decide, by simp⟩)

public theorem roLift_acb_set_round :
    Spec.Le (Spec.roLiftMask acbSetRoundFullSpec (caAcbCalleeMask "acb_set_round"))
      acbSetRoundFullSpec := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨cfg, mW, ⟨c1, r1, z1, p1, ⟨⟩⟩, ⟨c2, r2, z2, p2, ⟨⟩⟩,
    P1, P2, _, _, hwf, rfl, hdR, hd1, hd2, ⟨hc, hr, hz, hp, _⟩, hs1, hs2, hQ, _⟩
  obtain ⟨rfl, rfl⟩ := roNone_eq hc; obtain ⟨rfl, rfl⟩ := roNone_eq hr
  obtain ⟨rfl, rfl⟩ := roNone_eq hz; obtain ⟨rfl, rfl⟩ := roNone_eq hp
  rcases hs1 with ⟨pool1, scr1, cap1, st1, vz1, R1, hwf1, hc1, hp1, hf1, hm1, hP1⟩ |
    ⟨pool1, scr1, cap1, st1, vz1, R1, heq1, hwf1, hc1, hp1, hf1, hm1, hP1⟩ <;>
  rcases hs2 with ⟨pool2, scr2, cap2, st2, vz2, R2, hwf2, hc2, hp2, hf2, hm2, hP2⟩ |
    ⟨pool2, scr2, cap2, st2, vz2, R2, heq2, hwf2, hc2, hp2, hf2, hm2, hP2⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := acbCtxPtrs_eq_both hd1 hd2 hwf.1 hwf1 hwf2 hc1 hc2
      (by framecalc using hm1) (by framecalc using hm2)
    have hvz := acbAt_eq_both hd1 hd2 hwf.1 (by framecalc using hm1) (by framecalc using hm2)
    subst hvz
    have hDS : ∀ {st0 : PoolState} {m0 : Mem 64}, st1.Extends st0 →
        ((AcbCtxPtrs ctx pool1 st0 scr1 cap1 ⋆ AcbSlot res) ⋆ AcbAt st0 z vz1) m0 →
        ∀ k, k ∈ m0 ↔ (arbCtxDom ctx pool1 scr1 st1.limbsPtr st1.scratchPtr cap1 st1.limbs.length
          st1.scratch.length k ∨ inByteIv res 80 k) ∨ inByteIv z 80 k :=
      fun hE h => sep_dom (fun _ h1 => sep_dom (fun _ => acbCtxPtrs_dom_ext hE)
        (fun _ => acbSlot_dom) h1) (fun _ => acbAt_dom) h
    obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
      (by framecalc using hm1 :
        (((AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ AcbSlot res) ⋆ AcbAt st1 z vz1) ⋆ R1) _)
      (by framecalc using hm2 :
        (((AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ AcbSlot res) ⋆ AcbAt st1 z vz1) ⋆ R2) _)
      (fun _ => hDS (PoolState.Extends.refl st1)) (fun _ => hDS (PoolState.Extends.refl st1))
    refine Or.inl ⟨pool1, scr1, cap1, st1, vz1, R, hwf1, hc1, hp1, hf1, by framecalc using hmR,
      fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' =>
        hStep ((AcbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ AcbAt st' res vr) ⋆ AcbAt st' z vz1)
          (1#64, ()) m' (by framecalc using hm')
          (fun _ h => sep_dom (fun _ h1 => sep_dom (fun _ => acbCtxPtrs_dom_ext he)
            (fun _ => acbAt_dom) h1) (fun _ => acbAt_dom) h)
          (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr _ h01 hw he).1 h1 hinc (by framecalc using m1),
            (hP2 rc st' vr _ h01 hw he).1 h1 hinc (by framecalc using m2)⟩),
        fun h0 hm' => hStep ((AcbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ AcbSlot res) ⋆ AcbAt st' z vz1)
          (0#64, ()) m' (by framecalc using hm') (fun _ => hDS he)
          (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr _ h01 hw he).2 h0 (by framecalc using m1),
            (hP2 rc st' vr _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩
  · exact absurd heq2 (acbSlot_ne_acbAt (by framecalc using hm1 :
      (AcbSlot res ⋆ AcbAt st1 z vz1 ⋆ (AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ R1))
        (mW.union cfg.mC1)))
  · exact absurd heq1 (acbSlot_ne_acbAt (by framecalc using hm2 :
      (AcbSlot res ⋆ AcbAt st2 z vz2 ⋆ (AcbCtxPtrs ctx pool2 st2 scr2 cap2 ⋆ R2))
        (mW.union cfg.mC2)))
  · subst heq1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := acbCtxPtrs_eq_both hd1 hd2 hwf.1 hwf1 hwf2 hc1 hc2
      (by framecalc using hm1) (by framecalc using hm2)
    have hvz := acbAt_eq_both hd1 hd2 hwf.1 (by framecalc using hm1) (by framecalc using hm2)
    subst hvz
    have hDA : ∀ {st0 : PoolState} {v0 : AcbVal} {m0 : Mem 64}, st1.Extends st0 →
        (AcbCtxPtrs ctx pool1 st0 scr1 cap1 ⋆ AcbAt st0 res v0) m0 →
        ∀ k, k ∈ m0 ↔ arbCtxDom ctx pool1 scr1 st1.limbsPtr st1.scratchPtr cap1 st1.limbs.length
          st1.scratch.length k ∨ inByteIv res 80 k :=
      fun hE h => sep_dom (fun _ => acbCtxPtrs_dom_ext hE) (fun _ => acbAt_dom) h
    obtain ⟨R, hmR, hStep⟩ := roLift_sep_ext2 hwf hdR hd1 hd2 hQ
      (by framecalc using hm1 : ((AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ AcbAt st1 res vz1) ⋆ R1) _)
      (by framecalc using hm2 : ((AcbCtxPtrs ctx pool1 st1 scr1 cap1 ⋆ AcbAt st1 res vz1) ⋆ R2) _)
      (fun _ => hDA (PoolState.Extends.refl st1)) (fun _ => hDA (PoolState.Extends.refl st1))
    refine Or.inr ⟨pool1, scr1, cap1, st1, vz1, R, rfl, hwf1, hc1, hp1, hf1, by framecalc using hmR,
      fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' =>
        hStep (AcbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ AcbAt st' res vr) (1#64, ()) m'
          (by framecalc using hm') (fun _ => hDA he)
          (fun _ _ _ _ _ m1 m2 => ⟨(hP1 rc st' vr _ h01 hw he).1 h1 hinc (by framecalc using m1),
            (hP2 rc st' vr _ h01 hw he).1 h1 hinc (by framecalc using m2)⟩),
        fun h0 hm' => hStep (AcbCtxPtrs ctx pool1 st' scr1 cap1 ⋆ AcbSlot res) (0#64, ()) m'
          (by framecalc using hm')
          (fun _ h => sep_dom (fun _ => acbCtxPtrs_dom_ext he) (fun _ => acbSlot_dom) h)
          (fun _ _ _ _ _ m1 m2 =>
            ⟨(hP1 rc st' vr _ h01 hw he).2 h0 (by framecalc using m1),
             (hP2 rc st' vr _ h01 hw he).2 h0 (by framecalc using m2)⟩)⟩⟩


end LeanQbe.T.Examples.Flint.Proofs
