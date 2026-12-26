/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDecGeom
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — `lkDecodeModelV2NoMd` Primitives
(`SingleFile/UnivV2LoopAlignDecodeWpOps`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. `V2NoMdHeap` invariant & preservation lemmas across fresh non-tag-10 `.ctor`/`.string`/
   bounded-`.mpz` allocation, `lk_inc`, `lk_dec` shared/erase/rcUpdate, and linear finishers.
2. Primitive heap-transition specs onto `lkDecodeModelV2NoMd`:
   `c0_mheap_malloc`, `c0_mheap_free`, `lk_inc`, `lk_alloc_string`, `lk_nat_from_u64`,
   `lk_alloc_mpz_limbs`, `lk_rh_mk_regular`, `lk_induct_val_finish`, `lk_ctor_val_set_unsafe`,
   and `lkV2NoMdInv_alloc_ctor`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDec Runtime.ProofsLeanObjDecOom
open Runtime.ProofsMpzBridge Runtime.ProofsMpzBridge2
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsDeclCtors
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp
open SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeBridgeWpOps
open SingleFile.UnivDecodeBridgeWpDec
open SingleFile.UnivDecodeBridgeWpDec2
open SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open SingleFile.UnivV2LoopInvAlignState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWpOps leaked arch imports: {arch.toList}"

public section

/-! ## 1. `V2NoMdHeap` Predicate & Pure Preservation Lemmas -/

/-- The 3 heap-wide properties added by `lkV2NoMdInv` on top of `lkDecodeInv`:
canonical `.mpz` well-formedness, strict `< lkMaxMpzLimbs`, and zero tag-10 (`.mdata`) objects. -/
@[expose] def V2NoMdHeap (H : LkHeapMap) : Prop :=
  UnivTcWhnfDeepWpBase.LkHeapMpzWf H ∧
  LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → o.hdr.tag.toNat ≠ 10)

/-- `lkV2NoMdInv` refined with a `SameRegionsGeom`-preserved region predicate `G`. -/
@[expose] def lkV2NoMdGeomInv (G : List RegionEntry → Prop) (rt : BitVec 64)
    (st : DecodeSt) (roots : Bag) : Mem 64 → Prop :=
  fun m =>
    (∃ w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty,
      G w.regs ∧ (∀ q, 0 < roots q → LkDecodeLiveAt st.1 q) ∧
      LkDecodeNoDangling st.1 ∧ LkDecodeRcCons st.1 w.addrs roots ∧ w.mem m) ∧
    UnivTcWhnfDeepWpBase.LkHeapMpzWf st.1 ∧
    LkHeapMpzBoundWf st.1 ∧
    (∀ p o, st.1 p = some o → o.hdr.tag.toNat ≠ 10)

/-- Geometry-preserving `DecodeModel` refinement (`lkDecodeModelV2NoMdGeom G`). -/
@[expose] def lkDecodeModelV2NoMdGeom (G : List RegionEntry → Prop) : DecodeModel where
  St := DecodeSt
  RawTok := Nat
  inv := lkV2NoMdGeomInv G
  rawLive := lkDecodeRawLive
  rawSlack := lkDecodeRawSlack
  den := lkDecodeDenNz
  den_ne_zero := lkDecodeDenNz_ne_zero
  den_bvar_lt := lkDecodeDenNz_bvar_lt
  den_level_depth := lkDecodeDenNz_level_depth
  scalar_intro := fun rt st roots p v R m hsc hm => by
    obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpz, h10⟩, hr⟩ :=
      sep_iff.mp hm
    have hscP : isTaggedScalar p = true ∧ lkDecodeDenNz st p v := by
      cases hsc with
      | natZero => exact ⟨by decide, by decide, Or.inl (Or.inl ⟨by decide, by decide⟩)⟩
      | nameAnon => exact ⟨by decide, by decide, rfl⟩
      | levelZero =>
        exact ⟨by decide, by decide, rfl,
          by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
      | nameListNil | levelListNil | ctorListNil | indTypeListNil | mdataNil
      | rhOpaque | rhAbbrev | declQuot => exact ⟨by decide, by decide, rfl⟩
    refine ⟨st, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, hscP.2,
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨w, hGw, fun q hq => ?_, hnd, fun q o ho => ?_, hwmem⟩,
        hmpzW, hmpz, h10⟩, hr⟩⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inl hscP.1)
      · rw [ite_eq_right hqp, Nat.zero_add] at hq; exact hrl q hq
    · have hns := (w.objWf q o (Or.inl ho)).2.1
      have hne : q ≠ p := fun heq => by rw [heq, hscP.1] at hns; cases hns
      have hb : bagAdd (bagSingle p) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q o ho

theorem lkV2NoMdGeomInv_true_eq :
    lkV2NoMdGeomInv (fun _ => True) = lkV2NoMdInv := by
  funext rt st roots m; apply propext; constructor
  · rintro ⟨⟨w, _, hrl, hnd, hrc, hw⟩, h1, h2, h3⟩; exact ⟨⟨w, hrl, hnd, hrc, hw⟩, h1, h2, h3⟩
  · rintro ⟨⟨w, hrl, hnd, hrc, hw⟩, h1, h2, h3⟩
    exact ⟨⟨w, trivial, hrl, hnd, hrc, hw⟩, h1, h2, h3⟩

theorem multiHeapInv_sameRegionsGeom_of_mem {rt : BitVec 64}
    {regs1 regs2 : List RegionEntry} {live1 live2 : AllocMap}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (MultiHeapInv rt regs1 live1 ⋆ R1) m)
    (h2 : (MultiHeapInv rt regs2 live2 ⋆ R2) m) :
    SameRegionsGeom regs1 regs2 := by
  obtain ⟨m1, mR1, hu1, hd1, ⟨st1, hwf1, rfl, _, hm1⟩, _⟩ := sep_iff.mp h1
  obtain ⟨m2, mR2, hu2, hd2, ⟨st2, hwf2, rfl, _, hm2⟩, _⟩ := sep_iff.mp h2
  have hL : ∀ {a v1 v2 : BitVec 64} {Ra Rb : Mem 64 → Prop},
      (cell64 a v1 ⋆ Ra) m → (cell64 a v2 ⋆ Rb) m → v1 = v2 := fun ha hb => by
    have ha' := loadVal_cell64 ha; have hb' := loadVal_cell64 hb
    rw [ha'] at hb'; exact Option.some.inj hb'
  have hArr : ∀ {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length)
      {Ra : Mem 64 → Prop}, (array64 base xs ⋆ Ra) m →
      ∃ Rb, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ Rb) m := by
    intro base xs; induction xs generalizing base with
    | nil => intro i hi; cases hi
    | cons x tl ih =>
      intro i hi Ra hmA
      cases i with
      | zero =>
        simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
        rw [array64_cons] at hmA; exact ⟨_, by fperm hmA⟩
      | succ k =>
        rw [array64_cons] at hmA
        obtain ⟨Rb, hRb⟩ := ih (base := base + 8#64) (Nat.lt_of_succ_lt_succ hi) (by fperm hmA)
        exact ⟨Rb, by simpa [show base + 8#64 + BitVec.ofNat 64 (k * 8) =
          base + BitVec.ofNat 64 ((k + 1) * 8) by bv_omega] using hRb⟩
  have hm1' : (mheapMem rt st1 ⋆ Eq mR1) m := sep_iff.mpr ⟨m1, mR1, hu1, hd1, hm1, rfl⟩
  have hm2' : (mheapMem rt st2 ⋆ Eq mR2) m := sep_iff.mpr ⟨m2, mR2, hu2, hd2, hm2, rfl⟩
  unfold mheapMem at hm1' hm2'
  have hLenBv : BitVec.ofNat 64 st1.regs.length = BitVec.ofNat 64 st2.regs.length :=
    hL (by fperm hm1') (by fperm hm2')
  have hLenEq : st2.regs.length = st1.regs.length := by
    have h1n := congrArg BitVec.toNat hLenBv
    have hM1 : st1.regs.length ≤ mheapMaxRegions := hwf1.1
    have hM2 : st2.regs.length ≤ mheapMaxRegions := hwf2.1
    unfold mheapMaxRegions at hM1 hM2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1n
    exact h1n.symm
  refine ⟨hLenEq, fun i hi hi' => ?_⟩
  have hM1 : st1.regs.length ≤ mheapMaxRegions := hwf1.1
  have hbi1 : i < st1.bases.length := by rw [hwf1.2.2.1]; omega
  have hbi2 : i < st2.bases.length := by rw [hwf2.2.2.1]; omega
  have hei1 : i < st1.ends.length := by rw [hwf1.2.2.2.1]; omega
  have hei2 : i < st2.ends.length := by rw [hwf2.2.2.2.1]; omega
  have hr1 := hwf1.2.2.2.2.2.2.2 i hi
  have hr2 := hwf2.2.2.2.2.2.2.2 i hi'
  obtain ⟨_, hB1⟩ := hArr hbi1 (by fperm hm1')
  obtain ⟨_, hB2⟩ := hArr hbi2 (by fperm hm2')
  have hBaseEq : (st2.regs[i]'hi').base = (st1.regs[i]'hi).base := by
    have he := hL hB1 hB2
    have g1 : st1.bases.getD i 0#64 = st1.bases[i]'hbi1 := by
      simp [List.getD, List.getElem?_eq_getElem hbi1]
    have g2 : st2.bases.getD i 0#64 = st2.bases[i]'hbi2 := by
      simp [List.getD, List.getElem?_eq_getElem hbi2]
    rw [← hr2.2.2.1, ← hr1.2.2.1, g1, g2]; exact he.symm
  obtain ⟨_, hE1⟩ := hArr hei1 (by fperm hm1')
  obtain ⟨_, hE2⟩ := hArr hei2 (by fperm hm2')
  have hEndEq : (st2.regs[i]'hi').base + BitVec.ofNat 64 (st2.regs[i]'hi').cap =
      (st1.regs[i]'hi).base + BitVec.ofNat 64 (st1.regs[i]'hi).cap := by
    have he := hL hE1 hE2
    have g1 : st1.ends.getD i 0#64 = st1.ends[i]'hei1 := by
      simp [List.getD, List.getElem?_eq_getElem hei1]
    have g2 : st2.ends.getD i 0#64 = st2.ends[i]'hei2 := by
      simp [List.getD, List.getElem?_eq_getElem hei2]
    rw [← hr2.2.2.2, ← hr1.2.2.2, g1, g2]; exact he.symm
  have hCapEq : (st2.regs[i]'hi').cap = (st1.regs[i]'hi).cap := by
    rw [hBaseEq] at hEndEq
    have h1n := congrArg BitVec.toNat hEndEq
    have hfit1 := hr1.1.2.2.2.1; have hfit2 := hr2.1.2.2.2.1
    rw [hBaseEq] at hfit2
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1n
    omega
  have hHEq : (st2.regs[i]'hi').h = (st1.regs[i]'hi).h := by
    rw [hr2.1.2.1, hr1.1.2.1, hBaseEq]
  exact ⟨hHEq, hBaseEq, hCapEq⟩

theorem lkV2NoMdGeomInv_to_decodeInv {G : List RegionEntry → Prop}
    {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkV2NoMdGeomInv G rt st roots ⋆ R) m) :
    (lkDecodeInv rt st roots ⋆ R) m ∧ V2NoMdHeap st.1 := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, _, hrl, hnd, hrc, hw⟩, h1, h2, h3⟩, hR⟩ := sep_iff.mp hm
  exact ⟨sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hw⟩, hR⟩, ⟨h1, h2, h3⟩⟩

theorem lkDecodeInv_with_noMdGeom {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {regs' : List RegionEntry} {live' : AllocMap}
    {R Rmh : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hnm : V2NoMdHeap st.1)
    (hmh : (MultiHeapInv rt regs' live' ⋆ Rmh) m) (hGr : G regs') :
    (lkV2NoMdGeomInv G rt st roots ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hw⟩, hR⟩ := sep_iff.mp hm
  have hmW : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hw, hR⟩
    unfold LkDecodeZoneData.mem at h0; fperm h0
  have hGeom := multiHeapInv_sameRegionsGeom_of_mem hmh hmW
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨w, hG _ _ hGeom hGr, hrl, hnd, hrc, hw⟩,
    hnm.1, hnm.2.1, hnm.2.2⟩, hR⟩

theorem lkV2NoMdGeomInv_pack {G : List RegionEntry → Prop}
    {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hGw : G w.regs) (hrl : ∀ q, 0 < roots q → LkDecodeLiveAt H q)
    (hnd : LkDecodeNoDangling H) (hrc : LkDecodeRcCons H w.addrs roots)
    (hm : (w.mem ⋆ R) m) (hnm : V2NoMdHeap H) :
    (lkV2NoMdGeomInv G rt (H, raw) roots ⋆ R) m :=
  sep_mono (fun _ hx => ⟨⟨w, hGw, hrl, hnd, hrc, hx⟩, hnm.1, hnm.2.1, hnm.2.2⟩) hm

theorem lkV2NoMdInv_to_decodeInv {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkV2NoMdInv rt st roots ⋆ R) m) :
    (lkDecodeInv rt st roots ⋆ R) m ∧ V2NoMdHeap st.1 := by
  obtain ⟨m1, m2, hu, hd, ⟨hi, h1, h2, h3⟩, hR⟩ := sep_iff.mp hm
  exact ⟨sep_iff.mpr ⟨m1, m2, hu, hd, hi, hR⟩, ⟨h1, h2, h3⟩⟩

theorem lkDecodeInv_with_noMd {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hnm : V2NoMdHeap st.1) :
    (lkV2NoMdInv rt st roots ⋆ R) m :=
  sep_mono (fun _ h => ⟨h, hnm.1, hnm.2.1, hnm.2.2⟩) hm

theorem v2NoMdHeap_empty : V2NoMdHeap LkHeapMap.empty :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [LkHeapMap.empty] at h,
   fun _ _ _ _ _ _ _ h => by simp [LkHeapMap.empty] at h,
   fun _ _ h => by simp [LkHeapMap.empty] at h⟩

theorem v2NoMdHeap_insert_nonMpz {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnm : V2NoMdHeap H) (htag : eo.hdr.tag.toNat ≠ 10)
    (hnotMpz : ∀ ma ms md ls lc, eo.pay ≠ .mpz ma ms md ls lc) :
    V2NoMdHeap (H.insert p eo) := by
  refine ⟨fun q o ma ms md ls lc hq hpay => ?_,
    fun q o ma ms md ls lc hq hpay => ?_, fun q o hq => ?_⟩
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnotMpz ma ms md ls lc)
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.1 q o ma ms md ls lc hq hpay
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnotMpz ma ms md ls lc)
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.1 q o ma ms md ls lc hq hpay
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq; exact htag
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_insert_mpz {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {ma ms : BitVec 32} {md : BitVec 64} {ls : List (BitVec 64)} {lc : Nat}
    (hnm : V2NoMdHeap H) (htag : eo.hdr.tag.toNat ≠ 10)
    (hpay : eo.pay = .mpz ma ms md ls lc)
    (hmd : md ≠ 0#64) (hms : ms.toNat = ls.length) (hpos : 0 < ls.length)
    (htop : ls[ls.length - 1]! ≠ 0#64) (hbnd : ls.length < lkMaxMpzLimbs) :
    V2NoMdHeap (H.insert p eo) := by
  refine ⟨fun q o ma' ms' md' ls' lc' hq hp' => ?_,
    fun q o ma' ms' md' ls' lc' hq hp' => ?_, fun q o hq => ?_⟩
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      rw [hpay] at hp'; injection hp' with _ h2 h3 h4 _; subst h2; subst h3; subst h4
      exact ⟨hmd, hms, hpos, htop⟩
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.1 q o ma' ms' md' ls' lc' hq hp'
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      rw [hpay] at hp'; injection hp' with _ _ _ h4 _; subst h4; exact hbnd
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.1 q o ma' ms' md' ls' lc' hq hp'
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq; exact htag
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_erase {H : LkHeapMap} (hnm : V2NoMdHeap H) (p : BitVec 64) :
    V2NoMdHeap (H.erase p) := by
  refine ⟨fun q o ma ms md ls lc hq hp => ?_, fun q o ma ms md ls lc hq hp => ?_,
    fun q o hq => ?_⟩
  · by_cases hqp : q = p
    · subst q; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq; exact hnm.1 q o ma ms md ls lc hq hp
  · by_cases hqp : q = p
    · subst q; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq; exact hnm.2.1 q o ma ms md ls lc hq hp
  · by_cases hqp : q = p
    · subst q; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_rcUpdate {H : LkHeapMap} {c : BitVec 64} {ec : LkHeapObj} {rc' : BitVec 32}
    (hnm : V2NoMdHeap H) (hHc : H c = some ec) :
    V2NoMdHeap (H.insert c { ec with hdr := { ec.hdr with rc := rc' } }) := by
  refine ⟨fun q o ma ms md ls lc hq hp => ?_, fun q o ma ms md ls lc hq hp => ?_,
    fun q o hq => ?_⟩
  · by_cases hqc : q = c
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact hnm.1 c ec ma ms md ls lc hHc hp
    · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hnm.1 q o ma ms md ls lc hq hp
  · by_cases hqc : q = c
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact hnm.2.1 c ec ma ms md ls lc hHc hp
    · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hnm.2.1 q o ma ms md ls lc hq hp
  · by_cases hqc : q = c
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact hnm.2.2 c ec hHc
    · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_decSharedAt {H : LkHeapMap} (hnm : V2NoMdHeap H) (p : BitVec 64) :
    V2NoMdHeap (H.decSharedAt p) := by
  unfold LkHeapMap.decSharedAt
  cases hp : H p with
  | none => exact hnm
  | some ec =>
    dsimp only
    have htag : (lkDecRc1 ec.hdr).tag = ec.hdr.tag := by
      unfold lkDecRc1; split <;> (try split) <;> rfl
    refine ⟨fun q o ma ms md ls lc hq hpay => ?_, fun q o ma ms md ls lc hq hpay => ?_,
      fun q o hq => ?_⟩
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnm.1 p ec ma ms md ls lc hp hpay
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.1 q o ma ms md ls lc hq hpay
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnm.2.1 p ec ma ms md ls lc hp hpay
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.1 q o ma ms md ls lc hq hpay
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        dsimp only; rw [htag]; exact hnm.2.2 p ec hp
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_incAtN {H : LkHeapMap} (hnm : V2NoMdHeap H) (p : BitVec 64) (n : Nat) :
    V2NoMdHeap (H.incAtN p n) := by
  unfold LkHeapMap.incAtN
  cases hp : H p with
  | none => exact hnm
  | some ec =>
    dsimp only
    have htag : (lkIncRcN ec.hdr n).tag = ec.hdr.tag := by
      unfold lkIncRcN; split
      · rfl
      · split
        · split <;> rfl
        · split
          · rfl
          · split <;> rfl
    refine ⟨fun q o ma ms md ls lc hq hpay => ?_, fun q o ma ms md ls lc hq hpay => ?_,
      fun q o hq => ?_⟩
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnm.1 p ec ma ms md ls lc hp hpay
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.1 q o ma ms md ls lc hq hpay
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnm.2.1 p ec ma ms md ls lc hp hpay
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.1 q o ma ms md ls lc hq hpay
    · by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        dsimp only; rw [htag]; exact hnm.2.2 p ec hp
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnm.2.2 q o hq

theorem v2NoMdHeap_insert_from {H1 H2 : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (h1 : V2NoMdHeap H1) (h2 : V2NoMdHeap H2) (hp : H2 p = some eo) :
    V2NoMdHeap (H1.insert p eo) := by
  refine ⟨fun q o ma ms md ls lc hq hpay => ?_,
    fun q o ma ms md ls lc hq hpay => ?_, fun q o hq => ?_⟩
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact h2.1 p eo ma ms md ls lc hp hpay
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact h1.1 q o ma ms md ls lc hq hpay
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact h2.2.1 p eo ma ms md ls lc hp hpay
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact h1.2.1 q o ma ms md ls lc hq hpay
  · by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact h2.2.2 p eo hp
    · rw [lkHeapMap_insert_ne _ hqp] at hq; exact h1.2.2 q o hq

/-! ## 2. Primitive `lkDecodeModelV2NoMd` Heap-Transition Lemmas -/

theorem lkV2NoMdInv_mheap_malloc {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt sz : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : mheapMallocObjSpec (lkDecodeModelV2NoMdGeom G) (rt, sz, ()) m Q X) :
    c0MheapMallocSpec (rt, sz, ()) m Q X := by
  rcases hspec with ⟨hpos, ⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      framecalc using hcomb,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, hGeom, hp_ne, hp_al, hsz_le, _, hcap16, _, hp_fit, hp_none, hm'⟩
  · refine hoom (H, raw) m' (DecodeModel.PreservesRoots.refl _ _) ?_
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact lkV2NoMdGeomInv_pack w hGw hrl hnd hrc hm1' hnm
  · have hp_notA : p ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH p).mpr h; have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1
      rw [hp_none] at this; nomatch this
    have hp_H_none : H p = none := by
      cases hHp : H p with
      | none => rfl
      | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
    have hp_raw_none : raw p = none := by
      cases hr : raw p with
      | none => rfl
      | some c => have := w.rawInLive p c hr; rw [hp_none] at this; nomatch this
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos' heq => by
      subst heq; have := (w.capPos hpos').2.1; rw [hp_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2
      rw [hp_none] at this; nomatch this
    let raw' : RawMap := AllocMap.insert raw p cap
    let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap,
        capPos := fun hp =>
          have ⟨a, b, c, d, e⟩ := w.capPos hp
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
        rawInLive := fun q c hqc => by
          dsimp only [raw'] at hqc
          by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
        popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisj := fun q c hqc => by
          dsimp only [raw'] at hqc
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp_H_none, rfl, hp_neDS, hp_notMpz⟩
          · rw [AllocMap.insert_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
        rawDisjPop := fun _ _ _ => rfl,
        objWf := fun q o hqo => by
          have hwf := w.objWf q o hqo
          have hqp : q ≠ p := fun heq => by
            subst heq; rcases hqo with h1 | h2
            · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
            · simp [LkHeapMap.empty] at h2
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
          have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
          have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
          exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [raw', AllocMap.insert_self]
          · simp only [raw', AllocMap.insert_ne _ hqp, w.liveDom q] }
    have hsp : region p cap =
        (region p sz.toNat ⋆ region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat)) :=
      (region_merge_eq (by omega : sz.toNat + (cap - sz.toNat) = cap) (by omega)).symm
    rw [hsp] at hm'
    have hpack : (lkV2NoMdGeomInv G rt (H, raw') roots ⋆ region p sz.toNat ⋆
        lkDecodeRawSlack p sz.toNat cap ⋆ R) m' := by
      have hm1' : (w'.mem ⋆ (region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat cap ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w', lkDecodeRawSlack]; framecalc using hm'
      have hpack0 := lkV2NoMdGeomInv_pack w' (hG _ _ hGeom hGw) hrl hnd hrc hm1' hnm
      framecalc using hpack0
    refine hok p (H, raw') cap m' hp_ne
      ⟨fun _ _ _ h => h, fun q szq tk hq => ?_⟩
      ⟨AllocMap.insert_self _ _ _, hp_ne, hsz_le, hcap16, hp_fit⟩
      (fun q szq tk hq heq => by
        dsimp only [lkDecodeModelV2NoMdGeom, lkDecodeRawLive] at hq
        subst heq; rw [hp_raw_none] at hq; cases hq.1)
      hpack
    dsimp only [lkDecodeModelV2NoMdGeom, lkDecodeRawLive] at hq ⊢
    have hqne : q ≠ p := fun heq => by subst heq; rw [hp_raw_none] at hq; cases hq.1
    exact ⟨by dsimp only [raw']; rw [AllocMap.insert_ne _ hqne]; exact hq.1, hq.2⟩

theorem lkV2NoMdInv_mheap_free {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt p : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hspec : mheapFreeObjSpec (lkDecodeModelV2NoMdGeom G) (rt, p, ()) m Q X) :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  dsimp only [mheapFreeObjSpec, lkDecodeModelV2NoMdGeom, lkDecodeRawLive] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, sz, cap, R, ⟨hrawp, hp_ne, hsz_le, hcap16, hp_fit⟩, hm, hk⟩
  have hm0 : (lkV2NoMdGeomInv G rt (H, raw) roots ⋆
      (region p sz ⋆ lkDecodeRawSlack p sz cap ⋆ R)) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ :=
    sep_iff.mp hm0
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have hlive_p : w.live p = some cap := w.rawInLive p cap hrawp
  have ⟨hp_H, _, hp_neDS, hp_notMpz⟩ := w.rawDisj p cap hrawp
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h; rw [hp_H] at ho; cases ho
  have hmReg : (region p cap ⋆ R) m2 := by
    have hmrg := region_merge_eq (a := p) (n1 := sz) (n2 := cap - sz) (n := cap)
      (by omega) (by omega)
    dsimp only [lkDecodeRawSlack] at hR; rw [← hmrg]; framecalc using hR
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap, hlive_p, by
    have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        (region p cap ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hmReg⟩
    framecalc using hcomb,
    fun regs' m' hGeom hm' => ?_⟩
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := regs', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hp_H] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hp_notA h1
          · cases h2
          · exact hp_neDS hp h3
          · dsimp only [raw'] at h4; simp [AllocMap.erase] at h4
          · simp [AllocMap.empty] at h5
          · exact hp_notMpz r o lc hro hmb
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  refine hk (H, raw') m' ⟨fun _ _ _ h => h, fun q szq tk hne hq =>
      ⟨by dsimp only [raw']; rw [AllocMap.erase_ne _ hne]; exact hq.1, hq.2⟩⟩ ?_
  have hm1' : (w'.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
  exact lkV2NoMdGeomInv_pack w' (hG _ _ hGeom hGw) hrl hnd hrc hm1' hnm

theorem lkV2NoMdInv_inc {G : List RegionEntry → Prop}
    {o : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hspec : lkIncObjSpec (lkDecodeModelV2NoMdGeom G) (o, ()) m Q X) :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncObjSpec, lkDecodeModelV2NoMdGeom] at hspec
  rcases hspec with ⟨rt, ⟨H, raw⟩, roots, R, hpos, hm, hk⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    refine hk (H, raw) m (DecodeModel.PreservesRoots.refl _ _) ?_
    refine sep_iff.mpr ⟨m1, m2, hu, hd,
      ⟨⟨w, hGw, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqo : q = o
      · subst q; rcases hskip with rfl | hsc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
      · rw [ite_eq_right hqo, Nat.zero_add] at hq; exact hrl q hq
    · have hwq := w.objWf q eo (Or.inl heo)
      have hne : q ≠ o := fun heq => by
        subst q; rcases hskip with rfl | hsc
        · exact hwq.1 rfl
        · rw [hsc] at hwq; cases hwq.2.1
      have hb : bagAdd (bagSingle o) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  · rw [ite_eq_right hskip]
    rcases hrl o hpos with rfl | hsc | ⟨eo, hHo⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
    have hwf_o := w.objWf o eo (Or.inl hHo)
    have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
    have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    dsimp only [LkDecodeZoneData.mem] at hcomb
    rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
    refine ⟨eo.hdr, eo.pay.atPtr o eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase o) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by framecalc using hcomb, fun m' hm' => ?_⟩
    let eo' : LkHeapObj := { eo with hdr := lkIncRcN eo.hdr 1 }
    let H' : LkHeapMap := H.insert o eo'
    have hincEq : H' = H.incAtN o 1 := by
      dsimp only [H', eo', LkHeapMap.incAtN]; rw [hHo]
    have hnm' : V2NoMdHeap H' := hincEq ▸ v2NoMdHeap_incAtN hnm o 1
    have hfields : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
        (lkIncRcN eo.hdr 1).other = eo.hdr.other ∧
        (lkIncRcN eo.hdr 1).csSz = eo.hdr.csSz := by
      have hle := lkHeapLe_of_incAtN H o 1 o eo trivial hHo
      rw [← hincEq] at hle; rcases hle with ⟨o1, h1, _, ht, hoth, hcs⟩
      dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
      exact ⟨ht, hoth, hcs⟩
    have hpayWf' : eo'.pay.Wf eo'.hdr eo'.cap := by
      have h0 := hwf_o.2.2.2.2.2.1
      cases hp : eo.pay <;> rw [hp] at h0 <;>
        simpa [eo', hp, LkObjPayload.Wf, hfields.1, hfields.2.1] using h0
    have hcsWf' : LkObjCsSzWf eo' := fun objs sc hp => by
      have h0 := hwf_o.2.2.2.2.2.2.1 objs sc hp
      simpa [eo', hfields.2.2] using h0
    have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
      (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
    have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
    let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
      { w with
        disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqo : q = o
          · subst q; simp [H', lkHeapMap_insert_self, ho_mem]
          · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
        rawDisj := fun q c hqc => by
          have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
          have hqo : q ≠ o := fun heq => by subst q; rw [hHo] at h1; cases h1
          refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
            fun r obj lc hro hmb => ?_⟩
          rcases hro with hH | hQ
          · dsimp only [H'] at hH
            by_cases hro' : r = o
            · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
              exact h4 o eo lc (Or.inl hHo) hmb
            · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
          · exact h4 r obj lc (Or.inr hQ) hmb,
        objWf := fun q obj hqo => by
          rcases hqo with h1 | h2
          · dsimp only [H'] at h1
            by_cases hqo' : q = o
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1,
                lkIncRcN_never_zero eo.hdr 1 hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, hpayWf',
                hcsWf', hwf_o.2.2.2.2.2.2.2⟩
            · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
          · exact w.objWf q obj (Or.inr h2),
        mpzWf := fun q obj ma ms md ls lc hqo hpay => by
          rcases hqo with h1 | h2
          · dsimp only [H'] at h1
            by_cases hqo' : q = o
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact w.mpzWf o eo ma ms md ls lc (Or.inl hHo) hpay
            · rw [lkHeapMap_insert_ne _ hqo'] at h1
              exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay
          · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay,
        liveDom := fun q => by
          rw [w.liveDom q]
          refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
          · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
            · by_cases hro : r = o
              · subst r; rw [hHo, Option.some.injEq] at h1; subst h1
                exact ⟨o, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
              · exact ⟨r, obj, lc,
                  Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
            · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
          · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
            · dsimp only [H'] at h1
              by_cases hro : r = o
              · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                exact ⟨o, eo, lc, Or.inl hHo, hmb⟩
              · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
            · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
    have hchEq : ∀ q, internalRefsAux H' q w.addrs = internalRefsAux H q w.addrs := fun q =>
      internalRefsAux_congr_children fun r _ => by
        dsimp only [H']
        by_cases hro : r = o
        · subst r; rw [lkHeapMap_insert_self, hHo]; rfl
        · rw [lkHeapMap_insert_ne _ hro]
    have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) roots) := by
      intro q obj hq
      rw [hchEq q]; dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        rcases hrc o eo hHo with hst | ⟨heq, hgt0, hlt31⟩
        · left; dsimp only [eo']; rw [lkIncRcN_sticky_frozen eo.hdr 1
            (by rw [hst]; decide) (by rw [hst]; decide)]; exact hst
        · dsimp only [eo']; by_cases hov : eo.hdr.rc.toNat + 1 < 2 ^ 31
          · right
            have hne0 : eo.hdr.rc ≠ 0#32 := hwf_o.2.2.2.1
            have hinc : (lkIncRcN eo.hdr 1).rc = BitVec.ofNat 32 (eo.hdr.rc.toNat + 1) := by
              unfold lkIncRcN; simp [hne0, hlt31, hov]
            rw [hinc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [bagAdd, bagSingle, ite_true]; omega
          · left; exact lkIncRcN_overflow_stuck eo.hdr 1 hgt0 hlt31 (by omega)
      · rw [lkHeapMap_insert_ne _ hqo] at hq
        have hb : bagAdd (bagSingle o) roots q = roots q := by
          simp only [bagAdd, bagSingle, ite_eq_right hqo, Nat.zero_add]
        rw [hb]; exact hrc q obj hq
    have hle : H ⊆_heap H' := hincEq ▸ lkHeapLe_of_incAtN H o 1
    have hnoD' : LkDecodeNoDangling H' := by
      intro q obj hq c hc
      have horig : LkDecodeLiveAt H c := by
        dsimp only [H'] at hq
        by_cases hqo : q = o
        · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
          exact hnd o eo hHo c hc
        · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
      rcases horig with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oc', hoc', _⟩ := hle c oc trivial hoc; exact Or.inr (Or.inr ⟨oc', hoc'⟩)
    have hrl' : ∀ q, 0 < bagAdd (bagSingle o) roots q → LkDecodeLiveAt H' q := by
      intro q hq
      have horig : LkDecodeLiveAt H q := by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqo : q = o
        · subst q; exact Or.inr (Or.inr ⟨eo, hHo⟩)
        · rw [ite_eq_right hqo, Nat.zero_add] at hq; exact hrl q hq
      rcases horig with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oq', hoq', _⟩ := hle q oq trivial hoq; exact Or.inr (Or.inr ⟨oq', hoq'⟩)
    refine hk (H', raw) m'
      ⟨fun q v _ hd => lkDecodeDenNz_mono_on hle.to_on (heapClosed_true H) trivial hd,
       fun _ _ _ h => h⟩ ?_
    have hm1' : (w'.mem ⋆ R) m' := by
      dsimp only [LkDecodeZoneData.mem, w']
      rw [hsplit', ← hcongr]; unfold LkHeapObj.atPtr; dsimp only [eo']; framecalc using hm'
    exact lkV2NoMdGeomInv_pack w' hGw hrl' hnoD' hrc' hm1' hnm'

theorem lkV2NoMdInv_alloc_ctor {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {rest : Bag} {consumed objs : List (BitVec 64)} {sc : List UInt8}
    {tag cap : Nat} {regs' : List RegionEntry} {R : Mem 64 → Prop} {m' : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hGr' : G regs') (hnm : V2NoMdHeap H) (htag10 : tag ≠ 10)
    (hrl : ∀ q, 0 < bagAdd (bagOfPtrList consumed) rest q → LkDecodeLiveAt H q)
    (hnd : LkDecodeNoDangling H)
    (hrc : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList consumed) rest))
    (htag : tag ≤ lkMaxCtorTag) (hno : objs.length ≤ lkMaxCtorNumObjs)
    (hsc : sc.length ≤ lkMaxCtorScalarsSize)
    (hp_ne : p ≠ 0#64) (hp_sc : isTaggedScalar p = false) (hp_al : p.toNat % 16 = 0)
    (hcap_le : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hp_none : w.live p = none)
    (hch_eq : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → countPtr q objs = countPtr q consumed)
    (hch_live : ∀ c ∈ objs, LkDecodeLiveAt H c)
    (hm' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (cap - (8 + objs.length * 8 + sc.length)) ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m') :
    let eo : LkHeapObj := { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap,
                            pay := .ctor objs sc }
    let H' := H.insert p eo
    H p = none ∧ H ⊆_heap H' ∧
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc ∧
    (lkV2NoMdGeomInv G rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m' := by
  have hres := lkDecodeInv_alloc_ctor w hrl hnd hrc htag hno hsc hp_ne hp_sc hp_al hcap_le
    hp_none hch_eq hch_live hm'
  have htagNe10 : (lkMkCtorHdr tag objs.length sc.length).tag.toNat ≠ 10 := by
    dsimp only [lkMkCtorHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]
    exact htag10
  exact ⟨hres.1, hres.2.1, hres.2.2.1, lkDecodeInv_with_noMdGeom hG hres.2.2.2
    (v2NoMdHeap_insert_nonMpz hnm htagNe10 fun _ _ _ _ _ h => by cases h)
    (by fperm hm') hGr'⟩

private theorem univUtf8Len_le' : ∀ bs : List UInt8, univUtf8Len bs ≤ bs.length
  | [] => by simp [univUtf8Len]
  | _ :: bs => by
    have ih := univUtf8Len_le' bs; dsimp only [univUtf8Len]; simp only [List.length_cons]
    split <;> omega

theorem lkV2NoMdInv_alloc_string {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt sz cap ul : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkAllocStringObjSpec (lkDecodeModelV2NoMdGeom G) (rt, sz, cap, ul,
      ()) m Q X) :
    lkAllocStringSpec (rt, sz, cap, ul, ()) m Q X := by
  dsimp only [lkAllocStringObjSpec, lkDecodeModelV2NoMdGeom] at hspec
  rcases hspec with ⟨strBs, ⟨H, raw⟩, roots, R, hsz, hcap, hul, hlen, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have hsz_nat : sz.toNat = strBs.length + 1 := by
    rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_nat : cap.toNat = strBs.length + 1 := by
    rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hul_nat : ul.toNat = univUtf8Len strBs := by
    have hle := univUtf8Len_le' strBs
    rw [hul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnotBad : ¬ (sz.toNat = 0 ∨ cap.toNat < sz.toNat ∨ 0x10000000 < cap.toNat) := by omega
  dsimp only [lkAllocStringSpec]; rw [ite_eq_right hnotBad]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun s m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', allocCapN, hGeom, hs_ne, hs_al, hs_sc, htot_le, _, _, _, hs_fit, hs_none, hm'⟩
  · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact lkV2NoMdGeomInv_pack w hGw hrl hnd hrc hm1' hnm
  · let Pstr : Mem 64 → Prop :=
      MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) cap ⋆ cell64 (s + 24#64) ul ⋆
      region (s + BitVec.ofNat 64 (32 + sz.toNat)) (allocCapN - (32 + sz.toNat)) ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    have hm_reg : (region (s + 32#64) (strBs.length + 1) ⋆ Pstr ⋆ R) m' := by
      have h0 : ((region (s + 32#64) (sz.toNat - 1) ⋆
          cell (t := i8) (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 0#8) ⋆ (Pstr ⋆ R)) m' := by
        dsimp only [Pstr]; framecalc using hm'
      have h1 : (region (s + 32#64) (strBs.length + 1) ⋆ (Pstr ⋆ R)) m' :=
        sep_mono (fun _ hx => by
          have h2 : (region (s + 32#64) (sz.toNat - 1) ⋆
              region (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 1) _ :=
            sep_mono_r (fun _ hc => ⟨Int.toBytes 1 (0#8 : BitVec 8).toInt,
              Int.toBytes_length 1 _, hc.symm⟩) hx
          rwa [region_merge_eq (by omega : (sz.toNat - 1) + 1 = strBs.length + 1) (by omega)] at h2)
          h0
      framecalc using h1
    refine hok s Pstr m' hs_ne hm_reg fun R2 m'' hm'' => ?_
    let eo : LkHeapObj :=
      { hdr := lkMkStringHdr, cap := allocCapN,
        pay := .string (strBs.length + 1) (strBs.length + 1) (univUtf8Len strBs) (strBs ++ [0]) }
    have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
      refine ⟨by decide, by omega, Nat.le_refl _, by simp, by omega, by omega⟩
    have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
    have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
      intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
    have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
      rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
    have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
      (liveMpz' := w.rm.liveMpzLimbs) w hrl0 hnd hrc0 hs_ne hs_sc hs_al rfl heo_wf heo_cs
      (fun _ _ _ _ _ h => by simp [eo] at h) hs_none (fun _ _ _ => rfl)
      (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
      (Or.inl ⟨rfl, rfl⟩) (by
        have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
          lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          eo.atPtr s ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R2) m'' := by
          dsimp only [Pstr] at hm''
          rw [hsz_nat, hsz, hcap, hul] at hm''
          dsimp only [eo, LkHeapObj.atPtr, LkObjPayload.atPtr]
          rw [List.length_append, List.length_singleton]; framecalc using hm''
        exact hm1)
    refine ⟨(H.insert s eo, raw),
      ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩,
      ⟨hs_ne, hs_ne, hs_sc, by omega, Or.inl ⟨eo, strBs.length + 1, strBs.length + 1,
        univUtf8Len strBs, lkHeapMap_insert_self _ _ _,
        by dsimp only [eo, lkMkStringHdr, lkTagString]; decide, rfl, rfl⟩⟩,
      lkDecodeInv_with_noMdGeom hG hres.2.2
        (v2NoMdHeap_insert_nonMpz hnm (by dsimp only [eo, lkMkStringHdr, lkTagString]; decide)
          fun _ _ _ _ _ h => by cases h)
        (by dsimp only [Pstr] at hm''; fperm hm'') (hG _ _ hGeom hGw)⟩

theorem lkV2NoMdInv_nat_from_u64 {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt n : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : lkNatFromU64ObjSpec (lkDecodeModelV2NoMdGeom G) (rt, n, ()) m Q X) :
    lkNatFromU64Spec (rt, n, ()) m Q X := by
  dsimp only [lkNatFromU64ObjSpec, lkDecodeModelV2NoMdGeom] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  dsimp only [lkNatFromU64Spec]
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have hne : lkBox n ≠ 0#64 := lkBox_ne_zero n
    have hsc : isTaggedScalar (lkBox n) = true := lkBox_isTaggedScalar n
    have hboxEq : lkBox n = lkBox (BitVec.ofNat 64 n.toNat) := by
      congr 1; exact BitVec.eq_of_toNat_eq (by simp)
    refine hok (lkBox n) (H, raw) m hne (DecodeModel.PreservesRoots.refl _ _)
      ⟨hne, Or.inl (Or.inl ⟨hsm, hboxEq⟩)⟩ ?_
    refine sep_iff.mpr ⟨m1, m2, hu, hd,
      ⟨⟨w, hGw, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqb : q = lkBox n
      · subst hqb; exact Or.inr (Or.inl hsc)
      · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq
    · have hns := (w.objWf q eo (Or.inl heo)).2.1
      have hqb : q ≠ lkBox n := fun heq => by rw [heq, hsc] at hns; cases hns
      have hb : bagAdd (bagSingle (lkBox n)) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  · rw [ite_eq_right hsm]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by
        have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
        dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, regs', hGeom, hm'⟩ |
      ⟨regs', lp, lcap, zcap, hGeom, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
       hlcap8, hzcap24, hlp_none, hp_none, hm'⟩
    · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
      rw [bagAdd_empty_left]
      let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hm1' : (w1.mem ⋆ R) m' := by
        dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
      exact lkV2NoMdGeomInv_pack w1 (hG _ _ hGeom hGw) hrl hnd hrc hm1' hnm
    · have hmh_live : ∃ F', (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
          F') m' := ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh
          (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      let eo : LkHeapObj := { hdr := lkMkMpzHdr, cap := zcap, pay := .mpz 1#32 1#32 lp [n] lcap }
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        exact ⟨by simp, by simp, by simp; omega, by omega⟩
      have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
        intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf heo_cs
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          exact ⟨by simp, by simp, fun _ => ⟨by simp, by simp⟩⟩)
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p, hlp_none,
          rfl⟩)
        (by
          have hm1 : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm1)
      have hnNe0 : n ≠ 0#64 := fun h => by
        subst h; exact hsm (by unfold lkMaxSmallNat; decide)
      refine hok p (H.insert p eo, raw) m' hp_ne
        ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, 1#32, 1#32, lp, [n], lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by simp, by simp, by simpa using hnNe0, by simp [limbsVal]⟩)⟩
        (lkDecodeInv_with_noMdGeom hG hres.2.2
          (v2NoMdHeap_insert_mpz hnm (by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide) rfl
            hlp_ne (by simp) (by simp) (by simpa using hnNe0)
            (by simp [lkMaxMpzLimbs])) (by fperm hm') (hG _ _ hGeom hGw))

private theorem limbsVal_lt_pow64' : ∀ ws : List (BitVec 64), limbsVal ws < 2 ^ (64 * ws.length)
  | [] => by simp [limbsVal]
  | x :: xs => by
    have ih := limbsVal_lt_pow64' xs
    simp only [limbsVal_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hx := x.isLt
    have hmul : 2 ^ 64 * limbsVal xs + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * xs.length) := by
      have := Nat.mul_le_mul_left (2 ^ 64) (show limbsVal xs + 1 ≤ 2 ^ (64 * xs.length) by omega)
      simpa [Nat.mul_add] using this
    omega

theorem lkV2NoMdInv_alloc_mpz_limbs {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt src nl : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkAllocMpzLimbsObjSpec (lkDecodeModelV2NoMdGeom G) (rt, src, nl,
      ()) m Q X) :
    lkAllocMpzLimbsSpec (rt, src, nl, ()) m Q X := by
  dsimp only [lkAllocMpzLimbsObjSpec, lkDecodeModelV2NoMdGeom] at hspec
  rcases hspec with ⟨ws, ⟨H, raw⟩, roots, R, hlen, hpos, hle, hm, hoom, hok⟩
  have hm0 : (lkV2NoMdGeomInv G rt (H, raw) roots ⋆ (array64 src ws ⋆ R)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm0
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have hnotGt : ¬ lkMaxMpzLimbs < nl.toNat := by unfold lkMaxMpzLimbs; omega
  dsimp only [lkAllocMpzLimbsSpec]; rw [ite_eq_right hnotGt]
  refine ⟨w.regs, w.live, w.rm, ws, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by omega,
    by
      have hcomb : (w.mem ⋆ (array64 src ws ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m' hres => ?_⟩
  have htake : ws.take nl.toNat = ws := by rw [← hlen, List.take_length]
  rw [htake, limbsVal_eq_univLimbsToNat] at hres
  dsimp only [LkNatOut] at hres
  by_cases hsm : univLimbsToNat (ws.map BitVec.toNat) ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at hres
    rcases hres with ⟨rfl, regs', hGeom, hm'⟩
    have hne := lkBox_ne_zero (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
    have hsc := lkBox_isTaggedScalar (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
    let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
      { w with regs := regs' }
    refine hok _ (H, raw) m' hne (DecodeModel.PreservesRoots.refl _ _)
      ⟨hne, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ ?_
    have hm1' : (w1.mem ⋆ (array64 src ws ⋆ R)) m' := by
      dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
    have hpackN := lkV2NoMdGeomInv_pack
      (roots := bagAdd (bagSingle (lkBox (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))))
        roots) w1 (hG _ _ hGeom hGw)
      (fun q hq => by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqb : q = lkBox (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
        · subst hqb; exact Or.inr (Or.inl hsc)
        · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq)
      hnd (fun q eo heo => by
        have hns := (w.objWf q eo (Or.inl heo)).2.1
        have hqb : q ≠ lkBox (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat))) :=
          fun heq => by rw [heq, hsc] at hns; cases hns
        have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64
            (univLimbsToNat (ws.map BitVec.toNat)))))
            roots q = roots q := by simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
        rw [hb]; exact hrc q eo heo) hm1' hnm
    framecalc using hpackN
  · rw [ite_eq_right hsm] at hres
    rcases hres with ⟨rfl, regs', hGeom, hm'⟩ |
      ⟨regs', lp, limbs, lcap, zcap, hGeom, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
       hlimLen, hlimPos, hlimTop, hlimVal, hlcapLe, hzcap24, hlp_none, hp_none, hm'⟩
    · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
      rw [bagAdd_empty_left]
      let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hm1' : (w1.mem ⋆ (array64 src ws ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
      have hpack := lkV2NoMdGeomInv_pack w1 (hG _ _ hGeom hGw) hrl hnd hrc hm1' hnm
      framecalc using hpack
    · have hlimBound : limbs.length ≤ ws.length := by
        have h1 : limbsVal limbs = limbsVal ws := by rw [hlimVal, limbsVal_eq_univLimbsToNat]
        have hltPow : limbsVal ws < 2 ^ (64 * ws.length) := limbsVal_lt_pow64' ws
        have hgePow : 2 ^ (64 * (limbs.length - 1)) ≤ limbsVal limbs := by
          have aux : ∀ (ls : List (BitVec 64)), 0 < ls.length → ls[ls.length - 1]! ≠ 0#64 →
              2 ^ (64 * (ls.length - 1)) ≤ limbsVal ls := by
            intro ls; induction ls with
            | nil => intro h; cases h
            | cons x xs ih =>
              cases xs with
              | nil =>
                intro _ htop
                simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.pow_zero,
                  limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                have hx : x.toNat ≠ 0 := fun h0 => htop (by simpa using BitVec.eq_of_toNat_eq h0)
                omega
              | cons y ys =>
                intro _ htop
                have h2 := ih (by simp) (by simpa using htop)
                simp only [List.length_cons, Nat.add_sub_cancel, limbsVal_cons] at h2 ⊢
                rw [show 64 * (ys.length + 1) = 64 + 64 * ys.length by omega, Nat.pow_add]
                have := Nat.mul_le_mul_left (2 ^ 64) h2; omega
          exact aux limbs hlimPos hlimTop
        rw [h1] at hgePow
        by_cases hle' : limbs.length ≤ ws.length
        · exact hle'
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            (show 64 * ws.length ≤ 64 * (limbs.length - 1) by omega)
          omega
      have hlimLtMax : limbs.length < lkMaxMpzLimbs := by unfold lkMaxMpzLimbs; omega
      have hlimLt31 : limbs.length < 2 ^ 31 := by omega
      have hmh_live : ∃ F', (MultiHeapInv rt regs'
          (AllocMap.insert (AllocMap.insert w.live lp lcap) p zcap) ⋆ F') m' :=
        ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh
          (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      let eo : LkHeapObj :=
        { hdr := lkMkMpzHdr, cap := zcap,
          pay := .mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap }
      have hszToInt : (BitVec.ofNat 32 limbs.length).toInt.natAbs = limbs.length := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (by omega)]; exact Int.natAbs_natCast _
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        refine ⟨hszToInt, ?_, hlcapLe, by omega⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
      have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
        intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf heo_cs
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          refine ⟨hlimLt31, ?_, fun _ => ⟨?_, hlimPos⟩⟩
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlimLt31
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p, hlp_none,
          rfl⟩)
        (by
          have hm1 : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            (array64 src ws ⋆ R)) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm1)
      have hpackN := lkDecodeInv_with_noMdGeom hG hres.2.2
        (v2NoMdHeap_insert_mpz hnm (by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide) rfl
          hlp_ne (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hlimPos hlimTop
          hlimLtMax) (by fperm hm') (hG _ _ hGeom hGw)
      refine hok p (H.insert p eo, raw) m' hp_ne
        ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, BitVec.ofNat 32 limbs.length,
          BitVec.ofNat 32 limbs.length, lp, limbs, lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          hlimPos, hlimTop, hlimVal⟩)⟩
        (by framecalc using hpackN)

theorem lkV2NoMdInv_rh_regular {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2)
    {rt : BitVec 64} {hh : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkRhRegularObjSpec (lkDecodeModelV2NoMdGeom G) (rt, hh, ()) m Q X) :
    lkRhMkRegularSpec (rt, hh, ()) m Q X := by
  dsimp only [lkRhRegularObjSpec, lkDecodeModelV2NoMdGeom] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  dsimp only [lkRhMkRegularSpec]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, hGeom, hp_ne, hp_al, hp_sc, h16, _, hp_none, hm'⟩
  · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact lkV2NoMdGeomInv_pack w hGw hrl hnd hrc hm1' hnm
  · have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
      intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
    have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
      rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
    have hscLen : (scalarToBytes i32 hh).length = 4 := scalarToBytes_length i32 hh
    have hcellEq : cell (t := i32) (p + 8#64) hh = bytes (p + 8#64) (scalarToBytes i32 hh) := rfl
    have hres := lkV2NoMdInv_alloc_ctor hG (consumed := []) (objs := []) (sc :=
      scalarToBytes i32 hh)
      (tag := 2) (cap :=
        cap) w (hG _ _ hGeom hGw) hnm (by decide) hrl0 hnd hrc0 (by decide) (by decide)
      (by rw [hscLen]; decide) hp_ne hp_sc hp_al (by rw [List.length_nil, hscLen]; exact h16)
      hp_none (fun _ _ _ => rfl) (fun _ hc => by cases hc)
      (by
        have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
          lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 ([] : List (BitVec 64)).length
            (scalarToBytes i32 hh).length) ⋆
          array64 (p + 8#64) [] ⋆
          bytes (p + BitVec.ofNat 64 (8 + ([] : List (BitVec 64)).length * 8))
            (scalarToBytes i32 hh) ⋆
          region (p + BitVec.ofNat 64 (8 + ([] : List (BitVec 64)).length * 8 +
              (scalarToBytes i32 hh).length))
            (cap - (8 + ([] : List (BitVec 64)).length * 8 + (scalarToBytes i32 hh).length)) ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
          simp only [List.length_nil, hscLen, Nat.zero_mul, Nat.add_zero, array64,
            show (8 : Nat) + 4 = 12 by decide]
          rw [← hcellEq]; framecalc using hm'
        exact hm1)
    let eoRh : LkHeapObj :=
      { hdr := lkMkCtorHdr 2 ([] : List (BitVec 64)).length (scalarToBytes i32 hh).length
      , cap := cap, pay := .ctor [] (scalarToBytes i32 hh) }
    exact hok p (H.insert p eoRh, raw) m' hp_ne
      ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
      ⟨hp_ne, hres.2.2.1⟩ hres.2.2.2

theorem lkV2NoMdInv_induct_val_finish_live {G : List RegionEntry → Prop}
    {rt o nn : BitVec 64} {fl : BitVec 32}
    {H : LkHeapMap} {raw : RawMap} {rest : Bag} {cv : LkConstantVal} {np nidx nnM : Nat}
    {all ctors : List LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hoNe : o ≠ 0#64)
    (hpart : LkInductValPartialLive H o cv np nidx all ctors)
    (hnn : lkDecodeDenNz (H, raw) nn (.nat nnM))
    (hm : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest)) ⋆ R) m)
    (hk : ∀ (H' : LkHeapMap) (m' : Mem 64),
      (lkDecodeModelV2NoMdGeom G).PreservesRoots (H, raw) (H', raw) rest →
      let f := fl.toNat
      let iv : LkInductiveVal :=
        { toConstantVal := cv, numParams := np, numIndices := nidx, all := all, ctors := ctors
        , numNested := nnM
        , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
        , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
        , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
        , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
      lkDecodeDenNz (H', raw) o (.inductVal iv) →
      (lkV2NoMdGeomInv G rt (H', raw) (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m') :
    lkInductValFinishSpec (rt, o, nn, fl, ()) m Q X := by
  rcases hpart with ⟨eo, cvp, npp, nip, ap, ctp, _, hns, hHo, hrc1, htag, hoth, hpay,
    hcv, hnp, hni, hall, hcts⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  have hwf_o := w.objWf o eo (Or.inl hHo)
  have ⟨hrest_o, hnn_ne_o, hir_o⟩ :
      rest o = 0 ∧ nn ≠ o ∧ internalRefsAux H o w.addrs = 0 := by
    rcases hrc o eo hHo with hst | ⟨heq, _, _⟩
    · rw [hrc1] at hst; cases hst
    · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq
      refine ⟨by omega, fun h => by subst h; simp at heq; omega, by omega⟩
  have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
  have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  dsimp only [LkDecodeZoneData.mem] at hcomb
  rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
  rw [hpay] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
  have ha6 : array64 (o + 8#64) [cvp, npp, nip, ap, ctp, 1#64] =
      (cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
       cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆ cell64 (o + 48#64) 1#64) := by
    simp only [array64, sep_emp,
      show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
      show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
      show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
      show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
      show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hb7 : bytes (o + 56#64) [0, 0, 0, 0, 0, 0, 0] =
      (cell (t := i8) (o + 56#64) 0#8 ⋆ cell (t := i8) (o + 57#64) 0#8 ⋆
       cell (t := i8) (o + 58#64) 0#8 ⋆ cell (t := i8) (o + 59#64) 0#8 ⋆
       cell (t := i8) (o + 60#64) 0#8 ⋆ cell (t := i8) (o + 61#64) 0#8 ⋆
       cell (t := i8) (o + 62#64) 0#8) := by
    have h := array_i8_eq_bytes (o + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] (by decide)
    change array (t := i8) (o + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] =
      bytes (o + 56#64) [0, 0, 0, 0, 0, 0, 0] at h
    rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
      show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
      show o + 57#64 + 1#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
      show o + 58#64 + 1#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
      show o + 59#64 + 1#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
      show o + 60#64 + 1#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
      show o + 61#64 + 1#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  simp only [List.length_cons, List.length_nil] at hcomb
  rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, hb7] at hcomb
  dsimp only [lkInductValFinishSpec]; rw [ite_eq_right hoNe]
  let Frest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆
    cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
    cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆
    region (o + BitVec.ofNat 64 (8 + 6 * 8 + 7)) (eo.cap - (8 + 6 * 8 + 7)) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R
  refine ⟨1#64, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, Frest,
    by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
  let bfl (k : Nat) : UInt8 := if (fl.toNat &&& (2 ^ k)) != 0 then 1 else 0
  have hbEq : ∀ k : Nat, k ≤ 6 →
      UInt8.ofBitVec (((fl >>> BitVec.ofNat 32 k) &&& 1#32).setWidth 8) = bfl k := by
    intro k hk
    have hpow : (fl.toNat &&& 2 ^ k) = if fl.toNat / 2 ^ k % 2 = 1 then 2 ^ k else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik; rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hm : fl.toNat / 2 ^ i % 2 = 1 <;> simp [hm]
      · have hne : k ≠ i := Ne.symm hik
        by_cases hm : fl.toNat / 2 ^ k % 2 = 1 <;> simp [hm, hne]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    dsimp only [bfl]
    rw [UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hpow]
    have hmod2 : fl.toNat / 2 ^ k % 2 = 0 ∨ fl.toNat / 2 ^ k % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1, bne_iff_ne]
  let sc' : List UInt8 := [bfl 0, bfl 1, bfl 2, bfl 3, bfl 4, bfl 5, bfl 6]
  let eo' : LkHeapObj := { eo with pay := .ctor [cvp, npp, nip, ap, ctp, nn] sc' }
  let H' : LkHeapMap := H.insert o eo'
  have hnm' : V2NoMdHeap H' :=
    v2NoMdHeap_insert_nonMpz hnm (by dsimp only [eo']; rw [htag]; decide)
      fun _ _ _ _ _ h => by cases h
  have heo'_wf : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_o.2.2.2.2.2.1; rw [hpay] at h0; simpa [eo', sc', LkObjPayload.Wf] using h0
  have heo'_cs : LkObjCsSzWf eo' := fun objs' sc0 hp => by
    dsimp only [eo'] at hp; injection hp with h1 h2; subst h1; subst h2
    have h0 := hwf_o.2.2.2.2.2.2.1 _ _ hpay; simpa [sc'] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqo : q = o
        · subst hqo; simp [H', lkHeapMap_insert_self, ho_mem]
        · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hqo : q ≠ o := fun heq => by subst heq; rw [hHo] at h1; cases h1
        refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
          fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · dsimp only [H'] at hH
          by_cases hro' : r = o
          · subst hro'; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            simp [eo', LkObjPayload.mpzBuf?] at hmb
          · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1, hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, heo'_wf,
              heo'_cs, fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
        · exact w.objWf q obj (Or.inr h2),
      mpzWf := fun q obj ma ms md ls lc hqo hpay' => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            simp [eo'] at hpay'
          · rw [lkHeapMap_insert_ne _ hqo'] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay'
        · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay',
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hro : r = o
            · subst hro; rw [hHo, Option.some.injEq] at h1; subst h1
              rw [hpay] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨r, obj, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · dsimp only [H'] at h1
            by_cases hro : r = o
            · subst hro; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              simp [eo', LkObjPayload.mpzBuf?] at hmb
            · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
  have hS_closed : HeapClosed H (fun q => q ≠ o) := by
    intro q r hqo hstep heq; subst heq
    rcases hstep with ⟨_, objs, _, ⟨_, _, ⟨oq, hoq, _, _, hpq⟩ | ⟨_, hp, _⟩⟩, hro⟩ |
        ⟨elems, ⟨_, _, ⟨oq, _, hoq, _, hpq⟩ | ⟨_, _, _, hp, _⟩⟩, hro⟩
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
  have hleOn : LkHeapLeOn (fun q => q ≠ o) H H' := lkHeapLeOn_of_insert_outside (fun h => h rfl)
  have hrl' : ∀ q, 0 < bagAdd (bagSingle o) rest q → LkDecodeLiveAt H' q := by
    intro q hq; dsimp only [bagAdd, bagSingle] at hq
    by_cases hqo : q = o
    · subst hqo; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
    · rw [ite_eq_right hqo, Nat.zero_add] at hq
      rcases hrl q (bagAdd_pos_right (bagAdd_pos_right hq)) with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oq, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact hoq⟩)
  have hnoD' : LkDecodeNoDangling H' := by
    intro q obj hq c hc
    have h0 : LkDecodeLiveAt H c := by
      dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        simp only [eo', LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact lkDecodeDen_liveAt hnn.2
      · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
    rcases h0 with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hco : c = o
      · subst c; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oc, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hco]; exact hoc⟩)
  have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) rest) := by
    intro q obj hq
    have hir_er : internalRefsAux H' q (w.addrs.erase o) = internalRefsAux H q (w.addrs.erase o) :=
      internalRefsAux_congr fun r hr => lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hr) eo'
    have hspH := internalRefsAux_split_mem (H := H) (p := q) w.nd ho_mem hHo
    have hspH' := internalRefsAux_split_mem (H := H') (p := q) w.nd ho_mem
      (lkHeapMap_insert_self _ _ _)
    dsimp only [H'] at hq
    by_cases hqo : q = o
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      right
      have hcnt0 : countPtr o eo.pay.children = 0 := by omega
      have her0 : internalRefsAux H o (w.addrs.erase o) = 0 := by omega
      have hcnt' : countPtr o eo'.pay.children = 0 := by
        rw [hpay] at hcnt0; simp only [LkObjPayload.children, countPtr] at hcnt0
        simp only [eo', LkObjPayload.children, countPtr, ite_eq_right hnn_ne_o]; omega
      rw [hspH', hir_er, her0, hcnt']
      simp only [eo', hrc1, bagAdd, bagSingle, ite_true, hrest_o]; decide
    · rw [lkHeapMap_insert_ne _ hqo] at hq
      have hwf_q := w.objWf q obj (Or.inl hq)
      have h1ne : (1#64 : BitVec 64) ≠ q := fun heq => by
        rw [← heq] at hwf_q; exact Bool.noConfusion hwf_q.2.1
      have hdiff : countPtr q eo'.pay.children =
          (if nn = q then 1 else 0) + countPtr q eo.pay.children := by
        rw [hpay]; simp only [eo', LkObjPayload.children, countPtr, ite_eq_right h1ne]; omega
      have hsum : bagAdd (bagSingle o) rest q + internalRefsAux H' q w.addrs =
          bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest) q + internalRefsAux H q w.addrs := by
        rw [hspH', hspH, hir_er, hdiff]
        simp only [bagAdd, bagSingle, ite_eq_right hqo, Nat.zero_add]
        by_cases hqn : q = nn
        · subst hqn; simp; omega
        · simp [hqn, Ne.symm hqn]
      rw [hsum]; exact hrc q obj hq
  have hPres : lkDecodeModelV2NoMd.PreservesRoots (H, raw) (H', raw) rest :=
    ⟨fun q v hq hd =>
      lkDecodeDenNz_mono_on (st := (H, raw)) (st' := (H', raw)) hleOn hS_closed
        (fun heq => by rw [heq] at hq; omega) hd,
     fun _ _ _ h => h⟩
  have hcv' : cv.Realizes H' LkPersistMap.empty cvp :=
    liveCValIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children]); omega) hcv
  have hnp' : LiveNatIn H' npp np :=
    liveNatIn_mono_on hleOn (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children]); omega) hnp
  have hni' : LiveNatIn H' nip nidx :=
    liveNatIn_mono_on hleOn (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children]); omega) hni
  have hall' : LiveLpsIn H' ap all :=
    liveLpsIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children]); omega) hall
  have hcts' : LiveLpsIn H' ctp ctors :=
    liveLpsIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children]); omega) hcts
  have hnn' : LiveNatIn H' nn nnM := liveNatIn_mono_on hleOn hnn_ne_o hnn.2
  have hct' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, npp, nip, ap, ctp, nn] sc' :=
    ⟨hoNe, hns, Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, by simp [eo', htag],
      by simp [eo', hoth], rfl⟩⟩
  have hm1' : (w'.mem ⋆ R) m' := by
    dsimp only [LkDecodeZoneData.mem, w']; rw [hsplit', ← hcongr]
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
    have ha6' : array64 (o + 8#64) [cvp, npp, nip, ap, ctp, nn] =
        (cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
         cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆ cell64 (o + 48#64) nn) := by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hb7' : bytes (o + 56#64) [bfl 0, bfl 1, bfl 2, bfl 3, bfl 4, bfl 5, bfl 6] =
        (cell (t := i8) (o + 56#64) ((fl &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 57#64) (((fl >>> 1#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 58#64) (((fl >>> 2#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 59#64) (((fl >>> 3#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 60#64) (((fl >>> 4#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 61#64) (((fl >>> 5#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 62#64) (((fl >>> 6#32) &&& 1#32).setWidth 8)) := by
      have h := array_i8_eq_bytes (o + 56#64)
        [ ((fl >>> 0#32) &&& 1#32).setWidth 8, ((fl >>> 1#32) &&& 1#32).setWidth 8
        , ((fl >>> 2#32) &&& 1#32).setWidth 8, ((fl >>> 3#32) &&& 1#32).setWidth 8
        , ((fl >>> 4#32) &&& 1#32).setWidth 8, ((fl >>> 5#32) &&& 1#32).setWidth 8
        , ((fl >>> 6#32) &&& 1#32).setWidth 8 ] (by simp)
      simp only [List.map_cons, List.map_nil, hbEq 0 (by decide), hbEq 1 (by decide),
        hbEq 2 (by decide), hbEq 3 (by decide), hbEq 4 (by decide), hbEq 5 (by decide),
        hbEq 6 (by decide)] at h
      rw [← h, show (fl >>> 0#32) = fl by apply BitVec.eq_of_toNat_eq; simp]
      simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
        show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
        show o + 57#64 + 1#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
        show o + 58#64 + 1#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
        show o + 59#64 + 1#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
        show o + 60#64 + 1#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
        show o + 61#64 + 1#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    simp only [List.length_cons, List.length_nil, sc']
    rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6', hb7']
    dsimp only [Frest] at hm'; framecalc using hm'
  exact hk H' m' hPres ⟨hoNe, rfl, cvp, npp, nip, ap, ctp, nn, hct', hcv', hnp', hni', hall',
    hcts', hnn'⟩
    (lkV2NoMdGeomInv_pack w' hGw hrl' hnoD' hrc' hm1' hnm')

theorem lkV2NoMdInv_ctor_val_set_unsafe_live {G : List RegionEntry → Prop}
    {rt o : BitVec 64} {iu : BitVec 32}
    {H : LkHeapMap} {raw : RawMap} {rest : Bag} {cv : LkConstantVal} {ind : LkName}
    {cidx np nf : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hoNe : o ≠ 0#64)
    (hpart : LkCtorValPartialLive H o cv ind cidx np nf)
    (hm : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle o) rest) ⋆ R) m)
    (hk : ∀ (H' : LkHeapMap) (m' : Mem 64),
      (lkDecodeModelV2NoMdGeom G).PreservesRoots (H, raw) (H', raw) rest →
      lkDecodeDenNz (H', raw) o (.ctorVal ⟨cv, ind, cidx, np, nf, iu ≠ 0#32⟩) →
      (lkV2NoMdGeomInv G rt (H', raw) (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m') :
    lkCtorValSetUnsafeSpec (o, iu, ()) m Q X := by
  rcases hpart with ⟨eo, cvp, indp, cidxp, npp, nfp, _, hns, hHo, hrc1, htag, hoth, hpay,
    hcv, hind, hcidx, hnp, hnf⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  have hwf_o := w.objWf o eo (Or.inl hHo)
  have ⟨hrest_o, hir_o⟩ : rest o = 0 ∧ internalRefsAux H o w.addrs = 0 := by
    rcases hrc o eo hHo with hst | ⟨heq, _, _⟩
    · rw [hrc1] at hst; cases hst
    · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
  have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
  have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  dsimp only [LkDecodeZoneData.mem] at hcomb
  rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
  rw [hpay] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
  simp only [List.length_cons, List.length_nil] at hcomb
  rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide,
    univ_bytes_singleton_eq_cell (o + 48#64) 0] at hcomb
  dsimp only [lkCtorValSetUnsafeSpec]; rw [ite_eq_right hoNe]
  let Frest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ array64 (o + 8#64) [cvp, indp, cidxp, npp, nfp] ⋆
    region (o + BitVec.ofNat 64 (8 + 5 * 8 + 1)) (eo.cap - (8 + 5 * 8 + 1)) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R
  refine ⟨0#8, Frest, by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
  let biu : UInt8 := if decide (iu ≠ 0#32) then 1 else 0
  let eo' : LkHeapObj := { eo with pay := .ctor [cvp, indp, cidxp, npp, nfp] [biu] }
  let H' : LkHeapMap := H.insert o eo'
  have hnm' : V2NoMdHeap H' :=
    v2NoMdHeap_insert_nonMpz hnm (by dsimp only [eo']; rw [htag]; decide)
      fun _ _ _ _ _ h => by cases h
  have hchSame : eo'.pay.children = eo.pay.children := by rw [hpay]; rfl
  have heo'_wf : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_o.2.2.2.2.2.1; rw [hpay] at h0; simpa [eo', LkObjPayload.Wf] using h0
  have heo'_cs : LkObjCsSzWf eo' := fun objs' sc0 hp => by
    dsimp only [eo'] at hp; injection hp with h1 h2; subst h1; subst h2
    have h0 := hwf_o.2.2.2.2.2.2.1 _ _ hpay; simpa using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqo : q = o
        · subst hqo; simp [H', lkHeapMap_insert_self, ho_mem]
        · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hqo : q ≠ o := fun heq => by subst heq; rw [hHo] at h1; cases h1
        refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
          fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · dsimp only [H'] at hH
          by_cases hro' : r = o
          · subst hro'; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            simp [eo', LkObjPayload.mpzBuf?] at hmb
          · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1, hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, heo'_wf,
              heo'_cs, fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
        · exact w.objWf q obj (Or.inr h2),
      mpzWf := fun q obj ma ms md ls lc hqo hpay' => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            simp [eo'] at hpay'
          · rw [lkHeapMap_insert_ne _ hqo'] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay'
        · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay',
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hro : r = o
            · subst hro; rw [hHo, Option.some.injEq] at h1; subst h1
              rw [hpay] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨r, obj, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · dsimp only [H'] at h1
            by_cases hro : r = o
            · subst hro; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              simp [eo', LkObjPayload.mpzBuf?] at hmb
            · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
  have hS_closed : HeapClosed H (fun q => q ≠ o) := by
    intro q r hqo hstep heq; subst heq
    rcases hstep with ⟨_, objs, _, ⟨_, _, ⟨oq, hoq, _, _, hpq⟩ | ⟨_, hp, _⟩⟩, hro⟩ |
        ⟨elems, ⟨_, _, ⟨oq, _, hoq, _, hpq⟩ | ⟨_, _, _, hp, _⟩⟩, hro⟩
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
  have hleOn : LkHeapLeOn (fun q => q ≠ o) H H' := lkHeapLeOn_of_insert_outside (fun h => h rfl)
  have hchEq : ∀ q, internalRefsAux H' q w.addrs = internalRefsAux H q w.addrs := fun q =>
    internalRefsAux_congr_children fun r _ => by
      dsimp only [H']
      by_cases hro : r = o
      · subst r; rw [lkHeapMap_insert_self, hHo]; exact congrArg some hchSame
      · rw [lkHeapMap_insert_ne _ hro]
  have hrl' : ∀ q, 0 < bagAdd (bagSingle o) rest q → LkDecodeLiveAt H' q := by
    intro q hq
    rcases hrl q hq with rfl | hsc | ⟨oq, hoq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hqo : q = o
      · subst q; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oq, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact hoq⟩)
  have hnoD' : LkDecodeNoDangling H' := by
    intro q obj hq c hc
    have h0 : LkDecodeLiveAt H c := by
      dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnd o eo hHo c (hchSame ▸ hc)
      · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
    rcases h0 with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hco : c = o
      · subst c; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oc, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hco]; exact hoc⟩)
  have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) rest) := by
    intro q obj hq; rw [hchEq q]; dsimp only [H'] at hq
    by_cases hqo : q = o
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq; exact hrc o eo hHo
    · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hrc q obj hq
  have hPres : lkDecodeModelV2NoMd.PreservesRoots (H, raw) (H', raw) rest :=
    ⟨fun q v hq hd =>
      lkDecodeDenNz_mono_on (st := (H, raw)) (st' := (H', raw)) hleOn hS_closed
        (fun heq => by subst heq; omega) hd,
     fun _ _ _ h => h⟩
  have hch_ne : ∀ c ∈ [cvp, indp, cidxp, npp, nfp], c ≠ o := fun c hc heq => by
    subst heq; have := internalRefsAux_pos_of_child ho_mem hHo (by rw [hpay]; exact hc); omega
  have hct' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, indp, cidxp, npp, nfp] [biu] :=
    ⟨hoNe, hns, Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, by simp [eo', htag],
      by simp [eo', hoth], rfl⟩⟩
  have hbiuCell : cell (t := i8) (o + 48#64) (if iu ≠ 0#32 then 1#8 else 0#8) =
      bytes (o + 48#64) [biu] := by
    rw [univ_bytes_singleton_eq_cell]; congr 1; by_cases h : iu ≠ 0#32 <;> simp [biu, h]
  have hm1' : (w'.mem ⋆ R) m' := by
    dsimp only [LkDecodeZoneData.mem, w']; rw [hsplit', ← hcongr]
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
    simp only [List.length_cons, List.length_nil]
    rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide, ← hbiuCell]
    dsimp only [Frest] at hm'; framecalc using hm'
  exact hk H' m' hPres ⟨hoNe, cvp, indp, cidxp, npp, nfp, hct',
    liveCValIn_mono_on hleOn hS_closed (hch_ne _ (by simp)) hcv,
    liveNameIn_mono_on hleOn hS_closed (hch_ne _ (by simp)) hind,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hcidx,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hnp,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hnf⟩
    (lkV2NoMdGeomInv_pack w' hGw hrl' hnoD' hrc' hm1' hnm')

end

#assert_std3 V2NoMdHeap
#assert_std3 lkV2NoMdGeomInv
#assert_std3 lkDecodeModelV2NoMdGeom
#assert_std3 lkV2NoMdGeomInv_true_eq
#assert_std3 multiHeapInv_sameRegionsGeom_of_mem
#assert_std3 lkV2NoMdGeomInv_to_decodeInv
#assert_std3 lkDecodeInv_with_noMdGeom
#assert_std3 lkV2NoMdGeomInv_pack
#assert_std3 lkV2NoMdInv_to_decodeInv
#assert_std3 lkDecodeInv_with_noMd
#assert_std3 v2NoMdHeap_empty
#assert_std3 v2NoMdHeap_insert_nonMpz
#assert_std3 v2NoMdHeap_insert_mpz
#assert_std3 v2NoMdHeap_erase
#assert_std3 v2NoMdHeap_rcUpdate
#assert_std3 v2NoMdHeap_decSharedAt
#assert_std3 v2NoMdHeap_incAtN
#assert_std3 v2NoMdHeap_insert_from
#assert_std3 lkV2NoMdInv_mheap_malloc
#assert_std3 lkV2NoMdInv_mheap_free
#assert_std3 lkV2NoMdInv_inc
#assert_std3 lkV2NoMdInv_alloc_ctor
#assert_std3 lkV2NoMdInv_alloc_string
#assert_std3 lkV2NoMdInv_nat_from_u64
#assert_std3 lkV2NoMdInv_alloc_mpz_limbs
#assert_std3 lkV2NoMdInv_rh_regular
#assert_std3 lkV2NoMdInv_induct_val_finish_live
#assert_std3 lkV2NoMdInv_ctor_val_set_unsafe_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps
