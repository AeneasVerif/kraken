/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Good-MPZ Partition & Safe-Miss RO Specs (`SingleFile/UnivV2AccelTcPlugRo`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) read-only bridge over arbitrary
MR 128 `LkAlgHeapInvLe` heaps:

1. **`lkHeapGoodMpz` & `plug_twoZoneExt_split_goodMpz`:**
   Partitions any MR 128 heap `H` into `lkHeapGoodMpz H` (`mpAlloc.toNat < 2 ^ 31`, directly
   satisfying `LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk`!) plus `LkBadMpzRo H mObjBad`
   (`2 ^ 31 ≤ mpAlloc.toNat`, satisfying `mpAlloc.slt mpSize = true`!).
2. **`LkMpzAllocClosedOn` & `Live*In` Transfer to `lkHeapGoodMpz H`:**
   Monotonicity-preserving `S_ok` closure ensuring fixed pins/env objects stay in `lkHeapGoodMpz H`
   under arbitrary `LkHeapLeOn` extensions.
3. **`plug_liveName_to_upNameAt`:**
   Direct `LiveNameIn H p nm → UpNameAt m p nm` over `LkAlgHeapInvLe` with ZERO `mpAlloc` bound.
4. **Compiled C0 Safe-Miss RO Specs (`lkRoNatToU64SafeSpec`, `lkRoSizedBytesLenSafeSpec`,
   `lkRoSizedBytesCopySafeSpec`):**
   Extends `Accel.Hook.Spec` with the real C0 `lk_ro_mpz_valid` `mpAlloc.slt mpSize = true`
   safe-miss (`0#32`) branch, proved directly against the compiled C0 bodies!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsNameLevelCtors
open Env.Spec Env.ProofsUpstreamBase Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.ProofsBase Accel.Hook.Proofs
open TypeChecker.EngineWpState (SpecMono)
open UnivHeapDen hiding LkHeapDen
open UnivModeVTotalSafeRo
open UnivTcWhnfDeepWpBase (LkHeapMpzWf)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugRo leaked arch imports: {arch.toList}"


/-! ## 1. `lkHeapGoodMpz` Partition & `plug_twoZoneExt_split_goodMpz` -/

public section

/-- Predicate selecting all non-`.mpz` objects and all `.mpz` objects with `mpAlloc.toNat < 2 ^ 31`.
-/
@[expose] def lkObjGoodMpz (o : LkHeapObj) : Bool :=
  match o.pay with
  | .mpz mpA _ _ _ _ => decide (mpA.toNat < 2 ^ 31)
  | _ => true

/-- Filtered subheap keeping every non-`.mpz` object and every `.mpz` with `mpAlloc.toNat < 2 ^ 31`
so `LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` holds unconditionally over ANY MR 128 heap `H`. -/
@[expose] def lkHeapGoodMpz (H : LkHeapMap) : LkHeapMap :=
  fun p => match H p with
    | none => none
    | some o => if lkObjGoodMpz o then some o else none

/-- Read-only spatial witness for all `.mpz` objects in `H` whose `mpAlloc.toNat ≥ 2 ^ 31`:
each exposes `lkMpzCell` with `hdrTag = 250#32`, `mpAlloc.slt mpSize = true`, plus `UpNatAt`
fields (`mpSize`, `mpD`, `array64 mpD limbs`). -/
@[expose] def LkBadMpzRo (H : LkHeapMap) (mBad : Mem 64) : Prop :=
  ∀ p o mpA mpS mpD limbs lcap,
    H p = some o → o.pay = .mpz mpA mpS mpD limbs lcap → 2 ^ 31 ≤ mpA.toNat →
    p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag o.hdr.toWord = 250#32 ∧ mpA.slt mpS = true ∧
    (∃ Rbad, (lkMpzCell p o.hdr.toWord mpA mpS mpD ⋆ Rbad) mBad) ∧
    (∃ Rarr, (cell (t := i32) (p + 12#64) mpS ⋆ cell64 (p + 16#64) mpD ⋆
              array64 mpD limbs ⋆ Rarr) mBad)

/-- Monotonicity-preserving `mpAlloc < 2 ^ 31` closure over a root set `S_root` inside `H`:
every heap object reachable from `S_root` lies in a child-closed set `S_ok ⊆ HeapReach H S_root`
whose `.mpz` nodes satisfy `mpAlloc.toNat < 2 ^ 31`. -/
@[expose] def LkMpzAllocClosedOn (H : LkHeapMap) (S_root : BitVec 64 → Prop) : Prop :=
  ∃ S_ok : BitVec 64 → Prop,
    (∀ p, S_ok p → HeapReach H S_root p) ∧
    (∀ p, S_ok p → ∃ o, H p = some o ∧
      (∀ a s d ls lc, o.pay = .mpz a s d ls lc → a.toNat < 2 ^ 31) ∧
      ∀ q, TwoZoneEdge H LkPersistMap.empty p q →
        q = 0#64 ∨ isTaggedScalar q = true ∨ S_ok q) ∧
    (∀ q, S_root q → q = 0#64 ∨ isTaggedScalar q = true ∨ S_ok q)

private theorem ro_twoZoneEdge_children {H : LkHeapMap} {p q : BitVec 64}
    (hedge : TwoZoneEdge H LkPersistMap.empty p q) :
    ∃ o, H p = some o ∧ q ∈ o.pay.children := by
  rcases hedge with ⟨tag, objs, sc, ⟨_, _, ⟨o, hHo, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
    ⟨elems, ⟨_, _, ⟨o, ac, hHo, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
  · exact ⟨o, hHo, by rw [hpy]; exact hq⟩
  · cases hP
  · exact ⟨o, hHo, by rw [hpy]; exact hq⟩
  · cases hP

private theorem ro_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o0, hHo, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hp0, hns, ⟨o0, ac, hHo, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
    · obtain ⟨o1, hH1, hpy1, htg1, hoth1, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o1, hH1, htg1 ▸ htg, hoth1 ▸ hoth, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP
    · obtain ⟨o1, hH1, hpy1, htg1, _, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hp0, hns, Or.inl ⟨o1, ac, hH1, htg1 ▸ htg, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP

/-- Unconditional monotonicity of `LkMpzAllocClosedOn` under ANY `LkHeapLeOn` on
`HeapReach H0 S_root` (ZERO `LkHeapWf H1` required!). -/
theorem lkMpzAllocClosedOn_mono {H0 H1 : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S_root) H0 H1)
    (hcl : LkMpzAllocClosedOn H0 S_root) : LkMpzAllocClosedOn H1 S_root := by
  obtain ⟨S_ok, hSub, hClosed, hRoots⟩ := hcl
  refine ⟨S_ok, fun p hp => ro_heapReach_mono_on hle (hSub p hp), fun p hp => ?_, hRoots⟩
  obtain ⟨o0, hH0, hMpz, hEdge⟩ := hClosed p hp
  obtain ⟨o1, hH1, hpay, htg, hoth, _⟩ := hle p o0 (hSub p hp) hH0
  refine ⟨o1, hH1, fun a s d ls lc hp1 => hMpz a s d ls lc (hpay.symm.trans hp1), fun q hq => ?_⟩
  apply hEdge q
  rcases hq with ⟨t, objs, sc, ⟨hp0, hns, ⟨o', hH1', ht', ho', hp'⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
    ⟨es, ⟨hp0, hns, ⟨o', ac, hH1', ht', hp'⟩ | ⟨_, _, _, hP, _⟩⟩, hmem⟩
  · rw [hH1] at hH1'; cases hH1'
    exact Or.inl ⟨t, objs, sc,
      ⟨hp0, hns, Or.inl ⟨o0, hH0, htg ▸ ht', hoth ▸ ho', hpay.symm.trans hp'⟩⟩, hmem⟩
  · cases hP
  · rw [hH1] at hH1'; cases hH1'
    exact Or.inr ⟨es, ⟨hp0, hns, Or.inl ⟨o0, ac, hH0, htg ▸ ht', hpay.symm.trans hp'⟩⟩, hmem⟩
  · cases hP

/-- Every object in `S_ok` of `LkMpzAllocClosedOn H S_root` survives in `lkHeapGoodMpz H`,
yielding `LkHeapLeOn S_ok H (lkHeapGoodMpz H)` and `HeapClosed H S_ok`! -/
theorem lkMpzAllocClosedOn_to_goodMpz_leOn {H : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hcl : LkMpzAllocClosedOn H S_root) :
    ∃ S_ok : BitVec 64 → Prop,
      (∀ q, S_root q → q = 0#64 ∨ isTaggedScalar q = true ∨ S_ok q) ∧
      LkHeapLeOn S_ok H (lkHeapGoodMpz H) ∧
      (∀ p q, S_ok p → TwoZoneEdge H LkPersistMap.empty p q →
        q = 0#64 ∨ isTaggedScalar q = true ∨ S_ok q) := by
  obtain ⟨S_ok, _, hClosed, hRoots⟩ := hcl
  refine ⟨S_ok, hRoots, fun p o hp hHp => ?_, fun p q hp hedge => ?_⟩
  · obtain ⟨o0, hH0, hMpz, _⟩ := hClosed p hp
    rw [hH0] at hHp; injection hHp with hEq; subst hEq
    have hgood : lkObjGoodMpz o0 = true := by
      unfold lkObjGoodMpz; cases hpy : o0.pay with
      | mpz a s d ls lc => exact decide_eq_true (hMpz a s d ls lc hpy)
      | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ => rfl
    exact ⟨o0, by simp [lkHeapGoodMpz, hH0, hgood], rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, hEdge⟩ := hClosed p hp
    exact hEdge q hedge

private theorem ro_closed_ext {H : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hwf : LkHeapWf H) (hcl : LkMpzAllocClosedOn H S_root) :
    ∃ S_ext : BitVec 64 → Prop,
      (∀ q, S_root q → S_ext q) ∧
      LkHeapLeOn S_ext H (lkHeapGoodMpz H) ∧
      HeapClosed H S_ext := by
  obtain ⟨S_ok, hRoots, hle, hEdge⟩ := lkMpzAllocClosedOn_to_goodMpz_leOn hcl
  refine ⟨fun q => q = 0#64 ∨ isTaggedScalar q = true ∨ S_ok q, hRoots,
    fun q o hq hHq => ?_, fun q r hq hedge => ?_⟩
  · rcases hq with rfl | hsc | hok
    · exact absurd rfl (hwf _ _ hHq).1
    · rw [(hwf _ _ hHq).2] at hsc; cases hsc
    · exact hle q o hok hHq
  · rcases hq with rfl | hsc | hok
    · obtain ⟨o, hHo, _⟩ := ro_twoZoneEdge_children hedge
      exact absurd rfl (hwf _ _ hHo).1
    · obtain ⟨o, hHo, _⟩ := ro_twoZoneEdge_children hedge
      rw [(hwf _ _ hHo).2] at hsc; cases hsc
    · exact hEdge q r hok hedge

/-- Transfer any `LiveNameIn H p nm` rooted in `S_root` into `LiveNameIn (lkHeapGoodMpz H) p nm`. -/
theorem plug_liveName_to_goodMpz {H : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hwf : LkHeapWf H) (hcl : LkMpzAllocClosedOn H S_root)
    {p : BitVec 64} {nm : LkName} (hr : S_root p) (h : LiveNameIn H p nm) :
    LiveNameIn (lkHeapGoodMpz H) p nm := by
  obtain ⟨S_ext, hRoots, hleE, hclE⟩ := ro_closed_ext hwf hcl
  exact liveNameIn_mono_on hleE hclE (hRoots p hr) h

/-- Transfer any `LiveCInfoIn H p ci` rooted in `S_root` into `LiveCInfoIn (lkHeapGoodMpz H) p ci`.
-/
theorem plug_liveCInfo_to_goodMpz {H : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hwf : LkHeapWf H) (hcl : LkMpzAllocClosedOn H S_root)
    {p : BitVec 64} {ci : LkConstInfo} (hr : S_root p) (h : LiveCInfoIn H p ci) :
    LiveCInfoIn (lkHeapGoodMpz H) p ci := by
  obtain ⟨S_ext, hRoots, hleE, hclE⟩ := ro_closed_ext hwf hcl
  exact liveCInfoIn_mono_on hleE hclE (hRoots p hr) h

/-- Transfer any `LiveCInfoIn H p ci` reachable (`HeapReach H S_root p`) into
`LiveCInfoIn (lkHeapGoodMpz H) p ci`. -/
theorem plug_liveCInfo_to_goodMpz_reach {H : LkHeapMap} {S_root : BitVec 64 → Prop}
    (hwf : LkHeapWf H) (hcl : LkMpzAllocClosedOn H S_root)
    {p : BitVec 64} {ci : LkConstInfo} (hr : HeapReach H S_root p) (h : LiveCInfoIn H p ci) :
    LiveCInfoIn (lkHeapGoodMpz H) p ci := by
  obtain ⟨S_ext, hRoots, hleE, hclE⟩ := ro_closed_ext hwf hcl
  have hIn : ∀ {q : BitVec 64}, HeapReach H S_root q → S_ext q := by
    intro q hq; induction hq with
    | root hs => exact hRoots _ hs
    | step _ hedge ih => exact hclE _ _ ih hedge
  exact liveCInfoIn_mono_on hleE hclE (hIn hr) h

private theorem ro_hdrTag_eq_tag (h : LeanObjHdr) : hdrTag h.toWord = h.tag.setWidth 32 := by
  have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
    (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
  unfold hdrTag LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (56 : BitVec 64).toNat = 56 from rfl,
    h255 i hi]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega,
      show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
      BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
      BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
      BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega), show 56 + i - 56 = i by omega]
  · simp [h8, BitVec.getLsbD_of_ge h.tag i (by omega)]

private theorem ro_slt_of_ge_2pow31 {mpA mpS : BitVec 32}
    (ha : 2 ^ 31 ≤ mpA.toNat) (hsPos : 0 < mpS.toNat) (hsLt : mpS.toNat < 2 ^ 31) :
    mpA.slt mpS = true := by
  unfold BitVec.slt; simp only [decide_eq_true_eq]
  have hta := mpA.toInt_eq_toNat_cond
  have hts := mpS.toInt_eq_toNat_cond
  rw [ite_eq_right (by omega : ¬ 2 * mpA.toNat < 2 ^ 32)] at hta
  rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at hts
  have haLt : mpA.toNat < 2 ^ 32 := mpA.isLt
  omega

private theorem ro_objsMem_partition (H : LkHeapMap) :
    ∀ (ps : List (BitVec 64)) (mx : Mem 64),
      let goodP (p : BitVec 64) : Bool :=
        match H p with | none => false | some o => lkObjGoodMpz o
      lkHeapObjsMem H ps mx ↔
        (lkHeapObjsMem (lkHeapGoodMpz H) (ps.filter goodP) ⋆
         lkHeapObjsMem H (ps.filter (fun p => !goodP p))) mx
  | [], mx => by simp [lkHeapObjsMem, sep_emp]
  | p :: tl, mx => by
    let goodP (q : BitVec 64) : Bool :=
      match H q with | none => false | some o => lkObjGoodMpz o
    have ihEq : lkHeapObjsMem H tl =
        (lkHeapObjsMem (lkHeapGoodMpz H) (tl.filter goodP) ⋆
         lkHeapObjsMem H (tl.filter (fun q => !goodP q))) :=
      funext fun my => propext (ro_objsMem_partition H tl my)
    cases hHp : H p with
    | none =>
      have hgp : goodP p = false := by simp [goodP, hHp]
      change lkHeapObjsMem H (p :: tl) mx ↔
        (lkHeapObjsMem (lkHeapGoodMpz H) ((p :: tl).filter goodP) ⋆
         lkHeapObjsMem H ((p :: tl).filter (fun q => !goodP q))) mx
      rw [List.filter_cons_of_neg (by simp [hgp]), List.filter_cons_of_pos (by simp [hgp])]
      simp only [lkHeapObjsMem, hHp, ihEq]
      exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    | some o =>
      cases hgd : lkObjGoodMpz o with
      | true =>
        have hgp : goodP p = true := by simp [goodP, hHp, hgd]
        change lkHeapObjsMem H (p :: tl) mx ↔
          (lkHeapObjsMem (lkHeapGoodMpz H) ((p :: tl).filter goodP) ⋆
           lkHeapObjsMem H ((p :: tl).filter (fun q => !goodP q))) mx
        rw [List.filter_cons_of_pos (by simp [hgp]), List.filter_cons_of_neg (by simp [hgp])]
        simp only [lkHeapObjsMem, hHp, lkHeapGoodMpz, hgd, ↓reduceIte]
        rw [ihEq]
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      | false =>
        have hgp : goodP p = false := by simp [goodP, hHp, hgd]
        change lkHeapObjsMem H (p :: tl) mx ↔
          (lkHeapObjsMem (lkHeapGoodMpz H) ((p :: tl).filter goodP) ⋆
           lkHeapObjsMem H ((p :: tl).filter (fun q => !goodP q))) mx
        rw [List.filter_cons_of_neg (by simp [hgp]), List.filter_cons_of_pos (by simp [hgp])]
        simp only [lkHeapObjsMem, hHp]
        rw [ihEq]
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ro_persistMem_empty : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext; constructor
  · rintro ⟨ps, _, hdom, _, hm⟩
    cases ps with
    | nil => exact hm
    | cons q _ => obtain ⟨_, hq⟩ := (hdom q).mpr (by simp); cases hq
  · intro h; exact ⟨[], List.Pairwise.nil, fun _ => by simp [LkPersistMap.empty],
      (fun _ _ h0 => by cases h0), h⟩

/-- **Universal MR 128 Good-MPZ Splitter (`plug_twoZoneExt_split_goodMpz`):**
splits ANY `(LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ F) m` under `LkAlgHeapInvLe M H R`
(ZERO `mpAlloc < 2^31` hypothesis!) into `MultiHeapInv ⋆ meta ⋆ delStack ⋆ Eq mObjOk ⋆ Eq mObjBad`,
yielding `LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk`, `LkBadMpzRo H mObjBad`, and an exact 1-step
repacker for ANY updated `regs'` and `F'`! -/
theorem plug_twoZoneExt_split_goodMpz {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {A_tot : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hAlg : LkAlgHeapInvLe M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ F) m) :
    ∃ (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 A_tot 0) (mObjOk mObjBad : Mem 64),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧
      LkBadMpzRo H mObjBad ∧
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjOk ⋆ Eq mObjBad ⋆ F) m ∧
      (∀ (regs' : List RegionEntry) (F' : Mem 64 → Prop) (m' : Mem 64),
        (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObjOk ⋆ Eq mObjBad ⋆ F') m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ F') m') := by
  have hmpzWf : LkHeapMpzWf H := hAlg.2.2.2.1
  have hmpzLe : LkHeapMpzBoundLe H := hAlg.2.2.2.2.1
  have hcsSz : ∀ p o, H p = some o → LkObjCsSzWf o := hAlg.2.2.2.2.2.1
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 A_tot 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  dsimp only [LkZoneCoreData.mem] at hmW
  let goodP (p : BitVec 64) : Bool := match H p with | none => false | some o => lkObjGoodMpz o
  have hPartEq : lkHeapObjsMem H w.addrs =
      (lkHeapObjsMem (lkHeapGoodMpz H) (w.addrs.filter goodP) ⋆
       lkHeapObjsMem H (w.addrs.filter (fun p => !goodP p))) :=
    funext fun mx => propext (ro_objsMem_partition H w.addrs mx)
  obtain ⟨mObj, mRest, hu0, hd0, hObj, hRest⟩ := sep_iff.mp (by fperm hmW :
    (lkHeapObjsMem H w.addrs ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F)) m)
  rw [hPartEq] at hObj
  obtain ⟨mObjOk, mObjBad, hu1, hd1, hOk, hBad⟩ := sep_iff.mp hObj
  have hGoodSome : ∀ p o, lkHeapGoodMpz H p = some o → H p = some o ∧ lkObjGoodMpz o = true := by
    intro p o ho; simp only [lkHeapGoodMpz] at ho
    cases hHp : H p with
    | none => rw [hHp] at ho; cases ho
    | some o0 =>
      rw [hHp] at ho; dsimp only at ho
      cases hgd : lkObjGoodMpz o0 with
      | false => rw [hgd] at ho; simp at ho
      | true => rw [hgd] at ho; simp only [↓reduceIte,
          Option.some.injEq] at ho; subst ho; exact ⟨rfl, hgd⟩
  have hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk := by
    refine ⟨w.addrs.filter goodP, w.nd.filter goodP, fun p => ?_, fun p o ho => ?_,
      fun p o mpA mpS mpD ls lc ho hpy => ?_, hOk⟩
    · constructor
      · rintro ⟨o, ho⟩
        have ⟨hHp, hgd⟩ := hGoodSome p o ho
        exact List.mem_filter.mpr ⟨(w.domH p).mp ⟨o, hHp⟩, by simp [goodP, hHp, hgd]⟩
      · intro hmem
        obtain ⟨hIn, hGd⟩ := List.mem_filter.mp hmem
        obtain ⟨o0, hHp⟩ := (w.domH p).mpr hIn
        simp only [goodP, hHp] at hGd
        exact ⟨o0, by simp [lkHeapGoodMpz, hHp, hGd]⟩
    · have ⟨hHp, _⟩ := hGoodSome p o ho
      have hw := w.objWf p o (Or.inl hHp)
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hHp⟩
    · have ⟨hHp, hgd⟩ := hGoodSome p o ho
      have hltA : mpA.toNat < 2 ^ 31 := by
        unfold lkObjGoodMpz at hgd; rw [hpy] at hgd; exact of_decide_eq_true hgd
      have hleL : ls.length ≤ lkMaxMpzLimbs := hmpzLe p o mpA mpS mpD ls lc hHp hpy
      have hwfM := hmpzWf p o mpA mpS mpD ls lc hHp hpy
      exact ⟨by unfold lkMaxMpzLimbs at hleL; omega, hltA, fun _ => ⟨hwfM.2.1, hwfM.2.2.1⟩⟩
  have hRoBad : LkBadMpzRo H mObjBad := by
    intro p o mpA mpS mpD ls lc hHp hpy hge
    have hw := w.objWf p o (Or.inl hHp)
    have hwfM := hmpzWf p o mpA mpS mpD ls lc hHp hpy
    have hleL : ls.length ≤ lkMaxMpzLimbs := hmpzLe p o mpA mpS mpD ls lc hHp hpy
    have hgdF : lkObjGoodMpz o = false := by
      unfold lkObjGoodMpz; rw [hpy]; exact decide_eq_false (by omega)
    have hInBad : p ∈ w.addrs.filter (fun q => !goodP q) :=
      List.mem_filter.mpr ⟨(w.domH p).mp ⟨o, hHp⟩, by simp [goodP, hHp, hgdF]⟩
    have hSp := lkHeapObjsMem_split_mem H (w.nd.filter _) hInBad hHp
    rw [hSp] at hBad
    unfold LkHeapObj.atPtr at hBad; rw [hpy] at hBad
    unfold LkObjPayload.atPtr at hBad; simp only [hwfM.1, ↓reduceIte] at hBad
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hBad
    have hev : (p &&& 1#64) = 0#64 := by
      have hns := hw.2.1; unfold isTaggedScalar at hns; simpa using hns
    have htg250 : hdrTag o.hdr.toWord = 250#32 := by
      rw [ro_hdrTag_eq_tag]
      have htag := (hw.2.2.2.2.2.1 : LkObjPayload.Wf o.hdr o.cap o.pay)
      rw [hpy] at htag
      have htEq : o.hdr.tag.toNat = 250 := htag.1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), htEq]; rfl
    have hslt : mpA.slt mpS = true :=
      ro_slt_of_ge_2pow31 hge (by omega) (by unfold lkMaxMpzLimbs at hleL; omega)
    refine ⟨hw.1, hev, htg250, hslt,
      ⟨region (p + 24#64) (o.cap - 24) ⋆ array64 mpD ls ⋆
        region (mpD + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
        lkHeapObjsMem H ((w.addrs.filter (fun q => !goodP q)).erase p), by
          unfold lkMpzCell; fperm hBad⟩,
      ⟨cell64 p o.hdr.toWord ⋆ cell (t := i32) (p + 8#64) mpA ⋆
        region (p + 24#64) (o.cap - 24) ⋆
        region (mpD + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
        lkHeapObjsMem H ((w.addrs.filter (fun q => !goodP q)).erase p), by fperm hBad⟩⟩
  have hMem : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      Eq mObjOk ⋆ Eq mObjBad ⋆ F) m := by
    have hObjEq : (Eq mObjOk ⋆ Eq mObjBad) mObj := sep_iff.mpr ⟨mObjOk, mObjBad, hu1, hd1, rfl, rfl⟩
    have hAll := sep_iff.mpr ⟨mObj, mRest, hu0, hd0, hObjEq, hRest⟩
    have hEmp : LkPersistMem LkPersistMap.empty = emp := ro_persistMem_empty
    rw [hEmp] at hAll; fperm hAll
  refine ⟨w, mObjOk, mObjBad, hRoOk, hRoBad, hMem, fun regs' F' m' hm' => ?_⟩
  have hEmp : LkPersistMem LkPersistMap.empty = emp := ro_persistMem_empty
  have hObjBack : ∀ mx, (Eq mObjOk ⋆ Eq mObjBad) mx → lkHeapObjsMem H w.addrs mx := by
    intro mx hmx
    obtain ⟨m1, m2, hu, hd, rfl, rfl⟩ := sep_iff.mp hmx
    rw [hPartEq]; exact sep_iff.mpr ⟨mObjOk, mObjBad, hu, hd, hOk, hBad⟩
  have hm2 : (lkHeapObjsMem H w.addrs ⋆ (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F')) m' :=
    sep_mono (P := Eq mObjOk ⋆ Eq mObjBad) hObjBack (by fperm hm')
  let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 A_tot 0 := { w with regs := regs' }
  have hPack := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F') (m := m') (by
    dsimp only [w', LkZoneCoreData.mem]; rw [hEmp]; fperm hm2)
  exact sep_pure_l.mpr ⟨hdisjHP, by fperm hPack⟩


/-! ## 2. `plug_liveNat_roOrBadMpz` & `plug_liveName_to_upNameAt` -/

private theorem ro_array64_get : ∀ (a : BitVec 64) (ls : List (BitVec 64)) (i : Nat)
    (R : Mem 64 → Prop) (m : Mem 64),
    (array64 a ls ⋆ R) m → (hi : i < ls.length) →
    ∃ Ri, (cell64 (a + BitVec.ofNat 64 (i * 8)) (ls[i]'hi) ⋆ Ri) m
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a, x :: _, 0, R, m, hm, _ => by
    simp only [array64, Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      List.getElem_cons_zero] at hm ⊢
    exact ⟨_, by fperm hm⟩
  | a, x :: tl, i + 1, R, m, hm, hi => by
    simp only [array64, List.getElem_cons_succ] at hm ⊢
    obtain ⟨Ri, hmi⟩ := ro_array64_get (a + 8#64) tl i (cell64 a x ⋆ R) m
      (by fperm hm) (Nat.lt_of_succ_lt_succ hi)
    have hOff : a + 8#64 + BitVec.ofNat 64 (i * 8) = a + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.add_comm]
    rw [hOff] at hmi; exact ⟨Ri, hmi⟩

/-- Any `LiveNatIn H p n` over MR 128 (`LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` +
`LkBadMpzRo H mObjBad`) is EITHER a valid `RoNat mObjOk p n` OR a bad-`mpAlloc` `.mpz` cell in
`mObjBad` (`mpAlloc.slt mpSize = true`)! -/
theorem plug_liveNat_roOrBadMpz {H : LkHeapMap} {mObjOk mObjBad : Mem 64} {p : BitVec 64} {n : Nat}
    (hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk)
    (hBad : LkBadMpzRo H mObjBad) (hn : LiveNatIn H p n) :
    RoNat mObjOk p n ∨
    (∃ (hdr : BitVec 64) (mpA mpS : BitVec 32) (mpD : BitVec 64) (Rbad : Mem 64 → Prop),
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 250#32 ∧ mpA.slt mpS = true ∧
      (lkMpzCell p hdr mpA mpS mpD ⋆ Rbad) mObjBad) := by
  rcases hn with (⟨hsm, hp⟩ | ⟨hgt, eo, mpA, mpS, mpD, ls, lc, hHp, htg, hpy, hmd, hsz, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hp', _⟩
  · exact Or.inl (lkDecodeObjsRo_roNat hRoOk (Or.inl (Or.inl ⟨hsm, hp⟩)))
  · by_cases hlt : mpA.toNat < 2 ^ 31
    · have hGood : lkHeapGoodMpz H p = some eo := by
        simp [lkHeapGoodMpz, hHp, lkObjGoodMpz, hpy, decide_eq_true hlt]
      exact Or.inl (lkDecodeObjsRo_roNat hRoOk
        (Or.inl (Or.inr ⟨hgt, eo, mpA, mpS, mpD, ls, lc, hGood, htg, hpy, hmd, hsz, hpos, htop,
          hval⟩)))
    · obtain ⟨hp0, hev, htag, hslt, ⟨Rbad, hmBad⟩, _⟩ :=
        hBad p eo mpA mpS mpD ls lc hHp hpy (by omega)
      exact Or.inr ⟨eo.hdr.toWord, mpA, mpS, mpD, Rbad, hp0, hev, htag, hslt, hmBad⟩
  · cases hp'

/-- Direct `UpNatAt mCur p n` from `LiveNatIn H p n` over ANY MR 128 heap (ZERO `mpAlloc` bound!).
-/
theorem plug_liveNat_to_upNatAt {H : LkHeapMap} {mObjOk mObjBad mCur : Mem 64} {R : Mem 64 → Prop}
    (hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk) (hBad : LkBadMpzRo H mObjBad)
    (hmpzLe : LkHeapMpzBoundLe H)
    (hmL : (Eq mObjOk ⋆ Eq mObjBad ⋆ R) mCur) {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : UpNatAt mCur p n := by
  rcases hn with (⟨hsm, hp⟩ | ⟨hgt, eo, mpA, mpS, mpD, ls, lc, hHp, htg, hpy, hmd, hsz, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hp', _⟩
  · exact lkDecodeRoNat_to_upNatAt
      (lkDecodeObjsRo_roNat hRoOk (Or.inl (Or.inl ⟨hsm, hp⟩))) (by fperm hmL)
  · by_cases hlt : mpA.toNat < 2 ^ 31
    · have hGood : lkHeapGoodMpz H p = some eo := by
        simp [lkHeapGoodMpz, hHp, lkObjGoodMpz, hpy, decide_eq_true hlt]
      exact lkDecodeRoNat_to_upNatAt
        (lkDecodeObjsRo_roNat hRoOk
          (Or.inl (Or.inr ⟨hgt, eo, mpA, mpS, mpD, ls, lc, hGood, htg, hpy, hmd, hsz, hpos, htop,
            hval⟩)))
        (by fperm hmL)
    · obtain ⟨hp0, hev, _, _, _, ⟨Rarr, hmArr⟩⟩ := hBad p eo mpA mpS mpD ls lc hHp hpy (by omega)
      have hleL : ls.length ≤ lkMaxMpzLimbs := hmpzLe p eo mpA mpS mpD ls lc hHp hpy
      have hns : isTaggedScalar p = false := by unfold isTaggedScalar; simp [hev]
      have hszEq : BitVec.ofNat 32 ls.length = mpS := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hleL; omega), hsz]
      have hmArrCur : (cell (t := i32) (p + 12#64) mpS ⋆ cell64 (p + 16#64) mpD ⋆
          array64 mpD ls ⋆ Rarr ⋆ Eq mObjOk ⋆ R) mCur := by
        have h1 := sep_mono (P := Eq mObjBad) (fun _ h => h ▸ hmArr) (by fperm hmL)
        fperm h1
      unfold UpNatAt; rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat)]
      refine ⟨hp0, hns, ls, mpD, hpos, by unfold lkMaxMpzLimbs at hleL; omega, htop, hval,
        ⟨_, by rw [hszEq]; fperm hmArrCur⟩, ⟨_, by fperm hmArrCur⟩, ?_⟩
      intro i hi
      exact ro_array64_get mpD ls i _ mCur (by fperm hmArrCur) hi
  · cases hp'

private theorem ro_arr0 {m : Mem 64} {a x y : BitVec 64} (h : RoArray64 m a [x, y]) :
    RoCell64 m a x := by
  have h0 := roArray64_cell64 h (i := 0) (by simp)
  simpa using h0

private theorem ro_arr1 {m : Mem 64} {a x y : BitVec 64} (h : RoArray64 m a [x, y]) :
    RoCell64 m (a + 8#64) y := by
  have h1 := roArray64_cell64 h (i := 1) (by simp)
  simpa using h1

/-- Direct `UpNameAt mCur p nm` from `LiveNameIn H p nm` over ANY MR 128 heap
(ZERO `mpAlloc < 2^31` bound — handles arbitrary `Name.num` `.mpz` objects cleanly!). -/
theorem plug_liveName_to_upNameAt {H : LkHeapMap} {mObjOk mObjBad mCur : Mem 64} {R : Mem 64 → Prop}
    (hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk) (hBad : LkBadMpzRo H mObjBad)
    (hmpzLe : LkHeapMpzBoundLe H)
    (hmL : (Eq mObjOk ⋆ Eq mObjBad ⋆ R) mCur) :
    ∀ {nm : LkName} {p : BitVec 64}, LiveNameIn H p nm → UpNameAt mCur p nm := by
  have hmOkL : (Eq mObjOk ⋆ (Eq mObjBad ⋆ R)) mCur := by fperm hmL
  have hLift64 : ∀ {a v}, RoCell64 mObjOk a v → UpCell64 mCur a v := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ (Eq mObjBad ⋆ R), by
      have h1 := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmc) hmOkL; fperm h1⟩
  have hCtorGood : ∀ {q0 : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty q0 tag objs sc →
      LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty q0 tag objs sc := by
    intro q0 tag objs sc ⟨hq0, hns, hct⟩
    rcases hct with ⟨o, hHo, htag, hoth, hpay⟩ | ⟨_, hP, _⟩
    · refine ⟨hq0, hns, Or.inl ⟨o, ?_, htag, hoth, hpay⟩⟩
      simp [lkHeapGoodMpz, hHo, lkObjGoodMpz, hpay]
    · cases hP
  intro nm; induction nm with
  | anonymous => intro _ h; exact h
  | str pre s ihN =>
    intro q0 ⟨pp, sp, hct, hpre, hs⟩
    have hctOk := hCtorGood hct
    obtain ⟨_, hne, hev, _, _, _, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRoOk hctOk
    have hns : isTaggedScalar q0 = false := by unfold isTaggedScalar; simp [hev]
    obtain ⟨hdr, htag1, hmh⟩ : ∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt mCur q0 hdr := by
      rcases hctOk with ⟨_, _, ⟨o, hHo, htag, _, _⟩ | ⟨_, hP, _⟩⟩
      · obtain ⟨_, _, _, Ro, hmo⟩ := lkDecodeObjsRo_open hRoOk hHo
        rw [← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmo
        have hL := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmo) hmOkL
        exact ⟨o.hdr, BitVec.eq_of_toNat_eq (by rw [htag]; rfl), _, by framecalc using hL⟩
      · cases hP
    have hch : RoCell64 mObjOk (q0 + 24#64) (LkName.str pre s).hash := by
      rcases hsc with ⟨Rsc, hmsc⟩
      have hmsc' : (bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8))
          (scalarToBytes i64 (LkName.str pre s).hash) ⋆ Rsc) mObjOk := hmsc
      have h64 : bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8))
          (scalarToBytes i64 (LkName.str pre s).hash) =
          cell64 (q0 + 24#64) (LkName.str pre s).hash := by
        rw [show q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8) = q0 + 24#64 by
          rw [show [pp, sp].length = 2 from rfl]; bv_omega]
        show bytes (q0 + 24#64) (Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre s).hash).toInt) =
          bytes (q0 + 24#64) (Int.toBytes 8 (LkName.str pre s).hash.toInt)
        rw [BitVec.setWidth_eq]
      rw [h64] at hmsc'; exact ⟨Rsc, hmsc'⟩
    have hStrAt : lkStringMemAt sp s mCur := by
      rcases hs with ⟨_, _, hltS, ⟨eS, szS, _, _, hHeS, _, hpayS, hszS⟩ | ⟨_, _, _, _, hP, _⟩⟩
      · have hGoodS : lkHeapGoodMpz H sp = some eS := by
          simp [lkHeapGoodMpz, hHeS, lkObjGoodMpz, hpayS]
        obtain ⟨_, _, _, RsS, hmoS⟩ := lkDecodeObjsRo_open hRoOk hGoodS
        rw [hpayS, hszS] at hmoS; dsimp only [LkObjPayload.atPtr] at hmoS
        have hL := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmoS) hmOkL
        have hspS : bytes (sp + 32#64) (s ++ [0]) =
            (bytes (sp + 32#64) s ⋆ bytes (sp + 32#64 + BitVec.ofNat 64 s.length) [0]) :=
          bytes_append_split (sp + 32#64) s [0] s.length rfl (by simp; omega)
        rw [hspS] at hL; exact ⟨hltS, _, by framecalc using hL⟩
      · cases hP
    have h16 : q0 + 8#64 + 8#64 = q0 + 16#64 := by bv_omega
    exact ⟨hne, hns, ⟨hdr, htag1, hmh⟩, pp, sp, hLift64 (ro_arr0 harr),
      h16 ▸ hLift64 (ro_arr1 harr), hLift64 hch, ihN hpre, hStrAt⟩
  | num pre nv ihN =>
    intro q0 ⟨pp, np0, hct, hpre, hn⟩
    have hctOk := hCtorGood hct
    obtain ⟨_, hne, hev, _, _, _, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRoOk hctOk
    have hns : isTaggedScalar q0 = false := by unfold isTaggedScalar; simp [hev]
    obtain ⟨hdr, htag2, hmh⟩ : ∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt mCur q0 hdr := by
      rcases hctOk with ⟨_, _, ⟨o, hHo, htag, _, _⟩ | ⟨_, hP, _⟩⟩
      · obtain ⟨_, _, _, Ro, hmo⟩ := lkDecodeObjsRo_open hRoOk hHo
        rw [← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmo
        have hL := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmo) hmOkL
        exact ⟨o.hdr, BitVec.eq_of_toNat_eq (by rw [htag]; rfl), _, by framecalc using hL⟩
      · cases hP
    have hch : RoCell64 mObjOk (q0 + 24#64) (LkName.num pre nv).hash := by
      rcases hsc with ⟨Rsc, hmsc⟩
      have hmsc' : (bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8))
          (scalarToBytes i64 (LkName.num pre nv).hash) ⋆ Rsc) mObjOk := hmsc
      have h64 : bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8))
          (scalarToBytes i64 (LkName.num pre nv).hash) =
          cell64 (q0 + 24#64) (LkName.num pre nv).hash := by
        rw [show q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8) = q0 + 24#64 by
          rw [show [pp, np0].length = 2 from rfl]; bv_omega]
        show bytes (q0 + 24#64)
            (Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre nv).hash).toInt) =
          bytes (q0 + 24#64) (Int.toBytes 8 (LkName.num pre nv).hash.toInt)
        rw [BitVec.setWidth_eq]
      rw [h64] at hmsc'; exact ⟨Rsc, hmsc'⟩
    have h16 : q0 + 8#64 + 8#64 = q0 + 16#64 := by bv_omega
    exact ⟨hne, hns, ⟨hdr, htag2, hmh⟩, pp, np0, hLift64 (ro_arr0 harr),
      h16 ▸ hLift64 (ro_arr1 harr), hLift64 hch, ihN hpre,
      plug_liveNat_to_upNatAt hRoOk hBad hmpzLe hmL hn⟩


/-! ## 3. Compiled C0 Safe-Miss RO Specs (`nat_to_u64`, `sized_bytes_len`, `sized_bytes_copy`) -/

/-- Extended `lk_ro_nat_to_u64` spec adding the compiled C0 `mpAlloc.slt mpSize = true` safe-miss
(`0#32`, `m' = m`) branch from `lk_ro_mpz_valid`. -/
@[expose] def lkRoNatToU64SafeSpec : Spec [i64, i64] [i32] :=
  fun (o, outPtr, ()) m Q X =>
    lkRoNatToU64Spec (o, outPtr, ()) m Q X ∨
    (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc mpSize mpD ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧ mpAlloc.slt mpSize = true ∧ Q (0#32, ()) m)

/-- `XFree` proof for `lkRoNatToU64SafeSpec`. -/
theorem lkRoNatToU64SafeSpec_xfree : lkRoNatToU64SafeSpec.XFree := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoNatToU64SafeSpec`. -/
theorem lkRoNatToU64SafeSpec_mono : SpecMono lkRoNatToU64SafeSpec := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with (⟨old, R, h1, hm, hQ⟩ |
    ⟨hdr, mpA, mpD, v, old, R, hne, hev, hm, htg, hall, hdne, hvne, hQ⟩ |
    ⟨m_ro, n, old, R, hnat, hm, hLt, hGe⟩) |
    ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩
  · exact Or.inl (Or.inl ⟨old, R, h1, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩)
  · refine Or.inl (Or.inr (Or.inl ⟨hdr, mpA, mpD, v, old, R, hne, hev, hm, htg, hall, hdne, hvne,
      ?_⟩))
    by_cases hle : v.ule 0x7FFFFFFFFFFFFFFF#64 = true
    · simp only [hle, ↓reduceIte] at hQ ⊢; exact himp _ _ hQ
    · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact fun m' hm' => himp _ _ (hQ m' hm')
  · exact Or.inl (Or.inr (Or.inr ⟨m_ro, n, old, R, hnat, hm,
      fun hlt m' hm' => himp _ _ (hLt hlt m' hm'), fun hge => himp _ _ (hGe hge)⟩))
  · exact Or.inr ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, himp _ _ hQ⟩

/-- Real compiled C0 WP for `lk_ro_nat_to_u64.body` under `lkRoNatToU64SafeSpec`. -/
theorem lk_ro_nat_to_u64_safe_wp (Γ : Env)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec) :
    ∀ xs m Q X, lkRoNatToU64SafeSpec xs m Q X → Func.wp Γ lk_ro_nat_to_u64.body xs m Q X := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q X (hStd | ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩)
  · exact lk_ro_nat_to_u64_wp Γ hValid (o, outPtr, ()) m Q X hStd
  · dsimp [lk_ro_nat_to_u64]; unfold Func.wp lk_ro_nat_to_u64_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
        refine .inr (.inr (.inl ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg,
          Or.inr (Or.inl hslt), ?_⟩))
        sym => fsteps

/-- Extended `lk_ro_sized_bytes_len` spec adding the compiled C0 `mpAlloc.slt mpSize = true`
safe-miss (`0#32`, `m' = m`) branch from `lk_ro_mpz_valid`. -/
@[expose] def lkRoSizedBytesLenSafeSpec : Spec [i64, i64] [i32] :=
  fun (o, outPtr, ()) m Q X =>
    lkRoSizedBytesLenSpec (o, outPtr, ()) m Q X ∨
    (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc mpSize mpD ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧ mpAlloc.slt mpSize = true ∧ Q (0#32, ()) m)

/-- `XFree` proof for `lkRoSizedBytesLenSafeSpec`. -/
theorem lkRoSizedBytesLenSafeSpec_xfree : lkRoSizedBytesLenSafeSpec.XFree := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoSizedBytesLenSafeSpec`. -/
theorem lkRoSizedBytesLenSafeSpec_mono : SpecMono lkRoSizedBytesLenSafeSpec := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with ⟨m_ro, n, old, R, hnat, hm, hOk, hFail⟩ |
    ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩
  · exact Or.inl ⟨m_ro, n, old, R, hnat, hm,
      fun b m' h1 h2 hm' => himp _ _ (hOk b m' h1 h2 hm'),
      fun v' m' hm' => himp _ _ (hFail v' m' hm')⟩
  · exact Or.inr ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, himp _ _ hQ⟩

/-- Real compiled C0 WP for `lk_ro_sized_bytes_len.body` under `lkRoSizedBytesLenSafeSpec`. -/
theorem lk_ro_sized_bytes_len_safe_wp (Γ : Env)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec)
    (hTop : Γ.Has "lk_ro_top_sentinel_rem" lkRoTopSentinelRemSpec) :
    ∀ xs m Q X, lkRoSizedBytesLenSafeSpec xs m Q X →
      Func.wp Γ lk_ro_sized_bytes_len.body xs m Q X := by
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q X (hStd | ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩)
  · exact lk_ro_sized_bytes_len_wp Γ hValid hTop (o, outPtr, ()) m Q X hStd
  · dsimp [lk_ro_sized_bytes_len]; unfold Func.wp lk_ro_sized_bytes_len_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
        refine .inr (.inr (.inl ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg,
          Or.inr (Or.inl hslt), ?_⟩))
        sym => fsteps

/-- Extended `lk_ro_sized_bytes_copy` spec adding the compiled C0 `mpAlloc.slt mpSize = true`
safe-miss (`0#32`, `m' = m`) branch via `lk_ro_sized_bytes_len`. -/
@[expose] def lkRoSizedBytesCopySafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (o, dstPtr, cap, outPtr, ()) m Q X =>
    lkRoSizedBytesCopySpec (o, dstPtr, cap, outPtr, ()) m Q X ∨
    (∃ (hdr : BitVec 64) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      (lkMpzCell o hdr mpAlloc mpSize mpD ⋆ R) m ∧
      hdrTag hdr = 250#32 ∧ mpAlloc.slt mpSize = true ∧ Q (0#32, ()) m)

/-- `XFree` proof for `lkRoSizedBytesCopySafeSpec`. -/
theorem lkRoSizedBytesCopySafeSpec_xfree : lkRoSizedBytesCopySafeSpec.XFree := by
  rintro ⟨o, dstPtr, cap, outPtr, ⟨⟩⟩ m Q _ _ (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr h2

/-- Postcondition monotonicity (`SpecMono`) for `lkRoSizedBytesCopySafeSpec`. -/
theorem lkRoSizedBytesCopySafeSpec_mono : SpecMono lkRoSizedBytesCopySafeSpec := by
  rintro ⟨o, dstPtr, cap, outPtr, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with ⟨m_ro, n, dstBs, old, R, hnat, hdstL, hm, hOk, hFail⟩ |
    ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩
  · exact Or.inl ⟨m_ro, n, dstBs, old, R, hnat, hdstL, hm,
      fun c t m' h1 h2 h3 hm' => himp _ _ (hOk c t m' h1 h2 h3 hm'),
      fun v' m' hm' => himp _ _ (hFail v' m' hm')⟩
  · exact Or.inr ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, himp _ _ hQ⟩

/-- Real compiled C0 WP for `lk_ro_sized_bytes_copy.body` under `lkRoSizedBytesCopySafeSpec`. -/
theorem lk_ro_sized_bytes_copy_safe_wp (Γ : Env)
    (hLen : Γ.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec) :
    ∀ xs m Q X, lkRoSizedBytesCopySafeSpec xs m Q X →
      Func.wp Γ lk_ro_sized_bytes_copy.body xs m Q X := by
  rintro ⟨o, dstPtr, cap, outPtr, ⟨⟩⟩ m Q X
    (hStd | ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, hQ⟩)
  · exact lk_ro_sized_bytes_copy_wp Γ (fun xs' m' Q' X' h' => hLen xs' m' Q' X' (Or.inl h'))
      (o, dstPtr, cap, outPtr, ()) m Q X hStd
  · dsimp [lk_ro_sized_bytes_copy]; unfold Func.wp lk_ro_sized_bytes_copy_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hLen
        dsimp only [vals, Arg.val, lkRoSizedBytesLenSafeSpec]
        refine Or.inr ⟨hdr, mpA, mpS, mpD, R, hne, hev, hm, htg, hslt, ?_⟩
        sym => fsteps

private theorem ro_add_off0 (p : BitVec 64) :
    p + 8#64 + (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = p + 8#64 := by
  rw [show (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = 0#64 by decide, BitVec.add_zero]

private theorem ro_add_off1 (p : BitVec 64) :
    p + 8#64 + (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = p + 16#64 := by
  rw [show (BitVec.setWidth 64 (1 : BitVec 32) <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl

/-- Direct MR 128 `LkTwoZoneExtInv` + `LkAlgHeapInvLe` spec for `lk_sc_fast_app_lit_eq`
(ZERO `mpAlloc < 2^31` or `lkDecodeModel.inv` requirement!). -/
@[expose] def lkScFastAppLitEqMr128Spec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (M : Nat) (rt : BitVec 64) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (ea eb : LkExpr) (F : Mem 64 → Prop),
      LkAlgHeapInvLe M H R ∧ LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

/-- `XFree` proof for `lkScFastAppLitEqMr128Spec`. -/
theorem lkScFastAppLitEqMr128Spec_xfree : lkScFastAppLitEqMr128Spec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkScFastAppLitEqMr128Spec`. -/
theorem lkScFastAppLitEqMr128Spec_mono : SpecMono lkScFastAppLitEqMr128Spec := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, rt, H, R, ext, ea, eb, F, hAlg, ha, hb, hm, hQ⟩ hi
  exact ⟨M, rt, H, R, ext, ea, eb, F, hAlg, ha, hb, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Direct compiled `Func.wp` theorem for `lk_sc_fast_app_lit_eq.body` over `LkTwoZoneExtInv` +
`LkAlgHeapInvLe` (ZERO `mpAlloc < 2^31` bound!). -/
theorem lk_sc_fast_app_lit_eq_mr128_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCget : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hNbeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkScFastAppLitEqMr128Spec xs m Q X →
      Func.wp Γ lk_sc_fast_app_lit_eq.body xs m Q X := by
  dsimp [lk_sc_fast_app_lit_eq]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨M, rt, H, R, ext, ea0, eb0, F, hAlg, ha0, hb0, hm, hQ⟩
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hAlg hm
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hObjsM : (lkHeapObjsMem H w0.addrs ⋆
      (MultiHeapInv rt w0.regs w0.live ⋆ lkRtMetaMem rt w0.rm ⋆
       lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F)) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  have hmObjL : (Eq mObjOk ⋆ Eq mObjBad ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    fperm hmSp
  have hExtObj : ∀ {p : BitVec 64} {o : LkHeapObj}, H p = some o →
      ∃ Fobj, (o.atPtr p ⋆ Fobj) m := fun {p o} ho => by
    have go : ∀ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
        p ∈ addrs → (lkHeapObjsMem H addrs ⋆ F0) m → ∃ Fobj, (o.atPtr p ⋆ Fobj) m := by
      intro addrs; induction addrs with
      | nil => intro _ hm0; cases hm0
      | cons a as ih =>
        intro F0 hmA h0; dsimp only [lkHeapObjsMem] at h0
        rcases List.mem_cons.mp hmA with rfl | htl
        · rw [ho] at h0; exact ⟨_, by fperm h0⟩
        · exact ih (F0 := _ ⋆ F0) htl (by fperm h0)
    exact go w0.addrs _ ((w0.domH p).mp ⟨o, ho⟩) hObjsM
  have hCtor : ∀ {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧ hdr.tag.toNat = tag ∧
        (∀ x0 xs, objs = x0 :: xs → ∃ R0, (cell64 (p + 8#64) x0 ⋆ R0) m) ∧
        (∀ x0 x1 xs, objs = x0 :: x1 :: xs → ∃ R1, (cell64 (p + 16#64) x1 ⋆ R1) m) := by
    intro p tag objs sc hc
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Fobj, hmObj⟩ := hExtObj ho
      dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
      dsimp only [LkObjPayload.atPtr] at hmObj
      refine ⟨hpNe, hpNs, o.hdr, _, by fperm hmObj, ht, ?_, ?_⟩
      · intro x0 xs heq; subst heq; simp only [array64] at hmObj; exact ⟨_, by fperm hmObj⟩
      · intro x0 x1 xs heq; subst heq
        simp only [array64, BitVec.add_assoc,
          show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hmObj
        exact ⟨_, by fperm hmObj⟩
    · cases hp
  have hExprInfo : ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (hdr.tag.setWidth 32 = 4#32 → ∃ nmP usP nmV,
          (∃ R0, (cell64 (p + 8#64) nmP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) usP ⋆ R1) m) ∧
          LiveNameIn H nmP nmV) ∧
        (hdr.tag.setWidth 32 = 5#32 → ∃ fnP argP fnE argE,
          (∃ R0, (cell64 (p + 8#64) fnP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) argP ⋆ R1) m) ∧
          LiveExprIn H fnP fnE ∧ LiveExprIn H argP argE) ∧
        (hdr.tag.setWidth 32 = 9#32 → ∃ litP litV,
          (∃ R0, (cell64 (p + 8#64) litP ⋆ R0) m) ∧ LiveLitIn H litP litV) := by
    intro p e he
    have mkOther : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 4 → t ≠ 5 → t ≠ 9 → LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧
        ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
          (hdr.tag.setWidth 32 = 4#32 → ∃ nmP usP nmV,
            (∃ R0, (cell64 (p + 8#64) nmP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) usP ⋆ R1) m) ∧
            LiveNameIn H nmP nmV) ∧
          (hdr.tag.setWidth 32 = 5#32 → ∃ fnP argP fnE argE,
            (∃ R0, (cell64 (p + 8#64) fnP ⋆ R0) m) ∧ (∃ R1, (cell64 (p + 16#64) argP ⋆ R1) m) ∧
            LiveExprIn H fnP fnE ∧ LiveExprIn H argP argE) ∧
          (hdr.tag.setWidth 32 = 9#32 → ∃ litP litV,
            (∃ R0, (cell64 (p + 8#64) litP ⋆ R0) m) ∧ LiveLitIn H litP litV) := by
      intro t _ _ h4 h5 h9 hc
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, _, _⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => False.elim (h4 (by have := congrArg BitVec.toNat h; simp at this; omega)),
        fun h => False.elim (h5 (by have := congrArg BitVec.toNat h; simp at this; omega)),
        fun h => False.elim (h9 (by have := congrArg BitVec.toNat h; simp at this; omega))⟩
    cases e with
    | const nmV usV =>
      rcases he with ⟨nmP, usP, hc, hnm, _, _⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, hg1⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun _ => ⟨nmP, usP, nmV, hg0 _ _ rfl, hg1 _ _ _ rfl, hnm⟩,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
    | app fnE argE =>
      rcases he with ⟨fnP, argP, hc, hfn, harg⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, hg1⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun _ => ⟨fnP, argP, fnE, argE, hg0 _ _ rfl, hg1 _ _ _ rfl, hfn, harg⟩,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
    | lit litV =>
      rcases he with ⟨litP, hc, hlit⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, hg0, _⟩ := hCtor hc
      refine ⟨h1, h2, hdr, Rh, hmH,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
        fun _ => ⟨litP, litV, hg0 _ _ rfl, hlit⟩⟩
    | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | sort _ => rcases he with ⟨_, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
      exact mkOther (by decide) (by decide) (by decide) hc
    | mdata _ _ =>
      rcases he with ⟨_, _, hc, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩; exact mkOther (by decide) (by decide) (by decide) hc
  have hLitInfo : ∀ {p : BitVec 64} {l : LkLiteral}, LiveLitIn H p l →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (hdr.tag.setWidth 32 = 0#32 → ∃ nP nV,
          (∃ R0, (cell64 (p + 8#64) nP ⋆ R0) m) ∧ LiveNatIn H nP nV) := by
    intro p l hl
    cases l with
    | natVal nV =>
      rcases hl with ⟨nP, hc, hnat⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, _, hg0, _⟩ := hCtor hc
      exact ⟨h1, h2, hdr, Rh, hmH, fun _ => ⟨nP, nV, hg0 _ _ rfl, hnat⟩⟩
    | strVal _ =>
      rcases hl with ⟨_, hc, _⟩
      obtain ⟨h1, h2, hdr, Rh, hmH, ht, _, _⟩ := hCtor hc
      exact ⟨h1, h2, hdr, Rh, hmH, fun h0 =>
        absurd (by have := congrArg BitVec.toNat h0; simp at this; omega : 1 = 0) (by decide)⟩
  -- Unfold compiled body and run bounded loop induction on `16 - depth.toNat`
  unfold Func.wp lk_sc_fast_app_lit_eq_body
  rw [wp]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, ⟨⟩⟩
  have hRec : ∀ k (a b : BitVec 64) (depth : BitVec 32),
      depth.toNat ≤ 16 → 16 - depth.toNat = k →
      (∃ ea, LiveExprIn H a ea) → (∃ eb, LiveExprIn H b eb) →
      J (a, b, depth, ()) m := by
    intro k; induction k using Nat.strongRecOn with
    | _ k ih =>
      intro a b depth hle16 hkEq ⟨ea, ha⟩ ⟨eb, hb⟩
      apply hJ
      by_cases hlt : depth.toNat < 16
      · have hult : depth.ult 16#32 = true := by simp [BitVec.ult]; omega
        by_cases hab : a = b
        · subst hab; sym => fsteps; exact Or.inr rfl
        obtain ⟨haNe, haNs, hdrA, RhA, hmHA, hA4, hA5, _⟩ := hExprInfo ha
        obtain ⟨hbNe, hbNs, hdrB, RhB, hmHB, hB4, hB5, _⟩ := hExprInfo hb
        have haAnd : (a &&& 1#64) = 0#64 := by
          unfold isTaggedScalar at haNs; simp at haNs; exact haNs
        have hbAnd : (b &&& 1#64) = 0#64 := by
          unfold isTaggedScalar at hbNs; simp at hbNs; exact hbNs
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [haNs]; decide)]; refine ⟨hdrA, RhA, hmHA, ?_⟩
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [hbNs]; decide)]; refine ⟨hdrB, RhB, hmHB, ?_⟩
          by_cases htEq : hdrA.tag.setWidth 32 ≠ hdrB.tag.setWidth 32
          · sym => fsteps; exact Or.inl rfl
          have htSame : hdrA.tag.setWidth 32 = hdrB.tag.setWidth 32 := Classical.not_not.mp htEq
          by_cases ht4 : hdrA.tag.setWidth 32 = 4#32
          · obtain ⟨na, usa, nva, ⟨Ra0, hmNa⟩, ⟨Ra1, hmUsa⟩, hNaL⟩ := hA4 ht4
            obtain ⟨nb, usb, nvb, ⟨Rb0, hmNb⟩, ⟨Rb1, hmUsb⟩, hNbL⟩ := hB4 (htSame ▸ ht4)
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨usa, Ra1, by rw [ro_add_off1]; exact hmUsa, ?_⟩
              by_cases husa : usa ≠ 1#64
              · sym => fsteps; exact Or.inl rfl
              have husa1 : usa = 1#64 := Classical.not_not.mp husa; subst husa1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨usb, Rb1, by rw [ro_add_off1]; exact hmUsb, ?_⟩
                by_cases husb : usb ≠ 1#64
                · sym => fsteps; exact Or.inl rfl
                have husb1 : usb = 1#64 := Classical.not_not.mp husb; subst husb1
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨na, Ra0, by rw [ro_add_off0]; exact hmNa, ?_⟩
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨nb, Rb0, by rw [ro_add_off0]; exact hmNb, ?_⟩
                  by_cases hnab : na = nb
                  · subst hnab; sym => fsteps; exact Or.inr rfl
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hNeq
                    dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                    refine ⟨nva, nvb,
                      plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjL hNaL,
                      plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjL hNbL, ?_⟩
                    by_cases hneq : nva = nvb
                    · rw [ite_eq_left hneq]; sym => fsteps; exact Or.inr rfl
                    · rw [ite_eq_right hneq]; sym => fsteps; exact Or.inl rfl
          by_cases ht5 : hdrA.tag.setWidth 32 ≠ 5#32
          · sym => fsteps; exact Or.inl rfl
          have ht5eq : hdrA.tag.setWidth 32 = 5#32 := Classical.not_not.mp ht5
          obtain ⟨fa, aa, fea, aea, ⟨Rfa, hmFa⟩, ⟨Raa, hmAa⟩, hFaL, hAaL⟩ := hA5 ht5eq
          obtain ⟨fb, ab, feb, aeb, ⟨Rfb, hmFb⟩, ⟨Rab, hmAb⟩, hFbL, hAbL⟩ := hB5 (htSame ▸ ht5eq)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨aa, Raa, by rw [ro_add_off1]; exact hmAa, ?_⟩
            apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨ab, Rab, by rw [ro_add_off1]; exact hmAb, ?_⟩
            rw [wp]; rintro ⟨Jn, ⟨⟩⟩ ⟨hJn, ⟨⟩⟩
            have hGoNext : Jn () m := by
              apply hJn
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨fa, Rfa, by rw [ro_add_off0]; exact hmFa, ?_⟩
              apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨fb, Rfb, by rw [ro_add_off0]; exact hmFb, ?_⟩
              sym => fsteps; tactic =>
                have hd1 : (depth + 1#32).toNat = depth.toNat + 1 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                exact ih (16 - (depth + 1#32).toNat) (by omega) fa fb (depth + 1#32)
                  (by omega) rfl ⟨fea, hFaL⟩ ⟨feb, hFbL⟩
            by_cases haab : aa = ab
            · subst haab; sym => fsteps
            obtain ⟨haaNe, haaNs, hdrAa, RhAa, hmHAa, _, _, hAa9⟩ := hExprInfo hAaL
            obtain ⟨habNe, habNs, hdrAb, RhAb, hmHAb, _, _, hAb9⟩ := hExprInfo hAbL
            have haaAnd : (aa &&& 1#64) = 0#64 := by
              unfold isTaggedScalar at haaNs; simp at haaNs; exact haaNs
            have habAnd : (ab &&& 1#64) = 0#64 := by
              unfold isTaggedScalar at habNs; simp at habNs; exact habNs
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [haaNs]; decide)]; refine ⟨hdrAa, RhAa, hmHAa, ?_⟩
              by_cases haa9 : hdrAa.tag.setWidth 32 ≠ 9#32
              · sym => fsteps; exact Or.inl rfl
              have haa9eq : hdrAa.tag.setWidth 32 = 9#32 := Classical.not_not.mp haa9
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [habNs]; decide)]; refine ⟨hdrAb, RhAb, hmHAb, ?_⟩
                by_cases hab9 : hdrAb.tag.setWidth 32 ≠ 9#32
                · sym => fsteps; exact Or.inl rfl
                have hab9eq : hdrAb.tag.setWidth 32 = 9#32 := Classical.not_not.mp hab9
                obtain ⟨la, lva, ⟨Rla, hmLa⟩, hLaL⟩ := hAa9 haa9eq
                obtain ⟨lb, lvb, ⟨Rlb, hmLb⟩, hLbL⟩ := hAb9 hab9eq
                obtain ⟨hlaNe, hlaNs, hdrLa, RhLa, hmHLa, hLa0⟩ := hLitInfo hLaL
                obtain ⟨hlbNe, hlbNs, hdrLb, RhLb, hmHLb, hLb0⟩ := hLitInfo hLbL
                have hlaAnd : (la &&& 1#64) = 0#64 := by
                  unfold isTaggedScalar at hlaNs; simp at hlaNs; exact hlaNs
                have hlbAnd : (lb &&& 1#64) = 0#64 := by
                  unfold isTaggedScalar at hlbNs; simp at hlbNs; exact hlbNs
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨la, Rla, by rw [ro_add_off0]; exact hmLa, ?_⟩
                  apply wp_call_of_spec; apply hCget; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨lb, Rlb, by rw [ro_add_off0]; exact hmLb, ?_⟩
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hlaNs]; decide)]; refine ⟨hdrLa, RhLa, hmHLa, ?_⟩
                    by_cases hla0 : hdrLa.tag.setWidth 32 ≠ 0#32
                    · sym => fsteps; exact Or.inl rfl
                    have hla0eq : hdrLa.tag.setWidth 32 = 0#32 := Classical.not_not.mp hla0
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                      rw [ite_eq_right (by rw [hlbNs]; decide)]; refine ⟨hdrLb, RhLb, hmHLb, ?_⟩
                      by_cases hlb0 : hdrLb.tag.setWidth 32 ≠ 0#32
                      · sym => fsteps; exact Or.inl rfl
                      have hlb0eq : hdrLb.tag.setWidth 32 = 0#32 := Classical.not_not.mp hlb0
                      obtain ⟨npa, nva, ⟨Rnpa, hmNpa⟩, hNpaL⟩ := hLa0 hla0eq
                      obtain ⟨npb, nvb, ⟨Rnpb, hmNpb⟩, hNpbL⟩ := hLb0 hlb0eq
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hCget
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npa, Rnpa, by rw [ro_add_off0]; exact hmNpa, ?_⟩
                        apply wp_call_of_spec; apply hCget
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npb, Rnpb, by rw [ro_add_off0]; exact hmNpb, ?_⟩
                        apply wp_call_of_spec; apply hNbeq
                        dsimp only [vals, Arg.val, lkNatBeqRoSpec]
                        by_cases hnpEq : npa = npb
                        · rw [ite_eq_left hnpEq]; sym => fsteps
                        · rw [ite_eq_right hnpEq]
                          refine ⟨nva, nvb,
                            plug_liveNat_to_upNatAt hRoOk hBad hAlg.2.2.2.2.1 hmObjL hNpaL,
                            plug_liveNat_to_upNatAt hRoOk hBad hAlg.2.2.2.2.1 hmObjL hNpbL, ?_⟩
                          by_cases hnv : nva = nvb
                          · rw [ite_eq_left hnv]; sym => fsteps
                          · rw [ite_eq_right hnv]; sym => fsteps; exact Or.inl rfl
      · have hult : depth.ult 16#32 = false := by simp [BitVec.ult]; omega
        sym => fsteps; exact Or.inl rfl
  sym => fsteps; tactic => exact hRec 16 a0 b0 0#32 (by decide) (by decide) ⟨ea0, ha0⟩ ⟨eb0, hb0⟩


/-- Payload shape of every object reachable inside a live `LkExpr` tree (`.ctor`, `.string`, or
`.mpz`). -/
@[expose] def PlugExprTreeObj (o : LkHeapObj) : Prop :=
  (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨
  (∃ a s d ls lc, o.pay = .mpz a s d ls lc)

private theorem ro_twoZoneEdge_of_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) {c : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p c) : c ∈ objs := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases he with ⟨_, os', _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
      ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'; exact hmem
    · cases hp
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'
    · cases hp
  · cases hp

private theorem ro_twoZoneEdge_empty_of_leaf {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o)
    (hl : (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨ (∃ a s d ls lc, o.pay = .mpz a s d ls lc))
    {c : BitVec 64} (he : TwoZoneEdge H LkPersistMap.empty p c) : False := by
  rcases he with ⟨_, _, _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
    ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe

private theorem ro_twoZoneReach_head_cases {H : LkHeapMap} {R : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H R q) : R q ∨ ∃ r c, R r ∧ TwoZoneEdge H LkPersistMap.empty r c ∧
      HeapReach H (Eq c) q := by
  induction hr with
  | root h => exact Or.inl h
  | @step x y hrx he ih =>
    rcases ih with hRx | ⟨r, c, hRr, he1, hrc⟩
    · exact Or.inr ⟨x, y, hRx, he, TwoZoneReach.root rfl⟩
    · exact Or.inr ⟨r, c, hRr, he1, TwoZoneReach.step hrc he⟩

private theorem isTaggedScalar_lkBox (v : BitVec 64) : isTaggedScalar (lkBox v) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((v <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    cases i with
    | zero => simp
    | succ k => simp
  rw [h1]; decide

private theorem isTaggedScalar_one : isTaggedScalar 1#64 = true := by decide

private theorem ro_liveNatIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {n :
    Nat}
    (hn : LkNatTwoZone H LkPersistMap.empty p n) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro q o hr hq
  rcases hn with (⟨_, rfl⟩ | ⟨_, op, _, _, _, _, _, hop, _, hpay, _⟩) | ⟨_, _, _, _, hpe, _⟩
  · rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; rw [isTaggedScalar_lkBox] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_lkBox] at hns; cases hns)
  · rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inr ⟨_, _, _, _, _, hpay⟩)
    · exact False.elim (ro_twoZoneEdge_empty_of_leaf hop (Or.inr ⟨_, _, _, _, _, hpay⟩) he)
  · cases hpe

private theorem ro_liveStringIn_reach_shape {H : LkHeapMap} {p : BitVec 64} {s : List UInt8}
    (hs : LkStringRealizes H LkPersistMap.empty p s) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro q o hr hq
  rcases hs with ⟨_, _, _, ⟨op, _, _, _, hop, _, hpay, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inl ⟨_, _, _, _, hpay⟩)
    · exact False.elim (ro_twoZoneEdge_empty_of_leaf hop (Or.inl ⟨_, _, _, _, hpay⟩) he)
  · cases hpe

private theorem ro_liveNameIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro p nm hnm
  induction nm generalizing p with
  | anonymous =>
    intro q o hr hq
    have hp1 : p = 1#64 := hnm
    subst hp1
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | str pre s ih =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ih hpre q o hrc hq
      · exact ro_liveStringIn_reach_shape hs q o hrc hq
  | num pre k ih =>
    rcases hnm with ⟨pp, np, hc, hpre, hk⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ih hpre q o hrc hq
      · exact ro_liveNatIn_reach_shape hwf hk q o hrc hq

private theorem ro_liveLevelIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {l : LkLevel}, LiveLevelIn H p l →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro p l hl
  induction l generalizing p with
  | zero =>
    intro q o hr hq
    have hp1 : p = 1#64 := hl
    subst hp1
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | succ u ih =>
    rcases hl with ⟨up, hc, hu⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact ih hu q o hrc hq
  | max u v ihu ihv | imax u v ihu ihv =>
    rcases hl with ⟨up, vp, hc, hu, hv⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ihu hu q o hrc hq
      · exact ihv hv q o hrc hq
  | param nm | mvar nm =>
    rcases hl with ⟨np, hc, hnm⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact ro_liveNameIn_reach_shape hwf hnm q o hrc hq

private theorem liveLevelsIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {ls : List LkLevel}, LiveLevelsIn H p ls →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro p ls hls
  induction ls generalizing p with
  | nil =>
    intro q o hr hq
    have hp1 : p = 1#64 := hls
    subst hp1
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | cons u tl ih =>
    rcases hls with ⟨up, tp, hc, hu, htl⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ro_liveLevelIn_reach_shape hwf hu q o hrc hq
      · exact ih htl q o hrc hq

private theorem ro_liveLitIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {lit : LkLiteral} (hl : LiveLitIn H p lit) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  cases lit with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact ro_liveNatIn_reach_shape hwf hn q o hrc hq
  | strVal s =>
    rcases hl with ⟨sp, hc, hs⟩
    intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact ro_liveStringIn_reach_shape hs q o hrc hq

/-- Every heap object reachable from a `LiveExprIn H p e` with `LkExprEmptyMData e` has
`PlugExprTreeObj` shape. -/
theorem plug_liveExprIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → LkExprEmptyMData e →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → PlugExprTreeObj o := by
  intro p e he heMd
  induction e generalizing p with
  | bvar n =>
    rcases he with ⟨np, hc, hn⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ro_liveNatIn_reach_shape hwf hn.1 q o hrc hq
  | fvar nm | mvar nm =>
    rcases he with ⟨np, hc, hnm⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ro_liveNameIn_reach_shape hwf hnm q o hrc hq
  | sort u =>
    rcases he with ⟨up, hc, hu⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ro_liveLevelIn_reach_shape hwf hu.1 q o hrc hq
  | const nm us =>
    rcases he with ⟨np, up, hc, hnm, hus⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ro_liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact liveLevelsIn_reach_shape hwf hus.1 q o hrc hq
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ihf hf heMd.1 q o hrc hq
      · exact iha ha heMd.2 q o hrc hq
  | lam nm ty bd _ iht ihb | forallE nm ty bd _ iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, ht, hb⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ro_liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact iht ht heMd.1 q o hrc hq
      · exact ihb hb heMd.2 q o hrc hq
  | letE nm ty val bd _ iht ihv ihb =>
    rcases he with ⟨np, tp, vp, bp, hc, hnm, ht, hv, hb⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ro_liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact iht ht heMd.1 q o hrc hq
      · exact ihv hv heMd.2.1 q o hrc hq
      · exact ihb hb heMd.2.2 q o hrc hq
  | lit l =>
    rcases he with ⟨lp, hc, hl⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact ro_liveLitIn_reach_shape hwf hl q o hrc hq
  | mdata md inner ihi =>
    rcases he with ⟨mp, ip, hc, hmdP, hi⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases heMd with ⟨rfl, _⟩
        have hmp1 : c = 1#64 := hmdP
        subst hmp1
        rcases ro_twoZoneReach_head_cases hrc with rfl | ⟨_, _, rfl, he', _⟩
        · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
        · rcases he' with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
            (rw [isTaggedScalar_one] at hns; cases hns)
      · exact ihi hi heMd.2 q o hrc hq
  | proj sn idx st ihs =>
    rcases he with ⟨sp, ip, stp, hc, hsn, hi, hst⟩; intro q o hr hq
    rcases ro_twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := ro_twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ro_liveNameIn_reach_shape hwf hsn q o hrc hq
      · exact ro_liveNatIn_reach_shape hwf hi q o hrc hq
      · exact ihs hst heMd q o hrc hq

/-- Splits `HeapReach H (fun p => R1 p ∨ R2 p) q` into `HeapReach H R1 q ∨ HeapReach H R2 q`. -/
theorem plug_heapReach_or_cases {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H (fun p => R1 p ∨ R2 p) q) : HeapReach H R1 q ∨ HeapReach H R2 q := by
  induction hr with
  | root h => exact h.elim (Or.inl ∘ TwoZoneReach.root) (Or.inr ∘ TwoZoneReach.root)
  | step _ hedge ih =>
    exact ih.elim (fun h => Or.inl (TwoZoneReach.step h hedge))
      (fun h => Or.inr (TwoZoneReach.step h hedge))


end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkObjGoodMpz
#assert_std3 lkHeapGoodMpz
#assert_std3 LkBadMpzRo
#assert_std3 LkMpzAllocClosedOn
#assert_std3 lkMpzAllocClosedOn_mono
#assert_std3 lkMpzAllocClosedOn_to_goodMpz_leOn
#assert_std3 plug_liveName_to_goodMpz
#assert_std3 plug_liveCInfo_to_goodMpz
#assert_std3 plug_liveCInfo_to_goodMpz_reach
#assert_std3 plug_twoZoneExt_split_goodMpz
#assert_std3 plug_liveNat_roOrBadMpz
#assert_std3 plug_liveNat_to_upNatAt
#assert_std3 plug_liveName_to_upNameAt
#assert_std3 lkRoNatToU64SafeSpec
#assert_std3 lkRoNatToU64SafeSpec_xfree
#assert_std3 lkRoNatToU64SafeSpec_mono
#assert_std3 lk_ro_nat_to_u64_safe_wp
#assert_std3 lkRoSizedBytesLenSafeSpec
#assert_std3 lkRoSizedBytesLenSafeSpec_xfree
#assert_std3 lkRoSizedBytesLenSafeSpec_mono
#assert_std3 lk_ro_sized_bytes_len_safe_wp
#assert_std3 lkRoSizedBytesCopySafeSpec
#assert_std3 lkRoSizedBytesCopySafeSpec_xfree
#assert_std3 lkRoSizedBytesCopySafeSpec_mono
#assert_std3 lk_ro_sized_bytes_copy_safe_wp
#assert_std3 lkScFastAppLitEqMr128Spec
#assert_std3 lkScFastAppLitEqMr128Spec_xfree
#assert_std3 lkScFastAppLitEqMr128Spec_mono
#assert_std3 lk_sc_fast_app_lit_eq_mr128_wp
#assert_std3 PlugExprTreeObj
#assert_std3 plug_liveExprIn_reach_shape
#assert_std3 plug_heapReach_or_cases

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
