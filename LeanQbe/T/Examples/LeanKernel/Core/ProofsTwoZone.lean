/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Logic.Bytes

/-!
# Two-Zone Determinism, `replace_cache`, & `expr_eq_fn` Soundness (`Core/ProofsTwoZone.lean`)

Zero-`sorry`, `<= std3` two-zone (`H_heap ∪ H_persist`) soundness proofs for `LK-2b`:
1. **Two-Zone Heap Validity, Determinism & Monotonicity** (`twoZoneWf_of_inv`,
   `lkName_realizes_det`, `lkLevel_realizes_det`, `lkExpr_realizes_det`,
   `lkExpr_realizes_mono`).
2. **16-Slot `replace_cache` Soundness** (`lkRepProbeLookup_sound`, `replaceCacheInv_empty`,
   `replaceCacheInv_set`, `replaceCacheInv_mono`) proving cache hits always return the exact pure
   substitution result under `LkTwoZoneInv = H_heap ∪ H_persist`.
3. **`expr_eq_fn` Soundness** (`lkExpr_eqWith_refl`, `lkExpr_equal_imp_eqv`,
   `lkExpr_eqWith_hash`, `lkExpr_eqWith_ptrEq`, `lkExpr_eqWith_psetHit`,
   `ptrPairSetEqInv_cons`) proving pointer equality, hash fast-fail, and `PtrPairSet` DAG
   memoization sound & complete against structural equality.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData

public section

/-! ## 1. Two-Zone (`H_heap ∪ H_persist`) Determinism & Monotonicity -/

/-- Two-zone disjointness predicate (part of `LkTwoZoneInv`). -/
@[expose] def TwoZoneDisjoint (H : LkHeapMap) (P : LkPersistMap) : Prop :=
  ∀ p, H p = none ∨ P p = none

/-- Combined two-zone heap validity (implied directly by `LkTwoZoneInv rt H P m`):
disjoint domains, and every mapped heap or persistent pointer is non-null and non-scalar! -/
@[expose] def TwoZoneWf (H : LkHeapMap) (P : LkPersistMap) : Prop :=
  TwoZoneDisjoint H P ∧
  (∀ p e, H p = some e → p ≠ 0#64 ∧ isTaggedScalar p = false) ∧
  (∀ p po, P p = some po → p ≠ 0#64 ∧ isTaggedScalar p = false)

/-- Root-scoped heap-extension relation preserving object tags, `m_other`, and payloads only on
addresses in `S` (allowing `lk_dec` to reclaim dead temporary allocations outside `S` without
breaking `Realizes` on live roots). -/
@[expose] def LkHeapMonoOn (S : BitVec 64 → Prop) (H H' : LkHeapMap) : Prop :=
  ∀ p e, S p → H p = some e → ∃ e', H' p = some e' ∧
    e'.hdr.tag = e.hdr.tag ∧ e'.hdr.other = e.hdr.other ∧ e'.pay = e.pay

/-- Heap-extension relation preserving all existing object tags, `m_other`, and payloads
(special case of `LkHeapMonoOn (fun _ => True)`, allowing fresh allocations and refcount updates,
matching `lk_inc`/`lk_alloc_ctor`). -/
@[expose] def LkHeapMono (H H' : LkHeapMap) : Prop :=
  ∀ p e, H p = some e → ∃ e', H' p = some e' ∧
    e'.hdr.tag = e.hdr.tag ∧ e'.hdr.other = e.hdr.other ∧ e'.pay = e.pay

/-- One-step child edge in `(H, P)` from a constructor or array node `p` to an embedded child
pointer `q`. -/
@[expose] def TwoZoneEdge (H : LkHeapMap) (P : LkPersistMap) (p q : BitVec 64) : Prop :=
  (∃ tag objs sc, LkTwoZoneCtor H P p tag objs sc ∧ q ∈ objs) ∨
  (∃ elems, LkArrayPtrs H P elems p ∧ q ∈ elems)

/-- `S` is closed under all child pointer edges in `(H, P)` (e.g., `TwoZoneReach H P roots` or
`fun _ => True`). -/
@[expose] def TwoZoneClosed (H : LkHeapMap) (P : LkPersistMap) (S : BitVec 64 → Prop) : Prop :=
  ∀ p q, S p → TwoZoneEdge H P p q → S q

/-- Reflexive-transitive reachability from a root set `R` along two-zone child edges. -/
inductive TwoZoneReach (H : LkHeapMap) (P : LkPersistMap) (R : BitVec 64 → Prop) :
    BitVec 64 → Prop where
  | root {p} : R p → TwoZoneReach H P R p
  | step {p q} : TwoZoneReach H P R p → TwoZoneEdge H P p q → TwoZoneReach H P R q

/-- Persistent-zone graph closure (`P0-2`): no object in `H_persist` points into mutable
`H_heap`, ruling out dangling `H_persist → H_heap` pointers after `lk_dec`. -/
@[expose] def TwoZonePersistClosed (H : LkHeapMap) (P : LkPersistMap) : Prop :=
  ∀ p q, P p ≠ none → TwoZoneEdge H P p q → H q = none

theorem lkHeapMonoOn_of_mono {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapMono H H') : LkHeapMonoOn S H H' :=
  fun p e _ he => hm p e he

theorem lkHeapMono_iff_monoOn_true {H H' : LkHeapMap} :
    LkHeapMono H H' ↔ LkHeapMonoOn (fun _ => True) H H' :=
  ⟨fun hm => lkHeapMonoOn_of_mono hm, fun hm p e he => hm p e trivial he⟩

theorem lkHeapMonoOn_refl (S : BitVec 64 → Prop) (H : LkHeapMap) : LkHeapMonoOn S H H :=
  fun _ e _ he => ⟨e, he, rfl, rfl, rfl⟩

theorem lkHeapMonoOn_trans {S : BitVec 64 → Prop} {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapMonoOn S H1 H2) (h23 : LkHeapMonoOn S H2 H3) : LkHeapMonoOn S H1 H3 := by
  intro p e hS he1
  obtain ⟨e2, he2, ht2, ho2, hp2⟩ := h12 p e hS he1
  obtain ⟨e3, he3, ht3, ho3, hp3⟩ := h23 p e2 hS he2
  exact ⟨e3, he3, ht3.trans ht2, ho3.trans ho2, hp3.trans hp2⟩

theorem lkHeapMonoOn_anti {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (hm : LkHeapMonoOn S H H') : LkHeapMonoOn S' H H' :=
  fun p e hS' he => hm p e (hsub p hS') he

theorem lkHeapMonoOn_erase_outside {S : BitVec 64 → Prop} {H : LkHeapMap} {q : BitVec 64}
    (hnot : ¬ S q) : LkHeapMonoOn S H (LkHeapMap.erase H q) := by
  intro p e hS he
  have hne : p ≠ q := fun h => hnot (h ▸ hS)
  refine ⟨e, ?_, rfl, rfl, rfl⟩
  simp [LkHeapMap.erase, hne, he]

theorem lkHeapMonoOn_insert_outside {S : BitVec 64 → Prop} {H : LkHeapMap}
    {q : BitVec 64} {obj : LkHeapObj} (hnot : ¬ S q) :
    LkHeapMonoOn S H (LkHeapMap.insert H q obj) := by
  intro p e hS he
  have hne : p ≠ q := fun h => hnot (h ▸ hS)
  refine ⟨e, ?_, rfl, rfl, rfl⟩
  simp [LkHeapMap.insert, hne, he]

theorem twoZoneClosed_true (H : LkHeapMap) (P : LkPersistMap) :
    TwoZoneClosed H P (fun _ => True) :=
  fun _ _ _ _ => trivial

theorem twoZoneClosed_reach (H : LkHeapMap) (P : LkPersistMap) (R : BitVec 64 → Prop) :
    TwoZoneClosed H P (TwoZoneReach H P R) :=
  fun _ _ hp he => TwoZoneReach.step hp he

theorem twoZoneClosed_union {H : LkHeapMap} {P : LkPersistMap} {S1 S2 : BitVec 64 → Prop}
    (h1 : TwoZoneClosed H P S1) (h2 : TwoZoneClosed H P S2) :
    TwoZoneClosed H P (fun p => S1 p ∨ S2 p) := by
  intro p q hp he
  rcases hp with hp1 | hp2
  · exact Or.inl (h1 p q hp1 he)
  · exact Or.inr (h2 p q hp2 he)

theorem twoZoneWf_of_inv {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    (hinv : LkTwoZoneInv rt H P m) : TwoZoneWf H P := by
  obtain ⟨hdisj, hsep⟩ := hinv
  obtain ⟨m1, m2, _, _, hH, hP⟩ := sep_iff.mp hsep
  rcases hH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfH, _, _⟩
  rcases hP with ⟨_, _, _, hwfP, _⟩
  refine ⟨hdisj, fun p e he => ?_, fun p po hpo => ?_⟩
  · have h := hwfH p e (Or.inl he); exact ⟨h.1, h.2.1⟩
  · have h := hwfP p po hpo; exact ⟨h.1, h.2.1⟩

private theorem scalarToBytes_i64_inj {a b : BitVec 64}
    (h : scalarToBytes i64 a = scalarToBytes i64 b) : a = b := by
  have h1 := congrArg (scalarFromBytes i64) h
  rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h1

private theorem scalarToBytes_i32_inj {a b : BitVec 32}
    (h : scalarToBytes i32 a = scalarToBytes i32 b) : a = b := by
  have h1 := congrArg (scalarFromBytes i32) h
  rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h1

private theorem flatMap_scalarToBytes_i64_inj :
    ∀ {xs ys : List (BitVec 64)} {s1 s2 : List UInt8},
      xs.length = ys.length →
      xs.flatMap (scalarToBytes i64) ++ s1 = ys.flatMap (scalarToBytes i64) ++ s2 →
      xs = ys ∧ s1 = s2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, s1, s2, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    have h8 : (scalarToBytes i64 x).length = (scalarToBytes i64 y).length := by
      simp [scalarToBytes_length]
    have hsplit := List.append_inj h h8
    have hxy := scalarToBytes_i64_inj hsplit.1
    have hrest := flatMap_scalarToBytes_i64_inj (by simpa using hlen) hsplit.2
    exact ⟨by rw [hxy, hrest.1], hrest.2⟩

theorem lkTwoZoneCtor_det {H : LkHeapMap} {P : LkPersistMap} (hdisj : TwoZoneDisjoint H P)
    {p : BitVec 64} {t1 t2 : Nat} {o1 o2 : List (BitVec 64)} {s1 s2 : List UInt8}
    (h1 : LkTwoZoneCtor H P p t1 o1 s1) (h2 : LkTwoZoneCtor H P p t2 o2 s2) :
    t1 = t2 ∧ o1 = o2 ∧ (s1.length = s2.length → s1 = s2) := by
  rcases h1 with ⟨_, _, ⟨e1, he1, ht1, _, hp1⟩ | ⟨po1, hpo1, ht1, ho1, pad1, hpb1⟩⟩ <;>
  rcases h2 with ⟨_, _, ⟨e2, he2, ht2, _, hp2⟩ | ⟨po2, hpo2, ht2, ho2, pad2, hpb2⟩⟩
  · rw [he1] at he2; cases he2
    rw [hp1] at hp2; cases hp2
    exact ⟨ht1.symm.trans ht2, rfl, fun _ => rfl⟩
  · rcases hdisj p with hn | hn <;> simp_all
  · rcases hdisj p with hn | hn <;> simp_all
  · rw [hpo1] at hpo2; cases hpo2
    have hlen : o1.length = o2.length := ho1.symm.trans ho2
    have heq : o1.flatMap (scalarToBytes i64) ++ (s1 ++ pad1) =
        o2.flatMap (scalarToBytes i64) ++ (s2 ++ pad2) := by
      simpa [List.append_assoc] using hpb1.symm.trans hpb2
    have hsplit := flatMap_scalarToBytes_i64_inj hlen heq
    refine ⟨ht1.symm.trans ht2, hsplit.1, fun hslen => (List.append_inj hsplit.2 hslen).1⟩

private theorem isTaggedScalar_lkBox (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
        (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
      simp [BitVec.getLsbD_and, hj]
  rw [h1]; rfl

theorem lkStringRealizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {b1 b2 : List UInt8}
    (h1 : LkStringRealizes H P p b1) (h2 : LkStringRealizes H P p b2) : b1 = b2 := by
  rcases h1 with
    ⟨_, _, hl1, ⟨e1, s1, c1, u1, he1, _, hp1, _⟩ | ⟨po1, c1, u1, pad1, hpo1, _, hpb1⟩⟩ <;>
  rcases h2 with ⟨_, _, hl2, ⟨e2, s2, c2, u2, he2, _, hp2, _⟩ | ⟨po2, c2, u2, pad2, hpo2, _, hpb2⟩⟩
  · rw [he1] at he2; cases he2
    have heq := hp1.symm.trans hp2
    injection heq with _ _ _ hbs
    exact List.append_cancel_right hbs
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hpo1] at hpo2; cases hpo2
    have heq : scalarToBytes i64 (BitVec.ofNat 64 (b1.length + 1)) ++
        (scalarToBytes i64 (BitVec.ofNat 64 c1) ++
         (scalarToBytes i64 (BitVec.ofNat 64 u1) ++ (b1 ++ (0 :: pad1)))) =
        scalarToBytes i64 (BitVec.ofNat 64 (b2.length + 1)) ++
        (scalarToBytes i64 (BitVec.ofNat 64 c2) ++
         (scalarToBytes i64 (BitVec.ofNat 64 u2) ++ (b2 ++ (0 :: pad2)))) := by
      simpa [List.append_assoc] using hpb1.symm.trans hpb2
    have h8 : (scalarToBytes i64 (BitVec.ofNat 64 (b1.length + 1))).length =
              (scalarToBytes i64 (BitVec.ofNat 64 (b2.length + 1))).length := by
      simp [scalarToBytes_length]
    have hs1 := List.append_inj heq h8
    have hsz := congrArg BitVec.toNat (scalarToBytes_i64_inj hs1.1)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hsz
    have hblen : b1.length = b2.length := by omega
    have hs2 := List.append_inj hs1.2 (by simp [scalarToBytes_length])
    have hs3 := List.append_inj hs2.2 (by simp [scalarToBytes_length])
    exact (List.append_inj hs3.2 hblen).1

private theorem lkUnbox_lkBox_small {n : Nat} (hn : n ≤ lkMaxSmallNat) :
    (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
  unfold lkMaxSmallNat at hn
  unfold lkUnbox lkBox
  have h1 : ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
      simp [show (2 * n + 1) % 2 = 1 by omega]
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
        (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        hj, Bool.or_false, hi, show j < 64 by omega, show ¬ (j + 1 < 1) by omega,
        show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
      rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
  rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

theorem lkNatTwoZone_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {n1 n2 : Nat}
    (h1 : LkNatTwoZone H P p n1) (h2 : LkNatTwoZone H P p n2) : n1 = n2 := by
  rcases h1 with (⟨hl1, hp1⟩ | ⟨_, e1, _, _, _, l1, _, he1, _, hpay1, _, _, _, _, hv1⟩) |
      ⟨_, _, hns1, po1, hpo1, _, _, _, _, l1, _, _, _, _, _, _, hv1, hml1, _⟩ <;>
  rcases h2 with (⟨hl2, hp2⟩ | ⟨_, e2, _, _, _, l2, _, he2, _, hpay2, _, _, _, _, hv2⟩) |
      ⟨_, _, hns2, po2, hpo2, _, _, _, _, l2, _, _, _, _, _, _, hv2, hml2, _⟩
  · have h := congrArg (fun x => (lkUnbox x).toNat) (hp1.symm.trans hp2)
    rwa [lkUnbox_lkBox_small hl1, lkUnbox_lkBox_small hl2] at h
  · have hns := (hwf.2.1 p e2 he2).2; rw [hp1, isTaggedScalar_lkBox] at hns; cases hns
  · rw [hp1, isTaggedScalar_lkBox] at hns2; cases hns2
  · have hns := (hwf.2.1 p e1 he1).2; rw [hp2, isTaggedScalar_lkBox] at hns; cases hns
  · rw [he1] at he2; cases he2; rw [hpay1] at hpay2; cases hpay2; rw [← hv1, hv2]
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hp2, isTaggedScalar_lkBox] at hns1; cases hns1
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hpo1] at hpo2; cases hpo2
    have hl : l1 = l2 := by
      have h := hml1.symm.trans hml2
      injection h with hp; exact congrArg Prod.snd hp
    rw [← hv1, hl, hv2]

private theorem bv32_ofInt_toInt_exact {z : Int} (hlo : lkMinSmallInt ≤ z)
    (hhi : z ≤ lkMaxSmallInt) : (BitVec.ofInt 32 z).toInt = z := by
  unfold lkMinSmallInt at hlo; unfold lkMaxSmallInt at hhi
  rw [BitVec.toInt_ofInt]
  change z.bmod (2 ^ 32) = z
  have h1 : -(2 ^ 32 / 2 : Int) ≤ z := by omega
  have h2 : z < (2 ^ 32 + 1) / 2 := by omega
  exact Int.bmod_eq_of_le h1 h2

private theorem lkBox_ofInt32_inj {z1 z2 : Int}
    (h1lo : lkMinSmallInt ≤ z1) (h1hi : z1 ≤ lkMaxSmallInt)
    (h2lo : lkMinSmallInt ≤ z2) (h2hi : z2 ≤ lkMaxSmallInt)
    (heq : lkBox ((BitVec.ofInt 32 z1).setWidth 64) =
           lkBox ((BitVec.ofInt 32 z2).setWidth 64)) : z1 = z2 := by
  have hlt1 : ((BitVec.ofInt 32 z1).setWidth 64).toNat ≤ lkMaxSmallNat := by
    rw [BitVec.toNat_setWidth]; unfold lkMaxSmallNat; have := (BitVec.ofInt 32 z1).isLt; omega
  have hlt2 : ((BitVec.ofInt 32 z2).setWidth 64).toNat ≤ lkMaxSmallNat := by
    rw [BitVec.toNat_setWidth]; unfold lkMaxSmallNat; have := (BitVec.ofInt 32 z2).isLt; omega
  have h1 : (BitVec.ofInt 32 z1).setWidth 64 =
      BitVec.ofNat 64 ((BitVec.ofInt 32 z1).setWidth 64).toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
  have h2 : (BitVec.ofInt 32 z2).setWidth 64 =
      BitVec.ofNat 64 ((BitVec.ofInt 32 z2).setWidth 64).toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
  have hunbox := congrArg (fun x => (lkUnbox x).toNat) heq
  rw [h1, h2, lkUnbox_lkBox_small hlt1, lkUnbox_lkBox_small hlt2] at hunbox
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := (BitVec.ofInt 32 z1).isLt; omega),
    Nat.mod_eq_of_lt (by have := (BitVec.ofInt 32 z2).isLt; omega)] at hunbox
  have hbv : BitVec.ofInt 32 z1 = BitVec.ofInt 32 z2 := BitVec.eq_of_toNat_eq hunbox
  have hti := congrArg BitVec.toInt hbv
  rwa [bv32_ofInt_toInt_exact h1lo h1hi, bv32_ofInt_toInt_exact h2lo h2hi] at hti

private theorem lkMpzIntSize_toInt (z : Int) {len : Nat} (hpos : 0 < len) (hlt : len < 2 ^ 31) :
    (lkMpzIntSize z len).toInt = if z < 0 then -(len : Int) else (len : Int) := by
  unfold lkMpzIntSize
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    exact bv32_ofInt_toInt_exact (by unfold lkMinSmallInt; omega) (by unfold lkMaxSmallInt; omega)
  · simp only [hneg, ↓reduceIte]
    have hof : BitVec.ofNat 32 len = BitVec.ofInt 32 (len : Int) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.toNat_emod (by omega) (by decide)]
      simp
    rw [hof]
    exact bv32_ofInt_toInt_exact (by unfold lkMinSmallInt; omega) (by unfold lkMaxSmallInt; omega)

private theorem int_eq_of_natAbs_and_mpzSize {z1 z2 : Int} {len : Nat}
    (hpos : 0 < len) (hlt : len < 2 ^ 31)
    (habs : z1.natAbs = z2.natAbs) (hsz : lkMpzIntSize z1 len = lkMpzIntSize z2 len) :
    z1 = z2 := by
  have hti := congrArg BitVec.toInt hsz
  rw [lkMpzIntSize_toInt z1 hpos hlt, lkMpzIntSize_toInt z2 hpos hlt] at hti
  by_cases h1 : z1 < 0 <;> by_cases h2 : z2 < 0 <;> simp [h1, h2] at hti <;> omega

theorem lkIntTwoZone_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {z1 z2 : Int}
    (h1 : LkIntTwoZone H P p z1) (h2 : LkIntTwoZone H P p z2) : z1 = z2 := by
  rcases h1 with ⟨h1lo, h1hi, hp1⟩ |
      ⟨_, _, hns1,
       ⟨e1, ma1, ms1, md1, l1, lc1, he1, _, hpay1, _, hpos1, hlt1, hms1, _, hv1⟩ |
       ⟨po1, ma1, ms1, md1, l1, pad1, hpo1, _, _, hpos1, hlt1, hms1, _, hv1, hml1, hpb1⟩⟩ <;>
  rcases h2 with ⟨h2lo, h2hi, hp2⟩ |
      ⟨_, _, hns2,
       ⟨e2, ma2, ms2, md2, l2, lc2, he2, _, hpay2, _, hpos2, hlt2, hms2, _, hv2⟩ |
       ⟨po2, ma2, ms2, md2, l2, pad2, hpo2, _, _, hpos2, hlt2, hms2, _, hv2, hml2, hpb2⟩⟩
  · exact lkBox_ofInt32_inj h1lo h1hi h2lo h2hi (hp1.symm.trans hp2)
  · rw [hp1, isTaggedScalar_lkBox] at hns2; cases hns2
  · rw [hp1, isTaggedScalar_lkBox] at hns2; cases hns2
  · rw [hp2, isTaggedScalar_lkBox] at hns1; cases hns1
  · rw [he1] at he2; cases he2; rw [hpay1] at hpay2; cases hpay2
    exact int_eq_of_natAbs_and_mpzSize hpos1 hlt1 (hv1.symm.trans hv2) (hms1.symm.trans hms2)
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hp2, isTaggedScalar_lkBox] at hns1; cases hns1
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hpo1] at hpo2; cases hpo2
    have hl : l1 = l2 := by
      have h := hml1.symm.trans hml2
      injection h with hp; exact congrArg Prod.snd hp
    subst hl
    have heq : scalarToBytes i32 ma1 ++ (scalarToBytes i32 ms1 ++
        (scalarToBytes i64 md1 ++ pad1)) =
        scalarToBytes i32 ma2 ++ (scalarToBytes i32 ms2 ++
        (scalarToBytes i64 md2 ++ pad2)) := by
      simpa [List.append_assoc] using hpb1.symm.trans hpb2
    have hs1 := List.append_inj heq (by simp [scalarToBytes_length])
    have hs2 := List.append_inj hs1.2 (by simp [scalarToBytes_length])
    have hmsEq : ms1 = ms2 := scalarToBytes_i32_inj hs2.1
    exact int_eq_of_natAbs_and_mpzSize hpos1 hlt1 (hv1.symm.trans hv2)
      (hms1.symm.trans (hmsEq.trans hms2))

theorem lkArrayPtrs_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {e1 e2 : List (BitVec 64)}
    (h1 : LkArrayPtrs H P e1 p) (h2 : LkArrayPtrs H P e2 p) : e1 = e2 := by
  rcases h1 with ⟨_, _, ⟨o1, c1, ho1, _, hp1⟩ | ⟨po1, c1, pad1, hpo1, _, hl1, hpb1⟩⟩ <;>
  rcases h2 with ⟨_, _, ⟨o2, c2, ho2, _, hp2⟩ | ⟨po2, c2, pad2, hpo2, _, hl2, hpb2⟩⟩
  · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rcases hwf.1 p with hn | hn <;> simp_all
  · rw [hpo1] at hpo2; cases hpo2
    have heq : scalarToBytes i64 (BitVec.ofNat 64 e1.length) ++
        (scalarToBytes i64 (BitVec.ofNat 64 c1) ++ (e1.flatMap (scalarToBytes i64) ++ pad1)) =
        scalarToBytes i64 (BitVec.ofNat 64 e2.length) ++
        (scalarToBytes i64 (BitVec.ofNat 64 c2) ++ (e2.flatMap (scalarToBytes i64) ++ pad2)) := by
      simpa [List.append_assoc] using hpb1.symm.trans hpb2
    have hs1 := List.append_inj heq (by simp [scalarToBytes_length])
    have hlen := congrArg BitVec.toNat (scalarToBytes_i64_inj hs1.1)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hlen
    have hs2 := List.append_inj hs1.2 (by simp [scalarToBytes_length])
    exact (flatMap_scalarToBytes_i64_inj hlen hs2.2).1

theorem lkName_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkName}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  induction a generalizing b p with
  | anonymous =>
    cases b with
    | anonymous => rfl
    | str _ _ | num _ _ => rcases hb with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [ha] at hns; cases hns
  | str p1 s1 ih =>
    cases b with
    | anonymous => rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
    | str p2 s2 =>
      rcases ha with ⟨pp1, sp1, hc1, hp1, hs1⟩; rcases hb with ⟨pp2, sp2, hc2, hp2, hs2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ih hp1 (ho.1 ▸ hp2), lkStringRealizes_det hwf hs1 (ho.2 ▸ hs2)]
    | num _ _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | num p1 n1 ih =>
    cases b with
    | anonymous => rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
    | str _ _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | num p2 n2 =>
      rcases ha with ⟨pp1, np1, hc1, hp1, hn1⟩; rcases hb with ⟨pp2, np2, hc2, hp2, hn2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ih hp1 (ho.1 ▸ hp2), lkNatTwoZone_det hwf hn1 (ho.2 ▸ hn2)]

theorem lkLevel_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkLevel}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  induction a generalizing b p with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ | param _ | mvar _ =>
      rcases hb with ⟨_, ⟨_, hns, _⟩, _⟩; rw [ha] at hns; cases hns
    | max _ _ | imax _ _ =>
      rcases hb with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [ha] at hns; cases hns
  | succ u1 ih =>
    cases b with
    | zero => rcases ha with ⟨_, ⟨_, hns, _⟩, _⟩; rw [hb] at hns; cases hns
    | succ u2 =>
      rcases ha with ⟨up1, hc1, hu1⟩; rcases hb with ⟨up2, hc2, hu2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ih hu1 (ho ▸ hu2)]
    | max _ _ | imax _ _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | param _ | mvar _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | max u1 v1 ihu ihv =>
    cases b with
    | zero => rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
    | max u2 v2 =>
      rcases ha with ⟨up1, vp1, hc1, hu1, hv1⟩; rcases hb with ⟨up2, vp2, hc2, hu2, hv2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ihu hu1 (ho.1 ▸ hu2), ihv hv1 (ho.2 ▸ hv2)]
    | succ _ | param _ | mvar _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, hc2, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | imax _ _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | imax u1 v1 ihu ihv =>
    cases b with
    | zero => rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
    | imax u2 v2 =>
      rcases ha with ⟨up1, vp1, hc1, hu1, hv1⟩; rcases hb with ⟨up2, vp2, hc2, hu2, hv2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [ihu hu1 (ho.1 ▸ hu2), ihv hv1 (ho.2 ▸ hv2)]
    | succ _ | param _ | mvar _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, hc2, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | max _ _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | param n1 =>
    cases b with
    | zero => rcases ha with ⟨_, ⟨_, hns, _⟩, _⟩; rw [hb] at hns; cases hns
    | param n2 =>
      rcases ha with ⟨np1, hc1, hn1⟩; rcases hb with ⟨np2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [lkName_realizes_det hwf hn1 (ho ▸ hn2)]
    | succ _ | mvar _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | max _ _ | imax _ _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | mvar n1 =>
    cases b with
    | zero => rcases ha with ⟨_, ⟨_, hns, _⟩, _⟩; rw [hb] at hns; cases hns
    | mvar n2 =>
      rcases ha with ⟨np1, hc1, hn1⟩; rcases hb with ⟨np2, hc2, hn2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [lkName_realizes_det hwf hn1 (ho ▸ hn2)]
    | succ _ | param _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | max _ _ | imax _ _ =>
      rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega

theorem lkListRealizes_det {α : Type} {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {R : α → BitVec 64 → Prop} (hR : ∀ p a b, R a p → R b p → a = b)
    {p : BitVec 64} {xs ys : List α}
    (hx : LkListRealizes H P R xs p) (hy : LkListRealizes H P R ys p) : xs = ys := by
  induction xs generalizing ys p with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => rcases hy with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hx] at hns; cases hns
  | cons a xs ih =>
    cases ys with
    | nil => rcases hx with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hy] at hns; cases hns
    | cons b ys =>
      rcases hx with ⟨hp1, tp1, hc1, ha, hxs⟩
      rcases hy with ⟨hp2, tp2, hc2, hb, hys⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [hR hp1 a b ha (ho.1 ▸ hb), ih hxs (ho.2 ▸ hys)]

theorem lkLiteral_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkLiteral}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  cases a <;> cases b
  · rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkNatTwoZone_det hwf h1 (ho ▸ h2)]
  · rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  · rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, hc2, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  · rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkStringRealizes_det hwf h1 (ho ▸ h2)]

private theorem lkBinderInfo_toU8_inj {a b : LkBinderInfo}
    (h : a.toU8.toNat.toUInt8 = b.toU8.toNat.toUInt8) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [LkBinderInfo.toU8] at h)

private def lkDataValueTag : LkDataValue → Nat
  | .ofString _ => 0 | .ofBool _ => 1 | .ofName _ => 2
  | .ofNat _ => 3 | .ofInt _ => 4 | .ofSyntax _ => 5

private theorem lkDataValue_realizes_tag {H : LkHeapMap} {P : LkPersistMap} {p : BitVec 64}
    {v : LkDataValue} (h : v.Realizes H P p) :
    ∃ objs sc, LkTwoZoneCtor H P p (lkDataValueTag v) objs sc := by
  cases v with
  | ofString _ | ofName _ | ofNat _ | ofInt _ | ofSyntax _ =>
    rcases h with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | ofBool _ => exact ⟨_, _, h⟩

theorem lkSubstringRaw_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkSubstringRaw}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  rcases a with ⟨s1, b1, e1⟩; rcases b with ⟨s2, b2, e2⟩
  rcases ha with ⟨sp1, bp1, ep1, hc1, hs1, hb1, he1⟩
  rcases hb with ⟨sp2, bp2, ep2, hc2, hs2, hb2, he2⟩
  obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  simp only [List.cons.injEq, and_true] at ho
  rw [lkStringRealizes_det hwf hs1 (ho.1 ▸ hs2),
    lkNatTwoZone_det hwf hb1 (ho.2.1 ▸ hb2),
    lkNatTwoZone_det hwf he1 (ho.2.2 ▸ he2)]

theorem lkSourceInfo_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkSourceInfo}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  cases a with
  | original l1 p1 t1 e1 =>
    cases b with
    | original l2 p2 t2 e2 =>
      rcases ha with ⟨lp1, pp1, tp1, ep1, hc1, hl1, hp1, ht1, he1⟩
      rcases hb with ⟨lp2, pp2, tp2, ep2, hc2, hl2, hp2, ht2, he2⟩
      obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      rw [lkSubstringRaw_realizes_det hwf hl1 (ho.1 ▸ hl2),
        lkNatTwoZone_det hwf hp1 (ho.2.1 ▸ hp2),
        lkSubstringRaw_realizes_det hwf ht1 (ho.2.2.1 ▸ ht2),
        lkNatTwoZone_det hwf he1 (ho.2.2.2 ▸ he2)]
    | synthetic _ _ _ =>
      rcases ha with ⟨_, _, _, _, hc1, _, _, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | none => rcases ha with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [hb] at hns; cases hns
  | synthetic p1 e1 c1 =>
    cases b with
    | original _ _ _ _ =>
      rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, _, _, hc2, _, _, _, _⟩
      have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
    | synthetic p2 e2 c2 =>
      rcases ha with ⟨pp1, ep1, hc1, hp1, he1⟩; rcases hb with ⟨pp2, ep2, hc2, hp2, he2⟩
      obtain ⟨_, ho, hs⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
      simp only [List.cons.injEq, and_true] at ho
      have hsc := hs rfl
      have hcEq : c1 = c2 := by cases c1 <;> cases c2 <;> simp_all
      rw [lkNatTwoZone_det hwf hp1 (ho.1 ▸ hp2), lkNatTwoZone_det hwf he1 (ho.2 ▸ he2), hcEq]
    | none => rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
  | none =>
    cases b with
    | none => rfl
    | original _ _ _ _ =>
      rcases hb with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [ha] at hns; cases hns
    | synthetic _ _ _ => rcases hb with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [ha] at hns; cases hns

theorem lkSyntaxPreresolved_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkSyntaxPreresolved}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  cases a <;> cases b
  · rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf h1 (ho ▸ h2)]
  · rcases ha with ⟨_, hc1, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  · rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, hc2, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  · rcases ha with ⟨np1, fp1, hc1, hn1, hf1⟩; rcases hb with ⟨np2, fp2, hc2, hn2, hf2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hfEq := lkListRealizes_det (R := fun bs q => LkStringRealizes H P q bs) hwf
      (fun _ _ _ h1 h2 => lkStringRealizes_det hwf h1 h2) hf1 (ho.2 ▸ hf2)
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), hfEq]

mutual
theorem lkSyntax_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} : ∀ {a b : LkSyntax}, a.Realizes H P p → b.Realizes H P p → a = b
  | .missing, .missing, _, _ => rfl
  | .missing, .node _ _ _, ha, hb => by
    rcases hb with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [ha] at hns; cases hns
  | .missing, .atom _ _, ha, hb => by
    rcases hb with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [ha] at hns; cases hns
  | .missing, .ident _ _ _ _, ha, hb => by
    rcases hb with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [ha] at hns; cases hns
  | .node _ _ _, .missing, ha, hb => by
    rcases ha with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [hb] at hns; cases hns
  | .atom _ _, .missing, ha, hb => by
    rcases ha with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hb] at hns; cases hns
  | .ident _ _ _ _, .missing, ha, hb => by
    rcases ha with ⟨_, _, _, _, ⟨_, hns, _⟩, _, _, _, _⟩; rw [hb] at hns; cases hns
  | .node i1 k1 as1, .node i2 k2 as2, ha, hb => by
    rcases ha with ⟨ip1, kp1, ap1, es1, hc1, hi1, hk1, ha1, hl1⟩
    rcases hb with ⟨ip2, kp2, ap2, es2, hc2, hi2, hk2, ha2, hl2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hes : es1 = es2 := lkArrayPtrs_det hwf ha1 (ho.2.2 ▸ ha2)
    rw [lkSourceInfo_realizes_det hwf hi1 (ho.1 ▸ hi2),
      lkName_realizes_det hwf hk1 (ho.2.1 ▸ hk2),
      lkSyntax_realizesList_det hwf hl1 (hes ▸ hl2)]
  | .node _ _ _, .atom _ _, ha, hb => by
    rcases ha with ⟨_, _, _, _, hc1, _, _, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .node _ _ _, .ident _ _ _ _, ha, hb => by
    rcases ha with ⟨_, _, _, _, hc1, _, _, _, _⟩; rcases hb with ⟨_, _, _, _, hc2, _, _, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .atom _ _, .node _ _ _, ha, hb => by
    rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, _, _, hc2, _, _, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .atom i1 v1, .atom i2 v2, ha, hb => by
    rcases ha with ⟨ip1, vp1, hc1, hi1, hv1⟩; rcases hb with ⟨ip2, vp2, hc2, hi2, hv2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkSourceInfo_realizes_det hwf hi1 (ho.1 ▸ hi2),
      lkStringRealizes_det hwf hv1 (ho.2 ▸ hv2)]
  | .atom _ _, .ident _ _ _ _, ha, hb => by
    rcases ha with ⟨_, _, hc1, _, _⟩; rcases hb with ⟨_, _, _, _, hc2, _, _, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .ident _ _ _ _, .node _ _ _, ha, hb => by
    rcases ha with ⟨_, _, _, _, hc1, _, _, _, _⟩; rcases hb with ⟨_, _, _, _, hc2, _, _, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .ident _ _ _ _, .atom _ _, ha, hb => by
    rcases ha with ⟨_, _, _, _, hc1, _, _, _, _⟩; rcases hb with ⟨_, _, hc2, _, _⟩
    have := (lkTwoZoneCtor_det hwf.1 hc1 hc2).1; omega
  | .ident i1 r1 v1 p1, .ident i2 r2 v2 p2, ha, hb => by
    rcases ha with ⟨ip1, rp1, vp1, pp1, hc1, hi1, hr1, hv1, hp1⟩
    rcases hb with ⟨ip2, rp2, vp2, pp2, hc2, hi2, hr2, hv2, hp2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hpEq := lkListRealizes_det (R := LkSyntaxPreresolved.Realizes H P) hwf
      (fun _ _ _ h1 h2 => lkSyntaxPreresolved_realizes_det hwf h1 h2) hp1 (ho.2.2.2 ▸ hp2)
    rw [lkSourceInfo_realizes_det hwf hi1 (ho.1 ▸ hi2),
      lkSubstringRaw_realizes_det hwf hr1 (ho.2.1 ▸ hr2),
      lkName_realizes_det hwf hv1 (ho.2.2.1 ▸ hv2), hpEq]

theorem lkSyntax_realizesList_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P) :
    ∀ {xs ys : List LkSyntax} {ps : List (BitVec 64)},
      LkSyntax.RealizesList H P xs ps → LkSyntax.RealizesList H P ys ps → xs = ys
  | [], [], [], _, _ => rfl
  | _ :: _, _, [], ha, _ => by cases ha
  | _, _ :: _, [], _, hb => by cases hb
  | [], _, _ :: _, ha, _ => by cases ha
  | _, [], _ :: _, _, hb => by cases hb
  | x :: xs, y :: ys, p :: ps, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    rw [lkSyntax_realizes_det hwf hx hy, lkSyntax_realizesList_det hwf hxs hys]
end

theorem lkDataValue_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkDataValue}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  have htag : lkDataValueTag a = lkDataValueTag b := by
    obtain ⟨_, _, ca⟩ := lkDataValue_realizes_tag ha
    obtain ⟨_, _, cb⟩ := lkDataValue_realizes_tag hb
    exact (lkTwoZoneCtor_det hwf.1 ca cb).1
  cases a with
  | ofString s1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkStringRealizes_det hwf h1 (ho ▸ h2)]
  | ofBool b1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rename_i b2
    obtain ⟨_, _, hs⟩ := lkTwoZoneCtor_det hwf.1 ha hb
    have h1 := hs rfl; cases b1 <;> cases b2 <;> simp_all
  | ofName n1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf h1 (ho ▸ h2)]
  | ofNat n1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkNatTwoZone_det hwf h1 (ho ▸ h2)]
  | ofInt z1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkIntTwoZone_det hwf h1 (ho ▸ h2)]
  | ofSyntax s1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    rcases ha with ⟨p1, hc1, h1⟩; rcases hb with ⟨p2, hc2, h2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkSyntax_realizes_det hwf h1 (ho ▸ h2)]

private def lkExprTag : LkExpr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4
  | .app _ _ => 5 | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8
  | .lit _ => 9 | .mdata _ _ => 10 | .proj _ _ _ => 11

private theorem lkExpr_realizes_tag {H : LkHeapMap} {P : LkPersistMap} {p : BitVec 64} {e : LkExpr}
    (h : e.Realizes H P p) :
    ∃ objs scalars, LkTwoZoneCtor H P p (lkExprTag e) objs scalars := by
  cases e with
  | bvar _ => rcases h with ⟨_, hc, _, _⟩; exact ⟨_, _, hc⟩
  | fvar _ | mvar _ | lit _ => rcases h with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | sort _ => rcases h with ⟨_, hc, _, _⟩; exact ⟨_, _, hc⟩
  | const _ _ => rcases h with ⟨_, _, hc, _, _, _⟩; exact ⟨_, _, hc⟩
  | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact ⟨_, _, hc⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases h with ⟨_, _, _, hc, _, _, _⟩; exact ⟨_, _, hc⟩
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _, _, _, _⟩; exact ⟨_, _, hc⟩

private theorem lkExpr_realizes_tag_eq {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkExpr} (ha : a.Realizes H P p) (hb : b.Realizes H P p) :
    lkExprTag a = lkExprTag b := by
  obtain ⟨_, _, ca⟩ := lkExpr_realizes_tag ha
  obtain ⟨_, _, cb⟩ := lkExpr_realizes_tag hb
  exact (lkTwoZoneCtor_det hwf.1 ca cb).1

/-- **Two-Zone `LkExpr` Determinism Theorem (`<= std3`, unconditional across all 12 ctors and all
6 `DataValue` kinds including `ofInt` and `ofSyntax`):**
Under disjoint two-zone `H_heap ∪ H_persist` (`TwoZoneWf H P`), any heap/persistent address `p`
realizes at most ONE pure `LkExpr` (the foundation for `replace_cache` and `expr_eq_fn`
pointer-equality & DAG memoization soundness!). -/
theorem lkExpr_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkExpr}
    (ha : a.Realizes H P p) (hb : b.Realizes H P p) : a = b := by
  induction a generalizing b p with
  | bvar i1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨p1, hc1, hn1, _⟩; rcases hb with ⟨p2, hc2, hn2, _⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkNatTwoZone_det hwf hn1 (ho ▸ hn2)]
  | fvar n1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨p1, hc1, hn1⟩; rcases hb with ⟨p2, hc2, hn2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf hn1 (ho ▸ hn2)]
  | mvar n1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨p1, hc1, hn1⟩; rcases hb with ⟨p2, hc2, hn2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf hn1 (ho ▸ hn2)]
  | sort u1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨p1, hc1, hu1, _⟩; rcases hb with ⟨p2, hc2, hu2, _⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkLevel_realizes_det hwf hu1 (ho ▸ hu2)]
  | const n1 us1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rename_i n2 us2
    rcases ha with ⟨np1, up1, hc1, hn1, hu1, _⟩; rcases hb with ⟨np2, up2, hc2, hn2, hu2, _⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hlist : us1 = us2 :=
      lkListRealizes_det (R := LkLevel.Realizes H P) hwf
        (fun _ _ _ h1 h2 => lkLevel_realizes_det hwf h1 h2) hu1 (ho.2 ▸ hu2)
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), hlist]
  | app f1 a1 ihf iha =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨fp1, ap1, hc1, hf1, ha1⟩; rcases hb with ⟨fp2, ap2, hc2, hf2, ha2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [ihf hf1 (ho.1 ▸ hf2), iha ha1 (ho.2 ▸ ha2)]
  | lam n1 t1 b1 bi1 iht ihb =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨np1, tp1, bp1, hc1, hn1, ht1, hb1⟩
    rcases hb with ⟨np2, tp2, bp2, hc2, hn2, ht2, hb2⟩
    obtain ⟨_, ho, hs⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hsc := hs (by simp [scalarToBytes_length])
    have hbi := lkBinderInfo_toU8_inj (by
      have htail := (List.append_inj hsc (by simp [scalarToBytes_length])).2
      simpa using htail)
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht ht1 (ho.2.1 ▸ ht2),
      ihb hb1 (ho.2.2 ▸ hb2), hbi]
  | forallE n1 t1 b1 bi1 iht ihb =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨np1, tp1, bp1, hc1, hn1, ht1, hb1⟩
    rcases hb with ⟨np2, tp2, bp2, hc2, hn2, ht2, hb2⟩
    obtain ⟨_, ho, hs⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hsc := hs (by simp [scalarToBytes_length])
    have hbi := lkBinderInfo_toU8_inj (by
      have htail := (List.append_inj hsc (by simp [scalarToBytes_length])).2
      simpa using htail)
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht ht1 (ho.2.1 ▸ ht2),
      ihb hb1 (ho.2.2 ▸ hb2), hbi]
  | letE n1 t1 v1 b1 nd1 iht ihv ihb =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rename_i n2 t2 v2 b2 nd2
    rcases ha with ⟨np1, tp1, vp1, bp1, hc1, hn1, ht1, hv1, hb1⟩
    rcases hb with ⟨np2, tp2, vp2, bp2, hc2, hn2, ht2, hv2, hb2⟩
    obtain ⟨_, ho, hs⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hsc := hs (by simp [scalarToBytes_length])
    have hnd : nd1 = nd2 := by
      have htail := (List.append_inj hsc (by simp [scalarToBytes_length])).2
      cases nd1 <;> cases nd2 <;> simp_all
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht ht1 (ho.2.1 ▸ ht2),
      ihv hv1 (ho.2.2.1 ▸ hv2), ihb hb1 (ho.2.2.2 ▸ hb2), hnd]
  | lit l1 =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨p1, hc1, hl1⟩; rcases hb with ⟨p2, hc2, hl2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkLiteral_realizes_det hwf hl1 (ho ▸ hl2)]
  | mdata m1 e1 ih =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rename_i m2 e2
    rcases ha with ⟨mp1, ep1, hc1, hm1, he1⟩; rcases hb with ⟨mp2, ep2, hc2, hm2, he2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    have hmEq : m1 = m2 := lkListRealizes_det (R := LkMDataEntryRealizes H P) hwf
      (fun q kv1 kv2 h1 h2 => by
        rcases kv1 with ⟨k1, v1⟩; rcases kv2 with ⟨k2, v2⟩
        rcases h1 with ⟨kp1, vp1, hpc1, hk1, hv1⟩
        rcases h2 with ⟨kp2, vp2, hpc2, hk2, hv2⟩
        obtain ⟨_, hpo, _⟩ := lkTwoZoneCtor_det hwf.1 hpc1 hpc2
        simp only [List.cons.injEq, and_true] at hpo
        rw [lkName_realizes_det hwf hk1 (hpo.1 ▸ hk2),
          lkDataValue_realizes_det hwf hv1 (hpo.2 ▸ hv2)])
      hm1 (ho.1 ▸ hm2)
    rw [hmEq, ih he1 (ho.2 ▸ he2)]
  | proj s1 i1 e1 ih =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨sp1, ip1, ep1, hc1, hs1, hi1, he1⟩
    rcases hb with ⟨sp2, ip2, ep2, hc2, hs2, hi2, he2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf hs1 (ho.1 ▸ hs2),
      lkNatTwoZone_det hwf hi1 (ho.2.1 ▸ hi2),
      ih he1 (ho.2.2 ▸ he2)]

/-- Root-scoped monotonicity of `LkTwoZoneCtor` under `LkHeapMonoOn S H H'`. -/
theorem lkTwoZoneCtor_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') {p : BitVec 64} (hS : S p)
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H P p tag objs sc) : LkTwoZoneCtor H' P p tag objs sc := by
  rcases h with ⟨h1, h2, ⟨e, he, ht, ho, hp⟩ | hpers⟩
  · obtain ⟨e', he', ht', ho', hp'⟩ := hm p e hS he
    exact ⟨h1, h2, Or.inl ⟨e', he', by rw [ht']; exact ht, by rw [ho']; exact ho, hp'.trans hp⟩⟩
  · exact ⟨h1, h2, Or.inr hpers⟩

theorem lkStringRealizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') {p : BitVec 64} (hS : S p) {bs : List UInt8}
    (h : LkStringRealizes H P p bs) : LkStringRealizes H' P p bs := by
  rcases h with ⟨h1, h2, h3, ⟨e, sz, c, u, he, ht, hp, hsz⟩ | hpers⟩
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e hS he
    exact ⟨h1, h2, h3, Or.inl ⟨e', sz, c, u, he', by rw [ht']; exact ht, hp'.trans hp, hsz⟩⟩
  · exact ⟨h1, h2, h3, Or.inr hpers⟩

theorem lkNatTwoZone_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') {p : BitVec 64} (hS : S p) {n : Nat}
    (h : LkNatTwoZone H P p n) : LkNatTwoZone H' P p n := by
  rcases h with (hs | ⟨hgt, e, ma, ms, md, ls, lc, he, ht, hp, h1, h2, h3, h4, h5⟩) | hpers
  · exact Or.inl (Or.inl hs)
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e hS he
    exact Or.inl (Or.inr ⟨hgt, e', ma, ms, md, ls, lc, he', by rw [ht']; exact ht, hp'.trans hp,
      h1, h2, h3, h4, h5⟩)
  · exact Or.inr hpers

theorem lkIntTwoZone_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') {p : BitVec 64} (hS : S p) {z : Int}
    (h : LkIntTwoZone H P p z) : LkIntTwoZone H' P p z := by
  rcases h with hs | ⟨hbig, hne, hns,
      ⟨e, ma, ms, md, ls, lc, he, ht, hp, h1, h2, h3, h4, h5, h6⟩ | hpers⟩
  · exact Or.inl hs
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e hS he
    exact Or.inr ⟨hbig, hne, hns,
      Or.inl ⟨e', ma, ms, md, ls, lc, he', by rw [ht']; exact ht, hp'.trans hp,
        h1, h2, h3, h4, h5, h6⟩⟩
  · exact Or.inr ⟨hbig, hne, hns, Or.inr hpers⟩

theorem lkArrayPtrs_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') {p : BitVec 64} (hS : S p) {elems : List (BitVec 64)}
    (h : LkArrayPtrs H P elems p) : LkArrayPtrs H' P elems p := by
  rcases h with ⟨h1, h2, ⟨e, c, he, ht, hp⟩ | hpers⟩
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e hS he
    exact ⟨h1, h2, Or.inl ⟨e', c, he', by rw [ht']; exact ht, hp'.trans hp⟩⟩
  · exact ⟨h1, h2, Or.inr hpers⟩

private theorem closed_ctor_child {S : BitVec 64 → Prop} {H : LkHeapMap} {P : LkPersistMap}
    (hcl : TwoZoneClosed H P S) {p q : BitVec 64} (hS : S p)
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H P p tag objs sc) (hq : q ∈ objs) : S q :=
  hcl p q hS (Or.inl ⟨tag, objs, sc, hc, hq⟩)

private theorem closed_array_child {S : BitVec 64 → Prop} {H : LkHeapMap} {P : LkPersistMap}
    (hcl : TwoZoneClosed H P S) {p q : BitVec 64} (hS : S p)
    {elems : List (BitVec 64)} (ha : LkArrayPtrs H P elems p) (hq : q ∈ elems) : S q :=
  hcl p q hS (Or.inr ⟨elems, ha, hq⟩)

theorem lkSubstringRaw_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkPersistMap} (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {s : LkSubstringRaw} {p : BitVec 64} (hS : S p) (h : s.Realizes H P p) :
    s.Realizes H' P p := by
  rcases s with ⟨str, b, e⟩
  rcases h with ⟨sp, bp, ep, hc, hs, hb, he⟩
  have hsp : S sp := closed_ctor_child hcl hS hc (by simp)
  have hbp : S bp := closed_ctor_child hcl hS hc (by simp)
  have hep : S ep := closed_ctor_child hcl hS hc (by simp)
  exact ⟨sp, bp, ep, lkTwoZoneCtor_monoOn hm hS hc, lkStringRealizes_monoOn hm hsp hs,
    lkNatTwoZone_monoOn hm hbp hb, lkNatTwoZone_monoOn hm hep he⟩

theorem lkSourceInfo_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkPersistMap} (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {si : LkSourceInfo} {p : BitVec 64} (hS : S p) (h : si.Realizes H P p) :
    si.Realizes H' P p := by
  cases si with
  | original lead pos trail endPos =>
    rcases h with ⟨lp, pp, tp, ep, hc, hl, hp, ht, he⟩
    have hlp : S lp := closed_ctor_child hcl hS hc (by simp)
    have hpp : S pp := closed_ctor_child hcl hS hc (by simp)
    have htp : S tp := closed_ctor_child hcl hS hc (by simp)
    have hep : S ep := closed_ctor_child hcl hS hc (by simp)
    exact ⟨lp, pp, tp, ep, lkTwoZoneCtor_monoOn hm hS hc,
      lkSubstringRaw_realizes_monoOn hm hcl hlp hl, lkNatTwoZone_monoOn hm hpp hp,
      lkSubstringRaw_realizes_monoOn hm hcl htp ht, lkNatTwoZone_monoOn hm hep he⟩
  | synthetic pos endPos canonical =>
    rcases h with ⟨pp, ep, hc, hp, he⟩
    have hpp : S pp := closed_ctor_child hcl hS hc (by simp)
    have hep : S ep := closed_ctor_child hcl hS hc (by simp)
    exact ⟨pp, ep, lkTwoZoneCtor_monoOn hm hS hc, lkNatTwoZone_monoOn hm hpp hp,
      lkNatTwoZone_monoOn hm hep he⟩
  | none => exact h

theorem lkName_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {n : LkName} {p : BitVec 64} (hS : S p) (h : n.Realizes H P p) : n.Realizes H' P p := by
  induction n generalizing p with
  | anonymous => exact h
  | str pre s ih =>
    rcases h with ⟨pp, sp, hc, hp, hs⟩
    have hpp : S pp := closed_ctor_child hcl hS hc (by simp)
    have hsp : S sp := closed_ctor_child hcl hS hc (by simp)
    exact ⟨pp, sp, lkTwoZoneCtor_monoOn hm hS hc, ih hpp hp, lkStringRealizes_monoOn hm hsp hs⟩
  | num pre k ih =>
    rcases h with ⟨pp, np, hc, hp, hn⟩
    have hpp : S pp := closed_ctor_child hcl hS hc (by simp)
    have hnp : S np := closed_ctor_child hcl hS hc (by simp)
    exact ⟨pp, np, lkTwoZoneCtor_monoOn hm hS hc, ih hpp hp, lkNatTwoZone_monoOn hm hnp hn⟩

theorem lkLevel_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {u : LkLevel} {p : BitVec 64} (hS : S p) (h : u.Realizes H P p) : u.Realizes H' P p := by
  induction u generalizing p with
  | zero => exact h
  | succ u ih =>
    rcases h with ⟨up, hc, hu⟩
    exact ⟨up, lkTwoZoneCtor_monoOn hm hS hc, ih (closed_ctor_child hcl hS hc (by simp)) hu⟩
  | max u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact ⟨up, vp, lkTwoZoneCtor_monoOn hm hS hc,
      ihu (closed_ctor_child hcl hS hc (by simp)) hu,
      ihv (closed_ctor_child hcl hS hc (by simp)) hv⟩
  | imax u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact ⟨up, vp, lkTwoZoneCtor_monoOn hm hS hc,
      ihu (closed_ctor_child hcl hS hc (by simp)) hu,
      ihv (closed_ctor_child hcl hS hc (by simp)) hv⟩
  | param n =>
    rcases h with ⟨np, hc, hn⟩
    exact ⟨np, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn⟩
  | mvar n =>
    rcases h with ⟨np, hc, hn⟩
    exact ⟨np, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn⟩

theorem lkListRealizes_monoOn {α : Type} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkPersistMap} (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {R R' : α → BitVec 64 → Prop} (hR : ∀ a p, S p → R a p → R' a p)
    {xs : List α} {p : BitVec 64} (hS : S p) (h : LkListRealizes H P R xs p) :
    LkListRealizes H' P R' xs p := by
  induction xs generalizing p with
  | nil => exact h
  | cons a xs ih =>
    rcases h with ⟨hp, tp, hc, ha, hxs⟩
    have hhp : S hp := closed_ctor_child hcl hS hc (by simp)
    have htp : S tp := closed_ctor_child hcl hS hc (by simp)
    exact ⟨hp, tp, lkTwoZoneCtor_monoOn hm hS hc, hR a hp hhp ha, ih htp hxs⟩

theorem lkSyntaxPreresolved_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkPersistMap} (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {pr : LkSyntaxPreresolved} {p : BitVec 64} (hS : S p) (h : pr.Realizes H P p) :
    pr.Realizes H' P p := by
  cases pr with
  | «namespace» ns =>
    rcases h with ⟨np, hc, hn⟩
    exact ⟨np, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn⟩
  | decl nm flds =>
    rcases h with ⟨np, fp, hc, hn, hf⟩
    have hnp : S np := closed_ctor_child hcl hS hc (by simp)
    have hfp : S fp := closed_ctor_child hcl hS hc (by simp)
    exact ⟨np, fp, lkTwoZoneCtor_monoOn hm hS hc, lkName_realizes_monoOn hm hcl hnp hn,
      lkListRealizes_monoOn hm hcl (fun _ _ hSq => lkStringRealizes_monoOn hm hSq) hfp hf⟩

mutual
theorem lkSyntax_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S) :
    ∀ {s : LkSyntax} {p : BitVec 64}, S p → s.Realizes H P p → s.Realizes H' P p
  | .missing, _, _, h => h
  | .node _ _ _, _, hS, ⟨ip, kp, ap, es, hc, hi, hk, ha, hl⟩ =>
    let hip : S ip := closed_ctor_child hcl hS hc (by simp)
    let hkp : S kp := closed_ctor_child hcl hS hc (by simp)
    let hap : S ap := closed_ctor_child hcl hS hc (by simp)
    ⟨ip, kp, ap, es, lkTwoZoneCtor_monoOn hm hS hc,
      lkSourceInfo_realizes_monoOn hm hcl hip hi, lkName_realizes_monoOn hm hcl hkp hk,
      lkArrayPtrs_monoOn hm hap ha,
      lkSyntax_realizesList_monoOn hm hcl (fun q hq => closed_array_child hcl hap ha hq) hl⟩
  | .atom _ _, _, hS, ⟨ip, vp, hc, hi, hv⟩ =>
    let hip : S ip := closed_ctor_child hcl hS hc (by simp)
    let hvp : S vp := closed_ctor_child hcl hS hc (by simp)
    ⟨ip, vp, lkTwoZoneCtor_monoOn hm hS hc, lkSourceInfo_realizes_monoOn hm hcl hip hi,
      lkStringRealizes_monoOn hm hvp hv⟩
  | .ident _ _ _ _, _, hS, ⟨ip, rp, vp, pp, hc, hi, hr, hv, hp⟩ =>
    let hip : S ip := closed_ctor_child hcl hS hc (by simp)
    let hrp : S rp := closed_ctor_child hcl hS hc (by simp)
    let hvp : S vp := closed_ctor_child hcl hS hc (by simp)
    let hpp : S pp := closed_ctor_child hcl hS hc (by simp)
    ⟨ip, rp, vp, pp, lkTwoZoneCtor_monoOn hm hS hc,
      lkSourceInfo_realizes_monoOn hm hcl hip hi, lkSubstringRaw_realizes_monoOn hm hcl hrp hr,
      lkName_realizes_monoOn hm hcl hvp hv,
      lkListRealizes_monoOn hm hcl
        (fun _ _ hSq => lkSyntaxPreresolved_realizes_monoOn hm hcl hSq) hpp hp⟩

theorem lkSyntax_realizesList_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkPersistMap} (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S) :
    ∀ {xs : List LkSyntax} {ps : List (BitVec 64)},
      (∀ q ∈ ps, S q) → LkSyntax.RealizesList H P xs ps → LkSyntax.RealizesList H' P xs ps
  | [], [], _, h => h
  | _ :: _, [], _, h => h
  | [], _ :: _, _, h => h
  | _ :: _, p :: _, hS, ⟨hx, hxs⟩ =>
    ⟨lkSyntax_realizes_monoOn hm hcl (hS p List.mem_cons_self) hx,
     lkSyntax_realizesList_monoOn hm hcl (fun q hq => hS q (List.mem_cons_of_mem p hq)) hxs⟩
end

/-- Root-scoped monotonicity of `LkExpr.Realizes`: dead temporaries outside `S` can be freed by
`lk_dec` without invalidating `e.Realizes H' P p` for any root `p ∈ S` of a `TwoZoneClosed`
live subgraph `S`! -/
theorem lkExpr_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMonoOn S H H') (hcl : TwoZoneClosed H P S)
    {e : LkExpr} {p : BitVec 64} (hS : S p) (h : e.Realizes H P p) : e.Realizes H' P p := by
  induction e generalizing p with
  | bvar i =>
    rcases h with ⟨ip, hc, hi, hb⟩
    exact ⟨ip, lkTwoZoneCtor_monoOn hm hS hc,
      lkNatTwoZone_monoOn hm (closed_ctor_child hcl hS hc (by simp)) hi, hb⟩
  | fvar id =>
    rcases h with ⟨np, hc, hn⟩
    exact ⟨np, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn⟩
  | mvar id =>
    rcases h with ⟨np, hc, hn⟩
    exact ⟨np, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn⟩
  | sort u =>
    rcases h with ⟨up, hc, hu, hb⟩
    exact ⟨up, lkTwoZoneCtor_monoOn hm hS hc,
      lkLevel_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hu, hb⟩
  | const n us =>
    rcases h with ⟨np, usp, hc, hn, hus, hb⟩
    have hnp : S np := closed_ctor_child hcl hS hc (by simp)
    have husp : S usp := closed_ctor_child hcl hS hc (by simp)
    exact ⟨np, usp, lkTwoZoneCtor_monoOn hm hS hc, lkName_realizes_monoOn hm hcl hnp hn,
      lkListRealizes_monoOn hm hcl (fun _ _ hSq => lkLevel_realizes_monoOn hm hcl hSq) husp hus,
      hb⟩
  | app f a ihf iha =>
    rcases h with ⟨fp, ap, hc, hf, ha⟩
    exact ⟨fp, ap, lkTwoZoneCtor_monoOn hm hS hc,
      ihf (closed_ctor_child hcl hS hc (by simp)) hf,
      iha (closed_ctor_child hcl hS hc (by simp)) ha⟩
  | lam n t b bi iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hn, ht, hb⟩
    exact ⟨np, tp, bp, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn,
      iht (closed_ctor_child hcl hS hc (by simp)) ht,
      ihb (closed_ctor_child hcl hS hc (by simp)) hb⟩
  | forallE n t b bi iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hn, ht, hb⟩
    exact ⟨np, tp, bp, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn,
      iht (closed_ctor_child hcl hS hc (by simp)) ht,
      ihb (closed_ctor_child hcl hS hc (by simp)) hb⟩
  | letE n t v b nd iht ihv ihb =>
    rcases h with ⟨np, tp, vp, bp, hc, hn, ht, hv, hb⟩
    exact ⟨np, tp, vp, bp, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hn,
      iht (closed_ctor_child hcl hS hc (by simp)) ht,
      ihv (closed_ctor_child hcl hS hc (by simp)) hv,
      ihb (closed_ctor_child hcl hS hc (by simp)) hb⟩
  | lit l =>
    rcases h with ⟨lp, hc, hl⟩
    have hlp : S lp := closed_ctor_child hcl hS hc (by simp)
    refine ⟨lp, lkTwoZoneCtor_monoOn hm hS hc, ?_⟩
    cases l with
    | natVal _ =>
      rcases hl with ⟨np, hc', hn'⟩
      exact ⟨np, lkTwoZoneCtor_monoOn hm hlp hc',
        lkNatTwoZone_monoOn hm (closed_ctor_child hcl hlp hc' (by simp)) hn'⟩
    | strVal _ =>
      rcases hl with ⟨sp, hc', hs'⟩
      exact ⟨sp, lkTwoZoneCtor_monoOn hm hlp hc',
        lkStringRealizes_monoOn hm (closed_ctor_child hcl hlp hc' (by simp)) hs'⟩
  | mdata md e ih =>
    rcases h with ⟨mp, ep, hc, hmd, he⟩
    have hmp : S mp := closed_ctor_child hcl hS hc (by simp)
    have hep : S ep := closed_ctor_child hcl hS hc (by simp)
    refine ⟨mp, ep, lkTwoZoneCtor_monoOn hm hS hc, ?_, ih hep he⟩
    refine lkListRealizes_monoOn hm hcl (fun kv q hSq hkv => ?_) hmp hmd
    rcases kv with ⟨k, v⟩
    rcases hkv with ⟨kp, vp, hpc, hk, hv⟩
    have hkp : S kp := closed_ctor_child hcl hSq hpc (by simp)
    have hvp : S vp := closed_ctor_child hcl hSq hpc (by simp)
    refine ⟨kp, vp, lkTwoZoneCtor_monoOn hm hSq hpc, lkName_realizes_monoOn hm hcl hkp hk, ?_⟩
    cases v with
    | ofString _ =>
      rcases hv with ⟨sp, hc', hs'⟩
      exact ⟨sp, lkTwoZoneCtor_monoOn hm hvp hc',
        lkStringRealizes_monoOn hm (closed_ctor_child hcl hvp hc' (by simp)) hs'⟩
    | ofBool _ => exact lkTwoZoneCtor_monoOn hm hvp hv
    | ofName _ =>
      rcases hv with ⟨np, hc', hn'⟩
      exact ⟨np, lkTwoZoneCtor_monoOn hm hvp hc',
        lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hvp hc' (by simp)) hn'⟩
    | ofNat _ =>
      rcases hv with ⟨np, hc', hn'⟩
      exact ⟨np, lkTwoZoneCtor_monoOn hm hvp hc',
        lkNatTwoZone_monoOn hm (closed_ctor_child hcl hvp hc' (by simp)) hn'⟩
    | ofInt _ =>
      rcases hv with ⟨ip, hc', hi'⟩
      exact ⟨ip, lkTwoZoneCtor_monoOn hm hvp hc',
        lkIntTwoZone_monoOn hm (closed_ctor_child hcl hvp hc' (by simp)) hi'⟩
    | ofSyntax _ =>
      rcases hv with ⟨sp, hc', hs'⟩
      exact ⟨sp, lkTwoZoneCtor_monoOn hm hvp hc',
        lkSyntax_realizes_monoOn hm hcl (closed_ctor_child hcl hvp hc' (by simp)) hs'⟩
  | proj s i e ih =>
    rcases h with ⟨sp, ip, ep, hc, hs, hi, he⟩
    exact ⟨sp, ip, ep, lkTwoZoneCtor_monoOn hm hS hc,
      lkName_realizes_monoOn hm hcl (closed_ctor_child hcl hS hc (by simp)) hs,
      lkNatTwoZone_monoOn hm (closed_ctor_child hcl hS hc (by simp)) hi,
      ih (closed_ctor_child hcl hS hc (by simp)) he⟩

/-- Monotonicity of `LkTwoZoneCtor` under refcount updates and disjoint heap extensions! -/
theorem lkTwoZoneCtor_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H P p tag objs sc) : LkTwoZoneCtor H' P p tag objs sc :=
  lkTwoZoneCtor_monoOn (S := fun _ => True) (lkHeapMonoOn_of_mono hm) trivial h

theorem lkStringRealizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {bs : List UInt8}
    (h : LkStringRealizes H P p bs) : LkStringRealizes H' P p bs :=
  lkStringRealizes_monoOn (S := fun _ => True) (lkHeapMonoOn_of_mono hm) trivial h

theorem lkNatTwoZone_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {n : Nat}
    (h : LkNatTwoZone H P p n) : LkNatTwoZone H' P p n :=
  lkNatTwoZone_monoOn (S := fun _ => True) (lkHeapMonoOn_of_mono hm) trivial h

theorem lkIntTwoZone_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {z : Int}
    (h : LkIntTwoZone H P p z) : LkIntTwoZone H' P p z :=
  lkIntTwoZone_monoOn (S := fun _ => True) (lkHeapMonoOn_of_mono hm) trivial h

theorem lkArrayPtrs_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {elems : List (BitVec 64)}
    (h : LkArrayPtrs H P elems p) : LkArrayPtrs H' P elems p :=
  lkArrayPtrs_monoOn (S := fun _ => True) (lkHeapMonoOn_of_mono hm) trivial h

theorem lkSubstringRaw_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {s : LkSubstringRaw} {p : BitVec 64} (h : s.Realizes H P p) : s.Realizes H' P p :=
  lkSubstringRaw_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkSourceInfo_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {si : LkSourceInfo} {p : BitVec 64} (h : si.Realizes H P p) : si.Realizes H' P p :=
  lkSourceInfo_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkName_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {n : LkName} {p : BitVec 64} (h : n.Realizes H P p) : n.Realizes H' P p :=
  lkName_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkLevel_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {u : LkLevel} {p : BitVec 64} (h : u.Realizes H P p) : u.Realizes H' P p :=
  lkLevel_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkListRealizes_mono {α : Type} {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {R R' : α → BitVec 64 → Prop} (hR : ∀ a p, R a p → R' a p)
    {xs : List α} {p : BitVec 64} (h : LkListRealizes H P R xs p) :
    LkListRealizes H' P R' xs p :=
  lkListRealizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P)
    (fun a p _ => hR a p) trivial h

theorem lkSyntaxPreresolved_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {pr : LkSyntaxPreresolved} {p : BitVec 64}
    (h : pr.Realizes H P p) : pr.Realizes H' P p :=
  lkSyntaxPreresolved_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkSyntax_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {s : LkSyntax} {p : BitVec 64} (h : s.Realizes H P p) : s.Realizes H' P p :=
  lkSyntax_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

theorem lkSyntax_realizesList_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {xs : List LkSyntax} {ps : List (BitVec 64)}
    (h : LkSyntax.RealizesList H P xs ps) : LkSyntax.RealizesList H' P xs ps :=
  lkSyntax_realizesList_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P)
    (fun _ _ => trivial) h

theorem lkExpr_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {e : LkExpr} {p : BitVec 64} (h : e.Realizes H P p) : e.Realizes H' P p :=
  lkExpr_realizes_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H P) trivial h

/-! ## 2. 16-Slot `replace_cache` Soundness (`<= std3`) -/

/-- **16-Slot `replace_cache` Lookup Soundness Theorem:**
Under `ReplaceCacheInv f H_in H_out P slots` and two-zone well-formedness `TwoZoneWf H_in P`,
ANY non-null hit `r` returned by `lkRepProbeLookup` for `(key, off)` is guaranteed to realize
the exact pure substitution result `f off.toNat e`! -/
theorem lkRepProbeLookup_sound {f : Nat → LkExpr → LkExpr}
    {H_in H_out : LkHeapMap} {P : LkPersistMap} {slots : List LkRepEntryVal}
    (hwf : TwoZoneWf H_in P)
    (hinv : ReplaceCacheInv f H_in H_out P slots)
    {key : BitVec 64} {off : BitVec 32} {e : LkExpr}
    (hreal : e.Realizes H_in P key)
    (mask idx fuel : Nat)
    (hne : lkRepProbeLookup slots mask key off idx fuel ≠ 0#64) :
    (f off.toNat e).Realizes H_out P (lkRepProbeLookup slots mask key off idx fuel) := by
  induction fuel generalizing idx with
  | zero => exact absurd rfl hne
  | succ k ih =>
    have hstep : lkRepProbeLookup slots mask key off idx (k + 1) =
        match slots[idx]? with
        | none => 0#64
        | some ent =>
          if ent.key = 0#64 then 0#64
          else if ent.key = key ∧ ent.offset = off then ent.val
          else lkRepProbeLookup slots mask key off ((idx + 1) &&& mask) k := rfl
    rw [hstep] at hne ⊢
    cases hget : slots[idx]? with
    | none => simp [hget] at hne
    | some ent =>
      simp only [hget] at hne ⊢
      by_cases hk0 : ent.key = 0#64
      · simp [hk0] at hne
      · simp only [hk0, ↓reduceIte] at hne ⊢
        by_cases hmatch : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hmatch]
          have hmem : ent ∈ slots := List.mem_of_getElem? hget
          obtain ⟨e', he', hval⟩ := hinv ent hmem hk0
          have heq : e = e' := lkExpr_realizes_det hwf hreal (hmatch.1 ▸ he')
          rw [heq, ← hmatch.2]
          exact hval
        · rw [ite_eq_right hmatch] at hne ⊢
          exact ih ((idx + 1) &&& mask) hne

theorem replaceCacheInv_empty (f : Nat → LkExpr → LkExpr)
    (H_in H_out : LkHeapMap) (P : LkPersistMap) (n : Nat) :
    ReplaceCacheInv f H_in H_out P (List.replicate n ⟨0#64, 0#32, 0#32, 1#64⟩) := by
  intro ent hmem hk0
  rw [List.mem_replicate] at hmem
  rw [hmem.2] at hk0
  exact absurd rfl hk0

private theorem list_mem_of_mem_set {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr h2

theorem replaceCacheInv_set {f : Nat → LkExpr → LkExpr}
    {H_in H_out : LkHeapMap} {P : LkPersistMap} {slots : List LkRepEntryVal}
    (hinv : ReplaceCacheInv f H_in H_out P slots)
    (idx : Nat) (ent : LkRepEntryVal)
    (hent : ent.key ≠ 0#64 → ∃ e, e.Realizes H_in P ent.key ∧
      (f ent.offset.toNat e).Realizes H_out P ent.val) :
    ReplaceCacheInv f H_in H_out P (slots.set idx ent) := by
  intro x hx hxk
  rcases list_mem_of_mem_set hx with hmem | rfl
  · exact hinv x hmem hxk
  · exact hent hxk

theorem replaceCacheInv_monoOn {f : Nat → LkExpr → LkExpr} {S : BitVec 64 → Prop}
    {H_in H_out H_out' : LkHeapMap} {P : LkPersistMap} {slots : List LkRepEntryVal}
    (hm : LkHeapMonoOn S H_out H_out') (hcl : TwoZoneClosed H_out P S)
    (hvals : ∀ ent ∈ slots, ent.key ≠ 0#64 → S ent.val)
    (hinv : ReplaceCacheInv f H_in H_out P slots) :
    ReplaceCacheInv f H_in H_out' P slots := by
  intro ent hmem hk0
  obtain ⟨e, he, hv⟩ := hinv ent hmem hk0
  exact ⟨e, he, lkExpr_realizes_monoOn hm hcl (hvals ent hmem hk0) hv⟩

theorem replaceCacheInv_mono {f : Nat → LkExpr → LkExpr}
    {H_in H_out H_out' : LkHeapMap} {P : LkPersistMap} {slots : List LkRepEntryVal}
    (hm : LkHeapMono H_out H_out')
    (hinv : ReplaceCacheInv f H_in H_out P slots) :
    ReplaceCacheInv f H_in H_out' P slots :=
  replaceCacheInv_monoOn (lkHeapMonoOn_of_mono hm) (twoZoneClosed_true H_out P)
    (fun _ _ _ => trivial) hinv

/-! ## 3. `expr_eq_fn` DAG Memoization & Hash-Consistency Soundness (`<= std3`) -/

theorem lkSubstringRaw_beq_refl (s : LkSubstringRaw) : s.beq s = true := by
  simp [LkSubstringRaw.beq]

mutual
theorem lkSyntax_beq_refl : ∀ (s : LkSyntax), s.beq s = true
  | .missing => rfl
  | .node _ _ args => by simp [LkSyntax.beq, lkSyntax_beqList_refl args]
  | .atom _ _ => by simp [LkSyntax.beq]
  | .ident _ r _ _ => by simp [LkSyntax.beq, lkSubstringRaw_beq_refl r]

theorem lkSyntax_beqList_refl : ∀ (xs : List LkSyntax), LkSyntax.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [LkSyntax.beqList, lkSyntax_beq_refl x, lkSyntax_beqList_refl xs]
end

theorem lkDataValue_beq_refl (v : LkDataValue) : v.beq v = true := by
  cases v with
  | ofSyntax s => exact lkSyntax_beq_refl s
  | _ => simp [LkDataValue.beq]

theorem lkMDataBeq_refl (md : LkMData) : lkMDataBeq md md = true := by
  induction md with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp [lkMDataBeq, lkDataValue_beq_refl v, ih]

theorem lkExpr_eqWith_refl (compareBI : Bool) (e : LkExpr) :
    e.eqWith compareBI e = true := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    simp [LkExpr.eqWith]
  | app f a ihf iha =>
    simp [LkExpr.eqWith, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp [LkExpr.eqWith, iht, ihb]
  | letE _ t v b _ iht ihv ihb =>
    simp [LkExpr.eqWith, iht, ihv, ihb]
  | mdata md e ih =>
    simp [LkExpr.eqWith, lkMDataBeq_refl md, ih]
  | proj _ _ e ih =>
    simp [LkExpr.eqWith, ih]

/-- Structural `DataValue.ofSyntax` equality ignores `SourceInfo` (matching upstream
`Lean.Syntax.structEq` and `lk_syntax_eq`), so two `Expr.mdata` nodes carrying separately
constructed `Syntax.atom` values with identical text and differing `SourceInfo` are equal! -/
theorem lkExpr_eqWith_syntax_mdata_diff_sourceInfo (compareBI : Bool)
    (k : LkName) (i1 i2 : LkSourceInfo) (val : List UInt8) (e : LkExpr) :
    (LkExpr.mdata [(k, .ofSyntax (.atom i1 val))] e).eqWith compareBI
      (LkExpr.mdata [(k, .ofSyntax (.atom i2 val))] e) = true := by
  simp [LkExpr.eqWith, lkMDataBeq, LkDataValue.beq, LkSyntax.beq, lkExpr_eqWith_refl]

theorem lkExpr_equal_imp_eqv (a b : LkExpr) (h : a.equal b = true) : a.eqv b = true := by
  unfold LkExpr.equal at h; unfold LkExpr.eqv
  induction a generalizing b with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    cases b <;> simp_all [LkExpr.eqWith]
  | app f a ihf iha =>
    cases b <;> simp_all [LkExpr.eqWith]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    cases b <;> simp_all [LkExpr.eqWith]
  | letE _ t v b _ iht ihv ihb =>
    cases b <;> simp_all [LkExpr.eqWith]
  | mdata _ e ih | proj _ _ e ih =>
    cases b <;> simp_all [LkExpr.eqWith]

/-- **Hash-Consistency Theorem for `expr_eq_fn`:**
Structurally equivalent expressions (`eqv` or `equal`) ALWAYS have identical 32-bit cached hashes!
This proves `expr_eq_fn`'s `if (lk_expr_hash(a) != lk_expr_hash(b)) return 0u;` fast-fail is
100% COMPLETE (zero false negatives!). -/
theorem lkExpr_eqWith_hash (compareBI : Bool) (a b : LkExpr)
    (h : a.eqWith compareBI b = true) :
    lkDataHash a.data = lkDataHash b.data := by
  induction a generalizing b with
  | bvar i1 =>
    cases b with
    | bvar i2 =>
      simp only [LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | _ => simp [LkExpr.eqWith] at h
  | fvar n1 =>
    cases b with
    | fvar n2 =>
      simp only [LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | _ => simp [LkExpr.eqWith] at h
  | mvar n1 =>
    cases b with
    | mvar n2 =>
      simp only [LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | _ => simp [LkExpr.eqWith] at h
  | sort u1 =>
    cases b with
    | sort u2 =>
      simp only [LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | _ => simp [LkExpr.eqWith] at h
  | const n1 us1 =>
    cases b with
    | const n2 us2 =>
      simp only [LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | _ => simp [LkExpr.eqWith] at h
  | app f1 a1 ihf iha =>
    cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqWith, Bool.and_eq_true] at h
      have hf := ihf f2 h.1; have ha := iha a2 h.2
      simp only [LkExpr.data, lkExprMkAppData_eq_mkData, lkDataHash_mkData]
      rw [hf, ha]
    | _ => simp [LkExpr.eqWith] at h
  | lam _ t1 b1 _ iht ihb =>
    cases b with
    | lam _ t2 b2 _ =>
      simp only [LkExpr.eqWith, Bool.and_eq_true] at h
      have ht := iht t2 h.1.2; have hb := ihb b2 h.2
      simp only [LkExpr.data, lkDataHash_mkData]
      rw [ht, hb]
    | _ => simp [LkExpr.eqWith] at h
  | forallE _ t1 b1 _ iht ihb =>
    cases b with
    | forallE _ t2 b2 _ =>
      simp only [LkExpr.eqWith, Bool.and_eq_true] at h
      have ht := iht t2 h.1.2; have hb := ihb b2 h.2
      simp only [LkExpr.data, lkDataHash_mkData]
      rw [ht, hb]
    | _ => simp [LkExpr.eqWith] at h
  | letE _ t1 v1 b1 nd1 iht ihv ihb =>
    cases b with
    | letE _ t2 v2 b2 nd2 =>
      simp only [LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h
      have hnd : nd1 = nd2 := h.1.1.1.1
      have ht := iht t2 h.1.1.2
      have hv := ihv v2 h.1.2
      have hb := ihb b2 h.2
      simp only [LkExpr.data, lkDataHash_mkData]
      rw [hnd, ht, hv, hb]
    | _ => simp [LkExpr.eqWith] at h
  | lit l1 =>
    cases b with
    | lit l2 =>
      simp only [LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | _ => simp [LkExpr.eqWith] at h
  | mdata m1 e1 ih =>
    cases b with
    | mdata m2 e2 =>
      simp only [LkExpr.eqWith, Bool.and_eq_true] at h
      have he := ih e2 h.2
      simp only [LkExpr.data, lkDataHash_mkData]
      rw [he]
    | _ => simp [LkExpr.eqWith] at h
  | proj s1 i1 e1 ih =>
    cases b with
    | proj s2 i2 e2 =>
      simp only [LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, he⟩
      have he' := ih e2 he
      simp only [LkExpr.data, lkDataHash_mkData]
      rw [he']
    | _ => simp [LkExpr.eqWith] at h

/-- **Pointer-Equality Fast-Path Soundness (`expr_eq_fn`, unconditional on all `DataValue`s):** -/
theorem lkExpr_eqWith_ptrEq {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    (compareBI : Bool) {p : BitVec 64} {ea eb : LkExpr}
    (ha : ea.Realizes H P p) (hb : eb.Realizes H P p) :
    ea.eqWith compareBI eb = true := by
  rw [lkExpr_realizes_det hwf ha hb]
  exact lkExpr_eqWith_refl compareBI eb

theorem ptrPairSetEqInv_empty (compareBI : Bool) (H : LkHeapMap) (P : LkPersistMap) :
    PtrPairSetEqInv compareBI H P [] := by
  intro _ hmem; cases hmem

/-- **`LkPtrPairSet` DAG Memoization Soundness (`expr_eq_fn`):**
A hit `(pa, pb)` in a pair set satisfying `PtrPairSetEqInv compareBI H P pairs` guarantees
structural equality `ea.eqWith compareBI eb = true`! -/
theorem lkExpr_eqWith_psetHit {H : LkHeapMap} {P : LkPersistMap}
    {compareBI : Bool} {pairs : List (BitVec 64 × BitVec 64)}
    (hinv : PtrPairSetEqInv compareBI H P pairs)
    {pa pb : BitVec 64} {ea eb : LkExpr}
    (hmem : (pa, pb) ∈ pairs)
    (ha : ea.Realizes H P pa) (hb : eb.Realizes H P pb) :
    ea.eqWith compareBI eb = true :=
  hinv (pa, pb) hmem ea eb ha hb

theorem ptrPairSetEqInv_cons {H : LkHeapMap} {P : LkPersistMap}
    {compareBI : Bool} {pairs : List (BitVec 64 × BitVec 64)}
    (hinv : PtrPairSetEqInv compareBI H P pairs)
    {pa pb : BitVec 64}
    (hpair : ∀ ea eb : LkExpr,
      ea.Realizes H P pa → eb.Realizes H P pb → ea.eqWith compareBI eb = true) :
    PtrPairSetEqInv compareBI H P ((pa, pb) :: pairs) := by
  intro ab hab ea eb ha hb
  rcases List.mem_cons.mp hab with rfl | hrest
  · exact hpair ea eb ha hb
  · exact hinv ab hrest ea eb ha hb

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
