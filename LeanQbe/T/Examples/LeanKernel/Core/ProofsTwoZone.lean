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

/-- Heap-extension relation preserving all existing object tags, `m_other`, and payloads
(allowing fresh allocations and refcount updates, matching `lk_inc`/`lk_alloc_ctor`). -/
@[expose] def LkHeapMono (H H' : LkHeapMap) : Prop :=
  ∀ p e, H p = some e → ∃ e', H' p = some e' ∧
    e'.hdr.tag = e.hdr.tag ∧ e'.hdr.other = e.hdr.other ∧ e'.pay = e.pay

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
      ⟨_, _, hns1, po1, hpo1, _, ma1, ms1, l1, pad1, _, hlt1, hms1, _, hv1, hpb1⟩ <;>
  rcases h2 with (⟨hl2, hp2⟩ | ⟨_, e2, _, _, _, l2, _, he2, _, hpay2, _, _, _, _, hv2⟩) |
      ⟨_, _, hns2, po2, hpo2, _, ma2, ms2, l2, pad2, _, hlt2, hms2, _, hv2, hpb2⟩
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
    have heq : scalarToBytes i32 ma1 ++ (scalarToBytes i32 ms1 ++
        (l1.flatMap (scalarToBytes i64) ++ pad1)) =
        scalarToBytes i32 ma2 ++ (scalarToBytes i32 ms2 ++
        (l2.flatMap (scalarToBytes i64) ++ pad2)) := by
      simpa [List.append_assoc] using hpb1.symm.trans hpb2
    have hs1 := List.append_inj heq (by simp [scalarToBytes_length])
    have hs2 := List.append_inj hs1.2 (by simp [scalarToBytes_length])
    have hms := congrArg BitVec.toNat (scalarToBytes_i32_inj hs2.1)
    rw [hms1, hms2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hms
    have hl := (flatMap_scalarToBytes_i64_inj hms hs2.2).1
    rw [← hv1, hl, hv2]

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
  | ofString _ | ofName _ | ofNat _ => rcases h with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | ofBool _ | ofSyntax _ => exact ⟨_, _, h⟩
  | ofInt _ => rcases h with ⟨_, hc⟩; exact ⟨_, _, hc⟩

private theorem lkDataValue_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkDataValue}
    (hnoInt : ∀ x, a ≠ .ofInt x)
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
  | ofInt x => exact absurd rfl (hnoInt x)
  | ofSyntax r1 =>
    cases b <;> try (simp [lkDataValueTag] at htag)
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 ha hb
    simp only [List.cons.injEq, and_true] at ho; rw [ho]

/-- Predicate ruling out opaque `ofInt` metadata payloads when proving exact `LkExpr`
realization determinism. -/
@[expose] def lkExprNoIntMData : LkExpr → Prop
  | .mdata md e => (∀ kv ∈ md, ∀ x, kv.2 ≠ .ofInt x) ∧ lkExprNoIntMData e
  | .app f a => lkExprNoIntMData f ∧ lkExprNoIntMData a
  | .lam _ t b _ => lkExprNoIntMData t ∧ lkExprNoIntMData b
  | .forallE _ t b _ => lkExprNoIntMData t ∧ lkExprNoIntMData b
  | .letE _ t v b _ => lkExprNoIntMData t ∧ lkExprNoIntMData v ∧ lkExprNoIntMData b
  | .proj _ _ e => lkExprNoIntMData e
  | _ => True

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

/-- **Two-Zone `LkExpr` Determinism Theorem (`<= std3`):**
Under disjoint two-zone `H_heap ∪ H_persist` (`TwoZoneWf H P`), any heap/persistent address `p`
realizes at most ONE pure `LkExpr` (the foundation for `replace_cache` and `expr_eq_fn`
pointer-equality & DAG memoization soundness!). -/
theorem lkExpr_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {p : BitVec 64} {a b : LkExpr} (hni : lkExprNoIntMData a)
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
    rw [ihf hni.1 hf1 (ho.1 ▸ hf2), iha hni.2 ha1 (ho.2 ▸ ha2)]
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
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht hni.1 ht1 (ho.2.1 ▸ ht2),
      ihb hni.2 hb1 (ho.2.2 ▸ hb2), hbi]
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
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht hni.1 ht1 (ho.2.1 ▸ ht2),
      ihb hni.2 hb1 (ho.2.2 ▸ hb2), hbi]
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
    rw [lkName_realizes_det hwf hn1 (ho.1 ▸ hn2), iht hni.1 ht1 (ho.2.1 ▸ ht2),
      ihv hni.2.1 hv1 (ho.2.2.1 ▸ hv2), ihb hni.2.2 hb1 (ho.2.2.2 ▸ hb2), hnd]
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
    have hmEq : m1 = m2 := by
      have hmem : ∀ xs ys : LkMData, (∀ kv ∈ xs, ∀ x, kv.2 ≠ .ofInt x) →
          ∀ q, LkListRealizes H P (LkMDataEntryRealizes H P) xs q →
               LkListRealizes H P (LkMDataEntryRealizes H P) ys q → xs = ys := by
        intro xs
        induction xs with
        | nil =>
          intro ys _ q hx hy
          cases ys with
          | nil => rfl
          | cons _ _ => rcases hy with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hx] at hns; cases hns
        | cons kv xs ihx =>
          intro ys hno q hx hy
          cases ys with
          | nil => rcases hx with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hy] at hns; cases hns
          | cons kv2 ys =>
            rcases hx with ⟨hp1, tp1, hlc1, hkv1, hxs⟩
            rcases hy with ⟨hp2, tp2, hlc2, hkv2, hys⟩
            obtain ⟨_, hlo, _⟩ := lkTwoZoneCtor_det hwf.1 hlc1 hlc2
            simp only [List.cons.injEq, and_true] at hlo
            rcases kv with ⟨k1, v1⟩; rcases kv2 with ⟨k2, v2⟩
            rcases hkv1 with ⟨kp1, vp1, hpc1, hk1, hv1⟩
            rcases hkv2 with ⟨kp2, vp2, hpc2, hk2, hv2⟩
            obtain ⟨_, hpo, _⟩ := lkTwoZoneCtor_det hwf.1 hpc1 (hlo.1 ▸ hpc2)
            simp only [List.cons.injEq, and_true] at hpo
            have hkEq : k1 = k2 := lkName_realizes_det hwf hk1 (hpo.1 ▸ hk2)
            have hvEq : v1 = v2 :=
              lkDataValue_realizes_det hwf (hno (k1, v1) List.mem_cons_self) hv1 (hpo.2 ▸ hv2)
            rw [hkEq, hvEq,
              ihx ys (fun z hz => hno z (List.mem_cons_of_mem _ hz)) tp1 hxs (hlo.2 ▸ hys)]
      exact hmem m1 m2 hni.1 mp1 hm1 (ho.1 ▸ hm2)
    rw [hmEq, ih hni.2 he1 (ho.2 ▸ he2)]
  | proj s1 i1 e1 ih =>
    have htag := lkExpr_realizes_tag_eq hwf ha hb
    cases b <;> try (simp [lkExprTag] at htag)
    rcases ha with ⟨sp1, ip1, ep1, hc1, hs1, hi1, he1⟩
    rcases hb with ⟨sp2, ip2, ep2, hc2, hs2, hi2, he2⟩
    obtain ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
    simp only [List.cons.injEq, and_true] at ho
    rw [lkName_realizes_det hwf hs1 (ho.1 ▸ hs2),
      lkNatTwoZone_det hwf hi1 (ho.2.1 ▸ hi2),
      ih hni he1 (ho.2.2 ▸ he2)]

/-- Monotonicity of `LkTwoZoneCtor` under refcount updates and disjoint heap extensions! -/
theorem lkTwoZoneCtor_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H P p tag objs sc) : LkTwoZoneCtor H' P p tag objs sc := by
  rcases h with ⟨h1, h2, ⟨e, he, ht, ho, hp⟩ | hpers⟩
  · obtain ⟨e', he', ht', ho', hp'⟩ := hm p e he
    exact ⟨h1, h2, Or.inl ⟨e', he', by rw [ht']; exact ht, by rw [ho']; exact ho, hp'.trans hp⟩⟩
  · exact ⟨h1, h2, Or.inr hpers⟩

theorem lkStringRealizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {bs : List UInt8}
    (h : LkStringRealizes H P p bs) : LkStringRealizes H' P p bs := by
  rcases h with ⟨h1, h2, h3, ⟨e, sz, c, u, he, ht, hp, hsz⟩ | hpers⟩
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e he
    exact ⟨h1, h2, h3, Or.inl ⟨e', sz, c, u, he', by rw [ht']; exact ht, hp'.trans hp, hsz⟩⟩
  · exact ⟨h1, h2, h3, Or.inr hpers⟩

theorem lkNatTwoZone_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {p : BitVec 64} {n : Nat}
    (h : LkNatTwoZone H P p n) : LkNatTwoZone H' P p n := by
  rcases h with (hs | ⟨hgt, e, ma, ms, md, ls, lc, he, ht, hp, h1, h2, h3, h4, h5⟩) | hpers
  · exact Or.inl (Or.inl hs)
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e he
    exact Or.inl (Or.inr ⟨hgt, e', ma, ms, md, ls, lc, he', by rw [ht']; exact ht, hp'.trans hp,
      h1, h2, h3, h4, h5⟩)
  · exact Or.inr hpers

theorem lkName_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {n : LkName} {p : BitVec 64} (h : n.Realizes H P p) : n.Realizes H' P p := by
  induction n generalizing p with
  | anonymous => exact h
  | str pre s ih =>
    rcases h with ⟨pp, sp, hc, hp, hs⟩
    exact ⟨pp, sp, lkTwoZoneCtor_mono hm hc, ih hp, lkStringRealizes_mono hm hs⟩
  | num pre k ih =>
    rcases h with ⟨pp, np, hc, hp, hn⟩
    exact ⟨pp, np, lkTwoZoneCtor_mono hm hc, ih hp, lkNatTwoZone_mono hm hn⟩

theorem lkLevel_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {u : LkLevel} {p : BitVec 64} (h : u.Realizes H P p) : u.Realizes H' P p := by
  induction u generalizing p with
  | zero => exact h
  | succ u ih => rcases h with ⟨up, hc, hu⟩; exact ⟨up, lkTwoZoneCtor_mono hm hc, ih hu⟩
  | max u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact ⟨up, vp, lkTwoZoneCtor_mono hm hc, ihu hu, ihv hv⟩
  | imax u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact ⟨up, vp, lkTwoZoneCtor_mono hm hc, ihu hu, ihv hv⟩
  | param n =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn⟩
  | mvar n =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn⟩

theorem lkListRealizes_mono {α : Type} {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {R R' : α → BitVec 64 → Prop} (hR : ∀ a p, R a p → R' a p)
    {xs : List α} {p : BitVec 64} (h : LkListRealizes H P R xs p) :
    LkListRealizes H' P R' xs p := by
  induction xs generalizing p with
  | nil => exact h
  | cons a xs ih =>
    rcases h with ⟨hp, tp, hc, ha, hxs⟩
    exact ⟨hp, tp, lkTwoZoneCtor_mono hm hc, hR a hp ha, ih hxs⟩

theorem lkExpr_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {e : LkExpr} {p : BitVec 64} (h : e.Realizes H P p) : e.Realizes H' P p := by
  induction e generalizing p with
  | bvar i =>
    rcases h with ⟨ip, hc, hi, hb⟩
    exact ⟨ip, lkTwoZoneCtor_mono hm hc, lkNatTwoZone_mono hm hi, hb⟩
  | fvar id =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn⟩
  | mvar id =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn⟩
  | sort u =>
    rcases h with ⟨up, hc, hu, hb⟩
    exact ⟨up, lkTwoZoneCtor_mono hm hc, lkLevel_realizes_mono hm hu, hb⟩
  | const n us =>
    rcases h with ⟨np, usp, hc, hn, hus, hb⟩
    exact ⟨np, usp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn,
      lkListRealizes_mono hm (fun _ _ => lkLevel_realizes_mono hm) hus, hb⟩
  | app f a ihf iha =>
    rcases h with ⟨fp, ap, hc, hf, ha⟩
    exact ⟨fp, ap, lkTwoZoneCtor_mono hm hc, ihf hf, iha ha⟩
  | lam n t b bi iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hn, ht, hb⟩
    exact ⟨np, tp, bp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn, iht ht, ihb hb⟩
  | forallE n t b bi iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hn, ht, hb⟩
    exact ⟨np, tp, bp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn, iht ht, ihb hb⟩
  | letE n t v b nd iht ihv ihb =>
    rcases h with ⟨np, tp, vp, bp, hc, hn, ht, hv, hb⟩
    exact ⟨np, tp, vp, bp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn,
      iht ht, ihv hv, ihb hb⟩
  | lit l =>
    rcases h with ⟨lp, hc, hl⟩
    refine ⟨lp, lkTwoZoneCtor_mono hm hc, ?_⟩
    cases l with
    | natVal _ =>
      rcases hl with ⟨np, hc', hn'⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc', lkNatTwoZone_mono hm hn'⟩
    | strVal _ =>
      rcases hl with ⟨sp, hc', hs'⟩
      exact ⟨sp, lkTwoZoneCtor_mono hm hc', lkStringRealizes_mono hm hs'⟩
  | mdata md e ih =>
    rcases h with ⟨mp, ep, hc, hmd, he⟩
    refine ⟨mp, ep, lkTwoZoneCtor_mono hm hc, ?_, ih he⟩
    refine lkListRealizes_mono hm (fun kv q hkv => ?_) hmd
    rcases kv with ⟨k, v⟩
    rcases hkv with ⟨kp, vp, hpc, hk, hv⟩
    refine ⟨kp, vp, lkTwoZoneCtor_mono hm hpc, lkName_realizes_mono hm hk, ?_⟩
    cases v with
    | ofString _ =>
      rcases hv with ⟨sp, hc', hs'⟩
      exact ⟨sp, lkTwoZoneCtor_mono hm hc', lkStringRealizes_mono hm hs'⟩
    | ofBool _ => exact lkTwoZoneCtor_mono hm hv
    | ofName _ =>
      rcases hv with ⟨np, hc', hn'⟩
      exact ⟨np, lkTwoZoneCtor_mono hm hc', lkName_realizes_mono hm hn'⟩
    | ofNat _ =>
      rcases hv with ⟨np, hc', hn'⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc', lkNatTwoZone_mono hm hn'⟩
    | ofInt _ => rcases hv with ⟨ip, hc'⟩; exact ⟨ip, lkTwoZoneCtor_mono hm hc'⟩
    | ofSyntax _ => exact lkTwoZoneCtor_mono hm hv
  | proj s i e ih =>
    rcases h with ⟨sp, ip, ep, hc, hs, hi, he⟩
    exact ⟨sp, ip, ep, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hs,
      lkNatTwoZone_mono hm hi, ih he⟩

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
    (hni : lkExprNoIntMData e) (hreal : e.Realizes H_in P key)
    (mask idx fuel : Nat)
    (hne : lkRepProbeLookup slots mask key off idx fuel ≠ 0#64) :
    (f off.toNat e).Realizes H_out P (lkRepProbeLookup slots mask key off idx fuel) := by
  induction fuel generalizing idx with
  | zero => exact absurd rfl hne
  | succ k ih =>
    unfold lkRepProbeLookup at hne ⊢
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
          have heq : e = e' := lkExpr_realizes_det hwf hni hreal (hmatch.1 ▸ he')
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

theorem replaceCacheInv_mono {f : Nat → LkExpr → LkExpr}
    {H_in H_out H_out' : LkHeapMap} {P : LkPersistMap} {slots : List LkRepEntryVal}
    (hm : LkHeapMono H_out H_out')
    (hinv : ReplaceCacheInv f H_in H_out P slots) :
    ReplaceCacheInv f H_in H_out' P slots := by
  intro ent hmem hk0
  obtain ⟨e, he, hv⟩ := hinv ent hmem hk0
  exact ⟨e, he, lkExpr_realizes_mono hm hv⟩

/-! ## 3. `expr_eq_fn` DAG Memoization & Hash-Consistency Soundness (`<= std3`) -/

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
  | mdata _ e ih | proj _ _ e ih =>
    simp [LkExpr.eqWith, ih]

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

/-- **Pointer-Equality Fast-Path Soundness (`expr_eq_fn`):** -/
theorem lkExpr_eqWith_ptrEq {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    (compareBI : Bool) {p : BitVec 64} {ea eb : LkExpr}
    (hni : lkExprNoIntMData ea) (ha : ea.Realizes H P p) (hb : eb.Realizes H P p) :
    ea.eqWith compareBI eb = true := by
  rw [lkExpr_realizes_det hwf hni ha hb]
  exact lkExpr_eqWith_refl compareBI eb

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
