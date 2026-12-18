/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `AddConstFaithful` & `CleanUpdFaithful` (`UnivAddDeclCoreWpMut`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) discharge of:

1. **Rehash & `lk_inc` on `sfOpsDenEnvFramedWf ... false`**:
   `lkEnvRehashSpec_sfOps_step` & `lkIncSpec_sfOps_step` (ZERO `IntervalNotInLive`, ZERO
   `StickyHeap`, ZERO dead `hIn` parameter `[P2-1]`, preserving `KeepMeta` via `KeepMetaOnFrame`).
2. **`AddConstFaithful` (`sfOpsDen_addConst_step`, `sfOpsDen_addConstFaithful`)**:
   Full walk of `lkEnvInsertCoreSpec` (`allowOw = 0#32`) on `sfOpsLkHeapDenFramedWf ... false`.
3. **`CleanUpdFaithful` (`sfOpsDen_cleanUpdFaithful`)**:
   One-way `AddDeclCoreExtCompat.clean_upd_preserves` + `lkEnvCleanBitDelta_preserves_slots_wf` +
   `KeepMetaOnFrame.same_live`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpMut leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

private theorem sep_disjoint_mem_m {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem lkEnvSlots_getElem_cells_m :
    ∀ (slots : List LkEnvSlot) (base : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64),
      (lkEnvSlots base slots ⋆ F) m →
      ∀ (i : Nat) (hi : i < slots.length),
        let p := base + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: ss, base, F, m, hm, i, hi => by
    dsimp only [lkEnvSlots] at hm; rw [sep_assoc] at hm
    cases i with
    | zero =>
      dsimp only [LkEnvSlot.atPtr] at hm
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨by sep_pick hm, by sep_pick hm, by sep_pick hm, by sep_pick hm⟩
    | succ k =>
      rw [sep_comm (s.atPtr base), sep_assoc] at hm
      have ih := lkEnvSlots_getElem_cells_m ss (base + 32#64) (F ⋆ s.atPtr base) m hm k
        (Nat.lt_of_succ_lt_succ hi)
      have haddr : base + 32#64 + BitVec.ofNat 64 (k * 32) =
          base + BitVec.ofNat 64 ((k + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      simpa [haddr] using ih

private theorem lkEnvSlots_det_m {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : s1.length = s2.length)
    (h1 : (lkEnvSlots base s1 ⋆ F1) m) (h2 : (lkEnvSlots base s2 ⋆ F2) m) : s1 = s2 := by
  apply List.ext_getElem hlen; intro i h1i h2i
  have g1 := lkEnvSlots_getElem_cells_m s1 base F1 m h1 i h1i
  have g2 := lkEnvSlots_getElem_cells_m s2 base F2 m h2 i h2i
  cases hs1 : s1[i] with | mk n1 h1' c1 st1 =>
  cases hs2 : s2[i] with | mk n2 h2' c2 st2 =>
  rw [hs1] at g1; rw [hs2] at g2; dsimp only at g1 g2
  rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
    upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]

private theorem lkEnvFullMem_det_m {p es1 cap1 len1 tombs1 ver1 up1 gen1
    es2 cap2 len2 tombs2 ver2 up2 gen2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem p es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆ F1) m)
    (h2 : (lkEnvFullMem p es2 cap2 len2 tombs2 qi2 tl2 ver2 up2 gen2 ⋆ F2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tombs1 = tombs2 ∧ qi1 = qi2 ∧ tl1 = tl2 ∧
    ver1 = ver2 ∧ up1 = up2 ∧ gen1 = gen2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  exact ⟨upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2)⟩

private theorem mem_in_lkEnvSlots_reg_m {base : BitVec 64} {slots : List LkEnvSlot}
    {alloc : Nat} {m : Mem 64}
    (hle : slots.length * 32 ≤ alloc)
    (hm : (lkEnvSlots base slots ⋆
      region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32)) m)
    {i : Nat} (hi : i < alloc) : base + BitVec.ofNat 64 i ∈ m := by
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvSlots base slots)
    (hasFixedDom_region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32))
    m hm (base + BitVec.ofNat 64 i)
  rw [hD]
  by_cases hlt : i < slots.length * 32
  · left; refine ⟨i / 32, by omega, ?_⟩
    have hq : i = (i / 32) * 32 + i % 32 := by omega
    have hr : i % 32 < 32 := Nat.mod_lt _ (by decide)
    by_cases r1 : i % 32 < 8
    · left; left; left; refine ⟨i % 32, r1, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hq]
    · by_cases r2 : i % 32 < 16
      · left; left; right; refine ⟨i % 32 - 8, by omega, ?_⟩
        rw [BitVec.add_assoc, BitVec.add_assoc,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show (i / 32) * 32 + (8 + (i % 32 - 8)) = i by omega]
      · by_cases r3 : i % 32 < 24
        · left; right; refine ⟨i % 32 - 16, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (16 + (i % 32 - 16)) = i by omega]
        · right; refine ⟨i % 32 - 24, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (24 + (i % 32 - 24)) = i by omega]
  · right; refine ⟨i - slots.length * 32, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show slots.length * 32 + (i - slots.length * 32) = i by omega]

private theorem mem_in_array64_reg_m {base : BitVec 64} {xs : List (BitVec 64)}
    {alloc : Nat} {m : Mem 64} (hle : xs.length * 8 ≤ alloc)
    (hm : (array64 base xs ⋆ region (base + BitVec.ofNat 64 (xs.length * 8))
      (alloc - xs.length * 8)) m) (hpos : 0 < alloc) : base ∈ m := by
  have hD := hasFixedDom_sep (hasFixedDom_array64 base xs)
    (hasFixedDom_region (base + BitVec.ofNat 64 (xs.length * 8)) (alloc - xs.length * 8))
    m hm base
  rw [hD]
  by_cases h0 : xs.length = 0
  · right; exact ⟨0, by omega, by simp [h0]⟩
  · left; exact ⟨0, by omega, 0, by decide, by simp⟩

private theorem lkHeapObjsMem_has_byte_m {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → p ∈ m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hmem, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1; dsimp only [LkHeapObj.atPtr] at h1
      obtain ⟨ma, _, hua, _, ha, _⟩ := sep_iff.mp h1
      rw [← hua, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
      rw [hasFixedDom_cell64 p _ ma ha p]; exact ⟨0, by decide, by simp⟩
    · right; exact lkHeapObjsMem_has_byte_m hmem' ho h2

private theorem lkHeapObjsMem_has_mpz_byte_m {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64},
      p ∈ addrs → H p = some o → o.pay.mpzBuf? = some (mpD, lcap) → o.pay.Wf o.hdr o.cap →
      0 < lcap → lkHeapObjsMem H addrs m → mpD ∈ m
  | [], _, _, _, _, _, hmem, _, _, _, _, _ => by cases hmem
  | a :: as, p, mpD, o, lcap, m, hmem, ho, hmp, hwf, hlpos, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1
      cases hpay : o.pay with
      | mpz mpA mpS mpD0 limbs limbCap =>
        rw [hpay] at hmp hwf; dsimp only [LkObjPayload.mpzBuf?] at hmp
        by_cases h0 : mpD0 = 0#64
        · rw [ite_eq_left h0] at hmp; cases hmp
        rw [ite_eq_right h0] at hmp; injection hmp with hp; injection hp with heq1 heq2
        subst heq1; subst heq2
        dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1
        dsimp only [LkObjPayload.atPtr] at h1; rw [ite_eq_right h0] at h1
        obtain ⟨_, mPay, hu1, _, _, hPay⟩ := sep_iff.mp h1
        obtain ⟨_, mBuf, hu2, _, _, hBuf⟩ := sep_iff.mp hPay
        rw [← hu1, ← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff]
        right; right
        obtain ⟨mArr, mReg, hu3, _, hArr, hReg⟩ := sep_iff.mp hBuf
        rw [← hu3, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        cases limbs with
        | nil =>
          right; rw [hasFixedDom_region _ _ mReg hReg mpD0]
          exact ⟨0, by simp [hlpos], by simp⟩
        | cons _ _ =>
          left; rw [hasFixedDom_array64 _ _ mArr hArr mpD0]
          exact ⟨0, Nat.zero_lt_succ _, 0, by decide, by simp⟩
      | _ => rw [hpay] at hmp; simp [LkObjPayload.mpzBuf?] at hmp
    · right; exact lkHeapObjsMem_has_mpz_byte_m hmem' ho hmp hwf hlpos h2

private theorem lkEnvCountUsed_lt_of_nonused :
    ∀ {xs : List LkEnvSlot} {i : Nat} (hi : i < xs.length),
      ((xs[i]'hi).state &&& 3#64) ≠ 1#64 → lkEnvCountUsed xs < xs.length
  | [], _, hi, _ => by cases hi
  | x :: xs, 0, _, hne => by
    simp only [List.getElem_cons_zero] at hne
    simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, hne, ↓reduceIte, List.length_cons]
    have hle := List.countP_le_length
      (p := fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64) (l := xs)
    omega
  | x :: xs, k + 1, hi, hne => by
    simp only [List.getElem_cons_succ] at hne
    have ih := lkEnvCountUsed_lt_of_nonused (Nat.lt_of_succ_lt_succ hi) hne
    simp only [lkEnvCountUsed, List.countP_cons, List.length_cons] at ih ⊢
    split <;> omega

private theorem lkIncSpec_mono_m : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIncSpec] at h ⊢
  by_cases hb : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
  exact ⟨hdr, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkEnvRehashSpec_mono_m : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, up, gen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  rw [ite_eq_right hbad] at hbr ⊢
  rcases hbr with ⟨regs, live, os, oa, hok, hm, hoom, hpost⟩
  exact ⟨regs, live, os, oa, hok, hm,
    fun m1 h1 h2 => hi _ _ (hoom m1 h1 h2),
    fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8 =>
      hi _ _ (hpost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8)⟩

/-- Helper aligning the `lkEnvRehashSpec` pre-state with `sfOpsDenEnvFramedWf ... false`,
returning tightened `Eq mPrest` and `oe ∉ mPrest`. -/
private structure RehashAlignCtx (rt opsPtr envPtr oe oldCap len tombs ver upGen : BitVec 64)
    (qi tl : BitVec 32) (addrs : LkTcCallbackAddrs) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrame KeepMeta R : Mem 64 → Prop) (lkenv : LkEnv) (regs : List RegionEntry)
    (live : AllocMap) (oldSlots : List LkEnvSlot) (oldAlloc : Nat) (m : Mem 64) where
  H : LkHeapMap
  errBuf : BitVec 32
  pad : BitVec 32
  F : Mem 64 → Prop
  rm : LkRtMeta
  addrsH : List (BitVec 64)
  slots0 : List LkEnvSlot
  mPrest : Mem 64
  hLe0 : LkHeapLeOn (HeapReach H0 Roots) H0 H
  hKm0 : KeepMeta m
  hnd : addrsH.Nodup
  hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH
  hwf : ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)
  hne : envPtr ≠ 0#64
  hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit
  htl : tl.toNat = lkenv.trustLevel
  hsl0 : slots0.length = oldCap.toNat
  hc0 : oldCap = 0#64 → oe = 0#64 ∧ len = 0#64
  hcne : oldCap ≠ 0#64 → oe ≠ 0#64 ∧ (oldCap &&& (oldCap - 1#64)) = 0#64 ∧ oldCap.toNat < 2 ^ 59 ∧
    oldCap.toNat * 32 ≤ allocCap (oldCap.toNat * 32) ∧ allocCap (oldCap.toNat * 32) ≤ 2 ^ 64 ∧
    live oe = some (allocCap (oldCap.toNat * 32))
  hcnt0 : lkEnvCountUsed slots0 = len.toNat
  hpwf0 : LkEnvProbeWf slots0
  hsnd0 : ∀ ent ∈ slots0, (ent.state &&& 3#64) = 1#64 →
    ∃ (nm : LkName) (ci : LkConstInfo),
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
      LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci
  hcmp0 : ∀ nm ci, lkenv.find? nm = some ci →
    ∃ ent ∈ slots0, (ent.state &&& 3#64) = 1#64 ∧
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci
  hun0 : ∀ ent ∈ slots0, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64
  hoeIff : oe = 0#64 ↔ oldCap = 0#64
  hSlotsEq : oe ≠ 0#64 → oldAlloc = allocCap (oldCap.toNat * 32) ∧ oldSlots = slots0
  hRP : R mPrest
  hPrest0 : (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) mPrest
  hoeNotPrest : oe ≠ 0#64 → oe ∉ mPrest
  hmTight : (MultiHeapInv rt regs live ⋆
    lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
    (if oe = 0#64 then emp
     else lkEnvSlots oe oldSlots ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
    Eq mPrest) m

private theorem rehashAlignCtx_build {rt opsPtr envPtr oe oldCap len tombs ver upEnv upGen :
    BitVec 64} {qi tl : BitVec 32} {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta R : Mem 64 → Prop} {lkenv : LkEnv}
    {regs : List RegionEntry} {live : AllocMap} {oldSlots : List LkEnvSlot} {oldAlloc : Nat}
    {m : Mem 64}
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hOk : oe = 0#64 ∨ (oldSlots.length = oldCap.toNat ∧ oldCap.toNat * 32 ≤ oldAlloc ∧
      oldAlloc ≤ 2 ^ 64 ∧ lkEnvCountUsed oldSlots ≤ len.toNat ∧ live oe = some oldAlloc))
    (hm : (MultiHeapInv rt regs live ⋆
      lkEnvFullMem envPtr oe oldCap len tombs qi tl ver upEnv upGen ⋆
      (if oe = 0#64 then emp
       else lkEnvSlots oe oldSlots ⋆
            region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
      R) m) :
    upEnv = 0#64 ∧ Nonempty (RehashAlignCtx rt opsPtr envPtr oe oldCap len tombs ver upGen qi tl
      addrs H0 Roots ExtFrame KeepMeta R lkenv regs live oldSlots oldAlloc m) := by
  rcases hEnv with ⟨H, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    hLe0, hKm0, hsep0, _⟩
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS0, mRest0, huS0, hdS0, hS0, hRest0⟩ := sep_iff.mp hSep1
  rcases hS0 with ⟨regs0, live0, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0, hcne,
    hcnt0, hpwf0, hsnd0, hcmp0, hun0, hmS0⟩
  have hmem0 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live0) ⋆
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
    have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ t
  have hEnvDet : oe = es0 ∧ oldCap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
      ver = ver0 ∧ upEnv = 0#64 ∧ upGen = upGen0 := by
    have h1 : ∃ F1, (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver upEnv upGen ⋆ F1) m := by
      sep_pick hm
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F1, hf1⟩ := h1; obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_m hf1 hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEnvDet
  refine ⟨rfl, ?_⟩
  let entAlloc0 := allocCap (oldCap.toNat * 32)
  let Prest0 := lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live0 ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  let oldMem0 := if oldCap = 0#64 then emp
    else lkEnvSlots oe slots0 ⋆
         region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)
  have hM0 : (MultiHeapInv rt regs0 live0 ⋆
      (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0 ⋆ Prest0)) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live0) ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (MultiHeapInv rt regs0 live0 ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0 ⋆ Prest0)) := by
      dsimp only [Prest0]; ac_rfl
    exact e ▸ hmem0
  let oldMemR := if oe = 0#64 then emp
    else lkEnvSlots oe oldSlots ⋆
         region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)
  have hMR : (MultiHeapInv rt regs live ⋆
      (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R)) m := by
    have e : (MultiHeapInv rt regs live ⋆
        lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R) =
      (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R)) := by ac_rfl
    exact e ▸ hm
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hM0
  obtain ⟨mAR, hmAR, hPAR⟩ := sep_tighten_r hMR
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmAR hmA0
  obtain ⟨mB0, hmB0, hPB0⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPA0)
  obtain ⟨mBR, hmBR, hPBR⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPAR)
  have rflB : mB0 = mBR := sep_fixedDom_cancel
    (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _)
    (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _) hmB0 hmBR
  subst rflB
  have hoeIff : oe = 0#64 ↔ oldCap = 0#64 :=
    ⟨fun h => Classical.byContradiction fun hneC => (hcne hneC).1 h, fun h => (hc0 h).1⟩
  have hSlotsEq : oe ≠ 0#64 → oldAlloc = entAlloc0 ∧ oldSlots = slots0 := by
    intro hoeNe
    have hcapNe : oldCap ≠ 0#64 := fun h => hoeNe (hoeIff.mpr h)
    have hok1 := hOk.resolve_left hoeNe
    have hAllocEq : oldAlloc = entAlloc0 :=
      Option.some.inj (hok1.2.2.2.2.symm.trans (hcne hcapNe).2.2.2.2.2)
    have hS1 : (lkEnvSlots oe slots0 ⋆
        (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32) ⋆
          Prest0)) mB0 := by
      dsimp only [oldMem0] at hPB0; rw [ite_eq_right hcapNe] at hPB0
      have e : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          Prest0) = (lkEnvSlots oe slots0 ⋆
            (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32) ⋆
              Prest0)) := by ac_rfl
      exact e ▸ hPB0
    have hS2 : (lkEnvSlots oe oldSlots ⋆
        (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32) ⋆
          R)) mB0 := by
      dsimp only [oldMemR] at hPBR; rw [ite_eq_right hoeNe] at hPBR
      have e : ((lkEnvSlots oe oldSlots ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
          R) = (lkEnvSlots oe oldSlots ⋆
            (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32) ⋆
              R)) := by ac_rfl
      exact e ▸ hPBR
    exact ⟨hAllocEq, lkEnvSlots_det_m (hok1.1.trans hsl0.symm) hS2 hS1⟩
  obtain ⟨mPrest, hmPrestR, hRP, hPrest0⟩ : ∃ mP, (oldMemR ⋆ Eq mP) mB0 ∧ R mP ∧ Prest0 mP := by
    by_cases hoe0 : oe = 0#64
    · have hcap0 : oldCap = 0#64 := hoeIff.mp hoe0
      dsimp only [oldMem0] at hPB0; dsimp only [oldMemR] at hPBR
      rw [ite_eq_left hcap0, emp_sep] at hPB0; rw [ite_eq_left hoe0, emp_sep] at hPBR
      exact ⟨mB0, by dsimp only [oldMemR]; rw [ite_eq_left hoe0, emp_sep], hPBR, hPB0⟩
    · obtain ⟨hAllocEq, hSlEq⟩ := hSlotsEq hoe0
      have hcapNe : oldCap ≠ 0#64 := fun h => hoe0 (hoeIff.mpr h)
      obtain ⟨mP0, hmP0, hP0⟩ := sep_tighten_r hPB0
      obtain ⟨mPR, hmPR, hPR⟩ := sep_tighten_r hPBR
      have hD0 := hasFixedDom_sep (hasFixedDom_lkEnvSlots oe slots0)
        (hasFixedDom_region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
          (entAlloc0 - oldCap.toNat * 32))
      have hmP0' : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          Eq mP0) mB0 := by dsimp only [oldMem0] at hmP0; rwa [ite_eq_right hcapNe] at hmP0
      have hmPR' : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          Eq mPR) mB0 := by
        dsimp only [oldMemR] at hmPR; rwa [ite_eq_right hoe0, hSlEq, hAllocEq] at hmPR
      have rflP : mP0 = mPR := sep_fixedDom_cancel hD0 hD0 hmP0' hmPR'
      subst rflP; exact ⟨mP0, hmPR, hPR, hP0⟩
  have hoeNotPrest : oe ≠ 0#64 → oe ∉ mPrest := by
    intro hoeNe hInP
    have hcapNe : oldCap ≠ 0#64 := fun h => hoeNe (hoeIff.mpr h)
    have hcapPos : 0 < oldCap.toNat := by
      by_cases hz : oldCap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hcapNe
      · omega
    obtain ⟨hAllocEq, hSlEq⟩ := hSlotsEq hoeNe
    have h0lt : 0 < entAlloc0 := by have := (hcne hcapNe).2.2.2.1; omega
    dsimp only [oldMemR] at hmPrestR; rw [ite_eq_right hoeNe, hSlEq, hAllocEq] at hmPrestR
    exact sep_disjoint_mem_m hmPrestR
      (fun mE hmE => by
        have hmE' : (lkEnvSlots oe slots0 ⋆
            region (oe + BitVec.ofNat 64 (slots0.length * 32))
              (entAlloc0 - slots0.length * 32)) mE := by rw [hsl0]; exact hmE
        simpa using mem_in_lkEnvSlots_reg_m (by rw [hsl0]; exact (hcne hcapNe).2.2.2.1) hmE' h0lt)
      (fun m2 hm2 => by subst hm2; exact hInP)
  have hmTight : (MultiHeapInv rt regs live ⋆
      lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ Eq mPrest) m := by
    obtain ⟨mMH, _, hu1, hd1, hMH, rfl⟩ := sep_iff.mp hmAR
    obtain ⟨mEF, _, hu2, hd2, hEF, rfl⟩ := sep_iff.mp hmBR
    have t : (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ (oldMemR ⋆ Eq mPrest)))
        m :=
      sep_iff.mpr ⟨mMH, mAR, hu1, hd1, hMH, sep_iff.mpr ⟨mEF, mB0, hu2, hd2, hEF, hmPrestR⟩⟩
    have e : (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ (oldMemR ⋆ Eq mPrest))) =
      (MultiHeapInv rt regs live ⋆
        lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ Eq mPrest) := by
      ac_rfl
    exact e ▸ t
  exact ⟨⟨H, errBuf, pad, F, rm, addrsH, slots0, mPrest, hLe0, hKm0, hnd, hdom, hwf, hne, hqi,
    htl, hsl0, hc0, hcne, hcnt0, hpwf0, hsnd0, hcmp0, hun0, hoeIff, hSlotsEq, hRP, hPrest0,
    hoeNotPrest, hmTight⟩⟩

public section

/-! ## 1. Rehash & `lk_inc` Transitions on `sfOpsDenEnvFramedWf ... false` -/

/-- Rehash transition lemma on `sfOpsDenEnvFramedWf ... false`: ZERO `IntervalNotInLive`,
ZERO `quotGuard` exact-`live` equality, preserving `KeepMeta` via `KeepMetaOnFrame` and exact
`allocCap (newCap.toNat * 32)` tail padding! -/
theorem lkEnvRehashSpec_sfOps_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr newCap : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {m : Mem 64} {Q : Post [i64]}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hReh : lkEnvRehashSpec (rt, envPtr, newCap, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvRehashSpec (rt, envPtr, newCap, ()) m
      (fun (ok, ()) m1 =>
        Q (ok, ()) m1 ∧
        (ok ≠ 0#64 →
          sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1 envPtr lkenv))
      (fun _ _ _ _ => False) := by
  rcases hReh with ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr
    refine ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
    rw [ite_eq_left hbad]; exact ⟨hbr.1, hbr.2, fun h => absurd rfl h⟩
  rw [ite_eq_right hbad] at hbr
  have ⟨hnc0, hbad1⟩ := not_or.mp hbad
  have ⟨hncPowN, hbad2⟩ := not_or.mp hbad1
  have ⟨hncLeMax, hlenLt⟩ := not_or.mp hbad2
  have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hncPowN
  rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
  obtain ⟨rfl, ⟨ctx⟩⟩ := rehashAlignCtx_build hEnv hOk hm
  have hWeakenR : ∀ {P : Mem 64 → Prop} {m1 : Mem 64}, (P ⋆ Eq ctx.mPrest) m1 → (P ⋆ R) m1 := by
    intro P m1 h1; obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, ctx.mPrest, hu, hd, ha, ctx.hRP⟩
  refine ⟨oe, oldCap, len, tombs, qi, tl, ver, 0#64, upGen, Eq ctx.mPrest, ?_⟩
  rw [ite_eq_right hbad]
  refine ⟨regs, live, oldSlots, oldAlloc, hOk, ctx.hmTight,
    fun m1 hoom hm1 => ⟨hOom m1 hoom (hWeakenR hm1), fun h => absurd rfl h⟩,
    fun ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone hm1 => ?_⟩
  refine ⟨hPost ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone (hWeakenR hm1),
    fun _ => ?_⟩
  subst hnaAc
  let finalSlots := if oe = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
    else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
  let finalLive := if oe = 0#64 then AllocMap.insert live ne (allocCap (newCap.toNat * 32))
    else (AllocMap.insert live ne (allocCap (newCap.toNat * 32))).erase oe
  have hFinalProps : finalSlots.length = newCap.toNat ∧ lkEnvCountUsed finalSlots = len.toNat ∧
      LkEnvProbeWf finalSlots ∧
      (∀ ent, (ent ∈ finalSlots ∧ (ent.state &&& 3#64) = 1#64) ↔
        (ent ∈ ctx.slots0 ∧ (ent.state &&& 3#64) = 1#64)) := by
    by_cases hoe0 : oe = 0#64
    · have hcap0 : oldCap = 0#64 := ctx.hoeIff.mp hoe0
      have hlen0 : len = 0#64 := (ctx.hc0 hcap0).2
      have hnil : ctx.slots0 = [] := List.eq_nil_of_length_eq_zero (by rw [ctx.hsl0, hcap0]; rfl)
      dsimp only [finalSlots]; rw [ite_eq_left hoe0]
      have hcntR : lkEnvCountUsed (List.replicate newCap.toNat LkEnvSlot.empty) = 0 := by
        induction newCap.toNat with
        | zero => rfl
        | succ k ih =>
          simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty] at ih ⊢
          exact ih
      refine ⟨List.length_replicate, by rw [hcntR, hlen0]; rfl,
        lkEnvProbeWf_replicate_empty _, fun ent => ?_⟩
      rw [hnil]; simp only [List.not_mem_nil, false_and, iff_false, not_and]
      intro hmE; rw [List.mem_replicate] at hmE; rw [hmE.2]; decide
    · obtain ⟨_, hSlEq⟩ := ctx.hSlotsEq hoe0
      dsimp only [finalSlots]; rw [ite_eq_right hoe0]
      have hlt : lkEnvCountUsed oldSlots < newCap.toNat := by rw [hSlEq, ctx.hcnt0]; omega
      obtain ⟨hlF, hcF, hpF, hmF⟩ := lkEnvRehashFold_props hnc0 hncPow hlt
      exact ⟨hlF, hcF.trans (by rw [hSlEq, ctx.hcnt0]), hpF, fun ent =>
        by rw [← hSlEq]; exact hmF ent⟩
  have hFinalLiveKeep : ∀ q c, live q = some c → (oe ≠ 0#64 → q ≠ oe) →
      finalLive q = some c := by
    intro q c hq hneOe
    have hneNe : q ≠ ne := fun h => by rw [h, hneNone] at hq; cases hq
    dsimp only [finalLive]
    by_cases hoe0 : oe = 0#64
    · rw [ite_eq_left hoe0, AllocMap.insert_ne _ hneNe]; exact hq
    · rw [ite_eq_right hoe0, AllocMap.erase_ne _ (hneOe hoe0), AllocMap.insert_ne _ hneNe]; exact hq
  have hPrestKeep : ∀ q c, live q = some c → q ∈ ctx.mPrest → finalLive q = some c :=
    fun q c hlv hqP => hFinalLiveKeep q c hlv (fun hne heq => ctx.hoeNotPrest hne (heq ▸ hqP))
  have hKm1 : KeepMeta m1 := by
    have hP0_ex : (ExtFrame ⋆ (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
        LkDelStackIdleMem ctx.rm live ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ctx.F)) ctx.mPrest := by
      have e : (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
          LkDelStackIdleMem ctx.rm live ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) =
        (ExtFrame ⋆ (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
          LkDelStackIdleMem ctx.rm live ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ctx.F)) := by ac_rfl
      exact e ▸ ctx.hPrest0
    obtain ⟨mF, mOther, huF, hdF, hFm, _⟩ := sep_iff.mp hP0_ex
    have hSubP : ∀ k, k ∈ mF → k ∈ ctx.mPrest := fun k hk => by
      rw [← huF, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left; exact hk
    have hEqP : ∀ mx, Eq ctx.mPrest mx → (Eq mF ⋆ Eq mOther) mx := fun _ h => by
      subst h; exact sep_iff.mpr ⟨mF, mOther, huF, hdF, rfl, rfl⟩
    have hMpre : (MultiHeapInv rt regs live ⋆ Eq mF ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
         (if oe = 0#64 then emp
          else lkEnvSlots oe oldSlots ⋆
               region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
         Eq mOther)) m := by
      have s := sep_mono_r (P := MultiHeapInv rt regs live ⋆
          lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
          (if oe = 0#64 then emp
           else lkEnvSlots oe oldSlots ⋆
                region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)))
        hEqP ctx.hmTight
      have e : ((MultiHeapInv rt regs live ⋆
          lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
          (if oe = 0#64 then emp
           else lkEnvSlots oe oldSlots ⋆
                region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32))) ⋆
          (Eq mF ⋆ Eq mOther)) =
        (MultiHeapInv rt regs live ⋆ Eq mF ⋆
          (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
           (if oe = 0#64 then emp
            else lkEnvSlots oe oldSlots ⋆
                 region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
           Eq mOther)) := by ac_rfl
      exact e ▸ s
    have hMpost : (MultiHeapInv rt regs' finalLive ⋆ Eq mF ⋆
        (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
         lkEnvSlots ne finalSlots ⋆
         region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
           (allocCap (newCap.toNat * 32) - newCap.toNat * 32) ⋆ Eq mOther)) m1 := by
      have s := sep_mono_r (P := MultiHeapInv rt regs' finalLive ⋆
          lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots ne finalSlots ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
            (allocCap (newCap.toNat * 32) - newCap.toNat * 32)) hEqP hm1
      have e : ((MultiHeapInv rt regs' finalLive ⋆
          lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots ne finalSlots ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
            (allocCap (newCap.toNat * 32) - newCap.toNat * 32)) ⋆ (Eq mF ⋆ Eq mOther)) =
        (MultiHeapInv rt regs' finalLive ⋆ Eq mF ⋆
          (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
           lkEnvSlots ne finalSlots ⋆
           region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
             (allocCap (newCap.toNat * 32) - newCap.toNat * 32) ⋆ Eq mOther)) := by ac_rfl
      exact e ▸ s
    exact hKmF hFm hMpre hMpost (fun p c hlv hpF => hPrestKeep p c hlv (hSubP p hpF)) ctx.hKm0
  have hPrestLift : (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
      LkDelStackIdleMem ctx.rm finalLive ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)
      ctx.mPrest := by
    have hA : (LkDelStackIdleMem ctx.rm live ⋆
        (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F))
        ctx.mPrest := by
      have e : (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
          LkDelStackIdleMem ctx.rm live ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) =
        (LkDelStackIdleMem ctx.rm live ⋆
          (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) :=
               by
        ac_rfl
      exact e ▸ ctx.hPrest0
    obtain ⟨mD, mRestD, huD, hdD, hD, hRestD⟩ := sep_iff.mp hA
    have hD' : LkDelStackIdleMem ctx.rm finalLive mD := by
      refine ⟨hD.1, hD.2.1, fun hpos => ?_⟩
      obtain ⟨dsR, dcb, hneD, hlvD, hleD, hfitD, hlenD, hmD⟩ := hD.2.2 hpos
      have hdInP : ctx.rm.delStack ∈ ctx.mPrest := by
        rw [← huD, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
        exact mem_in_array64_reg_m (by rw [hlenD]; exact hleD) (by simpa [hlenD] using hmD)
          (by omega)
      exact ⟨dsR, dcb, hneD, hPrestKeep ctx.rm.delStack dcb hlvD hdInP, hleD, hfitD, hlenD, hmD⟩
    have e2 : (LkDelStackIdleMem ctx.rm finalLive ⋆
        (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) =
      (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆ LkDelStackIdleMem ctx.rm finalLive ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) := by
      ac_rfl
    exact e2 ▸ sep_iff.mpr ⟨mD, mRestD, huD, hdD, hD', hRestD⟩
  have hObjsInP : (lkHeapObjsMem ctx.H ctx.addrsH ⋆
      (lkRtMetaMem rt ctx.rm ⋆ LkDelStackIdleMem ctx.rm live ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F))
      ctx.mPrest := by
    have e : (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
        LkDelStackIdleMem ctx.rm live ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) =
      (lkHeapObjsMem ctx.H ctx.addrsH ⋆
        (lkRtMetaMem rt ctx.rm ⋆ LkDelStackIdleMem ctx.rm live ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) := by
      ac_rfl
    exact e ▸ ctx.hPrest0
  have hNeNeOe : oe ≠ 0#64 → ne ≠ oe := fun hoeNe heq => by
    have hok1 := hOk.resolve_left hoeNe; rw [heq, hok1.2.2.2.2] at hneNone; cases hneNone
  have hFinalNe : finalLive ne = some (allocCap (newCap.toNat * 32)) := by
    dsimp only [finalLive]
    by_cases hoe0 : oe = 0#64
    · rw [ite_eq_left hoe0, AllocMap.insert_self]
    · rw [ite_eq_right hoe0, AllocMap.erase_ne _ (hNeNeOe hoe0), AllocMap.insert_self]
  have hMem1 : (SfEnvLiveCoreAt rt ctx.H envPtr lkenv ne newCap len 0#64 (ver + 1#64) upGen qi tl
      finalSlots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) m1 := by
    have hP1 : (MultiHeapInv rt regs' finalLive ⋆
        lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
        lkEnvSlots ne finalSlots ⋆
        region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
          (allocCap (newCap.toNat * 32) - newCap.toNat * 32) ⋆
        (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
         LkDelStackIdleMem ctx.rm finalLive ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) m1 :=
             by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨ma, ctx.mPrest, hu, hd, ha, hPrestLift⟩
    have h2 : (((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt ctx.rm ⋆
        lkHeapObjsMem ctx.H ctx.addrsH ⋆ LkDelStackIdleMem ctx.rm finalLive ⋆
        (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
         (if newCap = 0#64 then emp
          else lkEnvSlots ne finalSlots ⋆
               region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
                 (allocCap (newCap.toNat * 32) - newCap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) m1 :=
            by
      rw [ite_eq_right hnc0]
      have e : (MultiHeapInv rt regs' finalLive ⋆
          lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots ne finalSlots ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
            (allocCap (newCap.toNat * 32) - newCap.toNat * 32) ⋆
          (lkRtMetaMem rt ctx.rm ⋆ lkHeapObjsMem ctx.H ctx.addrsH ⋆
           LkDelStackIdleMem ctx.rm finalLive ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) =
        (((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt ctx.rm ⋆
          lkHeapObjsMem ctx.H ctx.addrsH ⋆ LkDelStackIdleMem ctx.rm finalLive ⋆
          (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
           (lkEnvSlots ne finalSlots ⋆
            region (ne + BitVec.ofNat 64 (newCap.toNat * 32))
              (allocCap (newCap.toNat * 32) - newCap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) := by
        ac_rfl
      exact e ▸ hP1
    have h3 : (SfEnvLiveCoreAt rt ctx.H envPtr lkenv ne newCap len 0#64 (ver + 1#64) upGen qi tl
        finalSlots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) m1 :=
            by
      refine sep_mono (P' := SfEnvLiveCoreAt rt ctx.H envPtr lkenv ne newCap len 0#64 (ver + 1#64)
        upGen qi tl finalSlots) (fun _ hc => ⟨regs', finalLive, ctx.rm, ctx.addrsH, ctx.hnd,
        ctx.hdom, ?_, ctx.hne, ctx.hqi, ctx.htl, hFinalProps.1, fun hz => absurd hz hnc0,
        fun _ => ⟨hne0, hncPow, by omega, hnaLe, hnaFit, hFinalNe⟩,
        hFinalProps.2.1, hFinalProps.2.2.1, ?_, ?_, ?_, hc⟩) h2
      · intro p o hp
        have w := ctx.hwf p o hp
        have hpInP : p ∈ ctx.mPrest := by
          obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp hObjsInP
          rw [← huO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
          exact lkHeapObjsMem_has_byte_m ((ctx.hdom p).mp ⟨o, hp⟩) hp hO
        refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, hPrestKeep p o.cap w.2.2.2.2.1 hpInP,
          w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmp => ?_⟩
        have hm0 := w.2.2.2.2.2.2.2 mpD lcap hmp
        refine ⟨hm0.1, hm0.2.1, hFinalLiveKeep mpD lcap hm0.2.2 fun hoeNe heq => ?_⟩
        subst heq
        have hok1 := hOk.resolve_left hoeNe
        have hlcapEq : lcap = oldAlloc := Option.some.inj (hm0.2.2.symm.trans hok1.2.2.2.2)
        have hcapNe : oldCap ≠ 0#64 := fun h => hoeNe (ctx.hoeIff.mpr h)
        have hcapPos : 0 < oldCap.toNat := by
          by_cases hz : oldCap.toNat = 0
          · exact absurd (BitVec.eq_of_toNat_eq hz) hcapNe
          · omega
        have hlpos : 0 < lcap := by omega
        have hmpInP : mpD ∈ ctx.mPrest := by
          obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp hObjsInP
          rw [← huO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
          exact lkHeapObjsMem_has_mpz_byte_m ((ctx.hdom p).mp ⟨o, hp⟩) hp hmp w.2.2.2.2.2.1 hlpos hO
        exact ctx.hoeNotPrest hoeNe hmpInP
      · intro ent hent hst
        have h0 := (hFinalProps.2.2.2 ent).mp ⟨hent, hst⟩; exact ctx.hsnd0 ent h0.1 h0.2
      · intro nm ci hf
        obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := ctx.hcmp0 nm ci hf
        have h1 := (hFinalProps.2.2.2 ent).mpr ⟨hent, hst⟩; exact ⟨ent, h1.1, h1.2, hnm, hh, hci⟩
      · intro ent hent hneU; dsimp only [finalSlots] at hent
        by_cases hoe0 : oe = 0#64
        · rw [ite_eq_left hoe0, List.mem_replicate] at hent; rw [hent.2]; rfl
        · rw [ite_eq_right hoe0] at hent; exact lkEnvRehashFold_unused_name_zero ent hent hneU
    have e3 : (SfEnvLiveCoreAt rt ctx.H envPtr lkenv ne newCap len 0#64 (ver + 1#64) upGen qi tl
        finalSlots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F)) =
      (SfEnvLiveCoreAt rt ctx.H envPtr lkenv ne newCap len 0#64
        (ver + 1#64) upGen qi tl finalSlots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ ExtFrame ⋆ ctx.F) := by
      ac_rfl
    exact e3 ▸ h3
  exact ⟨ctx.H, ctx.errBuf, ctx.pad, ctx.F, ne, newCap, len, 0#64, ver + 1#64, upGen, qi, tl,
    finalSlots, ctx.hLe0, hKm1, hMem1, fun h => absurd h (by decide)⟩

/-- `lkIncSpec` transition on `sfOpsDenEnvFramedWf ... false`: ZERO dead `hIn` parameter (`[P2-1]`),
preserves `LkHeapLeOn (HeapReach H0 Roots) H0 H'` and `KeepMeta m'` via `KeepMetaOnFrame`! -/
theorem lkIncSpec_sfOps_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {m : Mem 64} {Q : Post []}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hInH : ∀ H, LkHeapLeOn (HeapReach H0 Roots) H0 H →
      (∃ F, (LkLiveHeapInvCore rt H ⋆ F) m) →
      o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' => Q () m' ∧
        sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m' envPtr lkenv)
      (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hInc ⊢
  by_cases htriv : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left htriv] at hInc ⊢; exact ⟨hInc, hEnv⟩
  rw [ite_eq_right htriv] at hInc ⊢
  rcases hInc with ⟨hdr, R, hm, hk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨hdr, Eq mR, hmR, fun m' hm' => ?_⟩
  have hQ' : Q () m' := by
    obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
    exact hk m' (sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
  refine ⟨hQ', ?_⟩
  rcases hEnv with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, _⟩
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  have hCoreM : ∃ F0, (LkLiveHeapInvCore rt H ⋆ F0) m := by
    obtain ⟨mCD, mE, hu1, hd1, hCD, _⟩ := sep_iff.mp hmS
    obtain ⟨mC, mD, hu2, hd2, hC, _⟩ := sep_iff.mp hCD
    have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
    have t : (((LkLiveHeapInvCore rt H ⋆ Eq mD) ⋆ Eq mE) ⋆ Eq mRest) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, sep_iff.mpr ⟨mCD, mE, hu1, hd1,
        sep_iff.mpr ⟨mC, mD, hu2, hd2, hCore, rfl⟩, rfl⟩, rfl⟩
    rw [sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
  obtain ⟨eo, heo⟩ := (hInH H hLe hCoreM).resolve_left (fun h => htriv (Or.inl h))
    |>.resolve_left (fun h => htriv (Or.inr h))
  have hHdrEq : hdr = eo.hdr := by
    obtain ⟨F0, hF0⟩ := hCoreM
    obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep ⟨F0, hF0⟩ heo
    dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
    exact upHdrAt_det ⟨R, hm⟩ ⟨_, hoSep⟩
  subst hHdrEq
  have hrcNe : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := lkIncRcN_ne_zero (hwf o eo heo).2.2.2.1
  have hhdrForm : lkIncRcN eo.hdr 1 = { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } := by
    obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_env eo.hdr 1
    cases h1 : lkIncRcN eo.hdr 1
    rw [h1] at ht hoth hcs; dsimp only at ht hoth hcs; subst ht; subst hoth; subst hcs; rfl
  let H' := H.insert o { eo with hdr := { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } }
  have hLeStep : H ⊆_heap H' := by have := lkHeapLe_of_inc heo; rwa [hhdrForm] at this
  have hmemP : o ∈ addrsH := (hdom o).mp ⟨eo, heo⟩
  let Pout := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have h1 : (lkHeapObjsMem H addrsH ⋆ Pout) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkHeapObjsMem H addrsH ⋆ Pout) := by dsimp only [Pout]; ac_rfl
    exact e ▸ t
  have h2 := lkHeapObjsMem_replace_hdr_env (rc' := (lkIncRcN eo.hdr 1).rc) hnd hmemP heo h1 hmR
    (hhdrForm ▸ hm')
  have hKm' : KeepMeta m' := by
    obtain ⟨mO1, mP, huP, hdP, hO1, hP⟩ := sep_iff.mp h1
    have h2' := lkHeapObjsMem_replace_hdr_env (rc' := (lkIncRcN eo.hdr 1).rc) hnd hmemP heo
      (sep_iff.mpr ⟨mO1, mP, huP, hdP, hO1, rfl⟩) hmR (hhdrForm ▸ hm')
    obtain ⟨mO2, _, huP2, hdP2, _, rfl⟩ := sep_iff.mp h2'
    have hPm : (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
        (lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) mP := by
      have e : Pout = (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
          (lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by
        dsimp only [Pout]; ac_rfl
      exact e ▸ hP
    obtain ⟨mMF, mTail, huMT, hdMT, hMF, _⟩ := sep_iff.mp hPm
    obtain ⟨mMH, mExt, huME, hdME, hMH, hExt⟩ := sep_iff.mp hMF
    have hPre : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) m := by
      have t : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) m :=
        sep_iff.mpr ⟨mO1, mP, huP, hdP, rfl,
          sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
      have e : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
        (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) := by ac_rfl
      exact e ▸ t
    have hPost : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) m' := by
      have t : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) m' :=
        sep_iff.mpr ⟨mO2, mP, huP2, hdP2, rfl,
          sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
      have e : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
        (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) := by ac_rfl
      exact e ▸ t
    exact hKmF hExt hPre hPost (fun _ _ hlv _ => hlv) hKm
  have hsep' : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' := by
    have h3 : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m' := by
      have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
        (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
        dsimp only [Pout]; ac_rfl
      exact e ▸ h2
    have h4 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m' := by
      refine sep_mono (P' := SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl
        slots) (fun _ hc => ⟨regs, live, rm, addrsH, hnd, ?_, ?_, hne, hqi, htl, hsl, hc0, hcne,
        hcnt, hpwf, ?_, ?_, hunu, hc⟩) h3
      · intro q; by_cases hqo : q = o
        · subst hqo; simp [H', LkHeapMap.insert, hmemP]
        · simp [H', LkHeapMap.insert, hqo, hdom q]
      · intro q oq hq; by_cases hqo : q = o
        · subst hqo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          have w := hwf q eo heo
          have hpayWf : eo.pay.Wf { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } eo.cap := by
            cases hp : eo.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
          exact ⟨w.1, w.2.1, w.2.2.1, hrcNe, w.2.2.2.2.1, hpayWf,
            fun objs sc hp => w.2.2.2.2.2.2.1 objs sc hp, w.2.2.2.2.2.2.2⟩
        · simp only [H', LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hwf q oq hq
      · intro ent hent hst
        obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
        exact ⟨nm, ci, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci, hcnm, hf⟩
      · intro nm ci hf
        obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
        exact ⟨ent, hent, hst, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci⟩
    have e4 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
    exact e4 ▸ h4
  exact ⟨H', errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe.trans hLeStep.to_on, hKm', hsep', fun h => absurd h (by decide)⟩

/-! ## 2. Extracting `LiveNameIn` & Reachability from `LiveCInfoIn` -/

/-- For ALL 8 `LkConstInfo` variants, reading `declPtr + 8 → vp + 8 → cv + 8` yields `ci.name`! -/
theorem liveCInfoIn_extract_name {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {declPtr vp cv nmP : BitVec 64} {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H declPtr ci)
    (h1 : (cell64 (declPtr + 8#64) vp ⋆ R1) m)
    (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + 8#64) nmP ⋆ R3) m) :
    LiveNameIn H nmP ci.name := by
  have extractCv : ∀ {vp0 : BitVec 64} {cval : LkConstantVal} {cvp0 : BitVec 64}
      {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty vp0 0 (cvp0 :: objs) sc →
      cval.Realizes H LkPersistMap.empty cvp0 →
      vp = vp0 → LiveNameIn H nmP cval.name := by
    intro vp0 cval cvp0 objs sc hvc hcv hvpeq; subst hvpeq
    obtain ⟨_, _, _, _, hov⟩ := liveCtor_extract_hdr_objs hinv hvc
    have h0v : UpCell64 m (vp + 8#64) cvp0 := by
      have h0 := hov 0 (Nat.zero_lt_succ _)
      simpa only [Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        List.getElem_cons_zero] using h0
    have ecv : cv = cvp0 := upCell64_det ⟨R2, h2⟩ h0v; subst ecv
    rcases cval with ⟨nm, lps, ty⟩; rcases hcv with ⟨np, lp, tp, hcc, hnm, _, _⟩
    obtain ⟨_, _, _, _, hoc⟩ := liveCtor_extract_hdr_objs hinv hcc
    have enm : nmP = np := upCell64_det ⟨R3, h3⟩ (by simpa using hoc 0 (by simp))
    subst enm; exact hnm
  cases ci with
  | axInfo v =>
    rcases v with ⟨cval, _⟩; rcases hci with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | defnInfo v =>
    rcases v with ⟨cval, _, _, _, _⟩; rcases hci with ⟨vp0, hc0, cvp0, _, _, _, hvc, hcv, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | thmInfo v =>
    rcases v with ⟨cval, _, _⟩; rcases hci with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | opaqueInfo v =>
    rcases v with ⟨cval, _, _, _⟩; rcases hci with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | quotInfo v =>
    rcases v with ⟨cval, _⟩; rcases hci with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | inductInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, _, cvp0, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | ctorInfo v =>
    rcases v with ⟨cval, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, _, _, hvc, hcv, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | recInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))

/-- The name pointer extracted from `LiveCInfoIn H0 declPtr ci` (when `Roots declPtr`) is
itself reachable in `HeapReach H0 Roots` and realized in `H0`! -/
theorem liveCInfoIn_extract_name_H0 {rt : BitVec 64} {H0 H : LkHeapMap} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {declPtr vp cv nmP : BitVec 64} {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H0 Roots) H0 H) (hRoot : Roots declPtr)
    (hinv : LkLiveHeapInv rt H m) (hci0 : LiveCInfoIn H0 declPtr ci)
    (h1 : (cell64 (declPtr + 8#64) vp ⋆ R1) m)
    (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + 8#64) nmP ⋆ R3) m) :
    HeapReach H0 Roots nmP ∧ LiveNameIn H0 nmP ci.name := by
  have hcl := heapClosed_reach H0 Roots
  have hstepC : ∀ {p : BitVec 64} {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      HeapReach H0 Roots p → LkTwoZoneCtor H0 LkPersistMap.empty p t objs sc →
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc ∧
      ∀ c ∈ objs, HeapReach H0 Roots c := by
    intro p t objs sc hr hc
    refine ⟨?_, fun c hmem => TwoZoneReach.step hr (Or.inl ⟨t, objs, sc, hc, hmem⟩)⟩
    rcases hc with ⟨hne, hns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
    · obtain ⟨o', ho', hpay', ht', hoth', _⟩ := hLe p o hr ho
      exact ⟨hne, hns, Or.inl ⟨o', ho', by rw [ht']; exact ht, by rw [hoth']; exact hoth,
        hpay'.trans hpay⟩⟩
    · cases hpers
  have extractCv0 : ∀ {vp0 : BitVec 64} {cval : LkConstantVal} {cvp0 : BitVec 64}
      {objs : List (BitVec 64)} {sc : List UInt8},
      HeapReach H0 Roots vp0 →
      LkTwoZoneCtor H0 LkPersistMap.empty vp0 0 (cvp0 :: objs) sc →
      cval.Realizes H0 LkPersistMap.empty cvp0 →
      vp = vp0 → HeapReach H0 Roots nmP ∧ LiveNameIn H0 nmP cval.name := by
    intro vp0 cval cvp0 objs sc hrv hvc0 hcv0 hvpeq; subst hvpeq
    obtain ⟨hvc, hrc⟩ := hstepC hrv hvc0
    have hrcv : HeapReach H0 Roots cvp0 := hrc cvp0 List.mem_cons_self
    obtain ⟨_, _, _, _, hov⟩ := liveCtor_extract_hdr_objs hinv hvc
    have ecv : cv = cvp0 := upCell64_det ⟨R2, h2⟩ (by simpa using hov 0 (Nat.zero_lt_succ _))
    subst ecv
    rcases cval with ⟨nm, lps, ty⟩; rcases hcv0 with ⟨np, lp, tp, hcc0, hnm0, _, _⟩
    obtain ⟨hcc, hrn⟩ := hstepC hrcv hcc0
    obtain ⟨_, _, _, _, hoc⟩ := liveCtor_extract_hdr_objs hinv hcc
    have enm : nmP = np := upCell64_det ⟨R3, h3⟩ (by simpa using hoc 0 (by simp))
    subst enm; exact ⟨hrn nmP List.mem_cons_self, hnm0⟩
  have hrd : HeapReach H0 Roots declPtr := TwoZoneReach.root hRoot
  cases ci with
  | axInfo v =>
    rcases v with ⟨cval, _⟩; rcases hci0 with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | defnInfo v =>
    rcases v with ⟨cval, _, _, _, _⟩; rcases hci0 with ⟨vp0, hc0, cvp0, _, _, _, hvc, hcv, _, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | thmInfo v =>
    rcases v with ⟨cval, _, _⟩; rcases hci0 with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | opaqueInfo v =>
    rcases v with ⟨cval, _, _, _⟩; rcases hci0 with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | quotInfo v =>
    rcases v with ⟨cval, _⟩; rcases hci0 with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | inductInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci0 with ⟨vp0, hc0, _, cvp0, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | ctorInfo v =>
    rcases v with ⟨cval, _, _, _, _, _⟩
    rcases hci0 with ⟨vp0, hc0, cvp0, _, _, _, _, hvc, hcv, _, _, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | recInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _⟩
    rcases hci0 with ⟨vp0, hc0, cvp0, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    obtain ⟨hc, hrv⟩ := hstepC hrd hc0
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc
    exact extractCv0 (hrv vp0 List.mem_cons_self) hvc hcv
      (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))

theorem liveNameIn_in_heap_or_scalar {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo := by
  cases nm with
  | anonymous => have hp : p = 1#64 := h; subst hp; right; left; decide
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hpers, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hpers

theorem liveCInfoIn_in_heap {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : ∃ eo, H p = some eo := by
  have ofCtor : ∀ {t objs sc},
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc → ∃ eo, H p = some eo :=
    fun ⟨_, _, h1⟩ => by
      rcases h1 with ⟨eo, heo, _⟩ | ⟨_, hpers, _⟩
      · exact ⟨eo, heo⟩
      · cases hpers
  cases ci <;> exact ofCtor h.choose_spec.1

/-! ## 3. `lkEnvInsertPhase2Spec` & `AddConstFaithful` (`sfOpsDen_addConstFaithful`) -/

private def SfEnvRestInv (rt : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr es cap : BitVec 64) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (ExtFrame KeepMeta R : Mem 64 → Prop) (lkenv : LkEnv) (slots : List LkEnvSlot)
    (mR : Mem 64) : Prop :=
  R mR ∧
  ∃ (H' : LkHeapMap) (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta)
    (addrsH' : List (BitVec 64)) (errBuf' pad' : BitVec 32) (F' : Mem 64 → Prop) (mOrig : Mem 64),
    LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
    KeepMeta mOrig ∧
    (∃ mPre, (Eq mPre ⋆ Eq mR) mOrig) ∧
    addrsH'.Nodup ∧ (∀ p, (∃ o, H' p = some o) ↔ p ∈ addrsH') ∧
    (∀ p o, H' p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live' p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap)) ∧
    cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
    live' es = some (allocCap (cap.toNat * 32)) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H' ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H' ent.cinfo ci) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
    ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
      LkDelStackIdleMem rm' live') ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
     region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
     ExtFrame ⋆ F') mR

private theorem keepMeta_of_sfRestInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr es cap : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop} {H' : LkHeapMap} {regs' : List RegionEntry}
    {live' : AllocMap} {rm' : LkRtMeta} {addrsH' : List (BitVec 64)}
    {errBuf' pad' : BitVec 32} {F' : Mem 64 → Prop} {mR mOrig mNew mPre mES : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hKmO : KeepMeta mOrig)
    (hOrig : (Eq mPre ⋆ Eq mR) mOrig)
    (hNew : (Eq mES ⋆ Eq mR) mNew)
    (hPR : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
        LkDelStackIdleMem rm' live') ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
       region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
       ExtFrame ⋆ F') mR) : KeepMeta mNew := by
  have hRm : (MultiHeapInv rt regs' live' ⋆ ExtFrame ⋆
      (lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆ LkDelStackIdleMem rm' live' ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
       region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
       F')) mR := by
    have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
        LkDelStackIdleMem rm' live') ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
       region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
       ExtFrame ⋆ F') =
      (MultiHeapInv rt regs' live' ⋆ ExtFrame ⋆
        (lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆ LkDelStackIdleMem rm' live' ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap
           (cap.toNat * 32) - cap.toNat * 32) ⋆
         F')) := by ac_rfl
    exact e ▸ hPR
  obtain ⟨mMF, mTail, huMT, hdMT, hMF, _⟩ := sep_iff.mp hRm
  obtain ⟨mMH, mExt, huME, hdME, hMH, hExt⟩ := sep_iff.mp hMF
  have hPack : ∀ {mx mA : Mem 64}, (Eq mA ⋆ Eq mR) mx →
      (MultiHeapInv rt regs' live' ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mA)) mx := by
    intro mx mA hA
    obtain ⟨_, _, huA, hdA, rfl, rfl⟩ := sep_iff.mp hA
    have t : (Eq mA ⋆ ((MultiHeapInv rt regs' live' ⋆ Eq mExt) ⋆ Eq mTail)) mx :=
      sep_iff.mpr ⟨mA, mR, huA, hdA, rfl,
        sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
    have e : (Eq mA ⋆ ((MultiHeapInv rt regs' live' ⋆ Eq mExt) ⋆ Eq mTail)) =
      (MultiHeapInv rt regs' live' ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mA)) := by ac_rfl
    exact e ▸ t
  exact hKmF.same_live hExt (hPack hOrig) (hPack hNew) hKmO

private theorem sfOpsDenEnv_split_restInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr es cap len tombs ver upEnv upGen : BitVec 64} {qi tl : BitVec 32}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta R : Mem 64 → Prop}
    {lkenv : LkEnv} {slots : List LkEnvSlot} {m : Mem 64}
    (hcap0 : cap ≠ 0#64) (hsl : slots.length = cap.toNat)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hm : (lkEnvFullMem envPtr es cap len tombs qi tl ver upEnv upGen ⋆
      lkEnvSlots es slots ⋆ R) m) :
    envPtr ≠ 0#64 ∧ es ≠ 0#64 ∧ upEnv = 0#64 ∧
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
    (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
      SfEnvRestInv rt addrs opsPtr es cap H0 Roots ExtFrame KeepMeta R lkenv slots) m := by
  rcases hEnv with ⟨H, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    hLe0, hKm0, hsep0, _⟩
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS0, mRest0, huS0, hdS0, hS0, hRest0⟩ := sep_iff.mp hSep1
  rcases hS0 with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl0, _, hcne,
    hcnt0, hpwf0, hsnd0, hcmp0, hun0, hmS0⟩
  have hmem0 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆ ExtFrame ⋆ F) m := by
    have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
    have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆ ExtFrame ⋆ F) := by ac_rfl
    exact e ▸ t
  have hED : es = es0 ∧ cap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
      ver = ver0 ∧ upEnv = 0#64 ∧ upGen = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_m (by rwa [sep_assoc] at hm) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hED
  have hSlEq : slots = slots0 := by
    have hS1 : (lkEnvSlots es slots ⋆
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R)) m := by
      have e : (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots ⋆ R) =
        (lkEnvSlots es slots ⋆
          (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R)) := by ac_rfl
      exact e ▸ hm
    have hS0' : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m :=
      by rw [ite_eq_right hcap0] at hmem0; sep_pick hmem0
    obtain ⟨F0, hF0⟩ := hS0'; exact lkEnvSlots_det_m (hsl.trans hsl0.symm) hS1 hF0
  subst hSlEq
  let Prest := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
    ExtFrame ⋆ F
  have hM0 : ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
      Prest) m := by
    rw [ite_eq_right hcap0] at hmem0
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) =
      ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
        Prest) := by dsimp only [Prest]; ac_rfl
    exact e ▸ hmem0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hM0
  obtain ⟨mRR, hmRR, hPRR⟩ := sep_tighten_r hm
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen)
    (hasFixedDom_lkEnvSlots es slots)
  have rflR : mR0 = mRR := sep_fixedDom_cancel hD hD hmR0 hmRR
  subst rflR
  obtain ⟨mA, _, hu, hd, hA, rfl⟩ := sep_iff.mp hmRR
  have hce := hcne hcap0
  refine ⟨hne, hce.1, rfl, hqi, htl, hcnt0, hpwf0,
    sep_iff.mpr ⟨mA, mR0, hu, hd, hA, hPRR, H, regs, live, rm, addrsH, errBuf, pad, F, m,
      hLe0, hKm0, ⟨mA, sep_iff.mpr ⟨mA, mR0, hu, hd, rfl, rfl⟩⟩, hnd, hdom, hwf,
      hce.2.2.2.1, hce.2.2.2.2.1, hce.2.2.2.2.2, hsnd0, hcmp0, hun0, hPR0⟩⟩

private theorem sfOpsDen_insertPhase2_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr declPtr name : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {ci : LkConstInfo}
    {es cap len tombs ver upEnv upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hCi0 : LiveCInfoIn H0 declPtr ci) (hRootDecl : Roots declPtr)
    (hNm0 : LiveNameIn H0 name ci.name) (hReachNm : HeapReach H0 Roots name)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hP2 : lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl ver
      upEnv upGen slots R m Q) :
    ∃ R' : Mem 64 → Prop,
      lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl ver
        upEnv upGen slots R' m
        (fun (rc, ()) m2 =>
          Q (rc, ()) m2 ∧
          (rc = 0#32 → ∃ lkenv',
            sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m2 envPtr lkenv' ∧
            lkenv.addConst ci = some lkenv')) := by
  rcases hP2 with ⟨hcap0, hpow, hclt, hsl, hm, hbr⟩
  obtain ⟨hne, hes0, rfl, hqi, htl, hcnt, hpwf, hmInv⟩ :=
    sfOpsDenEnv_split_restInv hcap0 hsl hEnv hm
  let InvR := SfEnvRestInv rt addrs opsPtr es cap H0 Roots ExtFrame KeepMeta R lkenv slots
  have hWeak : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ InvR) mx → (P ⋆ R) mx := by
    intro P mx hx; obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx
    exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
  refine ⟨InvR, hcap0, hpow, hclt, hsl, hmInv, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (ci.name.hash &&& (cap - 1#64)) cap cap
      cap.toNat with
  | none => rw [hfi] at hbr; dsimp only at hbr ⊢; exact ⟨hbr, fun h => absurd h (by decide)⟩
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩
    rw [hfi] at hbr; dsimp only at hbr ⊢
    let tombs' := if reusedTomb then tombs - 1#64 else tombs
    intro m0 hm0
    have h1 := hbr m0 (hWeak hm0)
    have hEnv0 : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m0 envPtr
        lkenv := by
      obtain ⟨mES, mR0, hu0, hd0, hES, _, H', regs', live', rm', addrsH', errBuf', pad', F',
        mOrig, hLe', hKmO, ⟨mPre, hOrig⟩, hnd', hdom', hwf', haLe', haFit', hlvE', hsnd', hcmp',
        hun', hP0⟩ := sep_iff.mp hm0
      have hKm0 := keepMeta_of_sfRestInv hKmF hKmO hOrig
        (sep_iff.mpr ⟨mES, mR0, hu0, hd0, rfl, rfl⟩) hP0
      have hmem0' : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tombs' ver upGen qi tl slots ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆ ExtFrame ⋆ F') m0 := by
        have hA : (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
            LkDelStackIdleMem rm' live' ⋆
            (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆ ExtFrame ⋆ F')) m0 := by
          rw [ite_eq_right hcap0]
          have t : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
              lkEnvSlots es slots) ⋆
              ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
                LkDelStackIdleMem rm' live') ⋆
               lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F')) m0 :=
            sep_iff.mpr ⟨mES, mR0, hu0, hd0, hES, hP0⟩
          have e : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
              lkEnvSlots es slots) ⋆
              ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
                LkDelStackIdleMem rm' live') ⋆
               lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F')) =
            (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH' ⋆
              LkDelStackIdleMem rm' live' ⋆
              (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
               (lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
              (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆ ExtFrame ⋆ F')) := by
            ac_rfl
          exact e ▸ t
        have hB := sep_mono (P' := SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tombs' ver upGen
          qi tl slots) (fun _ hc => ⟨regs', live', rm', addrsH', hnd', hdom', hwf', hne, hqi, htl,
          hsl, fun hz => absurd hz hcap0, fun _ => ⟨hes0, hpow, hclt, haLe', haFit', hlvE'⟩,
          hcnt, hpwf, hsnd', hcmp', hun', hc⟩) hA
        have e2 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tombs' ver upGen qi tl slots ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆ ExtFrame ⋆ F')) =
          (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tombs' ver upGen qi tl slots ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆ ExtFrame ⋆ F') := by ac_rfl
        exact e2 ▸ hB
      exact ⟨H', errBuf', pad', F', es, cap, len, tombs', ver, upGen, qi, tl, slots,
        hLe', hKm0, hmem0', fun h => absurd h (by decide)⟩
    refine lkIncSpec_mono_m _ _ _ _ _ _
      (lkIncSpec_sfOps_step hKmF hEnv0
        (fun Hx hLeX _ => liveNameIn_in_heap_or_scalar
          (liveNameIn_mono_on hLeX (heapClosed_reach H0 Roots) hReachNm hNm0)) h1) ?_
    rintro ⟨⟩ m1 ⟨h2, hEnv1⟩
    refine lkIncSpec_mono_m _ _ _ _ _ _
      (lkIncSpec_sfOps_step hKmF hEnv1
        (fun Hx hLeX _ => Or.inr (Or.inr (liveCInfoIn_in_heap
          (liveCInfoIn_mono_on hLeX (heapClosed_reach H0 Roots)
            (TwoZoneReach.root hRootDecl) hCi0))))
        h2) ?_
    rintro ⟨⟩ m2 ⟨⟨R2, hm2R, hk3⟩, hEnv2⟩
    let InvR2 := SfEnvRestInv rt addrs opsPtr es cap H0 Roots ExtFrame KeepMeta R2 lkenv slots
    have hWeak2 : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ InvR2) mx → (P ⋆ R2) mx := by
      intro P mx hx; obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx
      exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
    obtain ⟨_, _, _, _, _, _, _, hm2Inv⟩ := sfOpsDenEnv_split_restInv hcap0 hsl hEnv2 hm2R
    refine ⟨InvR2, hm2Inv, fun m3 hm3 => ⟨hk3 m3 (hWeak2 hm3), fun _ => ?_⟩⟩
    obtain ⟨hdst, hdstNe, hsl', hcnt', hpwf', hmemIff⟩ :=
      lkEnvFindInsertSlot_set_props hcap0 hpow hsl hpwf hfi (name := name) (cinfo := declPtr)
    have hltCap : len.toNat < cap.toNat := by
      rw [← hcnt, ← hsl]; exact lkEnvCountUsed_lt_of_nonused hdst hdstNe
    have hlenSucc : (len + 1#64).toNat = len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hFresh]
    let lkenv' : LkEnv :=
      { constants := (ci.name, ci) :: lkenv.constants
        quotInit := lkenv.quotInit
        trustLevel := lkenv.trustLevel }
    have hAddEq : lkenv.addConst ci = some lkenv' := by unfold LkEnv.addConst; simp [hcF, lkenv']
    refine ⟨lkenv', ?_, hAddEq⟩
    obtain ⟨mES, mR3, hu3, hd3, hES, _, H3, regs3, live3, rm3, addrsH3, errBuf3, pad3, F3,
      mOrig3, hLe3, hKmO3, ⟨mPre3, hOrig3⟩, hnd3, hdom3, hwf3, haLe3, haFit3, hlvE3, hsnd3,
      hcmp3, hun3, hP3⟩ := sep_iff.mp hm3
    have hKm3 := keepMeta_of_sfRestInv hKmF hKmO3 hOrig3
      (sep_iff.mpr ⟨mES, mR3, hu3, hd3, rfl, rfl⟩) hP3
    let slots' := slots.set dst.toNat ⟨name, ci.name.hash, declPtr, 1#64⟩
    have hNm3 : LiveNameIn H3 name ci.name :=
      liveNameIn_mono_on hLe3 (heapClosed_reach H0 Roots) hReachNm hNm0
    have hCi3 : LiveCInfoIn H3 declPtr ci :=
      liveCInfoIn_mono_on hLe3 (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hCi0
    have hmem3' : (SfEnvLiveCoreAt rt H3 envPtr lkenv' es cap (len + 1#64) tombs' (ver + 1#64)
        upGen qi tl slots' ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3) m3 := by
      have hA : (((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3 ⋆
          LkDelStackIdleMem rm3 live3 ⋆
          (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots' ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3)) m3 := by
        rw [ite_eq_right hcap0]
        have t : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
            lkEnvSlots es slots') ⋆
            ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3 ⋆
              LkDelStackIdleMem rm3 live3) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F3)) m3 :=
          sep_iff.mpr ⟨mES, mR3, hu3, hd3, hES, hP3⟩
        have e : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
            lkEnvSlots es slots') ⋆
            ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3 ⋆
              LkDelStackIdleMem rm3 live3) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F3)) =
          (((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3 ⋆
            LkDelStackIdleMem rm3 live3 ⋆
            (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
             (lkEnvSlots es slots' ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3)) := by
          ac_rfl
        exact e ▸ t
      have hB : (SfEnvLiveCoreAt rt H3 envPtr lkenv' es cap (len + 1#64) tombs' (ver + 1#64) upGen
          qi tl slots' ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3)) m3 := by
        refine sep_mono (P' := SfEnvLiveCoreAt rt H3 envPtr lkenv' es cap (len + 1#64) tombs'
          (ver + 1#64) upGen qi tl slots') (fun _ hc => ⟨regs3, live3, rm3, addrsH3, hnd3, hdom3,
          hwf3, hne, hqi, htl, hsl'.trans hsl, fun hz => absurd hz hcap0,
          fun _ => ⟨hes0, hpow, hclt, haLe3, haFit3, hlvE3⟩,
          by rw [hlenSucc, ← hcnt]; exact hcnt', hpwf', ?_, ?_, ?_, hc⟩) hA
        · intro ent hent hst
          rcases (hmemIff ent).mp ⟨hent, hst⟩ with rfl | ⟨hOld, hOldU⟩
          · exact ⟨ci.name, ci, hNm3, rfl, hCi3, rfl, by unfold LkEnv.find?; simp [lkenv']⟩
          · obtain ⟨nm, c0, hnm, hh, hci0', hcnm, hf⟩ := hsnd3 ent hOld hOldU
            have hneNm : ci.name ≠ nm := fun he => by subst he; rw [hFresh] at hf; cases hf
            refine ⟨nm, c0, hnm, hh, hci0', hcnm, ?_⟩
            unfold LkEnv.find? at hf ⊢
            simp only [lkenv', List.find?_cons, beq_eq_false_iff_ne.mpr hneNm]; exact hf
        · intro nm c0 hf
          unfold LkEnv.find? at hf; dsimp only [lkenv'] at hf
          by_cases hEq : ci.name = nm
          · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
              Option.some.injEq] at hf; subst hf
            have h1u : ((⟨name, ci.name.hash, declPtr, 1#64⟩ : LkEnvSlot).state &&& 3#64) = 1#64 :=
              show (1#64 &&& 3#64) = 1#64 from by decide
            have hIn := (hmemIff ⟨name, ci.name.hash, declPtr, 1#64⟩).mpr (Or.inl rfl)
            exact ⟨⟨name, ci.name.hash, declPtr, 1#64⟩, hIn.1, h1u, hNm3, rfl, hCi3⟩
          · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
            obtain ⟨ent, hent, hst, hnm, hh, hci0'⟩ := hcmp3 nm c0 hf
            have hIn := (hmemIff ent).mpr (Or.inr ⟨hent, hst⟩)
            exact ⟨ent, hIn.1, hIn.2, hnm, hh, hci0'⟩
        · intro ent hent hneU
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
          have hj' : j < slots.length := hsl' ▸ hj
          by_cases hjd : j = dst.toNat
          · subst hjd; dsimp only [slots'] at hneU; rw [List.getElem_set_self] at hneU
            exact absurd (show (1#64 &&& 3#64) = 1#64 from by decide) hneU
          · dsimp only [slots'] at hneU ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hneU ⊢
            exact hun3 (slots[j]'hj') (List.getElem_mem hj') hneU
      have e2 : (SfEnvLiveCoreAt rt H3 envPtr lkenv' es cap (len + 1#64) tombs' (ver + 1#64) upGen
          qi tl slots' ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3)) =
        (SfEnvLiveCoreAt rt H3 envPtr lkenv' es cap (len + 1#64) tombs' (ver + 1#64) upGen qi tl
          slots' ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆ ExtFrame ⋆ F3) := by ac_rfl
      exact e2 ▸ hB
    exact ⟨H3, errBuf3, pad3, F3, es, cap, len + 1#64, tombs', ver + 1#64, upGen, qi, tl, slots',
      hLe3, hKm3, hmem3', fun h => absurd h (by decide)⟩

private theorem lkEnvInsertPhase2Spec_mono {env cinfo name h es cap len tombs ver upEnv upGen :
    BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64}
    {Q1 Q2 : Post [i32]}
    (h1 : lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m
      Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m Q2 := by
  rcases h1 with ⟨hc, hp, hl, hs, hm, hbr⟩
  refine ⟨hc, hp, hl, hs, hm, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat with
  | none => rw [hfi] at hbr; exact hi _ _ hbr
  | some p =>
    rcases p with ⟨dst, rt_⟩; rw [hfi] at hbr; dsimp only at hbr ⊢
    intro m0 hm0
    exact lkIncSpec_mono_m _ _ _ _ _ _ (hbr m0 hm0) fun _ _ h2 =>
      lkIncSpec_mono_m _ _ _ _ _ _ h2 fun _ _ ⟨R2, hm2, hk3⟩ =>
        ⟨R2, hm2, fun m3 hm3 => hi _ _ (hk3 m3 hm3)⟩

/-- Single-step `lkEnvInsertCoreSpec` (`allowOw = 0#32`) faithfulness theorem on
`sfOpsDenEnvFramedWf ... false` (ZERO `StickyHeap`, ZERO `IntervalNotInLive`)! -/
theorem sfOpsDen_addConst_step {rt pool envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {ci : LkConstInfo}
    {m1 : Mem 64} {Q : Post [i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hCi0 : LiveCInfoIn H0 declPtr ci) (hRootDecl : Roots declPtr)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1 envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hIns : lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1 Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1
      (fun (rc, ()) m2 =>
        Q (rc, ()) m2 ∧
        (rc = 0#32 → ∃ lkenv',
          sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m2 envPtr lkenv' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvInsertCoreSpec] at hIns ⊢
  by_cases hbad : declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left hbad] at hIns ⊢; exact ⟨hIns, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hbad] at hIns ⊢
  have hns : isTaggedScalar declPtr = false := Bool.eq_false_iff.mpr fun h => hbad (Or.inr h)
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hIns ⊢
  rw [hns] at hIns ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hIns ⊢
  rcases hIns with ⟨hdr, Rh, hmh, h0⟩
  refine ⟨hdr, Rh, hmh, ?_⟩
  by_cases hk : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk] at h0 ⊢; exact ⟨h0, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hk] at h0 ⊢
  dsimp only [lkCinfoCValFieldSpec] at h0 ⊢
  rcases h0 with ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, h1⟩
  refine ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hn0 : name = 0#64
  · rw [ite_eq_left hn0] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hn0] at h1 ⊢
  obtain ⟨Hcur, ebC, padC, FC, esC, capC, lenC, tombC, verC, upGenC, qiC, tlC, slotsC,
    hLeC, _, _, hInvC, hsepC⟩ := sfOpsDenEnvFramedWf_to_core hEnv
  obtain ⟨hReachNm, hNm0⟩ := liveCInfoIn_extract_name_H0 hLeC hRootDecl hInvC hCi0 hm1 hm2 hm3
  have hNmCur : LiveNameIn Hcur name ci.name :=
    liveNameIn_mono_on hLeC (heapClosed_reach H0 Roots) hReachNm hNm0
  rcases h1 with ⟨qnm, es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R, hqnm, hmEnv, hbr⟩
  have hqEq : ci.name = qnm := liveNameIn_eq_of_upNameAt hInvC hNmCur hqnm
  subst hqEq
  have hEnvCells : (lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆
      (if capC = 0#64 then emp else lkEnvSlots esC slotsC ⋆
        region (esC + BitVec.ofNat 64 (capC.toNat * 32))
          (allocCap (capC.toNat * 32) - capC.toNat * 32)) ⋆
      (fun mx => ∃ (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta)
        (addrsH' : List (BitVec 64)) (mR' : Mem 64),
        (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem Hcur addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆ Eq mR') mx)) m1 ∧
      (capC ≠ 0#64 → esC ≠ 0#64) := by
    have h1' :
      (SfEnvLiveCoreAt rt Hcur envPtr lkenv esC capC lenC tombC verC upGenC qiC tlC slotsC ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebC padC ⋆ ExtFrame ⋆ FC)) m1 := by
      have e :
        (SfEnvLiveCoreAt rt Hcur envPtr lkenv esC capC lenC tombC verC upGenC qiC tlC slotsC ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebC padC ⋆ ExtFrame ⋆ FC) =
        (SfEnvLiveCoreAt rt Hcur envPtr lkenv esC capC lenC tombC verC upGenC qiC tlC slotsC ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebC padC ⋆ ExtFrame ⋆ FC)) := by ac_rfl
      exact e ▸ hsepC
    obtain ⟨mS, mR', huS, hdS, hS, _⟩ := sep_iff.mp h1'
    rcases hS with ⟨regs', live', rm', addrsH', _, _, _, _, _, _, _, _, hcne', _, _, _, _, _, hmS⟩
    refine ⟨?_, fun hcn => (hcne' hcn).1⟩
    have t : ((lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆
        (if capC = 0#64 then emp else lkEnvSlots esC slotsC ⋆
          region (esC + BitVec.ofNat 64 (capC.toNat * 32))
            (allocCap (capC.toNat * 32) - capC.toNat * 32))) ⋆
        (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem Hcur addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆ Eq mR')) m1 := by
      have s : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem Hcur addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆
          (lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆
           (if capC = 0#64 then emp else lkEnvSlots esC slotsC ⋆
             region (esC + BitVec.ofNat 64 (capC.toNat * 32))
               (allocCap (capC.toNat * 32) - capC.toNat * 32)))) ⋆ Eq mR') m1 :=
        sep_iff.mpr ⟨mS, mR', huS, hdS, hmS, rfl⟩
      have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem Hcur addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆
          (lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆
           (if capC = 0#64 then emp else lkEnvSlots esC slotsC ⋆
             region (esC + BitVec.ofNat 64 (capC.toNat * 32))
               (allocCap (capC.toNat * 32) - capC.toNat * 32)))) ⋆ Eq mR') =
        ((lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆
          (if capC = 0#64 then emp else lkEnvSlots esC slotsC ⋆
            region (esC + BitVec.ofNat 64 (capC.toNat * 32))
              (allocCap (capC.toNat * 32) - capC.toNat * 32))) ⋆
          (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem Hcur addrsH' ⋆
            LkDelStackIdleMem rm' live' ⋆ Eq mR')) := by ac_rfl
      exact e ▸ s
    exact sep_mono_r (fun _ h => ⟨regs', live', rm', addrsH', mR', h⟩) t
  have hDet : es = esC ∧ cap = capC ∧ upEnv = 0#64 := by
    have hEc1 := hEnvCells.1
    have h2 : ∃ F2, (lkEnvFullMem envPtr esC capC lenC tombC qiC tlC verC 0#64 upGenC ⋆ F2) m1 := by
      sep_pick hEc1
    obtain ⟨F2, hf2⟩ := h2
    have hd := lkEnvFullMem_det_m (by rwa [sep_assoc] at hmEnv) hf2
    exact ⟨hd.1, hd.2.1, hd.2.2.2.2.2.2.2.1⟩
  obtain ⟨hEsEq, hCapEq, rfl⟩ := hDet
  have hAfterLocal : ∀ {R0 : Mem 64 → Prop},
      (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
       (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R0) m1 →
      lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
        es cap len tombs qi tl ver 0#64 upGen slots R0 m1 Q →
      ∃ R1 : Mem 64 → Prop,
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R1) m1 ∧
        lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
          es cap len tombs qi tl ver 0#64 upGen slots R1 m1
          (fun (rc, ()) m2 =>
            Q (rc, ()) m2 ∧
            (rc = 0#32 → ∃ lkenv',
              sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m2 envPtr lkenv'
                ∧
              lkenv.addConst ci = some lkenv')) := by
    intro R0 hmE0 hAL
    have hnoUp : ¬ ((0#32 : BitVec 32) = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64) := fun hx => hx.2 rfl
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec] at hAL
    rw [ite_eq_right hnoUp] at hAL
    by_cases hc0 : cap = 0#64
    · rw [ite_eq_left hc0] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_left hc0]
      refine lkEnvRehashSpec_mono_m _ _ _ _ _ _ (lkEnvRehashSpec_sfOps_step hKmF hEnv hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      obtain ⟨R1', hP2'⟩ := sfOpsDen_insertPhase2_step hKmF hCi0 hRootDecl hNm0 hReachNm
        (hEnvR hok0) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hP2'
    rw [ite_eq_right hc0] at hAL
    by_cases hgrow : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · rw [ite_eq_left hgrow] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_left hgrow]
      refine lkEnvRehashSpec_mono_m _ _ _ _ _ _ (lkEnvRehashSpec_sfOps_step hKmF hEnv hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      obtain ⟨R1', hP2'⟩ := sfOpsDen_insertPhase2_step hKmF hCi0 hRootDecl hNm0 hReachNm
        (hEnvR hok0) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hP2'
    rw [ite_eq_right hgrow] at hAL
    dsimp only [lkEnvInsertSlotWrap] at hAL; rw [ite_eq_left rfl] at hAL
    obtain ⟨R1', hP2'⟩ :=
      sfOpsDen_insertPhase2_step hKmF hCi0 hRootDecl hNm0 hReachNm hEnv hFresh hAL
    have hesNe : es ≠ 0#64 := by rw [hEsEq]; exact hEnvCells.2 (hCapEq ▸ hc0)
    refine ⟨R1', ?_, ?_⟩
    · rw [ite_eq_left ⟨hc0, hesNe⟩]; exact hP2'.2.2.2.2.1
    · dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec, lkEnvInsertSlotWrap]
      rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_right hgrow, ite_eq_left rfl]; exact hP2'
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr
    rcases hbr with ⟨kns, hpow, hclt, hsl, hmeta, hres⟩
    cases hfs : lkEnvFindSlot slots kns ci.name.hash ci.name (cap - 1#64)
        (ci.name.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      rw [hfs] at hres; dsimp only at hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R, hqnm, hmEnv, ?_⟩
      rw [ite_eq_left hloc]; refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; exact ⟨hres, fun h => absurd h (by decide)⟩
    | none =>
      rw [hfs] at hres; dsimp only at hres
      obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
      rw [ite_eq_left hloc]; refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; exact hAL'
  · rw [ite_eq_right hloc] at hbr
    obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hbr
    refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
    rw [ite_eq_right hloc]; exact hAL'

/-- Exact discharge of `DeclCicBridgeCore.AddConstFaithful` directly on
`sfOpsLkHeapDenFramedWf ... false`! -/
theorem sfOpsDen_addConstFaithful
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv0 lkenv : LkEnv} {lps : List LkName} {ci : LkConstInfo}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hCi0 : LiveCInfoIn H0 declPtr ci) (hRootDecl : Roots declPtr) :
    AddConstFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv0 lps false)
      rt pool envPtr declPtr lkenv ci :=
  fun hEnv hFresh hIns => sfOpsDen_addConst_step hKmF hCi0 hRootDecl hEnv hFresh hIns

/-! ## 4. One-Way `CleanUpdFaithful` (`sfOpsDen_cleanUpdFaithful`) -/

/-- Exact discharge of `DeclCicBridgeCore.CleanUpdFaithful` on `sfOpsLkHeapDenFramedWf ... false`
using one-way real-C0-realizable `AddDeclCoreExtCompat.clean_upd_preserves` +
`lkEnvCleanBitDelta_preserves_slots_wf` + `KeepMetaOnFrame.same_live`! -/
theorem sfOpsDen_cleanUpdFaithful
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv0 : LkEnv} {lps : List LkName}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hCi0 : ∃ ciVal, LiveCInfoIn H0 declPtr ciVal) (hRootDecl : Roots declPtr) :
    CleanUpdFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv0 lps false)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr := by
  intro lkenv' m2 Q hEnv hCall
  obtain ⟨Q', hExtCall, hQ'⟩ := lkFullLayer3Base_unwrap_extern
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCall
  obtain ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, _, hInvH, hsep⟩ := sfOpsDenEnvFramedWf_to_core hEnv
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m2 := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  let Ptail := lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
    (if cap = 0#64 then emp
     else region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  have hSplit : ((MultiHeapInv rt regs live ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots))) ⋆ Ptail) m2 := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m2 :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    by_cases hcap0 : cap = 0#64
    · rw [ite_eq_left hcap0] at t ⊢
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ emp)) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
        ((MultiHeapInv rt regs live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ emp)) ⋆
          (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆ emp ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
        simp only [sep_emp]; ac_rfl
      dsimp only [Ptail]; rw [ite_eq_left hcap0]; exact e ▸ t
    · rw [ite_eq_right hcap0] at t ⊢
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
        ((MultiHeapInv rt regs live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots)) ⋆
          (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
      dsimp only [Ptail]; rw [ite_eq_right hcap0]; exact e ▸ t
  obtain ⟨mR, hmR, hPtail⟩ := sep_tighten_r hSplit
  have hCiH : ∃ ciVal, LiveCInfoIn H declPtr ciVal := by
    obtain ⟨ciVal, hci0'⟩ := hCi0
    exact ⟨ciVal, liveCInfoIn_mono_on hLe (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl)
      hci0'⟩
  have hPres := hExt.clean_upd_preserves hInvH hne hsl hCiH hsnd hmR hExtCall
  have hniUpd : "lk_env_update_clean_single" ∉ lkAddDeclIndFullFns.map Fn.name :=
    notin_lkAddDeclIndFullFns_of_any_false "lk_env_update_clean_single" (by t_kernel_rfl)
  have hEnter := lkFullLayer3Base_enter_extern (Γext := Γext) (Ψ := Ψ) (ro := ro) hniUpd hPres
  rcases hEnter with ⟨Q0, h0, hq0⟩
  refine ⟨Q0, h0, fun r m3 h => ?_⟩
  obtain ⟨hq', regs', slots', _, hDelta, hm3⟩ := hq0 r m3 h
  refine ⟨hQ' r m3 hq', ?_⟩
  obtain ⟨hsl', hcnt', hpwf', hElem⟩ := lkEnvCleanBitDelta_preserves_slots_wf hpwf hDelta
  -- `KeepMeta m3` via `KeepMetaOnFrame.same_live` (`ExtFrame` lives in `mR`)!
  have hKm3 : KeepMeta m3 := by
    have hPm : (ExtFrame ⋆ (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (if cap = 0#64 then emp
         else region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) mR := by
      have e : Ptail = (ExtFrame ⋆ (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (if cap = 0#64 then emp
           else region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by
        dsimp only [Ptail]; ac_rfl
      exact e ▸ hPtail
    obtain ⟨mExt, mRestP, huE, hdE, hExtM, _⟩ := sep_iff.mp hPm
    have hPack : ∀ {rg : List RegionEntry} {Penv : Mem 64 → Prop} {mx : Mem 64},
        ((MultiHeapInv rt rg live ⋆ Penv) ⋆ Eq mR) mx →
        (MultiHeapInv rt rg live ⋆ Eq mExt ⋆ (Penv ⋆ Eq mRestP)) mx := by
      intro rg Penv mx hmx
      obtain ⟨mA, _, huA, hdA, hA, rfl⟩ := sep_iff.mp hmx
      have t : ((MultiHeapInv rt rg live ⋆ Penv) ⋆ (Eq mExt ⋆ Eq mRestP)) mx :=
        sep_iff.mpr ⟨mA, mR, huA, hdA, hA, sep_iff.mpr ⟨mExt, mRestP, huE, hdE, rfl, rfl⟩⟩
      have e : ((MultiHeapInv rt rg live ⋆ Penv) ⋆ (Eq mExt ⋆ Eq mRestP)) =
        (MultiHeapInv rt rg live ⋆ Eq mExt ⋆ (Penv ⋆ Eq mRestP)) := by ac_rfl
      exact e ▸ t
    exact hKmF.same_live hExtM (hPack hmR) (hPack hm3) hKm
  have hsep3 : (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots' ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m3 := by
    have hComb : ((MultiHeapInv rt regs' live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp else lkEnvSlots es slots'))) ⋆ Ptail) m3 := by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm3
      exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hPtail⟩
    have hA : (((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m3 := by
      by_cases hcap0 : cap = 0#64
      · dsimp only [Ptail] at hComb; simp only [hcap0, ↓reduceIte] at hComb ⊢
        have e : ((MultiHeapInv rt regs' live ⋆
            (lkEnvFullMem envPtr 0#64 0#64 len tomb qi tl ver 0#64 upGen ⋆ emp)) ⋆
            (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆ emp ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
          (((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr 0#64 0#64 len tomb qi tl ver 0#64 upGen ⋆ emp))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
          simp only [sep_emp]; ac_rfl
        have e' : ((MultiHeapInv rt regs' live ⋆
            (lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆ emp)) ⋆
            (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆ emp ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
          (((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆ emp))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
          simp only [sep_emp]; ac_rfl
        have _ := e; exact e' ▸ hComb
      · dsimp only [Ptail] at hComb; simp only [hcap0, ↓reduceIte] at hComb ⊢
        have e : ((MultiHeapInv rt regs' live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots')) ⋆
            (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
          (((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (lkEnvSlots es slots' ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
        exact e ▸ hComb
    have hB : (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots' ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m3 := by
      refine sep_mono (P' := SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl
        slots') (fun _ hc => ⟨regs', live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl,
        hsl'.trans hsl, hc0, hcne, hcnt'.trans hcnt, hpwf', ?_, ?_, ?_, hc⟩) hA
      · intro ent hent hst
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
        have hi0 : i < slots.length := hsl' ▸ hi
        obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi0
        obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ :=
          hsnd (slots[i]'hi0) (List.getElem_mem hi0) (hstEq.symm.trans hst)
        exact ⟨nm, ci, hnEq ▸ hnm, hhEq ▸ hh, hcEq ▸ hci, hcnm, hf⟩
      · intro nm ci hf
        obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
        have hi' : i < slots'.length := hsl'.symm ▸ hi
        obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi
        exact ⟨slots'[i]'hi', List.getElem_mem hi', hstEq.trans hst,
          hnEq.symm ▸ hnm, hhEq.symm ▸ hh, hcEq.symm ▸ hci⟩
      · intro ent hent hneU
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
        have hi0 : i < slots.length := hsl' ▸ hi
        obtain ⟨hnEq, _, _, hstEq⟩ := hElem i hi0
        rw [hnEq]; exact hunu (slots[i]'hi0) (List.getElem_mem hi0) (fun h => hneU (hstEq.trans h))
    have e2 : (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots' ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (SfEnvLiveCoreAt rt H envPtr lkenv' es cap len tomb ver upGen qi tl slots' ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
    exact e2 ▸ hB
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots',
    hLe, hKm3, hsep3, fun h => absurd h (by decide)⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkEnvRehashSpec_sfOps_step
#assert_std3 lkIncSpec_sfOps_step
#assert_std3 liveCInfoIn_extract_name
#assert_std3 liveCInfoIn_extract_name_H0
#assert_std3 liveNameIn_in_heap_or_scalar
#assert_std3 liveCInfoIn_in_heap
#assert_std3 sfOpsDen_addConst_step
#assert_std3 sfOpsDen_addConstFaithful
#assert_std3 sfOpsDen_cleanUpdFaithful

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
