/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Temporary-DAG `lk_dec` Drops on `UnivEnvAt` (`UnivAddDeclCoreWpQuotDrop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) modular proof of
`univEnvAt_drop_temp_step`:

- **Shared / OOM-frozen case (`lkRcIsLastRef o_root.hdr.rc = false`):** composes
  `univEnvAt_dec_nonLastRef_step` with `lkDecCoreSpec_nonLastRef_step` + `envSlotsIn_preserve_hdr`.
- **Last-ref case (`lkRcIsLastRef o_root.hdr.rc = true`):** unwraps `LkTwoZoneInv rt H_heap
  H_persist`, establishes the exact `dom(H_heap) = dom(H) ⊔ {entries?}` bijection, upgrades
  `H_heap` to `pinMap m H_heap`, applies `lkWorklistDrop_preserves_outside_D_B` /
  `lkWorklistDropOomSafe_preserves_outside_D_B`, weakens back to `H_heap'` for the caller's
  continuation, and reconstructs `UnivEnvAt ... true H_new m'`, `EnvSlotsIn H_ref`, and
  `LkHeapLeSticky H_ref H_new` in both `live entries = some entAlloc` and `IntervalNotInLive` cases.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotDrop leaked arch imports: {arch.toList}"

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

private theorem sep_disjoint_mem_d {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem isSing_sep_d {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → m1 = m2) (hQ : ∀ m1 m2, Q m1 → Q m2 → m1 = m2) :
    ∀ m1 m2, (P ⋆ Q) m1 → (P ⋆ Q) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, hP a1 a2 ha1 ha2, hQ b1 b2 hb1 hb2]

private theorem mem_erase_of_nodup_d {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (hnd : l.Nodup) : a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxb : x = b
    · subst hxb; simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨fun h => ⟨fun he => hnd'.1 (he ▸ h), Or.inr h⟩,
        fun ⟨hne, h⟩ => h.resolve_left hne⟩
    · rw [List.erase_cons_tail (by simp [hxb])]
      simp only [List.mem_cons, ih hnd'.2]
      constructor
      · rintro (rfl | ⟨hne, hm⟩)
        · exact ⟨hxb, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hm⟩
      · rintro ⟨hne, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm⟩

private theorem ops_dom_notInLive {opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {errBuf pad : BitVec 32} {live : AllocMap}
    (hopsNi : IntervalNotInLive live opsPtr 56) :
    ∀ mO, lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad mO →
      ∀ k, k ∈ mO → NotInLive live k := by
  intro mO hmO k hk
  dsimp only [lkAddDeclTcOpsMem] at hmO
  rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 opsPtr addrs.checkFn)
      (hasFixedDom_cell64 (opsPtr + 8#64) addrs.ensureSortFn))
      (hasFixedDom_cell64 (opsPtr + 16#64) addrs.isPropFn))
      (hasFixedDom_cell64 (opsPtr + 24#64) addrs.isDefEqFn))
      (hasFixedDom_cell64 (opsPtr + 32#64) addrs.addIndFn))
      (hasFixedDom_cell64 (opsPtr + 40#64) addrs.tcCtx))
      (hasFixedDom_cell (t := i32) (opsPtr + 48#64) errBuf))
      (hasFixedDom_cell (t := i32) (opsPtr + 52#64) pad) mO hmO k] at hk
  dsimp only [Ty.bytes, Ty.size] at hk
  rcases hk with (((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
  · exact hopsNi j (by omega)
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (8 + j) (by omega)
  · rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (16 + j) (by omega)
  · rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (24 + j) (by omega)
  · rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (32 + j) (by omega)
  · rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (40 + j) (by omega)
  · rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (48 + j) (by omega)
  · rw [BitVec.add_assoc, show (52#64 : BitVec 64) = BitVec.ofNat 64 52 from rfl,
      ← BitVec.ofNat_add]; exact hopsNi (52 + j) (by omega)

private theorem envFull_dom_notInLive {envPtr es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {live : AllocMap} (henvNi : IntervalNotInLive live envPtr 64) :
    ∀ mE, lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen mE →
      ∀ k, k ∈ mE → NotInLive live k := by
  intro mE hmE k hk
  rw [hasFixedDom_lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen mE hmE k] at hk
  rcases hk with ((((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
    ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
  · exact henvNi j (by omega)
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (8 + j) (by omega)
  · rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (16 + j) (by omega)
  · rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (24 + j) (by omega)
  · rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (32 + j) (by omega)
  · rw [BitVec.add_assoc, show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (36 + j) (by omega)
  · rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (40 + j) (by omega)
  · rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (48 + j) (by omega)
  · rw [BitVec.add_assoc, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl,
      ← BitVec.ofNat_add]; exact henvNi (56 + j) (by omega)

private theorem envSlots_dom_notInLive {es cap : BitVec 64} {slots : List LkEnvSlot}
    {entAlloc : Nat} {live : AllocMap}
    (hsl : slots.length = cap.toNat) (hle : cap.toNat * 32 ≤ entAlloc)
    (hEsNi : IntervalNotInLive live es entAlloc) :
    ∀ mS, (lkEnvSlots es slots ⋆
      region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) mS →
      ∀ k, k ∈ mS → NotInLive live k := by
  intro mS hS k hkS
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvSlots es slots)
    (hasFixedDom_region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))
    mS hS k
  rw [hD] at hkS
  rcases hkS with ⟨i, hi, hi4⟩ | ⟨j, hj, rfl⟩
  · have hilt : i < cap.toNat := by omega
    rcases hi4 with (((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hEsNi (i * 32 + b) (by omega)
    · rw [BitVec.add_assoc, BitVec.add_assoc,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hEsNi (i * 32 + (8 + b)) (by omega)
    · rw [BitVec.add_assoc, BitVec.add_assoc,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hEsNi (i * 32 + (16 + b)) (by omega)
    · rw [BitVec.add_assoc, BitVec.add_assoc,
        show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hEsNi (i * 32 + (24 + b)) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hEsNi (cap.toNat * 32 + j) (by omega)

/-- Split any submap `Psub` inside `mRestE` (whose bytes all satisfy `NotInLive liveZ`) out of
`mPF2 := mP ∪ mF2` so it survives identically into every post-state `m'`. -/
private theorem dropTemp_subInPF2 {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {liveZ : AllocMap}
    {rmZ : LkRtMeta} {addrsZ dsRestZ : List (BitVec 64)} {dsCapZ : Nat}
    {m mHz mMH_Z mD_O mPF2 mF2 mRestE : Mem 64}
    {Psub Prest : Mem 64 → Prop}
    (huMPF : mHz ∪ mPF2 = m) (huMH : mMH_Z ∪ mD_O = mHz)
    (huMHE : ∀ k, k ∈ mRestE → m[k]? = mRestE[k]?)
    (hRestENotMH : ∀ k, k ∈ mRestE → k ∉ mMH_Z)
    (hPF2 : (LkPersistMem H_persist ⋆ Eq mF2) mPF2)
    (hD_O0 : ((if rmZ.delCap = 0 then emp
      else array64 rmZ.delStack dsRestZ ⋆
           region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
      lkHeapObjsMem H_heap addrsZ) mD_O)
    (hdelPosZ : 0 < rmZ.delCap → rmZ.delStack ≠ 0#64 ∧ liveZ rmZ.delStack = some dsCapZ ∧
      rmZ.delCap * 8 ≤ dsCapZ ∧ dsCapZ ≤ 2 ^ 64 ∧ 0 + dsRestZ.length = rmZ.delCap)
    (hwfZ : ∀ p o, H_heap p = some o → liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap)
    (hZNoMpz : ∀ q oq, H_heap q = some oq → oq.pay.mpzBuf? = none)
    (hSR : (Psub ⋆ Prest) mRestE)
    (hOut : ∀ mSub, Psub mSub → ∀ k, k ∈ mSub → NotInLive liveZ k) :
    ∃ mRem : Mem 64,
      (Psub ⋆ Eq mRem) mPF2 ∧
      ∀ mHz' m', (Eq mHz' ⋆ LkPersistMem H_persist ⋆ Eq mF2) m' →
        (Eq mHz' ⋆ Psub ⋆ Eq mRem) m' := by
  obtain ⟨mSub, mR_, huSR, hdSR, hSub, _⟩ := sep_iff.mp hSR
  have hSubInRest : ∀ k, k ∈ mSub → k ∈ mRestE := fun k hk => by
    rw [← huSR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hk
  have hNotHz : ∀ k, k ∈ mSub → k ∉ mHz := by
    intro k hkSub hkHz
    have hNiK := hOut mSub hSub k hkSub
    rw [← huMH, Std.ExtHashMap.mem_union_iff] at hkHz
    rcases hkHz with hkMH | hkDO
    · exact hRestENotMH k (hSubInRest k hkSub) hkMH
    · obtain ⟨mD, mO, huDO, _, hD, hO⟩ := sep_iff.mp hD_O0
      rw [← huDO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkDO
      rcases hkDO with hkD | hkO
      · by_cases hdz : rmZ.delCap = 0
        · rw [ite_eq_left hdz] at hD
          have hno : k ∉ mD := by rw [hasFixedDom_emp mD hD k]; exact id
          exact hno hkD
        · rw [ite_eq_right hdz] at hD
          have hpZ := hdelPosZ (by omega)
          have hDomD := hasFixedDom_sep (hasFixedDom_array64 rmZ.delStack dsRestZ)
            (hasFixedDom_region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
              (dsCapZ - rmZ.delCap * 8)) mD hD k
          rw [hDomD] at hkD
          rcases hkD with ⟨j, hj, b, hb, rfl⟩ | ⟨j, hj, rfl⟩
          · exact hNiK rmZ.delStack dsCapZ hpZ.2.1 (j * 8 + b) (by omega)
              (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])
          · exact hNiK rmZ.delStack dsCapZ hpZ.2.1 (rmZ.delCap * 8 + j) (by omega)
              (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])
      · have hInObjs : ∀ {as : List (BitVec 64)} {mx : Mem 64},
            lkHeapObjsMem H_heap as mx → k ∈ mx →
            ∃ p o, H_heap p = some o ∧ ∃ i < o.cap, k = p + BitVec.ofNat 64 i := by
          intro as; induction as with
          | nil =>
            intro mx hmx hkm
            have hno : k ∉ mx := by rw [hasFixedDom_emp mx hmx k]; exact id
            exact False.elim (hno hkm)
          | cons a bs ih =>
            intro mx hmx hkm; dsimp only [lkHeapObjsMem] at hmx
            cases ha : H_heap a with
            | none =>
              rw [ha] at hmx; obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp hmx; exact False.elim hf
            | some oa =>
              rw [ha] at hmx; obtain ⟨ma1, ma2, hua, _, ha1, ha2⟩ := sep_iff.mp hmx
              rw [← hua, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkm
              rcases hkm with hk1 | hk2
              · exact ⟨a, oa, ha, (lkHeapObj_noMpz_dom_subset (hwfZ a oa ha).2
                  (hZNoMpz a oa ha) ha1 k).mp hk1⟩
              · exact ih ha2 hk2
        obtain ⟨p, o, hp, i, hi, rfl⟩ := hInObjs hO hkO
        exact hNiK p o.cap (hwfZ p o hp).1 i hi rfl
  let mRem : Mem 64 := mPF2.filter fun k _ => decide (k ∉ mSub)
  have hSubEqPF2 : ∀ k, k ∈ mSub → mPF2[k]? = mSub[k]? := by
    intro k hk
    have h1 : m[k]? = mPF2[k]? := by
      rw [← huMPF, Std.ExtHashMap.getElem?_union]
      have hnk : mHz[k]? = none := Std.ExtHashMap.getElem?_eq_none (hNotHz k hk)
      cases hpf : mPF2[k]? with
      | none => simp [hnk]
      | some _ => rfl
    have h2 : m[k]? = mSub[k]? := by
      have hR1 : m[k]? = mRestE[k]? := huMHE k (hSubInRest k hk)
      have hR2 : mRestE[k]? = mSub[k]? := by
        rw [← huSR, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        have hnb : mR_[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkb =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdSR k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hkb⟩)
        rw [hnb]; rfl
      exact hR1.trans hR2
    exact h1.symm.trans h2
  have hUnionPF2 : mSub ∪ mRem = mPF2 := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.getElem?_union]
    by_cases hk : k ∈ mSub
    · have hnr : mRem[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkr => by
        have hmemF := (Std.ExtHashMap.mem_filter (m := mPF2)).mp hkr
        have : ¬ (k ∉ mSub) := fun h => h hk
        simp [this] at hmemF
      rw [hnr, Option.none_or, hSubEqPF2 k hk]
    · have hns : mSub[k]? = none := Std.ExtHashMap.getElem?_eq_none hk
      have hrEq : mRem[k]? = mPF2[k]? := by
        rw [Std.ExtHashMap.getElem?_filter]
        by_cases hmk : k ∈ mPF2
        · simp [Std.ExtHashMap.getElem?_eq_some_getElem hmk, hk]
        · simp [Std.ExtHashMap.getElem?_eq_none hmk]
      rw [hrEq, hns, Option.or_none]
  have hDisjPF2 : mSub ∩ mRem = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.mem_inter_iff] at hk
    have hmemF := (Std.ExtHashMap.mem_filter (m := mPF2)).mp hk.2
    simp [hk.1] at hmemF
  refine ⟨mRem, sep_iff.mpr ⟨mSub, mRem, by rwa [Std.ExtHashMap.union_eq],
    by rwa [Std.ExtHashMap.inter_eq], hSub, rfl⟩,
    fun mHz' m' hm' => ?_⟩
  obtain ⟨_, mPF2', hu', hd', rfl, hPF2'⟩ := sep_iff.mp (by simpa only [sep_assoc] using hm')
  have hEqPF2 : mPF2' = mPF2 :=
    isSing_sep_d lkPersistMem_isSing (fun _ _ h1 h2 => h1.symm.trans h2) mPF2' mPF2 hPF2' hPF2
  rw [hEqPF2] at hu' hd'
  have t : (Eq mHz' ⋆ (Psub ⋆ Eq mRem)) m' :=
    sep_iff.mpr ⟨mHz', mPF2, hu', hd', rfl,
      sep_iff.mpr ⟨mSub, mRem, by rwa [Std.ExtHashMap.union_eq],
        by rwa [Std.ExtHashMap.inter_eq], hSub, rfl⟩⟩
  rwa [← sep_assoc] at t

/-- Pre-drop extracted context linking `UnivEnvAt` with `LkTwoZoneInv rt H_heap H_persist ⋆ F2`. -/
private structure DropPreCtx (rt root : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr envPtr : BitVec 64) (lkenv : LkEnv) (H H_ref : LkHeapMap)
    (D B : BitVec 64 → Prop) (parent : BitVec 64 → BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F2 : Mem 64 → Prop)
    (o_root : LkHeapObj) (m : Mem 64) where
  regs : List RegionEntry
  live : AllocMap
  rm : LkRtMeta
  addrsH : List (BitVec 64)
  errBuf : BitVec 32
  pad : BitVec 32
  es : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  tomb : BitVec 64
  ver : BitVec 64
  upGen : BitVec 64
  qi : BitVec 32
  tl : BitVec 32
  slots : List LkEnvSlot
  entAlloc : Nat
  F : Mem 64 → Prop
  mF2 : Mem 64
  mHz : Mem 64
  mMH_Z : Mem 64
  mD_O : Mem 64
  mPF2 : Mem 64
  mRestE : Mem 64
  rmZ : LkRtMeta
  addrsZ : List (BitVec 64)
  dsRestZ : List (BitVec 64)
  dsCapZ : Nat
  hnd : addrsH.Nodup
  hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH
  hwf : ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
    live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)
  hne : envPtr ≠ 0#64
  hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit
  htl : tl.toNat = lkenv.trustLevel
  hsl : slots.length = cap.toNat
  hc0 : cap = 0#64 → es = 0#64 ∧ len = 0#64
  hcne : cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
    cap.toNat * 32 ≤ entAlloc ∧ entAlloc ≤ 2 ^ 64
  hcnt : lkEnvCountUsed slots = len.toNat
  hpwf : LkEnvProbeWf slots
  hun0 : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64
  hopsNi : IntervalNotInLive live opsPtr 56
  henvNi : IntervalNotInLive live envPtr 64
  hentNi : cap ≠ 0#64 →
    IntervalNotInLive live es entAlloc ∨
    (live es = some entAlloc ∧ (0 < rm.delCap → es ≠ rm.delStack))
  hs0Lt : ∀ s0, slots[0]? = some s0 → s0.name.toNat < 2 ^ 48
  hNoMpz : ∀ p o, H p = some o → o.pay.mpzBuf? = none
  hmem : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) m
  hPinTZ : (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m
  hF2 : F2 mF2
  hPersNe : ∀ p po, H_persist p = some po → p ≠ root
  hRootZ : ∃ eo, H_heap root = some eo ∧ eo.hdr = o_root.hdr ∧ eo.cap = o_root.cap
  hDagPin : TempDagWf (pinMap m H_heap) D B parent
  hZNoMpz : ∀ q oq, H_heap q = some oq → oq.pay.mpzBuf? = none
  hwfZ : ∀ p o, H_heap p = some o → live p = some o.cap ∧ o.pay.Wf o.hdr o.cap
  hZObjSep : ∀ q oq, H_heap q = some oq → ∃ R, (oq.atPtr q ⋆ R) m
  hDomBij : ∀ p, (∃ oq, H_heap p = some oq) ↔
    (∃ oH, H p = some oH) ∨ (cap ≠ 0#64 ∧ live es = some entAlloc ∧ p = es)
  hEsNotInH : cap ≠ 0#64 → H es = none
  hMatchH : ∀ p oH, H p = some oH →
    ∃ oZ, H_heap p = some oZ ∧ oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧
      oZ.pay.children = oH.pay.children ∧
      ∀ (hdr' : LeanObjHdr),
        hdr'.tag = oZ.hdr.tag ∧ hdr'.other = oZ.hdr.other ∧ hdr'.csSz = oZ.hdr.csSz →
        ∀ m', { pinObj m p oZ with hdr := hdr' }.atPtr p m' → { oH with hdr := hdr' }.atPtr p m'
  hRefSlotsUnif :
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_ref ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_ref ent.cinfo ci)
  huMPF : mHz ∪ mPF2 = m
  huMH : mMH_Z ∪ mD_O = mHz
  huMHE : ∀ k, k ∈ mRestE → m[k]? = mRestE[k]?
  hRestENotMH : ∀ k, k ∈ mRestE → k ∉ mMH_Z
  hPF2 : (LkPersistMem H_persist ⋆ Eq mF2) mPF2
  hD_O0 : ((if rmZ.delCap = 0 then emp
    else array64 rmZ.delStack dsRestZ ⋆
         region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
    lkHeapObjsMem H_heap addrsZ) mD_O
  hdelPosZ : 0 < rmZ.delCap → rmZ.delStack ≠ 0#64 ∧ live rmZ.delStack = some dsCapZ ∧
    rmZ.delCap * 8 ≤ dsCapZ ∧ dsCapZ ≤ 2 ^ 64 ∧ 0 + dsRestZ.length = rmZ.delCap
  hRestE0 : (lkHeapObjsMem H addrsH ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) mRestE

private theorem dropPre_pinTZ {rt : BitVec 64} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {regsZ : List RegionEntry} {liveZ : AllocMap} {rmZ : LkRtMeta}
    {addrsZ dsRestZ : List (BitVec 64)} {dsCapZ : Nat}
    {m mTZ mF2 mHz mP : Mem 64}
    (huTZ : mTZ.union mF2 = m) (hdTZ : mTZ.inter mF2 = ∅)
    (huZ : mHz.union mP = mTZ) (hdZ : mHz.inter mP = ∅)
    (hDisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hPm : LkPersistMem H_persist mP) (hndZ : addrsZ.Nodup)
    (hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ)
    (hdomQ : ∀ p, (∃ o, LkHeapMap.empty p = some o) ↔ p ∈ ([] : List (BitVec 64)))
    (hdelLenZ : rmZ.delLen = 0) (hdelLeZ : rmZ.delLen ≤ rmZ.delCap)
    (hliveObjsZ : rmZ.liveObjs = addrsZ.length + 0)
    (hdel0Z : rmZ.delCap = 0 → rmZ.delStack = 0#64 ∧ dsRestZ = [] ∧ dsCapZ = 0)
    (hdelPosZ : 0 < rmZ.delCap → rmZ.delStack ≠ 0#64 ∧ liveZ rmZ.delStack = some dsCapZ ∧
      rmZ.delCap * 8 ≤ dsCapZ ∧ dsCapZ ≤ 2 ^ 64 ∧ 0 + dsRestZ.length = rmZ.delCap)
    (hwfZ : ∀ p o, (H_heap p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap))
    (hliveZ : ∀ p, (∃ c, liveZ p = some c) ↔
      p ∈ addrsZ ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < rmZ.delCap ∧ p = rmZ.delStack) ∨
      ∃ q o lcap, (H_heap q = some o ∨ LkHeapMap.empty q = some o) ∧
        o.pay.mpzBuf? = some (p, lcap))
    (hZNoMpz : ∀ q oq, H_heap q = some oq → oq.pay.mpzBuf? = none)
    (hmHz : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
      (if rmZ.delCap = 0 then emp
       else array64 rmZ.delStack dsRestZ ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
      lkHeapObjsMem H_heap addrsZ) mHz) :
    (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m := by
  have hTop : (lkHeapObjsMem H_heap addrsZ ⋆
      ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) m := by
    have s : ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ) ⋆
        LkPersistMem H_persist) ⋆ Eq mF2)) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, hPm⟩, rfl⟩
    have e : ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ) ⋆
        LkPersistMem H_persist) ⋆ Eq mF2)) =
      (lkHeapObjsMem H_heap addrsZ ⋆
        ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) := by ac_rfl
    exact e ▸ s
  have hPinObjs := (lkHeapObjsMem_pinMap (fun p o hp => (hwfZ p o (Or.inl hp)).2.2.2.2.2.1) hTop).1
  have hRearr : ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
      (if rmZ.delCap = 0 then emp
       else array64 rmZ.delStack dsRestZ ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
              (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem (pinMap m H_heap) addrsZ) ⋆
      LkPersistMem H_persist) ⋆ Eq mF2)) m := by
    have e : (lkHeapObjsMem (pinMap m H_heap) addrsZ ⋆
        ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) =
      ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem (pinMap m H_heap) addrsZ) ⋆
        LkPersistMem H_persist) ⋆ Eq mF2)) := by ac_rfl
    exact e ▸ hPinObjs
  obtain ⟨mTZ', mF2', hu1, hd1, hTZ', hF2'⟩ := sep_iff.mp hRearr
  obtain ⟨mHz', mP', hu2, hd2, hHz', hP'⟩ := sep_iff.mp hTZ'
  refine sep_iff.mpr ⟨mTZ', mF2', hu1, hd1, ⟨fun p => ?_,
    sep_iff.mpr ⟨mHz', mP', hu2, hd2,
      ⟨regsZ, liveZ, rmZ, addrsZ, dsRestZ, dsCapZ, hndZ, List.nodup_nil,
        fun _ => Or.inr rfl, fun p => ?_, hdomQ, hdelLenZ, hdelLeZ, hliveObjsZ, hdel0Z,
        hdelPosZ, fun p op hp => ?_, fun p => ?_,
        by simpa only [List.nil_append, lkHeapObjsMem, sep_emp] using hHz'⟩, hP'⟩⟩, hF2'⟩
  · unfold pinMap
    rcases hDisjHP p with h | h
    · left; rw [h]; rfl
    · exact Or.inr h
  · unfold pinMap; rw [← hdomZ p]
    exact ⟨fun ⟨op, hop⟩ => by cases hx : H_heap p with
      | none => rw [hx] at hop; cases hop | some o => exact ⟨o, rfl⟩,
      fun ⟨o, ho⟩ => ⟨pinObj m p o, by rw [ho]; rfl⟩⟩
  · rcases hp with hp | hp
    · unfold pinMap at hp; cases hx : H_heap p with
      | none => rw [hx] at hp; cases hp
      | some o =>
        rw [hx] at hp; injection hp with he; subst he; have w := hwfZ p o (Or.inl hx)
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, pinObj_wf w.2.2.2.2.2.1,
          fun mpD lcap hmp => by rw [pinObj, pinPayload_mpzBuf, hZNoMpz p o hx] at hmp; cases hmp⟩
    · cases hp
  · rw [hliveZ p]
    constructor
    · rintro (h | h | h | ⟨q, o, lcap, hq | hq, hmp⟩)
      · exact Or.inl h
      · cases h
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [hZNoMpz q o hq] at hmp; cases hmp
      · cases hq
    · rintro (h | h | h | ⟨q, o, lcap, hq | hq, hmp⟩)
      · exact Or.inl h
      · cases h
      · exact Or.inr (Or.inr (Or.inl h))
      · unfold pinMap at hq; cases hx : H_heap q with
        | none => rw [hx] at hq; cases hq
        | some o0 =>
          rw [hx] at hq; injection hq with he; subst he
          rw [pinObj, pinPayload_mpzBuf, hZNoMpz q o0 hx] at hmp; cases hmp
      · cases hq

private theorem dropPre_pers_ne {root : BitVec 64} {H_persist : LkPersistMap}
    {o_root : LkHeapObj} {m mTZ mF2 mHz mP : Mem 64}
    (huTZ : mTZ.union mF2 = m) (hdTZ : mTZ.inter mF2 = ∅)
    (huZ : mHz.union mP = mTZ) (hdZ : mHz.inter mP = ∅)
    (hPm : LkPersistMem H_persist mP) (hrcNe : o_root.hdr.rc ≠ 0#32)
    (hRootHdr : UpHdrAt m root o_root.hdr) :
    ∀ p po, H_persist p = some po → p ≠ root := by
  intro p po hpo heq; rw [heq] at hpo
  rcases hPm with ⟨pAddrs, _, hdomP, hwfP, hmP⟩
  have hExtractP : ∀ {as : List (BitVec 64)} {mx : Mem 64}, root ∈ as →
      lkPersistObjsMem H_persist as mx → ∃ R, (po.atPtr root ⋆ R) mx := by
    intro as; induction as with
    | nil => intro _ hm; cases hm
    | cons a bs ih =>
      intro mx hma hmx; dsimp only [lkPersistObjsMem] at hmx
      rcases List.mem_cons.mp hma with rfl | hb
      · rw [hpo] at hmx; exact ⟨_, hmx⟩
      · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmx
        obtain ⟨R0, hR0⟩ := ih hb h2
        have t : ((match H_persist a with | some o => o.atPtr a | none => fun _ => False) ⋆
            (po.atPtr root ⋆ R0)) mx := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR0⟩
        have e : ((match H_persist a with | some o => o.atPtr a | none => fun _ => False) ⋆
            (po.atPtr root ⋆ R0)) =
          (po.atPtr root ⋆
            ((match H_persist a with | some o => o.atPtr a | none => fun _ => False) ⋆ R0)) := by
          ac_rfl
        exact ⟨_, e ▸ t⟩
  obtain ⟨R0, hR0⟩ := hExtractP ((hdomP root).mp ⟨po, hpo⟩) hmP
  have hTop : (Eq mHz ⋆ ((po.atPtr root ⋆ R0) ⋆ Eq mF2)) m := by
    have s : ((Eq mHz ⋆ (po.atPtr root ⋆ R0)) ⋆ Eq mF2) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, rfl, hR0⟩, rfl⟩
    rwa [sep_assoc] at s
  dsimp only [LkPersistObj.atPtr] at hTop
  have hPoHdr : ∃ R, (LeanObjHdr.bytesRep.atPtr root po.hdr ⋆ R) m :=
    ⟨_, (by ac_rfl : (Eq mHz ⋆ (((LeanObjHdr.bytesRep.atPtr root po.hdr ⋆
        bytes (root + 8#64) po.payBytes ⋆
        (match po.mpzLimbs with | none => emp | some (mpD, limbs) => array64 mpD limbs)) ⋆
        R0) ⋆ Eq mF2)) =
      (LeanObjHdr.bytesRep.atPtr root po.hdr ⋆
        (bytes (root + 8#64) po.payBytes ⋆
         (match po.mpzLimbs with | none => emp | some (mpD, limbs) => array64 mpD limbs) ⋆
         R0 ⋆ Eq mHz ⋆ Eq mF2))) ▸ hTop⟩
  exact hrcNe (upHdrAt_det hPoHdr hRootHdr ▸ (hwfP root po hpo).2.2)

private theorem dropPre_refSlotsUnif {envPtr es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {lkenv : LkEnv} {H_ref : LkHeapMap}
    {P0 : Mem 64 → Prop} {entAlloc : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hsl : slots.length = cap.toNat) (hRefSlots : EnvSlotsIn H_ref envPtr lkenv m)
    (hmem : (P0 ⋆ (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) m) :
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_ref ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_ref ent.cinfo ci) := by
  rcases hRefSlots with ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1, R1, hsl1,
    hm1, hsnd1, hcmp1⟩
  obtain ⟨F2_, hf2_⟩ :
      ∃ F2_, (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F2_) m := by
    sep_pick hmem
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ :=
    lkEnvFullMem_det_p (by rwa [sep_assoc] at hm1) hf2_
  have hSlEq : slots1 = slots := by
    by_cases hc : cap1 = 0#64
    · have h1 : slots1.length = 0 := by rw [hsl1, hc]; rfl
      have h2 : slots.length = 0 := by rw [hsl, hc]; rfl
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · rw [ite_eq_right hc] at hm1 hmem
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m :=
        (by ac_rfl : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1))) ▸ hm1
      obtain ⟨F0, hf0⟩ : ∃ F0, (lkEnvSlots es1 slots ⋆ F0) m := by sep_pick hmem
      exact lkEnvSlots_det_p (hsl1.trans hsl.symm) hA hf0
  subst hSlEq; exact ⟨hsnd1, hcmp1⟩

private theorem build_dropPreCtx {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
    {o_root : LkHeapObj} {m : Mem 64}
    (hRoot : H root = some o_root) (hDag : TempDagWf H D B parent)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv true H m)
    (hRefSlots : EnvSlotsIn H_ref envPtr lkenv m)
    (htz : (LkTwoZoneInv rt H_heap H_persist ⋆ F2) m) :
    Nonempty (DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
      o_root m) := by
  have hinvH := univEnvAt_to_liveHeapInv hEnv
  have hRootHdr : UpHdrAt m root o_root.hdr := by
    obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinvH hRoot
    dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj; exact ⟨_, hobj⟩
  rcases hEnv with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, hexQ, hmem⟩
  obtain ⟨hs0Lt, hNoMpz, hdcLt, hdsNi, hLiveEq⟩ := hexQ rfl
  obtain ⟨mF2, htzT, hF2⟩ := sep_tighten_r htz
  obtain ⟨mTZ, _, huTZ, hdTZ, ⟨hDisjHP, hZoneSep⟩, rfl⟩ := sep_iff.mp htzT
  obtain ⟨mHz, mP, huZ, hdZ, hHz, hPm⟩ := sep_iff.mp hZoneSep
  rcases hHz with ⟨regsZ, liveZ, rmZ, addrsZ, dsRestZ, dsCapZ, hndZ, _, _, hdomZ, hdomQ,
    hdelLenZ, hdelLeZ, hliveObjsZ, hdel0Z, hdelPosZ, hwfZ, hliveZ, hmHz⟩
  simp only [List.nil_append, lkHeapObjsMem, sep_emp] at hmHz
  -- Unify `regsZ = regs`, `liveZ = live`, `rmZ.delStack = rm.delStack`, `rmZ.delCap = rm.delCap`!
  have hSplitHz0 : ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ) ⋆
      ((if rmZ.delCap = 0 then emp
        else array64 rmZ.delStack dsRestZ ⋆
             region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
               (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ)) mHz := by
    have e : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ) =
      ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ) ⋆
        ((if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack dsRestZ ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                 (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ)) := by ac_rfl
    exact e ▸ hmHz
  obtain ⟨mMH_Z, mD_O, huMH, hdMH, hMH_Z0, hD_O0⟩ := sep_iff.mp hSplitHz0
  have hPF2Sep : (Eq mHz ⋆ (LkPersistMem H_persist ⋆ Eq mF2)) m := by
    have s : ((Eq mHz ⋆ LkPersistMem H_persist) ⋆ Eq mF2) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, rfl, hPm⟩, rfl⟩
    rwa [sep_assoc] at s
  obtain ⟨_, mPF2, huMPF, hdMPF, rfl, hPF2⟩ := sep_iff.mp hPF2Sep
  have hDPEx : ∃ mDP, mMH_Z.union mDP = m ∧ mMH_Z.inter mDP = ∅ := by
    have s : ((Eq mMH_Z ⋆ Eq mD_O) ⋆ Eq mPF2) m :=
      sep_iff.mpr ⟨mHz, mPF2, huMPF, hdMPF, sep_iff.mpr ⟨mMH_Z, mD_O, huMH, hdMH, rfl, rfl⟩, rfl⟩
    rw [sep_assoc] at s
    obtain ⟨_, mDP, huDP, hdDP, rfl, _⟩ := sep_iff.mp s
    exact ⟨mDP, huDP, hdDP⟩
  obtain ⟨mDP, huDP, hdDP⟩ := hDPEx
  have hEnvRest0 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
      (lkHeapObjsMem H addrsH ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F)) m := by
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
        F) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
        (lkHeapObjsMem H addrsH ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
         F)) := by ac_rfl
    exact e ▸ hmem
  obtain ⟨mMH_E, mRestE, huMHE, hdMHE, hMHE0, hRestE0⟩ := sep_iff.mp hEnvRest0
  have h1 : (MultiHeapInv rt regsZ liveZ ⋆ (lkRtMetaMem rt rmZ ⋆ Eq mDP)) m := by
    have t : ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ) ⋆ Eq mDP) m :=
      sep_iff.mpr ⟨mMH_Z, mDP, huDP, hdDP, hMH_Z0, rfl⟩
    rwa [sep_assoc] at t
  have h2 : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ Eq mRestE)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mRestE) m :=
      sep_iff.mpr ⟨mMH_E, mRestE, huMHE, hdMHE, hMHE0, rfl⟩
    rwa [sep_assoc] at t
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r h1
  obtain ⟨mA2, hmA2, hPA2⟩ := sep_tighten_r h2
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA2
  have hEqRest : mDP = mRestE := lkRtMetaMem_det_split hPA1 hPA2
  subst hEqRest
  have hRestENotMH : ∀ k, k ∈ mDP → k ∉ mMH_Z := fun k hkR hkM =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdDP k)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkM, hkR⟩)
  have huMHE_get : ∀ k, k ∈ mDP → m[k]? = mDP[k]? := fun k hk => by
    rw [← huMHE, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_some_getElem hk]; rfl
  have hDelEq : rmZ.delStack = rm.delStack ∧ rmZ.delCap = rm.delCap := by
    dsimp only [lkRtMetaMem] at hPA1 hPA2
    have p : ∀ {A B C D E G F' : Mem 64 → Prop},
        ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F') mA1 →
        (∃ R, (A ⋆ R) mA1) ∧ (∃ R, (C ⋆ R) mA1) := by
      intro A B C D E G F' h
      exact ⟨⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F') =
          (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ F'))) ▸ h⟩,
        ⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F') =
          (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ G ⋆ F'))) ▸ h⟩⟩
    obtain ⟨aZ, cZ⟩ := p hPA1; obtain ⟨aE, cE⟩ := p hPA2
    have hds : rmZ.delStack = rm.delStack := upCell64_det aZ aE
    have hdcBv : BitVec.ofNat 64 rmZ.delCap = BitVec.ofNat 64 rm.delCap := upCell64_det cZ cE
    have hdcLtZ : rmZ.delCap < 2 ^ 64 := by
      by_cases hz : rmZ.delCap = 0; · omega
      · have := hdelPosZ (by omega); omega
    have ht := congrArg BitVec.toNat hdcBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdcLtZ,
      Nat.mod_eq_of_lt hdcLt] at ht
    exact ⟨hds, ht⟩
  have hZObjSep : ∀ q oq, H_heap q = some oq → ∃ R, (oq.atPtr q ⋆ R) m := by
    intro q oq hq
    have hTop : (lkHeapObjsMem H_heap addrsZ ⋆
        ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) m := by
      have s : ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ) ⋆
          LkPersistMem H_persist) ⋆ Eq mF2)) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, hPm⟩, rfl⟩
      have e : ((((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆ lkHeapObjsMem H_heap addrsZ) ⋆
          LkPersistMem H_persist) ⋆ Eq mF2)) =
        (lkHeapObjsMem H_heap addrsZ ⋆
          ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
            (if rmZ.delCap = 0 then emp
             else array64 rmZ.delStack dsRestZ ⋆
                  region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                    (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) := by ac_rfl
      exact e ▸ s
    obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hTop
    have hSp := lkHeapObjsMem_split_elem hq hndZ ((hdomZ q).mp ⟨oq, hq⟩) h1
    have t : ((oq.atPtr q ⋆ lkHeapObjsMem (H_heap.erase q) (addrsZ.erase q)) ⋆
        ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack dsRestZ ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8))) ⋆ LkPersistMem H_persist ⋆ Eq mF2)) m :=
      sep_iff.mpr ⟨m1, m2, hu1, hd1, hSp, h2⟩
    rw [sep_assoc] at t; exact ⟨_, t⟩
  have hNotDsZ : ∀ q, (∃ oq, H_heap q = some oq) → 0 < rmZ.delCap → q ≠ rmZ.delStack := by
    intro q ⟨oq, hq⟩ hdcZ heq; subst heq
    have wZ := hwfZ rmZ.delStack oq (Or.inl hq)
    have hSepDs : ((array64 rmZ.delStack dsRestZ ⋆
        region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
        (lkHeapObjsMem H_heap addrsZ ⋆
          (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ))) mHz := by
      rw [ite_eq_right (by omega : rmZ.delCap ≠ 0)] at hmHz
      have e : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (array64 rmZ.delStack dsRestZ ⋆
           region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ) =
        ((array64 rmZ.delStack dsRestZ ⋆
          region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
          (lkHeapObjsMem H_heap addrsZ ⋆ (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ))) := by
        ac_rfl
      exact e ▸ hmHz
    have hpZ := hdelPosZ hdcZ
    have hlenDs : dsRestZ.length = rmZ.delCap := by simpa using hpZ.2.2.2.2
    have h0ltQ : 0 < oq.cap := by
      cases hp : oq.pay <;> rw [hp] at wZ <;> dsimp only [LkObjPayload.Wf] at wZ <;> omega
    exact sep_disjoint_mem_d (k := rmZ.delStack + BitVec.ofNat 64 0) hSepDs
      (fun m1 hm1 => mem_in_array64_reg_p (by rw [hlenDs]; exact hpZ.2.2.1)
        (by rw [hlenDs]; exact hm1) (by omega))
      (fun m2 hm2 => by
        obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (lkHeapObjsMem_has_byte_p h0ltQ ((hdomZ _).mp ⟨oq, hq⟩) hq ha))
  have hZNoMpz : ∀ q oq, H_heap q = some oq → oq.pay.mpzBuf? = none := by
    intro q oq hq
    cases hmp : oq.pay.mpzBuf? with
    | none => rfl
    | some pr =>
      exfalso; have wZ := hwfZ q oq (Or.inl hq)
      rcases (hLiveEq q).mp ⟨oq.cap, wZ.2.2.2.2.1⟩ with hqH | ⟨hdc, hqDs⟩ | ⟨hcn, _, hqEs⟩
      · obtain ⟨oH, hoH⟩ := (hdom q).mpr hqH
        obtain ⟨_, h1⟩ := hZObjSep q oq hq; obtain ⟨_, h2⟩ := lkLiveHeapInv_obj_sep hinvH hoH
        have hHdrEq : oq.hdr = oH.hdr := by
          dsimp only [LkHeapObj.atPtr] at h1 h2; rw [sep_assoc] at h1 h2
          exact upHdrAt_det ⟨_, h1⟩ ⟨_, h2⟩
        cases hpZ : oq.pay with
        | mpz _ _ d1 _ _ =>
          rw [hpZ] at hmp wZ; dsimp only [LkObjPayload.mpzBuf?, LkObjPayload.Wf] at hmp wZ
          have hdNe : d1 ≠ 0#64 := fun hz => by rw [ite_eq_left hz] at hmp; cases hmp
          have hTagH : oH.hdr.tag.toNat = lkTagMpz := by rw [← hHdrEq]; exact wZ.2.2.2.2.2.1.1
          have wH := (hwf q oH hoH).2.2.2.2.2.1
          cases hpH : oH.pay with
          | mpz _ _ d2 _ _ =>
            dsimp only [LkHeapObj.atPtr] at h1 h2; rw [hpZ] at h1; rw [hpH] at h2
            dsimp only [LkObjPayload.atPtr] at h1 h2
            have hdEq : d1 = d2 := upCell64_det (by sep_pick h1) (by sep_pick h2)
            have hNone := hNoMpz q oH hoH
            rw [hpH] at hNone; dsimp only [LkObjPayload.mpzBuf?] at hNone
            rw [← hdEq, ite_eq_right hdNe] at hNone; cases hNone
          | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
          | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
            rw [hpH] at wH; dsimp only [LkObjPayload.Wf] at wH
            simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
              lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hTagH wH; omega
        | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
        | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
          rw [hpZ] at hmp; simp [LkObjPayload.mpzBuf?] at hmp
      · exact hNotDsZ q ⟨oq, hq⟩ (hDelEq.2.symm ▸ hdc) (hDelEq.1.symm ▸ hqDs)
      · have hcapPos : 0 < cap.toNat := by
          by_cases hz : cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
          · omega
        cases hslCons : slots with
        | nil => rw [hslCons] at hsl; simp at hsl; omega
        | cons s0 restSl =>
          have hs0 := hs0Lt s0 (by rw [hslCons]; rfl)
          have hC0 : ∃ R0, (cell64 es s0.name ⋆ R0) m := by
            rw [ite_eq_right hcn, hslCons] at hmem
            dsimp only [lkEnvSlots, LkEnvSlot.atPtr] at hmem
            exact ⟨_, (by ac_rfl : ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rm ⋆
                lkHeapObjsMem H addrsH) ⋆
                lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                  addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
                (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
                 (((cell64 es s0.name ⋆ cell64 (es + 8#64) s0.hash ⋆
                    cell64 (es + 16#64) s0.cinfo ⋆ cell64 (es + 24#64) s0.state) ⋆
                   lkEnvSlots (es + 32#64) restSl) ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (entAlloc - cap.toNat * 32))) ⋆ F) =
              (cell64 es s0.name ⋆
                ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
                 lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                   addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
                 lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
                 cell64 (es + 8#64) s0.hash ⋆ cell64 (es + 16#64) s0.cinfo ⋆
                 cell64 (es + 24#64) s0.state ⋆ lkEnvSlots (es + 32#64) restSl ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆
                 F))) ▸ hmem⟩
          rw [hqEs] at hq wZ
          obtain ⟨_, hc0⟩ := hC0; obtain ⟨_, h1⟩ := hZObjSep es oq hq
          dsimp only [LkHeapObj.atPtr] at h1; rw [sep_assoc] at h1
          obtain ⟨htag0, _⟩ := hdr_tag_other_of_cell64_lt48 hs0 hc0 h1
          cases hpZ : oq.pay with
          | mpz _ _ _ _ _ =>
            rw [hpZ] at wZ; dsimp only [LkObjPayload.Wf] at wZ; rw [htag0] at wZ
            unfold lkTagMpz at wZ; simp at wZ
          | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
          | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
            rw [hpZ] at hmp; simp [LkObjPayload.mpzBuf?] at hmp
  have hDomBij : ∀ p, (∃ oq, H_heap p = some oq) ↔
      (∃ oH, H p = some oH) ∨ (cap ≠ 0#64 ∧ liveZ es = some entAlloc ∧ p = es) := by
    intro p; constructor
    · intro ⟨oq, hq⟩
      rcases (hLiveEq p).mp ⟨oq.cap, (hwfZ p oq (Or.inl hq)).2.2.2.2.1⟩ with hpH | ⟨hdc, hds⟩ | hEs
      · exact Or.inl ((hdom p).mpr hpH)
      · exact absurd (hDelEq.1.symm ▸ hds) (hNotDsZ p ⟨oq, hq⟩ (hDelEq.2.symm ▸ hdc))
      · exact Or.inr hEs
    · intro h
      have hlv : ∃ c, liveZ p = some c := by
        rcases h with ⟨oH, hoH⟩ | ⟨_, hlvE, rfl⟩
        · exact ⟨oH.cap, (hwf p oH hoH).2.2.2.2.1⟩
        · exact ⟨entAlloc, hlvE⟩
      rcases (hliveZ p).mp hlv with hpZ | hQ | ⟨hdcZ, hdsZ⟩ | ⟨q, oq, lcap, hq, hmp⟩
      · exact (hdomZ p).mpr hpZ
      · cases hQ
      · exfalso; rcases h with ⟨oH, hoH⟩ | ⟨hcn, hlvE, hEqEs⟩
        · exact hdsNi (hDelEq.2 ▸ hdcZ) (hDelEq.1 ▸ hdsZ ▸ (hdom p).mp ⟨oH, hoH⟩)
        · rw [hEqEs] at hdsZ
          rcases hentNi hcn with hNi | ⟨_, hneDs⟩
          · have h0lt : 0 < entAlloc := by
              have hcp : 0 < cap.toNat := by
                by_cases hz : cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
                · omega
              have := (hcne hcn).2.2.2.1; omega
            exact hNi 0 h0lt es entAlloc hlvE 0 h0lt rfl
          · exact hneDs (hDelEq.2 ▸ hdcZ) (hDelEq.1 ▸ hdsZ)
      · rcases hq with hq | hq
        · rw [hZNoMpz q oq hq] at hmp; cases hmp
        · cases hq
  have hEsNotInH : cap ≠ 0#64 → H es = none := by
    intro hcn; cases hesH : H es with
    | none => rfl
    | some oH =>
      exfalso
      have h0ltE : 0 < entAlloc := by
        have hcp : 0 < cap.toNat := by
          by_cases hz : cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
          · omega
        have := (hcne hcn).2.2.2.1; omega
      have h0ltO : 0 < oH.cap := by
        have w := (hwf es oH hesH).2.2.2.2.2.1
        cases hp : oH.pay <;> rw [hp] at w <;> dsimp only [LkObjPayload.Wf] at w <;> omega
      rw [ite_eq_right hcn] at hmem
      have hSep : (lkHeapObjsMem H addrsH ⋆
          ((lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
            (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rm ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
             lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F))) m := by
        have e : ((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
          (lkHeapObjsMem H addrsH ⋆
            ((lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
              (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rm ⋆
               lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
               lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F))) := by ac_rfl
        exact e ▸ hmem
      exact sep_disjoint_mem_d (k := es + BitVec.ofNat 64 0) hSep
        (fun m1 hm1 => lkHeapObjsMem_has_byte_p h0ltO ((hdom es).mp ⟨oH, hesH⟩) hesH hm1)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inl (mem_in_lkEnvSlots_reg_p (hsl.symm ▸ (hcne hcn).2.2.2.1)
            (hsl.symm ▸ ha) h0ltE))
  have hMatchH : ∀ p oH, H p = some oH →
      ∃ oZ, H_heap p = some oZ ∧ oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧
        oZ.pay.children = oH.pay.children ∧
        ∀ (hdr' : LeanObjHdr),
          hdr'.tag = oZ.hdr.tag ∧ hdr'.other = oZ.hdr.other ∧ hdr'.csSz = oZ.hdr.csSz →
          ∀ m', { pinObj m p oZ with hdr := hdr' }.atPtr p m' →
            { oH with hdr := hdr' }.atPtr p m' := by
    intro p oH hoH
    obtain ⟨oZ, hoZ⟩ := (hDomBij p).mpr (Or.inl ⟨oH, hoH⟩)
    have hCapEq : oZ.cap = oH.cap := Option.some.inj
      ((hwfZ p oZ (Or.inl hoZ)).2.2.2.2.1.symm.trans (hwf p oH hoH).2.2.2.2.1)
    obtain ⟨_, h1⟩ := hZObjSep p oZ hoZ; obtain ⟨_, h2⟩ := lkLiveHeapInv_obj_sep hinvH hoH
    have hRec0 := pinObj_recover_other (hdr' := oZ.hdr) (hwfZ p oZ (Or.inl hoZ)).2.2.2.2.2.1
      (hwf p oH hoH).2.2.2.2.2.1 (hZNoMpz p oZ hoZ) (hNoMpz p oH hoH) hCapEq h1 h2 ⟨rfl, rfl, rfl⟩
    refine ⟨oZ, hoZ, hRec0.1, hCapEq, hRec0.2.1, fun hdr' hfl =>
      (pinObj_recover_other (hdr' := hdr') (hwfZ p oZ (Or.inl hoZ)).2.2.2.2.2.1
        (hwf p oH hoH).2.2.2.2.2.1 (hZNoMpz p oZ hoZ) (hNoMpz p oH hoH) hCapEq h1 h2 hfl).2.2⟩
  have hPinTZ := dropPre_pinTZ huTZ hdTZ huZ hdZ hDisjHP hPm hndZ hdomZ hdomQ hdelLenZ hdelLeZ
    hliveObjsZ hdel0Z hdelPosZ hwfZ hliveZ hZNoMpz hmHz
  have hEsChNil : ∀ oZ, cap ≠ 0#64 → H_heap es = some oZ → oZ.pay.children = [] := by
    intro oZ hcn hoZ
    have hcapPos : 0 < cap.toNat := by
      by_cases hz : cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
      · omega
    cases hslCons : slots with
    | nil => rw [hslCons] at hsl; simp at hsl; omega
    | cons s0 _ =>
      have hs0 := hs0Lt s0 (by rw [hslCons]; rfl)
      have hC0 : ∃ R0, (cell64 es s0.name ⋆ R0) m := by
        rw [ite_eq_right hcn, hslCons] at hmem; dsimp only [lkEnvSlots, LkEnvSlot.atPtr] at hmem
        sep_pick hmem
      obtain ⟨_, hc0⟩ := hC0; obtain ⟨_, h1⟩ := hZObjSep es oZ hoZ
      dsimp only [LkHeapObj.atPtr] at h1; rw [sep_assoc] at h1
      obtain ⟨htag0, hoth0⟩ := hdr_tag_other_of_cell64_lt48 hs0 hc0 h1
      have wZ := (hwfZ es oZ (Or.inl hoZ)).2.2.2.2.2.1
      cases hpZ : oZ.pay with
      | ctor objs _ =>
        rw [hpZ] at wZ; dsimp only [LkObjPayload.Wf] at wZ
        have hnil : objs = [] := List.eq_nil_of_length_eq_zero (by rw [← wZ.2.1, hoth0]; rfl)
        simp [LkObjPayload.children, hnil]
      | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
        rw [hpZ] at wZ; dsimp only [LkObjPayload.Wf] at wZ; rw [htag0] at wZ
        simp only [lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz, lkTagThunk,
          lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at wZ; simp at wZ
  have hDagPin : TempDagWf (pinMap m H_heap) D B parent := by
    refine ⟨hDag.disj, fun x op hDx hx c hc hc0 hcns => ?_, fun b hBb => ?_,
      fun b x op hBb hDx hx hmb => ?_, fun b op hBb hpar => ?_⟩
    · unfold pinMap at hx; cases hxz : H_heap x with
      | none => rw [hxz] at hx; cases hx
      | some oZ =>
        rw [hxz] at hx; injection hx with he; subst he; rw [pinObj, pinPayload_children] at hc
        rcases (hDomBij x).mp ⟨oZ, hxz⟩ with ⟨oH, hoH⟩ | ⟨hcn, _, rfl⟩
        · obtain ⟨oZ', hoZ', _, _, hch, _⟩ := hMatchH x oH hoH
          rw [hxz] at hoZ'; injection hoZ' with he; subst he
          exact hDag.closed x oH hDx hoH c (hch ▸ hc) hc0 hcns
        · rw [hEsChNil oZ hcn hxz] at hc; cases hc
    · obtain ⟨oH, hoH, hnlB⟩ := hDag.b_not_last b hBb
      obtain ⟨oZ, hoZ, hhdr, _, _, _⟩ := hMatchH b oH hoH
      exact ⟨pinObj m b oZ, by unfold pinMap; rw [hoZ]; rfl, by rw [pinObj, hhdr]; exact hnlB⟩
    · unfold pinMap at hx; cases hxz : H_heap x with
      | none => rw [hxz] at hx; cases hx
      | some oZ =>
        rw [hxz] at hx; injection hx with he; subst he; rw [pinObj, pinPayload_children] at hmb
        rcases (hDomBij x).mp ⟨oZ, hxz⟩ with ⟨oH, hoH⟩ | ⟨hcn, _, rfl⟩
        · obtain ⟨oZ', hoZ', _, _, hch, _⟩ := hMatchH x oH hoH
          rw [hxz] at hoZ'; injection hoZ' with he; subst he
          exact hDag.b_unique_parent b x oH hBb hDx hoH (hch ▸ hmb)
        · rw [hEsChNil oZ hcn hxz] at hmb; cases hmb
    · unfold pinMap at hpar; cases hxz : H_heap (parent b) with
      | none => rw [hxz] at hpar; cases hpar
      | some oZ =>
        rw [hxz] at hpar; injection hpar with he; subst he; rw [pinObj, pinPayload_children]
        rcases (hDomBij (parent b)).mp ⟨oZ, hxz⟩ with ⟨oH, hoH⟩ | ⟨hcn, _, hpe⟩
        · obtain ⟨oZ', hoZ', _, _, hch, _⟩ := hMatchH (parent b) oH hoH
          rw [hxz] at hoZ'; injection hoZ' with he; subst he
          rw [hch]; exact hDag.b_count_le_one b oH hBb hoH
        · rw [hpe] at hxz; rw [hEsChNil oZ hcn hxz]; simp
  have hRefSlotsUnif := dropPre_refSlotsUnif hsl hRefSlots hmem
  have hPersNe := dropPre_pers_ne huTZ hdTZ huZ hdZ hPm (hwf root o_root hRoot).2.2.2.1 hRootHdr
  obtain ⟨eoR, heoR, hHdrR, hCapR, _, _⟩ := hMatchH root o_root hRoot
  exact ⟨⟨regsZ, liveZ, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    entAlloc, F, mF2, mHz, mMH_Z, mD_O, mPF2, mDP, rmZ, addrsZ, dsRestZ, dsCapZ, hnd, hdom,
    hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hun0, hopsNi, henvNi, hentNi, hs0Lt, hNoMpz,
    hmem, hPinTZ, hF2, hPersNe, ⟨eoR, heoR, hHdrR, hCapR⟩, hDagPin, hZNoMpz,
    fun p o hp => let w := hwfZ p o (Or.inl hp); ⟨w.2.2.2.2.1, w.2.2.2.2.2.1⟩,
    hZObjSep, hDomBij, hEsNotInH, hMatchH, hRefSlotsUnif, by rwa [← Std.ExtHashMap.union_eq],
    by rwa [← Std.ExtHashMap.union_eq], huMHE_get, hRestENotMH, hPF2, hD_O0, hdelPosZ, hRestE0⟩⟩

/-- Post-state common invariants shared by both `live es = some entAlloc` and
`IntervalNotInLive`. -/
private structure DropPostCommon {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {H_heap H_heap' : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
    {o_root : LkHeapObj} {m m' : Mem 64}
    (ctx : DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
      o_root m) where
  regs' : List RegionEntry
  live' : AllocMap
  rm' : LkRtMeta
  addrs' : List (BitVec 64)
  dsRest' : List (BitVec 64)
  dsCap' : Nat
  mHz' : Mem 64
  hnd' : addrs'.Nodup
  hdom' : ∀ p, (∃ o, pinMap m H_heap' p = some o) ↔ p ∈ addrs'
  hDomOrig' : ∀ p, (∃ o', H_heap' p = some o') ↔ p ∈ addrs'
  hdelPos' : 0 < rm'.delCap → rm'.delStack ≠ 0#64 ∧ live' rm'.delStack = some dsCap' ∧
    rm'.delCap * 8 ≤ dsCap' ∧ dsCap' ≤ 2 ^ 64 ∧ 0 + dsRest'.length = rm'.delCap
  hwf' : ∀ p o, pinMap m H_heap' p = some o → live' p = some o.cap ∧ o.pay.Wf o.hdr o.cap
  hlive' : ∀ p, (∃ c, live' p = some c) ↔ p ∈ addrs' ∨ (0 < rm'.delCap ∧ p = rm'.delStack)
  hmHz' : (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
    (if rm'.delCap = 0 then emp
     else array64 rm'.delStack dsRest' ⋆
          region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
    lkHeapObjsMem (pinMap m H_heap') addrs') mHz'
  hHzPF2' : (Eq mHz' ⋆ LkPersistMem H_persist ⋆ Eq ctx.mF2) m'
  hOrigTZ : (LkTwoZoneInv rt H_heap' H_persist ⋆ F2) m'
  H_new : LkHeapMap
  hNewDef : ∀ p, H_new p = match H p, H_heap' p with
    | some oH, some o' => some { oH with hdr := o'.hdr } | _, _ => none
  hNewOut : ∀ x o, H x = some o → ¬ D x → ¬ B x → H_new x = some o
  hNewB : ∀ b o, B b → H b = some o →
    H_new b = some o ∨ H_new b = some { o with hdr := lkDecRc1 o.hdr }
  hRefToNew : LkHeapLeSticky H_ref H_new
  hDsNotInAddrs' : 0 < rm'.delCap → rm'.delStack ∉ addrs'
  hRmDcLt' : rm'.delCap < 2 ^ 64
  hNewObjMap : ∀ p o', pinMap m H_heap' p = some o' → (∃ oH, H p = some oH) →
    ∃ oN, H_new p = some oN ∧ ∀ mx, o'.atPtr p mx → oN.atPtr p mx
  hNewWf : ∀ p oN, H_new p = some oN →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ oN.hdr.rc ≠ 0#32 ∧
    live' p = some oN.cap ∧ oN.pay.Wf oN.hdr oN.cap ∧ LkObjCsSzWf oN ∧
    (∀ mpD lcap, oN.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap)
  hNewNoMpz : ∀ p oN, H_new p = some oN → oN.pay.mpzBuf? = none
  hNiFromHz' : ∀ {P : Mem 64 → Prop} {base : BitVec 64} {n : Nat},
    (∀ mP, P mP → ∀ j < n, base + BitVec.ofNat 64 j ∈ mP) →
    (∃ R, (Eq mHz' ⋆ P ⋆ R) m') → IntervalNotInLive live' base n

private theorem build_dropPostCommon {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {H_heap H_heap' : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
    {o_root : LkHeapObj} {m m' : Mem 64}
    (ctx : DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
      o_root m)
    (hRefSub : LkHeapLeSticky H_ref H) (hRefDisj : ∀ x o, H_ref x = some o → ¬ D x)
    (hRev : LkHeapLeCap H_heap' H_heap)
    (hOut : ∀ x, ¬ D x → ¬ B x → pinMap m H_heap' x = pinMap m H_heap x)
    (hB : ∀ b, B b → pinMap m H_heap' b = pinMap m H_heap b ∨
      pinMap m H_heap' b = ((pinMap m H_heap).decSharedAt b) b)
    (hm' : (LkTwoZoneInv rt (pinMap m H_heap') H_persist ⋆ Eq ctx.mF2) m') :
    Nonempty (DropPostCommon (H_heap' := H_heap') (m' := m') ctx) := by
  obtain ⟨mTZ', _, huTZ', hdTZ', ⟨hDisjHP', hZoneSep'⟩, rfl⟩ := sep_iff.mp hm'
  obtain ⟨mHz', mP', huZ', hdZ', hHz', hPm'⟩ := sep_iff.mp hZoneSep'
  rcases hHz' with ⟨regs', live', rm', addrs', dsRest', dsCap', hnd', _, _, hdom', hdomQ',
    hdelLen', hdelLe', hliveObjs', hdel0', hdelPos', hwf', hlive', hmHz'⟩
  simp only [List.nil_append, lkHeapObjsMem, sep_emp] at hmHz'
  have hNoMpz' : ∀ p o', H_heap' p = some o' → o'.pay.mpzBuf? = none := fun p o' ho' => by
    obtain ⟨o0, ho0, _, hpay, _, _, _⟩ := hRev p o' ho'
    rw [← hpay]; exact ctx.hZNoMpz p o0 ho0
  have hWfOrig' : ∀ p o', H_heap' p = some o' →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o'.hdr.rc ≠ 0#32 ∧ live' p = some o'.cap ∧ o'.pay.Wf o'.hdr o'.cap := by
    intro p o' ho'
    have hPin' : pinMap m H_heap' p = some (pinObj m p o') := by unfold pinMap; rw [ho']; rfl
    have w' := hwf' p (pinObj m p o') (Or.inl hPin')
    obtain ⟨o0, ho0, hcapP, hpayP, htagP, hothP, _⟩ := hRev p o' ho'
    have w0 := (ctx.hwfZ p o0 ho0).2
    have hpayWf : o'.pay.Wf o'.hdr o'.cap := by
      rw [← hpayP, ← hcapP]
      cases hp0 : o0.pay <;> rw [hp0] at w0 <;> dsimp only [LkObjPayload.Wf] at w0 ⊢ <;>
        try simp only [← htagP, ← hothP] <;> exact w0
    exact ⟨w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, hpayWf⟩
  have hUnpinObj : ∀ p o', H_heap' p = some o' →
      ∀ mx, (pinObj m p o').atPtr p mx → o'.atPtr p mx := by
    intro p o' ho' mx hmx
    obtain ⟨o0, ho0, hcapP, hpayP, _, _, _⟩ := hRev p o' ho'
    obtain ⟨_, hR0⟩ := ctx.hZObjSep p o0 ho0
    have hWPay := pinPayload_atPtr_weaken (ctx.hwfZ p o0 ho0).2 hR0
    dsimp only [LkHeapObj.atPtr, pinObj] at hmx ⊢
    obtain ⟨mH, mP_, hu, hd, hH, hP_⟩ := sep_iff.mp hmx
    rw [← hcapP, ← hpayP] at hP_ ⊢; exact sep_iff.mpr ⟨mH, mP_, hu, hd, hH, hWPay mP_ hP_⟩
  have hDomOrig' : ∀ p, (∃ o', H_heap' p = some o') ↔ p ∈ addrs' := by
    intro p; rw [← hdom' p]; unfold pinMap
    exact ⟨fun ⟨o', ho'⟩ => ⟨pinObj m p o', by rw [ho']; rfl⟩,
      fun ⟨op, hop⟩ => by cases hx : H_heap' p with
        | none => rw [hx] at hop; cases hop | some o' => exact ⟨o', rfl⟩⟩
  have hNoMpzPin' : ∀ p, ¬ ∃ q o lcap, (pinMap m H_heap' q = some o ∨
      LkHeapMap.empty q = some o) ∧ o.pay.mpzBuf? = some (p, lcap) := by
    rintro p ⟨q, o, lcap, hq | hq, hmp⟩
    · unfold pinMap at hq; cases hx : H_heap' q with
      | none => rw [hx] at hq; cases hq
      | some o' =>
        rw [hx] at hq; injection hq with he; subst he
        rw [pinObj, pinPayload_mpzBuf, hNoMpz' q o' hx] at hmp; cases hmp
    · cases hq
  have hOrigTZ : (LkTwoZoneInv rt H_heap' H_persist ⋆ F2) m' := by
    have hObjsOrig : (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
        (if rm'.delCap = 0 then emp
         else array64 rm'.delStack dsRest' ⋆
              region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
        lkHeapObjsMem H_heap' addrs') mHz' := by
      obtain ⟨mPre, mObs, huO, hdO, hPre, hObs⟩ := sep_iff.mp hmHz'
      exact sep_iff.mpr ⟨mPre, mObs, huO, hdO, hPre,
        lkHeapObjsMem_unpin (fun p o' ho' => (hWfOrig' p o' ho').2.2.2.2.2) hUnpinObj hObs⟩
    have hNoMpzOrig' : ∀ p, ¬ ∃ q o lcap, (H_heap' q = some o ∨
        LkHeapMap.empty q = some o) ∧ o.pay.mpzBuf? = some (p, lcap) := by
      rintro p ⟨q, o, lcap, hq | hq, hmp⟩
      · rw [hNoMpz' q o hq] at hmp; cases hmp
      · cases hq
    refine sep_iff.mpr ⟨mTZ', ctx.mF2, huTZ', hdTZ', ⟨fun p => ?_,
      sep_iff.mpr ⟨mHz', mP', huZ', hdZ',
        ⟨regs', live', rm', addrs', dsRest', dsCap', hnd', List.nodup_nil,
          fun _ => Or.inr rfl, hDomOrig', hdomQ', hdelLen', hdelLe', hliveObjs',
          hdel0', hdelPos', fun p o' ho' => ?_, fun p => ?_,
          by simpa only [List.nil_append, lkHeapObjsMem, sep_emp] using hObjsOrig⟩, hPm'⟩⟩, ctx.hF2⟩
    · rcases hDisjHP' p with h | h
      · left; unfold pinMap at h; cases hx : H_heap' p with
        | none => rfl | some _ => rw [hx] at h; cases h
      · exact Or.inr h
    · rcases ho' with ho' | ho'
      · have w := hWfOrig' p o' ho'
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2,
          fun mpD lcap hmp => by rw [hNoMpz' p o' ho'] at hmp; cases hmp⟩
      · cases ho'
    · rw [hlive' p]
      constructor
      · rintro (h | h | h | ⟨q, o, lcap, hq, hmp⟩)
        · exact Or.inl h
        · cases h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact False.elim (hNoMpzPin' p ⟨q, o, lcap, hq, hmp⟩)
      · rintro (h | h | h | ⟨q, o, lcap, hq, hmp⟩)
        · exact Or.inl h
        · cases h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact False.elim (hNoMpzOrig' p ⟨q, o, lcap, hq, hmp⟩)
  let H_new : LkHeapMap := fun p =>
    match H p, H_heap' p with | some oH, some o' => some { oH with hdr := o'.hdr } | _, _ => none
  have hNewOut : ∀ x o, H x = some o → ¬ D x → ¬ B x → H_new x = some o := by
    intro x o hx hnd_ hnb_
    obtain ⟨oZ, hoZ, hhdrZ, _, _, _⟩ := ctx.hMatchH x o hx
    have hOutX := hOut x hnd_ hnb_; unfold pinMap at hOutX; rw [hoZ] at hOutX
    cases hx' : H_heap' x with
    | none => rw [hx'] at hOutX; cases hOutX
    | some o' =>
      rw [hx'] at hOutX; injection hOutX with he
      have hHdrEq : o'.hdr = oZ.hdr := by simpa only [pinObj] using congrArg LkHeapObj.hdr he
      dsimp only [H_new]; rw [hx, hx']; dsimp only; rw [hHdrEq, hhdrZ]
  have hNewB : ∀ b o, B b → H b = some o →
      H_new b = some o ∨ H_new b = some { o with hdr := lkDecRc1 o.hdr } := by
    intro b o hBb hb
    obtain ⟨oZ, hoZ, hhdrZ, _, _, _⟩ := ctx.hMatchH b o hb
    have hPinB : pinMap m H_heap b = some (pinObj m b oZ) := by unfold pinMap; rw [hoZ]; rfl
    have hBb' := hB b hBb
    cases hx' : H_heap' b with
    | none =>
      have hPinB' : pinMap m H_heap' b = none := by unfold pinMap; rw [hx']; rfl
      rw [hPinB'] at hBb'
      rcases hBb' with h1 | h2
      · rw [hPinB] at h1; cases h1
      · unfold LkHeapMap.decSharedAt at h2; rw [hPinB] at h2; simp [LkHeapMap.insert] at h2
    | some o' =>
      have hPinB' : pinMap m H_heap' b = some (pinObj m b o') := by unfold pinMap; rw [hx']; rfl
      rw [hPinB'] at hBb'; dsimp only [H_new]; rw [hb, hx']; dsimp only
      rcases hBb' with h1 | h2
      · rw [hPinB] at h1; injection h1 with he
        left
        have hHdrEq : o'.hdr = oZ.hdr := by simpa only [pinObj] using congrArg LkHeapObj.hdr he
        rw [hHdrEq, hhdrZ]
      · unfold LkHeapMap.decSharedAt at h2; rw [hPinB] at h2
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h2
        right
        have hHdrEq : o'.hdr = lkDecRc1 oZ.hdr := by
          simpa only [pinObj] using congrArg LkHeapObj.hdr h2
        rw [hHdrEq, hhdrZ]
  have hRefToNew : LkHeapLeSticky H_ref H_new := by
    refine ⟨fun x o0 _ hx0 => ?_, fun x o0 hx0 hst0 => ?_⟩
    · obtain ⟨oH, hoH, hpayH, htagH, hothH, hcsH⟩ := hRefSub.1 x o0 trivial hx0
      have hndX : ¬ D x := hRefDisj x o0 hx0
      by_cases hBx : B x
      · rcases hNewB x oH hBx hoH with h1 | h2
        · exact ⟨oH, h1, hpayH, htagH, hothH, hcsH⟩
        · have hfl : (lkDecRc1 oH.hdr).tag = oH.hdr.tag ∧
              (lkDecRc1 oH.hdr).other = oH.hdr.other ∧ (lkDecRc1 oH.hdr).csSz = oH.hdr.csSz := by
            unfold lkDecRc1
            split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
          exact ⟨{ oH with hdr := lkDecRc1 oH.hdr }, h2, hpayH, hfl.1.trans htagH,
            hfl.2.1.trans hothH, hfl.2.2.trans hcsH⟩
      · exact ⟨oH, hNewOut x oH hoH hndX hBx, hpayH, htagH, hothH, hcsH⟩
    · obtain ⟨oH, hoH, hstH⟩ := hRefSub.2 x o0 hx0 hst0
      have hndX : ¬ D x := hRefDisj x o0 hx0
      by_cases hBx : B x
      · rcases hNewB x oH hBx hoH with h1 | h2
        · exact ⟨oH, h1, hstH⟩
        · rw [lkRcIsStickyDrop_decRc1_eq hstH] at h2; exact ⟨oH, h2, hstH⟩
      · exact ⟨oH, hNewOut x oH hoH hndX hBx, hstH⟩
  have hliveSimple' :
      ∀ p, (∃ c, live' p = some c) ↔ p ∈ addrs' ∨ (0 < rm'.delCap ∧ p = rm'.delStack) := by
    intro p; rw [hlive' p]
    constructor
    · rintro (h | h | h | ⟨q, o, lcap, hq, hmp⟩)
      · exact Or.inl h
      · cases h
      · exact Or.inr h
      · exact False.elim (hNoMpzPin' p ⟨q, o, lcap, hq, hmp⟩)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
  have hLiveInHz' : ∀ q c, live' q = some c → ∀ i < c, q + BitVec.ofNat 64 i ∈ mHz' := by
    intro q c hq i hi
    rcases (hliveSimple' q).mp ⟨c, hq⟩ with hInA | ⟨hdc', hEqDs⟩
    · obtain ⟨op, hop⟩ := (hdom' q).mpr hInA
      have hcEq : op.cap = c := Option.some.inj ((hwf' q op (Or.inl hop)).2.2.2.2.1.symm.trans hq)
      obtain ⟨_, mObs, huO, _, _, hObs⟩ := sep_iff.mp hmHz'
      rw [← huO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
      exact lkHeapObjsMem_has_byte_p (hcEq.symm ▸ hi) hInA hop hObs
    · subst hEqDs; have hp' := hdelPos' hdc'
      have hcEq : dsCap' = c := Option.some.inj (hp'.2.1.symm.trans hq)
      obtain ⟨mPre, _, huO, _, hPre, _⟩ := sep_iff.mp hmHz'
      rw [← huO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
      obtain ⟨_, mDs, huD, _, _, hDs⟩ := sep_iff.mp hPre
      rw [← huD, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
      rw [ite_eq_right (by omega : rm'.delCap ≠ 0)] at hDs
      have hlenDs : dsRest'.length = rm'.delCap := by simpa using hp'.2.2.2.2
      exact mem_in_array64_reg_p (by rw [hlenDs]; exact hp'.2.2.1)
        (by rw [hlenDs]; exact hDs) (hcEq.symm ▸ hi)
  have hDsNotInAddrs' : 0 < rm'.delCap → rm'.delStack ∉ addrs' := by
    intro hdc' hInA; obtain ⟨op, hop⟩ := (hdom' rm'.delStack).mpr hInA
    have hp' := hdelPos' hdc'; have w' := hwf' rm'.delStack op (Or.inl hop)
    have h0ltO : 0 < op.cap := by
      cases hp : op.pay <;> rw [hp] at w' <;> dsimp only [LkObjPayload.Wf] at w' <;> omega
    have hSepDs : ((array64 rm'.delStack dsRest' ⋆
        region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
        (lkHeapObjsMem (pinMap m H_heap') addrs' ⋆
          (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm'))) mHz' := by
      rw [ite_eq_right (by omega : rm'.delCap ≠ 0)] at hmHz'
      have e : (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
          (array64 rm'.delStack dsRest' ⋆
           region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
          lkHeapObjsMem (pinMap m H_heap') addrs') =
        ((array64 rm'.delStack dsRest' ⋆
          region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
          (lkHeapObjsMem (pinMap m H_heap') addrs' ⋆
            (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm'))) := by ac_rfl
      exact e ▸ hmHz'
    have hlenDs : dsRest'.length = rm'.delCap := by simpa using hp'.2.2.2.2
    exact sep_disjoint_mem_d (k := rm'.delStack + BitVec.ofNat 64 0) hSepDs
      (fun m1 hm1 => mem_in_array64_reg_p (by rw [hlenDs]; exact hp'.2.2.1)
        (by rw [hlenDs]; exact hm1) (by omega))
      (fun m2 hm2 => by
        obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (lkHeapObjsMem_has_byte_p h0ltO hInA hop ha))
  have hNewObjMap : ∀ p o', pinMap m H_heap' p = some o' → (∃ oH, H p = some oH) →
      ∃ oN, H_new p = some oN ∧ ∀ mx, o'.atPtr p mx → oN.atPtr p mx := by
    intro p o' ho' ⟨oH, hoH⟩; unfold pinMap at ho'
    cases hx' : H_heap' p with
    | none => rw [hx'] at ho'; cases ho'
    | some oz' =>
      rw [hx'] at ho'; injection ho' with he; subst he
      obtain ⟨oZ, hoZ, _, _, _, hRec⟩ := ctx.hMatchH p oH hoH
      obtain ⟨oZ0, hoZ0, hcap0, hpay0, htag0, hoth0, hcs0⟩ := hRev p oz' hx'
      rw [hoZ] at hoZ0; injection hoZ0 with he0; subst he0
      refine ⟨{ oH with hdr := oz'.hdr }, by dsimp only [H_new]; rw [hoH, hx'], fun mx hmx => ?_⟩
      have hPinEq : pinObj m p oz' = { pinObj m p oZ with hdr := oz'.hdr } := by
        dsimp only [pinObj]; rw [← hcap0, ← hpay0]
      rw [hPinEq] at hmx; exact hRec oz'.hdr ⟨htag0.symm, hoth0.symm, hcs0.symm⟩ mx hmx
  have hNewWf : ∀ p oN, H_new p = some oN →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ oN.hdr.rc ≠ 0#32 ∧
      live' p = some oN.cap ∧ oN.pay.Wf oN.hdr oN.cap ∧ LkObjCsSzWf oN ∧
      (∀ mpD lcap, oN.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap) := by
    intro p oN hoN; dsimp only [H_new] at hoN
    cases hoH : H p with
    | none => rw [hoH] at hoN; cases hoN
    | some oH =>
      rw [hoH] at hoN; cases hx' : H_heap' p with
      | none => rw [hx'] at hoN; cases hoN
      | some oz' =>
        rw [hx'] at hoN; injection hoN with he; subst he
        obtain ⟨oZ, hoZ, hhdrZ, hcapZ, _, _⟩ := ctx.hMatchH p oH hoH
        obtain ⟨oZ0, hoZ0, hcap0, _, htag0, hoth0, hcs0⟩ := hRev p oz' hx'
        rw [hoZ] at hoZ0; injection hoZ0 with he0; subst he0
        have wZ' := hWfOrig' p oz' hx'; have wH := ctx.hwf p oH hoH
        have hpayWf : oH.pay.Wf oz'.hdr oH.cap := by
          have w0 := wH.2.2.2.2.2.1
          cases hp0 : oH.pay <;> rw [hp0] at w0 <;> dsimp only [LkObjPayload.Wf] at w0 ⊢ <;>
            try simp only [← htag0, ← hoth0, hhdrZ] <;> exact w0
        have hcsWf : LkObjCsSzWf { oH with hdr := oz'.hdr } := fun objs sc hp => by
          dsimp only; rw [← hcs0, hhdrZ]; exact wH.2.2.2.2.2.2.1 objs sc hp
        exact ⟨wZ'.1, wZ'.2.1, wZ'.2.2.1, wZ'.2.2.2.1, by rw [← hcapZ, hcap0]; exact wZ'.2.2.2.2.1,
          hpayWf, hcsWf, fun mpD lcap hmp => by rw [ctx.hNoMpz p oH hoH] at hmp; cases hmp⟩
  have hNewNoMpz : ∀ p oN, H_new p = some oN → oN.pay.mpzBuf? = none := by
    intro p oN hoN; dsimp only [H_new] at hoN
    cases hoH : H p with
    | none => rw [hoH] at hoN; cases hoN
    | some oH =>
      rw [hoH] at hoN; cases hx' : H_heap' p with
      | none => rw [hx'] at hoN; cases hoN
      | some _ => rw [hx'] at hoN; injection hoN with he; subst he; exact ctx.hNoMpz p oH hoH
  have hHzPF2' : (Eq mHz' ⋆ LkPersistMem H_persist ⋆ Eq ctx.mF2) m' :=
    sep_iff.mpr ⟨mTZ', ctx.mF2, huTZ', hdTZ', sep_iff.mpr ⟨mHz', mP', huZ', hdZ', rfl, hPm'⟩, rfl⟩
  exact ⟨⟨regs', live', rm', addrs', dsRest', dsCap', mHz', hnd', hdom', hDomOrig', hdelPos',
    fun p o hp => let w := hwf' p o (Or.inl hp); ⟨w.2.2.2.2.1, w.2.2.2.2.2.1⟩,
    hliveSimple', hmHz', hHzPF2', hOrigTZ, H_new, fun _ => rfl, hNewOut, hNewB, hRefToNew,
    hDsNotInAddrs', by
      by_cases hz : rm'.delCap = 0
      · omega
      · have := hdelPos' (by omega); omega,
    hNewObjMap, hNewWf, hNewNoMpz, fun hIn ⟨R, hSep⟩ j hj q c hq i hi heq => by
      rw [sep_assoc] at hSep
      exact sep_disjoint_mem_d (k := _ + BitVec.ofNat 64 j) hSep
        (fun m1 hm1 => by subst hm1; rw [heq]; exact hLiveInHz' q c hq i hi)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inl (hIn ma ha j hj))⟩⟩

/-- Post-state reconstruction when `cap ≠ 0#64 ∧ live es = some entAlloc`
(entries pinned in `H_heap`). -/
private theorem dropTemp_post_inLive {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {H_heap H_heap' : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
    {o_root : LkHeapObj} {m m' : Mem 64}
    (ctx : DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
      o_root m)
    (post : DropPostCommon (H_heap' := H_heap') (m' := m') ctx)
    (hDInH : ∀ x, D x → ∃ o, H x = some o) (hDag : TempDagWf H D B parent)
    (hRev : LkHeapLeCap H_heap' H_heap)
    (hOut : ∀ x, ¬ D x → ¬ B x → pinMap m H_heap' x = pinMap m H_heap x)
    (hcapNe : ctx.cap ≠ 0#64) (hlvEs : ctx.live ctx.es = some ctx.entAlloc) :
    EnvSlotsIn H_ref envPtr lkenv m' ∧
    UnivEnvAt rt addrs opsPtr envPtr lkenv true post.H_new m' := by
  obtain ⟨o_es, ho_es⟩ := (ctx.hDomBij ctx.es).mpr (Or.inr ⟨hcapNe, hlvEs, rfl⟩)
  have hNotDEs : ¬ D ctx.es := fun hDe => by
    obtain ⟨oH, hoH⟩ := hDInH ctx.es hDe; rw [ctx.hEsNotInH hcapNe] at hoH; cases hoH
  have hNotBEs : ¬ B ctx.es := fun hBe => by
    obtain ⟨oH, hoH, _⟩ := hDag.b_not_last ctx.es hBe; rw [ctx.hEsNotInH hcapNe] at hoH; cases hoH
  have hEsPin' : pinMap m H_heap' ctx.es = some (pinObj m ctx.es o_es) := by
    rw [hOut ctx.es hNotDEs hNotBEs]; unfold pinMap; rw [ho_es]; rfl
  have hEsInAddrs' : ctx.es ∈ post.addrs' := (post.hdom' ctx.es).mp ⟨pinObj m ctx.es o_es, hEsPin'⟩
  have hCapEs : o_es.cap = ctx.entAlloc := Option.some.inj
    ((ctx.hwfZ ctx.es o_es ho_es).1.symm.trans hlvEs)
  have hLvEs' : post.live' ctx.es = some ctx.entAlloc := by
    have w := (post.hwf' ctx.es (pinObj m ctx.es o_es) hEsPin').1
    simpa [pinObj, hCapEs] using w
  have hRecEs : ∀ mx, (pinObj m ctx.es o_es).atPtr ctx.es mx →
      (lkEnvSlots ctx.es ctx.slots ⋆
        region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
          (ctx.entAlloc - ctx.cap.toNat * 32)) mx := by
    obtain ⟨_, h1⟩ := ctx.hZObjSep ctx.es o_es ho_es
    have hmem' := ctx.hmem; rw [ite_eq_right hcapNe] at hmem'
    have h2 : ((lkEnvSlots ctx.es ctx.slots ⋆
        region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
          (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
        ((MultiHeapInv rt ctx.regs ctx.live ⋆ lkRtMetaMem rt ctx.rm ⋆
          lkHeapObjsMem H ctx.addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
         lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         ctx.F)) m := by
      have e : ((MultiHeapInv rt ctx.regs ctx.live ⋆ lkRtMetaMem rt ctx.rm ⋆
          lkHeapObjsMem H ctx.addrsH) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
          (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
            ctx.upGen ⋆
           (lkEnvSlots ctx.es ctx.slots ⋆
            region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
              (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ ctx.F) =
        ((lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
          ((MultiHeapInv rt ctx.regs ctx.live ⋆ lkRtMetaMem rt ctx.rm ⋆
            lkHeapObjsMem H ctx.addrsH) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
           lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
             ctx.upGen ⋆ ctx.F)) := by ac_rfl
      exact e ▸ hmem'
    exact lkHeapObj_entries_pin_recover hcapNe ctx.hsl (ctx.hcne hcapNe).2.2.2.1
      (ctx.hcne hcapNe).2.2.2.2 ctx.hs0Lt (ctx.hwfZ ctx.es o_es ho_es).2
      (ctx.hZNoMpz ctx.es o_es ho_es) hCapEs h1 h2
  let Pstatic := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
    lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen
  have hStaticInRest : (Pstatic ⋆ (lkHeapObjsMem H ctx.addrsH ⋆
      (if ctx.cap = 0#64 then emp
       else lkEnvSlots ctx.es ctx.slots ⋆
            region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
              (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆ ctx.F)) ctx.mRestE := by
    have e : (lkHeapObjsMem H ctx.addrsH ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (if ctx.cap = 0#64 then emp
          else lkEnvSlots ctx.es ctx.slots ⋆
               region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                 (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ ctx.F) =
      (Pstatic ⋆ (lkHeapObjsMem H ctx.addrsH ⋆
        (if ctx.cap = 0#64 then emp
         else lkEnvSlots ctx.es ctx.slots ⋆
              region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆ ctx.F)) := by dsimp only [Pstatic]; ac_rfl
    exact e ▸ ctx.hRestE0
  obtain ⟨mRem, _, hStaticM'⟩ := dropTemp_subInPF2 ctx.huMPF
    ctx.huMH ctx.huMHE ctx.hRestENotMH ctx.hPF2 ctx.hD_O0 ctx.hdelPosZ ctx.hwfZ ctx.hZNoMpz
    hStaticInRest fun mSub hSub k hk => by
      obtain ⟨mO, mE, hu, _, hO, hE⟩ := sep_iff.mp hSub
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
      rcases hk with hkO | hkE
      · exact ops_dom_notInLive ctx.hopsNi mO hO k hkO
      · exact envFull_dom_notInLive ctx.henvNi mE hE k hkE
  have hM'Static := hStaticM' post.mHz' m' post.hHzPF2'
  have hDomNew : ∀ p, (∃ oN, post.H_new p = some oN) ↔ p ∈ post.addrs'.erase ctx.es := by
    intro p
    rw [mem_erase_of_nodup_d post.hnd', and_comm, ← post.hDomOrig' p]
    constructor
    · rintro ⟨oN, hoN⟩; rw [post.hNewDef] at hoN
      cases hoH : H p with
      | none => rw [hoH] at hoN; cases hoN
      | some oH =>
        rw [hoH] at hoN; cases hx' : H_heap' p with
        | none => rw [hx'] at hoN; cases hoN
        | some oz' =>
          exact ⟨⟨oz', rfl⟩, fun heq => by subst heq; rw [ctx.hEsNotInH hcapNe] at hoH; cases hoH⟩
    · rintro ⟨⟨oz', hx'⟩, hneEs⟩
      obtain ⟨o0, ho0, _, _, _, _, _⟩ := hRev p oz' hx'
      rcases (ctx.hDomBij p).mp ⟨o0, ho0⟩ with ⟨oH, hoH⟩ | ⟨_, _, heq⟩
      · exact ⟨{ oH with hdr := oz'.hdr }, by rw [post.hNewDef, hoH, hx']⟩
      · exact absurd heq hneEs
  have hHzNew : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
      lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
      (lkEnvSlots ctx.es ctx.slots ⋆
       region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
         (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
      (if post.rm'.delCap = 0 then emp
       else array64 post.rm'.delStack post.dsRest' ⋆
            region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
              (post.dsCap' - post.rm'.delCap * 8))) post.mHz' := by
    obtain ⟨mPre, mObs, huO, hdO, hPre, hObs⟩ := sep_iff.mp post.hmHz'
    have hSp := lkHeapObjsMem_split_elem hEsPin' post.hnd' hEsInAddrs' hObs
    obtain ⟨mEs, mRestO, huE, hdE, hEsM, hRestO⟩ := sep_iff.mp hSp
    have hRestNew : lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es) mRestO := by
      refine lkHeapObjsMem_map_obj (fun p hp op hop => ?_) hRestO
      have hneEs : p ≠ ctx.es := ((mem_erase_of_nodup_d post.hnd').mp hp).1
      rw [LkHeapMap.erase, ite_eq_right hneEs] at hop
      have hInH : ∃ oH, H p = some oH := by
        unfold pinMap at hop; cases hx' : H_heap' p with
        | none => rw [hx'] at hop; cases hop
        | some oz' =>
          obtain ⟨o0, ho0, _, _, _, _, _⟩ := hRev p oz' hx'
          exact ((ctx.hDomBij p).mp ⟨o0, ho0⟩).resolve_right (fun h => hneEs h.2.2)
      exact post.hNewObjMap p op hop hInH
    have hComb : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆
        ((lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
         lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es))) post.mHz' :=
      sep_iff.mpr ⟨mPre, mObs, huO, hdO, hPre,
        sep_iff.mpr ⟨mEs, mRestO, huE, hdE, hRecEs mEs hEsM, hRestNew⟩⟩
    have e : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆
        ((lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
         lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es))) =
      ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
        (lkEnvSlots ctx.es ctx.slots ⋆
         region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
           (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) := by ac_rfl
    exact e ▸ hComb
  let F_new := (if post.rm'.delCap = 0 then emp
    else array64 post.rm'.delStack post.dsRest' ⋆
         region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
           (post.dsCap' - post.rm'.delCap * 8)) ⋆ Eq mRem
  have hFullMem' : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
      lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
      (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
       (if ctx.cap = 0#64 then emp
        else lkEnvSlots ctx.es ctx.slots ⋆
             region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
               (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) m' := by
    rw [ite_eq_right hcapNe]
    have hT0 : (((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
        (lkEnvSlots ctx.es ctx.slots ⋆
         region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
           (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆ (Pstatic ⋆ Eq mRem)) m' := by
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by simpa only [sep_assoc] using hM'Static)
      subst h1; exact sep_iff.mpr ⟨post.mHz', m2, hu, hd, hHzNew, h2⟩
    have e : (((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
        (lkEnvSlots ctx.es ctx.slots ⋆
         region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
           (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆ (Pstatic ⋆ Eq mRem)) =
      ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) := by dsimp only [Pstatic, F_new]; ac_rfl
    exact e ▸ hT0
  refine ⟨?_, ⟨post.regs', post.live', post.rm', post.addrs'.erase ctx.es, ctx.errBuf, ctx.pad,
    ctx.es, ctx.cap, ctx.len, ctx.tomb, ctx.ver, ctx.upGen, ctx.qi, ctx.tl, ctx.slots,
    ctx.entAlloc, F_new, post.hnd'.erase ctx.es, hDomNew, post.hNewWf, ctx.hne, ctx.hqi,
    ctx.htl, ctx.hsl, ctx.hc0, ctx.hcne, ctx.hcnt, ctx.hpwf, ?_, ?_, ctx.hun0, ?_, ?_, ?_, ?_,
    ?_, hFullMem'⟩⟩
  · refine ⟨ctx.es, ctx.cap, ctx.len, ctx.tomb, ctx.ver, ctx.upGen, ctx.qi, ctx.tl, ctx.slots,
      (MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
      region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
        (ctx.entAlloc - ctx.cap.toNat * 32) ⋆ F_new,
      ctx.hsl, ?_, ctx.hRefSlotsUnif.1, ctx.hRefSlotsUnif.2⟩
    rw [ite_eq_right hcapNe] at hFullMem' ⊢
    have e : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) =
      (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
        lkEnvSlots ctx.es ctx.slots ⋆
        ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
          lkHeapObjsMem post.H_new (post.addrs'.erase ctx.es)) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
         region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
           (ctx.entAlloc - ctx.cap.toNat * 32) ⋆ F_new)) := by ac_rfl
    exact e ▸ hFullMem'
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := ctx.hRefSlotsUnif.1 ent hent hst
    exact ⟨nm, ci, liveNameIn_mono post.hRefToNew.1 hnm, hh,
      liveCInfoIn_mono post.hRefToNew.1 hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := ctx.hRefSlotsUnif.2 nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono post.hRefToNew.1 hnm, hh,
      liveCInfoIn_mono post.hRefToNew.1 hci⟩
  · exact post.hNiFromHz' (fun _ h _ hj => mem_in_ops_p h hj)
      ⟨lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
        Eq mRem, by
        dsimp only [Pstatic] at hM'Static
        have e : ((Eq post.mHz' ⋆ (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn
            addrs.isPropFn addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
            lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen)) ⋆ Eq mRem) =
          ((Eq post.mHz' ⋆ lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad) ⋆
            (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen ⋆ Eq mRem)) := by ac_rfl
        exact e ▸ hM'Static⟩
  · exact post.hNiFromHz' (fun _ h _ hj => mem_in_envFull_p h hj)
      ⟨lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ Eq mRem, by
        dsimp only [Pstatic] at hM'Static
        have e : ((Eq post.mHz' ⋆ (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn
            addrs.isPropFn addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
            lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen)) ⋆ Eq mRem) =
          ((Eq post.mHz' ⋆ lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl
            ctx.ver 0#64 ctx.upGen) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ Eq mRem)) := by ac_rfl
        exact e ▸ hM'Static⟩
  · intro hdc'; exact ⟨post.dsCap', (post.hdelPos' hdc').2.1⟩
  · intro _; right; exact ⟨hLvEs', fun hdc' heq => post.hDsNotInAddrs' hdc' (heq ▸ hEsInAddrs')⟩
  · refine fun _ => ⟨ctx.hs0Lt, post.hNewNoMpz, post.hRmDcLt',
      fun hdc' hmem => post.hDsNotInAddrs' hdc' (List.mem_of_mem_erase hmem), fun p => ?_⟩
    rw [post.hlive' p]
    simp only [hcapNe, hLvEs', true_and, ne_eq, not_false_eq_true]
    rw [mem_erase_of_nodup_d post.hnd']
    constructor
    · rintro (hInA | hDs)
      · by_cases hpe : p = ctx.es
        · exact Or.inr (Or.inr hpe)
        · exact Or.inl ⟨hpe, hInA⟩
      · exact Or.inr (Or.inl hDs)
    · rintro (⟨_, hInA⟩ | hDs | rfl)
      · exact Or.inl hInA
      · exact Or.inr hDs
      · exact Or.inl hEsInAddrs'

/-- Post-state reconstruction when `cap = 0#64 ∨ IntervalNotInLive live es entAlloc`. -/
private theorem dropTemp_post_notInLive {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {H_heap H_heap' : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
    {o_root : LkHeapObj} {m m' : Mem 64}
    (ctx : DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
      o_root m)
    (post : DropPostCommon (H_heap' := H_heap') (m' := m') ctx)
    (hRev : LkHeapLeCap H_heap' H_heap)
    (hNotInLive : ¬ (ctx.cap ≠ 0#64 ∧ ctx.live ctx.es = some ctx.entAlloc)) :
    EnvSlotsIn H_ref envPtr lkenv m' ∧
    UnivEnvAt rt addrs opsPtr envPtr lkenv true post.H_new m' := by
  have hEsNi : ctx.cap ≠ 0#64 → IntervalNotInLive ctx.live ctx.es ctx.entAlloc := fun hcn =>
    (ctx.hentNi hcn).resolve_right (fun ⟨hlv, _⟩ => hNotInLive ⟨hcn, hlv⟩)
  let Pstatic := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
    (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
     (if ctx.cap = 0#64 then emp
      else lkEnvSlots ctx.es ctx.slots ⋆
           region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
             (ctx.entAlloc - ctx.cap.toNat * 32)))
  have hStaticInRest : (Pstatic ⋆ (lkHeapObjsMem H ctx.addrsH ⋆ ctx.F)) ctx.mRestE := by
    have e : (lkHeapObjsMem H ctx.addrsH ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (if ctx.cap = 0#64 then emp
          else lkEnvSlots ctx.es ctx.slots ⋆
               region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                 (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ ctx.F) =
      (Pstatic ⋆ (lkHeapObjsMem H ctx.addrsH ⋆ ctx.F)) := by dsimp only [Pstatic]; ac_rfl
    exact e ▸ ctx.hRestE0
  obtain ⟨mRem, _, hStaticM'⟩ := dropTemp_subInPF2 ctx.huMPF
    ctx.huMH ctx.huMHE ctx.hRestENotMH ctx.hPF2 ctx.hD_O0 ctx.hdelPosZ ctx.hwfZ ctx.hZNoMpz
    hStaticInRest fun mSub hSub k hk => by
      obtain ⟨mO, mES, hu, _, hO, hES⟩ := sep_iff.mp hSub
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
      rcases hk with hkO | hkES
      · exact ops_dom_notInLive ctx.hopsNi mO hO k hkO
      · obtain ⟨mE, mS, hu2, _, hE, hS⟩ := sep_iff.mp hES
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkES
        rcases hkES with hkE | hkS
        · exact envFull_dom_notInLive ctx.henvNi mE hE k hkE
        · by_cases hcz : ctx.cap = 0#64
          · rw [ite_eq_left hcz] at hS
            have hno : k ∉ mS := by rw [hasFixedDom_emp mS hS k]; exact id
            exact False.elim (hno hkS)
          · rw [ite_eq_right hcz] at hS
            exact envSlots_dom_notInLive ctx.hsl (ctx.hcne hcz).2.2.2.1 (hEsNi hcz) mS hS k hkS
  have hM'Static := hStaticM' post.mHz' m' post.hHzPF2'
  have hDomNew : ∀ p, (∃ oN, post.H_new p = some oN) ↔ p ∈ post.addrs' := by
    intro p; rw [← post.hDomOrig' p]
    constructor
    · rintro ⟨oN, hoN⟩; rw [post.hNewDef] at hoN
      cases hoH : H p with
      | none => rw [hoH] at hoN; cases hoN
      | some _ =>
        rw [hoH] at hoN; cases hx' : H_heap' p with
        | none => rw [hx'] at hoN; cases hoN
        | some oz' => exact ⟨oz', rfl⟩
    · rintro ⟨oz', hx'⟩
      obtain ⟨o0, ho0, _, _, _, _, _⟩ := hRev p oz' hx'
      obtain ⟨oH, hoH⟩ := ((ctx.hDomBij p).mp ⟨o0, ho0⟩).resolve_right
        (fun ⟨hcn, hlv, _⟩ => hNotInLive ⟨hcn, hlv⟩)
      exact ⟨{ oH with hdr := oz'.hdr }, by rw [post.hNewDef, hoH, hx']⟩
  have hHzNew : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
      lkHeapObjsMem post.H_new post.addrs') ⋆
      (if post.rm'.delCap = 0 then emp
       else array64 post.rm'.delStack post.dsRest' ⋆
            region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
              (post.dsCap' - post.rm'.delCap * 8))) post.mHz' := by
    obtain ⟨mPre, mObs, huO, hdO, hPre, hObs⟩ := sep_iff.mp post.hmHz'
    have hObsNew : lkHeapObjsMem post.H_new post.addrs' mObs := by
      refine lkHeapObjsMem_map_obj (fun p _ op hop => ?_) hObs
      have hInH : ∃ oH, H p = some oH := by
        unfold pinMap at hop; cases hx' : H_heap' p with
        | none => rw [hx'] at hop; cases hop
        | some oz' =>
          obtain ⟨o0, ho0, _, _, _, _, _⟩ := hRev p oz' hx'
          exact ((ctx.hDomBij p).mp ⟨o0, ho0⟩).resolve_right
            (fun ⟨hcn, hlv, _⟩ => hNotInLive ⟨hcn, hlv⟩)
      exact post.hNewObjMap p op hop hInH
    have hComb : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆
        lkHeapObjsMem post.H_new post.addrs') post.mHz' :=
      sep_iff.mpr ⟨mPre, mObs, huO, hdO, hPre, hObsNew⟩
    have e : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆
        lkHeapObjsMem post.H_new post.addrs') =
      ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new post.addrs') ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) := by ac_rfl
    exact e ▸ hComb
  let F_new := (if post.rm'.delCap = 0 then emp
    else array64 post.rm'.delStack post.dsRest' ⋆
         region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
           (post.dsCap' - post.rm'.delCap * 8)) ⋆ Eq mRem
  have hFullMem' : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
      lkHeapObjsMem post.H_new post.addrs') ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
      (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
       (if ctx.cap = 0#64 then emp
        else lkEnvSlots ctx.es ctx.slots ⋆
             region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
               (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) m' := by
    have hT0 : (((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new post.addrs') ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆ (Pstatic ⋆ Eq mRem)) m' := by
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by simpa only [sep_assoc] using hM'Static)
      subst h1; exact sep_iff.mpr ⟨post.mHz', m2, hu, hd, hHzNew, h2⟩
    have e : (((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new post.addrs') ⋆
        (if post.rm'.delCap = 0 then emp
         else array64 post.rm'.delStack post.dsRest' ⋆
              region (post.rm'.delStack + BitVec.ofNat 64 (post.rm'.delCap * 8))
                (post.dsCap' - post.rm'.delCap * 8))) ⋆ (Pstatic ⋆ Eq mRem)) =
      ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new post.addrs') ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (if ctx.cap = 0#64 then emp
          else lkEnvSlots ctx.es ctx.slots ⋆
               region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                 (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) := by
      dsimp only [Pstatic, F_new]; ac_rfl
    exact e ▸ hT0
  have hEsNi' : ctx.cap ≠ 0#64 → IntervalNotInLive post.live' ctx.es ctx.entAlloc := by
    intro hcn
    refine post.hNiFromHz' (fun _ h _ hj => mem_in_lkEnvSlots_reg_p
      (ctx.hsl.symm ▸ (ctx.hcne hcn).2.2.2.1) (ctx.hsl.symm ▸ h) hj)
      ⟨lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
        Eq mRem, ?_⟩
    dsimp only [Pstatic] at hM'Static; rw [ite_eq_right hcn] at hM'Static
    have e : ((Eq post.mHz' ⋆ (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn
        addrs.isPropFn addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         (lkEnvSlots ctx.es ctx.slots ⋆
          region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
            (ctx.entAlloc - ctx.cap.toNat * 32))))) ⋆ Eq mRem) =
      ((Eq post.mHz' ⋆ (lkEnvSlots ctx.es ctx.slots ⋆
        region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
          (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
         lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
         Eq mRem)) := by ac_rfl
    exact e ▸ hM'Static
  refine ⟨?_, ⟨post.regs', post.live', post.rm', post.addrs', ctx.errBuf, ctx.pad, ctx.es,
    ctx.cap, ctx.len, ctx.tomb, ctx.ver, ctx.upGen, ctx.qi, ctx.tl, ctx.slots, ctx.entAlloc,
    F_new, post.hnd', hDomNew, post.hNewWf, ctx.hne, ctx.hqi, ctx.htl, ctx.hsl, ctx.hc0, ctx.hcne,
    ctx.hcnt, ctx.hpwf, ?_, ?_, ctx.hun0, ?_, ?_, ?_, fun hcn => Or.inl (hEsNi' hcn), ?_,
    hFullMem'⟩⟩
  · refine ⟨ctx.es, ctx.cap, ctx.len, ctx.tomb, ctx.ver, ctx.upGen, ctx.qi, ctx.tl, ctx.slots,
      (MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
        lkHeapObjsMem post.H_new post.addrs') ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
      (if ctx.cap = 0#64 then emp
       else region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
         (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆ F_new,
      ctx.hsl, ?_, ctx.hRefSlotsUnif.1, ctx.hRefSlotsUnif.2⟩
    by_cases hc : ctx.cap = 0#64
    · simp only [hc, ↓reduceIte, sep_emp] at hFullMem' ⊢
      have e : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
          lkHeapObjsMem post.H_new post.addrs') ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
          lkEnvFullMem envPtr ctx.es 0#64 ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
          F_new) =
        (lkEnvFullMem envPtr ctx.es 0#64 ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
          ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
            lkHeapObjsMem post.H_new post.addrs') ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆ F_new)) := by ac_rfl
      exact e ▸ hFullMem'
    · simp only [hc, ↓reduceIte] at hFullMem' ⊢
      have e : ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
          lkHeapObjsMem post.H_new post.addrs') ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
          (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
            ctx.upGen ⋆
           (lkEnvSlots ctx.es ctx.slots ⋆
            region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
              (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ F_new) =
        (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
          lkEnvSlots ctx.es ctx.slots ⋆
          ((MultiHeapInv rt post.regs' post.live' ⋆ lkRtMetaMem rt post.rm' ⋆
            lkHeapObjsMem post.H_new post.addrs') ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
           region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
             (ctx.entAlloc - ctx.cap.toNat * 32) ⋆ F_new)) := by ac_rfl
      exact e ▸ hFullMem'
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := ctx.hRefSlotsUnif.1 ent hent hst
    exact ⟨nm, ci, liveNameIn_mono post.hRefToNew.1 hnm, hh,
      liveCInfoIn_mono post.hRefToNew.1 hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := ctx.hRefSlotsUnif.2 nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono post.hRefToNew.1 hnm, hh,
      liveCInfoIn_mono post.hRefToNew.1 hci⟩
  · exact post.hNiFromHz' (fun _ h _ hj => mem_in_ops_p h hj)
      ⟨(lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64 ctx.upGen ⋆
        (if ctx.cap = 0#64 then emp
         else lkEnvSlots ctx.es ctx.slots ⋆
              region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ Eq mRem, by
        dsimp only [Pstatic] at hM'Static
        have e : ((Eq post.mHz' ⋆ (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn
            addrs.isPropFn addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
            (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen ⋆
             (if ctx.cap = 0#64 then emp
              else lkEnvSlots ctx.es ctx.slots ⋆
                   region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                     (ctx.entAlloc - ctx.cap.toNat * 32))))) ⋆ Eq mRem) =
          ((Eq post.mHz' ⋆ lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad) ⋆
            ((lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen ⋆
             (if ctx.cap = 0#64 then emp
              else lkEnvSlots ctx.es ctx.slots ⋆
                   region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                     (ctx.entAlloc - ctx.cap.toNat * 32))) ⋆ Eq mRem)) := by ac_rfl
        exact e ▸ hM'Static⟩
  · exact post.hNiFromHz' (fun _ h _ hj => mem_in_envFull_p h hj)
      ⟨lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
        (if ctx.cap = 0#64 then emp
         else lkEnvSlots ctx.es ctx.slots ⋆
              region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆ Eq mRem, by
        dsimp only [Pstatic] at hM'Static
        have e : ((Eq post.mHz' ⋆ (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn
            addrs.isPropFn addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
            (lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl ctx.ver 0#64
              ctx.upGen ⋆
             (if ctx.cap = 0#64 then emp
              else lkEnvSlots ctx.es ctx.slots ⋆
                   region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                     (ctx.entAlloc - ctx.cap.toNat * 32))))) ⋆ Eq mRem) =
          ((Eq post.mHz' ⋆ lkEnvFullMem envPtr ctx.es ctx.cap ctx.len ctx.tomb ctx.qi ctx.tl
            ctx.ver 0#64 ctx.upGen) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ctx.errBuf ctx.pad ⋆
             (if ctx.cap = 0#64 then emp
              else lkEnvSlots ctx.es ctx.slots ⋆
                   region (ctx.es + BitVec.ofNat 64 (ctx.cap.toNat * 32))
                     (ctx.entAlloc - ctx.cap.toNat * 32)) ⋆ Eq mRem)) := by ac_rfl
        exact e ▸ hM'Static⟩
  · intro hdc'; exact ⟨post.dsCap', (post.hdelPos' hdc').2.1⟩
  · refine fun _ => ⟨ctx.hs0Lt, post.hNewNoMpz, post.hRmDcLt', post.hDsNotInAddrs', fun p => ?_⟩
    rw [post.hlive' p]
    have hNotEsLv' : ¬ (ctx.cap ≠ 0#64 ∧ post.live' ctx.es = some ctx.entAlloc ∧ p = ctx.es) := by
      rintro ⟨hcn, hlv, _⟩
      have h0lt : 0 < ctx.entAlloc := by
        have hcp : 0 < ctx.cap.toNat := by
          by_cases hz : ctx.cap.toNat = 0; · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
          · omega
        have := (ctx.hcne hcn).2.2.2.1; omega
      exact hEsNi' hcn 0 h0lt ctx.es ctx.entAlloc hlv 0 h0lt rfl
    simp [hNotEsLv']

public section

/-- Main temporary-DAG `lk_dec` transition lemma on `UnivEnvAt ... true`: drops `root` (handling
both shared/OOM-frozen `lkRcIsLastRef = false` and last-ref `lkRcIsLastRef = true` under
`LkTwoZoneInv` + `LkWorklistDrop` / `LkWorklistDropOomSafe`), preserving `UnivEnvAt ... true`,
`EnvSlotsIn H_ref`, and `LkHeapLeSticky H_ref H_new`! -/
theorem univEnvAt_drop_temp_step {rt root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H H_ref : LkHeapMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {o_root : LkHeapObj} {m : Mem 64} {Q : Post [i32]}
    (hRoot : H root = some o_root) (hRootD : D root)
    (hDInH : ∀ x, D x → ∃ o, H x = some o)
    (hDag : TempDagWf H D B parent)
    (hRefSub : LkHeapLeSticky H_ref H)
    (hRefDisj : ∀ x o, H_ref x = some o → ¬ D x)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv true H m)
    (hRefSlots : EnvSlotsIn H_ref envPtr lkenv m)
    (hDec : lkDecCoreSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, root, ()) m
      (fun r m' =>
        Q r m' ∧ ∃ H_new,
          LkHeapLeSticky H_ref H_new ∧
          EnvSlotsIn H_ref envPtr lkenv m' ∧
          UnivEnvAt rt addrs opsPtr envPtr lkenv true H_new m' ∧
          (∀ x o, H x = some o → ¬ D x → ¬ B x → H_new x = some o) ∧
          (∀ b o, B b → H b = some o →
            H_new b = some o ∨ H_new b = some { o with hdr := lkDecRc1 o.hdr }))
      (fun _ _ _ _ => False) := by
  by_cases hnl : lkRcIsLastRef o_root.hdr.rc = false
  · -- Non-last-ref case: compose `univEnvAt_dec_nonLastRef_step` + `lkDecCoreSpec_nonLastRef_step`!
    have hStep1 := univEnvAt_dec_nonLastRef_step hRoot hnl hEnv hDec
    obtain ⟨F0, hF0⟩ := univEnvAt_to_liveHeapInv hEnv
    have hStep2 := lkDecCoreSpec_nonLastRef_step hRoot hnl hF0 hStep1
    refine lkDecCoreSpec_mono _ _ _ _ _ _ hStep2
      fun r m' ⟨⟨hq, hLeDec, hEnv'⟩, _, _, _, mR, hmR, hmR'⟩ =>
        ⟨hq, H.decSharedAt root, hRefSub.trans hLeDec,
          envSlotsIn_preserve_hdr hRoot hEnv hRefSlots hmR hmR', hEnv',
          fun x ox hx hnd _ => by
            have hne : x ≠ root := fun he => hnd (he ▸ hRootD)
            unfold LkHeapMap.decSharedAt; rw [hRoot]; simp [LkHeapMap.insert, hne, hx],
          fun b ob hBb hb => by
            have hne : b ≠ root := fun he => hDag.disj root hRootD (he ▸ hBb)
            left; unfold LkHeapMap.decSharedAt; rw [hRoot]; simp [LkHeapMap.insert, hne, hb]⟩
  · -- Last-ref case (`lkRcIsLastRef o_root.hdr.rc = true`): `hDec` MUST enter `lkDecFullSpec`!
    have hlrTrue : lkRcIsLastRef o_root.hdr.rc = true := by
      cases h : lkRcIsLastRef o_root.hdr.rc <;> simp_all
    have hinvH := univEnvAt_to_liveHeapInv hEnv
    have hwfRoot := lkLiveHeapInv_wf hinvH root o_root hRoot
    have hNotTriv : ¬ (root = 0#64 ∨ isTaggedScalar root = true) := fun h => by
      rcases h with h0 | hs
      · exact hwfRoot.1 h0
      · rw [hwfRoot.2] at hs; cases hs
    have hRootHdr : UpHdrAt m root o_root.hdr := by
      obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinvH hRoot
      dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj; exact ⟨_, hobj⟩
    have hPostFinish : ∀ {H_heap H_heap' H_persist F2 m'}
        (ctx : DropPreCtx rt root addrs opsPtr envPtr lkenv H H_ref D B parent H_heap H_persist F2
          o_root m),
        LkHeapLeCap H_heap' H_heap →
        (∀ x, ¬ D x → ¬ B x → pinMap m H_heap' x = pinMap m H_heap x) →
        (∀ b, B b → pinMap m H_heap' b = pinMap m H_heap b ∨
          pinMap m H_heap' b = ((pinMap m H_heap).decSharedAt b) b) →
        (LkTwoZoneInv rt (pinMap m H_heap') H_persist ⋆ Eq ctx.mF2) m' →
        (LkTwoZoneInv rt H_heap' H_persist ⋆ F2) m' ∧
        ∃ H_new,
          LkHeapLeSticky H_ref H_new ∧
          EnvSlotsIn H_ref envPtr lkenv m' ∧
          UnivEnvAt rt addrs opsPtr envPtr lkenv true H_new m' ∧
          (∀ x o, H x = some o → ¬ D x → ¬ B x → H_new x = some o) ∧
          (∀ b o, B b → H b = some o →
            H_new b = some o ∨ H_new b = some { o with hdr := lkDecRc1 o.hdr }) := by
      intro H_heap H_heap' H_persist F2 m' ctx hRev hOut hB hm'
      obtain ⟨post⟩ := build_dropPostCommon ctx hRefSub hRefDisj hRev hOut hB hm'
      by_cases hEsInLive : ctx.cap ≠ 0#64 ∧ ctx.live ctx.es = some ctx.entAlloc
      · obtain ⟨hSl', hEnv'⟩ :=
          dropTemp_post_inLive ctx post hDInH hDag hRev hOut hEsInLive.1 hEsInLive.2
        exact ⟨post.hOrigTZ, post.H_new, post.hRefToNew, hSl', hEnv', post.hNewOut, post.hNewB⟩
      · obtain ⟨hSl', hEnv'⟩ := dropTemp_post_notInLive ctx post hRev hEsInLive
        exact ⟨post.hOrigTZ, post.H_new, post.hRefToNew, hSl', hEnv', post.hNewOut, post.hNewB⟩
    rcases hDec with (hSpec | hUnc) | hNf
    · rcases hSpec with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨ctx⟩ := build_dropPreCtx hRoot hDag hEnv hRefSlots htz
      obtain ⟨eo0, heo0, hHdr0, _⟩ := ctx.hRootZ
      rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, _⟩ | ⟨eo, H_heap', maxStack, hhp, hlr, hdrop, hcap, hk⟩
      · exact False.elim (ctx.hPersNe root po hpo rfl)
      · rcases hcond with h0 | hsc | ⟨eo', hhp', hnl'⟩
        · exact False.elim (hNotTriv (Or.inl h0))
        · exact False.elim (hNotTriv (Or.inr hsc))
        · rw [heo0] at hhp'; injection hhp' with he; subst he
          rw [hHdr0, hlrTrue] at hnl'; cases hnl'
      · rw [heo0] at hhp; injection hhp with he; subst he
        have hRevOrig := (lkWorklistDrop_sticky_and_rev heo0 hlr hdrop).1
        have hdropPin := lkWorklistDrop_pinMap m hdrop
        have hPinRoot : pinMap m H_heap root = some (pinObj m root eo0) := by
          unfold pinMap; rw [heo0]; rfl
        obtain ⟨hOut, hB⟩ :=
          lkWorklistDrop_preserves_outside_D_B hPinRoot hRootD ctx.hDagPin hdropPin
        left; left
        refine ⟨pinMap m H_heap, H_persist, Eq ctx.mF2, ctx.hPinTZ, Or.inr (Or.inr
          ⟨pinObj m root eo0, pinMap m H_heap', maxStack, hPinRoot, hlr, hdropPin, hcap,
            fun m' hdc hm' => ?_⟩)⟩
        obtain ⟨hOrig, H_new, hRes⟩ := hPostFinish ctx hRevOrig hOut hB hm'
        exact ⟨hk m' hdc hOrig, H_new, hRes⟩
    · rcases hUnc with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨ctx⟩ := build_dropPreCtx hRoot hDag hEnv hRefSlots htz
      obtain ⟨eo0, heo0, hHdr0, _⟩ := ctx.hRootZ
      rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, _⟩ | ⟨eo, steps, PostH, hhp, hlr, hdrop, hk⟩
      · exact False.elim (ctx.hPersNe root po hpo rfl)
      · rcases hcond with h0 | hsc | ⟨eo', hhp', hnl'⟩
        · exact False.elim (hNotTriv (Or.inl h0))
        · exact False.elim (hNotTriv (Or.inr hsc))
        · rw [heo0] at hhp'; injection hhp' with he; subst he
          rw [hHdr0, hlrTrue] at hnl'; cases hnl'
      · rw [heo0] at hhp; injection hhp with he; subst he
        have hPinRoot : pinMap m H_heap root = some (pinObj m root eo0) := by
          unfold pinMap; rw [heo0]; rfl
        have hdropRev0 := lkWorklistDropOomSafe_sticky_and_rev heo0 hlr hdrop
        have hdropPin := lkWorklistDropOomSafe_pinMap m hdropRev0
        have hdropAll :=
          lkWorklistDropOomSafe_preserves_outside_D_B hPinRoot hRootD ctx.hDagPin hdropPin
        left; right
        refine ⟨pinMap m H_heap, H_persist, Eq ctx.mF2, ctx.hPinTZ, Or.inr (Or.inr
          ⟨pinObj m root eo0, steps, _, hPinRoot, hlr, hdropAll,
            fun Hp' m' ⟨⟨H_heap', ⟨hPostH', hRevOrig, _⟩, hEq⟩, hOut, hB⟩ hm' => ?_⟩)⟩
        subst hEq
        obtain ⟨hOrig, H_new, hRes⟩ := hPostFinish ctx hRevOrig hOut hB hm'
        exact ⟨hk H_heap' m' hPostH' hOrig, H_new, hRes⟩
    · dsimp only [lkDecNonFreeSpec] at hNf; rw [ite_eq_right hNotTriv] at hNf
      rcases hNf with ⟨hdr2, R2, hnl2, hm2, _⟩
      have hEq : hdr2 = o_root.hdr := upHdrAt_det ⟨R2, hm2⟩ hRootHdr
      rw [hEq, hlrTrue] at hnl2; cases hnl2

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 univEnvAt_drop_temp_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
