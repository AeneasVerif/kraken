/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Pure Multi-Region Separation-Logic & `multiLive` Library (`Growable/Proofs/MultiHeapLib.lean`)

Reusable spatial and logical helpers backing `C0MultiHeap` WP proofs (`<= std3`):
- `SameRegionsGeom.{refl, trans}`
- `regionsMem_focus`, `regionsMemExcl_set`, `regionsMem_append_singleton`
- `multiLive_append_empty`, `multiLive_eq_of_contains`, `multiLive_none_of_not_contains`,
  `multiLive_set_update`
- `allocHeapInv_live_contains`
- `mheapState_wf_set_active`, `mheapState_wf_set_region_live`
- `unpack_mheapInv{,2}`, `pack_mheapInv{,2}`
- `regionsRawMem` & `MultiHeapInv.destroy`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.FC

public section

theorem SameRegionsGeom.refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem SameRegionsGeom.trans {a b c : List RegionEntry}
    (hab : SameRegionsGeom a b) (hbc : SameRegionsGeom b c) : SameRegionsGeom a c :=
  ⟨hbc.1.trans hab.1, fun i hi hic =>
    have hib : i < b.length := by rw [hab.1]; exact hi
    let ⟨h1, b1, c1⟩ := hab.2 i hi hib
    let ⟨h2, b2, c2⟩ := hbc.2 i hib hic
    ⟨h2.trans h1, b2.trans b1, c2.trans c1⟩⟩

private theorem regionsMemExcl_of_ge (excl : Nat) :
    ∀ (base : Nat) (regs : List RegionEntry),
      excl < base → regionsMemExcl excl base regs = regionsMem regs
  | _, [], _ => rfl
  | base, _ :: rs, hlt => by
      dsimp only [regionsMemExcl, regionsMem]
      rw [ite_eq_right (show base ≠ excl by omega),
        regionsMemExcl_of_ge excl (base + 1) rs (by omega)]

private theorem regionsMem_focus_aux (excl : Nat) :
    ∀ (base : Nat) (regs : List RegionEntry) (_hge : base ≤ excl)
      (hlt : excl - base < regs.length),
      regionsMem regs =
        (AllocHeapInv (regs[excl - base]'hlt).h (regs[excl - base]'hlt).base
            (regs[excl - base]'hlt).cap (regs[excl - base]'hlt).live ⋆
          regionsMemExcl excl base regs)
  | _, [], _, hlt => by simp at hlt
  | base, r :: rs, hge, hlt => by
      by_cases heq : base = excl
      · subst heq
        dsimp only [regionsMem, regionsMemExcl]
        simp only [Nat.sub_self, List.getElem_cons_zero, ↓reduceIte,
          regionsMemExcl_of_ge base (base + 1) rs (by omega)]
        funext m; rw [emp_sep]
      · have hgt : base + 1 ≤ excl := by omega
        have hsub : excl - base = (excl - (base + 1)) + 1 := by omega
        have hlt' : excl - (base + 1) < rs.length := by simp at hlt; omega
        have ih := regionsMem_focus_aux excl (base + 1) rs hgt hlt'
        dsimp only [regionsMem, regionsMemExcl]
        rw [ite_eq_right heq, ih]
        simp only [hsub, List.getElem_cons_succ]
        sep_perm

theorem regionsMem_focus (regs : List RegionEntry) {i : Nat} (hi : i < regs.length) :
    regionsMem regs =
      (AllocHeapInv (regs[i]'hi).h (regs[i]'hi).base (regs[i]'hi).cap (regs[i]'hi).live ⋆
        regionsMemExcl i 0 regs) :=
  regionsMem_focus_aux i 0 regs (Nat.zero_le _) hi

private theorem regionsMemExcl_set_aux (excl : Nat) :
    ∀ (base : Nat) (regs : List RegionEntry) (_hge : base ≤ excl) (r' : RegionEntry),
      regionsMemExcl excl base (regs.set (excl - base) r') = regionsMemExcl excl base regs
  | _, [], _, _ => rfl
  | base, _ :: rs, hge, r' => by
      by_cases heq : base = excl
      · subst heq
        simp only [Nat.sub_self, List.set_cons_zero]
        dsimp only [regionsMemExcl]
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hsub : excl - base = (excl - (base + 1)) + 1 := by omega
        simp only [hsub, List.set_cons_succ]
        dsimp only [regionsMemExcl]
        rw [ite_eq_right heq,
          regionsMemExcl_set_aux excl (base + 1) rs (by omega) r']

theorem regionsMemExcl_set (regs : List RegionEntry) (i : Nat) (r' : RegionEntry) :
    regionsMemExcl i 0 (regs.set i r') = regionsMemExcl i 0 regs :=
  regionsMemExcl_set_aux i 0 regs (Nat.zero_le _) r'

theorem regionsMem_append_singleton (regs : List RegionEntry) (r : RegionEntry) :
    regionsMem (regs ++ [r]) = (regionsMem regs ⋆ AllocHeapInv r.h r.base r.cap r.live) := by
  induction regs with
  | nil =>
      dsimp only [List.nil_append, regionsMem]
      funext m; rw [sep_emp, emp_sep]
  | cons _ _ ih =>
      dsimp only [List.cons_append, regionsMem]
      rw [ih, sep_assoc]

theorem multiLive_append_empty (regs : List RegionEntry) (r : RegionEntry)
    (he : r.live = AllocMap.empty) :
    multiLive (regs ++ [r]) = multiLive regs := by
  funext p
  induction regs with
  | nil =>
      dsimp only [List.nil_append, multiLive]
      rw [he]; rfl
  | cons x _ ih =>
      dsimp only [List.cons_append, multiLive]
      cases x.live p <;> simp [ih]

private theorem disjointInterval_not_both {r1 r2 : RegionEntry} {p : BitVec 64}
    (hd : DisjointInterval r1.base r1.cap r2.base r2.cap)
    (h1 : r1.contains p) (h2 : r2.contains p) : False := by
  unfold DisjointInterval at hd
  unfold RegionEntry.contains at h1 h2
  omega

private theorem multiLive_none_of_all_none :
    ∀ (regs : List RegionEntry) (p : BitVec 64),
      (∀ r ∈ regs, r.live p = none) → multiLive regs p = none
  | [], _, _ => rfl
  | r :: rs, p, h => by
      dsimp only [multiLive]
      rw [h r List.mem_cons_self]
      exact multiLive_none_of_all_none rs p (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem multiLive_eq_of_unique :
    ∀ (regs : List RegionEntry) {i : Nat} (hi : i < regs.length) (p : BitVec 64),
      (∀ j (hj : j < regs.length), j ≠ i → (regs[j]'hj).live p = none) →
      multiLive regs p = (regs[i]'hi).live p
  | [], _, hi, _, _ => by simp at hi
  | r :: rs, 0, _, p, hoth => by
      dsimp only [multiLive, List.getElem_cons_zero]
      cases r.live p with
      | some _ => rfl
      | none =>
          apply multiLive_none_of_all_none rs p
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          exact hoth (k + 1) (Nat.succ_lt_succ hk) (by omega)
  | r :: rs, i + 1, hi, p, hoth => by
      have hr0 : r.live p = none := hoth 0 (Nat.zero_lt_succ _) (by omega)
      dsimp only [multiLive, List.getElem_cons_succ]
      rw [hr0]
      exact multiLive_eq_of_unique rs (Nat.lt_of_succ_lt_succ hi) p fun j hj hne =>
        hoth (j + 1) (Nat.succ_lt_succ hj) (by omega)

theorem multiLive_eq_of_contains {regs : List RegionEntry}
    (hdisj : RegionsDisjoint regs) (hwf : ∀ j (hj : j < regs.length), (regs[j]'hj).Wf)
    {i : Nat} (hi : i < regs.length) {p : BitVec 64} (hcon : (regs[i]'hi).contains p) :
    multiLive regs p = (regs[i]'hi).live p := by
  apply multiLive_eq_of_unique regs hi p
  intro j hj hne
  cases hlp : (regs[j]'hj).live p with
  | none => rfl
  | some c =>
      exfalso
      have hconj := (hwf j hj).2.2.2.2.2 p c hlp
      exact disjointInterval_not_both (hdisj j i hj hi hne) hconj hcon

theorem multiLive_none_of_not_contains {regs : List RegionEntry}
    (hwf : ∀ j (hj : j < regs.length), (regs[j]'hj).Wf) {p : BitVec 64}
    (hnot : ∀ r ∈ regs, ¬ r.contains p) :
    multiLive regs p = none := by
  apply multiLive_none_of_all_none
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  cases hlp : (regs[j]'hj).live p with
  | none => rfl
  | some c => exact absurd ((hwf j hj).2.2.2.2.2 p c hlp) (hnot _ hr)

theorem multiLive_set_update {regs : List RegionEntry}
    (hdisj : RegionsDisjoint regs) (hwf : ∀ j (hj : j < regs.length), (regs[j]'hj).Wf)
    {i : Nat} (hi : i < regs.length) {p : BitVec 64} (live' : AllocMap)
    (hcon' : ∀ q c, live' q = some c → (regs[i]'hi).contains q)
    (hagree : ∀ q, q ≠ p → live' q = (regs[i]'hi).live q)
    (hpcon : (regs[i]'hi).contains p) :
    let r' := { regs[i]'hi with live := live' }
    multiLive (regs.set i r') = fun q => if q = p then live' p else multiLive regs q := by
  dsimp only
  let r' := { regs[i]'hi with live := live' }
  have hlen_set : (regs.set i r').length = regs.length := List.length_set
  have hdisj' : RegionsDisjoint (regs.set i r') := by
    intro a b ha hb hne
    have ha0 : a < regs.length := hlen_set ▸ ha
    have hb0 : b < regs.length := hlen_set ▸ hb
    by_cases hai : a = i
    · subst hai
      simp only [List.getElem_set_self, List.getElem_set_ne hne, r']
      exact hdisj a b ha0 hb0 hne
    · by_cases hbi : b = i
      · subst hbi
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hne), r']
        exact hdisj a b ha0 hb0 hne
      · simp only [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
        exact hdisj a b ha0 hb0 hne
  have hwf' : ∀ j (hj : j < (regs.set i r').length), ((regs.set i r')[j]'hj).Wf := by
    intro j hj
    have hj0 : j < regs.length := hlen_set ▸ hj
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self]
      have hw := hwf j hj0
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hcon'⟩
    · simp only [List.getElem_set_ne (Ne.symm hji)]
      exact hwf j hj0
  funext q
  by_cases hqp : q = p
  · subst hqp
    have hi' : i < (regs.set i r').length := hlen_set.symm ▸ hi
    rw [ite_eq_left rfl, multiLive_eq_of_contains hdisj' hwf' hi' (by
      rw [List.getElem_set_self]; exact hpcon)]
    simp [r']
  · rw [ite_eq_right hqp]
    by_cases hqcon : ∃ k, ∃ hk : k < regs.length, (regs[k]'hk).contains q
    · obtain ⟨k, hk, hqk⟩ := hqcon
      have hk' : k < (regs.set i r').length := hlen_set.symm ▸ hk
      have hqk' : ((regs.set i r')[k]'hk').contains q := by
        by_cases hki : k = i
        · subst hki; rw [List.getElem_set_self]; exact hqk
        · rw [List.getElem_set_ne (Ne.symm hki)]; exact hqk
      rw [multiLive_eq_of_contains hdisj' hwf' hk' hqk',
        multiLive_eq_of_contains hdisj hwf hk hqk]
      by_cases hki : k = i
      · subst hki; simp only [List.getElem_set_self, r']; exact hagree q hqp
      · simp [List.getElem_set_ne (Ne.symm hki)]
    · have hqnone : ∀ k (hk : k < regs.length), ¬ (regs[k]'hk).contains q :=
        fun k hk hc => hqcon ⟨k, hk, hc⟩
      rw [multiLive_none_of_not_contains hwf' (fun r hr => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
            have hk0 : k < regs.length := hlen_set ▸ hk
            by_cases hki : k = i
            · subst hki; rw [List.getElem_set_self]; exact hqnone k hk0
            · rw [List.getElem_set_ne (Ne.symm hki)]; exact hqnone k hk0),
        multiLive_none_of_not_contains hwf (fun r hr => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
            exact hqnone k hk)]

theorem allocHeapInv_live_contains {h base : BitVec 64} {cap : Nat} {live : AllocMap}
    {m : Mem 64} (hm : AllocHeapInv h base cap live m) {p : BitVec 64} {c : Nat}
    (hl : live p = some c) :
    base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + cap := by
  rcases hm with ⟨st, hawf, hlive_eq, _⟩
  rw [← hlive_eq] at hl
  have hlay := hawf.1.1
  have hdb : base.toNat ≤ st.dataBase.toNat := by
    have h1 := layoutWf_dataBase_toNat hlay
    have h2 := layoutWf_hdrAddr_toNat hlay
    rw [h1, h2]; omega
  have hde : st.dataEnd.toNat ≤ base.toNat + cap := by
    have h1 := layoutWf_dataEnd_toNat hlay
    have h2 := layoutWf_dataBase_toNat hlay
    have h3 := layoutWf_hdrAddr_toNat hlay
    have hnp : st.numPages = calcNumPages base cap := hlay.2.2.2.2.2.2.2.1
    have hmin : initPad base + heapBytes + pageStride ≤ cap := hlay.2.2.2.1
    have hpad_eq : st.prefixPad = initPad base := by unfold HeapState.prefixPad; rw [hlay.1]
    have hnp_le : st.numPages * pageStride ≤ cap - initPad base - heapBytes := by
      rw [hnp]
      unfold calcNumPages
      have hmin1 : min ((cap - initPad base - heapBytes) / pageStride) maxPages ≤
          (cap - initPad base - heapBytes) / pageStride := Nat.min_le_left _ _
      have hmul := Nat.mul_le_mul_right pageStride hmin1
      exact Nat.le_trans hmul (Nat.div_mul_le_self _ _)
    rw [h1, h2, h3, hpad_eq]
    unfold pageStride heapBytes at hmin hnp_le
    unfold Spec.pageSize heapBytes metaBytes
    omega
  unfold HeapState.liveAt at hl
  by_cases hr : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat
  · omega
  · rw [ite_eq_right hr] at hl; nomatch hl

theorem mheapState_wf_set_active {st : MultiHeapState} (hwf : st.Wf)
    {act' : Nat} (hact : act' < st.regs.length) :
    ({ st with active := act' } : MultiHeapState).Wf := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, ?_, fun _ => hact,
    hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2⟩
  intro h0; exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hact))

theorem mheapState_wf_set_region_live {st : MultiHeapState} (hwf : st.Wf)
    {i : Nat} (hi : i < st.regs.length) (live' : AllocMap)
    (hcon' : ∀ p c, live' p = some c → (st.regs[i]'hi).contains p) :
    let r' := { st.regs[i]'hi with live := live' }
    ({ st with regs := st.regs.set i r' } : MultiHeapState).Wf ∧
    SameRegionsGeom st.regs (st.regs.set i r') := by
  dsimp only
  let r' := { st.regs[i]'hi with live := live' }
  have hlen : (st.regs.set i r').length = st.regs.length := List.length_set
  have hgeom : SameRegionsGeom st.regs (st.regs.set i r') := by
    refine ⟨hlen, fun j hj hj' => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [r']
    · simp [List.getElem_set_ne (Ne.symm hji)]
  refine ⟨⟨by rw [hlen]; exact hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
    by rw [hlen]; exact hwf.2.2.2.2.1, by rw [hlen]; exact hwf.2.2.2.2.2.1, ?_, ?_⟩, hgeom⟩
  · intro a b ha hb hne
    have ha0 : a < st.regs.length := hlen ▸ ha
    have hb0 : b < st.regs.length := hlen ▸ hb
    have ha_g := hgeom.2 a ha0 ha
    have hb_g := hgeom.2 b hb0 hb
    rw [ha_g.2.1, ha_g.2.2, hb_g.2.1, hb_g.2.2]
    exact hwf.2.2.2.2.2.2.1 a b ha0 hb0 hne
  · intro j hj
    have hj0 : j < st.regs.length := hlen ▸ hj
    have horig := hwf.2.2.2.2.2.2.2 j hj0
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self]
      exact ⟨⟨horig.1.1, horig.1.2.1, horig.1.2.2.1, horig.1.2.2.2.1,
        horig.1.2.2.2.2.1, hcon'⟩, horig.2⟩
    · simp only [List.getElem_set_ne (Ne.symm hji)]
      exact horig

theorem unpack_mheapInv {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (MultiHeapInv mh regs live ⋆ F) m) :
    ∃ st : MultiHeapState, st.Wf ∧ st.regs = regs ∧ multiLive regs = live ∧
      (mheapMem mh st ⋆ F) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨st, hwf, hregs, hlive, hm1⟩, hm2⟩
  exact ⟨st, hwf, hregs, hlive, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩⟩

theorem pack_mheapInv {mh : BitVec 64} {st : MultiHeapState} {regs : List RegionEntry}
    {live : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hregs : st.regs = regs) (hlive : multiLive regs = live)
    (hm : (mheapMem mh st ⋆ F) m) :
    (MultiHeapInv mh regs live ⋆ F) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨st, hwf, hregs, hlive, hm1⟩, hm2⟩

theorem unpack_mheapInv2 {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {A R : Mem 64 → Prop} {m : Mem 64} (hm : (MultiHeapInv mh regs live ⋆ A ⋆ R) m) :
    ∃ st : MultiHeapState, st.Wf ∧ st.regs = regs ∧ multiLive regs = live ∧
      (mheapMem mh st ⋆ A ⋆ R) m := by
  have hm' : (MultiHeapInv mh regs live ⋆ (A ⋆ R)) m := by rwa [sep_assoc] at hm
  obtain ⟨st, hwf, hregs, hlive, hm1⟩ := unpack_mheapInv hm'
  exact ⟨st, hwf, hregs, hlive, by rwa [← sep_assoc] at hm1⟩

theorem pack_mheapInv2 {mh : BitVec 64} {st : MultiHeapState} {regs : List RegionEntry}
    {live : AllocMap} {A R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hregs : st.regs = regs) (hlive : multiLive regs = live)
    (hm : (mheapMem mh st ⋆ A ⋆ R) m) :
    (MultiHeapInv mh regs live ⋆ A ⋆ R) m := by
  have hm' : (mheapMem mh st ⋆ (A ⋆ R)) m := by rwa [sep_assoc] at hm
  have hm1 := pack_mheapInv hwf hregs hlive hm'
  rwa [← sep_assoc] at hm1

theorem bv64_mul8_div8_of_lt {x : BitVec 64} (hx : x.toNat < 64) :
    (x * 8#64).toNat / 8 = x.toNat := by
  have hmul : (x * 8#64).toNat = 8 * x.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hmul]; omega

theorem bv64_add_cap_toNat {b : BitVec 64} {cap : Nat} (hfit : b.toNat + cap < 2 ^ 64) :
    (b + BitVec.ofNat 64 cap).toNat = b.toNat + cap := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt hfit]

theorem bv64_add1_of_lt64 (i : BitVec 64) (hi : i.toNat < 64) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

theorem list_set_getD_lt {xs : List (BitVec 64)} {k : Nat} (_hk : k < xs.length)
    (v : BitVec 64) (j : Nat) (hj : j < k) :
    (xs.set k v).getD j 0#64 = xs.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]

theorem allocMap_erase_insert_comm {live : AllocMap} {p p2 : BitVec 64} {newCap : Nat}
    (hne : p2 ≠ p) :
    AllocMap.erase (AllocMap.insert live p2 newCap) p =
      AllocMap.insert (AllocMap.erase live p) p2 newCap := by
  funext q
  by_cases hqp : q = p
  · subst hqp
    rw [AllocMap.erase_self, AllocMap.insert_ne _ (Ne.symm hne), AllocMap.erase_self]
  · by_cases hqp2 : q = p2
    · subst hqp2
      rw [AllocMap.erase_ne _ hne, AllocMap.insert_self, AllocMap.insert_self]
    · rw [AllocMap.erase_ne _ hqp, AllocMap.insert_ne _ hqp2, AllocMap.insert_ne _ hqp2,
        AllocMap.erase_ne _ hqp]

/-- Raw uninitialized byte footprints of all regions in `regs`. -/
@[expose] def regionsRawMem : List RegionEntry → Mem 64 → Prop
  | [] => emp
  | r :: rs => region r.base r.cap ⋆ regionsRawMem rs

/-- Pure-Lean multi-region teardown: when every region is empty, collapses `MultiHeapInv` back to
raw `mheapSlot mh ⋆ regionsRawMem regs`! -/
theorem MultiHeapInv.destroy {mh : BitVec 64} {regs : List RegionEntry} {m : Mem 64}
    (hempty : ∀ r ∈ regs, r.live = AllocMap.empty)
    (hm : MultiHeapInv mh regs AllocMap.empty m) :
    (mheapSlot mh ⋆ regionsRawMem regs) m := by
  rcases hm with ⟨st, hwf, rfl, _, hmem⟩
  have hraw : ∀ (rs : List RegionEntry) (m' : Mem 64),
      (∀ r ∈ rs, r.live = AllocMap.empty) → regionsMem rs m' → regionsRawMem rs m' := by
    intro rs
    induction rs with
    | nil => intro _ _ h; exact h
    | cons r rs ih =>
        intro m' he hrm
        have hr0 : r.live = AllocMap.empty := he r List.mem_cons_self
        have hrs : ∀ x ∈ rs, x.live = AllocMap.empty := fun x hx =>
          he x (List.mem_cons_of_mem _ hx)
        dsimp only [regionsMem] at hrm
        rw [hr0] at hrm
        exact sep_mono2 (fun _ => AllocHeapInv.destroy) (fun _ => ih _ hrs) m' hrm
  unfold mheapMem at hmem
  exact sep_mono2
    (fun _ hx => ⟨_, _, st.heaps, st.bases, st.ends, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hx⟩)
    (fun _ hx => hraw st.regs _ hempty hx) m hmem

theorem allocHeapInv_live_contains_sep {h base : BitVec 64} {cap : Nat} {live : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AllocHeapInv h base cap live ⋆ R) m)
    {p : BitVec 64} {c : Nat} (hl : live p = some c) :
    base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + cap := by
  rcases sep_iff.mp hm with ⟨m1, _, _, _, hm1, _⟩
  exact allocHeapInv_live_contains hm1 hl

theorem mheap_heaps_get {st : MultiHeapState} (hwf : st.Wf) {idx : BitVec 64}
    (hi : idx.toNat < st.regs.length) :
    have himul : (idx * 8#64).toNat / 8 = idx.toNat :=
      bv64_mul8_div8_of_lt (by have h1 := hwf.1; unfold mheapMaxRegions at h1; omega)
    have hhlen : idx.toNat < st.heaps.length := by
      have h1 := hwf.1; have h2 := hwf.2.1; unfold mheapMaxRegions at h1 h2; omega
    st.heaps[(idx * 8#64).toNat / 8]'(by rw [himul]; exact hhlen) =
      (st.regs[idx.toNat]'hi).h := by
  intro himul hhlen
  simp only [himul]
  rw [← (hwf.2.2.2.2.2.2.2 idx.toNat hi).2.1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hhlen]
  rfl

theorem mheap_bases_ends_get {st : MultiHeapState} (hwf : st.Wf) {idx : BitVec 64}
    (hi : idx.toNat < st.regs.length) :
    ∃ (hb : (idx * 8#64).toNat / 8 < st.bases.length)
      (he : (idx * 8#64).toNat / 8 < st.ends.length),
      st.bases[(idx * 8#64).toNat / 8]'hb = (st.regs[idx.toNat]'hi).base ∧
      st.ends[(idx * 8#64).toNat / 8]'he = st.ends.getD idx.toNat 0#64 ∧
      (st.ends.getD idx.toNat 0#64).toNat =
        (st.regs[idx.toNat]'hi).base.toNat + (st.regs[idx.toNat]'hi).cap := by
  have himul : (idx * 8#64).toNat / 8 = idx.toNat :=
    bv64_mul8_div8_of_lt (by have h1 := hwf.1; unfold mheapMaxRegions at h1; omega)
  have hblen : idx.toNat < st.bases.length := by
    have h1 := hwf.1; have h2 := hwf.2.2.1; unfold mheapMaxRegions at h1 h2; omega
  have helen : idx.toNat < st.ends.length := by
    have h1 := hwf.1; have h2 := hwf.2.2.2.1; unfold mheapMaxRegions at h1 h2; omega
  have hri := hwf.2.2.2.2.2.2.2 idx.toNat hi
  refine ⟨by rw [himul]; exact hblen, by rw [himul]; exact helen, ?_, ?_,
    by rw [hri.2.2.2]; exact bv64_add_cap_toNat hri.1.2.2.2.1⟩
  · simp only [himul]
    rw [← hri.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblen]; rfl
  · simp only [himul]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem helen]; rfl

theorem mheap_erase_region_live {st : MultiHeapState} (hwf : st.Wf)
    {i : Nat} (hi : i < st.regs.length) {p : BitVec 64}
    (hcon : (st.regs[i]'hi).contains p) :
    let r' := { st.regs[i]'hi with live := AllocMap.erase (st.regs[i]'hi).live p }
    let st' := { st with regs := st.regs.set i r' }
    st'.Wf ∧ SameRegionsGeom st.regs st'.regs ∧
      multiLive st'.regs = AllocMap.erase (multiLive st.regs) p := by
  dsimp only
  have hri := hwf.2.2.2.2.2.2.2 i hi
  have hcon' : ∀ q c, (AllocMap.erase (st.regs[i]'hi).live p) q = some c →
      (st.regs[i]'hi).contains q := fun q c hqc => by
    by_cases hqp : q = p
    · subst hqp; simp at hqc
    · rw [AllocMap.erase_ne _ hqp] at hqc; exact hri.1.2.2.2.2.2 q c hqc
  have ⟨hwf', hgeom⟩ := mheapState_wf_set_region_live hwf hi _ hcon'
  have hu := multiLive_set_update hwf.2.2.2.2.2.2.1
    (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi _ hcon'
    (fun q hqp => AllocMap.erase_ne _ hqp) hcon
  rw [AllocMap.erase_self] at hu
  exact ⟨hwf', hgeom, hu⟩

theorem pack_mheapInv_set_live {mh : BitVec 64} {st : MultiHeapState}
    {i act' : Nat} (hi : i < st.regs.length) {live' liveOut : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf' : MultiHeapState.Wf
      { st with active := act', regs := st.regs.set i { st.regs[i]'hi with live := live' } })
    (hml' : multiLive (st.regs.set i { st.regs[i]'hi with live := live' }) = liveOut)
    (hm : (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
      cell64 (mh + 8#64) (BitVec.ofNat 64 act') ⋆
      array64 (mh + 16#64) st.heaps ⋆ array64 (mh + 528#64) st.bases ⋆
      array64 (mh + 1040#64) st.ends ⋆
      AllocHeapInv (st.regs[i]'hi).h (st.regs[i]'hi).base (st.regs[i]'hi).cap live' ⋆
      regionsMemExcl i 0 st.regs ⋆ F) m) :
    (MultiHeapInv mh (st.regs.set i { st.regs[i]'hi with live := live' }) liveOut ⋆ F) m := by
  refine pack_mheapInv hwf' rfl hml' ?_
  unfold mheapMem
  have hi' : i < (st.regs.set i { st.regs[i]'hi with live := live' }).length := by simp [hi]
  rw [regionsMem_focus _ hi']
  dsimp only
  rw [List.length_set, List.getElem_set_self, regionsMemExcl_set]
  fperm hm

/-- Small-allocation non-OOM lemma (`sz ≤ 2048`) when `live = AllocMap.empty`. -/
theorem not_mayOom_small_empty {h poolBase : BitVec 64} {poolCap sz : Nat}
    (hsz : sz ≤ 2048) : ¬MayOom h poolBase poolCap AllocMap.empty sz := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_left hsz] at hcond
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp1 : 1 ≤ st.numPages := hlay.2.2.2.2.2.2.2.2.1
  obtain ⟨j, _, hj_lt, hj_ne, _⟩ := (hwf.2.2.1 0 (by omega)).elim False.elim id
  have hst_le : (st.pages.getD j default).state.toNat ≤ 3 := (hbm.1 j hj_lt).1
  have hcases : (st.pages.getD j default).state = pageInterior ∨
      (st.pages.getD j default).state = pageFree ∨
      (st.pages.getD j default).state = pageLarge ∨
      (st.pages.getD j default).state = pageSlab := by
    unfold pageInterior pageFree pageLarge pageSlab
    rcases (by omega : (st.pages.getD j default).state.toNat = 0 ∨
        (st.pages.getD j default).state.toNat = 1 ∨
        (st.pages.getD j default).state.toNat = 2 ∨
        (st.pages.getD j default).state.toNat = 3) with h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
  rcases hcases with hint | hfr | hlg | hsl
  · exact hj_ne hint
  · have hpos : 0 < 1 <<< (st.pages.getD j default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    have hge : 1 <<< (st.pages.getD j default).sc_or_ord.toNat ≤ freePagesCount st.pages := by
      have haux : ∀ (l : List C0PageMeta) (k : Nat), k < l.length →
          (l.getD k default).state = pageFree →
          1 <<< (l.getD k default).sc_or_ord.toNat ≤ freePagesCount l := by
        intro l; induction l with
        | nil => intro k hk; simp at hk
        | cons x l ih =>
          intro k hk hfk; unfold freePagesCount; simp only [List.map_cons, List.sum_cons]
          cases k with
          | zero => simp only [List.getD_cons_zero] at hfk ⊢; rw [ite_eq_left hfk]; omega
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.getD_cons_succ] at hfk ⊢
            have := ih k' hk hfk; unfold freePagesCount at this; omega
      exact haux st.pages j hj_lt hfr
    have := hwf.2.2.2.2; omega
  · have hpa := layoutWf_pageAddr_toNat hlay (by omega : j ≤ st.numPages)
    have hde := layoutWf_dataEnd_toNat hlay
    have hlive_j : st.liveAt (st.pageAddr j) =
        some ((st.pages.getD j default).run_pages.toNat * Spec.pageSize) := by
      unfold HeapState.liveAt
      rw [ite_eq_left (by rw [hpa, hde]; unfold Spec.pageSize; omega)]; dsimp only
      have hoff : (st.pageAddr j).toNat - st.dataBase.toNat = j * 4096 := by
        rw [hpa]; unfold Spec.pageSize; omega
      have hidx : ((st.pageAddr j).toNat - st.dataBase.toNat) >>> pageShift = j := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
      have hpo : ((st.pageAddr j).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
        rw [hoff]; unfold pageMask; rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx, hpo, List.getElem?_eq_getElem hj_lt, ← getD_eq_getElem_pm st.pages hj_lt]
      dsimp only; rw [ite_eq_left ⟨hlg, rfl⟩]
    rw [hlive_eq] at hlive_j; nomatch hlive_j
  · rcases (hbm.1 j hj_lt).2.2.2 hsl with ⟨hsc, _, ⟨s, hs_lt, hs_f⟩, _⟩
    have hlive_q : st.liveAt (st.pageAddr j +
        BitVec.ofNat 64 (s * slabStride (st.pages.getD j default).sc_or_ord.toNat)) =
        some (slabStride (st.pages.getD j default).sc_or_ord.toNat) := by
      rw [liveAt_at_slabSlot hlay (by omega) hsc hs_lt hsl rfl]
      unfold C0PageMeta.isSlotFree; rw [hs_f]; rfl
    rw [hlive_eq] at hlive_q; nomatch hlive_q

end

end LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
