/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.HashMap
public import LeanQbe.T.Std.Containers.Spec.HashMap
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proofs for `HashMap` (`Std/Containers/Proofs/HashMap.lean`)
FrameCalc WP proofs (`framecalc.check true`, `<= std3`) for all `8` hash-map functions and
`c0MapSegCert : SegCert allocSpecs c0_map_fns specs`. -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Containers.Proofs.HashMap

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Alloc.Src.Slab LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.HashMap LeanQbe.T.Std.Containers.Spec.HashMap

private theorem bv64_0 : (0#64 : BitVec 64) = 0 := rfl
private theorem bv64_1 : (1#64 : BitVec 64) = 1 := rfl
private theorem bv64_2 : (2#64 : BitVec 64) = 2 := rfl
private theorem mapEmpty_eq_0 : mapEmpty = 0 := rfl
private theorem mapOcc_eq_1 : mapOcc = 1 := rfl
private theorem mapTomb_eq_2 : mapTomb = 2 := rfl

/-- Extend a prefix probe-slot invariant from `[0, s)` to `[0, s + 1)`. -/
private theorem probeInv_succ {P : Nat → Prop} {s : Nat}
    (hno : ∀ t, t < s → P t) (hs : P s) : ∀ t, t < s + 1 → P t := fun t ht =>
  if h : t < s then hno t h else (by omega : t = s) ▸ hs

private abbrev putLoopInv (slots : List C0MapSlot) (cap : Nat) (key : BitVec 64)
    (p : Nat × Nat) : Prop :=
  p.1 ≤ cap ∧ p.2 ≤ p.1 ∧
  (∀ t, t < p.1 → (slots.getD (probeIdx cap key t) default).state ≠ mapEmpty ∧
    ¬ ((slots.getD (probeIdx cap key t) default).state = mapOcc ∧
       (slots.getD (probeIdx cap key t) default).key = key)) ∧
  (p.2 < p.1 → (slots.getD (probeIdx cap key p.2) default).state = mapTomb) ∧
  (∀ u, u < p.2 → (slots.getD (probeIdx cap key u) default).state ≠ mapTomb)

/-- Step `putLoopInv` past non-empty non-matching slot `s`. -/
private theorem putLoopInv_succ {slots : List C0MapSlot} {cap s st : Nat} {key : BitVec 64}
    (hs_lt : s < cap) (hst_le : st ≤ s)
    (hno : ∀ t, t < s → (slots.getD (probeIdx cap key t) default).state ≠ mapEmpty ∧
      ¬ ((slots.getD (probeIdx cap key t) default).state = mapOcc ∧
         (slots.getD (probeIdx cap key t) default).key = key))
    (htomb : st < s → (slots.getD (probeIdx cap key st) default).state = mapTomb)
    (hno_t : ∀ u, u < st → (slots.getD (probeIdx cap key u) default).state ≠ mapTomb)
    (hempty : (slots.getD (probeIdx cap key s) default).state ≠ mapEmpty)
    (hhit : ¬ ((slots.getD (probeIdx cap key s) default).state = mapOcc ∧
       (slots.getD (probeIdx cap key s) default).key = key)) :
    putLoopInv slots cap key
      (s + 1, nextTombStep s st (slots.getD (probeIdx cap key s) default).state) :=
  have ⟨hle, ht, hnt⟩ := nextTombStep_props hst_le htomb hno_t
  ⟨hs_lt, hle, probeInv_succ hno ⟨hempty, hhit⟩, ht, hnt⟩

public section

/-! ## 1. Function WP Proofs -/

/-- WP soundness proof for `c0_map_hash`. -/
theorem c0_map_hash_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_map_hash.as) (m : Mem 64) (Q : Post c0_map_hash.rs) (X : XPost),
    c0MapHashSpec xs m Q X → Func.wp Γ c0_map_hash.body xs m Q X := by
  dsimp [c0_map_hash]; rintro ⟨k, ⟨⟩⟩ m Q X hQ; dsimp only [c0MapHashSpec, mapHashVal] at hQ
  unfold Func.wp c0_map_hash_body; sym => fsteps

/-- WP soundness proof for `c0_map_insert_fresh`. -/
theorem c0_map_insert_fresh_wp (Γ : Env) (hHash : Γ.Has "c0_map_hash" c0MapHashSpec) :
    ∀ (xs : Tup Val c0_map_insert_fresh.as) (m : Mem 64)
      (Q : Post c0_map_insert_fresh.rs) (X : XPost),
    c0MapInsertFreshSpec xs m Q X → Func.wp Γ c0_map_insert_fresh.body xs m Q X := by
  dsimp [c0_map_insert_fresh]; rintro ⟨tbl, capBv, key, val, ⟨⟩⟩ m Q X
    ⟨cap, curLen, curUsed, slots, mdl, R, hcap_eq, hpow, hmin, hmax, hlt_used, hnone, hwf, hm, hQ⟩
  subst hcap_eq; have hpos : 0 < cap := by unfold mapMinCap at hmin; omega
  have hcap_264 : cap < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
  have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
  unfold Func.wp c0_map_insert_fresh_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, c0MapHashSpec]
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64]) (α := Nat)
        (fun s => (BitVec.ofNat 64 (probeIdx cap key s), BitVec.ofNat 64 s, ()))
        (fun s => cap - s)
        (fun s => s ≤ cap ∧
          ∀ t, t < s → (slots.getD (probeIdx cap key t) default).state ≠ mapEmpty)
        (fun J hJ => by
          sym => fsteps; ftactic =>
            rw [← bv64_probe_zero hpow hcap_264 key]
            exact hJ 0 ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero _)⟩) ?_
      intro J s ⟨hs_le, hno⟩ ih
      have hs_bv : (BitVec.ofNat 64 s).toNat = s := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hs_lt : s < cap
      · let idx := probeIdx cap key s
        have hidx_lt : idx < cap := probeIdx_lt hpos key s
        have hmul := bv64_mul24_ofNat_eq (k := idx) (by unfold mapMaxCap at hmax; omega)
        have hsplit : (bytes (tbl + BitVec.ofNat 64 idx * 24#64)
            (slots.getD idx default).toBytes ⋆ (mapSlotArray tbl (slots.take idx) ⋆
              mapSlotArray (tbl + BitVec.ofNat 64 (24 * idx + 24))
                (slots.drop (idx + 1)) ⋆ R)) m := by
          rw [mapSlotArray_split_idx tbl slots idx (by rw [hwf.1]; exact hidx_lt)] at hm
          unfold slotCell at hm; rw [hmul]; exact sep_cast hm (by ac_rfl)
        clear hm
        by_cases hempty : (slots.getD idx default).state = mapEmpty
        · sym =>
            fsteps
            all_goals ftactic => first
              | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
              | (exfalso; rw [mapEmpty_eq_0] at hempty
                 exact ‹(slots.getD idx default).state ≠ 0› hempty) | skip
            ftactic =>
              have hwf' := SlotsModelWf_insert_empty hwf hs_lt hnone hempty hno (v := val)
              refine hQ _ _ hwf' ?_
              rw [mapSlotArray_set_idx tbl slots _ idx (by rw [hwf.1]; exact hidx_lt)]
              unfold slotCell mapOcc; dsimp only at *; rw [← hmul]; framecalc
        · sym =>
            fsteps
            all_goals ftactic => first
              | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
              | (exfalso; rw [mapEmpty_eq_0] at hempty
                 exact hempty ‹(slots.getD idx default).state = 0›) | skip
            ftactic =>
              rw [bv64_probe_succ hpow hcap_264 key s, bv64_add1_ofNat_eq (by omega)]
              exact ih (s + 1) (by omega) ⟨by omega, probeInv_succ hno hempty⟩
      · rcases (by omega : s = cap) with rfl
        exact False.elim (probe_cannot_exhaust hwf.1 hwf.2.2.2.1 hlt_used hno)

private theorem c0_map_rehash_init_sp0 {h tbl p2 mPtr poolBase : BitVec 64}
    {len used cap bufCap poolCap bufCap2 : Nat}
    {slots : List C0MapSlot} {live : AllocMap} {R : Mem 64 → Prop} {ml : Mem 64}
    (hm : (region p2 bufCap2 ⋆ AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      (if tbl = 0#64 then emp else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R) ml) :
    (region (p2 + BitVec.ofNat 64 (24 * 0)) (bufCap2 - 24 * 0) ⋆
      mapSlotArray p2 (List.replicate 0 emptyMapSlot) ⋆
      AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      (if tbl = 0#64 then emp else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R) ml := by
  rw [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    List.replicate_zero, mapSlotArray]
  dsimp only [mapHdr, mapTail] at hm ⊢; framecalc

private theorem c0_map_rehash_tbl0_post {h tbl p2 mPtr poolBase : BitVec 64}
    {len used cap bufCap rcap2 bufCap2 poolCap : Nat}
    {slots : List C0MapSlot} {mdl : MapModel} {live : AllocMap}
    {R : Mem 64 → Prop} {mli : Mem 64}
    (htbl0 : tbl = 0#64) (hm0 : HashMap.MemWf tbl len used cap bufCap slots mdl)
    (hm_i : ((region (p2 + BitVec.ofNat 64 (24 * rcap2)) (bufCap2 - 24 * rcap2) ⋆
      mapSlotArray p2 (List.replicate rcap2 emptyMapSlot)) ⋆
      (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
        bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
        (if tbl = 0#64 then emp
         else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R)) mli) :
    SlotsModelWf (List.replicate rcap2 emptyMapSlot) len len rcap2 mdl ∧
    AllocMap.insert live p2 bufCap2 = mapReallocLive live tbl p2 bufCap2 ∧
    (∀ q, q ≠ tbl → q ≠ p2 → AllocMap.insert live p2 bufCap2 q = live q) ∧
    (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      mapSlotArray p2 (List.replicate rcap2 emptyMapSlot) ⋆
      mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆ R) mli := by
  unfold HashMap.MemWf at hm0; rw [ite_eq_left htbl0] at hm0
  rcases hm0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [htbl0, ↓reduceIte] at hm_i
  refine ⟨SlotsModelWf_replicate_empty, by unfold mapReallocLive; rw [ite_eq_left htbl0],
    fun q _ hqp => AllocMap.insert_ne live hqp bufCap2, ?_⟩
  dsimp only [mapHdr, mapTail] at hm_i ⊢; rw [List.length_replicate]; framecalc

private theorem c0_map_rehash_carve_pre {h tbl p2 mPtr poolBase : BitVec 64}
    {len used cap bufCap bufCap2 poolCap i : Nat}
    {slots : List C0MapSlot} {live : AllocMap} {R : Mem 64 → Prop} {mli : Mem 64}
    (hm_i : ((region (p2 + BitVec.ofNat 64 (24 * i)) (bufCap2 - 24 * i) ⋆
      mapSlotArray p2 (List.replicate i emptyMapSlot)) ⋆
      (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
        bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
        (if tbl = 0#64 then emp
         else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R)) mli) :
    (region (p2 + BitVec.ofNat 64 (24 * i)) (bufCap2 - 24 * i) ⋆
      (mapSlotArray p2 (List.replicate i emptyMapSlot) ⋆
        AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
        bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
        (if tbl = 0#64 then emp
         else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R)) mli := by
  dsimp only [mapHdr, mapTail] at hm_i ⊢; exact sep_cast hm_i (by ac_rfl)

private theorem c0_map_rehash_unfold_slot {tbl p2 : BitVec 64} {j : Nat}
    {slots nslots : List C0MapSlot} {R_tail : Mem 64 → Prop} {mlj : Mem 64}
    (hj_lt : j < slots.length) (hmul_j : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j))
    (hm_j : (mapSlotArray p2 nslots ⋆
      (mapSlotArray tbl slots ⋆ R_tail)) mlj) :
    (bytes (tbl + BitVec.ofNat 64 j * 24#64) (slots.getD j default).toBytes ⋆
      mapSlotArray p2 nslots ⋆
      (mapSlotArray tbl (slots.take j) ⋆
        mapSlotArray (tbl + BitVec.ofNat 64 (24 * j + 24)) (slots.drop (j + 1)) ⋆ R_tail)) mlj := by
  rw [mapSlotArray_split_idx tbl slots j hj_lt] at hm_j
  unfold slotCell at hm_j; rw [← hmul_j] at hm_j
  exact sep_cast hm_j (by ac_rfl)

private theorem c0_map_rehash_repack_slot {tbl p2 : BitVec 64} {j : Nat}
    {slots nslots' : List C0MapSlot} {R_tail : Mem 64 → Prop} {ml_c : Mem 64}
    (hj_lt : j < slots.length) (hmul_j : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j))
    (hm_c : (bytes (tbl + BitVec.ofNat 64 j * 24#64) (slots.getD j default).toBytes ⋆
      mapSlotArray p2 nslots' ⋆
      (mapSlotArray tbl (slots.take j) ⋆
        mapSlotArray (tbl + BitVec.ofNat 64 (24 * j + 24)) (slots.drop (j + 1)) ⋆ R_tail)) ml_c) :
    (mapSlotArray p2 nslots' ⋆ (mapSlotArray tbl slots ⋆ R_tail)) ml_c := by
  rw [mapSlotArray_split_idx tbl slots j hj_lt]
  unfold slotCell; rw [← hmul_j]; exact sep_cast hm_c (by ac_rfl)

private theorem c0_map_rehash_occ_post {slots nslots' : List C0MapSlot}
    {j rcap2 : Nat} {tbl p2 : BitVec 64} {R_tail : Mem 64 → Prop} {ml_i : Mem 64}
    (hocc_j : (slots.getD j default).state = mapOcc)
    (htk_succ : countOcc (slots.take (j + 1)) = countOcc (slots.take j) + 1)
    (hsw_ns : SlotsModelWf nslots' (countOcc (slots.take j) + 1)
      (countOcc (slots.take j) + 1) rcap2
      (mapPutModel (rehashPrefixModel slots j) (slots.getD j default).key
        (slots.getD j default).val))
    (hm_ins : (mapSlotArray p2 nslots' ⋆
      (bytes (tbl + BitVec.ofNat 64 j * 24#64) (slots.getD j default).toBytes ⋆ R_tail)) ml_i) :
    SlotsModelWf nslots' (countOcc (slots.take (j + 1))) (countOcc (slots.take (j + 1)))
      rcap2 (rehashPrefixModel slots (j + 1)) ∧
    (bytes (tbl + BitVec.ofNat 64 j * 24#64) (slots.getD j default).toBytes ⋆
      mapSlotArray p2 nslots' ⋆ R_tail) ml_i := by
  refine ⟨?_, sep_cast hm_ins (by ac_rfl)⟩
  rw [htk_succ, show rehashPrefixModel slots (j + 1) = mapPutModel (rehashPrefixModel slots j)
    (slots.getD j default).key (slots.getD j default).val from by
      dsimp only [rehashPrefixModel]; rw [ite_eq_left hocc_j]]
  exact hsw_ns

private theorem c0_map_rehash_skip_post {slots nslots : List C0MapSlot} {j rcap2 : Nat}
    (hocc_j : (slots.getD j default).state ≠ mapOcc)
    (htk_succ : countOcc (slots.take (j + 1)) = countOcc (slots.take j))
    (hsw_j : SlotsModelWf nslots (countOcc (slots.take j)) (countOcc (slots.take j))
      rcap2 (rehashPrefixModel slots j)) :
    SlotsModelWf nslots (countOcc (slots.take (j + 1))) (countOcc (slots.take (j + 1)))
      rcap2 (rehashPrefixModel slots (j + 1)) := by
  rw [htk_succ, show rehashPrefixModel slots (j + 1) = rehashPrefixModel slots j from by
    dsimp only [rehashPrefixModel]; rw [ite_eq_right hocc_j]]
  exact hsw_j

private theorem c0_map_rehash_dbl_step {r tgt ub : Nat}
    (hr_pow : IsPow2 r) (hr_min : mapMinCap ≤ r) (hr_lt : r < tgt)
    (hr_lt_max : r < mapMaxCap) (hr_lp : rcapPow2Loop r tgt = ub) :
    0 < r ∧ (BitVec.ofNat 64 r).toNat * (2 : BitVec 64).toNat = 2 * r ∧
    IsPow2 (2 * r) ∧ mapMinCap ≤ 2 * r ∧ 2 * r ≤ ub ∧ rcapPow2Loop (2 * r) tgt = ub := by
  have hr_pos : 0 < r := by unfold mapMinCap at hr_min; omega
  have hr_bv : (BitVec.ofNat 64 r).toNat = r :=
    bv64_ofNat_toNat_of_lt (by unfold mapMaxCap at hr_lt_max; omega)
  have h2r_le := pow2_lt_max_double_le hr_pow hr_lt_max (Nat.le_refl _)
  have h2pow : IsPow2 (2 * r) := by rw [Nat.mul_comm]; exact isPow2_mul2 hr_pow
  have ⟨_, _, _, hb, _, _⟩ := rcapPow2Loop_bounds (target := tgt) h2pow (by omega) h2r_le
  have hstep := rcapPow2Loop_step hr_lt hr_pos hr_lt_max
  rw [← hstep, hr_lp] at hb
  exact ⟨hr_pos, by rw [hr_bv, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mul_comm],
    h2pow, by omega, hb, by rw [← hstep, hr_lp]⟩

private theorem c0_map_rehash_free_post {live : AllocMap} {tbl p2 mPtr : BitVec 64}
    {len used cap rcap2 bufCap2 : Nat} {nslots : List C0MapSlot} {mdl : MapModel}
    {h poolBase : BitVec 64} {poolCap : Nat} {R : Mem 64 → Prop} {ml_f : Mem 64}
    (htbl0 : tbl ≠ 0#64) (hp2_ne : p2 ≠ tbl)
    (hswf_done : SlotsModelWf nslots len len rcap2 mdl)
    (hm_free : (AllocHeapInv h poolBase poolCap ((AllocMap.insert live p2 bufCap2).erase tbl) ⋆
      (mapSlotArray p2 nslots ⋆ mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
        bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R)) ml_f) :
    SlotsModelWf nslots len len rcap2 mdl ∧
    (AllocMap.insert live p2 bufCap2).erase tbl = mapReallocLive live tbl p2 bufCap2 ∧
    (∀ q, q ≠ tbl → q ≠ p2 → (AllocMap.insert live p2 bufCap2).erase tbl q = live q) ∧
    (AllocHeapInv h poolBase poolCap ((AllocMap.insert live p2 bufCap2).erase tbl) ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      mapSlotArray p2 nslots ⋆ mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆ R) ml_f :=
  ⟨hswf_done, mapReallocLive_insert_erase_ne live bufCap2 hp2_ne htbl0,
    fun q hqt hqp => by rw [AllocMap.erase_ne _ hqt, AllocMap.insert_ne _ hqp],
    by dsimp only [mapHdr, mapTail] at hm_free ⊢; framecalc⟩

/-- WP soundness proof for `c0_map_rehash`. -/
theorem c0_map_rehash_wp (Γ : Env) (hMalloc : Γ.Has "c0_malloc" c0MallocSpec)
    (hFree : Γ.Has "c0_free" c0FreeSpec)
    (hFresh : Γ.Has "c0_map_insert_fresh" c0MapInsertFreshSpec) :
    ∀ (xs : Tup Val c0_map_rehash.as) (m : Mem 64) (Q : Post c0_map_rehash.rs) (X : XPost),
    c0MapRehashSpec xs m Q X → Func.wp Γ c0_map_rehash.body xs m Q X := by
  dsimp [c0_map_rehash]; rintro ⟨h, mPtr, newCap, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, live, tbl, len, used, cap, bufCap, slots, mdl, R, hwf, hm, hQ⟩
  unfold Func.wp c0_map_rehash_body
  have hmem := hwf.1; have ⟨hlen_le_max, _, _⟩ := HashMap.MemWf_len_cap_le hmem
  have hlen1_264 : len + 1 < 2 ^ 64 := by unfold mapMaxCap at hlen_le_max; omega
  have hhdr_m : (bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      (AllocHeapInv h poolBase poolCap live ⋆ (if tbl = 0#64 then emp
          else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R)) m := by
    unfold HashMap.At at hm; dsimp only [mapHdr, mapTail] at hm ⊢; exact sep_cast hm (by ac_rfl)
  clear hm; have hmc : @BitVec.toNat 64 0x0400000000000000 = mapMaxCap := by decide
  by_cases hmax : mapMaxCap < newCap.toNat
  · sym =>
      fsteps
      all_goals ftactic => first | (exfalso; rename_i hc; rw [hmc] at hc; omega) | skip
      ftactic => refine Or.inl ⟨rfl, Or.inl hmax,
        by unfold HashMap.At; exact sep_cast hhdr_m (by ac_rfl)⟩
  · have hnew_le : newCap.toNat ≤ mapMaxCap := Nat.le_of_not_lt hmax
    have h8pow : IsPow2 8 := ⟨3, rfl⟩
    obtain ⟨rcap1, tgt2, rcap2, hr1_eq, htgt2_eq, hr2_eq, hr1_pow, hr1_min, hr1_ub, hr1_ge_new,
        hr2_pow, hr2_min, hr2_ub, hr2_le_ge, hr2_ub_imp, hl4_bv⟩ : ∃ rcap1 tgt2 rcap2 : Nat,
        rcap1 = rcapPow2Loop 8 newCap.toNat ∧ tgt2 = loadTarget len ∧
        rcap2 = rcapPow2Loop rcap1 tgt2 ∧ IsPow2 rcap1 ∧ mapMinCap ≤ rcap1 ∧ rcap1 ≤ mapMaxCap ∧
        newCap.toNat ≤ rcap1 ∧ IsPow2 rcap2 ∧ mapMinCap ≤ rcap2 ∧ rcap2 ≤ mapMaxCap ∧
        rcap1 ≤ rcap2 ∧ ((len + 1) * 4 ≤ mapMaxCap * 3 →
          rcap2 ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4))) ∧
        ((BitVec.ofNat 64 len + (1 : BitVec 64)) * 4).toNat = (len + 1) * 4 :=
      ⟨_, _, _, rfl, rfl, rfl, c0MapRehash_abort_bnds (newCap := newCap) hlen_le_max hnew_le⟩
    sym =>
      fsteps_nogrp
      all_goals ftactic => first | (exfalso; rename_i hc; rw [hmc] at hc; omega) | skip
      ftactic =>
        refine wp_while_record_pure (ts := [i64]) (α := Nat)
          (fun cur => (BitVec.ofNat 64 cur, ())) (fun cur => rcap1 - cur)
          (fun cur => IsPow2 cur ∧ mapMinCap ≤ cur ∧ cur ≤ rcap1 ∧ rcapPow2Loop cur
            newCap.toNat = rcap1) (fun J hJ => by
            sym => fsteps; ftactic => exact ⟨h8pow, Nat.le_refl _, hr1_min, hr1_eq.symm⟩) ?_
        intro J cur ⟨hcur_pow, hcur_min, hcur_le, hcur_loop⟩ ih
        have hcur_bv : (BitVec.ofNat 64 cur).toNat = cur :=
          bv64_ofNat_toNat_of_lt (by unfold mapMaxCap at hr1_ub; omega)
        by_cases hdone : newCap.toNat ≤ cur
        · have hcur_eq : cur = rcap1 := by rw [← hcur_loop, rcapPow2Loop_ge hdone]
          subst cur
          sym =>
            fsteps_nogrp
            all_goals ftactic => first | (exfalso; rw [hcur_bv] at *; omega) | skip
            ftactic =>
              refine wp_while_record_pure (ts := [i64]) (α := Nat)
                (fun r => (BitVec.ofNat 64 r, ())) (fun r => rcap2 - r)
                (fun r => IsPow2 r ∧ mapMinCap ≤ r ∧ r ≤ rcap2 ∧ rcapPow2Loop r tgt2 = rcap2)
                (fun J2 hJ2 => hJ2 rcap1 ⟨hcur_pow, hcur_min, hr2_le_ge, hr2_eq.symm⟩) ?_
              intro J2 r ⟨hr_pow, hr_min, hr_le, hr_lp⟩ ih2
              have hr_bv : (BitVec.ofNat 64 r).toNat = r :=
                bv64_ofNat_toNat_of_lt (by unfold mapMaxCap at hr2_ub; omega)
              by_cases hld_done : (len + 1) * 4 ≤ r * 3
              · have hreq : r = rcap2 := by
                  rw [htgt2_eq] at hr_lp
                  rw [← hr_lp, rcapPow2Loop_ge ((loadTarget_iff len r).mp hld_done)]
                subst r
                have hr2_ub_tgt := hr2_ub_imp (by unfold mapMaxCap at hr2_ub ⊢; omega)
                have hr3_bv : (BitVec.ofNat 64 rcap2 * 3).toNat = rcap2 * 3 :=
                  bv64_cap_mul3_eq hr2_ub
                have h24r_264 : 24 * rcap2 < 2 ^ 64 := by unfold mapMaxCap at hr2_ub; omega
                have h24_toNat : (BitVec.ofNat 64 rcap2 * 24).toNat = rcap2 * 24 := by
                  rw [show (24 : BitVec 64) = 24#64 from rfl, bv64_mul24_ofNat_eq h24r_264,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24r_264, Nat.mul_comm]
                sym =>
                  fsteps; all_goals ftactic => first
                    | (exfalso; rename_i hc; rw [hl4_bv, hr3_bv, hmc, hr_bv] at hc; omega) | skip
                  ftactic =>
                    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                    refine ⟨poolBase, poolCap, live, bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
                      (if tbl = 0#64 then emp else mapSlotArray tbl slots ⋆
                        mapTail tbl slots bufCap) ⋆ R,
                      (by dsimp only [mapHdr, mapTail] at hhdr_m ⊢
                          exact sep_cast hhdr_m (by ac_rfl)),
                      ?_⟩
                    intro p2 ml hmal
                    rcases hmal with ⟨rfl, hoom, hm_oom⟩ |
                        ⟨bufCap2, hp2nz, hp2_al, h24le, _, _, _, hp2bb, hnone, hm_buf⟩
                    · sym =>
                        fsteps; all_goals ftactic => first | (exfalso; exact absurd rfl ‹_›) | skip
                        ftactic =>
                          rw [h24_toNat] at hoom
                          refine Or.inl ⟨rfl, Or.inr (Or.inr
                            ⟨rcap2, hr2_pow, hr2_min, hr2_ub, hld_done, hr2_ub_tgt, hoom⟩),
                            by unfold HashMap.At; exact sep_cast hm_oom (by ac_rfl)⟩
                    · rw [h24_toNat, Nat.mul_comm] at h24le
                      have hm_sp0 := c0_map_rehash_init_sp0 (h := h) (tbl := tbl) (p2 := p2)
                        (mPtr := mPtr) (poolBase := poolBase) (len := len) (used := used)
                        (cap := cap) (bufCap := bufCap) (poolCap := poolCap) (bufCap2 := bufCap2)
                        (slots := slots) (live := live) (R := R) (ml := ml)
                        (by dsimp only [mapHdr, mapTail] at hm_buf ⊢; framecalc using hm_buf)
                      sym =>
                        fsteps_nogrp; all_goals ftactic => first
                          | (exfalso; exact hp2nz (‹p2 = 0›.trans bv64_0.symm)) | skip
                        ftactic =>
                          refine wp_while_record (ts := [i64]) (α := Nat)
                            (fun i => (BitVec.ofNat 64 i, ())) (fun i => rcap2 - i)
                            (fun i => i ≤ rcap2)
                            (fun i => region (p2 + BitVec.ofNat 64 (24 * i)) (bufCap2 - 24 * i) ⋆
                              mapSlotArray p2 (List.replicate i emptyMapSlot))
                            (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
                             bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ (if tbl = 0#64 then emp
                              else mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap) ⋆ R)
                            (fun L hL => hL 0 ml (Nat.zero_le _) (by
                              dsimp only [mapHdr, mapTail] at hm_sp0 ⊢
                              exact sep_cast hm_sp0 (by ac_rfl)))
                            ?_
                          intro L i mli hi_le hm_i ih_i
                          have hi_bv : (BitVec.ofNat 64 i).toNat = i :=
                            bv64_ofNat_toNat_of_lt (by omega)
                          by_cases hi_lt : i < rcap2
                          · have hm_i' := c0_map_rehash_carve_pre hm_i
                            have hmul_i := bv64_mul24_ofNat_eq (k := i) (by omega)
                            obtain ⟨w0, w1, w2, hw0, hw1, hw2, hm_c⟩ :=
                              rehash_carve_3cells hi_lt h24le hp2bb (by omega) hm_i'
                            clear hm_i hm_i'
                            have hi1_nat :
                                (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
                              rw [hi_bv, show (1 : BitVec 64).toNat = 1 from rfl]
                            sym =>
                              fsteps; all_goals ftactic => first
                                | (exfalso; rename_i hc; rw [hi_bv, hr_bv] at hc; omega)
                                | (rw [hi1_nat]; omega)
                                | (rw [hi1_nat, List.replicate_succ', mapSlotArray_append_one,
                                    List.length_replicate, ← hmul_i, ← bytes_3cells_empty]
                                   framecalc)
                          · have hieq : i = rcap2 := by omega
                            subst i
                            sym =>
                              fsteps_nogrp; all_goals ftactic => first
                                | (exfalso; rename_i hc; rw [hi_bv, hr_bv] at hc; omega) | skip
                              ftactic =>
                                refine wp_join_state (α := AllocMap × List C0MapSlot) (fun _ => ())
                                  (fun st mf => SlotsModelWf st.2 len len rcap2 mdl ∧
                                    st.1 = mapReallocLive live tbl p2 bufCap2 ∧
                                    (∀ q, q ≠ tbl → q ≠ p2 → st.1 q = live q) ∧
                                    (AllocHeapInv h poolBase poolCap st.1 ⋆
                                     bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
                                     mapSlotArray p2 st.2 ⋆
                                     mapTail p2 (List.replicate rcap2 emptyMapSlot)
                                       bufCap2 ⋆ R) mf) ?_ ?_
                                · rintro Jf ⟨live', nslots⟩ mf ⟨hswf', hl_eq, hoth, hm_f⟩
                                  dsimp only at hswf' hl_eq hoth hm_f
                                  sym =>
                                    fsteps; all_goals ftactic => first
                                      | (exfalso; exact hp2nz (‹p2 = 0›.trans bv64_0.symm)) | skip
                                    ftactic =>
                                      refine Or.inr ⟨rfl, c0MapRehash_ok_final hp2nz hr2_pow hr2_min
                                        hr2_ub (Nat.le_trans hr1_ge_new hr2_le_ge) hld_done
                                        hr2_ub_tgt h24le hp2_al hp2bb hnone hswf' hl_eq hoth ?_⟩
                                      dsimp only [mapHdr, mapTail] at hm_f ⊢; framecalc
                                · intro Jf hJf
                                  by_cases htbl0 : tbl = 0#64
                                  · sym =>
                                      fsteps
                                      all_goals ftactic => first
                                        | (exfalso; exact absurd (htbl0.trans bv64_0) ‹tbl ≠ 0›)
                                        | skip
                                      ftactic =>
                                        exact hJf
                                          (AllocMap.insert live p2 bufCap2,
                                            List.replicate rcap2 emptyMapSlot)
                                          mli (c0_map_rehash_tbl0_post htbl0 hmem hm_i)
                                  · have hmp := hmem; unfold HashMap.MemWf at hmp
                                    rw [ite_eq_right htbl0] at hmp
                                    rcases hmp with ⟨_, hmin_c, hcm, _, _, h24c, _, htb, hso⟩
                                    have hc_264 : cap < 2 ^ 64 := by unfold mapMaxCap at hcm; omega
                                    have hl_tbl : live tbl = some bufCap := hwf.2 htbl0
                                    have hp2_ne : p2 ≠ tbl := fun heq => by
                                      rw [heq, hl_tbl] at hnone; cases hnone
                                    have hcbv : (BitVec.ofNat 64 cap).toNat = cap :=
                                      bv64_ofNat_toNat_of_lt hc_264
                                    rw [ite_eq_right htbl0] at hm_i
                                    clear hMalloc hQ hmem hr1_eq htgt2_eq hr2_eq hr1_pow hr1_min
                                      hr1_ub hr2_ub_imp h8pow hmc hl4_bv hr3_bv hr_bv hr_lp
                                      hr_le hr_min hr_pow hhdr_m hwf
                                    sym =>
                                      fsteps_nogrp
                                      all_goals ftactic => first
                                        | (exfalso; exact htbl0 (‹tbl = 0›.trans bv64_0.symm))
                                        | (exfalso
                                           have h0c : ¬ BitVec.toNat (0 : BitVec 64) < cap % 2 ^ 64
                                             := by assumption
                                           rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
                                             Nat.mod_eq_of_lt hc_264] at h0c
                                           unfold mapMinCap at hmin_c; omega) | skip
                                      ftactic =>
                                        refine wp_while_record (ts := [i64])
                                          (α := Nat × List C0MapSlot)
                                          (fun p => (BitVec.ofNat 64 p.1, ())) (fun p => cap - p.1)
                                          (fun p => p.1 ≤ cap ∧ SlotsModelWf p.2
                                            (countOcc (slots.take p.1)) (countOcc (slots.take p.1))
                                            rcap2 (rehashPrefixModel slots p.1))
                                          (fun p => mapSlotArray p2 p.2)
                                          (mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
                                           AllocHeapInv h poolBase poolCap (AllocMap.insert live p2
                                             bufCap2) ⋆ bytes mPtr (mapHdr tbl len used
                                             cap).toBytes ⋆ mapSlotArray tbl slots ⋆ mapTail tbl
                                             slots bufCap ⋆ R)
                                          (fun Lc hLc => hLc (0, List.replicate rcap2 emptyMapSlot)
                                            mli ⟨Nat.zero_le _, by
                                              rw [List.take_zero, countOcc, rehashPrefixModel]
                                              exact SlotsModelWf_replicate_empty⟩
                                            (by dsimp only [mapTail, mapHdr] at hm_i ⊢
                                                rw [List.length_replicate]
                                                exact sep_cast hm_i (by ac_rfl))) ?_
                                        rintro Lc ⟨j, nslots⟩ mlj ⟨hj_le, hsw_j⟩ hm_j ih_j
                                        dsimp only at hm_j ⊢
                                        have hj_bv : (BitVec.ofNat 64 j).toNat = j :=
                                          bv64_ofNat_toNat_of_lt (by omega)
                                        by_cases hj_lt : j < cap
                                        · have hmul_j := bv64_mul24_ofNat_eq (k := j)
                                            (by unfold mapMaxCap at hcm; omega)
                                          let R_base :=
                                            mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
                                            AllocHeapInv h poolBase poolCap
                                              (AllocMap.insert live p2 bufCap2) ⋆
                                            bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
                                            mapTail tbl slots bufCap ⋆ R
                                          let R_tail :=
                                            mapSlotArray tbl (slots.take j) ⋆
                                            mapSlotArray (tbl + BitVec.ofNat 64 (24 * j + 24))
                                              (slots.drop (j + 1)) ⋆ R_base
                                          have hm_js : (bytes (tbl + BitVec.ofNat 64 j * 24#64)
                                              (slots.getD j default).toBytes ⋆
                                              mapSlotArray p2 nslots ⋆ R_tail) mlj :=
                                            c0_map_rehash_unfold_slot (by rw [hso.1]; exact hj_lt)
                                              hmul_j
                                              (sep_cast hm_j (by dsimp only [R_base]; ac_rfl))
                                          clear hm_j
                                          have htk_succ := countOcc_take_succ slots
                                            (by rw [hso.1]; exact hj_lt)
                                          sym =>
                                            fsteps_nogrp
                                            all_goals ftactic => first
                                              | (exfalso; rw [hj_bv, hcbv] at *; omega) | skip
                                            ftactic =>
                                              refine wp_join_state0 (α := List C0MapSlot)
                                                (fun nslots' m' => SlotsModelWf nslots'
                                                  (countOcc (slots.take (j + 1)))
                                                  (countOcc (slots.take (j + 1))) rcap2
                                                  (rehashPrefixModel slots (j + 1)) ∧
                                                  (bytes (tbl + BitVec.ofNat 64 j * 24#64)
                                                    (slots.getD j default).toBytes ⋆
                                                    mapSlotArray p2 nslots' ⋆ R_tail) m')
                                                ?_ ?_
                                              · rintro Jc nslots' ml_c ⟨hsw_c, hm_c⟩
                                                sym =>
                                                  fsteps; ftactic =>
                                                    rw [bv64_add1_ofNat_eq (by omega)]
                                                    refine ih_j (j + 1, nslots') ml_c (by omega)
                                                      ⟨by omega, hsw_c⟩ ?_
                                                    exact sep_cast (c0_map_rehash_repack_slot
                                                      (by rw [hso.1]; exact hj_lt) hmul_j hm_c)
                                                      (by dsimp only [R_base]; ac_rfl)
                                              · intro Jc hJc
                                                by_cases hocc_j :
                                                    (slots.getD j default).state = mapOcc
                                                · rw [ite_eq_left hocc_j] at htk_succ
                                                  have ⟨hlen_lt, hk_none⟩ := c0MapRehash_occ_pre
                                                    hso hj_lt hocc_j (rcap2 := rcap2)
                                                    (by unfold mapMaxCap at hr2_ub; omega)
                                                  sym =>
                                                    fsteps
                                                    all_goals ftactic => first
                                                      | (exfalso; rename_i hc
                                                         rw [hj_bv, hcbv] at hc; omega)
                                                      | (exfalso; rw [mapOcc_eq_1] at hocc_j
                                                         rename_i hc; exact hc hocc_j) | skip
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hFresh
                                                      dsimp only [vals, Arg.val]
                                                      refine ⟨rcap2, countOcc (slots.take j),
                                                        countOcc (slots.take j), nslots,
                                                        rehashPrefixModel slots j,
                                                        bytes (tbl + BitVec.ofNat 64 j * 24#64)
                                                          (slots.getD j default).toBytes ⋆ R_tail,
                                                        rfl, hr2_pow, hr2_min, hr2_ub, hlen_lt,
                                                        hk_none, hsw_j,
                                                        sep_cast hm_js (by ac_rfl), ?_⟩
                                                      intro nslots' ml_i hsw_ns hm_ins
                                                      sym => fsteps; ftactic =>
                                                        exact hJc nslots' ml_i
                                                          (c0_map_rehash_occ_post hocc_j htk_succ
                                                            hsw_ns hm_ins)
                                                · rw [ite_eq_right hocc_j, Nat.add_zero] at htk_succ
                                                  sym =>
                                                    fsteps
                                                    all_goals ftactic => first
                                                      | (exfalso; rename_i hc
                                                         rw [hj_bv, hcbv] at hc; omega)
                                                      | (exfalso; rw [mapOcc_eq_1] at hocc_j
                                                         rename_i hc; exact hocc_j hc) | skip
                                                    ftactic =>
                                                      exact hJc nslots mlj
                                                        ⟨c0_map_rehash_skip_post hocc_j htk_succ
                                                          hsw_j, hm_js⟩
                                        · have hjeq : j = cap := by omega
                                          subst j; dsimp only at hsw_j hm_j
                                          have hm_j' : (mapSlotArray p2 nslots ⋆ mapTail p2
                                              (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
                                              AllocHeapInv h poolBase poolCap
                                                (AllocMap.insert live p2 bufCap2) ⋆ bytes mPtr
                                                (mapHdr tbl len used cap).toBytes ⋆ mapSlotArray
                                                tbl slots ⋆ mapTail tbl slots bufCap ⋆ R) mlj := by
                                            dsimp only [mapHdr, mapTail] at hm_j ⊢
                                            exact sep_cast hm_j (by ac_rfl)
                                          have ⟨hswf_done, hm_old_reg⟩ :=
                                            c0MapRehash_copy_finish hso h24c hcm htb hsw_j hm_j'
                                          clear hm_j hm_j'
                                          sym =>
                                            fsteps
                                            all_goals ftactic => first
                                              | (exfalso; rename_i hc
                                                 rw [hj_bv, hcbv] at hc; omega)
                                              | skip
                                            ftactic =>
                                              apply wp_call_of_spec; apply hFree; dsimp only [vals,
                                                Arg.val]
                                              refine ⟨poolBase, poolCap,
                                                AllocMap.insert live p2 bufCap2, mapSlotArray p2
                                                  nslots ⋆ mapTail p2 (List.replicate rcap2
                                                  emptyMapSlot) bufCap2 ⋆ bytes mPtr
                                                  (mapHdr tbl len used cap).toBytes ⋆ R, ?_⟩
                                              rw [ite_eq_right htbl0]
                                              refine ⟨bufCap, by
                                                rw [AllocMap.insert_ne _ (Ne.symm hp2_ne)]
                                                exact hl_tbl, by
                                                  dsimp only [mapHdr, mapTail] at hm_old_reg ⊢
                                                  framecalc, fun ml_f hm_free => ?_⟩
                                              sym => fsteps; ftactic =>
                                                exact hJf
                                                  ((AllocMap.insert live p2 bufCap2).erase tbl,
                                                    nslots)
                                                  ml_f
                                                  (c0_map_rehash_free_post htbl0 hp2_ne hswf_done
                                                    hm_free)
              · have htgt_gt : r < tgt2 := by
                  have hnot : ¬ loadTarget len ≤ r :=
                    fun h => hld_done ((loadTarget_iff len r).mpr h)
                  rw [htgt2_eq]; omega
                have hr3_bv : (BitVec.ofNat 64 r * 3).toNat = r * 3 :=
                  bv64_cap_mul3_eq (Nat.le_trans hr_le hr2_ub)
                by_cases hrmax : mapMaxCap ≤ r
                · have hreq : r = mapMaxCap := by omega
                  subst r; have habort : mapMaxCap * 3 < (len + 1) * 4 := Nat.lt_of_not_le hld_done
                  clear hMalloc hFree hFresh hwf hmem hr1_eq htgt2_eq hr2_eq hr1_pow hr1_min
                    hr1_ub hr1_ge_new hr2_ub_imp h8pow htgt_gt hrmax
                  sym =>
                    fsteps
                    all_goals ftactic => first
                      | (exfalso; rename_i hc; rw [hl4_bv, hr3_bv, hmc, hr_bv] at hc; omega)
                      | (exfalso; rename_i hc; rw [hmc, hr_bv] at hc; omega) | skip
                    ftactic => refine Or.inl ⟨rfl, Or.inr (Or.inl ⟨hnew_le, habort⟩),
                      by unfold HashMap.At; exact sep_cast hhdr_m (by ac_rfl)⟩
                · have hr_lt_max : r < mapMaxCap := Nat.lt_of_not_le hrmax
                  obtain ⟨hr_pos, hr2nat, h2p, h2m, h2ub, h2lp⟩ :=
                    c0_map_rehash_dbl_step hr_pow hr_min htgt_gt hr_lt_max hr_lp
                  clear hMalloc hFree hFresh hwf hmem hQ hr1_eq htgt2_eq hr2_eq hr1_pow hr1_min
                    hr1_ub hr1_ge_new hr2_ub_imp h8pow hnew_le
                  sym =>
                    fsteps
                    all_goals ftactic => first
                      | (exfalso; rename_i hc; rw [hl4_bv, hr3_bv, hmc, hr_bv] at hc; omega)
                      | (exfalso; rename_i hc; rw [hmc, hr_bv] at hc; omega)
                      | (rw [hr2nat]; omega)
                      | (rw [hr2nat]; exact ⟨h2p, h2m, h2ub, h2lp⟩)
        · have hcur_lt : cur < newCap.toNat := Nat.lt_of_not_le hdone
          have hcur_lt_max : cur < mapMaxCap := by omega
          obtain ⟨hcur_pos, hc2nat, h2p, h2m, h2ub, h2lp⟩ :=
            c0_map_rehash_dbl_step hcur_pow hcur_min hcur_lt hcur_lt_max hcur_loop
          clear hMalloc hFree hFresh hwf hmem hQ hhdr_m hr1_eq htgt2_eq hr2_eq hr2_pow hr2_min
            hr2_ub hr2_le_ge hr2_ub_imp h8pow hr1_ge_new hdone hmc
          sym =>
            fsteps
            all_goals ftactic => first
              | (exfalso; rename_i hc; rw [hcur_bv] at hc; omega)
              | (rw [hc2nat]; omega)
              | (rw [hc2nat]; exact ⟨h2p, h2m, h2ub, h2lp⟩)

/-- WP soundness proof for `c0_map_init`. -/
theorem c0_map_init_wp (Γ : Env) (hRehash : Γ.Has "c0_map_rehash" c0MapRehashSpec) :
    ∀ (xs : Tup Val c0_map_init.as) (m : Mem 64) (Q : Post c0_map_init.rs) (X : XPost),
    c0MapInitSpec xs m Q X → Func.wp Γ c0_map_init.body xs m Q X := by
  dsimp [c0_map_init]
  rintro ⟨h, mPtr, initCap, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hm_reg, hQ⟩
  have hm_reg2 : (region mPtr 32 ⋆ (AllocHeapInv h poolBase poolCap live ⋆ R)) m := by
    rw [← show region mPtr mapHdrBytes = region mPtr 32 from rfl]; exact sep_cast hm_reg (by ac_rfl)
  obtain ⟨m0, hm_m0⟩ := C0Map.of_region_frame hm_reg2; clear hm_reg hm_reg2
  unfold Func.wp c0_map_init_body
  by_cases h0 : initCap = 0#64
  · subst h0
    sym =>
      fsteps
      all_goals ftactic => first | (exfalso; exact ‹0#64 ≠ 0› bv64_0) | skip
      ftactic =>
        refine Or.inr ⟨rfl, 0#64, 0, 0, [], live,
          ⟨by unfold HashMap.MemWf; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
           fun hz => absurd rfl hz⟩,
          by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩
        unfold HashMap.At; rw [ite_eq_left rfl, sep_emp]; exact sep_cast ‹_› (by ac_rfl)
  · sym =>
      fsteps
      all_goals ftactic => first
        | (exfalso; rename_i hc; exact h0 (hc.trans bv64_0.symm)) | skip
      ftactic =>
        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live, 0#64, 0, 0, 0, 0, [], mapEmptyModel, R,
          ⟨by unfold HashMap.MemWf; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
           fun hz => absurd rfl hz⟩, ?_, ?_⟩
        · unfold HashMap.At; rw [ite_eq_left rfl, sep_emp]; exact sep_cast ‹_› (by ac_rfl)
        · intro ok ml hres
          rcases hres with ⟨rfl, hoom, hm_oom⟩ |
              ⟨rfl, tbl', cap', bufCap', slots', live', ht_nz, hcap_ge, _,
               _, hwf', hfresh, hlive_eq, _, hm_ok⟩
          · rcases hoom with hgt | ⟨_, hbad⟩ | ⟨rcap, hp, hmin, hmax, _, h3x, hmay⟩
            · exact hQ false ml (Or.inl ⟨rfl, Or.inl hgt, hm_oom⟩)
            · exact False.elim (by unfold mapMaxCap at hbad; omega)
            · by_cases hbig : mapMaxCap < initCap.toNat
              · exact hQ false ml (Or.inl ⟨rfl, Or.inl hbig, hm_oom⟩)
              · exact hQ false ml (Or.inl ⟨rfl, Or.inr ⟨by
                    have : initCap.toNat ≠ 0 :=
                      fun hz => h0 (BitVec.eq_of_toNat_eq hz)
                    omega, by omega, rcap, hp, hmin, hmax, by omega, hmay⟩, hm_oom⟩)
          · have hnone_tbl : live tbl' = none := hfresh.resolve_left (fun h0eq => absurd h0eq ht_nz)
            have hlive_ins : live' = AllocMap.insert live tbl' bufCap' := by
              rw [hlive_eq]; unfold mapReallocLive; rw [ite_eq_left rfl]
            exact hQ true ml (Or.inr ⟨rfl, tbl', cap', bufCap', slots', live', hwf',
              by rw [ite_eq_right h0]; exact ⟨ht_nz, hcap_ge, hnone_tbl, hlive_ins⟩,
              fun q hq => by rw [hlive_ins, AllocMap.insert_ne _ hq], hm_ok⟩)

/-- WP soundness proof for `c0_map_free`. -/
theorem c0_map_free_wp (Γ : Env) (hFree : Γ.Has "c0_free" c0FreeSpec) :
    ∀ (xs : Tup Val c0_map_free.as) (m : Mem 64) (Q : Post c0_map_free.rs) (X : XPost),
    c0MapFreeSpec xs m Q X → Func.wp Γ c0_map_free.body xs m Q X := by
  dsimp [c0_map_free]; rintro ⟨h, mPtr, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, live, tbl, len, used, cap, bufCap, slots, mdl, R, hwf, hm, hQ⟩
  unfold Func.wp c0_map_free_body
  by_cases hb : tbl = 0#64
  · subst hb; have hmem0 := hwf.1; unfold HashMap.MemWf at hmem0; simp only [↓reduceIte] at hmem0
    rcases hmem0 with ⟨rfl, rfl, rfl, rfl, rfl, _⟩; unfold HashMap.At at hm
    simp only [↓reduceIte, sep_emp] at hm
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, live, bytes mPtr (mapHdr 0#64 0 0 0).toBytes ⋆ R,
        by simp only [↓reduceIte]; exact ⟨by dsimp only [mapHdr]; exact sep_cast hm (by ac_rfl),
          fun m' hm' => by
            sym => fsteps; ftactic =>
              refine ⟨fun _ _ => rfl, ?_⟩; simp only [↓reduceIte]; unfold HashMap.At
              simp only [↓reduceIte, sep_emp]; dsimp only [mapHdr] at *
              exact sep_cast ‹_› (by ac_rfl)⟩⟩
  · have hm_at : (HashMap.At mPtr tbl len used cap bufCap slots ⋆
        (AllocHeapInv h poolBase poolCap live ⋆ R)) m := sep_cast hm (by ac_rfl)
    have hm_reg := HashMap.At_to_region hwf.1 hb hm_at
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, live, bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R, ?_⟩
      rw [ite_eq_right hb]
      refine ⟨bufCap, hwf.2 hb,
        (by dsimp only [mapHdr]; exact sep_cast hm_reg (by ac_rfl)), ?_⟩
      intro m' hm'
      sym => fsteps; ftactic =>
        rw [ite_eq_right hb]; refine ⟨fun q hq => AllocMap.erase_ne _ hq, ?_⟩
        unfold HashMap.At; simp only [↓reduceIte, sep_emp]; dsimp only [mapHdr] at *
        exact sep_cast ‹_› (by ac_rfl)

/-- WP soundness proof for `c0_map_get`. -/
theorem c0_map_get_wp (Γ : Env) (hHash : Γ.Has "c0_map_hash" c0MapHashSpec) :
    ∀ (xs : Tup Val c0_map_get.as) (m : Mem 64) (Q : Post c0_map_get.rs) (X : XPost),
    c0MapGetSpec xs m Q X → Func.wp Γ c0_map_get.body xs m Q X := by
  dsimp [c0_map_get]; rintro ⟨mPtr, key, ⟨⟩⟩ m Q X ⟨tbl, len, used, cap, bufCap, slots, mdl, R, hwf,
    hm, hQ⟩
  unfold Func.wp c0_map_get_body
  by_cases htbl0 : tbl = 0#64
  · subst htbl0; have hm0 := hwf; unfold HashMap.MemWf at hm0; simp only [↓reduceIte] at hm0
    rcases hm0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold HashMap.At at hm; simp only [↓reduceIte, sep_emp] at hm
    sym =>
      fsteps
      all_goals ftactic => first | (exfalso; exact ‹0#64 ≠ 0› bv64_0) | skip
      ftactic => dsimp only [mapEmptyModel] at hQ; exact hQ
  · have hmem := hwf; unfold HashMap.MemWf at hmem; rw [ite_eq_right htbl0] at hmem
    rcases hmem with ⟨hpow, hmin, hmax, hle_used, hload, h24c, halign, hbb, hswf⟩
    have hpos : 0 < cap := by unfold mapMinCap at hmin; omega
    have hused_lt : used < cap := by omega
    have hcap_264 : cap < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
    have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
    have hm_hdr := hm; unfold HashMap.At at hm_hdr; rw [ite_eq_right htbl0] at hm_hdr
    sym =>
      fsteps
      all_goals ftactic => first
        | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
        | (exfalso; rename_i hc; exact htbl0 (hc.trans bv64_0.symm)) | skip
      ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, c0MapHashSpec]
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_pure (ts := [i64, i64]) (α := Nat)
            (fun s => (BitVec.ofNat 64 (probeIdx cap key s), BitVec.ofNat 64 s, ()))
            (fun s => cap - s) (fun s => s ≤ cap ∧ ∀ t, t < s →
              (slots.getD (probeIdx cap key t) default).state ≠ mapEmpty ∧
              ¬ ((slots.getD (probeIdx cap key t) default).state = mapOcc ∧
                 (slots.getD (probeIdx cap key t) default).key = key))
            (fun J hJ => by
              sym => fsteps; ftactic =>
                rw [← bv64_probe_zero hpow hcap_264 key]
                exact hJ 0 ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero _)⟩) ?_
          intro J s ⟨hs_le, hno⟩ ih
          have hs_bv : (BitVec.ofNat 64 s).toNat = s := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          by_cases hs_lt : s < cap
          · let idx := probeIdx cap key s
            have hidx_lt : idx < cap := probeIdx_lt hpos key s
            have hmul := bv64_mul24_ofNat_eq (k := idx) (by unfold mapMaxCap at hmax; omega)
            have hm_sp := HashMap.At_split_slot htbl0 hswf.1 hidx_lt hm
            dsimp only [mapHdr] at hm_sp; rw [← hmul] at hm_sp; clear hm_hdr
            by_cases hempty : (slots.getD idx default).state = mapEmpty
            · sym =>
                fsteps
                all_goals ftactic => first
                  | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                  | (exfalso; rw [mapEmpty_eq_0] at hempty
                     exact ‹(slots.getD idx default).state ≠ 0› hempty) | skip
                ftactic =>
                  have hm_none := mdl_none_of_miss hswf hs_lt hempty (fun t ht => (hno t ht).2)
                  rw [hm_none] at hQ; dsimp only at hQ; exact hQ
            · sym =>
                fsteps_nogrp
                all_goals ftactic => first
                  | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                  | (exfalso; rw [mapEmpty_eq_0] at hempty
                     exact hempty ‹(slots.getD idx default).state = 0›) | skip
                ftactic =>
                  refine wp_join_state0 (α := Unit) (fun _ m' =>
                    ¬ ((slots.getD idx default).state = mapOcc ∧
                       (slots.getD idx default).key = key) ∧ m' = m) ?_ ?_
                  · rintro Jstep _ _ ⟨hn_hit, rfl⟩
                    sym => fsteps; ftactic =>
                      rw [bv64_probe_succ hpow hcap_264 key s, bv64_add1_ofNat_eq (by omega)]
                      exact ih (s + 1) (by omega) ⟨by omega, probeInv_succ hno ⟨hempty, hn_hit⟩⟩
                  · intro Jstep hJstep
                    by_cases hhit : (slots.getD idx default).state = mapOcc ∧
                        (slots.getD idx default).key = key
                    · have hm_some := mdl_some_of_occ hswf hidx_lt hhit.1
                      rw [hhit.2] at hm_some
                      sym =>
                        fsteps
                        all_goals ftactic => first
                          | (exfalso; first
                            | exact absurd (hhit.1.trans mapOcc_eq_1)
                                ‹(slots.getD idx default).state ≠ 1›
                            | exact absurd hhit.2 ‹(slots.getD idx default).key ≠ key›)
                          | skip
                        ftactic => rw [hm_some] at hQ; dsimp only at hQ; exact hQ
                    · sym =>
                        fsteps
                        all_goals ftactic => first
                          | (exfalso; exact hhit
                              ⟨‹(slots.getD idx default).state = 1›.trans mapOcc_eq_1.symm,
                               ‹(slots.getD idx default).key = key›⟩)
                          | (try apply hJstep () m; exact ⟨hhit, rfl⟩)
          · rcases (by omega : s = cap) with rfl
            exact False.elim (probe_cannot_exhaust hswf.1 hswf.2.2.2.1 hused_lt
              (fun t ht => (hno t ht).1))

/-- WP soundness proof for `c0_map_del`. -/
theorem c0_map_del_wp (Γ : Env) (hHash : Γ.Has "c0_map_hash" c0MapHashSpec) :
    ∀ (xs : Tup Val c0_map_del.as) (m : Mem 64) (Q : Post c0_map_del.rs) (X : XPost),
    c0MapDelSpec xs m Q X → Func.wp Γ c0_map_del.body xs m Q X := by
  dsimp [c0_map_del]
  rintro ⟨mPtr, key, ⟨⟩⟩ m Q X ⟨tbl, len, used, cap, bufCap, slots, mdl, R, hwf, hm, hQ⟩
  unfold Func.wp c0_map_del_body
  by_cases htbl0 : tbl = 0#64
  · subst htbl0
    have hmem0 := hwf; unfold HashMap.MemWf at hmem0; simp only [↓reduceIte] at hmem0
    rcases hmem0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold HashMap.At at hm; simp only [↓reduceIte, sep_emp] at hm
    have hok : (mapEmptyModel key).isSome = false := rfl
    have hdel_eq : mapDelModel mapEmptyModel key = mapEmptyModel := by
      funext q; unfold mapDelModel mapEmptyModel; rw [ite_self]
    sym =>
      fsteps
      all_goals ftactic => first | (exfalso; exact ‹0#64 ≠ 0› bv64_0) | skip
      ftactic =>
        rw [hok] at hQ; dsimp only at hQ; refine hQ 0 [] m rfl ?_ ?_
        · rw [hdel_eq]; exact hwf
        · unfold HashMap.At; rw [ite_eq_left rfl, sep_emp]; exact sep_cast hm (by ac_rfl)
  · have hmem := hwf; unfold HashMap.MemWf at hmem; rw [ite_eq_right htbl0] at hmem
    rcases hmem with ⟨hpow, hmin, hmax, hle_used, hload, h24c, halign, hbb, hswf⟩
    have hpos : 0 < cap := by unfold mapMinCap at hmin; omega
    have hused_lt : used < cap := by omega
    have hcap_264 : cap < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
    have hlen_264 : len < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
    have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
    have hm_hdr := hm; unfold HashMap.At at hm_hdr; rw [ite_eq_right htbl0] at hm_hdr
    sym =>
      fsteps
      all_goals ftactic => first
        | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
        | (exfalso; rename_i hc; exact htbl0 (hc.trans bv64_0.symm))
        | skip
      ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, c0MapHashSpec]
        sym =>
          fsteps_nogrp; ftactic =>
            refine wp_while_record_pure (ts := [i64, i64]) (α := Nat)
              (fun s => (BitVec.ofNat 64 (probeIdx cap key s), BitVec.ofNat 64 s, ()))
              (fun s => cap - s)
              (fun s => s ≤ cap ∧ ∀ t, t < s →
                (slots.getD (probeIdx cap key t) default).state ≠ mapEmpty ∧
                ¬ ((slots.getD (probeIdx cap key t) default).state = mapOcc ∧
                   (slots.getD (probeIdx cap key t) default).key = key))
              (fun J hJ => by
                sym => fsteps; ftactic =>
                  rw [← bv64_probe_zero hpow hcap_264 key]
                  exact hJ 0 ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero _)⟩) ?_
            intro J s ⟨hs_le, hno⟩ ih
            have hs_bv : (BitVec.ofNat 64 s).toNat = s := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            by_cases hs_lt : s < cap
            · let idx := probeIdx cap key s
              have hidx_lt : idx < cap := probeIdx_lt hpos key s
              have hmul := bv64_mul24_ofNat_eq (k := idx) (by unfold mapMaxCap at hmax; omega)
              have hm_sp := HashMap.At_split_slot htbl0 hswf.1 hidx_lt hm
              dsimp only [mapHdr] at hm_sp; rw [← hmul] at hm_sp; clear hm_hdr
              by_cases hempty : (slots.getD idx default).state = mapEmpty
              · sym =>
                  fsteps
                  all_goals ftactic => first
                    | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                    | (exfalso; rw [mapEmpty_eq_0] at hempty
                       exact ‹(slots.getD idx default).state ≠ 0› hempty)
                    | skip
                  ftactic =>
                    have hnone_k :=
                      mdl_none_of_miss hswf hs_lt hempty (fun t ht => (hno t ht).2)
                    have hok : (mdl key).isSome = false := by rw [hnone_k]; rfl
                    have hdel_eq : mapDelModel mdl key = mdl := by
                      funext q; unfold mapDelModel; by_cases hqk : q = key <;> simp [hqk, hnone_k]
                    rw [hok] at hQ; dsimp only at hQ; refine hQ len slots m rfl ?_ hm
                    rw [hdel_eq]; exact hwf
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => first
                    | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                    | (exfalso; rw [mapEmpty_eq_0] at hempty
                       exact hempty ‹(slots.getD idx default).state = 0›)
                    | skip
                  ftactic =>
                    refine wp_join_state0 (α := Unit) (fun _ m' =>
                      ¬ ((slots.getD idx default).state = mapOcc ∧
                         (slots.getD idx default).key = key) ∧ m' = m) ?_ ?_
                    · rintro Jstep _ _ ⟨hn_hit, rfl⟩
                      sym =>
                        fsteps; ftactic =>
                          rw [bv64_probe_succ hpow hcap_264 key s, bv64_add1_ofNat_eq (by omega)]
                          exact ih (s + 1) (by omega)
                            ⟨by omega, probeInv_succ hno ⟨hempty, hn_hit⟩⟩
                    · intro Jstep hJstep
                      by_cases hhit :
                          (slots.getD idx default).state = mapOcc ∧
                          (slots.getD idx default).key = key
                      · obtain ⟨hlen_pos, hswf'⟩ := SlotsModelWf_del_occ hswf hidx_lt hhit.1 hhit.2
                        have hmdl_k := mdl_some_of_occ hswf hidx_lt hhit.1
                        rw [hhit.2] at hmdl_k
                        have hsub_bv := bv64_sub1_lit_ofNat_eq hlen_pos hlen_264
                        let ns : C0MapSlot :=
                          { key := (slots.getD idx default).key,
                            val := (slots.getD idx default).val, state := mapTomb }
                        clear hm
                        sym =>
                          fsteps
                          all_goals ftactic => first
                            | (exfalso; first
                              | exact absurd (hhit.1.trans mapOcc_eq_1)
                                  ‹(slots.getD idx default).state ≠ 1›
                              | exact absurd hhit.2 ‹(slots.getD idx default).key ≠ key›)
                            | skip
                          ftactic =>
                            have his_some : (mdl key).isSome = true := by rw [hmdl_k]; rfl
                            rw [his_some] at hQ; dsimp only at hQ
                            refine hQ (len - 1) (slots.set idx ns) _ rfl ?_ ?_
                            · unfold HashMap.MemWf; rw [ite_eq_right htbl0]
                              exact ⟨hpow, hmin, hmax, by omega, hload, h24c, halign, hbb, hswf'⟩
                            · refine HashMap.At_repack_slot htbl0 hswf.1 hidx_lt (len' := len - 1)
                                (ns := ns) ?_
                              dsimp only [mapHdr, ns, mapTomb] at *
                              rw [← hmul, ← hsub_bv, bv64_2]; framecalc
                      · sym =>
                          fsteps
                          all_goals ftactic => first
                            | (exfalso; exact hhit
                                ⟨‹(slots.getD idx default).state = 1›.trans mapOcc_eq_1.symm,
                                 ‹(slots.getD idx default).key = key›⟩)
                            | (try apply hJstep () m; exact ⟨hhit, rfl⟩)
            · rcases (by omega : s = cap) with rfl
              exact False.elim (probe_cannot_exhaust hswf.1 hswf.2.2.2.1 hused_lt
                (fun t ht => (hno t ht).1))

/-- WP soundness proof for `c0_map_put`. -/
theorem c0_map_put_wp (Γ : Env) (hHash : Γ.Has "c0_map_hash" c0MapHashSpec)
    (hRehash : Γ.Has "c0_map_rehash" c0MapRehashSpec)
    (hFresh : Γ.Has "c0_map_insert_fresh" c0MapInsertFreshSpec) :
    ∀ (xs : Tup Val c0_map_put.as) (m : Mem 64) (Q : Post c0_map_put.rs) (X : XPost),
    c0MapPutSpec xs m Q X → Func.wp Γ c0_map_put.body xs m Q X := by
  dsimp [c0_map_put]
  rintro ⟨h, mPtr, key, val, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, live, tbl, len, used, cap, bufCap, slots, mdl, R, hwf, hm, hQ⟩
  unfold Func.wp c0_map_put_body
  have hmem := hwf.1
  have ⟨hlen_le_max, hcap_le_max, hlu⟩ := HashMap.MemWf_len_cap_le hmem
  have hcap_264 : cap < 2 ^ 64 := by unfold mapMaxCap at hcap_le_max; omega
  have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
  have hhdr_m := hm; unfold HashMap.At at hhdr_m
  have hmc : @BitVec.toNat 64 0x0400000000000000 = mapMaxCap := by decide
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit) (fun _ ml => mdl key = none ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) ml) ?_ ?_
    · rintro J _ ml ⟨hnone_k, hm_slow⟩; dsimp only [Blocks.get]
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun tc m' => tc.toNat ≤ (if cap = 0 then 8 else 2 * cap) ∧
          tc.toNat ≤ mapMaxCap ∧ m' = ml) ?_ ?_
      · rintro Jt tc _ ⟨htc_le, htc_max, rfl⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, live, tbl, len, used, cap, bufCap, slots, mdl, R,
            hwf, hm_slow, ?_⟩
          intro ok2 ml2 hres
          rcases hres with ⟨rfl, hoom, hm_fail⟩ |
              ⟨rfl, tbl', cap', bufCap', slots', live', ht'_nz, _, hload',
               _, hwf', _, _, hother', hm_ok⟩
          · sym =>
              fsteps; all_goals ftactic => first | (exfalso; exact absurd rfl ‹_›) | skip
              ftactic => exact Or.inl ⟨rfl, c0MapPut_rehash_fail htc_le htc_max hoom, hm_fail⟩
          · obtain ⟨hpow', hmin', hmax', hlt', h24', hal', hbb', hswf', hm_ok_hdr⟩ :=
              c0MapPut_rehash_ok_unfold ht'_nz hwf' hm_ok
            clear hm_ok hRehash hHash hwf hmem hhdr_m hcap_le_max hlu hcap_264 hcap_bv hmc
              hlen_le_max
            sym =>
              fsteps
              all_goals ftactic => first
                | (exfalso; exact ht'_nz (‹tbl' = 0›.trans bv64_0.symm)) | skip
              ftactic =>
                apply wp_call_of_spec; apply hFresh; dsimp only [vals, Arg.val]
                refine ⟨cap', len, len, slots', mdl, AllocHeapInv h poolBase poolCap live' ⋆
                  (bytes mPtr (mapHdr tbl' len len cap').toBytes ⋆ mapTail tbl' slots' bufCap' ⋆ R),
                  rfl, hpow', hmin', hmax', hlt', hnone_k, hswf', (by
                    dsimp only [mapHdr, mapTail] at hm_ok_hdr ⊢
                    exact sep_cast hm_ok_hdr (by ac_rfl)), ?_⟩
                intro slots'' ml3 hswf'' hm_ins; clear hm_ok_hdr
                have hlen1_eq := bv64_add1_lit_ofNat_eq (k := len) (by unfold mapMaxCap at *; omega)
                sym => fsteps; ftactic =>
                  apply (fun p : HashMap.Wf tbl' (len + 1) (len + 1) cap' bufCap' slots''
                      (mapPutModel mdl key val) live' ∧ (AllocHeapInv h poolBase poolCap live' ⋆
                        HashMap.At mPtr tbl' (len + 1) (len + 1) cap' bufCap' slots'' ⋆ R) _ =>
                    Or.inr ⟨rfl, tbl', len + 1, len + 1, cap', bufCap', slots'', live',
                      p.1, hother', p.2⟩)
                  refine c0MapPut_rehash_ok_pack ht'_nz hpow' hmin' hmax' hload' h24' hal'
                    hbb' (hwf'.2 ht'_nz) hswf'.1 hswf'' ?_
                  dsimp only [mapHdr, mapTail] at *; rw [← hlen1_eq]; framecalc
      · intro Jt hJt
        by_cases hcz : cap = 0
        · sym =>
            fsteps; all_goals ftactic => first
              | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega) | skip
            ftactic =>
              try apply hJt 8 ml
              change (8 : BitVec 64).toNat ≤ _ ∧ (8 : BitVec 64).toNat ≤ mapMaxCap ∧ ml = ml
              rw [show (8 : BitVec 64).toNat = 8 from rfl]
              exact ⟨by rw [ite_eq_left hcz]; decide, by unfold mapMaxCap; decide, rfl⟩
        · have hmp := hmem
          have htnz : tbl ≠ 0#64 := fun heq => by
            unfold HashMap.MemWf at hmp; rw [ite_eq_left heq] at hmp; exact hcz hmp.2.2.1
          unfold HashMap.MemWf at hmp; rw [ite_eq_right htnz] at hmp
          have hpow : IsPow2 cap := hmp.1
          have hm_slow_hdr := hm_slow; unfold HashMap.At at hm_slow_hdr
          rw [ite_eq_right htnz] at hm_slow_hdr
          sym =>
            fsteps_nogrp; all_goals ftactic => first
              | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega) | skip
            ftactic =>
              refine wp_join_state1 (t := i64) (α := BitVec 64) id
                (fun tc m' => tc.toNat ≤ 2 * cap ∧ tc.toNat ≤ mapMaxCap ∧ m' = ml) ?_ ?_
              · rintro J_1 tc _ ⟨htc_le, htc_max, rfl⟩
                sym => fsteps; ftactic =>
                  try apply hJt tc ml
                  exact ⟨by rw [ite_eq_right hcz]; exact htc_le, htc_max, rfl⟩
              · intro J_1 hJ1
                by_cases hdbl : cap ≤ (len + 1) * 2
                · by_cases hcmax : mapMaxCap ≤ cap
                  · sym =>
                      fsteps
                      all_goals ftactic => first
                        | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                        | (exfalso; rename_i hc; rw [hmc, hcap_bv] at hc; omega) | skip
                      ftactic => exact Or.inl ⟨rfl, Or.inl ⟨hcmax, hdbl⟩, hm_slow⟩
                  · have ⟨_, _, h2c_max, h2c_toNat⟩ := c0MapPut_tc_dbl hpow (Nat.lt_of_not_le hcmax)
                    sym =>
                      fsteps
                      all_goals ftactic => first
                        | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                        | (exfalso; rename_i hc; rw [hmc, hcap_bv] at hc; omega) | skip
                      ftactic =>
                        try apply hJ1 (BitVec.ofNat 64 cap * 2) ml
                        change (BitVec.ofNat 64 cap * 2).toNat ≤ 2 * cap ∧
                          (BitVec.ofNat 64 cap * 2).toNat ≤ mapMaxCap ∧ ml = ml
                        rw [h2c_toNat]; exact ⟨Nat.le_refl _, h2c_max, rfl⟩
                · sym =>
                    fsteps; all_goals ftactic => first
                      | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega) | skip
                    ftactic =>
                      try apply hJ1 (BitVec.ofNat 64 cap) ml
                      change (BitVec.ofNat 64 cap).toNat ≤ 2 * cap ∧
                        (BitVec.ofNat 64 cap).toNat ≤ mapMaxCap ∧ ml = ml
                      rw [hcap_bv]; exact ⟨by omega, hcap_le_max, rfl⟩
    · intro J hJ; clear hRehash hFresh
      by_cases htbl0 : tbl = 0#64
      · subst htbl0; have hm0 := hmem; unfold HashMap.MemWf at hm0; rw [ite_eq_left rfl] at hm0
        rcases hm0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; clear hhdr_m
        sym =>
          fsteps; all_goals ftactic => first | (exfalso; exact absurd rfl ‹_›) | skip
          ftactic => exact hJ () m ⟨rfl, hm⟩
      · have hmp := hmem; unfold HashMap.MemWf at hmp; rw [ite_eq_right htbl0] at hmp
        rcases hmp with ⟨hpow, hmin, hmax, hle_used, hload, h24c, halign, hbb, hswf⟩
        have hpos : 0 < cap := by unfold mapMinCap at hmin; omega
        have hused_lt : used < cap := by omega
        rw [ite_eq_right htbl0] at hhdr_m
        sym =>
          fsteps
          all_goals ftactic => first
            | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
            | (exfalso; rename_i hc; exact htbl0 (hc.trans bv64_0.symm)) | skip
          ftactic =>
            apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, c0MapHashSpec]
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record_break (brkTs := [i64, i64, i64]) (lpTs := [i64, i64, i64])
                (β := BitVec 64 × BitVec 64 × BitVec 64) (α := Nat × Nat)
                (fun q => (q.1, q.2.1, q.2.2, ())) (fun _ => mdl key = none) (fun _ =>
                  AllocHeapInv h poolBase poolCap live ⋆ HashMap.At mPtr tbl len used cap bufCap
                    slots) (fun p => (BitVec.ofNat 64 (probeIdx cap key p.1), BitVec.ofNat 64
                  (if p.2 < p.1 then probeIdx cap key p.2 else cap), BitVec.ofNat 64 p.1, ()))
                (fun p => cap - p.1) (putLoopInv slots cap key) (fun _ =>
                  AllocHeapInv h poolBase poolCap live ⋆ HashMap.At mPtr tbl len used cap bufCap
                    slots) R ?_ ?_ ?_
              · intro _ _ mlb hnone_br hm_br
                sym => fsteps; ftactic => first
                  | exact ⟨hnone_br, sep_cast hm_br (by ac_rfl)⟩
                  | exact hJ () mlb ⟨hnone_br, sep_cast hm_br (by ac_rfl)⟩
              · rintro B L ⟨s, st⟩ ml hB hL ⟨hs_le, hst_le, hno, htomb, hno_t⟩ hm_lp
                clear hHash hmem hhdr_m hm
                have hs_bv : (BitVec.ofNat 64 s).toNat = s := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mapMaxCap at hmax; omega)]
                by_cases hs_lt : s < cap
                · let idx := probeIdx cap key s
                  have hidx_lt : idx < cap := probeIdx_lt hpos key s
                  have hmul := bv64_mul24_ofNat_eq (k := idx) (by unfold mapMaxCap at hmax; omega)
                  have hm_lp_at : (AllocHeapInv h poolBase poolCap live ⋆
                      HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) ml :=
                    sep_cast hm_lp (by ac_rfl)
                  have hm_sp := HashMap.At_split_slot htbl0 hswf.1 hidx_lt (show
                    (HashMap.At mPtr tbl len used cap bufCap slots ⋆
                      (AllocHeapInv h poolBase poolCap live ⋆ R)) ml from
                    sep_cast hm_lp (by ac_rfl))
                  dsimp only [mapHdr] at hm_sp; rw [← hmul] at hm_sp
                  by_cases hempty : (slots.getD idx default).state = mapEmpty
                  · have hnone_k := mdl_none_of_miss hswf hs_lt hempty (fun t ht => (hno t ht).2)
                    by_cases hft : st < s
                    · let ft := probeIdx cap key st
                      have hft_lt : ft < cap := probeIdx_lt hpos key st
                      have hft_bv : (BitVec.ofNat 64 ft).toNat = ft := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hft_mul := bv64_mul24_ofNat_eq (k := ft)
                        (by unfold mapMaxCap at hmax; omega)
                      have hwf' := SlotsModelWf_insert_tomb hswf (Nat.lt_trans hft hs_lt) hnone_k
                        (htomb hft) (fun u hu => (hno u (Nat.lt_trans hu hft)).1) (v := val)
                      have hft_ne : ft ≠ idx := fun h => by
                        have := probeIdx_inj hpos key (Nat.lt_trans hft hs_lt) hs_lt h; omega
                      obtain ⟨Qrest, _, hrep2, hm_two⟩ := c0MapPut_tomb_unfold htbl0 hswf.1
                        hft_lt hidx_lt hft_ne hft_mul hmul hm_lp_at
                      have hlen1 := bv64_add1_lit_ofNat_eq (k := len)
                        (by unfold mapMaxCap at *; omega)
                      clear hm_sp hm_lp hm_lp_at; rw [ite_eq_left hft]
                      sym =>
                        fsteps_nogrp; all_goals ftactic => first
                          | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                          | (exfalso; rw [mapEmpty_eq_0] at hempty
                             exact ‹(slots.getD idx default).state ≠ 0› hempty)
                          | (exfalso; rename_i hc; rw [hft_bv, hcap_bv] at hc; omega) | skip
                        ftactic =>
                          apply (fun p : HashMap.Wf tbl (len + 1) used cap bufCap _ _ live ∧
                              (AllocHeapInv h poolBase poolCap live ⋆
                                HashMap.At mPtr tbl (len + 1) used cap bufCap _ ⋆ R) _ =>
                            Or.inr ⟨rfl, tbl, len + 1, used, cap, bufCap, _, live, p.1,
                              fun _ _ _ => rfl, p.2⟩)
                          refine c0MapPut_tomb_pack htbl0 hpow hmin hmax hload h24c halign hbb
                            hwf.2 hswf.1 hwf' hrep2 ?_
                          dsimp only [mapHdr, mapOcc, C0MapSlot.toBytes, mapTail] at *
                          rw [← hlen1, ← hft_mul, ← hmul, bv64_1]; framecalc
                    · have hft_eq : st = s := by omega
                      by_cases hfit : (used + 1) * 4 ≤ cap * 3
                      · have hwf' := SlotsModelWf_insert_empty hswf hs_lt hnone_k hempty
                          (fun t ht => (hno t ht).1) (v := val)
                        have hlen1 := bv64_add1_lit_ofNat_eq (k := len)
                          (by unfold mapMaxCap at *; omega)
                        have hused1 := bv64_add1_lit_ofNat_eq (k := used)
                          (by unfold mapMaxCap at *; omega)
                        have hu4 := bv64_used1_mul4_eq hmax hused_lt
                        have hc3 := bv64_cap_mul3_eq hmax
                        clear hm_lp hm_lp_at; rw [ite_eq_right hft]
                        sym =>
                          fsteps_nogrp; all_goals ftactic => first
                            | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                            | (exfalso; rw [mapEmpty_eq_0] at hempty
                               exact ‹(slots.getD idx default).state ≠ 0› hempty)
                            | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                            | (exfalso; rename_i hc; rw [hu4, hc3] at hc; omega) | skip
                          ftactic =>
                            apply (fun p : HashMap.Wf tbl (len + 1) (used + 1) cap bufCap _ _ live ∧
                                (AllocHeapInv h poolBase poolCap live ⋆ HashMap.At mPtr tbl
                                  (len + 1) (used + 1) cap bufCap _ ⋆ R) _ =>
                              Or.inr ⟨rfl, tbl, len + 1, used + 1, cap, bufCap, _, live, p.1,
                                fun _ _ _ => rfl, p.2⟩)
                            refine c0MapPut_slot_pack htbl0 hpow hmin hmax (by omega) hfit h24c
                              halign hbb hwf.2 hswf.1 hidx_lt hwf' ?_
                            dsimp only [mapHdr, mapOcc, C0MapSlot.toBytes, mapTail] at *
                            rw [← hlen1, ← hused1, ← hmul, bv64_1]; framecalc
                      · have hu4 := bv64_used1_mul4_eq hmax hused_lt
                        have hc3 := bv64_cap_mul3_eq hmax
                        clear hm_lp; rw [ite_eq_right hft]
                        sym =>
                          fsteps_nogrp; all_goals ftactic => first
                            | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                            | (exfalso; rw [mapEmpty_eq_0] at hempty
                               exact ‹(slots.getD idx default).state ≠ 0› hempty)
                            | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                            | (exfalso; rename_i hc; rw [hu4, hc3] at hc; omega) | skip
                          ftactic =>
                            exact hB (_, _, _) ml hnone_k (sep_cast hm_lp_at (by ac_rfl))
                  · sym =>
                      fsteps_nogrp; all_goals ftactic => first
                        | (exfalso; rename_i hc; rw [hs_bv, hcap_bv] at hc; omega)
                        | (exfalso; rw [mapEmpty_eq_0] at hempty
                           exact hempty ‹(slots.getD idx default).state = 0›) | skip
                      ftactic =>
                        refine wp_join_state0 (α := Unit) (fun _ m' =>
                          ¬ ((slots.getD idx default).state = mapOcc ∧
                             (slots.getD idx default).key = key) ∧ ml = m') ?_ ?_
                        · rintro Jstep _ m' ⟨hhit, rfl⟩
                          let st' := nextTombStep s st (slots.getD idx default).state
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_join_state1 (t := i64) (α := Nat)
                              (fun u => BitVec.ofNat 64
                                (if u < s + 1 then probeIdx cap key u else cap))
                              (fun u m' => u = st' ∧ ml = m') ?_ ?_
                            · rintro Js u m' ⟨rfl, rfl⟩
                              sym => fsteps; ftactic =>
                                rw [bv64_probe_succ hpow hcap_264 key s,
                                  bv64_add1_ofNat_eq (by omega)]
                                exact hL (s + 1, st') ml (by omega)
                                  (putLoopInv_succ hs_lt hst_le hno htomb hno_t hempty hhit) hm_lp
                            · intro Js hJs
                              clear hB hL hm_lp hm_lp_at hm_sp hwf hswf hno htomb hno_t
                              by_cases hp : st < s
                              · have hlt_ft := probeIdx_lt hpos key st
                                have hft_bv : (BitVec.ofNat 64 (probeIdx cap key st)).toNat =
                                    probeIdx cap key st := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                have hdone_js := hJs st' ml ⟨rfl, rfl⟩
                                simp only [st', nextTombStep, ite_eq_left hp,
                                  ite_eq_left (Nat.lt_succ_of_lt hp)] at hdone_js
                                rw [ite_eq_left hp]
                                sym =>
                                  fsteps_nogrp; all_goals ftactic => first
                                    | (exfalso; rename_i hc; rw [hft_bv, hcap_bv] at hc; omega)
                                    | exact hdone_js
                              · rw [ite_eq_right hp]
                                by_cases ht : (slots.getD idx default).state = mapTomb
                                · have hdone_js := hJs st' ml ⟨rfl, rfl⟩
                                  simp only [st', nextTombStep, ite_eq_right hp, ite_eq_left ht,
                                    ite_eq_left (Nat.lt_succ_self s)] at hdone_js
                                  sym =>
                                    fsteps_nogrp; all_goals ftactic => first
                                      | (exfalso; rw [mapTomb_eq_2] at ht
                                         exact ‹(slots.getD idx default).state ≠ 2› ht)
                                      | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                                      | exact hdone_js
                                · have hdone_js := hJs st' ml ⟨rfl, rfl⟩
                                  simp only [st', nextTombStep, ite_eq_right hp, ite_eq_right ht,
                                    ite_eq_right (Nat.lt_irrefl (s + 1))] at hdone_js
                                  sym =>
                                    fsteps_nogrp; all_goals ftactic => first
                                      | (exfalso; rw [mapTomb_eq_2] at ht
                                         exact ht ‹(slots.getD idx default).state = 2›)
                                      | (exfalso; rename_i hc; rw [hcap_bv] at hc; omega)
                                      | exact hdone_js
                        · intro Jstep hJstep
                          by_cases hhit : (slots.getD idx default).state = mapOcc ∧
                              (slots.getD idx default).key = key
                          · have hwf' :=
                              SlotsModelWf_update_occ hswf hidx_lt hhit.1 hhit.2 (v := val)
                            have hhit1 : (slots.getD idx default).state = 1 := by
                              have h1 := hhit.1; dsimp only [mapOcc] at h1; exact h1.trans bv64_1
                            have hhit2 : (slots.getD idx default).key = key := hhit.2
                            clear hm_lp hm_lp_at
                            sym =>
                              fsteps_nogrp
                              all_goals ftactic => first
                                | (exfalso; first
                                  | exact absurd hhit1 ‹(slots.getD idx default).state ≠ 1›
                                  | exact absurd hhit2 ‹(slots.getD idx default).key ≠ key›)
                                | skip
                              ftactic =>
                                apply (fun p : HashMap.Wf tbl len used cap bufCap _ _ live ∧
                                    (AllocHeapInv h poolBase poolCap live ⋆ HashMap.At mPtr tbl
                                      len used cap bufCap _ ⋆ R) _ =>
                                  Or.inr ⟨rfl, tbl, len, used, cap, bufCap, _, live, p.1,
                                    fun _ _ _ => rfl, p.2⟩)
                                refine c0MapPut_slot_pack htbl0 hpow hmin hmax hle_used hload h24c
                                  halign hbb hwf.2 hswf.1 hidx_lt hwf' ?_
                                dsimp only [mapHdr, C0MapSlot.toBytes, mapTail] at *
                                rw [← hmul]; framecalc
                          · clear hm_lp hm_lp_at
                            sym =>
                              fsteps_nogrp
                              all_goals ftactic => first
                                | (exfalso; exact hhit
                                    ⟨‹(slots.getD idx default).state = 1›.trans mapOcc_eq_1.symm,
                                     ‹(slots.getD idx default).key = key›⟩)
                                | (apply hJstep () ml; exact ⟨hhit, rfl⟩)
                · rcases (by omega : s = cap) with rfl
                  exact False.elim (probe_cannot_exhaust hswf.1 hswf.2.2.2.1 hused_lt
                    (fun _ h => (hno _ h).1))
              · intro B L hB hL
                sym => fsteps; ftactic =>
                  rw [← bv64_probe_zero hpow hcap_264 key]
                  exact hL (0, 0) m ⟨Nat.zero_le _, Nat.le_refl _,
                    fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _),
                    fun _ h => absurd h (Nat.not_lt_zero _)⟩ (sep_cast hm (by ac_rfl))

/-- Canonical segment certificate for `c0_map_fns` (`8` functions). -/
theorem c0MapSegCert : SegCert allocSpecs c0_map_fns specs := by
  intro Γ hAlloc hMap; have hSlab := (Env.Sat.append_iff.mp hAlloc).2
  dsimp only [TableImpl, c0_map_fns, specs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, c0_map_hash_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_insert_fresh_wp Γ
    (has_c0_map_hash hMap)⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_rehash_wp Γ (has_c0_malloc hSlab)
    (has_c0_free hSlab) (has_c0_map_insert_fresh hMap)⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_init_wp Γ
    (has_c0_map_rehash hMap)⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_free_wp Γ (has_c0_free hSlab)⟩,
    ⟨⟨rfl, rfl, rfl⟩, c0_map_get_wp Γ (has_c0_map_hash hMap)⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_del_wp Γ
    (has_c0_map_hash hMap)⟩, ⟨⟨rfl, rfl, rfl⟩, c0_map_put_wp Γ (has_c0_map_hash hMap)
    (has_c0_map_rehash hMap) (has_c0_map_insert_fresh hMap)⟩, trivial⟩

end

end LeanQbe.T.Std.Containers.Proofs.HashMap
