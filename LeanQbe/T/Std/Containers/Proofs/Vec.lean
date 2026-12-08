/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.Vec
public import LeanQbe.T.Std.Containers.Spec.Vec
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
meta import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proofs for `Vec` (`Std/Containers/Proofs/Vec.lean`)

FrameCalc WP proofs (`framecalc.check true`, `<= std3`) for all `7` dynamic-vector functions:
1. `c0_vec_init_wp` (`c0VecInitSpec`)
2. `c0_vec_free_wp` (`c0VecFreeSpec`)
3. `c0_vec_reserve_wp` (`c0VecReserveSpec`)
4. `c0_vec_push_wp` (`c0VecPushSpec`)
5. `c0_vec_pop_wp` (`c0VecPopSpec`)
6. `c0_vec_get_wp` (`c0VecGetSpec`)
7. `c0_vec_set_wp` (`c0VecSetSpec`)
and segment certificate `c0VecSegCert : SegCert Spec.Slab.allocSpecs c0_vec_fns Spec.Vec.specs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.Vec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.Vec
open LeanQbe.T.Std.Containers.Spec.Vec

/-! ## 1. Pure Growth & Spatial Array/Slack Helpers -/

private theorem vecMaxCap_toNat : (0x0FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = vecMaxCap := by
  decide

private theorem vecHalfCap_toNat : (0x07FFFFFFFFFFFFFF#64 : BitVec 64).toNat = vecHalfCap := by
  decide

private theorem bv64_mul8_eq {k : BitVec 64} (_hk : 8 * k.toNat < 2 ^ 64) :
    k * 8#64 = BitVec.ofNat 64 (8 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_mul8_ofNat_eq {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  have hk2 : k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, Nat.mul_comm]

/-- Pure geometric growth recursion matching `c0_vec_reserve`'s doubling loop. -/
private def vecGrowLoop (cur need : Nat) : Nat :=
  if h1 : need ≤ cur then cur
  else if cur = 0 then need
  else if vecHalfCap < cur then need
  else vecGrowLoop (2 * cur) need
termination_by vecHalfCap + 1 - cur
decreasing_by
  have : cur < need := Nat.lt_of_not_le h1
  have : 0 < cur := Nat.pos_of_ne_zero ‹cur ≠ 0›
  have : cur ≤ vecHalfCap := Nat.le_of_not_lt ‹¬ vecHalfCap < cur›
  omega

private theorem vecGrowLoop_ge {cur need : Nat} (h : need ≤ cur) :
    vecGrowLoop cur need = cur := by
  unfold vecGrowLoop; simp [h]

private theorem vecGrowLoop_half {cur need : Nat} (h1 : cur < need) (h2 : vecHalfCap < cur) :
    vecGrowLoop cur need = need := by
  unfold vecGrowLoop
  have h1' : ¬ need ≤ cur := Nat.not_le_of_lt h1
  have h0 : cur ≠ 0 := by unfold vecHalfCap at h2; omega
  simp [h1', h0, h2]

private theorem vecGrowLoop_step {cur need : Nat}
    (h1 : cur < need) (hpos : 0 < cur) (h2 : cur ≤ vecHalfCap) :
    vecGrowLoop cur need = vecGrowLoop (2 * cur) need := by
  conv => lhs; unfold vecGrowLoop
  have h1' : ¬ need ≤ cur := Nat.not_le_of_lt h1
  have h0 : cur ≠ 0 := Nat.ne_of_gt hpos
  have h2' : ¬ vecHalfCap < cur := Nat.not_lt_of_le h2
  simp [h1', h0, h2']

private theorem vecGrowLoop_bounds_aux :
    ∀ (n cur need : Nat), vecHalfCap + 1 - cur ≤ n → 0 < cur → cur ≤ vecMaxCap →
    need ≤ vecMaxCap →
    cur ≤ vecGrowLoop cur need ∧
    need ≤ vecGrowLoop cur need ∧
    vecGrowLoop cur need ≤ vecMaxCap ∧
    vecGrowLoop cur need ≤ max cur (2 * need)
  | 0, cur, need, hn, _, hcur_le, hneed => by
      have h2 : vecHalfCap < cur := by omega
      by_cases h1 : need ≤ cur
      · rw [vecGrowLoop_ge h1]
        exact ⟨Nat.le_refl _, h1, hcur_le, Nat.le_max_left _ _⟩
      · have hlt : cur < need := Nat.lt_of_not_le h1
        rw [vecGrowLoop_half hlt h2]
        exact ⟨Nat.le_of_lt hlt, Nat.le_refl _, hneed,
          Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
  | n + 1, cur, need, hn, hcur_pos, hcur_le, hneed => by
      by_cases h1 : need ≤ cur
      · rw [vecGrowLoop_ge h1]
        exact ⟨Nat.le_refl _, h1, hcur_le, Nat.le_max_left _ _⟩
      · have hlt : cur < need := Nat.lt_of_not_le h1
        by_cases h2 : vecHalfCap < cur
        · rw [vecGrowLoop_half hlt h2]
          exact ⟨Nat.le_of_lt hlt, Nat.le_refl _, hneed,
            Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
        · have h2' : cur ≤ vecHalfCap := Nat.le_of_not_lt h2
          rw [vecGrowLoop_step hlt hcur_pos h2']
          have h2cur_le : 2 * cur ≤ vecMaxCap := by unfold vecHalfCap vecMaxCap at *; omega
          obtain ⟨hb1, hb2, hb3, hb4⟩ :=
            vecGrowLoop_bounds_aux n (2 * cur) need (by omega) (by omega) h2cur_le hneed
          have hb4' : vecGrowLoop (2 * cur) need ≤ max cur (2 * need) := by omega
          exact ⟨by omega, hb2, hb3, hb4'⟩

private theorem vecGrowLoop_bounds {cur need : Nat}
    (hcur_pos : 0 < cur) (hcur_le : cur ≤ vecMaxCap) (hneed : need ≤ vecMaxCap) :
    cur ≤ vecGrowLoop cur need ∧
    need ≤ vecGrowLoop cur need ∧
    vecGrowLoop cur need ≤ vecMaxCap ∧
    vecGrowLoop cur need ≤ max cur (2 * need) :=
  vecGrowLoop_bounds_aux (vecHalfCap + 1 - cur) cur need (Nat.le_refl _)
    hcur_pos hcur_le hneed

private theorem array64_isArray : IsArray 8 cell64 array64 :=
  ⟨fun a => by rw [array64_eq_array, array_nil], fun a x xs => by
    rw [array64_eq_array, array_cons, cell64_eq_cell, ← array64_eq_array]; rfl⟩

private theorem array64_split_idx (buf : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k < xs.length) :
    array64 buf xs =
      (cell64 (buf + BitVec.ofNat 64 (8 * k)) xs[k] ⋆
        (array64 buf (xs.take k) ⋆
          array64 (buf + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_mul buf xs k hk

private theorem array64_set_idx (buf : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64)
    (k : Nat) (hk : k < xs.length) :
    array64 buf (xs.set k v) =
      (cell64 (buf + BitVec.ofNat 64 (8 * k)) v ⋆
        (array64 buf (xs.take k) ⋆
          array64 (buf + BitVec.ofNat 64 (8 * k + 8)) (xs.drop (k + 1)))) :=
  array64_isArray.split_replace_mul buf xs v k hk

private theorem array64_append_one (buf : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64) :
    array64 buf (xs ++ [v]) =
      (array64 buf xs ⋆ cell64 (buf + BitVec.ofNat 64 (8 * xs.length)) v) := by
  rw [array64_isArray.append, array64_isArray.cons, array64_isArray.nil, sep_emp]

private theorem list_dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (hne : xs ≠ []), xs.dropLast ++ [xs.getLast hne] = xs
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | x :: y :: t, _ => by
      have hrec := list_dropLast_append_getLast (y :: t) (List.cons_ne_nil _ _)
      change x :: ((y :: t).dropLast ++ [(y :: t).getLast (List.cons_ne_nil _ _)]) = x :: y :: t
      rw [hrec]

private theorem array64_dropLast_last {buf : BitVec 64} {xs : List (BitVec 64)}
    (hne : xs ≠ []) :
    array64 buf xs =
      (array64 buf xs.dropLast ⋆
        cell64 (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) (xs.getLast hne)) := by
  have hdl : xs = xs.dropLast ++ [xs.getLast hne] := (list_dropLast_append_getLast xs hne).symm
  conv => lhs; rw [hdl]
  rw [array64_append_one, List.length_dropLast]

private theorem cell64_to_region (a v : BitVec 64) :
    ∀ m, cell64 a v m → region a 8 m := by
  intro m hm
  have heq : cell64 a v = bytes a (Int.toBytes 8 v.toInt) := by
    rw [cell64_eq_cell]
    have hk : (i64 : Ty).bytes = 8 := rfl
    unfold cell bytes; dsimp only [toBits]; rw [hk, BitVec.setWidth_eq]
  rw [heq] at hm
  have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
  simpa [hlen] using bytes_to_region hm

private theorem vec_carve_slot {buf : BitVec 64} {cap bufCap : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmem : Vec.MemWf buf cap bufCap xs) (hb : buf ≠ 0#64) (hlt : xs.length < cap)
    (hm : (region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 ∧
      (bytes (buf + BitVec.ofNat 64 (8 * xs.length)) bs ⋆
        region (buf + BitVec.ofNat 64 (8 * (xs.length + 1))) (bufCap - 8 * (xs.length + 1)) ⋆
        R) m := by
  have hrf := hmem
  rcases hrf with ⟨_, _, hrest⟩
  rw [ite_eq_right hb] at hrest
  rcases hrest with ⟨_, h8c, _, hfit⟩
  have hsp :
      region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) =
        (region (buf + BitVec.ofNat 64 (8 * xs.length)) 8 ⋆
         region (buf + BitVec.ofNat 64 (8 * (xs.length + 1))) (bufCap - 8 * (xs.length + 1))) := by
    have h1 := region_split_eq (a := buf + BitVec.ofNat 64 (8 * xs.length)) (n1 := 8)
      (n2 := bufCap - 8 * (xs.length + 1)) (n := bufCap - 8 * xs.length)
      (by omega) (by omega)
    rw [ptr_add_ofNat_assoc, show 8 * xs.length + 8 = 8 * (xs.length + 1) by omega] at h1
    exact h1
  rw [hsp] at hm
  have h8 : 8 ≤ 2 ^ 64 := by decide
  have hm1 : (region (buf + BitVec.ofNat 64 (8 * xs.length)) 8 ⋆
      (region (buf + BitVec.ofNat 64 (8 * (xs.length + 1))) (bufCap - 8 * (xs.length + 1)) ⋆
        R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨bs, hlen, hm_ba⟩ := region_to_byteArr_frame h8 hm1
  have hbs8 : bs.length ≤ 2 ^ 64 := by omega
  rw [byteArr_eq_bytes _ bs hbs8] at hm_ba
  exact ⟨bs, hlen, sep_cast hm_ba (by ac_rfl)⟩

private theorem vec_pop_repack {buf : BitVec 64} {cap bufCap : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 64) (hne : xs ≠ [])
    (hmem : Vec.MemWf buf cap bufCap xs) (hb : buf ≠ 0#64)
    (hm : (bytes v
      ({ data := buf, len := BitVec.ofNat 64 (xs.length - 1),
         cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
      array64 buf xs.dropLast ⋆
      cell64 (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) (xs.getLast hne) ⋆
      region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) ⋆ R) m) :
    (Vec.At v buf cap bufCap xs.dropLast ⋆ R) m := by
  have hrf := hmem
  rcases hrf with ⟨hle, _, hrest⟩
  rw [ite_eq_right hb] at hrest
  rcases hrest with ⟨_, h8c, _, hfit⟩
  have hpos : 0 < xs.length :=
    Nat.pos_of_ne_zero (fun hz => hne (List.eq_nil_of_length_eq_zero hz))
  have hm1 : (cell64 (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) (xs.getLast hne) ⋆
      (region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) ⋆
        (bytes v
            ({ data := buf, len := BitVec.ofNat 64 (xs.length - 1),
               cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
          array64 buf xs.dropLast ⋆ R))) m :=
    sep_cast hm (by ac_rfl)
  have hm_reg : ((region (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) 8 ⋆
      region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) ⋆
      (bytes v
          ({ data := buf, len := BitVec.ofNat 64 (xs.length - 1),
             cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
        array64 buf xs.dropLast ⋆ R)) m :=
    sep_cast (sep_mono (cell64_to_region _ (xs.getLast hne)) hm1) (by ac_rfl)
  have hmerge :
      (region (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) 8 ⋆
       region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) =
      region (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) (bufCap - 8 * (xs.length - 1)) := by
    exact region_merge_of_sum
      (a := buf + BitVec.ofNat 64 (8 * (xs.length - 1)))
      (p := buf + BitVec.ofNat 64 (8 * xs.length))
      (n1 := 8) (n2 := bufCap - 8 * xs.length) (n := bufCap - 8 * (xs.length - 1))
      (by rw [ptr_add_ofNat_assoc, show 8 * (xs.length - 1) + 8 = 8 * xs.length by omega])
      (by omega) (by omega)
  rw [hmerge] at hm_reg
  unfold Vec.At
  rw [ite_eq_right hb, List.length_dropLast]
  exact sep_cast hm_reg (by ac_rfl)

private theorem Vec.At_to_hdr_region {v buf : BitVec 64} {cap bufCap : Nat}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : Vec.MemWf buf cap bufCap xs) (hb : buf ≠ 0#64)
    (hm : (Vec.At v buf cap bufCap xs ⋆ R) m) :
    (bytes v
      ({ data := buf, len := BitVec.ofNat 64 xs.length,
         cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
      region buf bufCap ⋆ R) m := by
  obtain ⟨bs, hlen, _, hm_bytes⟩ := Vec.At_to_bytes hwf hb hm
  have hm1 : (bytes buf bs ⋆
      (bytes v ({ data := buf, len := BitVec.ofNat 64 xs.length,
                  cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆ R)) m :=
    sep_cast hm_bytes (by ac_rfl)
  have h1 := sep_mono (fun _ h => bytes_to_region h) hm1
  rw [hlen] at h1
  exact sep_cast h1 (by ac_rfl)

public section

/-! ## 2. Function WP Proofs -/

/-- WP soundness proof for `c0_vec_init`. -/
theorem c0_vec_init_wp (Γ : Env) (hMalloc : Γ.Has "c0_malloc" c0MallocSpec) :
    ∀ (xs : Tup Val c0_vec_init.as) (m : Mem 64) (Q : Post c0_vec_init.rs) (X : XPost),
    c0VecInitSpec xs m Q X → Func.wp Γ c0_vec_init.body xs m Q X := by
  dsimp [c0_vec_init]
  rintro ⟨h, v, initCap, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hm_reg, hQ⟩
  have h24 : region v vecHdrBytes = region v 24 := rfl
  have hm_reg2 : (region v 24 ⋆ (AllocHeapInv h poolBase poolCap live ⋆ R)) m := by
    rw [← h24]
    exact sep_cast hm_reg (by ac_rfl)
  obtain ⟨v0, hm_v⟩ := C0Vec.of_region_frame hm_reg2
  clear hm_reg hm_reg2 h24
  unfold Func.wp c0_vec_init_body
  by_cases h0 : initCap = 0#64
  · subst h0
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | exact False.elim (by contradiction)
        | (refine Or.inr ⟨rfl, Nat.zero_le _, 0#64, 0, live, ?_, ?_, fun _ _ => rfl, ?_⟩
           · exact ⟨⟨Nat.le_refl _, Nat.zero_le _, by simp⟩, fun hz => absurd rfl hz⟩
           · simp
           · unfold Vec.At; simp only [↓reduceIte, List.length_nil, sep_emp]
             exact sep_cast ‹_› (by ac_rfl))
  · by_cases hmax : vecMaxCap < initCap.toNat
    · have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact False.elim (h0 (‹initCap = 0›.trans rfl))
          | (simp only [hmv] at *; exact False.elim (by omega))
          | (refine Or.inl ⟨rfl, Or.inl hmax, ?_⟩
             unfold Vec.At; simp only [↓reduceIte, List.length_nil, sep_emp]
             exact sep_cast ‹_› (by ac_rfl))
    · have hcap_pos : 0 < initCap.toNat := by
        have : initCap.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      have hcap_le : initCap.toNat ≤ vecMaxCap := Nat.le_of_not_lt hmax
      have hfit8 : 8 * initCap.toNat < 2 ^ 64 := by unfold vecMaxCap at hcap_le; omega
      have hmul8 : initCap * 8#64 = BitVec.ofNat 64 (8 * initCap.toNat) := bv64_mul8_eq hfit8
      have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact False.elim (h0 (by assumption))
          | (simp only [hmv] at *; exact False.elim (by omega))
          | (apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
             refine ⟨poolBase, poolCap, live,
               bytes v ({ data := 0#64, len := 0#64, cap := 0#64 } : C0Vec).toBytes ⋆ R,
               sep_cast ‹_› (by ac_rfl), ?_⟩
             intro buf ml hmal
             have hmul_toNat : (initCap * 8).toNat = initCap.toNat * 8 := by
               have h8eq : initCap * (8 : BitVec 64) = BitVec.ofNat 64 (8 * initCap.toNat) := hmul8
               rw [h8eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit8, Nat.mul_comm]
             rcases hmal with ⟨rfl, hoom, hm_oom⟩ |
                 ⟨bufCap, hbnz, hba16, h8le, _, _, h16c, hbb, hnone, hm_buf⟩
             · sym =>
                 fsteps_nogrp
                 all_goals ftactic =>
                   first
                   | exact False.elim (by contradiction)
                   | (rw [hmul_toNat] at hoom
                      refine Or.inl ⟨rfl, Or.inr ⟨hcap_pos, hcap_le, hoom⟩, ?_⟩
                      unfold Vec.At; simp only [↓reduceIte, List.length_nil, sep_emp]
                      exact sep_cast hm_oom (by ac_rfl))
             · rw [hmul_toNat] at h8le
               have hwf' :
                   Vec.Wf buf initCap.toNat bufCap [] (AllocMap.insert live buf bufCap) := by
                 refine ⟨⟨Nat.zero_le _, hcap_le, ?_⟩, fun _ => AllocMap.insert_self _ _ _⟩
                 rw [ite_eq_right hbnz]
                 exact ⟨hcap_pos, by omega, by omega, hbb⟩
               sym =>
                 fsteps_nogrp
                 all_goals ftactic =>
                   first
                   | exact False.elim (hbnz (‹buf = 0›.trans rfl))
                   | exact False.elim (by contradiction)
                   | (refine Or.inr ⟨rfl, hcap_le, buf, bufCap,
                        AllocMap.insert live buf bufCap, hwf',
                        by rw [ite_eq_right h0]; exact ⟨hbnz, hnone, rfl⟩,
                        fun q hq => AllocMap.insert_ne live hq bufCap, ?_⟩
                      unfold Vec.At
                      rw [ite_eq_right hbnz]
                      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                        array64_isArray.nil, emp_sep]
                      have hzero : buf + BitVec.ofNat 64 0 = buf := by
                        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
                      have hinit_bv : BitVec.ofNat 64 initCap.toNat = initCap := by
                        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                      rw [hzero, hinit_bv]
                      framecalc))

/-- WP soundness proof for `c0_vec_free`. -/
theorem c0_vec_free_wp (Γ : Env) (hFree : Γ.Has "c0_free" c0FreeSpec) :
    ∀ (xs : Tup Val c0_vec_free.as) (m : Mem 64) (Q : Post c0_vec_free.rs) (X : XPost),
    c0VecFreeSpec xs m Q X → Func.wp Γ c0_vec_free.body xs m Q X := by
  dsimp [c0_vec_free]
  rintro ⟨h, v, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_free_body
  by_cases hb : buf = 0#64
  · rcases hwf.1 with ⟨_, _, hrest⟩
    rw [ite_eq_left hb] at hrest
    rcases hrest with ⟨rfl, rfl, rfl⟩
    subst hb
    unfold Vec.At at hm
    simp only [↓reduceIte, sep_emp, List.length_nil] at hm
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live,
          bytes v ({ data := 0#64, len := 0#64, cap := 0#64 } : C0Vec).toBytes ⋆ R, ?_⟩
        simp only [↓reduceIte]
        refine ⟨sep_cast hm (by ac_rfl), fun m' hm' => ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨fun _ _ => rfl, ?_⟩
            simp only [↓reduceIte]
            unfold Vec.At; simp only [↓reduceIte, sep_emp, List.length_nil]
            exact sep_cast ‹_› (by ac_rfl)
  · have hm_at : (Vec.At v buf cap bufCap xs ⋆
        (AllocHeapInv h poolBase poolCap live ⋆ R)) m := sep_cast hm (by ac_rfl)
    have hm_reg := Vec.At_to_hdr_region hwf.1 hb hm_at
    have hlive_buf : live buf = some bufCap := hwf.2 hb
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live,
          bytes v ({ data := buf, len := BitVec.ofNat 64 xs.length,
                     cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆ R, ?_⟩
        rw [ite_eq_right hb]
        refine ⟨bufCap, hlive_buf, sep_cast hm_reg (by ac_rfl), fun m' hm' => ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [ite_eq_right hb]
            refine ⟨fun q hq => AllocMap.erase_ne _ hq, ?_⟩
            unfold Vec.At; simp only [↓reduceIte, sep_emp, List.length_nil]
            exact sep_cast ‹_› (by ac_rfl)

/-- Shared success epilogue after `c0_realloc(h, buf, newCap * 8)` in `c0_vec_reserve`. -/
private theorem c0_vec_reserve_ok {buf newBuf : BitVec 64}
    {cap bufCap need newCap newBufCap : Nat} {xs : List (BitVec 64)} {live : AllocMap}
    (hmem : Vec.MemWf buf cap bufCap xs) (_hb_neq : cap < newCap)
    (hneed_le : newCap ≤ vecMaxCap) (_hneed_ge : need ≤ newCap) (_hcap_le : cap ≤ newCap)
    (hnew_pos : 0 < newCap)
    (hbnz : newBuf ≠ 0#64) (_hba16 : newBuf.toNat % 16 = 0) (h8le : 8 * newCap ≤ newBufCap)
    (hbb : newBuf.toNat + newBufCap < 2 ^ 64)
    (hlive : (if buf = 0#64 then live else live.erase buf) newBuf = none) :
    Vec.Wf newBuf newCap newBufCap xs (vecReallocLive live buf newBuf newBufCap) ∧
    (newBuf = buf ∨ live newBuf = none) := by
  refine ⟨⟨⟨by have := hmem.1; omega, hneed_le, ?_⟩, ?_⟩, ?_⟩
  · rw [ite_eq_right hbnz]
    exact ⟨hnew_pos, h8le, by omega, hbb⟩
  · intro _
    unfold vecReallocLive
    exact AllocMap.insert_self _ _ _
  · by_cases hbuf0 : buf = 0#64
    · rw [ite_eq_left hbuf0] at hlive
      exact Or.inr hlive
    · by_cases hsame : newBuf = buf
      · exact Or.inl hsame
      · rw [ite_eq_right hbuf0, AllocMap.erase_ne _ hsame] at hlive
        exact Or.inr hlive

/-- WP soundness proof for `c0_vec_reserve`. -/
theorem c0_vec_reserve_wp (Γ : Env) (hRealloc : Γ.Has "c0_realloc" c0ReallocSpec) :
    ∀ (xs : Tup Val c0_vec_reserve.as) (m : Mem 64) (Q : Post c0_vec_reserve.rs) (X : XPost),
    c0VecReserveSpec xs m Q X → Func.wp Γ c0_vec_reserve.body xs m Q X := by
  dsimp [c0_vec_reserve]
  rintro ⟨h, v, needCap, ⟨⟩⟩ m Q X
    ⟨poolBase, poolCap, live, buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_reserve_body
  have hmem := hwf.1
  have hcap_le_max : cap ≤ vecMaxCap := hmem.2.1
  have hlen_le_cap : xs.length ≤ cap := hmem.1
  have hcap_264 : cap < 2 ^ 64 := by unfold vecMaxCap at hcap_le_max; omega
  have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
  have hm_hdr : (bytes v
      ({ data := buf, len := BitVec.ofNat 64 xs.length,
         cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
      ((if buf = 0#64 then emp
        else array64 buf xs ⋆
          region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) ⋆
        AllocHeapInv h poolBase poolCap live ⋆ R)) m := by
    unfold Vec.At at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  by_cases hfit : needCap.toNat ≤ cap
  · sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hcap_bv] at *; omega)
        | (refine Or.inr ⟨rfl, by omega, buf, cap, bufCap, live, hfit, Nat.le_refl _,
             Nat.le_max_left _ _, hwf, by rw [ite_eq_left hfit]; exact ⟨rfl, rfl, rfl, rfl⟩,
             fun _ _ _ => rfl, ?_⟩
           unfold Vec.At; exact sep_cast ‹_› (by ac_rfl))
  · have hlt : cap < needCap.toNat := Nat.lt_of_not_le hfit
    by_cases hmax : vecMaxCap < needCap.toNat
    · have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact False.elim (by rw [hcap_bv] at *; omega)
          | (simp only [hmv] at *; exact False.elim (by omega))
          | (refine Or.inl ⟨rfl, Or.inl hmax, ?_⟩
             unfold Vec.At; exact sep_cast ‹_› (by ac_rfl))
    · have hneed_le : needCap.toNat ≤ vecMaxCap := Nat.le_of_not_lt hmax
      have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
      have hhalf : @BitVec.toNat 64 0x07FFFFFFFFFFFFFF = vecHalfCap := by decide
      let nc0 : Nat := if cap = 0 then 8 else cap
      have hnc0_pos : 0 < nc0 := by dsimp [nc0]; split <;> omega
      have hnc0_le : nc0 ≤ vecMaxCap := by
        dsimp [nc0]; unfold vecMaxCap at *; split <;> omega
      have ⟨hloop_ge0, hloop_need, hloop_max, hloop_2x⟩ :=
        vecGrowLoop_bounds hnc0_pos hnc0_le hneed_le
      let newCap : Nat := vecGrowLoop nc0 needCap.toNat
      have hnew_lt : cap < newCap := Nat.lt_of_lt_of_le hlt hloop_need
      have hnew_264 : newCap < 2 ^ 64 := by unfold vecMaxCap at hloop_max; omega
      have hnew_8_264 : 8 * newCap < 2 ^ 64 := by unfold vecMaxCap at hloop_max; omega
      have hnew_2x_max : newCap ≤ max 8 (2 * needCap.toNat) := by
        dsimp [newCap, nc0] at hloop_2x ⊢
        by_cases hcz : cap = 0
        · simp only [hcz, ↓reduceIte] at hloop_2x ⊢
          omega
        · simp only [hcz, ↓reduceIte] at hloop_2x ⊢
          have : cap < needCap.toNat := hlt
          omega
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact False.elim (by rw [hcap_bv] at *; omega)
          | (simp only [hmv] at *; exact False.elim (by omega))
          | (refine wp_join_state1 (fun x => x) (fun x m' => x = BitVec.ofNat 64 nc0 ∧ m' = m) ?_ ?_
             · rintro J1 _ m' ⟨rfl, rfl⟩
               sym =>
                 fsteps_nogrp
                 ftactic =>
                   refine wp_while_record_break
                     (brkTs := [i64]) (lpTs := [i64]) (β := Unit) (α := Nat)
                     (fun _ => (BitVec.ofNat 64 newCap, ()))
                     (fun _ => True)
                     (fun _ => bytes v
                       ({ data := buf, len := BitVec.ofNat 64 xs.length,
                          cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
                       (if buf = 0#64 then emp
                        else array64 buf xs ⋆
                          region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) ⋆
                       AllocHeapInv h poolBase poolCap live)
                     (fun cur => (BitVec.ofNat 64 cur, ()))
                     (fun cur => needCap.toNat - cur)
                     (fun cur => 0 < cur ∧ cur ≤ newCap ∧ vecGrowLoop cur needCap.toNat = newCap)
                     (fun cur => bytes v
                       ({ data := buf, len := BitVec.ofNat 64 xs.length,
                          cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
                       (if buf = 0#64 then emp
                        else array64 buf xs ⋆
                          region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) ⋆
                       AllocHeapInv h poolBase poolCap live)
                     R
                     ?_ ?_ ?_
                   · intro B _ ml _ hm_after
                     have hmul_new : BitVec.ofNat 64 newCap * 8#64 = BitVec.ofNat 64 (8 * newCap) :=
                       bv64_mul8_ofNat_eq hnew_8_264
                     have hmul_toNat : (BitVec.ofNat 64 newCap * 8).toNat = newCap * 8 := by
                       have h1 : BitVec.ofNat 64 newCap * (8 : BitVec 64) =
                           BitVec.ofNat 64 (8 * newCap) := hmul_new
                       rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_8_264, Nat.mul_comm]
                     by_cases hb0 : buf = 0#64
                     · have hmem0 := hmem
                       rcases hmem0 with ⟨_, _, hrest⟩
                       rw [ite_eq_left hb0] at hrest
                       rcases hrest with ⟨rfl, rfl, rfl⟩
                       simp only [hb0, ↓reduceIte, List.length_nil] at hm_after
                       sym =>
                         fsteps_nogrp
                         ftactic =>
                           apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                           dsimp only [c0ReallocSpec]
                           rw [ite_eq_left rfl]
                           refine ⟨poolBase, poolCap, live, bytes v
                             ({ data := 0#64, len := BitVec.ofNat 64 0,
                                cap := BitVec.ofNat 64 0 } : C0Vec).toBytes ⋆ R,
                             sep_cast hm_after (by ac_rfl), ?_⟩
                           intro p2 ml2 hmal
                           rcases hmal with ⟨rfl, hoom, hm_oom⟩ |
                               ⟨newBufCap, hp2nz, hp2a16, h8new, _, _, h16new, hp2bb, hnone, hm_new⟩
                           · sym =>
                               fsteps_nogrp
                               all_goals ftactic =>
                                 first
                                 | exact False.elim (by contradiction)
                                 | (rw [hmul_toNat] at hoom
                                    refine Or.inl ⟨rfl, Or.inr ⟨hlt, hneed_le, newCap, hloop_need,
                                      hloop_max, hnew_2x_max, hoom⟩, ?_⟩
                                    unfold Vec.At; rw [ite_eq_left hb0]
                                    simp only [hb0, List.length_nil, sep_emp]
                                    exact sep_cast hm_oom (by ac_rfl))
                           · rw [hmul_toNat, Nat.mul_comm] at h8new
                             have ⟨hwf', hfresh⟩ :=
                               c0_vec_reserve_ok (live := live) hmem hnew_lt hloop_max hloop_need
                                 (Nat.le_of_lt hnew_lt) (by omega) hp2nz hp2a16 h8new hp2bb
                                 (by rw [ite_eq_left hb0]; exact hnone)
                             sym =>
                               fsteps_nogrp
                               all_goals ftactic =>
                                 first
                                 | exact False.elim (hp2nz (‹p2 = 0›.trans rfl))
                                 | exact False.elim (by contradiction)
                                 | (refine Or.inr ⟨rfl, hneed_le, p2, newCap, newBufCap,
                                      vecReallocLive live buf p2 newBufCap, hloop_need,
                                      Nat.le_of_lt hnew_lt, by omega, hwf', ?_,
                                      fun q hq1 hq2 => vecReallocLive_ne hq1 hq2, ?_⟩
                                    · rw [ite_eq_right hfit]
                                      exact ⟨hp2nz, hfresh, rfl⟩
                                    · unfold Vec.At; rw [ite_eq_right hp2nz]
                                      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                                        array64_isArray.nil, emp_sep]
                                      have hz0 : p2 + BitVec.ofNat 64 0 = p2 := by
                                        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
                                      rw [hz0]
                                      unfold vecReallocLive
                                      rw [ite_eq_left hb0]
                                      dsimp only at *
                                      framecalc)
                     · have hmem_pos := hmem
                       rcases hmem_pos with ⟨_, _, hrest⟩
                       rw [ite_eq_right hb0] at hrest
                       rcases hrest with ⟨hcap_pos, h8cap, hb_al8, hbb⟩
                       simp only [ite_eq_right hb0] at hm_after
                       have hm_at : (Vec.At v buf cap bufCap xs ⋆
                           (AllocHeapInv h poolBase poolCap live ⋆ R)) ml := by
                         unfold Vec.At; rw [ite_eq_right hb0]
                         exact sep_cast hm_after (by ac_rfl)
                       obtain ⟨bs, hbs_len, hbs_take, hm_bytes⟩ := Vec.At_to_bytes hmem hb0 hm_at
                       clear hm_after hm_at
                       have hlive_buf : live buf = some bufCap := hwf.2 hb0
                       have hmul_nz : BitVec.ofNat 64 newCap * 8 ≠ 0#64 := by
                         intro hz
                         have ht := congrArg BitVec.toNat hz
                         rw [hmul_toNat] at ht
                         have hpos_m : 0 < newCap * 8 := by omega
                         have h0_eq : (0#64 : BitVec 64).toNat = 0 := rfl
                         rw [h0_eq] at ht; omega
                       sym =>
                         fsteps_nogrp
                         ftactic =>
                           apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                           dsimp only [c0ReallocSpec]
                           rw [ite_eq_right hb0]
                           refine ⟨poolBase, poolCap, live, bytes v
                             ({ data := buf, len := BitVec.ofNat 64 xs.length,
                                cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆ R,
                             bufCap, bs, hlive_buf, hbs_len, sep_cast hm_bytes (by ac_rfl), ?_⟩
                           rw [ite_eq_right hmul_nz]
                           intro p2 ml2 hmal
                           rcases hmal with ⟨rfl, hoom, hm_oom⟩ |
                               ⟨newBufCap, bs', hp2nz, hp2a16, h8new, _, _, h16new, hp2bb,
                                hlive_new, hbs'_len, hbs'_take, hm_new⟩
                           · sym =>
                               fsteps_nogrp
                               all_goals ftactic =>
                                 first
                                 | exact False.elim (by contradiction)
                                 | (rw [hmul_toNat] at hoom
                                    refine Or.inl ⟨rfl, Or.inr ⟨hlt, hneed_le, newCap, hloop_need,
                                      hloop_max, hnew_2x_max, hoom⟩, ?_⟩
                                    have hm_pre : (bytes v
                                        ({ data := buf, len := BitVec.ofNat 64 xs.length,
                                           cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
                                        bytes buf bs ⋆
                                        (AllocHeapInv h poolBase poolCap live ⋆ R)) _ :=
                                      sep_cast hm_oom (by ac_rfl)
                                    exact sep_cast (Vec.bytes_to_At hb0 hbs_len (by omega)
                                      (by omega) hbs_take hm_pre) (by ac_rfl))
                           · rw [hmul_toNat] at h8new hbs'_take
                             have ⟨hwf', hfresh⟩ :=
                               c0_vec_reserve_ok (live := live) hmem hnew_lt hloop_max hloop_need
                                 (Nat.le_of_lt hnew_lt) (by omega) hp2nz hp2a16 (by omega) hp2bb
                                 (by rw [ite_eq_right hb0]; exact hlive_new)
                             have hlen_fit : 8 * xs.length ≤ min bufCap (newCap * 8) := by omega
                             have hbs'_xs : bs'.take (8 * xs.length) = bytesOf (t := i64) xs := by
                               have ht := congrArg (·.take (8 * xs.length)) hbs'_take
                               rwa [List.take_take, List.take_take, Nat.min_eq_left hlen_fit,
                                 hbs_take] at ht
                             sym =>
                               fsteps_nogrp
                               all_goals ftactic =>
                                 first
                                 | exact False.elim (hp2nz (‹p2 = 0›.trans rfl))
                                 | exact False.elim (by contradiction)
                                 | (refine Or.inr ⟨rfl, hneed_le, p2, newCap, newBufCap,
                                      vecReallocLive live buf p2 newBufCap, hloop_need,
                                      Nat.le_of_lt hnew_lt, by omega, hwf', ?_,
                                      fun q hq1 hq2 => vecReallocLive_ne hq1 hq2, ?_⟩
                                    · rw [ite_eq_right hfit]
                                      exact ⟨hp2nz, hfresh, rfl⟩
                                    · refine sep_cast (Vec.bytes_to_At hp2nz hbs'_len (by omega)
                                        (by omega) hbs'_xs (R := AllocHeapInv h poolBase poolCap
                                          (vecReallocLive live buf p2 newBufCap) ⋆ R) ?_)
                                        (by ac_rfl)
                                      unfold vecReallocLive
                                      rw [ite_eq_right hb0]
                                      dsimp only at *
                                      framecalc)
                   · intro B L cur ml hB hL ⟨hcur_pos, hcur_le, hcur_loop⟩ hm_lp
                     have hcur_264 : cur < 2 ^ 64 := by omega
                     have hcur_toNat : (BitVec.ofNat 64 cur).toNat = cur := by
                       rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_264]
                     by_cases hdone : needCap.toNat ≤ cur
                     · have hcur_eq : cur = newCap := by rw [← hcur_loop, vecGrowLoop_ge hdone]
                       subst hcur_eq
                       sym =>
                         fsteps_nogrp
                         all_goals ftactic =>
                           first
                           | exact False.elim (by rw [hcur_toNat] at *; omega)
                           | (apply hB () ml trivial; exact hm_lp)
                     · have hcur_lt : cur < needCap.toNat := Nat.lt_of_not_le hdone
                       by_cases hgt_half : vecHalfCap < cur
                       · have hnew_eq : needCap.toNat = newCap := by
                           rw [← hcur_loop, vecGrowLoop_half hcur_lt hgt_half]
                         sym =>
                           fsteps_nogrp
                           all_goals ftactic =>
                             first
                             | exact False.elim (by rw [hcur_toNat, hhalf] at *; omega)
                             | exact False.elim (by rw [hcur_toNat] at *; omega)
                             | (have hbv_eq : BitVec.ofNat 64 newCap = needCap := by
                                  rw [← hnew_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                                rw [hbv_eq] at hB
                                apply hB () ml trivial; exact hm_lp)
                       · have hle_half : cur ≤ vecHalfCap := Nat.le_of_not_lt hgt_half
                         have hnext : vecGrowLoop (2 * cur) needCap.toNat = newCap := by
                           rw [← hcur_loop, vecGrowLoop_step hcur_lt hcur_pos hle_half]
                         have hnext_le : 2 * cur ≤ newCap := by
                           have h2cur_le : 2 * cur ≤ vecMaxCap := by
                             unfold vecHalfCap vecMaxCap at *; omega
                           have ⟨hn1, _, _, _⟩ := vecGrowLoop_bounds (cur := 2 * cur)
                             (by omega) h2cur_le hneed_le
                           omega
                         have h2nat :
                             (BitVec.ofNat 64 cur).toNat * (2 : BitVec 64).toNat = 2 * cur := by
                           rw [hcur_toNat, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mul_comm]
                         sym =>
                           fsteps_nogrp
                           all_goals ftactic =>
                             first
                             | exact False.elim (by rw [hcur_toNat, hhalf] at *; omega)
                             | exact False.elim (by rw [hcur_toNat] at *; omega)
                             | (rw [h2nat]; omega)
                             | (rw [h2nat]; exact ⟨by omega, hnext_le, hnext⟩)
                             | exact sep_cast hm_lp (by ac_rfl)
                   · intro B L hB hL
                     sym =>
                       fsteps_nogrp
                       all_goals ftactic =>
                         first
                         | exact ⟨hnc0_pos, hloop_ge0, rfl⟩
                         | exact sep_cast hm_hdr (by ac_rfl)
             · intro J1 hJ1
               by_cases hcz : cap = 0
               · sym =>
                   fsteps_nogrp
                   all_goals ftactic =>
                     first
                     | exact False.elim (by omega)
                     | (have : nc0 = 8 := by simp [nc0, hcz]
                        rw [this]; exact ⟨rfl, rfl⟩)
               · sym =>
                   fsteps_nogrp
                   all_goals ftactic =>
                     first
                     | exact False.elim (by omega)
                     | (have : nc0 = cap := by simp [nc0, hcz]
                        rw [this]; exact ⟨rfl, rfl⟩))

/-- WP soundness proof for `c0_vec_push`. -/
theorem c0_vec_push_wp (Γ : Env) (hReserve : Γ.Has "c0_vec_reserve" c0VecReserveSpec) :
    ∀ (xs : Tup Val c0_vec_push.as) (m : Mem 64) (Q : Post c0_vec_push.rs) (X : XPost),
    c0VecPushSpec xs m Q X → Func.wp Γ c0_vec_push.body xs m Q X := by
  dsimp [c0_vec_push]
  rintro ⟨h, v, val, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_push_body
  have hmem := hwf.1
  have hlen_le_cap : xs.length ≤ cap := hmem.1
  have hcap_le_max : cap ≤ vecMaxCap := hmem.2.1
  have hlen_264 : xs.length < 2 ^ 64 := by unfold vecMaxCap at hcap_le_max; omega
  have hcap_264 : cap < 2 ^ 64 := by unfold vecMaxCap at hcap_le_max; omega
  have hlen_bv : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_264]
  have hcap_bv : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_264]
  have hm_hdr : (bytes v
      ({ data := buf, len := BitVec.ofNat 64 xs.length,
         cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
      (AllocHeapInv h poolBase poolCap live ⋆
        (if buf = 0#64 then emp
         else array64 buf xs ⋆
           region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) ⋆
        R)) m := by
    unfold Vec.At at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state
        (α := BitVec 64 × Nat × Nat × AllocMap)
        (fun _ => ())
        (fun st ml =>
          xs.length < st.2.1 ∧
          Vec.Wf st.1 st.2.1 st.2.2.1 xs st.2.2.2 ∧
          (∀ q, q ≠ buf → q ≠ st.1 → st.2.2.2 q = live q) ∧
          (AllocHeapInv h poolBase poolCap st.2.2.2 ⋆
            Vec.At v st.1 st.2.1 st.2.2.1 xs ⋆ R) ml)
        ?_ ?_
      · rintro J ⟨buf', cap', bufCap', live'⟩ ml ⟨hlt', hwf', hother, hm_ok⟩
        dsimp only at hlt' hwf' hother hm_ok
        have hmem' := hwf'.1
        have hcap'_max : cap' ≤ vecMaxCap := hmem'.2.1
        have hb' : buf' ≠ 0#64 := fun hb0 => by
          have := hmem'.2.2; rw [ite_eq_left hb0] at this; omega
        rcases hmem' with ⟨_, _, hrest'⟩
        rw [ite_eq_right hb'] at hrest'
        rcases hrest' with ⟨_, h8c', _, hbb'⟩
        have h8len'_264 : 8 * xs.length < 2 ^ 64 := by omega
        have hmul_eq' : BitVec.ofNat 64 xs.length * 8#64 =
            BitVec.ofNat 64 (8 * xs.length) := bv64_mul8_ofNat_eq h8len'_264
        have hlen1_bv' : BitVec.ofNat 64 xs.length + 1#64 =
            BitVec.ofNat 64 (xs.length + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hlen_bv, show (1#64).toNat = 1 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold vecMaxCap at hcap'_max; omega)]
        unfold Vec.At at hm_ok
        rw [ite_eq_right hb'] at hm_ok
        have hm_reg : (region (buf' + BitVec.ofNat 64 (8 * xs.length))
            (bufCap' - 8 * xs.length) ⋆
            (AllocHeapInv h poolBase poolCap live' ⋆
              bytes v ({ data := buf', len := BitVec.ofNat 64 xs.length,
                         cap := BitVec.ofNat 64 cap' } : C0Vec).toBytes ⋆
              array64 buf' xs ⋆ R)) ml := sep_cast hm_ok (by ac_rfl)
        obtain ⟨bs', hbs'_len, hm_carve'⟩ := vec_carve_slot hwf'.1 hb' hlt' hm_reg
        clear hm_ok hm_reg
        sym =>
          fsteps_nogrp
          all_goals ftactic =>
            first
            | exact False.elim (by contradiction)
            | (refine Or.inr ⟨rfl, buf', cap', bufCap', live',
                 ⟨⟨by simp only [List.length_append, List.length_singleton]; omega,
                   hcap'_max, by
                     rw [ite_eq_right hb']
                     have hrest_wf := hwf'.1.2.2
                     rwa [ite_eq_right hb'] at hrest_wf⟩, hwf'.2⟩, hother, ?_⟩
               unfold Vec.At
               rw [ite_eq_right hb', List.length_append, List.length_singleton,
                 array64_append_one]
               simp only [cell64_eq_cell]
               rw [← hmul_eq', ← hlen1_bv']
               framecalc)
      · intro J hJ
        by_cases hfull : xs.length < cap
        · sym =>
            fsteps_nogrp
            all_goals ftactic =>
              first
              | exact False.elim (by omega)
              | (apply hJ (buf, cap, bufCap, live) m
                 dsimp only
                 refine ⟨hfull, hwf, fun _ _ _ => rfl, ?_⟩
                 unfold Vec.At
                 exact sep_cast hm_hdr (by ac_rfl))
        · have hge : cap ≤ xs.length := Nat.le_of_not_lt hfull
          by_cases hmax : vecMaxCap ≤ xs.length
          · have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first
                | exact False.elim (by omega)
                | (simp only [hmv] at *; exact False.elim (by omega))
                | (refine Or.inl ⟨rfl, Or.inl hmax, ?_⟩
                   unfold Vec.At; exact sep_cast hm_hdr (by ac_rfl))
          · have hlt_max : xs.length < vecMaxCap := Nat.lt_of_not_le hmax
            have hneed_264 : xs.length + 1 < 2 ^ 64 := by unfold vecMaxCap at hlt_max; omega
            have hneed_bv : (BitVec.ofNat 64 xs.length + 1).toNat = xs.length + 1 := by
              rw [BitVec.toNat_add, hlen_bv, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt hneed_264]
            have hmv : @BitVec.toNat 64 0x0FFFFFFFFFFFFFFF = vecMaxCap := by decide
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first
                | (simp only [hmv] at *; exact False.elim (by omega))
                | (apply wp_call_of_spec; apply hReserve; dsimp only [vals, Arg.val]
                   refine ⟨poolBase, poolCap, live, buf, cap, bufCap, xs, R, hwf,
                     by unfold Vec.At; exact sep_cast hm_hdr (by ac_rfl), ?_⟩
                   intro ok ml hres
                   rcases hres with ⟨rfl, hoom_disj, hm_fail⟩ |
                       ⟨rfl, _, buf', cap', bufCap', live', hcap'_ge, _, _,
                        hwf', _, hother, hm_ok⟩
                   · rcases hoom_disj with hgt_max | ⟨_, _, newCap, h1, h2, h3, hoom⟩
                     · rw [hneed_bv] at hgt_max; exact False.elim (by omega)
                     · sym =>
                         fsteps_nogrp
                         all_goals ftactic =>
                           first
                           | exact False.elim (by contradiction)
                           | (try rw [hneed_bv] at h1
                              try rw [hneed_bv] at h3
                              try rw [hneed_bv] at hoom
                              refine Or.inl ⟨rfl, Or.inr ⟨hge, hlt_max, newCap, h1, h2, h3, hoom⟩,
                                hm_fail⟩)
                   · rw [hneed_bv] at hcap'_ge
                     sym =>
                       fsteps_nogrp
                       all_goals ftactic =>
                         first
                         | exact False.elim (by contradiction)
                         | exact hJ (buf', cap', bufCap', live') ml
                             ⟨hcap'_ge, hwf', hother, hm_ok⟩)

/-- WP soundness proof for `c0_vec_pop`. -/
theorem c0_vec_pop_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_vec_pop.as) (m : Mem 64) (Q : Post c0_vec_pop.rs) (X : XPost),
    c0VecPopSpec xs m Q X → Func.wp Γ c0_vec_pop.body xs m Q X := by
  dsimp [c0_vec_pop]
  rintro ⟨v, ⟨⟩⟩ m Q X ⟨buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_pop_body
  have hlen_le : xs.length ≤ cap := hwf.1
  have hcap_le : cap ≤ vecMaxCap := hwf.2.1
  have h264 : xs.length < 2 ^ 64 := by unfold vecMaxCap at hcap_le; omega
  have hcap_264 : cap < 2 ^ 64 := by unfold vecMaxCap at hcap_le; omega
  have hlen_bv : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h264]
  by_cases hne : xs = []
  · subst hne
    unfold Vec.At at hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by contradiction)
        | (rw [List.dropLast_nil, List.getLast?_nil]
           dsimp only
           refine ⟨rfl, rfl, ?_⟩
           unfold Vec.At; exact sep_cast hm (by ac_rfl))
  · have hb : buf ≠ 0#64 := fun hb0 => by
      have := hwf.2.2; rw [ite_eq_left hb0] at this; exact hne this.2.2
    have hmem' := hwf
    rcases hmem' with ⟨_, _, hrest⟩
    rw [ite_eq_right hb] at hrest
    rcases hrest with ⟨_, h8c, _, hbb⟩
    have hpos : 0 < xs.length :=
      Nat.pos_of_ne_zero (fun hz => hne (List.eq_nil_of_length_eq_zero hz))
    have hsub_bv : BitVec.ofNat 64 xs.length - 1#64 = BitVec.ofNat 64 (xs.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlen_bv]; exact hpos)),
        hlen_bv, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hmul_eq : BitVec.ofNat 64 (xs.length - 1) * 8#64 =
        BitVec.ofNat 64 (8 * (xs.length - 1)) := by
      apply bv64_mul8_ofNat_eq; omega
    have hgetLast : xs.getLast? = some (xs.getLast hne) := List.getLast?_eq_some_getLast hne
    unfold Vec.At at hm
    rw [ite_eq_right hb, array64_dropLast_last hne] at hm
    have hm_split : (bytes v
        ({ data := buf, len := BitVec.ofNat 64 xs.length,
           cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
        cell64 (buf + BitVec.ofNat 64 (8 * (xs.length - 1))) (xs.getLast hne) ⋆
        array64 buf xs.dropLast ⋆
        region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) ⋆ R) m :=
      sep_cast hm (by ac_rfl)
    clear hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hlen_bv] at *; omega)
        | (rw [hgetLast]
           dsimp only
           refine ⟨rfl, rfl, hwf.dropLast, ?_⟩
           refine vec_pop_repack v hne hwf hb ?_
           rw [← hsub_bv]
           framecalc)

/-- WP soundness proof for `c0_vec_get`. -/
theorem c0_vec_get_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_vec_get.as) (m : Mem 64) (Q : Post c0_vec_get.rs) (X : XPost),
    c0VecGetSpec xs m Q X → Func.wp Γ c0_vec_get.body xs m Q X := by
  dsimp [c0_vec_get]
  rintro ⟨v, idx, ⟨⟩⟩ m Q X ⟨buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_get_body
  have hlen_le : xs.length ≤ cap := hwf.1
  have hcap_le : cap ≤ vecMaxCap := hwf.2.1
  have h264 : xs.length < 2 ^ 64 := by unfold vecMaxCap at hcap_le; omega
  have hlen_bv : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h264]
  by_cases hlt : idx.toNat < xs.length
  · have hb : buf ≠ 0#64 := fun hb0 => by
      have hbuf_eq := hwf.2.2; rw [ite_eq_left hb0] at hbuf_eq
      rw [hbuf_eq.2.2] at hlt; cases hlt
    have hmem' := hwf
    rcases hmem' with ⟨_, _, hrest⟩
    rw [ite_eq_right hb] at hrest
    rcases hrest with ⟨_, h8c, _, hbb⟩
    have hmul_eq : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) := bv64_mul8_eq (by omega)
    unfold Vec.At at hm
    rw [ite_eq_right hb, array64_split_idx buf xs idx.toNat hlt] at hm
    rw [← hmul_eq] at hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hlen_bv] at *; omega)
        | (have hdec : decide (idx.toNat < xs.length) = true := decide_eq_true hlt
           simpa [hdec, hlt] using hQ)
  · unfold Vec.At at hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hlen_bv] at *; omega)
        | (have hdec : decide (idx.toNat < xs.length) = false := decide_eq_false hlt
           simpa [hdec, hlt] using hQ)

/-- WP soundness proof for `c0_vec_set`. -/
theorem c0_vec_set_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_vec_set.as) (m : Mem 64) (Q : Post c0_vec_set.rs) (X : XPost),
    c0VecSetSpec xs m Q X → Func.wp Γ c0_vec_set.body xs m Q X := by
  dsimp [c0_vec_set]
  rintro ⟨v, idx, val, ⟨⟩⟩ m Q X ⟨buf, cap, bufCap, xs, R, hwf, hm, hQ⟩
  unfold Func.wp c0_vec_set_body
  have hlen_le : xs.length ≤ cap := hwf.1
  have hcap_le : cap ≤ vecMaxCap := hwf.2.1
  have h264 : xs.length < 2 ^ 64 := by unfold vecMaxCap at hcap_le; omega
  have hlen_bv : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h264]
  by_cases hlt : idx.toNat < xs.length
  · have hb : buf ≠ 0#64 := fun hb0 => by
      have hbuf_eq := hwf.2.2; rw [ite_eq_left hb0] at hbuf_eq
      rw [hbuf_eq.2.2] at hlt; cases hlt
    have hmem' := hwf
    rcases hmem' with ⟨_, _, hrest⟩
    rw [ite_eq_right hb] at hrest
    rcases hrest with ⟨_, h8c, _, hbb⟩
    have hmul_eq : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) := bv64_mul8_eq (by omega)
    have hdec : decide (idx.toNat < xs.length) = true := decide_eq_true hlt
    unfold Vec.At at hm
    rw [ite_eq_right hb, array64_split_idx buf xs idx.toNat hlt] at hm
    rw [← hmul_eq] at hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hlen_bv] at *; omega)
        | (have hwf' := hwf.set idx.toNat val
           dsimp only at hQ
           rw [hdec, ite_eq_left hlt] at hQ
           refine hQ _ ⟨hwf', ?_⟩
           unfold Vec.At
           rw [ite_eq_right hb, List.length_set, array64_set_idx buf xs val idx.toNat hlt]
           rw [← hmul_eq]
           framecalc)
  · have hdec : decide (idx.toNat < xs.length) = false := decide_eq_false hlt
    unfold Vec.At at hm
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact False.elim (by rw [hlen_bv] at *; omega)
        | (dsimp only at hQ
           rw [hdec, ite_eq_right hlt] at hQ
           refine hQ _ ⟨hwf, ?_⟩
           unfold Vec.At; exact sep_cast hm (by ac_rfl))

/-- Canonical segment certificate for `c0_vec_fns` (`7` functions). -/
theorem c0VecSegCert : SegCert allocSpecs c0_vec_fns specs := by
  intro Γ hAlloc hVec
  have hSlab := (Env.Sat.append_iff.mp hAlloc).2
  have hMalloc := has_c0_malloc hSlab
  have hFree := has_c0_free hSlab
  have hRealloc := has_c0_realloc hSlab
  have hReserve := has_c0_vec_reserve hVec
  simp only [TableImpl, c0_vec_fns, Spec.Vec.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_init_wp Γ hMalloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_free_wp Γ hFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_reserve_wp Γ hRealloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_push_wp Γ hReserve⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_pop_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_get_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_vec_set_wp Γ⟩

end

end LeanQbe.T.Std.Containers.Proofs.Vec
