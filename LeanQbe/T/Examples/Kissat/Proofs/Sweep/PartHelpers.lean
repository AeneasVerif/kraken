/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Shared PHT, Partition & Scratchpad Helpers (`Proofs.Sweep.PartHelpers`)

Pure `FullMem`-free helpers shared by `kissat_sweep_build_partition_table`,
`kissat_sweep_extract_partition_table`, and `kissat_sweep_refine_partition`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. `BitVec` & `kitten_max_vars` Layout Bridges -/

public theorem swp_bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 by decide, Nat.mod_eq_of_lt hx]

public theorem swp_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 by decide, Nat.mod_eq_of_lt hx]

public theorem swp_bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k <;> grind

public theorem swp_bv32_shl1_or1_lt {x : BitVec 32} {b : BitVec 32} {nv : Nat}
    (hx : x.toNat < nv) (hnv : nv < 2 ^ 30) :
    ((x <<< 1#32) ||| (b &&& 1#32)).toNat = 2 * x.toNat + (b &&& 1#32).toNat ∧
    ((x <<< 1#32) ||| (b &&& 1#32)).toNat < 2 * nv := by
  have hb : (b &&& 1#32) = 0#32 ∨ (b &&& 1#32) = 1#32 := by
    have hlt : (b &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and, show (1#32).toNat = 1 by decide]
      exact Nat.le_trans Nat.and_le_right (Nat.le_refl 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by simp [h0])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h1])
  have hshl : (x <<< 1#32).toNat = 2 * x.toNat := by
    apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  have heq : ((x <<< 1#32) ||| (b &&& 1#32)).toNat = 2 * x.toNat + (b &&& 1#32).toNat := by
    rcases hb with h0 | h1
    · simp only [h0, BitVec.or_zero, BitVec.toNat_zero, Nat.add_zero]; exact hshl
    · simp only [h1, show (1#32).toNat = 1 by decide]
      apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  have hble : (b &&& 1#32).toNat ≤ 1 := by
    rcases hb with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ⟨heq, by omega⟩

public theorem swp_bv32_shl1_lt {x : BitVec 32} {nv : Nat}
    (hx : x.toNat < nv) (hnv : nv < 2 ^ 30) :
    (x <<< 1#32).toNat = 2 * x.toNat ∧ (x <<< 1#32).toNat < 2 * nv := by
  have hshl : (x <<< 1#32).toNat = 2 * x.toNat := by
    apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  exact ⟨hshl, by omega⟩

public theorem swp_kittenMaxVars_le (cap : Nat) : kittenMaxVars cap ≤ 8192 := by
  unfold kittenMaxVars kittenMaxVCap
  split
  · omega
  · split
    · omega
    · exact Nat.max_le.mpr ⟨by decide, Nat.min_le_left _ _⟩

public theorem swp_kittenMaxVars_minScr {cap : Nat} (hne : kittenMaxVars cap ≠ 0) :
    kittenMinScr ≤ cap := by
  refine Nat.le_of_not_lt fun hlt' => hne ?_
  unfold kittenMaxVars; simp [hlt']

public theorem swp_layout_of_mv_ne {cap : Nat} (hlt : cap < dimacsBound)
    (hmv : ((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32) ≠ 0#32) :
    let L := kittenLayoutOfCap cap
    kittenMinScr ≤ cap ∧ L.Valid ∧ L.maxV = kittenMaxVars cap ∧ L.scrLen = cap ∧
    512 ≤ L.maxV ∧ L.maxV ≤ 8192 ∧ L.phtMerged < L.k6Base ∧ L.k6Base + 32 ≤ cap := by
  have hle : kittenMaxVars cap ≤ 8192 := swp_kittenMaxVars_le cap
  have hsw : ((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32).toNat = kittenMaxVars cap := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hne : kittenMaxVars cap ≠ 0 := fun hz =>
    hmv (BitVec.eq_of_toNat_eq (by simp [hz]))
  have hge := swp_kittenMaxVars_minScr hne
  have hvalid := kittenLayoutOfCap_valid hge hlt
  have hscr := kittenLayoutOfCap_scrLen hge
  have hbd := kittenMaxVars_bounds hge
  have hmaxV : (kittenLayoutOfCap cap).maxV = kittenMaxVars cap := rfl
  refine ⟨hge, hvalid, hmaxV, hscr, hbd.1, hbd.2.1, ?_, ?_⟩
  · unfold KittenLayout.phtMerged KittenLayout.k6Base; omega
  · unfold KittenLayout.k6Base; omega

public theorem swp_hash_lt (key : BitVec 64) :
    (((key ^^^ (key >>> 17#64) ^^^ (key >>> 34#64) ^^^ (key >>> 51#64)) &&&
      (BitVec.ofNat 32 swpPhtMask).setWidth 64).setWidth 32).toNat < swpPhtSz := by
  have hmask : (BitVec.ofNat 32 swpPhtMask).setWidth 64 = 1023#64 := by decide
  rw [hmask, BitVec.toNat_setWidth, BitVec.toNat_and, show (1023#64).toNat = 2 ^ 10 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have hm : ∀ a : Nat, a % 1024 < 2 ^ 32 := fun a => Nat.lt_trans (Nat.mod_lt _ (by decide))
    (by decide)
  rw [Nat.mod_eq_of_lt (hm _)]
  unfold swpPhtSz
  exact Nat.mod_lt _ (by decide)

/-! ## 2. `SweepPhtOk` Init & Insert Lemmas -/

@[expose] public def SwpPhtHeadInit (b : Nat) (scr : List (BitVec 32)) : Prop :=
  ∀ j < b, scr[swpPhtHead + j]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32

public theorem swp_pht_init_zero (scr : List (BitVec 32)) : SwpPhtHeadInit 0 scr :=
  fun _ hj => by simp at hj

public theorem swp_pht_init_step {b cap : Nat} {scr : List (BitVec 32)}
    (hb : b < swpPhtSz) (hlen : scr.length = cap) (hbd : swpPhtHead + swpPhtSz ≤ cap)
    (hinv : SwpPhtHeadInit b scr) :
    SwpPhtHeadInit (b + 1) (scr.set (swpPhtHead + b) 0xFFFFFFFF#32) := by
  intro j hj
  by_cases hjb : j = b
  · subst hjb; rw [List.getElem?_set_self (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (by omega)]; exact hinv j (by omega)

public theorem swp_pht_init_done {scr : List (BitVec 32)}
    (hinit : SwpPhtHeadInit swpPhtSz scr) :
    SweepPhtOk 0 scr := by
  refine ⟨fun b hb => Or.inl (hinit b hb), fun i hi => by omega⟩

public theorem swp_pht_insert_bucket {i nv b cap : Nat} {scr : List (BitVec 32)}
    (hi : i < nv) (hnv : nv ≤ 2 ^ 32) (hb : b < swpPhtSz) (hlen : scr.length = cap)
    (hbd : swpPhtNext + nv ≤ cap) (hpht : SweepPhtOk i scr) :
    let oldHd := scr[swpPhtHead + b]?.getD 0xFFFFFFFF#32
    let scr1 := scr.set (swpPhtNext + i) oldHd
    let scr2 := scr1.set (swpPhtHead + b) (BitVec.ofNat 32 i)
    SweepPhtOk (i + 1) scr2 := by
  have hsz : swpPhtHead + swpPhtSz = swpPhtNext := by
    unfold swpPhtHead swpPhtSz swpPhtNext; decide
  intro oldHd scr1 scr2
  have hlt : i < 2 ^ 32 := by omega
  refine ⟨fun b' hb' => ?_, fun j hj => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb
      rw [List.getElem?_set_self (by simp [scr1]; omega), Option.getD_some]
      right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      rcases hpht.1 b' hb' with h0 | hlt'
      · exact Or.inl h0
      · exact Or.inr (by omega)
  · rw [List.getElem?_set_ne (by omega)]
    by_cases hji : j = i
    · subst hji; rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact hpht.1 b hb
    · rw [List.getElem?_set_ne (by omega)]; exact hpht.2 j (by omega)

public theorem swp_pht_insert_skip {i nv cap : Nat} {scr : List (BitVec 32)}
    (hi : i < nv) (hlen : scr.length = cap) (hbd : swpPhtNext + nv ≤ cap)
    (hpht : SweepPhtOk i scr) :
    SweepPhtOk (i + 1) (scr.set (swpPhtNext + i) 0xFFFFFFFF#32) := by
  have hsz : swpPhtHead + swpPhtSz = swpPhtNext := by
    unfold swpPhtHead swpPhtSz swpPhtNext; decide
  refine ⟨fun b hb => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]
    rcases hpht.1 b hb with h0 | hlt'
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · by_cases hji : j = i
    · subst hji; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact Or.inl rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hpht.2 j (by omega)

/-! ## 3. `SweepPhtOk` & `SweepPartitionOk` Extract/Refine Lemmas -/

public theorem swp_pht_clear_head {nv b cap : Nat} {scr : List (BitVec 32)}
    (hb : b < swpPhtSz) (hlen : scr.length = cap) (hbd : swpPhtHead + swpPhtSz ≤ cap)
    (hpht : SweepPhtOk nv scr) :
    SweepPhtOk nv (scr.set (swpPhtHead + b) 0xFFFFFFFF#32) := by
  have hsz : swpPhtHead + swpPhtSz = swpPhtNext := by
    unfold swpPhtHead swpPhtSz swpPhtNext; decide
  refine ⟨fun b' hb' => ?_, fun j hj => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact Or.inl rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hpht.1 b' hb'
  · rw [List.getElem?_set_ne (by omega)]; exact hpht.2 j hj

public theorem swp_pht_set_head {nv b cap : Nat} {y : BitVec 32} {scr : List (BitVec 32)}
    (hb : b < swpPhtSz) (hy : y.toNat < nv) (hlen : scr.length = cap)
    (hbd : swpPhtHead + swpPhtSz ≤ cap) (hpht : SweepPhtOk nv scr) :
    SweepPhtOk nv (scr.set (swpPhtHead + b) y) := by
  have hsz : swpPhtHead + swpPhtSz = swpPhtNext := by
    unfold swpPhtHead swpPhtSz swpPhtNext; decide
  refine ⟨fun b' hb' => ?_, fun j hj => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact Or.inr hy
    · rw [List.getElem?_set_ne (by omega)]; exact hpht.1 b' hb'
  · rw [List.getElem?_set_ne (by omega)]; exact hpht.2 j hj

public theorem swp_pht_set_next {nv idx cap : Nat} {v : BitVec 32} {scr : List (BitVec 32)}
    (hidx : idx < nv) (hv : v = 0xFFFFFFFF#32 ∨ v.toNat < idx) (hlen : scr.length = cap)
    (hbd : swpPhtNext + nv ≤ cap) (hpht : SweepPhtOk nv scr) :
    SweepPhtOk nv (scr.set (swpPhtNext + idx) v) := by
  have hsz : swpPhtHead + swpPhtSz = swpPhtNext := by
    unfold swpPhtHead swpPhtSz swpPhtNext; decide
  refine ⟨fun b hb => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hpht.1 b hb
  · by_cases hji : j = idx
    · subst hji; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hv
    · rw [List.getElem?_set_ne (by omega)]; exact hpht.2 j hj

public theorem swp_pht_next_step {nv : Nat} {scr : List (BitVec 32)} {y : Nat}
    (hpht : SweepPhtOk nv scr) (hy : y < nv) :
    let ny := scr[swpPhtNext + y]?.getD 0xFFFFFFFF#32
    ny = 0xFFFFFFFF#32 ∨ ny.toNat < y :=
  hpht.2 y hy

public theorem swp_part_of_pht {nv : Nat} {scr heads : List (BitVec 32)}
    (hpht : SweepPhtOk nv scr) :
    SweepPartitionOk nv 0 scr heads :=
  ⟨Nat.zero_le _, hpht.2, fun _ h => by omega⟩

public theorem swp_part_push_head {nv ncls : Nat} {h0 : BitVec 32}
    {scr heads : List (BitVec 32)} (hh0 : h0.toNat < nv) (hncls : ncls < heads.length)
    (hpart : SweepPartitionOk nv ncls scr heads) :
    SweepPartitionOk nv (ncls + 1) scr (heads.set ncls h0) := by
  refine ⟨by rw [List.length_set]; omega, hpart.2.1, fun ci hci => ?_⟩
  by_cases hcc : ci = ncls
  · subst hcc; rw [List.getElem?_set_self hncls, Option.getD_some]; exact hh0
  · rw [List.getElem?_set_ne (Ne.symm hcc)]; exact hpart.2.2 ci (by omega)

public theorem swp_part_of_next_eq {nv ncls : Nat} {scr scr' heads : List (BitVec 32)}
    (hpart : SweepPartitionOk nv ncls scr heads)
    (hnext : ∀ i < nv, scr'[swpPhtNext + i]? = scr[swpPhtNext + i]?) :
    SweepPartitionOk nv ncls scr' heads :=
  ⟨hpart.1, fun i hi => by rw [hnext i hi]; exact hpart.2.1 i hi, hpart.2.2⟩

/-! ## 4. `refine_partition` Scratch Head/Tail Split & Rejoin Helpers -/

public theorem swp_pht_next_head_iff {nv cap : Nat} {L : KittenLayout}
    {scr scrHead : List (BitVec 32)} (_hL : L.Valid) (hnv : nv ≤ L.maxV)
    (hlen : scr.length = cap) (hscr : L.scrLen = cap)
    (heq : scrHead = scr.take L.k6Base) :
    ∀ i < nv, scrHead[swpPhtNext + i]? = scr[swpPhtNext + i]? := by
  have h1 : swpPhtNext + nv ≤ L.k6Base := by
    unfold swpPhtNext KittenLayout.k6Base; omega
  have hkb : L.k6Base ≤ scr.length := by
    rw [hlen, ← hscr]; unfold KittenLayout.scrLen; omega
  intro i hi
  rw [heq, List.getElem?_take_of_lt (by omega)]

public theorem swp_ref_set_next {nv idx : Nat} {v : BitVec 32} {scrHead : List (BitVec 32)}
    (hidx : idx < nv) (hv : v = 0xFFFFFFFF#32 ∨ v.toNat < idx)
    (hbd : swpPhtNext + nv ≤ scrHead.length)
    (hnext : ∀ i < nv,
      let nx := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) :
    ∀ i < nv,
      let nx := (scrHead.set (swpPhtNext + idx) v)[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i := by
  intro i hi
  by_cases hji : i = idx
  · subst hji; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hv
  · rw [List.getElem?_set_ne (by omega)]; exact hnext i hi

public theorem swp_ne_ff_of_lt {y nv : BitVec 32} (hnv : nv.toNat ≤ 8192)
    (hlt : y.toNat < nv.toNat) : y ≠ 0xFFFFFFFF#32 := by
  intro h; subst h; simp at hlt; omega

public theorem swp_ref_copy_step {ci new_n nv : Nat} {heads nheads : List (BitVec 32)}
    (hci : ci < new_n) (hlen_h : new_n ≤ heads.length)
    (hinv : ∀ j < ci, (heads[j]?.getD 0xFFFFFFFF#32).toNat < nv)
    (hnbd : ∀ j < new_n, (nheads[j]?.getD 0xFFFFFFFF#32).toNat < nv) :
    ∀ j < ci + 1,
      ((heads.set ci (nheads[ci]?.getD 0xFFFFFFFF#32))[j]?.getD 0xFFFFFFFF#32).toNat < nv := by
  intro j hj
  by_cases hjc : j = ci
  · rcases hjc with rfl
    rw [List.getElem?_set_self (by omega), Option.getD_some]
    exact hnbd j hci
  · rw [List.getElem?_set_ne (Ne.symm hjc)]
    exact hinv j (by omega)

public theorem swp_ref_rejoin_props {L : KittenLayout} {cap nv : Nat}
    {scr scrHead' : List (BitVec 32)} (hL : L.Valid) (hscr : L.scrLen = cap)
    (hlen : scr.length = cap) (hnv : nv ≤ L.maxV)
    (hhead_len : scrHead'.length = L.k6Base)
    (hhead_frame : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i →
      scrHead'[i]? = scr[i]?)
    (hnext : ∀ i < nv,
      let nx := scrHead'[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) :
    let ks := KittenState.ofSlab L (scr.drop L.k6Base)
    let scr' := scrHead' ++ kittenToSlab ks
    scr'.length = cap ∧
    (∀ i < cap, i < swpPhtNext ∨ L.phtMerged ≤ i → scr'[i]? = scr[i]?) ∧
    (∀ i < nv,
      let nx := scr'[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) := by
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hE : E.Valid := kittenSubOf_valid hL _
  have hcap : E.cap = L := kittenSubOf_cap L _
  have hdrop : (scr.drop L.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hlen, hcap, ← hscr]
    unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hge : E.effFixed ≤ (scr.drop L.k6Base).length := by
    rw [hdrop, ← kittenSub_slabLen_eq hE]; omega
  have hslab : kittenToSlab (KittenState.ofSlab L (scr.drop L.k6Base)) = scr.drop L.k6Base :=
    kittenToSlab_ofSlabAt hE hge
  have hkb : L.k6Base ≤ cap := by rw [← hscr]; unfold KittenLayout.scrLen; omega
  have h1 : swpPhtNext + nv ≤ L.k6Base := by
    unfold swpPhtNext KittenLayout.k6Base; omega
  intro ks scr'
  have hscr'_eq : scr' = scrHead' ++ scr.drop L.k6Base := by
    simp only [scr', ks, hslab]
  refine ⟨?_, ?_, ?_⟩
  · rw [hscr'_eq, List.length_append, hhead_len, List.length_drop, hlen]; omega
  · intro i hi hcond
    rw [hscr'_eq]
    by_cases hilt : i < L.k6Base
    · rw [List.getElem?_append_left (by omega)]
      exact hhead_frame i hilt hcond
    · rw [List.getElem?_append_right (by omega), hhead_len, List.getElem?_drop]
      congr 1; omega
  · intro i hi
    rw [hscr'_eq, List.getElem?_append_left (by omega)]
    exact hnext i hi

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
