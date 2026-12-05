/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_pick_random
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_shrink_and_shuffle
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers

/-!
# Helpers for `kissat_def_kitten_shrink_and_shuffle` (`Proofs.Definition.FcShrinkHelpers`)

Pure invariant predicates, `FidK6BufOk` preservation lemmas, `BitVec` address lemmas, and
sub-invariant step lemmas for `kissat_def_kitten_shrink_and_shuffle`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Arithmetic & Index Helpers -/

public theorem shrink_off_add (mv x : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hx : x.toNat < 2 ^ 20) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have hk_lt : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  have hkm : k * mv.toNat ≤ 47 * 8192 := Nat.mul_le_mul hk hmv
  have h1 : (BitVec.ofNat 32 k * mv).toNat = k * mv.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hk_lt, Nat.mod_eq_of_lt (by omega)]
  have h2_lt : 4224 + k * mv.toNat < 2 ^ 32 := by omega
  have h2 : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
    rw [BitVec.toNat_add, h1, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
      Nat.mod_eq_of_lt h2_lt]
  have h3_lt : 4224 + k * mv.toNat + x.toNat < 2 ^ 32 := by omega
  rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt h3_lt]

public theorem shrink_off_add2 (mv off idx : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hoff : off.toNat + idx.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + off + idx).toNat =
      4224 + k * mv.toNat + off.toNat + idx.toNat := by
  have hk_lt : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  have hkm : k * mv.toNat ≤ 47 * 8192 := Nat.mul_le_mul hk hmv
  have h1 : (BitVec.ofNat 32 k * mv).toNat = k * mv.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hk_lt, Nat.mod_eq_of_lt (by omega)]
  have h2_lt : 4224 + k * mv.toNat < 2 ^ 32 := by omega
  have h2 : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
    rw [BitVec.toNat_add, h1, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
      Nat.mod_eq_of_lt h2_lt]
  have h3_lt : 4224 + k * mv.toNat + off.toNat < 2 ^ 32 := by omega
  have h3 : (4224#32 + BitVec.ofNat 32 k * mv + off).toNat = 4224 + k * mv.toNat + off.toNat := by
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt h3_lt]
  have h4_lt : 4224 + k * mv.toNat + off.toNat + idx.toNat < 2 ^ 32 := by omega
  rw [BitVec.toNat_add, h3, Nat.mod_eq_of_lt h4_lt]

public theorem shrink_shl1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  grind

public theorem shrink_shl2_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 29) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  grind

public theorem shrink_and_16_toNat (x : BitVec 32) :
    (x &&& 65535#32).toNat = x.toNat % 65536 := by
  grind

public theorem shrink_and_16_id {x : BitVec 32} (hx : x.toNat < 65536) :
    (x &&& 65535#32).toNat = x.toNat := by
  grind

public theorem shrink_and_core_zero_of_lt {x : BitVec 32} (hx : x.toNat < 65536) :
    (x &&& 1073741824#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0#32 : BitVec 32).toNat = 0 from rfl,
    show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hk : 30 = k
  · subst hk; simp [Nat.testBit_lt_two_pow (by omega : x.toNat < 2 ^ 30)]
  · simp [hk]

public theorem shrink_core_widx_bounds (eid : BitVec 32) :
    let mbase : BitVec 32 := if (eid >>> 11#32) == 0#32 then 4002#32 else 4066#32
    let widx := mbase + ((eid &&& 2047#32) >>> 5#32)
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  intro mbase widx
  dsimp only [widx, mbase]
  split <;> grind

/-! ## 2. Base Footprint & Compaction Invariants -/

/-- Footprint invariant maintained through all phases of `kissat_def_kitten_shrink_and_shuffle`:
preserves array length, `[0 .. m8PosMask)`, `[4132 .. fkhGenLo)`, `fkhMaxV`, and `fkhAcap`. -/
@[expose] public def ShrinkInv (scr0 scr : List (BitVec 32)) (mv acap : BitVec 32) : Prop :=
  scr.length = scr0.length ∧
  (∀ i < m8PosMask, scr[i]? = scr0[i]?) ∧
  (∀ i, 4132 ≤ i → i < fkhGenLo → scr[i]? = scr0[i]?) ∧
  scr[fkhMaxV]? = some mv ∧
  scr[fkhAcap]? = some acap

public theorem shrinkInv_init {scr0 : List (BitVec 32)} {mv acap : BitVec 32}
    (_hok : FidK6BufOk scr0) (hmv : scr0[fkhMaxV]? = some mv) (hac : scr0[fkhAcap]? = some acap) :
    ShrinkInv scr0 scr0 mv acap :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, hmv, hac⟩

public theorem shrinkInv_set {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32} {idx : Nat}
    (h : ShrinkInv scr0 scr mv acap) (_hlen : idx < scr.length)
    (hloc : (m8PosMask ≤ idx ∧ idx < 4132) ∨ (fkhGenLo ≤ idx ∧ idx ≠ fkhMaxV ∧ idx ≠ fkhAcap)) :
    ShrinkInv scr0 (scr.set idx v) mv acap := by
  have hm8 : m8PosMask = 4002 := rfl
  have hglo : fkhGenLo = 4189 := rfl
  have hmv : fkhMaxV = 4214 := rfl
  have hac : fkhAcap = 4207 := rfl
  refine ⟨by rw [List.length_set, h.1], fun i hi => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h.2.1 i hi
  · rw [List.getElem?_set_ne (by omega)]; exact h.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by rcases hloc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)]; exact h.2.2.2.1
  · rw [List.getElem?_set_ne (by rcases hloc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)]; exact h.2.2.2.2

public theorem shrinkInv_k_ge {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32} {idx : Nat}
    (h : ShrinkInv scr0 scr mv acap) (hlen : idx < scr.length) (hge : 4224 ≤ idx) :
    ShrinkInv scr0 (scr.set idx v) mv acap :=
  shrinkInv_set h hlen (Or.inr ⟨by unfold fkhGenLo; omega,
    by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)

public theorem shrinkInv_of_watch {scr0 scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    (h : ShrinkInv scr0 scr mv acap) (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv.toNat ∨
      (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr[idx]?)
    (hfit : 4215 ≤ scr0.length) :
    ShrinkInv scr0 scr' mv acap := by
  have hm8 : m8PosMask = 4002 := rfl
  have hglo : fkhGenLo = 4189 := rfl
  have hmv : fkhMaxV = 4214 := rfl
  have hac : fkhAcap = 4207 := rfl
  refine ⟨hlen'.trans h.1, fun i hi => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [hpres i (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.1 i hi
  · rw [hpres i (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.2.1 i h1 h2
  · rw [hpres fkhMaxV (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.2.2.1
  · rw [hpres fkhAcap (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.2.2.2

public theorem shrinkInv_of_pickRandom {scr0 scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    (h : ShrinkInv scr0 scr mv acap) (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?)
    (hfit : 4215 ≤ scr0.length) :
    ShrinkInv scr0 scr' mv acap := by
  have hm8 : m8PosMask = 4002 := rfl
  have hglo : fkhGenLo = 4189 := rfl
  have hghi : fkhGenHi = 4190 := rfl
  have hmv : fkhMaxV = 4214 := rfl
  have hac : fkhAcap = 4207 := rfl
  refine ⟨hlen'.trans h.1, fun i hi => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [hpres i (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.1 i hi
  · rw [hpres i (by rw [h.1]; omega) (Or.inl (by omega))]; exact h.2.2.1 i h1 h2
  · rw [hpres fkhMaxV (by rw [h.1]; omega) (Or.inr (by omega))]; exact h.2.2.2.1
  · rw [hpres fkhAcap (by rw [h.1]; omega) (Or.inr (by omega))]; exact h.2.2.2.2

/-! ## 3. `FidK6BufOk` Preservation Through Compaction & Shuffles -/

/-- Clause metadata invariant during compaction loop (`cid < onc`):
every compacted slot `k < new_nc` fits in `[0, dst_off)` with `(meta &&& 1073741824) = 0`,
and every slot `k ∈ [new_nc, 4 * mv)` still matches the pre-compaction metadata `scr_pre`. -/
@[expose] public def CompactClOk (scr_pre scr : List (BitVec 32)) (mv acap : BitVec 32)
    (new_nc dst_off : Nat) : Prop :=
  new_nc ≤ 4 * mv.toNat ∧ dst_off ≤ acap.toNat ∧
  scr[fkhMaxV]? = some mv ∧ scr[fkhNc]? = scr_pre[fkhNc]? ∧
  scr[fkhAlen]? = scr_pre[fkhAlen]? ∧ scr[fkhAcap]? = some acap ∧
  (∀ k < new_nc,
    (scr[4224 + 29 * mv.toNat + k]?.getD 0#32).toNat +
      ((scr[4224 + 33 * mv.toNat + k]?.getD 0#32) &&& 65535#32).toNat ≤ dst_off ∧
    (scr[4224 + 33 * mv.toNat + k]?.getD 0#32 &&& 1073741824#32) = 0#32) ∧
  (∀ k, new_nc ≤ k → k < 4 * mv.toNat →
    scr[4224 + 29 * mv.toNat + k]? = scr_pre[4224 + 29 * mv.toNat + k]? ∧
    scr[4224 + 33 * mv.toNat + k]? = scr_pre[4224 + 33 * mv.toNat + k]? ∧
    scr[4224 + 37 * mv.toNat + k]? = scr_pre[4224 + 37 * mv.toNat + k]?)

public theorem compactClOk_init {scr_pre : List (BitVec 32)} {mv acap : BitVec 32}
    (_hok : FidK6BufOk scr_pre) (hmv : scr_pre[fkhMaxV]? = some mv)
    (hac : scr_pre[fkhAcap]? = some acap) :
    CompactClOk scr_pre scr_pre mv acap 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, hmv, rfl, rfl, hac,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem shrink_idx_div4 (a : BitVec 32) (ha : a.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 a * 4#64).toNat / 4 = a.toNat := by
  have h64 : (BitVec.setWidth 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h64, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]

public theorem compactClOk_set_arena {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off idx : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hidx : 4224 + 47 * mv.toNat ≤ idx) :
    CompactClOk scr_pre (scr.set idx v) mv acap new_nc dst_off := by
  have hmv : fkhMaxV = 4214 := rfl
  have hnc : fkhNc = 4193 := rfl
  have hal : fkhAlen = 4206 := rfl
  have hac : fkhAcap = 4207 := rfl
  have hnc_4 := hcl.1
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hcl.2.2.2.2.2.2.1 k hk
  · have := hcl.2.2.2.2.2.2.2 k hk1 hk2
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact this

public theorem compactClOk_set_4199 {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off) :
    CompactClOk scr_pre (scr.set 4199 v) mv acap new_nc dst_off := by
  have hmv : fkhMaxV = 4214 := rfl
  have hnc : fkhNc = 4193 := rfl
  have hal : fkhAlen = 4206 := rfl
  have hac : fkhAcap = 4207 := rfl
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hcl.2.2.2.2.2.2.1 k hk
  · have := hcl.2.2.2.2.2.2.2 k hk1 hk2
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact this

public theorem compactClOk_set_units {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off idx : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hidx : 4224 + 41 * mv.toNat ≤ idx) :
    CompactClOk scr_pre (scr.set idx v) mv acap new_nc dst_off := by
  have hmv : fkhMaxV = 4214 := rfl
  have hnc : fkhNc = 4193 := rfl
  have hal : fkhAlen = 4206 := rfl
  have hac : fkhAcap = 4207 := rfl
  have hnc_4 := hcl.1
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hcl.2.2.2.2.2.2.1 k hk
  · have := hcl.2.2.2.2.2.2.2 k hk1 hk2
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact this

public theorem compactClOk_of_watch {scr_pre scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (_hlen' : scr'.length = scr.length) (hfit : 4224 + 47 * mv.toNat ≤ scr.length)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv.toNat ∨
      (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr[idx]?) :
    CompactClOk scr_pre scr' mv acap new_nc dst_off := by
  have hmv : fkhMaxV = 4214 := rfl
  have hnc : fkhNc = 4193 := rfl
  have hal : fkhAlen = 4206 := rfl
  have hac : fkhAcap = 4207 := rfl
  have hnc_4 := hcl.1
  refine ⟨hcl.1, hcl.2.1, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [hpres fkhMaxV (by omega) (Or.inl (by omega))]; exact hcl.2.2.1
  · rw [hpres fkhNc (by omega) (Or.inl (by omega))]; exact hcl.2.2.2.1
  · rw [hpres fkhAlen (by omega) (Or.inl (by omega))]; exact hcl.2.2.2.2.1
  · rw [hpres fkhAcap (by omega) (Or.inl (by omega))]; exact hcl.2.2.2.2.2.1
  · rw [hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact hcl.2.2.2.2.2.2.1 k hk
  · have := hcl.2.2.2.2.2.2.2 k hk1 hk2
    rw [hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hpres _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact this

public theorem compactClOk_step {scr_pre scr : List (BitVec 32)} {mv acap dst_v sz aux : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (_hmv_lo : 256 ≤ mv.toNat) (hlen : 4224 + 47 * mv.toNat + acap.toNat ≤ scr.length)
    (hnc_lt : new_nc < 4 * mv.toNat) (hdst_eq : dst_v.toNat = dst_off)
    (hsz_lt : sz.toNat < 65536) (hfit : dst_off + sz.toNat ≤ acap.toNat) :
    let scr1 := scr.set (4224 + 29 * mv.toNat + new_nc) dst_v
    let scr2 := scr1.set (4224 + 33 * mv.toNat + new_nc) sz
    let scr3 := scr2.set (4224 + 37 * mv.toNat + new_nc) aux
    CompactClOk scr_pre scr3 mv acap (new_nc + 1) (dst_off + sz.toNat) := by
  intro scr1 scr2 scr3
  have hmv : fkhMaxV = 4214 := rfl
  have hnc : fkhNc = 4193 := rfl
  have hal : fkhAlen = 4206 := rfl
  have hac : fkhAcap = 4207 := rfl
  have hlen1 : scr1.length = scr.length := List.length_set
  have hlen2 : scr2.length = scr.length := by rw [List.length_set, hlen1]
  refine ⟨by omega, hfit, ?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]; exact hcl.2.2.1
  · dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.1
  · dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.1
  · dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.2.1
  · by_cases hk_eq : k = new_nc
    · subst hk_eq
      dsimp only [scr3, scr2, scr1]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega),
        List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by rw [hlen1]; omega),
        Option.getD_some, Option.getD_some, hdst_eq, shrink_and_16_id hsz_lt,
        shrink_and_core_zero_of_lt hsz_lt]
      exact ⟨Nat.le_refl _, rfl⟩
    · have hk_lt : k < new_nc := by omega
      dsimp only [scr3, scr2, scr1]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have h0 := hcl.2.2.2.2.2.2.1 k hk_lt
      exact ⟨by omega, h0.2⟩
  · dsimp only [scr3, scr2, scr1]
    have h0 := hcl.2.2.2.2.2.2.2 k (by omega) hk2
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    exact h0

public theorem shrink_bufOk_of_compact {scr_pre scr : List (BitVec 32)} {mv acap : BitVec 32}
    {new_nc dst_off : Nat}
    (hok_pre : FidK6BufOk scr_pre) (hmv_pre : scr_pre[fkhMaxV]? = some mv)
    (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hlen : scr.length = scr_pre.length) :
    FidK6BufOk scr := by
  have hfit_pre := fidK6BufOk_fit hok_pre
  have hnc_pre := fidK6BufOk_nc_le hok_pre
  have halen_pre := fidK6BufOk_alen_le hok_pre
  rw [hmv_pre, Option.getD_some] at hfit_pre hnc_pre
  rw [hac_pre, Option.getD_some] at hfit_pre halen_pre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩
  · rw [hcl.2.2.1]; simpa [hmv_pre] using hok_pre.1
  · rw [hcl.2.2.1]; simpa [hmv_pre] using hok_pre.2.1
  · rw [hcl.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some, Option.getD_some, hlen]; exact hfit_pre
  · rw [hlen]; exact hok_pre.2.2.2.1
  · rw [hcl.2.2.1, Option.getD_some, hcl.2.2.2.1]; exact hnc_pre
  · rw [hcl.2.2.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some]; exact halen_pre
  · rw [hcl.2.2.2.1] at hcid
    have hcid_4 : cid < 4 * mv.toNat := by omega
    have hcl_pre := hok_pre.2.2.2.2.2.2 cid hcid
    rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hcl_pre
    rw [hcl.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some, Option.getD_some]
    by_cases hlt : cid < new_nc
    · have hdst := hcl.2.1
      have hc := hcl.2.2.2.2.2.2.1 cid hlt
      exact ⟨by omega, fun hbad => absurd hc.2 hbad⟩
    · have heqs := hcl.2.2.2.2.2.2.2 cid (by omega) hcid_4
      rw [heqs.1, heqs.2.1, heqs.2.2]
      exact hcl_pre

public theorem shrink_bufOk_of_finish_compact {scr_pre scr : List (BitVec 32)}
    {mv acap new_nc_v dst_v nu_v : BitVec 32}
    (hok_pre : FidK6BufOk scr_pre) (hmv_pre : scr_pre[fkhMaxV]? = some mv)
    (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hcl : CompactClOk scr_pre scr mv acap new_nc_v.toNat dst_v.toNat)
    (hlen : scr.length = scr_pre.length) :
    let scr1 := (((scr.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v
    FidK6BufOk scr1 ∧
    scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
    scr1[fkhNc]? = some new_nc_v ∧ scr1[fkhOrigNc]? = some new_nc_v := by
  intro scr1
  have hfit_pre := fidK6BufOk_fit hok_pre
  rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hfit_pre
  have hmvs : fkhMaxV = 4214 := rfl
  have hncs : fkhNc = 4193 := rfl
  have honcs : fkhOrigNc = 4194 := rfl
  have hals : fkhAlen = 4206 := rfl
  have hacs : fkhAcap = 4207 := rfl
  have hmv_get : scr1[fkhMaxV]? = some mv := by
    dsimp only [scr1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hcl.2.2.1
  have hac_get : scr1[fkhAcap]? = some acap := by
    dsimp only [scr1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hcl.2.2.2.2.2.1
  have hnc_get : scr1[fkhNc]? = some new_nc_v := by
    dsimp only [scr1]
    rw [hncs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have honc_get : scr1[fkhOrigNc]? = some new_nc_v := by
    dsimp only [scr1]
    rw [honcs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [List.length_set]; omega)]
  have hal_get : scr1[fkhAlen]? = some dst_v := by
    dsimp only [scr1]
    rw [hals, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [List.length_set, List.length_set]; omega)]
  have hlen1 : scr1.length = scr.length := by
    dsimp only [scr1]; simp only [List.length_set]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩, hmv_get, hac_get, hnc_get, honc_get⟩
  · rw [hmv_get]; simpa [hmv_pre] using hok_pre.1
  · rw [hmv_get]; simpa [hmv_pre] using hok_pre.2.1
  · rw [hmv_get, hac_get, hlen1, hlen]; exact hfit_pre
  · rw [hlen1, hlen]; exact hok_pre.2.2.2.1
  · rw [hmv_get, hnc_get]; exact hcl.1
  · rw [hal_get, hac_get]; exact hcl.2.1
  · rw [hnc_get] at hcid
    rw [Option.getD_some] at hcid
    have hdst := hcl.2.1
    have hc := hcl.2.2.2.2.2.2.1 cid hcid
    rw [hmv_get, hac_get, Option.getD_some, Option.getD_some]
    dsimp only [scr1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact ⟨by omega, fun hbad => absurd hc.2 hbad⟩

public theorem shrink_bufOk_set_outside {scr scr' : List (BitVec 32)} {mv v : BitVec 32}
    {idx : Nat}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv) (heq : scr' = scr.set idx v)
    (hidx : (4200 ≤ idx ∧ idx ≤ 4203) ∨ (4224 ≤ idx ∧ idx < 4224 + 29 * mv.toNat) ∨
      4224 + 41 * mv.toNat ≤ idx) :
    FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv ∧ scr'[fkhAcap]? = scr[fkhAcap]? ∧
      scr'[fkhNc]? = scr[fkhNc]? ∧ scr'[fkhOrigNc]? = scr[fkhOrigNc]? := by
  have hmv' : fkhMaxV = 4214 := rfl
  have hnc' : fkhNc = 4193 := rfl
  have honc' : fkhOrigNc = 4194 := rfl
  have hal' : fkhAlen = 4206 := rfl
  have hac' : fkhAcap = 4207 := rfl
  subst heq
  have hne_mv : idx ≠ fkhMaxV := by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hne_nc : idx ≠ fkhNc := by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hne_onc : idx ≠ fkhOrigNc := by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hne_al : idx ≠ fkhAlen := by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hne_ac : idx ≠ fkhAcap := by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hnc_le := fidK6BufOk_nc_le hok
  rw [hmv, Option.getD_some] at hnc_le
  refine ⟨fidK6BufOk_of_pres hok List.length_set
    (List.getElem?_set_ne hne_mv) (List.getElem?_set_ne hne_nc)
    (List.getElem?_set_ne hne_al) (List.getElem?_set_ne hne_ac) fun cid hcid => ?_,
    by rw [List.getElem?_set_ne hne_mv]; exact hmv,
    List.getElem?_set_ne hne_ac, List.getElem?_set_ne hne_nc,
    List.getElem?_set_ne hne_onc⟩
  have hcid4 : cid < 4 * mv.toNat := by omega
  rw [hmv, Option.getD_some]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega)]
  · rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega)]
  · rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega)]
  · rw [List.getElem?_set_ne (by rcases hidx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega)]

public theorem shrink_bufOk_of_pickRandom {scr scr' : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv)
    (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) :
    FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv ∧ scr'[fkhAcap]? = scr[fkhAcap]? ∧
      scr'[fkhNc]? = scr[fkhNc]? ∧ scr'[fkhOrigNc]? = scr[fkhOrigNc]? := by
  have hfit := fidK6BufOk_fit hok
  have hnc_le := fidK6BufOk_nc_le hok
  rw [hmv, Option.getD_some] at hfit hnc_le
  have hghi : fkhGenHi = 4190 := rfl
  have hmv' : fkhMaxV = 4214 := rfl
  have hnc' : fkhNc = 4193 := rfl
  have honc' : fkhOrigNc = 4194 := rfl
  have hal' : fkhAlen = 4206 := rfl
  have hac' : fkhAcap = 4207 := rfl
  refine ⟨fidK6BufOk_of_pres hok hlen'
    (hpres fkhMaxV (by omega) (Or.inr (by omega)))
    (hpres fkhNc (by omega) (Or.inr (by omega)))
    (hpres fkhAlen (by omega) (Or.inr (by omega)))
    (hpres fkhAcap (by omega) (Or.inr (by omega))) fun cid hcid => ?_,
    by rw [hpres fkhMaxV (by omega) (Or.inr (by omega))]; exact hmv,
    hpres fkhAcap (by omega) (Or.inr (by omega)),
    hpres fkhNc (by omega) (Or.inr (by omega)),
    hpres fkhOrigNc (by omega) (Or.inr (by omega))⟩
  have hcid4 : cid < 4 * mv.toNat := by omega
  rw [hmv, Option.getD_some]
  have h33 := hpres (4224 + 33 * mv.toNat + cid) (by omega) (Or.inr (by omega))
  refine ⟨hpres _ (by omega) (Or.inr (by omega)), by rw [h33], by rw [h33],
    hpres _ (by omega) (Or.inr (by omega))⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
