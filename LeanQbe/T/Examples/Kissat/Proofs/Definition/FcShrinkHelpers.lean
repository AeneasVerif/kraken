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
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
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

/-! ## 4. Semantic Soundness Helpers (`DefK6Inv`, `DefK6OrigSubset`, `DefK6MaskCoversCore`) -/

/-- Transitivity of `DefK6OrigSubset` with `DefK6OrigPres`. -/
public theorem dk6_origSubset_of_origPres {s0 s1 s2 : List (BitVec 32)}
    (h01 : DefK6OrigSubset s0 s1) (h12 : DefK6OrigPres s1 s2) : DefK6OrigSubset s0 s2 := by
  intro cid2 hcid2
  have hcid1 : cid2 < (s1[fkhOrigNc]?.getD 0#32).toNat := by rw [← h12.1]; exact hcid2
  obtain ⟨cid0, hcid0, ha01, hs01, hl01⟩ := h01 cid2 hcid1
  obtain ⟨ha12, hs12, hl12⟩ := h12.2.2 cid2 hcid1
  refine ⟨cid0, hcid0, ha12.trans ha01, hs12.trans hs01, fun k hk => ?_⟩
  obtain ⟨k1, hk1, heq1⟩ := hl01 k hk
  obtain ⟨k2, hk2, heq2⟩ := hl12 k1 hk1
  exact ⟨k2, hk2, heq2.trans heq1⟩

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` when modifying only `idx` outside all K6 semantic
fields (`idx < 4192`, `idx ∈ {4200..4203}`, `4224 + 2*mv ≤ idx < 4224 + 5*mv`,
or `4224 + 47*mv + alen ≤ idx`). -/
public theorem dk6_inv_origSubset_of_set_irrel {scr0 scr : List (BitVec 32)} {idx : Nat}
    {v : BitVec 32} (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr)
    (hbuf' : FidK6BufOk (scr.set idx v))
    (hirrel : idx < 4192 ∨ (4200 ≤ idx ∧ idx ≤ 4203) ∨
      (4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
        idx < 4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
      4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAlen]?.getD 0#32).toNat ≤ idx) :
    DefK6Inv (scr.set idx v) ∧ DefK6OrigSubset scr0 (scr.set idx v) := by
  have hmv_lo := fidK6BufOk_mv_lo hinv.1
  have hnv_le := hinv.2.1.1
  have hnc_le := hinv.1.2.2.2.2.1
  have hnu_le := hinv.2.2.1.1
  have hte_le := hinv.2.2.2.2.1.1
  have hne : ∀ j, j ≠ idx → (scr.set idx v)[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hne_hdr : ∀ j, j ∈ [fkhNv, fkhNc, fkhOrigNc, fkhLvl, fkhTrlEnd, fkhIncons,
      fkhAlen, fkhAcap, fkhNunits, fkhMaxV] → j ≠ idx := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;>
      simp only [fkhNv, fkhNc, fkhOrigNc, fkhLvl, fkhTrlEnd, fkhIncons,
        fkhAlen, fkhAcap, fkhNunits, fkhMaxV] at * <;>
      omega
  have hmv : (scr.set idx v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (hne_hdr fkhMaxV (by simp))
  have hnc : (scr.set idx v)[fkhNc]? = scr[fkhNc]? := hne fkhNc (hne_hdr fkhNc (by simp))
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      (scr.set idx v)[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      (scr.set idx v)[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      (scr.set idx v)[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc =>
    ⟨hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega),
     hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega),
     hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      (scr.set idx v)[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk =>
    hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz (scr.set idx v) c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
      dk6Lit (scr.set idx v) c k = dk6Lit scr c k := fun c hc k hk => by
    have hend := (hinv.2.1.2.2.1 c hc).1
    have hka : dk6Off scr c + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hend; split at hend <;> omega
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv, (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        ((scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) := by omega
    rw [heq, har_eq _ hka]
  have horig : DefK6OrigPres scr (scr.set idx v) := by
    refine ⟨hne fkhOrigNc (hne_hdr fkhOrigNc (by simp)), hmv, fun c hc => ?_⟩
    have hlt : c < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hlt).2.2], hsz_eq c hlt,
      fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k hk⟩⟩
  refine ⟨⟨hbuf',
    dk6_clauses_congr hmv (hne _ (hne_hdr _ (by simp))) hnc (hne _ (hne_hdr _ (by simp)))
      (hne _ (hne_hdr _ (by simp))) hcl_eq har_eq hinv.2.1,
    dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _) (hne _ (hne_hdr _ (by simp)))
      (fun ui hui => hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv (hne _ (hne_hdr _ (by simp))) (by rw [hnc]; exact Nat.le_refl _)
      (fun l hl => ⟨hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega),
        hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)⟩)
      (fun w hw => ⟨hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega),
        hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 =>
        ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩) hch⟩,
    dk6_trail_congr hmv (hne _ (hne_hdr _ (by simp))) (by rw [hnc]; exact Nat.le_refl _)
      (hne _ (hne_hdr _ (by simp))) (hne _ (hne_hdr _ (by simp))) (hne _ (hne_hdr _ (by simp)))
      (fun u hu => ⟨hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega),
        hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)⟩)
      (fun i hi => hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega))
      (fun l hl => hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr hmv (hne _ (hne_hdr _ (by simp)))
      (fun u hu => by rw [hne _ (by rcases hirrel with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> omega)])
      hinv.2.2.2.2.2⟩,
    dk6_origSubset_of_origPres hsub horig⟩

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` across `kissat_def_pick_random`. -/
public theorem dk6_inv_origSubset_of_pickRandom {scr0 scr scr' : List (BitVec 32)}
    (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr) (hbuf' : FidK6BufOk scr')
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) :
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  have hfit := fidK6BufOk_fit hinv.1
  have hmv_lo := fidK6BufOk_mv_lo hinv.1
  have hnv_le := hinv.2.1.1
  have hnc_le := hinv.1.2.2.2.2.1
  have hal_le := hinv.1.2.2.2.2.2.1
  have hnu_le := hinv.2.2.1.1
  have hte_le := hinv.2.2.2.2.1.1
  have hgt : ∀ j < scr.length, fkhGenHi < j → scr'[j]? = scr[j]? :=
    fun j hj h => hpres j hj (Or.inr h)
  have hmv : scr'[fkhMaxV]? = scr[fkhMaxV]? :=
    hgt fkhMaxV (by unfold fkhMaxV; omega) (by decide)
  have hnc : scr'[fkhNc]? = scr[fkhNc]? := hgt fkhNc (by unfold fkhNc; omega) (by decide)
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc =>
    ⟨hgt _ (by omega) (by unfold fkhGenHi; omega),
     hgt _ (by omega) (by unfold fkhGenHi; omega),
     hgt _ (by omega) (by unfold fkhGenHi; omega)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk =>
    hgt _ (by omega) (by unfold fkhGenHi; omega)
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
      dk6Lit scr' c k = dk6Lit scr c k := fun c hc k hk => by
    have hend := (hinv.2.1.2.2.1 c hc).1
    have hka : dk6Off scr c + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hend; split at hend <;> omega
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv, (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        ((scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) := by omega
    rw [heq, har_eq _ hka]
  have horig : DefK6OrigPres scr scr' := by
    refine ⟨hgt fkhOrigNc (by unfold fkhOrigNc; omega) (by decide), hmv, fun c hc => ?_⟩
    have hlt : c < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hlt).2.2], hsz_eq c hlt,
      fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k hk⟩⟩
  refine ⟨⟨hbuf',
    dk6_clauses_congr hmv (hgt fkhNv (by unfold fkhNv; omega) (by decide)) hnc
      (hgt fkhOrigNc (by unfold fkhOrigNc; omega) (by decide))
      (hgt fkhAlen (by unfold fkhAlen; omega) (by decide)) hcl_eq har_eq hinv.2.1,
    dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _)
      (hgt fkhNunits (by unfold fkhNunits; omega) (by decide))
      (fun ui hui => hgt _ (by omega) (by unfold fkhGenHi; omega))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv (hgt fkhNv (by unfold fkhNv; omega) (by decide))
      (by rw [hnc]; exact Nat.le_refl _)
      (fun l hl => ⟨hgt _ (by omega) (by unfold fkhGenHi; omega),
        hgt _ (by omega) (by unfold fkhGenHi; omega)⟩)
      (fun w hw => ⟨hgt _ (by omega) (by unfold fkhGenHi; omega),
        hgt _ (by omega) (by unfold fkhGenHi; omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 =>
        ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩) hch⟩,
    dk6_trail_congr hmv (hgt fkhNv (by unfold fkhNv; omega) (by decide))
      (by rw [hnc]; exact Nat.le_refl _)
      (hgt fkhLvl (by unfold fkhLvl; omega) (by decide))
      (hgt fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide))
      (hgt fkhIncons (by unfold fkhIncons; omega) (by decide))
      (fun u hu => ⟨hgt _ (by omega) (by unfold fkhGenHi; omega),
        hgt _ (by omega) (by unfold fkhGenHi; omega)⟩)
      (fun i hi => hgt _ (by omega) (by unfold fkhGenHi; omega))
      (fun l hl => hgt _ (by omega) (by unfold fkhGenHi; omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr hmv (hgt fkhNv (by unfold fkhNv; omega) (by decide))
      (fun u hu => by rw [hgt _ (by omega) (by unfold fkhGenHi; omega)]) hinv.2.2.2.2.2⟩,
    dk6_origSubset_of_origPres hsub horig⟩

/-- Semantic invariant for the compaction loop in `kissat_def_kitten_shrink_and_shuffle`. -/
@[expose] public def CompactSem (scr0 scr_pre scr : List (BitVec 32))
    (mv nv onc new_nc dst_off nunits cid : Nat) : Prop :=
  scr[fkhMaxV]? = scr0[fkhMaxV]? ∧
  scr[fkhNv]? = scr0[fkhNv]? ∧
  scr[fkhLvl]?.getD 0#32 = 0#32 ∧
  scr[fkhTrlEnd]?.getD 0#32 = 0#32 ∧
  (∀ v < nv, scr[4224 + v]?.getD 0#32 = 0#32 ∧
    scr[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (∀ l < 2 * nv, scr[4224 + 9 * mv + l]?.getD 0#32 = 0#32) ∧
  DefK6FlagsClean scr ∧
  (cid < onc → dst_off ≤ dk6Off scr_pre cid) ∧
  dst_off ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat ∧
  (∀ k, dst_off ≤ k → k < (scr_pre[fkhAlen]?.getD 0#32).toNat →
    scr[4224 + 47 * mv + k]? = scr_pre[4224 + 47 * mv + k]?) ∧
  (∀ c < new_nc,
    dk6Off scr c + dk6Sz scr c ≤ dst_off ∧ ¬ dk6IsLrn scr c ∧
    (∀ k < dk6Sz scr c, dk6Lit scr c k < 2 * nv) ∧
    ∃ c0 < onc, dk6Aux scr c = dk6Aux scr0 c0 ∧ dk6Sz scr c = dk6Sz scr0 c0 ∧
      ∀ k < dk6Sz scr0 c0, dk6Lit scr c k = dk6Lit scr0 c0 k) ∧
  (∀ c1 c2, c1 < c2 → c2 < new_nc → dk6Off scr c1 + dk6Sz scr c1 ≤ dk6Off scr c2) ∧
  (∀ u < nunits,
    let c := (scr[4224 + 41 * mv + u]?.getD 0#32).toNat
    c < new_nc ∧ dk6Sz scr c = 1) ∧
  (let inc := scr[fkhIncons]?.getD 0xFFFFFFFF#32
   inc ≠ 0xFFFFFFFF#32 → inc.toNat < new_nc ∧ dk6Sz scr inc.toNat = 0) ∧
  (∃ chains, DefK6WatchesOkWith scr chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc)

/-- Initial `CompactSem` before compaction (`new_nc = dst_off = nunits = cid = 0`). -/
public theorem compactSem_init {scr0 scr_pre : List (BitVec 32)} {mv nv onc : Nat}
    (_hinv0 : DefK6Inv scr0)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (_honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hmv : scr_pre[fkhMaxV]? = scr0[fkhMaxV]?)
    (hnv : scr_pre[fkhNv]? = scr0[fkhNv]?)
    (_hnc : scr_pre[fkhNc]? = scr0[fkhNc]?)
    (_honc : scr_pre[fkhOrigNc]? = scr0[fkhOrigNc]?)
    (_halen : scr_pre[fkhAlen]? = scr0[fkhAlen]?)
    (hlvl : scr_pre[fkhLvl]?.getD 0#32 = 0#32)
    (hte : scr_pre[fkhTrlEnd]?.getD 0#32 = 0#32)
    (hinc : scr_pre[fkhIncons]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlr : ∀ v < nv, scr_pre[4224 + v]?.getD 0#32 = 0#32 ∧
      scr_pre[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32)
    (hvw : ∀ l < 2 * nv, scr_pre[4224 + 9 * mv + l]?.getD 0#32 = 0#32 ∧
      scr_pre[4224 + 11 * mv + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      scr_pre[4224 + 45 * mv + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hfl : DefK6FlagsClean scr_pre) :
    CompactSem scr0 scr_pre scr_pre mv nv onc 0 0 0 0 := by
  refine ⟨hmv, hnv, hlvl, hte, hlr, fun l hl => (hvw l hl).1, hfl,
    fun _ => Nat.zero_le _, Nat.zero_le _, fun _ _ _ => rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd hinc h,
    List.replicate (2 * nv) [], ?_, ?_⟩
  · have hmv_p : (scr_pre[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv, hmv0]
    have hnv_p : (scr_pre[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv, hnv0]
    dsimp only [DefK6WatchesOkWith]
    rw [hmv_p, hnv_p]
    refine ⟨by simp, by simp [List.flatten_replicate_nil], fun l hl => ?_,
      fun l hl w hw => by simp [hl] at hw,
      fun l1 hl1 _ _ w1 hw1 => by simp [hl1] at hw1⟩
    simp only [List.getElem?_replicate, hl, ite_true, Option.getD_some, List.getLast?_nil]
    rw [(hvw l hl).2.1, (hvw l hl).2.2]
    exact ⟨.nil, rfl⟩
  · simp [List.flatten_replicate_nil]

/-- Pure helper: `CompactSem` advances `cid → cid + 1` when skipping a non-core clause. -/
public theorem compactSem_skip {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat}
    (hcl_pre : DefK6ClausesOk scr_pre) (honc_pre : (scr_pre[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc new_nc dst_off nunits cid)
    (hcid : cid < onc) :
    CompactSem scr0 scr_pre scr mv nv onc new_nc dst_off nunits (cid + 1) := by
  refine ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.1, fun hcid1 => ?_, hcs.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have h1 := hcs.2.2.2.2.2.2.2.1 hcid
  have hnc_ge : onc ≤ (scr_pre[fkhNc]?.getD 0#32).toNat := by rw [← honc_pre]; exact hcl_pre.2.1
  have h2 := hcl_pre.2.2.2 cid (cid + 1) (Nat.lt_succ_self cid) (by omega)
  have h3 : dk6Off scr_pre cid ≤ dk6End scr_pre cid := by
    unfold dk6End; split <;> omega
  omega

/-- Pure helper: shifting clause `cid`'s literals into `[dst_off .. dst_off + sz)` preserves all
non-arena entries, all compacted clauses `< new_nc`, and all arena entries `≥ src_off + sz`. -/
public theorem compactSem_after_cls {scr0 scr_pre scr1 scr2 scr3 : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {dst_v sz aux : BitVec 32}
    (hinv0 : DefK6Inv scr0) (hcl_pre : DefK6ClausesOk scr_pre)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hpre_eq : scr_pre[fkhMaxV]? = scr0[fkhMaxV]? ∧ scr_pre[fkhOrigNc]? = scr0[fkhOrigNc]? ∧
      (∀ c < onc, scr_pre[4224 + 29 * mv + c]? = scr0[4224 + 29 * mv + c]? ∧
        scr_pre[4224 + 33 * mv + c]? = scr0[4224 + 33 * mv + c]? ∧
        scr_pre[4224 + 37 * mv + c]? = scr0[4224 + 37 * mv + c]?) ∧
      (∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
        scr_pre[4224 + 47 * mv + k]? = scr0[4224 + 47 * mv + k]?))
    (hpre_al : scr_pre[fkhAlen]? = scr0[fkhAlen]?)
    (hmv_lo : 256 ≤ mv) (hnc_lt : new_nc < 4 * mv) (hnu_4 : nunits ≤ 4 * mv)
    (hcid : cid < onc) (_hnc_cid : new_nc ≤ cid)
    (hlen2 : 4224 + 47 * mv + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr2.length)
    (hcs1 : CompactSem scr0 scr_pre scr1 mv nv onc new_nc dst_off nunits cid)
    (hscr12_ne : ∀ idx, idx < 4224 + 47 * mv + dst_off → scr2[idx]? = scr1[idx]?)
    (hscr12_hi : ∀ k, dst_off + sz.toNat ≤ k →
      scr2[4224 + 47 * mv + k]? = scr1[4224 + 47 * mv + k]?)
    (hscr12_cp : ∀ m < dk6Sz scr_pre cid,
      scr2[4224 + 47 * mv + dst_off + m]? = scr_pre[4224 + 47 * mv + dk6Off scr_pre cid + m]?)
    (hdst_v : dst_v.toNat = dst_off)
    (hsz_eq : sz.toNat = dk6Sz scr_pre cid) (hsz_lt : sz.toNat < 65536)
    (haux_eq : aux.toNat = dk6Aux scr_pre cid)
    (hscr3 : scr3 = ((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) :
    scr3[fkhMaxV]? = scr0[fkhMaxV]? ∧ scr3[fkhNv]? = scr0[fkhNv]? ∧
    scr3[fkhLvl]?.getD 0#32 = 0#32 ∧ scr3[fkhTrlEnd]?.getD 0#32 = 0#32 ∧
    (∀ v < nv, scr3[4224 + v]?.getD 0#32 = 0#32 ∧
      scr3[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
    (∀ l < 2 * nv, scr3[4224 + 9 * mv + l]?.getD 0#32 = 0#32) ∧
    DefK6FlagsClean scr3 ∧
    (cid + 1 < onc → dst_off + sz.toNat ≤ dk6Off scr_pre (cid + 1)) ∧
    dst_off + sz.toNat ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat ∧
    (∀ k, dst_off + sz.toNat ≤ k → k < (scr_pre[fkhAlen]?.getD 0#32).toNat →
      scr3[4224 + 47 * mv + k]? = scr_pre[4224 + 47 * mv + k]?) ∧
    (∀ c < new_nc + 1,
      dk6Off scr3 c + dk6Sz scr3 c ≤ dst_off + sz.toNat ∧ ¬ dk6IsLrn scr3 c ∧
      (∀ k < dk6Sz scr3 c, dk6Lit scr3 c k < 2 * nv) ∧
      ∃ c0 < onc, dk6Aux scr3 c = dk6Aux scr0 c0 ∧ dk6Sz scr3 c = dk6Sz scr0 c0 ∧
        ∀ k < dk6Sz scr0 c0, dk6Lit scr3 c k = dk6Lit scr0 c0 k) ∧
    (∀ c1 c2, c1 < c2 → c2 < new_nc + 1 → dk6Off scr3 c1 + dk6Sz scr3 c1 ≤ dk6Off scr3 c2) ∧
    (∀ u < nunits,
      let c := (scr3[4224 + 41 * mv + u]?.getD 0#32).toNat
      c < new_nc + 1 ∧ dk6Sz scr3 c = 1) ∧
    (let inc := scr3[fkhIncons]?.getD 0xFFFFFFFF#32
     inc ≠ 0xFFFFFFFF#32 → inc.toNat < new_nc + 1 ∧ dk6Sz scr3 inc.toNat = 0) ∧
    (∃ chains, DefK6WatchesOkWith scr3 chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc) ∧
    (dk6Off scr3 new_nc = dst_off ∧ dk6Sz scr3 new_nc = sz.toNat ∧
      ∀ m < sz.toNat, dk6Lit scr3 new_nc m < 2 * nv) := by
  subst hscr3
  have hmv_pre : (scr_pre[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hpre_eq.1, hmv0]
  have honc_pre : (scr_pre[fkhOrigNc]?.getD 0#32).toNat = onc := by rw [hpre_eq.2.1, honc0]
  have hnc_pre_ge : onc ≤ (scr_pre[fkhNc]?.getD 0#32).toNat := by rw [← honc_pre]; exact hcl_pre.2.1
  have hcid_nc : cid < (scr_pre[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hnc_pre_ge
  have hcid_nc0 : cid < (scr0[fkhNc]?.getD 0#32).toNat :=
    Nat.lt_of_lt_of_le (by rw [honc0]; exact hcid) hinv0.2.1.2.1
  have hcid_nlrn : ¬ dk6IsLrn scr_pre cid := by
    have h0 := (hinv0.2.1.2.2.1 cid hcid_nc0).2.2.1.mp (by rw [honc0]; exact hcid)
    dsimp only [dk6IsLrn, dk6Meta] at h0 ⊢
    rw [hmv_pre, (hpre_eq.2.2.1 cid hcid).2.1, ← hmv0]; exact h0
  have hcid_end : dk6End scr_pre cid = dk6Off scr_pre cid + dk6Sz scr_pre cid := by
    unfold dk6End; split <;> first | exact absurd ‹_› hcid_nlrn | rfl
  have hcid_al : dk6Off scr_pre cid + dk6Sz scr_pre cid ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat := by
    rw [← hcid_end]; exact (hcl_pre.2.2.1 cid hcid_nc).1
  have hdst_le_src : dst_off ≤ dk6Off scr_pre cid := hcs1.2.2.2.2.2.2.2.1 hcid
  have hne3 : ∀ j, j ≠ 4224 + 29 * mv + new_nc → j ≠ 4224 + 33 * mv + new_nc →
      j ≠ 4224 + 37 * mv + new_nc →
      (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[j]? = scr2[j]? :=
    fun _ h1 h2 h3 => by
      rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hlo3 : ∀ j < 4224 + 47 * mv + dst_off,
      j ≠ 4224 + 29 * mv + new_nc → j ≠ 4224 + 33 * mv + new_nc →
      j ≠ 4224 + 37 * mv + new_nc →
      (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[j]? = scr1[j]? :=
    fun j hj h1 h2 h3 => (hne3 j h1 h2 h3).trans (hscr12_ne j hj)
  have hmv3 : (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[fkhMaxV]? =
      scr0[fkhMaxV]? := by
    rw [hlo3 fkhMaxV (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
      (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)]; exact hcs1.1
  have hnv3 : (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[fkhNv]? =
      scr0[fkhNv]? := by
    rw [hlo3 fkhNv (by unfold fkhNv; omega) (by unfold fkhNv; omega)
      (by unfold fkhNv; omega) (by unfold fkhNv; omega)]; exact hcs1.2.1
  have hmv3_n : ((((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[fkhMaxV]?.getD 0#32).toNat =
      mv := by rw [hmv3, hmv0]
  have hmv1_n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs1.1, hmv0]
  have hnv_le : nv ≤ mv := by rw [← hnv0, ← hmv0]; exact hinv0.2.1.1
  have hoff_new : dk6Off (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc = dst_off := by
    dsimp only [dk6Off]; rw [hmv3_n, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some, hdst_v]
  have hmeta_new : dk6Meta (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc = sz := by
    dsimp only [dk6Meta]; rw [hmv3_n, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
  have hsz_new : dk6Sz (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc = sz.toNat := by
    dsimp only [dk6Sz]; rw [hmeta_new]; exact shrink_and_16_id hsz_lt
  have haux_new : dk6Aux (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc = aux.toNat := by
    dsimp only [dk6Aux]; rw [hmv3_n, List.getElem?_set_self (by simp; omega), Option.getD_some]
  have hsz_p0 : dk6Sz scr_pre cid = dk6Sz scr0 cid := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).2.1]
  have haux_p0 : dk6Aux scr_pre cid = dk6Aux scr0 cid := by
    dsimp only [dk6Aux]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).2.2]
  have hlit_new : ∀ m < sz.toNat,
      dk6Lit (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc m =
      dk6Lit scr0 cid m := fun m hm => by
    dsimp only [dk6Lit]; rw [hmv3_n, hoff_new, hne3 _ (by omega) (by omega) (by omega)]
    rw [hscr12_cp m (by omega)]
    have hoff_p0 : dk6Off scr_pre cid = dk6Off scr0 cid := by
      dsimp only [dk6Off]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).1]
    have hka : dk6Off scr0 cid + m < (scr0[fkhAlen]?.getD 0#32).toNat := by
      rw [← hoff_p0, ← hpre_al]; omega
    have heq : 4224 + 47 * mv + dk6Off scr_pre cid + m =
        4224 + 47 * mv + (dk6Off scr0 cid + m) := by omega
    rw [heq, hpre_eq.2.2.2 _ hka, hmv0]
    have heq2 : 4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr0 cid + m) =
        4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + dk6Off scr0 cid + m := by omega
    rw [← hmv0, heq2]
  have hlit_new_lt : ∀ m < sz.toNat,
      dk6Lit (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) new_nc m < 2 * nv :=
    fun m hm => by
      rw [hlit_new m hm, ← hnv0]
      exact (hinv0.2.1.2.2.1 cid hcid_nc0).2.1 m (by rw [← hsz_p0]; omega)
  have hold_cl : ∀ c < new_nc,
      dk6Off (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) c = dk6Off scr1 c ∧
      dk6Meta (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) c = dk6Meta scr1 c ∧
      dk6Aux (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) c = dk6Aux scr1 c :=
    fun c hc => by
      dsimp only [dk6Off, dk6Meta, dk6Aux]
      rw [hmv3_n, hmv1_n,
        hlo3 _ (by omega) (by omega) (by omega) (by omega),
        hlo3 _ (by omega) (by omega) (by omega) (by omega),
        hlo3 _ (by omega) (by omega) (by omega) (by omega)]
      exact ⟨rfl, rfl, rfl⟩
  have hold_sz : ∀ c < new_nc,
      dk6Sz (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) c = dk6Sz scr1 c :=
    fun c hc => by dsimp only [dk6Sz]; rw [(hold_cl c hc).2.1]
  have hold_lit : ∀ c < new_nc, ∀ k < dk6Sz scr1 c,
      dk6Lit (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) c k =
      dk6Lit scr1 c k := fun c hc k hk => by
    have hce := (hcs1.2.2.2.2.2.2.2.2.2.2.1 c hc).1
    dsimp only [dk6Lit]
    rw [hmv3_n, hmv1_n, (hold_cl c hc).1,
      hlo3 _ (by omega) (by omega) (by omega) (by omega)]
  refine ⟨hmv3, hnv3,
    by rw [hlo3 fkhLvl (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)
      (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)]; exact hcs1.2.2.1,
    by rw [hlo3 fkhTrlEnd (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)]; exact hcs1.2.2.2.1,
    fun v hv => by
      rw [hlo3 (4224 + v) (by omega) (by omega) (by omega) (by omega),
        hlo3 (4224 + mv + v) (by omega) (by omega) (by omega) (by omega)]
      exact hcs1.2.2.2.2.1 v hv,
    fun l hl => by
      rw [hlo3 (4224 + 9 * mv + l) (by omega) (by omega) (by omega) (by omega)]
      exact hcs1.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr (by rw [hmv3, hcs1.1]) (by rw [hnv3, hcs1.2.1]) (fun v hv => by
      rw [hcs1.2.1, hnv0] at hv
      rw [hcs1.1, hmv0, hlo3 (4224 + 6 * mv + v) (by omega) (by omega) (by omega) (by omega)])
      hcs1.2.2.2.2.2.2.1,
    fun hcid1 => by
      have h2 := hcl_pre.2.2.2 cid (cid + 1) (Nat.lt_succ_self cid) (by omega)
      rw [hcid_end] at h2; omega,
    by omega,
    fun k hk1 hk2 => by
      rw [hne3 _ (by omega) (by omega) (by omega), hscr12_hi k hk1]
      exact hcs1.2.2.2.2.2.2.2.2.2.1 k (by omega) hk2,
    fun c hc => ?_, fun c1 c2 h12 h2 => ?_, fun u hu => ?_, fun hinc => ?_, ?_,
    ⟨hoff_new, hsz_new, hlit_new_lt⟩⟩
  · by_cases hce : c = new_nc
    · subst hce
      refine ⟨by rw [hoff_new, hsz_new]; exact Nat.le_refl _, by
        dsimp only [dk6IsLrn]; rw [hmeta_new]
        exact fun h => h (shrink_and_core_zero_of_lt hsz_lt),
        fun k hk => hlit_new_lt k (by rw [hsz_new] at hk; exact hk),
        cid, hcid, by rw [haux_new, haux_eq, haux_p0], by rw [hsz_new, hsz_eq, hsz_p0],
        fun k hk => hlit_new k (by rw [hsz_eq, hsz_p0]; exact hk)⟩
    · have hclt : c < new_nc := by omega
      have ho := hcs1.2.2.2.2.2.2.2.2.2.2.1 c hclt
      refine ⟨by rw [(hold_cl c hclt).1, hold_sz c hclt]; omega,
        by dsimp only [dk6IsLrn]; rw [(hold_cl c hclt).2.1]; exact ho.2.1,
        fun k hk => by
          rw [hold_sz c hclt] at hk; rw [hold_lit c hclt k hk]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hold_cl c hclt).2.2]; exact ha0,
        by rw [hold_sz c hclt]; exact hs0,
        fun k hk => by rw [hold_lit c hclt k (by rw [hs0]; exact hk)]; exact hl0 k hk⟩
  · by_cases hc2 : c2 = new_nc
    · subst hc2
      have h1 := (hcs1.2.2.2.2.2.2.2.2.2.2.1 c1 h12).1
      rw [(hold_cl c1 h12).1, hold_sz c1 h12, hoff_new]; exact h1
    · have hc2' : c2 < new_nc := by omega
      have hc1' : c1 < new_nc := Nat.lt_trans h12 hc2'
      rw [(hold_cl c1 hc1').1, hold_sz c1 hc1', (hold_cl c2 hc2').1]
      exact hcs1.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 hc2'
  · rw [hlo3 (4224 + 41 * mv + u) (by omega) (by omega) (by omega) (by omega)]
    have ⟨hlt, hsz1⟩ := hcs1.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    exact ⟨Nat.lt_succ_of_lt hlt, by rw [hold_sz _ hlt]; exact hsz1⟩
  · rw [hlo3 fkhIncons (by unfold fkhIncons; omega) (by unfold fkhIncons; omega)
      (by unfold fkhIncons; omega) (by unfold fkhIncons; omega)] at hinc ⊢
    have ⟨hlt, hsz0⟩ := hcs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
    exact ⟨Nat.lt_succ_of_lt hlt, by rw [hold_sz _ hlt]; exact hsz0⟩
  · obtain ⟨chs, hch, hw_lt⟩ := hcs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnc3 : (((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
        (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux)[fkhNc]? =
        scr1[fkhNc]? :=
      hlo3 fkhNc (by unfold fkhNc; omega) (by unfold fkhNc; omega)
        (by unfold fkhNc; omega) (by unfold fkhNc; omega)
    refine ⟨chs, ?_, hw_lt⟩
    dsimp only [DefK6WatchesOkWith] at hch ⊢
    rw [hmv3, hmv0, hnv3, hnv0]
    rw [hcs1.1, hmv0, hcs1.2.1, hnv0] at hch
    refine ⟨hch.1, hch.2.1, fun l hl => ?_, fun l hl w hw => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
    · have ⟨h1, h2⟩ := hch.2.2.1 l hl
      rw [hlo3 (4224 + 11 * mv + l) (by omega) (by omega) (by omega) (by omega),
        hlo3 (4224 + 45 * mv + l) (by omega) (by omega) (by omega) (by omega)]
      refine ⟨dk6_wchain_congr (fun w hmem => ?_) h1, h2⟩
      have hw_fl : w ∈ chs.flatten := List.mem_flatten.mpr
        ⟨chs[l]?.getD [],
          by rw [List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _, hmem⟩
      have hw_b : w < 2 * new_nc := hw_lt w hw_fl
      exact hlo3 (4224 + 13 * mv + w) (by omega) (by omega) (by omega) (by omega)
    · have hw_fl : w ∈ chs.flatten := List.mem_flatten.mpr
        ⟨chs[l]?.getD [], by rw [List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _, hw⟩
      have hw_b : w < 2 * new_nc := hw_lt w hw_fl
      have hw0 := hch.2.2.2.1 l hl w hw
      have hc_lt : w / 2 < new_nc := by omega
      rw [hnc3, hold_sz _ hc_lt, hold_lit _ hc_lt 0 (by omega), hold_lit _ hc_lt 1 (by omega),
        hlo3 (4224 + 21 * mv + w) (by omega) (by omega) (by omega) (by omega)]
      exact hw0
    · have hw_fl : w1 ∈ chs.flatten := List.mem_flatten.mpr
        ⟨chs[l1]?.getD [],
          by rw [List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _, hw1⟩
      have hw_b : w1 < 2 * new_nc := hw_lt w1 hw_fl
      have hw10 := hch.2.2.2.1 l1 hl1 w1 hw1
      have hc_lt : w1 / 2 < new_nc := by omega
      rw [hold_lit _ hc_lt 0 (by omega), hold_lit _ hc_lt 1 (by omega)]
      exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv

/-- After compaction finishes and writes `nc = orig_nc = new_nc`, `alen = dst_off`, `nunits = nu`,
`CompactSem` yields full `DefK6Inv` and `DefK6OrigSubset`. -/
public theorem compactSem_finish {scr0 scr_pre scr1 scrf : List (BitVec 32)}
    {mv nv onc : Nat} {new_nc_v dst_v nu_v : BitVec 32}
    (hinv0 : DefK6Inv scr0)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (honc_2mv : onc ≤ 2 * mv) (hnc_le : new_nc_v.toNat ≤ onc) (hnu_le : nu_v.toNat ≤ new_nc_v.toNat)
    (hbuf_f : FidK6BufOk scrf)
    (hcs : CompactSem scr0 scr_pre scr1 mv nv onc new_nc_v.toNat dst_v.toNat nu_v.toNat onc)
    (hscrf : scrf = (((scr1.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v) :
    DefK6Inv scrf ∧ DefK6OrigSubset scr0 scrf := by
  subst hscrf
  have hmin := fidK6BufOk_min_len hbuf_f
  simp only [List.length_set] at hmin
  have hmv_lo := fidK6BufOk_mv_lo hinv0.1; rw [hmv0] at hmv_lo
  have hnv_le : nv ≤ mv := by rw [← hnv0, ← hmv0]; exact hinv0.2.1.1
  let sf := (((scr1.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v
  have hne : ∀ j, j ≠ 4193 → j ≠ 4194 → j ≠ 4206 → j ≠ 4211 → sf[j]? = scr1[j]? :=
    fun _ h1 h2 h3 h4 => by
      dsimp only [sf]
      rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
        List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hmv_f : sf[fkhMaxV]? = scr0[fkhMaxV]? := by
    rw [hne fkhMaxV (by decide) (by decide) (by decide) (by decide)]; exact hcs.1
  have hnv_f : sf[fkhNv]? = scr0[fkhNv]? := by
    rw [hne fkhNv (by decide) (by decide) (by decide) (by decide)]; exact hcs.2.1
  have hnc_f : sf[fkhNc]?.getD 0#32 = new_nc_v := by
    dsimp only [sf]; unfold fkhNc
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by unfold fidK6MinLen at hmin; omega), Option.getD_some]
  have honc_f : sf[fkhOrigNc]?.getD 0#32 = new_nc_v := by
    dsimp only [sf]; unfold fkhOrigNc
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp; unfold fidK6MinLen at hmin; omega), Option.getD_some]
  have hal_f : sf[fkhAlen]?.getD 0#32 = dst_v := by
    dsimp only [sf]; unfold fkhAlen
    rw [List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp; unfold fidK6MinLen at hmin; omega), Option.getD_some]
  have hnu_f : sf[fkhNunits]?.getD 0#32 = nu_v := by
    dsimp only [sf]; unfold fkhNunits
    rw [List.getElem?_set_self (by simp; unfold fidK6MinLen at hmin; omega), Option.getD_some]
  have hmv_fn : (sf[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv_f, hmv0]
  have hmv_1n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hcl_eq : ∀ c,
      dk6Off sf c = dk6Off scr1 c ∧ dk6Meta sf c = dk6Meta scr1 c ∧
      dk6Aux sf c = dk6Aux scr1 c :=
    fun c => by
      dsimp only [dk6Off, dk6Meta, dk6Aux]
      rw [hmv_fn, hmv_1n,
        hne _ (by omega) (by omega) (by omega) (by omega),
        hne _ (by omega) (by omega) (by omega) (by omega),
        hne _ (by omega) (by omega) (by omega) (by omega)]
      exact ⟨rfl, rfl, rfl⟩
  have hsz_eq : ∀ c, dk6Sz sf c = dk6Sz scr1 c :=
    fun c => by dsimp only [dk6Sz]; rw [(hcl_eq c).2.1]
  have hlit_eq : ∀ c k, dk6Lit sf c k = dk6Lit scr1 c k := fun c k => by
    dsimp only [dk6Lit]
    rw [hmv_fn, hmv_1n, (hcl_eq c).1, hne _ (by omega) (by omega) (by omega) (by omega)]
  have hcl_ok : DefK6ClausesOk sf := by
    dsimp only [DefK6ClausesOk]
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f, honc_f, hal_f]
    refine ⟨hnv_le, Nat.le_refl _, fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      have hnlrn : ¬ dk6IsLrn sf c := by
        dsimp only [dk6IsLrn]; rw [(hcl_eq c).2.1]; exact ho.2.1
      have hend : dk6End sf c = dk6Off scr1 c + dk6Sz scr1 c := by
        unfold dk6End; split
        · exact absurd ‹_› hnlrn
        · have h1 := (hcl_eq c).1; have h2 := hsz_eq c; omega
      refine ⟨by rw [hend]; exact ho.1,
        fun k hk => by rw [hsz_eq c] at hk; rw [hlit_eq c k]; exact ho.2.2.1 k hk,
        ⟨fun _ => hnlrn, fun _ => hc⟩, fun h => absurd h hnlrn⟩
    · have ho1 := hcs.2.2.2.2.2.2.2.2.2.2.1 c1 (Nat.lt_trans h12 h2)
      have hnlrn : ¬ dk6IsLrn sf c1 := by
        dsimp only [dk6IsLrn]; rw [(hcl_eq c1).2.1]; exact ho1.2.1
      have hend : dk6End sf c1 = dk6Off scr1 c1 + dk6Sz scr1 c1 := by
        unfold dk6End; split
        · exact absurd ‹_› hnlrn
        · have h1 := (hcl_eq c1).1; have h2 := hsz_eq c1; omega
      rw [hend, (hcl_eq c2).1]
      exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2
  have hun_ok : DefK6UnitsOk sf := by
    dsimp only [DefK6UnitsOk]
    rw [hmv_f, hmv0, hnc_f, hnu_f]
    refine ⟨by omega, fun u hu => ?_⟩
    rw [hne _ (by omega) (by omega) (by omega) (by omega), hsz_eq]
    exact hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
  have hw_ok : DefK6WatchesOk sf := by
    obtain ⟨chs, hch, hw_lt⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨chs, ?_⟩
    dsimp only [DefK6WatchesOkWith] at hch ⊢
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f]
    rw [hcs.1, hmv0, hcs.2.1, hnv0] at hch
    refine ⟨hch.1, hch.2.1, fun l hl => ?_, fun l hl w hw => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne' hdiv => ?_⟩
    · have ⟨h1, h2⟩ := hch.2.2.1 l hl
      rw [hne (4224 + 11 * mv + l) (by omega) (by omega) (by omega) (by omega),
        hne (4224 + 45 * mv + l) (by omega) (by omega) (by omega) (by omega)]
      exact ⟨dk6_wchain_congr (fun w _ => hne _ (by omega) (by omega) (by omega) (by omega)) h1, h2⟩
    · have hw_fl : w ∈ chs.flatten := List.mem_flatten.mpr
        ⟨chs[l]?.getD [], by rw [List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _, hw⟩
      have hw0 := hch.2.2.2.1 l hl w hw
      rw [hsz_eq, hlit_eq, hlit_eq, hne _ (by omega) (by omega) (by omega) (by omega)]
      exact ⟨hw_lt w hw_fl, hw0.2.1, hw0.2.2.1, hw0.2.2.2⟩
    · rw [hlit_eq, hlit_eq]
      exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne' hdiv
  have htr_ok : DefK6TrailOk sf := by
    dsimp only [DefK6TrailOk, DefK6TrailOkAt]
    have hlvl_f : sf[fkhLvl]?.getD 0#32 = 0#32 := by
      rw [hne fkhLvl (by decide) (by decide) (by decide) (by decide)]; exact hcs.2.2.1
    have hte_f : sf[fkhTrlEnd]?.getD 0#32 = 0#32 := by
      rw [hne fkhTrlEnd (by decide) (by decide) (by decide) (by decide)]; exact hcs.2.2.2.1
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f, hlvl_f, hte_f]
    refine ⟨Nat.zero_le _, Nat.le_refl _, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun v hv _ => ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun hinc => ?_⟩
    · rw [hne _ (by omega) (by omega) (by omega) (by omega), hcs.2.2.2.2.2.1 l hl]; exact Or.inl rfl
    · rw [hne _ (by omega) (by omega) (by omega) (by omega),
        hne _ (by omega) (by omega) (by omega) (by omega),
        hcs.2.2.2.2.2.1 l hl, hcs.2.2.2.2.2.1 (l ^^^ 1) (fa1_nat_xor1_lt hl)]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [hne _ (by omega) (by omega) (by omega) (by omega), hcs.2.2.2.2.2.1 l hl]
      exact ⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
    · rw [hne (4224 + v) (by omega) (by omega) (by omega) (by omega),
        hne (4224 + mv + v) (by omega) (by omega) (by omega) (by omega)]
      exact hcs.2.2.2.2.1 v hv
    · rw [hne fkhIncons (by decide) (by decide) (by decide) (by decide)] at hinc ⊢
      have ⟨hlt, hsz0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, fun k hk => by rw [hsz_eq] at hk; omega⟩
  have hfl_ok : DefK6FlagsClean sf :=
    dk6_flagsClean_congr (by rw [hmv_f, hcs.1]) (by rw [hnv_f, hcs.2.1])
      (fun v _ => by rw [hne _ (by omega) (by omega) (by omega) (by omega)]) hcs.2.2.2.2.2.2.1
  refine ⟨⟨hbuf_f, hcl_ok, hun_ok, hw_ok, htr_ok, hfl_ok⟩, fun c hc => ?_⟩
  rw [honc_f] at hc
  obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := (hcs.2.2.2.2.2.2.2.2.2.2.1 c hc).2.2.2
  exact ⟨c0, by rw [honc0]; exact hc0, by rw [(hcl_eq c).2.2]; exact ha0,
    by rw [hsz_eq c]; exact hs0, fun k hk => ⟨k, by rw [hsz_eq c, hs0]; exact hk,
      by rw [hlit_eq c k]; exact hl0 k hk⟩⟩

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` across swapping two entries in `o_units`. -/
public theorem dk6_inv_origSubset_of_unit_swap {scr0 scr : List (BitVec 32)} {mv ui rj : Nat}
    (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr)
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hui : ui < (scr[fkhNunits]?.getD 0#32).toNat) (hrj : rj < (scr[fkhNunits]?.getD 0#32).toNat)
    (hi_u : 4224 + 41 * mv + ui < scr.length) (hi_j : 4224 + 41 * mv + rj < scr.length)
    (hbuf' : FidK6BufOk ((scr.set (4224 + 41 * mv + ui) (scr[4224 + 41 * mv + rj]'hi_j)).set
      (4224 + 41 * mv + rj) (scr[4224 + 41 * mv + ui]'hi_u))) :
    let scr' := (scr.set (4224 + 41 * mv + ui) (scr[4224 + 41 * mv + rj]'hi_j)).set
      (4224 + 41 * mv + rj) (scr[4224 + 41 * mv + ui]'hi_u)
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  intro scr'
  have hmv_lo := fidK6BufOk_mv_lo hinv.1; rw [hmv] at hmv_lo
  have hnu_le := hinv.2.2.1.1; rw [hmv] at hnu_le
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have hte_le := hinv.2.2.2.2.1.1
  have hne : ∀ j, j ≠ 4224 + 41 * mv + ui → j ≠ 4224 + 41 * mv + rj → scr'[j]? = scr[j]? :=
    fun _ h1 h2 => by
      dsimp only [scr']; rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? :=
    hne fkhMaxV (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? :=
    hne fkhNc (by unfold fkhNc; omega) (by unfold fkhNc; omega)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? :=
    hne fkhNv (by unfold fkhNv; omega) (by unfold fkhNv; omega)
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? := fun k _ => by
    rw [hmv]; exact hne _ (by omega) (by omega)
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
      dk6Lit scr' c k = dk6Lit scr c k := fun c hc k hk => by
    have hend := (hinv.2.1.2.2.1 c hc).1
    have hka : dk6Off scr c + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hend; split at hend <;> omega
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        ((scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) := by omega
    rw [heq, har_eq _ hka]
  have hun' : DefK6UnitsOk scr' := by
    dsimp only [DefK6UnitsOk]
    rw [hmv', hnc', hne fkhNunits (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)]
    refine ⟨hinv.2.2.1.1, fun q hq => ?_⟩
    rw [hmv]
    have hq_ok : ∀ r < (scr[fkhNunits]?.getD 0#32).toNat,
        let c := (scr[4224 + 41 * mv + r]?.getD 0#32).toNat
        c < (scr[fkhNc]?.getD 0#32).toNat ∧ dk6Sz scr' c = 1 := fun r hr => by
      have ⟨h1, h2⟩ := hinv.2.2.1.2 r hr; rw [hmv] at h1 h2
      exact ⟨h1, by rw [hsz_eq _ h1]; exact h2⟩
    by_cases hqj : q = rj
    · rw [hqj]
      have hget : scr'[4224 + 41 * mv + rj]? = some (scr[4224 + 41 * mv + ui]'hi_u) :=
        List.getElem?_set_self (by rw [List.length_set]; omega)
      rw [hget, Option.getD_some,
        ← Option.getD_some (a := scr[4224 + 41 * mv + ui]'hi_u) (b := 0#32),
        ← List.getElem?_eq_getElem hi_u]
      exact hq_ok ui hui
    · by_cases hqu : q = ui
      · rw [hqu]
        have hget : scr'[4224 + 41 * mv + ui]? = some (scr[4224 + 41 * mv + rj]'hi_j) := by
          dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hi_u]
        rw [hget, Option.getD_some,
          ← Option.getD_some (a := scr[4224 + 41 * mv + rj]'hi_j) (b := 0#32),
          ← List.getElem?_eq_getElem hi_j]
        exact hq_ok rj hrj
      · rw [hne _ (by omega) (by omega)]; exact hq_ok q hq
  have horig : DefK6OrigPres scr scr' := by
    refine ⟨hne fkhOrigNc (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega), hmv',
      fun c hc => ?_⟩
    have hlt : c < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hlt).2.2], hsz_eq c hlt,
      fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k hk⟩⟩
  refine ⟨⟨hbuf',
    dk6_clauses_congr hmv' hnv' hnc'
      (hne fkhOrigNc (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega))
      (hne fkhAlen (by unfold fkhAlen; omega) (by unfold fkhAlen; omega)) hcl_eq har_eq hinv.2.1,
    hun',
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (fun l hl => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun w hw => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 =>
        ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩) hch⟩,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hne fkhLvl (by unfold fkhLvl; omega) (by unfold fkhLvl; omega))
      (hne fkhTrlEnd (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega))
      (hne fkhIncons (by unfold fkhIncons; omega) (by unfold fkhIncons; omega))
      (fun u hu => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun i hi => by rw [hmv]; exact hne _ (by omega) (by omega))
      (fun l hl => by rw [hmv]; exact hne _ (by omega) (by omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr hmv' hnv' (fun u _ => by rw [hmv, hne _ (by omega) (by omega)])
      hinv.2.2.2.2.2⟩,
    dk6_origSubset_of_origPres hsub horig⟩

/-- Setting a mask/flag word at `idx < 4132` preserves `DefK6CoreUnsat` and `DefK6OrigSubset`. -/
public theorem dk6_coreUnsat_origSubset_of_set_lt4132 {scr0 scr : List (BitVec 32)}
    {idx : Nat} {v : BitVec 32} (hidx : idx < 4132)
    (hunsat : DefK6CoreUnsat scr) (hsub : DefK6OrigSubset scr0 scr) :
    DefK6CoreUnsat (scr.set idx v) ∧ DefK6OrigSubset scr0 (scr.set idx v) := by
  have hne : ∀ j, 4132 ≤ j → (scr.set idx v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne (by omega)
  have hmv : (scr.set idx v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (by decide)
  have honc : (scr.set idx v)[fkhOrigNc]? = scr[fkhOrigNc]? := hne fkhOrigNc (by decide)
  have hcl : ∀ c, dk6Off (scr.set idx v) c = dk6Off scr c ∧
      dk6Meta (scr.set idx v) c = dk6Meta scr c ∧
      dk6Aux (scr.set idx v) c = dk6Aux scr c := fun c => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv, hne _ (by omega), hne _ (by omega), hne _ (by omega)]; exact ⟨rfl, rfl, rfl⟩
  have hsz : ∀ c, dk6Sz (scr.set idx v) c = dk6Sz scr c :=
    fun c => by dsimp only [dk6Sz]; rw [(hcl c).2.1]
  have hlit : ∀ c k, dk6Lit (scr.set idx v) c k = dk6Lit scr c k :=
    fun c k => by dsimp only [dk6Lit]; rw [hmv, (hcl c).1, hne _ (by omega)]
  have hcore : ∀ c, dk6IsCore (scr.set idx v) c ↔ dk6IsCore scr c :=
    fun c => by dsimp only [dk6IsCore]; rw [(hcl c).2.1]
  refine ⟨fun β hβ => hunsat β fun c hc hco => ?_, fun c hc => ?_⟩
  · have h1 := hβ c (by rw [honc]; exact hc) ((hcore c).mpr hco)
    dsimp only [dk6Sat] at h1 ⊢; rw [hsz c] at h1
    rcases h1 with ⟨k, hk, hsat⟩
    exact ⟨k, hk, by rw [← hlit c k]; exact hsat⟩
  · rw [honc] at hc
    obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := hsub c hc
    refine ⟨c0, hc0, by rw [(hcl c).2.2]; exact ha0, by rw [hsz c]; exact hs0, fun k hk => ?_⟩
    obtain ⟨k', hk', heq⟩ := hl0 k hk
    exact ⟨k', by rw [hsz c]; exact hk', by rw [hlit c k']; exact heq⟩

/-- Setting bit `idx & 31` into a mask word `scr[widx]` makes `scr'[widx] ≠ 0#32` and preserves
any already-nonzero mask words. -/
public theorem dk6_mask_or_bit_ne0 (old eid : BitVec 32) :
    (old ||| (1#32 <<< ((eid &&& 2047#32) &&& 31#32))) ≠ 0#32 := by
  intro h
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD (((eid &&& 2047#32) &&& 31#32).toNat)) h
  have hlt : ((eid &&& 2047#32) &&& 31#32).toNat < 32 := by
    rw [BitVec.toNat_and, show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft] at hbit
  simp only [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2047 from rfl,
    show (31#32 : BitVec 32).toNat = 31 from rfl] at hlt
  omega

/-- Setting `fkhIncons = new_nc` when `dk6Sz scr new_nc = 0` upgrades `CompactSem`. -/
public theorem compactSem_set_incons {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v : BitVec 32}
    (hmin : 4224 ≤ scr.length) (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hncv : new_nc_v.toNat = new_nc) (hsz0 : dk6Sz scr new_nc = 0) :
    CompactSem scr0 scr_pre (scr.set 4199 new_nc_v)
      mv nv onc (new_nc + 1) dst_off nunits (cid + 1) := by
  have hne : ∀ j, j ≠ 4199 → (scr.set 4199 new_nc_v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv : (scr.set 4199 new_nc_v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (by decide)
  have hnv : (scr.set 4199 new_nc_v)[fkhNv]? = scr[fkhNv]? := hne fkhNv (by decide)
  have hnc : (scr.set 4199 new_nc_v)[fkhNc]? = scr[fkhNc]? := hne fkhNc (by decide)
  have hcl : ∀ c, dk6Off (scr.set 4199 new_nc_v) c = dk6Off scr c ∧
      dk6Meta (scr.set 4199 new_nc_v) c = dk6Meta scr c ∧
      dk6Aux (scr.set 4199 new_nc_v) c = dk6Aux scr c := fun c => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv, hne _ (by omega), hne _ (by omega), hne _ (by omega)]; exact ⟨rfl, rfl, rfl⟩
  have hsz : ∀ c, dk6Sz (scr.set 4199 new_nc_v) c = dk6Sz scr c :=
    fun c => by dsimp only [dk6Sz]; rw [(hcl c).2.1]
  have hlit : ∀ c k, dk6Lit (scr.set 4199 new_nc_v) c k = dk6Lit scr c k :=
    fun c k => by dsimp only [dk6Lit]; rw [hmv, (hcl c).1, hne _ (by omega)]
  refine ⟨by rw [hmv]; exact hcs.1, by rw [hnv]; exact hcs.2.1,
    by rw [hne fkhLvl (by decide)]; exact hcs.2.2.1,
    by rw [hne fkhTrlEnd (by decide)]; exact hcs.2.2.2.1,
    fun v hv => by rw [hne _ (by omega), hne _ (by omega)]; exact hcs.2.2.2.2.1 v hv,
    fun l hl => by rw [hne _ (by omega)]; exact hcs.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr hmv hnv (fun _ _ => by rw [hne _ (by omega)]) hcs.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.1,
    fun k hk1 hk2 => by rw [hne _ (by omega)]; exact hcs.2.2.2.2.2.2.2.2.2.1 k hk1 hk2,
    fun c hc => by
      have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      refine ⟨by rw [(hcl c).1, hsz c]; exact ho.1,
        by dsimp only [dk6IsLrn]; rw [(hcl c).2.1]; exact ho.2.1,
        fun k hk => by rw [hsz c] at hk; rw [hlit c k]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hcl c).2.2]; exact ha0, by rw [hsz c]; exact hs0,
        fun k hk => by rw [hlit c k]; exact hl0 k hk⟩,
    fun c1 c2 h12 h2 => by
      rw [(hcl c1).1, hsz c1, (hcl c2).1]; exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2,
    fun u hu => by
      dsimp only; rw [hne _ (by omega), hsz]; exact hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
    fun _ => by
      unfold fkhIncons; rw [List.getElem?_set_self (by omega), Option.getD_some, hncv]
      exact ⟨Nat.lt_succ_self _, by rw [hsz]; exact hsz0⟩, ?_⟩
  obtain ⟨chs, hch, hw_lt⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
    (fun _ _ => ⟨hne _ (by omega), hne _ (by omega)⟩)
    (fun _ _ => ⟨hne _ (by omega), hne _ (by omega)⟩)
    (fun c _ => ⟨hsz c, fun _ => ⟨hlit c 0, hlit c 1⟩⟩) hch, hw_lt⟩

/-- Pushing `new_nc` into `o_units[nunits]` when `dk6Sz scr new_nc = 1` upgrades `CompactSem`. -/
public theorem compactSem_set_unit {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v : BitVec 32}
    (hmv_lo : 256 ≤ mv) (hnv_le : nv ≤ mv)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (hnc_4 : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv)
    (hnew_lt : new_nc < 4 * mv) (hnu_4 : nunits < 4 * mv)
    (hi_u : 4224 + 41 * mv + nunits < scr.length)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hncv : new_nc_v.toNat = new_nc) (hsz1 : dk6Sz scr new_nc = 1) :
    CompactSem scr0 scr_pre (scr.set (4224 + 41 * mv + nunits) new_nc_v)
      mv nv onc (new_nc + 1) dst_off (nunits + 1) (cid + 1) := by
  have hne : ∀ j, j ≠ 4224 + 41 * mv + nunits →
      (scr.set (4224 + 41 * mv + nunits) new_nc_v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv : (scr.set (4224 + 41 * mv + nunits) new_nc_v)[fkhMaxV]? = scr[fkhMaxV]? :=
    hne fkhMaxV (by unfold fkhMaxV; omega)
  have hnv : (scr.set (4224 + 41 * mv + nunits) new_nc_v)[fkhNv]? = scr[fkhNv]? :=
    hne fkhNv (by unfold fkhNv; omega)
  have hnc : (scr.set (4224 + 41 * mv + nunits) new_nc_v)[fkhNc]? = scr[fkhNc]? :=
    hne fkhNc (by unfold fkhNc; omega)
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hnv_s : (scr[fkhNv]?.getD 0#32).toNat = nv := by rw [hcs.2.1, hnv0]
  have hcl : ∀ c < 4 * mv, dk6Off (scr.set (4224 + 41 * mv + nunits) new_nc_v) c = dk6Off scr c ∧
      dk6Meta (scr.set (4224 + 41 * mv + nunits) new_nc_v) c = dk6Meta scr c ∧
      dk6Aux (scr.set (4224 + 41 * mv + nunits) new_nc_v) c = dk6Aux scr c := fun c hc => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv, hmv_s, hne _ (by omega), hne _ (by omega), hne _ (by omega)]; exact ⟨rfl, rfl, rfl⟩
  have hsz : ∀ c < 4 * mv, dk6Sz (scr.set (4224 + 41 * mv + nunits) new_nc_v) c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz]; rw [(hcl c hc).2.1]
  have hlit : ∀ c < 4 * mv, ∀ k,
      dk6Lit (scr.set (4224 + 41 * mv + nunits) new_nc_v) c k = dk6Lit scr c k := fun c hc k => by
    dsimp only [dk6Lit]; rw [hmv, hmv_s, (hcl c hc).1, hne _ (by omega)]
  have hnc1_4 : new_nc + 1 ≤ 4 * mv := by omega
  refine ⟨by rw [hmv]; exact hcs.1, by rw [hnv]; exact hcs.2.1,
    by rw [hne fkhLvl (by unfold fkhLvl; omega)]; exact hcs.2.2.1,
    by rw [hne fkhTrlEnd (by unfold fkhTrlEnd; omega)]; exact hcs.2.2.2.1,
    fun v hv => by rw [hne _ (by omega), hne _ (by omega)]; exact hcs.2.2.2.2.1 v hv,
    fun l hl => by rw [hne _ (by omega)]; exact hcs.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr hmv hnv (fun v hv => by
      rw [hnv_s] at hv; rw [hmv_s, hne _ (by omega)]) hcs.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.1,
    fun k hk1 hk2 => by rw [hne _ (by omega)]; exact hcs.2.2.2.2.2.2.2.2.2.1 k hk1 hk2,
    fun c hc => by
      have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      have hc4 : c < 4 * mv := by omega
      refine ⟨by rw [(hcl c hc4).1, hsz c hc4]; exact ho.1,
        by dsimp only [dk6IsLrn]; rw [(hcl c hc4).2.1]; exact ho.2.1,
        fun k hk => by rw [hsz c hc4] at hk; rw [hlit c hc4 k]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hcl c hc4).2.2]; exact ha0, by rw [hsz c hc4]; exact hs0,
        fun k hk => by rw [hlit c hc4 k]; exact hl0 k hk⟩,
    fun c1 c2 h12 h2 => by
      rw [(hcl c1 (by omega)).1, hsz c1 (by omega), (hcl c2 (by omega)).1]
      exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2,
    fun u hu => by
      by_cases hu_eq : u = nunits
      · subst hu_eq
        rw [List.getElem?_set_self hi_u, Option.getD_some, hncv]
        exact ⟨Nat.lt_succ_self _, by rw [hsz new_nc (by omega)]; exact hsz1⟩
      · rw [hne _ (by omega)]
        have ⟨hlt, hs1⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u (by omega)
        exact ⟨hlt, by rw [hsz _ (by omega)]; exact hs1⟩,
    fun hinc => by
      rw [hne fkhIncons (by unfold fkhIncons; omega)] at hinc ⊢
      have ⟨hlt, hs0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, by rw [hsz _ (by omega)]; exact hs0⟩, ?_⟩
  obtain ⟨chs, hch, hw_lt⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
    (fun l hl => by rw [hnv_s] at hl; rw [hmv_s]; exact ⟨hne _ (by omega), hne _ (by omega)⟩)
    (fun w hw => by rw [hmv_s]; exact ⟨hne _ (by omega), hne _ (by omega)⟩)
    (fun c hc => ⟨hsz c (by omega),
      fun _ => ⟨hlit c (by omega) 0, hlit c (by omega) 1⟩⟩) hch, hw_lt⟩

/-- Upgrading `CompactSem` across `kissat_def_kitten_watch(h, new_nc, l0, l1, sz)`. -/
public theorem compactSem_of_watch {scr0 scr_pre scr scr' : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v l0 l1 sz : BitVec 32}
    (hmv_lo : 256 ≤ mv) (hnv_le : nv ≤ mv)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (hfit : 4224 + 47 * mv + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr.length)
    (hnc_lt : new_nc < (scr[fkhNc]?.getD 0#32).toNat) (hnc_4 : new_nc < 4 * mv)
    (hnu_4 : nunits ≤ 4 * mv)
    (hncv : new_nc_v.toNat = new_nc)
    (hsz_ge2 : 2 ≤ sz.toNat) (hsz_eq : sz.toNat = dk6Sz scr new_nc)
    (hl0_lt : l0.toNat < 2 * nv) (hl1_lt : l1.toNat < 2 * nv)
    (hl0_eq : l0.toNat = dk6Lit scr new_nc 0) (hl1_eq : l1.toNat = dk6Lit scr new_nc 1)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hw_ex : ∃ chains, DefK6WatchesOkWith scr chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv ∨
      (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨ 4224 + 47 * mv ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hwpost : DefK6WatchPost scr new_nc_v l0 l1 sz scr') :
    CompactSem scr0 scr_pre scr' mv nv onc (new_nc + 1) dst_off nunits (cid + 1) := by
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hnv_s : (scr[fkhNv]?.getD 0#32).toNat = nv := by rw [hcs.2.1, hnv0]
  have hlo : ∀ idx < 4224 + 11 * mv, scr'[idx]? = scr[idx]? :=
    fun idx hi => hpres idx (by omega) (Or.inl hi)
  have hmid : ∀ idx, 4224 + 29 * mv ≤ idx → idx < 4224 + 45 * mv → scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 => hpres idx (by omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have har : ∀ k < (scr_pre[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? :=
    fun k hk => hpres _ (by omega) (Or.inr (Or.inr (by omega)))
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hlo fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hlo fkhNv (by unfold fkhNv; omega)
  have hcl : ∀ c < 4 * mv, dk6Off scr' c = dk6Off scr c ∧ dk6Meta scr' c = dk6Meta scr c ∧
      dk6Aux scr' c = dk6Aux scr c := fun c hc => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv', hmv_s, hmid _ (by omega) (by omega), hmid _ (by omega) (by omega),
      hmid _ (by omega) (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  have hsz : ∀ c < 4 * mv, dk6Sz scr' c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz]; rw [(hcl c hc).2.1]
  have hlit : ∀ c < new_nc + 1, ∀ k < dk6Sz scr c, dk6Lit scr' c k = dk6Lit scr c k :=
    fun c hc k hk => by
      have hce := (hcs.2.2.2.2.2.2.2.2.2.2.1 c hc).1
      have hdst_al := hcs.2.2.2.2.2.2.2.2.1
      dsimp only [dk6Lit]
      rw [hmv', hmv_s, (hcl c (by omega)).1]
      have heq : 4224 + 47 * mv + dk6Off scr c + k = 4224 + 47 * mv + (dk6Off scr c + k) := by omega
      rw [heq, har _ (by omega)]
  refine ⟨by rw [hmv']; exact hcs.1, by rw [hnv']; exact hcs.2.1,
    by rw [hlo fkhLvl (by unfold fkhLvl; omega)]; exact hcs.2.2.1,
    by rw [hlo fkhTrlEnd (by unfold fkhTrlEnd; omega)]; exact hcs.2.2.2.1,
    fun v hv => by rw [hlo _ (by omega), hlo _ (by omega)]; exact hcs.2.2.2.2.1 v hv,
    fun l hl => by rw [hlo _ (by omega)]; exact hcs.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr hmv' hnv' (fun v hv => by
      rw [hnv_s] at hv; rw [hmv_s, hlo _ (by omega)]) hcs.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.1,
    fun k hk1 hk2 => by rw [har k hk2]; exact hcs.2.2.2.2.2.2.2.2.2.1 k hk1 hk2,
    fun c hc => by
      have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      refine ⟨by rw [(hcl c (by omega)).1, hsz c (by omega)]; exact ho.1,
        by dsimp only [dk6IsLrn]; rw [(hcl c (by omega)).2.1]; exact ho.2.1,
        fun k hk => by rw [hsz c (by omega)] at hk; rw [hlit c hc k hk]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hcl c (by omega)).2.2]; exact ha0,
        by rw [hsz c (by omega)]; exact hs0,
        fun k hk => by rw [hlit c hc k (by rw [hs0]; exact hk)]; exact hl0 k hk⟩,
    fun c1 c2 h12 h2 => by
      rw [(hcl c1 (by omega)).1, hsz c1 (by omega), (hcl c2 (by omega)).1]
      exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2,
    fun u hu => by
      rw [hmid (4224 + 41 * mv + u) (by omega) (by omega)]
      have ⟨hlt, hs1⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
      exact ⟨hlt, by rw [hsz _ (by omega)]; exact hs1⟩,
    fun hinc => by
      rw [hlo fkhIncons (by unfold fkhIncons; omega)] at hinc ⊢
      have ⟨hlt, hs0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, by rw [hsz _ (by omega)]; exact hs0⟩, ?_⟩
  obtain ⟨chs, hch, hw_lt⟩ := hw_ex
  have hne0 : 2 * new_nc_v.toNat ∉ chs.flatten := fun hm => by
    have := hw_lt _ hm; omega
  have hne1 : 2 * new_nc_v.toNat + 1 ∉ chs.flatten := fun hm => by
    have := hw_lt _ hm; omega
  refine ⟨dk6WatchChains chs l0.toNat l1.toNat new_nc_v.toNat,
    hwpost chs hch (by rw [hnv_s, hmv_s]; exact hnv_le) (by rw [hncv]; exact hnc_lt)
      (by rw [hnv_s]; exact hl0_lt) (by rw [hnv_s]; exact hl1_lt)
      (by rw [hncv]; omega) (by rw [hncv]; exact hsz_eq)
      (by rw [hncv]; exact hl0_eq) (by rw [hncv]; exact hl1_eq) hne0 hne1, ?_⟩
  intro w hw
  dsimp only [dk6WatchChains] at hw
  have hmem_set : ∀ (xs : List (List Nat)) (i : Nat) (ys : List Nat) (x : Nat),
      x ∈ (xs.set i ys).flatten → x ∈ xs.flatten ∨ x ∈ ys := by
    intro xs i ys x hx
    rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
    rcases List.mem_iff_getElem.mp hl with ⟨idx, hidx, rfl⟩
    by_cases hEq : idx = i
    · subst hEq; rw [List.getElem_set_self] at hxl; exact Or.inr hxl
    · rw [List.getElem_set_ne (Ne.symm hEq)] at hxl
      exact Or.inl (List.mem_flatten.mpr ⟨xs[idx]'(by simpa using hidx), List.getElem_mem _, hxl⟩)
  rcases hmem_set _ _ _ w hw with h1 | h2
  · rcases hmem_set _ _ _ w h1 with h3 | h4
    · exact Nat.lt_trans (hw_lt w h3) (by omega)
    · rcases List.mem_append.mp h4 with h5 | h6
      · have h5' : w ∈ chs.flatten := by
          by_cases hlt : l0.toNat < chs.length
          · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h5
            exact List.mem_flatten.mpr ⟨chs[l0.toNat]'hlt, List.getElem_mem _, h5⟩
          · rw [List.getElem?_eq_none (by omega)] at h5; cases h5
        exact Nat.lt_trans (hw_lt w h5') (by omega)
      · simp at h6; omega
  · rcases List.mem_append.mp h2 with h5 | h6
    · let c1 := chs.set l0.toNat (chs[l0.toNat]?.getD [] ++ [2 * new_nc_v.toNat])
      have h5' : w ∈ c1.flatten := by
        by_cases hlt : l1.toNat < c1.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h5
          exact List.mem_flatten.mpr ⟨c1[l1.toNat]'hlt, List.getElem_mem _, h5⟩
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h5; cases h5
      rcases hmem_set _ _ _ w h5' with h3 | h4
      · exact Nat.lt_trans (hw_lt w h3) (by omega)
      · rcases List.mem_append.mp h4 with h7 | h8
        · have h7' : w ∈ chs.flatten := by
            by_cases hlt : l0.toNat < chs.length
            · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h7
              exact List.mem_flatten.mpr ⟨chs[l0.toNat]'hlt, List.getElem_mem _, h7⟩
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h7; cases h7
          exact Nat.lt_trans (hw_lt w h7') (by omega)
        · have : w = 2 * new_nc_v.toNat := by simpa using h8
          omega
    · have : w = 2 * new_nc_v.toNat + 1 := by simpa using h6
      omega

/-- Helper: building `DefK6WChain` from a linked list of distinct watches `ws` in `scr`. -/
private theorem dk6_wchain_of_linked {scr : List (BitVec 32)} {mv : Nat} :
    ∀ (ws : List Nat) (head : BitVec 32),
      (match ws with | [] => head = 0xFFFFFFFF#32 | w :: _ => head = BitVec.ofNat 32 w) →
      (∀ w ∈ ws, w < 8 * mv) →
      (∀ i (hi : i + 1 < ws.length),
        scr[4224 + 13 * mv + ws[i]'(by omega)]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 (ws[i + 1]'hi)) →
      (∀ w, ws.getLast? = some w → scr[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
      DefK6WChain scr mv head ws := by
  intro ws
  induction ws with
  | nil =>
    intro head hh _ _ _
    subst hh; exact .nil
  | cons w rest ih =>
    intro head hh hlt hlink hlast
    dsimp only at hh; subst hh
    refine .cons (hlt w (List.mem_cons_self ..)) ?_
    cases rest with
    | nil =>
      have hl := hlast w rfl
      rw [hl]; exact .nil
    | cons w2 rest2 =>
      have h0 := hlink 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      rw [h0]
      exact ih (BitVec.ofNat 32 w2) rfl
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun i hi => by
          have := hlink (i + 1) (by simp at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using this)
        (fun x hx => hlast x (by simpa only [List.getLast?_cons_cons] using hx))

/-- Helper: replacing `chains[lit]` with a duplicate-free subset `ws ⊆ chains[lit]` preserves
`chains.flatten.Nodup`. -/
private theorem dk6_chains_set_subset_nodup {chains : List (List Nat)} {lit : Nat}
    {ws : List Nat} (hnd : chains.flatten.Nodup) (hlit : lit < chains.length)
    (hws_nd : ws.Nodup) (hws_sub : ∀ w ∈ ws, w ∈ chains[lit]'hlit) :
    (chains.set lit ws).flatten.Nodup := by
  have hbuild : ∀ (xs : List (List Nat)) (k : Nat) (ys : List Nat),
      xs.flatten.Nodup → (hk : k < xs.length) → ys.Nodup →
      (∀ w ∈ ys, w ∈ xs[k]'hk) → (xs.set k ys).flatten.Nodup := by
    intro xs
    induction xs with
    | nil => intro k _ _ hk; cases hk
    | cons a rest ih =>
      intro k ys hnd' hk hys_nd hys_sub
      rw [List.flatten_cons, List.nodup_append] at hnd'
      cases k with
      | zero =>
        simp only [List.set_cons_zero, List.flatten_cons, List.nodup_append]
        refine ⟨hys_nd, hnd'.2.1, fun x hx y hy heq => ?_⟩
        subst heq; exact hnd'.2.2 x (hys_sub x hx) x hy rfl
      | succ k' =>
        simp only [List.set_cons_succ, List.flatten_cons, List.nodup_append]
        refine ⟨hnd'.1, ih k' ys hnd'.2.1 (by simpa using hk) hys_nd
          (by simpa using hys_sub), fun x hx y hy heq => ?_⟩
        subst heq
        rcases List.mem_flatten.mp hy with ⟨l, hl, hxl⟩
        rcases List.mem_iff_getElem.mp hl with ⟨idx, hidx, rfl⟩
        by_cases hEq : idx = k'
        · subst hEq; rw [List.getElem_set_self] at hxl
          have hmem : x ∈ rest[idx]'(by simpa using hk) := hys_sub x hxl
          exact hnd'.2.2 x hx x (List.mem_flatten.mpr ⟨rest[idx]'(by simpa using hk),
            List.getElem_mem _, hmem⟩) rfl
        · rw [List.getElem_set_ne (Ne.symm hEq)] at hxl
          exact hnd'.2.2 x hx x (List.mem_flatten.mpr ⟨rest[idx]'(by simpa using hidx),
            List.getElem_mem _, hxl⟩) rfl
  exact hbuild chains lit ws hnd hlit hws_nd hws_sub

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` after relinking literal `lit`'s watch chain
to a duplicate-free subset `ws ⊆ chains[lit]`. -/
public theorem dk6_inv_origSubset_of_wshuffle_relink {scr0 scr_in scr' : List (BitVec 32)}
    {chains : List (List Nat)} {ws : List Nat} {mv lit : Nat}
    (hinv : DefK6Inv scr_in) (hsub : DefK6OrigSubset scr0 scr_in)
    (hbuf' : FidK6BufOk scr')
    (hmv : (scr_in[fkhMaxV]?.getD 0#32).toNat = mv)
    (hlit : lit < 2 * (scr_in[fkhNv]?.getD 0#32).toNat)
    (hch : DefK6WatchesOkWith scr_in chains)
    (hws_nd : ws.Nodup) (hws_sub : ∀ w ∈ ws, w ∈ chains[lit]?.getD [])
    (hpres : ∀ idx,
      idx ≠ 4224 + 11 * mv + lit → idx ≠ 4224 + 45 * mv + lit →
      (∀ w ∈ ws, idx ≠ 4224 + 13 * mv + w) →
      scr'[idx]? = scr_in[idx]?)
    (hhead : scr'[4224 + 11 * mv + lit]?.getD 0xFFFFFFFF#32 =
      match ws with | [] => 0xFFFFFFFF#32 | w :: _ => BitVec.ofNat 32 w)
    (hlink : ∀ i (hi : i + 1 < ws.length),
      scr'[4224 + 13 * mv + ws[i]'(by omega)]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 (ws[i + 1]'hi))
    (hlast : ∀ w, ws.getLast? = some w →
      scr'[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (htail : scr'[4224 + 45 * mv + lit]?.getD 0xFFFFFFFF#32 =
      match ws.getLast? with | none => 0xFFFFFFFF#32 | some w => BitVec.ofNat 32 w) :
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  have hmv_lo := fidK6BufOk_mv_lo hinv.1; rw [hmv] at hmv_lo
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have hnu_le := hinv.2.2.1.1; rw [hmv] at hnu_le
  have hte_le := hinv.2.2.2.2.1.1
  have hws_lt : ∀ w ∈ ws, w < 8 * mv := fun w hw => by
    have := (hch.2.2.2.1 lit hlit w (hws_sub w hw)).1; omega
  have hlo : ∀ idx < 4224 + 11 * mv, scr'[idx]? = scr_in[idx]? :=
    fun idx hi => hpres idx (by omega) (by omega) (fun _ _ => by omega)
  have hhi : ∀ idx, 4224 + 21 * mv ≤ idx → idx ≠ 4224 + 45 * mv + lit → scr'[idx]? = scr_in[idx]? :=
    fun idx h1 h2 => hpres idx (by omega) h2 (fun w hw => by have := hws_lt w hw; omega)
  have hmv' : scr'[fkhMaxV]? = scr_in[fkhMaxV]? := hlo fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scr_in[fkhNv]? := hlo fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scr_in[fkhNc]? := hlo fkhNc (by unfold fkhNc; omega)
  have hcl_eq : ∀ c < (scr_in[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr_in[4224 + 29 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr_in[4224 + 33 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr_in[4224 + 37 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hhi _ (by omega) (by omega), hhi _ (by omega) (by omega), hhi _ (by omega) (by omega)⟩
  have har_eq : ∀ k < (scr_in[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr_in[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr_in[4224 + 47 * (scr_in[fkhMaxV]?.getD 0#32).toNat + k]? := fun k _ => by
    rw [hmv]; exact hhi _ (by omega) (by omega)
  have hsz_eq : ∀ c < (scr_in[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr_in c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr_in[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr_in c,
      dk6Lit scr' c k = dk6Lit scr_in c k := fun c hc k hk => by
    have hend := (hinv.2.1.2.2.1 c hc).1
    have hka : dk6Off scr_in c + k < (scr_in[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hend; split at hend <;> omega
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr_in[fkhMaxV]?.getD 0#32).toNat +
        (scr_in[4224 + 29 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr_in[fkhMaxV]?.getD 0#32).toNat +
        ((scr_in[4224 + 29 * (scr_in[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) := by
      omega
    rw [heq, har_eq _ hka]
  have horig : DefK6OrigPres scr_in scr' := by
    refine ⟨hlo fkhOrigNc (by unfold fkhOrigNc; omega), hmv', fun c hc => ?_⟩
    have hlt : c < (scr_in[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hlt).2.2], hsz_eq c hlt,
      fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k hk⟩⟩
  have hlit_ch : lit < chains.length := by rw [hch.1]; exact hlit
  have hws_sub' : ∀ w ∈ ws, w ∈ chains[lit]'hlit_ch := fun w hw => by
    have := hws_sub w hw; rwa [List.getElem?_eq_getElem hlit_ch, Option.getD_some] at this
  have hnd' : (chains.set lit ws).flatten.Nodup :=
    dk6_chains_set_subset_nodup hch.2.1 hlit_ch hws_nd hws_sub'
  have hw_ok : DefK6WatchesOk scr' := by
    refine ⟨chains.set lit ws, ?_⟩
    dsimp only [DefK6WatchesOkWith] at hch ⊢
    rw [hmv', hnv', hnc', hmv]
    rw [hmv] at hch
    refine ⟨by rw [List.length_set, hch.1], hnd', fun l hl => ?_, fun l hl w hw => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
    · by_cases hEq : l = lit
      · subst hEq
        rw [List.getElem?_set_self (by rw [hch.1]; exact hl), Option.getD_some]
        refine ⟨dk6_wchain_of_linked ws _ (by cases ws <;> exact hhead)
          (fun w hw => by have := hws_lt w hw; omega) hlink hlast, htail⟩
      · rw [List.getElem?_set_ne (Ne.symm hEq)]
        have ⟨h1, h2⟩ := hch.2.2.1 l hl
        rw [hpres (4224 + 11 * mv + l) (by omega) (by omega)
            (fun w hw => by have := hws_lt w hw; omega),
          hpres (4224 + 45 * mv + l) (by omega) (by omega)
            (fun w hw => by have := hws_lt w hw; omega)]
        refine ⟨dk6_wchain_congr (fun w hmem => ?_) h1, h2⟩
        have hw_b : w < 8 * mv := by have := (hch.2.2.2.1 l hl w hmem).1; omega
        refine hpres _ (by omega) (by omega) (fun w' hw' heq => ?_)
        have hww' : w = w' := by omega
        subst hww'
        have hmem_l : w ∈ chains[l]'(by rw [hch.1]; exact hl) := by
          rwa [List.getElem?_eq_getElem (by rw [hch.1]; exact hl), Option.getD_some] at hmem
        have hmem_lit : w ∈ chains[lit]'hlit_ch := hws_sub' w hw'
        have hfl_nd := hch.2.1
        -- `w` cannot lie in both `chains[l]` and `chains[lit]` since `l ≠ lit` (`Nodup`).
        have hdisj : ∀ (xs : List (List Nat)), xs.flatten.Nodup →
            ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
              ∀ x ∈ xs[i], x ∉ xs[j] := by
          intro xs; induction xs with
          | nil => intro _ i _ hi; cases hi
          | cons a rest ih =>
            intro hnd0 i j hi hj hij x hx1 hx2
            rw [List.flatten_cons, List.nodup_append] at hnd0
            cases i with
            | zero =>
              cases j with
              | zero => exact hij rfl
              | succ j' =>
                exact hnd0.2.2 x (by simpa using hx1) x
                  (List.mem_flatten.mpr ⟨rest[j']'(by simpa using hj), List.getElem_mem _,
                    by simpa using hx2⟩) rfl
            | succ i' =>
              cases j with
              | zero =>
                exact hnd0.2.2 x (by simpa using hx2) x
                  (List.mem_flatten.mpr ⟨rest[i']'(by simpa using hi), List.getElem_mem _,
                    by simpa using hx1⟩) rfl
              | succ j' =>
                exact ih hnd0.2.1 i' j' (by simpa using hi) (by simpa using hj) (by omega) x
                  (by simpa using hx1) (by simpa using hx2)
        exact hdisj chains hfl_nd l lit (by rw [hch.1]; exact hl) hlit_ch hEq w hmem_l hmem_lit
    · have hw_old : w ∈ chains[l]?.getD [] := by
        by_cases hEq : l = lit
        · subst hEq; rw [List.getElem?_set_self (by rw [hch.1]; exact hl), Option.getD_some] at hw
          exact hws_sub w hw
        · rw [List.getElem?_set_ne (Ne.symm hEq)] at hw; exact hw
      have hw0 := hch.2.2.2.1 l hl w hw_old
      have hc_lt : w / 2 < (scr_in[fkhNc]?.getD 0#32).toNat := by omega
      rw [hsz_eq _ hc_lt, hlit_eq _ hc_lt 0 (by omega), hlit_eq _ hc_lt 1 (by omega),
        hhi (4224 + 21 * mv + w) (by omega) (by omega)]
      exact hw0
    · have hw1_old : w1 ∈ chains[l1]?.getD [] := by
        by_cases hEq : l1 = lit
        · subst hEq; rw [List.getElem?_set_self (by rw [hch.1]; exact hl1), Option.getD_some] at hw1
          exact hws_sub w1 hw1
        · rw [List.getElem?_set_ne (Ne.symm hEq)] at hw1; exact hw1
      have hw2_old : w2 ∈ chains[l2]?.getD [] := by
        by_cases hEq : l2 = lit
        · subst hEq; rw [List.getElem?_set_self (by rw [hch.1]; exact hl2), Option.getD_some] at hw2
          exact hws_sub w2 hw2
        · rw [List.getElem?_set_ne (Ne.symm hEq)] at hw2; exact hw2
      have hw10 := hch.2.2.2.1 l1 hl1 w1 hw1_old
      have hc_lt : w1 / 2 < (scr_in[fkhNc]?.getD 0#32).toNat := by omega
      rw [hlit_eq _ hc_lt 0 (by omega), hlit_eq _ hc_lt 1 (by omega)]
      exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1_old w2 hw2_old hne hdiv
  refine ⟨⟨hbuf',
    dk6_clauses_congr hmv' hnv' hnc' (hlo fkhOrigNc (by unfold fkhOrigNc; omega))
      (hlo fkhAlen (by unfold fkhAlen; omega)) hcl_eq har_eq hinv.2.1,
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (hlo fkhNunits (by unfold fkhNunits; omega))
      (fun u hu => by rw [hmv]; exact hhi _ (by omega) (by omega))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1,
    hw_ok,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hlo fkhLvl (by unfold fkhLvl; omega)) (hlo fkhTrlEnd (by unfold fkhTrlEnd; omega))
      (hlo fkhIncons (by unfold fkhIncons; omega))
      (fun u hu => by rw [hmv]; exact ⟨hlo _ (by omega), hlo _ (by omega)⟩)
      (fun i hi => by rw [hmv]; exact hlo _ (by omega))
      (fun l hl => by rw [hmv]; exact hlo _ (by omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr hmv' hnv' (fun u _ => by rw [hmv, hlo _ (by omega)]) hinv.2.2.2.2.2⟩,
    dk6_origSubset_of_origPres hsub horig⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
