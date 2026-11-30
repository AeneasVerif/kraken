/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc Helpers for `Proofs.Definition` (`Proofs.Definition.Basic`)

Pure helper lemmas over `K6BufOk`, `FidK6BufOk`, `fidK6MaxV`, `TmkZeroArr`, and `BitVec` /
`List` indexing shared across all Definition proof shards (`0` `Proof.*` imports, `0` `Src.*`
imports, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `K6BufOk` Accessor & Preservation Helpers -/

public theorem k6BufOk_base_ge {slab : List (BitVec 32)} (h : K6BufOk slab) :
    2912 ≤ slab.length := by
  have := h.1; omega

public theorem k6BufOk_len_lt {slab : List (BitVec 32)} (h : K6BufOk slab) :
    slab.length < 2 ^ 28 :=
  h.2.1

public theorem k6BufOk_nc_le {slab : List (BitVec 32)} (h : K6BufOk slab) :
    (slab[khNc]?.getD 0#32).toNat ≤ 256 :=
  h.2.2.1

public theorem k6BufOk_alen_le {slab : List (BitVec 32)} (h : K6BufOk slab) :
    (slab[khAlen]?.getD 0#32).toNat ≤ (slab[khAcap]?.getD 0#32).toNat :=
  h.2.2.2.1

public theorem k6BufOk_acap_fit {slab : List (BitVec 32)} (h : K6BufOk slab) :
    2912 + (slab[khAcap]?.getD 0#32).toNat ≤ slab.length :=
  h.1

public theorem k6BufOk_of_pres {slab slab' : List (BitVec 32)} (h : K6BufOk slab)
    (hlen : slab'.length = slab.length)
    (hnc : slab'[khNc]? = slab[khNc]?)
    (halen : slab'[khAlen]? = slab[khAlen]?)
    (hacap : slab'[khAcap]? = slab[khAcap]?)
    (hcl : ∀ cid < (slab[khNc]?.getD 0#32).toNat,
      slab'[1888 + cid]? = slab[1888 + cid]? ∧
      (slab'[2144 + cid]?.getD 0#32 &&& 0xFFFF#32) =
        (slab[2144 + cid]?.getD 0#32 &&& 0xFFFF#32) ∧
      (slab'[2144 + cid]?.getD 0#32 &&& 0x40000000#32) =
        (slab[2144 + cid]?.getD 0#32 &&& 0x40000000#32) ∧
      slab'[2400 + cid]? = slab[2400 + cid]?) :
    K6BufOk slab' := by
  rcases h with ⟨hfit, hlt, hnc_le, halen_le, hcl0⟩
  refine ⟨by rw [hlen, hacap]; exact hfit, by rw [hlen]; exact hlt,
    by rw [hnc]; exact hnc_le, by rw [halen, hacap]; exact halen_le, ?_⟩
  intro cid hcid
  rw [hnc] at hcid
  obtain ⟨hoff, hsz, hlrn, haux⟩ := hcl cid hcid
  obtain ⟨h1, h2⟩ := hcl0 cid hcid
  dsimp only at h1 h2 ⊢
  rw [hoff, hsz, hlrn, haux, hacap]
  exact ⟨h1, h2⟩

/-! ## 2. `fidK6MaxV` & `FidK6BufOk` Accessor & Preservation Helpers -/

public theorem fidK6MaxV_eq_zero_of_lt {cap : Nat} (h : cap < 16384) :
    fidK6MaxV cap = 0 := by
  unfold fidK6MaxV; simp [h]

public theorem fidK6MaxV_le_8192 (cap : Nat) : fidK6MaxV cap ≤ 8192 := by
  unfold fidK6MaxV
  split
  · omega
  · split
    · omega
    · simp only [Nat.max_def, Nat.min_def]; split <;> split <;> omega

public theorem fidK6MaxV_ge_256 {cap : Nat} (h : 16384 ≤ cap) :
    256 ≤ fidK6MaxV cap := by
  unfold fidK6MaxV
  have hnot : ¬ cap < 16384 := by omega
  simp only [hnot, ↓reduceIte]
  split
  · omega
  · simp only [Nat.max_def, Nat.min_def]; split <;> split <;> omega

public theorem fidK6MaxV_fit {cap : Nat} (h : 16384 ≤ cap) :
    4224 + 45 * fidK6MaxV cap ≤ cap := by
  unfold fidK6MaxV
  have hnot : ¬ cap < 16384 := by omega
  simp only [hnot, ↓reduceIte]
  split
  · omega
  · simp only [Nat.max_def, Nat.min_def]; split <;> split <;> omega

public theorem fidK6BufOk_mv_lo {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat :=
  h.1

public theorem fidK6BufOk_mv_hi {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 :=
  h.2.1

public theorem fidK6BufOk_fit {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length :=
  h.2.2.1

public theorem fidK6BufOk_min_len {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    fidK6MinLen ≤ scr.length := by
  have hlo := h.1
  have hfit := h.2.2.1
  unfold fidK6MinLen; omega

public theorem fidK6BufOk_len_lt {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    scr.length < 2 ^ 30 :=
  h.2.2.2.1

public theorem fidK6BufOk_nc_le {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * (scr[fkhMaxV]?.getD 0#32).toNat :=
  h.2.2.2.2.1

public theorem fidK6BufOk_alen_le {scr : List (BitVec 32)} (h : FidK6BufOk scr) :
    (scr[fkhAlen]?.getD 0#32).toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat :=
  h.2.2.2.2.2.1

public theorem fidK6BufOk_of_pres {scr scr' : List (BitVec 32)} (h : FidK6BufOk scr)
    (hlen : scr'.length = scr.length)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (halen : scr'[fkhAlen]? = scr[fkhAlen]?)
    (hacap : scr'[fkhAcap]? = scr[fkhAcap]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
      (scr'[4224 + 33 * mv + cid]?.getD 0#32 &&& 0xFFFF#32) =
        (scr[4224 + 33 * mv + cid]?.getD 0#32 &&& 0xFFFF#32) ∧
      (scr'[4224 + 33 * mv + cid]?.getD 0#32 &&& 0x40000000#32) =
        (scr[4224 + 33 * mv + cid]?.getD 0#32 &&& 0x40000000#32) ∧
      scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) :
    FidK6BufOk scr' := by
  rcases h with ⟨hlo, hhi, hfit, hlt, hnc_le, halen_le, hcl0⟩
  refine ⟨by rw [hmv]; exact hlo, by rw [hmv]; exact hhi,
    by rw [hlen, hmv, hacap]; exact hfit, by rw [hlen]; exact hlt,
    by rw [hnc, hmv]; exact hnc_le, by rw [halen, hacap]; exact halen_le, ?_⟩
  intro cid hcid
  rw [hnc] at hcid
  obtain ⟨hoff, hsz, hlrn, haux⟩ := hcl cid hcid
  obtain ⟨h1, h2⟩ := hcl0 cid hcid
  dsimp only at h1 h2 ⊢
  rw [hmv, hoff, hsz, hlrn, haux, hacap]
  exact ⟨h1, h2⟩

public theorem fidK6BufOk_set_ticks {scr : List (BitVec 32)} (h : FidK6BufOk scr)
    (tk' : BitVec 32) : FidK6BufOk (scr.set fkhTicks tk') := by
  refine fidK6BufOk_of_pres h List.length_set
    (List.getElem?_set_ne (by decide))
    (List.getElem?_set_ne (by decide))
    (List.getElem?_set_ne (by decide))
    (List.getElem?_set_ne (by decide)) ?_
  intro cid _
  have hlo := h.1
  have h1 : fkhTicks ≠ 4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid := by
    unfold fkhTicks; omega
  have h2 : fkhTicks ≠ 4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid := by
    unfold fkhTicks; omega
  have h3 : fkhTicks ≠ 4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid := by
    unfold fkhTicks; omega
  refine ⟨List.getElem?_set_ne h1, by rw [List.getElem?_set_ne h2],
    by rw [List.getElem?_set_ne h2], List.getElem?_set_ne h3⟩

/-! ## 3. `TmkZeroArr` Helpers -/

public theorem tmkZeroArr_congr {tmk tmk' : List (BitVec 32)} {nv : Nat}
    (h : TmkZeroArr tmk nv) (heq : ∀ v < nv, tmk'[v]? = tmk[v]?) :
    TmkZeroArr tmk' nv := by
  intro v hv; rw [heq v hv]; exact h v hv

public theorem tmkZeroArr_set_zero {tmk : List (BitVec 32)} {nv idx : Nat}
    (h : TmkZeroArr tmk nv) :
    TmkZeroArr (tmk.set idx 0#32) nv := by
  intro v hv
  by_cases hvi : v = idx
  · subst hvi
    by_cases hlt : v < tmk.length
    · rw [List.getElem?_set_self hlt]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hvi)]; exact h v hv

end LeanQbe.T.Examples.Kissat.Proofs.Definition
