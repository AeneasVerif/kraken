/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Pure Helpers for `kissat_factor_try_literal` (`Proofs.Factor.TryLitHelpers`)

Pure BitVec/list/footprint/matrix-invariant helper lemmas for `kissat_factor_try_literal_wp`
(`0` `*_wp` theorems, `0` `Src.*` references).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. BitVec & Arithmetic Bounds -/

public theorem tryLit_bv8_sext_inj {a b : BitVec 8}
    (h : BitVec.signExtend 32 a = BitVec.signExtend 32 b) : a = b := by
  have h1 := congrArg (BitVec.truncate 8) h
  have htr : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.signExtend 32 x) = x := by
    intro x
    ext i hi
    simp [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_signExtend,
      show i < 32 by omega, hi]
  rw [← htr a, ← htr b, h1]

public theorem tryLit_bv8_sext_ne_zero_false {x : BitVec 8}
    (h : (BitVec.signExtend 32 x != BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = false) :
    x = 0#8 := by
  have h0 : BitVec.truncate 8 0#32 = 0#8 := by decide
  rw [h0] at h
  have h1 : BitVec.signExtend 32 x = BitVec.signExtend 32 0#8 := by simpa using h
  exact tryLit_bv8_sext_inj h1

public theorem tryLit_bv8_sext_eq_zero_iff {x : BitVec 8} :
    (BitVec.signExtend 32 x == BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true ↔
      x = 0#8 := by
  have h0 : BitVec.truncate 8 0#32 = 0#8 := by decide
  rw [h0]
  constructor
  · intro h
    exact tryLit_bv8_sext_inj (by simpa using h)
  · intro hx
    subst hx
    simp

public theorem tryLit_bv8_sext_sgt_zero_iff {x : BitVec 8}
    (hdom : x = 0#8 ∨ x = 1#8 ∨ x = 255#8) :
    BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) (BitVec.signExtend 32 x) =
      true ↔ x = 1#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem tryLit_cfl_garb_false {cfl : BitVec 32}
    (h : (cfl &&& (524288#32 ||| 4194304#32)) = 0#32) :
    (cfl &&& 524288#32) = 0#32 := by
  have hc : (524288#32 ||| 4194304#32) = 4718592#32 := by decide
  rw [hc] at h
  ext i hi
  have hbit := congrArg (fun x => x[i]) h
  have hm : (524288#32)[i] = true → (4718592#32)[i] = true := by
    have hk : ∀ j : Nat, j < 32 → (524288#32)[j]! = true → (4718592#32)[j]! = true := by
      decide
    intro ht
    have hlt := hk i hi (by simpa [hi] using ht)
    simpa [hi] using hlt
  simp only [BitVec.getElem_and, BitVec.getElem_zero, Bool.and_eq_false_iff] at hbit ⊢
  rcases hbit with h0 | h1
  · exact Or.inl h0
  · refine Or.inr ?_
    by_cases h5 : (524288#32)[i] = true
    · exfalso; have := hm h5; simp [this] at h1
    · simpa using h5

public theorem tryLit_bv_sub_toNat {w : Nat} {a b : BitVec w} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

public theorem tryLit_row0Max_props {h : FullHdr} (hb : FactorHdrBounds h)
    (hpos : 0 < factorStepsCap h.scratch_cap.toNat) :
    let sc := factorStepsCap h.scratch_cap.toNat
    let hdr_sz := (BitVec.ofNat 32 sc) <<< 2#32
    let rem64 := h.scratch_cap - BitVec.zeroExtend 64 hdr_sz
    let row0_max := BitVec.truncate 32 (rem64 / 3#64)
    sc ≤ 4096 ∧
    hdr_sz.toNat = 4 * sc ∧
    (BitVec.zeroExtend 64 hdr_sz).toNat = 4 * sc ∧
    4 * sc ≤ h.scratch_cap.toNat ∧
    row0_max.toNat = (h.scratch_cap.toNat - 4 * sc) / 3 ∧
    4 * sc + 3 * row0_max.toNat ≤ h.scratch_cap.toNat ∧
    4 * sc + row0_max.toNat ≤ h.scratch_cap.toNat := by
  intro sc hdr_sz rem64 row0_max
  have hle4096 : sc ≤ 4096 := factorStepsCap_le_4096 h.scratch_cap.toNat
  have hmul4 : 4 * sc ≤ h.scratch_cap.toNat := factorStepsCap_mul4_le hpos
  have hcap32 : h.scratch_cap.toNat < 2 ^ 32 := factorHdrBounds_scratch_cap_lt32 hb
  have hhdr32 : hdr_sz.toNat = 4 * sc := by
    dsimp [hdr_sz]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hmod : sc % 2 ^ 32 = sc := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    change (sc <<< 2) % 2 ^ 32 = 4 * sc
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hhdr64 : (BitVec.zeroExtend 64 hdr_sz).toNat = 4 * sc := by
    change (BitVec.setWidth 64 hdr_sz).toNat = 4 * sc
    rw [BitVec.toNat_setWidth, hhdr32, Nat.mod_eq_of_lt (by omega)]
  have hrem64 : rem64.toNat = h.scratch_cap.toNat - 4 * sc := by
    have hs := tryLit_bv_sub_toNat (a := h.scratch_cap) (b := BitVec.zeroExtend 64 hdr_sz)
      (by rw [hhdr64]; exact hmul4)
    simpa [rem64, hhdr64] using hs
  have hdiv64 : (rem64 / 3#64).toNat = (h.scratch_cap.toNat - 4 * sc) / 3 := by
    rw [BitVec.toNat_udiv, hrem64]
    rfl
  have hrm32 : row0_max.toNat = (h.scratch_cap.toNat - 4 * sc) / 3 := by
    dsimp [row0_max]
    change (BitVec.setWidth 32 (rem64 / 3#64)).toNat = (h.scratch_cap.toNat - 4 * sc) / 3
    rw [BitVec.toNat_setWidth, hdiv64, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hle4096, hhdr32, hhdr64, hmul4, hrm32, by omega, by omega⟩

public theorem tryLit_initLits_le (init_cv cv : BitVec 64) (hcv : cv.toNat < 2 ^ 31) :
    (if init_cv ≤ cv then init_cv <<< 1#64 else cv <<< 1#64).toNat ≤ 2 * cv.toNat := by
  have hshl1 : ∀ x : BitVec 64, x.toNat < 2 ^ 31 → (x <<< 1#64).toNat = 2 * x.toNat := by
    intro x hx
    have hx' : (x <<< 1#64).toNat = (x.toNat <<< 1) % 2 ^ 64 := by simp
    rw [hx', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases hle : init_cv ≤ cv
  · rw [ite_eq_left hle]
    have hi : init_cv.toNat ≤ cv.toNat := hle
    rw [hshl1 init_cv (by omega)]
    omega
  · rw [ite_eq_right hle, hshl1 cv hcv]
    exact Nat.le_refl _

public theorem tryLit_bv32_shl1_props {x : BitVec 32} {n : Nat}
    (_hx : x.toNat < n) (_hn : 2 * n + 1 < 2 ^ 32) :
    (BitVec.zeroExtend 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat ∧
    (BitVec.zeroExtend 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * x.toNat + 1 := by
  have hx64 : (BitVec.zeroExtend 64 x).toNat = x.toNat := by
    change (BitVec.setWidth 64 x).toNat = x.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hshl : (BitVec.zeroExtend 64 x <<< BitVec.signExtend 64 1#32).toNat =
      2 * x.toNat := by
    have h1 : (BitVec.zeroExtend 64 x <<< BitVec.signExtend 64 1#32).toNat =
        ((BitVec.zeroExtend 64 x).toNat <<< 1) % 2 ^ 64 := by simp
    rw [h1, hx64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hadd : (BitVec.zeroExtend 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * x.toNat + 1 := by
    rw [BitVec.toNat_add, hshl]
    have h1 : (1#64).toNat = 1 := by decide
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hshl, hadd⟩

public theorem tryLit_bv32_add3_add_lt {cr j : BitVec 32} {csz al : Nat}
    (hj : j.toNat < csz) (hbd : cr.toNat + 3 + csz ≤ al) (hal : al < 2 ^ 32) :
    (BitVec.zeroExtend 64 cr + 3#64 + BitVec.zeroExtend 64 j).toNat =
      cr.toNat + 3 + j.toNat ∧ cr.toNat + 3 + j.toNat < al := by
  have hcr : (BitVec.zeroExtend 64 cr).toNat = cr.toNat := by
    change (BitVec.setWidth 64 cr).toNat = cr.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hj64 : (BitVec.zeroExtend 64 j).toNat = j.toNat := by
    change (BitVec.setWidth 64 j).toNat = j.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h3 : (3#64).toNat = 3 := by decide
  have htot : (BitVec.zeroExtend 64 cr + 3#64 + BitVec.zeroExtend 64 j).toNat =
      cr.toNat + 3 + j.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hcr, hj64, h3]
    have ha1 : cr.toNat + 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨htot, by omega⟩

public theorem tryLit_bv32_idx_mul_props {sc k s : Nat}
    (hsc : sc ≤ 4096) (hk : k ≤ 3) (hs : s ≤ sc) :
    (BitVec.ofNat 32 k * BitVec.ofNat 32 sc + BitVec.ofNat 32 s).toNat = k * sc + s := by
  have hk32 : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  have hsc32 : sc % 2 ^ 32 = sc := Nat.mod_eq_of_lt (by omega)
  have hmul_lt : k * sc < 2 ^ 32 := by
    calc k * sc ≤ 3 * 4096 := Nat.mul_le_mul hk hsc
      _ < 2 ^ 32 := by omega
  have hkm : (BitVec.ofNat 32 k * BitVec.ofNat 32 sc).toNat = k * sc := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hk32, hsc32]
    exact Nat.mod_eq_of_lt hmul_lt
  have hs32 : (BitVec.ofNat 32 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h12288 : k * sc ≤ 12288 := by
    calc k * sc ≤ 3 * 4096 := Nat.mul_le_mul hk hsc
      _ = 12288 := rfl
  rw [BitVec.toNat_add, hkm, hs32]
  exact Nat.mod_eq_of_lt (by omega)

public theorem tryLit_bv32_sub1_idx {sc s : Nat} (hsc : sc ≤ 4096) (h1 : 1 ≤ s) (hs : s ≤ sc) :
    (BitVec.ofNat 32 sc + BitVec.ofNat 32 s - 1#32).toNat = sc + (s - 1) := by
  have hadd : (BitVec.ofNat 32 sc + BitVec.ofNat 32 s).toNat = sc + s := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1n : (1#32).toNat = 1 := by decide
  have hs' := tryLit_bv_sub_toNat (a := BitVec.ofNat 32 sc + BitVec.ofNat 32 s) (b := 1#32)
    (by rw [hadd, h1n]; omega)
  rw [hs', hadd, h1n]
  omega

public theorem tryLit_step_cap_arith {cap bump cur_qn : BitVec 32}
    (hb : bump.toNat ≤ cap.toNat) (_hcap : cap.toNat < 2 ^ 32) :
    let rem64 := BitVec.zeroExtend 64 cap - BitVec.zeroExtend 64 bump
    let rem := BitVec.truncate 32 rem64 >>> 1#32
    let max_new := if cur_qn < rem then cur_qn else rem
    rem.toNat = (cap.toNat - bump.toNat) / 2 ∧
    max_new.toNat = min rem.toNat cur_qn.toNat ∧
    bump.toNat + 2 * max_new.toNat ≤ cap.toNat ∧
    (bump + max_new).toNat = bump.toNat + max_new.toNat := by
  intro rem64 rem max_new
  have hcap64 : (BitVec.zeroExtend 64 cap).toNat = cap.toNat := by
    change (BitVec.setWidth 64 cap).toNat = cap.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hbmp64 : (BitVec.zeroExtend 64 bump).toNat = bump.toNat := by
    change (BitVec.setWidth 64 bump).toNat = bump.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hrem64 : rem64.toNat = cap.toNat - bump.toNat := by
    have hs := tryLit_bv_sub_toNat (a := BitVec.zeroExtend 64 cap)
      (b := BitVec.zeroExtend 64 bump) (by rw [hcap64, hbmp64]; exact hb)
    simpa [rem64, hcap64, hbmp64] using hs
  have htr : (BitVec.truncate 32 rem64).toNat = cap.toNat - bump.toNat := by
    change (BitVec.setWidth 32 rem64).toNat = cap.toNat - bump.toNat
    rw [BitVec.toNat_setWidth, hrem64, Nat.mod_eq_of_lt (by omega)]
  have hrem : rem.toNat = (cap.toNat - bump.toNat) / 2 := by
    dsimp [rem]
    simp only [BitVec.toNat_ushiftRight]
    rw [htr]
    simp [Nat.shiftRight_eq_div_pow]
  have hmn : max_new.toNat = min rem.toNat cur_qn.toNat := by
    dsimp [max_new]
    by_cases hlt : cur_qn < rem
    · rw [ite_eq_left hlt]
      have : cur_qn.toNat < rem.toNat := hlt
      omega
    · rw [ite_eq_right hlt]
      have : rem.toNat ≤ cur_qn.toNat := Nat.not_lt.mp hlt
      omega
  have h2m : bump.toNat + 2 * max_new.toNat ≤ cap.toNat := by omega
  have hpar : (bump + max_new).toNat = bump.toNat + max_new.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hrem, hmn, h2m, hpar⟩

public theorem tryLit_red_arith {step1 cur_qn : BitVec 32}
    (hs : step1.toNat ≤ 4096) :
    (BitVec.zeroExtend 64 step1 * BitVec.zeroExtend 64 cur_qn).toNat =
      step1.toNat * cur_qn.toNat ∧
    (BitVec.zeroExtend 64 step1 + BitVec.zeroExtend 64 cur_qn).toNat =
      step1.toNat + cur_qn.toNat := by
  have hcq32 : cur_qn.toNat < 2 ^ 32 := cur_qn.isLt
  have hs1 : (BitVec.zeroExtend 64 step1).toNat = step1.toNat := by
    change (BitVec.setWidth 64 step1).toNat = step1.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hcq : (BitVec.zeroExtend 64 cur_qn).toNat = cur_qn.toNat := by
    change (BitVec.setWidth 64 cur_qn).toNat = cur_qn.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hmul_lt : step1.toNat * cur_qn.toNat < 2 ^ 64 := by
    calc
      step1.toNat * cur_qn.toNat ≤ 4096 * 2 ^ 32 := Nat.mul_le_mul hs (Nat.le_of_lt hcq32)
      _ < 2 ^ 64 := by decide
  have hadd_lt : step1.toNat + cur_qn.toNat < 2 ^ 64 := by omega
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_mul, hs1, hcq, Nat.mod_eq_of_lt hmul_lt]
  · rw [BitVec.toNat_add, hs1, hcq, Nat.mod_eq_of_lt hadd_lt]

/-! ## 2. Footprint Splitting & Header Preservation -/

public abbrev tryLitRow0Arrs : List ArrayFieldTag :=
  [.values, .watch_vec, .arena, .watch_stk, .scratch_buf]

public abbrev tryLitRow0Rest : List ArrayFieldTag :=
  factorTryLitArrs.filter (fun t => !(t ∈ tryLitRow0Arrs))

public abbrev tryLitClearArrs : List ArrayFieldTag :=
  [.lit_mark, .scratch_buf]

public abbrev tryLitClearRest : List ArrayFieldTag :=
  factorTryLitArrs.filter (fun t => !(t ∈ tryLitClearArrs))

public abbrev tryLitCommitRest : List ArrayFieldTag :=
  [.lit_mark, .work_stk1, .work_stk2]

public theorem tryLitRow0Arrs_nodup : tryLitRow0Arrs.Nodup := by decide
public theorem tryLitRow0Rest_nodup : tryLitRow0Rest.Nodup := by decide
public theorem tryLitClearArrs_nodup : tryLitClearArrs.Nodup := by decide
public theorem tryLitClearRest_nodup : tryLitClearRest.Nodup := by decide
public theorem tryLitCommitRest_nodup : tryLitCommitRest.Nodup := by decide

public theorem tryLit_arrSet_split {h : FullHdr} {vs : ArrVals}
    {as sub rest : List ArrayFieldTag}
    (hand : as.Nodup) (hsr : (sub ++ rest).Nodup)
    (hext : ∀ x : ArrayFieldTag, x ∈ as ↔ x ∈ sub ++ rest) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h rest vs) := by
  have hp : as.Perm (sub ++ rest) :=
    (List.perm_ext_iff_of_nodup hand hsr).2 hext
  rw [ArrSet.perm hp, ArrSet.append]

public theorem tryLitArrs_split_row0 (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h tryLitRow0Arrs vs ⋆ ArrSet h tryLitRow0Rest vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLitArrs_split_clear (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h tryLitClearArrs vs ⋆ ArrSet h tryLitClearRest vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLitArrs_split_commit (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h factorCommitArrs vs ⋆ ArrSet h tryLitCommitRest vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLitArrs_split_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h factorScanArrs vs ⋆
        ArrSet h (factorTryLitArrs.filter (fun t => !(t ∈ factorScanArrs))) vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLitArrs_split_pick (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h factorPickCandArrs vs ⋆
        ArrSet h (factorTryLitArrs.filter (fun t => !(t ∈ factorPickCandArrs))) vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLitArrs_split_filter (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorTryLitArrs vs =
      (ArrSet h factorFilterRowArrs vs ⋆
        ArrSet h (factorTryLitArrs.filter (fun t => !(t ∈ factorFilterRowArrs))) vs) :=
  tryLit_arrSet_split factorTryLitArrs_nodup (by decide) (fun x => by cases x <;> decide)

public theorem tryLit_arrSet_congr_set_ant {h : FullHdr} (ant' : BitVec 64)
    (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet (h.set_ant_sz ant') as vs = ArrSet h as vs :=
  ArrSet.congr_hdr (by rfl)

public theorem tryLit_arrSet_congr_set_res {h : FullHdr} (rsz' : BitVec 64)
    (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet (h.set_res_sz rsz') as vs = ArrSet h as vs :=
  ArrSet.congr_hdr (by rfl)

public theorem tryLit_expectedArrLen_congr {h h' : FullHdr} (hc : h.CfgEq h')
    (a : ArrayFieldTag) : expectedArrLen h' a = expectedArrLen h a := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hmd : h'.min_depth = h.min_depth := congrArg FullHdrCfg.min_depth hc
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  cases a <;> simp only [arrset_simp, hmv, hmd, hac, hwc, hdc, hrc, hec, hsc]

public theorem tryLit_arrLensOk_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h')
    {as : List ArrayFieldTag} {vs : ArrVals}
    (hal : ArrLensOk h as vs) : ArrLensOk h' as vs := by
  intro a ha
  rw [tryLit_expectedArrLen_congr hc a]
  exact hal a ha

public theorem tryLit_arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hal : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hal a (hsub ha)

public theorem tryLit_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hlen : xs.length = expectedArrLen h a) (hal : ArrLensOk h as vs) :
    ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba
    simpa only [ArrVals.get_set_self] using hlen
  · have hget : (vs.set a xs).get b = vs.get b := ArrVals.get_set_ne vs hba xs
    rw [hget]
    exact hal b hb

public theorem tryLit_arrLensOk_merge_commit {h h' : FullHdr} (hc : h.CfgEq h')
    {vs vs' : ArrVals} (h1 : ArrLensOk h factorTryLitArrs vs)
    (h2 : ArrLensOk h' factorCommitArrs vs') :
    let vs'' := (((vs'.set .lit_mark vs.lit_mark).set .work_stk1 vs.work_stk1).set
      .work_stk2 vs.work_stk2)
    ArrLensOk h' factorTryLitArrs vs'' := by
  intro vs'' a ha
  by_cases hlm : a = .lit_mark
  · rw [hlm]
    have hl : (vs.get .lit_mark).length = expectedArrLen h .lit_mark := h1 .lit_mark (by decide)
    have hget : vs''.get .lit_mark = vs.get .lit_mark := by
      dsimp [vs'']
      have hw2 := ArrVals.get_set_ne ((vs'.set .lit_mark vs.lit_mark).set .work_stk1 vs.work_stk1)
        (a := .work_stk2) (b := .lit_mark) (by decide) vs.work_stk2
      have hw1 := ArrVals.get_set_ne (vs'.set .lit_mark vs.lit_mark)
        (a := .work_stk1) (b := .lit_mark) (by decide) vs.work_stk1
      rw [hw2, hw1]
      rfl
    rw [hget, tryLit_expectedArrLen_congr hc .lit_mark]
    exact hl
  · by_cases hw1 : a = .work_stk1
    · rw [hw1]
      have hw : (vs.get .work_stk1).length = expectedArrLen h .work_stk1 :=
        h1 .work_stk1 (by decide)
      have hget : vs''.get .work_stk1 = vs.get .work_stk1 := by
        dsimp [vs'']
        have hw2 := ArrVals.get_set_ne ((vs'.set .lit_mark vs.lit_mark).set .work_stk1 vs.work_stk1)
          (a := .work_stk2) (b := .work_stk1) (by decide) vs.work_stk2
        rw [hw2]
        rfl
      rw [hget, tryLit_expectedArrLen_congr hc .work_stk1]
      exact hw
    · by_cases hw2 : a = .work_stk2
      · rw [hw2]
        have hw : (vs.get .work_stk2).length = expectedArrLen h .work_stk2 :=
          h1 .work_stk2 (by decide)
        have hget : vs''.get .work_stk2 = vs.get .work_stk2 := by
          dsimp [vs'']
          rfl
        rw [hget, tryLit_expectedArrLen_congr hc .work_stk2]
        exact hw
      · have hmem : a ∈ factorCommitArrs := by
          have : ∀ x ∈ factorTryLitArrs,
              x ≠ .lit_mark → x ≠ .work_stk1 → x ≠ .work_stk2 → x ∈ factorCommitArrs := by
            decide
          exact this a ha hlm hw1 hw2
        have hget : vs''.get a = vs'.get a := by
          dsimp [vs'']
          have e1 := ArrVals.get_set_ne
            ((vs'.set .lit_mark vs.lit_mark).set .work_stk1 vs.work_stk1)
            (a := .work_stk2) (b := a) hw2 vs.work_stk2
          have e2 := ArrVals.get_set_ne (vs'.set .lit_mark vs.lit_mark)
            (a := .work_stk1) (b := a) hw1 vs.work_stk1
          have e3 := ArrVals.get_set_ne vs' (a := .lit_mark) (b := a) hlm vs.lit_mark
          rw [e1, e2, e3]
        rw [hget]
        exact h2 a hmem

public theorem tryLit_hdr_after_ant_res (h : FullHdr) (a b : BitVec 64) :
    (h.set_ant_sz a).set_res_sz b =
      factorTryLitHdr h h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent h.oom h.bva_cnt a b := by
  unfold factorTryLitHdr factorCommitHdr
  rfl

public theorem tryLit_hdr_after_ant (h : FullHdr) (a : BitVec 64) :
    h.set_ant_sz a =
      factorTryLitHdr h h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent h.oom h.bva_cnt a h.res_sz := by
  unfold factorTryLitHdr factorCommitHdr
  rfl

public theorem tryLit_mrkZero_of_eq_arr {h h' : FullHdr} {vs vs' : ArrVals}
    (hmv : h'.max_vars = h.max_vars) (hl : vs'.mark = vs.mark)
    (hm : MrkZero h vs) : MrkZero h' vs' :=
  mrkZero_of_eq hm hmv (fun v _ => by rw [hl])

public theorem tryLit_lmZero_of_eq_arr {h h' : FullHdr} {vs vs' : ArrVals}
    (hmv : h'.max_vars = h.max_vars) (hl : vs'.lit_mark = vs.lit_mark)
    (hlm : LmZero h vs) : LmZero h' vs' :=
  lmZero_of_eq hlm hmv (fun l _ => by rw [hl])

public theorem tryLit_hdr_cur_le_max {h : FullHdr} (hb : FactorHdrBounds h) :
    h.cur_vars.toNat ≤ h.max_vars.toNat :=
  hb.toDenseHdrBounds.cur_vars_le

public theorem tryLit_witnessInv_congr_ws {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hi : h'.inconsistent = h.inconsistent) (ha : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (htr : vs'.trail = vs.trail)
    (hvl : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (htp : vs'.trail_pos = vs.trail_pos) (hrs : vs'.reason = vs.reason) :
    FactorWitnessInv F0 F_cur h' vs' :=
  { cur_level_zero := hcl
    ext_sound := by simpa [hcv] using hw.ext_sound
    inconsistent_sound := by simpa [hi] using hw.inconsistent_sound
    arena := by simpa [hcv, ha, har] using hw.arena
    watches := by simpa [hcv, ha, hwl, har, hwv, hws] using hw.watches
    trail_lits_lt := by simpa [hcv, hte, htr] using hw.trail_lits_lt
    trail_vars_nodup := by simpa [hte, htr] using hw.trail_vars_nodup
    vals_domain := by simpa [hcv, hvl] using hw.vals_domain
    vals_neg_iff := by simpa [hcv, hvl] using hw.vals_neg_iff
    trail_vals_true := by simpa [hte, htr, hvl] using hw.trail_vals_true
    vals_lvl_zero := by simpa [hcv, hvl, hlv] using hw.vals_lvl_zero
    vals_level0_sound := by simpa [hcv, hvl] using hw.vals_level0_sound
    trail_pos_inv := by simpa [hte, htr, htp] using hw.trail_pos_inv
    vals_level0_rsn_none := by simpa [hcv, hvl, hrs] using hw.vals_level0_rsn_none
    srch_ok := by simpa [ha, har] using hw.srch_ok }

public theorem tryLit_bvaCommittedOk_congr {h h' : FullHdr} {vs vs' : ArrVals} {bk : Nat}
    (hsc : h'.scratch_cap = h.scratch_cap) (hrs : h'.res_sz = h.res_sz)
    (hcv : h'.cur_vars = h.cur_vars) (hmv : h'.max_vars = h.max_vars)
    (hal : h'.arena_len = h.arena_len) (har : vs'.arena = vs.arena)
    (hsb : vs'.scratch_buf = vs.scratch_buf)
    (hc : FactorBvaCommittedOk h vs bk) : FactorBvaCommittedOk h' vs' bk := by
  simpa [FactorBvaCommittedOk, hsc, hrs, hcv, hmv, hal, har, hsb] using hc

/-! ## 3. `LitMark` Counted & Cleanup Invariants -/

@[expose] public def TryLitCountedInv (h : FullHdr) (vs : ArrVals) (step : Nat) : Prop :=
  (∀ r < step, (vs.scratch_buf[r]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
    vs.lit_mark[(vs.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
  (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8 ∨
    (vs.lit_mark[l]?.getD 0#8 = 1#8 ∧ ∃ r < step, (vs.scratch_buf[r]?.getD 0#32).toNat = l))

@[expose] public def TryLitClearInv (h : FullHdr) (vs : ArrVals) (ci step : Nat) : Prop :=
  (∀ r < step, (vs.scratch_buf[r]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
  (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 ≠ 0#8 →
    ∃ r, ci ≤ r ∧ r < step ∧ (vs.scratch_buf[r]?.getD 0#32).toNat = l)

public theorem tryLitCountedInv_init {h : FullHdr} {vs : ArrVals}
    {f0 : BitVec 32} {sb' : List (BitVec 32)}
    (hlm : LmZero h vs) (hb : FactorHdrBounds h)
    (hll : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsb0 : sb'[0]? = some f0) :
    TryLitCountedInv h
      ((vs.set .scratch_buf sb').set .lit_mark (vs.lit_mark.set f0.toNat 1#8)) 1 := by
  have hle : h.cur_vars.toNat ≤ h.max_vars.toNat := tryLit_hdr_cur_le_max hb
  have hflt : f0.toNat < vs.lit_mark.length := by omega
  have hlm_self : (vs.lit_mark.set f0.toNat 1#8)[f0.toNat]? = some 1#8 :=
    List.getElem?_set_self hflt
  have hlm' : (vs.lit_mark.set f0.toNat 1#8)[f0.toNat]?.getD 0#8 = 1#8 := by
    rw [hlm_self]; rfl
  constructor
  · intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [arrset_simp, hsb0, Option.getD_some]
    exact ⟨hf0, hlm'⟩
  · intro l hl
    by_cases hlf : l = f0.toNat
    · subst hlf
      refine Or.inr ⟨hlm', 0, by omega, ?_⟩
      simp [arrset_simp, hsb0]
    · refine Or.inl ?_
      have hget : (vs.lit_mark.set f0.toNat 1#8)[l]? = vs.lit_mark[l]? :=
        List.getElem?_set_ne (Ne.symm hlf)
      simpa [arrset_simp, hget] using hlm l hl

public theorem tryLitCountedInv_congr_scan {h h' : FullHdr} {vs vs' : ArrVals} {step : Nat}
    (hcv : h'.cur_vars = h.cur_vars) (hmv : h'.max_vars = h.max_vars)
    (hsb : ∀ r < step, vs'.scratch_buf[r]? = vs.scratch_buf[r]?)
    (hlm : vs'.lit_mark = vs.lit_mark)
    (hc : TryLitCountedInv h vs step) : TryLitCountedInv h' vs' step := by
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [hsb r hr, hcv, hlm]
    exact hc.1 r hr
  · intro l hl
    rw [hlm]
    rw [hmv] at hl
    rcases hc.2 l hl with h0 | ⟨h1, r, hr, hreq⟩
    · exact Or.inl h0
    · refine Or.inr ⟨h1, r, hr, ?_⟩
      rw [hsb r hr]
      exact hreq

public theorem tryLitCountedInv_step {h : FullHdr} {vs : ArrVals} {step : Nat}
    {best_lit : BitVec 32} {sb' : List (BitVec 32)}
    (hb : FactorHdrBounds h)
    (hll : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hbest : best_lit.toNat < 2 * h.cur_vars.toNat)
    (hsb_prev : ∀ r < step, sb'[r]? = vs.scratch_buf[r]?)
    (hsb_new : sb'[step]? = some best_lit)
    (hc : TryLitCountedInv h vs step) :
    TryLitCountedInv h
      ((vs.set .scratch_buf sb').set .lit_mark (vs.lit_mark.set best_lit.toNat 1#8))
      (step + 1) := by
  have hle : h.cur_vars.toNat ≤ h.max_vars.toNat := tryLit_hdr_cur_le_max hb
  have hblt : best_lit.toNat < vs.lit_mark.length := by omega
  have hlm_self : (vs.lit_mark.set best_lit.toNat 1#8)[best_lit.toNat]? = some 1#8 :=
    List.getElem?_set_self hblt
  have hlm_get : (vs.lit_mark.set best_lit.toNat 1#8)[best_lit.toNat]?.getD 0#8 = 1#8 := by
    rw [hlm_self]; rfl
  constructor
  · intro r hr
    by_cases hrs : r < step
    · have hp := hc.1 r hrs
      have hsb_r : ((vs.set .scratch_buf sb').set .lit_mark
          (vs.lit_mark.set best_lit.toNat 1#8)).scratch_buf[r]? = vs.scratch_buf[r]? :=
        hsb_prev r hrs
      rw [hsb_r]
      dsimp [ArrVals.set]
      by_cases heq : (vs.scratch_buf[r]?.getD 0#32).toNat = best_lit.toNat
      · rw [heq, hlm_get]
        exact ⟨hbest, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hp
    · have hrs' : r = step := by omega
      subst hrs'
      dsimp [ArrVals.set]
      rw [hsb_new]
      simp only [Option.getD_some, hlm_get]
      exact ⟨hbest, trivial⟩
  · intro l hl
    by_cases hlb : l = best_lit.toNat
    · subst hlb
      refine Or.inr ⟨by simp [arrset_simp, hlm_get], step, by omega, ?_⟩
      simp [arrset_simp, hsb_new]
    · have hget : (vs.lit_mark.set best_lit.toNat 1#8)[l]? = vs.lit_mark[l]? :=
        List.getElem?_set_ne (Ne.symm hlb)
      rcases hc.2 l hl with h0 | ⟨h1, r, hr, hreq⟩
      · exact Or.inl (by simpa [arrset_simp, hget] using h0)
      · refine Or.inr ⟨by simpa [arrset_simp, hget] using h1, r, by omega, ?_⟩
        simpa [arrset_simp, hsb_prev r hr] using hreq

public theorem tryLitCountedInv_to_scan_pre {h : FullHdr} {vs : ArrVals} {step : Nat}
    (hc : TryLitCountedInv h vs step) :
    ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8 := by
  intro l hl
  rcases hc.2 l hl with h0 | ⟨h1, _⟩
  · simp [h0]
  · simp [h1]

public theorem tryLitCountedInv_to_filter_pre {h : FullHdr} {vs : ArrVals} {step : Nat}
    (hc : TryLitCountedInv h vs step) :
    (∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8) ∧
    (∀ r < step,
      (vs.lit_mark[(vs.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases hc.2 l hl with h0 | ⟨h1, _⟩
    · simp [h0]
    · simp [h1]
  · intro r hr
    rw [(hc.1 r hr).2]
    decide

public theorem tryLitClearInv_of_counted {h : FullHdr} {vs : ArrVals} {step : Nat}
    (hb : FactorHdrBounds h) (hc : TryLitCountedInv h vs step) :
    TryLitClearInv h vs 0 step := by
  have hle : h.cur_vars.toNat ≤ h.max_vars.toNat := tryLit_hdr_cur_le_max hb
  refine ⟨fun r hr => by have := (hc.1 r hr).1; omega, ?_⟩
  intro l hl hne
  rcases hc.2 l hl with h0 | ⟨_, r, hr, hreq⟩
  · exact absurd h0 hne
  · exact ⟨r, Nat.zero_le r, hr, hreq⟩

public theorem tryLitClearInv_step {h : FullHdr} {vs : ArrVals} {ci step : Nat}
    (hll : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hci : ci < step) (hc : TryLitClearInv h vs ci step) :
    let l := (vs.scratch_buf[ci]?.getD 0#32).toNat
    TryLitClearInv h (vs.set .lit_mark (vs.lit_mark.set l 0#8)) (ci + 1) step := by
  intro l
  refine ⟨hc.1, ?_⟩
  intro k hk hne
  by_cases hkl : k = l
  · subst hkl
    have hl_lt : l < vs.lit_mark.length := by rw [hll]; exact hc.1 ci hci
    have hs0 : (vs.lit_mark.set l 0#8)[l]? = some 0#8 := List.getElem?_set_self hl_lt
    have h0 : (vs.set .lit_mark (vs.lit_mark.set l 0#8)).lit_mark[l]?.getD 0#8 = 0#8 := by
      dsimp [ArrVals.set]; rw [hs0]; rfl
    exact absurd h0 hne
  · have hget : (vs.lit_mark.set l 0#8)[k]? = vs.lit_mark[k]? :=
      List.getElem?_set_ne (Ne.symm hkl)
    have hne' : vs.lit_mark[k]?.getD 0#8 ≠ 0#8 := by
      simpa [arrset_simp, hget] using hne
    rcases hc.2 k hk hne' with ⟨r, hge, hr, hreq⟩
    have hne_r : r ≠ ci := by
      intro hrc
      subst hrc
      exact hkl hreq.symm
    exact ⟨r, by omega, hr, hreq⟩

public theorem tryLitClearInv_done {h : FullHdr} {vs : ArrVals} {step : Nat}
    (hc : TryLitClearInv h vs step step) : LmZero h vs := by
  intro l hl
  by_cases h0 : vs.lit_mark[l]?.getD 0#8 = 0#8
  · exact h0
  · exfalso
    rcases hc.2 l hl h0 with ⟨r, hge, hr, _⟩
    omega

/-! ## 4. `row0` & Matrix Invariants -/

public theorem tryLit_nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.2 ⟨?_, ih h.2⟩
    intro hat
    exact h.1 (List.mem_map_of_mem hat)

public theorem tryLit_perm_cons_filter_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {xs : List α} (hnd : xs.Nodup) (hx : x ∈ xs) :
    xs.Perm (x :: xs.filter (fun y => !(y == x))) := by
  induction xs with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    have hndt : t.Nodup := (List.nodup_cons.1 hnd).2
    have han : a ∉ t := (List.nodup_cons.1 hnd).1
    rcases hx with hxa | hxt
    · subst hxa
      have hf : t.filter (fun y => !(y == x)) = t :=
        List.filter_eq_self.2 (fun y hy => by
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro hyx
          exact han (hyx ▸ hy))
      simp [hf]
    · have hne : x ≠ a := fun hxa => han (hxa ▸ hxt)
      have hba : (fun y => !(y == x)) a = true := by simp [hne.symm]
      have hfl : (a :: t).filter (fun y => !(y == x)) = a :: t.filter (fun y => !(y == x)) :=
        List.filter_cons_of_pos hba
      rw [hfl]
      exact List.Perm.trans (List.Perm.cons a (ih hndt hxt)) (List.Perm.swap x a _)

@[expose] public def TryLitRow0Inv (F_cur : List (List Nat)) (h : FullHdr)
    (vs : ArrVals) (f0 sc r0n : Nat) : Prop :=
  ∀ m < r0n, ∃ res : List Nat,
    (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
    (res.map (· / 2)).Nodup ∧
    FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      f0 (vs.scratch_buf[4 * sc + m]?.getD 0#32) res ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause (f0 :: res))

public theorem tryLitRow0Inv_zero {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 sc : Nat} : TryLitRow0Inv F_cur h vs f0 sc 0 :=
  fun _ hm => absurd hm (Nat.not_lt_zero _)

public theorem tryLitRow0Inv_push {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 sc r0n : Nat} {w : BitVec 32}
    (hsblen : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hrbd : 4 * sc + r0n < h.scratch_cap.toNat)
    (hinv : TryLitRow0Inv F_cur h vs f0 sc r0n)
    (hnew : ∃ res : List Nat,
      (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
      (res.map (· / 2)).Nodup ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f0 w res ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (f0 :: res))) :
    TryLitRow0Inv F_cur h (vs.set .scratch_buf (vs.scratch_buf.set (4 * sc + r0n) w))
      f0 sc (r0n + 1) := by
  intro m hm
  have hlt : 4 * sc + r0n < vs.scratch_buf.length := by rw [hsblen]; exact hrbd
  by_cases hmr : m < r0n
  · have hne : 4 * sc + m ≠ 4 * sc + r0n := by omega
    have hget : (vs.scratch_buf.set (4 * sc + r0n) w)[4 * sc + m]? =
        vs.scratch_buf[4 * sc + m]? := List.getElem?_set_ne (Ne.symm hne)
    simpa [arrset_simp, hget] using hinv m hmr
  · have hmeq : m = r0n := by omega
    rw [hmeq]
    have hself : (vs.scratch_buf.set (4 * sc + r0n) w)[4 * sc + r0n]? = some w :=
      List.getElem?_set_self hlt
    have hget : (vs.scratch_buf.set (4 * sc + r0n) w)[4 * sc + r0n]?.getD 0#32 = w := by
      rw [hself]; rfl
    dsimp [ArrVals.set]
    rw [hget]
    exact hnew

public theorem tryLit_watch_bounds_of_inv {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 : Nat} {off32 sz32 : BitVec 32}
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hf0 : f0 < 2 * h.cur_vars.toNat)
    (hoff : vs.watch_vec[2 * f0]? = some off32)
    (hsz : vs.watch_vec[2 * f0 + 1]? = some sz32) :
    off32.toNat + sz32.toNat ≤ h.wlen.toNat ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      f0 off32.toNat sz32.toNat := by
  have hwo : watchOff vs.watch_vec f0 = off32.toNat := by
    unfold watchOff
    rw [hoff]
    rfl
  have hws : watchSize vs.watch_vec f0 = sz32.toNat := by
    unfold watchSize
    rw [hsz]
    rfl
  have hbd := hw.layout.bounds f0 hf0
  have hsl := hw.slices f0 hf0
  rw [hwo, hws] at hbd hsl
  exact ⟨hbd, hsl⟩

public theorem tryLit_rowEntry_bin {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 p rem : Nat} {w0 : BitVec 32}
    (hslice : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      f0 p rem)
    (hp : rem > 0) (hpeek : vs.watch_stk[p]? = some w0)
    (hbin : w0 &&& 0x80000000#32 ≠ 0#32) :
    let q := (w0 &&& 0x7fffffff#32).toNat
    q < 2 * h.cur_vars.toNat ∧
    (∃ res : List Nat,
      (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
      (res.map (· / 2)).Nodup ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f0 w0 res ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (f0 :: res))) ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      f0 (p + 1) (rem - 1) := by
  cases hslice with
  | empty => omega
  | bin hw hmask hne hlt hent hnext =>
    rw [hpeek] at hw
    cases hw
    have hre : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
        f0 w0 [(w0 &&& 0x7fffffff#32).toNat] := by
      unfold FactorRowEntryOk
      rw [ite_eq_left hbin]
      exact ⟨hlt, rfl, hent⟩
    refine ⟨hlt, ⟨[(w0 &&& 0x7fffffff#32).toNat], ?_, by simp, hre, hent⟩, hnext⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hlt
  | occ hcw hmask _ _ _ =>
    rw [hpeek] at hcw
    cases hcw
    exact absurd hmask hbin

public theorem tryLit_rowEntry_occ {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 p rem : Nat} {cr : BitVec 32}
    (hslice : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      f0 p rem)
    (hp : rem > 0) (hpeek : vs.watch_stk[p]? = some cr)
    (hocc : cr &&& 0x80000000#32 = 0#32) :
    cr.toNat < 2 ^ 31 ∧
    cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      f0 (p + 1) (rem - 1) := by
  cases hslice with
  | empty => omega
  | bin hw hmask _ _ _ _ =>
    rw [hpeek] at hw
    cases hw
    exact absurd hocc hmask
  | occ hcw _ hlt href hnext =>
    rw [hpeek] at hcw
    cases hcw
    exact ⟨hlt, href, hnext⟩

public theorem tryLit_large_entry_ok {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 : Nat} {cr cfl csz : BitVec 32}
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlen : h.arena_len.toNat ≤ vs.arena.length)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hocc : cr &&& 0x80000000#32 = 0#32)
    (hcsz : vs.arena[cr.toNat + 2]?.getD 0#32 = csz)
    (hcfl : vs.arena[cr.toNat]?.getD 0#32 = cfl)
    (hgarb : (cfl &&& (524288#32 ||| 4194304#32)) = 0#32)
    (h3 : 3 ≤ csz.toNat) (h5 : csz.toNat ≤ 5)
    (hf0 : ∃ k < csz.toNat, (vs.arena[cr.toNat + 3 + k]?.getD 0#32).toNat = f0) :
    ∃ res : List Nat,
      (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧
      (res.map (· / 2)).Nodup ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f0 cr res ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (f0 :: res)) := by
  have hwf := hac.refs_wf cr.toNat href
  have hsz_eq : arenaClauseSize vs.arena cr.toNat = csz.toNat := by
    unfold arenaClauseSize
    rw [hcsz]
  have hbd_al : cr.toNat + 3 + arenaClauseSize vs.arena cr.toNat ≤ h.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hbd : cr.toNat + 3 + arenaClauseSize vs.arena cr.toNat ≤ vs.arena.length :=
    Nat.le_trans hbd_al hlen
  have hgf : arenaClauseGarb vs.arena cr.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hcfl]
    simp [tryLit_cfl_garb_false hgarb]
  have hfmem : f0 ∈ arenaClauseLits vs.arena cr.toNat := by
    rw [arenaClauseLits_mem_iff hbd]
    rcases hf0 with ⟨k, hk, hke⟩
    exact ⟨k, by rw [hsz_eq]; exact hk, hke⟩
  have hnd_lits : ((arenaClauseLits vs.arena cr.toNat).map (· / 2)).Nodup :=
    hnd cr.toNat href hgf
  have hlits_nd : (arenaClauseLits vs.arena cr.toNat).Nodup :=
    tryLit_nodup_of_map (· / 2) hnd_lits
  let res := (arenaClauseLits vs.arena cr.toNat).filter (· != f0)
  have hperm_lits : (arenaClauseLits vs.arena cr.toNat).Perm (f0 :: res) := by
    simpa [res, bne] using tryLit_perm_cons_filter_of_nodup hlits_nd hfmem
  have hocc_not : ¬(cr &&& 0x80000000#32 ≠ 0#32) := by
    intro hm; exact hm hocc
  have hre : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f0 cr res := by
    unfold FactorRowEntryOk
    rw [ite_eq_right hocc_not]
    refine ⟨href, hgf, by rw [hsz_eq]; exact h3, by rw [hsz_eq]; exact h5, hfmem, ?_, hperm_lits⟩
    exact List.Perm.refl _
  refine ⟨res, fun x hx => ?_, ?_, hre, ?_⟩
  · have hmem : x ∈ arenaClauseLits vs.arena cr.toNat := (List.mem_filter.1 hx).1
    exact hac.lits_lt cr.toNat href hgf x hmem
  · exact ((List.filter_sublist).map (· / 2)).nodup hnd_lits
  · exact entailsClause_of_perm hperm_lits (hac.entails cr.toNat href hgf)

public theorem tryLit_row0_init_matrix {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {f0 : BitVec 32} {sc r0n : Nat} {sb' : List (BitVec 32)}
    (hb : FactorHdrBounds h) (hsc_pos : 0 < sc)
    (hsc_eq : sc = factorStepsCap h.scratch_cap.toNat)
    (hbump : 4 * sc + r0n ≤ h.scratch_cap.toNat) (hr2 : 2 ≤ r0n)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hinv : TryLitRow0Inv F_cur h vs f0.toNat sc r0n)
    (hs0 : sb'[0]? = some f0)
    (hs1 : sb'[sc]? = some (BitVec.ofNat 32 (4 * sc)))
    (hs2 : sb'[2 * sc]? = some (BitVec.ofNat 32 r0n))
    (hrow : ∀ m < r0n, sb'[4 * sc + m]? = vs.scratch_buf[4 * sc + m]?) :
    let vs' := vs.set .scratch_buf sb'
    FactorBvaMatrixInv F_cur h vs' 1 (4 * sc + r0n) ∧
    FactorBvaLayout h vs' 1 := by
  intro vs'
  have hle4096 : sc ≤ 4096 := hsc_eq ▸ factorStepsCap_le_4096 h.scratch_cap.toNat
  have hcap32 : h.scratch_cap.toNat < 2 ^ 32 := factorHdrBounds_scratch_cap_lt32 hb
  have h4sc32 : 4 * sc < 2 ^ 32 := by omega
  have hr32 : r0n < 2 ^ 32 := by omega
  have hs0' : (vs'.scratch_buf[0]?.getD 0#32).toNat = f0.toNat := by
    simp [vs', arrset_simp, hs0]
  have hs1' : (vs'.scratch_buf[sc]?.getD 0#32).toNat = 4 * sc := by
    simp [vs', arrset_simp, hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4sc32]
  have hs2' : (vs'.scratch_buf[2 * sc]?.getD 0#32).toNat = r0n := by
    simp [vs', arrset_simp, hs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32]
  constructor
  · refine ⟨hsc_eq ▸ hsc_pos, Nat.le_refl 1, hsc_eq ▸ hsc_pos, by rw [← hsc_eq]; omega, hbump, ?_⟩
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [← hsc_eq]
    dsimp
    rw [hs0', hs1', hs2']
    refine ⟨hf0, Nat.le_refl _, hr2, Nat.le_refl _, fun h0 => absurd h0 (by omega), ?_⟩
    intro m hm
    rcases hinv m hm with ⟨res, hx, hnd, hre, hent⟩
    refine ⟨res, hx, hnd, ?_, fun t ht => ?_, fun h0 => absurd h0 (by omega)⟩
    · dsimp [vs', ArrVals.set]
      rw [hrow m hm]
      exact hre
    · have ht0 : t = 0 := by omega
      subst ht0
      dsimp [vs', ArrVals.set]
      rw [hs0]
      exact hent
  · exact ⟨fun r hr h0 => by omega, fun r r' hr hr' => by omega⟩

public theorem tryLit_scanEntry_of_rowEntry {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {f : Nat} {e : BitVec 32} {res : List Nat}
    (hre : FactorRowEntryOk F_cur cv al ar f e res) :
    FactorScanEntryOk cv al ar e := by
  unfold FactorRowEntryOk at hre
  unfold FactorScanEntryOk
  by_cases hm : e &&& 0x80000000#32 ≠ 0#32
  · rw [ite_eq_left hm] at hre ⊢
    exact hre.1
  · rw [ite_eq_right hm] at hre ⊢
    exact ⟨hre.1, hre.2.1⟩

public theorem tryLit_bvaMatrix_congr {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {step bump : Nat}
    (hsc : h'.scratch_cap = h.scratch_cap) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len)
    (har : vs'.arena = vs.arena) (hsb : vs'.scratch_buf = vs.scratch_buf)
    (hm : FactorBvaMatrixInv F_cur h vs step bump) :
    FactorBvaMatrixInv F_cur h' vs' step bump := by
  have hre : ∀ r : Nat, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r := by
    intro r hr
    have h1 : r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat := by
      rw [har, hal]; exact hr
    exact ⟨h1, by rw [har], by rw [har], by rw [har]⟩
  exact factorBvaMatrixInv_mono hm hsc (by rw [hcv]; exact Nat.le_refl _) hsb
    (cnfOfClauses_entails_of_subset (fun _ hc => hc)) hre

public theorem tryLit_bvaLayout_congr {h h' : FullHdr} {vs vs' : ArrVals} {step : Nat}
    (hsc : h'.scratch_cap = h.scratch_cap) (hsb : vs'.scratch_buf = vs.scratch_buf)
    (hl : FactorBvaLayout h vs step) : FactorBvaLayout h' vs' step := by
  simpa [FactorBvaLayout, hsc, hsb] using hl

public theorem tryLit_bvaMatrix_preserve_ge {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {step bump : Nat} {sb' : List (BitVec 32)}
    (hm : FactorBvaMatrixInv F_cur h vs step bump)
    (hlay : FactorBvaLayout h vs step)
    (hpre : ∀ idx < bump, sb'[idx]? = vs.scratch_buf[idx]?) :
    FactorBvaMatrixInv F_cur h (vs.set .scratch_buf sb') step bump ∧
    FactorBvaLayout h (vs.set .scratch_buf sb') step := by
  unfold FactorBvaMatrixInv FactorBvaLayout at *
  revert hm hlay hpre
  generalize factorStepsCap h.scratch_cap.toNat = sc
  intro hm hlay hpre
  rcases hm with ⟨hsc_pos, hstep1, hsle, h4sc, hbmp, hfor⟩
  have hidx : ∀ r < step, r < bump ∧ sc + r < bump ∧ 2 * sc + r < bump ∧
      3 * sc + r < bump := by
    intro r hr
    refine ⟨by omega, by omega, by omega, by omega⟩
  constructor
  · refine ⟨hsc_pos, hstep1, hsle, h4sc, hbmp, ?_⟩
    intro r hr
    rcases hfor r hr with ⟨hf, hro, hqn, hrb, hpo, hrow⟩
    have hro_ge : 4 * sc ≤ (vs.scratch_buf[sc + r]?.getD 0#32).toNat := hro
    have hro_rb : (vs.scratch_buf[sc + r]?.getD 0#32).toNat +
        (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat ≤ bump := hrb
    have ⟨hr0, hr1, hr2, hr3⟩ := hidx r hr
    have e0 : sb'[r]? = vs.scratch_buf[r]? := hpre r hr0
    have e1 : sb'[sc + r]? = vs.scratch_buf[sc + r]? := hpre _ hr1
    have e2 : sb'[2 * sc + r]? = vs.scratch_buf[2 * sc + r]? := hpre _ hr2
    have e3 : sb'[3 * sc + r]? = vs.scratch_buf[3 * sc + r]? := hpre _ hr3
    dsimp [ArrVals.set]
    rw [e0, e1, e2, e3]
    refine ⟨hf, hro, hqn, hrb, hpo, fun m hm_lt => ?_⟩
    rcases hrow m hm_lt with ⟨res, hx, hnd, hre, hent, hprev⟩
    have hqm : m < (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat := hm_lt
    have em : sb'[(vs.scratch_buf[sc + r]?.getD 0#32).toNat + m]? =
        vs.scratch_buf[(vs.scratch_buf[sc + r]?.getD 0#32).toNat + m]? :=
      hpre _ (by omega)
    refine ⟨res, hx, hnd, by simpa [em] using hre, fun t ht => ?_, fun h0 => ?_⟩
    · have et : sb'[t]? = vs.scratch_buf[t]? := hpre t (by omega)
      simpa [et] using hent t ht
    · rcases hprev h0 with ⟨hpv, hpre_re⟩
      have hpo_ub : (vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
          (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat ≤ bump := (hpo h0).2
      have ep : sb'[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]? =
          vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]? :=
        hpre _ (by omega)
      have ⟨hp0, hp1, hp2, _⟩ := hidx (r - 1) (by omega)
      have epf : sb'[r - 1]? = vs.scratch_buf[r - 1]? := hpre _ hp0
      have epp : sb'[sc + (r - 1)]? = vs.scratch_buf[sc + (r - 1)]? := hpre _ hp1
      have epq : sb'[2 * sc + (r - 1)]? = vs.scratch_buf[2 * sc + (r - 1)]? := hpre _ hp2
      have hpv' : (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]?.getD
          0#32).toNat < (vs.scratch_buf[2 * sc + (r - 1)]?.getD 0#32).toNat := hpv
      have hpm : (vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat +
          (vs.scratch_buf[2 * sc + (r - 1)]?.getD 0#32).toNat ≤ bump :=
        (hfor (r - 1) (by omega)).2.2.2.1
      have epr : sb'[(vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat +
          (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
            m]?.getD 0#32).toNat]? =
          vs.scratch_buf[(vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat +
          (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
            m]?.getD 0#32).toNat]? := hpre _ (by omega)
      rw [ep, epq, epf, epp, epr]
      exact ⟨hpv, hpre_re⟩
  · constructor
    · intro r hr h0
      have ⟨_, hr1, hr2, hr3⟩ := hidx r hr
      dsimp [ArrVals.set]
      rw [hpre _ hr1, hpre _ hr2, hpre _ hr3]
      exact hlay.1 r hr h0
    · intro r r' hrr hr'
      have ⟨_, hr1, hr2, hr3⟩ := hidx r (by omega)
      have ⟨_, hr1', hr2', _⟩ := hidx r' hr'
      dsimp [ArrVals.set]
      rw [hpre _ hr1, hpre _ hr2, hpre _ hr3, hpre _ hr1', hpre _ hr2']
      exact hlay.2 r r' hrr hr'

public theorem tryLit_bvaMatrix_step {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {step bump max_new new_qn : Nat} {best_lit : BitVec 32}
    {sb_f sb' : List (BitVec 32)}
    (hm : FactorBvaMatrixInv F_cur h vs step bump)
    (hlay : FactorBvaLayout h vs step)
    (hsc_lt : step < factorStepsCap h.scratch_cap.toNat)
    (hb_par : bump + 2 * max_new ≤ h.scratch_cap.toNat)
    (hnq_ge : 2 ≤ new_qn) (hnq_le : new_qn ≤ max_new)
    (hnq_prev : new_qn ≤
      (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat)
    (hbest : best_lit.toNat < 2 * h.cur_vars.toNat)
    (hc : FactorHdrBounds h)
    (hf_rows : ∀ nm < new_qn,
      let sc := factorStepsCap h.scratch_cap.toNat
      let pi := (sb_f[bump + max_new + nm]?.getD 0#32).toNat
      let nw := sb_f[bump + nm]?.getD 0#32
      pi < (vs.scratch_buf[2 * sc + (step - 1)]?.getD 0#32).toNat ∧
      ∃ res : List Nat,
        (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
        FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[step - 1]?.getD 0#32).toNat
          (vs.scratch_buf[(vs.scratch_buf[sc + (step - 1)]?.getD 0#32).toNat + pi]?.getD 0#32)
          res ∧
        FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
          best_lit.toNat nw res ∧
        (∀ t < step, (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res)))
    (hsb_prev : ∀ idx < bump,
      idx ≠ step → idx ≠ factorStepsCap h.scratch_cap.toNat + step →
      idx ≠ 2 * factorStepsCap h.scratch_cap.toNat + step →
      idx ≠ 3 * factorStepsCap h.scratch_cap.toNat + step →
      sb'[idx]? = vs.scratch_buf[idx]?)
    (hsb_ge : ∀ idx, bump ≤ idx → idx < bump + max_new + max_new → sb'[idx]? = sb_f[idx]?)
    (hs0 : sb'[step]? = some best_lit)
    (hs1 : sb'[factorStepsCap h.scratch_cap.toNat + step]? = some (BitVec.ofNat 32 bump))
    (hs2 : sb'[2 * factorStepsCap h.scratch_cap.toNat + step]? = some (BitVec.ofNat 32 new_qn))
    (hs3 : sb'[3 * factorStepsCap h.scratch_cap.toNat + step]? =
      some (BitVec.ofNat 32 (bump + max_new))) :
    FactorBvaMatrixInv F_cur h (vs.set .scratch_buf sb') (step + 1) (bump + max_new + new_qn) ∧
    FactorBvaLayout h (vs.set .scratch_buf sb') (step + 1) := by
  have hcap32 : h.scratch_cap.toNat < 2 ^ 32 := factorHdrBounds_scratch_cap_lt32 hc
  unfold FactorBvaMatrixInv FactorBvaLayout at *
  revert hm hlay hsc_lt hnq_prev hf_rows hsb_prev hs1 hs2 hs3
  generalize factorStepsCap h.scratch_cap.toNat = sc
  intro hm hlay hsc_lt hnq_prev hf_rows hsb_prev hs1 hs2 hs3
  rcases hm with ⟨hsc_pos, hstep1, hsle, h4sc, hbmp, hfor⟩
  have hbmp32 : bump < 2 ^ 32 := by omega
  have hnq32 : new_qn < 2 ^ 32 := by omega
  have hpo32 : bump + max_new < 2 ^ 32 := by omega
  have hpre_ge : ∀ r < step,
      sb'[r]? = vs.scratch_buf[r]? ∧
      sb'[sc + r]? = vs.scratch_buf[sc + r]? ∧
      sb'[2 * sc + r]? = vs.scratch_buf[2 * sc + r]? ∧
      sb'[3 * sc + r]? = vs.scratch_buf[3 * sc + r]? := by
    intro r hr
    refine ⟨hsb_prev r (by omega) (by omega) (by omega) (by omega) (by omega),
      hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega),
      hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega),
      hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hs0' : (sb'[step]?.getD 0#32).toNat = best_lit.toNat := by simp [hs0]
  have hs1' : (sb'[sc + step]?.getD 0#32).toNat = bump := by
    simp [hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbmp32]
  have hs2' : (sb'[2 * sc + step]?.getD 0#32).toNat = new_qn := by
    simp [hs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnq32]
  have hs3' : (sb'[3 * sc + step]?.getD 0#32).toNat = bump + max_new := by
    simp [hs3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpo32]
  constructor
  · refine ⟨hsc_pos, by omega, hsc_lt, by omega, by omega, ?_⟩
    intro r hr
    by_cases hrs : r < step
    · rcases hfor r hrs with ⟨hf, hro, hqn, hrb, hpo, hrow⟩
      have hro_ge : 4 * sc ≤ (vs.scratch_buf[sc + r]?.getD 0#32).toNat := hro
      have hro_rb : (vs.scratch_buf[sc + r]?.getD 0#32).toNat +
          (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat ≤ bump := hrb
      have ⟨e0, e1, e2, e3⟩ := hpre_ge r hrs
      dsimp [ArrVals.set]
      rw [e0, e1, e2, e3]
      refine ⟨hf, hro, hqn, by omega,
        fun h0 => ⟨(hpo h0).1, by have := (hpo h0).2; omega⟩, ?_⟩
      intro m hm_lt
      rcases hrow m hm_lt with ⟨res, hx, hnd, hre, hent, hprev⟩
      have hqm : m < (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat := hm_lt
      have em : sb'[(vs.scratch_buf[sc + r]?.getD 0#32).toNat + m]? =
          vs.scratch_buf[(vs.scratch_buf[sc + r]?.getD 0#32).toNat + m]? :=
        hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨res, hx, hnd, by simpa [em] using hre, fun t ht => ?_, fun h0 => ?_⟩
      · have et : sb'[t]? = vs.scratch_buf[t]? :=
          hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa [et] using hent t ht
      · rcases hprev h0 with ⟨hpv, hpre_re⟩
        have hpo_ge : 4 * sc ≤ (vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat := (hpo h0).1
        have hpo_ub : (vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
            (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat ≤ bump := (hpo h0).2
        have ep : sb'[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]? =
            vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]? :=
          hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
        have ⟨epf, epp, epq, _⟩ := hpre_ge (r - 1) (by omega)
        have hpv' : (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat + m]?.getD
            0#32).toNat < (vs.scratch_buf[2 * sc + (r - 1)]?.getD 0#32).toNat := hpv
        have hpm := (hfor (r - 1) (by omega)).2.2.2.1
        have hpr_ro : 4 * sc ≤ (vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat :=
          (hfor (r - 1) (by omega)).2.1
        have epr : sb'[(vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat +
            (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
              m]?.getD 0#32).toNat]? =
            vs.scratch_buf[(vs.scratch_buf[sc + (r - 1)]?.getD 0#32).toNat +
            (vs.scratch_buf[(vs.scratch_buf[3 * sc + r]?.getD 0#32).toNat +
              m]?.getD 0#32).toNat]? :=
          hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [ep, epq, epf, epp, epr]
        exact ⟨hpv, hpre_re⟩
    · have hrs' : r = step := by omega
      rw [hrs']
      dsimp [ArrVals.set]
      rw [hs0', hs1', hs2', hs3']
      refine ⟨hbest, h4sc, hnq_ge, by omega, fun _ => ⟨by omega, Nat.le_refl _⟩,
        fun m hm_lt => ?_⟩
      rcases hf_rows m hm_lt with ⟨hpi, res, hx, hnd, hre_p, hre_n, hent_p, hent_n⟩
      have hge1 : sb'[bump + m]? = sb_f[bump + m]? := hsb_ge _ (by omega) (by omega)
      have hge2 : sb'[bump + max_new + m]? = sb_f[bump + max_new + m]? :=
        hsb_ge _ (by omega) (by omega)
      refine ⟨res, hx, hnd, by simpa [hge1] using hre_n, fun t ht => ?_, fun _ => ?_⟩
      · by_cases hts : t < step
        · have et : sb'[t]? = vs.scratch_buf[t]? :=
            hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
          simpa [et] using hent_p t hts
        · have hte : t = step := by omega
          rw [hte, hs0]
          exact hent_n
      · have ⟨epf, epp, epq, _⟩ := hpre_ge (step - 1) (by omega)
        have hpm := (hfor (step - 1) (by omega)).2.2.2.1
        have hpr_ro : 4 * sc ≤ (vs.scratch_buf[sc + (step - 1)]?.getD 0#32).toNat :=
          (hfor (step - 1) (by omega)).2.1
        have hpi' : (sb_f[bump + max_new + m]?.getD 0#32).toNat <
            (vs.scratch_buf[2 * sc + (step - 1)]?.getD 0#32).toNat := hpi
        have epr : sb'[(vs.scratch_buf[sc + (step - 1)]?.getD 0#32).toNat +
            (sb_f[bump + max_new + m]?.getD 0#32).toNat]? =
            vs.scratch_buf[(vs.scratch_buf[sc + (step - 1)]?.getD 0#32).toNat +
            (sb_f[bump + max_new + m]?.getD 0#32).toNat]? :=
          hsb_prev _ (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hge2, epq, epf, epp, epr]
        exact ⟨hpi, hre_p⟩
  · constructor
    · intro r hr h0
      dsimp [ArrVals.set]
      by_cases hrs : r < step
      · have ⟨_, e1, e2, e3⟩ := hpre_ge r hrs
        rw [e1, e2, e3]
        exact hlay.1 r hrs h0
      · have hrs' : r = step := by omega
        rw [hrs', hs1', hs2', hs3']
        omega
    · intro r r' hrr hr'
      dsimp [ArrVals.set]
      by_cases hr_lt : r' < step
      · have ⟨_, e1, e2, e3⟩ := hpre_ge r (by omega)
        have ⟨_, e1', e2', _⟩ := hpre_ge r' hr_lt
        rw [e1, e2, e3, e1', e2']
        exact hlay.2 r r' hrr hr_lt
      · have hr_eq : r' = step := by omega
        rw [hr_eq, hs1', hs2']
        have hrr' : r < step := by omega
        have ⟨_, e1, e2, e3⟩ := hpre_ge r hrr'
        rw [e1, e2, e3]
        have hmr := hfor r hrr'
        have hqnr : new_qn ≤ (vs.scratch_buf[2 * sc + r]?.getD 0#32).toNat := by
          by_cases hlast : r = step - 1
          · rw [hlast]; exact hnq_prev
          · have hm2 := hlay.2 r (step - 1) (by omega) (by omega)
            omega
        exact ⟨hqnr, hmr.2.2.2.1, fun h0 => (hmr.2.2.2.2.1 h0).2⟩

public theorem tryLit_bvaMatrix_shrink {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {bk step bump : Nat}
    (hm : FactorBvaMatrixInv F_cur h vs step bump)
    (hl : FactorBvaLayout h vs step)
    (hle : bk + 1 ≤ step) :
    FactorBvaMatrixInv F_cur h vs (bk + 1) bump ∧ FactorBvaLayout h vs (bk + 1) := by
  rcases hm with ⟨h0, h1, h2, h3, h4, hfor⟩
  refine ⟨⟨h0, by omega, by omega, h3, h4, fun r hr => hfor r (by omega)⟩, ?_⟩
  exact ⟨fun r hr hpos => hl.1 r (by omega) hpos, fun r r' hrr hr' => hl.2 r r' hrr (by omega)⟩

/-! ## 5. Pre-Filter Marking, Zeroing & Scan `PH_BVA_Q` Clear Preservation -/

public theorem tryLitCountedInv_to_filter_pre_mark {h : FullHdr} {vs : ArrVals} {step : Nat}
    {best_lit : BitVec 32} (hb : FactorHdrBounds h)
    (hll : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hbest : best_lit.toNat < 2 * h.cur_vars.toNat)
    (hc : TryLitCountedInv h vs step) :
    let lm1 := vs.lit_mark.set best_lit.toNat 1#8
    (∀ l < 2 * h.max_vars.toNat, (lm1[l]?.getD 0#8 &&& 2#8) = 0#8) ∧
    (∀ r < step, (lm1[(vs.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8) := by
  have hle : h.cur_vars.toNat ≤ h.max_vars.toNat := tryLit_hdr_cur_le_max hb
  have hblt : best_lit.toNat < vs.lit_mark.length := by omega
  intro lm1
  have hlm_self : lm1[best_lit.toNat]? = some 1#8 := List.getElem?_set_self hblt
  refine ⟨?_, ?_⟩
  · intro l hl
    by_cases hlb : l = best_lit.toNat
    · subst hlb; rw [hlm_self]; decide
    · have hget : lm1[l]? = vs.lit_mark[l]? := List.getElem?_set_ne (Ne.symm hlb)
      rw [hget]
      rcases hc.2 l hl with h0 | ⟨h1, _⟩
      · simp [h0]
      · simp [h1]
  · intro r hr
    by_cases heq : (vs.scratch_buf[r]?.getD 0#32).toNat = best_lit.toNat
    · rw [heq, hlm_self]; decide
    · have hget : lm1[(vs.scratch_buf[r]?.getD 0#32).toNat]? =
          vs.lit_mark[(vs.scratch_buf[r]?.getD 0#32).toNat]? :=
        List.getElem?_set_ne (Ne.symm heq)
      rw [hget, (hc.1 r hr).2]
      decide

public theorem tryLitClearInv_set_zero {h : FullHdr} {vs : ArrVals} {step : Nat}
    {best_lit : BitVec 32} (hb : FactorHdrBounds h)
    (hll : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hbest : best_lit.toNat < 2 * h.cur_vars.toNat)
    (hc : TryLitCountedInv h vs step) :
    TryLitClearInv h
      (vs.set .lit_mark ((vs.lit_mark.set best_lit.toNat 1#8).set best_lit.toNat 0#8))
      0 step := by
  have hle : h.cur_vars.toNat ≤ h.max_vars.toNat := tryLit_hdr_cur_le_max hb
  have hblt : best_lit.toNat < (vs.lit_mark.set best_lit.toNat 1#8).length := by
    rw [List.length_set]; omega
  refine ⟨fun r hr => by dsimp only [ArrVals.set]; have := (hc.1 r hr).1; omega, ?_⟩
  intro l hl hne
  dsimp only [ArrVals.set] at hne
  by_cases hlb : l = best_lit.toNat
  · subst hlb
    have hs : ((vs.lit_mark.set best_lit.toNat 1#8).set best_lit.toNat 0#8)[best_lit.toNat]? =
        some 0#8 := List.getElem?_set_self hblt
    rw [hs] at hne
    exact absurd rfl hne
  · have hget : ((vs.lit_mark.set best_lit.toNat 1#8).set best_lit.toNat 0#8)[l]? =
        vs.lit_mark[l]? := by
      rw [List.getElem?_set_ne (Ne.symm hlb), List.getElem?_set_ne (Ne.symm hlb)]
    rw [hget] at hne
    rcases hc.2 l hl with h0 | ⟨_, r, hr, hreq⟩
    · exact absurd h0 hne
    · exact ⟨r, Nat.zero_le r, hr, hreq⟩

private theorem tryLit_bv32_clr_bvaq_garb (x : BitVec 32) :
    ((x &&& ~~~0x02000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) := by
  rw [BitVec.and_assoc,
    show (~~~0x02000000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl]

private theorem tryLit_bv32_clr_bvaq_shrk (x : BitVec 32) :
    ((x &&& ~~~0x02000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  rw [BitVec.and_assoc,
    show (~~~0x02000000#32 &&& 0x00800000#32) = 0x00800000#32 from rfl]

private theorem tryLit_arenaScanRefs_disjoint_range {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, hr1, _, _ => by simp [arenaScanRefs] at hr1
  | fuel + 1, pos, r1, r2, hr1, hr2, hlt => by
    unfold arenaScanRefs at hr1 hr2
    by_cases hle : pos + 3 ≤ alen
    · simp only [hle, ↓reduceIte, List.mem_cons] at hr1 hr2
      rcases hr1 with rfl | hr1
      · rcases hr2 with rfl | hr2
        · omega
        · exact (arenaScanRefs_mem_bounds hr2).1
      · rcases hr2 with rfl | hr2
        · have := (arenaScanRefs_mem_bounds hr1).1
          have := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r2) hle
          omega
        · exact tryLit_arenaScanRefs_disjoint_range hr1 hr2 hlt
    · simp [hle] at hr1

private theorem tryLit_arenaSkipShrk_exists_sentinel {ar : List (BitVec 32)} {alen : Nat}
    (hal_ar : alen ≤ ar.length) :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → p + fuel ≥ t + 1 →
      ar[t]? = some 0xFFFFFFFF#32 →
      ∃ t0, p ≤ t0 ∧ t0 < arenaSkipShrk ar alen p fuel ∧ ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, hf, _ => by omega
  | p, fuel + 1, t, hpt, hta, hf, hsent => by
    have hpa : p < alen := by omega
    unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]
    split
    · rename_i hne
      have hp_ne : p ≠ t := by rintro rfl; simp [hsent] at hne
      obtain ⟨t0, ht01, ht02, ht0s⟩ :=
        tryLit_arenaSkipShrk_exists_sentinel hal_ar (p := p + 1) (fuel := fuel) (t := t)
          (by omega) hta (by omega) hsent
      exact ⟨t0, by omega, ht02, ht0s⟩
    · rename_i heq
      have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
        | some v => simp [hget] at heq; simp [heq]
      exact ⟨p, Nat.le_refl _, by omega, hsent_p⟩

public theorem tryLit_scan_ar_preserve {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {step bump : Nat} {ar' : List (BitVec 32)}
    (hb : FactorHdrBounds h)
    (hal_arr : vs.arena.length = h.arena_cap.toNat)
    (har_len : ar'.length = h.arena_cap.toNat)
    (hw : FactorWitnessInv F0 F_cur h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmat : FactorBvaMatrixInv F_cur h vs step bump)
    (hpt : ∀ i < h.arena_cap.toNat, ar'[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar'[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) :
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs ar' h.arena_len.toNat) ∧
    FactorWitnessInv F0 F_cur h (vs.set .arena ar') ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    FactorBvaMatrixInv F_cur h (vs.set .arena ar') step bump := by
  have hal_le := hb.arena_len_le
  have ha := hw.arena
  have hgt_eq : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, ∀ i,
      r < i → i < arenaNextOff vs.arena h.arena_len.toNat r →
      ar'[i]? = vs.arena[i]? := by
    intro r hr i hgt hlt
    have hwf := ha.refs_wf r hr
    rcases hpt i (by omega) with heq | ⟨hi_ref, _⟩
    · exact heq
    · exfalso
      have := tryLit_arenaScanRefs_disjoint_range hr hi_ref hgt
      omega
  have hnxt : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have h2eq : ar'[r + 2]? = vs.arena[r + 2]? := hgt_eq r hr (r + 2) (by omega) (by omega)
    have ha0 : ar'[r]? = vs.arena[r]? ∨
        ar'[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x02000000#32) := by
      rcases hpt r (by omega) with heq | ⟨_, hset⟩
      · exact Or.inl heq
      · exact Or.inr hset
    have h1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
    have h2 : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      unfold arenaClauseSize at hwf; omega
    have hsz_eq : (ar'[r + 2]?.getD 0#32).toNat = (vs.arena[r + 2]?.getD 0#32).toNat := by
      rw [h2eq]
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, hsz_eq, h2]
    by_cases hshrk : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
    · rcases ha0 with heq | hset_r
      · simp [heq, hshrk]
      · simp only [hset_r, Option.getD_some, tryLit_bv32_clr_bvaq_shrk, hshrk]
        simp
    · have hnext_vs :
          arenaNextOff vs.arena h.arena_len.toNat r =
            arenaSkipShrk vs.arena h.arena_len.toNat
              (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
              (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff
        simp only [h1, ↓reduceIte, h2, hshrk, ne_eq, not_false_eq_true]
      have hcongr_shrk := arenaSkipShrk_congr (ar1 := vs.arena) (ar2 := ar')
        (alen := h.arena_len.toNat) (p := r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
        (fuel := h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat))
        fun i hi1 hi2 =>
          hgt_eq r hr i (by unfold arenaClauseSize at hwf; omega) (by rw [hnext_vs]; exact hi2)
      rcases ha0 with heq | hset_r
      · simp only [heq, hshrk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact hcongr_shrk
      · simp only [hset_r, Option.getD_some, tryLit_bv32_clr_bvaq_shrk, hshrk, ne_eq,
          not_false_eq_true, ↓reduceIte]
        exact hcongr_shrk
  have hrefs : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaScanRefs_congr hnxt
  have hsz : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    unfold arenaClauseSize
    rw [hgt_eq r hr (r + 2) (by omega) (by omega)]
  have hgarb : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    unfold arenaClauseGarb arenaHdr
    rcases hpt r (by omega) with heq | ⟨_, hset_r⟩
    · rw [heq]
    · rw [hset_r, Option.getD_some, tryLit_bv32_clr_bvaq_garb]
  have hlits : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    exact arenaClauseLits_eq_of_hold (by rw [hal_arr]; omega)
      (by rw [har_len, hsz r hr]; omega) (hsz r hr)
      fun j hj => hgt_eq r hr (r + 3 + j) (by omega) (by omega)
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr, hsz r hr]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      have hwf := ha.refs_wf r hr
      have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢
        rcases hpt r (by omega) with heq | ⟨_, hset_r⟩
        · rwa [heq] at hsh
        · rwa [hset_r, Option.getD_some, tryLit_bv32_clr_bvaq_shrk] at hsh
      obtain ⟨t, ht1, ht2, hts⟩ := ha.shrk_term r hr hsh0
      have hp_eq : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ t := by
        unfold arenaClauseSize at ht1; exact ht1
      have hsz_bd : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ h.arena_len.toNat := by
        unfold arenaClauseSize at hwf; omega
      have hnext_vs :
          arenaNextOff vs.arena h.arena_len.toNat r =
            arenaSkipShrk vs.arena h.arena_len.toNat
              (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
              (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff
        have h1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
        have h2 : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by omega
        have hsh0' : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh0
        simp only [h1, ↓reduceIte, h2, hsh0', ne_eq, not_false_eq_true]
      obtain ⟨t0, ht0_p, ht0_nxt, ht0_sent⟩ :=
        tryLit_arenaSkipShrk_exists_sentinel
          (hal_arr ▸ hal_le : h.arena_len.toNat ≤ vs.arena.length)
          (p := r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
          (fuel := h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat))
          hp_eq ht2 (by omega) hts
      have ht0_gt : r < t0 := by omega
      have ht0_lt_len : t0 < h.arena_len.toNat := by
        have := hwf.2.2.2.1; omega
      exact ⟨t0, by rw [hsz r hr]; unfold arenaClauseSize at hwf ⊢; omega,
        ht0_lt_len, by rw [hgt_eq r hr t0 ht0_gt (by rw [hnext_vs]; exact ht0_nxt)]; exact ht0_sent⟩
    · intro r hr hng l hl; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr]
      exact ha.entails r hr hng
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := by
    intro r hr hng; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr]
    exact hnd r hr hng
  have hsrch' : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := by
    intro r hr hng
    rw [hrefs] at hr
    have hwf := ha.refs_wf r hr
    have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      rcases hpt r (by omega) with heq | ⟨_, hset_r⟩
      · rwa [heq] at hng
      · rwa [hset_r, Option.getD_some, tryLit_bv32_clr_bvaq_garb] at hng
    have h0 := hw.srch_ok r hr hng0
    rw [hgt_eq r hr (r + 1) (by omega) (by omega), hgt_eq r hr (r + 2) (by omega) (by omega)]
    exact h0
  have hw' : FactorWitnessInv F0 F_cur h (vs.set .arena ar') :=
    { cur_level_zero := hw.cur_level_zero
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := ha'
      watches := factorWatchesInv_with_refs (fun r hr => hrefs ▸ hr) hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hsrch' }
  have hmat' : FactorBvaMatrixInv F_cur h (vs.set .arena ar') step bump :=
    factorBvaMatrixInv_mono hmat rfl (Nat.le_refl _) rfl
      (cnfOfClauses_entails_of_subset (fun _ hc => hc))
      (fun r hr => ⟨hrefs ▸ hr, hgarb r hr, hsz r hr, hlits r hr⟩)
  exact ⟨fun r hr => hrefs ▸ hr, hw', hnd', hmat'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
