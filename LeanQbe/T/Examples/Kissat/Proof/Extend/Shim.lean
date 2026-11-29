/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Legacy-to-FrameCalc Refinement Adapters for `Extend` (`Proof.Extend.Shim`)

Refines the legacy `FullSafetySlice` / `fullExtendSlice` contracts (`Proof.Extend.Spec`)
to the small-footprint `Spec.Extend` contracts using `LegacyBridge.legacy_open`,
`LegacyBridge.legacy_close`, and `LengthsOk.of_set`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Extend.Shim

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem toFullHdr_max_vars (c : FullCfg) (s : FullState) :
    (toFullHdr c s).max_vars.toNat = c.max_vars := by
  have h : c.max_vars < 2 ^ 64 := Nat.lt_trans c.hmaxv (by decide)
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_cur_vars (c : FullCfg) (s : FullState)
    (hcv : s.core.cur_vars ≤ c.max_vars) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have h : s.core.cur_vars < 2 ^ 64 := Nat.lt_of_le_of_lt hcv (Nat.lt_trans c.hmaxv (by decide))
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_extend_cap (c : FullCfg) (s : FullState) :
    (toFullHdr c s).extend_cap.toNat = c.extend_cap := by
  have h : c.extend_cap < 2 ^ 64 := Nat.lt_trans c.hext (by decide)
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_extend_len (c : FullCfg) (s : FullState)
    (hel : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have h : s.scratch.extend_len < 2 ^ 64 := Nat.lt_of_le_of_lt hel (Nat.lt_trans c.hext (by decide))
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_arena_cap (c : FullCfg) (s : FullState) :
    (toFullHdr c s).arena_cap.toNat = c.arena_cap := by
  have h : c.arena_cap < 2 ^ 64 := Nat.lt_trans c.harena (by decide)
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toFullHdr_arena_len (c : FullCfg) (s : FullState)
    (hal : s.core.arena_len ≤ c.arena_cap) :
    (toFullHdr c s).arena_len.toNat = s.core.arena_len := by
  have h : s.core.arena_len < 2 ^ 64 := Nat.lt_of_le_of_lt hal (Nat.lt_trans c.harena (by decide))
  simp [toFullHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public section

/-- Refinement from legacy `fullExtendPush2Spec` (with `tarjan_mark` preservation)
to `Spec.Extend.weakenBinarySpec`. -/
theorem weakenBinary_legacy_le :
    (SafetySlice.spec (as := [i64, i32, i32]) (rs := [.bool]) fullSafetySlice
      (fun c (h, _blk, _ot, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
      (fun c _ _ s s' =>
        s'.scratch.last_learned = s.scratch.last_learned ∧
        s'.scratch.extend_len ≤ c.extend_cap ∧
        s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
        s'.scratch.tarjan_mark = s.scratch.tarjan_mark)).Le
      weakenBinarySpec := by
  rintro ⟨hp, blkLit, other, ⟨⟩⟩ m Q X ⟨c, s, R, ⟨rfl, hel⟩, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice_mem, fullSafetySlice_safe] at hlen hm
  legacy_open [.vals, .lvl, .extend_stk] at hm
  have hmv : c.max_vars < 2 ^ 30 := Nat.lt_trans c.hmaxv (by decide)
  have hec : c.extend_cap < 2 ^ 30 := Nat.lt_trans c.hext (by decide)
  have hok : WeakenOk (toFullHdr c s) s.core.vals s.core.lvl s.scratch.extend_stk :=
    { vals_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.vals_len
      lvl_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.lvl_len
      ext_len := by rw [toFullHdr_extend_cap]; exact hlen.scratch_ok.extend_stk_len
      el_le := by rw [toFullHdr_extend_len c s hel, toFullHdr_extend_cap]; exact hel
      cv_le := by
        rw [toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le, toFullHdr_max_vars]
        exact hlen.core_ok.cur_vars_le
      mv_bound := by rw [toFullHdr_max_vars]; exact hmv
      ec_bound := by rw [toFullHdr_extend_cap]; exact hec }
  refine ⟨toFullHdr c s, s.core.vals, s.core.lvl, s.scratch.extend_stk,
    hole c s [.vals, .lvl, .extend_stk] ⋆ R, hok, ?_, ?_⟩
  · framecalc
  · intro ok el' ext' m' hext_len hel'_le _hpres hm'
    rw [toFullHdr_extend_cap] at hel'_le
    let s1 := s.withHdr ((toFullHdr c s).set_extend_len el')
    let s' := ArrayField.extend_stk.set s1 ext'
    have hcfg : (toFullHdr c s).CfgEq ((toFullHdr c s).set_extend_len el') :=
      FullHdr.CfgEq.set_extend_len _ el'
    have hs1 : s1 = HdrWordField.extend_len.set s el' :=
      withHdr_set .extend_len rfl c s el' (fun _ =>
        Nat.lt_of_le_of_lt hel (Nat.lt_trans c.hext (by decide)))
    have hhdr_eq : toFullHdr c s' = (toFullHdr c s).set_extend_len el' := by
      change toFullHdr c (ArrayField.extend_stk.set s1 ext') = _
      simp only [ArrayField.set, s1]
      exact toFullHdr_withHdr hcfg
    have hs' : s' = ArrayField.extend_stk.set (HdrWordField.extend_len.set s el') ext' :=
      hs1 ▸ rfl
    have hlen' : s'.LengthsOk c := by
      rw [hs']
      exact LengthsOk.of_set hlen (fun a => by cases a <;> first | rfl | exact hext_len)
    have hhole : hole c s' [.vals, .lvl, .extend_stk] =
        hole c s [.vals, .lvl, .extend_stk] := by
      calc hole c (ArrayField.extend_stk.set s1 ext') [.vals, .lvl, .extend_stk]
          = hole c s1 [.vals, .lvl, .extend_stk] :=
              hole_set (as := [.vals, .lvl, .extend_stk]) (a := .extend_stk) (by decide) ext'
        _ = hole c s [.vals, .lvl, .extend_stk] :=
              hole_withHdr c s ((toFullHdr c s).set_extend_len el') [.vals, .lvl, .extend_stk]
    have hcore : s'.core = s.core := by rw [hs']; rfl
    have hpost :
        s'.scratch.last_learned = s.scratch.last_learned ∧
        s'.scratch.extend_len ≤ c.extend_cap ∧
        s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
        s'.scratch.tarjan_mark = s.scratch.tarjan_mark := by
      rw [hs']
      refine ⟨rfl, ?_, rfl, rfl⟩
      simpa [ArrayField.set, HdrWordField.set] using hel'_le
    refine hQ (ok, ()) s' m' hcore hlen' hpost ?_
    dsimp only [fullSafetySlice_mem]
    rw [fullMem_open _ s' [.vals, .lvl, .extend_stk] (by decide) _]
    dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy]
    rw [hhdr_eq, hhole]
    have hvals_eq : s'.core.vals = s.core.vals := by rw [hs']; rfl
    have hlvl_eq : s'.core.lvl = s.core.lvl := by rw [hs']; rfl
    have hext_eq : s'.scratch.extend_stk = ext' := by
      simp [s', s1, ArrayField.set, HdrWordField.set, hs1]
    rw [hvals_eq, hlvl_eq, hext_eq]
    framecalc

/-- Refinement from legacy `fullExtendPushClSpec` (with `tarjan_mark` preservation)
to `Spec.Extend.weakenClauseSpec`. -/
theorem weakenClause_legacy_le :
    (SafetySlice.spec (as := [i64, i32, i32]) (rs := [.bool]) fullSafetySlice
      (fun c (h, _blk, _cref, ()) s => h = c.hdr ∧ s.scratch.extend_len ≤ c.extend_cap)
      (fun c _ _ s s' =>
        s'.scratch.last_learned = s.scratch.last_learned ∧
        s'.scratch.extend_len ≤ c.extend_cap ∧
        s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
        s'.scratch.tarjan_mark = s.scratch.tarjan_mark)).Le
      weakenClauseSpec := by
  rintro ⟨hp, blkLit, cref, ⟨⟩⟩ m Q X ⟨c, s, R, ⟨rfl, hel⟩, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice_mem, fullSafetySlice_safe] at hlen hm
  legacy_open [.vals, .lvl, .arena, .extend_stk] at hm
  have hmv : c.max_vars < 2 ^ 30 := Nat.lt_trans c.hmaxv (by decide)
  have hec : c.extend_cap < 2 ^ 30 := Nat.lt_trans c.hext (by decide)
  have hac : c.arena_cap < 2 ^ 30 := Nat.lt_trans c.harena (by decide)
  have hok : WeakenClauseOk (toFullHdr c s) s.core.vals s.core.lvl s.core.arena
      s.scratch.extend_stk :=
    { weaken :=
        { vals_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.vals_len
          lvl_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.lvl_len
          ext_len := by rw [toFullHdr_extend_cap]; exact hlen.scratch_ok.extend_stk_len
          el_le := by rw [toFullHdr_extend_len c s hel, toFullHdr_extend_cap]; exact hel
          cv_le := by
            rw [toFullHdr_cur_vars c s hlen.core_ok.cur_vars_le, toFullHdr_max_vars]
            exact hlen.core_ok.cur_vars_le
          mv_bound := by rw [toFullHdr_max_vars]; exact hmv
          ec_bound := by rw [toFullHdr_extend_cap]; exact hec }
      ar_len := by rw [toFullHdr_arena_cap]; exact hlen.core_ok.arena_len_arr
      al_le := by
        rw [toFullHdr_arena_len c s hlen.core_ok.arena_len_le, toFullHdr_arena_cap]
        exact hlen.core_ok.arena_len_le
      ac_bound := by rw [toFullHdr_arena_cap]; exact hac }
  refine ⟨toFullHdr c s, s.core.vals, s.core.lvl, s.core.arena, s.scratch.extend_stk,
    hole c s [.vals, .lvl, .arena, .extend_stk] ⋆ R, hok, ?_, ?_⟩
  · framecalc
  · intro ok el' ext' m' hext_len hel'_le _hpres hm'
    rw [toFullHdr_extend_cap] at hel'_le
    let s1 := s.withHdr ((toFullHdr c s).set_extend_len el')
    let s' := ArrayField.extend_stk.set s1 ext'
    have hcfg : (toFullHdr c s).CfgEq ((toFullHdr c s).set_extend_len el') :=
      FullHdr.CfgEq.set_extend_len _ el'
    have hs1 : s1 = HdrWordField.extend_len.set s el' :=
      withHdr_set .extend_len rfl c s el' (fun _ =>
        Nat.lt_of_le_of_lt hel (Nat.lt_trans c.hext (by decide)))
    have hhdr_eq : toFullHdr c s' = (toFullHdr c s).set_extend_len el' := by
      change toFullHdr c (ArrayField.extend_stk.set s1 ext') = _
      simp only [ArrayField.set, s1]
      exact toFullHdr_withHdr hcfg
    have hs' : s' = ArrayField.extend_stk.set (HdrWordField.extend_len.set s el') ext' :=
      hs1 ▸ rfl
    have hlen' : s'.LengthsOk c := by
      rw [hs']
      exact LengthsOk.of_set hlen (fun a => by cases a <;> first | rfl | exact hext_len)
    have hhole : hole c s' [.vals, .lvl, .arena, .extend_stk] =
        hole c s [.vals, .lvl, .arena, .extend_stk] := by
      calc hole c (ArrayField.extend_stk.set s1 ext') [.vals, .lvl, .arena, .extend_stk]
          = hole c s1 [.vals, .lvl, .arena, .extend_stk] :=
              hole_set (as := [.vals, .lvl, .arena, .extend_stk]) (a := .extend_stk)
                (by decide) ext'
        _ = hole c s [.vals, .lvl, .arena, .extend_stk] :=
              hole_withHdr c s ((toFullHdr c s).set_extend_len el')
                [.vals, .lvl, .arena, .extend_stk]
    have hcore : s'.core = s.core := by rw [hs']; rfl
    have hpost :
        s'.scratch.last_learned = s.scratch.last_learned ∧
        s'.scratch.extend_len ≤ c.extend_cap ∧
        s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
        s'.scratch.tarjan_mark = s.scratch.tarjan_mark := by
      rw [hs']
      refine ⟨rfl, ?_, rfl, rfl⟩
      simpa [ArrayField.set, HdrWordField.set] using hel'_le
    refine hQ (ok, ()) s' m' hcore hlen' hpost ?_
    dsimp only [fullSafetySlice_mem]
    rw [fullMem_open _ s' [.vals, .lvl, .arena, .extend_stk] (by decide) _]
    dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy]
    rw [hhdr_eq, hhole]
    have hvals_eq : s'.core.vals = s.core.vals := by rw [hs']; rfl
    have hlvl_eq : s'.core.lvl = s.core.lvl := by rw [hs']; rfl
    have harena_eq : s'.core.arena = s.core.arena := by rw [hs']; rfl
    have hext_eq : s'.scratch.extend_stk = ext' := by
      simp [s', s1, ArrayField.set, HdrWordField.set, hs1]
    rw [hvals_eq, hlvl_eq, harena_eq, hext_eq]
    framecalc

private theorem extendStackOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hel : s.scratch.extend_len ≤ c.extend_cap) :
    ExtendStackOk (toFullHdr c s) s.core.vals s.core.flags s.scratch.extend_stk :=
  { vals_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.vals_len
    fl_len := by rw [toFullHdr_max_vars]; exact hlen.core_ok.flags_len
    ext_len := by rw [toFullHdr_extend_cap]; exact hlen.scratch_ok.extend_stk_len
    el_le := by rw [toFullHdr_extend_len c s hel, toFullHdr_extend_cap]; exact hel
    mv_bound := by rw [toFullHdr_max_vars]; exact Nat.lt_trans c.hmaxv (by decide)
    ec_bound := by rw [toFullHdr_extend_cap]; exact Nat.lt_trans c.hext (by decide) }

/-- Refinement from legacy `Proof.Spec.fullExtendSpec` to `Spec.Extend.extendStackSpec`. -/
theorem extendStack_legacy_le :
    Proof.Spec.fullExtendSpec.Le extendStackSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, ⟨rfl, hel⟩, hlen, hm, hQ⟩
  dsimp only [fullExtendSlice_mem, fullExtendSlice_safe] at hlen hm
  legacy_open [.vals, .flags, .extend_stk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.scratch.extend_stk,
    hole c s [.vals, .flags, .extend_stk] ⋆ R, extendStackOk_of_legacy hlen hel, ?_, ?_⟩
  · framecalc
  · intro vals' m' hvl hm'
    let s' := ArrayField.vals.set s vals'
    have hlen' : s'.LengthsOk c :=
      LengthsOk.of_set hlen (fun a => by cases a <;> first | rfl | exact hvl)
    have hpres : PreservesCoreSlice (fullExtendSlice c).coreProj s s' := rfl
    refine hQ () s' m' hpres hlen' trivial ?_
    dsimp only [fullExtendSlice_mem]
    legacy_close [.vals, .flags, .extend_stk] (s' := s') at hm'

/-- Refinement from legacy `Proof.Spec.fullExtendSpec` to `Spec.Extend.unpermuteModelSpec`. -/
theorem unpermuteModel_legacy_le :
    Proof.Spec.fullExtendSpec.Le unpermuteModelSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, ⟨rfl, hel⟩, hlen, hm, hQ⟩
  dsimp only [fullExtendSlice_mem, fullExtendSlice_safe] at hlen hm
  legacy_open [.vals, .extend_stk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.extend_stk,
    hole c s [.vals, .extend_stk] ⋆ R, (extendStackOk_of_legacy hlen hel).toUnpermuteOk, ?_, ?_⟩
  · framecalc
  · intro vals' m' hvl hm'
    let s' := ArrayField.vals.set s vals'
    have hlen' : s'.LengthsOk c :=
      LengthsOk.of_set hlen (fun a => by cases a <;> first | rfl | exact hvl)
    have hpres : PreservesCoreSlice (fullExtendSlice c).coreProj s s' := rfl
    refine hQ () s' m' hpres hlen' trivial ?_
    dsimp only [fullExtendSlice_mem]
    legacy_close [.vals, .extend_stk] (s' := s') at hm'

/-- Refinement from legacy `Proof.Spec.fullExtendSpec` to `Spec.Extend.extendSpec`. -/
theorem extend_legacy_le :
    Proof.Spec.fullExtendSpec.Le extendSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, ⟨rfl, hel⟩, hlen, hm, hQ⟩
  dsimp only [fullExtendSlice_mem, fullExtendSlice_safe] at hlen hm
  legacy_open [.vals, .flags, .extend_stk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.scratch.extend_stk,
    hole c s [.vals, .flags, .extend_stk] ⋆ R, extendStackOk_of_legacy hlen hel, ?_, ?_⟩
  · framecalc
  · intro vals' m' hvl hm'
    let s' := ArrayField.vals.set s vals'
    have hlen' : s'.LengthsOk c :=
      LengthsOk.of_set hlen (fun a => by cases a <;> first | rfl | exact hvl)
    have hpres : PreservesCoreSlice (fullExtendSlice c).coreProj s s' := rfl
    refine hQ () s' m' hpres hlen' trivial ?_
    dsimp only [fullExtendSlice_mem]
    legacy_close [.vals, .flags, .extend_stk] (s' := s') at hm'

end

end LeanQbe.T.Examples.Kissat.Proof.Extend.Shim
