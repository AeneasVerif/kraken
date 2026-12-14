/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.ValidMap2DCert
public import LeanQbe.T.Examples.BRep.Query.Spec.ValidMap2DCert
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs, `ModuleOk`, `QbeUnit`, & Coverage Bridge for `#validMap2D` Verifier
  (`BRep/Query/Proofs/ValidMap2DCertWp.lean`)

`Γ`-parametric FrameCalc V2.8 (`<= std3`, `0` `sorry`, `[M4]`-clean, `#assert_std3` on every
public theorem) proofs for all `3` pure-GPR dual-arch `#validMap2D` certificate verifiers in
`BRep/Query/Src/ValidMap2DCert.lean`:
1. `bq_check_vm2d_cell_bounds_wp`: single 2D cell strict bounds, interior sample, status bit,
   and barrier non-vanishing soundness (`↔ Vm2dCellOk`).
2. `bq_check_vm2d_fiber_partition_wp`: contiguous ascending `u`-slab partition soundness
   (`→ Vm2dFiberPartitionOk`).
3. `bq_check_vm2d_cover_all_wp`: full 2D cylindrical cell-cover soundness (`→ Vm2dCoverAllOk`).
4. `validMap2DCertSegCert`, `validMap2DCertMod_checkAcyclic`, `validMap2DCert_allFns_wf`,
   `validMap2DCertSpecs_sigs`, `validMap2DCertMod_ok : ModuleOk`, and
   `validMap2DCertUnit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `byteSem`).
5. `vm2d_cover_all_covers_domain`: pure semantic bridge theorem lifting
   `Vm2dFiberPartitionOk` + `Vm2dCoverAllOk` to complete 2D domain coverage over
   `[domULo, domUHi) × [domVLo, domVHi)`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Query.Src.ValidMap2DCert
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec, & Array-Split Helpers -/

private theorem bv32_zext64_toNat_vm (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_zext64_eq_iff_vm {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_vm a ha, bv32_zext64_toNat_vm b hb] at h1
    exact h1
  · intro h; subst h; rfl

private theorem bv32_zext64_eq_bv64_iff_vm {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = x ↔ a = x.toNat := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_vm a ha] at h1
    exact h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_vm a ha, h]

private theorem wp_load32_vm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem vm2dCellAt_loads {p : BitVec 64} {c : Vm2dCellModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Vm2dCellAt p c ⋆ R) m) :
    c.uLo < 2 ^ 32 ∧ c.uHi < 2 ^ 32 ∧ c.vLo < 2 ^ 32 ∧ c.vHi < 2 ^ 32 ∧
    c.uSample < 2 ^ 32 ∧ c.vSample < 2 ^ 32 ∧ c.fiberIdx < 2 ^ 32 ∧
    c.status < 2 ^ 32 ∧ c.sampleValid < 2 ^ 32 ∧ c.barriersNonzero < 2 ^ 32 ∧
    loadVal m i32 p = some (BitVec.ofNat 32 c.uLo) ∧
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.uHi) ∧
    loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.vLo) ∧
    loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.vHi) ∧
    loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 c.uSample) ∧
    loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 c.vSample) ∧
    loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 c.fiberIdx) ∧
    loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.status) ∧
    loadVal m i32 (p + 32#64) = some (BitVec.ofNat 32 c.sampleValid) ∧
    loadVal m i32 (p + 36#64) = some (BitVec.ofNat 32 c.barriersNonzero) := by
  rcases sep_iff.mp hm with ⟨mC, mR, hd, hu, hC, hmR⟩
  rcases hC with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hArr⟩
  have harr : (array (t := i32) p
      [ BitVec.ofNat 32 c.uLo, BitVec.ofNat 32 c.uHi
      , BitVec.ofNat 32 c.vLo, BitVec.ofNat 32 c.vHi
      , BitVec.ofNat 32 c.uSample, BitVec.ofNat 32 c.vSample
      , BitVec.ofNat 32 c.fiberIdx, BitVec.ofNat 32 c.status
      , BitVec.ofNat 32 c.sampleValid, BitVec.ofNat 32 c.barriersNonzero
      , c.pad0, c.pad1 ] ⋆ R) m :=
    sep_iff.mpr ⟨mC, mR, hd, hu, hArr, hmR⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 6) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 7) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 8) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 9) (by decide) (by simp) harr

private theorem vm2dFiberArrayAt_split {p : BitVec 64} :
    ∀ (fs : List Vm2dFiberModel) (i : Nat) (hi : i < fs.length),
      Vm2dFiberArrayAt p fs =
        (Vm2dFiberAt (p + BitVec.ofNat 64 (32 * i)) (fs[i]'hi) ⋆
         (Vm2dFiberArrayAt p (fs.take i) ⋆
          Vm2dFiberArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (fs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | f :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, Vm2dFiberArrayAt]
      change (Vm2dFiberAt p f ⋆ Vm2dFiberArrayAt (p + 32#64) rest) m =
        (Vm2dFiberAt p f ⋆ (emp ⋆ Vm2dFiberArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | f :: rest, i + 1, hi => by
      have ih := vm2dFiberArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (Vm2dFiberAt p f ⋆ Vm2dFiberArrayAt (p + 32#64) rest) m =
        (Vm2dFiberAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((Vm2dFiberAt p f ⋆ Vm2dFiberArrayAt (p + 32#64) (rest.take i)) ⋆
          Vm2dFiberArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem vm2dFiberArrayAt_loads {p : BitVec 64} {fs : List Vm2dFiberModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vm2dFiberArrayAt p fs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < fs.length) :
    let f := fs[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    f.uLo < 2 ^ 32 ∧ f.uHi < 2 ^ 32 ∧ f.uSample < 2 ^ 32 ∧ f.projNonzero < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 f.uLo) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 f.uHi) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 f.uSample) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 f.projNonzero) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := vm2dFiberArrayAt_split (p := p) fs k.toNat hk
  have hm1 : (Vm2dFiberAt q (fs[k.toNat]'hk) ⋆
      (Vm2dFiberArrayAt p (fs.take k.toNat) ⋆
       Vm2dFiberArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (fs.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mF, mR, hd, hu, hF, hmR⟩
  rcases hF with ⟨h1, h2, h3, h4, hArr⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (fs[k.toNat]'hk).uLo, BitVec.ofNat 32 (fs[k.toNat]'hk).uHi
      , BitVec.ofNat 32 (fs[k.toNat]'hk).uSample, BitVec.ofNat 32 (fs[k.toNat]'hk).projNonzero
      , (fs[k.toNat]'hk).pad0, (fs[k.toNat]'hk).pad1
      , (fs[k.toNat]'hk).pad2, (fs[k.toNat]'hk).pad3 ] ⋆
      (Vm2dFiberArrayAt p (fs.take k.toNat) ⋆
       Vm2dFiberArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (fs.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mF, mR, hd, hu, hArr, hmR⟩
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr

private theorem vm2dCellArrayAt_split {p : BitVec 64} :
    ∀ (cs : List Vm2dCellModel) (i : Nat) (hi : i < cs.length),
      Vm2dCellArrayAt p cs =
        (Vm2dCellAt (p + BitVec.ofNat 64 (48 * i)) (cs[i]'hi) ⋆
         (Vm2dCellArrayAt p (cs.take i) ⋆
          Vm2dCellArrayAt (p + BitVec.ofNat 64 (48 * (i + 1))) (cs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | c :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, Vm2dCellArrayAt]
      change (Vm2dCellAt p c ⋆ Vm2dCellArrayAt (p + 48#64) rest) m =
        (Vm2dCellAt p c ⋆ (emp ⋆ Vm2dCellArrayAt (p + 48#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | c :: rest, i + 1, hi => by
      have ih := vm2dCellArrayAt_split (p := p + 48#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 48#64 + BitVec.ofNat 64 (48 * i) = p + BitVec.ofNat 64 (48 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 48#64 + BitVec.ofNat 64 (48 * (i + 1)) =
          p + BitVec.ofNat 64 (48 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (Vm2dCellAt p c ⋆ Vm2dCellArrayAt (p + 48#64) rest) m =
        (Vm2dCellAt (p + BitVec.ofNat 64 (48 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((Vm2dCellAt p c ⋆ Vm2dCellArrayAt (p + 48#64) (rest.take i)) ⋆
          Vm2dCellArrayAt (p + BitVec.ofNat 64 (48 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem vm2dCellArrayAt_focus {p : BitVec 64} {cs : List Vm2dCellModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vm2dCellArrayAt p cs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < cs.length) :
    ∃ R' : Mem 64 → Prop, (Vm2dCellAt (p + k * (48 : BitVec 64)) (cs[k.toNat]'hk) ⋆ R') m := by
  have hptr : p + k * (48 : BitVec 64) = p + BitVec.ofNat 64 (48 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  have hsp := vm2dCellArrayAt_split (p := p) cs k.toNat hk
  refine ⟨Vm2dCellArrayAt p (cs.take k.toNat) ⋆
    Vm2dCellArrayAt (p + BitVec.ofNat 64 (48 * (k.toNat + 1))) (cs.drop (k.toNat + 1)) ⋆ R, ?_⟩
  rw [hsp] at hm; fperm hm

/-! ## 2. Function 1: `bq_check_vm2d_cell_bounds_wp` -/

/-- Exact FrameCalc V2.8 WP soundness for `bq_check_vm2d_cell_bounds` (`rc = 1 ↔ Vm2dCellOk c`). -/
public theorem bq_check_vm2d_cell_bounds_wp (Γ : Env) :
    ∀ xs m Q X, bqCheckVm2dCellBoundsSpec xs m Q X →
      Func.wp Γ bq_check_vm2d_cell_bounds.body xs m Q X := by
  dsimp [bq_check_vm2d_cell_bounds]
  rintro ⟨cellPtr, ⟨⟩⟩ m Q X ⟨c, R, hm, hQ⟩
  obtain ⟨huLo32, huHi32, hvLo32, hvHi32, huS32, hvS32, _, hSt32, hSv32, hBnz32,
    hLdULo, hLdUHi, hLdVLo, hLdVHi, hLdUS, hLdVS, _, hLdSt, hLdSv, hLdBnz⟩ := vm2dCellAt_loads hm
  unfold Func.wp bq_check_vm2d_cell_bounds_body
  apply wp_load32_vm hLdULo; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdUHi; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdVLo; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdVHi; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdUS; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdVS; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdSt; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdSv; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_vm hLdBnz
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h1nat : (1 : BitVec 64).toNat = 1 := rfl
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk => by unfold Vm2dCellOk at hOk; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 c.sampleValid) ≠
            BitVec.zeroExtend 64 (BitVec.ofNat 32 c.status) := by assumption
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk =>
          False.elim (h ((bv32_zext64_eq_iff_vm hSv32 hSt32).mpr hOk.2.2.2.2.2.2.2.1))⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 c.barriersNonzero) ≠ 1#64 := by assumption
        exact ⟨fun h0 => absurd h0 (by decide), fun hOk =>
          False.elim (h ((bv32_zext64_eq_bv64_iff_vm hBnz32 1#64).mpr hOk.2.2.2.2.2.2.2.2))⟩
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h1nat : (1 : BitVec 64).toNat = 1 := rfl
        have h8 : BitVec.zeroExtend 64 (BitVec.ofNat 32 c.sampleValid) =
            BitVec.zeroExtend 64 (BitVec.ofNat 32 c.status) := by assumption
        have h9 : BitVec.zeroExtend 64 (BitVec.ofNat 32 c.barriersNonzero) = 1#64 := by assumption
        have h8' := (bv32_zext64_eq_iff_vm hSv32 hSt32).mp h8
        have h9' := (bv32_zext64_eq_bv64_iff_vm hBnz32 1#64).mp h9
        exact ⟨fun _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, h8', h9'⟩, fun _ => rfl⟩

#assert_std3 bq_check_vm2d_cell_bounds_wp

/-! ## 3. Function 2: `bq_check_vm2d_fiber_partition_wp` -/

/-- Exact FrameCalc V2.8 WP soundness for `bq_check_vm2d_fiber_partition`. -/
public theorem bq_check_vm2d_fiber_partition_wp (Γ : Env) :
    ∀ xs m Q X, bqCheckVm2dFiberPartitionSpec xs m Q X →
      Func.wp Γ bq_check_vm2d_fiber_partition.body xs m Q X := by
  dsimp [bq_check_vm2d_fiber_partition]
  rintro ⟨fibersPtr, nFibers, domULo, domUHi, ⟨⟩⟩ m Q X ⟨fibers, R, hLen, hLen56, hm, hQ⟩
  unfold Func.wp bq_check_vm2d_fiber_partition_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hPos : 0 < fibers.length := by
        have hne : nFibers ≠ 0#64 := by assumption
        have : nFibers.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hDomLt : domULo.toNat < domUHi.toNat := by omega
      floop_inv
        (inv := fun (curU, i, ()) ml =>
          ml = m ∧ i.toNat ≤ fibers.length ∧
          (i.toNat = 0 → curU = domULo) ∧
          (∀ (_hpos : 0 < i.toNat) (hp : i.toNat - 1 < fibers.length),
            (fibers[0]'hPos).uLo = domULo.toNat ∧
            curU.toNat = (fibers[i.toNat - 1]'hp).uHi) ∧
          (∀ (j : Nat) (hj : j < i.toNat) (hjL : j < fibers.length),
            let f := fibers[j]'hjL
            f.uLo < f.uHi ∧ f.uLo < f.uSample ∧ f.uSample < f.uHi ∧ f.projNonzero = 1) ∧
          (∀ (j : Nat) (hj0 : j < i.toNat) (hj1 : j + 1 < i.toNat)
            (hj0L : j < fibers.length) (hj1L : j + 1 < fibers.length),
            (fibers[j]'hj0L).uHi = (fibers[j + 1]'hj1L).uLo))
        (μ := fun (_, i, ()) => fibers.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun _ => rfl, fun h _ => by change 0 < 0 at h; omega,
          fun j hj _ => by change j < 0 at hj; omega,
          fun j hj _ _ _ => by change j < 0 at hj; omega⟩
      · rename_i ih hiLe hZero hPosInv hElemInv hAdjInv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < fibers.length := by
                have hlt : i.toNat < nFibers.toNat := by assumption
                omega
              obtain ⟨hLo32, hHi32, hS32, hPnz32, hLdLo, hLdHi, hLdS, hLdPnz⟩ :=
                vm2dFiberArrayAt_loads hm i hiLt
              let f := fibers[i.toNat]'hiLt
              apply wp_load32_vm hLdLo; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_vm hLdHi; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_vm hLdS; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_vm hLdPnz
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                · ftactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      change (i + 1#64).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi1]; omega
                · ftactic =>
                    have hLoEq : f.uLo = curU.toNat :=
                      (bv32_zext64_eq_bv64_iff_vm hLo32 curU).mp (by assumption)
                    have hLoLtHi : f.uLo < f.uHi := by dsimp only [f]; omega
                    have hLoLtS : f.uLo < f.uSample := by dsimp only [f]; omega
                    have hSLtHi : f.uSample < f.uHi := by dsimp only [f]; omega
                    have hPnz1 : f.projNonzero = 1 :=
                      (bv32_zext64_eq_bv64_iff_vm hPnz32 1#64).mp (by assumption)
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      change (i + 1#64).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨rfl, by rw [hi1]; omega, fun h0 => by rw [hi1] at h0; omega,
                      fun _ _ => ?_, fun j hj hjL => ?_, fun j hj0 hj1 hj0L hj1L => ?_⟩
                    · constructor
                      · by_cases hi0 : i.toNat = 0
                        · have hcur := hZero hi0
                          rw [hcur] at hLoEq
                          simpa [f, hi0] using hLoEq
                        · exact (hPosInv (by omega) (by omega)).1
                      · rw [bv32_zext64_toNat_vm _ hHi32]
                        have heqIdx : (i + 1).toNat - 1 = i.toNat := by rw [hi1]; omega
                        simp only [heqIdx]
                    · rw [hi1] at hj
                      by_cases hjEq : j = i.toNat
                      · subst hjEq; exact ⟨hLoLtHi, hLoLtS, hSLtHi, hPnz1⟩
                      · exact hElemInv j (by omega) hjL
                    · rw [hi1] at hj0 hj1
                      by_cases hj1Eq : j + 1 = i.toNat
                      · have hiPos : 0 < i.toNat := by omega
                        have hprev := (hPosInv hiPos (by omega)).2
                        have hjEq : j = i.toNat - 1 := by omega
                        have hstep : (fibers[j]'hj0L).uHi = curU.toNat := by
                          rw [hprev]; simp only [hjEq]
                        have hstep2 : (fibers[j + 1]'hj1L).uLo = curU.toNat := by
                          simpa [f, hj1Eq] using hLoEq
                        rw [hstep, hstep2]
                      · exact hAdjInv j (by omega) (by omega) hj0L hj1L
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = fibers.length := by
                have hge : ¬ i.toNat < nFibers.toNat := by assumption
                omega
              have hEnd : curU = domUHi := by assumption
              obtain ⟨hFirst, hLast⟩ := hPosInv (by omega) (by omega)
              refine ⟨hPos, hDomLt, fun _ => hFirst, fun _ => ?_,
                fun j hj => hElemInv j (by omega) hj,
                fun j hj0 hj1 => hAdjInv j (by omega) (by omega) hj0 hj1⟩
              rw [← hEnd, hLast]
              simp only [hiEq]

#assert_std3 bq_check_vm2d_fiber_partition_wp

/-! ## 4. Function 3: `bq_check_vm2d_cover_all_wp` -/

/-- Exact FrameCalc V2.8 WP soundness for `bq_check_vm2d_cover_all`. -/
public theorem bq_check_vm2d_cover_all_wp (Γ : Env)
    (hCell : Γ.Has "bq_check_vm2d_cell_bounds" bqCheckVm2dCellBoundsSpec) :
    ∀ xs m Q X, bqCheckVm2dCoverAllSpec xs m Q X →
      Func.wp Γ bq_check_vm2d_cover_all.body xs m Q X := by
  dsimp [bq_check_vm2d_cover_all]
  rintro ⟨fibersPtr, nFibers, cellsPtr, nCells, domVLo, domVHi, ⟨⟩⟩ m Q X
    ⟨fibers, cells, R, hFLen, hFLen56, hCLen, hCLen56, hm, hQ⟩
  have hmFib : (Vm2dFiberArrayAt fibersPtr fibers ⋆ (Vm2dCellArrayAt cellsPtr cells ⋆ R)) m := by
    fperm hm
  have hmCel : (Vm2dCellArrayAt cellsPtr cells ⋆ (Vm2dFiberArrayAt fibersPtr fibers ⋆ R)) m := by
    fperm hm
  unfold Func.wp bq_check_vm2d_cover_all_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hFPos : 0 < fibers.length := by
        have hne : nFibers ≠ 0#64 := by assumption
        have : nFibers.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hCPos : 0 < cells.length := by
        have hne : nCells ≠ 0#64 := by assumption
        have : nCells.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hVDomLt : domVLo.toNat < domVHi.toNat := by omega
      floop_inv
        (inv := fun (curF, curV, i, ()) ml =>
          ml = m ∧ i.toNat ≤ cells.length ∧ curF.toNat < fibers.length ∧
          (i.toNat = 0 → curF = 0#64 ∧ curV = domVLo) ∧
          (∀ (_hpos : 0 < i.toNat) (hp : i.toNat - 1 < cells.length),
            (cells[0]'hCPos).fiberIdx = 0 ∧ (cells[0]'hCPos).vLo = domVLo.toNat ∧
            curF.toNat = (cells[i.toNat - 1]'hp).fiberIdx ∧
            curV.toNat = (cells[i.toNat - 1]'hp).vHi) ∧
          (∀ (j : Nat) (hj : j < i.toNat) (hjL : j < cells.length),
            let c := cells[j]'hjL
            Vm2dCellOk c ∧
            ∃ hf : c.fiberIdx < fibers.length,
              c.uLo = (fibers[c.fiberIdx]'hf).uLo ∧ c.uHi = (fibers[c.fiberIdx]'hf).uHi) ∧
          (∀ (j : Nat) (hj0 : j < i.toNat) (hj1 : j + 1 < i.toNat)
            (hj0L : j < cells.length) (hj1L : j + 1 < cells.length),
            let c0 := cells[j]'hj0L
            let c1 := cells[j + 1]'hj1L
            (c1.fiberIdx = c0.fiberIdx ∧ c1.vLo = c0.vHi) ∨
            (c1.fiberIdx = c0.fiberIdx + 1 ∧ c0.vHi = domVHi.toNat ∧ c1.vLo = domVLo.toNat)))
        (μ := fun (_, _, i, ()) => cells.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, by change 0 < fibers.length; exact hFPos,
          fun _ => ⟨rfl, rfl⟩,
          fun h _ => by change 0 < 0 at h; omega,
          fun j hj _ => by change j < 0 at hj; omega,
          fun j hj _ _ _ => by change j < 0 at hj; omega⟩
      · rename_i ih hiLe hCurFLt hZero hPosInv hElemInv hAdjInv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < cells.length := by
                have hlt : i.toNat < nCells.toNat := by assumption
                omega
              let c := cells[i.toNat]'hiLt
              obtain ⟨Rcell, hCellMem⟩ := vm2dCellArrayAt_focus hmCel i hiLt
              have hCellLds := vm2dCellAt_loads hCellMem
              rcases hCellLds with ⟨hCuLo32, hCuHi32, hCvLo32, hCvHi32, _, _, hFidx32, _, _, _,
                hLdCuLo, hLdCuHi, hLdCvLo, hLdCvHi, _, _, hLdFidx, _, _, _⟩
              apply wp_call_of_spec; apply hCell; dsimp only [vals, Arg.val]
              refine ⟨c, Rcell, hCellMem, ?_⟩
              intro rc hrc hiff
              rcases hrc with rfl | rfl
              · have hcOk : Vm2dCellOk c := hiff.mp rfl
                sym => fsteps_nogrp; ftactic =>
                apply wp_load32_vm hLdFidx
                apply wp_join_group (ts := [i64, i64])
                  (P := fun (curF', curV', ()) ml' =>
                    ml' = m ∧ curF'.toNat < fibers.length ∧
                    curF'.toNat = c.fiberIdx ∧
                    (i.toNat = 0 → c.fiberIdx = 0 ∧ curV' = domVLo) ∧
                    (0 < i.toNat →
                      let prev := cells[i.toNat - 1]'(by omega)
                      (c.fiberIdx = prev.fiberIdx ∧ curV'.toNat = prev.vHi) ∨
                      (c.fiberIdx = prev.fiberIdx + 1 ∧ prev.vHi = domVHi.toNat ∧
                        curV' = domVLo)))
                · rintro _J0 ⟨curF', curV', ⟨⟩⟩ ml' ⟨hml', hCF'Lt, hCF'Eq, hJ0, hJPos⟩
                  subst hml'
                  apply wp_load32_vm hLdCuLo; sym => fsteps_nogrp; ftactic =>
                  apply wp_load32_vm hLdCuHi; sym => fsteps_nogrp; ftactic =>
                  obtain ⟨hFuLo32, hFuHi32, _, _, hLdFuLo, hLdFuHi, _, _⟩ :=
                    vm2dFiberArrayAt_loads hmFib curF' hCF'Lt
                  apply wp_load32_vm hLdFuLo; sym => fsteps_nogrp; ftactic =>
                  apply wp_load32_vm hLdFuHi
                  sym =>
                    fsteps_nogrp
                    all_goals try (ftactic =>
                      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                    ftactic =>
                  apply wp_load32_vm hLdCvLo; sym => fsteps_nogrp; ftactic =>
                  apply wp_load32_vm hLdCvHi
                  sym =>
                    fsteps_nogrp
                    all_goals try (ftactic =>
                      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                    · ftactic =>
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by
                          change (i + 1#64).toNat = i.toNat + 1
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hi1]; omega
                    · ftactic =>
                        have hCuEq : c.uLo = (fibers[curF'.toNat]'hCF'Lt).uLo :=
                          (bv32_zext64_eq_iff_vm hCuLo32 hFuLo32).mp (by assumption)
                        have hCuHiEq : c.uHi = (fibers[curF'.toNat]'hCF'Lt).uHi :=
                          (bv32_zext64_eq_iff_vm hCuHi32 hFuHi32).mp (by assumption)
                        have hCvLoEq : c.vLo = curV'.toNat :=
                          (bv32_zext64_eq_bv64_iff_vm hCvLo32 curV').mp (by assumption)
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by
                          change (i + 1#64).toNat = i.toNat + 1
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        refine ⟨rfl, by rw [hi1]; omega, hCF'Lt,
                          fun h0 => by rw [hi1] at h0; omega,
                          fun _ _ => ?_, fun j hj hjL => ?_, fun j hj0 hj1 hj0L hj1L => ?_⟩
                        · refine ⟨?_, ?_, ?_, ?_⟩
                          · by_cases hi0 : i.toNat = 0
                            · simpa [c, hi0] using (hJ0 hi0).1
                            · exact (hPosInv (by omega) (by omega)).1
                          · by_cases hi0 : i.toNat = 0
                            · have hv0 := (hJ0 hi0).2
                              rw [hv0] at hCvLoEq
                              simpa [c, hi0] using hCvLoEq
                            · exact (hPosInv (by omega) (by omega)).2.1
                          · have heqIdx : (i + 1).toNat - 1 = i.toNat := by rw [hi1]; omega
                            simp only [heqIdx]; exact hCF'Eq
                          · rw [bv32_zext64_toNat_vm _ hCvHi32]
                            have heqIdx : (i + 1).toNat - 1 = i.toNat := by rw [hi1]; omega
                            simp only [heqIdx]
                        · rw [hi1] at hj
                          by_cases hjEq : j = i.toNat
                          · subst hjEq
                            refine ⟨hcOk, by rw [← hCF'Eq]; exact hCF'Lt, ?_, ?_⟩
                            · simpa [hCF'Eq] using hCuEq
                            · simpa [hCF'Eq] using hCuHiEq
                          · exact hElemInv j (by omega) hjL
                        · rw [hi1] at hj0 hj1
                          by_cases hj1Eq : j + 1 = i.toNat
                          · have hiPos : 0 < i.toNat := by omega
                            have hjEq : j = i.toNat - 1 := by omega
                            rcases hJPos hiPos with ⟨hfEq, hvEq⟩ | ⟨hfNext, hvHi, hvLo⟩
                            · left
                              refine ⟨?_, ?_⟩
                              · simp only [hj1Eq]; simp only [hjEq]; exact hfEq
                              · rw [hvEq] at hCvLoEq
                                simp only [hj1Eq]; simp only [hjEq]; exact hCvLoEq
                            · right
                              refine ⟨?_, ?_, ?_⟩
                              · simp only [hj1Eq]; simp only [hjEq]; exact hfNext
                              · simp only [hjEq]; exact hvHi
                              · rw [hvLo] at hCvLoEq
                                simp only [hj1Eq]; exact hCvLoEq
                          · exact hAdjInv j (by omega) (by omega) hj0L hj1L
                · intro J0 hJ0
                  sym =>
                    fsteps_nogrp
                    all_goals try (ftactic =>
                      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                    · ftactic =>
                        have h1nat : (1 : BitVec 64).toNat = 1 := rfl
                        have hCurVHi : curV = domVHi := by assumption
                        have hNextF : BitVec.zeroExtend 64 (BitVec.ofNat 32 c.fiberIdx) =
                            curF + 1#64 := by assumption
                        have hNextToNat : (curF + 1).toNat = curF.toNat + 1 := by
                          change (curF + 1#64).toNat = curF.toNat + 1
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hNextLt : curF.toNat + 1 < fibers.length := by omega
                        have hFidxEq : c.fiberIdx = curF.toNat + 1 := by
                          have h1 := (bv32_zext64_eq_bv64_iff_vm hFidx32 (curF + 1)).mp hNextF
                          rwa [hNextToNat] at h1
                        refine ⟨rfl, by rw [hNextToNat]; exact hNextLt,
                          by rw [hNextToNat]; exact hFidxEq.symm, fun hi0 => ?_, fun hiPos => ?_⟩
                        · have h0 := (hZero hi0).2
                          rw [h0] at hCurVHi
                          have := congrArg BitVec.toNat hCurVHi
                          omega
                        · right
                          obtain ⟨_, _, hPrevF, hPrevV⟩ := hPosInv hiPos (by omega)
                          have hPrevVHi : (cells[i.toNat - 1]'(by omega)).vHi = domVHi.toNat := by
                            rw [← hPrevV, hCurVHi]
                          exact ⟨by omega, hPrevVHi, rfl⟩
                    · ftactic =>
                        have hFidxEq : c.fiberIdx = curF.toNat :=
                          (bv32_zext64_eq_bv64_iff_vm hFidx32 curF).mp (by assumption)
                        refine ⟨rfl, hCurFLt, hFidxEq.symm, fun hi0 => ?_, fun hiPos => ?_⟩
                        · obtain ⟨hf0, hv0⟩ := hZero hi0
                          rw [hf0] at hFidxEq
                          exact ⟨hFidxEq, hv0⟩
                        · left
                          obtain ⟨_, _, hPrevF, hPrevV⟩ := hPosInv hiPos (by omega)
                          exact ⟨by omega, hPrevV⟩
              · sym =>
                  fsteps_nogrp
                  all_goals try (ftactic =>
                    first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = cells.length := by
                have hge : ¬ i.toNat < nCells.toNat := by assumption
                omega
              have hLastF : curF + 1#64 = nFibers := by assumption
              have hLastV : curV = domVHi := by assumption
              have hLastFNat : curF.toNat + 1 = fibers.length := by
                have h1 := congrArg BitVec.toNat hLastF
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega), ← hFLen] at h1
                exact h1
              obtain ⟨hC0F, hC0V, hLastCF, hLastCV⟩ := hPosInv (by omega) (by omega)
              refine ⟨hFPos, hCPos, hVDomLt, fun c hc => ?_, fun c hc => ?_,
                fun _ => ⟨hC0F, hC0V⟩, fun _ => ?_,
                fun j hj0 hj1 => hAdjInv j (by omega) (by omega) hj0 hj1⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
                exact (hElemInv j (by omega) hj).1
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
                exact (hElemInv j (by omega) hj).2
              · constructor
                · have : (cells[cells.length - 1]'(by omega)).fiberIdx = curF.toNat := by
                    rw [hLastCF]; simp only [hiEq]
                  omega
                · have : (cells[cells.length - 1]'(by omega)).vHi = curV.toNat := by
                    rw [hLastCV]; simp only [hiEq]
                  rw [this, hLastV]

#assert_std3 bq_check_vm2d_cover_all_wp

/-! ## 5. Closed Whole-Module `SegCert`, `ModuleOk`, & Dual-Arch `QbeUnit` -/

/-- Closed `SegCert` for all `3` pure-GPR `#validMap2D` certificate verifiers. -/
public theorem validMap2DCertSegCert :
    SegCert [] validMap2DCert_fns validMap2DCertSpecs := by
  intro Γ _ hOwn
  have hCell : Γ.Has "bq_check_vm2d_cell_bounds" bqCheckVm2dCellBoundsSpec :=
    hOwn.has (e := ⟨"bq_check_vm2d_cell_bounds", [i64], [i64],
      bqCheckVm2dCellBoundsSpec, false⟩)
      (by simp [validMap2DCertSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, bq_check_vm2d_cell_bounds_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_check_vm2d_fiber_partition_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, bq_check_vm2d_cover_all_wp Γ hCell⟩,
         trivial⟩

@[expose] public def validMap2DCertEnv : Env :=
  Env.ofTable validMap2DCertSpecs

public theorem validMap2DCertMod_checkAcyclic : validMap2DCertMod.checkAcyclic = true := by
  decide +kernel

public theorem validMap2DCert_allFns_wf : AllFns Fn.Wf validMap2DCertMod.fns := by
  simp only [AllFns, validMap2DCertMod, validMap2DCert_fns]
  exact ⟨bq_check_vm2d_cell_bounds_wf, bq_check_vm2d_fiber_partition_wf,
    bq_check_vm2d_cover_all_wf, trivial⟩

public theorem validMap2DCertSpecs_sigs :
    validMap2DCertSpecs.map SpecEntry.sig = validMap2DCertMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `3`-function `ModuleOk` for pure-GPR `#validMap2D` verifier
(`0` externs, `0` exits, acyclic, `<= std3`, `0 sorry`). -/
public theorem validMap2DCertMod_ok :
    ModuleOk validMap2DCertEnv validMap2DCertMod :=
  ModuleOk.ofCanonicalSigs validMap2DCertMod_checkAcyclic validMap2DCert_allFns_wf
    validMap2DCertSpecs_sigs fun Γ hSat => validMap2DCertSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`. -/
@[expose] public def validMap2DCertUnit : QbeUnit :=
  ⟨validMap2DCertMod, validMap2DCertEnv, validMap2DCertMod_ok⟩

/-! ## 6. Semantic Coverage Bridge (`Vm2dFiberPartitionOk` + `Vm2dCoverAllOk` → Domain Cover) -/

private theorem vm2d_fiber_partition_covers_u
    {fibers : List Vm2dFiberModel} {domULo domUHi : Nat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    {u : Nat} (huLo : domULo ≤ u) (huHi : u < domUHi) :
    ∃ (f : Nat) (hf : f < fibers.length),
      (fibers[f]'hf).uLo ≤ u ∧ u < (fibers[f]'hf).uHi := by
  obtain ⟨hPos, _, hFirst, hLast, hEach, hAdj⟩ := hPart
  suffices h : ∀ (k : Nat) (hk : k < fibers.length),
      u < (fibers[k]'hk).uHi →
      ∃ (f : Nat) (hf : f < fibers.length),
        (fibers[f]'hf).uLo ≤ u ∧ u < (fibers[f]'hf).uHi by
    have hLastLt : fibers.length - 1 < fibers.length := Nat.sub_lt hPos Nat.zero_lt_one
    exact h (fibers.length - 1) hLastLt (by rw [hLast hPos]; exact huHi)
  intro k
  induction k with
  | zero =>
    intro hk hlt
    exact ⟨0, hk, by rw [hFirst hk]; exact huLo, hlt⟩
  | succ m ih =>
    intro hk hlt
    by_cases hle : (fibers[m + 1]'hk).uLo ≤ u
    · exact ⟨m + 1, hk, hle, hlt⟩
    · have hm : m < fibers.length := by omega
      have hhi : u < (fibers[m]'hm).uHi := by
        rw [hAdj m hm hk]; omega
      exact ih hm hhi

private theorem vm2d_cover_all_covers_v
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel} {domVLo domVHi : Nat}
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi)
    {f : Nat} (hf : f < fibers.length) {v : Nat} (hvLo : domVLo ≤ v) (hvHi : v < domVHi) :
    ∃ (idx : Nat) (hi : idx < cells.length),
      (cells[idx]'hi).fiberIdx = f ∧ (cells[idx]'hi).vLo ≤ v ∧ v < (cells[idx]'hi).vHi := by
  obtain ⟨_, hCPos, _, _, _, hFirst, hLast, hStep⟩ := hCov
  suffices h : ∀ (k : Nat) (hk : k < cells.length),
      (f < (cells[k]'hk).fiberIdx ∨
        ((cells[k]'hk).fiberIdx = f ∧ v < (cells[k]'hk).vHi)) →
      ∃ (idx : Nat) (hi : idx < cells.length),
        (cells[idx]'hi).fiberIdx = f ∧ (cells[idx]'hi).vLo ≤ v ∧ v < (cells[idx]'hi).vHi by
    have hLastLt : cells.length - 1 < cells.length := Nat.sub_lt hCPos Nat.zero_lt_one
    obtain ⟨hLF, hLV⟩ := hLast hCPos
    apply h (cells.length - 1) hLastLt
    by_cases hfeq : f = (cells[cells.length - 1]'hLastLt).fiberIdx
    · exact Or.inr ⟨hfeq.symm, by rw [hLV]; exact hvHi⟩
    · exact Or.inl (by omega)
  intro k
  induction k with
  | zero =>
    intro hk hcond
    obtain ⟨hf0, hv0⟩ := hFirst hk
    rcases hcond with hlt | ⟨heq, hvlt⟩
    · omega
    · exact ⟨0, hk, heq, by rw [hv0]; exact hvLo, hvlt⟩
  | succ m ih =>
    intro hk hcond
    have hm : m < cells.length := by omega
    rcases hStep m hm hk with ⟨hSameF, hContV⟩ | ⟨hNextF, hPrevEnd, hCurStart⟩
    · rcases hcond with hlt | ⟨heq, hvlt⟩
      · exact ih hm (Or.inl (by omega))
      · by_cases hvle : (cells[m + 1]'hk).vLo ≤ v
        · exact ⟨m + 1, hk, heq, hvle, hvlt⟩
        · exact ih hm (Or.inr ⟨by omega, by rw [← hContV]; omega⟩)
    · rcases hcond with hlt | ⟨heq, hvlt⟩
      · by_cases hfeq : (cells[m]'hm).fiberIdx = f
        · exact ih hm (Or.inr ⟨hfeq, by rw [hPrevEnd]; exact hvHi⟩)
        · exact ih hm (Or.inl (by omega))
      · exact ⟨m + 1, hk, heq, by rw [hCurStart]; exact hvLo, hvlt⟩

/-- **Semantic 2D Domain Coverage Bridge**: whenever `bq_check_vm2d_fiber_partition` and
`bq_check_vm2d_cover_all` both pass (`Vm2dFiberPartitionOk` + `Vm2dCoverAllOk`), EVERY point
`(u, v) ∈ [domULo, domUHi) × [domVLo, domVHi)` is covered by a verified cell `c ∈ cells`
satisfying `Vm2dCellOk c` and `c.uLo ≤ u < c.uHi ∧ c.vLo ≤ v < c.vHi`. -/
public theorem vm2d_cover_all_covers_domain
    {fibers : List Vm2dFiberModel} {cells : List Vm2dCellModel}
    {domULo domUHi domVLo domVHi : Nat}
    (hPart : Vm2dFiberPartitionOk fibers domULo domUHi)
    (hCov : Vm2dCoverAllOk fibers cells domVLo domVHi) :
    ∀ u v : Nat, domULo ≤ u → u < domUHi → domVLo ≤ v → v < domVHi →
      ∃ c ∈ cells, Vm2dCellOk c ∧ c.uLo ≤ u ∧ u < c.uHi ∧ c.vLo ≤ v ∧ v < c.vHi := by
  intro u v huLo huHi hvLo hvHi
  obtain ⟨f, hf, hfuLo, hfuHi⟩ := vm2d_fiber_partition_covers_u hPart huLo huHi
  obtain ⟨idx, hidx, hcf, hcvLo, hcvHi⟩ := vm2d_cover_all_covers_v hCov hf hvLo hvHi
  let c := cells[idx]'hidx
  have hcMem : c ∈ cells := List.getElem_mem hidx
  have hcOk : Vm2dCellOk c := hCov.2.2.2.1 c hcMem
  obtain ⟨hcfLt, hcuLo, hcuHi⟩ := hCov.2.2.2.2.1 c hcMem
  refine ⟨c, hcMem, hcOk, ?_, ?_, hcvLo, hcvHi⟩
  · rw [hcuLo]; simpa [c, hcf] using hfuLo
  · rw [hcuHi]; simpa [c, hcf] using hfuHi

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 validMap2DCertSegCert
#assert_std3 validMap2DCertMod_checkAcyclic
#assert_std3 validMap2DCert_allFns_wf
#assert_std3 validMap2DCertSpecs_sigs
#assert_std3 validMap2DCertMod_ok
#assert_std3 validMap2DCertUnit
#assert_std3 vm2d_cover_all_covers_domain

end LeanQbe.T.Examples.BRep.Query.Proofs
