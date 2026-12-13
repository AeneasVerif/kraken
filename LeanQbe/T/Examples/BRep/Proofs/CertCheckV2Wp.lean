/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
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
# FrameCalc V2 WP Proofs & End-to-End `Set3` Regularized Boolean Soundness
  (`BRep/Proofs/CertCheckV2Wp.lean`)

`Γ`-parametric `FrameCalc` V2 (`<= std3`, `0 sorry`) WP proofs for pure-GPR dual-arch
Stage-2a proof-carrying verifiers in `BRep/Src/CertCheckV2.lean`, plus the end-to-end `Set3`
regularized Boolean soundness theorem via `Set3Math.dense_agreement_uniqueness`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Load & BitVec Helpers -/

private theorem bv32_zext64_toNat_v2 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem wp_load32_v2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem raySampleArrayAt_split {p : BitVec 64} :
    ∀ (ss : List RaySampleModel) (i : Nat) (hi : i < ss.length),
      RaySampleArrayAt p ss =
        (RaySampleAt (p + BitVec.ofNat 64 (32 * i)) (ss[i]'hi) ⋆
         (RaySampleArrayAt p (ss.take i) ⋆
          RaySampleArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (ss.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, RaySampleArrayAt]
      change (RaySampleAt p s ⋆ RaySampleArrayAt (p + 32#64) rest) m =
        (RaySampleAt p s ⋆ (emp ⋆ RaySampleArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | s :: rest, i + 1, hi => by
      have ih := raySampleArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (RaySampleAt p s ⋆ RaySampleArrayAt (p + 32#64) rest) m =
        (RaySampleAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((RaySampleAt p s ⋆ RaySampleArrayAt (p + 32#64) (rest.take i)) ⋆
          RaySampleArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem raySampleArrayAt_loads {p : BitVec 64} {ss : List RaySampleModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RaySampleArrayAt p ss ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ss.length) :
    let s := ss[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    s.inA < 2 ^ 32 ∧ s.inB < 2 ^ 32 ∧ s.inC < 2 ^ 32 ∧ s.transverse < 2 ^ 32 ∧
    s.infWindA < 2 ^ 32 ∧ s.infWindB < 2 ^ 32 ∧ s.infWindC < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 s.inA) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 s.inB) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 s.inC) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 s.transverse) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 s.infWindA) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 s.infWindB) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 s.infWindC) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := raySampleArrayAt_split (p := p) ss k.toNat hk
  have hm1 : (RaySampleAt q (ss[k.toNat]'hk) ⋆
      (RaySampleArrayAt p (ss.take k.toNat) ⋆
       RaySampleArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (ss.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mS, mR, hd, hu, hS, hmR⟩
  rcases hS with ⟨hA, hB, hC, hTr, hWA, hWB, hWC, _, hArr⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (ss[k.toNat]'hk).inA, BitVec.ofNat 32 (ss[k.toNat]'hk).inB
      , BitVec.ofNat 32 (ss[k.toNat]'hk).inC, BitVec.ofNat 32 (ss[k.toNat]'hk).transverse
      , BitVec.ofNat 32 (ss[k.toNat]'hk).infWindA, BitVec.ofNat 32 (ss[k.toNat]'hk).infWindB
      , BitVec.ofNat 32 (ss[k.toNat]'hk).infWindC, BitVec.ofNat 32 (ss[k.toNat]'hk).cellId ] ⋆
      (RaySampleArrayAt p (ss.take k.toNat) ⋆
       RaySampleArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (ss.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mS, mR, hd, hu, hArr, hmR⟩
  refine ⟨hA, hB, hC, hTr, hWA, hWB, hWC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-! ## 1. `brep_check_regop_bit_wp` (`1`) -/

private theorem bv64_bit_cases (x : BitVec 64) (hx : x.toNat ≤ 1) : x = 0#64 ∨ x = 1#64 := by
  by_cases h0 : x.toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by change x.toNat = 1; omega))

public theorem brep_check_regop_bit_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckRegopBitSpec xs m Q X →
      Func.wp Γ brep_check_regop_bit.body xs m Q X := by
  dsimp [brep_check_regop_bit]
  rintro ⟨op, inA, inB, inC, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_check_regop_bit_body
  sym =>
    fsteps
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (2 : BitVec 64).toNat < op.toNat := by assumption
        have h2 : (2 : BitVec 64).toNat = 2 := rfl
        constructor <;> intro h
        · exact absurd h (by decide)
        · omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (1 : BitVec 64).toNat < inA.toNat := by assumption
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        constructor <;> intro h
        · exact absurd h (by decide)
        · omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (1 : BitVec 64).toNat < inB.toNat := by assumption
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        constructor <;> intro h
        · exact absurd h (by decide)
        · omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (1 : BitVec 64).toNat < inC.toNat := by assumption
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        constructor <;> intro h
        · exact absurd h (by decide)
        · omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hop : op = 0#64 := by assumption
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have heq : inC = inA ||| inB := by assumption
        subst hop
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd heq (by decide) | (simp only [regOpBitBool]; decide)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hop : op = 0#64 := by assumption
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hne : inC ≠ inA ||| inB := by assumption
        subst hop
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd rfl hne | (simp only [regOpBitBool]; decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hop : op = 1#64 := by assumption
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have heq : inC = inA &&& inB := by assumption
        subst hop
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd heq (by decide) | (simp only [regOpBitBool]; decide)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hop : op = 1#64 := by assumption
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hne : inC ≠ inA &&& inB := by assumption
        subst hop
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd rfl hne | (simp only [regOpBitBool]; decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hopLe : op.toNat ≤ 2 := by
          have : ¬ (2 : BitVec 64).toNat < op.toNat := by assumption
          have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
        have hne0 : op ≠ 0#64 := by assumption
        have hne1 : op ≠ 1#64 := by assumption
        have hop2 : op = 2#64 := by
          apply BitVec.eq_of_toNat_eq
          have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
          have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
          change op.toNat = 2; omega
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have heq : inC = inA &&& (1#64 - inB) := by assumption
        subst hop2
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd heq (by decide) | (simp only [regOpBitBool]; decide)
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hopLe : op.toNat ≤ 2 := by
          have : ¬ (2 : BitVec 64).toNat < op.toNat := by assumption
          have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
        have hne0 : op ≠ 0#64 := by assumption
        have hne1 : op ≠ 1#64 := by assumption
        have hop2 : op = 2#64 := by
          apply BitVec.eq_of_toNat_eq
          have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
          have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
          change op.toNat = 2; omega
        have hA : inA.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inA.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hB : inB.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inB.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hC : inC.toNat ≤ 1 := by
          have : ¬ (1 : BitVec 64).toNat < inC.toNat := by assumption
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hne : inC ≠ inA &&& (1#64 - inB) := by assumption
        subst hop2
        rcases bv64_bit_cases inA hA with rfl | rfl <;>
          rcases bv64_bit_cases inB hB with rfl | rfl <;>
          rcases bv64_bit_cases inC hC with rfl | rfl <;>
          first | exact absurd rfl hne | (simp only [regOpBitBool]; decide)

#assert_std3 brep_check_regop_bit_wp

/-! ## 2. `brep_check_ray_samples_all_wp` (`4`) -/

public theorem brep_check_ray_samples_all_wp (Γ : Env)
    (hBit : Γ.Has "brep_check_regop_bit" brepCheckRegopBitSpec) :
    ∀ xs m Q X, brepCheckRaySamplesAllSpec xs m Q X →
      Func.wp Γ brep_check_ray_samples_all.body xs m Q X := by
  dsimp [brep_check_ray_samples_all]
  rintro ⟨op, samplesPtr, nSamples, ⟨⟩⟩ m Q X ⟨samples, R, hLen, hLen56, hm, hQ⟩
  unfold Func.wp brep_check_ray_samples_all_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hopLe : op.toNat ≤ 2 := by
        have : ¬ (2 : BitVec 64).toNat < op.toNat := by assumption
        have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
      have hPos : 0 < nSamples.toNat := by
        have hne : nSamples ≠ 0#64 := by assumption
        have : nSamples.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hNonEmpty : samples ≠ [] := fun h0 => by
        rw [h0] at hLen; simp at hLen; omega
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ samples.length ∧
          ∀ (j : Nat) (hj : j < i.toNat) (hjL : j < samples.length),
            let s := samples[j]'hjL
            s.transverse = 1 ∧ s.infWindA = 0 ∧ s.infWindB = 0 ∧ s.infWindC = 0 ∧
            s.inA ≤ 1 ∧ s.inB ≤ 1 ∧ s.inC ≤ 1 ∧
            decide (s.inC = 1) =
              regOpBitBool op.toNat (decide (s.inA = 1)) (decide (s.inB = 1)))
        (μ := fun (i, ()) => samples.length - i.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega⟩
      · rename_i ih hiLe hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < samples.length := by
                have hlt : i.toNat < nSamples.toNat := by assumption
                omega
              have hLds := raySampleArrayAt_loads hm i hiLt
              rcases hLds with ⟨hA32, hB32, hC32, hTr32, hWA32, hWB32, hWC32,
                hLdA, hLdB, hLdC, hLdTr, hLdWA, hLdWB, hLdWC⟩
              let s := samples[i.toNat]'hiLt
              apply wp_load32_v2 hLdTr
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_v2 hLdWA
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_v2 hLdWB
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_v2 hLdWC
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_v2 hLdA; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_v2 hLdB; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_v2 hLdC; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hBit; dsimp only [vals, Arg.val]
              intro rc hrc hiff
              rcases hrc with rfl | rfl
              · have hbitOk := hiff.mp rfl
                rw [bv32_zext64_toNat_v2 _ hA32, bv32_zext64_toNat_v2 _ hB32,
                  bv32_zext64_toNat_v2 _ hC32] at hbitOk
                have hTr1 : s.transverse = 1 := by
                  have h1 : BitVec.ofNat 32 s.transverse = 1#32 := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTr32] at h2; exact h2
                have hWA0 : s.infWindA = 0 := by
                  have h1 : BitVec.ofNat 32 s.infWindA = 0#32 := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWA32] at h2; exact h2
                have hWB0 : s.infWindB = 0 := by
                  have h1 : BitVec.ofNat 32 s.infWindB = 0#32 := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWB32] at h2; exact h2
                have hWC0 : s.infWindC = 0 := by
                  have h1 : BitVec.ofNat 32 s.infWindC = 0#32 := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWC32] at h2; exact h2
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  change (i + 1#64).toNat = i.toNat + 1
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hi1]; omega
                  · ftactic =>
                      refine ⟨rfl, by rw [hi1]; omega, fun j hj hjL => ?_⟩
                      rw [hi1] at hj
                      by_cases hjEq : j = i.toNat
                      · subst hjEq
                        exact ⟨hTr1, hWA0, hWB0, hWC0, hbitOk.2.1,
                          hbitOk.2.2.1, hbitOk.2.2.2.1, hbitOk.2.2.2.2⟩
                      · exact hOkCur j (by omega) hjL
              · sym =>
                  fsteps_nogrp
                  all_goals try (ftactic =>
                    first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = samples.length := by
                have hge : ¬ i.toNat < nSamples.toNat := by assumption
                omega
              refine ⟨hopLe, hPos, hNonEmpty, fun s hs => ?_⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
              exact hOkCur j (by omega) hj

#assert_std3 brep_check_ray_samples_all_wp

/-! ## 3. `brep_check_bvh_cover_tree_wp` (`2`) -/

private theorem bvhCoverStepArrayAt_split {p : BitVec 64} :
    ∀ (ss : List BvhCoverStepModel) (i : Nat) (hi : i < ss.length),
      BvhCoverStepArrayAt p ss =
        (BvhCoverStepAt (p + BitVec.ofNat 64 (32 * i)) (ss[i]'hi) ⋆
         (BvhCoverStepArrayAt p (ss.take i) ⋆
          BvhCoverStepArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (ss.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, BvhCoverStepArrayAt]
      change (BvhCoverStepAt p s ⋆ BvhCoverStepArrayAt (p + 32#64) rest) m =
        (BvhCoverStepAt p s ⋆ (emp ⋆ BvhCoverStepArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | s :: rest, i + 1, hi => by
      have ih := bvhCoverStepArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (BvhCoverStepAt p s ⋆ BvhCoverStepArrayAt (p + 32#64) rest) m =
        (BvhCoverStepAt (p + BitVec.ofNat 64 (32 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((BvhCoverStepAt p s ⋆ BvhCoverStepArrayAt (p + 32#64) (rest.take i)) ⋆
          BvhCoverStepArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem bvhCoverStepArrayAt_loads {p : BitVec 64} {ss : List BvhCoverStepModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhCoverStepArrayAt p ss ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ss.length) :
    let s := ss[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    s.nodeA < 2 ^ 32 ∧ s.nodeB < 2 ^ 32 ∧ s.child0 < 2 ^ 32 ∧ s.child1 < 2 ^ 32 ∧
    loadVal m i32 q = some s.kind ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 s.nodeA) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 s.nodeB) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 s.child0) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 s.child1) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := bvhCoverStepArrayAt_split (p := p) ss k.toNat hk
  let RestS : Mem 64 → Prop :=
    BvhCoverStepArrayAt p (ss.take k.toNat) ⋆
    BvhCoverStepArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1))) (ss.drop (k.toNat + 1)) ⋆ R
  have hm1 : (BvhCoverStepAt q (ss[k.toNat]'hk) ⋆ RestS) m := by
    rw [hsp] at hm; dsimp [RestS]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mS, mR, hd, hu, ⟨hA, hB, hC0, hC1, hCs⟩, hmR⟩
  have hflat : (cell (t := i32) q (ss[k.toNat]'hk).kind ⋆
      cell (t := i32) (q + 4#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).nodeA) ⋆
      cell (t := i32) (q + 8#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).nodeB) ⋆
      cell (t := i32) (q + 12#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).child0) ⋆
      cell (t := i32) (q + 16#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).child1) ⋆
      cell (t := i32) (q + 20#64) (ss[k.toNat]'hk).pad0 ⋆
      cell64 (q + 24#64) (ss[k.toNat]'hk).pad1 ⋆ RestS) m := by
    have h0 := sep_iff.mpr ⟨mS, mR, hd, hu, hCs, hmR⟩; fperm h0
  refine ⟨hA, hB, hC0, hC1, ?_, ?_, ?_, ?_, ?_⟩
  · exact loadVal_cell (by decide) (by fperm hflat)
  · exact loadVal_cell (by decide) (by fperm hflat)
  · exact loadVal_cell (by decide) (by fperm hflat)
  · exact loadVal_cell (by decide) (by fperm hflat)
  · exact loadVal_cell (by decide) (by fperm hflat)

private theorem disjointItemArrayAt_split_v2 {p : BitVec 64} :
    ∀ (its : List DisjointItemModel) (i : Nat) (hi : i < its.length),
      DisjointItemArrayAt p its =
        (DisjointItemAt (p + BitVec.ofNat 64 (40 * i)) (its[i]'hi) ⋆
         (DisjointItemArrayAt p (its.take i) ⋆
          DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (i + 1))) (its.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | it :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, DisjointItemArrayAt]
      change (DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) rest) m =
        (DisjointItemAt p it ⋆ (emp ⋆ DisjointItemArrayAt (p + 40#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | it :: rest, i + 1, hi => by
      have ih := disjointItemArrayAt_split_v2 (p := p + 40#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 40#64 + BitVec.ofNat 64 (40 * i) = p + BitVec.ofNat 64 (40 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 40#64 + BitVec.ofNat 64 (40 * (i + 1)) =
          p + BitVec.ofNat 64 (40 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) rest) m =
        (DisjointItemAt (p + BitVec.ofNat 64 (40 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) (rest.take i)) ⋆
          DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem disjointItemArrayAt_loads {p : BitVec 64} {its : List DisjointItemModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (DisjointItemArrayAt p its ⋆ R) m) (k : BitVec 64) (hk : k.toNat < its.length) :
    let it := its[k.toNat]'hk
    let q := p + k * (40 : BitVec 64)
    it.nodeA < 2 ^ 32 ∧ it.nodeB < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 it.nodeA) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 it.nodeB) := by
  dsimp only
  have hptr : p + k * (40 : BitVec 64) = p + BitVec.ofNat 64 (40 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (40 * k.toNat)
  have hsp := disjointItemArrayAt_split_v2 (p := p) its k.toNat hk
  let RestI : Mem 64 → Prop :=
    DisjointItemArrayAt p (its.take k.toNat) ⋆
    DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (k.toNat + 1))) (its.drop (k.toNat + 1)) ⋆ R
  have hm1 : (DisjointItemAt q (its[k.toNat]'hk) ⋆ RestI) m := by
    rw [hsp] at hm; dsimp [RestI]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mI, mR, hd, hu, ⟨hA, hB, hCi⟩, hmR⟩
  have hflat : (cell (t := i32) q (BitVec.ofNat 32 (its[k.toNat]'hk).nodeA) ⋆
      cell (t := i32) (q + 4#64) (BitVec.ofNat 32 (its[k.toNat]'hk).nodeB) ⋆
      cell (t := i32) (q + 8#64) (its[k.toNat]'hk).reason ⋆
      cell (t := i32) (q + 12#64) (its[k.toNat]'hk).meta32 ⋆
      cell64 (q + 16#64) (its[k.toNat]'hk).sepNx ⋆
      cell64 (q + 24#64) (its[k.toNat]'hk).sepNy ⋆
      cell64 (q + 32#64) (its[k.toNat]'hk).sepNz ⋆ RestI) m := by
    have h0 := sep_iff.mpr ⟨mI, mR, hd, hu, hCi, hmR⟩; fperm h0
  refine ⟨hA, hB, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat)⟩

private theorem bvhNodeArrayAt_split_v2 {p : BitVec 64} {surfs : List (Pt3 → CReal)} :
    ∀ (ns : List BvhNodeModel) (i : Nat) (hi : i < ns.length),
      BvhNodeArrayAt p surfs ns =
        (BvhNodeAt (p + BitVec.ofNat 64 (64 * i)) (ns[i]'hi) surfs ⋆
         (BvhNodeArrayAt p surfs (ns.take i) ⋆
          BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1))) surfs (ns.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | n :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, BvhNodeArrayAt]
      change (BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs rest) m =
        (BvhNodeAt p n surfs ⋆ (emp ⋆ BvhNodeArrayAt (p + 64#64) surfs rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | n :: rest, i + 1, hi => by
      have ih := bvhNodeArrayAt_split_v2 (p := p + 64#64) (surfs := surfs) rest i
        (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 64#64 + BitVec.ofNat 64 (64 * i) = p + BitVec.ofNat 64 (64 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 64#64 + BitVec.ofNat 64 (64 * (i + 1)) =
          p + BitVec.ofNat 64 (64 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs rest) m =
        (BvhNodeAt (p + BitVec.ofNat 64 (64 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) surfs ⋆
         ((BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs (rest.take i)) ⋆
          BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (i + 1 + 1))) surfs (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem bvhNodeArrayAt_loads {p : BitVec 64} {surfs : List (Pt3 → CReal)}
    {ns : List BvhNodeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhNodeArrayAt p surfs ns ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ns.length) :
    let n := ns[k.toNat]'hk
    let q := p + k * (64 : BitVec 64)
    n.leftOrFirst < 2 ^ 32 ∧ n.rightOrCnt < 2 ^ 32 ∧
    loadVal m i32 (q + 48#64) = some (BitVec.ofNat 32 n.leftOrFirst) ∧
    loadVal m i32 (q + 52#64) = some (BitVec.ofNat 32 n.rightOrCnt) ∧
    loadVal m i32 (q + 56#64) = some n.flags := by
  dsimp only
  have hptr : p + k * (64 : BitVec 64) = p + BitVec.ofNat 64 (64 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (64 * k.toNat)
  have hsp := bvhNodeArrayAt_split_v2 (p := p) (surfs := surfs) ns k.toNat hk
  let RestN : Mem 64 → Prop :=
    BvhNodeArrayAt p surfs (ns.take k.toNat) ⋆
    BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (k.toNat + 1))) surfs (ns.drop (k.toNat + 1)) ⋆ R
  have hm1 : (BvhNodeAt q (ns[k.toNat]'hk) surfs ⋆ RestN) m := by
    rw [hsp] at hm; dsimp [RestN]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mN, mR, hd, hu, ⟨pad, hL, hR, _, _, hCn⟩, hmR⟩
  have hflat : (IvBox3RawAt q (ns[k.toNat]'hk).bbox ⋆
      cell (t := i32) (q + 48#64) (BitVec.ofNat 32 (ns[k.toNat]'hk).leftOrFirst) ⋆
      cell (t := i32) (q + 52#64) (BitVec.ofNat 32 (ns[k.toNat]'hk).rightOrCnt) ⋆
      cell (t := i32) (q + 56#64) (ns[k.toNat]'hk).flags ⋆
      cell (t := i32) (q + 60#64) pad ⋆ RestN) m := by
    have h0 := sep_iff.mpr ⟨mN, mR, hd, hu, hCn, hmR⟩; fperm h0
  refine ⟨hL, hR, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat)⟩

private theorem bv32_zext64_eq_v2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) :
    a = b := by
  have h1 := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_v2 _ ha, bv32_zext64_toNat_v2 _ hb] at h1; exact h1

set_option maxHeartbeats 800000 in
public theorem brep_check_bvh_cover_tree_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckBvhCoverTreeSpec xs m Q X →
      Func.wp Γ brep_check_bvh_cover_tree.body xs m Q X := by
  dsimp [brep_check_bvh_cover_tree]
  rintro ⟨viewPtr, itemsPtr, nItems, stepsPtr, nSteps, ⟨⟩⟩ m Q X
    ⟨nodesA, nodesB, surfsA, surfsB, items, steps, R, hWfA, hWfB,
     hItLen, hIt56, hStLen, hSt56, hItemsDisj, hm, hQ⟩
  have hmUnp : ∃ (pa pb sa sb : BitVec 64),
      nodesA.length < 2 ^ 56 ∧ nodesB.length < 2 ^ 56 ∧
      (cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
       cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
       cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
       cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
       BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆ BvhCoverStepArrayAt stepsPtr steps ⋆ R) m := by
    have hm1 : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
        (DisjointItemArrayAt itemsPtr items ⋆ BvhCoverStepArrayAt stepsPtr steps ⋆ R)) m := by
      fperm hm
    rcases sep_iff.mp hm1 with ⟨mV, mRest, hd, hu, ⟨pa, pb, sa, sb, hA56, hB56, _, _, hV⟩, hmRest⟩
    refine ⟨pa, pb, sa, sb, hA56, hB56, ?_⟩
    have h0 := sep_iff.mpr ⟨mV, mRest, hd, hu, hV, hmRest⟩; fperm h0
  rcases hmUnp with ⟨pa, pb, sa, sb, hA56, hB56, hmRaw⟩
  clear hm
  unfold Func.wp brep_check_bvh_cover_tree_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      let BaseV : Mem 64 → Prop :=
        cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
        cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
        cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
        cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
        SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆ R
      have hmSteps : (BvhCoverStepArrayAt stepsPtr steps ⋆
          (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
           DisjointItemArrayAt itemsPtr items)) m := by dsimp [BaseV]; fperm hmRaw
      have hmItems : (DisjointItemArrayAt itemsPtr items ⋆
          (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
           BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; fperm hmRaw
      have hmNodesA : (BvhNodeArrayAt pa surfsA nodesA ⋆
          (BaseV ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆ DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; fperm hmRaw
      have hmNodesB : (BvhNodeArrayAt pb surfsB nodesB ⋆
          (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; fperm hmRaw
      have hStPos : 0 < steps.length := Classical.byContradiction fun h0 => by
        have hne : nSteps ≠ 0#64 := by assumption
        apply hne; apply BitVec.eq_of_toNat_eq; rw [← hStLen]; change _ = 0; omega
      have hAPos : 0 < nodesA.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 nodesA.length ≠ 0#64 := by assumption
        have hz : nodesA.length = 0 := by omega
        exact hne (by simp [hz])
      have hBPos : 0 < nodesB.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 nodesB.length ≠ 0#64 := by assumption
        have hz : nodesB.length = 0 := by omega
        exact hne (by simp [hz])
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ steps.length ∧
          ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < steps.length),
            let s := steps[j]'hjL
            ∃ (ha : s.nodeA < nodesA.length) (hb : s.nodeB < nodesB.length),
              SetDisjoint3 (nodesA[s.nodeA]'ha).pointSet (nodesB[s.nodeB]'hb).pointSet)
        (μ := fun (k, ()) => steps.length - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega⟩
      · rename_i ih hkLe hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < steps.length := by
                have hlt : k.toNat < nSteps.toNat := by assumption
                omega
              have hLdk := bvhCoverStepArrayAt_loads hmSteps k hkLt
              rcases hLdk with ⟨hNa32, hNb32, hC032, hC132,
                hLdKind, hLdNa, hLdNb, hLdC0, hLdC1⟩
              let st := steps[k.toNat]'hkLt
              apply wp_load32_v2 hLdKind; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_v2 hLdNa; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_v2 hLdNb
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hna : st.nodeA < nodesA.length := by
                have hcA : ¬ nodesA.length % 2 ^ 64 ≤ st.nodeA % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : st.nodeA < 2 ^ 32 := hNa32
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hcA; omega
              have hnb : st.nodeB < nodesB.length := by
                have hcB : ¬ nodesB.length % 2 ^ 64 ≤ st.nodeB % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : st.nodeB < 2 ^ 32 := hNb32
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hcB; omega
              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                change (k + 1#64).toNat = k.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym =>
                fsteps
                · ftactic =>
                    -- BREP_COVER_LEAF (0)
                    apply wp_load32_v2 hLdC0
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    have hIdxLt : st.child0 < items.length := by
                      have hge : ¬ nItems.toNat ≤ st.child0 % 2 ^ 32 % 2 ^ 64 := by assumption
                      have h1 : st.child0 < 2 ^ 32 := hC032
                      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega), ← hItLen] at hge; omega
                    let idxBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
                    have hIdxToNat : idxBv.toNat = st.child0 := bv32_zext64_toNat_v2 _ hC032
                    have hLdIt := disjointItemArrayAt_loads hmItems idxBv
                      (by rw [hIdxToNat]; exact hIdxLt)
                    rcases hLdIt with ⟨hItA32, hItB32, hLdItA, hLdItB⟩
                    apply wp_load32_v2 hLdItA
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    apply wp_load32_v2 hLdItB
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      · ftactic => rw [hk1]; omega
                      · ftactic =>
                          have hEqA : (items[st.child0]'hIdxLt).nodeA = st.nodeA := by
                            simpa [hIdxToNat] using bv32_zext64_eq_v2 hItA32 hNa32 (by assumption)
                          have hEqB : (items[st.child0]'hIdxLt).nodeB = st.nodeB := by
                            simpa [hIdxToNat] using bv32_zext64_eq_v2 hItB32 hNb32 (by assumption)
                          obtain ⟨haI, hbI, hDisjI⟩ :=
                            hItemsDisj (items[st.child0]'hIdxLt) (List.getElem_mem hIdxLt)
                          have hDisjK : SetDisjoint3 (nodesA[st.nodeA]'hna).pointSet
                              (nodesB[st.nodeB]'hnb).pointSet := by
                            simpa [hEqA, hEqB] using hDisjI
                          refine ⟨rfl, by rw [hk1]; omega, fun j hj hjL => ?_⟩
                          rw [hk1] at hj
                          by_cases hjEq : j = k.toNat
                          · subst hjEq; exact ⟨hna, hnb, hDisjK⟩
                          · exact hOkCur j (by omega) hjL
                · ftactic =>
                    -- SPLIT_A (1) or SPLIT_B (2) or invalid
                    apply wp_load32_v2 hLdC0; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_v2 hLdC1
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    have hC0Lt : st.child0 < k.toNat := by
                      have hge : ¬ k.toNat ≤ st.child0 % 2 ^ 32 % 2 ^ 64 := by assumption
                      have h1 : st.child0 < 2 ^ 32 := hC032
                      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at hge; omega
                    have hC1Lt : st.child1 < k.toNat := by
                      have hge : ¬ k.toNat ≤ st.child1 % 2 ^ 32 % 2 ^ 64 := by assumption
                      have h1 : st.child1 < 2 ^ 32 := hC132
                      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at hge; omega
                    let c0Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
                    let c1Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child1)
                    have hC0ToNat : c0Bv.toNat = st.child0 := bv32_zext64_toNat_v2 _ hC032
                    have hC1ToNat : c1Bv.toNat = st.child1 := bv32_zext64_toNat_v2 _ hC132
                    have hLdS0 := bvhCoverStepArrayAt_loads hmSteps c0Bv
                      (by rw [hC0ToNat]; omega)
                    have hLdS1 := bvhCoverStepArrayAt_loads hmSteps c1Bv
                      (by rw [hC1ToNat]; omega)
                    rcases hLdS0 with ⟨hS0A32, hS0B32, _, _, _, hLdS0A, hLdS0B, _, _⟩
                    rcases hLdS1 with ⟨hS1A32, hS1B32, _, _, _, hLdS1A, hLdS1B, _, _⟩
                    let naBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeA)
                    let nbBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeB)
                    have hNaToNat : naBv.toNat = st.nodeA := bv32_zext64_toNat_v2 _ hNa32
                    have hNbToNat : nbBv.toNat = st.nodeB := bv32_zext64_toNat_v2 _ hNb32
                    sym =>
                      fsteps
                      · ftactic =>
                          -- SPLIT_A (kind == 1)
                          have hLdNA := bvhNodeArrayAt_loads hmNodesA naBv
                            (by rw [hNaToNat]; exact hna)
                          rcases hLdNA with ⟨hLA32, hRA32, hLdLA, hLdRA, hLdFlA⟩
                          apply wp_load32_v2 hLdFlA
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdLA; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_v2 hLdRA; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_v2 hLdS0A
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS0B
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS1A
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS1B
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            · ftactic => rw [hk1]; omega
                            · ftactic =>
                                have hIntA : (nodesA[st.nodeA]'hna).flags &&& 1#32 = 0#32 := by
                                  have h0 : (nodesA[naBv.toNat]'(by rw [hNaToNat]; exact hna)).flags
                                      &&& 1#32 = 0#32 := by assumption
                                  simpa [hNaToNat] using h0
                                obtain ⟨hlA, hrA, hCovA⟩ := hWfA st.nodeA hna hIntA
                                have hS0A : (steps[st.child0]'(by omega)).nodeA =
                                    (nodesA[st.nodeA]'hna).leftOrFirst := by
                                  simpa [hC0ToNat, hNaToNat] using
                                    bv32_zext64_eq_v2 hS0A32 hLA32 (by assumption)
                                have hS0B : (steps[st.child0]'(by omega)).nodeB = st.nodeB := by
                                  simpa [hC0ToNat] using
                                    bv32_zext64_eq_v2 hS0B32 hNb32 (by assumption)
                                have hS1A : (steps[st.child1]'(by omega)).nodeA =
                                    (nodesA[st.nodeA]'hna).rightOrCnt := by
                                  simpa [hC1ToNat, hNaToNat] using
                                    bv32_zext64_eq_v2 hS1A32 hRA32 (by assumption)
                                have hS1B : (steps[st.child1]'(by omega)).nodeB = st.nodeB := by
                                  simpa [hC1ToNat] using
                                    bv32_zext64_eq_v2 hS1B32 hNb32 (by assumption)
                                obtain ⟨_, _, hD0⟩ := hOkCur st.child0 hC0Lt (by omega)
                                obtain ⟨_, _, hD1⟩ := hOkCur st.child1 hC1Lt (by omega)
                                have hDisjK : SetDisjoint3 (nodesA[st.nodeA]'hna).pointSet
                                    (nodesB[st.nodeB]'hnb).pointSet := by
                                  intro pt hpA hpB
                                  rcases hCovA pt hpA with hpL | hpR
                                  · exact (by simpa [hS0A, hS0B] using hD0 : SetDisjoint3 _ _)
                                      pt hpL hpB
                                  · exact (by simpa [hS1A, hS1B] using hD1 : SetDisjoint3 _ _)
                                      pt hpR hpB
                                refine ⟨rfl, by rw [hk1]; omega, fun j hj hjL => ?_⟩
                                rw [hk1] at hj
                                by_cases hjEq : j = k.toNat
                                · subst hjEq; exact ⟨hna, hnb, hDisjK⟩
                                · exact hOkCur j (by omega) hjL
                      · ftactic =>
                          -- SPLIT_B (kind == 2)
                          have hLdNB := bvhNodeArrayAt_loads hmNodesB nbBv
                            (by rw [hNbToNat]; exact hnb)
                          rcases hLdNB with ⟨hLB32, hRB32, hLdLB, hLdRB, hLdFlB⟩
                          apply wp_load32_v2 hLdFlB
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdLB; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_v2 hLdRB; sym => fsteps_nogrp; ftactic =>
                          apply wp_load32_v2 hLdS0A
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS0B
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS1A
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            ftactic =>
                          apply wp_load32_v2 hLdS1B
                          sym =>
                            fsteps_nogrp
                            all_goals try (ftactic =>
                              first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                            · ftactic => rw [hk1]; omega
                            · ftactic =>
                                have hIntB : (nodesB[st.nodeB]'hnb).flags &&& 1#32 = 0#32 := by
                                  have h0 : (nodesB[nbBv.toNat]'(by rw [hNbToNat]; exact hnb)).flags
                                      &&& 1#32 = 0#32 := by assumption
                                  simpa [hNbToNat] using h0
                                obtain ⟨hlB, hrB, hCovB⟩ := hWfB st.nodeB hnb hIntB
                                have hS0A : (steps[st.child0]'(by omega)).nodeA = st.nodeA := by
                                  simpa [hC0ToNat] using
                                    bv32_zext64_eq_v2 hS0A32 hNa32 (by assumption)
                                have hS0B : (steps[st.child0]'(by omega)).nodeB =
                                    (nodesB[st.nodeB]'hnb).leftOrFirst := by
                                  simpa [hC0ToNat, hNbToNat] using
                                    bv32_zext64_eq_v2 hS0B32 hLB32 (by assumption)
                                have hS1A : (steps[st.child1]'(by omega)).nodeA = st.nodeA := by
                                  simpa [hC1ToNat] using
                                    bv32_zext64_eq_v2 hS1A32 hNa32 (by assumption)
                                have hS1B : (steps[st.child1]'(by omega)).nodeB =
                                    (nodesB[st.nodeB]'hnb).rightOrCnt := by
                                  simpa [hC1ToNat, hNbToNat] using
                                    bv32_zext64_eq_v2 hS1B32 hRB32 (by assumption)
                                obtain ⟨_, _, hD0⟩ := hOkCur st.child0 hC0Lt (by omega)
                                obtain ⟨_, _, hD1⟩ := hOkCur st.child1 hC1Lt (by omega)
                                have hDisjK : SetDisjoint3 (nodesA[st.nodeA]'hna).pointSet
                                    (nodesB[st.nodeB]'hnb).pointSet := by
                                  intro pt hpA hpB
                                  rcases hCovB pt hpB with hpL | hpR
                                  · exact (by simpa [hS0A, hS0B] using hD0 : SetDisjoint3 _ _)
                                      pt hpA hpL
                                  · exact (by simpa [hS1A, hS1B] using hD1 : SetDisjoint3 _ _)
                                      pt hpA hpR
                                refine ⟨rfl, by rw [hk1]; omega, fun j hj hjL => ?_⟩
                                rw [hk1] at hj
                                by_cases hjEq : j = k.toNat
                                · subst hjEq; exact ⟨hna, hnb, hDisjK⟩
                                · exact hOkCur j (by omega) hjL
                      · ftactic => exact Or.inr rfl
                      · ftactic => intro h; exact absurd h (by decide)
          · ftactic =>
              -- Loop exit: check steps[n_steps - 1].node_a == 0 && node_b == 0!
              have hkEq : k.toNat = steps.length := by
                have hge : ¬ k.toNat < nSteps.toNat := by assumption
                omega
              have hLastToNat : (nSteps - 1#64).toNat = steps.length - 1 := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ nSteps.toNat; omega),
                  show (1#64 : BitVec 64).toNat = 1 from rfl, hStLen]
              have hLdLast := bvhCoverStepArrayAt_loads hmSteps (nSteps - 1#64)
                (by rw [hLastToNat]; omega)
              rcases hLdLast with ⟨hLastA32, hLastB32, _, _, _, hLdLastA, hLdLastB, _, _⟩
              apply wp_load32_v2 hLdLastA
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_v2 hLdLastB
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    intro _
                    have hLastA0 : (steps[steps.length - 1]'(by omega)).nodeA = 0 := by
                      have h0 : BitVec.ofNat 32
                          (steps[(nSteps - 1#64).toNat]'(by rw [hLastToNat]; omega)).nodeA =
                          0#32 := by assumption
                      have h1 := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLastA32] at h1
                      simpa [hLastToNat] using h1
                    have hLastB0 : (steps[steps.length - 1]'(by omega)).nodeB = 0 := by
                      have h0 : BitVec.ofNat 32
                          (steps[(nSteps - 1#64).toNat]'(by rw [hLastToNat]; omega)).nodeB =
                          0#32 := by assumption
                      have h1 := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLastB32] at h1
                      simpa [hLastToNat] using h1
                    obtain ⟨_, _, hDisjRoot⟩ := hOkCur (steps.length - 1) (by omega) (by omega)
                    exact ⟨hAPos, hBPos, by simpa [hLastA0, hLastB0] using hDisjRoot⟩

#assert_std3 brep_check_bvh_cover_tree_wp

/-! ## 4. End-to-End `Set3` Regularized Boolean Soundness Composition Theorem -/

/-- Exact end-to-end `Set3` Regularized Boolean Soundness Theorem (powering both
`WIT_DISJOINT_BVH_CERT` and `WIT_FULL_DUAL_PARTITION`):
for ANY closed empty-interior boundary set `K` (e.g. `GeomBoundary A ∪ GeomBoundary B`),
if `S_C` and `RegOp op S_A S_B` are regular closed solids that agree outside `K`, then
`SetEq3 S_C (RegOp op S_A S_B)` holds at EVERY point of `ℝ³`! -/
public theorem certCheckV2_regop_setEq_of_dense_agreement
    {S_A S_B S_C K : Set3} {op : BoolOp}
    (hRegC : IsRegularClosed S_C)
    (hRegOp : IsRegularClosed (RegOp op S_A S_B))
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S_C p ↔ RegOp op S_A S_B p)) :
    SetEq3 S_C (RegOp op S_A S_B) :=
  dense_agreement_uniqueness hRegC hRegOp hKclosed hKemp hAgree

#assert_std3 certCheckV2_regop_setEq_of_dense_agreement

end LeanQbe.T.Examples.BRep.Proofs
