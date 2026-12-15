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
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv32_ofNat_eq_nat_v2 {n c : Nat} (hn : n < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : BitVec.ofNat 32 n = BitVec.ofNat 32 c) : n = c := by
  have h1 := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc] using h1

private theorem bv32_zext64_lt_of_not_le_v2 {x bound : Nat} (hx : x < 2 ^ 32)
    (hge : ¬ bound ≤ x % 2 ^ 32 % 2 ^ 64) : x < bound := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))] at hge
  exact Nat.lt_of_not_ge hge

private theorem bv32_zext64_lt_mod_v2 {x bound : Nat} (hx : x < 2 ^ 32) (hb : bound < 2 ^ 56)
    (hge : ¬ bound % 2 ^ 64 ≤ x % 2 ^ 32 % 2 ^ 64) : x < bound := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))] at hge
  exact bv32_zext64_lt_of_not_le_v2 hx hge

private theorem bv64_add1_toNat_v2 {i : BitVec 64} {n : Nat}
    (hlt : i.toNat < n) (hn : n < 2 ^ 56) : (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub1_toNat_v2 {x : BitVec 64} {n : Nat}
    (hx : x.toNat = n) (hpos : 0 < n) : (x - 1#64).toNat = n - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl, hx]

private theorem nat_sub_succ_lt_v2 {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega

private theorem nat_lt_of_lt_succ_ne_v2 {j i : Nat} (hj : j < i + 1) (hne : j ≠ i) : j < i := by
  omega

private theorem nat_pos_of_bv64_ne_v2 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun hz => h (by rw [hz])

private theorem nat_pos_of_toNat_eq_ne_v2 {x : BitVec 64} {n : Nat}
    (hx : x.toNat = n) (hne : x ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq (hx.trans hz))

private theorem bv64_toNat_le_of_not_lt_v2 {x : BitVec 64} {c : Nat} (hc : c < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 c).toNat < x.toNat) : x.toNat ≤ c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h; exact Nat.le_of_not_lt h

private theorem wp_load32_v2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem sepArrayAt_split {α : Type} (stride : Nat)
    (elemAt : BitVec 64 → α → Mem 64 → Prop)
    (arrAt : BitVec 64 → List α → Mem 64 → Prop)
    (hNil : ∀ p, arrAt p [] = emp)
    (hCons : ∀ p x rest,
      arrAt p (x :: rest) = (elemAt p x ⋆ arrAt (p + BitVec.ofNat 64 stride) rest)) :
    ∀ {p : BitVec 64} (xs : List α) (i : Nat) (hi : i < xs.length),
      arrAt p xs =
        (elemAt (p + BitVec.ofNat 64 (stride * i)) (xs[i]'hi) ⋆
         (arrAt p (xs.take i) ⋆
          arrAt (p + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1))))
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p, x :: rest, 0, _ => by
      funext m
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_add, Nat.mul_one, hNil, hCons]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | p, x :: rest, i + 1, hi => by
      have ih := sepArrayAt_split stride elemAt arrAt hNil hCons
        (p := p + BitVec.ofNat 64 stride) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * i) =
          p + BitVec.ofNat 64 (stride * (i + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm stride, ← Nat.mul_succ]
      have h2 : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * (i + 1)) =
          p + BitVec.ofNat 64 (stride * (i + 1 + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm stride, ← Nat.mul_succ]
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons, hCons]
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
  have hsp := sepArrayAt_split 32 RaySampleAt RaySampleArrayAt (fun _ => rfl) (fun _ _ _ => rfl)
    (p := p) ss k.toNat hk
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

private theorem bv64_eq_2_of_le2 {op : BitVec 64} (hle : op.toNat ≤ 2)
    (hne0 : op ≠ 0#64) (hne1 : op ≠ 1#64) : op = 2#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
  change op.toNat = 2; omega

private theorem regop_bit_bad_iff {rc : BitVec 64} {P : Prop} (hrc : rc ≠ 1#64) (h : ¬ P) :
    rc = 1#64 ↔ P :=
  ⟨fun h0 => absurd h0 hrc, fun hp => absurd hp h⟩

private theorem regop_bit_ok_iff (op inA inB inC : BitVec 64) (rc : BitVec 64)
    (hA : inA.toNat ≤ 1) (hB : inB.toNat ≤ 1) (hC : inC.toNat ≤ 1)
    (hCase : (op = 0#64 ∧ ((rc = 1#64 ∧ inC = inA ||| inB) ∨ (rc = 6#64 ∧ inC ≠ inA ||| inB))) ∨
             (op = 1#64 ∧ ((rc = 1#64 ∧ inC = inA &&& inB) ∨ (rc = 6#64 ∧ inC ≠ inA &&& inB))) ∨
             (op = 2#64 ∧ ((rc = 1#64 ∧ inC = inA &&& (1#64 - inB)) ∨
                           (rc = 6#64 ∧ inC ≠ inA &&& (1#64 - inB))))) :
    rc = 1#64 ↔ op.toNat ≤ 2 ∧ inA.toNat ≤ 1 ∧ inB.toNat ≤ 1 ∧ inC.toNat ≤ 1 ∧
      decide (inC.toNat = 1) =
        regOpBitBool op.toNat (decide (inA.toNat = 1)) (decide (inB.toNat = 1)) := by
  rcases hCase with ⟨rfl, ⟨rfl, heq⟩ | ⟨rfl, hne⟩⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨rfl, hne⟩⟩ |
    ⟨rfl, ⟨rfl, heq⟩ | ⟨rfl, hne⟩⟩ <;>
  rcases bv64_bit_cases inA hA with rfl | rfl <;>
  rcases bv64_bit_cases inB hB with rfl | rfl <;>
  rcases bv64_bit_cases inC hC with rfl | rfl <;>
  first | exact absurd heq (by decide) | exact absurd rfl hne | (simp only [regOpBitBool]; decide)

public theorem brep_check_regop_bit_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckRegopBitSpec xs m Q X →
      Func.wp Γ brep_check_regop_bit.body xs m Q X := by
  dsimp [brep_check_regop_bit]
  rintro ⟨op, inA, inB, inC, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_check_regop_bit_body
  sym =>
    fsteps
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_bad_iff (by decide) fun h =>
          Nat.not_lt_of_ge h.1 (by exact (by assumption : (2 : BitVec 64).toNat < op.toNat))
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_bad_iff (by decide) fun h =>
          Nat.not_lt_of_ge h.2.1 (by exact (by assumption : (1 : BitVec 64).toNat < inA.toNat))
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_bad_iff (by decide) fun h =>
          Nat.not_lt_of_ge h.2.2.1 (by exact (by assumption : (1 : BitVec 64).toNat < inB.toNat))
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_bad_iff (by decide) fun h =>
          Nat.not_lt_of_ge h.2.2.2.1 (by exact (by assumption : (1 : BitVec 64).toNat < inC.toNat))
    · tactic => exact Or.inl rfl
    · tactic =>
        exact regop_bit_ok_iff op inA inB inC 1#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inl ⟨by assumption, Or.inl ⟨rfl, by assumption⟩⟩)
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_ok_iff op inA inB inC 6#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inl ⟨by assumption, Or.inr ⟨rfl, by assumption⟩⟩)
    · tactic => exact Or.inl rfl
    · tactic =>
        exact regop_bit_ok_iff op inA inB inC 1#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inr (Or.inl ⟨by assumption, Or.inl ⟨rfl, by assumption⟩⟩))
    · tactic => exact Or.inr rfl
    · tactic =>
        exact regop_bit_ok_iff op inA inB inC 6#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inr (Or.inl ⟨by assumption, Or.inr ⟨rfl, by assumption⟩⟩))
    · tactic => exact Or.inl rfl
    · tactic =>
        have hop2 := bv64_eq_2_of_le2 (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (by assumption) (by assumption)
        exact regop_bit_ok_iff op inA inB inC 1#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inr (Or.inr ⟨hop2, Or.inl ⟨rfl, by assumption⟩⟩))
    · tactic => exact Or.inr rfl
    · tactic =>
        have hop2 := bv64_eq_2_of_le2 (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (by assumption) (by assumption)
        exact regop_bit_ok_iff op inA inB inC 6#64
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption))
          (Or.inr (Or.inr ⟨hop2, Or.inr ⟨rfl, by assumption⟩⟩))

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
    · tactic => exact Or.inr rfl
    · tactic => intro h; exact absurd h (by decide)
    · tactic => exact Or.inr rfl
    · tactic => intro h; exact absurd h (by decide)
    ftactic =>
      have hopLe : op.toNat ≤ 2 := bv64_toNat_le_of_not_lt_v2 (by decide) (by assumption)
      have hPos : 0 < nSamples.toNat := nat_pos_of_toNat_eq_ne_v2 rfl (by assumption)
      have hNonEmpty : samples ≠ [] := fun h0 => by
        rw [h0] at hLen; exact Nat.ne_of_gt hPos hLen.symm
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
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => absurd hj (Nat.not_lt_zero _)⟩
      · rename_i ih hiLe hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < samples.length := hLen ▸ (by assumption)
              rcases raySampleArrayAt_loads hm i hiLt with
                ⟨hA32, hB32, hC32, hTr32, hWA32, hWB32, hWC32,
                 hLdA, hLdB, hLdC, hLdTr, hLdWA, hLdWB, hLdWC⟩
              let s := samples[i.toNat]'hiLt
              refine wp_load32_v2 hLdTr ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic => refine wp_load32_v2 hLdWA ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic => refine wp_load32_v2 hLdWB ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic => refine wp_load32_v2 hLdWC ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic => refine wp_load32_v2 hLdA ?_
            fsteps_nogrp
            ftactic => refine wp_load32_v2 hLdB ?_
            fsteps_nogrp
            ftactic => refine wp_load32_v2 hLdC ?_
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hBit; dsimp only [vals, Arg.val]
              intro rc hrc hiff
              rcases hrc with rfl | rfl
              · have hbitOk := hiff.mp rfl
                rw [bv32_zext64_toNat_v2 _ hA32, bv32_zext64_toNat_v2 _ hB32,
                  bv32_zext64_toNat_v2 _ hC32] at hbitOk
                have hTr1 : s.transverse = 1 :=
                  bv32_ofNat_eq_nat_v2 hTr32 (by decide) (by assumption)
                have hWA0 : s.infWindA = 0 :=
                  bv32_ofNat_eq_nat_v2 hWA32 (by decide) (by assumption)
                have hWB0 : s.infWindB = 0 :=
                  bv32_ofNat_eq_nat_v2 hWB32 (by decide) (by assumption)
                have hWC0 : s.infWindC = 0 :=
                  bv32_ofNat_eq_nat_v2 hWC32 (by decide) (by assumption)
                have hi1 := bv64_add1_toNat_v2 hiLt hLen56
                sym =>
                  fsteps_nogrp
                  · tactic => change samples.length - (i + 1#64).toNat < _; rw [hi1]
                              exact nat_sub_succ_lt_v2 hiLt
                  · tactic =>
                      refine ⟨rfl, by change (i + 1#64).toNat ≤ _; rw [hi1]; exact hiLt,
                        fun j hj hjL => ?_⟩
                      change j < (i + 1#64).toNat at hj; rw [hi1] at hj
                      by_cases hjEq : j = i.toNat
                      · subst hjEq
                        exact ⟨hTr1, hWA0, hWB0, hWC0, hbitOk.2.1,
                          hbitOk.2.2.1, hbitOk.2.2.2.1, hbitOk.2.2.2.2⟩
                      · exact hOkCur j (nat_lt_of_lt_succ_ne_v2 hj hjEq) hjL
              · sym =>
                  fsteps_nogrp
                  · tactic => exact Or.inr rfl
                  · tactic => intro h; exact absurd h (by decide)
          · tactic => exact Or.inl rfl
          · tactic =>
              intro _
              have hiEq : i.toNat = samples.length :=
                Nat.le_antisymm hiLe (Nat.le_of_not_lt (hLen ▸ (by assumption)))
              refine ⟨hopLe, hPos, hNonEmpty, fun s hs => ?_⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
              exact hOkCur j (hiEq.symm ▸ hj) hj

#assert_std3 brep_check_ray_samples_all_wp

/-! ## 3. `brep_check_bvh_cover_tree_wp` (`2`) -/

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
  have hsp := sepArrayAt_split 32 BvhCoverStepAt BvhCoverStepArrayAt
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) ss k.toNat hk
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
  refine ⟨hA, hB, hC0, hC1, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat)⟩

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
  have hsp := sepArrayAt_split 40 DisjointItemAt DisjointItemArrayAt
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) its k.toNat hk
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
  have hsp := sepArrayAt_split 64 (fun a n => BvhNodeAt a n surfs) (fun a => BvhNodeArrayAt a surfs)
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) ns k.toNat hk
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
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat)⟩

private theorem bv32_zext64_eq_v2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) :
    a = b := by
  have h1 := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_v2 _ ha, bv32_zext64_toNat_v2 _ hb] at h1; exact h1

private theorem wp_bvh_load_internal {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {bvh idx : BitVec 64} {fl lv rv : BitVec 32}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hFl : loadVal m i32 (bvh + idx * 64#64 + 56#64) = some fl)
    (hL : loadVal m i32 (bvh + idx * 64#64 + 48#64) = some lv)
    (hR : loadVal m i32 (bvh + idx * 64#64 + 52#64) = some rv)
    (hRet6 : Q (6#64, ()) m)
    (hk : fl &&& 1#32 = 0#32 →
      wp Γ Q X (k (BitVec.zeroExtend 64 lv, ()) (BitVec.zeroExtend 64 rv, ())) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (.var idx, .imm 64, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var bvh, .var p1.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var p2.1, .imm 56, ()) } fun p3 =>
       .load i32 (.var p3.1) fun ld1 =>
       .let_ { sig := [i32, i32], code := OpCode.and i32,
               args := (.var ld1, .imm 1, ()) } fun p4 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (.var p4.1, .imm 0, ()) } fun p5 =>
       .jnz (.var p5.1) (.ret (.imm 6, ()))
         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (.var idx, .imm 64, ()) } fun q1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var bvh, .var q1.1, ()) } fun q2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var q2.1, .imm 48, ()) } fun q3 =>
          .load i32 (.var q3.1) fun ld2 =>
          .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld2, ()) } fun pl =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (.var idx, .imm 64, ()) } fun r1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var bvh, .var r1.1, ()) } fun r2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var r2.1, .imm 52, ()) } fun r3 =>
          .load i32 (.var r3.1) fun ld3 =>
          .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld3, ()) } fun pr =>
          k pl pr)) m := by
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load32_v2 hFl ?_
    fsteps_nogrp
    ftactic => have hfl0 : fl &&& 1#32 = 0#32 := hc; refine wp_load32_v2 hL ?_
    fsteps_nogrp
    ftactic => refine wp_load32_v2 hR ?_
    fsteps_nogrp
    tactic => exact hk hfl0

private theorem wp_check_u32_zext_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx expected : BitVec 64} {stride off : Nat} {v : BitVec 32}
    {k : Expr Val Cont [i64]}
    (hLd : loadVal m i32 (base + idx * BitVec.ofNat 64 stride + BitVec.ofNat 64 off) = some v)
    (hRet6 : Q (6#64, ()) m)
    (hk : BitVec.zeroExtend 64 v = expected → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (.var idx, .imm stride, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var base, .var p1.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var p2.1, .imm off, ()) } fun p3 =>
       .load i32 (.var p3.1) fun ld =>
       .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld, ()) } fun vz =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (.var vz.1, .var expected, ()) } fun cmp =>
       .jnz (.var cmp.1) (.ret (.imm 6, ())) k) m := by
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load32_v2 hLd ?_
    fsteps_nogrp
    tactic => exact hk hc

private theorem bvh_inv_step {nodesA nodesB : List BvhNodeModel} {steps : List BvhCoverStepModel}
    {m : Mem 64} {k : BitVec 64} (hkLt : k.toNat < steps.length) (hSt56 : steps.length < 2 ^ 56)
    (hna : (steps[k.toNat]'hkLt).nodeA < nodesA.length)
    (hnb : (steps[k.toNat]'hkLt).nodeB < nodesB.length)
    (hDisjK : SetDisjoint3 (nodesA[(steps[k.toNat]'hkLt).nodeA]'hna).pointSet
      (nodesB[(steps[k.toNat]'hkLt).nodeB]'hnb).pointSet)
    (hOkCur : ∀ (j : Nat), j < k.toNat → ∀ (hjL : j < steps.length),
      let s := steps[j]'hjL
      ∃ (ha : s.nodeA < nodesA.length) (hb : s.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[s.nodeA]'ha).pointSet (nodesB[s.nodeB]'hb).pointSet) :
    m = m ∧ (k + 1#64).toNat ≤ steps.length ∧
    ∀ (j : Nat), j < (k + 1#64).toNat → ∀ (hjL : j < steps.length),
      let s := steps[j]'hjL
      ∃ (ha : s.nodeA < nodesA.length) (hb : s.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[s.nodeA]'ha).pointSet (nodesB[s.nodeB]'hb).pointSet := by
  have hk1 := bv64_add1_toNat_v2 hkLt hSt56
  refine ⟨rfl, hk1 ▸ hkLt, fun j hj hjL => ?_⟩
  rw [hk1] at hj
  by_cases hjEq : j = k.toNat
  · subst hjEq; exact ⟨hna, hnb, hDisjK⟩
  · exact hOkCur j (nat_lt_of_lt_succ_ne_v2 hj hjEq) hjL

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
    · tactic => exact Or.inr rfl
    · tactic => intro h; exact absurd h (by decide)
    · tactic => exact Or.inr rfl
    · tactic => intro h; exact absurd h (by decide)
    · tactic => exact Or.inr rfl
    · tactic => intro h; exact absurd h (by decide)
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
      have hStPos : 0 < steps.length := nat_pos_of_toNat_eq_ne_v2 hStLen.symm (by assumption)
      have hAPos : 0 < nodesA.length := nat_pos_of_bv64_ne_v2 (by assumption)
      have hBPos : 0 < nodesB.length := nat_pos_of_bv64_ne_v2 (by assumption)
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ steps.length ∧
          ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < steps.length),
            let s := steps[j]'hjL
            ∃ (ha : s.nodeA < nodesA.length) (hb : s.nodeB < nodesB.length),
              SetDisjoint3 (nodesA[s.nodeA]'ha).pointSet (nodesB[s.nodeB]'hb).pointSet)
        (μ := fun (k, ()) => steps.length - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun j hj _ => absurd hj (Nat.not_lt_zero _)⟩
      · rename_i ih hkLe hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < steps.length := hStLen ▸ (by assumption)
              rcases bvhCoverStepArrayAt_loads hmSteps k hkLt with
                ⟨hNa32, hNb32, hC032, hC132, hLdKind, hLdNa, hLdNb, hLdC0, hLdC1⟩
              let st := steps[k.toNat]'hkLt
              refine wp_load32_v2 hLdKind ?_
            fsteps_nogrp
            ftactic => refine wp_load32_v2 hLdNa ?_
            fsteps_nogrp
            ftactic => refine wp_load32_v2 hLdNb ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic =>
              have hna : st.nodeA < nodesA.length :=
                bv32_zext64_lt_mod_v2 hNa32 hA56 (by assumption)
              have hnb : st.nodeB < nodesB.length :=
                bv32_zext64_lt_mod_v2 hNb32 hB56 (by assumption)
              have hk1 := bv64_add1_toNat_v2 hkLt hSt56
            fsteps
            · -- BREP_COVER_LEAF (0)
              ftactic => refine wp_load32_v2 hLdC0 ?_
              fsteps_nogrp
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
              ftactic =>
                have hIdxLt : st.child0 < items.length :=
                  hItLen ▸ bv32_zext64_lt_of_not_le_v2 hC032 (by assumption)
                let idxBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
                have hIdxToNat : idxBv.toNat = st.child0 := bv32_zext64_toNat_v2 _ hC032
                rcases disjointItemArrayAt_loads hmItems idxBv (hIdxToNat.symm ▸ hIdxLt) with
                  ⟨hItA32, hItB32, hLdItA, hLdItB⟩
                refine wp_load32_v2 hLdItA ?_
              fsteps_nogrp
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
              ftactic => refine wp_load32_v2 hLdItB ?_
              fsteps_nogrp
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
              · tactic => change steps.length - (k + 1#64).toNat < _; rw [hk1]
                          exact nat_sub_succ_lt_v2 hkLt
              · tactic =>
                  have hEqA : (items[st.child0]'hIdxLt).nodeA = st.nodeA := by
                    simpa [hIdxToNat] using bv32_zext64_eq_v2 hItA32 hNa32 (by assumption)
                  have hEqB : (items[st.child0]'hIdxLt).nodeB = st.nodeB := by
                    simpa [hIdxToNat] using bv32_zext64_eq_v2 hItB32 hNb32 (by assumption)
                  obtain ⟨_, _, hDisjI⟩ :=
                    hItemsDisj (items[st.child0]'hIdxLt) (List.getElem_mem hIdxLt)
                  exact bvh_inv_step hkLt hSt56 hna hnb
                    (by simpa [hEqA, hEqB] using hDisjI) hOkCur
            · -- SPLIT_A (1) or SPLIT_B (2) or invalid
              ftactic => refine wp_load32_v2 hLdC0 ?_
              fsteps_nogrp
              ftactic => refine wp_load32_v2 hLdC1 ?_
              fsteps_nogrp
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
              ftactic =>
                have hC0Lt : st.child0 < k.toNat :=
                  bv32_zext64_lt_of_not_le_v2 hC032 (by assumption)
                have hC1Lt : st.child1 < k.toNat :=
                  bv32_zext64_lt_of_not_le_v2 hC132 (by assumption)
                have hC0St : st.child0 < steps.length := Nat.lt_trans hC0Lt hkLt
                have hC1St : st.child1 < steps.length := Nat.lt_trans hC1Lt hkLt
                let c0Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
                let c1Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child1)
                have hC0ToNat : c0Bv.toNat = st.child0 := bv32_zext64_toNat_v2 _ hC032
                have hC1ToNat : c1Bv.toNat = st.child1 := bv32_zext64_toNat_v2 _ hC132
                rcases bvhCoverStepArrayAt_loads hmSteps c0Bv (hC0ToNat.symm ▸ hC0St) with
                  ⟨hS0A32, hS0B32, _, _, _, hLdS0A, hLdS0B, _, _⟩
                rcases bvhCoverStepArrayAt_loads hmSteps c1Bv (hC1ToNat.symm ▸ hC1St) with
                  ⟨hS1A32, hS1B32, _, _, _, hLdS1A, hLdS1B, _, _⟩
                let naBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeA)
                let nbBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeB)
                have hNaToNat : naBv.toNat = st.nodeA := bv32_zext64_toNat_v2 _ hNa32
                have hNbToNat : nbBv.toNat = st.nodeB := bv32_zext64_toNat_v2 _ hNb32
              fsteps
              · -- SPLIT_A (kind == 1)
                ftactic =>
                  have hRet6 : Q (6#64, ()) m :=
                    hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
                  rcases bvhNodeArrayAt_loads hmNodesA naBv (hNaToNat.symm ▸ hna) with
                    ⟨hLA32, hRA32, hLdLA, hLdRA, hLdFlA⟩
                  refine wp_bvh_load_internal hLdFlA hLdLA hLdRA hRet6 fun hIntA0 =>
                    wp_check_u32_zext_eq (stride := 32) (off := 4) hLdS0A hRet6 fun hEqS0A =>
                    wp_check_u32_zext_eq (stride := 32) (off := 8) hLdS0B hRet6 fun hEqS0B =>
                    wp_check_u32_zext_eq (stride := 32) (off := 4) hLdS1A hRet6 fun hEqS1A =>
                    wp_check_u32_zext_eq (stride := 32) (off := 8) hLdS1B hRet6 fun hEqS1B => ?_
                fsteps_nogrp
                · tactic => change steps.length - (k + 1#64).toNat < _; rw [hk1]
                            exact nat_sub_succ_lt_v2 hkLt
                · tactic =>
                    have hIntA : (nodesA[st.nodeA]'hna).flags &&& 1#32 = 0#32 := by
                      simpa [hNaToNat] using hIntA0
                    obtain ⟨_, _, hCovA⟩ := hWfA st.nodeA hna hIntA
                    have hS0A : (steps[st.child0]'hC0St).nodeA =
                        (nodesA[st.nodeA]'hna).leftOrFirst := by
                      simpa [hC0ToNat, hNaToNat] using bv32_zext64_eq_v2 hS0A32 hLA32 hEqS0A
                    have hS0B : (steps[st.child0]'hC0St).nodeB = st.nodeB := by
                      simpa [hC0ToNat] using bv32_zext64_eq_v2 hS0B32 hNb32 hEqS0B
                    have hS1A : (steps[st.child1]'hC1St).nodeA =
                        (nodesA[st.nodeA]'hna).rightOrCnt := by
                      simpa [hC1ToNat, hNaToNat] using bv32_zext64_eq_v2 hS1A32 hRA32 hEqS1A
                    have hS1B : (steps[st.child1]'hC1St).nodeB = st.nodeB := by
                      simpa [hC1ToNat] using bv32_zext64_eq_v2 hS1B32 hNb32 hEqS1B
                    obtain ⟨_, _, hD0⟩ := hOkCur st.child0 hC0Lt hC0St
                    obtain ⟨_, _, hD1⟩ := hOkCur st.child1 hC1Lt hC1St
                    refine bvh_inv_step hkLt hSt56 hna hnb (fun pt hpA hpB => ?_) hOkCur
                    rcases hCovA pt hpA with hpL | hpR
                    · exact (by simpa [hS0A, hS0B] using hD0 : SetDisjoint3 _ _) pt hpL hpB
                    · exact (by simpa [hS1A, hS1B] using hD1 : SetDisjoint3 _ _) pt hpR hpB
              · -- SPLIT_B (kind == 2)
                ftactic =>
                  have hRet6 : Q (6#64, ()) m :=
                    hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
                  rcases bvhNodeArrayAt_loads hmNodesB nbBv (hNbToNat.symm ▸ hnb) with
                    ⟨hLB32, hRB32, hLdLB, hLdRB, hLdFlB⟩
                  refine wp_bvh_load_internal hLdFlB hLdLB hLdRB hRet6 fun hIntB0 =>
                    wp_check_u32_zext_eq (stride := 32) (off := 4) hLdS0A hRet6 fun hEqS0A =>
                    wp_check_u32_zext_eq (stride := 32) (off := 8) hLdS0B hRet6 fun hEqS0B =>
                    wp_check_u32_zext_eq (stride := 32) (off := 4) hLdS1A hRet6 fun hEqS1A =>
                    wp_check_u32_zext_eq (stride := 32) (off := 8) hLdS1B hRet6 fun hEqS1B => ?_
                fsteps_nogrp
                · tactic => change steps.length - (k + 1#64).toNat < _; rw [hk1]
                            exact nat_sub_succ_lt_v2 hkLt
                · tactic =>
                    have hIntB : (nodesB[st.nodeB]'hnb).flags &&& 1#32 = 0#32 := by
                      simpa [hNbToNat] using hIntB0
                    obtain ⟨_, _, hCovB⟩ := hWfB st.nodeB hnb hIntB
                    have hS0A : (steps[st.child0]'hC0St).nodeA = st.nodeA := by
                      simpa [hC0ToNat] using bv32_zext64_eq_v2 hS0A32 hNa32 hEqS0A
                    have hS0B : (steps[st.child0]'hC0St).nodeB =
                        (nodesB[st.nodeB]'hnb).leftOrFirst := by
                      simpa [hC0ToNat, hNbToNat] using bv32_zext64_eq_v2 hS0B32 hLB32 hEqS0B
                    have hS1A : (steps[st.child1]'hC1St).nodeA = st.nodeA := by
                      simpa [hC1ToNat] using bv32_zext64_eq_v2 hS1A32 hNa32 hEqS1A
                    have hS1B : (steps[st.child1]'hC1St).nodeB =
                        (nodesB[st.nodeB]'hnb).rightOrCnt := by
                      simpa [hC1ToNat, hNbToNat] using bv32_zext64_eq_v2 hS1B32 hRB32 hEqS1B
                    obtain ⟨_, _, hD0⟩ := hOkCur st.child0 hC0Lt hC0St
                    obtain ⟨_, _, hD1⟩ := hOkCur st.child1 hC1Lt hC1St
                    refine bvh_inv_step hkLt hSt56 hna hnb (fun pt hpA hpB => ?_) hOkCur
                    rcases hCovB pt hpB with hpL | hpR
                    · exact (by simpa [hS0A, hS0B] using hD0 : SetDisjoint3 _ _) pt hpA hpL
                    · exact (by simpa [hS1A, hS1B] using hD1 : SetDisjoint3 _ _) pt hpA hpR
              · tactic => exact Or.inr rfl
              · tactic => intro h; exact absurd h (by decide)
          · -- Loop exit: check steps[n_steps - 1].node_a == 0 && node_b == 0!
            ftactic =>
              have hkEq : k.toNat = steps.length :=
                Nat.le_antisymm hkLe (Nat.le_of_not_lt (hStLen ▸ (by assumption)))
              have hLastToNat := bv64_sub1_toNat_v2 hStLen.symm hStPos
              have hLastLt : steps.length - 1 < steps.length := Nat.sub_lt hStPos Nat.zero_lt_one
              rcases bvhCoverStepArrayAt_loads hmSteps (nSteps - 1#64)
                  (hLastToNat.symm ▸ hLastLt) with
                ⟨hLastA32, hLastB32, _, _, _, hLdLastA, hLdLastB, _, _⟩
              refine wp_load32_v2 hLdLastA ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            ftactic => refine wp_load32_v2 hLdLastB ?_
            fsteps_nogrp
            · tactic => exact Or.inr rfl
            · tactic => intro h; exact absurd h (by decide)
            · tactic => exact Or.inl rfl
            · tactic =>
                intro _
                have hLastA0 : (steps[steps.length - 1]'hLastLt).nodeA = 0 := by
                  have h0 : BitVec.ofNat 32
                      (steps[(nSteps - 1#64).toNat]'(hLastToNat.symm ▸ hLastLt)).nodeA =
                      0#32 := by assumption
                  simpa [hLastToNat] using bv32_ofNat_eq_nat_v2 hLastA32 (by decide) h0
                have hLastB0 : (steps[steps.length - 1]'hLastLt).nodeB = 0 := by
                  have h0 : BitVec.ofNat 32
                      (steps[(nSteps - 1#64).toNat]'(hLastToNat.symm ▸ hLastLt)).nodeB =
                      0#32 := by assumption
                  simpa [hLastToNat] using bv32_ofNat_eq_nat_v2 hLastB32 (by decide) h0
                obtain ⟨_, _, hDisjRoot⟩ := hOkCur (steps.length - 1) (hkEq.symm ▸ hLastLt) hLastLt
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
