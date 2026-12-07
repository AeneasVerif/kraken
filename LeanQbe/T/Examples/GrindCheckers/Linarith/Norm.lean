/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.FastInterp.DetBridgeLemmas

/-!
# `GrindCheckers.Linarith.Norm`: `O(1)` Hypothesis Normalization Lemmas

Compact `O(1)` normalization lemmas (`<= std3`) bridging user-facing linear and difference-logic
hypotheses directly into the canonical `hypsHoldK` / `orderHypsHoldK` normal form checked by
the Lean kernel in linear `O(|problem|)` time.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Lean.Grind

private theorem add_le_zero_of_le {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b : α} (h : a ≤ b) :
    a - b ≤ 0 := by
  have h1 := (OrderedAdd.add_le_left_iff (-b)).mp h
  rw [AddCommGroup.add_neg_cancel, ← AddCommGroup.sub_eq_add_neg] at h1
  exact h1

private theorem add_lt_zero_of_lt {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b : α} (h : a < b) :
    a - b < 0 := by
  have h1 := (OrderedAdd.add_lt_left_iff (-b)).mp h
  rw [AddCommGroup.add_neg_cancel, ← AddCommGroup.sub_eq_add_neg] at h1
  exact h1

/-- Normalize `(3 : Int) • a ≤ (2 : Int) • b + c` to `LFK1` `≤ 0` term order in `O(1)`. -/
public theorem lfk_norm_le_3_2_1 {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b c : α}
    (h : (3 : Int) • a ≤ (2 : Int) • b + c) :
    (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) ≤ 0 := by
  have h1 := add_le_zero_of_le h
  have h2 : (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) =
      (3 : Int) • a - ((2 : Int) • b + c) := by
    rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, IntModule.neg_zsmul, IntModule.one_zsmul,
      AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
  rw [h2]; exact h1

/-- Normalize `(3 : Int) • a < (2 : Int) • b + c` to `LFK1` `< 0` term order in `O(1)`. -/
public theorem lfk_norm_lt_3_2_1 {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b c : α}
    (h : (3 : Int) • a < (2 : Int) • b + c) :
    (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) < 0 := by
  have h1 := add_lt_zero_of_lt h
  have h2 : (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) =
      (3 : Int) • a - ((2 : Int) • b + c) := by
    rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, IntModule.neg_zsmul, IntModule.one_zsmul,
      AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
  rw [h2]; exact h1

/-- Normalize `p • a ≤ q • b` to `LFK1` `≤ 0` term order in `O(1)`. -/
public theorem lfk_norm_le_pq {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {p q : Int} {a b : α}
    (h : p • a ≤ q • b) :
    p • a + ((-q) • b + 0) ≤ 0 := by
  have h1 := add_le_zero_of_le h
  rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, ← AddCommGroup.sub_eq_add_neg]
  exact h1

/-- Normalize `p • a < q • b` to `LFK1` `< 0` term order in `O(1)`. -/
public theorem lfk_norm_lt_pq {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {p q : Int} {a b : α}
    (h : p • a < q • b) :
    p • a + ((-q) • b + 0) < 0 := by
  have h1 := add_lt_zero_of_lt h
  rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, ← AddCommGroup.sub_eq_add_neg]
  exact h1

/-- Normalize `a ≤ b - n` to `a ≤ b + Int.cast (-n)` for `ORD1` on `Int`. -/
public theorem ord_norm_le_sub_int {a b n : Int} (h : a ≤ b - n) :
    a ≤ b + @Int.cast Int Ring.intCast (-n) := by
  have heq : @Int.cast Int Ring.intCast (-n) = -n := rfl
  rw [heq, ← Int.sub_eq_add_neg]
  exact h

/-- Normalize `a ≤ b + k` to `a ≤ b + Int.cast k` for `ORD1` on `Int`. -/
public theorem ord_norm_le_add_int {a b k : Int} (h : a ≤ b + k) :
    a ≤ b + @Int.cast Int Ring.intCast k := h

/-! ## Computable `Spec6At` Witnesses & `FastInterp` Bridges (`<= std3`) -/

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.FastInterp
open Lean.Grind.Linarith

/-- Zero-output arena domain alias for `FastInterp` callers. -/
public abbrev lfkCanon3Dom (workLen : Nat) : NativeDom := lfkDom workLen

/-- Zero-output arena domain alias for `FastInterp` callers. -/
public abbrev orderCanon3Dom (workLen : Nat) : NativeDom := orderDom workLen

/-- Decidable domain witness helper for `lfkCanon3Dom` / `lfkDom`. -/
public theorem lfkCanon3Dom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    lfkCanon3Dom w #[a, b] = true :=
  nativeArenaDom_buf2Work_of_le h

/-- Decidable domain witness helper for `orderCanon3Dom` / `orderDom`. -/
public theorem orderCanon3Dom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    orderCanon3Dom w #[a, b] = true :=
  nativeArenaDom_buf2Work_of_le h

/-- Membership of `lfk_check_bytes` in `lfkUnit.mod.fns`. -/
public theorem lfk_check_bytes_mem : lfk_check_bytes ∈ lfkUnit.mod.fns := by
  simp [lfkUnit, lfkModule, lfkFns, lfkCore_fns]

/-- Membership of `order_check_unsat_bytes` in `orderUnit.mod.fns`. -/
public theorem order_check_unsat_bytes_mem : order_check_unsat_bytes ∈ orderUnit.mod.fns := by
  simp [orderUnit, ordC0_module, ordC0_fns]

/-- Computable-entry zero-output `Spec6At` for `lfk_check_bytes` (`<= std3`). -/
public theorem lfkSpec6At (workLen : Nat) :
    Spec6At lfkUnit.env lfkUnit.mod lfk_check_bytes
      (fun bs1 bs2 n' => n' = workLen ∧ lfkCanon3Dom workLen #[bs1, bs2] = true)
      (fun bs1 bs2 _ rc _ => lfkPost #[bs1, bs2] ⟨rc, #[]⟩) :=
  Spec6At.ofNativeAbiBuf2WorkAtFn lfk_check_bytes_mem rfl (lfk_callSpec workLen)

/-- Computable-entry zero-output `Spec6At` for `order_check_unsat_bytes` (`<= std3`). -/
public theorem orderSpec6At (workLen : Nat) :
    Spec6At orderUnit.env orderUnit.mod order_check_unsat_bytes
      (fun bs1 bs2 n' => n' = workLen ∧ orderCanon3Dom workLen #[bs1, bs2] = true)
      (fun bs1 bs2 _ rc _ => orderPost #[bs1, bs2] ⟨rc, #[]⟩) :=
  Spec6At.ofNativeAbiBuf2WorkAtFn order_check_unsat_bytes_mem rfl (order_callSpec workLen)

/-- **Top-level `FastInterp` (`Pack64` + `LimbKernel`) `LFK1` soundness (`<= std3`)**:
Directly connects `runFastInterpPackedRc` on `lfkUnit` to `False` via `hypsHoldK`. -/
public theorem lfk_unsat_sound_fastinterp {workLen : Nat} {P : FastInterp.Prog}
    (hc : FastInterp.compile lfkUnit.mod = .ok P)
    (prob cert : SizedBytes)
    (hdom : lfkCanon3Dom workLen #[prob.toList, cert.toList] = true)
    (hFit : (ByteArray.mk prob.toList.toArray).size +
      (ByteArray.mk cert.toList.toArray).size + workLen < USize.size)
    (hrc :
      (let V := Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc
       runFastInterpPackedRc V V.pack64
         ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit) = 1)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  obtain ⟨_, _, _, _, hpost⟩ := runFastInterpPackedRc_post
    (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc)
    (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc).pack64
    ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit
  change lfkPost #[prob.toList, cert.toList]
    ⟨(runFastInterpPackedRc
        (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc)
        (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem (lfkSpec6At workLen) hc).pack64
        ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).toBitVec,
        #[]⟩ at hpost
  exact lfk_unsat_sound (prob := prob) (cert := cert) (outs := #[])
    (by simpa [sizedInputs] using hpost) (congrArg UInt64.toBitVec hrc) ctx hhyps

/-- **Top-level `FastInterp` (`Pack64`) `ORD1` direct solver soundness (`<= std3`)**:
Directly connects `runFastInterpPackedRc` on `orderUnit` to `False` via `orderHypsHoldK`. -/
public theorem order_neg_cycle_sound_fastinterp {workLen : Nat} {P : FastInterp.Prog}
    (hc : FastInterp.compile orderUnit.mod = .ok P)
    (prob aux : SizedBytes)
    (hdom : orderCanon3Dom workLen #[prob.toList, aux.toList] = true)
    (hFit : (ByteArray.mk prob.toList.toArray).size +
      (ByteArray.mk aux.toList.toArray).size + workLen < USize.size)
    (hrc :
      (let V := Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
         (orderSpec6At workLen) hc
       runFastInterpPackedRc V V.pack64
         ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit) = 1)
    {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α]
    (ctx : Context α)
    (hhyps : orderHypsHoldK ctx prob.n) : False := by
  obtain ⟨_, _, _, _, hpost⟩ := runFastInterpPackedRc_post
    (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem (orderSpec6At workLen) hc)
    (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
      (orderSpec6At workLen) hc).pack64
    ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit
  change orderPost #[prob.toList, aux.toList]
    ⟨(runFastInterpPackedRc
        (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
          (orderSpec6At workLen) hc)
        (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
          (orderSpec6At workLen) hc).pack64
        ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).toBitVec, #[]⟩ at hpost
  exact order_neg_cycle_sound (prob := prob) (aux := aux) (outs := #[])
    (by simpa [sizedInputs] using hpost) (congrArg UInt64.toBitVec hrc) ctx hhyps

end LeanQbe.T.Examples.GrindCheckers.Linarith
