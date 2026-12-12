/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Lemmas

/-!
# `OptOp` Single-Step Simulation for `Accel/FromRB64` (`FromRB64OptSim`)

Forward simulation for the supported `OptOp` instructions (`cmp`, `cmpi`, `subi`, `subizw`,
`muli`, `mulizw`, `negzw`) lowered into `LQB0` bytecode.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

private theorem u8_cases_lt6 (o : UInt8) (h : o.toNat < 6) :
    o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 := by
  have hn : o.toNat = 0 ∨ o.toNat = 1 ∨ o.toNat = 2 ∨
      o.toNat = 3 ∨ o.toNat = 4 ∨ o.toNat = 5 := by omega
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5
  · exact .inl (UInt8.toNat_inj.mp h0)
  · exact .inr (.inl (UInt8.toNat_inj.mp h1))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h2)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h3))))
  · exact .inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h4)))))
  · exact .inr (.inr (.inr (.inr (.inr (UInt8.toNat_inj.mp h5)))))

private theorem u8_cases_6_10 (o : UInt8) (h1 : 6 ≤ o.toNat) (h2 : o.toNat < 10) :
    o = 6 ∨ o = 7 ∨ o = 8 ∨ o = 9 := by
  have hn : o.toNat = 6 ∨ o.toNat = 7 ∨ o.toNat = 8 ∨ o.toNat = 9 := by omega
  rcases hn with h6 | h7 | h8 | h9
  · exact .inl (UInt8.toNat_inj.mp h6)
  · exact .inr (.inl (UInt8.toNat_inj.mp h7))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h8)))
  · exact .inr (.inr (.inr (UInt8.toNat_inj.mp h9)))

private def signedCmpTail (o : CmpCode) (d ra rb t0 t1 : Nat) : List Instr0 :=
  match o with
  | 6 => [mkBin opCslt d ra rb]
  | 7 => [mkBin opCslt t0 rb ra, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | 8 => [mkBin opCslt d rb ra]
  | 9 => [mkBin opCslt t0 ra rb, mkConstLo t1 1, mkBin opBxor d t0 t1]
  | _ => []

private theorem evalCmpBool_eq_u64 (o : CmpCode) (a b : UInt64) :
    (evalCmpBool o 0 a b) =
      match o with
      | 0 => a == b
      | 1 => a != b
      | 2 => a < b
      | 3 => a ≤ b
      | 4 => b < a
      | 5 => b ≤ a
      | 6 => a.toInt64 < b.toInt64
      | 7 => a.toInt64 ≤ b.toInt64
      | 8 => b.toInt64 < a.toInt64
      | 9 => b.toInt64 ≤ a.toInt64
      | _ => false := by
  have hs0 : ∀ x : UInt64, sext64 0 x = x.toInt64 := fun x => by simp [sext64]
  unfold evalCmpBool
  split <;> simp [hs0]

private theorem evalCmp_lt6_eq (o : CmpCode) (w : Width) (a b : UInt64)
    (ho6 : o.toNat < 6) :
    evalCmp o w.shift a b = evalCmp o 0 a b := by
  rcases u8_cases_lt6 o ho6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalCmp, evalCmpBool]

private theorem evalCmp_sext_eq (o : CmpCode) (w : Width) (a b : UInt64)
    (ho6 : 6 ≤ o.toNat) (ho10 : o.toNat < 10) :
    evalCmp o w.shift a b =
      evalCmp o 0 (sext64 w.shift a).toUInt64 (sext64 w.shift b).toUInt64 := by
  have h1 : ∀ x : UInt64, sext64 0 (sext64 w.shift x).toUInt64 = sext64 w.shift x := by
    intro x; simp [sext64]
  rcases u8_cases_6_10 o ho6 ho10 with rfl | rfl | rfl | rfl <;>
    simp [evalCmp, evalCmpBool, h1]

private theorem reach_cmp_unsigned {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {o : CmpCode} (d ra rb t0 t1 : Nat) {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (ho : o.toNat < 6)
    (hemit : emitCmp64 o d ra rb t0 t1 = some chunk)
    (hslice : LqbSliceAt fn.code st.pc chunk)
    (hd : d < fn.numRegs) (ha : ra < fn.numRegs) (hb : rb < fn.numRegs)
    (ht0 : t0 < fn.numRegs) (ht1 : t1 < fn.numRegs) (htne : t0 ≠ t1)
    (hrlen : st.regs.length = fn.numRegs)
    {va vb : UInt64} (hva : nthNat st.regs ra = va.toNat)
    (hvb : nthNat st.regs rb = vb.toNat) :
    ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      lr'.length = fn.numRegs ∧
      nthNat lr' d = (evalCmp o 0 va vb).toNat ∧
      (∀ i, i ≠ d → i ≠ t0 → i ≠ t1 → nthNat lr' i = nthNat st.regs i) := by
  have hcmpeq : ∀ x y : UInt64,
      (if Nat.beq x.toNat y.toNat then 1 else 0) =
        (if x == y then (1 : UInt64) else 0).toNat := by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · have hne : x.toNat ≠ y.toNat := fun he => h (UInt64.toNat_inj.mp he)
      simp [h, hne]
  have hcmplt : ∀ x y : UInt64,
      (if Nat.ble (x.toNat + 1) y.toNat then 1 else 0) =
        (if x < y then (1 : UInt64) else 0).toNat := by
    intro x y
    have hiff : x < y ↔ x.toNat < y.toNat := Iff.rfl
    by_cases h : x.toNat < y.toNat
    · have hle : x.toNat + 1 ≤ y.toNat := by omega
      simp [hiff.mpr h, Nat.ble_eq, hle]
    · have hgt : ¬ (x.toNat + 1 ≤ y.toNat) := by omega
      simp [show ¬ (x < y) from fun hc => h (hiff.mp hc), Nat.ble_eq, hgt]
  have hxor1 : ∀ p : Bool, Nat.xor (if p then 1 else 0) 1 % u64Mod = if !p then 1 else 0 := by
    intro p; cases p <;> decide
  have hle_iff : ∀ x y : UInt64, (x ≤ y) ↔ ¬ (y < x) := fun x y => by
    change x.toNat ≤ y.toNat ↔ ¬ (y.toNat < x.toNat); omega
  have h1step_neg : ∀ (opC : Nat) (x y : Nat) (p : Bool),
      opKind opC = .binOp →
      evalBinOp opC (nthNat st.regs x % u64Mod) (nthNat st.regs y % u64Mod) =
        (if p then 1 else 0) →
      x < fn.numRegs → y < fn.numRegs →
      LqbSliceAt fn.code st.pc [mkBin opC t0 x y, mkConstLo t1 1, mkBin opBxor d t0 t1] →
      ∃ lr',
        LqbReachIn m 3 st { st with pc := st.pc + 3, regs := lr' } ∧
        lr'.length = fn.numRegs ∧
        nthNat lr' d = (if !p then (1 : UInt64) else 0).toNat ∧
        (∀ i, i ≠ d → i ≠ t0 → i ≠ t1 → nthNat lr' i = nthNat st.regs i) := by
    intro opC x y p hopC hev hx hy hsl
    have hi0 : getInstr? fn.code st.pc = some (mkBin opC t0 x y) := by
      simpa using hsl 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkConstLo t1 1) := by
      simpa using hsl 1 (by simp)
    have hi2 : getInstr? fn.code (st.pc + 2) = some (mkBin opBxor d t0 t1) := by
      simpa using hsl 2 (by simp)
    have s1 := reach_bin hfn hi0 hopC ht0 hx hy
    rw [hev] at s1
    let r1 := setNat st.regs t0 (if p then 1 else 0)
    have s2 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
        { st with pc := st.pc + 2, regs := setNat r1 t1 1 } := by
      simpa [u32Mod, Nat.add_assoc] using
        reach_constLo (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 ht1
    let r2 := setNat r1 t1 1
    have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
      hfn hi2 rfl hd ht0 ht1
    have hlt0 : nthNat r2 t0 % u64Mod = if p then 1 else 0 := by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm htne), nthNat_setNat_eq _ _ _ (by omega)]
      cases p <;> decide
    have hlt1 : nthNat r2 t1 % u64Mod = 1 := by
      rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega)]; decide
    have hevx : evalBinOp opBxor (nthNat r2 t0 % u64Mod) (nthNat r2 t1 % u64Mod) =
        (if !p then (1 : UInt64) else 0).toNat := by
      simp only [evalBinOp, hlt0, hlt1, hxor1]; cases p <;> rfl
    rw [hevx] at s3
    refine ⟨setNat r2 d (if !p then (1 : UInt64) else 0).toNat,
      by simpa [Nat.add_assoc] using (s1.trans s2).trans s3,
      by simp [r2, r1, setNat_length, hrlen],
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega),
      fun i h1i h2i h3i => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), nthNat_setNat_ne _ _ _ _ (Ne.symm h3i),
      nthNat_setNat_ne _ _ _ _ (Ne.symm h2i)]
  rcases u8_cases_lt6 o ho with rfl | rfl | rfl | rfl | rfl | rfl
  · cases hemit
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCeq d ra rb) := by
      simpa using hslice 0 (by simp)
    refine ⟨_, reach_bin hfn hi0 rfl hd ha hb, by rw [setNat_length]; exact hrlen, ?_,
      fun i h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hva, hvb, u64_toNat_mod, u64_toNat_mod]
    simpa [evalBinOp, evalCmp, evalCmpBool_eq_u64, u64_toNat_mod] using hcmpeq va vb
  · cases hemit
    have hev1 : evalBinOp opCeq (nthNat st.regs ra % u64Mod) (nthNat st.regs rb % u64Mod) =
        if (va == vb) = true then 1 else 0 := by
      rw [hva, hvb, u64_toNat_mod, u64_toNat_mod]
      simp only [evalBinOp, u64_toNat_mod]
      by_cases h : va = vb
      · subst h; simp
      · have hne : va.toNat ≠ vb.toNat := fun he => h (UInt64.toNat_inj.mp he)
        simp [h, hne]
    have hres := h1step_neg opCeq ra rb (va == vb) rfl hev1 ha hb hslice
    simpa [evalCmp, evalCmpBool_eq_u64, bne] using hres
  · cases hemit
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCult d ra rb) := by
      simpa using hslice 0 (by simp)
    refine ⟨_, reach_bin hfn hi0 rfl hd ha hb, by rw [setNat_length]; exact hrlen, ?_,
      fun i h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hva, hvb, u64_toNat_mod, u64_toNat_mod]
    simpa [evalBinOp, evalCmp, evalCmpBool_eq_u64, u64_toNat_mod] using hcmplt va vb
  · cases hemit
    have hev3 : evalBinOp opCult (nthNat st.regs rb % u64Mod) (nthNat st.regs ra % u64Mod) =
        if decide (vb < va) = true then 1 else 0 := by
      rw [hva, hvb, u64_toNat_mod, u64_toNat_mod]
      simp only [evalBinOp, u64_toNat_mod]
      have h := hcmplt vb va
      by_cases hlt : vb < va <;> simp [hlt] at h ⊢ <;> exact h
    have hres := h1step_neg opCult rb ra (decide (vb < va)) rfl hev3 hb ha hslice
    have hconv : (!decide (vb < va)) = decide (va ≤ vb) := by
      by_cases h : vb < va <;> simp [h, hle_iff]
    simpa [evalCmp, evalCmpBool_eq_u64, hconv] using hres
  · cases hemit
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCult d rb ra) := by
      simpa using hslice 0 (by simp)
    refine ⟨_, reach_bin hfn hi0 rfl hd hb ha, by rw [setNat_length]; exact hrlen, ?_,
      fun i h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hva, hvb, u64_toNat_mod, u64_toNat_mod]
    simpa [evalBinOp, evalCmp, evalCmpBool_eq_u64, u64_toNat_mod] using hcmplt vb va
  · cases hemit
    have hev5 : evalBinOp opCult (nthNat st.regs ra % u64Mod) (nthNat st.regs rb % u64Mod) =
        if decide (va < vb) = true then 1 else 0 := by
      rw [hva, hvb, u64_toNat_mod, u64_toNat_mod]
      simp only [evalBinOp, u64_toNat_mod]
      have h := hcmplt va vb
      by_cases hlt : va < vb <;> simp [hlt] at h ⊢ <;> exact h
    have hres := h1step_neg opCult ra rb (decide (va < vb)) rfl hev5 ha hb hslice
    have hconv : (!decide (va < vb)) = decide (vb ≤ va) := by
      by_cases h : va < vb <;> simp [h, hle_iff]
    simpa [evalCmp, evalCmpBool_eq_u64, hconv] using hres

private theorem reach_cmp_signed_tail {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {o : CmpCode} (d ra rb t0 t1 : Nat)
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (ho6 : 6 ≤ o.toNat) (ho10 : o.toNat < 10)
    (hd : d < fn.numRegs) (ha : ra < fn.numRegs) (hb : rb < fn.numRegs)
    (ht0 : t0 < fn.numRegs) (ht1 : t1 < fn.numRegs) (htne : t0 ≠ t1)
    (hrlen : st.regs.length = fn.numRegs)
    {va vb : UInt64} (hva : nthNat st.regs ra = va.toNat)
    (hvb : nthNat st.regs rb = vb.toNat)
    (hslice : LqbSliceAt fn.code st.pc (signedCmpTail o d ra rb t0 t1)) :
    let body := signedCmpTail o d ra rb t0 t1
    ∃ lr',
      LqbReachIn m body.length st { st with pc := st.pc + body.length, regs := lr' } ∧
      lr'.length = fn.numRegs ∧
      nthNat lr' d = (evalCmp o 0 va vb).toNat ∧
      (∀ i, i ≠ d → i ≠ t0 → i ≠ t1 → nthNat lr' i = nthNat st.regs i) := by
  have hxor1 : ∀ p : Bool, Nat.xor (if p then 1 else 0) 1 % u64Mod = if !p then 1 else 0 := by
    intro p; cases p <;> decide
  have hle_iff : ∀ x y : Int64, (x ≤ y) ↔ ¬ (y < x) := fun x y => by
    rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]; omega
  have hstep_neg : ∀ (x y : Nat) (vx vy : UInt64),
      x < fn.numRegs → y < fn.numRegs →
      nthNat st.regs x = vx.toNat → nthNat st.regs y = vy.toNat →
      LqbSliceAt fn.code st.pc [mkBin opCslt t0 x y, mkConstLo t1 1, mkBin opBxor d t0 t1] →
      ∃ lr',
        LqbReachIn m 3 st { st with pc := st.pc + 3, regs := lr' } ∧
        lr'.length = fn.numRegs ∧
        nthNat lr' d = (if vy.toInt64 ≤ vx.toInt64 then (1 : UInt64) else 0).toNat ∧
        (∀ i, i ≠ d → i ≠ t0 → i ≠ t1 → nthNat lr' i = nthNat st.regs i) := by
    intro x y vx vy hx hy hvx hvy hsl
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCslt t0 x y) := by
      simpa using hsl 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkConstLo t1 1) := by
      simpa using hsl 1 (by simp)
    have hi2 : getInstr? fn.code (st.pc + 2) = some (mkBin opBxor d t0 t1) := by
      simpa using hsl 2 (by simp)
    have s1 := reach_bin hfn hi0 rfl ht0 hx hy
    have hev1 : evalBinOp opCslt (nthNat st.regs x % u64Mod) (nthNat st.regs y % u64Mod) =
        if decide (vx.toInt64 < vy.toInt64) then 1 else 0 := by
      rw [hvx, hvy, u64_toNat_mod, u64_toNat_mod]
      simpa [evalBinOp] using cslt64_eq_slt vx vy
    rw [hev1] at s1
    let r1 := setNat st.regs t0 (if decide (vx.toInt64 < vy.toInt64) then 1 else 0)
    have s2 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
        { st with pc := st.pc + 2, regs := setNat r1 t1 1 } := by
      simpa [u32Mod, Nat.add_assoc] using
        reach_constLo (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 ht1
    let r2 := setNat r1 t1 1
    have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
      hfn hi2 rfl hd ht0 ht1
    have hlt0 : nthNat r2 t0 % u64Mod = if decide (vx.toInt64 < vy.toInt64) then 1 else 0 := by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm htne), nthNat_setNat_eq _ _ _ (by omega)]
      by_cases h : vx.toInt64 < vy.toInt64 <;> simp [h] <;> decide
    have hlt1 : nthNat r2 t1 % u64Mod = 1 := by
      rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega)]; decide
    have hevx : evalBinOp opBxor (nthNat r2 t0 % u64Mod) (nthNat r2 t1 % u64Mod) =
        (if vy.toInt64 ≤ vx.toInt64 then (1 : UInt64) else 0).toNat := by
      simp only [evalBinOp, hlt0, hlt1, hxor1]
      by_cases h : vx.toInt64 < vy.toInt64
      · simp [h, hle_iff]
      · simp [h, hle_iff]
    rw [hevx] at s3
    refine ⟨setNat r2 d (if vy.toInt64 ≤ vx.toInt64 then (1 : UInt64) else 0).toNat,
      by simpa [Nat.add_assoc] using (s1.trans s2).trans s3,
      by simp [r2, r1, setNat_length, hrlen],
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega),
      fun i h1i h2i h3i => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), nthNat_setNat_ne _ _ _ _ (Ne.symm h3i),
      nthNat_setNat_ne _ _ _ _ (Ne.symm h2i)]
  rcases u8_cases_6_10 o ho6 ho10 with rfl | rfl | rfl | rfl
  · simp only [signedCmpTail] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCslt d ra rb) := by
      simpa using hslice 0 (by simp)
    refine ⟨_, reach_bin hfn hi0 rfl hd ha hb, by rw [setNat_length]; exact hrlen, ?_,
      fun i h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hva, hvb, u64_toNat_mod, u64_toNat_mod]
    simp only [evalBinOp, evalCmp, evalCmpBool_eq_u64, cslt64_eq_slt]
    by_cases h : va.toInt64 < vb.toInt64 <;> simp [h]
  · simp only [signedCmpTail] at hslice ⊢
    simpa [evalCmp, evalCmpBool_eq_u64] using hstep_neg rb ra vb va hb ha hvb hva hslice
  · simp only [signedCmpTail] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkBin opCslt d rb ra) := by
      simpa using hslice 0 (by simp)
    refine ⟨_, reach_bin hfn hi0 rfl hd hb ha, by rw [setNat_length]; exact hrlen, ?_,
      fun i h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hva, hvb, u64_toNat_mod, u64_toNat_mod]
    simp only [evalBinOp, evalCmp, evalCmpBool_eq_u64, cslt64_eq_slt]
    by_cases h : vb.toInt64 < va.toInt64 <;> simp [h]
  · simp only [signedCmpTail] at hslice ⊢
    simpa [evalCmp, evalCmpBool_eq_u64] using hstep_neg ra rb va vb ha hb hva hvb hslice

private theorem regsRel_of_cmp {ns : Nat} {frame : List UInt64} {regs lr' : List Nat}
    {d : Slot} {v : UInt64}
    (hregs : RegsRel ns frame regs)
    (hlen : lr'.length = ns + 3)
    (hdst : nthNat lr' d.toNat = v.toNat)
    (hoth : ∀ i, i < ns → i ≠ d.toNat → nthNat lr' i = nthNat regs i) :
    RegsRel ns (AVM.frameSet frame d v) lr' := by
  refine ⟨by simp [AVM.frameSet, hregs.1], hlen, fun i hi => ?_⟩
  by_cases hid : i = d.toNat
  · subst hid
    rw [hdst]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, hregs.1, hi]
  · rw [hoth i hi hid, hregs.2.2 i hi]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hid)]

private theorem emitCmp64_signed_eq (o : CmpCode) (d ra rb t0 t1 : Nat)
    (ho6 : 6 ≤ o.toNat) (ho10 : o.toNat < 10) :
    emitCmp64 o d ra rb t0 t1 = some (signedCmpTail o d ra rb t0 t1) := by
  rcases u8_cases_6_10 o ho6 ho10 with rfl | rfl | rfl | rfl <;>
    simp [emitCmp64, signedCmpTail]

private theorem lowerOptOp_cmp_sim {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {s : AVM.State} {st : ExecState} {o : CmpCode} {d a b : Slot} {w : Width}
    {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat) (ho10 : o.toNat < 10)
    (hl : lowerOptOp fn.numSlots.toNat (.cmp o d a b w) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) :
    ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      RegsRel fn.numSlots.toNat
        (AVM.frameSet s.frame d
          (evalCmp o w.shift (AVM.frameGet s.frame a) (AVM.frameGet s.frame b))) lr' := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have ht2 : ns + 2 < fn0.numRegs := by omega
  unfold lowerOptOp at hl
  by_cases ho6 : o.toNat < 6
  · simp only [ho6, ↓reduceIte] at hl
    obtain ⟨lr', hreach, hlrlen, hdst, hoth⟩ :=
      reach_cmp_unsigned d.toNat a.toNat b.toNat ns (ns + 1) hfn ho6 hl hslice
        (by omega) (by omega) (by omega) ht0 ht1 (by omega) hrlen
        (hregs.2.2 a.toNat ha) (hregs.2.2 b.toNat hb)
    refine ⟨lr', hreach, regsRel_of_cmp hregs (by omega) ?_ (fun i hi hne =>
      hoth i hne (by omega) (by omega))⟩
    rw [evalCmp_lt6_eq o w _ _ ho6]; exact hdst
  · simp only [ho6, ho10, ↓reduceIte] at hl
    have ho6ge : 6 ≤ o.toNat := by omega
    have hsh64 : w.shift.toNat < 64 := by cases w <;> decide
    by_cases hsh0 : (w.shift.toNat == 0) = true
    · simp only [hsh0, ↓reduceIte] at hl
      have hws0 : w.shift = 0 := UInt8.toNat_inj.mp (beq_iff_eq.mp hsh0)
      rw [emitCmp64_signed_eq o d.toNat a.toNat b.toNat ns (ns + 1) ho6ge ho10] at hl
      have hcheq : chunk = signedCmpTail o d.toNat a.toNat b.toNat ns (ns + 1) :=
        (Option.some.inj hl).symm
      rw [hcheq] at hslice ⊢
      obtain ⟨lr', hreach, hlrlen, hdst, hoth⟩ :=
        reach_cmp_signed_tail d.toNat a.toNat b.toNat ns (ns + 1) hfn ho6ge ho10
          (by omega) (by omega) (by omega) ht0 ht1 (by omega) hrlen
          (hregs.2.2 a.toNat ha) (hregs.2.2 b.toNat hb) hslice
      refine ⟨lr', hreach, regsRel_of_cmp hregs (by omega) ?_ (fun i hi hne =>
        hoth i hne (by omega) (by omega))⟩
      rw [hws0]; exact hdst
    · simp only [hsh0] at hl
      rw [emitCmp64_signed_eq o d.toNat ns (ns + 1) (ns + 2) (ns + 2) ho6ge ho10] at hl
      dsimp only at hl
      have hcheq : chunk =
          emitSext ns a.toNat (ns + 2) w.shift.toNat ++
          emitSext (ns + 1) b.toNat (ns + 2) w.shift.toNat ++
          signedCmpTail o d.toNat ns (ns + 1) ns (ns + 1) := by
        rcases u8_cases_6_10 o ho6ge ho10 with rfl | rfl | rfl | rfl <;>
          (simp only [signedCmpTail] at hl ⊢; exact (Option.some.inj hl).symm)
      rw [hcheq] at hslice ⊢
      obtain ⟨hsl_ab, hsl_t⟩ := lqbSliceAt_drop hslice
      obtain ⟨hsl_a, hsl_b⟩ := lqbSliceAt_drop hsl_ab
      obtain ⟨r1, hr1, hr1len, hr1t0, hr1oth⟩ :=
        reach_emitSext hfn hsl_a ht0 (by omega) ht2 (by omega) (by omega) hsh64 hrlen
          (AVM.frameGet s.frame a) (hregs.2.2 a.toNat ha)
      have hrb1 : nthNat r1 b.toNat = (AVM.frameGet s.frame b).toNat := by
        rw [hr1oth b.toNat (by omega) (by omega)]; exact hregs.2.2 b.toNat hb
      let pA := (emitSext ns a.toNat (ns + 2) w.shift.toNat).length
      let pB := (emitSext (ns + 1) b.toNat (ns + 2) w.shift.toNat).length
      obtain ⟨r2, hr2, hr2len, hr2t1, hr2oth⟩ :=
        reach_emitSext (st := { st with pc := st.pc + pA, regs := r1 })
          hfn hsl_b ht1 (by omega) ht2 (by omega) (by omega) hsh64 hr1len
          (AVM.frameGet s.frame b) hrb1
      have hws : UInt8.ofNat w.shift.toNat = w.shift := UInt8.ofNat_toNat
      have hr2t0 : nthNat r2 ns = (sext64 w.shift (AVM.frameGet s.frame a)).toUInt64.toNat := by
        rw [hr2oth ns (by omega) (by omega), hr1t0, hws]
      have hr2t1' : nthNat r2 (ns + 1) =
          (sext64 w.shift (AVM.frameGet s.frame b)).toUInt64.toNat := by
        rw [hr2t1, hws]
      have hsl_t' : LqbSliceAt fn0.code (st.pc + pA + pB)
          (signedCmpTail o d.toNat ns (ns + 1) ns (ns + 1)) := by
        simpa [pA, pB, List.length_append, Nat.add_assoc] using hsl_t
      obtain ⟨r3, hr3, hr3len, hr3d, hr3oth⟩ :=
        reach_cmp_signed_tail (st := { st with pc := st.pc + pA + pB, regs := r2 })
          d.toNat ns (ns + 1) ns (ns + 1) hfn ho6ge ho10
          (by omega) ht0 ht1 ht0 ht1 (by omega) hr2len hr2t0 hr2t1' hsl_t'
      refine ⟨r3, by simpa [pA, pB, List.length_append, Nat.add_assoc] using
          (hr1.trans hr2).trans hr3,
        regsRel_of_cmp hregs (by omega) ?_ (fun i hi hne => ?_)⟩
      · rw [evalCmp_sext_eq o w _ _ ho6ge ho10]; exact hr3d
      · rw [hr3oth i hne (by omega) (by omega), hr2oth i (by omega) (by omega),
          hr1oth i (by omega) (by omega)]

private theorem lowerOptOp_cmpi_sim {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {s : AVM.State} {st : ExecState} {o : CmpCode} {d a : Slot} {imm : UInt64} {w : Width}
    {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (ho10 : o.toNat < 10)
    (hl : lowerOptOp fn.numSlots.toNat (.cmpi o d a imm w) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) :
    ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      RegsRel fn.numSlots.toNat
        (AVM.frameSet s.frame d (evalCmp o w.shift (AVM.frameGet s.frame a) imm)) lr' := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have ht2 : ns + 2 < fn0.numRegs := by omega
  unfold lowerOptOp at hl
  by_cases ho6 : o.toNat < 6
  · simp only [ho6, ↓reduceIte] at hl
    have hdecomp : ∃ body, emitCmp64 o d.toNat a.toNat ns ns (ns + 1) = some body ∧
        chunk = emitConst64 ns imm ++ body := by
      rcases u8_cases_lt6 o ho6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [emitCmp64] at hl ⊢; exact ⟨_, rfl, (Option.some.inj hl).symm⟩)
    obtain ⟨body, hbody, hcheq⟩ := hdecomp
    rw [hcheq] at hslice ⊢
    obtain ⟨hsl_c, hsl_b⟩ := lqbSliceAt_drop hslice
    have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl_c ht0 hrlen
    let r1 := setNat st.regs ns imm.toNat
    have hr1len : r1.length = fn0.numRegs := by rw [setNat_length]; exact hrlen
    have hra1 : nthNat r1 a.toNat = (AVM.frameGet s.frame a).toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega)]; exact hregs.2.2 a.toNat ha
    have hrt0 : nthNat r1 ns = imm.toNat := nthNat_setNat_eq _ _ _ (by omega)
    obtain ⟨r2, hr2, hr2len, hr2d, hr2oth⟩ :=
      reach_cmp_unsigned (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
        d.toNat a.toNat ns ns (ns + 1) hfn ho6 hbody hsl_b
        (by omega) (by omega) ht0 ht0 ht1 (by omega) hr1len hra1 hrt0
    refine ⟨r2, by simpa [List.length_append, Nat.add_assoc] using hr1.trans hr2,
      regsRel_of_cmp hregs (by omega) ?_ (fun i hi hne => ?_)⟩
    · rw [evalCmp_lt6_eq o w _ _ ho6]; exact hr2d
    · rw [hr2oth i hne (by omega) (by omega), nthNat_setNat_ne _ _ _ _ (by omega)]
  · simp only [ho6, ho10, ↓reduceIte] at hl
    have ho6ge : 6 ≤ o.toNat := by omega
    have hsh64 : w.shift.toNat < 64 := by cases w <;> decide
    let simm : UInt64 := (sext64 w.shift imm).toUInt64
    let preA := if (w.shift.toNat == 0) = true then [mkMov ns a.toNat]
      else emitSext ns a.toNat (ns + 2) w.shift.toNat
    have hcheq : chunk =
        preA ++ emitConst64 (ns + 1) simm ++ signedCmpTail o d.toNat ns (ns + 1) ns (ns + 1) := by
      rcases u8_cases_6_10 o ho6ge ho10 with rfl | rfl | rfl | rfl <;>
        (simp only [signedCmpTail, preA, simm] at hl ⊢; exact (Option.some.inj hl).symm)
    rw [hcheq] at hslice ⊢
    obtain ⟨hsl_pre, hsl_t⟩ := lqbSliceAt_drop hslice
    obtain ⟨hsl_a, hsl_imm⟩ := lqbSliceAt_drop hsl_pre
    have hpreA : ∃ r1,
        LqbReachIn m preA.length st { st with pc := st.pc + preA.length, regs := r1 } ∧
        r1.length = fn0.numRegs ∧
        nthNat r1 ns = (sext64 w.shift (AVM.frameGet s.frame a)).toUInt64.toNat ∧
        (∀ i, i ≠ ns → i ≠ ns + 2 → nthNat r1 i = nthNat st.regs i) := by
      by_cases hsh0 : (w.shift.toNat == 0) = true
      · have hpre_eq : preA = [mkMov ns a.toNat] := by simp [preA, hsh0]
        rw [hpre_eq] at hsl_a ⊢
        have hi0 : getInstr? fn0.code st.pc = some (mkMov ns a.toNat) := by
          simpa using hsl_a 0 (by simp)
        have hmov := reach_mov hfn hi0 ht0 (by omega)
        have hws0 : w.shift = 0 := UInt8.toNat_inj.mp (beq_iff_eq.mp hsh0)
        refine ⟨setNat st.regs ns (nthNat st.regs a.toNat % u64Mod), hmov,
          by rw [setNat_length]; exact hrlen, ?_,
          fun i h1 _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
        rw [nthNat_setNat_eq _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod, hws0]
        simp [sext64, AVM.frameGet]
      · have hpre_eq : preA = emitSext ns a.toNat (ns + 2) w.shift.toNat := by simp [preA, hsh0]
        rw [hpre_eq] at hsl_a ⊢
        obtain ⟨r1, hr1, hr1len, hr1t0, hr1oth⟩ :=
          reach_emitSext hfn hsl_a ht0 (by omega) ht2 (by omega) (by omega) hsh64 hrlen
            (AVM.frameGet s.frame a) (hregs.2.2 a.toNat ha)
        have hws : UInt8.ofNat w.shift.toNat = w.shift := UInt8.ofNat_toNat
        exact ⟨r1, hr1, hr1len, by rw [hr1t0, hws], hr1oth⟩
    obtain ⟨r1, hr1, hr1len, hr1t0, hr1oth⟩ := hpreA
    have hr2 := reach_emitConst64 (st := { st with pc := st.pc + preA.length, regs := r1 })
      (dst := ns + 1) (v := simm) hfn hsl_imm ht1 hr1len
    let r2 := setNat r1 (ns + 1) simm.toNat
    have hr2len : r2.length = fn0.numRegs := by rw [setNat_length]; exact hr1len
    have hr2t0 : nthNat r2 ns = (sext64 w.shift (AVM.frameGet s.frame a)).toUInt64.toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega), hr1t0]
    have hr2t1 : nthNat r2 (ns + 1) = simm.toNat := nthNat_setNat_eq _ _ _ (by omega)
    let pImm := (emitConst64 (ns + 1) simm).length
    have hsl_t' : LqbSliceAt fn0.code (st.pc + preA.length + pImm)
        (signedCmpTail o d.toNat ns (ns + 1) ns (ns + 1)) := by
      simpa [pImm, List.length_append, Nat.add_assoc] using hsl_t
    obtain ⟨r3, hr3, hr3len, hr3d, hr3oth⟩ :=
      reach_cmp_signed_tail (st := { st with pc := st.pc + preA.length + pImm, regs := r2 })
        d.toNat ns (ns + 1) ns (ns + 1) hfn ho6ge ho10
        (by omega) ht0 ht1 ht0 ht1 (by omega) hr2len hr2t0 hr2t1 hsl_t'
    refine ⟨r3, by simpa [pImm, List.length_append, Nat.add_assoc] using (hr1.trans hr2).trans hr3,
      regsRel_of_cmp hregs (by omega) ?_ (fun i hi hne => ?_)⟩
    · rw [evalCmp_sext_eq o w _ _ ho6ge ho10]; exact hr3d
    · rw [hr3oth i hne (by omega) (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
        hr1oth i (by omega) (by omega)]

private theorem mask32_land_eq (v : UInt64) :
    Nat.land v.toNat 0xFFFFFFFF % u64Mod = (v &&& mask32).toNat := by
  rw [UInt64.toNat_and]
  have hlt : Nat.land v.toNat 0xFFFFFFFF < u64Mod := by
    change (v.toNat &&& (2 ^ 32 - 1)) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt hlt]; rfl

public theorem lowerOptOp_sim {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {s s' : AVM.State} {st : ExecState} {oi : OptOp} {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hwf : oi.wf fn = true)
    (hl : lowerOptOp fn.numSlots.toNat oi = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hexec : execOpt oi s = .next s') :
    ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      RegsRel fn.numSlots.toNat s'.frame lr' ∧
      s'.pc = s.pc + 1 ∧ s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  cases oi with
  | cmp o d a b w =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hd, ha⟩, hb⟩, ho10⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    obtain ⟨lr', hreach, hrr⟩ :=
      lowerOptOp_cmp_sim hfn hr hd ha hb ho10 hl hslice hregs
    exact ⟨lr', hreach, hrr, rfl, rfl, rfl, rfl⟩
  | cmpi o d a imm w =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hd, ha⟩, ho10⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    obtain ⟨lr', hreach, hrr⟩ :=
      lowerOptOp_cmpi_sim hfn hr hd ha ho10 hl hslice hregs
    exact ⟨lr', hreach, hrr, rfl, rfl, rfl, rfl⟩
  | subi d a imm =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hd, ha⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    unfold lowerOptOp at hl; cases hl
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs ns imm.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
        some (mkBin opSub d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
      hfn hi1 rfl (by omega) (by omega) ht0
    have hev : evalBinOp opSub (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
        (AVM.frameGet s.frame a - imm).toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      exact sub64_eq_u64 _ _
    rw [hev] at hr2
    exact ⟨_, by simpa [List.length_append, Nat.add_assoc] using hr1.trans hr2,
      regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _)) hd _, rfl, rfl, rfl, rfl⟩
  | subizw d a imm =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hd, ha⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    unfold lowerOptOp at hl; cases hl
    obtain ⟨hsl12, hsl3⟩ := lqbSliceAt_drop hslice
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hsl12
    have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs ns imm.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
        some (mkBin opSub d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
      hfn hi1 rfl (by omega) (by omega) ht0
    let vsub := AVM.frameGet s.frame a - imm
    have hev : evalBinOp opSub (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
        vsub.toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      exact sub64_eq_u64 _ _
    rw [hev] at hr2
    let r2 := setNat r1 d.toNat vsub.toNat
    have hsl3' : LqbSliceAt fn0.code (st.pc + (emitConst64 ns imm).length + 1)
        (emitMask32 d.toNat ns) := by simpa [List.length_append, Nat.add_assoc] using hsl3
    have hr3 := reach_emitMask32
      (st := { st with pc := st.pc + (emitConst64 ns imm).length + 1, regs := r2 })
      hfn hsl3' (by omega) ht0 (by omega) (by simp [r2, r1, setNat_length, hrlen])
    have hmask : Nat.land (nthNat r2 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
        (vsub &&& mask32).toNat := by
      rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      exact mask32_land_eq vsub
    rw [hmask] at hr3
    refine ⟨_, by simpa [List.length_append, Nat.add_assoc, emitMask32] using
        (hr1.trans hr2).trans hr3, ?_, rfl, rfl, rfl, rfl⟩
    have hrr := regsRel_set_scratch
      (regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _) (v := imm.toNat)) hd vsub)
      (Nat.le_refl ns) (v := 0xFFFFFFFF)
    simpa [AVM.frameSet, List.set_set] using regsRel_set_slot hrr hd (vsub &&& mask32)
  | muli d a imm =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hd, ha⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    unfold lowerOptOp at hl; cases hl
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs ns imm.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
        some (mkBin opMul d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
      hfn hi1 rfl (by omega) (by omega) ht0
    have hev : evalBinOp opMul (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
        (AVM.frameGet s.frame a * imm).toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      simp [evalBinOp, UInt64.toNat_mul, u64Mod]; rfl
    rw [hev] at hr2
    exact ⟨_, by simpa [List.length_append, Nat.add_assoc] using hr1.trans hr2,
      regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _)) hd _, rfl, rfl, rfl, rfl⟩
  | mulizw d a imm =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hd, ha⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    unfold lowerOptOp at hl; cases hl
    obtain ⟨hsl12, hsl3⟩ := lqbSliceAt_drop hslice
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hsl12
    have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs ns imm.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
        some (mkBin opMul d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
      hfn hi1 rfl (by omega) (by omega) ht0
    let vmul := AVM.frameGet s.frame a * imm
    have hev : evalBinOp opMul (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
        vmul.toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      simp [evalBinOp, vmul, UInt64.toNat_mul, u64Mod]; rfl
    rw [hev] at hr2
    let r2 := setNat r1 d.toNat vmul.toNat
    have hsl3' : LqbSliceAt fn0.code (st.pc + (emitConst64 ns imm).length + 1)
        (emitMask32 d.toNat ns) := by simpa [List.length_append, Nat.add_assoc] using hsl3
    have hr3 := reach_emitMask32
      (st := { st with pc := st.pc + (emitConst64 ns imm).length + 1, regs := r2 })
      hfn hsl3' (by omega) ht0 (by omega) (by simp [r2, r1, setNat_length, hrlen])
    have hmask : Nat.land (nthNat r2 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
        (vmul &&& mask32).toNat := by
      rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      exact mask32_land_eq vmul
    rw [hmask] at hr3
    refine ⟨_, by simpa [List.length_append, Nat.add_assoc, emitMask32] using
        (hr1.trans hr2).trans hr3, ?_, rfl, rfl, rfl, rfl⟩
    have hrr := regsRel_set_scratch
      (regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _) (v := imm.toNat)) hd vmul)
      (Nat.le_refl ns) (v := 0xFFFFFFFF)
    simpa [AVM.frameSet, List.set_set] using regsRel_set_slot hrr hd (vmul &&& mask32)
  | negzw d a =>
    simp only [OptOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hd, ha⟩ := hwf
    simp only [execOpt, AVM.StepResult.next.injEq] at hexec; subst hexec
    unfold lowerOptOp at hl; cases hl
    obtain ⟨hsl12, hsl3⟩ := lqbSliceAt_drop hslice
    have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0) := by
      simpa using hsl12 0 (by simp)
    have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opSub d.toNat ns a.toNat) := by
      simpa using hsl12 1 (by simp)
    have hr1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 0 } := by
      simpa [u32Mod] using reach_constLo hfn hi0 ht0
    let r1 := setNat st.regs ns 0
    have hr2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
      hfn hi1 rfl (by omega) ht0 (by omega)
    let vneg := (0 : UInt64) - AVM.frameGet s.frame a
    have hev : evalBinOp opSub (nthNat r1 ns % u64Mod) (nthNat r1 a.toNat % u64Mod) =
        vneg.toNat := by
      rw [nthNat_setNat_eq _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
        hregs.2.2 a.toNat ha, u64_toNat_mod]
      exact sub64_eq_u64 0 _
    rw [hev] at hr2
    let r2 := setNat r1 d.toNat vneg.toNat
    have hsl3' : LqbSliceAt fn0.code (st.pc + 2) (emitMask32 d.toNat ns) := by
      simpa [Nat.add_assoc] using hsl3
    have hr3 := reach_emitMask32 (st := { st with pc := st.pc + 2, regs := r2 })
      hfn hsl3' (by omega) ht0 (by omega) (by simp [r2, r1, setNat_length, hrlen])
    have hmask : Nat.land (nthNat r2 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
        (vneg &&& mask32).toNat := by
      rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      exact mask32_land_eq vneg
    rw [hmask] at hr3
    have hreach : LqbReachIn m
        ([mkConstLo ns 0, mkBin opSub d.toNat ns a.toNat] ++ emitMask32 d.toNat ns).length st
        { st with
          pc := st.pc +
            ([mkConstLo ns 0, mkBin opSub d.toNat ns a.toNat] ++ emitMask32 d.toNat ns).length,
          regs := setNat (setNat r2 ns 0xFFFFFFFF) d.toNat (vneg &&& mask32).toNat } := by
      simpa [List.length_append, Nat.add_assoc, emitMask32] using (hr1.trans hr2).trans hr3
    refine ⟨_, hreach, ?_, rfl, rfl, rfl, rfl⟩
    have hrr := regsRel_set_scratch
      (regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _) (v := 0)) hd vneg)
      (Nat.le_refl ns) (v := 0xFFFFFFFF)
    have hrr2 := regsRel_set_slot hrr hd (vneg &&& mask32)
    simp only [AVM.frameSet, List.set_set] at hrr2
    exact hrr2
  | clzw _ _ _ | ctzw _ _ _ | bswapw _ _ _ => cases hl

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
