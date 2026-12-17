/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_ord_mul_mont`

Proves `ecdsa_ord_mul_mont_wp` against `ecdsaOrdMulMontSpec ro` (branchless 4-step CIOS
Montgomery multiplication mod `n256`, aliasing-safe across all 5 layouts + `.rodata`,
refining `Ref.ordCiosMul` and `Ref.ordMontMul`, with 48B stack wipe).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option maxRecDepth 4096
-- preflight: allow-maxhb: 4-step CIOS Montgomery multiplication aliasing WP proof mod n256
set_option maxHeartbeats 800000

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private def mulAddStep (a b acc c : Nat) : Nat × Nat :=
  let t := a * b + acc + c
  (t % 2 ^ 64, t / 2 ^ 64)

private theorem limbs64_eq_of_evalSat_eq :
    ∀ {n : Nat} {xs ys : List Nat}, Limbs64 n xs → Limbs64 n ys → evalSat xs = evalSat ys →
      xs = ys
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, ⟨h, _⟩, _, _ => by simp at h
  | 0, [], _ :: _, _, ⟨h, _⟩, _ => by simp at h
  | n + 1, [], _, ⟨h, _⟩, _, _ => by simp at h
  | n + 1, _, [], _, ⟨h, _⟩, _ => by simp at h
  | n + 1, x :: xs, y :: ys, ⟨hxL, hxB⟩, ⟨hyL, hyB⟩, hev => by
    have hx : x < 2 ^ 64 := hxB x List.mem_cons_self
    have hy : y < 2 ^ 64 := hyB y List.mem_cons_self
    simp only [evalSat] at hev
    have hxy : x = y := by
      have hm := congrArg (· % 2 ^ 64) hev
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
      exact hm
    have htl : evalSat xs = evalSat ys := by
      have hd := congrArg (· / 2 ^ 64) hev
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add] at hd
      exact hd
    rw [hxy, limbs64_eq_of_evalSat_eq (n := n)
      ⟨by simp at hxL; exact hxL, fun a ha => hxB a (List.mem_cons_of_mem _ ha)⟩
      ⟨by simp at hyL; exact hyL, fun a ha => hyB a (List.mem_cons_of_mem _ ha)⟩ htl]

/-- Exact 64-bit widening multiply-add step matching `mulAddStep` with zero carry overflow. -/
private theorem bv64_mul_add_step (a b acc c : BitVec 64) :
    let (lo, hi) := mulSplit64 a.toNat b.toNat
    let plo := BitVec.ofNat 64 lo
    let phi := BitVec.ofNat 64 hi
    let s1 := acc + plo
    let c1 : BitVec 64 := if s1.ult acc then 1#64 else 0#64
    let s2 := s1 + c
    let c2 : BitVec 64 := if s2.ult s1 then 1#64 else 0#64
    s2 = BitVec.ofNat 64 (mulAddStep a.toNat b.toNat acc.toNat c.toNat).1 ∧
    (phi + c1 + c2) = BitVec.ofNat 64 (mulAddStep a.toNat b.toNat acc.toNat c.toNat).2 := by
  dsimp only
  let plo := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1
  let phi := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2
  let s1 := acc + plo
  let c1 : BitVec 64 := if s1.ult acc then 1#64 else 0#64
  let s2 := s1 + c
  let c2 : BitVec 64 := if s2.ult s1 then 1#64 else 0#64
  have ha := a.isLt; have hb := b.isLt; have hacc := acc.isLt; have hc := c.isLt
  have hloLt : (mulSplit64 a.toNat b.toNat).1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhiLt : (mulSplit64 a.toNat b.toNat).2 < 2 ^ 64 := by
    dsimp only [mulSplit64]; exact Nat.div_lt_of_lt_mul (by
      have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      exact this)
  have hmul : (mulSplit64 a.toNat b.toNat).1 + 2 ^ 64 * (mulSplit64 a.toNat b.toNat).2 =
      a.toNat * b.toNat := by
    dsimp only [mulSplit64]; rw [Nat.add_comm]; exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  have hplo : plo.toNat = (mulSplit64 a.toNat b.toNat).1 := by
    simp [plo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloLt]
  have hphi : phi.toNat = (mulSplit64 a.toNat b.toNat).2 := by
    simp [phi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhiLt]
  have hstep1 : s1.toNat + 2 ^ 64 * c1.toNat = acc.toNat + plo.toNat ∧ c1.toNat ≤ 1 := by
    dsimp only [s1, c1]
    by_cases h : acc.toNat + plo.toNat < 2 ^ 64
    · have hs : (acc + plo).toNat = acc.toNat + plo.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
      have hu : (acc + plo).ult acc = false := by simp [BitVec.ult, hs]
      simp [hu, hs]
    · have hs : (acc + plo).toNat = acc.toNat + plo.toNat - 2 ^ 64 := by
        rw [BitVec.toNat_add]; omega
      have hu : (acc + plo).ult acc = true := by simp [BitVec.ult, hs]; omega
      simp [hu, hs]; omega
  have hstep2 : s2.toNat + 2 ^ 64 * c2.toNat = s1.toNat + c.toNat ∧ c2.toNat ≤ 1 := by
    dsimp only [s2, c2]
    by_cases h : s1.toNat + c.toNat < 2 ^ 64
    · have hs : (s1 + c).toNat = s1.toNat + c.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
      have hu : (s1 + c).ult s1 = false := by simp [BitVec.ult, hs]
      simp [hu, hs]
    · have hs : (s1 + c).toNat = s1.toNat + c.toNat - 2 ^ 64 := by
        rw [BitVec.toNat_add]; omega
      have hu : (s1 + c).ult s1 = true := by simp [BitVec.ult, hs]; omega
      simp [hu, hs]; omega
  have htot : s2.toNat + 2 ^ 64 * (phi.toNat + c1.toNat + c2.toNat) =
      a.toNat * b.toNat + acc.toNat + c.toNat := by
    rw [hphi, ← hmul, ← hplo]
    have h1 := hstep1.1; have h2 := hstep2.1; omega
  have hbound : a.toNat * b.toNat + acc.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hprod : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
        2 ^ 64 * 2 ^ 64 - 1 := by decide
    omega
  have hcSumLt : phi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by
    have : 2 ^ 64 * (phi.toNat + c1.toNat + c2.toNat) < 2 ^ 64 * 2 ^ 64 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have htotMod : s2.toNat = (a.toNat * b.toNat + acc.toNat + c.toNat) % 2 ^ 64 := by
    rw [← htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s2.isLt]
  have htotDiv : phi.toNat + c1.toNat + c2.toNat =
      (a.toNat * b.toNat + acc.toNat + c.toNat) / 2 ^ 64 := by
    rw [← htot, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt s2.isLt, Nat.zero_add]
  have hphiAdd : (phi + c1 + c2).toNat = phi.toNat + c1.toNat + c2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : phi.toNat + c1.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hcSumLt]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [htotMod, BitVec.toNat_ofNat, mulAddStep, Nat.mod_mod]
  · apply BitVec.eq_of_toNat_eq
    rw [hphiAdd, htotDiv, BitVec.toNat_ofNat, mulAddStep,
      Nat.mod_eq_of_lt (by omega : (a.toNat * b.toNat + acc.toNat + c.toNat) / 2 ^ 64 < 2 ^ 64)]

/-- Specialized `c = 0` widening multiply-add carry for `z0 = t0 + mlo; cm = mhi + (z0 < t0)`. -/
private theorem bv64_mul_add_step0 (m n0 t0 : BitVec 64) :
    let (lo, hi) := mulSplit64 m.toNat n0.toNat
    let z0 := t0 + BitVec.ofNat 64 lo
    BitVec.ofNat 64 hi + (if z0.ult t0 then 1#64 else 0#64) =
      BitVec.ofNat 64 (mulAddStep m.toNat n0.toNat t0.toNat 0).2 := by
  have h := (bv64_mul_add_step m n0 t0 0#64).2
  dsimp only at h ⊢
  rw [BitVec.add_zero] at h
  have hF : (t0 + BitVec.ofNat 64 (mulSplit64 m.toNat n0.toNat).1).ult
      (t0 + BitVec.ofNat 64 (mulSplit64 m.toNat n0.toNat).1) = false := by
    simp [BitVec.ult]
  have hF' : (t0 + BitVec.ofNat 64 (m.toNat * n0.toNat % 2 ^ 64)).ult
      (t0 + BitVec.ofNat 64 (m.toNat * n0.toNat % 2 ^ 64)) = false := hF
  rw [hF', ite_eq_right (by decide : ¬ (false = true)), BitVec.add_zero] at h
  exact h

/-- Prefix accumulator for inner loop 1 (`j = 0..4`) of CIOS multiply. -/
private def mulRowPrefix (bs ts : List (BitVec 64)) (ai : BitVec 64) :
    Nat → List (BitVec 64) × Nat
  | 0 => ([], 0)
  | j + 1 =>
    let (us, c) := mulRowPrefix bs ts ai j
    let (uj, c') := mulAddStep (bs.getD j 0#64).toNat ai.toNat (ts.getD j 0#64).toNat c
    (us ++ [BitVec.ofNat 64 uj], c')

private theorem mulRowPrefix_len (bs ts : List (BitVec 64)) (ai : BitVec 64) :
    ∀ j, (mulRowPrefix bs ts ai j).1.length = j ∧ (mulRowPrefix bs ts ai j).2 < 2 ^ 64
  | 0 => ⟨rfl, by show 0 < 2 ^ 64; decide⟩
  | j + 1 => by
    have ih := mulRowPrefix_len bs ts ai j
    dsimp only [mulRowPrefix, mulAddStep]
    refine ⟨by simp [ih.1], ?_⟩
    have hb := (bs.getD j 0#64).isLt; have ha := ai.isLt; have ht := (ts.getD j 0#64).isLt
    have hc := ih.2
    have hprod : (bs.getD j 0#64).toNat * ai.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
        2 ^ 64 * 2 ^ 64 - 1 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)

private theorem mulRowPrefix_4_eq (b0 b1 b2 b3 t0 t1 t2 t3 ai : BitVec 64) :
    let (us, c) := mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4
    bvToLimbs64 (us ++ [BitVec.ofNat 64 c]) =
      mulRowAcc4 b0.toNat b1.toNat b2.toNat b3.toNat ai.toNat
        t0.toNat t1.toNat t2.toNat t3.toNat := by
  have h1 : ∀ a b acc c, (mulAddStep a b acc c).1 < 2 ^ 64 := fun _ _ _ _ =>
    Nat.mod_lt _ (by decide)
  have h2 : ∀ a b acc c, a < 2 ^ 64 → b < 2 ^ 64 → acc < 2 ^ 64 → c < 2 ^ 64 →
      (mulAddStep a b acc c).2 < 2 ^ 64 := fun a b acc c ha hb hacc hc => by
    dsimp only [mulAddStep]
    have hprod : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
        2 ^ 64 * 2 ^ 64 - 1 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)
  have hstep : ∀ a b acc c,
      (mulAddStep a b acc c).1 + 2 ^ 64 * (mulAddStep a b acc c).2 = a * b + acc + c :=
        fun a b acc c => by
    dsimp only [mulAddStep]; rw [Nat.add_comm]; exact Nat.div_add_mod _ _
  have hspec := mulRowAcc4_spec b0.isLt b1.isLt b2.isLt b3.isLt ai.isLt
    t0.isLt t1.isLt t2.isLt t3.isLt
  have hlen : (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).1.length = 4 :=
    (mulRowPrefix_len _ _ _ 4).1
  apply limbs64_eq_of_evalSat_eq (n := 5)
    (by have := limbs64_bvToLimbs64 ((mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).1 ++
          [BitVec.ofNat 64 (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).2])
        rw [List.length_append, hlen] at this; exact this)
    hspec.1
  rw [hspec.2]
  have hc0 := h2 b0.toNat ai.toNat t0.toNat 0 b0.isLt ai.isLt t0.isLt (by decide)
  have hc1 := h2 b1.toNat ai.toNat t1.toNat _ b1.isLt ai.isLt t1.isLt hc0
  have hc2 := h2 b2.toNat ai.toNat t2.toNat _ b2.isLt ai.isLt t2.isLt hc1
  have hc3 := h2 b3.toNat ai.toNat t3.toNat _ b3.isLt ai.isLt t3.isLt hc2
  have hs0 := hstep b0.toNat ai.toNat t0.toNat 0
  have hs1 := hstep b1.toNat ai.toNat t1.toNat (mulAddStep b0.toNat ai.toNat t0.toNat 0).2
  have hs2 := hstep b2.toNat ai.toNat t2.toNat
    (mulAddStep b1.toNat ai.toNat t1.toNat (mulAddStep b0.toNat ai.toNat t0.toNat 0).2).2
  have hs3 := hstep b3.toNat ai.toNat t3.toNat
    (mulAddStep b2.toNat ai.toNat t2.toNat
      (mulAddStep b1.toNat ai.toNat t1.toNat (mulAddStep b0.toNat ai.toNat t0.toNat 0).2).2).2
  dsimp only [mulRowPrefix]
  simp only [bvToLimbs64, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, List.nil_append,
    List.cons_append, BitVec.toNat_ofNat, evalSat, Nat.mul_zero, Nat.add_zero]
  let p0 := mulAddStep b0.toNat ai.toNat t0.toNat 0
  let p1 := mulAddStep b1.toNat ai.toNat t1.toNat p0.2
  let p2 := mulAddStep b2.toNat ai.toNat t2.toNat p1.2
  let p3 := mulAddStep b3.toNat ai.toNat t3.toNat p2.2
  have hm0 : p0.1 % 2 ^ 64 = p0.1 := Nat.mod_eq_of_lt (h1 _ _ _ _)
  have hm1 : p1.1 % 2 ^ 64 = p1.1 := Nat.mod_eq_of_lt (h1 _ _ _ _)
  have hm2 : p2.1 % 2 ^ 64 = p2.1 := Nat.mod_eq_of_lt (h1 _ _ _ _)
  have hm3 : p3.1 % 2 ^ 64 = p3.1 := Nat.mod_eq_of_lt (h1 _ _ _ _)
  have hmc3 : p3.2 % 2 ^ 64 = p3.2 := Nat.mod_eq_of_lt hc3
  change p0.1 % 2 ^ 64 + 2 ^ 64 * (p1.1 % 2 ^ 64 + 2 ^ 64 * (p2.1 % 2 ^ 64 +
    2 ^ 64 * (p3.1 % 2 ^ 64 + 2 ^ 64 * (p3.2 % 2 ^ 64)))) =
    (b0.toNat + 2 ^ 64 * (b1.toNat + 2 ^ 64 * (b2.toNat + 2 ^ 64 * b3.toNat))) * ai.toNat +
    (t0.toNat + 2 ^ 64 * (t1.toNat + 2 ^ 64 * (t2.toNat + 2 ^ 64 * t3.toNat)))
  rw [hm0, hm1, hm2, hm3, hmc3]
  have hcomb : ∀ x0 x1 x2 x3 a0 a1 a2 a3 c0 c1 c2 c3 k0 k1 k2 k3 : Nat,
      x0 + 2 ^ 64 * c0 = a0 + k0 →
      x1 + 2 ^ 64 * c1 = a1 + k1 + c0 →
      x2 + 2 ^ 64 * c2 = a2 + k2 + c1 →
      x3 + 2 ^ 64 * c3 = a3 + k3 + c2 →
      x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * (x3 + 2 ^ 64 * c3))) =
        (a0 + 2 ^ 64 * (a1 + 2 ^ 64 * (a2 + 2 ^ 64 * a3))) +
        (k0 + 2 ^ 64 * (k1 + 2 ^ 64 * (k2 + 2 ^ 64 * k3))) := by
    intro x0 x1 x2 x3 a0 a1 a2 a3 c0 c1 c2 c3 k0 k1 k2 k3 e0 e1 e2 e3
    omega
  have hp0 : p0.1 + 2 ^ 64 * p0.2 = t0.toNat + b0.toNat * ai.toNat := by
    dsimp only [p0]; rw [hs0]; omega
  have hp1 : p1.1 + 2 ^ 64 * p1.2 = t1.toNat + b1.toNat * ai.toNat + p0.2 := by
    dsimp only [p1, p0]; rw [hs1]; omega
  have hp2 : p2.1 + 2 ^ 64 * p2.2 = t2.toNat + b2.toNat * ai.toNat + p1.2 := by
    dsimp only [p2, p1, p0]; rw [hs2]; omega
  have hp3 : p3.1 + 2 ^ 64 * p3.2 = t3.toNat + b3.toNat * ai.toNat + p2.2 := by
    dsimp only [p3, p2, p1, p0]; rw [hs3]; omega
  have hfin := hcomb p0.1 p1.1 p2.1 p3.1 t0.toNat t1.toNat t2.toNat t3.toNat
    p0.2 p1.2 p2.2 p3.2 (b0.toNat * ai.toNat) (b1.toNat * ai.toNat)
    (b2.toNat * ai.toNat) (b3.toNat * ai.toNat) hp0 hp1 hp2 hp3
  have hmul : (b0.toNat * ai.toNat + 2 ^ 64 * (b1.toNat * ai.toNat +
      2 ^ 64 * (b2.toNat * ai.toNat + 2 ^ 64 * (b3.toNat * ai.toNat)))) =
      (b0.toNat + 2 ^ 64 * (b1.toNat + 2 ^ 64 * (b2.toNat + 2 ^ 64 * b3.toNat))) * ai.toNat := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [← hmul]
  exact hfin.trans (Nat.add_comm _ _)

/-- Prefix accumulator for inner loop 2 (`j = 1..4`) of CIOS Montgomery reduction. -/
private def montRowPrefix (ns ts : List (BitVec 64)) (m : BitVec 64) :
    Nat → List (BitVec 64) × Nat
  | 0 => ([], (mulAddStep (ns.getD 0 0#64).toNat m.toNat (ts.getD 0 0#64).toNat 0).2)
  | k + 1 =>
    let (qs, cm) := montRowPrefix ns ts m k
    let (qk, cm') := mulAddStep (ns.getD (k + 1) 0#64).toNat m.toNat
      (ts.getD (k + 1) 0#64).toNat cm
    (qs ++ [BitVec.ofNat 64 qk], cm')

private theorem montRowPrefix_len (ns ts : List (BitVec 64)) (m : BitVec 64) :
    ∀ k, (montRowPrefix ns ts m k).1.length = k ∧ (montRowPrefix ns ts m k).2 < 2 ^ 64
  | 0 => by
    refine ⟨rfl, ?_⟩
    dsimp only [montRowPrefix, mulAddStep]
    have hprod : (ns.getD 0 0#64).toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by have := (ns.getD 0 0#64).isLt; omega) (by have := m.isLt; omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + 0 = 2 ^ 64 * 2 ^ 64 - 2 ^ 64 := by
      decide
    have := (ts.getD 0 0#64).isLt
    exact Nat.div_lt_of_lt_mul (by omega)
  | k + 1 => by
    have ih := montRowPrefix_len ns ts m k
    dsimp only [montRowPrefix, mulAddStep]
    refine ⟨by simp [ih.1], ?_⟩
    have hn := (ns.getD (k + 1) 0#64).isLt; have hm := m.isLt
    have ht := (ts.getD (k + 1) 0#64).isLt; have hc := ih.2
    have hprod : (ns.getD (k + 1) 0#64).toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) =
        2 ^ 64 * 2 ^ 64 - 1 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)

private theorem montRowPrefix_3_eq (t0 t1 t2 t3 mBv : BitVec 64) :
    let ns := limbs64ToBv n256Limbs
    let (qs, cm) := montRowPrefix ns [t0, t1, t2, t3] mBv 3
    bvToLimbs64 (qs ++ [BitVec.ofNat 64 cm]) =
      (mulRowAcc4 (limb n256Limbs 0) (limb n256Limbs 1) (limb n256Limbs 2) (limb n256Limbs 3)
        mBv.toNat t0.toNat t1.toNat t2.toNat t3.toNat).drop 1 := by
  let ns := limbs64ToBv n256Limbs
  have hns : ns = [BitVec.ofNat 64 (limb n256Limbs 0), BitVec.ofNat 64 (limb n256Limbs 1),
      BitVec.ofNat 64 (limb n256Limbs 2), BitVec.ofNat 64 (limb n256Limbs 3)] := by decide
  have hn0 : (BitVec.ofNat 64 (limb n256Limbs 0)).toNat = limb n256Limbs 0 := by decide
  have hn1 : (BitVec.ofNat 64 (limb n256Limbs 1)).toNat = limb n256Limbs 1 := by decide
  have hn2 : (BitVec.ofNat 64 (limb n256Limbs 2)).toNat = limb n256Limbs 2 := by decide
  have hn3 : (BitVec.ofNat 64 (limb n256Limbs 3)).toNat = limb n256Limbs 3 := by decide
  have hfull := mulRowPrefix_4_eq (BitVec.ofNat 64 (limb n256Limbs 0))
    (BitVec.ofNat 64 (limb n256Limbs 1)) (BitVec.ofNat 64 (limb n256Limbs 2))
    (BitVec.ofNat 64 (limb n256Limbs 3)) t0 t1 t2 t3 mBv
  rw [hn0, hn1, hn2, hn3] at hfull
  rw [← hfull]
  change bvToLimbs64 ((montRowPrefix ns [t0, t1, t2, t3] mBv 3).1 ++
    [BitVec.ofNat 64 (montRowPrefix ns [t0, t1, t2, t3] mBv 3).2]) = _
  rw [hns]
  rfl

/-- Outer-loop CIOS state after `i` iterations (`i = 0..4`). -/
private def ciosIter (a b : List Nat) : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0]
  | i + 1 => ordCiosStep (ciosIter a b i) (limb a i) b

private theorem ciosIter_4 (a b : List Nat) :
    ordCondSub5 (ciosIter a b 4) = ordCiosMul a b := rfl

private theorem ciosIter_limbs64 {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    ∀ i ≤ 4, Limbs64 5 (ciosIter a b i) ∧ evalSat (ciosIter a b i) < 2 ^ 256 + n256
  | 0, _ => ⟨⟨rfl, by intro x hx; simp [ciosIter] at hx; subst hx; decide⟩,
      by simp [ciosIter, evalSat]; decide⟩
  | i + 1, hi => by
    have ih := ciosIter_limbs64 ha hb i (by omega)
    have hai : limb a i < 2 ^ 64 := by
      rcases ha with ⟨hl, hall⟩
      have hmem : a[i]'(by omega) ∈ a := List.getElem_mem (by omega)
      have hget : limb a i = a[i]'(by omega) := by
        simp [limb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < a.length)]
      rw [hget]; exact hall _ hmem
    have hs := ordCiosStep_wide_spec ih.1 ih.2 hai hb
    exact ⟨hs.1, hs.2.1⟩

private theorem bv64_add2_carry (x y : BitVec 64) :
    let s := x + y
    let c : BitVec 64 := if s.ult x then 1#64 else 0#64
    s.toNat = (addCarry64 0 x.toNat y.toNat).1 ∧ c.toNat = (addCarry64 0 x.toNat y.toNat).2 := by
  have hx := x.isLt; have hy := y.isLt
  dsimp only [addCarry64]
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · have hs : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add]; omega
    have hu : (x + y).ult x = false := by simp [BitVec.ult, hs]
    simp only [hu, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    exact ⟨by rw [hs]; omega, by omega⟩
  · have hs : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
    have hu : (x + y).ult x = true := by simp [BitVec.ult, hs]; omega
    simp only [hu, ↓reduceIte, BitVec.toNat_ofNat]
    exact ⟨by rw [hs]; omega, by omega⟩

/-- Pure algebraic step connecting the two CIOS inner-loop accumulators (`mulRowPrefix`,
`montRowPrefix`) to one step of `Ref.EcdsaP256.ordCiosStep`. -/
private theorem cios_step_limbs_eq
    (b0 b1 b2 b3 t0 t1 t2 t3 t4 ai u0 u1 u2 u3 q0 q1 q2 c4Bv cm3Bv : BitVec 64)
    (hmr : (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).1 = [u0, u1, u2, u3])
    (hc4 : c4Bv = BitVec.ofNat 64 (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).2)
    (hmr2 : (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2, u3]
      (u0 * BitVec.ofNat 64 n256MontN0) 3).1 = [q0, q1, q2])
    (hcm3 : cm3Bv = BitVec.ofNat 64 (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2, u3]
      (u0 * BitVec.ofNat 64 n256MontN0) 3).2) :
    let s4 := t4 + c4Bv
    let u5 : BitVec 64 := if s4.ult t4 then 1#64 else 0#64
    let sh := s4 + cm3Bv
    let ch : BitVec 64 := if sh.ult s4 then 1#64 else 0#64
    let nt4 := u5 + ch
    bvToLimbs64 [q0, q1, q2, sh, nt4] =
      ordCiosStep (bvToLimbs64 [t0, t1, t2, t3, t4]) ai.toNat (bvToLimbs64 [b0, b1, b2, b3]) := by
  dsimp only
  let s4 := t4 + c4Bv
  let u5 : BitVec 64 := if s4.ult t4 then 1#64 else 0#64
  let mBv := u0 * BitVec.ofNat 64 n256MontN0
  let sh := s4 + cm3Bv
  let ch : BitVec 64 := if sh.ult s4 then 1#64 else 0#64
  let nt4 := u5 + ch
  have hrow1 := mulRowPrefix_4_eq b0 b1 b2 b3 t0 t1 t2 t3 ai
  dsimp only at hrow1; rw [hmr, ← hc4] at hrow1
  have hs4U := bv64_add2_carry t4 c4Bv
  have hmBvNat : mBv.toNat = (u0.toNat * n256MontN0) % 2 ^ 64 := by
    dsimp only [mBv]; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]
  have hrow2 := montRowPrefix_3_eq u0 u1 u2 u3 mBv
  dsimp only at hrow2; rw [hmr2, ← hcm3] at hrow2
  have hshU := bv64_add2_carry s4 cm3Bv
  have hnt4Nat : nt4.toNat = u5.toNat + ch.toNat := by
    have h1 : u5.toNat ≤ 1 := by dsimp only [u5]; split <;> decide
    have h2 : ch.toNat ≤ 1 := by dsimp only [ch]; split <;> decide
    dsimp only [nt4]
    rw [BitVec.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) (by decide : 1 + 1 < 2 ^ 64))]
  have hmr1_limbs : mulRowAcc4 b0.toNat b1.toNat b2.toNat b3.toNat ai.toNat
      t0.toNat t1.toNat t2.toNat t3.toNat =
      [u0.toNat, u1.toNat, u2.toNat, u3.toNat, c4Bv.toNat] := by
    simpa [bvToLimbs64] using hrow1.symm
  have hmr2_limbs : (mulRowAcc4 (limb n256Limbs 0) (limb n256Limbs 1)
      (limb n256Limbs 2) (limb n256Limbs 3) mBv.toNat
      u0.toNat u1.toNat u2.toNat u3.toNat).drop 1 =
      [q0.toNat, q1.toNat, q2.toNat, cm3Bv.toNat] := by
    simpa [bvToLimbs64] using hrow2.symm
  have h1 : ordAddMulLimb5 (bvToLimbs64 [t0, t1, t2, t3, t4]) ai.toNat (bvToLimbs64 [b0, b1, b2,
    b3]) =
      [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] := by
    unfold ordAddMulLimb5
    have hl0 : limb (bvToLimbs64 [b0, b1, b2, b3]) 0 = b0.toNat := rfl
    have hl1 : limb (bvToLimbs64 [b0, b1, b2, b3]) 1 = b1.toNat := rfl
    have hl2 : limb (bvToLimbs64 [b0, b1, b2, b3]) 2 = b2.toNat := rfl
    have hl3 : limb (bvToLimbs64 [b0, b1, b2, b3]) 3 = b3.toNat := rfl
    have ht0 : limb (bvToLimbs64 [t0, t1, t2, t3, t4]) 0 = t0.toNat := rfl
    have ht1 : limb (bvToLimbs64 [t0, t1, t2, t3, t4]) 1 = t1.toNat := rfl
    have ht2 : limb (bvToLimbs64 [t0, t1, t2, t3, t4]) 2 = t2.toNat := rfl
    have ht3 : limb (bvToLimbs64 [t0, t1, t2, t3, t4]) 3 = t3.toNat := rfl
    have ht4 : limb (bvToLimbs64 [t0, t1, t2, t3, t4]) 4 = t4.toNat := rfl
    rw [hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3, ht4, hmr1_limbs]
    have h4 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, c4Bv.toNat] 4 = c4Bv.toNat := rfl
    dsimp only; rw [h4]
    have ha : addCarry64 0 t4.toNat c4Bv.toNat = (s4.toNat, u5.toNat) :=
      Prod.ext hs4U.1.symm hs4U.2.symm
    rw [ha]; rfl
  unfold ordCiosStep; rw [h1]; unfold ordMontStep6
  have hu0 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 0 = u0.toNat := rfl
  have hu1 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 1 = u1.toNat := rfl
  have hu2 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 2 = u2.toNat := rfl
  have hu3 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 3 = u3.toNat := rfl
  have hu4 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 4 = s4.toNat := rfl
  have hu5 : limb [u0.toNat, u1.toNat, u2.toNat, u3.toNat, s4.toNat, u5.toNat] 5 = u5.toNat := rfl
  dsimp only; rw [hu0, hu1, hu2, hu3, hu4, hu5, ← hmBvNat]
  generalize hrow2_def : mulRowAcc4 (limb n256Limbs 0) (limb n256Limbs 1) (limb n256Limbs 2)
    (limb n256Limbs 3) mBv.toNat u0.toNat u1.toNat u2.toNat u3.toNat = row2 at hmr2_limbs ⊢
  have hrl1 : limb row2 1 = q0.toNat := by
    have h := congrArg (fun l => l.getD 0 0) hmr2_limbs
    simpa [limb, List.getD_eq_getElem?_getD, List.getElem?_drop] using h
  have hrl2 : limb row2 2 = q1.toNat := by
    have h := congrArg (fun l => l.getD 1 0) hmr2_limbs
    simpa [limb, List.getD_eq_getElem?_getD, List.getElem?_drop] using h
  have hrl3 : limb row2 3 = q2.toNat := by
    have h := congrArg (fun l => l.getD 2 0) hmr2_limbs
    simpa [limb, List.getD_eq_getElem?_getD, List.getElem?_drop] using h
  have hrl4 : limb row2 4 = cm3Bv.toNat := by
    have h := congrArg (fun l => l.getD 3 0) hmr2_limbs
    simpa [limb, List.getD_eq_getElem?_getD, List.getElem?_drop] using h
  have ha2 : addCarry64 0 s4.toNat cm3Bv.toNat = (sh.toNat, ch.toNat) :=
    Prod.ext hshU.1.symm hshU.2.symm
  change [q0.toNat, q1.toNat, q2.toNat, sh.toNat, nt4.toNat] =
    (match addCarry64 0 s4.toNat (limb row2 4) with
     | (r3, ch') => [limb row2 1, limb row2 2, limb row2 3, r3, u5.toNat + ch'])
  rw [hrl1, hrl2, hrl3, hrl4, ha2]; dsimp only; rw [← hnt4Nat]

/-- Reusable `ecdsa_mul64_128` call step preserving `m'.inter ro.mem = ∅`. -/
private theorem mul64_call_step {ro : RoState} {Γ : Env} {X : XPost}
    {a b pLo pHi : BitVec 64} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hMul64 : Γ.Has "ecdsa_mul64_128" ecdsaMul64128Spec)
    (hm0 : (region pLo 8 ⋆ region pHi 8 ⋆ F) m0) (hd0 : m0.inter ro.mem = ∅) :
    let loV := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1
    let hiV := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2
    ∃ P E,
      Γ "ecdsa_mul64_128" [i64, i64, i64, i64] [] (a, b, pLo, pHi, ()) m0 P E ∧
      (∀ r m1, P r m1 → (cell64 pLo loV ⋆ cell64 pHi hiV ⋆ F) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  dsimp only
  let loV := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1
  let hiV := BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2
  obtain ⟨mR, hmEq, hmRP⟩ := sep_exists_split (by fperm hm0 : (F ⋆ (region pLo 8 ⋆
    region pHi 8)) m0)
  have hmLH : (region pLo 8 ⋆ region pHi 8 ⋆ Eq mR) m0 := by fperm hmEq
  refine ⟨fun _ m1 => (cell64 pLo loV ⋆ cell64 pHi hiV ⋆ F) m1 ∧ m1.inter ro.mem = ∅, X,
    hMul64 _ _ _ _ ⟨Eq mR, hmLH, fun m1 hm1 => ⟨by
      have h := sep_subst_eq_l (by fperm hm1 : (Eq mR ⋆ _) m1) hmRP; fperm h,
      by
        obtain ⟨bLo0, hbLo0, hAtLo⟩ := sep_region_to_bytes (by fperm hmLH :
          (region pLo 8 ⋆ (region pHi 8 ⋆ Eq mR)) m0)
        obtain ⟨bHi0, hbHi0, hAtHi⟩ := sep_region_to_bytes (by fperm hAtLo :
          (region pHi 8 ⋆ (Eq (bLo0.At pLo) ⋆ Eq mR)) m0)
        obtain ⟨c1, c2, hu1, _, hc1, hc2⟩ := sep_iff.mp (by fperm hAtHi :
          ((Eq (bLo0.At pLo) ⋆ Eq (bHi0.At pHi)) ⋆ Eq mR) m0)
        obtain ⟨d1, d2, hu2, _, hd1, hd2⟩ := sep_iff.mp (by
          have h1 := array64_to_bytes_sep (xs := [loV]) (by simp)
            (by simp [array64]; fperm hm1 : (array64 pLo [loV] ⋆ _) m1)
          have h2 := array64_to_bytes_sep (xs := [hiV]) (by simp)
            (by simp [array64]; fperm h1 : (array64 pHi [hiV] ⋆ _) m1)
          fperm h2 : ((Eq ((bytes64 [loV]).At pLo) ⋆ Eq ((bytes64 [hiV]).At pHi)) ⋆ Eq mR) m1)
        apply Std.ExtHashMap.ext_getElem?; intro kk
        have hn : (m0.inter ro.mem)[kk]? = none := by rw [hd0]; simp
        by_cases hkr : kk ∈ ro.mem
        · simp [Std.ExtHashMap.getElem?_inter, hkr] at hn ⊢
          intro hk3
          rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk3
          apply hn; rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          rcases hk3 with hk12 | hkr'
          · left
            obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp hc1
            obtain ⟨e1, e2, hue, _, he1, he2⟩ := sep_iff.mp hd1
            rw [← hue, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk12
            rw [← hua, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
            rcases hk12 with hkL | hkH
            · left; rw [← ha1]; rw [← he1] at hkL
              obtain ⟨x, hx, rfl⟩ := (mem_At_iff _ _ _).mp hkL
              exact (mem_At_iff _ _ _).mpr ⟨x, by simp [bytes64_length] at hx; omega, rfl⟩
            · right; rw [← ha2]; rw [← he2] at hkH
              obtain ⟨x, hx, rfl⟩ := (mem_At_iff _ _ _).mp hkH
              exact (mem_At_iff _ _ _).mpr ⟨x, by simp [bytes64_length] at hx; omega, rfl⟩
          · exact Or.inr (hc2 ▸ hd2 ▸ hkr')
        · simp [hkr]⟩⟩,
    fun ⟨⟩ m1 h => h, fun _ _ _ _ hx => hx⟩

private theorem om_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.signExtend w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.sext n w) a) k) m := hk

private theorem om_ofBool {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a : Arg Val .bool}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat n a.val.toNat, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.ofBool n) a) k) m := hk

private theorem om_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.add (.bits n)) a b) k) m := hk

private theorem om_sub {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val - b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.sub (.bits n)) a b) k) m := hk

private theorem om_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val * b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.mul (.bits n)) a b) k) m := hk

private theorem om_shl {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val <<< (b.val.toNat % n), ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.shl (.bits n)) a b) k) m := hk

private theorem om_cmp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {op : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (CmpOp.evalBits op a.val b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.cmp op (.bits n)) a b) k) m := hk

private theorem om_roAddr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {s : Sym} {p : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} (ha : ro.addr s = some p)
    (hk : wpRoInd ro Γ Ψ Q X (k p) m) : wpRoInd ro Γ Ψ Q X (.roAddr s k) m := ⟨p, ha, hk⟩

private theorem om_load {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t : Ty} {a : Arg Val i64} {v : Val t}
    {k : Val t → Expr Val Cont rs} (hl : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) : wpRoInd ro Γ Ψ Q X (.load t a k) m := ⟨v, hl, hk⟩

private theorem om_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val Cont rs} (hs : storeOk m t a.val)
    (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a.val v.val)) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v a k) m := ⟨hs, hk⟩

private theorem om_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {P : Post bs} {E : XPost}
    (hc : Γ f as bs (vals args) m P E)
    (hp : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m')
    (he : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m := ⟨P, E, hc, hp, he⟩

private theorem om_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : Arg Val .bool} {t f : Expr Val Cont rs}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X f m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t f) m := ⟨ht, hf⟩

private theorem om_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {j : Cont ts} {args : Tup (Arg Val) ts}
    (h : j (vals args) m) : wpRoInd ro Γ Ψ Q X (.jump j args) m := h

/-- Stage 2 of one outer CIOS iteration: inner loop 2 (`j = 1..3`) + tail `t[3..5]` update,
factored as a standalone kernel barrier (`<= 230` LOC). -/
private theorem ord_mul_inner2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_m : Post []} {X_m : XPost} {pT pOrd pMlo pMhi : BitVec 64}
    {m mM3 : Mem 64} {R_ord : Mem 64 → Prop} {dMhi : Cont []}
    {u0 u1 u2 u3 s4 u5 mBv mLoV mHiV : BitVec 64}
    (hMul64 : Γ.Has "ecdsa_mul64_128" ecdsaMul64128Spec)
    (hOrdAddr : ro.addr "k_p256_order" = some pOrd)
    (hOrdMem : (Eq ((bytes64 (limbs64ToBv n256Limbs)).At pOrd) ⋆ R_ord) ro.mem)
    (hmM3 : (array64 pT [u0, u1, u2, u3, s4, u5] ⋆ cell64 pMlo mLoV ⋆ cell64 pMhi mHiV ⋆ Eq m) mM3)
    (hdM3 : mM3.inter ro.mem = ∅)
    (hFinish : ∀ (q0 q1 q2 : BitVec 64) (mF : Mem 64),
      (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2, u3] mBv 3).1 = [q0, q1, q2] →
      let cm3Bv := BitVec.ofNat 64 (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2, u3] mBv 3).2
      let sh := s4 + cm3Bv
      let ch : BitVec 64 := if sh.ult s4 then 1#64 else 0#64
      let nt4 := u5 + ch
      (array64 pT [q0, q1, q2, sh, nt4, 0#64] ⋆ cell64 pMlo mLoV ⋆ cell64 pMhi mHiV ⋆ Eq m) mF →
      mF.inter ro.mem = ∅ → dMhi () mF) :
    wpRoInd ro Γ Ψ Q_m X_m
      (.group (sig := [[i64, i64]]) (fun Js =>
        Blocks.cons (fun (st : Tup Val [i64, i64]) =>
          .let_ (op2 (.cmp .ult i64) (Arg.var st.2.1) (Arg.imm 4#64)) fun c =>
          .jnz (Arg.var c.1)
            (.stackalloc 8 8
              (fun pPlo2 dLo2 => .store (t := i64) (Arg.imm 0#64) (Arg.var pPlo2)
                (.stackalloc 8 8
                  (fun pPhi2 dHi2 => .store (t := i64) (Arg.imm 0#64) (Arg.var pPhi2)
                    (.roAddr "k_p256_order" fun pord =>
                     .let_ (op2 (.shl i64) (Arg.var st.2.1) (Arg.imm 3#64)) fun o1 =>
                     .let_ (op2 (.add i64) (Arg.var pord) (Arg.var o1.1)) fun p1 =>
                     .load i64 (Arg.var p1.1) fun nj =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_mul64_128"
                       (Arg.var mBv, Arg.var nj, Arg.var pPlo2, Arg.var pPhi2, ()) fun _ =>
                     .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o2 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o2.1)) fun p2 =>
                     .load i64 (Arg.var p2.1) fun tj =>
                     .load i64 (Arg.var pPlo2) fun plo =>
                     .let_ (op2 (.add i64) (Arg.var tj) (Arg.var plo)) fun s1 =>
                     .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o3 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o3.1)) fun p3 =>
                     .load i64 (Arg.var p3.1) fun tj2 =>
                     .let_ (op2 (.cmp .ult i64) (Arg.var s1.1) (Arg.var tj2)) fun c1b =>
                     .let_ (op1 (.ofBool 64) (Arg.var c1b.1)) fun c1 =>
                     .let_ (op2 (.add i64) (Arg.var s1.1) (Arg.var st.1)) fun s2 =>
                     .let_ (op2 (.cmp .ult i64) (Arg.var s2.1) (Arg.var s1.1)) fun c2b =>
                     .let_ (op1 (.ofBool 64) (Arg.var c2b.1)) fun c2 =>
                     .let_ (op2 (.sub i64) (Arg.var st.2.1) (Arg.imm 1#64)) fun jm1 =>
                     .let_ (op2 (.mul i64) (Arg.var jm1.1) (Arg.imm 8#64)) fun o4 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o4.1)) fun p4 =>
                     .store (t := i64) (Arg.var s2.1) (Arg.var p4.1)
                     (.load i64 (Arg.var pPhi2) fun phi =>
                      .let_ (op2 (.add i64) (Arg.var phi) (Arg.var c1.1)) fun cm1 =>
                      .let_ (op2 (.add i64) (Arg.var cm1.1) (Arg.var c2.1)) fun cm2 =>
                      .jump dHi2 (Arg.var cm2.1, ()))))
                  (fun (r : Tup Val [i64]) => .jump dLo2 (Arg.var r.1, ()))))
              (fun (r : Tup Val [i64]) =>
                .let_ (op2 (.add i64) (Arg.var st.2.1) (Arg.imm 1#64)) fun j1 =>
                .jump Js.1 (Arg.var r.1, Arg.var j1.1, ())))
            (.let_ (op1 (.sext 32 64) (Arg.imm 4#32)) fun x4 =>
             .let_ (op2 (.mul i64) (Arg.var x4.1) (Arg.imm 8#64)) fun o4 =>
             .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o4.1)) fun p4 =>
             .load i64 (Arg.var p4.1) fun t4v =>
             .let_ (op2 (.add i64) (Arg.var t4v) (Arg.var st.1)) fun sh =>
             .let_ (op1 (.sext 32 64) (Arg.imm 4#32)) fun x4b =>
             .let_ (op2 (.mul i64) (Arg.var x4b.1) (Arg.imm 8#64)) fun o4b =>
             .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o4b.1)) fun p4b =>
             .load i64 (Arg.var p4b.1) fun t4vb =>
             .let_ (op2 (.cmp .ult i64) (Arg.var sh.1) (Arg.var t4vb)) fun chb =>
             .let_ (op1 (.ofBool 64) (Arg.var chb.1)) fun ch =>
             .let_ (op1 (.sext 32 64) (Arg.imm 3#32)) fun x3 =>
             .let_ (op2 (.mul i64) (Arg.var x3.1) (Arg.imm 8#64)) fun o3 =>
             .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o3.1)) fun p3 =>
             .store (t := i64) (Arg.var sh.1) (Arg.var p3.1)
             (.let_ (op1 (.sext 32 64) (Arg.imm 4#32)) fun x4c =>
              .let_ (op2 (.mul i64) (Arg.var x4c.1) (Arg.imm 8#64)) fun o4c =>
              .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o4c.1)) fun p4c =>
              .let_ (op1 (.sext 32 64) (Arg.imm 5#32)) fun x5 =>
              .let_ (op2 (.mul i64) (Arg.var x5.1) (Arg.imm 8#64)) fun o5 =>
              .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o5.1)) fun p5 =>
              .load i64 (Arg.var p5.1) fun t5v =>
              .let_ (op2 (.add i64) (Arg.var t5v) (Arg.var ch.1)) fun nt4 =>
              .store (t := i64) (Arg.var nt4.1) (Arg.var p4c.1)
              (.let_ (op1 (.sext 32 64) (Arg.imm 5#32)) fun x5b =>
               .let_ (op2 (.mul i64) (Arg.var x5b.1) (Arg.imm 8#64)) fun o5b =>
               .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o5b.1)) fun p5b =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var p5b.1)
               (.jump dMhi ())))))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.var (BitVec.ofNat 64
          (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2, u3] mBv 0).2), Arg.imm 1#64, ())))
      mM3 := by
  let ns : List (BitVec 64) := limbs64ToBv n256Limbs
  let uInit : List (BitVec 64) := [u0, u1, u2, u3]
  let F_m : Mem 64 → Prop := cell64 pMlo mLoV ⋆ cell64 pMhi mHiV ⋆ Eq m
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  refine wpRoInd_loop_mem (α := Nat)
    (proj := fun k => (BitVec.ofNat 64 (montRowPrefix ns uInit mBv k).2,
      BitVec.ofNat 64 (k + 1), ()))
    (μ := fun k => 3 - k)
    (Inv := fun k ml2 => k ≤ 3 ∧ ml2.inter ro.mem = ∅ ∧
      ∃ cur2 : List (BitVec 64), cur2.length = 6 ∧
        cur2.take k = (montRowPrefix ns uInit mBv k).1 ∧
        cur2.drop (k + 1) = uInit.drop (k + 1) ++ [s4, u5] ∧
        (array64 pT cur2 ⋆ F_m) ml2)
    (hentry := fun J2 hJ2 =>
      om_jump (hJ2 0 mM3 ⟨Nat.zero_le 3, hdM3, [u0, u1, u2, u3, s4, u5],
        rfl, rfl, rfl, by unfold F_m; fperm hmM3⟩))
    (hbody := fun J2 k ml2 ⟨hk, hmd2, cur2, hcur2L, hpref2, hsuf2, hml2⟩ ih2 => by
      simp only [Blocks.get]
      refine om_cmp (om_jnz ?_ ?_)
      · intro hcond
        have hklt : k < 3 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq] at hcond; omega
        refine wpRoInd_sa_z8 8 0 hml2 hmd2 fun pPlo2 mQ1 hmQ1 hdQ1 dLo2 hdLo2 => ?_
        refine wpRoInd_sa_z8 8 0 hmQ1 hdQ1 fun pPhi2 mQ2 hmQ2 hdQ2 dHi2 hdHi2 => ?_
        have hshl3k1 : BitVec.ofNat 64 (k + 1) <<< ((3#64 : BitVec 64).toNat % 64) =
            BitVec.ofNat 64 (8 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
        let nk1 := ns[k + 1]'(by show k + 1 < 4; omega)
        have hbrOrdQ : BytesReadable ro mQ2 pOrd (bytes64 ns) := Or.inr ⟨hdQ2, R_ord, hOrdMem⟩
        have hldNk1 : loadVal (roLoadMem ro.mem mQ2) i64 (pOrd + BitVec.ofNat 64 (8 * (k + 1))) =
            some nk1 :=
          load_u64_of_bytesReadable hbrOrdQ (i := k + 1) (by show k + 1 < 4; omega) (by decide)
        refine om_roAddr hOrdAddr (om_shl (om_add (om_load
          (by dsimp only [Arg.val]; rw [hshl3k1]; exact hldNk1) ?_)))
        let X_in2 : XPost := fun g cs xs mo =>
          (((X_m g cs xs ⋆ region pPlo2 8) ⋆ region pPhi2 8)) mo
        let qLoV := BitVec.ofNat 64 (mulSplit64 mBv.toNat nk1.toNat).1
        let qHiV := BitVec.ofNat 64 (mulSplit64 mBv.toNat nk1.toNat).2
        obtain ⟨Pm3, Em3, hCm3, hPm3, hEm3⟩ := mul64_call_step (ro := ro) (X := X_in2)
          (a := mBv) (b := nk1) hMul64
          (by fperm hmQ2 : (region pPlo2 8 ⋆ region pPhi2 8 ⋆ (array64 pT cur2 ⋆ F_m)) mQ2) hdQ2
        refine om_call (P := Pm3) (E := Em3) hCm3 (fun ⟨⟩ mQ3 hmQ3' => ?_) hEm3
        obtain ⟨hmQ3, hdQ3⟩ := hPm3 () mQ3 hmQ3'
        have hcur2k : cur2[k + 1]'(by omega) = uInit[k + 1]'(by show k + 1 < 4; omega) := by
          have := congrArg (fun l => l[0]?) hsuf2
          have hlhs : (cur2.drop (k + 1))[0]? = some (cur2[k + 1]'(by omega)) := by
            simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : k + 1 < cur2.length)]
          have hrhs : (uInit.drop (k + 1) ++ [s4, u5])[0]? =
              some (uInit[k + 1]'(by show k + 1 < 4; omega)) := by
            rw [List.getElem?_append_left (by simp [uInit]; omega)]
            simp [List.getElem?_drop, List.getElem?_eq_getElem
              (by show k + 1 < uInit.length; simp [uInit]; omega)]
          rw [hlhs, hrhs] at this; exact Option.some.inj this
        have hmul8k1 : BitVec.ofNat 64 (k + 1) * 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mul_comm]
        have hldTk1 : loadVal (roLoadMem ro.mem mQ3) i64 (pT + BitVec.ofNat 64 (8 * (k + 1))) =
            some (uInit[k + 1]'(by show k + 1 < 4; omega)) := by
          rw [← hcur2k]; exact array64_load_idx (i := k + 1) (by omega) (by fperm hmQ3)
        have hldQLo : loadVal (roLoadMem ro.mem mQ3) i64 pPlo2 = some qLoV :=
          load_cell64_ro (by fperm hmQ3)
        refine om_mul (om_add (om_load (by dsimp only [Arg.val]; rw [hmul8k1]; exact hldTk1)
          (om_load hldQLo (om_add (om_mul (om_add (om_load
            (by dsimp only [Arg.val]; rw [hmul8k1]; exact hldTk1)
            (om_cmp (om_ofBool (om_add (om_cmp (om_ofBool (om_sub (om_mul (om_add ?_)))))))))))))))
        let cmBv := BitVec.ofNat 64 (montRowPrefix ns uInit mBv k).2
        have hstep2 := bv64_mul_add_step mBv nk1 (uInit[k + 1]'(by show k + 1 < 4; omega)) cmBv
        have hcomm2 : mulAddStep mBv.toNat nk1.toNat
            (uInit[k + 1]'(by show k + 1 < 4; omega)).toNat cmBv.toNat =
            mulAddStep (ns.getD (k + 1) 0#64).toNat mBv.toNat
              (uInit.getD (k + 1) 0#64).toNat (montRowPrefix ns uInit mBv k).2 := by
          have hgn : ns.getD (k + 1) 0#64 = nk1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          have hgu : uInit.getD (k + 1) 0#64 = uInit[k + 1]'(by show k + 1 < 4; omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          have hcmE : cmBv.toNat = (montRowPrefix ns uInit mBv k).2 := by
            dsimp only [cmBv]; rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (montRowPrefix_len ns uInit mBv k).2]
          rw [hgn, hgu, hcmE]; unfold mulAddStep; rw [Nat.mul_comm]
        let q2Bv := (uInit[k + 1]'(by show k + 1 < 4; omega) + qLoV) + cmBv
        have hq2Eq : q2Bv = BitVec.ofNat 64 (mulAddStep (ns.getD (k + 1) 0#64).toNat
            mBv.toNat (uInit.getD (k + 1) 0#64).toNat (montRowPrefix ns uInit mBv k).2).1 := by
          rw [← hcomm2]; exact hstep2.1
        have hcmNext : (qHiV + (if (uInit[k + 1]'(by show k + 1 < 4; omega) + qLoV).ult
              (uInit[k + 1]'(by show k + 1 < 4; omega)) then 1#64 else 0#64) +
            (if q2Bv.ult (uInit[k + 1]'(by show k + 1 < 4; omega) + qLoV) then 1#64 else 0#64)) =
            BitVec.ofNat 64 (montRowPrefix ns uInit mBv (k + 1)).2 := by
          have h2 := hstep2.2; rw [hcomm2] at h2; exact h2
        have hsub1 : (BitVec.ofNat 64 (k + 1) - 1#64) * 8#64 = BitVec.ofNat 64 (8 * k) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega
        obtain ⟨hstQ, hmQ4⟩ := array64_store_idx (i := k) (by omega : k < cur2.length)
          q2Bv (by fperm hmQ3 : (array64 pT cur2 ⋆ (cell64 pPlo2 qLoV ⋆ cell64 pPhi2 qHiV ⋆
            F_m)) mQ3)
        have hdQ4 := storeMem_inter_eq_empty_of_disjoint (v := q2Bv) hdQ3 hstQ
        have hldQHi : loadVal (roLoadMem ro.mem (storeMem mQ3 i64
            (pT + BitVec.ofNat 64 (8 * k)) q2Bv)) i64 pPhi2 = some qHiV :=
          load_cell64_ro (by fperm hmQ4)
        refine om_store (by dsimp only [Arg.val]; rw [hsub1]; exact hstQ) ?_
        refine om_load (by dsimp only [Arg.val]; rw [hsub1]; exact hldQHi) (om_add (om_add
          (om_jump ?_)))
        have hmQ4Reg : ((array64 pT (cur2.set k q2Bv) ⋆ F_m) ⋆ region pPlo2 8 ⋆
            region pPhi2 8) (storeMem mQ3 i64 (pT + BitVec.ofNat 64 (8 * k)) q2Bv) := by
          have h1 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h))
            (by fperm hmQ4 : (cell64 pPhi2 qHiV ⋆ _) _)
          have h2 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h))
            (by fperm h1 : (cell64 pPlo2 qLoV ⋆ _) _)
          fperm h2
        let cmNextBv := BitVec.ofNat 64 (montRowPrefix ns uInit mBv (k + 1)).2
        dsimp only [vals, Arg.val, CmpOp.evalBits]
        rw [hsub1, hzext, hzext, hcmNext]
        refine hdHi2 (cmNextBv, ()) _ (fun ml' => ((array64 pT (cur2.set k q2Bv) ⋆ F_m) ⋆
            region pPlo2 8) ml' ∧ ml'.inter ro.mem = ∅)
          (sep_inter_empty_l (by fperm hmQ4Reg) hdQ4)
          fun mAH ⟨hmAH, hdAH⟩ => om_jump (hdLo2 (cmNextBv, ()) mAH
            (fun ml' => (array64 pT (cur2.set k q2Bv) ⋆ F_m) ml' ∧ ml'.inter ro.mem = ∅)
            (sep_inter_empty_l (by fperm hmAH) hdAH)
            fun mAL ⟨hmAL, hdAL⟩ => om_add (om_jump (by
              dsimp only [vals, Arg.val]
              have hadd1 : BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : k + 1 + 1 < 2 ^ 64)]
              rw [hadd1]
              have hpref2' : (cur2.set k q2Bv).take (k + 1) = (montRowPrefix ns uInit mBv (k +
                1)).1 := by
                rw [List.take_succ_eq_append_getElem (by simp [hcur2L]; omega),
                  List.take_set_of_le (Nat.le_refl k), hpref2, List.getElem_set_self, hq2Eq]; rfl
              have hsuf2' : (cur2.set k q2Bv).drop (k + 1 + 1) = uInit.drop (k + 1 + 1) ++ [s4,
                u5] := by
                rw [List.drop_set_of_lt (by omega), ← List.drop_drop, hsuf2,
                  List.drop_append_of_le_length (by simp [uInit]; omega), List.drop_drop]
              exact ih2 (k + 1) mAL (by omega)
                ⟨by omega, hdAL, cur2.set k q2Bv, by simp [hcur2L], hpref2', hsuf2', hmAL⟩)))
      · intro hcond
        have hkeq : k = 3 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not] at hcond; omega
        subst hkeq
        have hqL := (montRowPrefix_len ns uInit mBv 3).1
        rcases hmr2 : (montRowPrefix ns uInit mBv 3).1 with
          _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩⟩ <;> try (simp [hmr2] at hqL; done)
        rcases cur2 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;>
          try (simp at hcur2L; done)
        rw [hmr2] at hpref2
        simp only [List.take] at hpref2
        injection hpref2 with hc0 hpref2'; injection hpref2' with hc1 hpref2''
        injection hpref2'' with hc2; subst c0 c1 c2
        simp only [List.drop, uInit] at hsuf2
        injection hsuf2 with hc4 hsuf2'; injection hsuf2' with hc5
        subst c4 c5
        let cm3Bv := BitVec.ofNat 64 (montRowPrefix ns uInit mBv 3).2
        let sh := s4 + cm3Bv
        let ch : BitVec 64 := if sh.ult s4 then 1#64 else 0#64
        let nt4 := u5 + ch
        have ha3 : BitVec.signExtend 64 3#32 * 8#64 = 24#64 := by decide
        have ha4 : BitVec.signExtend 64 4#32 * 8#64 = 32#64 := by decide
        have ha5 : BitVec.signExtend 64 5#32 * 8#64 = 40#64 := by decide
        have hldS4 : loadVal (roLoadMem ro.mem ml2) i64 (pT + 32#64) = some s4 :=
          array64_load_idx (ro := ro) (i := 4) (by simp) hml2
        obtain ⟨hst3, hm_3⟩ := array64_store_idx (i := 3) (by simp) sh hml2
        have hd_3 := storeMem_inter_eq_empty_of_disjoint (v := sh) hmd2 hst3
        have hldU5 : loadVal (roLoadMem ro.mem _) i64 (pT + 40#64) = some u5 :=
          array64_load_idx (ro := ro) (i := 5) (by simp) hm_3
        obtain ⟨hst4', hm_4'⟩ := array64_store_idx (i := 4) (by simp) nt4 hm_3
        have hd_4' := storeMem_inter_eq_empty_of_disjoint (v := nt4) hd_3 hst4'
        obtain ⟨hst5', hm_5'⟩ := array64_store_idx (i := 5) (by simp) 0#64 hm_4'
        have hd_5' := storeMem_inter_eq_empty_of_disjoint (v := 0#64) hd_4' hst5'
        refine om_sext (om_mul (om_add (om_load (by dsimp only [Arg.val]; rw [ha4]; exact hldS4)
          (om_add ?_))))
        refine om_sext (om_mul (om_add (om_load (by dsimp only [Arg.val]; rw [ha4]; exact hldS4)
          (om_cmp (om_ofBool ?_)))))
        refine om_sext (om_mul (om_add (om_store
          (by dsimp only [Arg.val]; rw [ha3]; exact hst3) ?_)))
        refine om_sext (om_mul (om_add (om_sext (om_mul (om_add (om_load
          (by dsimp only [Arg.val]; rw [ha3, ha5]; exact hldU5) (om_add ?_)))))))
        refine om_store (by dsimp only [Arg.val]; rw [ha3, ha4]; exact hst4') ?_
        refine om_sext (om_mul (om_add (om_store
          (by dsimp only [Arg.val, CmpOp.evalBits]; rw [ha3, ha4, ha5,
            hzext]; exact hst5') (om_jump ?_))))
        dsimp only [vals, Arg.val, CmpOp.evalBits]; rw [ha3, ha4, ha5, hzext]
        exact hFinish q0 q1 q2 _ hmr2 (by unfold F_m at hm_5'; fperm hm_5') hd_5')

/-- Stage 1 of one outer CIOS iteration: inner loop 1 (`j = 0..3`, `t[0..3] += ai * b[0..3]`),
factored as a standalone kernel barrier parametric over continuation `kExit`. -/
private theorem ord_mul_inner1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_t : Post []} {X_t : XPost} {pT b4 : BitVec 64}
    {m ml : Mem 64} {b0 b1 b2 b3 t0 t1 t2 t3 t4 ai : BitVec 64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont []}
    (hMul64 : Γ.Has "ecdsa_mul64_128" ecdsaMul64128Spec)
    (hbB : BytesReadable ro m b4 (bytes64 [b0, b1, b2, b3]))
    (hml : (array64 pT [t0, t1, t2, t3, t4, 0#64] ⋆ Eq m) ml)
    (hmd : ml.inter ro.mem = ∅)
    (hkExit : ∀ (u0 u1 u2 u3 : BitVec 64) (ml1 : Mem 64),
      (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).1 = [u0, u1, u2, u3] →
      (array64 pT [u0, u1, u2, u3, t4, 0#64] ⋆ Eq m) ml1 → ml1.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q_t X_t
        (kExit (BitVec.ofNat 64 (mulRowPrefix [b0, b1, b2, b3] [t0, t1, t2, t3] ai 4).2, 4#64,
          ())) ml1) :
    wpRoInd ro Γ Ψ Q_t X_t
      (.group (sig := [[i64, i64]]) (fun Js =>
        Blocks.cons (fun (st : Tup Val [i64, i64]) =>
          .let_ (op2 (.cmp .ult i64) (Arg.var st.2.1) (Arg.imm 4#64)) fun c =>
          .jnz (Arg.var c.1)
            (.stackalloc 8 8
              (fun pPlo dLo => .store (t := i64) (Arg.imm 0#64) (Arg.var pPlo)
                (.stackalloc 8 8
                  (fun pPhi dHi => .store (t := i64) (Arg.imm 0#64) (Arg.var pPhi)
                    (.let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o1 =>
                     .let_ (op2 (.add i64) (Arg.var b4) (Arg.var o1.1)) fun p1 =>
                     .load i64 (Arg.var p1.1) fun bj =>
                     .call (as := [i64, i64, i64, i64]) (bs := []) "ecdsa_mul64_128"
                       (Arg.var ai, Arg.var bj, Arg.var pPlo, Arg.var pPhi, ()) fun _ =>
                     .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o2 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o2.1)) fun p2 =>
                     .load i64 (Arg.var p2.1) fun tj =>
                     .load i64 (Arg.var pPlo) fun plo =>
                     .let_ (op2 (.add i64) (Arg.var tj) (Arg.var plo)) fun s1 =>
                     .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o3 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o3.1)) fun p3 =>
                     .load i64 (Arg.var p3.1) fun tj2 =>
                     .let_ (op2 (.cmp .ult i64) (Arg.var s1.1) (Arg.var tj2)) fun c1b =>
                     .let_ (op1 (.ofBool 64) (Arg.var c1b.1)) fun c1 =>
                     .let_ (op2 (.add i64) (Arg.var s1.1) (Arg.var st.1)) fun s2 =>
                     .let_ (op2 (.cmp .ult i64) (Arg.var s2.1) (Arg.var s1.1)) fun c2b =>
                     .let_ (op1 (.ofBool 64) (Arg.var c2b.1)) fun c2 =>
                     .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o4 =>
                     .let_ (op2 (.add i64) (Arg.var pT) (Arg.var o4.1)) fun p4 =>
                     .store (t := i64) (Arg.var s2.1) (Arg.var p4.1)
                     (.load i64 (Arg.var pPhi) fun phi =>
                      .let_ (op2 (.add i64) (Arg.var phi) (Arg.var c1.1)) fun cN1 =>
                      .let_ (op2 (.add i64) (Arg.var cN1.1) (Arg.var c2.1)) fun cN2 =>
                      .jump dHi (Arg.var cN2.1, ()))))
                  (fun (r : Tup Val [i64]) => .jump dLo (Arg.var r.1, ()))))
              (fun (r : Tup Val [i64]) =>
                .let_ (op2 (.add i64) (Arg.var st.2.1) (Arg.imm 1#64)) fun j1 =>
                .jump Js.1 (Arg.var r.1, Arg.var j1.1, ())))
            (kExit st))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 0#64, Arg.imm 0#64, ()))) ml := by
  let bs : List (BitVec 64) := [b0, b1, b2, b3]
  let tInit : List (BitVec 64) := [t0, t1, t2, t3]
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  refine wpRoInd_loop_mem (α := Nat)
    (proj := fun j => (BitVec.ofNat 64 (mulRowPrefix bs tInit ai j).2, BitVec.ofNat 64 j, ()))
    (μ := fun j => 4 - j)
    (Inv := fun j ml1 => j ≤ 4 ∧ ml1.inter ro.mem = ∅ ∧
      ∃ cur : List (BitVec 64), cur.length = 6 ∧
        cur.take j = (mulRowPrefix bs tInit ai j).1 ∧
        cur.drop j = tInit.drop j ++ [t4, 0#64] ∧
        (array64 pT cur ⋆ Eq m) ml1)
    (hentry := fun J1 hJ1 =>
      om_jump (hJ1 0 ml ⟨Nat.zero_le 4, hmd, [t0, t1, t2, t3, t4, 0#64], rfl, rfl, rfl, hml⟩))
    (hbody := fun J1 j ml1 ⟨hj, hmd1, cur, hcurL, hpref1, hsuf1, hml1⟩ ih1 => by
      simp only [Blocks.get]
      refine om_cmp (om_jnz ?_ ?_)
      · intro hcond
        have hjlt : j < 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq] at hcond; exact hcond
        refine wpRoInd_sa_z8 8 0 hml1 hmd1 fun pPlo mP1 hmP1 hdP1 dLo hdLo => ?_
        refine wpRoInd_sa_z8 8 0 hmP1 hdP1 fun pPhi mP2 hmP2 hdP2 dHi hdHi => ?_
        have hmul8j : BitVec.ofNat 64 j * 8#64 = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mul_comm]
        let bj := bs[j]'(by show j < 4; omega)
        have hbBl : BytesReadable ro mP2 b4 (bytes64 bs) := by
          rcases hbB with ⟨Rx, hRx⟩ | ⟨_, R_ro, hro⟩
          · exact Or.inl ⟨Rx ⋆ (region pPhi 8 ⋆ region pPlo 8 ⋆ array64 pT cur), by
              have h := sep_subst_eq_l (by fperm hmP2 : (Eq m ⋆ _) mP2) hRx; fperm h⟩
          · exact Or.inr ⟨hdP2, R_ro, hro⟩
        have hldBj : loadVal (roLoadMem ro.mem mP2) i64 (b4 + BitVec.ofNat 64 (8 * j)) = some bj :=
          load_u64_of_bytesReadable hbBl (i :=
            j) (by show j < 4; omega) (by show 8 * 4 < 2 ^ 64; decide)
        refine om_mul (om_add (om_load (by dsimp only [Arg.val]; rw [hmul8j]; exact hldBj) ?_))
        let X_inner : XPost := fun g cs xs mo => ((X_t g cs xs ⋆ region pPlo 8) ⋆ region pPhi 8) mo
        let pLoV := BitVec.ofNat 64 (mulSplit64 ai.toNat bj.toNat).1
        let pHiV := BitVec.ofNat 64 (mulSplit64 ai.toNat bj.toNat).2
        obtain ⟨Pm1, Em1, hCm1, hPm1, hEm1⟩ := mul64_call_step (ro := ro) (X := X_inner)
          (a := ai) (b := bj) hMul64
          (by fperm hmP2 : (region pPlo 8 ⋆ region pPhi 8 ⋆ (array64 pT cur ⋆ Eq m)) mP2) hdP2
        refine om_call (P := Pm1) (E := Em1) hCm1 (fun ⟨⟩ mP3 hmP3' => ?_) hEm1
        obtain ⟨hmP3, hdP3⟩ := hPm1 () mP3 hmP3'
        have hcurj : cur[j]'(by omega) = tInit[j]'(by show j < 4; omega) := by
          have := congrArg (fun l => l[0]?) hsuf1
          have hlhs : (cur.drop j)[0]? = some (cur[j]'(by omega)) := by
            simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : j < cur.length)]
          have hrhs : (tInit.drop j ++ [t4, 0#64])[0]? = some (tInit[j]'(by show j < 4; omega)) :=
            by
            rw [List.getElem?_append_left (by simp [tInit]; omega)]
            simp [List.getElem?_drop, List.getElem?_eq_getElem
              (by show j < tInit.length; simp [tInit]; omega)]
          rw [hlhs, hrhs] at this; exact Option.some.inj this
        have hldTj : loadVal (roLoadMem ro.mem mP3) i64 (pT + BitVec.ofNat 64 (8 * j)) =
            some (tInit[j]'(by show j < 4; omega)) := by
          rw [← hcurj]; exact array64_load_idx (i := j) (by omega) (by fperm hmP3)
        have hldLo : loadVal (roLoadMem ro.mem mP3) i64 pPlo = some pLoV :=
          load_cell64_ro (by fperm hmP3)
        refine om_mul (om_add (om_load (by dsimp only [Arg.val]; rw [hmul8j]; exact hldTj)
          (om_load hldLo (om_add (om_mul (om_add (om_load
            (by dsimp only [Arg.val]; rw [hmul8j]; exact hldTj)
            (om_cmp (om_ofBool (om_add (om_cmp (om_ofBool (om_mul (om_add ?_))))))))))))))
        let cBv := BitVec.ofNat 64 (mulRowPrefix bs tInit ai j).2
        have hstep := bv64_mul_add_step ai bj (tInit[j]'(by show j < 4; omega)) cBv
        have hmulComm : mulAddStep ai.toNat bj.toNat (tInit[j]'(by show j < 4; omega)).toNat
            cBv.toNat =
            mulAddStep (bs.getD j 0#64).toNat ai.toNat (tInit.getD j 0#64).toNat
              (mulRowPrefix bs tInit ai j).2 := by
          have hgb : bs.getD j 0#64 = bj := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          have hgt : tInit.getD j 0#64 = tInit[j]'(by show j < 4; omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          have hcEq : cBv.toNat = (mulRowPrefix bs tInit ai j).2 := by
            dsimp only [cBv]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mulRowPrefix_len bs tInit ai j).2]
          rw [hgb, hgt, hcEq]; unfold mulAddStep; rw [Nat.mul_comm]
        let s2Bv := (tInit[j]'(by show j < 4; omega) + pLoV) + cBv
        have hs2Eq : s2Bv = BitVec.ofNat 64 (mulAddStep (bs.getD j 0#64).toNat ai.toNat
            (tInit.getD j 0#64).toNat (mulRowPrefix bs tInit ai j).2).1 := by
          rw [← hmulComm]; exact hstep.1
        have hcNext : (pHiV + (if (tInit[j]'(by show j < 4; omega) + pLoV).ult
              (tInit[j]'(by show j < 4; omega)) then 1#64 else 0#64) +
            (if s2Bv.ult (tInit[j]'(by show j < 4; omega) + pLoV) then 1#64 else 0#64)) =
            BitVec.ofNat 64 (mulRowPrefix bs tInit ai (j + 1)).2 := by
          have h2 := hstep.2; rw [hmulComm] at h2; exact h2
        obtain ⟨hstT, hmP4⟩ := array64_store_idx (i := j) (by omega : j < cur.length) s2Bv
          (by fperm hmP3 : (array64 pT cur ⋆ (cell64 pPlo pLoV ⋆ cell64 pPhi pHiV ⋆ Eq m)) mP3)
        have hdP4 := storeMem_inter_eq_empty_of_disjoint (v := s2Bv) hdP3 hstT
        have hldHi : loadVal (roLoadMem ro.mem (storeMem mP3 i64
            (pT + BitVec.ofNat 64 (8 * j)) s2Bv)) i64 pPhi = some pHiV :=
          load_cell64_ro (by fperm hmP4)
        refine om_store (by dsimp only [Arg.val]; rw [hmul8j]; exact hstT) ?_
        refine om_load (by dsimp only [Arg.val]; rw [hmul8j]; exact hldHi) (om_add (om_add
          (om_jump ?_)))
        have hmP4Reg : ((array64 pT (cur.set j s2Bv) ⋆ Eq m) ⋆ region pPlo 8 ⋆
            region pPhi 8) (storeMem mP3 i64 (pT + BitVec.ofNat 64 (8 * j)) s2Bv) := by
          have h1 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h))
            (by fperm hmP4 : (cell64 pPhi pHiV ⋆ _) _)
          have h2 := sep_mono (fun _ h => cell_to_region (b := 8)
            (by simpa only [cell64_eq_cell] using h))
            (by fperm h1 : (cell64 pPlo pLoV ⋆ _) _)
          fperm h2
        let cNextBv := BitVec.ofNat 64 (mulRowPrefix bs tInit ai (j + 1)).2
        dsimp only [vals, Arg.val, CmpOp.evalBits]
        rw [hmul8j, hzext, hzext, hcNext]
        refine hdHi (cNextBv, ()) _ (fun ml' => ((array64 pT (cur.set j s2Bv) ⋆ Eq m) ⋆
            region pPlo 8) ml' ∧ ml'.inter ro.mem = ∅)
          (sep_inter_empty_l (by fperm hmP4Reg) hdP4)
          fun mAfterHi ⟨hmAfterHi, hdAfterHi⟩ => om_jump (hdLo (cNextBv, ()) mAfterHi
            (fun ml' => (array64 pT (cur.set j s2Bv) ⋆ Eq m) ml' ∧ ml'.inter ro.mem = ∅)
            (sep_inter_empty_l (by fperm hmAfterHi) hdAfterHi)
            fun mAfterLo ⟨hmAfterLo, hdAfterLo⟩ => om_add (om_jump (by
              dsimp only [vals, Arg.val]
              have hadd1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)]
              rw [hadd1]
              have hpref1' : (cur.set j s2Bv).take (j + 1) = (mulRowPrefix bs tInit ai (j + 1)).1 :=
                by
                rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
                  List.take_set_of_le (Nat.le_refl j), hpref1, List.getElem_set_self, hs2Eq]; rfl
              have hsuf1' : (cur.set j s2Bv).drop (j + 1) = tInit.drop (j + 1) ++ [t4, 0#64] := by
                rw [List.drop_set_of_lt (by omega), ← List.drop_drop, hsuf1,
                  List.drop_append_of_le_length (by simp [tInit]; omega), List.drop_drop]
              exact ih1 (j + 1) mAfterLo (by omega)
                ⟨by omega, hdAfterLo, cur.set j s2Bv, by simp [hcurL], hpref1', hsuf1',
                  hmAfterLo⟩)))
      · intro hcond
        have hjeq : j = 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not] at hcond; omega
        subst hjeq
        have hcurSp : cur = (mulRowPrefix bs tInit ai 4).1 ++ [t4, 0#64] := by
          rw [← List.take_append_drop 4 cur, hpref1, hsuf1]; rfl
        have hmrL := (mulRowPrefix_len bs tInit ai 4).1
        rcases hmr : (mulRowPrefix bs tInit ai 4).1 with
          _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> try (simp [hmr] at hmrL; done)
        rw [hmr] at hcurSp
        have hcur6 : cur = [u0, u1, u2, u3, t4, 0#64] := hcurSp
        rw [hcur6] at hml1
        exact hkExit u0 u1 u2 u3 ml1 hmr hml1 hmd1)

private theorem sep_cells_to_regions {A B : Mem 64 → Prop} {p1 p2 v1 v2 : BitVec 64} {mx : Mem 64}
    (h : (A ⋆ cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ B) mx) :
    (((A ⋆ B) ⋆ region p1 8) ⋆ region p2 8) mx := by
  have h1 := sep_mono (fun _ hx => cell_to_region (b :=
    8) (by simpa only [cell64_eq_cell] using hx))
    (by fperm h : (cell64 p2 v2 ⋆ (A ⋆ cell64 p1 v1 ⋆ B)) mx)
  have h2 := sep_mono (fun _ hx => cell_to_region (b :=
    8) (by simpa only [cell64_eq_cell] using hx))
    (by fperm h1 : (cell64 p1 v1 ⋆ (A ⋆ B ⋆ region p2 8)) mx)
  fperm h2

private theorem ordCiosMul_eq_ciosIter4 (a b : List Nat) :
    ordCondSub5 (ciosIter a b 4) = ordCiosMul a b := by
  simp only [ordCiosMul, ciosIter]

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_ord_mul_mont`. -/
public theorem ecdsa_ord_mul_mont_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMul64 : Γ.Has "ecdsa_mul64_128" ecdsaMul64128Spec)
    (hSub5 : Γ.Has "ecdsa_ord_cond_sub5" (ecdsaOrdCondSub5Spec ro))
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, ecdsaOrdMulMontSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_ord_mul_mont_body a m Q X := by
  rintro ⟨out4, a4, b4, ⟨⟩⟩ m Q X ⟨hRo, hdisj, as, bs, R, haL, hbL, hm0, hbA, hbB, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at haL; done)
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hbL; done)
  let as : List (BitVec 64) := [a0, a1, a2, a3]
  let bs : List (BitVec 64) := [b0, b1, b2, b3]
  let ns : List (BitVec 64) := limbs64ToBv n256Limbs
  obtain ⟨pOrd, R_ord, hOrdAddr, _, hOrdMem⟩ := hRo.order
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  have liftBR : ∀ {p : BitVec 64} {xs : List UInt8}, BytesReadable ro m p xs →
      ∀ (P : Mem 64 → Prop) ml, (P ⋆ Eq m) ml → ml.inter ro.mem = ∅ →
        BytesReadable ro ml p xs := by
    intro p xs hbr P ml hml hmd
    rcases hbr with ⟨Rx, hRx⟩ | ⟨_, R_ro, hro⟩
    · exact Or.inl ⟨Rx ⋆ P, by
        have h := sep_subst_eq_l (by fperm hml : (Eq m ⋆ P) ml) hRx; fperm h⟩
    · exact Or.inr ⟨hmd, R_ro, hro⟩
  unfold Func.wpRoInd ecdsa_ord_mul_mont_body
  refine wpRoInd_sa_z8_zeros 5 (H := Eq m) rfl hdisj fun pT mA hmA hdisjA done hdone => ?_
  -- Initial zeroing loop `for (k = 0; k < 6; k++) t[k] = 0;`
  refine wpRoInd_loop_mem (α := Nat) (proj := fun k => (BitVec.ofNat 64 k, ()))
    (μ := fun k => 6 - k)
    (Inv := fun k ml => k ≤ 6 ∧ ml.inter ro.mem = ∅ ∧
      (array64 pT [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆ Eq m) ml)
    (hentry := fun J0 hJ0 =>
      om_jump (hJ0 0 mA ⟨Nat.zero_le 6, hdisjA, by simpa [List.replicate] using hmA⟩))
    (hbody := fun J0 k ml0 ⟨hk, hmd0, hml0⟩ ih0 => by
      simp only [Blocks.get]
      refine om_cmp (om_jnz ?_ ?_)
      · intro hcond
        have hklt : k < 6 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            show (6 : BitVec 64).toNat = 6 from rfl, decide_eq_true_eq] at hcond; exact hcond
        have hmul8k : BitVec.ofNat 64 k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * k) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mul_comm]
        obtain ⟨hst0, hm0'⟩ := array64_store_idx (i := k) (by show k < 6; omega) 0#64 hml0
        have hset0 : ([0#64, 0#64, 0#64, 0#64, 0#64, 0#64] : List (BitVec 64)).set k 0#64 =
            [0#64, 0#64, 0#64, 0#64, 0#64, 0#64] := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hset0] at hm0'
        have hadd1 : BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
        refine om_mul (om_add (om_store (by dsimp only [Arg.val]; rw [hmul8k]; exact hst0)
          (om_add (om_jump ?_))))
        dsimp only [vals, Arg.val]; rw [hmul8k, hadd1]
        exact ih0 (k + 1) _ (by omega) ⟨by omega, storeMem_inter_eq_empty_of_disjoint hmd0 hst0,
          hm0'⟩
      · intro hcond
        have hkeq : k = 6 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            show (6 : BitVec 64).toNat = 6 from rfl, decide_eq_false_iff_not] at hcond; omega
        -- Outer 4-iteration CIOS loop
        refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
          (μ := fun i => 4 - i)
          (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧
            ∃ t0 t1 t2 t3 t4 : BitVec 64,
              bvToLimbs64 [t0, t1, t2, t3, t4] = ciosIter (bvToLimbs64 as) (bvToLimbs64 bs) i ∧
              (array64 pT [t0, t1, t2, t3, t4, 0#64] ⋆ Eq m) ml)
          (hentry := fun J hJ =>
            om_jump (hJ 0 ml0 ⟨Nat.zero_le 4, hmd0, 0#64, 0#64, 0#64, 0#64, 0#64, rfl, hml0⟩))
          (hbody := fun J i ml ⟨hi, hmd, t0, t1, t2, t3, t4, hciosI, hml⟩ ih => by
            simp only [Blocks.get]
            refine om_cmp (om_jnz ?_ ?_)
            · intro hcond
              have hilt : i < 4 := by
                dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                  show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq] at hcond; exact hcond
              have hmul8i : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
              have hbAl := liftBR hbA (array64 pT [t0, t1, t2, t3, t4, 0#64]) ml hml hmd
              let ai := as[i]'(by show i < 4; omega)
              have hldAi : loadVal (roLoadMem ro.mem ml) i64 (a4 + BitVec.ofNat 64 (8 * i)) =
                some ai :=
                load_u64_of_bytesReadable hbAl (i :=
                  i) (by show i < 4; omega) (by show 8 * 4 < 2 ^ 64; decide)
              refine om_mul (om_add (om_load
                (by dsimp only [Arg.val]; rw [hmul8i]; exact hldAi) ?_))
              -- Dispatch inner loop 1 (`ord_mul_inner1`)!
              refine ord_mul_inner1 (ai := ai) hMul64 hbB hml hmd
                fun u0 u1 u2 u3 ml1 hmr hml1 hmd1 => ?_
              obtain ⟨c4Bv, hc4Eq⟩ : ∃ x, x = BitVec.ofNat 64 (mulRowPrefix bs [t0, t1, t2,
                t3] ai 4).2 :=
                ⟨_, rfl⟩
              rw [← hc4Eq]
              let s4 := t4 + c4Bv
              let u5 : BitVec 64 := if s4.ult t4 then 1#64 else 0#64
              have ha0 : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
              have ha4 : BitVec.signExtend 64 (4 : BitVec 32) * (8 : BitVec 64) = 32#64 := by decide
              have ha5 : BitVec.signExtend 64 (5 : BitVec 32) * (8 : BitVec 64) = 40#64 := by decide
              have hldT4 : loadVal (roLoadMem ro.mem ml1) i64 (pT + 32#64) = some t4 :=
                array64_load_idx (ro := ro) (i := 4) (by show 4 < 6; decide) hml1
              obtain ⟨hst5, hm_t5⟩ := array64_store_idx (i := 5) (by show 5 < 6; decide) u5 hml1
              have hd_t5 := storeMem_inter_eq_empty_of_disjoint (v := u5) hmd1 hst5
              obtain ⟨hst4, hm_t4⟩ := array64_store_idx (i := 4) (by show 4 < 6; decide) s4 hm_t5
              have hd_t4 := storeMem_inter_eq_empty_of_disjoint (v := s4) hd_t5 hst4
              have hldT0 : loadVal (roLoadMem ro.mem
                  (storeMem (storeMem ml1 i64 (pT + 40#64) u5) i64 (pT + 32#64) s4)) i64 pT =
                    some u0 := by
                have h := array64_load_idx (ro := ro) (i := 0) (by show 0 < 6; decide) hm_t4
                simpa using h
              refine om_sext (om_mul (om_add (om_load
                (by dsimp only [Arg.val]; rw [ha4]; exact hldT4) (om_add ?_))))
              refine om_sext (om_mul (om_add (om_sext (om_mul (om_add
                (om_load (by dsimp only [Arg.val]; rw [ha4]; exact hldT4) (om_cmp
                  (om_ofBool ?_))))))))
              refine om_store (by dsimp only [Arg.val]; rw [ha5]; exact hst5) ?_
              refine om_sext (om_mul (om_add (om_store
                (by dsimp only [Arg.val, CmpOp.evalBits]; rw [ha4, ha5, hzext]; exact hst4) ?_)))
              refine om_sext (om_mul (om_add (om_load
                (by dsimp only [Arg.val, CmpOp.evalBits]; rw [ha0, ha4, ha5, hzext,
                  BitVec.add_zero]; exact hldT0)
                (om_mul ?_))))
              have hm_t4' : (array64 pT [u0, u1, u2, u3, s4, u5] ⋆ Eq m)
                  (storeMem (storeMem ml1 i64 (pT + BitVec.signExtend 64 (5 : BitVec 32) *
                    (8 : BitVec 64))
                    (BitVec.ofNat 64 ((t4 + c4Bv).ult t4).toNat)) i64
                    (pT + BitVec.signExtend 64 (4 : BitVec 32) * (8 : BitVec 64)) (t4 + c4Bv)) := by
                rw [ha4, ha5, hzext]; exact hm_t4
              have hd_t4' : (storeMem (storeMem ml1 i64 (pT + BitVec.signExtend 64 (5 : BitVec 32) *
                (8 : BitVec 64))
                    (BitVec.ofNat 64 ((t4 + c4Bv).ult t4).toNat)) i64
                    (pT + BitVec.signExtend 64 (4 : BitVec 32) * (8 : BitVec 64)) (t4 +
                      c4Bv)).inter ro.mem = ∅ := by
                rw [ha4, ha5, hzext]; exact hd_t4
              refine wpRoInd_sa_z8 8 0 hm_t4' hd_t4' fun pMlo mM1 hmM1 hdM1 dMlo hdMlo => ?_
              refine wpRoInd_sa_z8 8 0 hmM1 hdM1 fun pMhi mM2 hmM2 hdM2 dMhi hdMhi => ?_
              let X_m : XPost := fun g cs xs mo =>
                (((X g cs xs ⋆ region pT 48) ⋆ region pMlo 8) ⋆ region pMhi 8) mo
              let mBv : BitVec 64 := u0 * BitVec.ofNat 64 n256MontN0
              let n0Bv := ns[0]'(by decide)
              let mLoV := BitVec.ofNat 64 (mulSplit64 mBv.toNat n0Bv.toNat).1
              let mHiV := BitVec.ofNat 64 (mulSplit64 mBv.toNat n0Bv.toNat).2
              have hbrOrd2 : BytesReadable ro mM2 pOrd (bytes64 ns) := Or.inr ⟨hdM2, R_ord, hOrdMem⟩
              have hldN0 : loadVal (roLoadMem ro.mem mM2) i64 pOrd = some n0Bv := by
                have h := load_u64_of_bytesReadable hbrOrd2 (i := 0) (by decide) (by decide)
                simpa using h
              refine om_roAddr hOrdAddr (om_load hldN0 ?_)
              obtain ⟨Pm2, Em2, hCm2, hPm2, hEm2⟩ := mul64_call_step (ro := ro) (X := X_m)
                (a := mBv) (b := n0Bv) hMul64
                (by fperm hmM2 : (region pMlo 8 ⋆ region pMhi 8 ⋆
                  (array64 pT [u0, u1, u2, u3, s4, u5] ⋆ Eq m)) mM2) hdM2
              refine om_call (P := Pm2) (E := Em2) hCm2 (fun ⟨⟩ mM3 hmM3' => ?_) hEm2
              obtain ⟨hmM3, hdM3⟩ := hPm2 () mM3 hmM3'
              have hldU0 : loadVal (roLoadMem ro.mem mM3) i64 pT = some u0 := by
                have h := array64_load_idx (ro := ro) (i := 0)
                  (by show 0 < [u0, u1, u2, u3, s4, u5].length; simp)
                  (by fperm hmM3 : (array64 pT [u0, u1, u2, u3, s4, u5] ⋆ _) mM3)
                simpa using h
              have hldMlo : loadVal (roLoadMem ro.mem mM3) i64 pMlo = some mLoV :=
                load_cell64_ro (by fperm hmM3)
              have hldMhi : loadVal (roLoadMem ro.mem mM3) i64 pMhi = some mHiV :=
                load_cell64_ro (by fperm hmM3)
              refine om_sext (om_mul (om_add (om_load
                (by dsimp only [Arg.val]; rw [ha0, BitVec.add_zero]; exact hldU0)
                (om_load hldMlo (om_add (om_load hldMhi
                  (om_sext (om_mul (om_add (om_load
                    (by dsimp only [Arg.val]; rw [ha0, BitVec.add_zero]; exact hldU0)
                    (om_cmp (om_ofBool (om_add ?_)))))))))))))
              have hcm0 : mHiV + (if (u0 + mLoV).ult u0 then 1#64 else 0#64) =
                  BitVec.ofNat 64 (montRowPrefix ns [u0, u1, u2, u3] mBv 0).2 := by
                have h := bv64_mul_add_step0 mBv n0Bv u0
                dsimp only at h
                have hcomm : mulAddStep mBv.toNat n0Bv.toNat u0.toNat 0 =
                    mulAddStep (ns.getD 0 0#64).toNat mBv.toNat ([u0, u1, u2,
                      u3].getD 0 0#64).toNat 0 := by
                  unfold mulAddStep; rw [Nat.mul_comm]; rfl
                rw [hcomm] at h; exact h
              dsimp only [Arg.val, CmpOp.evalBits]; rw [hzext, hcm0]
              -- Dispatch inner loop 2 (`ord_mul_inner2`) -> release `pMhi`/`pMlo` -> step outer
              -- loop!
              refine ord_mul_inner2 (pMlo := pMlo) (pMhi := pMhi) (mBv := mBv)
                (mLoV := mLoV) (mHiV := mHiV)
                hMul64 hOrdAddr hOrdMem (by fperm hmM3) hdM3
                fun q0 q1 q2 m5' hmr2 hm_5' hd_5' => ?_
              obtain ⟨cm3Bv, hcm3Eq⟩ :
                  ∃ x, x = BitVec.ofNat 64 (montRowPrefix (limbs64ToBv n256Limbs) [u0, u1, u2,
                    u3] mBv 3).2 :=
                ⟨_, rfl⟩
              rw [← hcm3Eq] at hm_5'
              let sh := s4 + cm3Bv
              let ch : BitVec 64 := if sh.ult s4 then 1#64 else 0#64
              let nt4 := u5 + ch
              have hm5Reg : (((array64 pT [q0, q1, q2, sh, nt4, 0#64] ⋆ Eq m) ⋆
                  region pMlo 8) ⋆ region pMhi 8) m5' := sep_cells_to_regions hm_5'
              refine hdMhi () m5' (fun ml' => ((array64 pT [q0, q1, q2, sh, nt4, 0#64] ⋆
                  Eq m) ⋆ region pMlo 8) ml' ∧ ml'.inter ro.mem = ∅)
                (sep_inter_empty_l hm5Reg hd_5')
                fun mAH ⟨hmAH, hdAH⟩ => om_jump (hdMlo () mAH
                  (fun ml' => (array64 pT [q0, q1, q2, sh, nt4, 0#64] ⋆ Eq m) ml' ∧
                    ml'.inter ro.mem = ∅)
                  (sep_inter_empty_l hmAH hdAH)
                  fun mAL ⟨hmAL, hdAL⟩ => om_add (om_jump (by
                    dsimp only [vals, Arg.val]
                    have haddI : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
                    rw [haddI]
                    have hciosNext : bvToLimbs64 [q0, q1, q2, sh, nt4] =
                        ciosIter (bvToLimbs64 as) (bvToLimbs64 bs) (i + 1) := by
                      simp only [ciosIter, ← hciosI]
                      have haiEq : limb (bvToLimbs64 as) i = ai.toNat := by
                        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
                          rfl | rfl | rfl | rfl <;> rfl
                      rw [haiEq]
                      exact cios_step_limbs_eq b0 b1 b2 b3 t0 t1 t2 t3 t4 ai u0 u1 u2 u3
                        q0 q1 q2 c4Bv cm3Bv hmr hc4Eq hmr2 hcm3Eq
                    exact ih (i + 1) mAL (by omega)
                      ⟨by omega, hdAL, q0, q1, q2, sh, nt4, hciosNext, hmAL⟩)))
              -- Exit outer loop (`i = 4`): `ecdsa_ord_cond_sub5(out4, pT)` + `bssl_memzero_u8(pT,
              -- 48)`
            ·
              intro hcond
              have hieq : i = 4 := by
                dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
                  show (4 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not] at hcond; omega
              subst hieq
              refine om_sext (om_mul (om_add ?_))
              let X_out : XPost := fun g cs xs mo => (X g cs xs ⋆ region pT 48) mo
              let t5s : List (BitVec 64) := [t0, t1, t2, t3, t4]
              have hmSpT : (array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64 ⋆ region out4 32 ⋆ R) ml := by
                have h1 := sep_subst_eq_l (by fperm hml : (Eq m ⋆ array64 pT [t0, t1, t2, t3, t4,
                  0#64]) ml) hm0
                have h2 : array64 pT [t0, t1, t2, t3, t4, 0#64] =
                    (array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64) := by
                  funext mx; exact propext ⟨fun h => by
                    simp only [array64, t5s] at h ⊢
                    rw [show pT + (8 : BitVec 64) + (8 : BitVec 64) + (8 : BitVec 64) +
                        (8 : BitVec 64) + (8 : BitVec 64) = pT + 40#64 by bv_omega] at h
                    fperm h, fun h => by
                    simp only [array64, t5s] at h ⊢
                    rw [show pT + (8 : BitVec 64) + (8 : BitVec 64) + (8 : BitVec 64) +
                        (8 : BitVec 64) + (8 : BitVec 64) = pT + 40#64 by bv_omega]
                    fperm h⟩
                rw [h2] at h1; fperm h1
              have hfrT : EcdsaFrameReadable ro ml (array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64 ⋆ R)
                  pT (bytes64 t5s) := Or.inl fun mr hmr =>
                ⟨cell64 (pT + 40#64) 0#64 ⋆ R,
                  array64_to_bytes_sep (xs := t5s) (by show 8 * 5 ≤ 2 ^ 64; decide) (by fperm hmr)⟩
              have hse0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by
                decide
              refine om_call
                (P := fun _ m2 => ∃ rs : List (BitVec 64), rs.length = 4 ∧
                  bvToLimbs64 rs = ordCiosMul (bvToLimbs64 as) (bvToLimbs64 bs) ∧
                  (limbsVal bs < n256 →
                    limbsVal rs = ordMontMul (limbsVal as) (limbsVal bs) ∧ limbsVal rs < n256) ∧
                  (array64 out4 rs ⋆ array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64 ⋆ R) m2)
                (E := X_out)
                (by
                  dsimp only [vals, Arg.val]; rw [hse0m, BitVec.add_zero]
                  exact hSub5 _ _ _ _ ⟨hRo, hmd, t5s, array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64 ⋆ R,
                    rfl, by fperm hmSpT, hfrT, fun rs m2 hrsL hrsBv _ hm2 => by
                      have hciosEq : bvToLimbs64 rs = ordCiosMul (bvToLimbs64 as)
                        (bvToLimbs64 bs) := by
                        rw [hrsBv, hciosI]; exact ordCiosMul_eq_ciosIter4 _ _
                      refine ⟨rs, hrsL, hciosEq, fun hbsLt => ?_, by fperm hm2⟩
                      have haL4 : Limbs64 4 (bvToLimbs64 as) := limbs64_bvToLimbs64 as
                      have hbL4 : Limbs64 4 (bvToLimbs64 bs) := limbs64_bvToLimbs64 bs
                      have hvalA : evalSat (bvToLimbs64 as) = limbsVal as := by
                        rw [← evalBv64_eq_evalSat]; simp [evalBv64, limbsVal, as]
                      have hvalB : evalSat (bvToLimbs64 bs) = limbsVal bs := by
                        rw [← evalBv64_eq_evalSat]; simp [evalBv64, limbsVal, bs]
                      have hvalR : evalSat (bvToLimbs64 rs) = limbsVal rs := by
                        rw [← evalBv64_eq_evalSat]
                        rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;>
                          try (simp at hrsL; done)
                        simp [evalBv64, limbsVal]
                      have hspec := ordCiosMul_spec haL4 hbL4 (hvalB ▸ hbsLt)
                      rw [← hciosEq, hvalR, hvalA, hvalB] at hspec
                      exact ⟨hspec.2.2.1, hspec.2.2.2⟩⟩)
                (fun ⟨⟩ m2 ⟨rs, hrsL, hrsBv, hrsM, hm2⟩ => ?_) (fun _ _ _ _ hx => hx)
              -- `bssl_memzero_u8(pT, 48ULL)` and release `pT`
              refine om_sext (om_mul (om_add ?_))
              have hm2RegT : (region pT 48 ⋆ (array64 out4 rs ⋆ R)) m2 := by
                have h1 : (array64 pT [t0, t1, t2, t3, t4, 0#64] ⋆ (array64 out4 rs ⋆ R)) m2 := by
                  have h2 : array64 pT [t0, t1, t2, t3, t4, 0#64] =
                      (array64 pT t5s ⋆ cell64 (pT + 40#64) 0#64) := by
                    funext mx; exact propext ⟨fun h => by
                      simp only [array64, t5s] at h ⊢
                      rw [show pT + 8 + 8 + 8 + 8 + 8 = pT + 40#64 by bv_omega] at h
                      fperm h, fun h => by
                      simp only [array64, t5s] at h ⊢
                      rw [show pT + 8 + 8 + 8 + 8 + 8 = pT + 40#64 by bv_omega]
                      fperm h⟩
                  rw [h2]; fperm hm2
                exact array64_to_region_sep (xs := [t0, t1, t2, t3, t4, 0#64])
                  (by show 8 * 6 = 48; decide) (by decide) h1
              refine om_call
                (P := fun _ m3 => (region pT 48 ⋆ (array64 out4 rs ⋆ R)) m3) (E := X_out)
                (by
                  dsimp only [vals, Arg.val]; rw [hse0m, BitVec.add_zero]
                  exact hMz _ _ _ _ ⟨array64 out4 rs ⋆ R,
                    by rw [show (48 : BitVec 64).toNat = 48 from rfl]; exact hm2RegT,
                    fun _ h => by
                      rw [show (48 : BitVec 64).toNat = 48 from rfl] at h
                      exact eq_At_to_region_sep (bs := List.replicate 48 0) (n := 48)
                        (by rw [List.length_replicate]) h⟩)
                (fun ⟨⟩ m3 hm3Reg => om_jump (hdone () m3 (array64 out4 rs ⋆ R) (by fperm hm3Reg)
                  fun m4 hm4 => hQ rs m4 hrsL hrsBv hrsM hm4))
                (fun _ _ _ _ hx => hx)))

#assert_std3 ecdsa_ord_mul_mont_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
