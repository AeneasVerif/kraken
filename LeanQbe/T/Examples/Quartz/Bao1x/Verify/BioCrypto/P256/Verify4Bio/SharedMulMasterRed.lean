/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMasterRedOps

/-!
# Shared 2-Core Montgomery Reduction Composition (`P256.Verify4Bio.SharedMulMasterRed`)

Chains the 13 certified column micro-blocks of `SharedMulMasterRedOps` into `montRed8_exec`
(for both Core 0 at `0x02f0..0x0570` and Core 2 at `0x03e8..0x0668`), discharging the exact
Montgomery invariant `A * B + Q * p256 = (U + c * 2^256) * 2^256` via `tele_montRed8` and
`montRed8_strict_spec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_ne readWords readWords_getElem)
open Kraken.RISCV

@[expose] public section

private theorem nat_mul_pow32_split_gen (B l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
    cP3 cP4 cP5 cP6 cP7 cP8 cP9 cP10 cP11 cP12 cP13 cP14 : Nat)
    (e3 : p3 + cP3 * B = l3 + h0)
    (e4 : p4 + cP4 * B = l4 + h1 + cP3)
    (e5 : p5 + cP5 * B = l5 + h2 + cP4)
    (e6 : p6 + cP6 * B = l6 + h3 + cP5)
    (e7 : p7 + cP7 * B = l7 + h4 + cP6)
    (e8 : p8 + cP8 * B = l8 + h5 + cP7)
    (e9 : p9 + cP9 * B = l9 + h6 + cP8)
    (e10 : p10 + cP10 * B = l10 + h7 + cP9)
    (e11 : p11 + cP11 * B = h8 + cP10)
    (e12 : p12 + cP12 * B = h9 + cP11)
    (e13 : p13 + cP13 * B = h10 + cP12)
    (e14 : p14 + cP14 * B = h11 + cP13) :
    let p15 := h12 + cP14
    l0 + B * (l1 + B * (l2 + B * (p3 + B * (p4 + B * (p5 + B * (p6 + B * (p7 +
      B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B *
        p15)))))))))))))) =
    (l0 + B * (l1 + B * (l2 + B * (l3 + B * (l4 + B * (l5 + B * (l6 + B * (l7 +
      B * (l8 + B * (l9 + B * l10)))))))))) +
    (B * (B * B)) * (h0 + B * (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 +
      B * (h7 + B * (h8 + B * (h9 + B * (h10 + B * (h11 + B * h12)))))))))))) := by
  dsimp only
  have hs1 : ∀ a b c d x : Nat, a + c * B = b + d → a + B * (x + c) = b + B * x + d :=
    fun a b c d x h => by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm a (B * x), Nat.add_assoc (B * x),
      Nat.mul_comm B c, h,
      ← Nat.add_assoc, Nat.add_comm (B * x) b]
  have hs2 : ∀ a l h c d x y : Nat, a + c * B = l + h + d →
      a + B * (x + y + c) = (l + B * x) + (h + B * y) + d := fun a l h c d x y heq => by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm a (B * x + B * y),
      Nat.add_assoc (B * x + B * y), Nat.mul_comm B c, heq]
    ac_rfl
  have t14 : p14 + B * (h12 + cP14) = h11 + B * h12 + cP13 := hs1 _ _ _ _ _ e14
  have t13 : p13 + B * (p14 + B * (h12 + cP14)) = h10 + B * (h11 + B * h12) + cP12 := by
    rw [t14]; exact hs1 _ _ _ _ _ e13
  have t12 : p12 + B * (p13 + B * (p14 + B * (h12 + cP14))) =
      h9 + B * (h10 + B * (h11 + B * h12)) + cP11 := by rw [t13]; exact hs1 _ _ _ _ _ e12
  have t11 : p11 + B * (p12 + B * (p13 + B * (p14 + B * (h12 + cP14)))) =
      h8 + B * (h9 + B * (h10 + B * (h11 + B * h12))) + cP10 := by rw [t12]; exact hs1 _ _ _ _ _ e11
  have t10 : p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B * (h12 + cP14))))) =
      l10 + (h7 + B * (h8 + B * (h9 + B * (h10 + B * (h11 + B * h12))))) + cP9 := by
    rw [t11]
    have h0 := hs2 p10 l10 h7 cP10 cP9 0 (h8 + B * (h9 + B * (h10 + B * (h11 + B * h12)))) e10
    rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at h0
    exact h0
  have t9 : p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B * (h12 + cP14)))))) =
      (l9 + B * l10) + (h6 + B * (h7 + B * (h8 + B * (h9 + B * (h10 + B * (h11 + B * h12)))))) +
        cP8 := by
    rw [t10]; exact hs2 _ _ _ _ _ _ _ e9
  have t8 : p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B * (h12 +
    cP14))))))) =
      (l8 + B * (l9 + B * l10)) + (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B * (h10 + B *
        (h11 + B * h12))))))) + cP7 := by
    rw [t9]; exact hs2 _ _ _ _ _ _ _ e8
  have t7 : p7 + B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B *
    (h12 + cP14)))))))) =
      (l7 + B * (l8 + B * (l9 + B * l10))) +
        (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B * (h10 + B * (h11 + B *
          h12)))))))) + cP6 := by
    rw [t8]; exact hs2 _ _ _ _ _ _ _ e7
  have t6 : p6 + B * (p7 + B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B *
    (p14 + B * (h12 + cP14))))))))) =
      (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10)))) +
        (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B * (h10 + B * (h11 + B *
          h12))))))))) + cP5 := by
    rw [t7]; exact hs2 _ _ _ _ _ _ _ e6
  have t5 : p5 + B * (p6 + B * (p7 + B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 +
    B * (p14 + B * (h12 + cP14)))))))))) =
      (l5 + B * (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10))))) +
        (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B * (h10 + B *
          (h11 + B * h12)))))))))) + cP4 := by
    rw [t6]; exact hs2 _ _ _ _ _ _ _ e5
  have t4 : p4 + B * (p5 + B * (p6 + B * (p7 + B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 +
    B * (p13 + B * (p14 + B * (h12 + cP14))))))))))) =
      (l4 + B * (l5 + B * (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10)))))) +
        (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B *
          (h10 + B * (h11 + B * h12))))))))))) + cP3 := by
    rw [t5]; exact hs2 _ _ _ _ _ _ _ e4
  have t3 : p3 + B * (p4 + B * (p5 + B * (p6 + B * (p7 + B * (p8 + B * (p9 + B * (p10 + B * (p11 +
    B * (p12 + B * (p13 + B * (p14 + B * (h12 + cP14)))))))))))) =
      (l3 + B * (l4 + B * (l5 + B * (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10))))))) +
        (h0 + B * (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B *
          (h9 + B * (h10 + B * (h11 + B * h12)))))))))))) := by
    rw [t4]
    have h0 := hs2 p3 l3 h0 cP3 0
      (l4 + B * (l5 + B * (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10))))))
      (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B * (h9 + B *
        (h10 + B * (h11 + B * h12)))))))))))
      (by rw [Nat.add_zero]; exact e3)
    rw [Nat.add_zero] at h0
    exact h0
  rw [t3]
  have hf3 : ∀ x y : Nat, l0 + B * (l1 + B * (l2 + B * (x + y))) =
      (l0 + B * (l1 + B * (l2 + B * x))) + (B * (B * B)) * y := fun x y => by
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  exact hf3 _ _

private theorem c14_step0 (B u p c q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + q) : c = 0 ∧ q = 0 := by omega

private theorem c14_step1 (B u p c r q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + r + q) : c = 0 ∧ q = 0 := by omega

private theorem c14_step2 (B u p c r1 r2 q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + r1 + r2 + q) : c = 0 ∧ q = 0 := by omega

private theorem c14_bot (B p c6 : Nat) (hB : 0 < B)
    (h : 0 + 0 * B = p + (B - 0) + 0 + 0 + c6) : False := by omega

private theorem montRed8_c14_pos (B q0 q1 q2 q3 q4 q5 q6 q7 p7 p8 p9 p10 p11 p12 p13 p14
    u0 u1 u2 u3 u4 u5 u6 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Nat)
    (_hq0 : q0 < B) (_hq1 : q1 < B) (_hq2 : q2 < B) (_hq3 : q3 < B) (_hq4 : q4 < B)
    (_hq5 : q5 < B) (_hq6 : q6 < B) (hq7 : q7 < B)
    (hu0 : u0 < B) (hu1 : u1 < B) (hu2 : u2 < B) (hu3 : u3 < B) (hu4 : u4 < B)
    (hu5 : u5 < B) (hu6 : u6 < B)
    (e7 : q7 + c7 * B = p7 + (B - q0) + q4 + q1 + c6)
    (e8 : u0 + c8 * B = p8 + c7 + (B - 1 - q1) + q5 + q2 + q0)
    (e9 : u1 + c9 * B = p9 + c8 + (B - 1 - q2) + q6 + q3 + q1)
    (e10 : u2 + c10 * B = p10 + c9 + (B - 1 - q3) + q7 + q4 + q2)
    (e11 : u3 + c11 * B = p11 + c10 + (B - 1 - q4) + q5 + q3)
    (e12 : u4 + c12 * B = p12 + c11 + (B - 1 - q5) + q6 + q4)
    (e13 : u5 + c13 * B = p13 + c12 + (B - 1 - q6) + q7 + q5)
    (e14 : u6 + c14 * B = p14 + c13 + (B - 1 - q7) + q6) :
    1 ≤ c14 + q7 := by
  match c14, q7 with
  | _ + 1, _ => omega
  | 0, _ + 1 => omega
  | 0, 0 =>
    have hc13 := c14_step0 B u6 p14 c13 q6 hu6 e14
    have hc12 := c14_step1 B u5 p13 c12 0 q5 hu5 (by rw [hc13.1, hc13.2] at e13; exact e13)
    have hc11 := c14_step1 B u4 p12 c11 0 q4 hu4 (by rw [hc12.1, hc12.2, hc13.2] at e12; exact e12)
    have hc10 := c14_step1 B u3 p11 c10 0 q3 hu3 (by rw [hc11.1, hc11.2, hc12.2] at e11; exact e11)
    have hc9 := c14_step2 B u2 p10 c9 0 0 q2 hu2 (by rw [hc10.1, hc10.2, hc11.2] at e10; exact e10)
    have hc8 := c14_step2 B u1 p9 c8 0 0 q1 hu1 (by
      rw [hc9.1, hc9.2, hc13.2, hc10.2] at e9; exact e9)
    have hc7 := c14_step2 B u0 p8 c7 0 0 q0 hu0 (by
      rw [hc8.1, hc8.2, hc12.2, hc9.2] at e8; exact e8)
    exact False.elim (c14_bot B p7 c6 hq7 (by rw [hc7.1, hc7.2, hc11.2, hc8.2] at e7; exact e7))

private theorem col7_to_int {q7 c7 p7 q0 q4 q1 c6 : Nat} (hq0 : q0 < 2 ^ 32)
    (h : q7 + c7 * 2 ^ 32 = p7 + (2 ^ 32 - q0) + q4 + q1 + c6) :
    (q7 : Int) + (c7 : Int) * (2 ^ 32 : Int) =
      (p7 : Int) + ((2 ^ 32 : Int) - (q0 : Int)) + (q4 : Int) + (q1 : Int) + (c6 : Int) := by
  omega

private theorem col8910_to_int {u c p cin qA qB b d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + qB + b + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (qB : Int) + (b : Int) +
        (d : Int) := by
  omega

private theorem col1113_to_int {u c p cin qA qB d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + qB + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (qB : Int) + (d : Int) := by
  omega

private theorem col14_to_int {u c p cin qA d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (d : Int) := by
  omega

private theorem cert_pow96 : 2 ^ 32 * (2 ^ 32 * 2 ^ 32) = 2 ^ 96 := by decide
private theorem cert_pow512 : 2 ^ 256 * 2 ^ 256 = 2 ^ 512 := by decide
private theorem cert_pow480 : (2 ^ 480 : Nat) = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
    (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
    2 ^ 32))))))))))))) := by decide
private theorem cert_pow512_split : 2 ^ 512 = 2 ^ 480 * 2 ^ 32 := by decide
private theorem cert_p256_int : (p256 : Int) = (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 +
    (2 ^ 32 : Int) ^ 6 + (2 ^ 32 : Int) ^ 3 - 1 := by decide
private theorem cert_pow32_8 : ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 := by decide

private theorem pc_add_eq (b x d y : Nat) (h : x + d = y) {c : CSt}
    (hpc : c.pc = w32 (b + x + d)) : c.pc = w32 (b + y) := by
  rwa [Nat.add_assoc, h] at hpc

private theorem le_of_le_const {x a b : Nat} (h1 : x ≤ a) (h2 : a ≤ b) : x ≤ b :=
  Nat.le_trans h1 h2

private theorem bv32_eq_0_or_1 {x : W32} (h : x.toNat ≤ 1) : x = 0#32 ∨ x = 1#32 := by
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : CSt} {sh : BioSharedState}
    {M1 M2 : CSt → Imem → Prop} (himp : ∀ c' im', M1 c' im' → M2 c' im')
    (hm : IoStepMatches cid op c sh M1) : IoStepMatches cid op c sh M2 := by
  cases op with
  | pure => intro env; obtain ⟨c', im', hs, h1⟩ := hm env; exact ⟨c', im', hs, himp c' im' h1⟩
  | readClk => intro env; obtain ⟨c', hs, h1⟩ := hm env; exact ⟨c', hs, himp c' _ h1⟩
  | fifoPush fid val =>
    refine ⟨fun hnw env => ?_, fun hw env =>
      let ⟨c', hs, h1⟩ := hm.2 hw env; ⟨c', hs, himp c' _ h1⟩⟩
    rcases hm.1 hnw env with hb | ⟨cwb, hwb, hpc, htr, hlat⟩
    · exact Or.inl hb
    · refine Or.inr ⟨cwb, hwb, hpc, htr, fun sh1 him1 => ?_⟩
      obtain ⟨hnq, hng, hbl, hst⟩ := hlat sh1 him1
      exact ⟨hnq, hng, hbl, fun hw1 env1 => let ⟨c'', hs1, h1⟩ := hst hw1 env1; ⟨c'', hs1,
        himp c'' _ h1⟩⟩
  | fifoPushAny fid =>
    exact ⟨hm.1, fun hw env => let ⟨c', val, hs, h1⟩ := hm.2 hw env; ⟨c', val, hs, himp c' _ h1⟩⟩
  | fifoPop fid val =>
    exact ⟨hm.1, fun rest' he env => let ⟨c', im', hs, h1⟩ := hm.2 rest' he env; ⟨c', im', hs,
      himp c' im' h1⟩⟩
  | evSet mask => intro env; obtain ⟨c', hs, h1⟩ := hm env; exact ⟨c', hs, himp c' _ h1⟩
  | evClr mask => intro env; obtain ⟨c', hs, h1⟩ := hm env; exact ⟨c', hs, himp c' _ h1⟩
  | evWait mask =>
    exact ⟨hm.1, fun hnz env => let ⟨c', hs, h1⟩ := hm.2 hnz env; ⟨c', hs, himp c' _ h1⟩⟩
  | halt => intro env; obtain ⟨hs, h1⟩ := hm env; exact ⟨hs, himp _ _ h1⟩

theorem coreIoExec_exists_pred {cid : CoreId} {tr : IoTr} {Q : CSt → Imem → Prop} :
    CoreIoExec cid tr (fun c im => ∃ P : CSt → Imem → Prop, CoreIoExec cid tr P Q ∧ P c im) Q := by
  induction tr with
  | nil =>
    exact .nil fun c im ⟨P, hP, hp⟩ => by cases hP with | nil h => exact h c im hp
  | cons hd rest ih =>
    rcases hd with ⟨pc, op⟩
    refine .step (M := fun c im => ∃ M, CoreIoExec cid rest M Q ∧ M c im) ?_ ih
    intro c im sh ⟨P, hP, hp⟩ him
    cases hP with
    | step hs hrest =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, hm⟩ := hs c im sh hp him
      exact ⟨h1, h2, h3, h4, h5, h6, h7, ioStepMatches_mono (fun c' im' h => ⟨_, hrest, h⟩) hm⟩

theorem coreIoExec_exists {α : Sort _} {cid : CoreId} {tr : IoTr}
    {P : α → CSt → Imem → Prop} {Q : CSt → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (P a) Q) :
    CoreIoExec cid tr (fun c im => ∃ a, P a c im) Q :=
  CoreIoExec.conseq (fun _ _ ⟨a, hp⟩ => ⟨P a, h a, hp⟩) coreIoExec_exists_pred (fun _ _ hq => hq)

theorem setSReg_x13_self (c : CSt) : setSReg c .x13 (getSReg c .x13) = c := by
  cases c with
  | mk _ regs _ _ _ _ =>
    cases regs
    rfl

private theorem redChunk0_eval_x13_irrel (isC0 : Bool) (c0 : CSt) (im0 : Imem) (h0 v : W32) :
    evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) (setSReg c0 .x13 v) im0
      [h0] =
    evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) c0 im0 [h0] := by
  cases c0 with
  | mk _ regs _ _ _ _ =>
    cases regs
    cases isC0 <;> rfl

private theorem redChunk0_exec_any_x13 (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (sp l0 l1 l2 l3 h0 : W32)
    (hpc : c0.pc = w32 (masterRedBase isC0)) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hl0 : im0.readWord ((sp + 0#32).extractLsb' 2 10) = l0)
    (hl1 : im0.readWord ((sp + 4#32).extractLsb' 2 10) = l1)
    (hl2 : im0.readWord ((sp + 8#32).extractLsb' 2 10) = l2)
    (hl3 : im0.readWord ((sp + 12#32).extractLsb' 2 10) = l3) :
    ∃ tr c1, ∃ p3 : W32, ∃ cP3 q3 c3,
      commProj tr = [.fifoPop (masterFid isC0) h0] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x18) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = l0 ∧ getSReg c1 .x9 = l1 ∧ getSReg c1 .x3 = l2 ∧
      getSReg c1 .x4 = q3 ∧ getSReg c1 .x6 = cP3 ∧ getSReg c1 .x5 = c3 ∧
      cP3.toNat ≤ 1 ∧ p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat ∧
      c3.toNat ≤ 1 ∧ q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hpre0 : ∀ v : W32,
      MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
        (setSReg c0 .x13 v) im0 [h0] := fun v => by
    simp only [redChunk0Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      reduceCtorEq, ↓reduceIte, getSReg_setSReg_ne c0 (by decide : Reg.x13 ≠ Reg.x2) v, hsp,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32,
      ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨addr_off_local sp 0 (by omega) hsp4 (by decide),
      addr_off_local sp 4 (by omega) hsp4 (by decide),
      addr_off_local sp 8 (by omega) hsp4 (by decide),
      addr_off_local sp 12 (by omega) hsp4 (by decide),
      trivial, trivial, trivial, trivial, trivial⟩
  let r0 := evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) c0 im0 [h0]
  have hblkAll : CoreIoExec (masterCid isC0) r0.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = r0.1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (masterCid isC0) im) := by
    refine (coreIoExec_exists (α := W32) (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0)
      fun v => ?_).conseq (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hbv := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0)
      (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) (cert_red0 isC0)
      (setSReg c0 .x13 v) im0 [h0] hpc hnt hnp hld (hpre0 v)
    dsimp only at hbv
    rwa [redChunk0_eval_x13_irrel isC0 c0 im0 h0 v] at hbv
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let p3 := l3 + h0; let cP3 : W32 := if p3.ult l3 then 1#32 else 0#32
  let q3 := p3 + l0; let c3 : W32 := if q3.ult l0 then 1#32 else 0#32
  have he1 : p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat := by
    have h := bv32_add_carry h0 l3; rw [BitVec.add_comm h0 l3] at h
    dsimp only [p3, cP3]; cases hb : (l3 + h0).ult l3 <;> simp [hb] at h ⊢ <;> omega
  have he2 : q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := by
    have h := bv32_add_carry p3 l0
    dsimp only [q3, c3]; cases hb : (p3 + l0).ult l0 <;> simp [hb] at h ⊢ <;> omega
  have hcP3 : cP3.toNat ≤ 1 := by dsimp only [cP3]; by_cases h : p3.ult l3 = true <;> simp [h]
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; by_cases h : q3.ult l0 = true <;> simp [h]
  refine ⟨r0.2.2.2, r0.1, p3, cP3, q3, c3,
    by simp [r0, redChunk0Ops, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm], hblkAll,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redChunk0Ops (masterRedBase isC0) (masterFid
      isC0)) = 24 from rfl]
       apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hcP3, he1, hc3, he2⟩
  all_goals
    simp only [r0, redChunk0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      List.headD, hsp, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
      i64w (12 : Int64) 12#32, hl0, hl1, hl2, hl3, p3, cP3, q3, c3]

private theorem fr3 {s s' : CSt} {a b c r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) : getSReg s' r = v := (hf r h1 h2 h3).trans hv

private theorem fr4 {s s' : CSt} {a b c d r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) (h4 : r ≠ d := by decide) : getSReg s' r = v :=
  (hf r h1 h2 h3 h4).trans hv

private theorem fr5 {s s' : CSt} {a b c d e r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ≠ e → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) (h4 : r ≠ d := by decide) (h5 : r ≠ e := by decide) :
    getSReg s' r = v := (hf r h1 h2 h3 h4 h5).trans hv

private theorem fr6 {s s' : CSt} {a b c d e f r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ≠ e → x ≠ f → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) (h4 : r ≠ d := by decide) (h5 : r ≠ e := by decide)
    (h6 : r ≠ f := by decide) : getSReg s' r = v := (hf r h1 h2 h3 h4 h5 h6).trans hv

private theorem fr7 {s s' : CSt} {a b c d e f g r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ≠ e → x ≠ f → x ≠ g →
      getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) (h4 : r ≠ d := by decide) (h5 : r ≠ e := by decide)
    (h6 : r ≠ f := by decide) (h7 : r ≠ g := by decide) : getSReg s' r = v :=
  (hf r h1 h2 h3 h4 h5 h6 h7).trans hv

private theorem montRed8_ab_eq_noOv_ge1
    {A B : Nat} (hA : A < p256) (hB : B < p256)
    {q0 q1 q2 q3 q4 q5 q6 q7 l3 l4 l5 l6 l7 l8 l9 l10 : W32}
    {h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 : W32}
    {p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : W32}
    {cP3 cP4 cP5 cP6 cP7 cP8 cP9 cP10 cP11 cP12 cP13 cP14 : W32}
    {u0 u1 u2 u3 u4 u5 u6 c6 c7 c8 c9 c10 c11 c12 c13 c14 : W32}
    (hAB : words32Nat [q0, q1, q2, l3, l4, l5, l6, l7, l8, l9, l10] +
      2 ^ 96 * words32Nat [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] = A * B)
    (hp3e : p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat)
    (hp4e : p4.toNat + cP4.toNat * 2 ^ 32 = l4.toNat + h1.toNat + cP3.toNat)
    (hp5e : p5.toNat + cP5.toNat * 2 ^ 32 = l5.toNat + h2.toNat + cP4.toNat)
    (hp6e : p6.toNat + cP6.toNat * 2 ^ 32 = l6.toNat + h3.toNat + cP5.toNat)
    (hp7e : p7.toNat + cP7.toNat * 2 ^ 32 = l7.toNat + h4.toNat + cP6.toNat)
    (hp8e : p8.toNat + cP8.toNat * 2 ^ 32 = l8.toNat + h5.toNat + cP7.toNat)
    (hp9e : p9.toNat + cP9.toNat * 2 ^ 32 = l9.toNat + h6.toNat + cP8.toNat)
    (hp10e : p10.toNat + cP10.toNat * 2 ^ 32 = l10.toNat + h7.toNat + cP9.toNat)
    (hp11e : p11.toNat + cP11.toNat * 2 ^ 32 = h8.toNat + cP10.toNat)
    (hp12e : p12.toNat + cP12.toNat * 2 ^ 32 = h9.toNat + cP11.toNat)
    (hp13e : p13.toNat + cP13.toNat * 2 ^ 32 = h10.toNat + cP12.toNat)
    (hp14e : p14.toNat + cP14.toNat * 2 ^ 32 = h11.toNat + cP13.toNat)
    (hq7e : q7.toNat + c7.toNat * 2 ^ 32 =
      p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat)
    (hu0e : u0.toNat + c8.toNat * 2 ^ 32 =
      p8.toNat + c7.toNat + (2 ^ 32 - 1 - q1.toNat) + q5.toNat + q2.toNat + q0.toNat)
    (hu1e : u1.toNat + c9.toNat * 2 ^ 32 =
      p9.toNat + c8.toNat + (2 ^ 32 - 1 - q2.toNat) + q6.toNat + q3.toNat + q1.toNat)
    (hu2e : u2.toNat + c10.toNat * 2 ^ 32 =
      p10.toNat + c9.toNat + (2 ^ 32 - 1 - q3.toNat) + q7.toNat + q4.toNat + q2.toNat)
    (hu3e : u3.toNat + c11.toNat * 2 ^ 32 =
      p11.toNat + c10.toNat + (2 ^ 32 - 1 - q4.toNat) + q5.toNat + q3.toNat)
    (hu4e : u4.toNat + c12.toNat * 2 ^ 32 =
      p12.toNat + c11.toNat + (2 ^ 32 - 1 - q5.toNat) + q6.toNat + q4.toNat)
    (hu5e : u5.toNat + c13.toNat * 2 ^ 32 =
      p13.toNat + c12.toNat + (2 ^ 32 - 1 - q6.toNat) + q7.toNat + q5.toNat)
    (hu6e : u6.toNat + c14.toNat * 2 ^ 32 =
      p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) + q6.toNat) :
    (q0.toNat + 2 ^ 32 * (q1.toNat + 2 ^ 32 * (q2.toNat + 2 ^ 32 * (p3.toNat + 2 ^ 32 * (p4.toNat +
      2 ^ 32 * (p5.toNat + 2 ^ 32 * (p6.toNat + 2 ^ 32 * (p7.toNat + 2 ^ 32 * (p8.toNat +
      2 ^ 32 * (p9.toNat + 2 ^ 32 * (p10.toNat + 2 ^ 32 * (p11.toNat + 2 ^ 32 * (p12.toNat +
      2 ^ 32 * (p13.toNat + 2 ^ 32 * (p14.toNat + 2 ^ 32 * (h12.toNat + cP14.toNat))))))))))))))) =
      A * B) ∧
    h12.toNat + cP14.toNat < 2 ^ 32 ∧
    1 ≤ h12.toNat + cP14.toNat + c14.toNat + q7.toNat := by
  have hPeq := nat_mul_pow32_split_gen (2 ^ 32) q0.toNat q1.toNat q2.toNat l3.toNat l4.toNat
    l5.toNat l6.toNat l7.toNat l8.toNat l9.toNat l10.toNat h0.toNat h1.toNat h2.toNat h3.toNat
    h4.toNat h5.toNat h6.toNat h7.toNat h8.toNat h9.toNat h10.toNat h11.toNat h12.toNat p3.toNat
    p4.toNat p5.toNat p6.toNat p7.toNat p8.toNat p9.toNat p10.toNat p11.toNat p12.toNat p13.toNat
    p14.toNat cP3.toNat cP4.toNat cP5.toNat cP6.toNat cP7.toNat cP8.toNat cP9.toNat cP10.toNat
    cP11.toNat cP12.toNat cP13.toNat cP14.toNat hp3e hp4e hp5e hp6e hp7e hp8e hp9e hp10e hp11e
    hp12e hp13e hp14e
  dsimp only at hPeq
  rw [cert_pow96] at hPeq
  have hABeq :
      q0.toNat + 2 ^ 32 * (q1.toNat + 2 ^ 32 * (q2.toNat + 2 ^ 32 * (p3.toNat + 2 ^ 32 * (p4.toNat +
      2 ^ 32 * (p5.toNat + 2 ^ 32 * (p6.toNat + 2 ^ 32 * (p7.toNat + 2 ^ 32 * (p8.toNat +
      2 ^ 32 * (p9.toNat + 2 ^ 32 * (p10.toNat + 2 ^ 32 * (p11.toNat + 2 ^ 32 * (p12.toNat +
      2 ^ 32 * (p13.toNat + 2 ^ 32 * (p14.toNat + 2 ^ 32 * (h12.toNat + cP14.toNat))))))))))))))) =
      A * B := by
    rw [hPeq, ← hAB]
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
  have hABlt : A * B < 2 ^ 512 := by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_trans hA p256_lt_pow256)
      (Nat.lt_trans hB p256_lt_pow256)
    rwa [cert_pow512] at h1
  have hNoOv : h12.toNat + cP14.toNat < 2 ^ 32 := by
    have h480 : 2 ^ 480 * (h12.toNat + cP14.toNat) ≤ A * B := by
      rw [← hABeq]
      have hle : ∀ (a b c : Nat), b ≤ c → 2 ^ 32 * b ≤ a + 2 ^ 32 * c := fun _ _ _ h =>
        Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
      rw [cert_pow480, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      exact hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _
        (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _ (hle _ _ _
          (Nat.le_add_left _ _))))))))))))))
    rw [cert_pow512_split] at hABlt
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h480 hABlt)
  have hc14q7 : 1 ≤ c14.toNat + q7.toNat :=
    montRed8_c14_pos (2 ^ 32) q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat
      q7.toNat p7.toNat p8.toNat p9.toNat p10.toNat p11.toNat p12.toNat p13.toNat p14.toNat
      u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat u6.toNat
      c6.toNat c7.toNat c8.toNat c9.toNat c10.toNat c11.toNat c12.toNat c13.toNat c14.toNat
      q0.isLt q1.isLt q2.isLt q3.isLt q4.isLt q5.isLt q6.isLt q7.isLt
      u0.isLt u1.isLt u2.isLt u3.isLt u4.isLt u5.isLt u6.isLt
      hq7e hu0e hu1e hu2e hu3e hu4e hu5e hu6e
  have hGe1 : 1 ≤ h12.toNat + cP14.toNat + c14.toNat + q7.toNat := by
    rw [Nat.add_assoc (h12.toNat + cP14.toNat)]
    exact Nat.le_trans hc14q7 (Nat.le_add_left _ _)
  exact ⟨hABeq, hNoOv, hGe1⟩

private theorem montRed8_post_math {A B : Nat} (hA : A < p256) (hB : B < p256)
    {q0 q1 q2 q3 q4 q5 q6 q7 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 h12 cP14 : W32}
    {u0 u1 u2 u3 u4 u5 u6 u7 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 a4 : W32}
    (hABeq :
      q0.toNat + 2 ^ 32 * (q1.toNat + 2 ^ 32 * (q2.toNat + 2 ^ 32 * (p3.toNat + 2 ^ 32 * (p4.toNat +
      2 ^ 32 * (p5.toNat + 2 ^ 32 * (p6.toNat + 2 ^ 32 * (p7.toNat + 2 ^ 32 * (p8.toNat +
      2 ^ 32 * (p9.toNat + 2 ^ 32 * (p10.toNat + 2 ^ 32 * (p11.toNat + 2 ^ 32 * (p12.toNat +
      2 ^ 32 * (p13.toNat + 2 ^ 32 * (p14.toNat +
        2 ^ 32 * (h12.toNat + cP14.toNat))))))))))))))) = A * B)
    (hq3e : q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + q0.toNat)
    (hq4e : q4.toNat + c4.toNat * 2 ^ 32 = p4.toNat + q1.toNat + c3.toNat)
    (hq5e : q5.toNat + c5.toNat * 2 ^ 32 = p5.toNat + q2.toNat + c4.toNat)
    (hq6e : q6.toNat + c6.toNat * 2 ^ 32 = p6.toNat + q3.toNat + q0.toNat + c5.toNat)
    (hq7e : q7.toNat + c7.toNat * 2 ^ 32 =
      p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat)
    (hu0e : u0.toNat + c8.toNat * 2 ^ 32 =
      p8.toNat + c7.toNat + (2 ^ 32 - 1 - q1.toNat) + q5.toNat + q2.toNat + q0.toNat)
    (hu1e : u1.toNat + c9.toNat * 2 ^ 32 =
      p9.toNat + c8.toNat + (2 ^ 32 - 1 - q2.toNat) + q6.toNat + q3.toNat + q1.toNat)
    (hu2e : u2.toNat + c10.toNat * 2 ^ 32 =
      p10.toNat + c9.toNat + (2 ^ 32 - 1 - q3.toNat) + q7.toNat + q4.toNat + q2.toNat)
    (hu3e : u3.toNat + c11.toNat * 2 ^ 32 =
      p11.toNat + c10.toNat + (2 ^ 32 - 1 - q4.toNat) + q5.toNat + q3.toNat)
    (hu4e : u4.toNat + c12.toNat * 2 ^ 32 =
      p12.toNat + c11.toNat + (2 ^ 32 - 1 - q5.toNat) + q6.toNat + q4.toNat)
    (hu5e : u5.toNat + c13.toNat * 2 ^ 32 =
      p13.toNat + c12.toNat + (2 ^ 32 - 1 - q6.toNat) + q7.toNat + q5.toNat)
    (hu6e : u6.toNat + c14.toNat * 2 ^ 32 =
      p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) + q6.toNat)
    (hu7e : u7.toNat + a4.toNat * 2 ^ 32 + 1 = h12.toNat + cP14.toNat + c14.toNat + q7.toNat) :
    (a4 = 0#32 ∨ a4 = 1#32) ∧
    words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + a4.toNat * 2 ^ 256 < 2 * p256 ∧
    (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + a4.toNat * 2 ^ 256) % p256 =
      montMul A B := by
  have htele := tele_montRed8 (2 ^ 32 : Int) q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat
    q6.toNat q7.toNat p3.toNat p4.toNat p5.toNat p6.toNat p7.toNat p8.toNat p9.toNat p10.toNat
    p11.toNat p12.toNat p13.toNat p14.toNat (h12.toNat + cP14.toNat : Nat)
    u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat u6.toNat u7.toNat
    c3.toNat c4.toNat c5.toNat c6.toNat c7.toNat c8.toNat c9.toNat c10.toNat c11.toNat c12.toNat
    c13.toNat c14.toNat a4.toNat
    (by exact_mod_cast hq3e) (by exact_mod_cast hq4e) (by exact_mod_cast hq5e)
    (by exact_mod_cast hq6e) (col7_to_int q0.isLt hq7e)
    (col8910_to_int q1.isLt hu0e) (col8910_to_int q2.isLt hu1e) (col8910_to_int q3.isLt hu2e)
    (col1113_to_int q4.isLt hu3e) (col1113_to_int q5.isLt hu4e) (col1113_to_int q6.isLt hu5e)
    (col14_to_int q7.isLt hu6e) (by exact_mod_cast hu7e)
  dsimp only at htele
  have hMontEq : A * B + words32Nat [q0, q1, q2, q3, q4, q5, q6, q7] * p256 =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + a4.toNat * 2 ^ 256) * 2 ^ 256 := by
    have hInt : ((A * B : Nat) : Int) +
        (words32Nat [q0, q1, q2, q3, q4, q5, q6, q7] : Int) * (p256 : Int) =
        ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] : Int) +
          (a4.toNat : Int) * 2 ^ 256) * 2 ^ 256 := by
      rw [← hABeq, cert_p256_int, ← cert_pow32_8]
      simp only [words32Nat, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_zero,
        Int.mul_zero, Int.add_zero]
      exact htele
    exact_mod_cast hInt
  obtain ⟨ha4le, hlt2p, hmod⟩ := montRed8_strict_spec hA hB
    (words32Nat_lt_pow256 (ws := [q0, q1, q2, q3, q4, q5, q6, q7]) rfl)
    (words32Nat_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl) hMontEq
  exact ⟨bv32_eq_0_or_1 ha4le, hlt2p, hmod⟩

theorem montRed8_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (sp ra dstPtr : W32)
    (L H : L32) (A B : Nat)
    (hLlen : L.length = 11) (hHlen : H.length = 13)
    (hA : A < p256) (hB : B < p256)
    (hAB : words32Nat L + 2 ^ 96 * words32Nat H = A * B)
    (hpc : c0.pc = w32 (masterRedBase isC0)) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hLread : readWords im0 sp 11 = L)
    (hraVal : im0.readWord ((sp + 44#32).extractLsb' 2 10) = ra)
    (hdstVal : im0.readWord ((sp + 48#32).extractLsb' 2 10) = dstPtr) :
    ∃ tr c1 u0 u1 u2 u3 u4 u5 u6 u7 carry,
      commProj tr = H.map (.fifoPop (masterFid isC0)) ∧
      CoreIoExec (masterCid isC0) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x280) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x10 = dstPtr ∧
      getSReg c1 .x8 = u0 ∧ getSReg c1 .x9 = u1 ∧ getSReg c1 .x3 = u2 ∧ getSReg c1 .x4 = u3 ∧
      getSReg c1 .x26 = u4 ∧ getSReg c1 .x27 = u5 ∧ getSReg c1 .x11 = u6 ∧ getSReg c1 .x12 = u7 ∧
      getSReg c1 .x14 = carry ∧
      (carry = 0#32 ∨ carry = 1#32) ∧
      words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256 ∧
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 = montMul A B :=
        by
  rcases hLeq : L with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7,
    _ | ⟨l8, _ | ⟨l9, _ | ⟨l10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hLeq] at hLlen)
  rcases hHeq : H with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7,
    _ | ⟨h8, _ | ⟨h9, _ | ⟨h10, _ | ⟨h11, _ | ⟨h12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hHeq] at hHlen)
  subst hLeq; subst hHeq
  have hLC : ∀ (k : Nat) (hk : k < 11),
      im0.readWord ((sp + w32 (4 * k)).extractLsb' 2 10) =
        [q0, q1, q2, l3, l4, l5, l6, l7, l8, l9, l10][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 sp 11 k hk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 11 ≤
        64) sp.toNat) hspHi)]; simp only [hLread]
  have hlocS : ∀ o, o % 4 = 0 → o < 64 → isLocalWordAddr (sp + w32 o) := fun o h4 hlt =>
    addr_off_local sp o (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt sp.toNat) hspHi) hsp4 h4
  have hlocI : ∀ (o : Int64) (n : Nat), o.toBitVec.setWidth 32 = w32 n → n % 4 = 0 → n < 64 →
      isLocalWordAddr (sp + o.toBitVec.setWidth 32) := fun o n he h4 hlt => by
    rw [he]; exact hlocS n h4 hlt
  have hLCi : ∀ (o : Int64) (k : Nat) (hk : k < 11), o.toBitVec.setWidth 32 = w32 (4 * k) →
      im0.readWord ((sp + o.toBitVec.setWidth 32).extractLsb' 2 10) =
        [q0, q1, q2, l3, l4, l5, l6, l7, l8, l9, l10][k]'hk := fun o k hk he => by
    rw [he]; exact hLC k hk
  let b := masterRedBase isC0
  -- Col 0..3 (chunk 0)
  obtain ⟨tr0, s0, p3, cP3, q3, c3, hcm0, hex0, hpc0, hnt0, hnp0,
    s0_2, s0_8, s0_9, s0_3, s0_4, s0_6, s0_5, hcP3, hp3e, hc3, hq3e⟩ :=
    redChunk0_exec_any_x13 isC0 c0 im0 sp q0 q1 q2 l3 h0 hpc hnt hnp hld hsp hsp4 hspHi
      (hLC 0 (by decide)) (hLC 1 (by decide)) (hLC 2 (by decide)) (hLC 3 (by decide))
  -- Col 4 (popAddL 0 + redCol12 0)
  obtain ⟨tr1a, s1a, p4, cP4, hcm1a, hex1a, hpc1a, hnt1a, hnp1a, s1a_13, s1a_6, hcP4, hp4e,
    hfr1a⟩ :=
    popAddL_exec isC0 (b + 0x18) 16 (cert_popAddL isC0 0) s0 im0 sp l4 h1 cP3 hcP3 hpc0 hnt0 hnp0
      hld
      s0_2 s0_6 (hlocI 16 16 (i64w 16 16#32) (by decide) (by decide))
        (hLCi 16 4 (by decide) (i64w 16 16#32))
  have s1a_2 := fr4 hfr1a s0_2
  have s1a_8 := fr4 hfr1a s0_8
  have s1a_9 := fr4 hfr1a s0_9
  have s1a_3 := fr4 hfr1a s0_3
  have s1a_4 := fr4 hfr1a s0_4
  have s1a_5 := fr4 hfr1a s0_5
  obtain ⟨tr1b, s1, q4, c4, hcm1b, hex1b, hpc1, hnt1, hnp1, s1_26, s1_5, hc4, hq4e, hfr1b⟩ :=
    redCol12_exec isC0 (b + 0x2c) .x26 .x9 (cert_redCol12 isC0 0) s1a im0 p4 q1 c3
      (by decide) (by decide) (le_of_le_const hc3 (by decide)) (pc_add_eq b 0x18 20 0x2c rfl hpc1a)
      hnt1a hnp1a hld s1a_13 s1a_9 s1a_5
  have s1_2 := fr3 hfr1b s1a_2
  have s1_8 := fr3 hfr1b s1a_8
  have s1_9 := fr3 hfr1b s1a_9
  have s1_3 := fr3 hfr1b s1a_3
  have s1_4 := fr3 hfr1b s1a_4
  have s1_6 := fr3 hfr1b s1a_6
  -- Col 5 (popAddL 1 + redCol12 1)
  obtain ⟨tr2a, s2a, p5, cP5, hcm2a, hex2a, hpc2a, hnt2a, hnp2a, s2a_13, s2a_6, hcP5, hp5e,
    hfr2a⟩ :=
    popAddL_exec isC0 (b + 0x40) 20 (cert_popAddL isC0 1) s1 im0 sp l5 h2 cP4 hcP4
      (pc_add_eq b 0x2c 20 0x40 rfl hpc1) hnt1 hnp1 hld
      s1_2 s1_6 (hlocI 20 20 (i64w 20 20#32) (by decide) (by decide))
        (hLCi 20 5 (by decide) (i64w 20 20#32))
  have s2a_2 := fr4 hfr2a s1_2
  have s2a_8 := fr4 hfr2a s1_8
  have s2a_9 := fr4 hfr2a s1_9
  have s2a_3 := fr4 hfr2a s1_3
  have s2a_4 := fr4 hfr2a s1_4
  have s2a_26 := fr4 hfr2a s1_26
  have s2a_5 := fr4 hfr2a s1_5
  obtain ⟨tr2b, s2, q5, c5, hcm2b, hex2b, hpc2, hnt2, hnp2, s2_27, s2_5, hc5, hq5e, hfr2b⟩ :=
    redCol12_exec isC0 (b + 0x54) .x27 .x3 (cert_redCol12 isC0 1) s2a im0 p5 q2 c4
      (by decide) (by decide) (le_of_le_const hc4 (by decide)) (pc_add_eq b 0x40 20 0x54 rfl hpc2a)
      hnt2a hnp2a hld s2a_13 s2a_3 s2a_5
  have s2_2 := fr3 hfr2b s2a_2
  have s2_8 := fr3 hfr2b s2a_8
  have s2_9 := fr3 hfr2b s2a_9
  have s2_3 := fr3 hfr2b s2a_3
  have s2_4 := fr3 hfr2b s2a_4
  have s2_26 := fr3 hfr2b s2a_26
  have s2_6 := fr3 hfr2b s2a_6
  -- Col 6 (popAddL 2 + redCol3)
  obtain ⟨tr3a, s3a, p6, cP6, hcm3a, hex3a, hpc3a, hnt3a, hnp3a, s3a_13, s3a_6, hcP6, hp6e,
    hfr3a⟩ :=
    popAddL_exec isC0 (b + 0x68) 24 (cert_popAddL isC0 2) s2 im0 sp l6 h3 cP5 hcP5
      (pc_add_eq b 0x54 20 0x68 rfl hpc2) hnt2 hnp2 hld
      s2_2 s2_6 (hlocI 24 24 (i64w 24 24#32) (by decide) (by decide))
        (hLCi 24 6 (by decide) (i64w 24 24#32))
  have s3a_2 := fr4 hfr3a s2_2
  have s3a_8 := fr4 hfr3a s2_8
  have s3a_9 := fr4 hfr3a s2_9
  have s3a_3 := fr4 hfr3a s2_3
  have s3a_4 := fr4 hfr3a s2_4
  have s3a_26 := fr4 hfr3a s2_26
  have s3a_27 := fr4 hfr3a s2_27
  have s3a_5 := fr4 hfr3a s2_5
  obtain ⟨tr3b, s3, q6, c6, hcm3b, hex3b, hpc3, hnt3, hnp3, s3_11, s3_5, hc6, hq6e, hfr3b⟩ :=
    redCol3_exec isC0 s3a im0 p6 q3 q0 c5 (le_of_le_const hc5 (by decide))
      (pc_add_eq b 0x68 20 0x7c rfl hpc3a)
      hnt3a hnp3a hld s3a_13 s3a_4 s3a_8 s3a_5
  have s3_2 := fr4 hfr3b s3a_2
  have s3_8 := fr4 hfr3b s3a_8
  have s3_9 := fr4 hfr3b s3a_9
  have s3_3 := fr4 hfr3b s3a_3
  have s3_4 := fr4 hfr3b s3a_4
  have s3_26 := fr4 hfr3b s3a_26
  have s3_27 := fr4 hfr3b s3a_27
  have s3_6 := fr4 hfr3b s3a_6
  -- Col 7 (popAddL 3 + redCol4)
  obtain ⟨tr4a, s4a, p7, cP7, hcm4a, hex4a, hpc4a, hnt4a, hnp4a, s4a_13, s4a_6, hcP7, hp7e,
    hfr4a⟩ :=
    popAddL_exec isC0 (b + 0x98) 28 (cert_popAddL isC0 3) s3 im0 sp l7 h4 cP6 hcP6
      hpc3 hnt3 hnp3 hld s3_2 s3_6 (hlocI 28 28 (i64w 28 28#32) (by decide) (by decide))
      (hLCi 28 7 (by decide) (i64w 28 28#32))
  have s4a_2 := fr4 hfr4a s3_2
  have s4a_8 := fr4 hfr4a s3_8
  have s4a_9 := fr4 hfr4a s3_9
  have s4a_3 := fr4 hfr4a s3_3
  have s4a_4 := fr4 hfr4a s3_4
  have s4a_26 := fr4 hfr4a s3_26
  have s4a_27 := fr4 hfr4a s3_27
  have s4a_11 := fr4 hfr4a s3_11
  have s4a_5 := fr4 hfr4a s3_5
  obtain ⟨tr4b, s4, q7, c7, hcm4b, hex4b, hpc4, hnt4, hnp4, s4_12, s4_5, hc7, hq7e, hfr4b⟩ :=
    redCol4_exec isC0 s4a im0 p7 q0 q4 q1 c6 (le_of_le_const hc6 (by decide))
      (pc_add_eq b 0x98 20 0xac rfl hpc4a)
      hnt4a hnp4a hld s4a_13 s4a_8 s4a_26 s4a_9 s4a_5
  have s4_2 := fr4 hfr4b s4a_2
  have s4_8 := fr4 hfr4b s4a_8
  have s4_9 := fr4 hfr4b s4a_9
  have s4_3 := fr4 hfr4b s4a_3
  have s4_4 := fr4 hfr4b s4a_4
  have s4_26 := fr4 hfr4b s4a_26
  have s4_27 := fr4 hfr4b s4a_27
  have s4_11 := fr4 hfr4b s4a_11
  have s4_6 := fr4 hfr4b s4a_6
  -- Col 8 (popAddL 4 + redColA 0 + redCol8910B 0) -> u0 in .x8
  obtain ⟨tr5a, s5a, p8, cP8, hcm5a, hex5a, hpc5a, hnt5a, hnp5a, s5a_13, s5a_6, hcP8, hp8e,
    hfr5a⟩ :=
    popAddL_exec isC0 (b + 0xd8) 32 (cert_popAddL isC0 4) s4 im0 sp l8 h5 cP7 hcP7
      hpc4 hnt4 hnp4 hld s4_2 s4_6 (hlocI 32 32 (i64w 32 32#32) (by decide) (by decide))
      (hLCi 32 8 (by decide) (i64w 32 32#32))
  obtain ⟨tr5b, s5b, acc8, c8a, hcm5b, hex5b, hpc5b, hnt5b, hnp5b, s5b_13, s5b_5, hc8a, ha8e,
    hfr5b⟩ :=
    redColA_exec isC0 (b + 0xec) .x9 .x27 (cert_redColA isC0 0) s5a im0 p8 c7 q1 q5
      (by decide) (le_of_le_const hc7 (by decide)) (pc_add_eq b 0xd8 20 0xec rfl hpc5a)
      hnt5a hnp5a hld s5a_13
      (fr4 hfr5a s4_5)
      (fr4 hfr5a s4_9)
      (fr4 hfr5a s4_27)
  obtain ⟨tr5c, s5, u0, c8, hcm5c, hex5c, hpc5, hnt5, hnp5, s5_8, s5_5, hc8, hu0e, hfr5c⟩ :=
    redCol8910B_exec isC0 (b + 0x10a) .x3 .x8 (cert_redCol8910B isC0 0) s5b im0 acc8 c8a q2 q0
      (by decide) (by decide) (le_of_le_const hc8a (by decide))
        (pc_add_eq b 0xec 30 0x10a rfl hpc5b)
      hnt5b hnp5b hld s5b_13 s5b_5
      ((hfr5b .x3 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr5a s4_3))
      ((hfr5b .x8 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr5a s4_8))
  have s5fr := fun (r : Reg) (h14 : r ≠ .x14) (h1 : r ≠ .x1) (h13 : r ≠ .x13) (h6 : r ≠ .x6)
      (h15 : r ≠ .x15) (h5 : r ≠ .x5) (h8 : r ≠ .x8) =>
    (hfr5c r h13 h14 h5 h8).trans ((hfr5b r h15 h13 h5 h14).trans (hfr5a r h14 h1 h13 h6))
  have s5_2 := fr7 s5fr s4_2
  have s5_9 := fr7 s5fr s4_9
  have s5_3 := fr7 s5fr s4_3
  have s5_4 := fr7 s5fr s4_4
  have s5_26 := fr7 s5fr s4_26
  have s5_27 := fr7 s5fr s4_27
  have s5_11 := fr7 s5fr s4_11
  have s5_12 := fr7 s5fr s4_12
  have s5_6 := (hfr5c .x6 (by decide) (by decide) (by decide) (by decide)).trans
    (fr4 hfr5b s5a_6)
  -- Col 9 (popAddL 5 + redColA 1 + redCol8910B 1) -> u1 in .x9
  obtain ⟨tr6a, s6a, p9, cP9, hcm6a, hex6a, hpc6a, hnt6a, hnp6a, s6a_13, s6a_6, hcP9, hp9e,
    hfr6a⟩ :=
    popAddL_exec isC0 (b + 0x11c) 36 (cert_popAddL isC0 5) s5 im0 sp l9 h6 cP8 hcP8
      (pc_add_eq b 0x10a 18 0x11c rfl hpc5) hnt5 hnp5 hld
      s5_2 s5_6 (hlocI 36 36 (i64w 36 36#32) (by decide) (by decide))
        (hLCi 36 9 (by decide) (i64w 36 36#32))
  obtain ⟨tr6b, s6b, acc9, c9a, hcm6b, hex6b, hpc6b, hnt6b, hnp6b, s6b_13, s6b_5, hc9a, ha9e,
    hfr6b⟩ :=
    redColA_exec isC0 (b + 0x130) .x3 .x11 (cert_redColA isC0 1) s6a im0 p9 c8 q2 q6
      (by decide) (le_of_le_const hc8 (by decide)) (pc_add_eq b 0x11c 20 0x130 rfl hpc6a)
      hnt6a hnp6a hld s6a_13
      (fr4 hfr6a s5_5)
      (fr4 hfr6a s5_3)
      (fr4 hfr6a s5_11)
  obtain ⟨tr6c, s6, u1, c9, hcm6c, hex6c, hpc6, hnt6, hnp6, s6_9, s6_5, hc9, hu1e, hfr6c⟩ :=
    redCol8910B_exec isC0 (b + 0x14e) .x4 .x9 (cert_redCol8910B isC0 1) s6b im0 acc9 c9a q3 q1
      (by decide) (by decide) (le_of_le_const hc9a (by decide))
        (pc_add_eq b 0x130 30 0x14e rfl hpc6b)
      hnt6b hnp6b hld s6b_13 s6b_5
      ((hfr6b .x4 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr6a s5_4))
      ((hfr6b .x9 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr6a s5_9))
  have s6fr := fun (r : Reg) (h14 : r ≠ .x14) (h1 : r ≠ .x1) (h13 : r ≠ .x13) (h6 : r ≠ .x6)
      (h15 : r ≠ .x15) (h5 : r ≠ .x5) (h9 : r ≠ .x9) =>
    (hfr6c r h13 h14 h5 h9).trans ((hfr6b r h15 h13 h5 h14).trans (hfr6a r h14 h1 h13 h6))
  have s6_2 := fr7 s6fr s5_2
  have s6_8 := fr7 s6fr s5_8
  have s6_3 := fr7 s6fr s5_3
  have s6_4 := fr7 s6fr s5_4
  have s6_26 := fr7 s6fr s5_26
  have s6_27 := fr7 s6fr s5_27
  have s6_11 := fr7 s6fr s5_11
  have s6_12 := fr7 s6fr s5_12
  have s6_6 := (hfr6c .x6 (by decide) (by decide) (by decide) (by decide)).trans
    (fr4 hfr6b s6a_6)
  -- Col 10 (popAddL 6 + redColA 2 + redCol8910B 2) -> u2 in .x3
  obtain ⟨tr7a, s7a, p10, cP10, hcm7a, hex7a, hpc7a, hnt7a, hnp7a, s7a_13, s7a_6, hcP10, hp10e,
    hfr7a⟩ :=
    popAddL_exec isC0 (b + 0x160) 40 (cert_popAddL isC0 6) s6 im0 sp l10 h7 cP9 hcP9
      (pc_add_eq b 0x14e 18 0x160 rfl hpc6) hnt6 hnp6 hld
      s6_2 s6_6 (hlocI 40 40 (i64w 40 40#32) (by decide) (by decide))
        (hLCi 40 10 (by decide) (i64w 40 40#32))
  obtain ⟨tr7b, s7b, acc10, c10a, hcm7b, hex7b, hpc7b, hnt7b, hnp7b, s7b_13, s7b_5, hc10a, ha10e,
    hfr7b⟩ :=
    redColA_exec isC0 (b + 0x174) .x4 .x12 (cert_redColA isC0 2) s7a im0 p10 c9 q3 q7
      (by decide) (le_of_le_const hc9 (by decide)) (pc_add_eq b 0x160 20 0x174 rfl hpc7a)
      hnt7a hnp7a hld s7a_13
      (fr4 hfr7a s6_5)
      (fr4 hfr7a s6_4)
      (fr4 hfr7a s6_12)
  obtain ⟨tr7c, s7, u2, c10, hcm7c, hex7c, hpc7, hnt7, hnp7, s7_3, s7_5, hc10, hu2e, hfr7c⟩ :=
    redCol8910B_exec isC0 (b + 0x192) .x26 .x3 (cert_redCol8910B isC0 2) s7b im0 acc10 c10a q4 q2
      (by decide) (by decide) (le_of_le_const hc10a (by decide))
        (pc_add_eq b 0x174 30 0x192 rfl hpc7b)
      hnt7b hnp7b hld s7b_13 s7b_5
      ((hfr7b .x26 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr7a s6_26))
      ((hfr7b .x3 (by decide) (by decide) (by decide) (by decide)).trans
        (fr4 hfr7a s6_3))
  have s7fr := fun (r : Reg) (h14 : r ≠ .x14) (h1 : r ≠ .x1) (h13 : r ≠ .x13) (h6 : r ≠ .x6)
      (h15 : r ≠ .x15) (h5 : r ≠ .x5) (h3 : r ≠ .x3) =>
    (hfr7c r h13 h14 h5 h3).trans ((hfr7b r h15 h13 h5 h14).trans (hfr7a r h14 h1 h13 h6))
  have s7_2 := fr7 s7fr s6_2
  have s7_8 := fr7 s7fr s6_8
  have s7_9 := fr7 s7fr s6_9
  have s7_4 := fr7 s7fr s6_4
  have s7_26 := fr7 s7fr s6_26
  have s7_27 := fr7 s7fr s6_27
  have s7_11 := fr7 s7fr s6_11
  have s7_12 := fr7 s7fr s6_12
  have s7_6 := (hfr7c .x6 (by decide) (by decide) (by decide) (by decide)).trans
    (fr4 hfr7b s7a_6)
  -- Col 11 (redPopAddC 0 + redColA 3 + redAddDst 0) -> u3 in .x4
  obtain ⟨tr8a, s8a, p11, cP11, hcm8a, hex8a, hpc8a, hnt8a, hnp8a, s8a_13, s8a_6, hcP11, hp11e,
    hfr8a⟩ :=
    redPopAddC_exec isC0 (b + 0x1a4) (cert_redPopAddC isC0 0) s7 im0 h8 cP10 hcP10
      (pc_add_eq b 0x192 18 0x1a4 rfl hpc7) hnt7 hnp7 hld s7_6
  obtain ⟨tr8b, s8b, acc11, c11a, hcm8b, hex8b, hpc8b, hnt8b, hnp8b, s8b_13, s8b_5, hc11a, ha11e,
    hfr8b⟩ :=
    redColA_exec isC0 (b + 0x1ac) .x26 .x27 (cert_redColA isC0 3) s8a im0 p11 c10 q4 q5
      (by decide) (le_of_le_const hc10 (by decide)) (pc_add_eq b 0x1a4 8 0x1ac rfl hpc8a)
      hnt8a hnp8a hld s8a_13 ((hfr8a .x5 (by decide) (by decide)).trans s7_5)
      ((hfr8a .x26 (by decide) (by decide)).trans s7_26)
        ((hfr8a .x27 (by decide) (by decide)).trans s7_27)
  obtain ⟨tr8c, s8, u3, c11, hcm8c, hex8c, hpc8, hnt8, hnp8, s8_4, s8_5, hc11, hu3e, hfr8c⟩ :=
    redAddDst_exec isC0 (b + 0x1ca) .x4 (cert_redAddDst isC0 0) s8b im0 acc11 c11a q3
      (by decide) (by decide) (le_of_le_const hc11a (by decide))
        (pc_add_eq b 0x1ac 30 0x1ca rfl hpc8b)
      hnt8b hnp8b hld s8b_13 s8b_5
      ((hfr8b .x4 (by decide) (by decide) (by decide) (by decide)).trans ((hfr8a .x4 (by decide) (by
        decide)).trans s7_4))
  have s8fr := fun (r : Reg) (h13 : r ≠ .x13) (h6 : r ≠ .x6) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h14 : r ≠ .x14) (h4 : r ≠ .x4) =>
    (hfr8c r h4 h14 h5).trans ((hfr8b r h15 h13 h5 h14).trans (hfr8a r h13 h6))
  have s8_2 := fr6 s8fr s7_2
  have s8_8 := fr6 s8fr s7_8
  have s8_9 := fr6 s8fr s7_9
  have s8_3 := fr6 s8fr s7_3
  have s8_26 := fr6 s8fr s7_26
  have s8_27 := fr6 s8fr s7_27
  have s8_11 := fr6 s8fr s7_11
  have s8_12 := fr6 s8fr s7_12
  have s8_6 := (hfr8c .x6 (by decide) (by decide) (by decide)).trans
    (fr4 hfr8b s8a_6)
  -- Col 12 (redPopAddC 1 + redColA 4 + redAddDst 1) -> u4 in .x26
  obtain ⟨tr9a, s9a, p12, cP12, hcm9a, hex9a, hpc9a, hnt9a, hnp9a, s9a_13, s9a_6, hcP12, hp12e,
    hfr9a⟩ :=
    redPopAddC_exec isC0 (b + 0x1d4) (cert_redPopAddC isC0 1) s8 im0 h9 cP11 hcP11
      (pc_add_eq b 0x1ca 10 0x1d4 rfl hpc8) hnt8 hnp8 hld s8_6
  obtain ⟨tr9b, s9b, acc12, c12a, hcm9b, hex9b, hpc9b, hnt9b, hnp9b, s9b_13, s9b_5, hc12a, ha12e,
    hfr9b⟩ :=
    redColA_exec isC0 (b + 0x1dc) .x27 .x11 (cert_redColA isC0 4) s9a im0 p12 c11 q5 q6
      (by decide) (le_of_le_const hc11 (by decide)) (pc_add_eq b 0x1d4 8 0x1dc rfl hpc9a)
      hnt9a hnp9a hld s9a_13 ((hfr9a .x5 (by decide) (by decide)).trans s8_5)
      ((hfr9a .x27 (by decide) (by decide)).trans s8_27)
        ((hfr9a .x11 (by decide) (by decide)).trans s8_11)
  obtain ⟨tr9c, s9, u4, c12, hcm9c, hex9c, hpc9, hnt9, hnp9, s9_26, s9_5, hc12, hu4e, hfr9c⟩ :=
    redAddDst_exec isC0 (b + 0x1fa) .x26 (cert_redAddDst isC0 1) s9b im0 acc12 c12a q4
      (by decide) (by decide) (le_of_le_const hc12a (by decide))
        (pc_add_eq b 0x1dc 30 0x1fa rfl hpc9b)
      hnt9b hnp9b hld s9b_13 s9b_5
      ((hfr9b .x26 (by decide) (by decide) (by decide) (by decide)).trans ((hfr9a .x26 (by decide)
        (by decide)).trans s8_26))
  have s9fr := fun (r : Reg) (h13 : r ≠ .x13) (h6 : r ≠ .x6) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h14 : r ≠ .x14) (h26 : r ≠ .x26) =>
    (hfr9c r h26 h14 h5).trans ((hfr9b r h15 h13 h5 h14).trans (hfr9a r h13 h6))
  have s9_2 := fr6 s9fr s8_2
  have s9_8 := fr6 s9fr s8_8
  have s9_9 := fr6 s9fr s8_9
  have s9_3 := fr6 s9fr s8_3
  have s9_4 := fr6 s9fr s8_4
  have s9_27 := fr6 s9fr s8_27
  have s9_11 := fr6 s9fr s8_11
  have s9_12 := fr6 s9fr s8_12
  have s9_6 := (hfr9c .x6 (by decide) (by decide) (by decide)).trans
    (fr4 hfr9b s9a_6)
  -- Col 13 (redPopAddC 2 + redColA 5 + redAddDst 2) -> u5 in .x27
  obtain ⟨tr10a, s10a, p13, cP13, hcm10a, hex10a, hpc10a, hnt10a, hnp10a, s10a_13, s10a_6, hcP13,
    hp13e, hfr10a⟩ :=
    redPopAddC_exec isC0 (b + 0x204) (cert_redPopAddC isC0 2) s9 im0 h10 cP12 hcP12
      (pc_add_eq b 0x1fa 10 0x204 rfl hpc9) hnt9 hnp9 hld s9_6
  obtain ⟨tr10b, s10b, acc13, c13a, hcm10b, hex10b, hpc10b, hnt10b, hnp10b, s10b_13, s10b_5, hc13a,
    ha13e, hfr10b⟩ :=
    redColA_exec isC0 (b + 0x20c) .x11 .x12 (cert_redColA isC0 5) s10a im0 p13 c12 q6 q7
      (by decide) (le_of_le_const hc12 (by decide)) (pc_add_eq b 0x204 8 0x20c rfl hpc10a)
      hnt10a hnp10a hld s10a_13 ((hfr10a .x5 (by decide) (by decide)).trans s9_5)
      ((hfr10a .x11 (by decide) (by decide)).trans s9_11)
        ((hfr10a .x12 (by decide) (by decide)).trans s9_12)
  obtain ⟨tr10c, s10, u5, c13, hcm10c, hex10c, hpc10, hnt10, hnp10, s10_27, s10_5, hc13, hu5e,
    hfr10c⟩ :=
    redAddDst_exec isC0 (b + 0x22a) .x27 (cert_redAddDst isC0 2) s10b im0 acc13 c13a q5
      (by decide) (by decide) (le_of_le_const hc13a (by decide))
        (pc_add_eq b 0x20c 30 0x22a rfl hpc10b)
      hnt10b hnp10b hld s10b_13 s10b_5
      ((hfr10b .x27 (by decide) (by decide) (by decide) (by decide)).trans ((hfr10a .x27 (by decide)
        (by decide)).trans s9_27))
  have s10fr := fun (r : Reg) (h13 : r ≠ .x13) (h6 : r ≠ .x6) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h14 : r ≠ .x14) (h27 : r ≠ .x27) =>
    (hfr10c r h27 h14 h5).trans ((hfr10b r h15 h13 h5 h14).trans (hfr10a r h13 h6))
  have s10_2 := fr6 s10fr s9_2
  have s10_8 := fr6 s10fr s9_8
  have s10_9 := fr6 s10fr s9_9
  have s10_3 := fr6 s10fr s9_3
  have s10_4 := fr6 s10fr s9_4
  have s10_26 := fr6 s10fr s9_26
  have s10_11 := fr6 s10fr s9_11
  have s10_12 := fr6 s10fr s9_12
  have s10_6 := (hfr10c .x6 (by decide) (by decide) (by decide)).trans
    (fr4 hfr10b s10a_6)
  -- Col 14 (redPopAddC 3 + redCol14A + redAddDst 3) -> u6 in .x11
  obtain ⟨tr11a, s11a, p14, cP14, hcm11a, hex11a, hpc11a, hnt11a, hnp11a, s11a_13, s11a_6, hcP14,
    hp14e, hfr11a⟩ :=
    redPopAddC_exec isC0 (b + 0x234) (cert_redPopAddC isC0 3) s10 im0 h11 cP13 hcP13
      (pc_add_eq b 0x22a 10 0x234 rfl hpc10) hnt10 hnp10 hld s10_6
  obtain ⟨tr11b, s11b, acc14, c14a, hcm11b, hex11b, hpc11b, hnt11b, hnp11b, s11b_13, s11b_5, hc14a,
    ha14e, hfr11b⟩ :=
    redCol14A_exec isC0 s11a im0 p14 c13 q7 hc13
      (pc_add_eq b 0x234 8 0x23c rfl hpc11a)
      hnt11a hnp11a hld s11a_13 ((hfr11a .x5 (by decide) (by decide)).trans s10_5)
      ((hfr11a .x12 (by decide) (by decide)).trans s10_12)
  obtain ⟨tr11c, s11, u6, c14, hcm11c, hex11c, hpc11, hnt11, hnp11, s11_11, s11_5, hc14, hu6e,
    hfr11c⟩ :=
    redAddDst_exec isC0 (b + 0x252) .x11 (cert_redAddDst isC0 3) s11b im0 acc14 c14a q6
      (by decide) (by decide) (le_of_le_const hc14a (by decide)) hpc11b hnt11b hnp11b hld s11b_13
        s11b_5
      ((hfr11b .x11 (by decide) (by decide) (by decide) (by decide)).trans ((hfr11a .x11 (by decide)
        (by decide)).trans s10_11))
  have s11fr := fun (r : Reg) (h13 : r ≠ .x13) (h6 : r ≠ .x6) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h14 : r ≠ .x14) (h11 : r ≠ .x11) =>
    (hfr11c r h11 h14 h5).trans ((hfr11b r h15 h13 h5 h14).trans (hfr11a r h13 h6))
  have s11_2 := fr6 s11fr s10_2
  have s11_8 := fr6 s11fr s10_8
  have s11_9 := fr6 s11fr s10_9
  have s11_3 := fr6 s11fr s10_3
  have s11_4 := fr6 s11fr s10_4
  have s11_26 := fr6 s11fr s10_26
  have s11_27 := fr6 s11fr s10_27
  have s11_12 := fr6 s11fr s10_12
  have s11_6 := (hfr11c .x6 (by decide) (by decide) (by decide)).trans
    (fr4 hfr11b s11a_6)
  -- Product sum split: P = A * B < 2^512, so h12 + cP14 < 2^32 and h12 + cP14 + c14 + q7 ≥ 1
  rw [ha8e] at hu0e
  rw [ha9e] at hu1e
  rw [ha10e] at hu2e
  rw [ha11e] at hu3e
  rw [ha12e] at hu4e
  rw [ha13e] at hu5e
  rw [ha14e] at hu6e
  obtain ⟨hABeq, hNoOv, hGe1⟩ := montRed8_ab_eq_noOv_ge1 hA hB hAB
    hp3e hp4e hp5e hp6e hp7e hp8e hp9e hp10e hp11e hp12e hp13e hp14e
    hq7e hu0e hu1e hu2e hu3e hu4e hu5e hu6e
  -- Col 15 (redCol15) -> u7 in .x12, carry a4 in .x14, reload ra & dstPtr
  obtain ⟨tr12, s12, u7, a4, hcm12, hex12, hpc12, hnt12, hnp12, s12_1, s12_10, s12_12, s12_14,
    hu7e, hfr12⟩ :=
    redCol15_exec isC0 s11 im0 sp ra dstPtr h12 cP14 c14 q7 hcP14 hc14 hNoOv hGe1
      (pc_add_eq b 0x252 10 0x25c rfl hpc11)
      hnt11 hnp11 hld s11_2 s11_6 s11_5 s11_12 hsp4 hspHi hraVal hdstVal
  obtain ⟨ha4_01, hlt2p, hmod⟩ := montRed8_post_math hA hB hABeq hq3e hq4e hq5e hq6e hq7e
    hu0e hu1e hu2e hu3e hu4e hu5e hu6e hu7e
  -- Chain all CoreIoExec segments
  have cstep := fun {tr1 tr2 : IoTr} {cm1 cm2 : List BioIoOp} {P : CSt → Imem → Prop} {y z : CSt}
      (h1 : commProj tr1 = cm1 ∧ CoreIoExec (masterCid isC0) tr1 P
        (fun c im => c = y ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im))
      (h2 : commProj tr2 = cm2 ∧ CoreIoExec (masterCid isC0) tr2 (fun c im => c = y ∧ im = im0)
        (fun c im => c = z ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im)) =>
    And.intro (show commProj (tr1 ++ tr2) = cm1 ++ cm2 by rw [commProj_append, h1.1, h2.1])
      (h1.2.trans (h2.2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  have hrun :=
    cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep
      (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep (cstep
        (cstep (cstep (cstep (cstep ⟨hcm0, hex0⟩ ⟨hcm1a, hex1a⟩) ⟨hcm1b, hex1b⟩) ⟨hcm2a, hex2a⟩)
        ⟨hcm2b, hex2b⟩) ⟨hcm3a, hex3a⟩) ⟨hcm3b, hex3b⟩) ⟨hcm4a, hex4a⟩) ⟨hcm4b, hex4b⟩)
        ⟨hcm5a, hex5a⟩) ⟨hcm5b, hex5b⟩) ⟨hcm5c, hex5c⟩) ⟨hcm6a, hex6a⟩) ⟨hcm6b, hex6b⟩)
        ⟨hcm6c, hex6c⟩) ⟨hcm7a, hex7a⟩) ⟨hcm7b, hex7b⟩) ⟨hcm7c, hex7c⟩) ⟨hcm8a, hex8a⟩)
        ⟨hcm8b, hex8b⟩) ⟨hcm8c, hex8c⟩) ⟨hcm9a, hex9a⟩) ⟨hcm9b, hex9b⟩) ⟨hcm9c, hex9c⟩)
        ⟨hcm10a, hex10a⟩) ⟨hcm10b, hex10b⟩) ⟨hcm10c, hex10c⟩) ⟨hcm11a, hex11a⟩) ⟨hcm11b, hex11b⟩)
        ⟨hcm11c, hex11c⟩) ⟨hcm12, hex12⟩
  refine ⟨_, s12, u0, u1, u2, u3, u4, u5, u6, u7, a4,
    by simpa only [List.append_nil, List.nil_append, List.cons_append, List.map] using hrun.1,
    hrun.2, hpc12, hnt12, hnp12,
    fr7 hfr12 s11_2,
    s12_1, s12_10,
    fr7 hfr12 s11_8,
    fr7 hfr12 s11_9,
    fr7 hfr12 s11_3,
    fr7 hfr12 s11_4,
    fr7 hfr12 s11_26,
    fr7 hfr12 s11_27,
    fr7 hfr12 s11_11,
    s12_12, s12_14, ha4_01, hlt2p, hmod⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
