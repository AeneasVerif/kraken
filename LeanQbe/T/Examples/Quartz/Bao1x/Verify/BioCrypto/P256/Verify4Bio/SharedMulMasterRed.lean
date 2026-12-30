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
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_getElem)
open Kraken.RISCV

@[expose] public section

private theorem nat_mul_pow32_split_gen (B l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
    cP3 cP4 cP5 cP6 cP7 cP8 cP9 cP10 cP11 cP12 cP13 cP14 : Nat)
    (e3 : p3 + cP3 * B = l3 + h0) (e4 : p4 + cP4 * B = l4 + h1 + cP3)
    (e5 : p5 + cP5 * B = l5 + h2 + cP4) (e6 : p6 + cP6 * B = l6 + h3 + cP5)
    (e7 : p7 + cP7 * B = l7 + h4 + cP6) (e8 : p8 + cP8 * B = l8 + h5 + cP7)
    (e9 : p9 + cP9 * B = l9 + h6 + cP8) (e10 : p10 + cP10 * B = l10 + h7 + cP9)
    (e11 : p11 + cP11 * B = h8 + cP10) (e12 : p12 + cP12 * B = h9 + cP11)
    (e13 : p13 + cP13 * B = h10 + cP12) (e14 : p14 + cP14 * B = h11 + cP13) :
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
        Nat.mul_comm B c, h, ← Nat.add_assoc, Nat.add_comm (B * x) b]
  have hs2 : ∀ a l h c d x y : Nat, a + c * B = l + h + d →
      a + B * (x + y + c) = (l + B * x) + (h + B * y) + d := fun a l h c d x y heq => by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm a (B * x + B * y),
      Nat.add_assoc (B * x + B * y), Nat.mul_comm B c, heq]
    ac_rfl
  rw [hs1 _ _ _ _ _ e14, hs1 _ _ _ _ _ e13, hs1 _ _ _ _ _ e12, hs1 _ _ _ _ _ e11]
  have t10 := hs2 p10 l10 h7 cP10 cP9 0
    (h8 + B * (h9 + B * (h10 + B * (h11 + B * h12)))) e10
  rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at t10
  rw [t10, hs2 _ _ _ _ _ _ _ e9, hs2 _ _ _ _ _ _ _ e8, hs2 _ _ _ _ _ _ _ e7,
    hs2 _ _ _ _ _ _ _ e6, hs2 _ _ _ _ _ _ _ e5, hs2 _ _ _ _ _ _ _ e4]
  have t3 := hs2 p3 l3 h0 cP3 0
    (l4 + B * (l5 + B * (l6 + B * (l7 + B * (l8 + B * (l9 + B * l10))))))
    (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * (h7 + B * (h8 + B *
      (h9 + B * (h10 + B * (h11 + B * h12))))))))))) (by rw [Nat.add_zero]; exact e3)
  rw [Nat.add_zero] at t3
  rw [t3]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

private theorem c14_step0 (B u p c q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + q) : c = 0 ∧ q = 0 := by lia

private theorem c14_step1 (B u p c r q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + r + q) : c = 0 ∧ q = 0 := by lia

private theorem c14_step2 (B u p c r1 r2 q : Nat) (hu : u < B)
    (h : u + 0 * B = p + c + (B - 1 - 0) + r1 + r2 + q) : c = 0 ∧ q = 0 := by lia

private theorem c14_bot (B p c6 : Nat) (hB : 0 < B)
    (h : 0 + 0 * B = p + (B - 0) + 0 + 0 + c6) : False := by lia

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
  | _ + 1, _ => lia
  | 0, _ + 1 => lia
  | 0, 0 =>
    have hc13 := c14_step0 B u6 p14 c13 q6 hu6 e14
    have hc12 := c14_step1 B u5 p13 c12 0 q5 hu5 (by rw [hc13.1, hc13.2] at e13; exact e13)
    have hc11 := c14_step1 B u4 p12 c11 0 q4 hu4 (by rw [hc12.1, hc12.2, hc13.2] at e12; exact e12)
    have hc10 := c14_step1 B u3 p11 c10 0 q3 hu3 (by rw [hc11.1, hc11.2, hc12.2] at e11; exact e11)
    have hc9 := c14_step2 B u2 p10 c9 0 0 q2 hu2 (by rw [hc10.1, hc10.2, hc11.2] at e10; exact e10)
    have hc8 := c14_step2 B u1 p9 c8 0 0 q1 hu1 (by
      rw [hc9.1, hc9.2, hc13.2, hc10.2] at e9
      exact e9)
    have hc7 := c14_step2 B u0 p8 c7 0 0 q0 hu0 (by
      rw [hc8.1, hc8.2, hc12.2, hc9.2] at e8
      exact e8)
    exact False.elim (c14_bot B p7 c6 hq7 (by rw [hc7.1, hc7.2, hc11.2, hc8.2] at e7; exact e7))

private theorem col7_to_int {q7 c7 p7 q0 q4 q1 c6 : Nat} (hq0 : q0 < 2 ^ 32)
    (h : q7 + c7 * 2 ^ 32 = p7 + (2 ^ 32 - q0) + q4 + q1 + c6) :
    (q7 : Int) + (c7 : Int) * (2 ^ 32 : Int) =
      (p7 : Int) + ((2 ^ 32 : Int) - (q0 : Int)) + (q4 : Int) + (q1 : Int) + (c6 : Int) := by
  lia

private theorem col8910_to_int {u c p cin qA qB b d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + qB + b + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (qB : Int) + (b : Int) +
        (d : Int) := by
  lia

private theorem col1113_to_int {u c p cin qA qB d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + qB + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (qB : Int) + (d : Int) := by
  lia

private theorem col14_to_int {u c p cin qA d : Nat} (hqA : qA < 2 ^ 32)
    (h : u + c * 2 ^ 32 = p + cin + (2 ^ 32 - 1 - qA) + d) :
    (u : Int) + (c : Int) * (2 ^ 32 : Int) =
      (p : Int) + (cin : Int) + ((2 ^ 32 : Int) - 1 - (qA : Int)) + (d : Int) := by
  lia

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
  rcases (by lia : x.toNat = 0 ∨ x.toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : CSt} {sh : BioSharedState}
    {M1 M2 : CSt → Imem → Prop} (himp : ∀ c' im', M1 c' im' → M2 c' im')
    (hm : IoStepMatches cid op c sh M1) : IoStepMatches cid op c sh M2 := by
  cases op with
  | pure =>
    intro env
    obtain ⟨c', im', hs, h1⟩ := hm env
    exact ⟨c', im', hs, himp c' im' h1⟩
  | readClk =>
    intro env
    obtain ⟨c', hs, h1⟩ := hm env
    exact ⟨c', hs, himp c' _ h1⟩
  | fifoPush fid val =>
    refine ⟨fun hnw env => ?_, fun hw env =>
      let ⟨c', hs, h1⟩ := hm.2 hw env
      ⟨c', hs, himp c' _ h1⟩⟩
    rcases hm.1 hnw env with hb | ⟨cwb, hwb, hpc, htr, hlat⟩
    · exact Or.inl hb
    · refine Or.inr ⟨cwb, hwb, hpc, htr, fun sh1 him1 => ?_⟩
      obtain ⟨hnq, hng, hbl, hst⟩ := hlat sh1 him1
      exact ⟨hnq, hng, hbl, fun hw1 env1 =>
        let ⟨c'', hs1, h1⟩ := hst hw1 env1
        ⟨c'', hs1, himp c'' _ h1⟩⟩
  | fifoPushAny fid =>
    exact ⟨hm.1, fun hw env =>
      let ⟨c', val, hs, h1⟩ := hm.2 hw env
      ⟨c', val, hs, himp c' _ h1⟩⟩
  | fifoPop fid val =>
    exact ⟨hm.1, fun rest' he env =>
      let ⟨c', im', hs, h1⟩ := hm.2 rest' he env
      ⟨c', im', hs, himp c' im' h1⟩⟩
  | evSet mask =>
    intro env
    obtain ⟨c', hs, h1⟩ := hm env
    exact ⟨c', hs, himp c' _ h1⟩
  | evClr mask =>
    intro env
    obtain ⟨c', hs, h1⟩ := hm env
    exact ⟨c', hs, himp c' _ h1⟩
  | evWait mask =>
    exact ⟨hm.1, fun hnz env =>
      let ⟨c', hs, h1⟩ := hm.2 hnz env
      ⟨c', hs, himp c' _ h1⟩⟩
  | halt =>
    intro env
    obtain ⟨hs, h1⟩ := hm env
    exact ⟨hs, himp _ _ h1⟩

theorem coreIoExec_exists_pred {cid : CoreId} {tr : IoTr} {Q : CSt → Imem → Prop} :
    CoreIoExec cid tr (fun c im => ∃ P : CSt → Imem → Prop, CoreIoExec cid tr P Q ∧ P c im) Q := by
  induction tr with
  | nil =>
    exact .nil fun c im ⟨P, hP, hp⟩ => by
      cases hP with
      | nil h => exact h c im hp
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

private theorem redChunk0_pre_x13_irrel (isC0 : Bool) (c0 : CSt) (im0 : Imem) (h0 v : W32) :
    MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
      (setSReg c0 .x13 v) im0 [h0] =
    MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
      c0 im0 [h0] := by
  cases c0 with
  | mk _ regs _ _ _ _ =>
    cases regs
    cases isC0 <;> rfl

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }

private theorem getSReg_stepC_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]

private theorem getSReg_stepC_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]

private theorem eval_step_lw {pc sz : Nat} {rd base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv v : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v) :
    (evalMegaBlock ((pc, .lw rd base ofs, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd v sz) im pops).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
      with pc := c.pc + w32 sz } im pops).1 = _
  rw [hb, hofs, hv]

private theorem eval_step_popAdd {pc sz : Nat} {rd rs1 : Reg} {f : FifoId}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {h : W32} {tl : L32} {v1 : W32}
    (h1 : getSReg c rs1 = v1) :
    (evalMegaBlock ((pc, .fifoPopAdd rd rs1 f, sz) :: rest) c im (h :: tl)).1 =
      (evalMegaBlock rest (stepC c rd (v1 + h) sz) im tl).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (getSReg c rs1 + h) with pc := c.pc + w32 sz } im tl).1 = _
  rw [h1]

private theorem eval_step_bin {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 v2 : W32}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) :
    (evalMegaBlock ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops).1 =
      (evalMegaBlock rest (stepC c rd (evalMegaBinOp bop v1 v2) sz) im pops).1 := by
  unfold stepC
  change (evalMegaBlock rest
    { setSReg c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) with pc := c.pc + w32 sz }
    im pops).1 = _
  rw [h1, h2]

private theorem pre_step_lw {cid : CoreId} {pc sz : Nat} {rd base : Reg} {ofs : Int64}
    {ofs32 : W32} {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    {bv v : W32} (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  refine ⟨?_, ?_⟩
  · change isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
    rw [hb, hofs]
    exact hloc
  · unfold stepC at hrest
    change MegaBlockPre cid rest
      { setSReg c rd (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
        with pc := c.pc + w32 sz } im pops
    rw [hb, hofs, hv]
    exact hrest
private theorem pre_step_popAdd {cid : CoreId} {pc sz : Nat} {rd rs1 : Reg} {f : FifoId}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {h : W32} {tl : L32}
    (hrest : MegaBlockPre cid rest (stepC c rd (getSReg c rs1 + h) sz) im tl) :
    MegaBlockPre cid ((pc, .fifoPopAdd rd rs1 f, sz) :: rest) c im (h :: tl) := by
  unfold stepC at hrest
  exact ⟨List.cons_ne_nil h tl, hrest⟩
private theorem pre_step_bin {cid : CoreId} {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    (hrest : MegaBlockPre cid rest
      (stepC c rd (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2)) sz) im pops) :
    MegaBlockPre cid ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact getSReg_stepC_same _ rfl _ _
    | apply (getSReg_stepC_ne' _ rfl _ _).trans
    | assumption)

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
  have hloc : ∀ o, o ≤ 12 → o % 4 = 0 → isLocalWordAddr (sp + w32 o) := fun o ho h4 =>
    addr_off_local sp o (by lia) hsp4 h4
  have hpreC : MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
      c0 im0 [h0] :=
    pre_step_lw hsp (i64w 0 0#32) (hloc 0 (by decide) (by decide)) hl0
      (pre_step_lw (by sreg) (i64w 4 4#32) (hloc 4 (by decide) (by decide)) hl1
        (pre_step_lw (by sreg) (i64w 8 8#32) (hloc 8 (by decide) (by decide)) hl2
          (pre_step_lw (by sreg) (i64w 12 12#32) (hloc 12 (by decide) (by decide)) hl3
            (pre_step_popAdd (pre_step_bin (pre_step_bin (pre_step_bin trivial)))))))
  let r0 := evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) c0 im0 [h0]
  have hblkAll : CoreIoExec (masterCid isC0) r0.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = r0.1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (masterCid isC0) im) := by
    refine (coreIoExec_exists (α := W32) (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0)
      fun v => ?_).conseq (fun c im ⟨⟨v, hv⟩, him⟩ => ⟨v, hv, him⟩) (fun _ _ h => h)
    have hbv := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0)
      (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) (cert_red0 isC0)
      (setSReg c0 .x13 v) im0 [h0] hpc hnt hnp hld
      ((redChunk0_pre_x13_irrel isC0 c0 im0 h0 v).symm ▸ hpreC)
    dsimp only at hbv
    rwa [redChunk0_eval_x13_irrel isC0 c0 im0 h0 v] at hbv
  let p3 := l3 + h0
  let cP3 : W32 := if p3.ult l3 then 1#32 else 0#32
  let q3 := p3 + l0
  let c3 : W32 := if q3.ult l0 then 1#32 else 0#32
  have he1 : p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat := by
    have h := bv32_add_carry h0 l3
    rw [BitVec.add_comm h0 l3] at h
    dsimp only [p3, cP3]
    cases hb : (l3 + h0).ult l3 <;> simp [hb] at h ⊢ <;> lia
  have he2 : q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := by
    have h := bv32_add_carry p3 l0
    dsimp only [q3, c3]
    cases hb : (p3 + l0).ult l0 <;> simp [hb] at h ⊢ <;> lia
  have hcP3 : cP3.toNat ≤ 1 := by
    dsimp only [cP3]
    cases p3.ult l3 <;> decide
  have hc3 : c3.toNat ≤ 1 := by
    dsimp only [c3]
    cases q3.ult l0 <;> decide
  have hr1 : r0.1 =
      stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x8 l0 2) .x9 l1 2)
        .x3 l2 2) .x14 l3 2) .x13 p3 4) .x6 cP3 4) .x4 q3 4) .x5 c3 4 := by
    dsimp only [r0, redChunk0Ops]
    rw [eval_step_lw hsp (i64w 0 0#32) hl0, eval_step_lw (by sreg) (i64w 4 4#32) hl1,
      eval_step_lw (by sreg) (i64w 8 8#32) hl2, eval_step_lw (by sreg) (i64w 12 12#32) hl3,
      eval_step_popAdd (by sreg), eval_step_bin (by sreg) (by sreg),
      eval_step_bin (by sreg) (by sreg), eval_step_bin (by sreg) (by sreg)]
    rfl
  refine ⟨r0.2.2.2, r0.1, p3, cP3, q3, c3, rfl, hblkAll,
    by
      rw [evalMegaBlock_pc, hpc,
        show blockBytes (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) = 24 from rfl]
      exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]),
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcP3, he1, hc3, he2⟩
  all_goals
    rw [hr1]
    sreg

private theorem fr3 {s s' : CSt} {a b c r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) : getSReg s' r = v := (hf r h1 h2 h3).trans hv

private theorem fr4 {s s' : CSt} {a b c d r : Reg} {v : W32}
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → getSReg s' x = getSReg s x)
    (hv : getSReg s r = v) (h1 : r ≠ a := by decide) (h2 : r ≠ b := by decide)
    (h3 : r ≠ c := by decide) (h4 : r ≠ d := by decide) : getSReg s' r = v :=
  (hf r h1 h2 h3 h4).trans hv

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
      rw [cert_pow480]
      repeat rw [Nat.mul_assoc]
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

private theorem chain_exec {cid : CoreId} {im0 : Imem} {tr1 tr2 : IoTr} {cm1 cm2 : List BioIoOp}
    {P : CSt → Imem → Prop} {y z : CSt}
    (h1 : commProj tr1 = cm1 ∧ CoreIoExec cid tr1 P
      (fun c im => c = y ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im))
    (h2 : commProj tr2 = cm2 ∧ CoreIoExec cid tr2 (fun c im => c = y ∧ im = im0)
      (fun c im => c = z ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im)) :
    commProj (tr1 ++ tr2) = cm1 ++ cm2 ∧ CoreIoExec cid (tr1 ++ tr2) P
      (fun c im => c = z ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) :=
  ⟨by rw [commProj_append, h1.1, h2.1],
   h1.2.trans (h2.2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))⟩

private theorem col8910_step (isC0 : Bool) (off : Nat) (spOff : Int64) (notReg rA rB dst : Reg)
    (hcP : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 6 =
      some (popAddLOps (masterRedBase isC0 + off) (masterFid isC0) spOff))
    (hcA : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + (off + 20)) 9 =
      some (redCol8910OpsA (masterRedBase isC0 + (off + 20)) notReg rA))
    (hcB : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + (off + 50)) 6 =
      some (redCol8910OpsB (masterRedBase isC0 + (off + 50)) rB dst))
    (hdst : isWritableSReg dst = true)
    (hneA : notReg ≠ .x13 ∧ notReg ≠ .x14 ∧ notReg ≠ .x15 ∧ notReg ≠ .x5 ∧
      rA ≠ .x13 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ .x5)
    (hneB : rB ≠ .x13 ∧ rB ≠ .x14 ∧ rB ≠ .x5 ∧ rB ≠ dst ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hnpA : notReg ≠ .x14 ∧ notReg ≠ .x1 ∧ notReg ≠ .x13 ∧ notReg ≠ .x6)
    (hrAp : rA ≠ .x14 ∧ rA ≠ .x1 ∧ rA ≠ .x13 ∧ rA ≠ .x6)
    (hrBp : rB ≠ .x14 ∧ rB ≠ .x1 ∧ rB ≠ .x13 ∧ rB ≠ .x6 ∧ rB ≠ .x15)
    (hdsp : dst ≠ .x14 ∧ dst ≠ .x1 ∧ dst ≠ .x13 ∧ dst ≠ .x6 ∧ dst ≠ .x15)
    (c0 : CSt) (im0 : Imem) (sp lVal hVal cPin cin nVal aVal bVal dVal : W32)
    (hcPin : cPin.toNat ≤ 1) (hcin : cin.toNat ≤ 6)
    (hpc : c0.pc = w32 (masterRedBase isC0 + off))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h2 : getSReg c0 .x2 = sp) (h6 : getSReg c0 .x6 = cPin) (h5 : getSReg c0 .x5 = cin)
    (hnR : getSReg c0 notReg = nVal) (haR : getSReg c0 rA = aVal)
    (hbR : getSReg c0 rB = bVal) (hdR : getSReg c0 dst = dVal)
    (hloc : isLocalWordAddr (sp + spOff.toBitVec.setWidth 32))
    (hval : im0.readWord ((sp + spOff.toBitVec.setWidth 32).extractLsb' 2 10) = lVal) :
    ∃ tr c1, ∃ pVal : W32, ∃ cPout out cout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + (off + 68)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = lVal.toNat + hVal.toNat + cPin.toNat ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 =
        pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat + bVal.toNat + dVal.toNat ∧
      ∀ reg, reg ≠ .x14 → reg ≠ .x1 → reg ≠ .x13 → reg ≠ .x6 → reg ≠ .x15 → reg ≠ .x5 →
        reg ≠ dst → getSReg c1 reg = getSReg c0 reg := by
  let b := masterRedBase isC0
  obtain ⟨tra, sa, pVal, cPout, hcma, hexa, hpca, hnta, hnpa, sa13, sa6, hcPo, hpe, hfra⟩ :=
    popAddL_exec isC0 (b + off) spOff hcP c0 im0 sp lVal hVal cPin hcPin hpc hnt hnp hld
      h2 h6 hloc hval
  obtain ⟨trb, sb, acc, cA, hcmb, hexb, hpcb, hntb, hnpb, sb13, sb5, hcAo, hae, hfrb⟩ :=
    redColA_exec isC0 (b + (off + 20)) notReg rA hcA sa im0 pVal cin nVal aVal hneA hcin
      (pc_add_eq b off 20 (off + 20) rfl hpca) hnta hnpa hld sa13
      (fr4 hfra h5)
      ((hfra notReg hnpA.1 hnpA.2.1 hnpA.2.2.1 hnpA.2.2.2).trans hnR)
      ((hfra rA hrAp.1 hrAp.2.1 hrAp.2.2.1 hrAp.2.2.2).trans haR)
  obtain ⟨trc, sc, out, cout, hcmc, hexc, hpcc, hntc, hnpc, scd, sc5, hco, hoe, hfrc⟩ :=
    redCol8910B_exec isC0 (b + (off + 50)) rB dst hcB sb im0 acc cA bVal dVal hdst hneB
      (le_of_le_const hcAo (by decide)) (pc_add_eq b (off + 20) 30 (off + 50) (by lia) hpcb)
      hntb hnpb hld sb13 sb5
      ((hfrb rB hrBp.2.2.2.2 hrBp.2.2.1 hneB.2.2.1 hrBp.1).trans
        ((hfra rB hrBp.1 hrBp.2.1 hrBp.2.2.1 hrBp.2.2.2.1).trans hbR))
      ((hfrb dst hdsp.2.2.2.2 hdsp.2.2.1 hneB.2.2.2.2.2.2 hdsp.1).trans
        ((hfra dst hdsp.1 hdsp.2.1 hdsp.2.2.1 hdsp.2.2.2.1).trans hdR))
  have hrun := chain_exec (chain_exec ⟨hcma, hexa⟩ ⟨hcmb, hexb⟩) ⟨hcmc, hexc⟩
  rw [hae] at hoe
  refine ⟨_, sc, pVal, cPout, out, cout, by simpa using hrun.1, hrun.2,
    pc_add_eq b (off + 50) 18 (off + 68) (by lia) hpcc, hntc, hnpc, scd, sc5,
    (hfrc .x6 (by decide) (by decide) (by decide) hdsp.2.2.2.1.symm).trans (fr4 hfrb sa6),
    hcPo, hpe, hco, hoe, fun reg h14 h1 h13 h6' h15 h5' hd =>
      (hfrc reg h13 h14 h5' hd).trans ((hfrb reg h15 h13 h5' h14).trans (hfra reg h14 h1 h13 h6'))⟩

private theorem col1113_step (isC0 : Bool) (off : Nat) (notReg rA dst : Reg)
    (hcP : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 2 =
      some (redPopAddCOps (masterRedBase isC0 + off) (masterFid isC0)))
    (hcA : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + (off + 8)) 9 =
      some (redCol8910OpsA (masterRedBase isC0 + (off + 8)) notReg rA))
    (hcD : decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + (off + 38)) 3 =
      some (redAddDstOps (masterRedBase isC0 + (off + 38)) dst))
    (hdst : isWritableSReg dst = true)
    (hneA : notReg ≠ .x13 ∧ notReg ≠ .x14 ∧ notReg ≠ .x15 ∧ notReg ≠ .x5 ∧
      rA ≠ .x13 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ .x5)
    (hneD : dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hnp6 : notReg ≠ .x6 ∧ rA ≠ .x6 ∧ dst ≠ .x6 ∧ dst ≠ .x15)
    (c0 : CSt) (im0 : Imem) (hVal cPin cin nVal aVal dVal : W32)
    (hcPin : cPin.toNat ≤ 1) (hcin : cin.toNat ≤ 6)
    (hpc : c0.pc = w32 (masterRedBase isC0 + off))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h6 : getSReg c0 .x6 = cPin) (h5 : getSReg c0 .x5 = cin)
    (hnR : getSReg c0 notReg = nVal) (haR : getSReg c0 rA = aVal) (hdR : getSReg c0 dst = dVal) :
    ∃ tr c1, ∃ pVal : W32, ∃ cPout out cout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + (off + 48)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = hVal.toNat + cPin.toNat ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 =
        pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat + dVal.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x6 → reg ≠ .x15 → reg ≠ .x5 → reg ≠ .x14 → reg ≠ dst →
        getSReg c1 reg = getSReg c0 reg := by
  let b := masterRedBase isC0
  obtain ⟨tra, sa, pVal, cPout, hcma, hexa, hpca, hnta, hnpa, sa13, sa6, hcPo, hpe, hfra⟩ :=
    redPopAddC_exec isC0 (b + off) hcP c0 im0 hVal cPin hcPin hpc hnt hnp hld h6
  obtain ⟨trb, sb, acc, cA, hcmb, hexb, hpcb, hntb, hnpb, sb13, sb5, hcAo, hae, hfrb⟩ :=
    redColA_exec isC0 (b + (off + 8)) notReg rA hcA sa im0 pVal cin nVal aVal hneA hcin
      (pc_add_eq b off 8 (off + 8) rfl hpca) hnta hnpa hld sa13
      ((hfra .x5 (by decide) (by decide)).trans h5)
      ((hfra notReg hneA.1 hnp6.1).trans hnR)
      ((hfra rA hneA.2.2.2.2.1 hnp6.2.1).trans haR)
  obtain ⟨trc, sc, out, cout, hcmc, hexc, hpcc, hntc, hnpc, scd, sc5, hco, hoe, hfrc⟩ :=
    redAddDst_exec isC0 (b + (off + 38)) dst hcD sb im0 acc cA dVal hdst hneD
      (le_of_le_const hcAo (by decide)) (pc_add_eq b (off + 8) 30 (off + 38) (by lia) hpcb)
      hntb hnpb hld sb13 sb5
      ((hfrb dst hnp6.2.2.2 hneD.1 hneD.2.2 hneD.2.1).trans
        ((hfra dst hneD.1 hnp6.2.2.1).trans hdR))
  have hrun := chain_exec (chain_exec ⟨hcma, hexa⟩ ⟨hcmb, hexb⟩) ⟨hcmc, hexc⟩
  rw [hae] at hoe
  refine ⟨_, sc, pVal, cPout, out, cout, by simpa using hrun.1, hrun.2,
    pc_add_eq b (off + 38) 10 (off + 48) (by lia) hpcc, hntc, hnpc, scd, sc5,
    (hfrc .x6 hnp6.2.2.1.symm (by decide) (by decide)).trans (fr4 hfrb sa6),
    hcPo, hpe, hco, hoe, fun reg h13 h6' h15 h5' h14 hd =>
      (hfrc reg hd h14 h5').trans ((hfrb reg h15 h13 h5' h14).trans (hfra reg h13 h6'))⟩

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
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 =
        montMul A B := by
  rcases hLeq : L with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7,
    _ | ⟨l8, _ | ⟨l9, _ | ⟨l10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [hLeq] at hLlen)
  rcases hHeq : H with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7,
    _ | ⟨h8, _ | ⟨h9, _ | ⟨h10, _ | ⟨h11, _ | ⟨h12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hHeq] at hHlen)
  subst hLeq
  subst hHeq
  have hLC : ∀ (k : Nat) (hk : k < 11),
      im0.readWord ((sp + w32 (4 * k)).extractLsb' 2 10) =
        [q0, q1, q2, l3, l4, l5, l6, l7, l8, l9, l10][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 sp 11 k hk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 * 11 ≤ 64) sp.toNat) hspHi)]
    simp only [hLread]
  have hlocI : ∀ (o : Int64) (n : Nat), o.toBitVec.setWidth 32 = w32 n → n % 4 = 0 → n < 64 →
      isLocalWordAddr (sp + o.toBitVec.setWidth 32) := fun o n he h4 hlt => by
    rw [he]
    exact addr_off_local sp n (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt sp.toNat) hspHi) hsp4 h4
  have hLCi : ∀ (o : Int64) (k : Nat) (hk : k < 11), o.toBitVec.setWidth 32 = w32 (4 * k) →
      im0.readWord ((sp + o.toBitVec.setWidth 32).extractLsb' 2 10) =
        [q0, q1, q2, l3, l4, l5, l6, l7, l8, l9, l10][k]'hk := fun o k hk he => by
    rw [he]
    exact hLC k hk
  let b := masterRedBase isC0
  -- Col 0..3
  obtain ⟨tr0, s0, p3, cP3, q3, c3, hcm0, hex0, hpc0, hnt0, hnp0,
    s0_2, s0_8, s0_9, s0_3, s0_4, s0_6, s0_5, hcP3, hp3e, hc3, hq3e⟩ :=
    redChunk0_exec_any_x13 isC0 c0 im0 sp q0 q1 q2 l3 h0 hpc hnt hnp hld hsp hsp4 hspHi
      (hLC 0 (by decide)) (hLC 1 (by decide)) (hLC 2 (by decide)) (hLC 3 (by decide))
  -- Col 4
  obtain ⟨tr1a, s1a, p4, cP4, hcm1a, hex1a, hpc1a, hnt1a, hnp1a, s1a_13, s1a_6, hcP4, hp4e,
    hfr1a⟩ :=
    popAddL_exec isC0 (b + 0x18) 16 (cert_popAddL isC0 0) s0 im0 sp l4 h1 cP3 hcP3 hpc0 hnt0 hnp0
      hld s0_2 s0_6 (hlocI 16 16 (i64w 16 16#32) (by decide) (by decide))
      (hLCi 16 4 (by decide) (i64w 16 16#32))
  obtain ⟨tr1b, s1, q4, c4, hcm1b, hex1b, hpc1, hnt1, hnp1, s1_26, s1_5, hc4, hq4e, hfr1b⟩ :=
    redCol12_exec isC0 (b + 0x2c) .x26 .x9 (cert_redCol12 isC0 0) s1a im0 p4 q1 c3
      (by decide) (by decide) (le_of_le_const hc3 (by decide)) (pc_add_eq b 0x18 20 0x2c rfl hpc1a)
      hnt1a hnp1a hld s1a_13 (fr4 hfr1a s0_9) (fr4 hfr1a s0_5)
  have s1_2 := fr3 hfr1b (fr4 hfr1a s0_2)
  have s1_8 := fr3 hfr1b (fr4 hfr1a s0_8)
  have s1_9 := fr3 hfr1b (fr4 hfr1a s0_9)
  have s1_3 := fr3 hfr1b (fr4 hfr1a s0_3)
  have s1_4 := fr3 hfr1b (fr4 hfr1a s0_4)
  have s1_6 := fr3 hfr1b s1a_6
  -- Col 5
  obtain ⟨tr2a, s2a, p5, cP5, hcm2a, hex2a, hpc2a, hnt2a, hnp2a, s2a_13, s2a_6, hcP5, hp5e,
    hfr2a⟩ :=
    popAddL_exec isC0 (b + 0x40) 20 (cert_popAddL isC0 1) s1 im0 sp l5 h2 cP4 hcP4
      (pc_add_eq b 0x2c 20 0x40 rfl hpc1) hnt1 hnp1 hld s1_2 s1_6
      (hlocI 20 20 (i64w 20 20#32) (by decide) (by decide))
      (hLCi 20 5 (by decide) (i64w 20 20#32))
  obtain ⟨tr2b, s2, q5, c5, hcm2b, hex2b, hpc2, hnt2, hnp2, s2_27, s2_5, hc5, hq5e, hfr2b⟩ :=
    redCol12_exec isC0 (b + 0x54) .x27 .x3 (cert_redCol12 isC0 1) s2a im0 p5 q2 c4
      (by decide) (by decide) (le_of_le_const hc4 (by decide)) (pc_add_eq b 0x40 20 0x54 rfl hpc2a)
      hnt2a hnp2a hld s2a_13 (fr4 hfr2a s1_3) (fr4 hfr2a s1_5)
  have s2_2 := fr3 hfr2b (fr4 hfr2a s1_2)
  have s2_8 := fr3 hfr2b (fr4 hfr2a s1_8)
  have s2_9 := fr3 hfr2b (fr4 hfr2a s1_9)
  have s2_3 := fr3 hfr2b (fr4 hfr2a s1_3)
  have s2_4 := fr3 hfr2b (fr4 hfr2a s1_4)
  have s2_26 := fr3 hfr2b (fr4 hfr2a s1_26)
  have s2_6 := fr3 hfr2b s2a_6
  -- Col 6
  obtain ⟨tr3a, s3a, p6, cP6, hcm3a, hex3a, hpc3a, hnt3a, hnp3a, s3a_13, s3a_6, hcP6, hp6e,
    hfr3a⟩ :=
    popAddL_exec isC0 (b + 0x68) 24 (cert_popAddL isC0 2) s2 im0 sp l6 h3 cP5 hcP5
      (pc_add_eq b 0x54 20 0x68 rfl hpc2) hnt2 hnp2 hld s2_2 s2_6
      (hlocI 24 24 (i64w 24 24#32) (by decide) (by decide))
      (hLCi 24 6 (by decide) (i64w 24 24#32))
  obtain ⟨tr3b, s3, q6, c6, hcm3b, hex3b, hpc3, hnt3, hnp3, s3_11, s3_5, hc6, hq6e, hfr3b⟩ :=
    redCol3_exec isC0 s3a im0 p6 q3 q0 c5 (le_of_le_const hc5 (by decide))
      (pc_add_eq b 0x68 20 0x7c rfl hpc3a) hnt3a hnp3a hld s3a_13 (fr4 hfr3a s2_4)
      (fr4 hfr3a s2_8) (fr4 hfr3a s2_5)
  have s3_2 := fr4 hfr3b (fr4 hfr3a s2_2)
  have s3_8 := fr4 hfr3b (fr4 hfr3a s2_8)
  have s3_9 := fr4 hfr3b (fr4 hfr3a s2_9)
  have s3_3 := fr4 hfr3b (fr4 hfr3a s2_3)
  have s3_4 := fr4 hfr3b (fr4 hfr3a s2_4)
  have s3_26 := fr4 hfr3b (fr4 hfr3a s2_26)
  have s3_27 := fr4 hfr3b (fr4 hfr3a s2_27)
  have s3_6 := fr4 hfr3b s3a_6
  -- Col 7
  obtain ⟨tr4a, s4a, p7, cP7, hcm4a, hex4a, hpc4a, hnt4a, hnp4a, s4a_13, s4a_6, hcP7, hp7e,
    hfr4a⟩ :=
    popAddL_exec isC0 (b + 0x98) 28 (cert_popAddL isC0 3) s3 im0 sp l7 h4 cP6 hcP6
      hpc3 hnt3 hnp3 hld s3_2 s3_6 (hlocI 28 28 (i64w 28 28#32) (by decide) (by decide))
      (hLCi 28 7 (by decide) (i64w 28 28#32))
  obtain ⟨tr4b, s4, q7, c7, hcm4b, hex4b, hpc4, hnt4, hnp4, s4_12, s4_5, hc7, hq7e, hfr4b⟩ :=
    redCol4_exec isC0 s4a im0 p7 q0 q4 q1 c6 (le_of_le_const hc6 (by decide))
      (pc_add_eq b 0x98 20 0xac rfl hpc4a) hnt4a hnp4a hld s4a_13 (fr4 hfr4a s3_8)
      (fr4 hfr4a s3_26) (fr4 hfr4a s3_9) (fr4 hfr4a s3_5)
  have s4_2 := fr4 hfr4b (fr4 hfr4a s3_2)
  have s4_8 := fr4 hfr4b (fr4 hfr4a s3_8)
  have s4_9 := fr4 hfr4b (fr4 hfr4a s3_9)
  have s4_3 := fr4 hfr4b (fr4 hfr4a s3_3)
  have s4_4 := fr4 hfr4b (fr4 hfr4a s3_4)
  have s4_26 := fr4 hfr4b (fr4 hfr4a s3_26)
  have s4_27 := fr4 hfr4b (fr4 hfr4a s3_27)
  have s4_11 := fr4 hfr4b (fr4 hfr4a s3_11)
  have s4_6 := fr4 hfr4b s4a_6
  -- Col 8..10
  obtain ⟨tr5, s5, p8, cP8, u0, c8, hcm5, hex5, hpc5, hnt5, hnp5, s5_8, s5_5, s5_6,
    hcP8, hp8e, hc8, hu0e, hfr5⟩ :=
    col8910_step isC0 0xd8 32 .x9 .x27 .x3 .x8 (cert_popAddL isC0 4) (cert_redColA isC0 0)
      (cert_redCol8910B isC0 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s4 im0 sp l8 h5 cP7 c7 q1 q5 q2 q0 hcP7
      (le_of_le_const hc7 (by decide)) hpc4 hnt4 hnp4 hld s4_2 s4_6 s4_5 s4_9 s4_27 s4_3 s4_8
      (hlocI 32 32 (i64w 32 32#32) (by decide) (by decide))
      (hLCi 32 8 (by decide) (i64w 32 32#32))
  obtain ⟨tr6, s6, p9, cP9, u1, c9, hcm6, hex6, hpc6, hnt6, hnp6, s6_9, s6_5, s6_6,
    hcP9, hp9e, hc9, hu1e, hfr6⟩ :=
    col8910_step isC0 0x11c 36 .x3 .x11 .x4 .x9 (cert_popAddL isC0 5) (cert_redColA isC0 1)
      (cert_redCol8910B isC0 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s5 im0 sp l9 h6 cP8 c8 q2 q6 q3 q1 hcP8 hc8 hpc5 hnt5 hnp5 hld
      (fr7 hfr5 s4_2) s5_6 s5_5 (fr7 hfr5 s4_3) (fr7 hfr5 s4_11) (fr7 hfr5 s4_4) (fr7 hfr5 s4_9)
      (hlocI 36 36 (i64w 36 36#32) (by decide) (by decide))
      (hLCi 36 9 (by decide) (i64w 36 36#32))
  obtain ⟨tr7, s7, p10, cP10, u2, c10, hcm7, hex7, hpc7, hnt7, hnp7, s7_3, s7_5, s7_6,
    hcP10, hp10e, hc10, hu2e, hfr7⟩ :=
    col8910_step isC0 0x160 40 .x4 .x12 .x26 .x3 (cert_popAddL isC0 6) (cert_redColA isC0 2)
      (cert_redCol8910B isC0 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s6 im0 sp l10 h7 cP9 c9 q3 q7 q4 q2 hcP9 hc9 hpc6 hnt6 hnp6 hld
      (fr7 hfr6 (fr7 hfr5 s4_2)) s6_6 s6_5 (fr7 hfr6 (fr7 hfr5 s4_4))
      (fr7 hfr6 (fr7 hfr5 s4_12)) (fr7 hfr6 (fr7 hfr5 s4_26)) (fr7 hfr6 (fr7 hfr5 s4_3))
      (hlocI 40 40 (i64w 40 40#32) (by decide) (by decide))
      (hLCi 40 10 (by decide) (i64w 40 40#32))
  have s7_2 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_2))
  have s7_8 := fr7 hfr7 (fr7 hfr6 s5_8)
  have s7_9 := fr7 hfr7 s6_9
  have s7_4 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_4))
  have s7_26 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_26))
  have s7_27 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_27))
  have s7_11 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_11))
  have s7_12 := fr7 hfr7 (fr7 hfr6 (fr7 hfr5 s4_12))
  -- Col 11..13
  obtain ⟨tr8, s8, p11, cP11, u3, c11, hcm8, hex8, hpc8, hnt8, hnp8, s8_4, s8_5, s8_6,
    hcP11, hp11e, hc11, hu3e, hfr8⟩ :=
    col1113_step isC0 0x1a4 .x26 .x27 .x4 (cert_redPopAddC isC0 0) (cert_redColA isC0 3)
      (cert_redAddDst isC0 0) (by decide) (by decide) (by decide) (by decide) s7 im0 h8 cP10 c10
      q4 q5 q3 hcP10 hc10 hpc7 hnt7 hnp7 hld s7_6 s7_5 s7_26 s7_27 s7_4
  obtain ⟨tr9, s9, p12, cP12, u4, c12, hcm9, hex9, hpc9, hnt9, hnp9, s9_26, s9_5, s9_6,
    hcP12, hp12e, hc12, hu4e, hfr9⟩ :=
    col1113_step isC0 0x1d4 .x27 .x11 .x26 (cert_redPopAddC isC0 1) (cert_redColA isC0 4)
      (cert_redAddDst isC0 1) (by decide) (by decide) (by decide) (by decide) s8 im0 h9 cP11 c11
      q5 q6 q4 hcP11 hc11 hpc8 hnt8 hnp8 hld s8_6 s8_5 (fr6 hfr8 s7_27) (fr6 hfr8 s7_11)
      (fr6 hfr8 s7_26)
  obtain ⟨tr10, s10, p13, cP13, u5, c13, hcm10, hex10, hpc10, hnt10, hnp10, s10_27, s10_5, s10_6,
    hcP13, hp13e, hc13, hu5e, hfr10⟩ :=
    col1113_step isC0 0x204 .x11 .x12 .x27 (cert_redPopAddC isC0 2) (cert_redColA isC0 5)
      (cert_redAddDst isC0 2) (by decide) (by decide) (by decide) (by decide) s9 im0 h10 cP12 c12
      q6 q7 q5 hcP12 hc12 hpc9 hnt9 hnp9 hld s9_6 s9_5 (fr6 hfr9 (fr6 hfr8 s7_11))
      (fr6 hfr9 (fr6 hfr8 s7_12)) (fr6 hfr9 (fr6 hfr8 s7_27))
  have s10_2 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_2))
  have s10_8 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_8))
  have s10_9 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_9))
  have s10_3 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_3))
  have s10_4 := fr6 hfr10 (fr6 hfr9 s8_4)
  have s10_26 := fr6 hfr10 s9_26
  have s10_11 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_11))
  have s10_12 := fr6 hfr10 (fr6 hfr9 (fr6 hfr8 s7_12))
  -- Col 14
  obtain ⟨tr11a, s11a, p14, cP14, hcm11a, hex11a, hpc11a, hnt11a, hnp11a, s11a_13, s11a_6, hcP14,
    hp14e, hfr11a⟩ :=
    redPopAddC_exec isC0 (b + 0x234) (cert_redPopAddC isC0 3) s10 im0 h11 cP13 hcP13
      hpc10 hnt10 hnp10 hld s10_6
  obtain ⟨tr11b, s11b, acc14, c14a, hcm11b, hex11b, hpc11b, hnt11b, hnp11b, s11b_13, s11b_5, hc14a,
    ha14e, hfr11b⟩ :=
    redCol14A_exec isC0 s11a im0 p14 c13 q7 hc13 (pc_add_eq b 0x234 8 0x23c rfl hpc11a)
      hnt11a hnp11a hld s11a_13 ((hfr11a .x5 (by decide) (by decide)).trans s10_5)
      ((hfr11a .x12 (by decide) (by decide)).trans s10_12)
  obtain ⟨tr11c, s11, u6, c14, hcm11c, hex11c, hpc11, hnt11, hnp11, s11_11, s11_5, hc14, hu6e,
    hfr11c⟩ :=
    redAddDst_exec isC0 (b + 0x252) .x11 (cert_redAddDst isC0 3) s11b im0 acc14 c14a q6
      (by decide) (by decide) (le_of_le_const hc14a (by decide)) hpc11b hnt11b hnp11b hld s11b_13
      s11b_5 (fr4 hfr11b ((hfr11a .x11 (by decide) (by decide)).trans s10_11))
  have s11fr := fun (r : Reg) (h13 : r ≠ .x13) (h6 : r ≠ .x6) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h14 : r ≠ .x14) (h11 : r ≠ .x11) =>
    (hfr11c r h11 h14 h5).trans ((hfr11b r h15 h13 h5 h14).trans (hfr11a r h13 h6))
  rw [ha14e] at hu6e
  obtain ⟨hABeq, hNoOv, hGe1⟩ := montRed8_ab_eq_noOv_ge1 hA hB hAB
    hp3e hp4e hp5e hp6e hp7e hp8e hp9e hp10e hp11e hp12e hp13e hp14e
    hq7e hu0e hu1e hu2e hu3e hu4e hu5e hu6e
  -- Col 15
  obtain ⟨tr12, s12, u7, a4, hcm12, hex12, hpc12, hnt12, hnp12, s12_1, s12_10, s12_12, s12_14,
    hu7e, hfr12⟩ :=
    redCol15_exec isC0 s11 im0 sp ra dstPtr h12 cP14 c14 q7 hcP14 hc14 hNoOv hGe1
      (pc_add_eq b 0x252 10 0x25c rfl hpc11) hnt11 hnp11 hld (fr6 s11fr s10_2)
      ((hfr11c .x6 (by decide) (by decide) (by decide)).trans (fr4 hfr11b s11a_6))
      s11_5 (fr6 s11fr s10_12) hsp4 hspHi hraVal hdstVal
  obtain ⟨ha4_01, hlt2p, hmod⟩ := montRed8_post_math hA hB hABeq hq3e hq4e hq5e hq6e hq7e
    hu0e hu1e hu2e hu3e hu4e hu5e hu6e hu7e
  have hrun :=
    chain_exec (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec
      (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec (chain_exec
        (chain_exec (chain_exec (chain_exec ⟨hcm0, hex0⟩ ⟨hcm1a, hex1a⟩) ⟨hcm1b, hex1b⟩)
          ⟨hcm2a, hex2a⟩) ⟨hcm2b, hex2b⟩) ⟨hcm3a, hex3a⟩) ⟨hcm3b, hex3b⟩) ⟨hcm4a, hex4a⟩)
        ⟨hcm4b, hex4b⟩) ⟨hcm5, hex5⟩) ⟨hcm6, hex6⟩) ⟨hcm7, hex7⟩) ⟨hcm8, hex8⟩) ⟨hcm9, hex9⟩)
      ⟨hcm10, hex10⟩) ⟨hcm11a, hex11a⟩) ⟨hcm11b, hex11b⟩) ⟨hcm11c, hex11c⟩) ⟨hcm12, hex12⟩
  refine ⟨_, s12, u0, u1, u2, u3, u4, u5, u6, u7, a4,
    by simpa only [List.append_nil, List.nil_append, List.cons_append, List.map] using hrun.1,
    hrun.2, hpc12, hnt12, hnp12,
    fr7 hfr12 (fr6 s11fr s10_2), s12_1, s12_10,
    fr7 hfr12 (fr6 s11fr s10_8), fr7 hfr12 (fr6 s11fr s10_9),
    fr7 hfr12 (fr6 s11fr s10_3), fr7 hfr12 (fr6 s11fr s10_4),
    fr7 hfr12 (fr6 s11fr s10_26), fr7 hfr12 (fr6 s11fr s10_27),
    fr7 hfr12 s11_11, s12_12, s12_14, ha4_01, hlt2p, hmod⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
