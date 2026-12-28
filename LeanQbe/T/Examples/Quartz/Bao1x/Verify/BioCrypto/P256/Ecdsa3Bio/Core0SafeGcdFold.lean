/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0SafeGcdStep
import Kraken.RISCV.Regs

/-!
# Core 0 SafeGCD mod-P Fold Pass Composition (`P256.Ecdsa3Bio.Core0SafeGcdFold`)

Composes `sgFoldPass_prelude`, `.Lsg_prop2`, and `.Lsg_add_term` into the full 8-limb signed
Solinas fold pass `sgFoldPass_reach` (`0x586..0x5c0`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem sgFoldPass_calls123 {d : MachineData 32}
    {out w0 w1 w2 w3 w4 w5 w6 w7 c0 negC negCSgn : BitVec 32} {R : Mem 32 → Prop}
    (hal : out.toNat % 4 = 0)
    (ha1 : d.regs.get .x11 = out + 4#32) (ht1 : d.regs.get .x6 = c0)
    (ha5 : d.regs.get .x15 = negC) (htp : d.regs.get .x4 = negCSgn)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes [w0, w1, w2, w3, w4, w5, w6, w7]).At out) ⋆ R) :
    let p1 := sgPropStep w1 c0
    let p2 := sgPropStep w2 p1.2
    let p3 := sgAddTermStep w3 p2.2 negC negCSgn
    let p4 := sgPropStep w4 p3.2
    let p5 := sgPropStep w5 p4.2
    ∃ dm3 rc3,
      (dm3 =⋆ Eq ((words32ToBytes [w0, p1.1, p2.1, p3.1, p4.1, p5.1, w6, w7]).At out) ⋆ R) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x26 →
        rc3.get r = d.regs.get r) ∧
      rc3.get .x11 = out + 24#32 ∧ rc3.get .x6 = p5.2 ∧
      C0Reach ⟨d, Int64.ofNat 0x5a4⟩ ⟨{ d with regs := rc3, dmem := dm3 }, Int64.ofNat 0x5b0⟩
        ([.fetch 0x5a4#32 4, .jump] ++ sgProp2Leak (out + 4#32) 0x5a8#32 ++
         [.fetch 0x5a8#32 4, .jump] ++ sgAddTermLeak (out + 12#32) 0x5ac#32 ++
         [.fetch 0x5ac#32 4, .jump] ++ sgProp2Leak (out + 16#32) 0x5b0#32) := by
  obtain ⟨p1, hp1⟩ : ∃ p, sgPropStep w1 c0 = p := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, sgPropStep w2 p1.2 = p := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p, sgAddTermStep w3 p2.2 negC negCSgn = p := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p, sgPropStep w4 p3.2 = p := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p, sgPropStep w5 p4.2 = p := ⟨_, rfl⟩
  have sj1 := C0Reach.step_jal (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 34) (pc := 0x5a4)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm1, rc1, hmc1, hrc1_eq, hrc1_a1, hrc1_t1, sc1⟩ := sgProp2_reach
    (d := { d with regs := d.regs.set .x26 0x5a8#32 }) (k := 1) (retPc := 0x5a8#32)
    (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) (c := c0) (R := R)
    (by simp) rfl hal (by decide) (by simp [ha1]) (by simp [ht1]) (by simp) hmem
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmc1 hrc1_t1
  rw [hp1] at hmc1 hrc1_t1
  rw [hp2] at hmc1 hrc1_t1
  have hmc1' : dm1 =⋆ Eq ((words32ToBytes [w0, p1.1, p2.1, w3, w4, w5, w6, w7]).At out) ⋆ R :=
    hmc1
  have sj2 := C0Reach.step_jal (d := { d with regs := rc1, dmem := dm1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 35) (pc := 0x5a8)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm2, rc2, hmc2, hrc2_eq, hrc2_a1, hrc2_t1, sc2⟩ := sgAddTerm_reach
    (d := { d with regs := rc1.set .x26 0x5ac#32, dmem := dm1 }) (k := 3) (retPc := 0x5ac#32)
    (ws := [w0, p1.1, p2.1, w3, w4, w5, w6, w7]) (c := p2.2) (term := negC) (termSgn := negCSgn)
    (R := R) (by simp) rfl hal (by decide) (by simp [hrc1_a1]) (by simp [hrc1_t1])
    (by simp [hrc1_eq .x15 (by decide) (by decide) (by decide) (by decide) (by decide), ha5])
    (by simp [hrc1_eq .x4 (by decide) (by decide) (by decide) (by decide) (by decide), htp])
    (by simp) hmc1'
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmc2 hrc2_t1
  rw [hp3] at hmc2 hrc2_t1
  have hmc2' : dm2 =⋆ Eq ((words32ToBytes [w0, p1.1, p2.1, p3.1, w4, w5, w6, w7]).At out) ⋆ R :=
    hmc2
  have sj3 := C0Reach.step_jal (d := { d with regs := rc2, dmem := dm2 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 36) (pc := 0x5ac)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm3, rc3, hmc3, hrc3_eq, hrc3_a1, hrc3_t1, sc3⟩ := sgProp2_reach
    (d := { d with regs := rc2.set .x26 0x5b0#32, dmem := dm2 }) (k := 4) (retPc := 0x5b0#32)
    (ws := [w0, p1.1, p2.1, p3.1, w4, w5, w6, w7]) (c := p3.2) (R := R)
    (by simp) rfl hal (by decide) (by simp [hrc2_a1]) (by simp [hrc2_t1]) (by simp) hmc2'
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmc3 hrc3_t1
  rw [hp4] at hmc3 hrc3_t1
  rw [hp5] at hmc3 hrc3_t1
  have hrc3_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x26 →
      rc3.get r = d.regs.get r := fun r h6 h7 h11 h13 h14 h26 => by
    rw [hrc3_eq r h6 h7 h11 h13 h14, RegFile.get_set_of_ne _ h26.symm,
      hrc2_eq r h6 h7 h11 h13 h14, RegFile.get_set_of_ne _ h26.symm,
      hrc1_eq r h6 h7 h11 h13 h14, RegFile.get_set_of_ne _ h26.symm]
  dsimp only
  rw [hp1, hp2, hp3, hp4, hp5]
  refine ⟨dm3, rc3, hmc3, hrc3_keep, hrc3_a1, hrc3_t1, ?_⟩
  have h1 := sj1.trans_eq (jal_state_eq _ 0x5a4 4 68 0x5a8#32 0x5e8 (by decide) (by decide))
    (sc1.cast (ret_state_eq _ 0x5a8#32 0x5a8 (by decide)) rfl)
  have h2 := sj2.trans_eq (jal_state_eq _ 0x5a8 4 32 0x5ac#32 0x5c8 (by decide) (by decide))
    (sc2.cast (ret_state_eq _ 0x5ac#32 0x5ac (by decide)) rfl)
  have h3 := sj3.trans_eq (jal_state_eq _ 0x5ac 4 60 0x5b0#32 0x5e8 (by decide) (by decide))
    (sc3.cast (ret_state_eq _ 0x5b0#32 0x5b0 (by decide)) rfl)
  refine (h1.trans (h2.trans h3)).cast rfl ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
    show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
    show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl,
    show (Int64.ofNat 0x5a4).toBitVec.setWidth 32 = 0x5a4#32 from rfl,
    show (Int64.ofNat 0x5a8).toBitVec.setWidth 32 = 0x5a8#32 from rfl,
    show (Int64.ofNat 0x5ac).toBitVec.setWidth 32 = 0x5ac#32 from rfl]

private theorem sgFoldPass_tail_bne_hal :
    ((Int64.ofNat 0x5c0 + -58).toBitVec.setWidth 32).toNat % 2 = 0 := by decide

theorem c0_int64_neg1_setWidth32 :
    ((-1 : Int64).toBitVec.setWidth 32) = 4294967295#32 := by decide

private theorem sgFoldPass_tail_alu {d : MachineData 32} {c7 : BitVec 32} {rem : Nat}
    (hrem : rem = 1 ∨ rem = 2)
    (ht1 : d.regs.get .x6 = c7) (hx27 : d.regs.get .x27 = BitVec.ofNat 32 rem) :
    ∃ rT2,
      (∀ r, r ≠ .x5 → r ≠ .x27 → rT2.get r = d.regs.get r) ∧
      rT2.get .x5 = c7 ∧ rT2.get .x27 = BitVec.ofNat 32 (rem - 1) ∧
      C0Reach ⟨d, Int64.ofNat 0x5bc⟩ ⟨{ d with regs := rT2 }, Int64.ofNat 0x5c0⟩
        [.fetch 0x5bc#32 2, .fetch 0x5be#32 2] := by
  have hsub1 : BitVec.ofNat 32 rem + 4294967295#32 = BitVec.ofNat 32 (rem - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl, BitVec.toNat_ofNat]
    rcases hrem with rfl | rfl <;> omega
  obtain ⟨rT1, hrT1⟩ : ∃ r, d.regs.set .x5 c7 = r := ⟨_, rfl⟩
  have hfd1 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat 0x5bc) =
      some (2, ⟨.ADD .x5 .x0 .x6⟩) :=
    c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 41) (pc := 0x5bc)
      (by decide) (by decide) (by decide)
  have s1 := C0Reach.step_alu (d := d) (regs' := rT1) hfd1
    (by simp [c0EvalAluOp, ← hrT1, ht1])
  obtain ⟨rT2, hrT2⟩ : ∃ r, rT1.set .x27 (BitVec.ofNat 32 (rem - 1)) = r := ⟨_, rfl⟩
  have hfd2 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat 0x5be) =
      some (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩) :=
    c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 42) (pc := 0x5be)
      (by decide) (by decide) (by decide)
  have s2 := C0Reach.step_alu (d := { d with regs := rT1 }) (regs' := rT2) hfd2
    (by
      have h27 : rT1.get .x27 = BitVec.ofNat 32 rem := by
        rw [← hrT1, RegFile.get_set_of_ne _ (by decide), hx27]
      simp only [c0EvalAluOp, h27, c0_int64_neg1_setWidth32, hsub1, hrT2])
  refine ⟨rT2, fun r h5 h27 => by
      rw [← hrT2, RegFile.get_set_of_ne _ h27.symm, ← hrT1, RegFile.get_set_of_ne _ h5.symm],
    by rw [← hrT2, RegFile.get_set_of_ne _ (by decide), ← hrT1,
      RegFile.get_set_same _ (by decide)],
    by rw [← hrT2, RegFile.get_set_same _ (by decide)], ?_⟩
  refine (s1.trans_eq (c0_nextPc_eq_state (by decide)) s2).cast
    (c0_nextPc_eq_state (by decide)) ?_
  rfl

private theorem sgFoldPass_tail {d : MachineData 32} {c7 : BitVec 32} {rem : Nat}
    (hrem : rem = 1 ∨ rem = 2)
    (ht1 : d.regs.get .x6 = c7) (hx27 : d.regs.get .x27 = BitVec.ofNat 32 rem) :
    ∃ rT2,
      (∀ r, r ≠ .x5 → r ≠ .x27 → rT2.get r = d.regs.get r) ∧
      rT2.get .x5 = c7 ∧ rT2.get .x27 = BitVec.ofNat 32 (rem - 1) ∧
      C0Reach ⟨d, Int64.ofNat 0x5bc⟩
        ⟨{ d with regs := rT2 }, Int64.ofNat (if rem = 2 then 0x586 else 0x5c4)⟩
        [.fetch 0x5bc#32 2, .fetch 0x5be#32 2, .fetch 0x5c0#32 4, .branch (rem == 2)] := by
  obtain ⟨rT2, hrT2_keep, hrT2_5, hrT2_27, sT2⟩ := sgFoldPass_tail_alu hrem ht1 hx27
  have sBne := C0Reach.step_bne (d := { d with regs := rT2 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 43) (pc := 0x5c0)
      (by decide) (by decide) (by decide)) sgFoldPass_tail_bne_hal
  have htaken : (rT2.get .x27 != rT2.get .x0) = (rem == 2) := by
    rw [hrT2_27, RegFile.get_x0]
    rcases hrem with rfl | rfl <;> decide
  have hbrPc : (if (rT2.get .x27 != rT2.get .x0) = true then
        Int64.ofBitVec (((Int64.ofNat 0x5c0 + -58).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec
        (((Int64.ofNat 0x5c0).toBitVec.setWidth 32 + 4#32).zeroExtend 64)) =
      Int64.ofNat (if rem = 2 then 0x586 else 0x5c4) := by
    rw [htaken]
    rcases hrem with rfl | rfl <;> simp
  refine ⟨rT2, hrT2_keep, hrT2_5, hrT2_27, ?_⟩
  refine (sT2.trans (sBne.cast (by rw [hbrPc]) rfl)).cast rfl ?_
  simp only [htaken, List.cons_append, List.nil_append,
    show (Int64.ofNat 0x5c0).toBitVec.setWidth 32 = 0x5c0#32 from rfl]

private theorem sgFoldPass_calls45 {d : MachineData 32}
    {out w0 w1 w2 w3 w4 w5 w6 w7 c5 c cSgn negC negCSgn : BitVec 32} {rem : Nat}
    {R : Mem 32 → Prop} (hal : out.toNat % 4 = 0) (hrem : rem = 1 ∨ rem = 2)
    (ha1 : d.regs.get .x11 = out + 24#32) (ht1 : d.regs.get .x6 = c5)
    (ht0 : d.regs.get .x5 = c) (hgp : d.regs.get .x3 = cSgn)
    (ha5 : d.regs.get .x15 = negC) (htp : d.regs.get .x4 = negCSgn)
    (hx27 : d.regs.get .x27 = BitVec.ofNat 32 rem)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes [w0, w1, w2, w3, w4, w5, w6, w7]).At out) ⋆ R) :
    let p6 := sgAddTermStep w6 c5 negC negCSgn
    let p7 := sgAddTermStep w7 p6.2 c cSgn
    ∃ dm5 rT2,
      (dm5 =⋆ Eq ((words32ToBytes [w0, w1, w2, w3, w4, w5, p6.1, p7.1]).At out) ⋆ R) ∧
      (∀ r, r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → r ≠ .x26 → r ≠ .x27 → rT2.get r = d.regs.get r) ∧
      rT2.get .x5 = p7.2 ∧ rT2.get .x27 = BitVec.ofNat 32 (rem - 1) ∧
      C0Reach ⟨d, Int64.ofNat 0x5b0⟩
        ⟨{ d with regs := rT2, dmem := dm5 }, Int64.ofNat (if rem = 2 then 0x586 else 0x5c4)⟩
        ([.fetch 0x5b0#32 4, .jump] ++ sgAddTermLeak (out + 24#32) 0x5b4#32 ++
         [.fetch 0x5b4#32 2, .fetch 0x5b6#32 2, .fetch 0x5b8#32 4, .jump] ++
         sgAddTermLeak (out + 28#32) 0x5bc#32 ++
         [.fetch 0x5bc#32 2, .fetch 0x5be#32 2, .fetch 0x5c0#32 4, .branch (rem == 2)]) := by
  obtain ⟨p6, hp6⟩ : ∃ p, sgAddTermStep w6 c5 negC negCSgn = p := ⟨_, rfl⟩
  obtain ⟨p7, hp7⟩ : ∃ p, sgAddTermStep w7 p6.2 c cSgn = p := ⟨_, rfl⟩
  have sj4 := C0Reach.step_jal (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 37) (pc := 0x5b0)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm4, rc4, hmc4, hrc4_eq, hrc4_a1, hrc4_t1, sc4⟩ := sgAddTerm_reach
    (d := { d with regs := d.regs.set .x26 0x5b4#32 }) (k := 6) (retPc := 0x5b4#32)
    (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) (c := c5) (term := negC) (termSgn := negCSgn)
    (R := R) (by simp) rfl hal (by decide) (by simp [ha1]) (by simp [ht1])
    (by simp [ha5]) (by simp [htp]) (by simp) hmem
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmc4 hrc4_t1
  rw [hp6] at hmc4 hrc4_t1
  have hmc4' : dm4 =⋆ Eq ((words32ToBytes [w0, w1, w2, w3, w4, w5, p6.1, w7]).At out) ⋆ R := hmc4
  obtain ⟨rT1, hrT1⟩ : ∃ r, (rc4.set .x15 c).set .x4 cSgn = r := ⟨_, rfl⟩
  have sT1 := C0Reach.step_aluList (d := { d with regs := rc4, dmem := dm4 }) (i := 0x5b4 / 2)
    (regs' := rT1) (ops := [(2, .ADD .x15 .x0 .x5), (2, .ADD .x4 .x0 .x3)])
    (by rw [c0TextHws_length]; decide) sgFoldTail1_ok
    (by
      have h5 : rc4.get .x5 = c := by
        rw [hrc4_eq .x5 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [ht0]
      have h3 : rc4.get .x3 = cSgn := by
        rw [hrc4_eq .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [hgp]
      simp [c0EvalAluList, c0EvalAluOp, ← hrT1, h5, h3])
  have sj5 := C0Reach.step_jal (d := { d with regs := rT1, dmem := dm4 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 40) (pc := 0x5b8)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm5, rc5, hmc5, hrc5_eq, _, hrc5_t1, sc5⟩ := sgAddTerm_reach
    (d := { d with regs := rT1.set .x26 0x5bc#32, dmem := dm4 }) (k := 7) (retPc := 0x5bc#32)
    (ws := [w0, w1, w2, w3, w4, w5, p6.1, w7]) (c := p6.2) (term := c) (termSgn := cSgn)
    (R := R) (by simp) rfl hal (by decide)
    (by rw [RegFile.get_set_of_ne _ (by decide), ← hrT1]; simp [hrc4_a1])
    (by rw [RegFile.get_set_of_ne _ (by decide), ← hrT1]; simp [hrc4_t1])
    (by rw [RegFile.get_set_of_ne _ (by decide), ← hrT1]; simp)
    (by rw [RegFile.get_set_of_ne _ (by decide), ← hrT1]; simp) (by simp) hmc4'
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmc5 hrc5_t1
  rw [hp7] at hmc5 hrc5_t1
  have hrc5_keep : ∀ r, r ≠ .x4 → r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 →
      r ≠ .x15 → r ≠ .x26 → rc5.get r = d.regs.get r := fun r h4 h6 h7 h11 h13 h14 h15 h26 => by
    rw [hrc5_eq r h6 h7 h11 h13 h14, RegFile.get_set_of_ne _ h26.symm, ← hrT1,
      RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ h15.symm,
      hrc4_eq r h6 h7 h11 h13 h14, RegFile.get_set_of_ne _ h26.symm]
  obtain ⟨rT2, hrT2_keep, hrT2_5, hrT2_27, sTail⟩ := sgFoldPass_tail
    (d := { d with regs := rc5, dmem := dm5 }) (c7 := p7.2) hrem hrc5_t1
    (by rw [hrc5_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hx27])
  dsimp only
  rw [hp6, hp7]
  refine ⟨dm5, rT2, hmc5,
    fun r h4 h5 h6 h7 h11 h13 h14 h15 h26 h27 => by
      rw [hrT2_keep r h5 h27, hrc5_keep r h4 h6 h7 h11 h13 h14 h15 h26],
    hrT2_5, hrT2_27, ?_⟩
  have hpT1 : c0AluListEndPc (Int64.ofNat (2 * (0x5b4 / 2)))
      [(2, .ADD .x15 .x0 .x5), (2, .ADD .x4 .x0 .x3)] = Int64.ofNat 0x5b8 := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLT1 : c0AluListLeak (Int64.ofNat (2 * (0x5b4 / 2)))
      [(2, .ADD .x15 .x0 .x5), (2, .ADD .x4 .x0 .x3)] =
      [.fetch 0x5b4#32 2, .fetch 0x5b6#32 2] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have h4 := sj4.trans_eq (jal_state_eq _ 0x5b0 4 24 0x5b4#32 0x5c8 (by decide) (by decide))
    (sc4.cast (ret_state_eq _ 0x5b4#32 0x5b4 (by decide)) rfl)
  have h5 := sT1.trans_eq (by rw [hpT1])
    (sj5.trans_eq (jal_state_eq _ 0x5b8 4 16 0x5bc#32 0x5c8 (by decide) (by decide))
    (sc5.cast (ret_state_eq _ 0x5bc#32 0x5bc (by decide)) rfl))
  refine (h4.trans (h5.trans sTail)).cast rfl ?_
  rw [hLT1]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl,
    show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
    show (Int64.ofNat 0x5b0).toBitVec.setWidth 32 = 0x5b0#32 from rfl,
    show (Int64.ofNat 0x5b8).toBitVec.setWidth 32 = 0x5b8#32 from rfl]

/-- **Verified Signed Solinas Fold Pass (`0x586..0x5c0`):** composes prelude + 5 helper calls +
decrement/branch into exact `sgFoldPassLimbs` + `sgFoldPassLeak`. -/
theorem sgFoldPass_reach {d : MachineData 32} {out c : BitVec 32}
    {ws : List (BitVec 32)} {rem : Nat} {R : Mem 32 → Prop}
    (hws : ws.length = 8) (hal : out.toNat % 4 = 0) (hrem : rem = 1 ∨ rem = 2)
    (ha0 : d.regs.get .x10 = out) (ht0 : d.regs.get .x5 = c)
    (hx27 : d.regs.get .x27 = BitVec.ofNat 32 rem)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At out) ⋆ R) :
    let res := sgFoldPassLimbs ws c
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes res.1).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x5 = res.2 ∧ r'.get .x27 = BitVec.ofNat 32 (rem - 1) ∧
      r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x8 = d.regs.get .x8 ∧ r'.get .x9 = d.regs.get .x9 ∧
      C0Reach ⟨d, Int64.ofNat 0x586⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat (if rem = 2 then 0x586 else 0x5c4)⟩
        (sgFoldPassLeak out (rem == 2)) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3,
    _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hws
  let negC := 0#32 - c
  let negCSgn := negC.sshiftRight 31
  let cSgn := c.sshiftRight 31
  obtain ⟨p0, hp0⟩ : ∃ p, sgPropStep w0 c = p := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, sgPropStep w1 p0.2 = p := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, sgPropStep w2 p1.2 = p := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p, sgAddTermStep w3 p2.2 negC negCSgn = p := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p, sgPropStep w4 p3.2 = p := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p, sgPropStep w5 p4.2 = p := ⟨_, rfl⟩
  obtain ⟨p6, hp6⟩ : ∃ p, sgAddTermStep w6 p5.2 negC negCSgn = p := ⟨_, rfl⟩
  obtain ⟨p7, hp7⟩ : ∃ p, sgAddTermStep w7 p6.2 c cSgn = p := ⟨_, rfl⟩
  have hres_eq : sgFoldPassLimbs [w0, w1, w2, w3, w4, w5, w6, w7] c =
      ([p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1], p7.2) := by
    unfold sgFoldPassLimbs
    dsimp only
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  obtain ⟨rP, hm0, hrP_keep, hrP_3, hrP_15, hrP_4, hrP_6, hrP_11, sPre⟩ :=
    sgFoldPass_prelude hal ha0 ht0 hmem
  let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 p0.1.toInt
  rw [hp0] at hm0 hrP_6 sPre
  obtain ⟨dm3, rc3, hm3, hrc3_keep, hrc3_11, hrc3_6, s123⟩ := sgFoldPass_calls123
    (d := { d with regs := rP, dmem := dm0 }) (c0 := p0.2) (negC := negC) (negCSgn := negCSgn)
    hal hrP_11 hrP_6 hrP_15 hrP_4 hm0
  rw [hp1, hp2, hp3, hp4, hp5] at hm3 hrc3_6
  obtain ⟨dm5, rT2, hm5, hrT2_keep, hrT2_5, hrT2_27, s45⟩ := sgFoldPass_calls45
    (d := { d with regs := rc3, dmem := dm3 }) (c5 := p5.2) (c := c) (cSgn := cSgn)
    (negC := negC) (negCSgn := negCSgn) (rem := rem) hal hrem hrc3_11 hrc3_6
    (by rw [hrc3_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrP_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht0])
    (by rw [hrc3_keep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrP_3])
    (by rw [hrc3_keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrP_15])
    (by rw [hrc3_keep .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrP_4])
    (by rw [hrc3_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrP_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hx27])
    hm3
  rw [hp6, hp7] at hm5 hrT2_5
  have hkeep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x11 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 → r ≠ .x27 → rT2.get r = d.regs.get r :=
    fun r h3 h4 h5 h6 h7 h11 h13 h14 h15 h26 h27 => by
      rw [hrT2_keep r h4 h5 h6 h7 h11 h13 h14 h15 h26 h27,
        hrc3_keep r h6 h7 h11 h13 h14 h26, hrP_keep r h3 h4 h6 h11 h13 h14 h15]
  refine ⟨dm5, rT2, by rw [hres_eq]; exact hm5,
    by rw [hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), ha0],
    by rw [hres_eq]; exact hrT2_5, hrT2_27,
    by rw [hkeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hkeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hkeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hkeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)], ?_⟩
  refine (sPre.trans (s123.trans s45)).cast rfl ?_
  simp only [sgFoldPassLeak, List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
