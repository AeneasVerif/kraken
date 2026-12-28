/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0SafeGcdFold
import Kraken.RISCV.Regs

/-!
# Core 0 SafeGCD mod-P MAC Loop & Wrapper (`P256.Ecdsa3Bio.Core0SafeGcdLoop`)

Machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`) + algebraic specs for `p256_3core_c0`:
- `sg_update_de_p` (`0x540..0x5c4`): 8-limb signed MAC + 2-pass signed Solinas fold
  → `P256SafeGcdMath.sgUpdateDe2Fold p256Delta` (`sgUpdateDeP_reach`)
- `c0_sg_step` (`0x7cc..0x7de`): stack ping-pong wrapper into `sg_update_de_p` (`c0SgStep_reach`)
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

/-! ## 1. `sg_update_de_p` MAC Loop Spec & Instruction Certificates -/

/-- Exact `CtProfile.bao1x` leakage of one `sg_update_de_p` MAC iteration (`0x548..0x580`). -/
noncomputable def sgMacIterLeak (out dPtr ePtr : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := BitVec.ofNat 32 (4 * i)
  [ .fetch 0x548#32 2, .load (dPtr + off) .W32
  , .fetch 0x54a#32 2, .load (ePtr + off) .W32
  , .fetch 0x54c#32 4, .fetch 0x550#32 4, .fetch 0x554#32 4, .fetch 0x558#32 4
  , .fetch 0x55c#32 2, .fetch 0x55e#32 2, .fetch 0x560#32 4, .fetch 0x564#32 2
  , .fetch 0x566#32 2, .fetch 0x568#32 4, .fetch 0x56c#32 4, .fetch 0x570#32 2
  , .fetch 0x572#32 2, .fetch 0x574#32 2, .fetch 0x576#32 2
  , .fetch 0x578#32 4, .store (out + off) .W32
  , .fetch 0x57c#32 2, .fetch 0x57e#32 2, .fetch 0x580#32 4, .branch (i < 7) ]

/-- Exact `CtProfile.bao1x` leakage trace of `sg_update_de_p` (`0x540..0x5c4`). -/
noncomputable def sgUpdateDePLeak (out dPtr ePtr retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x540#32 2, .fetch 0x542#32 2, .fetch 0x544#32 4] ++
  (List.range 8).flatMap (sgMacIterLeak out dPtr ePtr) ++
  [.fetch 0x584#32 2] ++
  sgFoldPassLeak out true ++
  sgFoldPassLeak out false ++
  [.fetch 0x5c4#32 2, .jalr retPc]

private theorem sgMacRet_ok :
    checkPureBlockHws (c0TextHws.drop (0x5c4 / 2))
      [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 44 1 (0x5c4 / 2) (by decide) (by decide)

private theorem sgMacPrologue_ok :
    checkPureBlockHws (c0TextHws.drop (0x540 / 2))
      ([(2, .ADDI .x5 .x0 (.int64 0)), (2, .ADDI .x6 .x0 (.int64 8)),
        (4, .ADDI .x7 .x10 (.int64 0))].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 0 3 (0x540 / 2) (by decide) (by decide)

private theorem sgMacAlu1_ok :
    checkPureBlockHws (c0TextHws.drop (0x54c / 2))
      ([(4, .MUL .x15 .x8 .x13), (4, .MULHSU .x3 .x8 .x13),
        (4, .MUL .x13 .x9 .x14), (4, .MULHSU .x4 .x9 .x14)].map fun p =>
        (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 5 4 (0x54c / 2) (by decide) (by decide)

private theorem sgMacAlu2a_ok :
    checkPureBlockHws (c0TextHws.drop (0x55c / 2))
      ([(2, .ADD .x15 .x15 .x13), (2, .ADDI .x11 .x11 (.int64 4)),
        (4, .SLTU .x13 .x15 .x13)].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 9 3 (0x55c / 2) (by decide) (by decide)

private theorem sgMacAlu2b_ok :
    checkPureBlockHws (c0TextHws.drop (0x564 / 2))
      ([(2, .ADD .x15 .x15 .x5), (2, .ADDI .x12 .x12 (.int64 4)),
        (4, .SLTU .x14 .x15 .x5)].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 12 3 (0x564 / 2) (by decide) (by decide)

private theorem sgMacAlu3_ok :
    checkPureBlockHws (c0TextHws.drop (0x56c / 2))
      ([(4, .SRAI .x5 .x5 31), (2, .ADD .x3 .x3 .x4), (2, .ADD .x5 .x5 .x3),
        (2, .ADD .x5 .x5 .x13), (2, .ADD .x5 .x5 .x14)].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 15 5 (0x56c / 2) (by decide) (by decide)

private theorem c0SgStepAlu1_ok :
    checkPureBlockHws (c0TextHws.drop (0x7cc / 2))
      ([(2, .ADDI .x10 .x2 (.int64 32)), (4, .ADD .x11 .x10 .x15),
        (4, .ADDI .x12 .x11 (.int64 32))].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.2 0 3 (0x7cc / 2) (by decide) (by decide)

private theorem c0SgStepAlu2_ok :
    checkPureBlockHws (c0TextHws.drop (0x7d6 / 2))
      ([(2, .ADD .x10 .x10 .x14), (2, .SLLI .x13 .x13 5),
        (2, .ADD .x10 .x10 .x13)].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.2 3 3 (0x7d6 / 2) (by decide) (by decide)

private theorem c0SgStepJal_ok :
    checkPureBlockHws (c0TextHws.drop (0x7dc / 2))
      [(2, ⟨.JAL .x0 (.int64 (-668))⟩)] = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.2 6 1 (0x7dc / 2) (by decide) (by decide)

/-! ## 2. MAC Iteration & 8-Limb Loop `C0Reach` Proofs -/

private theorem sgMac_alu_body {d : MachineData 32} {dPtr ePtr u v di ei c : BitVec 32} {i : Nat}
    (ha1 : d.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * i))
    (ha2 : d.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * i))
    (ht0 : d.regs.get .x5 = c) (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v)
    (ha3 : d.regs.get .x13 = di) (ha4 : d.regs.get .x14 = ei)
    (hadd4 : ∀ base : BitVec 32,
      base + BitVec.ofNat 32 (4 * i) + 4#32 = base + BitVec.ofNat 32 (4 * (i + 1))) :
    let p := sgMacStepLimb u v di ei c
    ∃ r4,
      (∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → r4.get r = d.regs.get r) ∧
      r4.get .x15 = p.1 ∧ r4.get .x5 = p.2 ∧
      r4.get .x11 = dPtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r4.get .x12 = ePtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      C0Reach ⟨d, Int64.ofNat 0x54c⟩ ⟨{ d with regs := r4 }, Int64.ofNat 0x578⟩
        [ .fetch 0x54c#32 4, .fetch 0x550#32 4, .fetch 0x554#32 4, .fetch 0x558#32 4
        , .fetch 0x55c#32 2, .fetch 0x55e#32 2, .fetch 0x560#32 4, .fetch 0x564#32 2
        , .fetch 0x566#32 2, .fetch 0x568#32 4, .fetch 0x56c#32 4, .fetch 0x570#32 2
        , .fetch 0x572#32 2, .fetch 0x574#32 2, .fetch 0x576#32 2 ] := by
  let lo1 := u * di
  let hi1 := rvMulhsu u di
  let lo2 := v * ei
  let hi2 := rvMulhsu v ei
  let s1 := lo1 + lo2
  let k1 : BitVec 32 := if s1.ult lo2 then 1#32 else 0#32
  let s2 := s1 + c
  let k2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
  let c' := c.sshiftRight 31 + (hi1 + hi2) + k1 + k2
  obtain ⟨r2, hr2⟩ :
      ∃ r, (((d.regs.set .x15 lo1).set .x3 hi1).set .x13 lo2).set .x4 hi2 = r := ⟨_, rfl⟩
  have st2 := C0Reach.step_aluList (d := d) (i := 0x54c / 2) (regs' := r2)
    (ops := [(4, .MUL .x15 .x8 .x13), (4, .MULHSU .x3 .x8 .x13),
             (4, .MUL .x13 .x9 .x14), (4, .MULHSU .x4 .x9 .x14)])
    (by rw [c0TextHws_length]; decide) sgMacAlu1_ok
    (by simp [c0EvalAluList, c0EvalAluOp, ← hr2, hs0, hs1, ha3, ha4, lo1, hi1, lo2, hi2])
  have hr2_keep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x13 → r ≠ .x15 →
      r2.get r = d.regs.get r := fun r h3 h4 h13 h15 => by
    rw [← hr2]
    simp [RegFile.get_set_of_ne, h3.symm, h4.symm, h13.symm, h15.symm]
  have hr2_15 : r2.get .x15 = lo1 := by
    rw [← hr2]
    simp
  have hr2_13 : r2.get .x13 = lo2 := by
    rw [← hr2]
    simp
  have hr2_3 : r2.get .x3 = hi1 := by
    rw [← hr2]
    simp
  have hr2_4 : r2.get .x4 = hi2 := by
    rw [← hr2]
    simp
  obtain ⟨r3a, hr3a⟩ :
      ∃ r, ((r2.set .x15 s1).set .x11 (dPtr + BitVec.ofNat 32 (4 * (i + 1)))).set .x13 k1 = r :=
    ⟨_, rfl⟩
  have st3a := C0Reach.step_aluList (d := { d with regs := r2 }) (i := 0x55c / 2) (regs' := r3a)
    (ops := [(2, .ADD .x15 .x15 .x13), (2, .ADDI .x11 .x11 (.int64 4)),
             (4, .SLTU .x13 .x15 .x13)])
    (by rw [c0TextHws_length]; decide) sgMacAlu2a_ok
    (by
      have h11 : r2.get .x11 = dPtr + BitVec.ofNat 32 (4 * i) := by
        rw [hr2_keep .x11 (by decide) (by decide) (by decide) (by decide), ha1]
      simp [c0EvalAluList, c0EvalAluOp, ← hr3a, hr2_15, hr2_13, h11, hadd4, s1, k1])
  have hr3a_keep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x11 → r ≠ .x13 → r ≠ .x15 →
      r3a.get r = d.regs.get r := fun r h3 h4 h11 h13 h15 => by
    rw [← hr3a]
    simp [RegFile.get_set_of_ne, h11.symm, h13.symm, h15.symm, hr2_keep r h3 h4 h13 h15]
  obtain ⟨r3, hr3⟩ :
      ∃ r, ((r3a.set .x15 s2).set .x12 (ePtr + BitVec.ofNat 32 (4 * (i + 1)))).set .x14 k2 = r :=
    ⟨_, rfl⟩
  have st3b := C0Reach.step_aluList (d := { d with regs := r3a }) (i := 0x564 / 2) (regs' := r3)
    (ops := [(2, .ADD .x15 .x15 .x5), (2, .ADDI .x12 .x12 (.int64 4)),
             (4, .SLTU .x14 .x15 .x5)])
    (by rw [c0TextHws_length]; decide) sgMacAlu2b_ok
    (by
      have h15 : r3a.get .x15 = s1 := by
        rw [← hr3a]
        simp
      have h5 : r3a.get .x5 = c := by
        rw [hr3a_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide), ht0]
      have h12 : r3a.get .x12 = ePtr + BitVec.ofNat 32 (4 * i) := by
        rw [hr3a_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide), ha2]
      simp [c0EvalAluList, c0EvalAluOp, ← hr3, h15, h5, h12, hadd4, s2, k2])
  have hr3_keep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r3.get r = d.regs.get r := fun r h3 h4 h11 h12 h13 h14 h15 => by
    rw [← hr3]
    simp [RegFile.get_set_of_ne, h12.symm, h14.symm, h15.symm, hr3a_keep r h3 h4 h11 h13 h15]
  have hr3_3 : r3.get .x3 = hi1 := by
    rw [← hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr3a]
    simp [hr2_3]
  have hr3_4 : r3.get .x4 = hi2 := by
    rw [← hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr3a]
    simp [hr2_4]
  have hr3_13 : r3.get .x13 = k1 := by
    rw [← hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr3a]
    simp
  have hr3_14 : r3.get .x14 = k2 := by
    rw [← hr3]
    simp
  have hr3_15 : r3.get .x15 = s2 := by
    rw [← hr3]
    simp
  have hr3_11 : r3.get .x11 = dPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [← hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr3a]
    simp
  have hr3_12 : r3.get .x12 = ePtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [← hr3]
    simp
  obtain ⟨r4, hr4⟩ : ∃ r,
      ((((r3.set .x5 (c.sshiftRight 31)).set .x3 (hi1 + hi2)).set
        .x5 (c.sshiftRight 31 + (hi1 + hi2))).set .x5 (c.sshiftRight 31 + (hi1 + hi2) + k1)).set
        .x5 c' = r := ⟨_, rfl⟩
  have st4 := C0Reach.step_aluList (d := { d with regs := r3 }) (i := 0x56c / 2) (regs' := r4)
    (ops := [(4, .SRAI .x5 .x5 31), (2, .ADD .x3 .x3 .x4), (2, .ADD .x5 .x5 .x3),
             (2, .ADD .x5 .x5 .x13), (2, .ADD .x5 .x5 .x14)])
    (by rw [c0TextHws_length]; decide) sgMacAlu3_ok
    (by
      have h5 : r3.get .x5 = c := by
        rw [hr3_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), ht0]
      simp [c0EvalAluList, c0EvalAluOp, ← hr4, hr3_3, hr3_4, hr3_13, hr3_14, h5, c'])
  have hp2 : c0AluListEndPc (Int64.ofNat (2 * (0x54c / 2)))
      [(4, .MUL .x15 .x8 .x13), (4, .MULHSU .x3 .x8 .x13),
       (4, .MUL .x13 .x9 .x14), (4, .MULHSU .x4 .x9 .x14)] = Int64.ofNat (2 * (0x55c / 2)) := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hp3a : c0AluListEndPc (Int64.ofNat (2 * (0x55c / 2)))
      [(2, .ADD .x15 .x15 .x13), (2, .ADDI .x11 .x11 (.int64 4)),
       (4, .SLTU .x13 .x15 .x13)] = Int64.ofNat (2 * (0x564 / 2)) := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hp3b : c0AluListEndPc (Int64.ofNat (2 * (0x564 / 2)))
      [(2, .ADD .x15 .x15 .x5), (2, .ADDI .x12 .x12 (.int64 4)),
       (4, .SLTU .x14 .x15 .x5)] = Int64.ofNat (2 * (0x56c / 2)) := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hp4 : c0AluListEndPc (Int64.ofNat (2 * (0x56c / 2)))
      [(4, .SRAI .x5 .x5 31), (2, .ADD .x3 .x3 .x4), (2, .ADD .x5 .x5 .x3),
       (2, .ADD .x5 .x5 .x13), (2, .ADD .x5 .x5 .x14)] = Int64.ofNat 0x578 := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL2 : c0AluListLeak (Int64.ofNat (2 * (0x54c / 2)))
      [(4, .MUL .x15 .x8 .x13), (4, .MULHSU .x3 .x8 .x13),
       (4, .MUL .x13 .x9 .x14), (4, .MULHSU .x4 .x9 .x14)] =
      [.fetch 0x54c#32 4, .fetch 0x550#32 4, .fetch 0x554#32 4, .fetch 0x558#32 4] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL3a : c0AluListLeak (Int64.ofNat (2 * (0x55c / 2)))
      [(2, .ADD .x15 .x15 .x13), (2, .ADDI .x11 .x11 (.int64 4)),
       (4, .SLTU .x13 .x15 .x13)] =
      [.fetch 0x55c#32 2, .fetch 0x55e#32 2, .fetch 0x560#32 4] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL3b : c0AluListLeak (Int64.ofNat (2 * (0x564 / 2)))
      [(2, .ADD .x15 .x15 .x5), (2, .ADDI .x12 .x12 (.int64 4)),
       (4, .SLTU .x14 .x15 .x5)] =
      [.fetch 0x564#32 2, .fetch 0x566#32 2, .fetch 0x568#32 4] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL4 : c0AluListLeak (Int64.ofNat (2 * (0x56c / 2)))
      [(4, .SRAI .x5 .x5 31), (2, .ADD .x3 .x3 .x4), (2, .ADD .x5 .x5 .x3),
       (2, .ADD .x5 .x5 .x13), (2, .ADD .x5 .x5 .x14)] =
      [.fetch 0x56c#32 4, .fetch 0x570#32 2, .fetch 0x572#32 2, .fetch 0x574#32 2,
       .fetch 0x576#32 2] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  refine ⟨r4, fun r h3 h4 h5 h11 h12 h13 h14 h15 => by
      rw [← hr4]
      simp [RegFile.get_set_of_ne, h3.symm, h5.symm, hr3_keep r h3 h4 h11 h12 h13 h14 h15],
    by rw [← hr4]; simp [hr3_15]; rfl, by rw [← hr4]; simp; rfl,
    by rw [← hr4]; simp [hr3_11], by rw [← hr4]; simp [hr3_12], ?_⟩
  have hall := st2.trans_eq (by rw [hp2]) (st3a.trans_eq (by rw [hp3a])
    (st3b.trans_eq (by rw [hp3b]) st4))
  refine hall.cast (by rw [hp4]) ?_
  rw [hL2, hL3a, hL3b, hL4]
  rfl

private theorem sgMac_iter_step {d : MachineData 32} {out dPtr ePtr u v c : BitVec 32}
    {ds es cur : List (BitVec 32)} {R : Mem 32 → Prop} {i : Nat}
    (hi : i < 8) (hds : ds.length = 8) (hes : es.length = 8) (hcur : cur.length = 8)
    (halO : out.toNat % 4 = 0) (halD : dPtr.toNat % 4 = 0) (halE : ePtr.toNat % 4 = 0)
    (ht2 : d.regs.get .x7 = out + BitVec.ofNat 32 (4 * i))
    (ha1 : d.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * i))
    (ha2 : d.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * i))
    (ht1 : d.regs.get .x6 = BitVec.ofNat 32 (8 - i))
    (ht0 : d.regs.get .x5 = c) (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes cur).At out) ⋆ R)
    (hD : HasWord32 d.dmem (dPtr + BitVec.ofNat 32 (4 * i)) (ds[i]'(by omega)))
    (hE : HasWord32 d.dmem (ePtr + BitVec.ofNat 32 (4 * i)) (es[i]'(by omega))) :
    let p := sgMacStepLimb u v (ds[i]'(by omega)) (es[i]'(by omega)) c
    let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 p.1.toInt
    ∃ r',
      (dm' =⋆ Eq ((words32ToBytes (cur.set i p.1)).At out) ⋆ R) ∧
      r'.get .x7 = out + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x11 = dPtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x12 = ePtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x6 = BitVec.ofNat 32 (8 - (i + 1)) ∧ r'.get .x5 = p.2 ∧
      r'.get .x10 = d.regs.get .x10 ∧ r'.get .x1 = d.regs.get .x1 ∧
      r'.get .x2 = d.regs.get .x2 ∧ r'.get .x8 = u ∧ r'.get .x9 = v ∧
      C0Reach ⟨d, Int64.ofNat 0x548⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat (if i < 7 then 0x548 else 0x584)⟩
        (sgMacIterLeak out dPtr ePtr i) := by
  let di := ds[i]'(by omega)
  let ei := es[i]'(by omega)
  obtain ⟨p, hp⟩ : ∃ x, sgMacStepLimb u v di ei c = x := ⟨_, rfl⟩
  have halDi : (dPtr + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have halEi : (ePtr + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hadd4 : ∀ base : BitVec 32,
      base + BitVec.ofNat 32 (4 * i) + 4#32 = base + BitVec.ofNat 32 (4 * (i + 1)) := fun base => by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4#32 : BitVec 32).toNat = 4 from rfl,
      BitVec.toNat_ofNat]
    omega
  have hsub1 : BitVec.ofNat 32 (8 - i) + 4294967295#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl, BitVec.toNat_ofNat]
    omega
  have st0 := C0Reach.step_lw (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 3) (pc := 0x548)
      (by decide) (by decide) (by decide)) (by simp [ha1]) hD halDi
  obtain ⟨r0, hr0⟩ : ∃ r, d.regs.set .x13 di = r := ⟨_, rfl⟩
  have st1 := C0Reach.step_lw (d := { d with regs := r0 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 4) (pc := 0x54a)
      (by decide) (by decide) (by decide)) (by rw [← hr0]; simp [ha2]) hE halEi
  obtain ⟨r1, hr1⟩ : ∃ r, r0.set .x14 ei = r := ⟨_, rfl⟩
  have hr1_keep : ∀ r, r ≠ .x13 → r ≠ .x14 → r1.get r = d.regs.get r := fun r h13 h14 => by
    rw [← hr1, ← hr0]
    simp [RegFile.get_set_of_ne, h13.symm, h14.symm]
  obtain ⟨r4, hr4_keep, hr4_15, hr4_5, hr4_11, hr4_12, stAlu⟩ := sgMac_alu_body
    (d := { d with regs := r1 }) (dPtr := dPtr) (ePtr := ePtr) (u := u) (v := v)
    (di := di) (ei := ei) (c := c) (i := i)
    (by rw [hr1_keep .x11 (by decide) (by decide), ha1])
    (by rw [hr1_keep .x12 (by decide) (by decide), ha2])
    (by rw [hr1_keep .x5 (by decide) (by decide), ht0])
    (by rw [hr1_keep .x8 (by decide) (by decide), hs0])
    (by rw [hr1_keep .x9 (by decide) (by decide), hs1])
    (by rw [← hr1, ← hr0]; simp) (by rw [← hr1]; simp) hadd4
  rw [hp] at hr4_15 hr4_5
  have hr4_keep0 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
      r ≠ .x15 → r4.get r = d.regs.get r := fun r h3 h4 h5 h11 h12 h13 h14 h15 => by
    rw [hr4_keep r h3 h4 h5 h11 h12 h13 h14 h15, hr1_keep r h13 h14]
  have ⟨hm', st5⟩ := C0Reach.step_sw_words (d := { d with regs := r4 }) (ws := cur) (R := R)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 20) (pc := 0x578)
      (by decide) (by decide) (by decide)) hmem (k := i) (by omega) (by omega) halO
    (by
      rw [hr4_keep0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), ht2]
      simp)
  let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 p.1.toInt
  obtain ⟨r5a, hr5a⟩ : ∃ r, r4.set .x7 (out + BitVec.ofNat 32 (4 * (i + 1))) = r := ⟨_, rfl⟩
  have hfd6a : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat 0x57c) =
      some (2, ⟨.ADDI .x7 .x7 (.int64 4)⟩) :=
    c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 21) (pc := 0x57c)
      (by decide) (by decide) (by decide)
  have st6a := C0Reach.step_alu (d := { d with regs := r4, dmem := dm' }) (regs' := r5a) hfd6a
    (by
      have h7 : r4.get .x7 = out + BitVec.ofNat 32 (4 * i) := by
        rw [hr4_keep0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), ht2]
      simp [c0EvalAluOp, ← hr5a, h7, hadd4])
  obtain ⟨r5, hr5⟩ : ∃ r, r5a.set .x6 (BitVec.ofNat 32 (8 - (i + 1))) = r := ⟨_, rfl⟩
  have hfd6b : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat 0x57e) =
      some (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩) :=
    c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 22) (pc := 0x57e)
      (by decide) (by decide) (by decide)
  have st6b := C0Reach.step_alu (d := { d with regs := r5a, dmem := dm' }) (regs' := r5) hfd6b
    (by
      have h6 : r5a.get .x6 = BitVec.ofNat 32 (8 - i) := by
        rw [← hr5a, RegFile.get_set_of_ne _ (by decide),
          hr4_keep0 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), ht1]
      simp only [c0EvalAluOp, h6, c0_int64_neg1_setWidth32, hsub1, hr5])
  have st7 := C0Reach.step_bne (d := { d with regs := r5, dmem := dm' })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 23) (pc := 0x580)
      (by decide) (by decide) (by decide)) (by decide)
  have hr5_6 : r5.get .x6 = BitVec.ofNat 32 (8 - (i + 1)) := by
    rw [← hr5]
    simp
  have hr5_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r5.get r = r4.get r := fun r h6 h7 => by
    rw [← hr5, RegFile.get_set_of_ne _ h6.symm, ← hr5a, RegFile.get_set_of_ne _ h7.symm]
  have htaken : (r5.get .x6 != r5.get .x0) = decide (i < 7) := by
    rw [hr5_6, RegFile.get_x0]
    by_cases h7 : i < 7
    · simp only [h7, decide_true, bne_iff_ne, ne_eq]
      intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hn
      omega
    · have hi7 : i = 7 := by omega
      subst hi7
      decide
  have hbrPc : (if (r5.get .x6 != r5.get .x0) = true then
        Int64.ofBitVec (((Int64.ofNat 0x580 + -56).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec
        (((Int64.ofNat 0x580).toBitVec.setWidth 32 + 4#32).zeroExtend 64)) =
      Int64.ofNat (if i < 7 then 0x548 else 0x584) := by
    rw [htaken]
    by_cases h7 : i < 7
    · simp only [h7, decide_true, ↓reduceIte]
      decide
    · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]
      decide
  dsimp only
  rw [show sgMacStepLimb u v (ds[i]'(by omega)) (es[i]'(by omega)) c = p from hp]
  refine ⟨r5, by simpa only [hr4_15] using hm',
    by rw [← hr5, RegFile.get_set_of_ne _ (by decide), ← hr5a]; simp,
    by rw [hr5_keep .x11 (by decide) (by decide), hr4_11],
    by rw [hr5_keep .x12 (by decide) (by decide), hr4_12], hr5_6,
    by rw [hr5_keep .x5 (by decide) (by decide), hr4_5],
    by rw [hr5_keep .x10 (by decide) (by decide),
      hr4_keep0 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)],
    by rw [hr5_keep .x1 (by decide) (by decide),
      hr4_keep0 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)],
    by rw [hr5_keep .x2 (by decide) (by decide),
      hr4_keep0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)],
    by rw [hr5_keep .x8 (by decide) (by decide),
      hr4_keep0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hs0],
    by rw [hr5_keep .x9 (by decide) (by decide),
      hr4_keep0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hs1], ?_⟩
  rw [hr4_15] at st5
  have hst0 : (⟨{ d with regs := d.regs.set .x13 di }, Int64.ofNat 0x54a⟩ : MachineState 32) =
      ⟨{ d with regs := r0 }, Int64.ofNat 0x54a⟩ := by
    rw [hr0]
  have hst1 : (⟨{ d with regs := r0.set .x14 ei }, Int64.ofNat 0x54c⟩ : MachineState 32) =
      ⟨{ d with regs := r1 }, Int64.ofNat 0x54c⟩ := by
    rw [hr1]
  have hall :=
    st0.trans_eq ((c0_nextPc_eq_state (by decide)).trans hst0)
    (st1.trans_eq ((c0_nextPc_eq_state (by decide)).trans hst1)
    (stAlu.trans_eq rfl
    (st5.trans_eq (c0_nextPc_eq_state (by decide))
    (st6a.trans_eq (c0_nextPc_eq_state (by decide))
    (st6b.trans_eq (c0_nextPc_eq_state (by decide)) st7)))))
  refine hall.cast (by rw [hbrPc]) ?_
  simp only [sgMacIterLeak, htaken, List.cons_append, List.nil_append,
    show (Int64.ofNat 0x548).toBitVec.setWidth 32 = 0x548#32 from rfl,
    show (Int64.ofNat 0x54a).toBitVec.setWidth 32 = 0x54a#32 from rfl,
    show (Int64.ofNat 0x578).toBitVec.setWidth 32 = 0x578#32 from rfl,
    show (Int64.ofNat 0x57c).toBitVec.setWidth 32 = 0x57c#32 from rfl,
    show (Int64.ofNat 0x57e).toBitVec.setWidth 32 = 0x57e#32 from rfl,
    show (Int64.ofNat 0x580).toBitVec.setWidth 32 = 0x580#32 from rfl]

private theorem sgMac_loop_aux (k : Nat) (hk : k ≤ 8) :
    ∀ {d : MachineData 32} {out dPtr ePtr u v c : BitVec 32}
      {ds es cur : List (BitVec 32)} {R : Mem 32 → Prop}
      (hds : ds.length = 8) (hes : es.length = 8) (hcur : cur.length = 8),
      out.toNat % 4 = 0 → dPtr.toNat % 4 = 0 → ePtr.toNat % 4 = 0 →
      SlotCompat out dPtr → SlotCompat out ePtr →
      d.regs.get .x7 = out + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x11 = dPtr + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x12 = ePtr + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x6 = BitVec.ofNat 32 k → d.regs.get .x5 = c →
      d.regs.get .x8 = u → d.regs.get .x9 = v →
      (d.dmem =⋆ Eq ((words32ToBytes cur).At out) ⋆ R) →
      (∀ j (hj : j < 8), 8 - k ≤ j →
        HasWord32 d.dmem (dPtr + BitVec.ofNat 32 (4 * j)) (ds[j]'(by omega))) →
      (∀ j (hj : j < 8), 8 - k ≤ j →
        HasWord32 d.dmem (ePtr + BitVec.ofNat 32 (4 * j)) (es[j]'(by omega))) →
      let res := sgMacLoopLimbs u v (ds.drop (8 - k)) (es.drop (8 - k)) c
      let final := cur.take (8 - k) ++ res.1
      ∃ dm' r',
        (dm' =⋆ Eq ((words32ToBytes final).At out) ⋆ R) ∧
        r'.get .x5 = res.2 ∧ r'.get .x10 = d.regs.get .x10 ∧
        r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
        r'.get .x8 = u ∧ r'.get .x9 = v ∧
        C0Reach ⟨d, Int64.ofNat (if k = 0 then 0x584 else 0x548)⟩
          ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat 0x584⟩
          (((List.range k).map (fun t => 8 - k + t)).flatMap (sgMacIterLeak out dPtr ePtr)) := by
  induction k with
  | zero =>
    intro d out dPtr ePtr u v c ds es cur R hds hes hcur _ _ _ _ _ _ _ _ _ ht0 hs0 hs1 hmem _ _
    have hdd : ds.drop 8 = [] := List.drop_of_length_le (by omega)
    have hde : es.drop 8 = [] := List.drop_of_length_le (by omega)
    have htc : cur.take 8 = cur := List.take_of_length_le (by omega)
    simp only [Nat.sub_zero, hdd, hde, htc, sgMacLoopLimbs, List.append_nil, List.range_zero,
      List.map_nil, List.flatMap_nil, ↓reduceIte]
    exact ⟨d.dmem, d.regs, hmem, ht0, rfl, rfl, rfl, hs0, hs1, C0Reach.refl _⟩
  | succ k' ih =>
    intro d out dPtr ePtr u v c ds es cur R hds hes hcur halO halD halE hcD hcE ht2 ha1 ha2 ht1 ht0
      hs0 hs1 hmem hD hE
    let i := 8 - (k' + 1)
    have hi : i < 8 := by omega
    have h8i : 8 - i = k' + 1 := by omega
    have hi1 : i + 1 = 8 - k' := by omega
    obtain ⟨r1, hm1, h1t2, h1a1, h1a2, h1t1, h1t0, h1a0, h1ra, h1sp, h1s0, h1s1, s1⟩ :=
      sgMac_iter_step (i := i) hi hds hes hcur halO halD halE ht2 ha1 ha2 (by rwa [h8i])
        ht0 hs0 hs1 hmem (hD i hi (Nat.le_refl _)) (hE i hi (Nat.le_refl _))
    let p := sgMacStepLimb u v (ds[i]'(by omega)) (es[i]'(by omega)) c
    let dm1 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 p.1.toInt
    have hD1 : ∀ j (hj : j < 8), 8 - k' ≤ j →
        HasWord32 dm1 (dPtr + BitVec.ofNat 32 (4 * j)) (ds[j]'(by omega)) := fun j hj hge =>
      hasWord32_storeInt_of_ne_aligned (hD j hj (by omega))
        (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        (slotCompat_ne_gt hcD hi hj (by omega))
    have hE1 : ∀ j (hj : j < 8), 8 - k' ≤ j →
        HasWord32 dm1 (ePtr + BitVec.ofNat 32 (4 * j)) (es[j]'(by omega)) := fun j hj hge =>
      hasWord32_storeInt_of_ne_aligned (hE j hj (by omega))
        (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        (slotCompat_ne_gt hcE hi hj (by omega))
    obtain ⟨dm2, r2, hm2, h2t0, h2a0, h2ra, h2sp, h2s0, h2s1, s2⟩ := ih (by omega)
      (d := { d with regs := r1, dmem := dm1 }) (c := p.2) (cur := cur.set i p.1)
      hds hes (by simp [hcur]) halO halD halE hcD hcE (by rwa [hi1] at h1t2)
      (by rwa [hi1] at h1a1) (by rwa [hi1] at h1a2)
      (by simpa [show 8 - (i + 1) = k' by omega] using h1t1) h1t0 h1s0 h1s1 hm1 hD1 hE1
    have hdropD : ds.drop i = (ds[i]'(by omega)) :: ds.drop (8 - k') := by
      rw [← hi1]
      exact List.drop_eq_getElem_cons (by omega)
    have hdropE : es.drop i = (es[i]'(by omega)) :: es.drop (8 - k') := by
      rw [← hi1]
      exact List.drop_eq_getElem_cons (by omega)
    have hlenS : (cur.set i p.1).length = 8 := by simp [hcur]
    have hfinal : (cur.set i p.1).take (8 - k') ++
        (sgMacLoopLimbs u v (ds.drop (8 - k')) (es.drop (8 - k')) p.2).1 =
        cur.take i ++ (sgMacLoopLimbs u v (ds.drop i) (es.drop i) c).1 := by
      rw [hdropD, hdropE, sgMacLoopLimbs, ← hi1,
        List.take_succ_eq_append_getElem (by omega),
        List.take_set_of_le (Nat.le_refl i), List.getElem_set_self (by omega), List.append_assoc]
      rfl
    have hpcEq : (if i < 7 then 0x548 else 0x584) = (if k' = 0 then 0x584 else 0x548) := by
      by_cases hk0 : k' = 0
      · subst hk0
        simp [i]
      · simp [hk0, show i < 7 by omega]
    have hrange : (List.range (k' + 1)).map (fun t => i + t) =
        i :: (List.range k').map (fun t => 8 - k' + t) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      dsimp only [Function.comp]
      omega
    refine ⟨dm2, r2, by simpa only [hfinal] using hm2, ?_, by rw [h2a0, h1a0],
      by rw [h2ra, h1ra], by rw [h2sp, h1sp], h2s0, h2s1, ?_⟩
    · rw [hdropD, hdropE, sgMacLoopLimbs]
      exact h2t0
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      rw [show 8 - (k' + 1) = i from rfl, hrange, List.flatMap_cons]
      exact s1.trans_eq (by rw [hpcEq]) s2

/-! ## 3. Verified `sg_update_de_p` (`0x540..0x5c4`) & `c0_sg_step` (`0x7cc..0x7de`) -/

/-- **Verified `sg_update_de_p` (`0x540..0x5c4`):** computes exact two-fold SafeGCD linear
combination `sgUpdateDe2Fold p256Delta u.toInt v.toInt (eval8 ds) (eval8 es)` in `[0, 2^256)`
modulo `p256`, with full address+PC CT `LeakTrace`. -/
theorem sgUpdateDeP_reach {d : MachineData 32} {out dPtr ePtr u v retPc : BitVec 32}
    {ds es old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (ha1 : d.regs.get .x11 = dPtr) (ha2 : d.regs.get .x12 = ePtr)
    (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v) (hra : d.regs.get .x1 = retPc)
    (halO : out.toNat % 4 = 0) (halD : dPtr.toNat % 4 = 0) (halE : ePtr.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (hcD : SlotCompat out dPtr) (hcE : SlotCompat out ePtr)
    (hds : ds.length = 8) (hes : es.length = 8) (hold : old.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R)
    (hD : HasWords32 d.dmem dPtr ds) (hE : HasWords32 d.dmem ePtr es) :
    ∃ zs dm' r',
      zs.length = 8 ∧
      (eval8 zs : Int) = sgUpdateDe2Fold p256Delta u.toInt v.toInt (eval8 ds) (eval8 es) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x8 = u ∧ r'.get .x9 = v ∧
      C0Reach ⟨d, Int64.ofNat 0x540⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (sgUpdateDePLeak out dPtr ePtr retPc) := by
  obtain ⟨r2, hr2⟩ : ∃ r, ((d.regs.set .x5 0#32).set .x6 8#32).set .x7 out = r := ⟨_, rfl⟩
  have sPre := C0Reach.step_aluList (d := d) (i := 0x540 / 2) (regs' := r2)
    (ops := [(2, .ADDI .x5 .x0 (.int64 0)), (2, .ADDI .x6 .x0 (.int64 8)),
             (4, .ADDI .x7 .x10 (.int64 0))])
    (by rw [c0TextHws_length]; decide) sgMacPrologue_ok
    (by simp [c0EvalAluList, c0EvalAluOp, ← hr2, ha0])
  have hr2_keep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r2.get r = d.regs.get r :=
    fun r h5 h6 h7 => by
      rw [← hr2]
      simp [RegFile.get_set_of_ne, h5.symm, h6.symm, h7.symm]
  obtain ⟨dm1, r3, hm1, h3t0, h3a0, h3ra, h3sp, h3s0, h3s1, sloop⟩ := sgMac_loop_aux 8
    (Nat.le_refl 8) (d := { d with regs := r2 }) (u := u) (v := v) (c := 0#32)
    hds hes hold halO halD halE hcD hcE
    (by rw [← hr2]; simp)
    (by rw [hr2_keep .x11 (by decide) (by decide) (by decide), ha1]; simp)
    (by rw [hr2_keep .x12 (by decide) (by decide) (by decide), ha2]; simp)
    (by rw [← hr2]; simp) (by rw [← hr2]; simp)
    (by rw [hr2_keep .x8 (by decide) (by decide) (by decide), hs0])
    (by rw [hr2_keep .x9 (by decide) (by decide) (by decide), hs1])
    hmem (fun j hj _ => hD j (by omega)) (fun j hj _ => hE j (by omega))
  obtain ⟨r4, hr4⟩ : ∃ r, r3.set .x27 2#32 = r := ⟨_, rfl⟩
  have s4 := C0Reach.step_alu (d := { d with regs := r3, dmem := dm1 }) (regs' := r4)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 (k := 24) (pc := 0x584)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, ← hr4])
  have ⟨hl0, hc0, hev0⟩ := sgMacLoopLimbs_spec u v huv ds es 0#32 (by omega) (by decide)
  rw [hds] at hl0 hev0
  let w0s := (sgMacLoopLimbs u v ds es 0#32).1
  let q0b := (sgMacLoopLimbs u v ds es 0#32).2
  have hm1' : dm1 =⋆ Eq ((words32ToBytes w0s).At out) ⋆ R := by simpa [w0s] using hm1
  obtain ⟨dm2, r5, hm2, h5a0, h5t0, h5x27, h5ra, h5sp, h5s0, h5s1, sf1⟩ := sgFoldPass_reach
    (d := { d with regs := r4, dmem := dm1 }) (ws := w0s) (c := q0b) (rem := 2)
    hl0 halO (Or.inr rfl)
    (by rw [← hr4, RegFile.get_set_of_ne _ (by decide), h3a0,
      hr2_keep .x10 (by decide) (by decide) (by decide), ha0])
    (by rw [← hr4, RegFile.get_set_of_ne _ (by decide), h3t0]; rfl)
    (by rw [← hr4]; simp) hm1'
  have ⟨hl1, hev1, hq1_bd⟩ := sgFoldPass_spec (ws := w0s) (c := q0b) hl0 hc0
  let w1s := (sgFoldPassLimbs w0s q0b).1
  let q1b := (sgFoldPassLimbs w0s q0b).2
  have hq1_bd' : -(2 ^ 30 : Int) ≤ q1b.toInt ∧ q1b.toInt ≤ 2 ^ 30 := by
    dsimp only [q1b]
    omega
  obtain ⟨dm3, r6, hm3, h6a0, h6t0, _, h6ra, h6sp, h6s0, h6s1, sf2⟩ := sgFoldPass_reach
    (d := { d with regs := r5, dmem := dm2 }) (ws := w1s) (c := q1b) (rem := 1)
    hl1 halO (Or.inl rfl) h5a0 h5t0 h5x27 hm2
  have ⟨hl2, hev2, _⟩ := sgFoldPass_spec (ws := w1s) (c := q1b) hl1 hq1_bd'
  have sret := C0Reach.step_jalr (d := { d with regs := r6, dmem := dm3 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) sgMacRet_ok (k := 0) (pc := 0x5c4)
      (by decide) (by decide) (by decide))
  -- Exact algebraic identification with `sgUpdateDe2Fold p256Delta`
  have hpow : ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 := by decide
  have h0int : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [hpow, h0int, Int.add_zero] at hev0
  have hlt0 : (eval8 w0s : Int) < 2 ^ 256 := by exact_mod_cast eval8_lt_pow256 hl0
  have hlt1 : (eval8 w1s : Int) < 2 ^ 256 := by exact_mod_cast eval8_lt_pow256 hl1
  have hlt2 : (eval8 (sgFoldPassLimbs w1s q1b).1 : Int) < 2 ^ 256 := by
    exact_mod_cast eval8_lt_pow256 hl2
  let S : Int := u.toInt * (eval8 ds : Int) + v.toInt * (eval8 es : Int)
  have hev0' : (eval8 w0s : Int) + q0b.toInt * 2 ^ 256 = S := hev0
  have hed : ∀ x : Int, x.ediv (2 ^ 256) = x / 2 ^ 256 := fun _ => rfl
  have hq0_eq : q0b.toInt = S.ediv (2 ^ 256) ∧ (eval8 w0s : Int) = S.emod (2 ^ 256) := by
    have hsplit : (2 ^ 256 : Int) * S.ediv (2 ^ 256) + S.emod (2 ^ 256) = S := by
      rw [hed]
      exact Int.mul_ediv_add_emod S (2 ^ 256 : Int)
    have hmod_r : 0 ≤ S.emod (2 ^ 256) ∧ S.emod (2 ^ 256) < 2 ^ 256 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have h0nn : (0 : Int) ≤ (eval8 w0s : Int) := Int.natCast_nonneg _
    omega
  let S1 : Int := S.emod (2 ^ 256) + S.ediv (2 ^ 256) * (p256Delta : Int)
  have hev1' : (eval8 w1s : Int) + q1b.toInt * 2 ^ 256 = S1 := by
    change (eval8 (sgFoldPassLimbs w0s q0b).1 : Int) +
      (sgFoldPassLimbs w0s q0b).2.toInt * 2 ^ 256 = _
    rw [hev1, hq0_eq.1, hq0_eq.2]
  have hq1_eq : q1b.toInt = S1.ediv (2 ^ 256) ∧ (eval8 w1s : Int) = S1.emod (2 ^ 256) := by
    have hsplit : (2 ^ 256 : Int) * S1.ediv (2 ^ 256) + S1.emod (2 ^ 256) = S1 := by
      rw [hed]
      exact Int.mul_ediv_add_emod S1 (2 ^ 256 : Int)
    have hmod_r : 0 ≤ S1.emod (2 ^ 256) ∧ S1.emod (2 ^ 256) < 2 ^ 256 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have h1nn : (0 : Int) ≤ (eval8 w1s : Int) := Int.natCast_nonneg _
    omega
  have hspec := sgUpdateDe2Fold_spec p256_add_delta (by decide : 0 < p256Delta)
    p256Delta_lt_pow224 (eval8_lt_pow256 hds) (eval8_lt_pow256 hes) huv
  have hfinal_eq : (eval8 (sgFoldPassLimbs w1s q1b).1 : Int) =
      sgUpdateDe2Fold p256Delta u.toInt v.toInt (eval8 ds) (eval8 es) := by
    have hev2' : (eval8 (sgFoldPassLimbs w1s q1b).1 : Int) +
        (sgFoldPassLimbs w1s q1b).2.toInt * 2 ^ 256 =
        sgUpdateDe2Fold p256Delta u.toInt v.toInt (eval8 ds) (eval8 es) := by
      rw [hev2, hq1_eq.1, hq1_eq.2]
      rfl
    have hrng := hspec.2.2.1
    omega
  have hra6 : r6.get .x1 = retPc := by
    rw [h6ra, h5ra, ← hr4, RegFile.get_set_of_ne _ (by decide), h3ra,
      hr2_keep .x1 (by decide) (by decide) (by decide), hra]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨(sgFoldPassLimbs w1s q1b).1, dm3, r6, hl2, hfinal_eq, hm3, h6a0, hra6,
    by rw [h6sp, h5sp, ← hr4, RegFile.get_set_of_ne _ (by decide), h3sp,
      hr2_keep .x2 (by decide) (by decide) (by decide)],
    by rw [h6s0, h5s0, ← hr4, RegFile.get_set_of_ne _ (by decide), h3s0],
    by rw [h6s1, h5s1, ← hr4, RegFile.get_set_of_ne _ (by decide), h3s1], ?_⟩
  have hpPre : c0AluListEndPc (Int64.ofNat (2 * (0x540 / 2)))
      [(2, .ADDI .x5 .x0 (.int64 0)), (2, .ADDI .x6 .x0 (.int64 8)),
       (4, .ADDI .x7 .x10 (.int64 0))] = Int64.ofNat 0x548 := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLPre : c0AluListLeak (Int64.ofNat (2 * (0x540 / 2)))
      [(2, .ADDI .x5 .x0 (.int64 0)), (2, .ADDI .x6 .x0 (.int64 8)),
       (4, .ADDI .x7 .x10 (.int64 0))] =
      [.fetch 0x540#32 2, .fetch 0x542#32 2, .fetch 0x544#32 4] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hall :=
    sPre.trans_eq (by
      rw [hpPre]
      rfl)
    (sloop.trans_eq rfl
    (s4.trans_eq (c0_nextPc_eq_state (by decide))
    (sf1.trans_eq rfl (sf2.trans_eq rfl sret))))
  refine hall.cast (by simp only [hra6, hretEq, RegFile.set_x0]) ?_
  have hmap : (List.range 8).map (fun t => 8 - 8 + t) = List.range 8 := by decide
  rw [hLPre, hmap]
  simp only [sgUpdateDePLeak, hra6, hretEq, List.append_assoc, List.cons_append, List.nil_append,
    show (2 == 2) = true from rfl, show (1 == 2) = false from rfl,
    show (Int64.ofNat 0x584).toBitVec.setWidth 32 = 0x584#32 from rfl,
    show (Int64.ofNat 0x5c4).toBitVec.setWidth 32 = 0x5c4#32 from rfl]

/-- Exact `CtProfile.bao1x` leakage trace of `c0_sg_step` (`0x7cc..0x7de` → `sg_update_de_p`). -/
noncomputable def c0SgStepLeak (sp srcOff dstOff slotIdx retPc : BitVec 32) : LeakTrace 32 :=
  let base := sp + 32#32
  let dPtr := base + srcOff
  let ePtr := dPtr + 32#32
  let out := base + dstOff + (slotIdx <<< 5)
  [ .fetch 0x7cc#32 2, .fetch 0x7ce#32 4, .fetch 0x7d2#32 4, .fetch 0x7d6#32 2
  , .fetch 0x7d8#32 2, .fetch 0x7da#32 2, .fetch 0x7dc#32 2, .jump ] ++
  sgUpdateDePLeak out dPtr ePtr retPc

/-- **Verified `c0_sg_step` (`0x7cc..0x7de` → `sg_update_de_p`):** computes stack ping-pong
pointers `(out, dPtr, ePtr)` from `(sp, a5=srcOff, a4=dstOff, a3=slotIdx)` and tail-jumps to
`sg_update_de_p`. -/
theorem c0SgStep_reach {d : MachineData 32} {sp srcOff dstOff slotIdx u v retPc : BitVec 32}
    {ds es old : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : d.regs.get .x2 = sp) (ha5 : d.regs.get .x15 = srcOff) (ha4 : d.regs.get .x14 = dstOff)
    (ha3 : d.regs.get .x13 = slotIdx) (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v)
    (hra : d.regs.get .x1 = retPc)
    (halSp : sp.toNat % 4 = 0) (halSrc : srcOff.toNat % 4 = 0) (halDst : dstOff.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (hcD : SlotCompat (sp + 32#32 + dstOff + (slotIdx <<< 5)) (sp + 32#32 + srcOff))
    (hcE : SlotCompat (sp + 32#32 + dstOff + (slotIdx <<< 5)) (sp + 32#32 + srcOff + 32#32))
    (hds : ds.length = 8) (hes : es.length = 8) (hold : old.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At (sp + 32#32 + dstOff + (slotIdx <<< 5))) ⋆ R)
    (hD : HasWords32 d.dmem (sp + 32#32 + srcOff) ds)
    (hE : HasWords32 d.dmem (sp + 32#32 + srcOff + 32#32) es) :
    let out := sp + 32#32 + dstOff + (slotIdx <<< 5)
    ∃ zs dm' r',
      zs.length = 8 ∧
      (eval8 zs : Int) = sgUpdateDe2Fold p256Delta u.toInt v.toInt (eval8 ds) (eval8 es) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = sp ∧
      r'.get .x8 = u ∧ r'.get .x9 = v ∧
      C0Reach ⟨d, Int64.ofNat 0x7cc⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (c0SgStepLeak sp srcOff dstOff slotIdx retPc) := by
  let base := sp + 32#32
  let dPtr := base + srcOff
  let ePtr := dPtr + 32#32
  let out := base + dstOff + (slotIdx <<< 5)
  obtain ⟨r0, hr0⟩ : ∃ r, ((d.regs.set .x10 base).set .x11 dPtr).set .x12 ePtr = r := ⟨_, rfl⟩
  have s0a := C0Reach.step_aluList (d := d) (i := 0x7cc / 2) (regs' := r0)
    (ops := [(2, .ADDI .x10 .x2 (.int64 32)), (4, .ADD .x11 .x10 .x15),
             (4, .ADDI .x12 .x11 (.int64 32))])
    (by rw [c0TextHws_length]; decide) c0SgStepAlu1_ok
    (by simp [c0EvalAluList, c0EvalAluOp, ← hr0, hsp, ha5, base, dPtr, ePtr])
  have hr0_keep : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r0.get r = d.regs.get r :=
    fun r h10 h11 h12 => by
      rw [← hr0]
      simp [RegFile.get_set_of_ne, h10.symm, h11.symm, h12.symm]
  obtain ⟨r1, hr1⟩ :
      ∃ r, ((r0.set .x10 (base + dstOff)).set .x13 (slotIdx <<< 5)).set .x10 out = r := ⟨_, rfl⟩
  have s0b := C0Reach.step_aluList (d := { d with regs := r0 }) (i := 0x7d6 / 2) (regs' := r1)
    (ops := [(2, .ADD .x10 .x10 .x14), (2, .SLLI .x13 .x13 5), (2, .ADD .x10 .x10 .x13)])
    (by rw [c0TextHws_length]; decide) c0SgStepAlu2_ok
    (by
      have h10 : r0.get .x10 = base := by
        rw [← hr0]
        simp
      have h14 : r0.get .x14 = dstOff := by
        rw [hr0_keep .x14 (by decide) (by decide) (by decide), ha4]
      have h13 : r0.get .x13 = slotIdx := by
        rw [hr0_keep .x13 (by decide) (by decide) (by decide), ha3]
      simp [c0EvalAluList, c0EvalAluOp, ← hr1, h10, h14, h13, out])
  have s1 := C0Reach.step_jal (d := { d with regs := r1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0SgStepJal_ok (k := 0) (pc := 0x7dc)
      (by decide) (by decide) (by decide)) (by decide)
  have halSh : (slotIdx <<< 5).toNat % 4 = 0 := by
    rw [BitVec.toNat_shiftLeft]
    omega
  have halO : out.toNat % 4 = 0 := by
    simp only [out, base, BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl]
    omega
  have halD : dPtr.toNat % 4 = 0 := by
    simp only [dPtr, base, BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl]
    omega
  have halE : ePtr.toNat % 4 = 0 := by
    simp only [ePtr, BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl]
    omega
  have hr1_keep : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r1.get r = d.regs.get r :=
    fun r h10 h11 h12 h13 => by
      rw [← hr1]
      simp [RegFile.get_set_of_ne, h10.symm, h13.symm, hr0_keep r h10 h11 h12]
  obtain ⟨zs, dm', r', hzs, hev, hm', ha0', hra', hsp', hs0', hs1', s2⟩ := sgUpdateDeP_reach
    (d := { d with regs := r1 }) (out := out) (dPtr := dPtr) (ePtr := ePtr)
    (u := u) (v := v) (retPc := retPc)
    (by rw [← hr1]; simp)
    (by rw [← hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr0]; simp)
    (by rw [← hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), ← hr0]; simp)
    (by rw [hr1_keep .x8 (by decide) (by decide) (by decide) (by decide), hs0])
    (by rw [hr1_keep .x9 (by decide) (by decide) (by decide) (by decide), hs1])
    (by rw [hr1_keep .x1 (by decide) (by decide) (by decide) (by decide), hra])
    halO halD halE hret hcD hcE hds hes hold huv hmem hD hE
  refine ⟨zs, dm', r', hzs, hev, hm', ha0', hra',
    by rw [hsp', hr1_keep .x2 (by decide) (by decide) (by decide) (by decide), hsp],
    hs0', hs1', ?_⟩
  have hp0a : c0AluListEndPc (Int64.ofNat (2 * (0x7cc / 2)))
      [(2, .ADDI .x10 .x2 (.int64 32)), (4, .ADD .x11 .x10 .x15),
       (4, .ADDI .x12 .x11 (.int64 32))] = Int64.ofNat (2 * (0x7d6 / 2)) := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hp0b : c0AluListEndPc (Int64.ofNat (2 * (0x7d6 / 2)))
      [(2, .ADD .x10 .x10 .x14), (2, .SLLI .x13 .x13 5), (2, .ADD .x10 .x10 .x13)] =
      Int64.ofNat 0x7dc := by
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpc1 : Int64.ofBitVec (((Int64.ofNat 0x7dc + -668).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x540 := by decide
  have hall :=
    s0a.trans_eq (by rw [hp0a])
    (s0b.trans_eq (by rw [hp0b])
    (s1.trans_eq (by simp only [RegFile.set_x0, hpc1]) s2))
  refine hall.cast rfl ?_
  have hL0a : c0AluListLeak (Int64.ofNat (2 * (0x7cc / 2)))
      [(2, .ADDI .x10 .x2 (.int64 32)), (4, .ADD .x11 .x10 .x15),
       (4, .ADDI .x12 .x11 (.int64 32))] =
      [.fetch 0x7cc#32 2, .fetch 0x7ce#32 4, .fetch 0x7d2#32 4] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL0b : c0AluListLeak (Int64.ofNat (2 * (0x7d6 / 2)))
      [(2, .ADD .x10 .x10 .x14), (2, .SLLI .x13 .x13 5), (2, .ADD .x10 .x10 .x13)] =
      [.fetch 0x7d6#32 2, .fetch 0x7d8#32 2, .fetch 0x7da#32 2] := by
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  rw [hL0a, hL0b]
  simp only [c0SgStepLeak, out, dPtr, ePtr, base, List.cons_append, List.nil_append,
    show (Int64.ofNat 0x7dc).toBitVec.setWidth 32 = 0x7dc#32 from rfl]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
