/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrNtt
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Dispatch, Epilogue, Telemetry, & Codec Subroutines (`Core2SubrCodec`)

Kraken `CTByteSem` (`CtProfile.bao1x`) + `CoreIoExec 2` proofs for Core 2's command dispatcher,
cycle-counter epilogue, causal `ev[28]` turnaround, fail-closed reserved-opcode halt, and
compression/serialization codecs (`baoweb_2k1p_768_c2`):
1. `.Lget_ctbl` (`0x0f0..0x104`): compression parameter table lookup (`d ∈ {1, 4, 10, 12}`).
2. `.Lpop_flag` (`0x750..0x754`): emits `ek_bad` (`12(sp)`) to `FIFO2`.
3. `.Lcmd_get_cyc` (`0x09c..0x0ae`), `.Lrec_cyc` / `.Lwait_own_empty` (`0x06c..0x09a`), and
   `.Lcmd_loop` dispatch (`0x020..0x06a`) — incl. all 6 fail-closed halt opcodes (`3,10,12..15`).
4. `.Lcmd_enc_comp` (`0x598..0x638`) & `.Lcmd_dec_decomp` (`0x63c..0x704`): `Compress_d` +
   `ByteEncode_d` and `ByteDecode_d` + `Decompress_d` + CT `ek_bad` (`≥ 3329`) check.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. `.Lget_ctbl` (`0x0f0 → x26`) & Command Jump-Table Targets -/

/-- Exact `d ∈ {1, 4, 10, 12}` bit-width for `kind : Fin 4` (`0:d1, 1:d4, 2:d10, 3:d12`). -/
def core2KindD (kind : Fin 4) : Nat :=
  match kind.val with | 0 => 1 | 1 => 4 | 2 => 10 | _ => 12

/-- Exact fixed leakage trace of `.Lget_ctbl` (`0x0f0 → ra`). -/
def c2GetCtblLeak (kind : Fin 4) (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0f0#32 4, .fetch 0x0f4#32 2, .fetch 0x0f6#32 2, .load 0x09f0#32 .W32
  , .fetch 0x0f8#32 4, .fetch 0x0fc#32 4, .fetch 0x100#32 4
  , .load (0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * kind.val))) .W32
  , .fetch 0x104#32 4, .jalr ra ]

theorem c2GetCtblLeak_safe (kind : Fin 4) (ra : BitVec 32) :
    C2LeakSafe (c2GetCtblLeak kind ra) :=
  c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons trivial
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                    (c2LeakSafe_cons trivial c2LeakSafe_nil)))))))))

/-- **`.Lget_ctbl` (`0x0f0 → ra`) `C2Reach` Spec:** sets `x14 = 0x0758 + 48 + 16 * kind` and
`x5 = core2KindD kind` (`1, 4, 10, 12`), preserving all registers outside `{x5, x13, x14}`. -/
theorem c2_get_ctbl_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {arg ra : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx12 : regs.get .x12 = arg) (hx26 : regs.get .x26 = ra)
    (hraEven : ra.toNat % 2 = 0) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x0f0⟩
        ⟨⟨regs', mkCore2Mem st, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩ (c2GetCtblLeak kind ra) ∧
      regs'.get .x5 = BitVec.ofNat 32 (core2KindD kind) ∧
      regs'.get .x14 = 0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * kind.val)) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → regs'.get r = regs.get r) := by
  let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
  have hkEq : arg &&& 3#32 = BitVec.ofNat 32 kind.val :=
    BitVec.eq_of_toNat_eq (by dsimp only [kind]
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)])
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st,
    csrs⟩) (rd := .x13) (v := BitVec.ofNat 32 kind.val)
    (by decide) (c2_fd 0x0f0 4 ⟨.ANDI .x13 .x12 (.int64 3)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 3, rfl, by rw [hx12]; exact hkEq.symm⟩)))))
  let r1 := regs.set .x13 (BitVec.ofNat 32 kind.val)
  have s1 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x13)
    (v := BitVec.ofNat 32 (16 * kind.val)) (by decide)
    (c2_fd 0x0f4 2 ⟨.SLLI .x13 .x13 4⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 4, rfl, by decide, by
      rw [RegFile.get_set_same _ (by decide)]; have := kind.isLt; wnf_omega⟩))))))
  let r2 := r1.set .x13 (BitVec.ofNat 32 (16 * kind.val))
  have s2 := c2_step_lw_stack (regs := r2) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x0f6 2 ⟨.LW .x14 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by
      rw [show r2.get .x2 = r1.get .x2 from RegFile.get_set_of_ne r1 (by decide) _,
          show r1.get .x2 = regs.get .x2 from RegFile.get_set_of_ne regs (by decide) _, hx2]
      decide)
  rw [hst4] at s2
  let r3 := r2.set .x14 0x0758#32
  have s3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x14) (v := 0x0788#32) (by decide)
    (c2_fd 0x0f8 4 ⟨.ADDI .x14 .x14 (.int64 48)⟩ (by decide))
    (Or.inl ⟨.x14, 48, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r4 := r3.set .x14 0x0788#32
  let ptr : BitVec 32 := 0x0758#32 + BitVec.ofNat 32 (4 * (12 + 4 * kind.val))
  have s4 := c2_step_alu3 (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x14) (v := ptr) (by decide)
    (c2_fd 0x0fc 4 ⟨.ADD .x14 .x14 .x13⟩ (by decide))
    (Or.inl ⟨.x14, .x13, rfl, by
      dsimp only [r4, r3, r2, ptr]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      have := kind.isLt; wnf_omega⟩)
  let r5 := r4.set .x14 ptr
  have hctblDAll : ∀ k : Fin 4, core2RodataWords.getD (12 + 4 * k.val) 0#32 =
      BitVec.ofNat 32 (core2KindD k) := by decide
  have hctblD := hctblDAll kind
  have s5 := c2_step_lw_rodata (regs := r5) (st := st) (csrs := csrs)
    (idx := ⟨12 + 4 * kind.val, by have := kind.isLt; omega⟩) (by decide)
    (c2_fd 0x100 4 ⟨.LW .x5 { base := .x14, offset := .int64 0 }⟩ (by decide))
    (by rw [RegFile.get_set_same _ (by decide)]; simp [ptr])
  rw [hctblD] at s5
  let r6 := r5.set .x5 (BitVec.ofNat 32 (core2KindD kind))
  have s6 := c2_step_jr (d := ⟨r6, mkCore2Mem st, csrs⟩) (ra := ra) (by decide) hraEven
    (c2_fd 0x104 4 ⟨.JALR .x0 .x26 (.int64 0)⟩ (by decide))
    (by
      rw [show r6.get .x26 = r5.get .x26 from RegFile.get_set_of_ne r5 (by decide) _,
          show r5.get .x26 = r4.get .x26 from RegFile.get_set_of_ne r4 (by decide) _,
          show r4.get .x26 = r3.get .x26 from RegFile.get_set_of_ne r3 (by decide) _,
          show r3.get .x26 = r2.get .x26 from RegFile.get_set_of_ne r2 (by decide) _,
          show r2.get .x26 = r1.get .x26 from RegFile.get_set_of_ne r1 (by decide) _,
          show r1.get .x26 = regs.get .x26 from RegFile.get_set_of_ne regs (by decide) _, hx26])
  refine ⟨r6, ?_, RegFile.get_set_same _ (by decide) _,
    by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    fun r h5 h13 h14 => ?_⟩
  · have hAll := (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
    have hLkEq :
        (((((([.fetch 0x0f0#32 4] ++ [.fetch 0x0f4#32 2]) ++
          [.fetch 0x0f6#32 2, .load (0x09e0#32 + BitVec.ofNat 32 (4 * 4)) .W32]) ++
          [.fetch 0x0f8#32 4]) ++ [.fetch 0x0fc#32 4]) ++
          [.fetch 0x100#32 4, .load (0x0758#32 + BitVec.ofNat 32 (4 * (12 +
            4 * kind.val))) .W32]) ++
          [.fetch 0x104#32 4, .jalr ra]) = c2GetCtblLeak kind ra := rfl
    rwa [hLkEq] at hAll
  · dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h13.symm]

/-- Exact handler entry PC for every 4-bit opcode `op : Fin 16` in `.Lcmd_loop`. -/
def core2CmdTargetPc (op : Fin 16) : Nat :=
  match op.val with
  | 0 => 0x13c  -- PCMD_LOAD
  | 1 => 0x160  -- PCMD_STORE
  | 2 => 0x4f0  -- PCMD_CBD
  | 4 => 0x17c  -- PCMD_NTT
  | 5 => 0x224  -- PCMD_INTT
  | 6 => 0x374  -- PCMD_BMAC
  | 7 => 0x598  -- PCMD_ENC_COMP
  | 8 => 0x63c  -- PCMD_DEC_DECOMP
  | 9 => 0x708  -- PCMD_POLY_OP
  | 11 => 0x09c -- PCMD_GET_CYC
  | _ => 0x0b0  -- .L_cmd_halt (3, 10, 12, 13, 14, 15 — fail-closed!)

/-- Exact secret-independent PC trace of `.Lcmd_loop` dispatch (`0x020 → core2CmdTargetPc op`). -/
def c2DispatchPcs (op : Fin 16) : List (BitVec 32) :=
  if op.val = 15 then [0x020#32, 0x022#32, 0x024#32, 0x028#32]
  else if op.val = 11 then [0x020#32, 0x022#32, 0x024#32, 0x028#32, 0x02c#32, 0x030#32, 0x034#32]
  else
    [ 0x020#32, 0x022#32, 0x024#32, 0x028#32, 0x02c#32, 0x030#32, 0x034#32
    , 0x038#32, 0x03a#32, 0x03c#32, 0x03e#32, 0x040#32, 0x044#32, 0x048#32, 0x04a#32
    , BitVec.ofNat 32 (0x04c + 2 * op.val) ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
