/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrSgFg
import Kraken.RISCV.Regs

/-!
# `sg_update_de_p` (`0x79c`) & `sg_de_140_172` (`0x3b0`) CT Specs (`Ecdh1Bio.SubrSgDe`)

1. Unified CT correctness proof of `sg_update_de_p` (`0x79c..0x842`) covering BOTH disjoint
   (`dst = d_new = 204(sp)`) and in-place (`dst = e = 172(sp)`) targets, connecting directly to
   `P256SafeGcdMath.sgUpdateDe2Fold` and `P256SafeGcdMath.sgUpdateDeP_spec`.
2. Tail-call wrapper `sg_de_140_172` (`0x3b0..0x3b4`) and fast `EcdhPureLeakOk` certificates.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Signed Carry Helpers & ALU Blocks for `sg_update_de_p` -/

/-- Exact signed addition of one 32-bit unsigned limb and a small signed carry `|t1| ≤ 2`. -/
private theorem bv32_add_sc_exact {w t1 : BitVec 32} (_ht1 : t1.toInt.natAbs ≤ 2) :
    let s := w + t1
    let c := cond (s.ult t1) 1#32 0#32
    let hi := t1.sshiftRight 31 + c
    (s.toNat : Int) + 2 ^ 32 * hi.toInt = (w.toNat : Int) + t1.toInt ∧
    hi.toInt.natAbs ≤ 1 := by
  dsimp only
  have ⟨hc, hcb⟩ := bv32_add_carry_nat w t1
  have hsg := bv32_sshiftRight_31_toInt t1
  have ht1Sp : (t1.toNat : Int) + 2 ^ 32 * (t1.sshiftRight 31).toInt = t1.toInt := by
    rw [hsg, BitVec.toInt_eq_toNat_cond]
    have := t1.isLt
    split <;> simp <;> omega
  have hcInt : (cond ((w + t1).ult t1) 1#32 0#32).toInt =
      ((cond ((w + t1).ult t1) 1#32 0#32).toNat : Int) := by
    cases ((w + t1).ult t1) <;> decide
  have hhi : (t1.sshiftRight 31 + cond ((w + t1).ult t1) 1#32 0#32).toInt =
      (t1.sshiftRight 31).toInt + ((cond ((w + t1).ult t1) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsg, hcInt]; split <;> omega)
      (by rw [hsg, hcInt]; split <;> omega), hcInt]
  have hEq : ((w + t1).toNat : Int) +
      2 ^ 32 * (t1.sshiftRight 31 + cond ((w + t1).ult t1) 1#32 0#32).toInt =
      (w.toNat : Int) + t1.toInt := by
    rw [hhi]
    omega
  have := w.isLt
  have := (w + t1).isLt
  exact ⟨hEq, by omega⟩

/-- Exact signed addition of one 32-bit unsigned word `a3`, carry `|t1| ≤ 1`, and `|q| ≤ 2^30`. -/
private theorem bv32_add_sq_exact {a3 t1 q : BitVec 32}
    (ht1 : t1.toInt.natAbs ≤ 1) (hq : q.toInt.natAbs ≤ 2 ^ 30) :
    let s := a3 + q
    let c := cond (s.ult q) 1#32 0#32
    let hi := t1 + q.sshiftRight 31 + c
    (s.toNat : Int) + 2 ^ 32 * hi.toInt = (a3.toNat : Int) + 2 ^ 32 * t1.toInt + q.toInt ∧
    hi.toInt.natAbs ≤ 2 := by
  dsimp only
  have ⟨hc, hcb⟩ := bv32_add_carry_nat a3 q
  have hsg := bv32_sshiftRight_31_toInt q
  have hqSp : (q.toNat : Int) + 2 ^ 32 * (q.sshiftRight 31).toInt = q.toInt := by
    rw [hsg, BitVec.toInt_eq_toNat_cond]
    have := q.isLt
    split <;> simp <;> omega
  have hcInt : (cond ((a3 + q).ult q) 1#32 0#32).toInt =
      ((cond ((a3 + q).ult q) 1#32 0#32).toNat : Int) := by
    cases ((a3 + q).ult q) <;> decide
  have h1 : (t1 + q.sshiftRight 31).toInt = t1.toInt + (q.sshiftRight 31).toInt :=
    bv32_toInt_add_of_bounds (by rw [hsg]; split <;> omega) (by rw [hsg]; split <;> omega)
  have h2 : (t1 + q.sshiftRight 31 + cond ((a3 + q).ult q) 1#32 0#32).toInt =
      t1.toInt + (q.sshiftRight 31).toInt + ((cond ((a3 + q).ult q) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [h1, hsg, hcInt]; split <;> omega)
      (by rw [h1, hsg, hcInt]; split <;> omega), h1, hcInt]
  have hEq : ((a3 + q).toNat : Int) +
      2 ^ 32 * (t1 + q.sshiftRight 31 + cond ((a3 + q).ult q) 1#32 0#32).toInt =
      (a3.toNat : Int) + 2 ^ 32 * t1.toInt + q.toInt := by
    rw [h2]
    omega
  have := a3.isLt
  have := (a3 + q).isLt
  exact ⟨hEq, by omega⟩

private theorem bv32_neg_toInt_of_abs {q : BitVec 32} (hq : q.toInt.natAbs ≤ 2 ^ 30) :
    (0#32 - q).toInt = -q.toInt := by
  have hsub : (0#32 - q).toInt = ((0#32 : BitVec 32).toInt - q.toInt).bmod (2 ^ 32) :=
    BitVec.toInt_sub
  rw [hsub, show (0#32 : BitVec 32).toInt = 0 from rfl, Int.zero_sub, Int.bmod_def]
  omega

/-- Init ALU block of `sg_update_de_p` (`0x79c..0x7a1`, 6 B). -/
noncomputable def sgDeInitOps : List (Nat × Operation) :=
  [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 8)), (2, .ADD .t2 .x0 .a0)]

/-- Per-limb MAC ALU block of `.Ldem8` (`0x7a6..0x7d1`, 44 B). -/
noncomputable def sgDeMacOps : List (Nat × Operation) :=
  [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
   (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
   (4, .SLTU .a3 .a5 .a3), (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)),
   (4, .SLTU .a4 .a5 .t0), (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp),
   (2, .ADD .t0 .t0 .gp), (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)]

noncomputable def sgDeMacOps1 : List (Nat × Operation) :=
  [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
   (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
   (4, .SLTU .a3 .a5 .a3)]

noncomputable def sgDeMacOps2 : List (Nat × Operation) :=
  [(2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0),
   (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
   (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)]

private theorem sgDe_mac_step {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hcont : ∀ rfM : RegFile 32, rfM = evalAluOps d.regs sgDeMacOps →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨{ d with regs := rfM }, pcAt 0#32 0x7d2⟩,
          tr ++ aluBlockLeak 0#32 0x7a6 sgDeMacOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨d, pcAt 0#32 0x7a6⟩, tr⟩ := by
  refine ecdh_aluBlock_step (byteLen := 24) sgDeMacOps1
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 20) sgDeMacOps2
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hrf : evalAluOps (evalAluOps d.regs sgDeMacOps1) sgDeMacOps2 =
      evalAluOps d.regs sgDeMacOps := by
    have hsp : sgDeMacOps = sgDeMacOps1 ++ sgDeMacOps2 := rfl
    rw [hsp, evalAluOps_append]
  have hlk : tr ++ aluBlockLeak 0#32 0x7a6 sgDeMacOps1 ++
      aluBlockLeak 0#32 (0x7a6 + blockByteSize sgDeMacOps1) sgDeMacOps2 =
      tr ++ aluBlockLeak 0#32 0x7a6 sgDeMacOps := by
    dsimp only [sgDeMacOps, sgDeMacOps1, sgDeMacOps2, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hpc : 0x7a6 + blockByteSize sgDeMacOps1 + blockByteSize sgDeMacOps2 = 0x7d2 := rfl
  rw [hrf, hlk, hpc]
  exact hcont _ rfl

/-- Post-store increment ALU block of `.Ldem8` (`0x7d6..0x7d9`, 4 B). -/
noncomputable def sgDeMacPostOps : List (Nat × Operation) :=
  [(2, .ADDI .t2 .t2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1)))]

/-- Outer fold init ALU block `.Ldep_fold` (`0x7e0..0x7f1`, 18 B). -/
noncomputable def sgDeFoldInitOps : List (Nat × Operation) :=
  [(4, .SRAI .gp .t0 31), (4, .SUB .a5 .x0 .t0), (4, .SRAI .tp .a5 31),
   (2, .ADDI .t1 .x0 (.int64 0)), (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADD .a1 .x0 .a0)]

/-- Inner fold carry-add ALU block (`0x7f8..0x801`, 10 B). -/
noncomputable def sgDeFoldPreOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .t1), (4, .SLTU .a4 .a3 .t1), (4, .ADD .t1 .a2 .a4)]

/-- Inner fold `-q` ALU block `.Ldep_subq` (`0x818..0x821`, 10 B). -/
noncomputable def sgDeSubqOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
   (2, .ADD .t1 .t1 .tp), (2, .ADD .t1 .t1 .a4)]

/-- Inner fold `+q` ALU block `.Ldep_addq` (`0x824..0x82d`, 10 B). -/
noncomputable def sgDeAddqOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .t0), (4, .SLTU .a4 .a3 .t0),
   (2, .ADD .t1 .t1 .gp), (2, .ADD .t1 .t1 .a4)]

/-- Inner fold post-store ALU block (`0x830..0x835`, 6 B). -/
noncomputable def sgDeFoldPostOps : List (Nat × Operation) :=
  [(2, .ADDI .a1 .a1 (.int64 4)), (2, .ADDI .t2 .t2 (.int64 1)), (2, .ADDI .a2 .x0 (.int64 8))]

/-- Loop leakage of `.Ldem8` for `n` remaining limbs (`n = 8` down to `1`). -/
noncomputable def sgDeMacLoopLeak (dstCur dCur eCur : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    [.fetch 0x7a2#32 2, .load dCur .W32, .fetch 0x7a4#32 2, .load eCur .W32] ++
    aluBlockLeak 0#32 0x7a6 sgDeMacOps ++
    [.fetch 0x7d2#32 4, .store dstCur .W32] ++
    aluBlockLeak 0#32 0x7d6 sgDeMacPostOps ++
    [.fetch 0x7da#32 4, .branch (decide (k ≠ 0))] ++
    sgDeMacLoopLeak (dstCur + 4#32) (dCur + 4#32) (eCur + 4#32) k

/-- Leakage of one limb `idx ∈ {0..7}` inside `.Ldep_lp`. -/
noncomputable def sgDeFoldLimbLeak (ptr : BitVec 32) (idx : Nat) : LeakTrace 32 :=
  [.fetch 0x7f2#32 4, .fetch 0x7f6#32 2, .load ptr .W32] ++
  aluBlockLeak 0#32 0x7f8 sgDeFoldPreOps ++
  (if idx = 0 then
    [.fetch 0x802#32 4, .branch true] ++ aluBlockLeak 0#32 0x824 sgDeAddqOps
   else if idx = 7 then
    [.fetch 0x802#32 4, .branch false, .fetch 0x806#32 2, .fetch 0x808#32 4, .branch true] ++
    aluBlockLeak 0#32 0x824 sgDeAddqOps
   else if idx = 3 then
    [.fetch 0x802#32 4, .branch false, .fetch 0x806#32 2, .fetch 0x808#32 4, .branch false,
     .fetch 0x80c#32 2, .fetch 0x80e#32 4, .branch true] ++
    aluBlockLeak 0#32 0x818 sgDeSubqOps ++ [.fetch 0x822#32 2, .jump]
   else if idx = 6 then
    [.fetch 0x802#32 4, .branch false, .fetch 0x806#32 2, .fetch 0x808#32 4, .branch false,
     .fetch 0x80c#32 2, .fetch 0x80e#32 4, .branch false, .fetch 0x812#32 2,
     .fetch 0x814#32 4, .branch false] ++
    aluBlockLeak 0#32 0x818 sgDeSubqOps ++ [.fetch 0x822#32 2, .jump]
   else
    [.fetch 0x802#32 4, .branch false, .fetch 0x806#32 2, .fetch 0x808#32 4, .branch false,
     .fetch 0x80c#32 2, .fetch 0x80e#32 4, .branch false, .fetch 0x812#32 2,
     .fetch 0x814#32 4, .branch true]) ++
  [.fetch 0x82e#32 2, .store ptr .W32] ++
  aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
  [.fetch 0x836#32 4, .branch (decide (idx < 7))]

/-- Leakage of one complete 8-limb fold pass `.Ldep_fold`. -/
noncomputable def sgDeFoldPassLeak (dstPtr : BitVec 32) (cont : Bool) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x7e0 sgDeFoldInitOps ++
  sgDeFoldLimbLeak dstPtr 0 ++ sgDeFoldLimbLeak (dstPtr + 4#32) 1 ++
  sgDeFoldLimbLeak (dstPtr + 8#32) 2 ++ sgDeFoldLimbLeak (dstPtr + 12#32) 3 ++
  sgDeFoldLimbLeak (dstPtr + 16#32) 4 ++ sgDeFoldLimbLeak (dstPtr + 20#32) 5 ++
  sgDeFoldLimbLeak (dstPtr + 24#32) 6 ++ sgDeFoldLimbLeak (dstPtr + 28#32) 7 ++
  [.fetch 0x83a#32 2, .fetch 0x83c#32 2, .fetch 0x83e#32 4, .branch cont]

/-- Full `CtProfile.bao1x` leakage of `sg_update_de_p` (`0x79c..0x842`). -/
noncomputable def sgUpdateDePLeak (dstPtr dPtr ePtr ra : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x79c sgDeInitOps ++
  sgDeMacLoopLeak dstPtr dPtr ePtr 8 ++
  [.fetch 0x7de#32 2] ++
  sgDeFoldPassLeak dstPtr true ++
  sgDeFoldPassLeak dstPtr false ++
  [.fetch 0x842#32 2, .jalr (ra &&& ~~~1#32)]

/-! ## 2. Phase 1: `.Ldem8` 8-Limb MAC Loop -/

private theorem evalAluOps_sgDeMacA (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
       (4, .SLTU .a3 .a5 .a3)]
    rf'.get .a5 = rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4 ∧
    rf'.get .a3 = cond ((rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4).ult
      (rf.get .s1 * rf.get .a4)) 1#32 0#32 ∧
    rf'.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgDeMacB (rf : RegFile 32) :
    let lo := rf.get .a5 + rf.get .t0
    let rf' := evalAluOps rf
      [(2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0),
       (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
       (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)]
    rf'.get .a5 = lo ∧
    rf'.get .t0 = (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) + rf.get .a3 +
      cond (lo.ult (rf.get .t0)) 1#32 0#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a2 = rf.get .a2 + 4#32 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgDeMac (rf : RegFile 32) :
    let s0 := rf.get .s0
    let s1 := rf.get .s1
    let a3 := rf.get .a3
    let a4 := rf.get .a4
    let t0 := rf.get .t0
    let p := s0 * a3 + s1 * a4
    let c1 := cond (p.ult (s1 * a4)) 1#32 0#32
    let lo := p + t0
    let c2 := cond (lo.ult t0) 1#32 0#32
    let hi := t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4) + c1 + c2
    let rf' := evalAluOps rf sgDeMacOps
    rf'.get .a5 = lo ∧ rf'.get .t0 = hi ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧
    rf'.get .a2 = rf.get .a2 + 4#32 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .s0 = s0 ∧ rf'.get .s1 = s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  have hsp : sgDeMacOps =
      [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
       (4, .SLTU .a3 .a5 .a3)] ++
      [(2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0),
       (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
       (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)] := rfl
  rw [hsp, evalAluOps_append]
  have hA := evalAluOps_sgDeMacA rf
  dsimp only at hA
  have hB := evalAluOps_sgDeMacB (evalAluOps rf
      [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
       (4, .SLTU .a3 .a5 .a3)])
  dsimp only at hB
  exact ⟨by rw [hB.1, hA.1, hA.2.2.2.2.1],
    by rw [hB.2.1, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1],
    hB.2.2.1.trans hA.2.2.2.2.2.1, hB.2.2.2.1.trans hA.2.2.2.2.2.2.1,
    by rw [hB.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    hB.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Unified memory predicate for `.Ldem8` (`inplace = true` means `dst = e`). -/
noncomputable def sgDeMacMem (inplace : Bool) (dstCur dCur eCur : BitVec 32)
    (dstRest dRest eRest : List (BitVec 32)) : Mem 32 → Prop :=
  if inplace then
    wordsAt dstCur eRest ⋆ wordsAt dCur dRest
  else
    wordsAt dstCur dstRest ⋆ wordsAt dCur dRest ⋆ wordsAt eCur eRest

noncomputable def sgDeMacMemOut (inplace : Bool) (dstCur dCur eCur : BitVec 32)
    (out dRest eRest : List (BitVec 32)) : Mem 32 → Prop :=
  if inplace then
    wordsAt dstCur out ⋆ wordsAt dCur dRest
  else
    wordsAt dstCur out ⋆ wordsAt dCur dRest ⋆ wordsAt eCur eRest

private theorem sgDeMac_loop_spec (inplace : Bool) {s0v s1v : BitVec 32}
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (k : Nat), k < 8 →
      ∀ (dstCur dCur eCur t0v : BitVec 32)
        (dstRest dRest eRest : List (BitVec 32))
        (d : MachineData 32) (F : Mem 32 → Prop) (tr : LeakTrace 32),
        dstRest.length = k + 1 → dRest.length = k + 1 → eRest.length = k + 1 →
        (inplace = true → eCur = dstCur) →
        isAligned .W32 dstCur = true → isAligned .W32 dCur = true → isAligned .W32 eCur = true →
        t0v.toInt.natAbs ≤ 2 ^ 30 →
        d.regs.get .t2 = dstCur → d.regs.get .a1 = dCur → d.regs.get .a2 = eCur →
        d.regs.get .t1 = BitVec.ofNat 32 (k + 1) → d.regs.get .t0 = t0v →
        d.regs.get .s0 = s0v → d.regs.get .s1 = s1v →
        (d.dmem =⋆ sgDeMacMem inplace dstCur dCur eCur dstRest dRest eRest ⋆ F) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
          (fun st =>
            st.ms.pc = pcAt 0#32 0x7de ∧
            st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
            st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
            st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
            (∃ (out : List (BitVec 32)) (q : BitVec 32),
              out.length = k + 1 ∧ st.ms.data.regs.get .t0 = q ∧ q.toInt.natAbs ≤ 2 ^ 30 ∧
              (evalWords32 out : Int) + 2 ^ (32 * (k + 1)) * q.toInt =
                s0v.toInt * (evalWords32 dRest : Int) + s1v.toInt * (evalWords32 eRest : Int) +
                t0v.toInt ∧
              (st.ms.data.dmem =⋆ sgDeMacMemOut inplace dstCur dCur eCur out dRest eRest ⋆ F)) ∧
            st.leak = tr ++ sgDeMacLoopLeak dstCur dCur eCur (k + 1))
          ⟨⟨d, pcAt 0#32 0x7a2⟩, tr⟩ := by
  have hdLw1 : decodeAt ecdhImg 0x7a2 = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  have hdLw2 : decodeAt ecdhImg 0x7a4 = some (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  have hdSw : decodeAt ecdhImg 0x7d2 = some (4, ⟨.SW .a5 ⟨.t2, .int64 0⟩⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  have hdBne : decodeAt ecdhImg 0x7da = some (4, ⟨.BNE .t1 .x0 (.int64 (-56))⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  have hPostLen : (bioSliceHws p256_ecdh_1core 0x7d6 0x7da).length * 2 = 4 := by decide
  have hPostBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x7d6 0x7da) 0
      sgDeMacPostOps.length = some sgDeMacPostOps := by decide +kernel
  have hpost : ∀ rf : RegFile 32,
      let rf' := evalAluOps rf sgDeMacPostOps
      rf'.get .t2 = rf.get .t2 + 4#32 ∧
      rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
      rf'.get .t0 = rf.get .t0 ∧ rf'.get .a0 = rf.get .a0 ∧
      rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
      rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
      rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := fun rf => by
    dsimp only [sgDeMacPostOps, evalAluOps, evalAluOp32]
    have h4 : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide
    rw [h4]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      and_self]
  intro k
  induction k with
  | zero =>
    intro _ dstCur dCur eCur t0v dstRest dRest eRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
    match dstRest, dRest, eRest, hdLen, hfLen, hgLen with
    | [ow], [dw], [ew], _, _, _ =>
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
      have hlwD : dm =⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec ew).At dstCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec ew).At eCur) ⋆ Eq ∅ ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := dw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw1
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hlwD)
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hfAl) ?_
      have hlwE : dm =⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec dw).At dCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec dw).At dCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F) := by
        cases inplace with
        | true => rw [hinp rfl]; simp only [↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := ew)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw2
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hlwE)
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2,
          BitVec.add_zero]; exact hgAl) ?_
      refine sgDe_mac_step fun rfM hrfM => ?_
      let rf0 := (rf.set .a3 dw).set .a4 ew
      have hm := evalAluOps_sgDeMac rf0
      rw [← hrfM] at hm
      have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = dw ∧ rf0.get .a4 = ew ∧
          rf0.get .t0 = t0v ∧ rf0.get .t1 = 1#32 ∧ rf0.get .t2 = dstCur ∧
          rf0.get .a0 = rf.get .a0 ∧ rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
        refine ⟨by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
          RegFile.get_set_same _ (by decide) _,
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩
      have hswPre : dm =⋆ Eq ((UInt32.ofBitVec (if inplace then ew else ow)).At dstCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec dw).At dCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec dw).At dCur) ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
            Eq ∅ ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .a5) (rs1 := .t2)
        (old := if inplace then ew else ow)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSw
        (by dsimp only; rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hswPre)
        (by dsimp only; rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hdAl)
        fun dm1 hdm1 => ?_
      rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero] at hdm1
      refine ecdh_aluBlock_step (byteLen := 4) sgDeMacPostOps
        (by decide) (by decide) hPostLen hPostBlk ?_
      have hpc7da : 0x7d2 + 4 + blockByteSize sgDeMacPostOps = 0x7da := rfl
      rw [hpc7da]
      let rfP := evalAluOps rfM sgDeMacPostOps
      have hp := hpost rfM
      have ht10 : rfP.get .t1 = 0#32 := by
        rw [hp.2.1, hm.2.2.2.2.2.1, hrf0.2.2.2.2.2.1]
        decide
      have hbneF : (rfP.get .t1 != rfP.get .x0) = false := by
        rw [ht10, RegFile.get_x0]
        decide
      refine reloc_bne_step (off := 0x7da) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -56)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBne
        (fun h => by rw [hbneF] at h; cases h) (fun h => by rw [hbneF] at h; cases h)
        (fun h => by rw [hbneF] at h; cases h) ?_
      dsimp only
      rw [hbneF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmac := bv32_mac2_step_exact (s0 := s0v) (s1 := s1v) (a3 := dw) (a4 := ew) (t0 := t0v)
        huv ht0B
      refine .done _ ⟨rfl,
        hp.2.2.2.1.trans (hm.2.2.1.trans hrf0.2.2.2.2.2.2.2.1),
        hp.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.1.trans hrf0.1),
        hp.2.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.2.1.trans hrf0.2.1),
        hp.2.2.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.1),
        hp.2.2.2.2.2.2.2.2.2.trans (hm.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2),
        ⟨[rfM.get .a5], rfM.get .t0, rfl, hp.2.2.1,
          by rw [hm.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]; exact hmac.2,
          by rw [evalWords32_cons, evalWords32_nil, evalWords32_cons, evalWords32_nil,
               evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
               hm.1, hm.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
             exact hmac.1,
          by cases inplace <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut,
              wordsAt] at hdm1 ⊢; ecancel)⟩, ?_⟩
      dsimp only
      rw [ha1, RegFile.get_set_of_ne _ (by decide), ha2,
        hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]
      dsimp only [sgDeMacLoopLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
        BitVec.add_zero]
      rfl
  | succ j ih =>
    intro hlt dstCur dCur eCur t0v dstRest dRest eRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
    match dstRest, dRest, eRest, hdLen, hfLen, hgLen with
    | ow :: or, dw :: dr, ew :: er, hor, hdr, her =>
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
      have hlwD : dm =⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec ew).At dstCur) ⋆ wordsAt (dstCur + 4#32) er ⋆
            wordsAt (dCur + 4#32) dr ⋆ F
           else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ wordsAt (dstCur + 4#32) or ⋆
            wordsAt (dCur + 4#32) dr ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
            wordsAt (eCur + 4#32) er ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := dw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw1
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hlwD)
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hfAl) ?_
      have hlwE : dm =⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
          (if inplace then wordsAt (dstCur + 4#32) er ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
            wordsAt (dCur + 4#32) dr ⋆ F
           else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ wordsAt (dstCur + 4#32) or ⋆
            Eq ((UInt32.ofBitVec dw).At dCur) ⋆ wordsAt (dCur + 4#32) dr ⋆
            wordsAt (eCur + 4#32) er ⋆ F) := by
        cases inplace with
        | true => rw [hinp rfl]; simp only [↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := ew)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw2
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hlwE)
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2,
          BitVec.add_zero]; exact hgAl) ?_
      refine sgDe_mac_step fun rfM hrfM => ?_
      let rf0 := (rf.set .a3 dw).set .a4 ew
      have hm := evalAluOps_sgDeMac rf0
      rw [← hrfM] at hm
      have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = dw ∧ rf0.get .a4 = ew ∧
          rf0.get .t0 = t0v ∧ rf0.get .t1 = BitVec.ofNat 32 (j + 2) ∧ rf0.get .t2 = dstCur ∧
          rf0.get .a0 = rf.get .a0 ∧ rf0.get .a1 = dCur ∧ rf0.get .a2 = eCur ∧
          rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
        refine ⟨by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
          RegFile.get_set_same _ (by decide) _,
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩
      have hswPre : dm =⋆ Eq ((UInt32.ofBitVec (if inplace then ew else ow)).At dstCur) ⋆
          (if inplace then wordsAt (dstCur + 4#32) er ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
            wordsAt (dCur + 4#32) dr ⋆ F
           else wordsAt (dstCur + 4#32) or ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
            wordsAt (dCur + 4#32) dr ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
            wordsAt (eCur + 4#32) er ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .a5) (rs1 := .t2)
        (old := if inplace then ew else ow)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSw
        (by dsimp only; rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hswPre)
        (by dsimp only; rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hdAl)
        fun dm1 hdm1 => ?_
      rw [hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero] at hdm1
      refine ecdh_aluBlock_step (byteLen := 4) sgDeMacPostOps
        (by decide) (by decide) hPostLen hPostBlk ?_
      have hpc7da : 0x7d2 + 4 + blockByteSize sgDeMacPostOps = 0x7da := rfl
      rw [hpc7da]
      let rfP := evalAluOps rfM sgDeMacPostOps
      have hp := hpost rfM
      have ht1Next : rfP.get .t1 = BitVec.ofNat 32 (j + 1) := by
        rw [hp.2.1, hm.2.2.2.2.2.1, hrf0.2.2.2.2.2.1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hbneT : (rfP.get .t1 != rfP.get .x0) = true := by
        rw [ht1Next, RegFile.get_x0, bne_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at this
        omega
      refine reloc_bne_step (off := 0x7da) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -56)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBne
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbneT]
      simp only [↓reduceIte]
      have hpcBack : pcAt 0#32 (((0x7da : Nat) : Int) + (-56 : Int64).toInt).toNat =
          pcAt 0#32 0x7a2 := by unfold pcAt; decide
      rw [hpcBack]
      have hmac := bv32_mac2_step_exact (s0 := s0v) (s1 := s1v) (a3 := dw) (a4 := ew) (t0 := t0v)
        huv ht0B
      let Fnext : Mem 32 → Prop :=
        if inplace then
          Eq ((UInt32.ofBitVec (rfM.get .a5)).At dstCur) ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆ F
        else
          Eq ((UInt32.ofBitVec (rfM.get .a5)).At dstCur) ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
          Eq ((UInt32.ofBitVec ew).At eCur) ⋆ F
      have hmemNext : dm1 =⋆ sgDeMacMem inplace (dstCur + 4#32) (dCur + 4#32) (eCur + 4#32)
          or dr er ⋆ Fnext := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, Fnext] at hdm1 ⊢; ecancel)
      refine eventually_trans _ _ _ _
        (ih (by omega) (dstCur + 4#32) (dCur + 4#32) (eCur + 4#32) (rfM.get .t0) or dr er
          ⟨rfP, dm1, csrs⟩ Fnext _ (Nat.succ.inj hor) (Nat.succ.inj hdr) (Nat.succ.inj her)
          (fun hi => by rw [hinp hi])
          (isAligned32_add_const hdAl 4 (by decide))
          (isAligned32_add_const hfAl 4 (by decide))
          (isAligned32_add_const hgAl 4 (by decide))
          (by rw [hm.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]; exact hmac.2)
          (by rw [hp.1, hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1])
          (by rw [hp.2.2.2.2.1, hm.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.1])
          (by rw [hp.2.2.2.2.2.1, hm.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.2.1])
          ht1Next hp.2.2.1
          (by rw [hp.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hrf0.1])
          (by rw [hp.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hrf0.2.1])
          hmemNext)
        fun st ⟨hpc, ha0f, hs0f, hs1f, hspf, hraf, ⟨outR, q, houtLen, hqEq, hqB, hvalEq, hdmf⟩,
          hlkf⟩ => ?_
      have hloHi : ((rfM.get .a5).toNat : Int) + 2 ^ 32 * (rfM.get .t0).toInt =
          s0v.toInt * (dw.toNat : Int) + s1v.toInt * (ew.toNat : Int) + t0v.toInt := by
        rw [hm.1, hm.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
        exact hmac.1
      refine .done _ ⟨hpc,
        ha0f.trans (hp.2.2.2.1.trans (hm.2.2.1.trans hrf0.2.2.2.2.2.2.2.1)),
        hs0f, hs1f,
        hspf.trans (hp.2.2.2.2.2.2.2.2.1.trans
          (hm.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.2.2.1)),
        hraf.trans (hp.2.2.2.2.2.2.2.2.2.trans
          (hm.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2.2.2)),
        ⟨rfM.get .a5 :: outR, q, by simp [houtLen], hqEq, hqB, ?_, ?_⟩, ?_⟩
      · rw [evalWords32_cons, evalWords32_cons, evalWords32_cons]
        have hpow : (2 : Int) ^ (32 * (j + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (j + 1)) := by
          rw [show 32 * (j + 1 + 1) = 32 + 32 * (j + 1) by omega, Int.pow_add]
        rw [hpow]
        simp only [Int.natCast_add, Int.natCast_mul]
        grind
      · cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut, Fnext,
            wordsAt] at hdmf ⊢; ecancel)
      · rw [hlkf, ha1, RegFile.get_set_of_ne _ (by decide), ha2,
          hm.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]
        dsimp only [sgDeMacLoopLeak]
        simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
          BitVec.add_zero]
        rfl

/-! ## 3. Phase 2: `.Ldep_fold` 2-Pass P-256 Fold -/

/-- Exact signed coefficient of `q` at limb `idx ∈ {0..7}` of
`p256Delta = 1 - 2^96 - 2^192 + 2^224`. -/
noncomputable def sgDeCoeff (idx : Nat) : Int :=
  if idx = 0 ∨ idx = 7 then 1 else if idx = 3 ∨ idx = 6 then -1 else 0

private theorem sgDeFold_hdLw : decodeAt ecdhImg 0x7f6 = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdBeq0 : decodeAt ecdhImg 0x802 = some (4, ⟨.BEQ .t2 .x0 (.int64 34)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdBeq7 : decodeAt ecdhImg 0x808 = some (4, ⟨.BEQ .t2 .a2 (.int64 28)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdBeq3 : decodeAt ecdhImg 0x80e = some (4, ⟨.BEQ .t2 .a2 (.int64 10)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdBne6 : decodeAt ecdhImg 0x814 = some (4, ⟨.BNE .t2 .a2 (.int64 26)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdJ : decodeAt ecdhImg 0x822 = some (2, ⟨.JAL .x0 (.int64 12)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdSw : decodeAt ecdhImg 0x82e = some (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hdBne8 :
    decodeAt ecdhImg 0x836 = some (4, ⟨.BNE .t2 .a2 (.int64 (-68))⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgDeFold_hSraLen : (bioSliceHws p256_ecdh_1core 0x7f2 0x7f6).length * 2 = 4 := by
  decide
private theorem sgDeFold_hSraBlk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x7f2 0x7f6) 0 1 =
      some [(4, .SRAI .a2 .t1 31)] := by decide +kernel
private theorem sgDeFold_hPreLen : (bioSliceHws p256_ecdh_1core 0x7f8 0x802).length * 2 = 10 := by
  decide
private theorem sgDeFold_hPreBlk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x7f8 0x802) 0 sgDeFoldPreOps.length =
      some sgDeFoldPreOps := by decide +kernel
private theorem sgDeFold_hSubLen : (bioSliceHws p256_ecdh_1core 0x818 0x822).length * 2 = 10 := by
  decide
private theorem sgDeFold_hSubBlk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x818 0x822) 0 sgDeSubqOps.length =
      some sgDeSubqOps := by decide +kernel
private theorem sgDeFold_hAddLen : (bioSliceHws p256_ecdh_1core 0x824 0x82e).length * 2 = 10 := by
  decide
private theorem sgDeFold_hAddBlk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x824 0x82e) 0 sgDeAddqOps.length =
      some sgDeAddqOps := by decide +kernel
private theorem sgDeFold_hPostLen : (bioSliceHws p256_ecdh_1core 0x830 0x836).length * 2 = 6 := by
  decide
private theorem sgDeFold_hPostBlk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x830 0x836) 0 sgDeFoldPostOps.length =
      some sgDeFoldPostOps := by decide +kernel
private theorem sgDeFold_hLi7Len : (bioSliceHws p256_ecdh_1core 0x806 0x808).length * 2 = 2 := by
  decide
private theorem sgDeFold_hLi7Blk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x806 0x808) 0 1 =
      some [(2, .ADDI .a2 .x0 (.int64 7))] := by decide +kernel
private theorem sgDeFold_hLi3Len : (bioSliceHws p256_ecdh_1core 0x80c 0x80e).length * 2 = 2 := by
  decide
private theorem sgDeFold_hLi3Blk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x80c 0x80e) 0 1 =
      some [(2, .ADDI .a2 .x0 (.int64 3))] := by decide +kernel
private theorem sgDeFold_hLi6Len : (bioSliceHws p256_ecdh_1core 0x812 0x814).length * 2 = 2 := by
  decide
private theorem sgDeFold_hLi6Blk :
    decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x812 0x814) 0 1 =
      some [(2, .ADDI .a2 .x0 (.int64 6))] := by decide +kernel

private theorem sgDeFold_limb_spec {idx : Nat} {ptr w q t1v : BitVec 32}
    {d : MachineData 32} {F : Mem 32 → Prop} {tr : LeakTrace 32}
    (hidx : idx < 8) (hpAl : isAligned .W32 ptr = true)
    (hqB : q.toInt.natAbs ≤ 2 ^ 30) (ht1B : t1v.toInt.natAbs ≤ 2)
    (ha1 : d.regs.get .a1 = ptr) (ht0 : d.regs.get .t0 = q)
    (hgp : d.regs.get .gp = q.sshiftRight 31)
    (ha5 : d.regs.get .a5 = 0#32 - q) (htp : d.regs.get .tp = (0#32 - q).sshiftRight 31)
    (ht1 : d.regs.get .t1 = t1v) (ht2 : d.regs.get .t2 = BitVec.ofNat 32 idx)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec w).At ptr) ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = (if idx < 7 then pcAt 0#32 0x7f2 else pcAt 0#32 0x83a) ∧
        st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .a1 = ptr + 4#32 ∧
        st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
        st.ms.data.regs.get .a5 = 0#32 - q ∧
        st.ms.data.regs.get .tp = (0#32 - q).sshiftRight 31 ∧
        st.ms.data.regs.get .t2 = BitVec.ofNat 32 (idx + 1) ∧
        st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.ms.data.regs.get .s0 = d.regs.get .s0 ∧ st.ms.data.regs.get .s1 = d.regs.get .s1 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ (w' t1' : BitVec 32),
          st.ms.data.regs.get .t1 = t1' ∧ t1'.toInt.natAbs ≤ 2 ∧
          (w'.toNat : Int) + 2 ^ 32 * t1'.toInt =
            (w.toNat : Int) + t1v.toInt + sgDeCoeff idx * q.toInt ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec w').At ptr) ⋆ F)) ∧
        st.leak = tr ++ sgDeFoldLimbLeak ptr idx)
      ⟨⟨d, pcAt 0#32 0x7f2⟩, tr⟩ := by
  have hdLw := sgDeFold_hdLw; have hdBeq0 := sgDeFold_hdBeq0; have hdBeq7 := sgDeFold_hdBeq7
  have hdBeq3 := sgDeFold_hdBeq3; have hdBne6 := sgDeFold_hdBne6; have hdJ := sgDeFold_hdJ
  have hdSw := sgDeFold_hdSw; have hdBne8 := sgDeFold_hdBne8
  have hSraLen := sgDeFold_hSraLen; have hSraBlk := sgDeFold_hSraBlk
  have hPreLen := sgDeFold_hPreLen; have hPreBlk := sgDeFold_hPreBlk
  have hSubLen := sgDeFold_hSubLen; have hSubBlk := sgDeFold_hSubBlk
  have hAddLen := sgDeFold_hAddLen; have hAddBlk := sgDeFold_hAddBlk
  have hPostLen := sgDeFold_hPostLen; have hPostBlk := sgDeFold_hPostBlk
  have hLi7Len := sgDeFold_hLi7Len; have hLi7Blk := sgDeFold_hLi7Blk
  have hLi3Len := sgDeFold_hLi3Len; have hLi3Blk := sgDeFold_hLi3Blk
  have hLi6Len := sgDeFold_hLi6Len; have hLi6Blk := sgDeFold_hLi6Blk
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only at ha1 ht0 hgp ha5 htp ht1 ht2 hmem
  have hPre : ∀ r : RegFile 32,
      let r1 := evalAluOps ((evalAluOps r [(4, .SRAI .a2 .t1 31)]).set .a3 w) sgDeFoldPreOps
      r1.get .a3 = w + r.get .t1 ∧
      r1.get .t1 = (r.get .t1).sshiftRight 31 + cond ((w + r.get .t1).ult (r.get .t1)) 1#32 0#32 ∧
      r1.get .a0 = r.get .a0 ∧ r1.get .a1 = r.get .a1 ∧ r1.get .t0 = r.get .t0 ∧
      r1.get .gp = r.get .gp ∧ r1.get .a5 = r.get .a5 ∧ r1.get .tp = r.get .tp ∧
      r1.get .t2 = r.get .t2 ∧ r1.get .x27 = r.get .x27 ∧
      r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAddQ : ∀ r : RegFile 32,
      let r1 := evalAluOps r sgDeAddqOps
      r1.get .a3 = r.get .a3 + r.get .t0 ∧
      r1.get .t1 =
        r.get .t1 + r.get .gp + cond ((r.get .a3 + r.get .t0).ult (r.get .t0)) 1#32 0#32 ∧
      r1.get .a0 = r.get .a0 ∧ r1.get .a1 = r.get .a1 ∧ r1.get .t0 = r.get .t0 ∧
      r1.get .gp = r.get .gp ∧ r1.get .a5 = r.get .a5 ∧ r1.get .tp = r.get .tp ∧
      r1.get .t2 = r.get .t2 ∧ r1.get .x27 = r.get .x27 ∧
      r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSubQ : ∀ r : RegFile 32,
      let r1 := evalAluOps r sgDeSubqOps
      r1.get .a3 = r.get .a3 + r.get .a5 ∧
      r1.get .t1 =
        r.get .t1 + r.get .tp + cond ((r.get .a3 + r.get .a5).ult (r.get .a5)) 1#32 0#32 ∧
      r1.get .a0 = r.get .a0 ∧ r1.get .a1 = r.get .a1 ∧ r1.get .t0 = r.get .t0 ∧
      r1.get .gp = r.get .gp ∧ r1.get .a5 = r.get .a5 ∧ r1.get .tp = r.get .tp ∧
      r1.get .t2 = r.get .t2 ∧ r1.get .x27 = r.get .x27 ∧
      r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPost : ∀ r : RegFile 32,
      let r1 := evalAluOps r sgDeFoldPostOps
      r1.get .a1 = r.get .a1 + 4#32 ∧ r1.get .t2 = r.get .t2 + 1#32 ∧ r1.get .a2 = 8#32 ∧
      r1.get .t1 = r.get .t1 ∧ r1.get .a0 = r.get .a0 ∧ r1.get .t0 = r.get .t0 ∧
      r1.get .gp = r.get .gp ∧ r1.get .a5 = r.get .a5 ∧ r1.get .tp = r.get .tp ∧
      r1.get .x27 = r.get .x27 ∧ r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let post : MachineStateCT 32 → Prop := fun st =>
    st.ms.pc = (if idx < 7 then pcAt 0#32 0x7f2 else pcAt 0#32 0x83a) ∧
    st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .a1 = ptr + 4#32 ∧
    st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
    st.ms.data.regs.get .a5 = 0#32 - q ∧
    st.ms.data.regs.get .tp = (0#32 - q).sshiftRight 31 ∧
    st.ms.data.regs.get .t2 = BitVec.ofNat 32 (idx + 1) ∧
    st.ms.data.regs.get .x27 = rf.get .x27 ∧
    st.ms.data.regs.get .s0 = rf.get .s0 ∧ st.ms.data.regs.get .s1 = rf.get .s1 ∧
    st.ms.data.regs.get .sp = rf.get .sp ∧ st.ms.data.regs.get .ra = rf.get .ra ∧
    (∃ (w' t1' : BitVec 32),
      st.ms.data.regs.get .t1 = t1' ∧ t1'.toInt.natAbs ≤ 2 ∧
      (w'.toNat : Int) + 2 ^ 32 * t1'.toInt =
        (w.toNat : Int) + t1v.toInt + sgDeCoeff idx * q.toInt ∧
      (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec w').At ptr) ⋆ F)) ∧
    st.leak = tr ++ sgDeFoldLimbLeak ptr idx
  have htail : ∀ (rJ : RegFile 32) (trJ : LeakTrace 32),
      rJ.get .a0 = rf.get .a0 → rJ.get .a1 = ptr → rJ.get .t0 = q →
      rJ.get .gp = q.sshiftRight 31 → rJ.get .a5 = 0#32 - q →
      rJ.get .tp = (0#32 - q).sshiftRight 31 → rJ.get .t2 = BitVec.ofNat 32 idx →
      rJ.get .x27 = rf.get .x27 → rJ.get .s0 = rf.get .s0 → rJ.get .s1 = rf.get .s1 →
      rJ.get .sp = rf.get .sp → rJ.get .ra = rf.get .ra →
      (rJ.get .t1).toInt.natAbs ≤ 2 →
      ((rJ.get .a3).toNat : Int) + 2 ^ 32 * (rJ.get .t1).toInt =
        (w.toNat : Int) + t1v.toInt + sgDeCoeff idx * q.toInt →
      trJ ++ [.fetch 0x82e#32 2, .store ptr .W32] ++ aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rJ, dm, csrs⟩, pcAt 0#32 0x82e⟩, trJ⟩ := by
    intro rJ trJ hJa0 hJa1 hJt0 hJgp hJa5 hJtp hJt2 hJx27 hJs0 hJs1 hJsp hJra hJt1B hJeq hJtr
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a1) (old := w)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSw
      (by dsimp only; rw [hJa1, BitVec.add_zero]; exact hmem)
      (by dsimp only; rw [hJa1, BitVec.add_zero]; exact hpAl) fun dm1 hdm1 => ?_
    rw [hJa1, BitVec.add_zero] at hdm1
    refine ecdh_aluBlock_step (byteLen := 6) sgDeFoldPostOps
      (by decide) (by decide) hPostLen hPostBlk ?_
    have hpc836 : 0x82e + 2 + blockByteSize sgDeFoldPostOps = 0x836 := rfl
    rw [hpc836]
    let rP := evalAluOps rJ sgDeFoldPostOps
    have hpo := hPost rJ
    have ht2n : rP.get .t2 = BitVec.ofNat 32 (idx + 1) := by
      rw [hpo.2.1, hJt2]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbne : (rP.get .t2 != rP.get .a2) = decide (idx < 7) := by
      rw [ht2n, hpo.2.2.1]
      rcases (by
        omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine reloc_bne_step (off := 0x836) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := -68)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBne8
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbne]
    refine .done _ ⟨?_,
      hpo.2.2.2.2.1.trans hJa0, by rw [hpo.1, hJa1],
      hpo.2.2.2.2.2.1.trans hJt0, hpo.2.2.2.2.2.2.1.trans hJgp,
      hpo.2.2.2.2.2.2.2.1.trans hJa5, hpo.2.2.2.2.2.2.2.2.1.trans hJtp, ht2n,
      hpo.2.2.2.2.2.2.2.2.2.1.trans hJx27, hpo.2.2.2.2.2.2.2.2.2.2.1.trans hJs0,
      hpo.2.2.2.2.2.2.2.2.2.2.2.1.trans hJs1, hpo.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hJsp,
      hpo.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hJra,
      ⟨rJ.get .a3, rJ.get .t1, hpo.2.2.2.1, hJt1B, hJeq, hdm1⟩, ?_⟩
    · by_cases h7 : idx < 7
      · rw [ite_eq_left h7, show decide (idx < 7) = true from decide_eq_true h7]
        simp only [↓reduceIte]; unfold pcAt; decide
      · rw [ite_eq_right h7, show decide (idx < 7) = false from decide_eq_false h7]
        simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hJa1, BitVec.add_zero]
      rw [← hJtr]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .SRAI .a2 .t1 31)]
    (by decide) (by decide) hSraLen hSraBlk ?_
  have ha1_1 : (evalAluOps rf [(4, .SRAI .a2 .t1 31)]).get .a1 = ptr := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_of_ne _ (by decide), ha1]
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := w)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw
    (by dsimp only; rw [ha1_1, BitVec.add_zero]; exact hmem)
    (by dsimp only; rw [ha1_1, BitVec.add_zero]; exact hpAl) ?_
  refine ecdh_aluBlock_step (byteLen := 10) sgDeFoldPreOps
    (by decide) (by decide) hPreLen hPreBlk ?_
  have hpc802 : 0x7f2 + blockByteSize [(4, .SRAI .a2 .t1 31)] + 2 +
      blockByteSize sgDeFoldPreOps = 0x802 := rfl
  rw [hpc802]
  let rf1 := evalAluOps ((evalAluOps rf [(4, .SRAI .a2 .t1 31)]).set .a3 w) sgDeFoldPreOps
  have hp1 := hPre rf
  have hsc := bv32_add_sc_exact (w := w) (t1 := t1v) ht1B
  have hnegQ : (0#32 - q).toInt = -q.toInt := bv32_neg_toInt_of_abs hqB
  have hnegQB : (0#32 - q).toInt.natAbs ≤ 2 ^ 30 := by rw [hnegQ, Int.natAbs_neg]; exact hqB
  have hpreEq : ((rf1.get .a3).toNat : Int) + 2 ^ 32 * (rf1.get .t1).toInt =
      (w.toNat : Int) + t1v.toInt := by
    rw [hp1.1, hp1.2.1, ht1]; exact hsc.1
  have hpreT1B : (rf1.get .t1).toInt.natAbs ≤ 1 := by
    rw [hp1.2.1, ht1]; exact hsc.2
  have hstepAdd : ∀ (rA : RegFile 32) (trA : LeakTrace 32),
      rA.get .a3 = rf1.get .a3 → rA.get .t1 = rf1.get .t1 →
      rA.get .a0 = rf.get .a0 → rA.get .a1 = ptr → rA.get .t0 = q →
      rA.get .gp = q.sshiftRight 31 → rA.get .a5 = 0#32 - q →
      rA.get .tp = (0#32 - q).sshiftRight 31 → rA.get .t2 = BitVec.ofNat 32 idx →
      rA.get .x27 = rf.get .x27 → rA.get .s0 = rf.get .s0 → rA.get .s1 = rf.get .s1 →
      rA.get .sp = rf.get .sp → rA.get .ra = rf.get .ra →
      sgDeCoeff idx = 1 →
      trA ++ aluBlockLeak 0#32 0x824 sgDeAddqOps ++ [.fetch 0x82e#32 2, .store ptr .W32] ++
        aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rA, dm, csrs⟩, pcAt 0#32 0x824⟩, trA⟩ := by
    intro rA trA hAa3 hAt1 hAa0 hAa1 hAt0 hAgp hAa5 hAtp hAt2 hAx27 hAs0 hAs1 hAsp hAra hco htrA
    refine ecdh_aluBlock_step (byteLen := 10) sgDeAddqOps
      (by decide) (by decide) hAddLen hAddBlk ?_
    have hpc82e : 0x824 + blockByteSize sgDeAddqOps = 0x82e := rfl
    rw [hpc82e]
    have haq := hAddQ rA
    have hsq := bv32_add_sq_exact (a3 := rf1.get .a3) (t1 := rf1.get .t1) (q := q) hpreT1B hqB
    refine htail (evalAluOps rA sgDeAddqOps) _
      (haq.2.2.1.trans hAa0) (haq.2.2.2.1.trans hAa1) (haq.2.2.2.2.1.trans hAt0)
      (haq.2.2.2.2.2.1.trans hAgp) (haq.2.2.2.2.2.2.1.trans hAa5)
      (haq.2.2.2.2.2.2.2.1.trans hAtp) (haq.2.2.2.2.2.2.2.2.1.trans hAt2)
      (haq.2.2.2.2.2.2.2.2.2.1.trans hAx27) (haq.2.2.2.2.2.2.2.2.2.2.1.trans hAs0)
      (haq.2.2.2.2.2.2.2.2.2.2.2.1.trans hAs1) (haq.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hAsp)
      (haq.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hAra)
      (by rw [haq.2.1, hAa3, hAt1, hAt0, hAgp]; exact hsq.2)
      (by rw [haq.1, haq.2.1, hAa3, hAt1, hAt0, hAgp, hco, Int.one_mul]; omega)
      htrA
  have hstepSub : ∀ (rS : RegFile 32) (trS : LeakTrace 32),
      rS.get .a3 = rf1.get .a3 → rS.get .t1 = rf1.get .t1 →
      rS.get .a0 = rf.get .a0 → rS.get .a1 = ptr → rS.get .t0 = q →
      rS.get .gp = q.sshiftRight 31 → rS.get .a5 = 0#32 - q →
      rS.get .tp = (0#32 - q).sshiftRight 31 → rS.get .t2 = BitVec.ofNat 32 idx →
      rS.get .x27 = rf.get .x27 → rS.get .s0 = rf.get .s0 → rS.get .s1 = rf.get .s1 →
      rS.get .sp = rf.get .sp → rS.get .ra = rf.get .ra →
      sgDeCoeff idx = -1 →
      trS ++ aluBlockLeak 0#32 0x818 sgDeSubqOps ++ [.fetch 0x822#32 2, .jump] ++
        [.fetch 0x82e#32 2, .store ptr .W32] ++ aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rS, dm, csrs⟩, pcAt 0#32 0x818⟩, trS⟩ := by
    intro rS trS hSa3 hSt1 hSa0 hSa1 hSt0 hSgp hSa5 hStp hSt2 hSx27 hSs0 hSs1 hSsp hSra hco htrS
    refine ecdh_aluBlock_step (byteLen := 10) sgDeSubqOps
      (by decide) (by decide) hSubLen hSubBlk ?_
    have hpc822 : 0x818 + blockByteSize sgDeSubqOps = 0x822 := rfl
    rw [hpc822]
    refine reloc_jal_step (off := 0x822) (sz := 2) (rd := .x0) (delta := 12)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdJ
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    have hpc82e : pcAt 0#32 (((0x822 : Nat) : Int) + (12 : Int64).toInt).toNat =
        pcAt 0#32 0x82e := by unfold pcAt; decide
    rw [hpc82e]
    have hsu := hSubQ rS
    have hsq := bv32_add_sq_exact (a3 := rf1.get .a3) (t1 := rf1.get .t1) (q := 0#32 - q)
      hpreT1B hnegQB
    refine htail (evalAluOps rS sgDeSubqOps) _
      (hsu.2.2.1.trans hSa0) (hsu.2.2.2.1.trans hSa1) (hsu.2.2.2.2.1.trans hSt0)
      (hsu.2.2.2.2.2.1.trans hSgp) (hsu.2.2.2.2.2.2.1.trans hSa5)
      (hsu.2.2.2.2.2.2.2.1.trans hStp) (hsu.2.2.2.2.2.2.2.2.1.trans hSt2)
      (hsu.2.2.2.2.2.2.2.2.2.1.trans hSx27) (hsu.2.2.2.2.2.2.2.2.2.2.1.trans hSs0)
      (hsu.2.2.2.2.2.2.2.2.2.2.2.1.trans hSs1) (hsu.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSsp)
      (hsu.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hSra)
      (by rw [hsu.2.1, hSa3, hSt1, hSa5, hStp]; exact hsq.2)
      (by rw [hsu.1, hsu.2.1, hSa3, hSt1, hSa5, hStp, hco]; omega)
      (by rw [← htrS]; simp only [List.append_assoc, List.cons_append, List.nil_append,
        BitVec.zero_add])
  have hbeq0 : (rf1.get .t2 == rf1.get .x0) = decide (idx = 0) := by
    rw [hp1.2.2.2.2.2.2.2.2.1, ht2, RegFile.get_x0]
    rcases
      (by
        omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine reloc_beq_step (off := 0x802) (sz := 4) (rs1 := .t2) (rs2 := .x0) (delta := 34)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBeq0
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbeq0]
  by_cases hi0 : idx = 0
  · subst hi0
    simp only [decide_true, ↓reduceIte]
    have hpc824 : pcAt 0#32 (((0x802 : Nat) : Int) + (34 : Int64).toInt).toNat =
        pcAt 0#32 0x824 := by unfold pcAt; decide
    rw [hpc824]
    exact hstepAdd rf1 _ rfl rfl hp1.2.2.1 (hp1.2.2.2.1.trans ha1) (hp1.2.2.2.2.1.trans ht0)
      (hp1.2.2.2.2.2.1.trans hgp) (hp1.2.2.2.2.2.2.1.trans ha5) (hp1.2.2.2.2.2.2.2.1.trans htp)
      (hp1.2.2.2.2.2.2.2.2.1.trans ht2) hp1.2.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.2.1
      hp1.2.2.2.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.2.2.2.2
      rfl
        (by
          rw [ha1_1, BitVec.add_zero]
          dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
          simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
          rfl)
  · rw [show decide (idx = 0) = false from decide_eq_false hi0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 7))]
      (by decide) (by decide) hLi7Len hLi7Blk ?_
    have hpc808 : 0x802 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 7))] = 0x808 := rfl
    rw [hpc808]
    let rf2 := evalAluOps rf1 [(2, .ADDI .a2 .x0 (.int64 7))]
    have hrf2 : ∀ r : Reg, r ≠ .a2 → rf2.get r = rf1.get r := fun r hr => by
      dsimp only [rf2, evalAluOps, evalAluOp32]
      exact RegFile.get_set_of_ne _ hr.symm _
    have hbeq7 : (rf2.get .t2 == rf2.get .a2) = decide (idx = 7) := by
      rw [hrf2 .t2 (by decide), hp1.2.2.2.2.2.2.2.2.1, ht2]
      have ha2v : rf2.get .a2 = 7#32 := by
        dsimp only [rf2, evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
      rw [ha2v]
      rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine reloc_beq_step (off := 0x808) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 28)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBeq7
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbeq7]
    by_cases hi7 : idx = 7
    · subst hi7
      simp only [decide_true, ↓reduceIte]
      have hpc824 : pcAt 0#32 (((0x808 : Nat) : Int) + (28 : Int64).toInt).toNat =
          pcAt 0#32 0x824 := by unfold pcAt; decide
      rw [hpc824]
      exact hstepAdd rf2 _ (hrf2 .a3 (by decide)) (hrf2 .t1 (by decide))
        ((hrf2 .a0 (by decide)).trans hp1.2.2.1)
        ((hrf2 .a1 (by decide)).trans (hp1.2.2.2.1.trans ha1))
        ((hrf2 .t0 (by decide)).trans (hp1.2.2.2.2.1.trans ht0))
        ((hrf2 .gp (by decide)).trans (hp1.2.2.2.2.2.1.trans hgp))
        ((hrf2 .a5 (by decide)).trans (hp1.2.2.2.2.2.2.1.trans ha5))
        ((hrf2 .tp (by decide)).trans (hp1.2.2.2.2.2.2.2.1.trans htp))
        ((hrf2 .t2 (by decide)).trans (hp1.2.2.2.2.2.2.2.2.1.trans ht2))
        ((hrf2 .x27 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.1)
        ((hrf2 .s0 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.1)
        ((hrf2 .s1 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hrf2 .sp (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hrf2 .ra (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl
        (by rw [ha1_1, BitVec.add_zero]; dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
            simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]; rfl)
    · rw [show decide (idx = 7) = false from decide_eq_false hi7]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 3))]
        (by decide) (by decide) hLi3Len hLi3Blk ?_
      have hpc80e : 0x808 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 3))] = 0x80e := rfl
      rw [hpc80e]
      let rf3 := evalAluOps rf2 [(2, .ADDI .a2 .x0 (.int64 3))]
      have hrf3 : ∀ r : Reg, r ≠ .a2 → rf3.get r = rf1.get r := fun r hr => by
        dsimp only [rf3, evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ hr.symm]
        exact hrf2 r hr
      have hbeq3 : (rf3.get .t2 == rf3.get .a2) = decide (idx = 3) := by
        rw [hrf3 .t2 (by decide), hp1.2.2.2.2.2.2.2.2.1, ht2]
        have ha2v : rf3.get .a2 = 3#32 := by
          dsimp only [rf3, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
        rw [ha2v]
        rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine reloc_beq_step (off := 0x80e) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 10)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBeq3
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbeq3]
      by_cases hi3 : idx = 3
      · subst hi3
        simp only [decide_true, ↓reduceIte]
        have hpc818 : pcAt 0#32 (((0x80e : Nat) : Int) + (10 : Int64).toInt).toNat =
            pcAt 0#32 0x818 := by unfold pcAt; decide
        rw [hpc818]
        exact hstepSub rf3 _ (hrf3 .a3 (by decide)) (hrf3 .t1 (by decide))
          ((hrf3 .a0 (by decide)).trans hp1.2.2.1)
          ((hrf3 .a1 (by decide)).trans (hp1.2.2.2.1.trans ha1))
          ((hrf3 .t0 (by decide)).trans (hp1.2.2.2.2.1.trans ht0))
          ((hrf3 .gp (by decide)).trans (hp1.2.2.2.2.2.1.trans hgp))
          ((hrf3 .a5 (by decide)).trans (hp1.2.2.2.2.2.2.1.trans ha5))
          ((hrf3 .tp (by decide)).trans (hp1.2.2.2.2.2.2.2.1.trans htp))
          ((hrf3 .t2 (by decide)).trans (hp1.2.2.2.2.2.2.2.2.1.trans ht2))
          ((hrf3 .x27 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.1)
          ((hrf3 .s0 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.1)
          ((hrf3 .s1 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.1)
          ((hrf3 .sp (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.1)
          ((hrf3 .ra (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl
          (by rw [ha1_1, BitVec.add_zero]; dsimp only [sgDeFoldLimbLeak, aluBlockLeak,
            blockByteSize]
              simp only [List.append_assoc, List.cons_append, List.nil_append,
                BitVec.zero_add]; rfl)
      · rw [show decide (idx = 3) = false from decide_eq_false hi3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 6))]
          (by decide) (by decide) hLi6Len hLi6Blk ?_
        have hpc814 : 0x80e + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 6))] = 0x814 := rfl
        rw [hpc814]
        let rf4 := evalAluOps rf3 [(2, .ADDI .a2 .x0 (.int64 6))]
        have hrf4 : ∀ r : Reg, r ≠ .a2 → rf4.get r = rf1.get r := fun r hr => by
          dsimp only [rf4, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_of_ne _ hr.symm]
          exact hrf3 r hr
        have hbne6 : (rf4.get .t2 != rf4.get .a2) = decide (idx ≠ 6) := by
          rw [hrf4 .t2 (by decide), hp1.2.2.2.2.2.2.2.2.1, ht2]
          have ha2v : rf4.get .a2 = 6#32 := by
            dsimp only [rf4, evalAluOps, evalAluOp32]
            rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
          rw [ha2v]
          rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6) with
            rfl | rfl | rfl | rfl | rfl <;> decide
        refine reloc_bne_step (off := 0x814) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 26)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBne6
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only
        rw [hbne6]
        by_cases hi6 : idx = 6
        · subst hi6
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hstepSub rf4 _ (hrf4 .a3 (by decide)) (hrf4 .t1 (by decide))
            ((hrf4 .a0 (by decide)).trans hp1.2.2.1)
            ((hrf4 .a1 (by decide)).trans (hp1.2.2.2.1.trans ha1))
            ((hrf4 .t0 (by decide)).trans (hp1.2.2.2.2.1.trans ht0))
            ((hrf4 .gp (by decide)).trans (hp1.2.2.2.2.2.1.trans hgp))
            ((hrf4 .a5 (by decide)).trans (hp1.2.2.2.2.2.2.1.trans ha5))
            ((hrf4 .tp (by decide)).trans (hp1.2.2.2.2.2.2.2.1.trans htp))
            ((hrf4 .t2 (by decide)).trans (hp1.2.2.2.2.2.2.2.2.1.trans ht2))
            ((hrf4 .x27 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .s0 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .s1 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .sp (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .ra (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl
            (by rw [ha1_1, BitVec.add_zero]; dsimp only [sgDeFoldLimbLeak, aluBlockLeak,
              blockByteSize]
                simp only [List.append_assoc, List.cons_append, List.nil_append,
                  BitVec.zero_add]; rfl)
        · rw [show decide (idx ≠ 6) = true from decide_eq_true hi6]
          simp only [↓reduceIte]
          have hpc82e : pcAt 0#32 (((0x814 : Nat) : Int) + (26 : Int64).toInt).toNat =
              pcAt 0#32 0x82e := by unfold pcAt; decide
          rw [hpc82e]
          have hco0 : sgDeCoeff idx = 0 := by
            unfold sgDeCoeff
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          refine htail rf4 _
            ((hrf4 .a0 (by decide)).trans hp1.2.2.1)
            ((hrf4 .a1 (by decide)).trans (hp1.2.2.2.1.trans ha1))
            ((hrf4 .t0 (by decide)).trans (hp1.2.2.2.2.1.trans ht0))
            ((hrf4 .gp (by decide)).trans (hp1.2.2.2.2.2.1.trans hgp))
            ((hrf4 .a5 (by decide)).trans (hp1.2.2.2.2.2.2.1.trans ha5))
            ((hrf4 .tp (by decide)).trans (hp1.2.2.2.2.2.2.2.1.trans htp))
            ((hrf4 .t2 (by decide)).trans (hp1.2.2.2.2.2.2.2.2.1.trans ht2))
            ((hrf4 .x27 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .s0 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .s1 (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .sp (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.1)
            ((hrf4 .ra (by decide)).trans hp1.2.2.2.2.2.2.2.2.2.2.2.2.2)
            (by rw [hrf4 .t1 (by decide)]; omega)
            (by rw [hrf4 .a3 (by decide), hrf4 .t1 (by decide), hco0, Int.zero_mul, Int.add_zero]
                exact hpreEq)
            (by rw [ha1_1, BitVec.add_zero]
                dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
                rw [ite_eq_right hi0, ite_eq_right hi7, ite_eq_right hi3, ite_eq_right hi6]
                simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add])

private theorem sgDeFold_pass_spec {dstPtr q : BitVec 32} {rem : Nat}
    {cur : Fe8} {d : MachineData 32} {F : Mem 32 → Prop} {tr : LeakTrace 32}
    (hrem : rem = 1 ∨ rem = 2) (hdAl : isAligned .W32 dstPtr = true)
    (hqB : q.toInt.natAbs ≤ 2 ^ 30)
    (ha0 : d.regs.get .a0 = dstPtr) (ht0 : d.regs.get .t0 = q)
    (hx27 : d.regs.get .x27 = BitVec.ofNat 32 rem)
    (hmem : d.dmem =⋆ fe8At dstPtr cur ⋆ F) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = (if rem = 2 then pcAt 0#32 0x7e0 else pcAt 0#32 0x842) ∧
        st.ms.data.regs.get .a0 = dstPtr ∧
        st.ms.data.regs.get .x27 = BitVec.ofNat 32 (rem - 1) ∧
        st.ms.data.regs.get .s0 = d.regs.get .s0 ∧ st.ms.data.regs.get .s1 = d.regs.get .s1 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ (nxt : Fe8) (q' : BitVec 32),
          st.ms.data.regs.get .t0 = q' ∧ q'.toInt.natAbs ≤ 2 ∧
          (nxt.val : Int) + 2 ^ 256 * q'.toInt = (cur.val : Int) + q.toInt * (p256Delta : Int) ∧
          (st.ms.data.dmem =⋆ fe8At dstPtr nxt ⋆ F)) ∧
        st.leak = tr ++ sgDeFoldPassLeak dstPtr (decide (rem = 2)))
      ⟨⟨d, pcAt 0#32 0x7e0⟩, tr⟩ := by
  have hInitLen : (bioSliceHws p256_ecdh_1core 0x7e0 0x7f2).length * 2 = 18 := by decide
  have hInitBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x7e0 0x7f2) 0
      sgDeFoldInitOps.length = some sgDeFoldInitOps := by decide +kernel
  have hTailLen : (bioSliceHws p256_ecdh_1core 0x83a 0x83e).length * 2 = 4 := by decide
  have hTailBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0x83a 0x83e) 0 2 =
      some [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))] := by decide +kernel
  have hdBne : decodeAt ecdhImg 0x83e = some (4, ⟨.BNE .x27 .x0 (.int64 (-94))⟩) :=
    ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
  have hInit : ∀ r : RegFile 32,
      let r1 := evalAluOps r sgDeFoldInitOps
      r1.get .a0 = r.get .a0 ∧ r1.get .a1 = r.get .a0 ∧ r1.get .t0 = r.get .t0 ∧
      r1.get .gp = (r.get .t0).sshiftRight 31 ∧ r1.get .a5 = 0#32 - r.get .t0 ∧
      r1.get .tp = (0#32 - r.get .t0).sshiftRight 31 ∧
      r1.get .t1 = 0#32 ∧ r1.get .t2 = 0#32 ∧ r1.get .x27 = r.get .x27 ∧
      r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    dsimp only [sgDeFoldInitOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
    rw [BitVec.zero_add]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ecdh_aluBlock_step (byteLen := 18) sgDeFoldInitOps
    (by decide) (by decide) hInitLen hInitBlk ?_
  have hpc7f2 : 0x7e0 + blockByteSize sgDeFoldInitOps = 0x7f2 := rfl
  rw [hpc7f2]
  have hi := hInit d.regs
  rcases cur with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  dsimp only [fe8At] at hmem
  have hal : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (dstPtr + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned32_add_const hdAl k hk
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 0) (ptr := dstPtr) (w := l0)
    (q := q) (t1v := 0#32)
    (F := Eq ((UInt32.ofBitVec l1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec l2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec l3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec l4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec l5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) hdAl hqB (by decide)
    (hi.2.1.trans ha0) (hi.2.2.1.trans ht0) (hi.2.2.2.1.trans (by rw [ht0]))
    (hi.2.2.2.2.1.trans (by rw [ht0])) (hi.2.2.2.2.2.1.trans (by rw [ht0]))
    hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1 (by dsimp only; ecancel))
    fun st0 ⟨hpc0, ha00, ha10, ht00, hgp0, ha50, htp0, ht20, hx270, hs00, hs10, hsp0, hra0,
      ⟨w0, c1, hc1, hc1B, heq0, hdm0⟩, hlk0⟩ => ?_
  rcases st0 with ⟨⟨⟨rf0, dm0, csrs0⟩, pc0⟩, tr0⟩
  dsimp only at hpc0 ha00 ha10 ht00 hgp0 ha50 htp0 ht20 hx270 hs00 hs10 hsp0 hra0 hc1 hdm0 hlk0
  simp only [show (0 : Nat) < 7 by decide, ↓reduceIte] at hpc0; subst hpc0
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 1) (ptr := dstPtr + 4#32) (w := l1)
    (q := q) (t1v := c1)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec l2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec l3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec l4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec l5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 4 (by decide)) hqB hc1B
    ha10 ht00 hgp0 ha50 htp0 hc1 ht20 (by dsimp only; ecancel))
    fun st1 ⟨hpc1, ha01, ha11, ht01, hgp1, ha51, htp1, ht21, hx271, hs01, hs11, hsp1, hra1,
      ⟨w1, c2, hc2, hc2B, heq1, hdm1⟩, hlk1⟩ => ?_
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc1 ha01 ha11 ht01 hgp1 ha51 htp1 ht21 hx271 hs01 hs11 hsp1 hra1 hc2 hdm1 hlk1
  simp only [show (1 : Nat) < 7 by decide, ↓reduceIte] at hpc1; subst hpc1
  rw [BitVec.add_assoc, show (4#32 + 4#32 : BitVec 32) = 8#32 by decide] at ha11
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 2) (ptr := dstPtr + 8#32) (w := l2)
    (q := q) (t1v := c2)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec l3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec l4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec l5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 8 (by decide)) hqB hc2B
    ha11 ht01 hgp1 ha51 htp1 hc2 ht21 (by dsimp only; ecancel))
    fun st2 ⟨hpc2, ha02, ha12, ht02, hgp2, ha52, htp2, ht22, hx272, hs02, hs12, hsp2, hra2,
      ⟨w2, c3, hc3, hc3B, heq2, hdm2⟩, hlk2⟩ => ?_
  rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 ha02 ha12 ht02 hgp2 ha52 htp2 ht22 hx272 hs02 hs12 hsp2 hra2 hc3 hdm2 hlk2
  simp only [show (2 : Nat) < 7 by decide, ↓reduceIte] at hpc2; subst hpc2
  rw [BitVec.add_assoc, show (8#32 + 4#32 : BitVec 32) = 12#32 by decide] at ha12
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 3) (ptr := dstPtr + 12#32) (w := l3)
    (q := q) (t1v := c3)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec l4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec l5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 12 (by decide)) hqB hc3B
    ha12 ht02 hgp2 ha52 htp2 hc3 ht22 (by dsimp only; ecancel))
    fun st3 ⟨hpc3, ha03, ha13, ht03, hgp3, ha53, htp3, ht23, hx273, hs03, hs13, hsp3, hra3,
      ⟨w3, c4, hc4, hc4B, heq3, hdm3⟩, hlk3⟩ => ?_
  rcases st3 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc3 ha03 ha13 ht03 hgp3 ha53 htp3 ht23 hx273 hs03 hs13 hsp3 hra3 hc4 hdm3 hlk3
  simp only [show (3 : Nat) < 7 by decide, ↓reduceIte] at hpc3; subst hpc3
  rw [BitVec.add_assoc, show (12#32 + 4#32 : BitVec 32) = 16#32 by decide] at ha13
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 4) (ptr := dstPtr + 16#32) (w := l4)
    (q := q) (t1v := c4)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec l5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 16 (by decide)) hqB hc4B
    ha13 ht03 hgp3 ha53 htp3 hc4 ht23 (by dsimp only; ecancel))
    fun st4 ⟨hpc4, ha04, ha14, ht04, hgp4, ha54, htp4, ht24, hx274, hs04, hs14, hsp4, hra4,
      ⟨w4, c5, hc5, hc5B, heq4, hdm4⟩, hlk4⟩ => ?_
  rcases st4 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
  dsimp only at hpc4 ha04 ha14 ht04 hgp4 ha54 htp4 ht24 hx274 hs04 hs14 hsp4 hra4 hc5 hdm4 hlk4
  simp only [show (4 : Nat) < 7 by decide, ↓reduceIte] at hpc4; subst hpc4
  rw [BitVec.add_assoc, show (16#32 + 4#32 : BitVec 32) = 20#32 by decide] at ha14
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 5) (ptr := dstPtr + 20#32) (w := l5)
    (q := q) (t1v := c5)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec l6).At (dstPtr + 24#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 20 (by decide)) hqB hc5B
    ha14 ht04 hgp4 ha54 htp4 hc5 ht24 (by dsimp only; ecancel))
    fun st5 ⟨hpc5, ha05, ha15, ht05, hgp5, ha55, htp5, ht25, hx275, hs05, hs15, hsp5, hra5,
      ⟨w5, c6, hc6, hc6B, heq5, hdm5⟩, hlk5⟩ => ?_
  rcases st5 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
  dsimp only at hpc5 ha05 ha15 ht05 hgp5 ha55 htp5 ht25 hx275 hs05 hs15 hsp5 hra5 hc6 hdm5 hlk5
  simp only [show (5 : Nat) < 7 by decide, ↓reduceIte] at hpc5; subst hpc5
  rw [BitVec.add_assoc, show (20#32 + 4#32 : BitVec 32) = 24#32 by decide] at ha15
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 6) (ptr := dstPtr + 24#32) (w := l6)
    (q := q) (t1v := c6)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec l7).At (dstPtr + 28#32)) ⋆ F)
    (by decide) (hal 24 (by decide)) hqB hc6B
    ha15 ht05 hgp5 ha55 htp5 hc6 ht25 (by dsimp only; ecancel))
    fun st6 ⟨hpc6, ha06, ha16, ht06, hgp6, ha56, htp6, ht26, hx276, hs06, hs16, hsp6, hra6,
      ⟨w6, c7, hc7, hc7B, heq6, hdm6⟩, hlk6⟩ => ?_
  rcases st6 with ⟨⟨⟨rf6, dm6, csrs6⟩, pc6⟩, tr6⟩
  dsimp only at hpc6 ha06 ha16 ht06 hgp6 ha56 htp6 ht26 hx276 hs06 hs16 hsp6 hra6 hc7 hdm6 hlk6
  simp only [show (6 : Nat) < 7 by decide, ↓reduceIte] at hpc6; subst hpc6
  rw [BitVec.add_assoc, show (24#32 + 4#32 : BitVec 32) = 28#32 by decide] at ha16
  refine eventually_trans _ _ _ _ (sgDeFold_limb_spec (idx := 7) (ptr := dstPtr + 28#32) (w := l7)
    (q := q) (t1v := c7)
    (F := Eq ((UInt32.ofBitVec w0).At dstPtr) ⋆
      Eq ((UInt32.ofBitVec w1).At (dstPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (dstPtr + 8#32)) ⋆
      Eq ((UInt32.ofBitVec w3).At (dstPtr + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w4).At (dstPtr + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w5).At (dstPtr + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w6).At (dstPtr + 24#32)) ⋆ F)
    (by decide) (hal 28 (by decide)) hqB hc7B
    ha16 ht06 hgp6 ha56 htp6 hc7 ht26 (by dsimp only; ecancel))
    fun st7 ⟨hpc7, ha07, _, _, _, _, _, _, hx277, hs07, hs17, hsp7, hra7,
      ⟨w7, c8, hc8, hc8B, heq7, hdm7⟩, hlk7⟩ => ?_
  rcases st7 with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
  dsimp only at hpc7 ha07 hx277 hs07 hs17 hsp7 hra7 hc8 hdm7 hlk7
  simp only [show ¬((7 : Nat) < 7) by decide, ↓reduceIte] at hpc7; subst hpc7
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]
    (by decide) (by decide) hTailLen hTailBlk ?_
  have hpc83e : 0x83a + blockByteSize
      [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))] = 0x83e := rfl
  rw [hpc83e]
  let rfF := evalAluOps rf7 [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]
  have hfT : ∀ r : RegFile 32,
      let r1 := evalAluOps r [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]
      r1.get .t0 = r.get .t1 ∧ r1.get .x27 = r.get .x27 + (-1 : Int64).toBitVec.setWidth 32 ∧
      r1.get .a0 = r.get .a0 ∧ r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    cases r
    dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
    rw [BitVec.zero_add]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hft := hfT rf7
  have hx27_7 : rf7.get .x27 = BitVec.ofNat 32 rem :=
    hx277.trans (hx276.trans (hx275.trans (hx274.trans (hx273.trans
      (hx272.trans (hx271.trans (hx270.trans (hi.2.2.2.2.2.2.2.2.1.trans hx27))))))))
  have hx27F : rfF.get .x27 = BitVec.ofNat 32 (rem - 1) := by
    rw [hft.2.1, hx27_7]
    rcases hrem with rfl | rfl <;> decide
  have hbne : (rfF.get .x27 != rfF.get .x0) = decide (rem = 2) := by
    rw [hx27F, RegFile.get_x0]
    rcases hrem with rfl | rfl <;> decide
  refine reloc_bne_step (off := 0x83e) (sz := 4) (rs1 := .x27) (rs2 := .x0) (delta := -94)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBne
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbne]
  have htot : (Fe8.val ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ : Int) + 2 ^ 256 * c8.toInt =
      (Fe8.val ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ : Int) + q.toInt * (p256Delta : Int) := by
    dsimp only [Fe8.val, sgDeCoeff] at heq0 heq1 heq2 heq3 heq4 heq5 heq6 heq7 ⊢
    have hpd : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by
      have := p256Delta_formula; omega
    rw [hpd]
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  refine .done _ ⟨by
      rcases hrem with rfl | rfl
      · simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte, decide_false, Bool.false_eq_true]
      · simp only [↓reduceIte, decide_true]; unfold pcAt; decide,
    hft.2.2.1.trans (ha07.trans (ha06.trans (ha05.trans (ha04.trans (ha03.trans
      (ha02.trans (ha01.trans (ha00.trans (hi.1.trans ha0))))))))),
    hx27F,
    hft.2.2.2.1.trans (hs07.trans (hs06.trans (hs05.trans (hs04.trans (hs03.trans
      (hs02.trans (hs01.trans (hs00.trans hi.2.2.2.2.2.2.2.2.2.1)))))))),
    hft.2.2.2.2.1.trans (hs17.trans (hs16.trans (hs15.trans (hs14.trans (hs13.trans
      (hs12.trans (hs11.trans (hs10.trans hi.2.2.2.2.2.2.2.2.2.2.1)))))))),
    hft.2.2.2.2.2.1.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans
      (hsp2.trans (hsp1.trans (hsp0.trans hi.2.2.2.2.2.2.2.2.2.2.2.1)))))))),
    hft.2.2.2.2.2.2.trans (hra7.trans (hra6.trans (hra5.trans (hra4.trans (hra3.trans
      (hra2.trans (hra1.trans (hra0.trans hi.2.2.2.2.2.2.2.2.2.2.2.2)))))))),
    ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, c8, hft.1.trans hc8, hc8B, htot,
      by dsimp only [fe8At]; ecancel⟩, ?_⟩
  rw [hlk7, hlk6, hlk5, hlk4, hlk3, hlk2, hlk1, hlk0]
  dsimp only [sgDeFoldPassLeak, aluBlockLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-! ## 4. Complete `sg_update_de_p` (`0x79c`), `sg_de_140_172` (`0x3b0`) & `EcdhPureLeakOk` -/

/-- **`sg_update_de_p` (`0x79c`) Unified CT Spec:** computes exact 2-fold `sgUpdateDe2Fold
p256Delta u v d e` mod `p256` for both disjoint (`inplace = false`) and in-place
(`inplace = true`, `dstPtr = ePtr`) targets, preserving `s0, s1, sp, ra`. -/
theorem ecdh_sgUpdateDeP_spec (inplace : Bool) {dstPtr dPtr ePtr s0v s1v : BitVec 32}
    {old dFe eFe : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hinp : inplace = true → ePtr = dstPtr)
    (hdAl : isAligned .W32 dstPtr = true) (hdpAl : isAligned .W32 dPtr = true)
    (hepAl : isAligned .W32 ePtr = true)
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = dPtr) (ha2 : d.regs.get .a2 = ePtr)
    (hs0 : d.regs.get .s0 = s0v) (hs1 : d.regs.get .s1 = s1v)
    (hmem : d.dmem =⋆
      (if inplace then fe8At dPtr dFe ⋆ fe8At ePtr eFe ⋆ R
       else fe8At dstPtr old ⋆ fe8At dPtr dFe ⋆ fe8At ePtr eFe ⋆ R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          (out.val : Int) = sgUpdateDe2Fold p256Delta s0v.toInt s1v.toInt dFe.val eFe.val ∧
          out.val < 2 ^ 256 ∧
          (out.val : Int) % (p256 : Int) =
            (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)) % (p256 : Int) ∧
          (st.ms.data.dmem =⋆
            (if inplace then fe8At dstPtr out ⋆ fe8At dPtr dFe ⋆ R
             else fe8At dstPtr out ⋆ fe8At dPtr dFe ⋆ fe8At ePtr eFe ⋆ R))) ∧
        st.leak = tr ++ sgUpdateDePLeak dstPtr dPtr ePtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x79c#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x79c#32 0 = pcAt 0#32 0x79c := by unfold pcAt; simp
  rw [hpc0]
  refine ecdh_aluBlock_step (byteLen := 6) sgDeInitOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpc7a2 : 0x79c + blockByteSize sgDeInitOps = 0x7a2 := rfl
  rw [hpc7a2]
  have hIn : ∀ r : RegFile 32,
      let r1 := evalAluOps r sgDeInitOps
      r1.get .t0 = 0#32 ∧ r1.get .t1 = 8#32 ∧ r1.get .t2 = r.get .a0 ∧
      r1.get .a0 = r.get .a0 ∧ r1.get .a1 = r.get .a1 ∧ r1.get .a2 = r.get .a2 ∧
      r1.get .s0 = r.get .s0 ∧ r1.get .s1 = r.get .s1 ∧
      r1.get .sp = r.get .sp ∧ r1.get .ra = r.get .ra := fun r => by
    dsimp only [sgDeInitOps, evalAluOps, evalAluOp32]
    have h0 : BitVec.setWidth 32 (0 : Int64).toBitVec = 0#32 := by decide
    have h8 : BitVec.setWidth 32 (8 : Int64).toBitVec = 8#32 := by decide
    rw [h0, h8]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0, ne_eq, reduceCtorEq,
      not_false_eq_true, BitVec.zero_add, and_self]
  have hi := hIn d.regs
  have hmem0 : d.dmem =⋆ sgDeMacMem inplace dstPtr dPtr ePtr old.toList dFe.toList eFe.toList ⋆ R :=
    by
    cases inplace with
    | true =>
        rw [hinp rfl] at hmem; simp only [↓reduceIte, sgDeMacMem] at hmem ⊢; rw [← fe8At_eq_wordsAt,
          ← fe8At_eq_wordsAt]; ecancel
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem] at hmem ⊢; rw [← fe8At_eq_wordsAt,
          ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt]; ecancel
  refine eventually_trans _ _ _ _
    (sgDeMac_loop_spec inplace huv 7 (by decide) dstPtr dPtr ePtr 0#32
      old.toList dFe.toList eFe.toList { d with regs := evalAluOps d.regs sgDeInitOps } R _
      rfl rfl rfl hinp hdAl hdpAl hepAl (by decide)
      (hi.2.2.1.trans ha0) (hi.2.2.2.2.1.trans ha1) (hi.2.2.2.2.2.1.trans ha2)
      hi.2.1 hi.1 (hi.2.2.2.2.2.2.1.trans hs0) (hi.2.2.2.2.2.2.2.1.trans hs1) hmem0)
    fun st1 ⟨hpc1, ha01, hs01, hs11, hsp1, hra1, ⟨mWs, q0, hmLen, hq0Eq, hq0B, hmVal, hdm1⟩,
      hlk1⟩ => ?_
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc1 ha01 hs01 hs11 hsp1 hra1 hq0Eq hdm1 hlk1
  subst hpc1
  obtain ⟨mFe, hmFe⟩ := fe8_ofList_toList mWs hmLen
  have hmFeVal : mFe.val = evalWords32 mWs := by
    rw [← hmFe]; rcases mFe with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]; omega
  have hdFeVal : dFe.val = evalWords32 dFe.toList := by
    rcases dFe with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]; omega
  have heFeVal : eFe.val = evalWords32 eFe.toList := by
    rcases eFe with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]; omega
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .x27 .x0 (.int64 2))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpc7e0 : 0x7de + blockByteSize [(2, .ADDI .x27 .x0 (.int64 2))] = 0x7e0 := rfl
  rw [hpc7e0]
  let Frest : Mem 32 → Prop :=
    if inplace then fe8At dPtr dFe ⋆ R else fe8At dPtr dFe ⋆ fe8At ePtr eFe ⋆ R
  have hdm1' : dm1 =⋆ fe8At dstPtr mFe ⋆ Frest := by
    rw [← hmFe] at hdm1
    cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut, Frest] at hdm1 ⊢
                       simp only [← fe8At_eq_wordsAt] at hdm1; ecancel)
  have hx27_2 : (evalAluOps rf1 [(2, .ADDI .x27 .x0 (.int64 2))]).get .x27 = 2#32 := by
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
  have hrf1_ne : ∀ r : Reg, r ≠ .x27 →
      (evalAluOps rf1 [(2, .ADDI .x27 .x0 (.int64 2))]).get r = rf1.get r := fun r hr => by
    dsimp only [evalAluOps, evalAluOp32]
    exact RegFile.get_set_of_ne _ hr.symm _
  refine eventually_trans _ _ _ _
    (sgDeFold_pass_spec (rem := 2) (Or.inr rfl) hdAl hq0B
      ((hrf1_ne .a0 (by decide)).trans (ha01.trans (hi.2.2.2.1.trans ha0)))
      ((hrf1_ne .t0 (by decide)).trans hq0Eq) hx27_2 hdm1')
    fun st2 ⟨hpc2, ha02, hx272, hs02, hs12, hsp2, hra2, ⟨fe1, q1, hq1Eq, hq1B, hfe1Val, hdm2⟩,
      hlk2⟩ => ?_
  rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 ha02 hx272 hs02 hs12 hsp2 hra2 hq1Eq hdm2 hlk2
  simp only [↓reduceIte] at hpc2; subst hpc2
  refine eventually_trans _ _ _ _
    (sgDeFold_pass_spec (rem := 1) (Or.inl rfl) hdAl (by omega)
      ha02 hq1Eq hx272 hdm2)
    fun st3 ⟨hpc3, _, _, hs03, hs13, hsp3, hra3, ⟨fe2, q2, _, _, hfe2Val, hdm3⟩, hlk3⟩ => ?_
  rcases st3 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc3 hs03 hs13 hsp3 hra3 hdm3 hlk3
  simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hpc3; subst hpc3
  refine reloc_ret_step (off := 0x842) (sz := 2)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  have hraF : rf3.get .ra = d.regs.get .ra :=
    hra3.trans (hra2.trans ((hrf1_ne .ra (by decide)).trans (hra1.trans hi.2.2.2.2.2.2.2.2.2)))
  have hspF : rf3.get .sp = d.regs.get .sp :=
    hsp3.trans (hsp2.trans ((hrf1_ne .sp (by decide)).trans (hsp1.trans hi.2.2.2.2.2.2.2.2.1)))
  have hs0F : rf3.get .s0 = s0v := hs03.trans (hs02.trans ((hrf1_ne .s0 (by decide)).trans hs01))
  have hs1F : rf3.get .s1 = s1v := hs13.trans (hs12.trans ((hrf1_ne .s1 (by decide)).trans hs11))
  have hspec := sgUpdateDeP_spec (Fe8.val_lt dFe) (Fe8.val_lt eFe) huv
  have hfe2Eq : (fe2.val : Int) = sgUpdateDe2Fold p256Delta s0v.toInt s1v.toInt dFe.val eFe.val :=
    by
    have hmLt := Fe8.val_lt mFe
    have hf1Lt := Fe8.val_lt fe1
    have hf2Lt := Fe8.val_lt fe2
    have h0i : (0#32 : BitVec 32).toInt = 0 := rfl
    rw [← hmFeVal, ← hdFeVal, ← heFeVal, h0i, Int.add_zero] at hmVal
    unfold sgUpdateDe2Fold
    dsimp only
    have hl0 : (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).emod (2 ^ 256 : Int) =
        (mFe.val : Int) := by
      change (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)) % (2 ^ 256 : Int) = _
      omega
    have hq0d : (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).ediv (2 ^ 256 : Int) =
        q0.toInt := by
      change (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)) / (2 ^ 256 : Int) = _
      omega
    have hl1 : ((mFe.val : Int) + q0.toInt * (p256Delta : Int)).emod (2 ^ 256 : Int) =
        (fe1.val : Int) := by
      change ((mFe.val : Int) + q0.toInt * (p256Delta : Int)) % (2 ^ 256 : Int) = _
      omega
    have hq1d : ((mFe.val : Int) + q0.toInt * (p256Delta : Int)).ediv (2 ^ 256 : Int) =
        q1.toInt := by
      change ((mFe.val : Int) + q0.toInt * (p256Delta : Int)) / (2 ^ 256 : Int) = _
      omega
    have hstep1 : sgUpdateDe2Fold p256Delta s0v.toInt s1v.toInt dFe.val eFe.val =
        (fe1.val : Int) + q1.toInt * (p256Delta : Int) := by
      unfold sgUpdateDe2Fold; dsimp only
      rw [hl0, hq0d, hl1, hq1d]
    have hb := hspec.1
    have hb2 := hspec.2.1
    rw [hstep1] at hb hb2
    rw [show ((s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).emod (2 ^ 256 : Int) +
        (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).ediv (2 ^ 256 : Int) *
          (p256Delta : Int)).emod (2 ^ 256 : Int) +
      ((s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).emod (2 ^ 256 : Int) +
        (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)).ediv (2 ^ 256 : Int) *
          (p256Delta : Int)).ediv (2 ^ 256 : Int) * (p256Delta : Int) =
      (fe1.val : Int) + q1.toInt * (p256Delta : Int) by rw [hl0, hq0d, hl1, hq1d]]
    omega
  refine .done _ ⟨by rw [hraF], hs0F, hs1F, hspF, hraF,
    ⟨fe2, hfe2Eq, Fe8.val_lt fe2, hfe2Eq ▸ hspec.2.2,
      by cases inplace <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, Frest] at hdm3 ⊢; ecancel)⟩, ?_⟩
  rw [hlk3, hlk2, hlk1, hraF]
  dsimp only [sgUpdateDePLeak, aluBlockLeak]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  rfl

/-- Full `CtProfile.bao1x` leakage of `sg_de_140_172` (`0x3b0..0x3b4` → `sg_update_de_p`). -/
noncomputable def sgDe140172Leak (sp0 dstPtr ra : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x3b0 [(2, .ADDI .a1 .sp (.int64 140)), (2, .ADDI .a2 .sp (.int64 172))] ++
  [.fetch 0x3b4#32 2, .jump] ++
  sgUpdateDePLeak dstPtr (sp0 + 140#32) (sp0 + 172#32) ra

theorem ecdh_sgDe140172_spec (inplace : Bool) {sp0 dstPtr s0v s1v : BitVec 32}
    {old dFe eFe : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hinp : inplace = true → sp0 + 172#32 = dstPtr)
    (hspAl : isAligned .W32 sp0 = true) (hdAl : isAligned .W32 dstPtr = true)
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = dstPtr)
    (hs0 : d.regs.get .s0 = s0v) (hs1 : d.regs.get .s1 = s1v)
    (hmem : d.dmem =⋆
      (if inplace then fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆ R
       else fe8At dstPtr old ⋆ fe8At (sp0 + 140#32) dFe ⋆ fe8At (sp0 + 172#32) eFe ⋆ R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          (out.val : Int) = sgUpdateDe2Fold p256Delta s0v.toInt s1v.toInt dFe.val eFe.val ∧
          out.val < 2 ^ 256 ∧
          (out.val : Int) % (p256 : Int) =
            (s0v.toInt * (dFe.val : Int) + s1v.toInt * (eFe.val : Int)) % (p256 : Int) ∧
          (st.ms.data.dmem =⋆
            (if inplace then fe8At dstPtr out ⋆ fe8At (sp0 + 140#32) dFe ⋆ R
             else fe8At dstPtr out ⋆ fe8At (sp0 + 140#32) dFe ⋆
               fe8At (sp0 + 172#32) eFe ⋆ R))) ∧
        st.leak = tr ++ sgDe140172Leak sp0 dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x3b0#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x3b0#32 0 = pcAt 0#32 0x3b0 := by unfold pcAt; simp
  rw [hpc0]
  let proOps : List (Nat × Operation) :=
    [(2, .ADDI .a1 .sp (.int64 140)), (2, .ADDI .a2 .sp (.int64 172))]
  refine ecdh_aluBlock_step (byteLen := 4) proOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpc3b4 : 0x3b0 + blockByteSize proOps = 0x3b4 := rfl
  rw [hpc3b4]
  refine reloc_jal_step (off := 0x3b4) (sz := 2) (rd := .x0) (delta := 0x3e8)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  rw [RegFile.set_x0]
  have hpc79c : pcAt 0#32 (((0x3b4 : Nat) : Int) + (0x3e8 : Int64).toInt).toNat =
      pcAt 0x79c#32 0 := by unfold pcAt; decide
  rw [hpc79c]
  have hpro : ∀ rf : RegFile 32,
      let rf' := evalAluOps rf proOps
      rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .sp + 140#32 ∧
      rf'.get .a2 = rf.get .sp + 172#32 ∧ rf'.get .s0 = rf.get .s0 ∧
      rf'.get .s1 = rf.get .s1 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := fun rf => by
    cases rf
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp := hpro d.regs
  refine eventually_trans _ _ _ _
    (ecdh_sgUpdateDeP_spec inplace hinp hdAl
      (isAligned32_add_const hspAl 140 (by decide))
      (isAligned32_add_const hspAl 172 (by decide)) huv
      (hp.1.trans ha0) (hp.2.1.trans (by rw [hsp])) (hp.2.2.1.trans (by rw [hsp]))
      (hp.2.2.2.1.trans hs0) (hp.2.2.2.2.1.trans hs1) hmem)
    fun st ⟨hpc, hs0f, hs1f, hspf, hraf, hout, hlkf⟩ =>
      .done _ ⟨by rw [hpc, hp.2.2.2.2.2.2], hs0f, hs1f,
        by rw [hspf, hp.2.2.2.2.2.1, hsp], by rw [hraf, hp.2.2.2.2.2.2], hout, ?_⟩
  rw [hlkf, hp.2.2.2.2.2.2]
  dsimp only [sgDe140172Leak, proOps]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

theorem ecdhPureLeakOk_sgUpdateDeP {dstPtr dPtr ePtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (sgUpdateDePLeak dstPtr dPtr ePtr ra) := by
  have hmac : ∀ (n : Nat) (dp a b : BitVec 32),
      0x0d30 ≤ dp.toNat ∧ dp.toNat + 4 * n ≤ 0x1000 →
      EcdhPureLeakOk (sgDeMacLoopLeak dp a b n) := by
    have hbody := ecdhPureLeakOk_aluBlock (off := 0x7a6) (ops := sgDeMacOps) (by decide +kernel)
    have hpost := ecdhPureLeakOk_aluBlock (off := 0x7d6) (ops := sgDeMacPostOps) (by decide +kernel)
    intro n
    induction n with
    | zero => intro _ _ _ _; trivial
    | succ k ih =>
      intro dp a b hdp
      dsimp only [sgDeMacLoopLeak]
      refine EcdhPureLeakOk.append ?_ (ih _ _ _ (stackRange_of_off (lim :=
        4 * (k + 1)) hdp (by omega)))
      refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (EcdhPureLeakOk.append
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) (fun _ _ h => by simp at h))
          hbody)
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                             decide +kernel) fun a' w h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
              LeakEvent.store.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact ⟨hdp.1, by omega⟩))
          hpost)
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) (fun _ _ h => by simp at h))
  have hlimb : ∀ (idx : Nat) (p : BitVec 32), idx < 8 →
      0x0d30 ≤ p.toNat ∧ p.toNat < 0x1000 → EcdhPureLeakOk (sgDeFoldLimbLeak p idx) := by
    have hpre := ecdhPureLeakOk_aluBlock (off := 0x7f8) (ops := sgDeFoldPreOps) (by decide +kernel)
    have hadd := ecdhPureLeakOk_aluBlock (off := 0x824) (ops := sgDeAddqOps) (by decide +kernel)
    have hsub := ecdhPureLeakOk_aluBlock (off := 0x818) (ops := sgDeSubqOps) (by decide +kernel)
    have hpo := ecdhPureLeakOk_aluBlock (off := 0x830) (ops := sgDeFoldPostOps) (by decide +kernel)
    intro idx p hidx hp
    unfold sgDeFoldLimbLeak
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h)) hpre)
        (by rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨
              idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h)) hadd
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact EcdhPureLeakOk.append (EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h)) hsub)
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h))
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact EcdhPureLeakOk.append (EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h)) hsub)
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h))
            · exact EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                               decide +kernel) (fun _ _ h => by simp at h)) hadd))
        (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                           decide +kernel) fun a' w h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact hp))
        hpo)
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h))
  have hpass : ∀ c, EcdhPureLeakOk (sgDeFoldPassLeak dstPtr c) := fun c => by
    unfold sgDeFoldPassLeak
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (ecdhPureLeakOk_aluBlock (by decide +kernel))
        (hlimb 0 dstPtr (by decide) ⟨hd.1, by omega⟩))
        (hlimb 1 (dstPtr + 4#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 2 (dstPtr + 8#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 3 (dstPtr + 12#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 4 (dstPtr + 16#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 5 (dstPtr + 20#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 6 (dstPtr + 24#32) (by decide) (stackOff_in_range hd (by decide))))
        (hlimb 7 (dstPtr + 28#32) (by decide) (stackOff_in_range hd (by decide))))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) (fun _ _ h => by simp at h))
  unfold sgUpdateDePLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_aluBlock (by decide +kernel))
      (hmac 8 dstPtr dPtr ePtr ⟨hd.1, by omega⟩))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (hpass true))
      (hpass false))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_sgDe140172 {sp0 dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (sgDe140172Leak sp0 dstPtr ra) :=
  EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_aluBlock (by decide +kernel))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h)))
    (ecdhPureLeakOk_sgUpdateDeP hd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
