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

private theorem bv32_cond_toInt' (b : Bool) :
    (cond b 1#32 0#32).toInt = ((cond b 1#32 0#32).toNat : Int) := by
  cases b <;> decide

private theorem bv32_split_sr31 (x : BitVec 32) :
    (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt = x.toInt := by
  rw [bv32_sshiftRight_31_toInt, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> simp <;> omega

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
  have hqSp := bv32_split_sr31 q
  have hcInt := bv32_cond_toInt' ((a3 + q).ult q)
  have h1 : (t1 + q.sshiftRight 31).toInt = t1.toInt + (q.sshiftRight 31).toInt :=
    bv32_toInt_add_of_bounds (by rw [hsg]; split <;> omega) (by rw [hsg]; split <;> omega)
  have h2 : (t1 + q.sshiftRight 31 + cond ((a3 + q).ult q) 1#32 0#32).toInt =
      t1.toInt + (q.sshiftRight 31).toInt + ((cond ((a3 + q).ult q) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [h1, hsg, hcInt]; split <;> omega)
      (by rw [h1, hsg, hcInt]; split <;> omega), h1, hcInt]
  have := a3.isLt
  have := (a3 + q).isLt
  rw [h2]
  omega

/-- Exact signed addition of one 32-bit unsigned limb and a small signed carry `|t1| ≤ 2`. -/
private theorem bv32_add_sc_exact {w t1 : BitVec 32} (ht1 : t1.toInt.natAbs ≤ 2) :
    let s := w + t1
    let c := cond (s.ult t1) 1#32 0#32
    let hi := t1.sshiftRight 31 + c
    (s.toNat : Int) + 2 ^ 32 * hi.toInt = (w.toNat : Int) + t1.toInt ∧
    hi.toInt.natAbs ≤ 1 := by
  have h := bv32_add_sq_exact (a3 := w) (t1 := 0#32) (q := t1) (by decide) (by omega)
  dsimp only at h ⊢
  rw [BitVec.zero_add] at h
  have := w.isLt
  have := (w + t1).isLt
  have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [h0] at h
  exact ⟨by omega, by omega⟩

private theorem bv32_neg_toInt_of_abs {q : BitVec 32} (hq : q.toInt.natAbs ≤ 2 ^ 30) :
    (0#32 - q).toInt = -q.toInt := by
  rw [BitVec.toInt_sub, show (0#32 : BitVec 32).toInt = 0 from rfl, Int.zero_sub, Int.bmod_def]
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
  rw [show evalAluOps (evalAluOps d.regs sgDeMacOps1) sgDeMacOps2 = evalAluOps d.regs sgDeMacOps by
      have hsp : sgDeMacOps = sgDeMacOps1 ++ sgDeMacOps2 := rfl
      rw [hsp, evalAluOps_append],
    show tr ++ aluBlockLeak 0#32 0x7a6 sgDeMacOps1 ++
      aluBlockLeak 0#32 (0x7a6 + blockByteSize sgDeMacOps1) sgDeMacOps2 =
      tr ++ aluBlockLeak 0#32 0x7a6 sgDeMacOps by
      dsimp only [sgDeMacOps, sgDeMacOps1, sgDeMacOps2, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append],
    show 0x7a6 + blockByteSize sgDeMacOps1 + blockByteSize sgDeMacOps2 = 0x7d2 from rfl]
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

private theorem evalAluOps_sgDeMac1 (rf : RegFile 32) :
    let r := evalAluOps rf sgDeMacOps1
    r.get .a5 = rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4 ∧
    r.get .a3 = cond ((rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4).ult
      (rf.get .s1 * rf.get .a4)) 1#32 0#32 ∧
    r.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    r.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    r.get .t0 = rf.get .t0 ∧ r.get .a0 = rf.get .a0 ∧
    r.get .a1 = rf.get .a1 + 4#32 ∧ r.get .a2 = rf.get .a2 ∧
    r.get .t1 = rf.get .t1 ∧ r.get .t2 = rf.get .t2 ∧
    r.get .s0 = rf.get .s0 ∧ r.get .s1 = rf.get .s1 ∧
    r.get .sp = rf.get .sp ∧ r.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgDeMac2 (rf : RegFile 32) :
    let lo := rf.get .a5 + rf.get .t0
    let r := evalAluOps rf sgDeMacOps2
    r.get .a5 = lo ∧
    r.get .t0 = (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) + rf.get .a3 +
      cond (lo.ult (rf.get .t0)) 1#32 0#32 ∧
    r.get .a0 = rf.get .a0 ∧ r.get .a1 = rf.get .a1 ∧
    r.get .a2 = rf.get .a2 + 4#32 ∧ r.get .t1 = rf.get .t1 ∧
    r.get .t2 = rf.get .t2 ∧ r.get .s0 = rf.get .s0 ∧ r.get .s1 = rf.get .s1 ∧
    r.get .sp = rf.get .sp ∧ r.get .ra = rf.get .ra := by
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
  have hsp : sgDeMacOps = sgDeMacOps1 ++ sgDeMacOps2 := rfl
  dsimp only
  rw [hsp, evalAluOps_append]
  obtain ⟨ha5, ha3, hgp, htp, ht0, ha0, ha1, ha2, ht1, ht2, hs0, hs1, hsp', hra⟩ :=
    evalAluOps_sgDeMac1 rf
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ :=
    evalAluOps_sgDeMac2 (evalAluOps rf sgDeMacOps1)
  simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    ha5, ha3, hgp, htp, ht0, ha0, ha1, ha2, ht1, ht2, hs0, hs1, hsp', hra, and_self]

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

private theorem sgDeMac_iter_step (inplace : Bool) {k : Nat} (hk : k < 8)
    {dstCur dCur eCur t0v s0v s1v ow dw ew : BitVec 32}
    {or dr er : List (BitVec 32)} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {F : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hinp : inplace = true → eCur = dstCur)
    (hdAl : isAligned .W32 dstCur = true) (hfAl : isAligned .W32 dCur = true)
    (hgAl : isAligned .W32 eCur = true)
    (ht2 : rf.get .t2 = dstCur) (ha1 : rf.get .a1 = dCur) (ha2 : rf.get .a2 = eCur)
    (ht1 : rf.get .t1 = BitVec.ofNat 32 (k + 1)) (ht0 : rf.get .t0 = t0v)
    (hs0 : rf.get .s0 = s0v) (hs1 : rf.get .s1 = s1v)
    (hmem : dm =⋆ sgDeMacMem inplace dstCur dCur eCur (ow :: or) (dw :: dr) (ew :: er) ⋆ F)
    (hcont : ∀ (rfM : RegFile 32) (dm1 : Mem 32),
      let p := s0v * dw + s1v * ew
      let c1 := cond (p.ult (s1v * ew)) 1#32 0#32
      let lo := p + t0v
      let c2 := cond (lo.ult t0v) 1#32 0#32
      let hi := t0v.sshiftRight 31 + (rvMulhsu s0v dw + rvMulhsu s1v ew) + c1 + c2
      let rfP := evalAluOps rfM sgDeMacPostOps
      rfM.get .a5 = lo → rfM.get .t0 = hi →
      rfP.get .t2 = dstCur + 4#32 → rfP.get .a1 = dCur + 4#32 → rfP.get .a2 = eCur + 4#32 →
      rfP.get .t1 = BitVec.ofNat 32 k → rfP.get .t0 = hi →
      rfP.get .a0 = rf.get .a0 → rfP.get .s0 = s0v → rfP.get .s1 = s1v →
      rfP.get .sp = rf.get .sp → rfP.get .ra = rf.get .ra →
      (dm1 =⋆ Eq ((UInt32.ofBitVec lo).At dstCur) ⋆
        (if inplace then
          wordsAt (dstCur + 4#32) er ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
          wordsAt (dCur + 4#32) dr ⋆ F
         else
          wordsAt (dstCur + 4#32) or ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
          wordsAt (dCur + 4#32) dr ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
          wordsAt (eCur + 4#32) er ⋆ F)) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rfP, dm1, csrs⟩, if k ≠ 0 then pcAt 0#32 0x7a2 else pcAt 0#32 0x7de⟩,
          tr ++ ([.fetch 0x7a2#32 2, .load dCur .W32, .fetch 0x7a4#32 2, .load eCur .W32] ++
            aluBlockLeak 0#32 0x7a6 sgDeMacOps ++
            [.fetch 0x7d2#32 4, .store dstCur .W32] ++
            aluBlockLeak 0#32 0x7d6 sgDeMacPostOps ++
            [.fetch 0x7da#32 4, .branch (decide (k ≠ 0))])⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x7a2⟩, tr⟩ := by
  have hlwD : dm =⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
      (if inplace then Eq ((UInt32.ofBitVec ew).At dstCur) ⋆ wordsAt (dstCur + 4#32) er ⋆
        wordsAt (dCur + 4#32) dr ⋆ F
       else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ wordsAt (dstCur + 4#32) or ⋆
        wordsAt (dCur + 4#32) dr ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
        wordsAt (eCur + 4#32) er ⋆ F) := by
    cases inplace <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := dw)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [ha1, BitVec.add_zero]
      exact hlwD)
    (by
      dsimp only
      rw [ha1, BitVec.add_zero]
      exact hfAl) ?_
  have hlwE : dm =⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
      (if inplace then wordsAt (dstCur + 4#32) er ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
        wordsAt (dCur + 4#32) dr ⋆ F
       else Eq ((UInt32.ofBitVec ow).At dstCur) ⋆ wordsAt (dstCur + 4#32) or ⋆
        Eq ((UInt32.ofBitVec dw).At dCur) ⋆ wordsAt (dCur + 4#32) dr ⋆
        wordsAt (eCur + 4#32) er ⋆ F) := by
    cases inplace with
    | true => rw [hinp rfl]; simp only [↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
    | false => simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := ew)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
      exact hlwE)
    (by
      dsimp only
      rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
      exact hgAl) ?_
  refine sgDe_mac_step fun rfM hrfM => ?_
  let rf0 := (rf.set .a3 dw).set .a4 ew
  have hm := evalAluOps_sgDeMac rf0
  rw [← hrfM] at hm
  have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = dw ∧ rf0.get .a4 = ew ∧
      rf0.get .t0 = t0v ∧ rf0.get .t1 = BitVec.ofNat 32 (k + 1) ∧ rf0.get .t2 = dstCur ∧
      rf0.get .a0 = rf.get .a0 ∧ rf0.get .a1 = dCur ∧ rf0.get .a2 = eCur ∧
      rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
    cases rf
    exact ⟨hs0, hs1, rfl, rfl, ht0, ht1, ht2, rfl, ha1, ha2, rfl, rfl⟩
  have hswPre : dm =⋆ Eq ((UInt32.ofBitVec (if inplace then ew else ow)).At dstCur) ⋆
      (if inplace then wordsAt (dstCur + 4#32) er ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
        wordsAt (dCur + 4#32) dr ⋆ F
       else wordsAt (dstCur + 4#32) or ⋆ Eq ((UInt32.ofBitVec dw).At dCur) ⋆
        wordsAt (dCur + 4#32) dr ⋆ Eq ((UInt32.ofBitVec ew).At eCur) ⋆
        wordsAt (eCur + 4#32) er ⋆ F) := by
    cases inplace <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, wordsAt] at hmem ⊢; ecancel)
  have ht2M : rfM.get .t2 = dstCur := hm.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.1
  refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .a5) (rs1 := .t2)
    (old := if inplace then ew else ow)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [ht2M, BitVec.add_zero]
      exact hswPre)
    (by dsimp only; rw [ht2M, BitVec.add_zero]; exact hdAl) fun dm1 hdm1 => ?_
  rw [ht2M, BitVec.add_zero] at hdm1
  refine ecdh_aluBlock_step (byteLen := 4) sgDeMacPostOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x7d2 + 4 + blockByteSize sgDeMacPostOps = 0x7da from rfl]
  let rfP := evalAluOps rfM sgDeMacPostOps
  have hp : rfP.get .t2 = rfM.get .t2 + 4#32 ∧
      rfP.get .t1 = rfM.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
      rfP.get .t0 = rfM.get .t0 ∧ rfP.get .a0 = rfM.get .a0 ∧
      rfP.get .a1 = rfM.get .a1 ∧ rfP.get .a2 = rfM.get .a2 ∧
      rfP.get .s0 = rfM.get .s0 ∧ rfP.get .s1 = rfM.get .s1 ∧
      rfP.get .sp = rfM.get .sp ∧ rfP.get .ra = rfM.get .ra := by
    dsimp only [rfP, sgDeMacPostOps, evalAluOps, evalAluOp32]
    rw [show BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 by decide]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      and_self]
  have ht1Next : rfP.get .t1 = BitVec.ofNat 32 k := by
    rw [hp.2.1, hm.2.2.2.2.2.1, hrf0.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hbne : (rfP.get .t1 != rfP.get .x0) = decide (k ≠ 0) := by
    rw [ht1Next, RegFile.get_x0]
    cases k with
    | zero => decide
    | succ j =>
      rw [decide_eq_true (Nat.succ_ne_zero j), bne_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      omega
  refine reloc_bne_step (off := 0x7da) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -56)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbne]
  have hpcNext : (if decide (k ≠ 0) = true then
        pcAt 0#32 (((0x7da : Nat) : Int) + (-56 : Int64).toInt).toNat else pcAt 0#32 (0x7da + 4)) =
      if k ≠ 0 then pcAt 0#32 0x7a2 else pcAt 0#32 0x7de := by
    by_cases hk0 : k ≠ 0
    · rw [ite_eq_left hk0, decide_eq_true hk0]
      simp only [↓reduceIte]
      unfold pcAt
      decide
    · rw [ite_eq_right hk0, decide_eq_false hk0]
      simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hpcNext]
  have hm' := hm
  rw [hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1] at hm'
  rw [hm'.1] at hdm1
  have hlk : tr ++ [.fetch (0#32 + BitVec.ofNat 32 0x7a2) 2, .load (rf.get .a1 + 0#32) .W32] ++
      [.fetch (0#32 + BitVec.ofNat 32 (0x7a2 + 2)) 2,
       .load ((rf.set .a3 dw).get .a2 + 0#32) .W32] ++
      aluBlockLeak 0#32 0x7a6 sgDeMacOps ++
      [.fetch (0#32 + BitVec.ofNat 32 0x7d2) 4, .store (rfM.get .t2 + 0#32) .W32] ++
      aluBlockLeak 0#32 (0x7d2 + 4) sgDeMacPostOps ++
      [.fetch (0#32 + BitVec.ofNat 32 0x7da) 4, .branch (decide (k ≠ 0))] =
      tr ++ ([.fetch 0x7a2#32 2, .load dCur .W32, .fetch 0x7a4#32 2, .load eCur .W32] ++
        aluBlockLeak 0#32 0x7a6 sgDeMacOps ++
        [.fetch 0x7d2#32 4, .store dstCur .W32] ++
        aluBlockLeak 0#32 0x7d6 sgDeMacPostOps ++
        [.fetch 0x7da#32 4, .branch (decide (k ≠ 0))]) := by
    rw [ha1, RegFile.get_set_of_ne _ (by decide), ha2, ht2M]
    simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
      BitVec.add_zero]
  rw [hlk]
  exact hcont rfM dm1 hm'.1 hm'.2.1 (by rw [hp.1, ht2M])
    (by rw [hp.2.2.2.2.1, hm.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.1])
    (by rw [hp.2.2.2.2.2.1, hm.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.2.1])
    ht1Next (hp.2.2.1.trans hm'.2.1)
    (hp.2.2.2.1.trans (hm.2.2.1.trans hrf0.2.2.2.2.2.2.2.1))
    (hp.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.1.trans hrf0.1))
    (hp.2.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.2.1.trans hrf0.2.1))
    (hp.2.2.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.2.2.1))
    (hp.2.2.2.2.2.2.2.2.2.trans (hm.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2.2.2))
    hdm1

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
  intro k
  induction k with
  | zero =>
    intro _ dstCur dCur eCur t0v dstRest dRest eRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
    match dstRest, dRest, eRest, hdLen, hfLen, hgLen with
    | [ow], [dw], [ew], _, _, _ =>
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
      refine sgDeMac_iter_step inplace (by decide) hinp hdAl hfAl hgAl ht2 ha1 ha2 ht1 ht0
        hs0 hs1 hmem fun rfM dm1 ha5M ht0M _ _ _ _ ht0P ha0P hs0P hs1P hspP hraP hdm1 => ?_
      have hmac := bv32_mac2_step_exact (s0 := s0v) (s1 := s1v) (a3 := dw) (a4 := ew) (t0 := t0v)
        huv ht0B
      refine .done _ ⟨by simp, ha0P, hs0P, hs1P, hspP, hraP,
        ⟨[rfM.get .a5], rfM.get .t0, rfl, ht0P.trans ht0M.symm, by rw [ht0M]; exact hmac.2,
          by rw [evalWords32_cons, evalWords32_nil, evalWords32_cons, evalWords32_nil,
               evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, ha5M, ht0M]
             exact hmac.1,
          by rw [← ha5M] at hdm1
             cases inplace <;>
              (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut, wordsAt] at hdm1 ⊢
               ecancel)⟩, ?_⟩
      dsimp only [sgDeMacLoopLeak]
      simp only [List.append_assoc, List.append_nil]
  | succ j ih =>
    intro hlt dstCur dCur eCur t0v dstRest dRest eRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
    match dstRest, dRest, eRest, hdLen, hfLen, hgLen with
    | ow :: or, dw :: dr, ew :: er, hor, hdr, her =>
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ht2 ha1 ha2 ht1 ht0 hs0 hs1 hmem
      refine sgDeMac_iter_step inplace hlt hinp hdAl hfAl hgAl ht2 ha1 ha2 ht1 ht0
        hs0 hs1 hmem fun rfM dm1 ha5M ht0M ht2P ha1P ha2P ht1P ht0P ha0P hs0P hs1P hspP hraP
          hdm1 => ?_
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte]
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
        rw [← ha5M] at hdm1
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem, Fnext] at hdm1 ⊢; ecancel)
      refine eventually_trans _ _ _ _
        (ih (by omega) (dstCur + 4#32) (dCur + 4#32) (eCur + 4#32) (rfM.get .t0) or dr er
          ⟨evalAluOps rfM sgDeMacPostOps, dm1, csrs⟩ Fnext _
          (Nat.succ.inj hor) (Nat.succ.inj hdr) (Nat.succ.inj her)
          (fun hi => by rw [hinp hi])
          (isAligned32_add_const hdAl 4 (by decide))
          (isAligned32_add_const hfAl 4 (by decide))
          (isAligned32_add_const hgAl 4 (by decide))
          (by
            rw [ht0M]
            exact hmac.2)
          ht2P ha1P ha2P ht1P (ht0P.trans ht0M.symm) hs0P hs1P hmemNext)
        fun st ⟨hpc, ha0f, hs0f, hs1f, hspf, hraf, ⟨outR, q, houtLen, hqEq, hqB, hvalEq, hdmf⟩,
          hlkf⟩ => ?_
      have hloHi : ((rfM.get .a5).toNat : Int) + 2 ^ 32 * (rfM.get .t0).toInt =
          s0v.toInt * (dw.toNat : Int) + s1v.toInt * (ew.toNat : Int) + t0v.toInt := by
        rw [ha5M, ht0M]
        exact hmac.1
      refine .done _ ⟨hpc, ha0f.trans ha0P, hs0f, hs1f, hspf.trans hspP, hraf.trans hraP,
        ⟨rfM.get .a5 :: outR, q, by simp [houtLen], hqEq, hqB, ?_, ?_⟩, ?_⟩
      · rw [evalWords32_cons, evalWords32_cons, evalWords32_cons,
          show (2 : Int) ^ (32 * (j + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (j + 1)) by
            rw [show 32 * (j + 1 + 1) = 32 + 32 * (j + 1) by omega, Int.pow_add]]
        simp only [Int.natCast_add, Int.natCast_mul]
        grind
      · cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut, Fnext,
            wordsAt] at hdmf ⊢; ecancel)
      · rw [hlkf]
        dsimp only [sgDeMacLoopLeak]
        simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true, List.append_assoc]

/-! ## 3. Phase 2: `.Ldep_fold` 2-Pass P-256 Fold -/

/-- Exact signed coefficient of `q` at limb `idx ∈ {0..7}` of
`p256Delta = 1 - 2^96 - 2^192 + 2^224`. -/
noncomputable def sgDeCoeff (idx : Nat) : Int :=
  if idx = 0 ∨ idx = 7 then 1 else if idx = 3 ∨ idx = 6 then -1 else 0

private def FoldRegs (rf r : RegFile 32) (ptr q : BitVec 32) (idx : Nat) : Prop :=
  r.get .a0 = rf.get .a0 ∧ r.get .a1 = ptr ∧ r.get .t0 = q ∧
  r.get .gp = q.sshiftRight 31 ∧ r.get .a5 = 0#32 - q ∧
  r.get .tp = (0#32 - q).sshiftRight 31 ∧ r.get .t2 = BitVec.ofNat 32 idx ∧
  r.get .x27 = rf.get .x27 ∧ r.get .s0 = rf.get .s0 ∧ r.get .s1 = rf.get .s1 ∧
  r.get .sp = rf.get .sp ∧ r.get .ra = rf.get .ra

private theorem FoldRegs.of_ne_a2 {rf r1 r2 : RegFile 32} {ptr q : BitVec 32} {idx : Nat}
    (h : FoldRegs rf r1 ptr q idx) (heq : ∀ reg : Reg, reg ≠ .a2 → r2.get reg = r1.get reg) :
    FoldRegs rf r2 ptr q idx :=
  ⟨(heq .a0 (by decide)).trans h.1, (heq .a1 (by decide)).trans h.2.1,
   (heq .t0 (by decide)).trans h.2.2.1, (heq .gp (by decide)).trans h.2.2.2.1,
   (heq .a5 (by decide)).trans h.2.2.2.2.1, (heq .tp (by decide)).trans h.2.2.2.2.2.1,
   (heq .t2 (by decide)).trans h.2.2.2.2.2.2.1, (heq .x27 (by decide)).trans h.2.2.2.2.2.2.2.1,
   (heq .s0 (by decide)).trans h.2.2.2.2.2.2.2.2.1,
   (heq .s1 (by decide)).trans h.2.2.2.2.2.2.2.2.2.1,
   (heq .sp (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.1,
   (heq .ra (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2⟩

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
  rcases d with ⟨rf, dm, csrs⟩
  dsimp only at ha1 ht0 hgp ha5 htp ht1 ht2 hmem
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
      FoldRegs rf rJ ptr q idx → (rJ.get .t1).toInt.natAbs ≤ 2 →
      ((rJ.get .a3).toNat : Int) + 2 ^ 32 * (rJ.get .t1).toInt =
        (w.toNat : Int) + t1v.toInt + sgDeCoeff idx * q.toInt →
      trJ ++ [.fetch 0x82e#32 2, .store ptr .W32] ++ aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rJ, dm, csrs⟩, pcAt 0#32 0x82e⟩, trJ⟩ := fun rJ trJ hFr hJt1B hJeq hJtr => by
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .a1) (old := w)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by
        dsimp only
        rw [hFr.2.1, BitVec.add_zero]
        exact hmem)
      (by dsimp only; rw [hFr.2.1, BitVec.add_zero]; exact hpAl) fun dm1 hdm1 => ?_
    rw [hFr.2.1, BitVec.add_zero] at hdm1
    refine ecdh_aluBlock_step (byteLen := 6) sgDeFoldPostOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0x82e + 2 + blockByteSize sgDeFoldPostOps = 0x836 from rfl]
    let rP := evalAluOps rJ sgDeFoldPostOps
    have hpo : rP.get .a1 = rJ.get .a1 + 4#32 ∧ rP.get .t2 = rJ.get .t2 + 1#32 ∧
        rP.get .a2 = 8#32 ∧ rP.get .t1 = rJ.get .t1 ∧ rP.get .a0 = rJ.get .a0 ∧
        rP.get .t0 = rJ.get .t0 ∧ rP.get .gp = rJ.get .gp ∧ rP.get .a5 = rJ.get .a5 ∧
        rP.get .tp = rJ.get .tp ∧ rP.get .x27 = rJ.get .x27 ∧ rP.get .s0 = rJ.get .s0 ∧
        rP.get .s1 = rJ.get .s1 ∧ rP.get .sp = rJ.get .sp ∧ rP.get .ra = rJ.get .ra := by
      cases rJ
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ht2n : rP.get .t2 = BitVec.ofNat 32 (idx + 1) := by
      rw [hpo.2.1, hFr.2.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbne : (rP.get .t2 != rP.get .a2) = decide (idx < 7) := by
      rw [ht2n, hpo.2.2.1]
      rcases (by
        omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine reloc_bne_step (off := 0x836) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := -68)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbne]
    refine .done _ ⟨?_, hpo.2.2.2.2.1.trans hFr.1, by rw [hpo.1, hFr.2.1],
      hpo.2.2.2.2.2.1.trans hFr.2.2.1, hpo.2.2.2.2.2.2.1.trans hFr.2.2.2.1,
      hpo.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.1, hpo.2.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.2.1,
      ht2n, hpo.2.2.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.2.2.2.1,
      hpo.2.2.2.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.2.2.2.2.1,
      hpo.2.2.2.2.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.2.2.2.2.2.1,
      hpo.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hFr.2.2.2.2.2.2.2.2.2.2.1,
      hpo.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hFr.2.2.2.2.2.2.2.2.2.2.2,
      ⟨rJ.get .a3, rJ.get .t1, hpo.2.2.2.1, hJt1B, hJeq, hdm1⟩, ?_⟩
    · by_cases h7 : idx < 7
      · rw [ite_eq_left h7, decide_eq_true h7]
        simp only [↓reduceIte]
        unfold pcAt
        decide
      · rw [ite_eq_right h7, decide_eq_false h7]
        simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hFr.2.1, BitVec.add_zero, ← hJtr]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .SRAI .a2 .t1 31)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have ha1_1 : (evalAluOps rf [(4, .SRAI .a2 .t1 31)]).get .a1 = ptr := by
    cases rf
    exact ha1
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := w)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [ha1_1, BitVec.add_zero]
      exact hmem)
    (by
      dsimp only
      rw [ha1_1, BitVec.add_zero]
      exact hpAl) ?_
  refine ecdh_aluBlock_step (byteLen := 10) sgDeFoldPreOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x7f2 + blockByteSize [(4, .SRAI .a2 .t1 31)] + 2 +
      blockByteSize sgDeFoldPreOps = 0x802 from rfl]
  let rf1 := evalAluOps ((evalAluOps rf [(4, .SRAI .a2 .t1 31)]).set .a3 w) sgDeFoldPreOps
  have hp1 : rf1.get .a3 = w + t1v ∧
      rf1.get .t1 = t1v.sshiftRight 31 + cond ((w + t1v).ult t1v) 1#32 0#32 ∧
      FoldRegs rf rf1 ptr q idx := by
    cases rf
    dsimp only [rf1, sgDeFoldPreOps, evalAluOps, evalAluOp32, FoldRegs, RegFile.get,
      RegFile.set] at *
    rw [ha1, ht0, hgp, ha5, htp, ht1, ht2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsc := bv32_add_sc_exact (w := w) (t1 := t1v) ht1B
  have hnegQ : (0#32 - q).toInt = -q.toInt := bv32_neg_toInt_of_abs hqB
  have hnegQB : (0#32 - q).toInt.natAbs ≤ 2 ^ 30 := by rw [hnegQ, Int.natAbs_neg]; exact hqB
  have hpreEq : ((rf1.get .a3).toNat : Int) + 2 ^ 32 * (rf1.get .t1).toInt =
      (w.toNat : Int) + t1v.toInt := by
    rw [hp1.1, hp1.2.1]
    exact hsc.1
  have hpreT1B : (rf1.get .t1).toInt.natAbs ≤ 1 := by rw [hp1.2.1]; exact hsc.2
  have hstepAdd : ∀ (rA : RegFile 32) (trA : LeakTrace 32),
      rA.get .a3 = rf1.get .a3 → rA.get .t1 = rf1.get .t1 → FoldRegs rf rA ptr q idx →
      sgDeCoeff idx = 1 →
      trA ++ aluBlockLeak 0#32 0x824 sgDeAddqOps ++ [.fetch 0x82e#32 2, .store ptr .W32] ++
        aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rA, dm, csrs⟩, pcAt 0#32 0x824⟩, trA⟩ := fun rA trA hAa3 hAt1 hFr hco htrA => by
    refine ecdh_aluBlock_step (byteLen := 10) sgDeAddqOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0x824 + blockByteSize sgDeAddqOps = 0x82e from rfl]
    have haq : (evalAluOps rA sgDeAddqOps).get .a3 = rA.get .a3 + rA.get .t0 ∧
        (evalAluOps rA sgDeAddqOps).get .t1 =
          rA.get .t1 + rA.get .gp + cond ((rA.get .a3 + rA.get .t0).ult (rA.get .t0)) 1#32 0#32 ∧
        FoldRegs rf (evalAluOps rA sgDeAddqOps) ptr q idx := by
      cases rA
      exact ⟨rfl, rfl, hFr⟩
    have hsq := bv32_add_sq_exact (a3 := rf1.get .a3) (t1 := rf1.get .t1) (q := q) hpreT1B hqB
    refine htail (evalAluOps rA sgDeAddqOps) _ haq.2.2
      (by
        rw [haq.2.1, hAa3, hAt1, hFr.2.2.1, hFr.2.2.2.1]
        exact hsq.2)
      (by
        rw [haq.1, haq.2.1, hAa3, hAt1, hFr.2.2.1, hFr.2.2.2.1, hco, Int.one_mul]
        omega)
      htrA
  have hstepSub : ∀ (rS : RegFile 32) (trS : LeakTrace 32),
      rS.get .a3 = rf1.get .a3 → rS.get .t1 = rf1.get .t1 → FoldRegs rf rS ptr q idx →
      sgDeCoeff idx = -1 →
      trS ++ aluBlockLeak 0#32 0x818 sgDeSubqOps ++ [.fetch 0x822#32 2, .jump] ++
        [.fetch 0x82e#32 2, .store ptr .W32] ++ aluBlockLeak 0#32 0x830 sgDeFoldPostOps ++
        [.fetch 0x836#32 4, .branch (decide (idx < 7))] = tr ++ sgDeFoldLimbLeak ptr idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rS, dm, csrs⟩, pcAt 0#32 0x818⟩, trS⟩ := fun rS trS hSa3 hSt1 hFr hco htrS => by
    refine ecdh_aluBlock_step (byteLen := 10) sgDeSubqOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0x818 + blockByteSize sgDeSubqOps = 0x822 from rfl]
    refine reloc_jal_step (off := 0x822) (sz := 2) (rd := .x0) (delta := 12)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0,
      show pcAt 0#32 (((0x822 : Nat) : Int) + (12 : Int64).toInt).toNat = pcAt 0#32 0x82e by
        unfold pcAt; decide]
    have hsu : (evalAluOps rS sgDeSubqOps).get .a3 = rS.get .a3 + rS.get .a5 ∧
        (evalAluOps rS sgDeSubqOps).get .t1 =
          rS.get .t1 + rS.get .tp + cond ((rS.get .a3 + rS.get .a5).ult (rS.get .a5)) 1#32 0#32 ∧
        FoldRegs rf (evalAluOps rS sgDeSubqOps) ptr q idx := by
      cases rS
      exact ⟨rfl, rfl, hFr⟩
    have hsq := bv32_add_sq_exact (a3 := rf1.get .a3) (t1 := rf1.get .t1) (q := 0#32 - q)
      hpreT1B hnegQB
    refine htail (evalAluOps rS sgDeSubqOps) _ hsu.2.2
      (by
        rw [hsu.2.1, hSa3, hSt1, hFr.2.2.2.2.1, hFr.2.2.2.2.2.1]
        exact hsq.2)
      (by
        rw [hsu.1, hsu.2.1, hSa3, hSt1, hFr.2.2.2.2.1, hFr.2.2.2.2.2.1, hco]
        omega)
      (by rw [← htrS]; simp only [List.append_assoc, List.cons_append, List.nil_append,
        BitVec.zero_add])
  have hbeq0 : (rf1.get .t2 == rf1.get .x0) = decide (idx = 0) := by
    rw [hp1.2.2.2.2.2.2.2.2.1, RegFile.get_x0]
    rcases (by
      omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine reloc_beq_step (off := 0x802) (sz := 4) (rs1 := .t2) (rs2 := .x0) (delta := 34)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbeq0]
  by_cases hi0 : idx = 0
  · subst hi0
    simp only [decide_true, ↓reduceIte]
    rw [show pcAt 0#32 (((0x802 : Nat) : Int) + (34 : Int64).toInt).toNat = pcAt 0#32 0x824 by
      unfold pcAt; decide]
    exact hstepAdd rf1 _ rfl rfl hp1.2.2 rfl (by
      rw [ha1_1, BitVec.add_zero]
      dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
      rfl)
  · rw [decide_eq_false hi0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 7))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0x802 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 7))] = 0x808 from rfl]
    let rf2 := evalAluOps rf1 [(2, .ADDI .a2 .x0 (.int64 7))]
    have hrf2 : ∀ r : Reg, r ≠ .a2 → rf2.get r = rf1.get r := fun r hr =>
      RegFile.get_set_of_ne _ hr.symm _
    have hFr2 : FoldRegs rf rf2 ptr q idx := hp1.2.2.of_ne_a2 hrf2
    have hbeq7 : (rf2.get .t2 == rf2.get .a2) = decide (idx = 7) := by
      rw [hFr2.2.2.2.2.2.2.1, show rf2.get .a2 = 7#32 by
        dsimp only [rf2, evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide]
      rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine reloc_beq_step (off := 0x808) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 28)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbeq7]
    by_cases hi7 : idx = 7
    · subst hi7
      simp only [decide_true, ↓reduceIte]
      rw [show pcAt 0#32 (((0x808 : Nat) : Int) + (28 : Int64).toInt).toNat = pcAt 0#32 0x824 by
        unfold pcAt; decide]
      exact hstepAdd rf2 _ (hrf2 .a3 (by decide)) (hrf2 .t1 (by decide)) hFr2 rfl (by
        rw [ha1_1, BitVec.add_zero]
        dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
        simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
        rfl)
    · rw [decide_eq_false hi7]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 3))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      rw [show 0x808 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 3))] = 0x80e from rfl]
      let rf3 := evalAluOps rf2 [(2, .ADDI .a2 .x0 (.int64 3))]
      have hrf3 : ∀ r : Reg, r ≠ .a2 → rf3.get r = rf1.get r := fun r hr =>
        (RegFile.get_set_of_ne _ hr.symm _).trans (hrf2 r hr)
      have hFr3 : FoldRegs rf rf3 ptr q idx := hp1.2.2.of_ne_a2 hrf3
      have hbeq3 : (rf3.get .t2 == rf3.get .a2) = decide (idx = 3) := by
        rw [hFr3.2.2.2.2.2.2.1, show rf3.get .a2 = 3#32 by
          dsimp only [rf3, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide]
        rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine reloc_beq_step (off := 0x80e) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 10)
        (by decide)
        (by
          rw [ecdhImg_size]
          decide)
        (by
          rw [ecdhImg_size]
          decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbeq3]
      by_cases hi3 : idx = 3
      · subst hi3
        simp only [decide_true, ↓reduceIte]
        rw [show pcAt 0#32 (((0x80e : Nat) : Int) + (10 : Int64).toInt).toNat = pcAt 0#32 0x818 by
          unfold pcAt; decide]
        exact hstepSub rf3 _ (hrf3 .a3 (by decide)) (hrf3 .t1 (by decide)) hFr3 rfl (by
          rw [ha1_1, BitVec.add_zero]
          dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
          simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
          rfl)
      · rw [decide_eq_false hi3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a2 .x0 (.int64 6))]
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        rw [show 0x80e + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 6))] = 0x814 from rfl]
        let rf4 := evalAluOps rf3 [(2, .ADDI .a2 .x0 (.int64 6))]
        have hrf4 : ∀ r : Reg, r ≠ .a2 → rf4.get r = rf1.get r := fun r hr =>
          (RegFile.get_set_of_ne _ hr.symm _).trans (hrf3 r hr)
        have hFr4 : FoldRegs rf rf4 ptr q idx := hp1.2.2.of_ne_a2 hrf4
        have hbne6 : (rf4.get .t2 != rf4.get .a2) = decide (idx ≠ 6) := by
          rw [hFr4.2.2.2.2.2.2.1, show rf4.get .a2 = 6#32 by
            dsimp only [rf4, evalAluOps, evalAluOp32]
            rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide]
          rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6) with
            rfl | rfl | rfl | rfl | rfl <;> decide
        refine reloc_bne_step (off := 0x814) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 26)
          (by decide)
          (by
            rw [ecdhImg_size]
            decide)
          (by
            rw [ecdhImg_size]
            decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only
        rw [hbne6]
        by_cases hi6 : idx = 6
        · subst hi6
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hstepSub rf4 _ (hrf4 .a3 (by decide)) (hrf4 .t1 (by decide)) hFr4 rfl (by
            rw [ha1_1, BitVec.add_zero]
            dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
            simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
            rfl)
        · rw [decide_eq_true hi6]
          simp only [↓reduceIte]
          rw [show pcAt 0#32 (((0x814 : Nat) : Int) + (26 : Int64).toInt).toNat = pcAt 0#32 0x82e by
            unfold pcAt; decide]
          have hco0 : sgDeCoeff idx = 0 := by
            unfold sgDeCoeff
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact htail rf4 _ hFr4 (by rw [hrf4 .t1 (by decide)]; omega)
            (by rw [hrf4 .a3 (by decide), hrf4 .t1 (by decide), hco0, Int.zero_mul, Int.add_zero]
                exact hpreEq)
            (by rw [ha1_1, BitVec.add_zero]
                dsimp only [sgDeFoldLimbLeak, aluBlockLeak, blockByteSize]
                rw [ite_eq_right hi0, ite_eq_right hi7, ite_eq_right hi3, ite_eq_right hi6]
                simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add])

private noncomputable def sgDeFoldLimbsLeak (dstPtr : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    sgDeFoldLimbLeak (dstPtr + BitVec.ofNat 32 (4 * (7 - k))) (7 - k) ++
    sgDeFoldLimbsLeak dstPtr k

private noncomputable def sgDeCoeffSum : Nat → Int
  | 0 => 0
  | k + 1 => sgDeCoeff (7 - k) + 2 ^ 32 * sgDeCoeffSum k

private theorem sgDeFold_limbs_spec {dstPtr q : BitVec 32}
    (hdAl : isAligned .W32 dstPtr = true) (hqB : q.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (n : Nat), 1 ≤ n → n ≤ 8 →
      ∀ (ws : List (BitVec 32)) (t1v : BitVec 32) (d : MachineData 32)
        (F : Mem 32 → Prop) (tr : LeakTrace 32),
        ws.length = n → t1v.toInt.natAbs ≤ 2 →
        d.regs.get .a1 = dstPtr + BitVec.ofNat 32 (4 * (8 - n)) →
        d.regs.get .t0 = q → d.regs.get .gp = q.sshiftRight 31 →
        d.regs.get .a5 = 0#32 - q → d.regs.get .tp = (0#32 - q).sshiftRight 31 →
        d.regs.get .t1 = t1v → d.regs.get .t2 = BitVec.ofNat 32 (8 - n) →
        (d.dmem =⋆ wordsAt (dstPtr + BitVec.ofNat 32 (4 * (8 - n))) ws ⋆ F) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
          (fun st =>
            st.ms.pc = pcAt 0#32 0x83a ∧
            st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
            st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
            st.ms.data.regs.get .s0 = d.regs.get .s0 ∧ st.ms.data.regs.get .s1 = d.regs.get .s1 ∧
            st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
            (∃ (out : List (BitVec 32)) (c : BitVec 32),
              out.length = n ∧ st.ms.data.regs.get .t1 = c ∧ c.toInt.natAbs ≤ 2 ∧
              (evalWords32 out : Int) + 2 ^ (32 * n) * c.toInt =
                (evalWords32 ws : Int) + t1v.toInt + sgDeCoeffSum n * q.toInt ∧
              (st.ms.data.dmem =⋆ wordsAt (dstPtr + BitVec.ofNat 32 (4 * (8 - n))) out ⋆ F)) ∧
            st.leak = tr ++ sgDeFoldLimbsLeak dstPtr n)
          ⟨⟨d, pcAt 0#32 0x7f2⟩, tr⟩ := by
  intro n
  induction n with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hle8 ws t1v d F tr hlen ht1B ha1 ht0 hgp ha5 htp ht1 ht2 hmem
    match ws, hlen with
    | w :: wr, hwr =>
      have hidx : 8 - (k + 1) = 7 - k := by omega
      rw [hidx] at ha1 ht2 hmem ⊢
      have hstep := sgDeFold_limb_spec (idx := 7 - k)
        (ptr := dstPtr + BitVec.ofNat 32 (4 * (7 - k))) (w := w) (q := q) (t1v := t1v)
        (F := wordsAt (dstPtr + BitVec.ofNat 32 (4 * (7 - k)) + 4#32) wr ⋆ F) (tr := tr)
        (by omega) (isAligned32_add_const hdAl (4 * (7 - k)) (by omega)) hqB ht1B
        ha1 ht0 hgp ha5 htp ht1 ht2 (by dsimp only [wordsAt] at hmem; ecancel)
      refine eventually_trans _ _ _ _ hstep fun st1
          ⟨hpc1, ha01, ha11, ht01, hgp1, ha51, htp1, ht21, hx271, hs01, hs11, hsp1, hra1,
            ⟨w', c1, hc1, hc1B, heq1, hdm1⟩, hlk1⟩ => ?_
      rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
      dsimp only at hpc1 ha01 ha11 ht01 hgp1 ha51 htp1 ht21 hx271 hs01 hs11 hsp1 hra1
      dsimp only at hc1 hdm1 hlk1
      cases k with
      | zero =>
        cases wr with
        | cons _ _ => cases hwr
        | nil =>
          simp only [show ¬((7 - 0 : Nat) < 7) by decide, ↓reduceIte] at hpc1
          subst hpc1
          refine .done _ ⟨rfl, ha01, hx271, hs01, hs11, hsp1, hra1,
            ⟨[w'], c1, rfl, hc1, hc1B,
              by rw [evalWords32_cons, evalWords32_nil, evalWords32_cons, evalWords32_nil]
                 dsimp only [sgDeCoeffSum]
                 simp only [Nat.mul_zero, Nat.add_zero, Int.mul_zero, Int.add_zero]
                 omega,
              by dsimp only [wordsAt] at hdm1 ⊢; ecancel⟩, ?_⟩
          rw [hlk1]
          dsimp only [sgDeFoldLimbsLeak]
          simp only [List.append_nil]
      | succ j =>
        simp only [show 7 - (j + 1) < 7 by omega, ↓reduceIte] at hpc1
        subst hpc1
        have hptrNext : dstPtr + BitVec.ofNat 32 (4 * (7 - (j + 1))) + 4#32 =
            dstPtr + BitVec.ofNat 32 (4 * (8 - (j + 1))) := by
          rw [BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hptrNext] at ha11 hdm1
        rw [show 7 - (j + 1) + 1 = 8 - (j + 1) by omega] at ht21
        refine eventually_trans _ _ _ _
          (ih (by omega) (by omega) wr c1 ⟨rf1, dm1, csrs1⟩
            (Eq ((UInt32.ofBitVec w').At (dstPtr + BitVec.ofNat 32 (4 * (7 - (j + 1))))) ⋆ F)
            tr1 (Nat.succ.inj hwr) hc1B ha11 ht01 hgp1 ha51 htp1 hc1 ht21 (by ecancel))
          fun st2 ⟨hpc2, ha02, hx272, hs02, hs12, hsp2, hra2,
            ⟨outR, cF, houtLen, hcF, hcFB, hvalR, hdm2⟩, hlk2⟩ => ?_
        refine .done _ ⟨hpc2, ha02.trans ha01, hx272.trans hx271, hs02.trans hs01, hs12.trans hs11,
          hsp2.trans hsp1, hra2.trans hra1, ⟨w' :: outR, cF, by simp [houtLen], hcF, hcFB, ?_, ?_⟩,
          by rw [hlk2, hlk1]; dsimp only [sgDeFoldLimbsLeak]; simp only [List.append_assoc]⟩
        · rw [evalWords32_cons, evalWords32_cons,
            show (2 : Int) ^ (32 * (j + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (j + 1)) by
              rw [show 32 * (j + 1 + 1) = 32 + 32 * (j + 1) by omega, Int.pow_add],
            sgDeCoeffSum]
          have h2 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := by decide
          rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, h2,
            Int.add_mul, Int.mul_assoc (2 ^ 32) (2 ^ (32 * (j + 1))),
            Int.mul_assoc (2 ^ 32) (sgDeCoeffSum (j + 1))]
          have hmul := congrArg (2 ^ 32 * ·) hvalR
          rw [Int.mul_add, Int.mul_add, Int.mul_add] at hmul
          omega
        · dsimp only [wordsAt]
          rw [hptrNext]
          ecancel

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
  refine ecdh_aluBlock_step (byteLen := 18) sgDeFoldInitOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x7e0 + blockByteSize sgDeFoldInitOps = 0x7f2 from rfl]
  have hi : let r1 := evalAluOps d.regs sgDeFoldInitOps
      r1.get .a0 = dstPtr ∧ r1.get .a1 = dstPtr + BitVec.ofNat 32 (4 * (8 - 8)) ∧
      r1.get .t0 = q ∧ r1.get .gp = q.sshiftRight 31 ∧
      r1.get .a5 = 0#32 - q ∧ r1.get .tp = (0#32 - q).sshiftRight 31 ∧
      r1.get .t1 = 0#32 ∧ r1.get .t2 = BitVec.ofNat 32 (8 - 8) ∧
      r1.get .x27 = BitVec.ofNat 32 rem ∧ r1.get .s0 = d.regs.get .s0 ∧
      r1.get .s1 = d.regs.get .s1 ∧ r1.get .sp = d.regs.get .sp ∧ r1.get .ra = d.regs.get .ra := by
    rcases d with ⟨rf, _, _⟩
    cases rf
    dsimp only [sgDeFoldInitOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
    rw [BitVec.zero_add, BitVec.add_zero, ha0, ht0, hx27]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine eventually_trans _ _ _ _
    (sgDeFold_limbs_spec hdAl hqB 8 (by decide) (by decide) cur.toList 0#32
      { d with regs := evalAluOps d.regs sgDeFoldInitOps } F _ rfl (by decide)
      hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
      (by rw [show BitVec.ofNat 32 (4 * (8 - 8)) = 0#32 from rfl, BitVec.add_zero,
            ← fe8At_eq_wordsAt]; exact hmem))
    fun st7 ⟨hpc7, ha07, hx277, hs07, hs17, hsp7, hra7, ⟨outWs, c8, houtLen, hc8, hc8B, htot,
      hdm7⟩, hlk7⟩ => ?_
  rcases st7 with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
  dsimp only at hpc7 ha07 hx277 hs07 hs17 hsp7 hra7 hc8 hdm7 hlk7
  subst hpc7
  refine ecdh_aluBlock_step (byteLen := 4)
    [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x83a + blockByteSize [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))] =
    0x83e from rfl]
  let rfF := evalAluOps rf7 [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]
  have hft : rfF.get .t0 = rf7.get .t1 ∧
      rfF.get .x27 = rf7.get .x27 + (-1 : Int64).toBitVec.setWidth 32 ∧
      rfF.get .a0 = rf7.get .a0 ∧ rfF.get .s0 = rf7.get .s0 ∧ rfF.get .s1 = rf7.get .s1 ∧
      rfF.get .sp = rf7.get .sp ∧ rfF.get .ra = rf7.get .ra := by
    cases rf7
    dsimp only [rfF, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
    rw [BitVec.zero_add]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx27F : rfF.get .x27 = BitVec.ofNat 32 (rem - 1) := by
    rw [hft.2.1, hx277, hi.2.2.2.2.2.2.2.2.1]
    rcases hrem with rfl | rfl <;> decide
  have hbne : (rfF.get .x27 != rfF.get .x0) = decide (rem = 2) := by
    rw [hx27F, RegFile.get_x0]
    rcases hrem with rfl | rfl <;> decide
  refine reloc_bne_step (off := 0x83e) (sz := 4) (rs1 := .x27) (rs2 := .x0) (delta := -94)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbne]
  obtain ⟨nxt, hnxt⟩ := fe8_ofList_toList outWs houtLen
  have hfeVal : ∀ x : Fe8, evalWords32 x.toList = x.val := fun x => by
    rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
    simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]
    omega
  refine .done _ ⟨by
      rcases hrem with rfl | rfl
      · simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte, decide_false, Bool.false_eq_true]
      · simp only [↓reduceIte, decide_true]
        unfold pcAt
        decide,
    hft.2.2.1.trans (ha07.trans hi.1), hx27F,
    hft.2.2.2.1.trans (hs07.trans hi.2.2.2.2.2.2.2.2.2.1),
    hft.2.2.2.2.1.trans (hs17.trans hi.2.2.2.2.2.2.2.2.2.2.1),
    hft.2.2.2.2.2.1.trans (hsp7.trans hi.2.2.2.2.2.2.2.2.2.2.2.1),
    hft.2.2.2.2.2.2.trans (hra7.trans hi.2.2.2.2.2.2.2.2.2.2.2.2),
    ⟨nxt, c8, hft.1.trans hc8, hc8B, ?_, ?_⟩, ?_⟩
  · rw [← hnxt, hfeVal nxt, hfeVal cur, show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero]
      at htot
    have hpd : sgDeCoeffSum 8 = (p256Delta : Int) := by
      have := p256Delta_formula
      dsimp only [sgDeCoeffSum, sgDeCoeff]
      omega
    rw [hpd] at htot
    grind
  · rw [← hnxt, show BitVec.ofNat 32 (4 * (8 - 8)) = 0#32 from rfl, BitVec.add_zero,
      ← fe8At_eq_wordsAt] at hdm7
    exact hdm7
  · rw [hlk7]
    dsimp only [sgDeFoldPassLeak, sgDeFoldLimbsLeak, aluBlockLeak]
    simp only [Nat.reduceSub, Nat.reduceMul, List.append_assoc, List.cons_append, List.nil_append,
      BitVec.zero_add]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]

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
  rw [show pcAt 0x79c#32 0 = pcAt 0#32 0x79c by unfold pcAt; simp]
  refine ecdh_aluBlock_step (byteLen := 6) sgDeInitOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x79c + blockByteSize sgDeInitOps = 0x7a2 from rfl]
  have hi : let r1 := evalAluOps d.regs sgDeInitOps
      r1.get .t0 = 0#32 ∧ r1.get .t1 = 8#32 ∧ r1.get .t2 = dstPtr ∧
      r1.get .a0 = dstPtr ∧ r1.get .a1 = dPtr ∧ r1.get .a2 = ePtr ∧
      r1.get .s0 = s0v ∧ r1.get .s1 = s1v ∧
      r1.get .sp = d.regs.get .sp ∧ r1.get .ra = d.regs.get .ra := by
    rcases d with ⟨rf, _, _⟩
    cases rf
    dsimp only [sgDeInitOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
    rw [ha0, ha1, ha2, hs0, hs1]
    exact ⟨rfl, rfl, BitVec.zero_add _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmem0 : d.dmem =⋆ sgDeMacMem inplace dstPtr dPtr ePtr old.toList dFe.toList eFe.toList ⋆ R :=
    by
    cases inplace with
    | true =>
      rw [hinp rfl] at hmem
      simp only [↓reduceIte, sgDeMacMem] at hmem ⊢
      rw [← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt]
      ecancel
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMem] at hmem ⊢
      rw [← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt]
      ecancel
  refine eventually_trans _ _ _ _
    (sgDeMac_loop_spec inplace huv 7 (by decide) dstPtr dPtr ePtr 0#32
      old.toList dFe.toList eFe.toList { d with regs := evalAluOps d.regs sgDeInitOps } R _
      rfl rfl rfl hinp hdAl hdpAl hepAl (by decide)
      hi.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.1 hi.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1 hmem0)
    fun st1 ⟨hpc1, ha01, hs01, hs11, hsp1, hra1, ⟨mWs, q0, hmLen, hq0Eq, hq0B, hmVal, hdm1⟩,
      hlk1⟩ => ?_
  rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hpc1 ha01 hs01 hs11 hsp1 hra1 hq0Eq hdm1 hlk1
  subst hpc1
  obtain ⟨mFe, hmFe⟩ := fe8_ofList_toList mWs hmLen
  have hfeVal : ∀ x : Fe8, x.val = evalWords32 x.toList := fun x => by
    rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [Fe8.val, Fe8.toList, evalWords32_cons, evalWords32_nil]
    omega
  refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .x27 .x0 (.int64 2))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x7de + blockByteSize [(2, .ADDI .x27 .x0 (.int64 2))] = 0x7e0 from rfl]
  let Frest : Mem 32 → Prop :=
    if inplace then fe8At dPtr dFe ⋆ R else fe8At dPtr dFe ⋆ fe8At ePtr eFe ⋆ R
  have hdm1' : dm1 =⋆ fe8At dstPtr mFe ⋆ Frest := by
    rw [← hmFe] at hdm1
    cases inplace <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, sgDeMacMemOut, Frest] at hdm1 ⊢
       simp only [← fe8At_eq_wordsAt] at hdm1
       ecancel)
  have hrf1_ne : ∀ r : Reg, r ≠ .x27 →
      (evalAluOps rf1 [(2, .ADDI .x27 .x0 (.int64 2))]).get r = rf1.get r := fun r hr =>
    RegFile.get_set_of_ne _ hr.symm _
  refine eventually_trans _ _ _ _
    (sgDeFold_pass_spec (rem := 2) (Or.inr rfl) hdAl hq0B
      ((hrf1_ne .a0 (by decide)).trans (ha01.trans hi.2.2.2.1))
      ((hrf1_ne .t0 (by decide)).trans hq0Eq)
      (by dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide)
      hdm1')
    fun st2 ⟨hpc2, ha02, hx272, hs02, hs12, hsp2, hra2, ⟨fe1, q1, hq1Eq, hq1B, hfe1Val, hdm2⟩,
      hlk2⟩ => ?_
  rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
  dsimp only at hpc2 ha02 hx272 hs02 hs12 hsp2 hra2 hq1Eq hdm2 hlk2
  simp only [↓reduceIte] at hpc2
  subst hpc2
  refine eventually_trans _ _ _ _
    (sgDeFold_pass_spec (rem := 1) (Or.inl rfl) hdAl (by omega) ha02 hq1Eq hx272 hdm2)
    fun st3 ⟨hpc3, _, _, hs03, hs13, hsp3, hra3, ⟨fe2, q2, _, _, hfe2Val, hdm3⟩, hlk3⟩ => ?_
  rcases st3 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
  dsimp only at hpc3 hs03 hs13 hsp3 hra3 hdm3 hlk3
  simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hpc3
  subst hpc3
  refine reloc_ret_step (off := 0x842) (sz := 2)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  have hraF : rf3.get .ra = d.regs.get .ra :=
    hra3.trans (hra2.trans ((hrf1_ne .ra (by decide)).trans (hra1.trans hi.2.2.2.2.2.2.2.2.2)))
  have hspec := sgUpdateDeP_spec (Fe8.val_lt dFe) (Fe8.val_lt eFe) huv
  have hfe2Eq : (fe2.val : Int) = sgUpdateDe2Fold p256Delta s0v.toInt s1v.toInt dFe.val eFe.val :=
    by
    have := Fe8.val_lt mFe
    have := Fe8.val_lt fe1
    have := Fe8.val_lt fe2
    rw [← hmFe, ← hfeVal mFe, ← hfeVal dFe, ← hfeVal eFe,
      show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hmVal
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
      unfold sgUpdateDe2Fold
      dsimp only
      rw [hl0, hq0d, hl1, hq1d]
    have hb := hspec.1
    have hb2 := hspec.2.1
    rw [hstep1] at hb hb2 ⊢
    omega
  refine .done _ ⟨by rw [hraF],
    hs03.trans (hs02.trans ((hrf1_ne .s0 (by decide)).trans hs01)),
    hs13.trans (hs12.trans ((hrf1_ne .s1 (by decide)).trans hs11)),
    hsp3.trans (hsp2.trans ((hrf1_ne .sp (by decide)).trans (hsp1.trans hi.2.2.2.2.2.2.2.2.1))),
    hraF, ⟨fe2, hfe2Eq, Fe8.val_lt fe2, hfe2Eq ▸ hspec.2.2,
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
  rw [show pcAt 0x3b0#32 0 = pcAt 0#32 0x3b0 by unfold pcAt; simp]
  let proOps : List (Nat × Operation) :=
    [(2, .ADDI .a1 .sp (.int64 140)), (2, .ADDI .a2 .sp (.int64 172))]
  refine ecdh_aluBlock_step (byteLen := 4) proOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x3b0 + blockByteSize proOps = 0x3b4 from rfl]
  refine reloc_jal_step (off := 0x3b4) (sz := 2) (rd := .x0) (delta := 0x3e8)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  rw [RegFile.set_x0,
    show pcAt 0#32 (((0x3b4 : Nat) : Int) + (0x3e8 : Int64).toInt).toNat = pcAt 0x79c#32 0 by
      unfold pcAt; decide]
  have hp : let rf' := evalAluOps d.regs proOps
      rf'.get .a0 = dstPtr ∧ rf'.get .a1 = sp0 + 140#32 ∧ rf'.get .a2 = sp0 + 172#32 ∧
      rf'.get .s0 = s0v ∧ rf'.get .s1 = s1v ∧
      rf'.get .sp = sp0 ∧ rf'.get .ra = d.regs.get .ra := by
    rcases d with ⟨rf, _, _⟩
    cases rf
    dsimp only [proOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at *
    rw [hsp, ha0, hs0, hs1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine eventually_trans _ _ _ _
    (ecdh_sgUpdateDeP_spec inplace hinp hdAl
      (isAligned32_add_const hspAl 140 (by decide))
      (isAligned32_add_const hspAl 172 (by decide)) huv
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hmem)
    fun st ⟨hpc, hs0f, hs1f, hspf, hraf, hout, hlkf⟩ =>
      .done _ ⟨by rw [hpc, hp.2.2.2.2.2.2], hs0f, hs1f,
        by rw [hspf, hp.2.2.2.2.2.1], by rw [hraf, hp.2.2.2.2.2.2], hout, ?_⟩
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
      refine EcdhPureLeakOk.append ?_ (ih _ _ _ (stackRange_of_off (lim := 4 * (k + 1)) hdp
        (by omega)))
      refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (EcdhPureLeakOk.append
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp at h))
          hbody)
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            fun a' w h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                LeakEvent.store.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact ⟨hdp.1, by omega⟩))
          hpost)
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp at h))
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
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)) hpre)
        (by rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨
              idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h)) hadd
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact EcdhPureLeakOk.append (EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h)) hsub)
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h))
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact ecdhPureLeakOk_of_noStore (by decide +kernel) (fun _ _ h => by simp at h)
            · exact EcdhPureLeakOk.append (EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h)) hsub)
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h))
            · exact EcdhPureLeakOk.append
                (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                  (fun _ _ h => by simp at h)) hadd))
        (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          fun a' w h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
              LeakEvent.store.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact hp))
        hpo)
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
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
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
  unfold sgUpdateDePLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_aluBlock (by decide +kernel))
      (hmac 8 dstPtr dPtr ePtr ⟨hd.1, by omega⟩))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h)))
      (hpass true))
      (hpass false))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_sgDe140172 {sp0 dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (sgDe140172Leak sp0 dstPtr ra) :=
  EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_aluBlock (by decide +kernel))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h)))
    (ecdhPureLeakOk_sgUpdateDeP hd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
