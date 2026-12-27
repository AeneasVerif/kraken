/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Ladder
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

private theorem c0_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c0Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c0Img 0 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 0 ops c im inVals
    CoreExec c0Img 0 evs c im c' im' ∧ c0Img.Loaded im' := by
  have hs : (c0Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c0Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c0Img 0 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h; exact ⟨h.1, h.2.1⟩


private theorem feSub_mod_eq_add_sub (x y : Nat) :
    Crypto.X25519.feSub (x % p25519) (y % p25519) =
      (x + (p25519 - y % p25519)) % p25519 := by
  have hx := Nat.mod_lt x p25519_pos3
  have hy := Nat.mod_lt y p25519_pos3
  have h1 : (x + (p25519 - y % p25519)) % p25519 =
      (x % p25519 + (p25519 - y % p25519)) % p25519 := by
    calc (x + (p25519 - y % p25519)) % p25519
        = (x % p25519 + (p25519 - y % p25519) % p25519) % p25519 := Nat.add_mod _ _ _
      _ = (x % p25519 % p25519 + (p25519 - y % p25519) % p25519) % p25519 := by rw [Nat.mod_mod]
      _ = (x % p25519 + (p25519 - y % p25519)) % p25519 := (Nat.add_mod _ _ _).symm
  rw [h1]
  unfold Crypto.X25519.feSub
  split
  · rw [show x % p25519 + (p25519 - y % p25519) = (x % p25519 - y % p25519) + p25519 by omega,
      Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [show x % p25519 + (p25519 - y % p25519) = x % p25519 + p25519 - y % p25519 by omega]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 := heq ▸ h

private theorem append_head_eq {α : Type} {a b c d : List α} (h : a ++ b = c) :
    a ++ (b ++ d) = c ++ d := by rw [← List.append_assoc, h]

private def isPureMiniOp3 : MiniOp3 → Bool
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .fifoPushZero _ | .evSet _ | .evClr _ =>
    true
  | _ => false

private theorem slBlockPre3_of_pure (ci : CoreImg) (cid : CoreId)
    (ops : List (Nat × MiniOp3 × Nat)) (hp : ops.all (fun t => isPureMiniOp3 t.2.1) = true)
    (c : BioCoreState) (im : Imem) (inVals : List (BitVec 32)) :
    SLBlockPre3 ci cid ops c im inVals := by
  induction ops generalizing c im inVals with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    refine ⟨?_, ih hp.2 _ _ _⟩
    cases op <;> simp [isPureMiniOp3] at hp <;> trivial

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]; intro h
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem int64_ofNat_setWidth (n : Nat) (_hn : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [Int64.ofNat, Int64.toBitVec]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem setSReg_with_pc (c : BioCoreState) (r : Kraken.RISCV.Reg) (v p : BitVec 32) :
    ({ setSReg c r v with pc := p } : BioCoreState) = setSReg { c with pc := p } r v := by
  cases r <;> rfl

private theorem setSReg_x5 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x5 v = { c with regs := { c.regs with X5 := v } } := rfl

private theorem setSReg_x13 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x13 v = { c with regs := { c.regs with X13 := v } } := rfl

private theorem c0_sp_addr_loc (off : Nat) (ho : off ≤ 144) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f6c#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 0x0f6c + off :=
    addr_add_toNat (a := 0x0f6c#32)
      (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
  exact ⟨by omega, by omega⟩

private theorem c0_sp_addr_stk (off : Nat) (ho : off ≤ 144) (hm : off % 4 = 0) :
    c0Img.isStackAddr (0x0f6c#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 0x0f6c + off :=
    addr_add_toNat (a := 0x0f6c#32)
      (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
  exact ⟨by dsimp only [c0Img]; omega, by omega, by omega⟩

private theorem c0_sp_loc (off : Nat) (ho : off ≤ 144) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f6c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c0_sp_addr_loc off ho hm

private theorem c0_sp_stk (off : Nat) (ho : off ≤ 144) (hm : off % 4 = 0) :
    c0Img.isStackAddr (0x0f6c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c0_sp_addr_stk off ho hm

private theorem c0_sg_loc (off : Nat) (ho : off ≤ 176) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f4c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]
  have h : (0x0f4c#32 + BitVec.ofNat 32 off).toNat = 0x0f4c + off :=
    addr_add_toNat (a := 0x0f4c#32)
      (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
  exact ⟨by omega, by omega⟩

private theorem c0_sg_stk (off : Nat) (ho : off ≤ 176) (hm : off % 4 = 0) :
    c0Img.isStackAddr (0x0f4c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]
  have h : (0x0f4c#32 + BitVec.ofNat 32 off).toNat = 0x0f4c + off :=
    addr_add_toNat (a := 0x0f4c#32)
      (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
  exact ⟨by dsimp only [c0Img]; omega, by omega, by omega⟩

private theorem c0_sl_then (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c0Img.decodeSLBlock pc n = some ops)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {inVals : List (BitVec 32)}
    (he0 : CoreExec c0Img 0 evs0 c0 im0 c1 im1)
    (hload : c0Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 c0Img 0 ops c1 im1 inVals) :
    let res := evalSLBlock3 0 ops c1 im1 inVals
    CoreExec c0Img 0 (evs0 ++ res.2.2.2) c0 im0 res.1 res.2.1 ∧
      c0Img.Loaded res.2.1 := by
  obtain ⟨he1, hld1⟩ :=
    c0_coreExec_of_sl_eq pc n ops hdec (c := c1) (im := im1) (inVals := inVals)
      hload hnt hnp hpc hpre
  exact ⟨he0.trans he1, hld1⟩

private theorem c0_jal_call (pc : Nat) (rd : Kraken.RISCV.Reg) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32) (hchk : c0Img.checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c0Img 0 evs0 c0 im0 c1 im1)
    (hload : c0Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    ∃ c2, c2 = { setSReg c1 rd link with pc := tgt } ∧
      CoreExec c0Img 0 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0 c2 im1 :=
  ⟨_, rfl,
    he0.trans (coreExec_jal_tgt c0Img 0 pc rd ofs sz link tgt hchk hlink htgt hload hnt hnp hpc)⟩

private theorem c0_branch_then (pc funct3 : Nat) (rs1 rs2 : Kraken.RISCV.Reg) (imm : Int64)
    (sz : Nat) (tgt fall : BitVec 32)
    (hchk : c0Img.checkBranchAt pc funct3 rs1 rs2 imm sz = true)
    (htgt : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c0Img 0 evs0 c0 im0 c1 im1)
    (hload : c0Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    CoreExec c0Img 0 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0
      { c1 with pc := if branchTaken funct3 (getSReg c1 rs1) (getSReg c1 rs2) then tgt else
        fall } im1 :=
  he0.trans (coreExec_branch_tgt c0Img 0 pc funct3 rs1 rs2 imm sz tgt fall hchk htgt hfall hload
    hnt hnp hpc)

private theorem readWords8_of_sp (im : Imem) (base : BitVec 32) :
    readWords im base 8 =
      [im.readWord (base.extractLsb' 2 10),
       im.readWord ((base + 4#32).extractLsb' 2 10),
       im.readWord ((base + 8#32).extractLsb' 2 10),
       im.readWord ((base + 12#32).extractLsb' 2 10),
       im.readWord ((base + 16#32).extractLsb' 2 10),
       im.readWord ((base + 20#32).extractLsb' 2 10),
       im.readWord ((base + 24#32).extractLsb' 2 10),
       im.readWord ((base + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, show ∀ (a b c : BitVec 32), a + b + c = a + (b + c) from fun _ _ _ => by
    grind]
  rfl

private theorem imem_write_sp_ne (im : Imem) (off1 off2 : Nat) (v : BitVec 32)
    (h1 : off1 ≤ 144) (h2 : off2 ≤ 144) (hm1 : off1 % 4 = 0) (hm2 : off2 % 4 = 0)
    (hne : off1 ≠ off2) :
    (im.writeWord ((0x0f6c#32 + BitVec.ofNat 32 off1).extractLsb' 2 10) v).readWord
      ((0x0f6c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) =
      im.readWord ((0x0f6c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne; intro heq
  have h := congrArg BitVec.toNat heq
  have ha : (0x0f6c#32 + BitVec.ofNat 32 off1).toNat = 3948 + off1 :=
    addr_add_toNat (a := 0x0f6c#32)
      (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
  have hb : (0x0f6c#32 + BitVec.ofNat 32 off2).toNat = 3948 + off2 :=
    addr_add_toNat (a := 0x0f6c#32)
      (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), ha, hb] at h; omega

private theorem readWords_write_outside_sp (im : Imem) (base : BitVec 32) (off : Nat) (v : BitVec
    32)
    (hBase : base = 0x0f6c#32 ∨ base = 0x0f6c#32 + 32#32 ∨ base = 0x0f6c#32 + 64#32 ∨
      base = 0x0f6c#32 + 96#32)
    (ho : off ≤ 144) (hm : off % 4 = 0)
    (hOut : 3948 + off < base.toNat ∨ base.toNat + 32 ≤ 3948 + off) :
    readWords (im.writeWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) v) base 8 =
      readWords im base 8 := by
  have hbHi : base.toNat + 32 ≤ 0x1000 := by rcases hBase with rfl | rfl | rfl | rfl <;> decide
  have hbAl : base.toNat % 4 = 0 := by rcases hBase with rfl | rfl | rfl | rfl <;> decide
  apply readWords_eq_of_agreeOutside (lo := (3948 + off) / 4) (hi := (3948 + off) / 4 + 1)
  · intro idx hOutIdx
    apply WordMem.readWord_writeWord_ne; intro heq
    have h := congrArg BitVec.toNat heq
    have ha : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 3948 + off :=
      addr_add_toNat (a := 0x0f6c#32)
        (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
    rw [addr_wordIdx_toNat (by omega), ha] at h; omega
  · exact hbHi
  · exact hbAl
  · omega


private noncomputable def c0RdHead1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bc8, .lw .x14 .x2 124, 2), (0x0bca, .lw .x15 .x2 132, 2),
   (0x0bcc, .imm .srli .x13 .x14 31, 4), (0x0bd0, .imm .slli .x14 .x14 1, 2),
   (0x0bd2, .sw .x14 .x2 124, 2), (0x0bd4, .sw .x13 .x2 132, 2)]

private noncomputable def c0RdHead2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bd6, .bin .xor .x15 .x15 .x13, 2), (0x0bd8, .bin .sub .x12 .x0 .x15, 4),
   (0x0bdc, .fifoPush 1 .x12, 2), (0x0bde, .fifoPop .x14 0, 2),
   (0x0be0, .fifoPush 2 .x12, 2), (0x0be2, .lw .x13 .x2 0, 2)]

private noncomputable def c0RdPeelOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0be4, .fifoPush 1 .x13, 2), (0x0be6, .bin .xor .x14 .x14 .x13, 2),
   (0x0be8, .bin .and .x14 .x14 .x12, 2), (0x0bea, .bin .xor .x13 .x13 .x14, 2),
   (0x0bec, .sw .x13 .x2 0, 2), (0x0bee, .imm .addi .x10 .x2 4, 2),
   (0x0bf0, .imm .addi .x6 .x0 7, 2)]

private noncomputable def c0Wait1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0db8, .lw .x13 .x2 144, 2), (0x0dba, .bin .add .x27 .x0 .x13, 2),
   (0x0dbc, .evWait .x14, 2), (0x0dbe, .evClr .x13, 2)]

private noncomputable def c0Wait2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0dc0, .imm .xori .x13 .x13 6, 4), (0x0dc4, .sw .x13 .x2 144, 2),
   (0x0dc6, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c0MulArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0dcc, .bin .add .x10 .x0 .x2, 2), (0x0dce, .imm .addi .x11 .x2 32, 2),
   (0x0dd0, .imm .addi .x12 .x2 64, 2)]

private noncomputable def c0TailDecOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0dd6, .lw .x13 .x2 128, 2), (0x0dd8, .imm .addi .x13 .x13 (-1), 2),
   (0x0dda, .sw .x13 .x2 128, 2)]

private noncomputable def c0TailPtrOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0de0, .lw .x14 .x2 136, 2), (0x0de2, .imm .addi .x14 .x14 (-4), 2),
   (0x0de4, .sw .x14 .x2 136, 2), (0x0de6, .imm .addi .x15 .x2 96, 2)]

private noncomputable def c0TailReloadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0dec, .lw .x13 .x14 0, 2), (0x0dee, .sw .x13 .x2 124, 2),
   (0x0df0, .imm .addi .x13 .x0 32, 4), (0x0df4, .sw .x13 .x2 128, 2)]

private theorem c0RdHead1_chk : c0Img.decodeSLBlock 0x0bc8 6 = some c0RdHead1Ops := rfl
private theorem c0RdHead2_chk : c0Img.decodeSLBlock 0x0bd6 6 = some c0RdHead2Ops := rfl
private theorem c0RdPeel_chk : c0Img.decodeSLBlock 0x0be4 7 = some c0RdPeelOps := rfl
private theorem c0Wait1_chk : c0Img.decodeSLBlock 0x0db8 4 = some c0Wait1Ops := rfl
private theorem c0Wait2_chk : c0Img.decodeSLBlock 0x0dc0 3 = some c0Wait2Ops := rfl
private theorem c0ET2Jal_chk : c0Img.checkJalAt 0x0dc8 .x1 (-3520) 4 = true := rfl
private theorem c0MulArg_chk : c0Img.decodeSLBlock 0x0dcc 3 = some c0MulArgOps := rfl
private theorem c0MulJal_chk : c0Img.checkJalAt 0x0dd2 .x1 (-3274) 4 = true := rfl
private theorem c0TailDec_chk : c0Img.decodeSLBlock 0x0dd6 3 = some c0TailDecOps := rfl
private theorem c0TailBr1_chk : c0Img.checkBranchAt 0x0ddc 1 .x13 .x0 (-532) 4 = true := rfl
private theorem c0TailPtr_chk : c0Img.decodeSLBlock 0x0de0 4 = some c0TailPtrOps := rfl
private theorem c0TailBr2_chk : c0Img.checkBranchAt 0x0de8 6 .x14 .x15 16 4 = true := rfl
private theorem c0TailReload_chk : c0Img.decodeSLBlock 0x0dec 4 = some c0TailReloadOps := rfl
private theorem c0TailJal_chk : c0Img.checkJalAt 0x0df6 .x0 (-558) 2 = true := rfl

private theorem bv32_kp_sub4 {w : Nat} (h1 : 0 < w) (h2 : w < 8) :
    0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * w) + 0xfffffffc#32 =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * (w - 1)) := by
  rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bv32_kp_ult_false {w : Nat} (h1 : 0 < w) (h2 : w < 8) :
    (0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * w) + 0xfffffffc#32).ult (0x0f6c#32 + 96#32) = false := by
  rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem c0_ladder_tail_exec {im : Imem} {c : BioCoreState} {innerCnt wordIdx : Nat}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dd6#32) (hsp : c.regs.X2 = 0x0f6c#32)
    (hInLo : 1 ≤ innerCnt) (hInHi : innerCnt ≤ 32) (hWiLt : wordIdx < 8)
    (hIn : im.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 innerCnt)
    (hKp : im.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx)) :
    let tailKind := if 1 < innerCnt then 0 else if 0 < wordIdx then 1 else 2
    ∃ c' im',
      CoreExec c0Img 0 (c0LadderTailEvs tailKind) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if tailKind = 2 then 0x0df8#32 else 0x0bc8#32) ∧ c'.regs.X2 = 0x0f6c#32 ∧
      readWords im' 0x0f6c#32 8 = readWords im 0x0f6c#32 8 ∧
      (∀ i : Fin 7, im'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10)) ∧
      im'.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
        (if tailKind = 1 then
          im.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * (wordIdx - 1))).extractLsb' 2 10)
         else im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10)) ∧
      im'.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) =
        (if tailKind = 1 then 32#32 else BitVec.ofNat 32 (innerCnt - 1)) ∧
      im'.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
        (if tailKind = 0 then 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx)
         else 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx) + 0xfffffffc#32) := by
  rcases c with ⟨mpc, ⟨mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13,
    mr14, mr15⟩, mx26, mx27, mtr, mpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heDec, hldD⟩ := c0_coreExec_of_sl_eq 0x0dd6 3 c0TailDecOps c0TailDec_chk
    (c := ⟨0x0dd6#32, ⟨mr1, 0x0f6c#32, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12,
      mr13, mr14, mr15⟩, mx26, mx27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c0TailDecOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 128 (by decide) (by decide), trivial,
          c0_sp_stk 128 (by decide) (by decide), trivial⟩)
  dsimp only [c0TailDecOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDec hldD
  rw [show (0x0dd6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0ddc#32 from rfl] at heDec
  rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    hIn, bv32_sub_one_eq_ofNat hInLo (by omega)] at heDec hldD
  let imD := im.writeWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) (BitVec.ofNat 32 (innerCnt - 1))
  have heBr1 := c0_branch_then 0x0ddc 1 .x13 .x0 (-532) 4 0x0bc8#32 0x0de0#32
    c0TailBr1_chk (by decide) (by decide) heDec hldD rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get] at heBr1
  by_cases hGt1 : 1 < innerCnt
  · simp only [hGt1, ↓reduceIte]
    rw [bv32_ofNat_bne_zero (by omega) (by omega)] at heBr1
    simp only [↓reduceIte] at heBr1
    refine ⟨_, imD, coreExec_castEvs heBr1 (by
        simp only [c0LadderTailEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]),
      hldD, rfl, rfl, rfl, rfl,
      readWords_write_outside_sp im 0x0f6c#32 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr
        (by decide)),
      fun ⟨i, hi⟩ => imem_write_sp_ne im 128 (96 + 4 *
        i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
      imem_write_sp_ne im 128 132 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      imem_write_sp_ne im 128 140 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      imem_write_sp_ne im 128 144 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      imem_write_sp_ne im 128 124 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same _ _ _,
      by dsimp only [imD]; rw [imem_write_sp_ne im 128 136 _ (by decide) (by decide) (by decide)
        (by decide) (by decide), hKp]⟩
  · have hIn1 : innerCnt = 1 := by omega
    subst hIn1
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at heBr1 hldD ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr1
    obtain ⟨hePtr, hldP⟩ := c0_sl_then 0x0de0 4 c0TailPtrOps c0TailPtr_chk heBr1 hldD rfl rfl rfl
      (inVals := [])
      (by dsimp only [c0TailPtrOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨c0_sp_loc 136 (by decide) (by decide), trivial,
            c0_sp_stk 136 (by decide) (by decide), trivial, trivial⟩)
    dsimp only [c0TailPtrOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at hePtr hldP
    rw [show (0x0de0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0de8#32 from rfl] at hePtr
    simp only [show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
      show (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 from rfl,
      show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
      imem_write_sp_ne im 128 136 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hKp] at hePtr hldP
    let kpNew := 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx) + 0xfffffffc#32
    let imP := (im.writeWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) 0#32).writeWord
      ((0x0f6c#32 + 136#32).extractLsb' 2 10) kpNew
    have heBr2 := c0_branch_then 0x0de8 6 .x14 .x15 16 4 0x0df8#32 0x0dec#32
      c0TailBr2_chk (by decide) (by decide) hePtr hldP rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at heBr2
    by_cases hWiPos : 0 < wordIdx
    · simp only [hWiPos, ↓reduceIte]
      have hKpEq : kpNew = 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * (wordIdx - 1)) :=
        bv32_kp_sub4 hWiPos hWiLt
      have hUltF : kpNew.ult (0x0f6c#32 + 96#32) = false := bv32_kp_ult_false hWiPos hWiLt
      dsimp only [kpNew] at hUltF
      simp only [hUltF, Bool.false_eq_true, ↓reduceIte] at heBr2
      have hLocKp : isLocalWordAddr (kpNew + (0 : Int64).toBitVec.setWidth 32) := by
        rw [hKpEq, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact c0_sp_addr_loc (96 + 4 * (wordIdx - 1)) (by omega) (by omega)
      obtain ⟨imP', himP'⟩ : ∃ x : Imem, x = imP := ⟨imP, rfl⟩
      have hP1 : (im.writeWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) 0#32).writeWord
          ((0x0f6c#32 + 136#32).extractLsb' 2 10) kpNew = imP' := himP'.symm
      dsimp only [kpNew] at hP1
      rw [hP1] at heBr2 hldP
      obtain ⟨heRel, hldR⟩ := c0_sl_then 0x0dec 4 c0TailReloadOps c0TailReload_chk
        heBr2 hldP rfl rfl rfl (inVals := [])
        (by dsimp only [c0TailReloadOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
            exact ⟨hLocKp, c0_sp_stk 124 (by decide) (by decide), trivial,
              c0_sp_stk 128 (by decide) (by decide), trivial⟩)
      dsimp only [c0TailReloadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
        BioRegs.set, BioRegs.get] at heRel hldR
      rw [show (0x0dec#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 = 0x0df6#32 from rfl] at heRel
      dsimp only [kpNew] at hKpEq
      simp only [BitVec.zero_add, BitVec.add_zero,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (124 : Int64).toBitVec.setWidth 32 = 124#32 from rfl,
        show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl, hKpEq] at heRel hldR
      obtain ⟨_, hcJB, heJB⟩ := c0_jal_call 0x0df6 .x0 (-558) 2 0x0df8#32 0x0bc8#32
        c0TailJal_chk (by decide) (by decide) heRel hldR rfl rfl rfl
      rw [hcJB] at heJB; dsimp only [setSReg, BioRegs.set] at heJB
      let kw := imP'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 *
        (wordIdx - 1))).extractLsb' 2 10)
      let imR := (imP'.writeWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) kw).writeWord
        ((0x0f6c#32 + 128#32).extractLsb' 2 10) 32#32
      have hKwEq : kw = im.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 *
        (wordIdx - 1))).extractLsb' 2 10) := by
        dsimp only [kw]; rw [himP']; dsimp only [imP]
        rw [imem_write_sp_ne _ 136 (96 + 4 *
          (wordIdx - 1)) _ (by decide) (by omega) (by decide) (by omega) (by omega),
          imem_write_sp_ne _ 128 (96 + 4 *
            (wordIdx - 1)) _ (by decide) (by omega) (by decide) (by omega) (by omega)]
      refine ⟨_, imR, coreExec_castEvs heJB (by
          simp only [c0LadderTailEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]),
        hldR, rfl, rfl, rfl, rfl,
        by dsimp only [imR]
           rw [readWords_write_outside_sp _ _ 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr
             (by decide)),
             readWords_write_outside_sp _ _ 124 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by
               decide)),
             himP']; dsimp only [imP]
           rw [readWords_write_outside_sp _ _ 136 _ (Or.inl rfl) (by decide) (by decide) (Or.inr
             (by decide)),
             readWords_write_outside_sp _ _ 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by
               decide))],
        fun ⟨i, hi⟩ => by
          dsimp only [imR]
          rw [imem_write_sp_ne _ 128 (96 + 4 *
            i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
            imem_write_sp_ne _ 124 (96 + 4 *
              i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
            himP']; dsimp only [imP]
          rw [imem_write_sp_ne _ 136 (96 + 4 *
            i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
            imem_write_sp_ne _ 128 (96 + 4 *
              i) _ (by decide) (by omega) (by decide) (by omega) (by omega)],
        by
          dsimp only [imR]
          simp (disch := decide) only [imem_write_sp_ne]
          rw [himP']
          dsimp only [imP]
          simp (disch := decide) only [imem_write_sp_ne],
        by
          dsimp only [imR]
          simp (disch := decide) only [imem_write_sp_ne]
          rw [himP']
          dsimp only [imP]
          simp (disch := decide) only [imem_write_sp_ne],
        by
          dsimp only [imR]
          simp (disch := decide) only [imem_write_sp_ne]
          rw [himP']
          dsimp only [imP]
          simp (disch := decide) only [imem_write_sp_ne],
        by
          dsimp only [imR]
          rw [imem_write_sp_ne _ 128 124 _ (by decide) (by decide) (by decide)
            (by decide) (by decide), WordMem.readWord_writeWord_same, hKwEq],
        WordMem.readWord_writeWord_same _ _ _,
        by
          dsimp only [imR]
          simp (disch := decide) only [imem_write_sp_ne]
          rw [himP']
          dsimp only [imP]
          exact WordMem.readWord_writeWord_same _ _ _⟩
    · have hWi0 : wordIdx = 0 := by omega
      subst hWi0
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hUltT : kpNew.ult (0x0f6c#32 + 96#32) = true := by dsimp only [kpNew]; decide
      dsimp only [kpNew] at hUltT
      simp only [hUltT, ↓reduceIte] at heBr2
      refine ⟨_, imP, coreExec_castEvs heBr2 (by
          simp only [c0LadderTailEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]),
        hldP, rfl, rfl, rfl, rfl,
        by
          dsimp only [imP]
          simp (disch := first | decide | exact Or.inl rfl | exact Or.inr (by decide))
            only [readWords_write_outside_sp],
        fun ⟨i, hi⟩ => by
          dsimp only [imP]
          rw [imem_write_sp_ne _ 136 (96 + 4 *
            i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
            imem_write_sp_ne _ 128 (96 + 4 *
              i) _ (by decide) (by omega) (by decide) (by omega) (by omega)],
        by dsimp only [imP]; simp (disch := decide) only [imem_write_sp_ne],
        by dsimp only [imP]; simp (disch := decide) only [imem_write_sp_ne],
        by dsimp only [imP]; simp (disch := decide) only [imem_write_sp_ne],
        by dsimp only [imP]; simp (disch := decide) only [imem_write_sp_ne]; rfl,
        by
          dsimp only [imP]
          rw [imem_write_sp_ne _ 136 128 _ (by decide) (by decide) (by decide)
            (by decide) (by decide), WordMem.readWord_writeWord_same]
          rfl,
        by dsimp only [imP, kpNew]; rw [WordMem.readWord_writeWord_same]; rfl⟩

public theorem c0_ladder_round_exec {im : Imem} {c : BioCoreState}
    {kWord swapPrev evBit waitObs : BitVec 32} {innerCnt wordIdx : Nat}
    {x3W z2New : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0bc8#32) (hsp : c.regs.X2 = 0x0f6c#32)
    (hInLo : 1 ≤ innerCnt) (hInHi : innerCnt ≤ 32) (hWiLt : wordIdx < 8)
    (hEvNz : evBit ≠ 0#32)
    (hKw : im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) = kWord)
    (hIn : im.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 innerCnt)
    (hSw : im.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = swapPrev)
    (hKp : im.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx))
    (hEv : im.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = evBit)
    (hx3Len : x3W.length = 8) :
    let kt := kWord.ushiftRight 31
    let mask := 0#32 - (swapPrev ^^^ kt)
    let x2W := readWords im 0x0f6c#32 8
    let x2New := List.ofFn fun i : Fin 8 =>
      x2W.getD i.1 0#32 ^^^ ((x3W.getD i.1 0#32 ^^^ x2W.getD i.1 0#32) &&& mask)
    let z2L := List.ofFn fun i : Fin 8 => z2New.getD i.1 0#32
    let tailKind := if 1 < innerCnt then 0 else if 0 < wordIdx then 1 else 2
    ∃ aW bW eW t2W c' im',
      aW.length = 8 ∧ bW.length = 8 ∧ eW.length = 8 ∧ t2W.length = 8 ∧
      limbs32Val aW % p25519 = (limbs32Val x2New + limbs32Val z2L) % p25519 ∧
      (limbs32Val bW + limbs32Val z2L) % p25519 = limbs32Val x2New % p25519 ∧
      (limbs32Val eW + limbs32Val bW * limbs32Val bW) % p25519 =
        (limbs32Val aW * limbs32Val aW) % p25519 ∧
      limbs32Val t2W % p25519 =
        (limbs32Val aW * limbs32Val aW + 121665 * limbs32Val eW) % p25519 ∧
      limbs32Val (readWords im' 0x0f6c#32 8) % p25519 =
        ((limbs32Val aW * limbs32Val aW) * (limbs32Val bW * limbs32Val bW)) % p25519 ∧
      CoreExec c0Img 0 (c0LadderRoundEvs mask evBit waitObs x2W x3W z2New aW bW eW t2W tailKind)
        c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if tailKind = 2 then 0x0df8#32 else 0x0bc8#32) ∧ c'.regs.X2 = 0x0f6c#32 ∧
      (∀ i : Fin 7, im'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10)) ∧
      im'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = kt ∧
      im'.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = evBit ^^^ 6#32 ∧
      im'.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) =
        (if tailKind = 1 then
          im.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * (wordIdx - 1))).extractLsb' 2 10)
         else kWord <<< 1) ∧
      im'.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) =
        (if tailKind = 1 then 32#32 else BitVec.ofNat 32 (innerCnt - 1)) ∧
      im'.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
        (if tailKind = 0 then 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx)
         else 0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx) + 0xfffffffc#32) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let kt := kWord.ushiftRight 31
  let mask := 0#32 - (swapPrev ^^^ kt)
  obtain ⟨heH1, hldH1⟩ := c0_coreExec_of_sl_eq 0x0bc8 6 c0RdHead1Ops c0RdHead1_chk
    (c := ⟨0x0bc8#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c0RdHead1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 124 (by decide) (by decide), c0_sp_loc 132 (by decide) (by decide),
          trivial, trivial, c0_sp_stk 124 (by decide) (by decide),
          c0_sp_stk 132 (by decide) (by decide), trivial⟩)
  dsimp only [c0RdHead1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH1 hldH1
  rw [show (0x0bc8#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x0bd6#32 from rfl]
    at heH1
  simp only [show (124 : Int64).toBitVec.setWidth 32 = 124#32 from rfl,
    show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl, hKw, hSw] at heH1 hldH1
  let imH := (im.writeWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) (kWord <<< 1)).writeWord
    ((0x0f6c#32 + 132#32).extractLsb' 2 10) kt
  obtain ⟨heH2, _⟩ := c0_sl_then 0x0bd6 6 c0RdHead2Ops c0RdHead2_chk heH1 hldH1 rfl rfl rfl
    (inVals := [x3W.getD 0 0#32])
    (by dsimp only [c0RdHead2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, setSReg,
          evalBinOp, BioRegs.get, BioRegs.set, List.tail]
        exact ⟨trivial, trivial, trivial, List.cons_ne_nil _ _, trivial,
          c0_sp_loc 0 (by decide) (by decide), trivial⟩)
  dsimp only [c0RdHead2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH2
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (0x0bd6#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0be4#32 from rfl]
    at heH2
  let w0 := im.readWord ((0x0f6c#32 + 0#32).extractLsb' 2 10)
  have hw0H : imH.readWord ((0x0f6c#32 + 0#32).extractLsb' 2 10) = w0 := by
    dsimp only [imH, w0]; simp (disch := decide) only [imem_write_sp_ne]
  rw [hw0H] at heH2
  obtain ⟨hePl, hldPl⟩ := c0_sl_then 0x0be4 7 c0RdPeelOps c0RdPeel_chk heH2 hldH1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0RdPeelOps, SLBlockPre3, MiniPre3, execMini3, getSReg, setSReg,
          evalBinOp, BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, trivial, trivial, c0_sp_stk 0 (by decide) (by decide),
          trivial, trivial, trivial⟩)
  dsimp only [c0RdPeelOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePl hldPl
  simp only [BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 from rfl,
    show (0x0be4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x0bf2#32 from rfl]
    at hePl hldPl
  let w0' := w0 ^^^ ((x3W.getD 0 0#32 ^^^ w0) &&& mask)
  let imP0 := imH.writeWord ((0x0f6c#32 + 0#32).extractLsb' 2 10) w0'
  have hx3DropLen : (x3W.drop 1).length = 7 := by simp [hx3Len]
  have hx3DropNe : x3W.drop 1 ≠ [] := by intro h; rw [h] at hx3DropLen; simp at hx3DropLen
  obtain ⟨imQ2, x13_q, x14_q, heLoop, hldQ2, hRwRest, hAgRest⟩ :=
    c0_p0_loop_exec (mask := mask) (x3W.drop 1) hx3DropNe (by omega) imP0 (0x0f6c#32 + 4#32) w0'
      ((x3W.getD 0 0#32 ^^^ w0) &&& mask) hldPl (by decide) (by rw [hx3DropLen]; decide) (by decide)
  rw [hx3DropLen] at heLoop hRwRest hAgRest
  have hImP0Rest : readWords imP0 (0x0f6c#32 + 4#32) 7 = (readWords im 0x0f6c#32 8).drop 1 := by
    have hR7 : readWords im (0x0f6c#32 + 4#32) 7 = (readWords im 0x0f6c#32 8).drop 1 := rfl
    rw [← hR7]
    have hW : ∀ off : Nat, 4 ≤ off → off ≤ 28 → off % 4 = 0 →
        imP0.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
          im.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
      intro off hlo hhi hm; dsimp only [imP0, imH]
      rw [imem_write_sp_ne _ 0 off _ (by decide) (by omega) (by decide) hm (by omega),
        imem_write_sp_ne _ 132 off _ (by decide) (by omega) (by decide) hm (by omega),
        imem_write_sp_ne _ 124 off _ (by decide) (by omega) (by decide) hm (by omega)]
    simp only [readWords]
    rw [show (0x0f6c#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 +
      BitVec.ofNat 32 28 from rfl,
      show (0x0f6c#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 +
        BitVec.ofNat 32 24 from rfl,
      show (0x0f6c#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 +
        BitVec.ofNat 32 20 from rfl,
      show (0x0f6c#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 +
        BitVec.ofNat 32 16 from rfl,
      show (0x0f6c#32 + 4#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 12 from rfl,
      show (0x0f6c#32 + 4#32 + 4#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 8 from rfl,
      show (0x0f6c#32 + 4#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 4 from rfl,
      hW 4 (by decide) (by decide) (by decide), hW 8 (by decide) (by decide) (by decide),
      hW 12 (by decide) (by decide) (by decide), hW 16 (by decide) (by decide) (by decide),
      hW 20 (by decide) (by decide) (by decide), hW 24 (by decide) (by decide) (by decide),
      hW 28 (by decide) (by decide) (by decide)]
  rw [hImP0Rest] at heLoop hRwRest
  have hX2NewEq : readWords imQ2 0x0f6c#32 8 =
      List.ofFn fun i : Fin 8 => (readWords im 0x0f6c#32 8).getD i.1 0#32 ^^^
        ((x3W.getD i.1 0#32 ^^^ (readWords im 0x0f6c#32 8).getD i.1 0#32) &&& mask) := by
    have hHd : imQ2.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) = w0' := by
      rw [hAgRest _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same _ _ _
    have hSplit : readWords imQ2 0x0f6c#32 8 =
        imQ2.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) :: readWords imQ2 (0x0f6c#32 +
          4#32) 7 := rfl
    rw [hSplit, hHd, hRwRest]
    rcases hx3E : x3W with _ | ⟨x3_0, _ | ⟨x3_1, _ | ⟨x3_2, _ | ⟨x3_3, _ | ⟨x3_4, _ | ⟨x3_5,
      _ | ⟨x3_6, _ | ⟨x3_7, r⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hx3E] at hx3Len)
    cases r with
    | cons _ _ => simp at hx3Len
    | nil =>
      rw [readWords8_of_sp]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, BitVec.add_zero,
        w0', w0, hx3E, List.drop, List.zipWith, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
  let cQ2 : BioCoreState := ⟨0x0c08#32, ⟨ra, 0x0f6c#32, x3, x4, x5, 0#32, x7, x8, x9,
    0x0f6c#32 + 4#32 + BitVec.ofNat 32 (4 * 7), x11, mask, x13_q, x14_q, swapPrev ^^^ kt⟩,
    x26, x27, false, none⟩
  obtain ⟨aW, bW, cBA, imBA, haLen, hbLen, haMod, hbMod, heBA, hldBA, htBA, hpBA, hpcBA, hspBA,
    hHighBA, hAAMod, hBBMod⟩ := c0_ba_sqr_exec (im := imQ2) (c := cQ2) (z2New := z2New)
    hldQ2 rfl rfl rfl rfl
  rw [hX2NewEq] at haMod hbMod
  have hQ2High : ∀ off : Nat, 96 ≤ off → off ≤ 144 → off % 4 = 0 →
      imQ2.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
        imH.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
    intro off hlo hhi hm
    have hNat : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 3948 + off :=
      addr_add_toNat (a := 0x0f6c#32)
        (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
    have hIdx : ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10).toNat = (3948 + off) / 4 := by
      rw [addr_wordIdx_toNat (by omega), hNat]
    have h4N : (0x0f6c#32 + 4#32 : BitVec 32).toNat = 3952 := rfl
    rw [hAgRest _ (Or.inr (by rw [hIdx, h4N]; omega))]
    dsimp only [imP0]
    exact imem_write_sp_ne imH 0 off _ (by decide) (by omega) (by decide) hm (by omega)
  have hEvBA : imBA.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = evBit := by
    rw [hHighBA 144 (by decide) (by decide) (by decide),
      hQ2High 144 (by decide) (by decide) (by decide)]
    dsimp only [imH]; simp (disch := decide) only [imem_write_sp_ne]; exact hEv
  rcases cBA with ⟨bapc, ⟨bar1, bar2, bar3, bar4, bar5, bar6, bar7, bar8, bar9, bar10, bar11,
    bar12, bar13, bar14, bar15⟩, bax26, bax27, batr, bapw⟩
  dsimp only at htBA hpBA hpcBA hspBA
  rcases htBA with rfl; rcases hpBA with rfl; rcases hpcBA with rfl; rcases hspBA with rfl
  obtain ⟨heW1, _⟩ := c0_sl_then 0x0db8 4 c0Wait1Ops c0Wait1_chk
    ((hePl.trans heLoop).trans heBA) hldBA rfl rfl rfl (inVals := [waitObs])
    (by dsimp only [c0Wait1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 144 (by decide) (by decide), trivial,
          ⟨List.cons_ne_nil _ _, by
            simpa only [setSReg, getSReg, BioRegs.set, BioRegs.get, evalBinOp,
              show (144 : Int64).toBitVec.setWidth 32 = 144#32 from rfl, BitVec.zero_add,
              hEvBA] using hEvNz⟩, trivial, trivial⟩)
  dsimp only [c0Wait1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heW1
  simp only [BitVec.zero_add, show (144 : Int64).toBitVec.setWidth 32 = 144#32 from rfl, hEvBA,
    show (0x0db8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0dc0#32 from rfl] at heW1
  obtain ⟨heW2, hldW2⟩ := c0_sl_then 0x0dc0 3 c0Wait2Ops c0Wait2_chk heW1 hldBA rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0Wait2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sp_stk 144 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c0Wait2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heW2 hldW2
  rw [show (0x0dc0#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0dc8#32 from rfl] at heW2
  simp only [BitVec.zero_add, show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl,
    show (144 : Int64).toBitVec.setWidth 32 = 144#32 from rfl] at heW2 hldW2
  let imW := imBA.writeWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) (evBit ^^^ 6#32)
  obtain ⟨cCallE, hcCallE, heJE⟩ := c0_jal_call 0x0dc8 .x1 (-3520) 4 0x0dcc#32 0x0008#32
    c0ET2Jal_chk (by decide) (by decide) heW2 hldW2 rfl rfl rfl
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, t0, t1, t2, t3, t4, t5, t6, t7,
    cE, imE, heET2, hldE, htE, hpE, hpcE, _, hspE, _, _, _, _, hAgE, hEMod, hT2Mod⟩ :=
    c0_fe_e_t2_spec (c := cCallE) (im := imW) (base := 0x0f6c#32)
      hldW2 (by rw [hcCallE]; rfl) (by rw [hcCallE]; rfl) (by rw [hcCallE])
      (by rw [hcCallE]; rfl) (by decide) (by decide) (by decide)
  rw [hcCallE] at hpcE hspE; dsimp only [setSReg, BioRegs.set] at hpcE hspE
  rw [show (0x0dcc#32 : BitVec 32) &&& ~~~1#32 = 0x0dcc#32 from rfl] at hpcE
  rcases cE with ⟨epc, ⟨er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13,
    er14, er15⟩, ex26, ex27, etr, epw⟩
  dsimp only at htE hpE hpcE hspE
  rcases htE with rfl; rcases hpE with rfl; rcases hpcE with rfl; rcases hspE with rfl
  obtain ⟨heMA, _⟩ := c0_sl_then 0x0dcc 3 c0MulArgOps c0MulArg_chk (heJE.trans heET2)
    hldE rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0MulArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMA
  simp only [BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (0x0dcc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0dd2#32 from rfl] at heMA
  obtain ⟨cCallM, hcCallM, heJM⟩ := c0_jal_call 0x0dd2 .x1 (-3274) 4 0x0dd6#32 0x0108#32
    c0MulJal_chk (by decide) (by decide) heMA hldE rfl rfl rfl
  obtain ⟨cM, imM, heMul, hldM, htM, hpM, hpcM, _, hspM, _, _, hAgM, hModM⟩ :=
    c0_fe_mul_spec (c := cCallM) (im := imE) (sp := 0x0f6c#32) (out := 0x0f6c#32)
      (aPtr := 0x0f6c#32 + 32#32) (bPtr := 0x0f6c#32 + 64#32)
      hldE (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl) (by rw [hcCallM])
      (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hcCallM] at hpcM; dsimp only [setSReg, BioRegs.set] at hpcM
  rw [show (0x0dd6#32 : BitVec 32) &&& ~~~1#32 = 0x0dd6#32 from rfl] at hpcM
  have hAA_W : readWords imW (0x0f6c#32 + 32#32) 8 = readWords imBA (0x0f6c#32 + 32#32) 8 :=
    readWords_write_outside_sp imBA (0x0f6c#32 + 32#32) 144 _ (Or.inr (Or.inl rfl))
      (by decide) (by decide) (Or.inr (by decide))
  have hBB_W : readWords imW (0x0f6c#32 + 64#32) 8 = readWords imBA (0x0f6c#32 + 64#32) 8 :=
    readWords_write_outside_sp imBA (0x0f6c#32 + 64#32) 144 _ (Or.inr (Or.inr (Or.inl rfl)))
      (by decide) (by decide) (Or.inr (by decide))
  have hAA_E : readWords imE (0x0f6c#32 + 32#32) 8 = readWords imBA (0x0f6c#32 + 32#32) 8 := by
    rw [← hAA_W]
    exact readWords_eq_of_agreeOutside hAgE (by decide) (by decide) (Or.inr (by decide))
  have hBB_E : readWords imE (0x0f6c#32 + 64#32) 8 = readWords imBA (0x0f6c#32 + 64#32) 8 := by
    rw [← hBB_W]
    exact readWords_eq_of_agreeOutside hAgE (by decide) (by decide) (Or.inr (by decide))
  rw [hAA_W, hBB_W] at hEMod
  rw [hAA_W] at hT2Mod
  rw [hAA_E, hBB_E] at hModM
  have hHighM : ∀ off : Nat, 96 ≤ off → off ≤ 144 → off % 4 = 0 →
      imM.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
        imW.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
    intro off hlo hhi hm
    have hNat : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 3948 + off :=
      addr_add_toNat (a := 0x0f6c#32)
        (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
    have hIdx : ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10).toNat = (3948 + off) / 4 := by
      rw [addr_wordIdx_toNat (by omega), hNat]
    have hspN : (0x0f6c#32 : BitVec 32).toNat = 3948 := rfl
    rw [hAgM _ (Or.inr (by rw [hIdx, hspN]; omega)) (Or.inr (by rw [hIdx, hspN]; omega)),
      hAgE _ (Or.inr (by rw [hIdx, hspN]; omega))]
  have hHighImW : ∀ off : Nat, 96 ≤ off → off ≤ 140 → off % 4 = 0 →
      imW.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
        imH.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
    intro off hlo hhi hm
    dsimp only [imW]
    rw [imem_write_sp_ne imBA 144 off _ (by decide) (by omega) (by decide) hm (by omega),
      hHighBA off hlo (by omega) hm, hQ2High off hlo (by omega) hm]
  have hInM : imM.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 innerCnt := by
    rw [hHighM 128 (by decide) (by decide) (by decide),
      hHighImW 128 (by decide) (by decide) (by decide)]
    dsimp only [imH]; simp (disch := decide) only [imem_write_sp_ne]; exact hIn
  have hKpM : imM.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) =
      0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * wordIdx) := by
    rw [hHighM 136 (by decide) (by decide) (by decide),
      hHighImW 136 (by decide) (by decide) (by decide)]
    dsimp only [imH]; simp (disch := decide) only [imem_write_sp_ne]; exact hKp
  obtain ⟨cEnd, imEnd, heTail, hldEnd, htEnd, hpEnd, hpcEnd, hspEnd, hX2End, hKEnd, hSwEnd,
    hCycEnd, hEvEnd, hKwEnd, hInEnd, hKpEnd⟩ :=
    c0_ladder_tail_exec (im := imM) (c := cM) (innerCnt := innerCnt) (wordIdx := wordIdx)
      hldM htM hpM hpcM hspM hInLo hInHi hWiLt hInM hKpM
  have hEM : (limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7] + limbs32Val bW *
    limbs32Val bW) % p25519 =
      (limbs32Val aW * limbs32Val aW) % p25519 := by
    rw [Nat.add_mod, ← hBBMod, ← Nat.add_mod, hEMod, hAAMod]
  have hT2M : limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7] % p25519 =
      (limbs32Val aW * limbs32Val aW + 121665 * limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7]) %
        p25519 := by
    rw [hT2Mod, Nat.add_mod, hAAMod, ← Nat.add_mod]
  have hX2M : limbs32Val (readWords imEnd 0x0f6c#32 8) % p25519 =
      ((limbs32Val aW * limbs32Val aW) * (limbs32Val bW * limbs32Val bW)) % p25519 := by
    rw [hX2End, hModM, Nat.mul_mod, hAAMod, hBBMod, ← Nat.mul_mod]
  have hEvBase :
      ([(0x0bc8#32, .local), (0x0bca#32, .local), (0x0bcc#32, .local), (0x0bd0#32, .local),
        (0x0bd2#32, .local), (0x0bd4#32, .local)] ++
       ([(0x0bd6#32, .local), (0x0bd8#32, .local), (0x0bdc#32, .push 1 mask),
         (0x0bde#32, .pop 0 (x3W.getD 0 0#32)), (0x0be0#32, .push 2 mask), (0x0be2#32, .local)] ++
        [(0x0be4#32, .push 1 w0), (0x0be6#32, .local), (0x0be8#32, .local), (0x0bea#32, .local),
         (0x0bec#32, .local), (0x0bee#32, .local), (0x0bf0#32, .local)]) :
       List (BitVec 32 × CommEvent)) =
      c0LocEvs [0x0bc8, 0x0bca, 0x0bcc, 0x0bd0, 0x0bd2, 0x0bd4, 0x0bd6, 0x0bd8] ++
      [(0x0bdc#32, .push 1 mask), (0x0bde#32, .pop 0 (x3W.getD 0 0#32)), (0x0be0#32, .push 2 mask),
       (0x0be2#32, .local), (0x0be4#32, .push 1 w0)] ++
      c0LocEvs [0x0be6, 0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0] := rfl
  have hWaitEv : ([(0x0db8#32, .local), (0x0dba#32, .local), (0x0dbc#32, .waitEv evBit waitObs),
      (0x0dbe#32, .clrEv (evBit.extractLsb' 0 24))] ++
      ([(0x0dc0#32, .local), (0x0dc4#32, .local), (0x0dc6#32, .local)] ++ [(0x0dc8#32, .local)]) :
      List (BitVec 32 × CommEvent)) =
      [(0x0db8#32, .local), (0x0dba#32, .local), (0x0dbc#32, .waitEv evBit waitObs),
       (0x0dbe#32, .clrEv (evBit.extractLsb' 0 24)), (0x0dc0#32, .local), (0x0dc4#32, .local),
       (0x0dc6#32, .local), (0x0dc8#32, .local)] := rfl
  have hMulEv : ([(0x0dcc#32, .local), (0x0dce#32, .local), (0x0dd0#32, .local)] ++
      [(0x0dd2#32, .local)] : List (BitVec 32 × CommEvent)) =
      c0LocEvs [0x0dcc, 0x0dce, 0x0dd0, 0x0dd2] := rfl
  have hApp3 : ∀ {α : Type} {a b c d r : List α}, a ++ (b ++ c) = d →
      a ++ (b ++ (c ++ r)) = d ++ r := fun h => by rw [← h]; simp only [List.append_assoc]
  have hW0 : (readWords im 0x0f6c#32 8).getD 0 0#32 = w0 := by rw [readWords8_of_sp]; rfl
  refine ⟨aW, bW, [e0, e1, e2, e3, e4, e5, e6, e7], [t0, t1, t2, t3, t4, t5, t6, t7], cEnd, imEnd,
    haLen, hbLen, rfl, rfl, haMod, hbMod, hEM, hT2M, hX2M,
    coreExec_castEvs ((heJM.trans heMul).trans heTail) ?_, hldEnd, htEnd, hpEnd, hpcEnd, hspEnd,
    ?_, ?_, ?_, ?_, ?_, hInEnd, hKpEnd⟩
  · dsimp only [c0LadderRoundEvs]
    simp only [List.append_assoc]
    rw [hApp3 hEvBase, hApp3 hWaitEv, append_head_eq hMulEv, hW0]
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      List.append_assoc]
    rfl
  · intro ⟨i, hi⟩
    rw [hKEnd ⟨i, hi⟩, hHighM (96 + 4 * i) (by omega) (by omega) (by omega),
      hHighImW (96 + 4 * i) (by omega) (by omega) (by omega)]
    dsimp only [imH]
    rw [imem_write_sp_ne _ 132 (96 + 4 *
      i) _ (by decide) (by omega) (by decide) (by omega) (by omega),
      imem_write_sp_ne _ 124 (96 + 4 *
        i) _ (by decide) (by omega) (by decide) (by omega) (by omega)]
  · rw [hCycEnd, hHighM 140 (by decide) (by decide) (by decide),
      hHighImW 140 (by decide) (by decide) (by decide)]
    dsimp only [imH]; simp (disch := decide) only [imem_write_sp_ne]
  · rw [hSwEnd, hHighM 132 (by decide) (by decide) (by decide),
      hHighImW 132 (by decide) (by decide) (by decide)]
    exact WordMem.readWord_writeWord_same _ _ _
  · rw [hEvEnd, hHighM 144 (by decide) (by decide) (by decide)]
    exact WordMem.readWord_writeWord_same _ _ _
  · rw [hKwEnd]
    by_cases h1 : 1 < innerCnt
    · simp only [h1, ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide]
      rw [hHighM 124 (by decide) (by decide) (by decide),
        hHighImW 124 (by decide) (by decide) (by decide)]
      dsimp only [imH]
      rw [imem_write_sp_ne _ 132 124 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        WordMem.readWord_writeWord_same]
    · by_cases h0 : 0 < wordIdx
      · simp only [h1, h0, ↓reduceIte]
        rw [hHighM (96 + 4 * (wordIdx - 1)) (by omega) (by omega) (by omega),
          hHighImW (96 + 4 * (wordIdx - 1)) (by omega) (by omega) (by omega)]
        dsimp only [imH]
        rw [imem_write_sp_ne _ 132 (96 + 4 *
          (wordIdx - 1)) _ (by decide) (by omega) (by decide) (by omega) (by omega),
          imem_write_sp_ne _ 124 (96 + 4 *
            (wordIdx - 1)) _ (by decide) (by omega) (by decide) (by omega) (by omega)]
      · simp only [h1, h0, ↓reduceIte, show (2 : Nat) = 1 ↔ False by decide]
        rw [hHighM 124 (by decide) (by decide) (by decide),
          hHighImW 124 (by decide) (by decide) (by decide)]
        dsimp only [imH]
        rw [imem_write_sp_ne _ 132 124 _ (by decide) (by decide) (by decide) (by decide) (by
          decide),
          WordMem.readWord_writeWord_same]

/-! ## 6. Final Swap, SafeGCD Init/Loop, Stage B Finish & Stage C Halt (`0x0df8` → `0x0ef8`) -/

private noncomputable def c0FswHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0df8, .lw .x12 .x2 132, 2), (0x0dfa, .bin .sub .x12 .x0 .x12, 4),
   (0x0dfe, .fifoPush 1 .x12, 2), (0x0e00, .fifoPop .x14 0, 2),
   (0x0e02, .fifoPush 2 .x12, 2), (0x0e04, .lw .x13 .x2 0, 2)]

private noncomputable def c0FswPeelOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e06, .fifoPush 1 .x13, 2), (0x0e08, .bin .xor .x14 .x14 .x13, 2),
   (0x0e0a, .bin .and .x14 .x14 .x12, 2), (0x0e0c, .bin .xor .x13 .x13 .x14, 2),
   (0x0e0e, .sw .x13 .x2 0, 2), (0x0e10, .imm .addi .x10 .x2 4, 2),
   (0x0e12, .imm .addi .x6 .x0 7, 2)]

private noncomputable def c0FswB1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e14, .lw .x13 .x10 0, 2), (0x0e16, .fifoPush 1 .x13, 2),
   (0x0e18, .fifoPop .x14 0, 2), (0x0e1a, .bin .xor .x14 .x14 .x13, 2),
   (0x0e1c, .bin .and .x14 .x14 .x12, 2)]

private noncomputable def c0FswB2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e1e, .bin .xor .x13 .x13 .x14, 2), (0x0e20, .sw .x13 .x10 0, 2),
   (0x0e22, .imm .addi .x10 .x10 4, 2), (0x0e24, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c0SgPreOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e2a, .imm .addi .x2 .x2 (-32), 2), (0x0e2c, .imm .addi .x10 .x2 100, 2),
   (0x0e2e, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c0SgFInit1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e32, .sw .x0 .x2 132, 2), (0x0e34, .imm .addi .x13 .x0 (-19), 2),
   (0x0e36, .sw .x13 .x2 64, 2), (0x0e38, .imm .addi .x10 .x2 68, 2),
   (0x0e3a, .imm .addi .x13 .x0 (-1), 2), (0x0e3c, .imm .addi .x11 .x0 6, 2)]

private noncomputable def c0SgLipBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e3e, .sw .x13 .x10 0, 2), (0x0e40, .imm .addi .x10 .x10 4, 2),
   (0x0e42, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0SgFInit2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e46, .imm .srli .x13 .x13 1, 2), (0x0e48, .sw .x13 .x2 92, 2),
   (0x0e4a, .sw .x0 .x2 96, 2), (0x0e4c, .imm .addi .x10 .x0 20, 2),
   (0x0e4e, .sw .x10 .x2 16, 2)]

private noncomputable def c0SgHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e50, .fifoPop .x8 0, 2), (0x0e52, .fifoPop .x9 0, 2),
   (0x0e54, .lw .x5 .x2 16, 2), (0x0e56, .imm .addi .x5 .x5 (-1), 2),
   (0x0e58, .sw .x5 .x2 16, 2)]

private noncomputable def c0SgPopQrOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e5e, .fifoPop .x13 0, 2), (0x0e60, .fifoPop .x14 0, 2),
   (0x0e62, .sw .x8 .x2 0, 2), (0x0e64, .sw .x9 .x2 4, 2),
   (0x0e66, .sw .x13 .x2 8, 2), (0x0e68, .sw .x14 .x2 12, 2)]

private noncomputable def c0SgL0A1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e6a, .imm .addi .x11 .x2 64, 2), (0x0e6c, .imm .addi .x12 .x2 100, 2)]

private noncomputable def c0SgL0A2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e70, .fifoPush 1 .x13, 2), (0x0e72, .lw .x8 .x2 8, 2), (0x0e74, .lw .x9 .x2 12, 2)]

private noncomputable def c0SgNCalcOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e78, .fifoPush 1 .x13, 2), (0x0e7a, .lw .x13 .x2 16, 2),
   (0x0e7c, .imm .srli .x6 .x13 1, 4), (0x0e80, .imm .addi .x6 .x6 2, 2),
   (0x0e82, .imm .addi .x14 .x0 8, 2)]

private noncomputable def c0SgNClampOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e88, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c0SgFg1ArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e8a, .sw .x6 .x2 20, 2), (0x0e8c, .lw .x8 .x2 0, 2), (0x0e8e, .lw .x9 .x2 4, 2),
   (0x0e90, .imm .addi .x10 .x2 136, 2), (0x0e92, .imm .addi .x11 .x2 64, 2),
   (0x0e94, .imm .addi .x12 .x2 100, 2)]

private noncomputable def c0SgFg2ArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e98, .lw .x6 .x2 20, 2), (0x0e9a, .lw .x8 .x2 8, 2), (0x0e9c, .lw .x9 .x2 12, 2),
   (0x0e9e, .imm .addi .x10 .x2 100, 2), (0x0ea0, .imm .addi .x11 .x2 64, 2),
   (0x0ea2, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c0SgCpyHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ea6, .lw .x6 .x2 20, 2), (0x0ea8, .imm .addi .x6 .x6 1, 2),
   (0x0eaa, .imm .addi .x10 .x2 136, 2), (0x0eac, .imm .addi .x11 .x2 64, 2)]

private noncomputable def c0SgCpyBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0eae, .lw .x14 .x10 0, 2), (0x0eb0, .sw .x14 .x11 0, 2),
   (0x0eb2, .imm .addi .x10 .x10 4, 2), (0x0eb4, .imm .addi .x11 .x11 4, 2),
   (0x0eb6, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c0SgLastArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ebe, .imm .addi .x6 .x0 2, 2), (0x0ec0, .imm .addi .x10 .x2 136, 2),
   (0x0ec2, .imm .addi .x11 .x2 64, 2), (0x0ec4, .imm .addi .x12 .x2 100, 2)]

private noncomputable def c0SgLastPostOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ec8, .fifoPush 2 .x15, 2), (0x0eca, .imm .addi .x2 .x2 32, 2)]

private noncomputable def c0FinPopArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ecc, .imm .addi .x10 .x2 32, 2), (0x0ece, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c0FinMulArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ed2, .bin .add .x10 .x0 .x2, 2), (0x0ed4, .bin .add .x11 .x0 .x2, 2),
   (0x0ed6, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c0FinOutHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0edc, .bin .add .x10 .x0 .x2, 2), (0x0ede, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0FinOutBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ee0, .lw .x14 .x10 0, 2), (0x0ee2, .fifoPush 2 .x14, 2),
   (0x0ee4, .imm .addi .x10 .x10 4, 2), (0x0ee6, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0FinAckOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0eea, .fifoPop .x14 0, 2)]

private noncomputable def c0StageCOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0eec, .clkRd .x13, 2), (0x0eee, .lw .x14 .x2 140, 2),
   (0x0ef0, .bin .sub .x13 .x13 .x14, 2), (0x0ef2, .imm .slli .x13 .x13 2, 2),
   (0x0ef4, .imm .srli .x13 .x13 2, 2), (0x0ef6, .fifoPush 3 .x13, 2)]

private theorem c0FswHead_chk : c0Img.decodeSLBlock 0x0df8 6 = some c0FswHeadOps := rfl
private theorem c0FswPeel_chk : c0Img.decodeSLBlock 0x0e06 7 = some c0FswPeelOps := rfl
private theorem c0FswB1_chk : c0Img.decodeSLBlock 0x0e14 5 = some c0FswB1Ops := rfl
private theorem c0FswB2_chk : c0Img.decodeSLBlock 0x0e1e 4 = some c0FswB2Ops := rfl
private theorem c0FswBr_chk : c0Img.checkBranchAt 0x0e26 1 .x6 .x0 (-18) 4 = true := rfl
private theorem c0SgPre_chk : c0Img.decodeSLBlock 0x0e2a 3 = some c0SgPreOps := rfl
private theorem c0SgPopJal_chk : c0Img.checkJalAt 0x0e30 .x1 204 2 = true := rfl
private theorem c0SgFInit1_chk : c0Img.decodeSLBlock 0x0e32 6 = some c0SgFInit1Ops := rfl
private theorem c0SgLipBody_chk : c0Img.decodeSLBlock 0x0e3e 3 = some c0SgLipBodyOps := rfl
private theorem c0SgLipBr_chk : c0Img.checkBranchAt 0x0e44 1 .x11 .x0 (-6) 2 = true := rfl
private theorem c0SgFInit2_chk : c0Img.decodeSLBlock 0x0e46 5 = some c0SgFInit2Ops := rfl
private theorem c0SgHead_chk : c0Img.decodeSLBlock 0x0e50 5 = some c0SgHeadOps := rfl
private theorem c0SgLastBr_chk : c0Img.checkBranchAt 0x0e5a 0 .x5 .x0 100 4 = true := rfl
private theorem c0SgPopQr_chk : c0Img.decodeSLBlock 0x0e5e 6 = some c0SgPopQrOps := rfl
private theorem c0SgL0A1_chk : c0Img.decodeSLBlock 0x0e6a 2 = some c0SgL0A1Ops := rfl
private theorem c0SgL0Jal1_chk : c0Img.checkJalAt 0x0e6e .x1 (-954) 2 = true := rfl
private theorem c0SgL0A2_chk : c0Img.decodeSLBlock 0x0e70 3 = some c0SgL0A2Ops := rfl
private theorem c0SgL0Jal2_chk : c0Img.checkJalAt 0x0e76 .x1 (-962) 2 = true := rfl
private theorem c0SgNCalc_chk : c0Img.decodeSLBlock 0x0e78 5 = some c0SgNCalcOps := rfl
private theorem c0SgNBr_chk : c0Img.checkBranchAt 0x0e84 2 .x6 .x14 6 4 = true := rfl
private theorem c0SgNClamp_chk : c0Img.decodeSLBlock 0x0e88 1 = some c0SgNClampOps := rfl
private theorem c0SgFg1Arg_chk : c0Img.decodeSLBlock 0x0e8a 6 = some c0SgFg1ArgOps := rfl
private theorem c0SgFg1Jal_chk : c0Img.checkJalAt 0x0e96 .x1 (-938) 2 = true := rfl
private theorem c0SgFg2Arg_chk : c0Img.decodeSLBlock 0x0e98 6 = some c0SgFg2ArgOps := rfl
private theorem c0SgFg2Jal_chk : c0Img.checkJalAt 0x0ea4 .x1 (-952) 2 = true := rfl
private theorem c0SgCpyHead_chk : c0Img.decodeSLBlock 0x0ea6 4 = some c0SgCpyHeadOps := rfl
private theorem c0SgCpyBody_chk : c0Img.decodeSLBlock 0x0eae 5 = some c0SgCpyBodyOps := rfl
private theorem c0SgCpyBr_chk : c0Img.checkBranchAt 0x0eb8 1 .x6 .x0 (-10) 4 = true := rfl
private theorem c0SgBackJal_chk : c0Img.checkJalAt 0x0ebc .x0 (-108) 2 = true := rfl
private theorem c0SgLastArg_chk : c0Img.decodeSLBlock 0x0ebe 4 = some c0SgLastArgOps := rfl
private theorem c0SgLastJal_chk : c0Img.checkJalAt 0x0ec6 .x1 (-986) 2 = true := rfl
private theorem c0SgLastPost_chk : c0Img.decodeSLBlock 0x0ec8 2 = some c0SgLastPostOps := rfl
private theorem c0FinPopArg_chk : c0Img.decodeSLBlock 0x0ecc 2 = some c0FinPopArgOps := rfl
private theorem c0FinPopJal_chk : c0Img.checkJalAt 0x0ed0 .x1 44 2 = true := rfl
private theorem c0FinMulArg_chk : c0Img.decodeSLBlock 0x0ed2 3 = some c0FinMulArgOps := rfl
private theorem c0FinMulJal_chk : c0Img.checkJalAt 0x0ed8 .x1 (-3536) 4 = true := rfl
private theorem c0FinOutHead_chk : c0Img.decodeSLBlock 0x0edc 2 = some c0FinOutHeadOps := rfl
private theorem c0FinOutBody_chk : c0Img.decodeSLBlock 0x0ee0 4 = some c0FinOutBodyOps := rfl
private theorem c0FinOutBr_chk : c0Img.checkBranchAt 0x0ee8 1 .x12 .x0 (-8) 2 = true := rfl
private theorem c0FinAck_chk : c0Img.decodeSLBlock 0x0eea 1 = some c0FinAckOps := rfl
private theorem c0StageC_chk : c0Img.decodeSLBlock 0x0eec 6 = some c0StageCOps := rfl
private theorem c0Halt_chk : c0Img.checkHaltAt 0x0ef8 = true := rfl

private theorem c0_sg_imem_write_ne (im : Imem) (off1 off2 : Nat) (v : BitVec 32)
    (h1 : off1 ≤ 176) (h2 : off2 ≤ 176) (hm1 : off1 % 4 = 0) (hm2 : off2 % 4 = 0)
    (hne : off1 ≠ off2) :
    (im.writeWord ((0x0f4c#32 + BitVec.ofNat 32 off1).extractLsb' 2 10) v).readWord
      ((0x0f4c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq; have h := congrArg BitVec.toNat heq
  have ha : (0x0f4c#32 + BitVec.ofNat 32 off1).toNat = 3916 + off1 :=
    addr_add_toNat (a := 0x0f4c#32)
      (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
  have hb : (0x0f4c#32 + BitVec.ofNat 32 off2).toNat = 3916 + off2 :=
    addr_add_toNat (a := 0x0f4c#32)
      (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), ha, hb] at h; omega

private theorem c0_fsw_loop_exec {ra sp x3 x4 x5 x7 x8 x9 x11 mask x15 x26 x27 : BitVec 32} :
    ∀ (x3s : List (BitVec 32)), x3s ≠ [] → x3s.length ≤ 8 →
      ∀ (im : Imem) (ptr x13 x14 : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ ptr.toNat → ptr.toNat + 4 * x3s.length ≤ 0x1000 →
        ptr.toNat % 4 = 0 →
        ∃ im' x13' x14',
          CoreExec c0Img 0 (c0FswLoopEvs (readWords im ptr x3s.length) x3s)
            ⟨0x0e14#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 x3s.length, x7, x8, x9, ptr, x11,
              mask, x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0e2a#32, ⟨ra, sp, x3, x4, x5, 0#32, x7, x8, x9,
              ptr + BitVec.ofNat 32 (4 * x3s.length), x11, mask, x13', x14', x15⟩,
              x26, x27, false, none⟩ im' ∧
          c0Img.Loaded im' ∧
          readWords im' ptr x3s.length =
            List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& mask)) (readWords im ptr x3s.length) x3s ∧
          imemAgreeOutside im im' (ptr.toNat / 4) (ptr.toNat / 4 + x3s.length) := by
  intro x3s
  induction x3s with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    intro _ hLen im ptr x13 x14 hload hLo hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    have hStk : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c0Img]; omega, by omega, hAl⟩
    obtain ⟨he1, _⟩ := c0_coreExec_of_sl_eq 0x0e14 5 c0FswB1Ops c0FswB1_chk
      (c := ⟨0x0e14#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 (rest.length + 1), x7, x8, x9,
        ptr, x11, mask, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [w])
      hload rfl rfl rfl
      (by dsimp only [c0FswB1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
    dsimp only [c0FswB1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (0x0e14#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e1e#32 from rfl] at he1
    obtain ⟨he2, hld1⟩ := c0_sl_then 0x0e1e 4 c0FswB2Ops c0FswB2_chk he1 hload rfl rfl rfl
      (inVals := [])
      (by dsimp only [c0FswB2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨trivial, hStk, trivial, trivial, trivial⟩)
    dsimp only [c0FswB2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at he2 hld1
    rw [show (0x0e1e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e26#32 from rfl] at he2
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega), Nat.succ_sub_one] at he2 hld1
    let a0 := im.readWord (ptr.extractLsb' 2 10)
    let a0' := a0 ^^^ ((w ^^^ a0) &&& mask)
    let im1 := im.writeWord (ptr.extractLsb' 2 10) a0'
    have heBr := c0_branch_then 0x0e26 1 .x6 .x0 (-18) 4 0x0e14#32 0x0e2a#32
      c0FswBr_chk (by decide) (by decide) he2 hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at heBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr
      refine ⟨im1, a0', (w ^^^ a0) &&& mask, coreExec_castEvs heBr ?_, hld1, ?_, ?_⟩
      · simp only [List.length_nil, readWords, c0FswLoopEvs, c0LocEvs, List.map,
          List.cons_append, List.nil_append]
      · rw [readWords, readWords]; dsimp only [im1, a0', a0, List.zipWith]
        rw [WordMem.readWord_writeWord_same]; rfl
      · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega
    | cons w2 rest2 =>
      have hne : (w2 :: rest2) ≠ [] := List.cons_ne_nil _ _
      simp only [List.length_cons] at hLen hHi heBr ⊢
      simp only [bv32_ofNat_bne_zero (n := rest2.length + 1) (by omega) (by omega),
        ↓reduceIte] at heBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im', x13', x14', heR, hld', hRw, hAg⟩ := ih hne
        (by simp only [List.length_cons]; omega) im1 (ptr + 4#32) a0' ((w ^^^ a0) &&& mask)
        hld1 (by omega) (by simp only [List.length_cons]; omega) (by omega)
      simp only [List.length_cons] at hRw
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * ((w2 :: rest2).length + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [hpEnd] at heR
      have hRw1 : readWords im1 (ptr + 4#32) (rest2.length + 1) =
          readWords im (ptr + 4#32) (rest2.length + 1) := by
        apply readWords_eq_of_agreeOutside (lo := ptr.toNat / 4) (hi := ptr.toNat / 4 + 1)
        · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega)] at this; omega
        · rw [hp4]; omega
        · rw [hp4]; omega
        · rw [hp4]; exact Or.inr (by omega)
      rw [hRw1] at hRw
      refine ⟨im', x13', x14', coreExec_castEvs (heBr.trans heR) ?_, hld', ?_, ?_⟩
      · have hE : readWords im1 (ptr + 4#32) (w2 :: rest2).length =
            readWords im (ptr + 4#32) (rest2.length + 1) := by
          simpa only [List.length_cons] using hRw1
        rw [hE]
        simp only [readWords, c0FswLoopEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]
      · have hL : readWords im' ptr (rest2.length + 1 + 1) =
            im'.readWord (ptr.extractLsb' 2 10) :: readWords im' (ptr + 4#32) (rest2.length + 1) :=
              rfl
        have hR : readWords im ptr (rest2.length + 1 + 1) =
            a0 :: readWords im (ptr + 4#32) (rest2.length + 1) := rfl
        rw [hL, hR, hRw]; dsimp only [List.zipWith]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · intro idx hout
        rw [hAg idx (by simp only [List.length_cons]; rw [hp4]; omega)]
        apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

private theorem c0_lip_loop_exec {ra sp x3 x4 x5 x6 x7 x8 x9 x12 val x14 x15 x26 x27 : BitVec 32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 6 →
      ∀ (im : Imem) (ptr : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ ptr.toNat → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ im',
          CoreExec c0Img 0
            ((List.replicate k (c0LocEvs [0x0e3e, 0x0e40, 0x0e42, 0x0e44])).flatten)
            ⟨0x0e3e#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, BitVec.ofNat 32 k, x12,
              val, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0e46#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * k),
              0#32, x12, val, x14, x15⟩, x26, x27, false, none⟩ im' ∧
          c0Img.Loaded im' ∧ readWords im' ptr k = List.replicate k val ∧
          imemAgreeOutside im im' (ptr.toNat / 4) (ptr.toNat / 4 + k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe im ptr hload hLo hHi hAl
    have hStk : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c0Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1⟩ := c0_coreExec_of_sl_eq 0x0e3e 3 c0SgLipBodyOps c0SgLipBody_chk
      (c := ⟨0x0e3e#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, BitVec.ofNat 32 (k + 1),
        x12, val, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [])
      hload rfl rfl rfl
      (by dsimp only [c0SgLipBodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hStk, trivial, trivial, trivial⟩)
    dsimp only [c0SgLipBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    rw [show (0x0e3e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0e44#32 from rfl] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at heB hld1
    let im1 := im.writeWord (ptr.extractLsb' 2 10) val
    have hBr := c0_branch_then 0x0e44 1 .x11 .x0 (-6) 2 0x0e3e#32 0x0e46#32
      c0SgLipBr_chk (by decide) (by decide) heB hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, coreExec_castEvs hBr ?_, hld1, ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, List.flatten_nil, c0LocEvs, List.map,
          List.cons_append, List.nil_append, List.append_nil]
      · rw [readWords]; dsimp only [im1]; rw [WordMem.readWord_writeWord_same]; rfl
      · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im', heR, hld', hRw, hAg⟩ := ih (Nat.succ_pos k') (by omega) im1 (ptr + 4#32) hld1
        (by omega) (by omega) (by omega)
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          ptr + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpEnd] at heR
      refine ⟨im', coreExec_castEvs (hBr.trans heR) ?_, hld', ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, c0LocEvs, List.map,
          List.cons_append, List.nil_append]
      · rw [readWords, hRw]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · intro idx hout
        rw [hAg idx (by rw [hp4]; omega)]
        apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

private theorem c0_sg_cpy_loop_exec {ra sp x3 x4 x5 x7 x8 x9 x12 x13 x15 x26 x27 : BitVec 32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 9 →
      ∀ (im : Imem) (src dst x14 : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ dst.toNat → src.toNat + 4 * k ≤ 0x1000 →
        dst.toNat + 4 * k ≤ 0x1000 → src.toNat % 4 = 0 → dst.toNat % 4 = 0 →
        (dst.toNat + 4 * k ≤ src.toNat ∨ src.toNat + 4 * k ≤ dst.toNat) →
        ∃ im' x14',
          CoreExec c0Img 0
            ((List.replicate k (c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4, 0x0eb6, 0x0eb8])).flatten)
            ⟨0x0eae#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 k, x7, x8, x9, src, dst, x12, x13,
              x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0ebc#32, ⟨ra, sp, x3, x4, x5, 0#32, x7, x8, x9,
              src + BitVec.ofNat 32 (4 * k), dst + BitVec.ofNat 32 (4 * k), x12, x13, x14', x15⟩,
              x26, x27, false, none⟩ im' ∧
          c0Img.Loaded im' ∧ readWords im' dst k = readWords im src k ∧
          imemAgreeOutside im im' (dst.toNat / 4) (dst.toNat / 4 + k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe im src dst x14 hload hdLo hsHi hdHi hsAl hdAl hDisj
    have hLoc : isLocalWordAddr (src + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hsAl⟩
    have hStk : c0Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c0Img]; omega, by omega, hdAl⟩
    obtain ⟨heB, hld1⟩ := c0_coreExec_of_sl_eq 0x0eae 5 c0SgCpyBodyOps c0SgCpyBody_chk
      (c := ⟨0x0eae#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 (k + 1), x7, x8, x9, src, dst,
        x12, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [])
      hload rfl rfl rfl
      (by dsimp only [c0SgCpyBodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, hStk, trivial, trivial, trivial, trivial⟩)
    dsimp only [c0SgCpyBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    rw [show (0x0eae#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0eb8#32 from rfl] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at heB hld1
    let v0 := im.readWord (src.extractLsb' 2 10)
    let im1 := im.writeWord (dst.extractLsb' 2 10) v0
    have hBr := c0_branch_then 0x0eb8 1 .x6 .x0 (-10) 4 0x0eae#32 0x0ebc#32
      c0SgCpyBr_chk (by decide) (by decide) heB hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, v0, coreExec_castEvs hBr ?_, hld1, ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, List.flatten_nil, c0LocEvs, List.map,
          List.cons_append, List.nil_append, List.append_nil]
      · rw [readWords, readWords]; dsimp only [im1, v0]; rw [WordMem.readWord_writeWord_same]; rfl
      · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hs4 : (src + 4#32).toNat = src.toNat + 4 := addr_add_toNat (by omega)
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im', x14', heR, hld', hRw, hAg⟩ := ih (Nat.succ_pos k') (by omega) im1
        (src + 4#32) (dst + 4#32) v0 hld1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      have hsEnd : src + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          src + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hdEnd : dst + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          dst + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hsEnd, hdEnd] at heR
      have hSrc1 : readWords im1 (src + 4#32) (k' + 1) = readWords im (src + 4#32) (k' + 1) := by
        apply readWords_eq_of_agreeOutside (lo := dst.toNat / 4) (hi := dst.toNat / 4 + 1)
        · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega)] at this; omega
        · rw [hs4]; omega
        · rw [hs4]; omega
        · rw [hs4]; rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega)
      rw [hSrc1] at hRw
      refine ⟨im', x14', coreExec_castEvs (hBr.trans heR) ?_, hld', ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, c0LocEvs, List.map,
          List.cons_append, List.nil_append]
      · have hL : readWords im' dst (k' + 1 + 1) =
            im'.readWord (dst.extractLsb' 2 10) :: readWords im' (dst + 4#32) (k' + 1) := rfl
        have hR : readWords im src (k' + 1 + 1) = v0 :: readWords im (src + 4#32) (k' + 1) := rfl
        rw [hL, hR, hRw]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hd4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · intro idx hout
        rw [hAg idx (by rw [hd4]; omega)]
        apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

private theorem c0_out_loop_exec {im : Imem} {ra sp x3 x4 x5 x6 x7 x8 x9 x11 x13 x15 x26 x27 :
    BitVec 32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (ptr x14 : BitVec 32),
        c0Img.Loaded im → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ x14',
          CoreExec c0Img 0 (c0OutLoopEvs (readWords im ptr k))
            ⟨0x0ee0#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, BitVec.ofNat 32 k,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0eea#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * k),
              x11, 0#32, x13, x14', x15⟩, x26, x27, false, none⟩ im := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe ptr x14 hload hHi hAl
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    obtain ⟨heB, _⟩ := c0_coreExec_of_sl_eq 0x0ee0 4 c0FinOutBodyOps c0FinOutBody_chk
      (c := ⟨0x0ee0#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, BitVec.ofNat 32 (k + 1),
        x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [c0FinOutBodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only [c0FinOutBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one,
      show (0x0ee0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ee8#32 from rfl] at heB
    have hBr := c0_branch_then 0x0ee8 1 .x12 .x0 (-8) 2 0x0ee0#32 0x0eea#32
      c0FinOutBr_chk (by decide) (by decide) heB hload rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im.readWord (ptr.extractLsb' 2 10), coreExec_castEvs hBr ?_⟩
      simp only [readWords, c0OutLoopEvs, List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨x14', heR⟩ := ih (Nat.succ_pos k') (by omega) (ptr + 4#32)
        (im.readWord (ptr.extractLsb' 2 10)) hload (by omega) (by omega)
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          ptr + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpEnd] at heR
      refine ⟨x14', coreExec_castEvs (hBr.trans heR) ?_⟩
      simp only [readWords, c0OutLoopEvs, List.cons_append, List.nil_append]

private theorem limbsSigned_p25519_9 :
    limbsSigned [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
      0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32, 0#32] = (p25519 : Int) := by
  decide

private theorem limbsSigned_append_zero (ws : List (BitVec 32)) :
    limbsSigned (ws ++ [0#32]) = (limbs32Val ws : Int) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.cons_append]
    rw [limbsSigned_cons_ne_nil w (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      ih, limbs32Val]
    omega

public theorem c0_final_swap_sg_init_exec {im : Imem} {c : BioCoreState}
    {swapFinal : BitVec 32} {x3W gW : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0df8#32) (hsp : c.regs.X2 = 0x0f6c#32)
    (hSw : im.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = swapFinal)
    (hx3Len : x3W.length = 8) (hgLen : gW.length = 8) :
    let finalMask := 0#32 - swapFinal
    let x2W := readWords im 0x0f6c#32 8
    let x2Fin := List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) x2W x3W
    ∃ c' im',
      CoreExec c0Img 0 (c0FinalSwapSgInitEvs finalMask x2W x3W gW) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0e50#32 ∧ c'.regs.X2 = 0x0f4c#32 ∧
      readWords im' (0x0f4c#32 + 32#32) 8 = x2Fin ∧
      im'.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = 20#32 ∧
      limbsSigned (readWords im' (0x0f4c#32 + 64#32) 9) = (p25519 : Int) ∧
      limbsSigned (readWords im' (0x0f4c#32 + 100#32) 9) = (limbs32Val gW : Int) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let finalMask := 0#32 - swapFinal
  obtain ⟨heH, _⟩ := c0_coreExec_of_sl_eq 0x0df8 6 c0FswHeadOps c0FswHead_chk
    (c := ⟨0x0df8#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [x3W.getD 0 0#32]) hload rfl rfl rfl
    (by dsimp only [c0FswHeadOps, SLBlockPre3, MiniPre3, execMini3, getSReg, setSReg,
          evalBinOp, BioRegs.get, BioRegs.set, List.tail]
        exact ⟨c0_sp_loc 132 (by decide) (by decide), trivial, trivial, List.cons_ne_nil _ _,
          trivial, c0_sp_loc 0 (by decide) (by decide), trivial⟩)
  dsimp only [c0FswHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH
  simp only [show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, hSw,
    show (0x0df8#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x0e06#32 from rfl] at heH
  obtain ⟨hePl, hldPl⟩ := c0_sl_then 0x0e06 7 c0FswPeelOps c0FswPeel_chk heH hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0FswPeelOps, SLBlockPre3, MiniPre3, execMini3, getSReg, setSReg,
          evalBinOp, BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, trivial, trivial, c0_sp_stk 0 (by decide) (by decide),
          trivial, trivial, trivial⟩)
  dsimp only [c0FswPeelOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePl hldPl
  simp only [BitVec.zero_add, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (7 : Int64).toBitVec.setWidth 32 = 7#32 from rfl,
    show (0x0e06#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x0e14#32 from rfl] at hePl hldPl
  let w0 := im.readWord ((0x0f6c#32 + 0#32).extractLsb' 2 10)
  let w0' := w0 ^^^ ((x3W.getD 0 0#32 ^^^ w0) &&& finalMask)
  let im0 := im.writeWord ((0x0f6c#32 + 0#32).extractLsb' 2 10) w0'
  have hx3DropLen : (x3W.drop 1).length = 7 := by simp [hx3Len]
  have hx3DropNe : x3W.drop 1 ≠ [] := by intro h; rw [h] at hx3DropLen; simp at hx3DropLen
  have hgNe : gW ≠ [] := by intro h; rw [h] at hgLen; simp at hgLen
  obtain ⟨im1, x13_1, x14_1, heFsw, hld1, hRwRest, hAgRest⟩ := c0_fsw_loop_exec (x3W.drop 1)
    hx3DropNe (by omega) im0 (0x0f6c#32 + 4#32) w0' ((x3W.getD 0 0#32 ^^^ w0) &&& finalMask)
    hldPl (by decide) (by rw [hx3DropLen]; decide) (by decide)
  rw [hx3DropLen] at heFsw hRwRest hAgRest
  have hIm0Rest : readWords im0 (0x0f6c#32 + 4#32) 7 = (readWords im 0x0f6c#32 8).drop 1 := by
    have hR7 : readWords im (0x0f6c#32 + 4#32) 7 = (readWords im 0x0f6c#32 8).drop 1 := rfl
    rw [← hR7]
    apply readWords_eq_of_agreeOutside (lo := 3948 / 4) (hi := 3948 / 4 + 1)
    · intro idx hout; dsimp only [im0]; apply WordMem.readWord_writeWord_ne
      intro h; have := congrArg BitVec.toNat h
      have ha : (0x0f6c#32 + 0#32 : BitVec 32).toNat = 3948 := rfl
      rw [addr_wordIdx_toNat (by omega), ha] at this; omega
    · decide
    · decide
    · exact Or.inr (by decide)
  rw [hIm0Rest] at heFsw hRwRest
  have hRwX2 : readWords im1 0x0f6c#32 8 =
      List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) (readWords im 0x0f6c#32 8) x3W := by
    have hHd : im1.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) = w0' := by
      rw [hAgRest _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same _ _ _
    have hSp : readWords im1 0x0f6c#32 8 =
        im1.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) :: readWords im1 (0x0f6c#32 +
          4#32) 7 := rfl
    rw [hSp, hHd, hRwRest]
    cases x3W with
    | nil => simp at hx3Len
    | cons x3_0 rest =>
      have hSpIm : readWords im 0x0f6c#32 8 = w0 :: (readWords im 0x0f6c#32 8).drop 1 := rfl
      rw [hSpIm]; rfl
  have hAg1 : imemAgreeOutside im im1 ((0x0f6c#32 : BitVec 32).toNat / 4) ((0x0f6c#32 : BitVec
    32).toNat / 4 + 8) := by
    intro idx hout
    have h4N : (0x0f6c#32 + 4#32 : BitVec 32).toNat = 3952 := rfl
    have h0N : (0x0f6c#32 : BitVec 32).toNat = 3948 := rfl
    rw [hAgRest idx (by rw [h4N]; rw [h0N] at hout; omega)]
    dsimp only [im0]; apply WordMem.readWord_writeWord_ne
    intro h; have := congrArg BitVec.toNat h
    have ha : (0x0f6c#32 + 0#32 : BitVec 32).toNat = 3948 := rfl
    rw [addr_wordIdx_toNat (by omega), ha] at this; rw [h0N] at hout; omega
  obtain ⟨hePre, _⟩ := c0_sl_then 0x0e2a 3 c0SgPreOps c0SgPre_chk (hePl.trans heFsw)
    hld1 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0SgPreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePre
  simp only [BitVec.zero_add,
    show (0x0f6c#32 : BitVec 32) + (-32 : Int64).toBitVec.setWidth 32 = 0x0f4c#32 from rfl,
    show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0e2a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0e30#32 from rfl] at hePre
  obtain ⟨cCall, hcCall, heJ⟩ := c0_jal_call 0x0e30 .x1 204 2 0x0e32#32 0x0efc#32
    c0SgPopJal_chk (by decide) (by decide) hePre hld1 rfl rfl rfl
  obtain ⟨c2, im2, hePop, hld2, ht2, hp2, hpc2, _, hsp2, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hRwG, hAg2⟩ := c0_pop_f0_spec (c := cCall) (im := im1) (dst := 0x0f4c#32 + 100#32) gW hgNe
    hld1 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
    (by rw [hcCall]; rfl) (by rw [hcCall, hgLen]; rfl)
    (by decide) (by rw [hgLen]; decide) (by decide)
  rw [hcCall] at hpc2 hsp2; dsimp only [setSReg, BioRegs.set] at hpc2 hsp2
  rw [show (0x0e32#32 : BitVec 32) &&& ~~~1#32 = 0x0e32#32 from rfl] at hpc2
  rw [hgLen] at hRwG hAg2
  rcases c2 with ⟨c2pc, ⟨c2r1, c2r2, c2r3, c2r4, c2r5, c2r6, c2r7, c2r8, c2r9, c2r10, c2r11,
    c2r12, c2r13, c2r14, c2r15⟩, c2x26, c2x27, c2tr, c2pw⟩
  dsimp only at ht2 hp2 hpc2 hsp2
  rcases ht2 with rfl; rcases hp2 with rfl; rcases hpc2 with rfl; rcases hsp2 with rfl
  obtain ⟨heFi1, hld3⟩ := c0_sl_then 0x0e32 6 c0SgFInit1Ops c0SgFInit1_chk
    (heJ.trans hePop) hld2 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgFInit1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sg_stk 132 (by decide) (by decide), trivial,
          c0_sg_stk 64 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [c0SgFInit1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heFi1 hld3
  rw [show (0x0e32#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e3e#32 from rfl]
    at heFi1
  simp only [BitVec.zero_add,
    show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (-19 : Int64).toBitVec.setWidth 32 = 0xffffffed#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (68 : Int64).toBitVec.setWidth 32 = 68#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl] at heFi1 hld3
  let im3 := (im2.writeWord ((0x0f4c#32 + 132#32).extractLsb' 2 10) 0#32).writeWord
    ((0x0f4c#32 + 64#32).extractLsb' 2 10) 0xffffffed#32
  obtain ⟨im4, heLip, hld4, hRwLip, hAg4⟩ := c0_lip_loop_exec 6 (by decide) (by decide) im3
    (0x0f4c#32 + 68#32) hld3 (by decide) (by decide) (by decide)
  obtain ⟨heFi2, hld5⟩ := c0_sl_then 0x0e46 5 c0SgFInit2Ops c0SgFInit2_chk
    (heFi1.trans heLip) hld4 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgFInit2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sg_stk 92 (by decide) (by decide), c0_sg_stk 96 (by decide) (by decide),
          trivial, c0_sg_stk 16 (by decide) (by decide), trivial⟩)
  dsimp only [c0SgFInit2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heFi2 hld5
  rw [show (0x0e46#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e50#32 from rfl] at heFi2
  simp only [BitVec.zero_add,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0xffffffff#32 : BitVec 32).ushiftRight 1 = 0x7fffffff#32 from rfl,
    show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl] at heFi2 hld5
  let im5 := ((im4.writeWord ((0x0f4c#32 + 92#32).extractLsb' 2 10) 0x7fffffff#32).writeWord
    ((0x0f4c#32 + 96#32).extractLsb' 2 10) 0#32).writeWord
    ((0x0f4c#32 + 16#32).extractLsb' 2 10) 20#32
  have hX2_5 : readWords im5 (0x0f4c#32 + 32#32) 8 =
      List.zipWith (fun a b => a ^^^ ((b ^^^ a) &&& finalMask)) (readWords im 0x0f6c#32 8) x3W := by
    rw [← hRwX2, show (0x0f4c#32 + 32#32 : BitVec 32) = 0x0f6c#32 from rfl,
      readWords8_of_sp, readWords8_of_sp]
    have hEq1 : ∀ off : Nat, off ≤ 28 → off % 4 = 0 →
        im5.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
          im1.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
      intro off ho hm
      have hOf : (0x0f6c#32 + BitVec.ofNat 32 off : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 (32 + off) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl,
          show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega
      rw [hOf]; dsimp only [im5]
      rw [c0_sg_imem_write_ne _ 16 (32 +
        off) _ (by decide) (by omega) (by decide) (by omega) (by omega),
        c0_sg_imem_write_ne _ 96 (32 +
          off) _ (by decide) (by omega) (by decide) (by omega) (by omega),
        c0_sg_imem_write_ne _ 92 (32 +
          off) _ (by decide) (by omega) (by decide) (by omega) (by omega)]
      have hNat : (0x0f4c#32 + BitVec.ofNat 32 (32 + off)).toNat = 3916 + (32 + off) :=
        addr_add_toNat (a := 0x0f4c#32)
          (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
      have hIdx : ((0x0f4c#32 + BitVec.ofNat 32 (32 + off)).extractLsb' 2 10).toNat =
          (3916 + (32 + off)) / 4 := by rw [addr_wordIdx_toNat (by omega), hNat]
      have h68N : (0x0f4c#32 + 68#32 : BitVec 32).toNat = 3984 := rfl
      have h100N : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl
      rw [hAg4 _ (Or.inl (by rw [hIdx, h68N]; omega))]
      dsimp only [im3]
      rw [c0_sg_imem_write_ne _ 64 (32 +
        off) _ (by decide) (by omega) (by decide) (by omega) (by omega),
        c0_sg_imem_write_ne _ 132 (32 +
          off) _ (by decide) (by omega) (by decide) (by omega) (by omega),
        hAg2 _ (Or.inl (by rw [hIdx, h100N]; omega))]
    have hEq0 : im5.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) =
        im1.readWord ((0x0f6c#32 : BitVec 32).extractLsb' 2 10) := by
      simpa only [BitVec.add_zero] using hEq1 0 (by decide) (by decide)
    rw [hEq0, hEq1 4 (by decide) (by decide), hEq1 8 (by decide) (by decide),
      hEq1 12 (by decide) (by decide), hEq1 16 (by decide) (by decide),
      hEq1 20 (by decide) (by decide), hEq1 24 (by decide) (by decide),
      hEq1 28 (by decide) (by decide)]
  have hCyc5 : im5.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) =
      im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) := by
    dsimp only [im5]
    simp (disch := decide) only [c0_sg_imem_write_ne]
    rw [hAg4 _ (Or.inr (by decide))]
    dsimp only [im3]; simp (disch := decide) only [c0_sg_imem_write_ne]
    rw [hAg2 _ (Or.inr (by decide)),
      show (0x0f4c#32 + 172#32 : BitVec 32) = 0x0f6c#32 + 140#32 from rfl,
      hAg1 _ (Or.inr (by decide))]
  have hF5 : readWords im5 (0x0f4c#32 + 64#32) 9 =
      [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
       0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32, 0#32] := by
    have hL := hRwLip
    simp only [readWords, List.replicate, List.cons.injEq] at hL
    have h4_64 : im4.readWord ((0x0f4c#32 + 64#32).extractLsb' 2 10) = 0xffffffed#32 := by
      rw [hAg4 _ (Or.inl (by decide))]; exact WordMem.readWord_writeWord_same _ _ _
    simp only [readWords]
    rw [show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 96 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 92 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 88 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 84 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 80 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 76 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 72 from rfl,
      show (0x0f4c#32 + 64#32 + 4#32 : BitVec 32) =
          0x0f4c#32 + BitVec.ofNat 32 68 from rfl]
    dsimp only [im5]
    simp (disch := decide) only [c0_sg_imem_write_ne, WordMem.readWord_writeWord_same]
    rw [h4_64]
    have hEqs : (0x0f4c#32 + BitVec.ofNat 32 68 : BitVec 32) = 0x0f4c#32 + 68#32 ∧
        (0x0f4c#32 + BitVec.ofNat 32 72 : BitVec 32) = 0x0f4c#32 + 68#32 + 4#32 ∧
        (0x0f4c#32 + BitVec.ofNat 32 76 : BitVec 32) = 0x0f4c#32 + 68#32 + 4#32 + 4#32 ∧
        (0x0f4c#32 + BitVec.ofNat 32 80 : BitVec 32) = 0x0f4c#32 + 68#32 + 4#32 + 4#32 + 4#32 ∧
        (0x0f4c#32 + BitVec.ofNat 32 84 : BitVec 32) = 0x0f4c#32 + 68#32 + 4#32 + 4#32 + 4#32 +
          4#32 ∧
        (0x0f4c#32 + BitVec.ofNat 32 88 : BitVec 32) = 0x0f4c#32 + 68#32 + 4#32 + 4#32 + 4#32 +
          4#32 + 4#32 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hEqs.1, hEqs.2.1, hEqs.2.2.1, hEqs.2.2.2.1, hEqs.2.2.2.2.1, hEqs.2.2.2.2.2,
      hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1]
  have hG5 : readWords im5 (0x0f4c#32 + 100#32) 9 = gW ++ [0#32] := by
    have hG5_8 : readWords im5 (0x0f4c#32 + 100#32) 8 = gW := by
      rw [← hRwG, readWords8_of_sp, readWords8_of_sp]
      have hEqG : ∀ off : Nat, 100 ≤ off → off ≤ 128 → off % 4 = 0 →
          im5.readWord ((0x0f4c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
            im2.readWord ((0x0f4c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
        intro off hlo hhi hm
        dsimp only [im5]
        rw [c0_sg_imem_write_ne _ 16 off _ (by decide) (by omega) (by decide) hm (by omega),
          c0_sg_imem_write_ne _ 96 off _ (by decide) (by omega) (by decide) hm (by omega),
          c0_sg_imem_write_ne _ 92 off _ (by decide) (by omega) (by decide) hm (by omega)]
        have hNat : (0x0f4c#32 + BitVec.ofNat 32 off).toNat = 3916 + off :=
          addr_add_toNat (a := 0x0f4c#32)
            (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
        have hIdx : ((0x0f4c#32 + BitVec.ofNat 32 off).extractLsb' 2 10).toNat =
            (3916 + off) / 4 := by rw [addr_wordIdx_toNat (by omega), hNat]
        have h68N : (0x0f4c#32 + 68#32 : BitVec 32).toNat = 3984 := rfl
        rw [hAg4 _ (Or.inr (by rw [hIdx, h68N]; omega))]
        dsimp only [im3]
        rw [c0_sg_imem_write_ne _ 64 off _ (by decide) (by omega) (by decide) hm (by omega),
          c0_sg_imem_write_ne _ 132 off _ (by decide) (by omega) (by decide) hm (by omega)]
      simp only [
        show (0x0f4c#32 + 100#32 + 4#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 104 from rfl,
        show (0x0f4c#32 + 100#32 + 8#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 108 from rfl,
        show (0x0f4c#32 + 100#32 + 12#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 112 from rfl,
        show (0x0f4c#32 + 100#32 + 16#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 116 from rfl,
        show (0x0f4c#32 + 100#32 + 20#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 120 from rfl,
        show (0x0f4c#32 + 100#32 + 24#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 124 from rfl,
        show (0x0f4c#32 + 100#32 + 28#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 128 from rfl,
        hEqG 100 (by decide) (by decide) (by decide), hEqG 104 (by decide) (by decide) (by decide),
        hEqG 108 (by decide) (by decide) (by decide), hEqG 112 (by decide) (by decide) (by decide),
        hEqG 116 (by decide) (by decide) (by decide), hEqG 120 (by decide) (by decide) (by decide),
        hEqG 124 (by decide) (by decide) (by decide), hEqG 128 (by decide) (by decide) (by decide)]
    have hG5_9 : im5.readWord ((0x0f4c#32 + 132#32).extractLsb' 2 10) = 0#32 := by
      dsimp only [im5]; simp (disch := decide) only [c0_sg_imem_write_ne]
      rw [hAg4 _ (Or.inr (by decide))]; dsimp only [im3]
      rw [c0_sg_imem_write_ne _ 64 132 _ (by decide) (by decide) (by decide) (by decide) (by
        decide),
        WordMem.readWord_writeWord_same]
    have hSplit9 : readWords im5 (0x0f4c#32 + 100#32) 9 =
        readWords im5 (0x0f4c#32 + 100#32) 8 ++ [im5.readWord ((0x0f4c#32 +
          132#32).extractLsb' 2 10)] := by
      simp only [readWords, List.cons_append, List.nil_append]; rfl
    rw [hSplit9, hG5_8, hG5_9]
  refine ⟨_, im5, coreExec_castEvs heFi2 ?_, hld5, rfl, rfl, rfl, rfl, hX2_5, hCyc5,
    WordMem.readWord_writeWord_same _ _ _, by rw [hF5]; exact limbsSigned_p25519_9,
    by rw [hG5]; exact limbsSigned_append_zero gW⟩
  have hW0 : (readWords im 0x0f6c#32 8).getD 0 0#32 = w0 := by rw [readWords8_of_sp]; rfl
  simp only [c0FinalSwapSgInitEvs, hW0, c0LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

private theorem limbsSigned_mod_2_64 (im : Imem) (ptr : BitVec 32) {n : Nat} (hn : 2 ≤ n) :
    limbsSigned (readWords im ptr (n + 1)) % (2 ^ 64 : Int) =
      ((im.readWord (ptr.extractLsb' 2 10)).toNat +
        2 ^ 32 * (im.readWord ((ptr + 4#32).extractLsb' 2 10)).toNat : Int) % (2 ^ 64 : Int) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hRw : readWords im ptr (k + 2 + 1) =
      im.readWord (ptr.extractLsb' 2 10) :: im.readWord ((ptr + 4#32).extractLsb' 2 10) ::
        readWords im (ptr + 4#32 + 4#32) (k + 1) := rfl
  have hNe : readWords im (ptr + 4#32 + 4#32) (k + 1) ≠ [] := by
    simp only [readWords]; exact List.cons_ne_nil _ _
  rw [hRw, limbsSigned_cons_ne_nil _ (List.cons_ne_nil _ _), limbsSigned_cons_ne_nil _ hNe]
  have h1 : (im.readWord (ptr.extractLsb' 2 10)).toNat +
      2 ^ 32 * ((im.readWord ((ptr + 4#32).extractLsb' 2 10)).toNat +
        2 ^ 32 * limbsSigned (readWords im (ptr + 4#32 + 4#32) (k + 1))) =
      ((im.readWord (ptr.extractLsb' 2 10)).toNat +
        2 ^ 32 * (im.readWord ((ptr + 4#32).extractLsb' 2 10)).toNat : Int) +
      (2 ^ 64 : Int) * limbsSigned (readWords im (ptr + 4#32 + 4#32) (k + 1)) := by
    have h64 : (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 := rfl
    omega
  rw [h1, Int.add_mul_emod_self_left]

public theorem c0_sg_round_full_exec {im : Imem} {c : BioCoreState} {rem : Nat}
    {u v q r : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e50#32) (hsp : c.regs.X2 = 0x0f4c#32)
    (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ 19)
    (hIterMem : im.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 (rem + 1))
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hqr : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30)
    (hfFit : -(2 ^ (32 * min (rem / 2 + 2) 8 + 31) : Int) ≤
        (u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (min (rem / 2 + 2) 8 + 1)) +
          v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (min (rem / 2 + 2) 8 + 1))).fdiv
          (2 ^ 30) ∧
      (u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (min (rem / 2 + 2) 8 + 1)) +
        v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (min (rem / 2 + 2) 8 + 1))).fdiv
        (2 ^ 30) < (2 ^ (32 * min (rem / 2 + 2) 8 + 31) : Int))
    (hgFit : -(2 ^ (32 * min (rem / 2 + 2) 8 + 31) : Int) ≤
        (q.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (min (rem / 2 + 2) 8 + 1)) +
          r.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (min (rem / 2 + 2) 8 + 1))).fdiv
          (2 ^ 30) ∧
      (q.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (min (rem / 2 + 2) 8 + 1)) +
        r.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (min (rem / 2 + 2) 8 + 1))).fdiv
        (2 ^ 30) < (2 ^ (32 * min (rem / 2 + 2) 8 + 31) : Int)) :
    let n := min (rem / 2 + 2) 8
    let F := limbsSigned (readWords im (0x0f4c#32 + 64#32) (n + 1))
    let G := limbsSigned (readWords im (0x0f4c#32 + 100#32) (n + 1))
    ∃ f0' g0' c' im',
      (f0'.toNat : Int) = ((u.toInt * F + v.toInt * G) / 2 ^ 30) % (2 ^ 32 : Int) ∧
      (g0'.toNat : Int) = ((q.toInt * F + r.toInt * G) / 2 ^ 30) % (2 ^ 32 : Int) ∧
      CoreExec c0Img 0 (c0SgRoundFullEvs rem u v q r f0' g0') c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0e50#32 ∧ c'.regs.X2 = 0x0f4c#32 ∧
      readWords im' (0x0f4c#32 + 32#32) 8 = readWords im (0x0f4c#32 + 32#32) 8 ∧
      im'.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) =
        im.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 rem ∧
      limbsSigned (readWords im' (0x0f4c#32 + 64#32) (n + 1)) =
        (u.toInt * F + v.toInt * G).fdiv (2 ^ 30) ∧
      limbsSigned (readWords im' (0x0f4c#32 + 100#32) (n + 1)) =
        (q.toInt * F + r.toInt * G).fdiv (2 ^ 30) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let n := min (rem / 2 + 2) 8
  have hnLo : 2 ≤ n := by dsimp only [n]; omega
  have hnHi : n ≤ 8 := by dsimp only [n]; omega
  obtain ⟨heH, hld1⟩ := c0_coreExec_of_sl_eq 0x0e50 5 c0SgHeadOps c0SgHead_chk
    (c := ⟨0x0e50#32, ⟨ra, 0x0f4c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [u, v]) hload rfl rfl rfl
    (by dsimp only [c0SgHeadOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get, List.tail]
        exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, c0_sg_loc 16 (by decide) (by decide),
          trivial, c0_sg_stk 16 (by decide) (by decide), trivial⟩)
  dsimp only [c0SgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH hld1
  rw [show (0x0e50#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e5a#32 from rfl] at heH
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, hIterMem,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (Nat.succ_pos rem) (by omega), Nat.succ_sub_one] at heH hld1
  have heBr := c0_branch_then 0x0e5a 0 .x5 .x0 100 4 0x0ebe#32 0x0e5e#32
    c0SgLastBr_chk (by decide) (by decide) heH hld1 rfl rfl rfl
  have hRemNe0 : (BitVec.ofNat 32 rem == 0#32) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  simp only [branchTaken, getSReg, BioRegs.get, hRemNe0, Bool.false_eq_true, ↓reduceIte] at heBr
  obtain ⟨heQr, hld2⟩ := c0_sl_then 0x0e5e 6 c0SgPopQrOps c0SgPopQr_chk heBr hld1 rfl rfl rfl
    (inVals := [q, r])
    (by dsimp only [c0SgPopQrOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get, List.tail]
        exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, c0_sg_stk 0 (by decide) (by decide),
          c0_sg_stk 4 (by decide) (by decide), c0_sg_stk 8 (by decide) (by decide),
          c0_sg_stk 12 (by decide) (by decide), trivial⟩)
  dsimp only [c0SgPopQrOps, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heQr hld2
  rw [show (0x0e5e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0e6a#32 from rfl] at heQr
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl] at heQr hld2
  let im2 := ((((im.writeWord ((0x0f4c#32 +
    16#32).extractLsb' 2 10) (BitVec.ofNat 32 rem)).writeWord
    ((0x0f4c#32 + 0#32).extractLsb' 2 10) u).writeWord
    ((0x0f4c#32 + 4#32).extractLsb' 2 10) v).writeWord
    ((0x0f4c#32 + 8#32).extractLsb' 2 10) q).writeWord
    ((0x0f4c#32 + 12#32).extractLsb' 2 10) r
  obtain ⟨heL0A1, _⟩ := c0_sl_then 0x0e6a 2 c0SgL0A1Ops c0SgL0A1_chk heQr hld2 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0SgL0A1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heL0A1
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl,
    show (0x0e6a#32 : BitVec 32) + 2#32 + 2#32 = 0x0e6e#32 from rfl] at heL0A1
  obtain ⟨cCall1, hcCall1, heJ1⟩ := c0_jal_call 0x0e6e .x1 (-954) 2 0x0e70#32 0x0ab4#32
    c0SgL0Jal1_chk (by decide) (by decide) heL0A1 hld2 rfl rfl rfl
  obtain ⟨cL1, heL1, htL1, hpL1, hpcL1, _, hspL1, _, _, _, _, _, _, h11L1, h12L1, _, _, hF0Spec⟩ :=
    c0_sg_limb0_spec (c := cCall1) (im := im2) (fPtr := 0x0f4c#32 + 64#32) (gPtr := 0x0f4c#32 +
      100#32)
      (u := u) (v := v) hld2 (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl) (by rw [hcCall1])
      (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl)
      (by decide) (by decide) (by decide) (by decide) huv
  rw [hcCall1] at hpcL1 hspL1; dsimp only [setSReg, BioRegs.set] at hpcL1 hspL1
  rw [show (0x0e70#32 : BitVec 32) &&& ~~~1#32 = 0x0e70#32 from rfl] at hpcL1
  let f0' := cL1.regs.X13
  rcases cL1 with ⟨l1pc, ⟨l1r1, l1r2, l1r3, l1r4, l1r5, l1r6, l1r7, l1r8, l1r9, l1r10, l1r11,
    l1r12, l1r13, l1r14, l1r15⟩, l1x26, l1x27, l1tr, l1pw⟩
  dsimp only [f0'] at htL1 hpL1 hpcL1 hspL1 h11L1 h12L1 hF0Spec ⊢
  rcases htL1 with rfl; rcases hpL1 with rfl; rcases hpcL1 with rfl; rcases hspL1 with rfl
  rcases h11L1 with rfl; rcases h12L1 with rfl
  obtain ⟨heL0A2, _⟩ := c0_sl_then 0x0e70 3 c0SgL0A2Ops c0SgL0A2_chk (heJ1.trans heL1)
    hld2 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgL0A2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sg_loc 8 (by decide) (by decide), c0_sg_loc 12 (by decide) (by decide),
          trivial⟩)
  dsimp only [c0SgL0A2Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heL0A2
  rw [show (0x0e70#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0e76#32 from rfl] at heL0A2
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl] at heL0A2
  have hQ2 : im2.readWord ((0x0f4c#32 + 8#32).extractLsb' 2 10) = q := by
    dsimp only [im2]
    rw [c0_sg_imem_write_ne _ 12 8 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  have hR2 : im2.readWord ((0x0f4c#32 + 12#32).extractLsb' 2 10) = r :=
    WordMem.readWord_writeWord_same _ _ _
  rw [hQ2, hR2] at heL0A2
  obtain ⟨cCall2, hcCall2, heJ2⟩ := c0_jal_call 0x0e76 .x1 (-962) 2 0x0e78#32 0x0ab4#32
    c0SgL0Jal2_chk (by decide) (by decide) heL0A2 hld2 rfl rfl rfl
  obtain ⟨cL2, heL2, htL2, hpL2, hpcL2, _, hspL2, _, _, _, _, _, _, _, _, _, _, hG0Spec⟩ :=
    c0_sg_limb0_spec (c := cCall2) (im := im2) (fPtr := 0x0f4c#32 + 64#32) (gPtr := 0x0f4c#32 +
      100#32)
      (u := q) (v := r) hld2 (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by rw [hcCall2])
      (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl)
      (by decide) (by decide) (by decide) (by decide) hqr
  rw [hcCall2] at hpcL2 hspL2; dsimp only [setSReg, BioRegs.set] at hpcL2 hspL2
  rw [show (0x0e78#32 : BitVec 32) &&& ~~~1#32 = 0x0e78#32 from rfl] at hpcL2
  let g0' := cL2.regs.X13
  rcases cL2 with ⟨l2pc, ⟨l2r1, l2r2, l2r3, l2r4, l2r5, l2r6, l2r7, l2r8, l2r9, l2r10, l2r11,
    l2r12, l2r13, l2r14, l2r15⟩, l2x26, l2x27, l2tr, l2pw⟩
  dsimp only [g0'] at htL2 hpL2 hpcL2 hspL2 hG0Spec ⊢
  rcases htL2 with rfl; rcases hpL2 with rfl; rcases hpcL2 with rfl; rcases hspL2 with rfl
  obtain ⟨heNC, _⟩ := c0_sl_then 0x0e78 5 c0SgNCalcOps c0SgNCalc_chk (heJ2.trans heL2)
    hld2 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgNCalcOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sg_loc 16 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [c0SgNCalcOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heNC
  rw [show (0x0e78#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 = 0x0e84#32 from rfl] at heNC
  have h16_2 : im2.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 rem := by
    dsimp only [im2]
    simp (disch := decide) only [c0_sg_imem_write_ne, WordMem.readWord_writeWord_same]
  have hShr2 : (BitVec.ofNat 32 rem).ushiftRight 1 + 2#32 = BitVec.ofNat 32 (rem / 2 + 2) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((BitVec.ofNat 32 rem).ushiftRight 1).toNat = rem / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : rem <
        2 ^ 32)]
    simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat, show (2#32 : BitVec 32).toNat = 2 from rfl]
  simp only [BitVec.zero_add, show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, h16_2, hShr2] at heNC
  have heNBr := c0_branch_then 0x0e84 2 .x6 .x14 6 4 0x0e8a#32 0x0e88#32
    c0SgNBr_chk (by decide) (by decide) heNC hld2 rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get] at heNBr
  have hNState : ∃ evClamp,
      evClamp = (if rem / 2 + 2 < 8 then c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e8a]
        else c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a]) ∧
      CoreExec c0Img 0
        ([(0x0e50#32, .pop 0 u), (0x0e52#32, .pop 0 v)] ++ c0LocEvs [0x0e54, 0x0e56, 0x0e58,
          0x0e5a] ++
         [(0x0e5e#32, .pop 0 q), (0x0e60#32, .pop 0 r)] ++
         c0LocEvs [0x0e62, 0x0e64, 0x0e66, 0x0e68, 0x0e6a, 0x0e6c, 0x0e6e] ++ c0SgLimb0Evs ++
         [(0x0e70#32, .push 1 l1r13)] ++ c0LocEvs [0x0e72, 0x0e74, 0x0e76] ++ c0SgLimb0Evs ++
         [(0x0e78#32, .push 1 l2r13)] ++ evClamp ++
         c0LocEvs [0x0e8c, 0x0e8e, 0x0e90, 0x0e92, 0x0e94])
        ⟨0x0e50#32, ⟨ra, 0x0f4c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ im
        ⟨0x0e96#32, ⟨l2r1, 0x0f4c#32, l2r3, l2r4, l2r5, BitVec.ofNat 32 n, l2r7, u, v,
          0x0f4c#32 + 136#32, 0x0f4c#32 + 64#32, 0x0f4c#32 + 100#32, BitVec.ofNat 32 rem, 8#32,
            l2r15⟩,
          l2x26, l2x27, false, none⟩
        (im2.writeWord ((0x0f4c#32 + 20#32).extractLsb' 2 10) (BitVec.ofNat 32 n)) ∧
      c0Img.Loaded (im2.writeWord ((0x0f4c#32 + 20#32).extractLsb' 2 10) (BitVec.ofNat 32 n)) := by
    have hU2 : im2.readWord ((0x0f4c#32 + 0#32).extractLsb' 2 10) = u := by
      dsimp only [im2]
      simp (disch := decide) only [c0_sg_imem_write_ne, WordMem.readWord_writeWord_same]
    have hV2 : im2.readWord ((0x0f4c#32 + 4#32).extractLsb' 2 10) = v := by
      dsimp only [im2]
      simp (disch := decide) only [c0_sg_imem_write_ne, WordMem.readWord_writeWord_same]
    have hSlt : (BitVec.ofNat 32 (rem / 2 + 2)).slt 8#32 = decide (rem / 2 + 2 < 8) := by
      simp only [BitVec.slt]
      have h1 : (BitVec.ofNat 32 (rem / 2 + 2)).toInt = (rem / 2 + 2 : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
      have h2 : (8#32 : BitVec 32).toInt = 8 := rfl
      rw [h1, h2]; by_cases h : rem / 2 + 2 < 8 <;> simp [h] <;> omega
    rw [hSlt] at heNBr
    by_cases hLt8 : rem / 2 + 2 < 8
    · have hnEq : n = rem / 2 + 2 := by dsimp only [n]; omega
      simp only [hLt8, decide_true, ↓reduceIte] at heNBr ⊢
      obtain ⟨heFg1, hld3⟩ := c0_sl_then 0x0e8a 6 c0SgFg1ArgOps c0SgFg1Arg_chk heNBr hld2
        rfl rfl rfl (inVals := [])
        (by dsimp only [c0SgFg1ArgOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
            exact ⟨c0_sg_stk 20 (by decide) (by decide), c0_sg_loc 0 (by decide) (by decide),
              c0_sg_loc 4 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
      dsimp only [c0SgFg1ArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
        BioRegs.set, BioRegs.get] at heFg1 hld3
      rw [show (0x0e8a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x0e96#32 from rfl] at heFg1
      simp only [show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
        show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl] at heFg1 hld3
      rw [c0_sg_imem_write_ne _ 20 0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        c0_sg_imem_write_ne _ 20 4 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hU2, hV2, ← hnEq] at heFg1; rw [← hnEq] at hld3
      refine ⟨_, rfl, coreExec_castEvs heFg1 ?_, hld3⟩
      simp only [c0LocEvs, List.map, List.cons_append, List.nil_append, List.append_assoc]
    · have hnEq : n = 8 := by dsimp only [n]; omega
      simp only [hLt8, decide_false, Bool.false_eq_true, ↓reduceIte] at heNBr ⊢
      obtain ⟨heCl, _⟩ := c0_sl_then 0x0e88 1 c0SgNClampOps c0SgNClamp_chk heNBr hld2
        rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
      dsimp only [c0SgNClampOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
        BioRegs.set, BioRegs.get] at heCl
      simp only [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (0x0e88#32 : BitVec 32) + 2#32 = 0x0e8a#32 from rfl] at heCl
      obtain ⟨heFg1, hld3⟩ := c0_sl_then 0x0e8a 6 c0SgFg1ArgOps c0SgFg1Arg_chk heCl hld2
        rfl rfl rfl (inVals := [])
        (by dsimp only [c0SgFg1ArgOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
            exact ⟨c0_sg_stk 20 (by decide) (by decide), c0_sg_loc 0 (by decide) (by decide),
              c0_sg_loc 4 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
      dsimp only [c0SgFg1ArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
        BioRegs.set, BioRegs.get] at heFg1 hld3
      rw [show (0x0e8a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x0e96#32 from rfl] at heFg1
      simp only [show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
        show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl] at heFg1 hld3
      rw [c0_sg_imem_write_ne _ 20 0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        c0_sg_imem_write_ne _ 20 4 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hU2, hV2] at heFg1
      rw [hnEq]
      refine ⟨_, rfl, coreExec_castEvs heFg1 ?_, hld3⟩
      simp only [c0LocEvs, List.map, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨evClamp, hEvClamp, heMid, hld3⟩ := hNState
  let im3 := im2.writeWord ((0x0f4c#32 + 20#32).extractLsb' 2 10) (BitVec.ofNat 32 n)
  have hAg3 : imemAgreeOutside im im3 (3916 / 4) (3916 / 4 + 6) := by
    intro idx hout; dsimp only [im3, im2]
    have hne : ∀ o : Nat, o ≤ 20 → o % 4 = 0 →
        (0x0f4c#32 + BitVec.ofNat 32 o).extractLsb' 2 10 ≠ idx := by
      intro o ho hm heq; have h := congrArg BitVec.toNat heq
      have ha : (0x0f4c#32 + BitVec.ofNat 32 o).toNat = 3916 + o :=
        addr_add_toNat (a := 0x0f4c#32)
          (by simp only [show (0x0f4c#32 : BitVec 32).toNat = 3916 from rfl]; omega)
      rw [addr_wordIdx_toNat (by omega), ha] at h; omega
    rw [WordMem.readWord_writeWord_ne _ (hne 20 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 12 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 8 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 4 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 0 (by decide) (by decide)),
      WordMem.readWord_writeWord_ne _ (hne 16 (by decide) (by decide))]
  have hFg3 : readWords im3 (0x0f4c#32 + 64#32) (n + 1) = readWords im (0x0f4c#32 + 64#32) (n + 1) ∧
      readWords im3 (0x0f4c#32 + 100#32) (n + 1) = readWords im (0x0f4c#32 + 100#32) (n + 1) :=
    ⟨readWords_eq_of_agreeOutside hAg3
        (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega)
        (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hAg3
        (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega)
        (by decide) (Or.inr (by decide))⟩
  obtain ⟨cCall3, hcCall3, heJ3⟩ := c0_jal_call 0x0e96 .x1 (-938) 2 0x0e98#32 0x0aec#32
    c0SgFg1Jal_chk (by decide) (by decide) heMid hld3 rfl rfl rfl
  obtain ⟨cFg1, im4, heU1, hld4, ht4, hp4, hpc4, _, hsp4, _, _, _, _, hAg4, _, hFNew⟩ :=
    c0_sg_update_fg_n_spec (c := cCall3) (im := im3) (dst := 0x0f4c#32 + 136#32)
      (fPtr := 0x0f4c#32 + 64#32) (gPtr := 0x0f4c#32 + 100#32) (u := u) (v := v) (n := n)
      (by omega) hnHi hld3 (by rw [hcCall3]; rfl) (by rw [hcCall3]; rfl) (by rw [hcCall3])
      (by rw [hcCall3]; rfl) (by rw [hcCall3]; rfl) (by rw [hcCall3]; rfl)
      (by rw [hcCall3]; rfl) (by rw [hcCall3]; rfl) (by rw [hcCall3]; rfl)
      (by decide)
      (by have : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega) (by decide)
      (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega) (by decide)
      (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega) (by decide)
      (Or.inr (Or.inr (by have h1 : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl
                          have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega)))
      (Or.inr (Or.inr (by have h1 : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl
                          have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega)))
      huv (by rw [hFg3.1, hFg3.2]; exact hfFit)
  rw [hcCall3] at hpc4 hsp4; dsimp only [setSReg, BioRegs.set] at hpc4 hsp4
  rw [show (0x0e98#32 : BitVec 32) &&& ~~~1#32 = 0x0e98#32 from rfl] at hpc4
  rw [hFg3.1, hFg3.2] at hFNew
  rcases cFg1 with ⟨f1pc, ⟨f1r1, f1r2, f1r3, f1r4, f1r5, f1r6, f1r7, f1r8, f1r9, f1r10, f1r11,
    f1r12, f1r13, f1r14, f1r15⟩, f1x26, f1x27, f1tr, f1pw⟩
  dsimp only at ht4 hp4 hpc4 hsp4
  rcases ht4 with rfl; rcases hp4 with rfl; rcases hpc4 with rfl; rcases hsp4 with rfl
  obtain ⟨heFg2A, _⟩ := c0_sl_then 0x0e98 6 c0SgFg2ArgOps c0SgFg2Arg_chk (heJ3.trans heU1)
    hld4 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgFg2ArgOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sg_loc 20 (by decide) (by decide), c0_sg_loc 8 (by decide) (by decide),
          c0_sg_loc 12 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [c0SgFg2ArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heFg2A
  rw [show (0x0e98#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0ea4#32 from rfl] at heFg2A
  have h4Low : im4.readWord ((0x0f4c#32 + 20#32).extractLsb' 2 10) = BitVec.ofNat 32 n ∧
      im4.readWord ((0x0f4c#32 + 8#32).extractLsb' 2 10) = q ∧
      im4.readWord ((0x0f4c#32 + 12#32).extractLsb' 2 10) = r := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hAg4 _ (Or.inl (by decide))]; exact WordMem.readWord_writeWord_same _ _ _
    · rw [hAg4 _ (Or.inl (by decide))]; dsimp only [im3]
      rw [c0_sg_imem_write_ne _ 20 8 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hQ2]
    · rw [hAg4 _ (Or.inl (by decide))]; dsimp only [im3]
      rw [c0_sg_imem_write_ne _ 20 12 _ (by decide) (by decide) (by decide) (by decide) (by
        decide), hR2]
  simp only [BitVec.zero_add,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    h4Low.1, h4Low.2.1, h4Low.2.2] at heFg2A
  have hFg4 : readWords im4 (0x0f4c#32 + 64#32) (n + 1) = readWords im (0x0f4c#32 + 64#32) (n + 1) ∧
      readWords im4 (0x0f4c#32 + 100#32) (n + 1) = readWords im (0x0f4c#32 + 100#32) (n + 1) := by
    refine ⟨?_, ?_⟩
    · rw [← hFg3.1]; exact readWords_eq_of_agreeOutside hAg4
        (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega) (by decide)
        (Or.inl (by have h1 : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl
                    have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega))
    · rw [← hFg3.2]; exact readWords_eq_of_agreeOutside hAg4
        (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega) (by decide)
        (Or.inl (by have h1 : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl
                    have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega))
  obtain ⟨cCall4, hcCall4, heJ4⟩ := c0_jal_call 0x0ea4 .x1 (-952) 2 0x0ea6#32 0x0aec#32
    c0SgFg2Jal_chk (by decide) (by decide) heFg2A hld4 rfl rfl rfl
  obtain ⟨cFg2, im5, heU2, hld5, ht5, hp5, hpc5, _, hsp5, _, _, _, _, hAg5, _, hGNew⟩ :=
    c0_sg_update_fg_n_spec (c := cCall4) (im := im4) (dst := 0x0f4c#32 + 100#32)
      (fPtr := 0x0f4c#32 + 64#32) (gPtr := 0x0f4c#32 + 100#32) (u := q) (v := r) (n := n)
      (by omega) hnHi hld4 (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl) (by rw [hcCall4])
      (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl)
      (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl)
      (by decide)
      (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega) (by decide)
      (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega) (by decide)
      (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega) (by decide)
      (Or.inr (Or.inr (by have h1 : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl
                          have h2 : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega)))
      (Or.inl rfl) hqr (by rw [hFg4.1, hFg4.2]; exact hgFit)
  rw [hcCall4] at hpc5 hsp5; dsimp only [setSReg, BioRegs.set] at hpc5 hsp5
  rw [show (0x0ea6#32 : BitVec 32) &&& ~~~1#32 = 0x0ea6#32 from rfl] at hpc5
  rw [hFg4.1, hFg4.2] at hGNew
  rcases cFg2 with ⟨f2pc, ⟨f2r1, f2r2, f2r3, f2r4, f2r5, f2r6, f2r7, f2r8, f2r9, f2r10, f2r11,
    f2r12, f2r13, f2r14, f2r15⟩, f2x26, f2x27, f2tr, f2pw⟩
  dsimp only at ht5 hp5 hpc5 hsp5
  rcases ht5 with rfl; rcases hp5 with rfl; rcases hpc5 with rfl; rcases hsp5 with rfl
  obtain ⟨heCpyH, _⟩ := c0_sl_then 0x0ea6 4 c0SgCpyHeadOps c0SgCpyHead_chk (heJ4.trans heU2)
    hld5 rfl rfl rfl (inVals := [])
    (by dsimp only [c0SgCpyHeadOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sg_loc 20 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [c0SgCpyHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heCpyH
  have h20_5 : im5.readWord ((0x0f4c#32 + 20#32).extractLsb' 2 10) = BitVec.ofNat 32 n := by
    rw [hAg5 _ (Or.inl (by decide))]; exact h4Low.1
  have hN1 : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [show (0x0ea6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0eae#32 from rfl] at heCpyH
  simp only [show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl, h20_5, hN1] at heCpyH
  obtain ⟨im6, x14_6, heCpy, hld6, hRwCpy, hAg6⟩ := c0_sg_cpy_loop_exec (n + 1) (by omega)
    (by omega) im5 (0x0f4c#32 + 136#32) (0x0f4c#32 + 64#32) f2r14 hld5 (by decide)
    (by have : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega)
    (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega) (by decide) (by decide)
    (Or.inl (by have h1 : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl
                have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega))
  obtain ⟨_, hcJB, heJB⟩ := c0_jal_call 0x0ebc .x0 (-108) 2 0x0ebe#32 0x0e50#32
    c0SgBackJal_chk (by decide) (by decide) (heCpyH.trans heCpy) hld6 rfl rfl rfl
  rw [hcJB] at heJB; dsimp only [setSReg, BioRegs.set] at heJB
  have hFNew5 : readWords im5 (0x0f4c#32 + 136#32) (n + 1) =
      readWords im4 (0x0f4c#32 + 136#32) (n + 1) :=
    readWords_eq_of_agreeOutside hAg5
      (by have : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega) (by decide)
      (Or.inr (by have h1 : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl
                  have h2 : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega))
  have hG6 : readWords im6 (0x0f4c#32 + 100#32) (n + 1) =
      readWords im5 (0x0f4c#32 + 100#32) (n + 1) :=
    readWords_eq_of_agreeOutside hAg6
      (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega) (by decide)
      (Or.inr (by have h1 : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl
                  have h2 : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega))
  have hX2_6 : readWords im6 (0x0f4c#32 + 32#32) 8 = readWords im (0x0f4c#32 + 32#32) 8 := by
    rw [readWords_eq_of_agreeOutside hAg6 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hAg5 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hAg4 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hAg3 (by decide) (by decide) (Or.inr (by decide))]
  have hf2 : im2.readWord ((0x0f4c#32 + 64#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 64#32).extractLsb' 2 10) ∧
      im2.readWord ((0x0f4c#32 + 64#32 + 4#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 64#32 + 4#32).extractLsb' 2 10) ∧
      im2.readWord ((0x0f4c#32 + 100#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 100#32).extractLsb' 2 10) ∧
      im2.readWord ((0x0f4c#32 + 100#32 + 4#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 100#32 + 4#32).extractLsb' 2 10) := by
    dsimp only [im2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [c0_sg_imem_write_ne,
        show (0x0f4c#32 + 64#32 + 4#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 68 from rfl,
        show (0x0f4c#32 + 100#32 + 4#32 : BitVec 32) = 0x0f4c#32 + BitVec.ofNat 32 104 from rfl]
  have hF0m : (l1r13.toNat : Int) =
      ((u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (n + 1)) +
        v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (n +
          1))) / 2 ^ 30) % (2 ^ 32 : Int) :=
    hF0Spec _ _ (by rw [hf2.1, hf2.2.1]; exact limbsSigned_mod_2_64 im _ hnLo)
      (by rw [hf2.2.2.1, hf2.2.2.2]; exact limbsSigned_mod_2_64 im _ hnLo)
  have hG0m : (l2r13.toNat : Int) =
      ((q.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) (n + 1)) +
        r.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) (n +
          1))) / 2 ^ 30) % (2 ^ 32 : Int) :=
    hG0Spec _ _ (by rw [hf2.1, hf2.2.1]; exact limbsSigned_mod_2_64 im _ hnLo)
      (by rw [hf2.2.2.1, hf2.2.2.2]; exact limbsSigned_mod_2_64 im _ hnLo)
  have hCyc6 : im6.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) := by
    have h172 : ((0x0f4c#32 + 172#32).extractLsb' 2 10).toNat = 1022 := rfl
    rw [hAg6 _ (Or.inr (by have : (0x0f4c#32 + 64#32 : BitVec 32).toNat = 3980 := rfl; omega)),
      hAg5 _ (Or.inr (by have : (0x0f4c#32 + 100#32 : BitVec 32).toNat = 4016 := rfl; omega)),
      hAg4 _ (Or.inr (by have : (0x0f4c#32 + 136#32 : BitVec 32).toNat = 4052 := rfl; omega))]
    dsimp only [im3, im2]; simp (disch := decide) only [c0_sg_imem_write_ne]
  have hIt6 : im6.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = BitVec.ofNat 32 rem := by
    rw [hAg6 _ (Or.inl (by decide)), hAg5 _ (Or.inl (by decide)), hAg4 _ (Or.inl (by decide))]
    dsimp only [im3]
    rw [c0_sg_imem_write_ne _ 20 16 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h16_2]
  refine ⟨l1r13, l2r13, _, im6, hF0m, hG0m, coreExec_castEvs heJB ?_, hld6, rfl, rfl, rfl, rfl,
    hX2_6, hCyc6, hIt6, by rw [hRwCpy, hFNew5, hFNew], by rw [hG6, hGNew]⟩
  rw [hEvClamp]
  simp only [c0SgRoundFullEvs, c0LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

public theorem c0_sg_round_last_exec {im : Imem} {c : BioCoreState} {u v : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e50#32) (hsp : c.regs.X2 = 0x0f4c#32)
    (hIterMem : im.readWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) = 1#32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hfFit : -(2 ^ (32 * 2 + 31) : Int) ≤
        (u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) 3) +
          v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) 3)).fdiv (2 ^ 30) ∧
      (u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) 3) +
        v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) 3)).fdiv (2 ^ 30) <
        (2 ^ (32 * 2 + 31) : Int)) :
    let F := limbsSigned (readWords im (0x0f4c#32 + 64#32) 3)
    let G := limbsSigned (readWords im (0x0f4c#32 + 100#32) 3)
    ∃ fSign c' im',
      (fSign.toInt < 0 ↔ (u.toInt * F + v.toInt * G).fdiv (2 ^ 30) < 0) ∧
      CoreExec c0Img 0 (c0SgRoundLastEvs u v fSign) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0ecc#32 ∧ c'.regs.X2 = 0x0f6c#32 ∧
      readWords im' 0x0f6c#32 8 = readWords im (0x0f4c#32 + 32#32) 8 ∧
      im'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
        im.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, hld1⟩ := c0_coreExec_of_sl_eq 0x0e50 5 c0SgHeadOps c0SgHead_chk
    (c := ⟨0x0e50#32, ⟨ra, 0x0f4c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [u, v]) hload rfl rfl rfl
    (by dsimp only [c0SgHeadOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get, List.tail]
        exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, c0_sg_loc 16 (by decide) (by decide),
          trivial, c0_sg_stk 16 (by decide) (by decide), trivial⟩)
  dsimp only [c0SgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH hld1
  rw [show (0x0e50#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e5a#32 from rfl] at heH
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, hIterMem,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl] at heH hld1
  have heBr := c0_branch_then 0x0e5a 0 .x5 .x0 100 4 0x0ebe#32 0x0e5e#32
    c0SgLastBr_chk (by decide) (by decide) heH hld1 rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, beq_self_eq_true, ↓reduceIte] at heBr
  let im1 := im.writeWord ((0x0f4c#32 + 16#32).extractLsb' 2 10) 0#32
  have hAg1 : imemAgreeOutside im im1 (3916 / 4 + 4) (3916 / 4 + 5) := by
    intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
    intro h; have := congrArg BitVec.toNat h
    have ha : (0x0f4c#32 + 16#32 : BitVec 32).toNat = 3932 := rfl
    rw [addr_wordIdx_toNat (by omega), ha] at this; omega
  obtain ⟨heArg, _⟩ := c0_sl_then 0x0ebe 4 c0SgLastArgOps c0SgLastArg_chk heBr hld1 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0SgLastArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heArg
  simp only [BitVec.zero_add,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (100 : Int64).toBitVec.setWidth 32 = 100#32 from rfl,
    show (0x0ebe#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ec6#32 from rfl] at heArg
  obtain ⟨cCall, hcCall, heJ⟩ := c0_jal_call 0x0ec6 .x1 (-986) 2 0x0ec8#32 0x0aec#32
    c0SgLastJal_chk (by decide) (by decide) heArg hld1 rfl rfl rfl
  have hFg1 : readWords im1 (0x0f4c#32 + 64#32) 3 = readWords im (0x0f4c#32 + 64#32) 3 ∧
      readWords im1 (0x0f4c#32 + 100#32) 3 = readWords im (0x0f4c#32 + 100#32) 3 :=
    ⟨readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inr (by decide)),
     readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inr (by decide))⟩
  obtain ⟨cFg, im2, heU, hld2, ht2, hp2, hpc2, _, hsp2, _, _, _, _, hAg2, hX15, hFNew⟩ :=
    c0_sg_update_fg_n_spec (c := cCall) (im := im1) (dst := 0x0f4c#32 + 136#32)
      (fPtr := 0x0f4c#32 + 64#32) (gPtr := 0x0f4c#32 + 100#32) (u := u) (v := v) (n := 2)
      (by decide) (by decide) hld1 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) (Or.inr (Or.inr (by decide))) huv
      (by rw [hFg1.1, hFg1.2]; exact hfFit)
  rw [hcCall] at hpc2 hsp2; dsimp only [setSReg, BioRegs.set] at hpc2 hsp2
  rw [show (0x0ec8#32 : BitVec 32) &&& ~~~1#32 = 0x0ec8#32 from rfl] at hpc2
  rw [hFg1.1, hFg1.2] at hFNew
  rcases cFg with ⟨fpc, ⟨fr1, fr2, fr3, fr4, fr5, fr6, fr7, fr8, fr9, fr10, fr11, fr12, fr13,
    fr14, fr15⟩, fx26, fx27, ftr, fpw⟩
  dsimp only at ht2 hp2 hpc2 hsp2 hX15
  rcases ht2 with rfl; rcases hp2 with rfl; rcases hpc2 with rfl; rcases hsp2 with rfl
  obtain ⟨hePost, _⟩ := c0_sl_then 0x0ec8 2 c0SgLastPostOps c0SgLastPost_chk (heJ.trans heU)
    hld2 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0SgLastPostOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePost
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0x0f4c#32 : BitVec 32) + 32#32 = 0x0f6c#32 from rfl,
    show (0x0ec8#32 : BitVec 32) + 2#32 + 2#32 = 0x0ecc#32 from rfl] at hePost
  have hSign : fr15.toInt < 0 ↔
      (u.toInt * limbsSigned (readWords im (0x0f4c#32 + 64#32) 3) +
        v.toInt * limbsSigned (readWords im (0x0f4c#32 + 100#32) 3)).fdiv (2 ^ 30) < 0 := by
    rw [← hFNew]
    refine limbsSigned_top_neg_iff (ws := readWords im2 (0x0f4c#32 + 136#32) 3)
      (by simp only [readWords]; exact List.cons_ne_nil _ _) ?_
    simp only [readWords]
    rw [hX15]; rfl
  have hX2 : readWords im2 0x0f6c#32 8 = readWords im (0x0f4c#32 + 32#32) 8 := by
    rw [show (0x0f6c#32 : BitVec 32) = 0x0f4c#32 + 32#32 from rfl,
      readWords_eq_of_agreeOutside hAg2 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inr (by decide))]
  have hCyc : im2.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
      im.readWord ((0x0f4c#32 + 172#32).extractLsb' 2 10) := by
    rw [show (0x0f6c#32 + 140#32 : BitVec 32) = 0x0f4c#32 + 172#32 from rfl,
      hAg2 _ (Or.inr (by decide)), hAg1 _ (Or.inr (by decide))]
  refine ⟨fr15, _, im2, hSign, coreExec_castEvs hePost ?_, hld2, rfl, rfl, rfl, rfl, hX2, hCyc⟩
  simp only [c0SgRoundLastEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]

public theorem c0_stageB_finish_exec {im : Imem} {c : BioCoreState}
    {zInv : List (BitVec 32)} {ack : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0ecc#32) (hsp : c.regs.X2 = 0x0f6c#32) (hzLen : zInv.length = 8) :
    ∃ outW c' im',
      outW.length = 8 ∧
      limbs32Val outW % p25519 = (limbs32Val (readWords im 0x0f6c#32 8) *
        limbs32Val zInv) % p25519 ∧
      CoreExec c0Img 0 (c0StageBFinishEvs zInv outW ack) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0eec#32 ∧ c'.regs.X2 = 0x0f6c#32 ∧
      im'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨hePArg, _⟩ := c0_coreExec_of_sl_eq 0x0ecc 2 c0FinPopArgOps c0FinPopArg_chk
    (c := ⟨0x0ecc#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0FinPopArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePArg
  simp only [BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0ecc#32 : BitVec 32) + 2#32 + 2#32 = 0x0ed0#32 from rfl] at hePArg
  obtain ⟨cCall1, hcCall1, heJ1⟩ := c0_jal_call 0x0ed0 .x1 44 2 0x0ed2#32 0x0efc#32
    c0FinPopJal_chk (by decide) (by decide) hePArg hload rfl rfl rfl
  have hzNe : zInv ≠ [] := by intro h; rw [h] at hzLen; cases hzLen
  obtain ⟨cPop, im1, hePop, hld1, ht1, hp1, hpc1, _, hsp1, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hZInv1, hAg1⟩ := c0_pop_f0_spec zInv hzNe (c := cCall1) (im := im) (dst := 0x0f6c#32 + 32#32)
    hload (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl) (by rw [hcCall1])
    (by rw [hcCall1]; rfl) (by rw [hcCall1, hzLen]; rfl)
    (by decide) (by rw [hzLen]; decide) (by decide)
  rw [hcCall1] at hpc1 hsp1; dsimp only [setSReg, BioRegs.set] at hpc1 hsp1
  rw [show (0x0ed2#32 : BitVec 32) &&& ~~~1#32 = 0x0ed2#32 from rfl] at hpc1
  rw [hzLen] at hZInv1 hAg1
  rcases cPop with ⟨p1pc, ⟨p1r1, p1r2, p1r3, p1r4, p1r5, p1r6, p1r7, p1r8, p1r9, p1r10, p1r11,
    p1r12, p1r13, p1r14, p1r15⟩, p1x26, p1x27, p1tr, p1pw⟩
  dsimp only at ht1 hp1 hpc1 hsp1
  rcases ht1 with rfl; rcases hp1 with rfl; rcases hpc1 with rfl; rcases hsp1 with rfl
  obtain ⟨heMArg, _⟩ := c0_sl_then 0x0ed2 3 c0FinMulArgOps c0FinMulArg_chk (heJ1.trans hePop)
    hld1 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0FinMulArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMArg
  simp only [BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0x0ed2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0ed8#32 from rfl] at heMArg
  obtain ⟨cCall2, hcCall2, heJ2⟩ := c0_jal_call 0x0ed8 .x1 (-3536) 4 0x0edc#32 0x0108#32
    c0FinMulJal_chk (by decide) (by decide) heMArg hld1 rfl rfl rfl
  obtain ⟨cMul, im2, heMul, hld2, ht2, hp2, hpc2, _, hsp2, _, _, hAg2, hMulVal⟩ :=
    c0_fe_mul_spec (c := cCall2) (im := im1) (sp := 0x0f6c#32) (out := 0x0f6c#32)
      (aPtr := 0x0f6c#32) (bPtr := 0x0f6c#32 + 32#32) hld1 (by rw [hcCall2]; rfl)
      (by rw [hcCall2]; rfl) (by rw [hcCall2]) (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl)
      (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  rw [hcCall2] at hpc2; dsimp only [setSReg, BioRegs.set] at hpc2
  rw [show (0x0edc#32 : BitVec 32) &&& ~~~1#32 = 0x0edc#32 from rfl] at hpc2
  rcases cMul with ⟨m2pc, ⟨m2r1, m2r2, m2r3, m2r4, m2r5, m2r6, m2r7, m2r8, m2r9, m2r10, m2r11,
    m2r12, m2r13, m2r14, m2r15⟩, m2x26, m2x27, m2tr, m2pw⟩
  dsimp only at ht2 hp2 hpc2 hsp2
  rcases ht2 with rfl; rcases hp2 with rfl; rcases hpc2 with rfl; rcases hsp2 with rfl
  obtain ⟨heOHead, _⟩ := c0_sl_then 0x0edc 2 c0FinOutHeadOps c0FinOutHead_chk
    (heJ2.trans heMul) hld2 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0FinOutHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heOHead
  simp only [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0edc#32 : BitVec 32) + 2#32 + 2#32 = 0x0ee0#32 from rfl] at heOHead
  obtain ⟨x14', heOut⟩ := c0_out_loop_exec 8 (by decide) (by decide) 0x0f6c#32 m2r14 hld2
    (by decide) (by decide)
  obtain ⟨heAck, _⟩ := c0_sl_then 0x0eea 1 c0FinAckOps c0FinAck_chk (heOHead.trans heOut)
    hld2 rfl rfl rfl (inVals := [ack])
    (by dsimp only [c0FinAckOps, SLBlockPre3, MiniPre3, execMini3]; exact ⟨List.cons_ne_nil _ _,
      trivial⟩)
  dsimp only [c0FinAckOps, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set, BioRegs.get,
    List.headD, List.tail] at heAck
  rw [show (0x0eea#32 : BitVec 32) + 2#32 = 0x0eec#32 from rfl] at heAck
  have hX2_1 : readWords im1 0x0f6c#32 8 = readWords im 0x0f6c#32 8 :=
    readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inl (by decide))
  rw [hX2_1, hZInv1] at hMulVal
  have hCyc2 : im2.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) =
      im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) := by
    rw [hAg2 _ (Or.inr (by decide)) (Or.inr (by decide)), hAg1 _ (Or.inr (by decide))]
  refine ⟨readWords im2 0x0f6c#32 8, _, im2, readWords_length _ _ _, hMulVal,
    coreExec_castEvs heAck ?_, hld2, rfl, rfl, rfl, rfl, hCyc2⟩
  simp only [c0StageBFinishEvs, c0LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

public theorem c0_stageC_exec {im : Imem} {c : BioCoreState} {clk0 clk1 : BitVec 30}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0eec#32) (hsp : c.regs.X2 = 0x0f6c#32)
    (hCyc : im.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0) :
    ∃ c', CoreExec c0Img 0 (c0StageCEvs clk0 clk1) c im c' im ∧ c'.trapped = true := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heC, _⟩ := c0_coreExec_of_sl_eq 0x0eec 6 c0StageCOps c0StageC_chk
    (c := ⟨0x0eec#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [0#2 ++ clk1]) hload rfl rfl rfl
    (by dsimp only [c0StageCOps, SLBlockPre3, MiniPre3, execMini3, getSReg, setSReg,
          BioRegs.get, BioRegs.set, List.tail]
        exact ⟨List.cons_ne_nil _ _, ⟨by decide, by decide⟩, trivial, trivial, trivial, trivial,
          trivial⟩)
  dsimp only [c0StageCOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heC
  rw [show (0x0eec#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0ef8#32 from rfl] at heC
  simp only [show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl, hCyc,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    show (0#2 ++ clk1).extractLsb' 0 30 = clk1 from by grind] at heC
  have heHalt := coreExec_halt_at c0Img 0 0x0ef8 c0Halt_chk hload
    (c := ⟨0x0ef8#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
      (((0#2 ++ clk1) - (0#2 ++ clk0)) <<< 2).ushiftRight 2, 0#2 ++ clk0, x15⟩,
      x26, x27, false, none⟩) rfl rfl rfl
  refine ⟨_, coreExec_castEvs (heC.trans heHalt) ?_, rfl⟩
  simp only [c0StageCEvs, List.cons_append, List.nil_append]
  rfl

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
