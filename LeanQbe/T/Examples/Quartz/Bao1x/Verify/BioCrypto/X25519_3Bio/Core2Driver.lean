/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core2Ladder
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

private theorem c2_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c2Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c2Img 2 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 2 ops c im inVals
    CoreExec c2Img 2 evs c im c' im' ∧ c2Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c2Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c2Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c2Img 2 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h; exact h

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

private theorem setSReg_x6 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x6 v = { c with regs := { c.regs with X6 := v } } := rfl

private theorem setSReg_x13 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x13 v = { c with regs := { c.regs with X13 := v } } := rfl

private theorem setSReg_x14 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x14 v = { c with regs := { c.regs with X14 := v } } := rfl

private theorem c2_sp_addr_loc (off : Nat) (ho : off ≤ 132) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f78#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f78#32 + BitVec.ofNat 32 off).toNat = 0x0f78 + off :=
    addr_add_toNat (a := 0x0f78#32)
      (by simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]; omega)
  exact ⟨by omega, by omega⟩

private theorem c2_sp_addr_stk (off : Nat) (ho : off ≤ 132) (hm : off % 4 = 0) :
    c2Img.isStackAddr (0x0f78#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f78#32 + BitVec.ofNat 32 off).toNat = 0x0f78 + off :=
    addr_add_toNat (a := 0x0f78#32)
      (by simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]; omega)
  exact ⟨by dsimp only [c2Img]; omega, by omega, by omega⟩

private theorem c2_sp_loc (off : Nat) (ho : off ≤ 132) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f78#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c2_sp_addr_loc off ho hm

private theorem c2_sp_stk (off : Nat) (ho : off ≤ 132) (hm : off % 4 = 0) :
    c2Img.isStackAddr (0x0f78#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c2_sp_addr_stk off ho hm

private theorem c2_sl_then (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c2Img.decodeSLBlock pc n = some ops)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {inVals : List (BitVec 32)}
    (he0 : CoreExec c2Img 2 evs0 c0 im0 c1 im1)
    (hload : c2Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 c2Img 2 ops c1 im1 inVals) :
    let res := evalSLBlock3 2 ops c1 im1 inVals
    CoreExec c2Img 2 (evs0 ++ res.2.2.2) c0 im0 res.1 res.2.1 ∧
      c2Img.Loaded res.2.1 ∧ res.1.trapped = false ∧ res.1.pendingWb = none := by
  obtain ⟨he1, hld1, ht1, hp1⟩ :=
    c2_coreExec_of_sl_eq pc n ops hdec (c := c1) (im := im1) (inVals := inVals)
      hload hnt hnp hpc hpre
  exact ⟨he0.trans he1, hld1, ht1, hp1⟩

private theorem c2_jal_call (pc : Nat) (rd : Kraken.RISCV.Reg) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32) (hchk : c2Img.checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c2Img 2 evs0 c0 im0 c1 im1)
    (hload : c2Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    ∃ c2, c2 = { setSReg c1 rd link with pc := tgt } ∧
      CoreExec c2Img 2 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0 c2 im1 :=
  ⟨_, rfl,
    he0.trans (coreExec_jal_tgt c2Img 2 pc rd ofs sz link tgt hchk hlink htgt hload hnt hnp hpc)⟩

private theorem c2_branch_then (pc funct3 : Nat) (rs1 rs2 : Kraken.RISCV.Reg) (imm : Int64)
    (sz : Nat) (tgt fall : BitVec 32)
    (hchk : c2Img.checkBranchAt pc funct3 rs1 rs2 imm sz = true)
    (htgt : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c2Img 2 evs0 c0 im0 c1 im1)
    (hload : c2Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    CoreExec c2Img 2 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0
      { c1 with pc := if branchTaken funct3 (getSReg c1 rs1) (getSReg c1 rs2) then tgt else
        fall } im1 :=
  he0.trans (coreExec_branch_tgt c2Img 2 pc funct3 rs1 rs2 imm sz tgt fall hchk htgt hfall hload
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
    (h1 : off1 ≤ 132) (h2 : off2 ≤ 132) (hm1 : off1 % 4 = 0) (hm2 : off2 % 4 = 0)
    (hne : off1 ≠ off2) :
    (im.writeWord ((0x0f78#32 + BitVec.ofNat 32 off1).extractLsb' 2 10) v).readWord
      ((0x0f78#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) =
      im.readWord ((0x0f78#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  have ha : (0x0f78#32 + BitVec.ofNat 32 off1).toNat = 3960 + off1 :=
    addr_add_toNat (a := 0x0f78#32)
      (by simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]; omega)
  have hb : (0x0f78#32 + BitVec.ofNat 32 off2).toNat = 3960 + off2 :=
    addr_add_toNat (a := 0x0f78#32)
      (by simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]; omega)
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), ha, hb] at h; omega

private theorem readWords_write_outside_sp (im : Imem) (base : BitVec 32) (off : Nat) (v : BitVec
    32)
    (hBase : base = 0x0f78#32 ∨ base = 0x0f78#32 + 32#32 ∨ base = 0x0f78#32 + 64#32 ∨
      base = 0x0f78#32 + 96#32)
    (ho : off ≤ 132) (hm : off % 4 = 0)
    (hOut : 3960 + off < base.toNat ∨ base.toNat + 32 ≤ 3960 + off) :
    readWords (im.writeWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10) v) base 8 =
      readWords im base 8 := by
  have hbHi : base.toNat + 32 ≤ 0x1000 := by rcases hBase with rfl | rfl | rfl | rfl <;> decide
  have hbAl : base.toNat % 4 = 0 := by rcases hBase with rfl | rfl | rfl | rfl <;> decide
  apply readWords_eq_of_agreeOutside (lo := (3960 + off) / 4) (hi := (3960 + off) / 4 + 1)
  · intro idx hOutIdx
    apply WordMem.readWord_writeWord_ne; intro heq
    have h := congrArg BitVec.toNat heq
    have ha : (0x0f78#32 + BitVec.ofNat 32 off).toNat = 3960 + off :=
      addr_add_toNat (a := 0x0f78#32)
        (by simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]; omega)
    rw [addr_wordIdx_toNat (by omega), ha] at h; omega
  · exact hbHi
  · exact hbAl
  · omega

/-! ## 6. Final Swap, Freeze, SafeGCD `d/e`, CT `cneg`, Output & Park (`0x0d0c` → `0x0e24`) -/

private noncomputable def c2FswHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0d0c, .fifoPop .x12 2, 2), (0x0d0e, .bin .add .x3 .x0 .x2, 2),
   (0x0d10, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2FswZ3BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0d12, .lw .x13 .x3 0, 4), (0x0d16, .fifoPush 3 .x13, 2),
   (0x0d18, .imm .addi .x3 .x3 4, 2), (0x0d1a, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2A0SpOps (pc0 : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c2PushG0Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d28, .lw .x14 .x2 0, 2), (0x0d2a, .fifoPush 1 .x14, 2)]

private noncomputable def c2ZeroHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0d2c, .bin .add .x3 .x0 .x2, 2), (0x0d2e, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2ZeroBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0d30, .sw .x0 .x3 0, 4), (0x0d34, .imm .addi .x3 .x3 4, 2),
   (0x0d36, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2InvInit1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d3c, .imm .lui .x13 .x0 479266, 4), (0x0d40, .imm .addi .x13 .x13 153, 4),
   (0x0d44, .sw .x13 .x2 32, 2), (0x0d46, .imm .lui .x13 .x0 329677, 4),
   (0x0d4a, .imm .addi .x13 .x13 (-239), 4), (0x0d4e, .imm .slli .x13 .x13 1, 2)]

private noncomputable def c2InvInit2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d50, .imm .ori .x13 .x13 1, 4), (0x0d54, .sw .x13 .x2 36, 2),
   (0x0d56, .imm .lui .x13 .x0 119090, 4), (0x0d5a, .imm .addi .x13 .x13 1429, 4),
   (0x0d5e, .sw .x13 .x2 40, 2)]

private noncomputable def c2InvInit3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d60, .imm .lui .x13 .x0 691305, 4), (0x0d64, .imm .addi .x13 .x13 (-193), 4),
   (0x0d68, .sw .x13 .x2 44, 2), (0x0d6a, .imm .lui .x13 .x0 23237, 4),
   (0x0d6e, .imm .addi .x13 .x13 578, 4), (0x0d72, .sw .x13 .x2 48, 2)]

private noncomputable def c2InvInit4Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d74, .imm .lui .x13 .x0 444105, 4), (0x0d78, .imm .addi .x13 .x13 (-1736), 4),
   (0x0d7c, .sw .x13 .x2 52, 2), (0x0d7e, .imm .lui .x13 .x0 268144, 4),
   (0x0d82, .imm .addi .x13 .x13 1557, 4), (0x0d86, .sw .x13 .x2 56, 2)]

private noncomputable def c2InvInit5Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d88, .imm .lui .x13 .x0 161361, 4), (0x0d8c, .imm .addi .x13 .x13 (-1870), 4),
   (0x0d90, .sw .x13 .x2 60, 2), (0x0d92, .imm .addi .x13 .x0 10, 2),
   (0x0d94, .sw .x13 .x2 128, 2), (0x0d96, .nop, 2)]

private noncomputable def c2SgArg1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d98, .fifoPop .x8 2, 2), (0x0d9a, .fifoPop .x9 2, 2), (0x0d9c, .imm .addi .x10 .x2 64, 2),
   (0x0d9e, .bin .add .x11 .x0 .x2, 2), (0x0da0, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c2SgArg2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0da4, .fifoPop .x8 2, 2), (0x0da6, .fifoPop .x9 2, 2), (0x0da8, .imm .addi .x10 .x2 96, 2),
   (0x0daa, .bin .add .x11 .x0 .x2, 2), (0x0dac, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c2SgArg3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0db0, .fifoPop .x8 2, 2), (0x0db2, .fifoPop .x9 2, 2), (0x0db4, .bin .add .x10 .x0 .x2, 2),
   (0x0db6, .imm .addi .x11 .x2 64, 2), (0x0db8, .imm .addi .x12 .x2 96, 2)]

private noncomputable def c2SgDecOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0dbc, .lw .x6 .x2 128, 2), (0x0dbe, .imm .addi .x6 .x6 (-1), 2),
   (0x0dc0, .sw .x6 .x2 128, 2)]

private noncomputable def c2SgArg4Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0dc6, .fifoPop .x8 2, 2), (0x0dc8, .fifoPop .x9 2, 2), (0x0dca, .imm .addi .x10 .x2 32, 2),
   (0x0dcc, .imm .addi .x11 .x2 64, 2), (0x0dce, .imm .addi .x12 .x2 96, 2)]

private noncomputable def c2CnegHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0dd8, .fifoPop .x8 2, 2), (0x0dda, .imm .srai .x8 .x8 31, 2),
   (0x0ddc, .imm .addi .x5 .x0 18, 2), (0x0dde, .bin .add .x10 .x0 .x2, 2),
   (0x0de0, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2CnegBody1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0de2, .lw .x14 .x10 0, 2), (0x0de4, .imm .xori .x13 .x14 (-1), 4),
   (0x0de8, .bin .sltu .x7 .x13 .x5, 4), (0x0dec, .bin .sub .x13 .x13 .x5, 4),
   (0x0df0, .bin .add .x5 .x0 .x7, 2)]

private noncomputable def c2CnegBody2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0df2, .bin .xor .x13 .x13 .x14, 2), (0x0df4, .bin .and .x13 .x13 .x8, 2),
   (0x0df6, .bin .xor .x14 .x14 .x13, 2), (0x0df8, .sw .x14 .x10 0, 2),
   (0x0dfa, .imm .addi .x10 .x10 4, 2), (0x0dfc, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2CnegTopOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e02, .imm .slli .x14 .x14 1, 2), (0x0e04, .imm .srli .x14 .x14 1, 2),
   (0x0e06, .sw .x14 .x2 28, 2)]

private noncomputable def c2OutHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e10, .bin .add .x3 .x0 .x2, 2), (0x0e12, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2OutBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e14, .lw .x14 .x3 0, 4), (0x0e18, .fifoPush 2 .x14, 2),
   (0x0e1a, .imm .addi .x3 .x3 4, 2), (0x0e1c, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2AckOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e22, .fifoPushZero 0, 2)]

private theorem c2FswHead_chk : c2Img.decodeSLBlock 0x0d0c 3 = some c2FswHeadOps := rfl
private theorem c2FswZ3Body_chk : c2Img.decodeSLBlock 0x0d12 4 = some c2FswZ3BodyOps := rfl
private theorem c2FswZ3Br_chk : c2Img.checkBranchAt 0x0d1c 1 .x6 .x0 (-10) 4 = true := rfl
private theorem c2Pop1Jal_chk : c2Img.checkJalAt 0x0d20 .x1 262 2 = true := rfl
private theorem c2A0Sp1_chk : c2Img.decodeSLBlock 0x0d22 1 = some (c2A0SpOps 0x0d22) := rfl
private theorem c2Frz1Jal_chk : c2Img.checkJalAt 0x0d24 .x1 298 2 = true := rfl
private theorem c2Push1Jal_chk : c2Img.checkJalAt 0x0d26 .x1 276 2 = true := rfl
private theorem c2PushG0_chk : c2Img.decodeSLBlock 0x0d28 2 = some c2PushG0Ops := rfl
private theorem c2ZeroHead_chk : c2Img.decodeSLBlock 0x0d2c 2 = some c2ZeroHeadOps := rfl
private theorem c2ZeroBody_chk : c2Img.decodeSLBlock 0x0d30 3 = some c2ZeroBodyOps := rfl
private theorem c2ZeroBr_chk : c2Img.checkBranchAt 0x0d38 1 .x6 .x0 (-8) 4 = true := rfl
private theorem c2Inv1_chk : c2Img.decodeSLBlock 0x0d3c 6 = some c2InvInit1Ops := rfl
private theorem c2Inv2_chk : c2Img.decodeSLBlock 0x0d50 5 = some c2InvInit2Ops := rfl
private theorem c2Inv3_chk : c2Img.decodeSLBlock 0x0d60 6 = some c2InvInit3Ops := rfl
private theorem c2Inv4_chk : c2Img.decodeSLBlock 0x0d74 6 = some c2InvInit4Ops := rfl
private theorem c2Inv5_chk : c2Img.decodeSLBlock 0x0d88 6 = some c2InvInit5Ops := rfl
private theorem c2SgArg1_chk : c2Img.decodeSLBlock 0x0d98 5 = some c2SgArg1Ops := rfl
private theorem c2SgJal1_chk : c2Img.checkJalAt 0x0da2 .x1 (-990) 2 = true := rfl
private theorem c2SgArg2_chk : c2Img.decodeSLBlock 0x0da4 5 = some c2SgArg2Ops := rfl
private theorem c2SgJal2_chk : c2Img.checkJalAt 0x0dae .x1 (-1002) 2 = true := rfl
private theorem c2SgArg3_chk : c2Img.decodeSLBlock 0x0db0 5 = some c2SgArg3Ops := rfl
private theorem c2SgJal3_chk : c2Img.checkJalAt 0x0dba .x1 (-1014) 2 = true := rfl
private theorem c2SgDec_chk : c2Img.decodeSLBlock 0x0dbc 3 = some c2SgDecOps := rfl
private theorem c2SgDoneBr_chk : c2Img.checkBranchAt 0x0dc2 0 .x6 .x0 18 4 = true := rfl
private theorem c2SgArg4_chk : c2Img.decodeSLBlock 0x0dc6 5 = some c2SgArg4Ops := rfl
private theorem c2SgJal4_chk : c2Img.checkJalAt 0x0dd0 .x1 (-1036) 2 = true := rfl
private theorem c2SgBackJal_chk : c2Img.checkJalAt 0x0dd2 .x0 (-58) 2 = true := rfl
private theorem c2A0Sp2_chk : c2Img.decodeSLBlock 0x0dd4 1 = some (c2A0SpOps 0x0dd4) := rfl
private theorem c2Frz2Jal_chk : c2Img.checkJalAt 0x0dd6 .x1 120 2 = true := rfl
private theorem c2CnegHead_chk : c2Img.decodeSLBlock 0x0dd8 5 = some c2CnegHeadOps := rfl
private theorem c2CnegB1_chk : c2Img.decodeSLBlock 0x0de2 5 = some c2CnegBody1Ops := rfl
private theorem c2CnegB2_chk : c2Img.decodeSLBlock 0x0df2 6 = some c2CnegBody2Ops := rfl
private theorem c2CnegBr_chk : c2Img.checkBranchAt 0x0dfe 1 .x6 .x0 (-28) 4 = true := rfl
private theorem c2CnegTop_chk : c2Img.decodeSLBlock 0x0e02 3 = some c2CnegTopOps := rfl
private theorem c2Push2Jal_chk : c2Img.checkJalAt 0x0e08 .x1 50 2 = true := rfl
private theorem c2Pop2Jal_chk : c2Img.checkJalAt 0x0e0a .x1 28 2 = true := rfl
private theorem c2A0Sp3_chk : c2Img.decodeSLBlock 0x0e0c 1 = some (c2A0SpOps 0x0e0c) := rfl
private theorem c2Frz3Jal_chk : c2Img.checkJalAt 0x0e0e .x1 64 2 = true := rfl
private theorem c2OutHead_chk : c2Img.decodeSLBlock 0x0e10 2 = some c2OutHeadOps := rfl
private theorem c2OutBody_chk : c2Img.decodeSLBlock 0x0e14 4 = some c2OutBodyOps := rfl
private theorem c2OutBr_chk : c2Img.checkBranchAt 0x0e1e 1 .x6 .x0 (-10) 4 = true := rfl
private theorem c2Ack_chk : c2Img.decodeSLBlock 0x0e22 1 = some c2AckOps := rfl
private theorem c2ParkJal_chk : c2Img.checkJalAt 0x0e24 .x0 0 2 = true := rfl

private theorem c2_push_loop_exec {im : Imem}
    (pc0 : Nat) (fifo : Fin 4) (brPc : Nat) (brImm : Int64) (rDst : Kraken.RISCV.Reg)
    (hBody : c2Img.decodeSLBlock pc0 4 = some
      [(pc0, .lw rDst .x3 0, 4), (pc0 + 4, .fifoPush fifo rDst, 2),
       (pc0 + 6, .imm .addi .x3 .x3 4, 2), (pc0 + 8, .imm .addi .x6 .x6 (-1), 2)])
    (hBr : c2Img.checkBranchAt brPc 1 .x6 .x0 brImm 4 = true)
    (hBrEq : brPc = pc0 + 10)
    (hTgt : (BitVec.ofNat 32 brPc + brImm.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 pc0)
    (hFall : BitVec.ofNat 32 brPc + 4#32 = BitVec.ofNat 32 (brPc + 4))
    (_hPcLt : brPc + 4 < 2 ^ 32)
    (hR : rDst = .x13 ∨ rDst = .x14) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (c : BioCoreState) (ptr : BitVec 32),
        c2Img.Loaded im → c.trapped = false → c.pendingWb = none →
        c.pc = BitVec.ofNat 32 pc0 → c.regs.X3 = ptr → c.regs.X6 = BitVec.ofNat 32 k →
        ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ c',
          CoreExec c2Img 2
            ((readWords im ptr k).flatMap fun w =>
              [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 4), .push fifo w),
               (BitVec.ofNat 32 (pc0 + 6), .local), (BitVec.ofNat 32 (pc0 + 8), .local),
               (BitVec.ofNat 32 brPc, .local)]) c im c' im ∧
          c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = BitVec.ofNat 32 (brPc + 4) ∧ c'.regs.X2 = c.regs.X2 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe c ptr hload hnt hnp hpc hx3 hx6 hHi hAl
    rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, ctr, cpw⟩
    dsimp only at hnt hnp hpc hx3 hx6 ⊢
    rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hx3.symm with rfl
    rcases hx6 with rfl
    have hPcBr : BitVec.ofNat 32 pc0 + 4#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 brPc := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    let cInit : BioCoreState := ⟨BitVec.ofNat 32 pc0, ⟨ra, csp, ptr, x4, x5,
      BitVec.ofNat 32 (k + 1), x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩
    obtain ⟨heB, _, htB, hpB⟩ := c2_coreExec_of_sl_eq pc0 4 _ hBody
      (c := cInit) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [cInit, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, trivial⟩)
    let cEnd : BioCoreState :=
      { setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr + 4#32))
        .x6 (BitVec.ofNat 32 k) with pc := BitVec.ofNat 32 brPc }
    have heB' : CoreExec c2Img 2
        [(BitVec.ofNat 32 pc0, .local),
         (BitVec.ofNat 32 (pc0 + 4), .push fifo (im.readWord (ptr.extractLsb' 2 10))),
         (BitVec.ofNat 32 (pc0 + 6), .local), (BitVec.ofNat 32 (pc0 + 8),
           .local)] cInit im cEnd im := by
      rcases hR with rfl | rfl <;>
        (dsimp only [cInit, cEnd, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
          BioRegs.set, BioRegs.get] at heB ⊢
         rw [hPcBr, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
           show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
           show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
           bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at heB
         exact heB)
    have heBr := heB'.trans (coreExec_branch_tgt c2Img 2 brPc 1 .x6 .x0 brImm 4
      (BitVec.ofNat 32 pc0) (BitVec.ofNat 32 (brPc + 4)) hBr hTgt hFall hload
      (by dsimp only [cEnd]; rcases hR with rfl | rfl <;> rfl)
      (by dsimp only [cEnd]; rcases hR with rfl | rfl <;> rfl) rfl)
    dsimp only [cEnd] at heBr
    have hX6 : (setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr
      + 4#32))
        .x6 (BitVec.ofNat 32 k)).regs.X6 = BitVec.ofNat 32 k := by rcases hR with rfl | rfl <;> rfl
    have hX3 : (setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr
      + 4#32))
        .x6 (BitVec.ofNat 32 k)).regs.X3 = ptr + 4#32 := by rcases hR with rfl | rfl <;> rfl
    have hX2 : (setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr
      + 4#32))
        .x6 (BitVec.ofNat 32 k)).regs.X2 = csp := by rcases hR with rfl | rfl <;> rfl
    have hTr : (setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr
      + 4#32))
        .x6 (BitVec.ofNat 32 k)).trapped = false := by rcases hR with rfl | rfl <;> rfl
    have hPw : (setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr
      + 4#32))
        .x6 (BitVec.ofNat 32 k)).pendingWb = none := by rcases hR with rfl | rfl <;> rfl
    simp only [branchTaken, getSReg, BioRegs.get, hX6] at heBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr
      refine ⟨_, coreExec_castEvs heBr ?_, hTr, hPw, rfl, hX2⟩
      simp only [readWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at heBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨c', heR, ht', hp', hpc', hx2'⟩ := ih (Nat.succ_pos k') (by omega)
        { setSReg (setSReg (setSReg cInit rDst (im.readWord (ptr.extractLsb' 2 10))) .x3 (ptr +
          4#32))
            .x6 (BitVec.ofNat 32 (k' + 1)) with pc := BitVec.ofNat 32 pc0 }
        (ptr + 4#32) hload hTr hPw rfl hX3 hX6 (by omega) (by omega)
      refine ⟨c', coreExec_castEvs (heBr.trans heR) ?_, ht', hp', hpc', hx2'.trans hX2⟩
      simp only [readWords, List.flatMap_cons, List.cons_append, List.nil_append]

private theorem c2_push_flatMap_eq_fin (ws : List (BitVec 32)) :
    (ws.flatMap fun w => [(0x0d12#32, .local), (0x0d16#32, .push 3 w), (0x0d18#32, .local),
      (0x0d1a#32, .local), (0x0d1c#32, .local)]) = c2PushZ3FinLoopEvs ws := by
  induction ws with | nil => rfl | cons w rest ih => simp [c2PushZ3FinLoopEvs, ih]

private theorem c2_push_flatMap_eq_out (ws : List (BitVec 32)) :
    (ws.flatMap fun w => [(0x0e14#32, .local), (0x0e18#32, .push 2 w), (0x0e1a#32, .local),
      (0x0e1c#32, .local), (0x0e1e#32, .local)]) = c2OutPushLoopEvs ws := by
  induction ws with | nil => rfl | cons w rest ih => simp [c2OutPushLoopEvs, ih]

public theorem c2_final_swap_freeze_exec {im : Imem} {c : BioCoreState}
    {finalMask : BitVec 32} {z2Fin : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d0c#32) (hsp : c.regs.X2 = 0x0f78#32) (hz2Len : z2Fin.length = 8) :
    let z3W := readWords im 0x0f78#32 8
    ∃ gW c' im',
      gW.length = 8 ∧
      limbs32Val gW = limbs32Val z2Fin % p25519 ∧
      CoreExec c2Img 2 (c2FinalSwapFreezeEvs finalMask z3W z2Fin gW) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0d2c#32 ∧ c'.regs.X2 = 0x0f78#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, _, htH, hpH⟩ := c2_coreExec_of_sl_eq 0x0d0c 3 c2FswHeadOps c2FswHead_chk
    (c := ⟨0x0d0c#32, ⟨ra, 0x0f78#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [finalMask]) hload rfl rfl rfl
    (by dsimp only [c2FswHeadOps, SLBlockPre3, MiniPre3]; exact ⟨List.cons_ne_nil _ _, trivial,
      trivial, trivial⟩)
  dsimp only [c2FswHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH htH hpH
  rw [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0d0c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0d12#32 from rfl] at heH
  obtain ⟨c1, heL, ht1, hp1, hpc1, hsp1⟩ := c2_push_loop_exec 0x0d12 3 0x0d1c (-10) .x13
    c2FswZ3Body_chk c2FswZ3Br_chk rfl (by decide) (by decide) (by decide) (Or.inl rfl)
    8 (by decide) (by decide)
    ⟨0x0d12#32, ⟨ra, 0x0f78#32, 0x0f78#32, x4, x5, 8#32, x7, x8, x9, x10, x11, finalMask,
      x13, x14, x15⟩, x26, x27, false, none⟩
    0x0f78#32 hload rfl rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨cCall1, hcCall1, heJ1⟩ := c2_jal_call 0x0d20 .x1 262 2 0x0d22#32 0x0e26#32
    c2Pop1Jal_chk (by decide) (by decide) (heH.trans heL) hload ht1 hp1 hpc1
  obtain ⟨c2, im2, hePop, hld2, ht2, hp2, hpc2, _, hsp2, _, _, hRw2, _⟩ :=
    c2_pop_x18_spec (c := cCall1) (sp := 0x0f78#32) (ws := z2Fin) hload (by rw [hcCall1]; exact ht1)
      (by rw [hcCall1]; exact hp1) (by rw [hcCall1]) (by rw [hcCall1]; exact hsp1) hz2Len
      (by decide) (by decide) (by decide)
  rw [hcCall1] at hpc2; dsimp only [setSReg, BioRegs.set] at hpc2
  rw [show (0x0d22#32 : BitVec 32) &&& ~~~1#32 = 0x0d22#32 from rfl] at hpc2
  obtain ⟨heA0, _, htA0, hpA0⟩ := c2_sl_then 0x0d22 1 (c2A0SpOps 0x0d22) c2A0Sp1_chk
    (heJ1.trans hePop) hld2 ht2 hp2 hpc2 (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2A0SpOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heA0 htA0 hpA0
  rw [hpc2, hsp2, BitVec.zero_add, show (0x0d22#32 : BitVec 32) + 2#32 = 0x0d24#32 from rfl] at heA0
  obtain ⟨cCall2, hcCall2, heJ2⟩ := c2_jal_call 0x0d24 .x1 298 2 0x0d26#32 0x0e4e#32
    c2Frz1Jal_chk (by decide) (by decide) heA0 hld2 htA0 hpA0 rfl
  obtain ⟨c3, im3, heFrz, hld3, ht3, hp3, hpc3, _, hsp3, _, _, _, hFrzVal⟩ :=
    c2_fe_freeze_spec (c := cCall2) (sp := 0x0f78#32) (a0 := 0x0f78#32)
      hld2 (by rw [hcCall2]; exact htA0) (by rw [hcCall2]; exact hpA0)
      (by rw [hcCall2]) (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [hcCall2] at hpc3; dsimp only [setSReg, BioRegs.set] at hpc3
  rw [show (0x0d26#32 : BitVec 32) &&& ~~~1#32 = 0x0d26#32 from rfl] at hpc3
  rw [hRw2] at hFrzVal
  obtain ⟨cCall3, hcCall3, heJ3⟩ := c2_jal_call 0x0d26 .x1 276 2 0x0d28#32 0x0e3a#32
    c2Push1Jal_chk (by decide) (by decide) (heJ2.trans heFrz) hld3 ht3 hp3 hpc3
  obtain ⟨c4, hePush, ht4, hp4, hpc4, _, hsp4, _, _⟩ :=
    c2_push_x16_spec (c := cCall3) (sp := 0x0f78#32) hld3 (by rw [hcCall3]; exact ht3)
      (by rw [hcCall3]; exact hp3) (by rw [hcCall3]) (by rw [hcCall3]; exact hsp3)
      (by decide) (by decide)
  rw [hcCall3] at hpc4; dsimp only [setSReg, BioRegs.set] at hpc4
  rw [show (0x0d28#32 : BitVec 32) &&& ~~~1#32 = 0x0d28#32 from rfl] at hpc4
  obtain ⟨heG0, _, htG0, hpG0⟩ := c2_sl_then 0x0d28 2 c2PushG0Ops c2PushG0_chk
    (heJ3.trans hePush) hld3 ht4 hp4 hpc4 (inVals := [])
    (by dsimp only [c2PushG0Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        rw [hsp4]; exact ⟨c2_sp_loc 0 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2PushG0Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heG0
  rw [hpc4, hsp4, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
    show (0x0d28#32 : BitVec 32) + 2#32 + 2#32 = 0x0d2c#32 from rfl] at heG0
  let gW := readWords im3 0x0f78#32 8
  have hgLen : gW.length = 8 := by dsimp only [gW]; rw [readWords8_of_sp]; rfl
  have hg0 : im3.readWord ((0x0f78#32).extractLsb' 2 10) = gW.getD 0 0#32 := by
    dsimp only [gW]; rw [readWords8_of_sp]; rfl
  rw [hg0] at heG0
  refine ⟨gW, _, im3, hgLen, hFrzVal, coreExec_castEvs heG0 ?_, hld3, htG0, hpG0, rfl, rfl⟩
  simp only [c2FinalSwapFreezeEvs, c2_push_flatMap_eq_fin, List.cons_append, List.nil_append,
    List.append_assoc, gW]

private theorem c2_zero_loop_exec {ra sp x4 x5 x7 x8 x9 x10 x11 x12 x13 x14 x15 x26 x27 : BitVec
    32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (im : Imem) (ptr : BitVec 32),
        c2Img.Loaded im → 0x0F3C ≤ ptr.toNat → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ im',
          CoreExec c2Img 2
            ((List.replicate k (c2LocEvs [0x0d30, 0x0d34, 0x0d36, 0x0d38])).flatten)
            ⟨0x0d30#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 k, x7, x8, x9, x10, x11, x12,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0d3c#32, ⟨ra, sp, ptr + BitVec.ofNat 32 (4 * k), x4, x5, 0#32, x7, x8, x9, x10,
              x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩ im' ∧
          c2Img.Loaded im' ∧ readWords im' ptr k = List.replicate k 0#32 ∧
          imemAgreeOutside im im' (ptr.toNat / 4) (ptr.toNat / 4 + k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe im ptr hload hLo hHi hAl
    have hStk : c2Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c2Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0d30 3 c2ZeroBodyOps c2ZeroBody_chk
      (c := ⟨0x0d30#32, ⟨ra, sp, ptr, x4, x5, BitVec.ofNat 32 (k + 1), x7, x8, x9, x10, x11,
        x12, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [c2ZeroBodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hStk, trivial, trivial, trivial⟩)
    dsimp only [c2ZeroBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    rw [show (0x0d30#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0d38#32 from rfl] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at heB hld1
    let im1 := im.writeWord (ptr.extractLsb' 2 10) 0#32
    have hBr := heB.trans (coreExec_branch_tgt c2Img 2 0x0d38 1 .x6 .x0 (-8) 4 0x0d30#32 0x0d3c#32
      c2ZeroBr_chk (by decide) (by decide) hld1 rfl rfl rfl)
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, coreExec_castEvs hBr ?_, hld1, ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, List.flatten_nil, c2LocEvs, List.map,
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
      · simp only [List.replicate, List.flatten_cons, c2LocEvs, List.map,
          List.cons_append, List.nil_append]
      · rw [readWords, hRw]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · intro idx hout
        rw [hAg idx (by rw [hp4]; omega)]
        apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

private theorem inv2_590_words_eq :
    limbs32Val [0x75022099#32, 0xa0f99e23#32, 0x1d132595#32, 0xa8c68f3f#32,
      0x05ac5242#32, 0x6c6c8938#32, 0x41770615#32, 0x276508b2#32] = inv2_590 := by
  decide

private theorem inv2_590_bound : sgDeBound inv2_590 := by
  have h1 : inv2_590 < 2 ^ 255 := by decide
  unfold sgDeBound
  have h2 : 2 ^ 255 ≤ 7 * 2 ^ 253 := by
    rw [show (255 : Nat) = 2 + 253 by omega, Nat.pow_add]; omega
  omega

public theorem c2_sg_init_exec {im : Imem} {c : BioCoreState}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d2c#32) (hsp : c.regs.X2 = 0x0f78#32) :
    ∃ c' im',
      CoreExec c2Img 2 c2SgInitEvs c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0d98#32 ∧ c'.regs.X2 = 0x0f78#32 ∧
      limbs32Val (readWords im' 0x0f78#32 8) = 0 ∧
      limbs32Val (readWords im' (0x0f78#32 + 32#32) 8) = inv2_590 ∧
      sgDeBound (limbs32Val (readWords im' 0x0f78#32 8)) ∧
      sgDeBound (limbs32Val (readWords im' (0x0f78#32 + 32#32) 8)) ∧
      im'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 10#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0d2c 2 c2ZeroHeadOps c2ZeroHead_chk
    (c := ⟨0x0d2c#32, ⟨ra, 0x0f78#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2ZeroHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH
  rw [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0d2c#32 : BitVec 32) + 2#32 + 2#32 = 0x0d30#32 from rfl] at heH
  obtain ⟨im0, heZ, hld0, hRwZ, _⟩ := c2_zero_loop_exec 8 (by decide) (by decide) im 0x0f78#32
    hload (by decide) (by decide) (by decide)
  obtain ⟨he1, hld1, _, _⟩ := c2_sl_then 0x0d3c 6 c2InvInit1Ops c2Inv1_chk (heH.trans heZ)
    hld0 rfl rfl rfl (inVals := [])
    (by dsimp only [c2InvInit1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, c2_sp_stk 32 (by decide) (by decide), trivial, trivial, trivial,
          trivial⟩)
  dsimp only [c2InvInit1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he1 hld1
  rw [show (0x0d3c#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 = 0x0d50#32 from rfl]
    at he1
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show ((479266 : Int64).toBitVec.setWidth 32 <<< 12) + (153 : Int64).toBitVec.setWidth 32 =
      0x75022099#32 from rfl,
    show ((((329677 : Int64).toBitVec.setWidth 32 <<< 12) + (-239 : Int64).toBitVec.setWidth 32) <<<
      (1 : Int64).toBitVec.toNat) = 0xa0f99e22#32 from rfl] at he1 hld1
  obtain ⟨he2, hld2, _, _⟩ := c2_sl_then 0x0d50 5 c2InvInit2Ops c2Inv2_chk he1 hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2InvInit2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c2_sp_stk 36 (by decide) (by decide), trivial, trivial,
          c2_sp_stk 40 (by decide) (by decide), trivial⟩)
  dsimp only [c2InvInit2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [show (0x0d50#32 : BitVec 32) + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 = 0x0d60#32 from rfl] at he2
  simp only [show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
    show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
    show (0xa0f99e22#32 : BitVec 32) ||| (1 : Int64).toBitVec.setWidth 32 = 0xa0f99e23#32 from rfl,
    show ((119090 : Int64).toBitVec.setWidth 32 <<< 12) + (1429 : Int64).toBitVec.setWidth 32 =
      0x1d132595#32 from rfl] at he2 hld2
  obtain ⟨he3, hld3, _, _⟩ := c2_sl_then 0x0d60 6 c2InvInit3Ops c2Inv3_chk he2 hld2 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2InvInit3Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, c2_sp_stk 44 (by decide) (by decide), trivial, trivial,
          c2_sp_stk 48 (by decide) (by decide), trivial⟩)
  dsimp only [c2InvInit3Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he3 hld3
  rw [show (0x0d60#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 = 0x0d74#32 from rfl]
    at he3
  simp only [show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show ((691305 : Int64).toBitVec.setWidth 32 <<< 12) + (-193 : Int64).toBitVec.setWidth 32 =
      0xa8c68f3f#32 from rfl,
    show ((23237 : Int64).toBitVec.setWidth 32 <<< 12) + (578 : Int64).toBitVec.setWidth 32 =
      0x05ac5242#32 from rfl] at he3 hld3
  obtain ⟨he4, hld4, _, _⟩ := c2_sl_then 0x0d74 6 c2InvInit4Ops c2Inv4_chk he3 hld3 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2InvInit4Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, c2_sp_stk 52 (by decide) (by decide), trivial, trivial,
          c2_sp_stk 56 (by decide) (by decide), trivial⟩)
  dsimp only [c2InvInit4Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he4 hld4
  rw [show (0x0d74#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 = 0x0d88#32 from rfl]
    at he4
  simp only [show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    show ((444105 : Int64).toBitVec.setWidth 32 <<< 12) + (-1736 : Int64).toBitVec.setWidth 32 =
      0x6c6c8938#32 from rfl,
    show ((268144 : Int64).toBitVec.setWidth 32 <<< 12) + (1557 : Int64).toBitVec.setWidth 32 =
      0x41770615#32 from rfl] at he4 hld4
  obtain ⟨he5, hld5, _, _⟩ := c2_sl_then 0x0d88 6 c2InvInit5Ops c2Inv5_chk he4 hld4 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2InvInit5Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, c2_sp_stk 60 (by decide) (by decide), trivial,
          c2_sp_stk 128 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2InvInit5Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he5 hld5
  rw [show (0x0d88#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0d98#32 from rfl]
    at he5
  simp only [BitVec.zero_add, show (60 : Int64).toBitVec.setWidth 32 = 60#32 from rfl,
    show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl,
    show ((161361 : Int64).toBitVec.setWidth 32 <<< 12) + (-1870 : Int64).toBitVec.setWidth 32 =
      0x276508b2#32 from rfl] at he5 hld5
  let imInv := ((((((((im0.writeWord ((0x0f78#32 + 32#32).extractLsb' 2 10) 0x75022099#32).writeWord
    ((0x0f78#32 + 36#32).extractLsb' 2 10) 0xa0f99e23#32).writeWord
    ((0x0f78#32 + 40#32).extractLsb' 2 10) 0x1d132595#32).writeWord
    ((0x0f78#32 + 44#32).extractLsb' 2 10) 0xa8c68f3f#32).writeWord
    ((0x0f78#32 + 48#32).extractLsb' 2 10) 0x05ac5242#32).writeWord
    ((0x0f78#32 + 52#32).extractLsb' 2 10) 0x6c6c8938#32).writeWord
    ((0x0f78#32 + 56#32).extractLsb' 2 10) 0x41770615#32).writeWord
    ((0x0f78#32 + 60#32).extractLsb' 2 10) 0x276508b2#32).writeWord
    ((0x0f78#32 + 128#32).extractLsb' 2 10) 10#32
  have hD0 : readWords imInv 0x0f78#32 8 = List.replicate 8 0#32 := by
    rw [← hRwZ]; dsimp only [imInv]
    simp (disch := first | decide | exact Or.inl rfl | exact Or.inr (by decide)) only
      [readWords_write_outside_sp]
  have hDVal : limbs32Val (readWords imInv 0x0f78#32 8) = 0 := by rw [hD0]; rfl
  have hEVal : limbs32Val (readWords imInv (0x0f78#32 + 32#32) 8) = inv2_590 := by
    rw [readWords8_of_sp]; dsimp only [imInv]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same,
      show (0x0f78#32 + 32#32 + 4#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 36 from rfl,
      show (0x0f78#32 + 32#32 + 8#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 40 from rfl,
      show (0x0f78#32 + 32#32 + 12#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 44 from rfl,
      show (0x0f78#32 + 32#32 + 16#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 48 from rfl,
      show (0x0f78#32 + 32#32 + 20#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 52 from rfl,
      show (0x0f78#32 + 32#32 + 24#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 56 from rfl,
      show (0x0f78#32 + 32#32 + 28#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 60 from rfl]
    exact inv2_590_words_eq
  have hD0Bd : sgDeBound 0 := by unfold sgDeBound; have := p25519_pos3; omega
  refine ⟨_, imInv, coreExec_castEvs he5 ?_, hld5, rfl, rfl, rfl, rfl, hDVal, hEVal,
    by rw [hDVal]; exact hD0Bd, by rw [hEVal]; exact inv2_590_bound,
    WordMem.readWord_writeWord_same _ _ 10#32⟩
  simp only [c2SgInitEvs, c2LocEvs, List.map, List.cons_append, List.nil_append, List.append_assoc]

private theorem c2_sg_step_helper (pcArg pcJal : Nat) (jalImm : Int64)
    (argOps : List (Nat × MiniOp3 × Nat))
    (hArg : c2Img.decodeSLBlock pcArg 5 = some argOps)
    (hJal : c2Img.checkJalAt pcJal .x1 jalImm 2 = true)
    (hJalOff : BitVec.ofNat 32 pcJal + jalImm.toBitVec.setWidth 32 = 0x09c4#32)
    {outOff dOff eOff : Nat} {u v : BitVec 32}
    (hArgEq : argOps = [(pcArg, .fifoPop .x8 2, 2), (pcArg + 2, .fifoPop .x9 2, 2),
      (pcArg + 4, if outOff = 0 then .bin .add .x10 .x0 .x2 else
        .imm .addi .x10 .x2 (Int64.ofNat outOff), 2),
      (pcArg + 6, if dOff = 0 then .bin .add .x11 .x0 .x2 else
        .imm .addi .x11 .x2 (Int64.ofNat dOff), 2),
      (pcArg + 8, .imm .addi .x12 .x2 (Int64.ofNat eOff), 2)])
    (hPcJal : BitVec.ofNat 32 pcArg + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 pcJal)
    (hRetPc : (BitVec.ofNat 32 pcJal + 2#32) &&& ~~~1#32 = BitVec.ofNat 32 (pcJal + 2))
    (hoLo : outOff ≤ 96 ∧ outOff % 4 = 0) (hdLo : dOff ≤ 96 ∧ dOff % 4 = 0)
    (heLo : eOff ≤ 96 ∧ eOff % 4 = 0)
    (hDisjD : outOff + 32 ≤ dOff ∨ dOff + 32 ≤ outOff)
    (hDisjE : outOff + 32 ≤ eOff ∨ eOff + 32 ≤ outOff)
    {c : BioCoreState} {im : Imem}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pcArg) (hsp : c.regs.X2 = 0x0f78#32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hBd : sgDeBound (limbs32Val (readWords im (0x0f78#32 + BitVec.ofNat 32 dOff) 8)))
    (hBe : sgDeBound (limbs32Val (readWords im (0x0f78#32 + BitVec.ofNat 32 eOff) 8))) :
    ∃ c' im',
      CoreExec c2Img 2
        ([(BitVec.ofNat 32 pcArg, CommEvent.pop 2 u), (BitVec.ofNat 32 (pcArg + 2),
          CommEvent.pop 2 v)] ++
         c2LocEvs [pcArg + 4, pcArg + 6, pcArg + 8, pcJal] ++ c2SgUpdateDeEvs) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (pcJal + 2) ∧ c'.regs.X2 = 0x0f78#32 ∧
      imemAgreeOutside im im' ((0x0f78 + outOff) / 4) ((0x0f78 + outOff) / 4 + 8) ∧
      (limbs32Val (readWords im' (0x0f78#32 + BitVec.ofNat 32 outOff) 8) : Int) =
        sgUpdateDe u.toInt v.toInt
          (limbs32Val (readWords im (0x0f78#32 + BitVec.ofNat 32 dOff) 8))
          (limbs32Val (readWords im (0x0f78#32 + BitVec.ofNat 32 eOff) 8)) ∧
      sgDeBound (limbs32Val (readWords im' (0x0f78#32 + BitVec.ofNat 32 outOff) 8)) := by
  subst hArgEq
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let c0 : BioCoreState := ⟨BitVec.ofNat 32 pcArg, ⟨ra, 0x0f78#32, x3, x4, x5, x6, x7, x8, x9,
    x10, x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩
  have hOfO := int64_ofNat_setWidth outOff (by omega)
  have hOfD := int64_ofNat_setWidth dOff (by omega)
  have hOfE := int64_ofNat_setWidth eOff (by omega)
  have hOVal : (0x0f78#32 + BitVec.ofNat 32 outOff).toNat = 0x0f78 + outOff :=
    addr_add_toNat (a := 0x0f78#32) (by
      simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]
      omega)
  have hDVal : (0x0f78#32 + BitVec.ofNat 32 dOff).toNat = 0x0f78 + dOff :=
    addr_add_toNat (a := 0x0f78#32) (by
      simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]
      omega)
  have hEVal : (0x0f78#32 + BitVec.ofNat 32 eOff).toNat = 0x0f78 + eOff :=
    addr_add_toNat (a := 0x0f78#32) (by
      simp only [show (0x0f78#32 : BitVec 32).toNat = 3960 from rfl]
      omega)
  let ops : List (Nat × MiniOp3 × Nat) :=
    [(pcArg, .fifoPop .x8 2, 2), (pcArg + 2, .fifoPop .x9 2, 2),
     (pcArg + 4, if outOff = 0 then .bin .add .x10 .x0 .x2 else
       .imm .addi .x10 .x2 (Int64.ofNat outOff), 2),
     (pcArg + 6, if dOff = 0 then .bin .add .x11 .x0 .x2 else
       .imm .addi .x11 .x2 (Int64.ofNat dOff), 2),
     (pcArg + 8, .imm .addi .x12 .x2 (Int64.ofNat eOff), 2)]
  obtain ⟨heA, _, htA, hpA⟩ := c2_coreExec_of_sl_eq pcArg 5 ops hArg
    (c := c0) (im := im) (inVals := [u, v]) hload rfl rfl rfl
    (by by_cases ho0 : outOff = 0 <;> by_cases hd0 : dOff = 0 <;>
        (simp only [ops, ho0, hd0, ↓reduceIte, SLBlockPre3, MiniPre3, execMini3, List.tail]
         exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩))
  let cEnd : BioCoreState := ⟨BitVec.ofNat 32 pcJal, ⟨ra, 0x0f78#32, x3, x4, x5, x6, x7, u, v,
    0x0f78#32 + BitVec.ofNat 32 outOff, 0x0f78#32 + BitVec.ofNat 32 dOff,
    0x0f78#32 + BitVec.ofNat 32 eOff, x13, x14, x15⟩, x26, x27, false, none⟩
  have heA' : CoreExec c2Img 2
      [(BitVec.ofNat 32 pcArg, .pop 2 u), (BitVec.ofNat 32 (pcArg + 2), .pop 2 v),
       (BitVec.ofNat 32 (pcArg + 4), .local), (BitVec.ofNat 32 (pcArg + 6), .local),
       (BitVec.ofNat 32 (pcArg + 8), .local)] c0 im cEnd im := by
    by_cases ho0 : outOff = 0 <;> by_cases hd0 : dOff = 0 <;>
      (simp only [c0, cEnd, ho0, hd0, ↓reduceIte, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get, List.headD, List.tail, hPcJal,
        BitVec.zero_add, BitVec.add_zero, hOfO, hOfD, hOfE] at heA ⊢
       exact heA)
  obtain ⟨cCall, hcCall, heJ⟩ := c2_jal_call pcJal .x1 jalImm 2 (BitVec.ofNat 32 pcJal + 2#32)
    0x09c4#32 hJal rfl (by rw [hJalOff]; decide) heA' hload rfl rfl rfl
  obtain ⟨c', im', heSg, hld', ht', hp', hpc', _, hsp', _, _, _, hAg, hVal, hBd', _⟩ :=
    c2_sg_update_de_spec (c := cCall) (out := 0x0f78#32 + BitVec.ofNat 32 outOff)
      (dPtr := 0x0f78#32 + BitVec.ofNat 32 dOff) (ePtr := 0x0f78#32 + BitVec.ofNat 32 eOff)
      (u := u) (v := v) hload (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by rw [hcCall])
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) huv hBd hBe
  rw [hcCall] at hpc' hsp'; dsimp only [cEnd, setSReg, BioRegs.set] at hpc' hsp'
  rw [hRetPc] at hpc'
  rw [hOVal] at hAg
  refine ⟨c', im', coreExec_castEvs (heJ.trans heSg) ?_, hld', ht', hp', hpc', hsp', hAg, hVal,
    hBd'⟩
  simp only [c2LocEvs, List.map, List.cons_append, List.nil_append]

public theorem c2_sg_pair_full_exec {im : Imem} {c : BioCoreState} {rem : Nat}
    {u0 v0 q0 r0 u1 v1 q1 r1 : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d98#32) (hsp : c.regs.X2 = 0x0f78#32)
    (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ 9)
    (hIterMem : im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (rem + 1))
    (huv0 : u0.toInt.natAbs + v0.toInt.natAbs ≤ 2 ^ 30)
    (hqr0 : q0.toInt.natAbs + r0.toInt.natAbs ≤ 2 ^ 30)
    (huv1 : u1.toInt.natAbs + v1.toInt.natAbs ≤ 2 ^ 30)
    (hqr1 : q1.toInt.natAbs + r1.toInt.natAbs ≤ 2 ^ 30)
    (hBd : sgDeBound (limbs32Val (readWords im 0x0f78#32 8)))
    (hBe : sgDeBound (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))) :
    let d0 := limbs32Val (readWords im 0x0f78#32 8)
    let e0 := limbs32Val (readWords im (0x0f78#32 + 32#32) 8)
    let d1 := sgUpdateDe u0.toInt v0.toInt d0 e0
    let e1 := sgUpdateDe q0.toInt r0.toInt d0 e0
    ∃ c' im',
      CoreExec c2Img 2 (c2SgPairFullEvs u0 v0 q0 r0 u1 v1 q1 r1) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0d98#32 ∧ c'.regs.X2 = 0x0f78#32 ∧
      im'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 rem ∧
      (limbs32Val (readWords im' 0x0f78#32 8) : Int) =
        sgUpdateDe u1.toInt v1.toInt d1.toNat e1.toNat ∧
      (limbs32Val (readWords im' (0x0f78#32 + 32#32) 8) : Int) =
        sgUpdateDe q1.toInt r1.toInt d1.toNat e1.toNat ∧
      sgDeBound (limbs32Val (readWords im' 0x0f78#32 8)) ∧
      sgDeBound (limbs32Val (readWords im' (0x0f78#32 + 32#32) 8)) := by
  obtain ⟨c1, im1, he1, hld1, ht1, hp1, hpc1, hsp1, hAg1, hVal1, hBd1⟩ :=
    c2_sg_step_helper 0x0d98 0x0da2 (-990) c2SgArg1Ops c2SgArg1_chk c2SgJal1_chk (by decide)
      (outOff := 64) (dOff := 0) (eOff := 32) (u := u0) (v := v0) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hload hnt hnp hpc hsp huv0
      (by simpa [BitVec.add_zero] using hBd) hBe
  have hD0_1 : readWords im1 0x0f78#32 8 = readWords im 0x0f78#32 8 :=
    readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inl (by decide))
  have hE0_1 : readWords im1 (0x0f78#32 + 32#32) 8 = readWords im (0x0f78#32 + 32#32) 8 :=
    readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨c2, im2, he2, hld2, ht2, hp2, hpc2, hsp2, hAg2, hVal2, hBe1⟩ :=
    c2_sg_step_helper 0x0da4 0x0dae (-1002) c2SgArg2Ops c2SgArg2_chk c2SgJal2_chk (by decide)
      (outOff := 96) (dOff := 0) (eOff := 32) (u := q0) (v := r0) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hld1 ht1 hp1 hpc1 hsp1 hqr0
      (by simpa [BitVec.add_zero, hD0_1] using hBd) (by rw [hE0_1]; exact hBe)
  have hD1_2 : readWords im2 (0x0f78#32 + 64#32) 8 = readWords im1 (0x0f78#32 + 64#32) 8 :=
    readWords_eq_of_agreeOutside hAg2 (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨c3, im3, he3, hld3, ht3, hp3, hpc3, hsp3, hAg3, hVal3, hBd2⟩ :=
    c2_sg_step_helper 0x0db0 0x0dba (-1014) c2SgArg3Ops c2SgArg3_chk c2SgJal3_chk (by decide)
      (outOff := 0) (dOff := 64) (eOff := 96) (u := u1) (v := v1) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hld2 ht2 hp2 hpc2 hsp2 huv1
      (by rw [hD1_2]; exact hBd1) hBe1
  have hIt3 : im3.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (rem + 1) := by
    rw [hAg3 _ (Or.inr (by decide)), hAg2 _ (Or.inr (by decide)), hAg1 _ (Or.inr (by decide)),
      hIterMem]
  rcases c3 with ⟨c3pc, ⟨c3r1, c3r2, c3r3, c3r4, c3r5, c3r6, c3r7, c3r8, c3r9, c3r10, c3r11,
    c3r12, c3r13, c3r14, c3r15⟩, c3x26, c3x27, c3tr, c3pw⟩
  dsimp only at ht3 hp3 hpc3 hsp3
  rcases ht3 with rfl; rcases hp3 with rfl; rcases hpc3 with rfl; rcases hsp3 with rfl
  obtain ⟨heDec, hldD, htD, hpD⟩ := c2_sl_then 0x0dbc 3 c2SgDecOps c2SgDec_chk
    ((he1.trans he2).trans he3) hld3 rfl rfl rfl (inVals := [])
    (by dsimp only [c2SgDecOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c2_sp_loc 128 (by decide) (by decide), trivial,
          c2_sp_stk 128 (by decide) (by decide), trivial⟩)
  dsimp only [c2SgDecOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDec hldD htD hpD
  rw [show (0x0dbc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0dc2#32 from rfl] at heDec
  rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    hIt3, bv32_sub_one_eq_ofNat (Nat.succ_pos rem) (by omega), Nat.succ_sub_one] at heDec hldD
  let imD := im3.writeWord ((0x0f78#32 + 128#32).extractLsb' 2 10) (BitVec.ofNat 32 rem)
  have heBr := heDec.trans (coreExec_branch_tgt c2Img 2 0x0dc2 0 .x6 .x0 18 4 0x0dd4#32 0x0dc6#32
    c2SgDoneBr_chk (by decide) (by decide) hldD rfl rfl rfl)
  have hNe0 : (BitVec.ofNat 32 rem == 0#32) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  simp only [branchTaken, getSReg, BioRegs.get, hNe0, Bool.false_eq_true, ↓reduceIte] at heBr
  have hD1_D : readWords imD (0x0f78#32 + 64#32) 8 = readWords im1 (0x0f78#32 + 64#32) 8 := by
    rw [readWords_write_outside_sp _ _ 128 _ (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide)
      (Or.inr (by decide)),
        readWords_eq_of_agreeOutside hAg3 (by decide) (by decide) (Or.inr (by decide)),
      hD1_2]
  have hE1_D : readWords imD (0x0f78#32 + 96#32) 8 = readWords im2 (0x0f78#32 + 96#32) 8 := by
    rw [readWords_write_outside_sp _ _ 128 _ (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)
      (Or.inr (by decide)),
        readWords_eq_of_agreeOutside hAg3 (by decide) (by decide) (Or.inr (by decide))]
  obtain ⟨c4, im4, he4, hld4, ht4, hp4, hpc4, hsp4, hAg4, hVal4, hBe2⟩ :=
    c2_sg_step_helper 0x0dc6 0x0dd0 (-1036) c2SgArg4Ops c2SgArg4_chk c2SgJal4_chk (by decide)
      (outOff := 32) (dOff := 64) (eOff := 96) (u := q1) (v := r1) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (c := ⟨0x0dc6#32, ⟨c3r1, 0x0f78#32, c3r3, c3r4, c3r5, BitVec.ofNat 32 rem, c3r7, c3r8, c3r9,
        c3r10, c3r11, c3r12, c3r13, c3r14, c3r15⟩, c3x26, c3x27, false, none⟩)
      hldD rfl rfl rfl rfl hqr1
      (by rw [hD1_D]; exact hBd1) (by rw [hE1_D]; exact hBe1)
  obtain ⟨_, hcJ, heJ⟩ := c2_jal_call 0x0dd2 .x0 (-58) 2 0x0dd4#32 0x0d98#32
    c2SgBackJal_chk (by decide) (by decide) (heBr.trans he4) hld4 ht4 hp4 hpc4
  rw [hcJ] at heJ; dsimp only [setSReg, BioRegs.set] at heJ
  have hD2_4 : readWords im4 0x0f78#32 8 = readWords im3 0x0f78#32 8 := by
    rw [readWords_eq_of_agreeOutside hAg4 (by decide) (by decide) (Or.inl (by decide)),
      readWords_write_outside_sp _ _ 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by
        decide))]
  have hIt4 : im4.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 rem := by
    rw [hAg4 _ (Or.inr (by decide))]; exact WordMem.readWord_writeWord_same im3 _ _
  simp only [BitVec.add_zero] at hVal1 hVal2 hVal3 hBd2
  rw [hD0_1, hE0_1] at hVal2; rw [hD1_2] at hVal3; rw [hD1_D, hE1_D] at hVal4
  have hd1Eq : (sgUpdateDe u0.toInt v0.toInt (limbs32Val (readWords im 0x0f78#32 8))
      (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))).toNat =
      limbs32Val (readWords im1 (0x0f78#32 + 64#32) 8) := by rw [← hVal1]; rfl
  have he1Eq : (sgUpdateDe q0.toInt r0.toInt (limbs32Val (readWords im 0x0f78#32 8))
      (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))).toNat =
      limbs32Val (readWords im2 (0x0f78#32 + 96#32) 8) := by rw [← hVal2]; rfl
  refine ⟨_, im4, coreExec_castEvs heJ ?_, hld4, ht4, hp4, rfl, hsp4, hIt4,
    by rw [hD2_4, hVal3, hd1Eq, he1Eq], by rw [hVal4, hd1Eq, he1Eq],
    by rw [hD2_4]; exact hBd2, hBe2⟩
  simp only [c2SgPairFullEvs, c2LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

public theorem c2_sg_pair_last_exec {im : Imem} {c : BioCoreState}
    {u0 v0 q0 r0 u1 v1 : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d98#32) (hsp : c.regs.X2 = 0x0f78#32)
    (hIterMem : im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 1#32)
    (huv0 : u0.toInt.natAbs + v0.toInt.natAbs ≤ 2 ^ 30)
    (hqr0 : q0.toInt.natAbs + r0.toInt.natAbs ≤ 2 ^ 30)
    (huv1 : u1.toInt.natAbs + v1.toInt.natAbs ≤ 2 ^ 30)
    (hBd : sgDeBound (limbs32Val (readWords im 0x0f78#32 8)))
    (hBe : sgDeBound (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))) :
    let d0 := limbs32Val (readWords im 0x0f78#32 8)
    let e0 := limbs32Val (readWords im (0x0f78#32 + 32#32) 8)
    let d1 := sgUpdateDe u0.toInt v0.toInt d0 e0
    let e1 := sgUpdateDe q0.toInt r0.toInt d0 e0
    ∃ c' im',
      CoreExec c2Img 2 (c2SgPairLastEvs u0 v0 q0 r0 u1 v1) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0dd4#32 ∧ c'.regs.X2 = 0x0f78#32 ∧
      (limbs32Val (readWords im' 0x0f78#32 8) : Int) =
        sgUpdateDe u1.toInt v1.toInt d1.toNat e1.toNat ∧
      sgDeBound (limbs32Val (readWords im' 0x0f78#32 8)) := by
  obtain ⟨c1, im1, he1, hld1, ht1, hp1, hpc1, hsp1, hAg1, hVal1, hBd1⟩ :=
    c2_sg_step_helper 0x0d98 0x0da2 (-990) c2SgArg1Ops c2SgArg1_chk c2SgJal1_chk (by decide)
      (outOff := 64) (dOff := 0) (eOff := 32) (u := u0) (v := v0) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hload hnt hnp hpc hsp huv0
      (by simpa [BitVec.add_zero] using hBd) hBe
  have hD0_1 : readWords im1 0x0f78#32 8 = readWords im 0x0f78#32 8 :=
    readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inl (by decide))
  have hE0_1 : readWords im1 (0x0f78#32 + 32#32) 8 = readWords im (0x0f78#32 + 32#32) 8 :=
    readWords_eq_of_agreeOutside hAg1 (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨c2, im2, he2, hld2, ht2, hp2, hpc2, hsp2, hAg2, hVal2, hBe1⟩ :=
    c2_sg_step_helper 0x0da4 0x0dae (-1002) c2SgArg2Ops c2SgArg2_chk c2SgJal2_chk (by decide)
      (outOff := 96) (dOff := 0) (eOff := 32) (u := q0) (v := r0) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hld1 ht1 hp1 hpc1 hsp1 hqr0
      (by simpa [BitVec.add_zero, hD0_1] using hBd) (by rw [hE0_1]; exact hBe)
  have hD1_2 : readWords im2 (0x0f78#32 + 64#32) 8 = readWords im1 (0x0f78#32 + 64#32) 8 :=
    readWords_eq_of_agreeOutside hAg2 (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨c3, im3, he3, hld3, ht3, hp3, hpc3, hsp3, hAg3, hVal3, hBd2⟩ :=
    c2_sg_step_helper 0x0db0 0x0dba (-1014) c2SgArg3Ops c2SgArg3_chk c2SgJal3_chk (by decide)
      (outOff := 0) (dOff := 64) (eOff := 96) (u := u1) (v := v1) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hld2 ht2 hp2 hpc2 hsp2 huv1
      (by rw [hD1_2]; exact hBd1) hBe1
  have hIt3 : im3.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 1#32 := by
    rw [hAg3 _ (Or.inr (by decide)), hAg2 _ (Or.inr (by decide)), hAg1 _ (Or.inr (by decide)),
      hIterMem]
  rcases c3 with ⟨c3pc, ⟨c3r1, c3r2, c3r3, c3r4, c3r5, c3r6, c3r7, c3r8, c3r9, c3r10, c3r11,
    c3r12, c3r13, c3r14, c3r15⟩, c3x26, c3x27, c3tr, c3pw⟩
  dsimp only at ht3 hp3 hpc3 hsp3
  rcases ht3 with rfl; rcases hp3 with rfl; rcases hpc3 with rfl; rcases hsp3 with rfl
  obtain ⟨heDec, hldD, htD, hpD⟩ := c2_sl_then 0x0dbc 3 c2SgDecOps c2SgDec_chk
    ((he1.trans he2).trans he3) hld3 rfl rfl rfl (inVals := [])
    (by dsimp only [c2SgDecOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c2_sp_loc 128 (by decide) (by decide), trivial,
          c2_sp_stk 128 (by decide) (by decide), trivial⟩)
  dsimp only [c2SgDecOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDec hldD htD hpD
  rw [show (0x0dbc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0dc2#32 from rfl] at heDec
  rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    hIt3, show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl] at heDec hldD
  let imD := im3.writeWord ((0x0f78#32 + 128#32).extractLsb' 2 10) 0#32
  have heBr := heDec.trans (coreExec_branch_tgt c2Img 2 0x0dc2 0 .x6 .x0 18 4 0x0dd4#32 0x0dc6#32
    c2SgDoneBr_chk (by decide) (by decide) hldD rfl rfl rfl)
  simp only [branchTaken, getSReg, BioRegs.get, beq_self_eq_true, ↓reduceIte] at heBr
  have hD2_D : readWords imD 0x0f78#32 8 = readWords im3 0x0f78#32 8 :=
    readWords_write_outside_sp _ _ 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by decide))
  simp only [BitVec.add_zero] at hVal1 hVal2 hVal3 hBd2
  rw [hD0_1, hE0_1] at hVal2; rw [hD1_2] at hVal3
  have hd1Eq : (sgUpdateDe u0.toInt v0.toInt (limbs32Val (readWords im 0x0f78#32 8))
      (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))).toNat =
      limbs32Val (readWords im1 (0x0f78#32 + 64#32) 8) := by rw [← hVal1]; rfl
  have he1Eq : (sgUpdateDe q0.toInt r0.toInt (limbs32Val (readWords im 0x0f78#32 8))
      (limbs32Val (readWords im (0x0f78#32 + 32#32) 8))).toNat =
      limbs32Val (readWords im2 (0x0f78#32 + 96#32) 8) := by rw [← hVal2]; rfl
  refine ⟨_, imD, coreExec_castEvs heBr ?_, hldD, rfl, rfl, rfl, rfl,
    by rw [hD2_D, hVal3, hd1Eq, he1Eq], by rw [hD2_D]; exact hBd2⟩
  simp only [c2SgPairLastEvs, c2LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

private def cnegStep (w bin mask : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := w ^^^ 0xffffffff#32
  let b' : BitVec 32 := if t.ult bin then 1#32 else 0#32
  let n := t - bin
  (w ^^^ ((n ^^^ w) &&& mask), b')

private def cnegList (mask : BitVec 32) : List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | [], b => ([], b)
  | w :: ws, b =>
    let (w', b') := cnegStep w b mask
    let (ws', bEnd) := cnegList mask ws b'
    (w' :: ws', bEnd)

private theorem cnegList_zero_mask (ws : List (BitVec 32)) (b : BitVec 32) :
    (cnegList 0#32 ws b).1 = ws := by
  induction ws generalizing b with
  | nil => rfl
  | cons w rest ih =>
    simp only [cnegList, cnegStep, BitVec.and_zero, BitVec.xor_zero, ih]

private theorem cnegList_allones_arith (ws : List (BitVec 32)) (b : BitVec 32) (hb : b.toNat ≤ 18) :
    let (res, bEnd) := cnegList 0xffffffff#32 ws b
    (ws ≠ [] → bEnd.toNat ≤ 1) ∧
    limbs32Val res + limbs32Val ws + b.toNat + 1 =
      2 ^ (32 * ws.length) + 2 ^ (32 * ws.length) * bEnd.toNat := by
  induction ws generalizing b with
  | nil =>
    simp only [cnegList, limbs32Val, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact ⟨fun h => absurd rfl h, by omega⟩
  | cons w rest ih =>
    dsimp only [cnegList, cnegStep]
    have ht : (w ^^^ 0xffffffff#32).toNat + w.toNat = 2 ^ 32 - 1 := by
      have hw := w.isLt
      have hnot : w ^^^ 0xffffffff#32 = ~~~w := by
        rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
      rw [hnot, BitVec.toNat_not]; omega
    have hsub := bv32_sub_borrow_nat3 (w ^^^ 0xffffffff#32) b
    have hxor : w ^^^ (((w ^^^ 0xffffffff#32) - b ^^^ w) &&& 0xffffffff#32) =
        (w ^^^ 0xffffffff#32) - b := by
      rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes,
        BitVec.xor_comm _ w, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hxor]
    let b' : BitVec 32 := if (w ^^^ 0xffffffff#32).ult b then 1#32 else 0#32
    have hb' : b'.toNat = if (w ^^^ 0xffffffff#32).ult b then 1 else 0 := by
      dsimp only [b']; split <;> rfl
    have hb'Le1 : b'.toNat ≤ 1 := by rw [hb']; split <;> omega
    have hRec := ih b' (by omega)
    rcases hC : cnegList 0xffffffff#32 rest b' with ⟨res, bEnd⟩
    rw [hC] at hRec
    obtain ⟨hbEnd, hEq⟩ := hRec
    refine ⟨fun _ => ?_, ?_⟩
    · cases rest with
      | nil => simp only [cnegList, Prod.mk.injEq] at hC; rw [← hC.2]; exact hb'Le1
      | cons _ _ => exact hbEnd (List.cons_ne_nil _ _)
    · dsimp only [limbs32Val]
      have hLen : 32 * (w :: rest).length = 32 + 32 * rest.length := by
        simp only [List.length_cons]; omega
      rw [hLen, Nat.pow_add]
      have h1 : ((w ^^^ 0xffffffff#32) - b).toNat + w.toNat + b.toNat + 1 =
          2 ^ 32 + 2 ^ 32 * b'.toNat := by rw [hb']; omega
      have h2 := congrArg (2 ^ 32 * ·) hEq
      grind

private theorem c2_cneg_loop_exec {ra sp x3 x4 mask x9 x11 x12 x15 x26 x27 : BitVec 32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (im : Imem) (ptr bin x7 x13 x14 : BitVec 32),
        c2Img.Loaded im → 0x0F3C ≤ ptr.toNat → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ im' x5' x7' x13' x14',
          CoreExec c2Img 2
            ((List.replicate k (c2LocEvs [0x0de2, 0x0de4, 0x0de8, 0x0dec, 0x0df0, 0x0df2,
              0x0df4, 0x0df6, 0x0df8, 0x0dfa, 0x0dfc, 0x0dfe])).flatten)
            ⟨0x0de2#32, ⟨ra, sp, x3, x4, bin, BitVec.ofNat 32 k, x7, mask, x9, ptr, x11, x12,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0e02#32, ⟨ra, sp, x3, x4, x5', 0#32, x7', mask, x9,
              ptr + BitVec.ofNat 32 (4 * k), x11, x12, x13', x14', x15⟩, x26, x27, false,
                none⟩ im' ∧
          c2Img.Loaded im' ∧
          readWords im' ptr k = (cnegList mask (readWords im ptr k) bin).1 ∧
          x14' = (cnegList mask (readWords im ptr k) bin).1.getD (k - 1) 0#32 ∧
          imemAgreeOutside im im' (ptr.toNat / 4) (ptr.toNat / 4 + k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe im ptr bin x7 x13 x14 hload hLo hHi hAl
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    have hStk : c2Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c2Img]; omega, by omega, hAl⟩
    obtain ⟨he1, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0de2 5 c2CnegBody1Ops c2CnegB1_chk
      (c := ⟨0x0de2#32, ⟨ra, sp, x3, x4, bin, BitVec.ofNat 32 (k + 1), x7, mask, x9, ptr,
        x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals :=
          []) hload rfl rfl rfl
      (by dsimp only [c2CnegBody1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [c2CnegBody1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at he1
    simp only [BitVec.zero_add, BitVec.add_zero,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      show (0x0de2#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x0df2#32 from rfl] at he1
    obtain ⟨he2, hld1, _, _⟩ :=
      c2_sl_then 0x0df2 6 c2CnegBody2Ops c2CnegB2_chk he1 hload rfl rfl rfl
      (inVals := [])
      (by dsimp only [c2CnegBody2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨trivial, trivial, trivial, hStk, trivial, trivial, trivial⟩)
    dsimp only [c2CnegBody2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at he2 hld1
    rw [show (0x0df2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0dfe#32 from rfl]
      at he2
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at he2 hld1
    let w := im.readWord (ptr.extractLsb' 2 10)
    let w' := (cnegStep w bin mask).1
    let b' := (cnegStep w bin mask).2
    let im1 := im.writeWord (ptr.extractLsb' 2 10) w'
    have hBr := he2.trans (coreExec_branch_tgt c2Img 2 0x0dfe 1 .x6 .x0 (-28) 4 0x0de2#32 0x0e02#32
      c2CnegBr_chk (by decide) (by decide) hld1 rfl rfl rfl)
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, b', _, _, w', coreExec_castEvs hBr ?_, hld1, ?_, ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, List.flatten_nil, c2LocEvs, List.map,
          List.cons_append, List.nil_append, List.append_nil]
      · rw [readWords]; dsimp only [im1, cnegList, w', w]; rw [WordMem.readWord_writeWord_same]; rfl
      · rfl
      · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im', x5', x7', x13', x14', heR, hld', hRw, hx14, hAg⟩ :=
        ih (Nat.succ_pos k') (by omega) im1 (ptr + 4#32) b' _ _ w' hld1
          (by omega) (by omega) (by omega)
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          ptr + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpEnd] at heR
      have hRw1 : readWords im1 (ptr + 4#32) (k' + 1) = readWords im (ptr + 4#32) (k' + 1) := by
        apply readWords_eq_of_agreeOutside (lo := ptr.toNat / 4) (hi := ptr.toNat / 4 + 1)
        · intro idx hout; dsimp only [im1]; apply WordMem.readWord_writeWord_ne
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega)] at this; omega
        · rw [hp4]; omega
        · rw [hp4]; omega
        · rw [hp4]; exact Or.inr (by omega)
      rw [hRw1] at hRw hx14
      refine ⟨im', x5', x7', x13', x14', coreExec_castEvs (hBr.trans heR) ?_, hld', ?_, ?_, ?_⟩
      · simp only [List.replicate, List.flatten_cons, c2LocEvs, List.map,
          List.cons_append, List.nil_append]
      · have hL : readWords im' ptr (k' + 1 + 1) =
            im'.readWord (ptr.extractLsb' 2 10) :: readWords im' (ptr + 4#32) (k' + 1) := rfl
        have hR : readWords im ptr (k' + 1 + 1) =
            im.readWord (ptr.extractLsb' 2 10) :: readWords im (ptr + 4#32) (k' + 1) := rfl
        rw [hL, hR, hRw]; dsimp only [cnegList]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · rw [readWords]; dsimp only [cnegList]; exact hx14
      · intro idx hout
        rw [hAg idx (by rw [hp4]; omega)]
        apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

public theorem c2_finish_out_exec {im : Imem} {c : BioCoreState}
    {fSign : BitVec 32} {outIn : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dd4#32) (hsp : c.regs.X2 = 0x0f78#32) (houtLen : outIn.length = 8) :
    let dOut := limbs32Val (readWords im 0x0f78#32 8) % p25519
    ∃ zInv outCanon c' im',
      zInv.length = 8 ∧ outCanon.length = 8 ∧
      limbs32Val zInv = (if fSign.toInt < 0 then 2 ^ 255 - 19 - dOut else dOut) ∧
      limbs32Val outCanon = limbs32Val outIn % p25519 ∧
      CoreExec c2Img 2 (c2FinishOutEvs fSign zInv outIn outCanon) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0e24#32 ∧ c'.regs.X2 = 0x0f78#32 := by
  obtain ⟨heA0, _, htA0, hpA0⟩ := c2_coreExec_of_sl_eq 0x0dd4 1 (c2A0SpOps 0x0dd4) c2A0Sp2_chk
    (c := c) (im := im) (inVals := []) hload hnt hnp hpc
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2A0SpOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heA0 htA0 hpA0
  rw [hpc, hsp, BitVec.zero_add, show (0x0dd4#32 : BitVec 32) + 2#32 = 0x0dd6#32 from rfl] at heA0
  obtain ⟨cCall1, hcCall1, heJ1⟩ := c2_jal_call 0x0dd6 .x1 120 2 0x0dd8#32 0x0e4e#32
    c2Frz2Jal_chk (by decide) (by decide) heA0 hload htA0 hpA0 rfl
  obtain ⟨c1, im1, heF1, hld1, ht1, hp1, hpc1, _, hsp1, _, _, _, hFrz1⟩ :=
    c2_fe_freeze_spec (c := cCall1) (sp := 0x0f78#32) (a0 := 0x0f78#32)
      hload (by rw [hcCall1]; exact htA0) (by rw [hcCall1]; exact hpA0)
      (by rw [hcCall1]) (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [hcCall1] at hpc1; dsimp only [setSReg, BioRegs.set] at hpc1
  rw [show (0x0dd8#32 : BitVec 32) &&& ~~~1#32 = 0x0dd8#32 from rfl] at hpc1
  rcases c1 with ⟨cpc1, ⟨ra1, csp1, x3_1, x4_1, x5_1, x6_1, x7_1, x8_1, x9_1, x10_1, x11_1, x12_1,
    x13_1, x14_1, x15_1⟩, x26_1, x27_1, ctr1, cpw1⟩
  dsimp only at ht1 hp1 hpc1 hsp1
  rcases ht1 with rfl; rcases hp1 with rfl; rcases hpc1 with rfl; rcases hsp1 with rfl
  obtain ⟨heCh, _, _, _⟩ := c2_sl_then 0x0dd8 5 c2CnegHeadOps c2CnegHead_chk (heJ1.trans heF1)
    hld1 rfl rfl rfl (inVals := [fSign])
    (by dsimp only [c2CnegHeadOps, SLBlockPre3, MiniPre3]; exact ⟨List.cons_ne_nil _ _,
      trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2CnegHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heCh
  rw [BitVec.zero_add, show (18 : Int64).toBitVec.setWidth 32 = 18#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0x0dd8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0de2#32 from rfl] at heCh
  let mask := fSign.sshiftRight 31
  obtain ⟨im2, x5_2, x7_2, x13_2, x14_2, heCn, hld2, hRw2, hx14_2, _⟩ :=
    c2_cneg_loop_exec 8 (by decide) (by decide) im1 0x0f78#32 18#32 x7_1 x13_1 x14_1
      hld1 (by decide) (by decide) (by decide)
  obtain ⟨heTop, hld3, _, _⟩ := c2_sl_then 0x0e02 3 c2CnegTopOps c2CnegTop_chk (heCh.trans heCn)
    hld2 rfl rfl rfl (inVals := [])
    (by dsimp only [c2CnegTopOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, c2_sp_stk 28 (by decide) (by decide), trivial⟩)
  dsimp only [c2CnegTopOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heTop hld3
  rw [show (0x0e02#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0e08#32 from rfl] at heTop
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at heTop hld3
  let im3 := im2.writeWord ((0x0f78#32 + 28#32).extractLsb' 2 10) ((x14_2 <<< 1).ushiftRight 1)
  obtain ⟨cCall2, hcCall2, heJ2⟩ := c2_jal_call 0x0e08 .x1 50 2 0x0e0a#32 0x0e3a#32
    c2Push2Jal_chk (by decide) (by decide) heTop hld3 rfl rfl rfl
  obtain ⟨c3, hePu, ht3, hp3, hpc3, _, hsp3, _, _⟩ :=
    c2_push_x16_spec (c := cCall2) (sp :=
      0x0f78#32) hld3 (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl)
      (by rw [hcCall2]) (by rw [hcCall2]; rfl) (by decide) (by decide)
  rw [hcCall2] at hpc3; dsimp only [setSReg, BioRegs.set] at hpc3
  rw [show (0x0e0a#32 : BitVec 32) &&& ~~~1#32 = 0x0e0a#32 from rfl] at hpc3
  obtain ⟨cCall3, hcCall3, heJ3⟩ := c2_jal_call 0x0e0a .x1 28 2 0x0e0c#32 0x0e26#32
    c2Pop2Jal_chk (by decide) (by decide) (heJ2.trans hePu) hld3 ht3 hp3 hpc3
  obtain ⟨c4, im4, hePo, hld4, ht4, hp4, hpc4, _, hsp4, _, _, hRw4, _⟩ :=
    c2_pop_x18_spec (c := cCall3) (sp := 0x0f78#32) (ws := outIn) hld3 (by rw [hcCall3]; exact ht3)
      (by rw [hcCall3]; exact hp3) (by rw [hcCall3]) (by rw [hcCall3]; exact hsp3) houtLen
      (by decide) (by decide) (by decide)
  rw [hcCall3] at hpc4; dsimp only [setSReg, BioRegs.set] at hpc4
  rw [show (0x0e0c#32 : BitVec 32) &&& ~~~1#32 = 0x0e0c#32 from rfl] at hpc4
  obtain ⟨heA3, _, htA3, hpA3⟩ := c2_sl_then 0x0e0c 1 (c2A0SpOps 0x0e0c) c2A0Sp3_chk
    (heJ3.trans hePo) hld4 ht4 hp4 hpc4 (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2A0SpOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heA3 htA3 hpA3
  rw [hpc4, hsp4, BitVec.zero_add, show (0x0e0c#32 : BitVec 32) + 2#32 = 0x0e0e#32 from rfl] at heA3
  obtain ⟨cCall4, hcCall4, heJ4⟩ := c2_jal_call 0x0e0e .x1 64 2 0x0e10#32 0x0e4e#32
    c2Frz3Jal_chk (by decide) (by decide) heA3 hld4 htA3 hpA3 rfl
  obtain ⟨c5, im5, heF2, hld5, ht5, hp5, hpc5, _, hsp5, _, _, _, hFrz2⟩ :=
    c2_fe_freeze_spec (c := cCall4) (sp := 0x0f78#32) (a0 := 0x0f78#32)
      hld4 (by rw [hcCall4]; exact htA3) (by rw [hcCall4]; exact hpA3)
      (by rw [hcCall4]) (by rw [hcCall4]; rfl) (by rw [hcCall4]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [hcCall4] at hpc5; dsimp only [setSReg, BioRegs.set] at hpc5
  rw [show (0x0e10#32 : BitVec 32) &&& ~~~1#32 = 0x0e10#32 from rfl] at hpc5
  rw [hRw4] at hFrz2
  rcases c5 with ⟨c5pc, ⟨c5r1, c5r2, c5r3, c5r4, c5r5, c5r6, c5r7, c5r8, c5r9, c5r10, c5r11,
    c5r12, c5r13, c5r14, c5r15⟩, c5x26, c5x27, c5tr, c5pw⟩
  dsimp only at ht5 hp5 hpc5 hsp5
  rcases ht5 with rfl; rcases hp5 with rfl; rcases hpc5 with rfl; rcases hsp5 with rfl
  obtain ⟨heOh, _, htOh, hpOh⟩ := c2_sl_then 0x0e10 2 c2OutHeadOps c2OutHead_chk
    (heJ4.trans heF2) hld5 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2OutHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heOh htOh hpOh
  rw [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0e10#32 : BitVec 32) + 2#32 + 2#32 = 0x0e14#32 from rfl] at heOh
  obtain ⟨c6, heOut, ht6, hp6, hpc6, hsp6⟩ := c2_push_loop_exec 0x0e14 2 0x0e1e (-10) .x14
    c2OutBody_chk c2OutBr_chk rfl (by decide) (by decide) (by decide) (Or.inr rfl)
    8 (by decide) (by decide)
    ⟨0x0e14#32, ⟨c5r1, 0x0f78#32, 0x0f78#32, c5r4, c5r5, 8#32, c5r7, c5r8, c5r9, c5r10, c5r11,
      c5r12, c5r13, c5r14, c5r15⟩, c5x26, c5x27, false, none⟩
    0x0f78#32 hld5 rfl rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨heAck, _, htAck, hpAck⟩ := c2_sl_then 0x0e22 1 c2AckOps c2Ack_chk
    (heOh.trans heOut) hld5 ht6 hp6 hpc6 (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2AckOps, evalSLBlock3, execMini3] at heAck htAck hpAck
  rw [hpc6, show (0x0e22#32 : BitVec 32) + 2#32 = 0x0e24#32 from rfl] at heAck
  let zInv := readWords im3 0x0f78#32 8
  let outCanon := readWords im5 0x0f78#32 8
  have hzLen : zInv.length = 8 := by dsimp only [zInv]; rw [readWords8_of_sp]; rfl
  have hoLen : outCanon.length = 8 := by dsimp only [outCanon]; rw [readWords8_of_sp]; rfl
  have hZInvVal : limbs32Val zInv =
      if fSign.toInt < 0 then 2 ^ 255 - 19 - limbs32Val (readWords im 0x0f78#32 8) % p25519
      else limbs32Val (readWords im 0x0f78#32 8) % p25519 := by
    have hdLt : limbs32Val (readWords im1 0x0f78#32 8) < p25519 := by
      rw [hFrz1]; exact Nat.mod_lt _ p25519_pos3
    have hMask : mask = if fSign.toInt < 0 then 0xffffffff#32 else 0#32 := by
      dsimp only [mask]; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight]
      have hlo := fSign.le_toInt; have hhi := fSign.toInt_lt
      by_cases h : fSign.toInt < 0
      · simp only [h, ↓reduceIte, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]
        have : fSign.toInt / ((2 ^ 31 : Nat) : Int) = -1 := by omega
        rw [Int.shiftRight_eq_div_pow, this]
      · simp only [h, ↓reduceIte, show (0#32 : BitVec 32).toInt = 0 from rfl]
        have : fSign.toInt / ((2 ^ 31 : Nat) : Int) = 0 := by omega
        rw [Int.shiftRight_eq_div_pow, this]
    have h3Eq : ∀ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32,
        readWords im2 0x0f78#32 8 = [w0, w1, w2, w3, w4, w5, w6, w7] →
        x14_2 = w7 →
        zInv = [w0, w1, w2, w3, w4, w5, w6, (w7 <<< 1).ushiftRight 1] := by
      intro w0 w1 w2 w3 w4 w5 w6 w7 hR hx
      dsimp only [zInv, im3]; rw [readWords8_of_sp]
      rw [readWords8_of_sp] at hR; simp only [List.cons.injEq] at hR
      have h0a : (0x0f78#32 : BitVec 32).extractLsb' 2 10 =
          (0x0f78#32 + BitVec.ofNat 32 0).extractLsb' 2 10 := rfl
      rw [h0a]
      simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same, hx]
      rw [← h0a]; simp only [hR]
    have hStrip : ∀ w : BitVec 32, ((w <<< 1).ushiftRight 1).toNat = w.toNat % 2 ^ 31 := by
      intro w; have hw := w.isLt
      have h1 : (w <<< 1).toNat = (w.toNat * 2) % 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
      have h2 : ((w <<< 1).ushiftRight 1).toNat = (w <<< 1).toNat / 2 := by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [h2, h1]; omega
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    have h256 : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← Nat.pow_add]
    rcases hR2 : readWords im2 0x0f78#32 8 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4,
      _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (have : (readWords im2 0x0f78#32 8).length = 8 := by rw [readWords8_of_sp]; rfl
                   rw [hR2] at this; simp at this)
    have hxW7 : x14_2 = w7 := by rw [hx14_2, ← hRw2, hR2]; rfl
    rw [h3Eq w0 w1 w2 w3 w4 w5 w6 w7 hR2 hxW7]
    by_cases hNeg : fSign.toInt < 0
    · simp only [hNeg, ↓reduceIte] at hMask ⊢
      dsimp only [mask] at hMask
      rw [hMask] at hRw2
      have hAr := cnegList_allones_arith (readWords im1 0x0f78#32 8) 18#32 (by decide)
      rcases hCl : cnegList 0xffffffff#32 (readWords im1 0x0f78#32 8) 18#32 with ⟨res, bEnd⟩
      rw [hCl] at hAr hRw2; dsimp only at hAr hRw2
      have hLen1 : (readWords im1 0x0f78#32 8).length = 8 := by rw [readWords8_of_sp]; rfl
      have hAr1 : bEnd.toNat ≤ 1 := hAr.1 (by intro h; rw [h] at hLen1; simp at hLen1)
      have hAr2 := hAr.2
      rw [hLen1, ← hRw2, hR2, hFrz1] at hAr2
      have hResSum : limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] =
          limbs32Val [w0, w1, w2, w3, w4, w5, w6, (w7 <<< 1).ushiftRight 1] +
            2 ^ 255 * (w7.toNat / 2 ^ 31) := by
        simp only [limbs32Val, Nat.mul_zero, Nat.add_zero, hStrip]
        have hM : ∀ c a b : Nat, c * (a + b) = c * a + c * b := Nat.mul_add
        have hW7 : w7.toNat = w7.toNat % 2 ^ 31 + 2 ^ 31 * (w7.toNat / 2 ^ 31) := by omega
        have h255' : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
          2 ^ 31)))))) = 2 ^ 255 := by
          simp only [← Nat.pow_add]
        grind
      have hLt255 : limbs32Val [w0, w1, w2, w3, w4, w5, w6, (w7 <<< 1).ushiftRight 1] < 2 ^ 255 :=
        by
        have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
        have hw4 := w4.isLt; have hw5 := w5.isLt; have hw6 := w6.isLt
        have hw7 : ((w7 <<< 1).ushiftRight 1).toNat < 2 ^ 31 := by
          rw [hStrip]; exact Nat.mod_lt _ (by decide)
        simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
        have hStep : ∀ {a b B : Nat}, a < 2 ^ 32 → b < B → a + 2 ^ 32 * b < 2 ^ 32 * B := by omega
        have h1 :=
          hStep hw0 (hStep hw1 (hStep hw2 (hStep hw3 (hStep hw4 (hStep hw5 (hStep hw6 hw7))))))
        simpa only [← Nat.pow_add] using h1
      have hBEnd0 : bEnd.toNat = 0 := by
        have h256' : 2 ^ (32 * 8) = 2 ^ 256 := rfl
        have h256_2 : 2 ^ 256 = 2 * 2 ^ 255 := by rw [← Nat.pow_succ']
        have hw7Lt : w7.toNat / 2 ^ 31 ≤ 1 := by have := w7.isLt; omega
        have h18 : (18#32 : BitVec 32).toNat = 18 := rfl
        have hP : p25519 = 2 ^ 255 - 19 := rfl
        have h19 : 19 < 2 ^ 255 := by
          have : 2 ^ 5 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by decide); omega
        omega
      have hW7Bit : w7.toNat / 2 ^ 31 = 1 := by
        have h256' : 2 ^ (32 * 8) = 2 ^ 256 := rfl
        have h256_2 : 2 ^ 256 = 2 * 2 ^ 255 := by rw [← Nat.pow_succ']
        have hw7Lt : w7.toNat / 2 ^ 31 ≤ 1 := by have := w7.isLt; omega
        have h18 : (18#32 : BitVec 32).toNat = 18 := rfl
        have hP : p25519 = 2 ^ 255 - 19 := rfl
        have h19 : 19 < 2 ^ 255 := by
          have : 2 ^ 5 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by decide); omega
        omega
      have h256' : 2 ^ (32 * 8) = 2 ^ 256 := rfl
      have h256_2 : 2 ^ 256 = 2 * 2 ^ 255 := by rw [← Nat.pow_succ']
      have h18 : (18#32 : BitVec 32).toNat = 18 := rfl
      omega
    · simp only [hNeg, ↓reduceIte] at hMask ⊢
      dsimp only [mask] at hMask
      rw [hMask, cnegList_zero_mask] at hRw2
      rw [← hRw2, hR2] at hdLt
      have hBit0 : w7.toNat < 2 ^ 31 := by
        by_cases h : w7.toNat < 2 ^ 31
        · exact h
        · exfalso
          have hGe : 2 ^ 255 ≤ limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] := by
            simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
            have h255' : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
              2 ^ 31)))))) = 2 ^ 255 := by
              simp only [← Nat.pow_add]
            have hGe1 : 2 ^ 31 ≤ w7.toNat := by omega
            have hGe2 := Nat.mul_le_mul_left (2 ^ 224) hGe1
            rw [h255] at hGe2
            have hEq : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
              w7.toNat)))))) = 2 ^ 224 * w7.toNat := by
              simp only [← Nat.mul_assoc, ← Nat.pow_add]
            omega
          have hP : p25519 = 2 ^ 255 - 19 := rfl
          omega
      have hw7Eq : (w7 <<< 1).ushiftRight 1 = w7 := by
        apply BitVec.eq_of_toNat_eq; rw [hStrip, Nat.mod_eq_of_lt hBit0]
      rw [hw7Eq, ← hR2, hRw2, hFrz1]
  refine ⟨zInv, outCanon, _, im5, hzLen, hoLen, hZInvVal, hFrz2, coreExec_castEvs heAck ?_,
    hld5, htAck, hpAck, rfl, hsp6⟩
  have h1 : ([(0x0dd4#32, .local)] ++ [(0x0dd6#32, .local)] : List (BitVec 32 × CommEvent)) =
      c2LocEvs [0x0dd4, 0x0dd6] := rfl
  have h2 : ([(0x0dd8#32, .pop 2 fSign), (0x0dda#32, .local), (0x0ddc#32, .local),
      (0x0dde#32, .local), (0x0de0#32, .local)] : List (BitVec 32 × CommEvent)) =
      [(0x0dd8#32, .pop 2 fSign)] ++ c2LocEvs [0x0dda, 0x0ddc, 0x0dde, 0x0de0] := rfl
  have h3 : ([(0x0e02#32, .local), (0x0e04#32, .local), (0x0e06#32, .local)] ++
      [(0x0e08#32, .local)] : List (BitVec 32 × CommEvent)) =
      c2LocEvs [0x0e02, 0x0e04, 0x0e06, 0x0e08] := rfl
  have h4 : ([(0x0e0c#32, .local)] ++ [(0x0e0e#32, .local)] : List (BitVec 32 × CommEvent)) =
      c2LocEvs [0x0e0c, 0x0e0e] := rfl
  have h5 : ([(0x0e10#32, .local), (0x0e12#32, .local)] : List (BitVec 32 × CommEvent)) =
      c2LocEvs [0x0e10, 0x0e12] := rfl
  simp only [c2FinishOutEvs, c2_push_flatMap_eq_out, zInv, outCanon, im3, List.append_assoc,
    append_head_eq h1, append_head_eq h3, append_head_eq h4, h2, h5]

public theorem c2_park_exec {c : BioCoreState} {im : Imem}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e24#32) : CorePark 2 c im :=
  corePark_jal_self c2Img 2 0x0e24 2 c2ParkJal_chk (by decide) hload hnt hnp hpc

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
