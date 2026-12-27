/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core1Ladder
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

private theorem c1_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c1Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c1Img 1 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 1 ops c im inVals
    CoreExec c1Img 1 evs c im c' im' ∧ c1Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c1Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c1Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c1Img 1 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h
  exact h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 :=
  heq ▸ h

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
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  rw [show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem bv32_ofNat_beq_zero_false {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n == 0#32) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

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
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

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

private theorem setSReg_x15 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x15 v = { c with regs := { c.regs with X15 := v } } := rfl

private theorem c1_sp_addr_loc (off : Nat) (ho : off ≤ 96) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f9c#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f9c#32 + BitVec.ofNat 32 off).toNat = 0x0f9c + off :=
    addr_add_toNat (a := 0x0f9c#32)
      (by simp only [show (0x0f9c#32 : BitVec 32).toNat = 3996 from rfl]; omega)
  exact ⟨by omega, by omega⟩

private theorem c1_sp_addr_stk (off : Nat) (ho : off ≤ 96) (hm : off % 4 = 0) :
    c1Img.isStackAddr (0x0f9c#32 + BitVec.ofNat 32 off) := by
  have h : (0x0f9c#32 + BitVec.ofNat 32 off).toNat = 0x0f9c + off :=
    addr_add_toNat (a := 0x0f9c#32)
      (by simp only [show (0x0f9c#32 : BitVec 32).toNat = 3996 from rfl]; omega)
  exact ⟨by dsimp only [c1Img]; omega, by omega, by omega⟩

private theorem c1_sp_loc (off : Nat) (ho : off ≤ 96) (hm : off % 4 = 0) :
    isLocalWordAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c1_sp_addr_loc off ho hm

private theorem c1_sp_stk (off : Nat) (ho : off ≤ 96) (hm : off % 4 = 0) :
    c1Img.isStackAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
  rw [int64_ofNat_setWidth off (by omega)]; exact c1_sp_addr_stk off ho hm

private theorem c1_sl_then (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c1Img.decodeSLBlock pc n = some ops)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {inVals : List (BitVec 32)}
    (he0 : CoreExec c1Img 1 evs0 c0 im0 c1 im1)
    (hload : c1Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 c1Img 1 ops c1 im1 inVals) :
    let res := evalSLBlock3 1 ops c1 im1 inVals
    CoreExec c1Img 1 (evs0 ++ res.2.2.2) c0 im0 res.1 res.2.1 ∧
      c1Img.Loaded res.2.1 ∧ res.1.trapped = false ∧ res.1.pendingWb = none := by
  obtain ⟨he1, hld1, ht1, hp1⟩ :=
    c1_coreExec_of_sl_eq pc n ops hdec (c := c1) (im := im1) (inVals := inVals)
      hload hnt hnp hpc hpre
  exact ⟨he0.trans he1, hld1, ht1, hp1⟩

private theorem c1_jal_call (pc : Nat) (rd : Kraken.RISCV.Reg) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32) (hchk : c1Img.checkJalAt pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c1Img 1 evs0 c0 im0 c1 im1)
    (hload : c1Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    ∃ c2, c2 = { setSReg c1 rd link with pc := tgt } ∧
      CoreExec c1Img 1 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0 c2 im1 :=
  ⟨_, rfl,
    he0.trans (coreExec_jal_tgt c1Img 1 pc rd ofs sz link tgt hchk hlink htgt hload hnt hnp hpc)⟩

private theorem c1_branch_then (pc funct3 : Nat) (rs1 rs2 : Kraken.RISCV.Reg) (imm : Int64)
    (sz : Nat) (tgt fall : BitVec 32)
    (hchk : c1Img.checkBranchAt pc funct3 rs1 rs2 imm sz = true)
    (htgt : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (he0 : CoreExec c1Img 1 evs0 c0 im0 c1 im1)
    (hload : c1Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc) :
    CoreExec c1Img 1 (evs0 ++ [(BitVec.ofNat 32 pc, CommEvent.local)]) c0 im0
      { c1 with pc := if branchTaken funct3 (getSReg c1 rs1) (getSReg c1 rs2) then tgt else
        fall } im1 :=
  he0.trans (coreExec_branch_tgt c1Img 1 pc funct3 rs1 rs2 imm sz tgt fall hchk htgt hfall hload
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
    (h1 : off1 ≤ 96) (h2 : off2 ≤ 96) (hm1 : off1 % 4 = 0) (hm2 : off2 % 4 = 0)
    (hne : off1 ≠ off2) :
    (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 off1).extractLsb' 2 10) v).readWord
      ((0x0f9c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) =
      im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  have ha : (0x0f9c#32 + BitVec.ofNat 32 off1).toNat = 3996 + off1 :=
    addr_add_toNat (a := 0x0f9c#32)
      (by simp only [show (0x0f9c#32 : BitVec 32).toNat = 3996 from rfl]; omega)
  have hb : (0x0f9c#32 + BitVec.ofNat 32 off2).toNat = 3996 + off2 :=
    addr_add_toNat (a := 0x0f9c#32)
      (by simp only [show (0x0f9c#32 : BitVec 32).toNat = 3996 from rfl]; omega)
  rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), ha, hb] at h
  omega

private theorem readWords_write_outside_sp (im : Imem) (base : BitVec 32) (off : Nat) (v : BitVec
    32)
    (hBase : base = 0x0f9c#32 ∨ base = 0x0f9c#32 + 32#32 ∨ base = 0x0f9c#32 + 64#32)
    (ho : off ≤ 96) (hm : off % 4 = 0)
    (hOut : 3996 + off < base.toNat ∨ base.toNat + 32 ≤ 3996 + off) :
    readWords (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) v) base 8 =
      readWords im base 8 := by
  have hbHi : base.toNat + 32 ≤ 0x1000 := by
    rcases hBase with rfl | rfl | rfl <;> decide
  have hbAl : base.toNat % 4 = 0 := by
    rcases hBase with rfl | rfl | rfl <;> decide
  apply readWords_eq_of_agreeOutside (lo := (3996 + off) / 4) (hi := (3996 + off) / 4 + 1)
  · intro idx hOutIdx
    apply WordMem.readWord_writeWord_ne
    intro heq
    have h := congrArg BitVec.toNat heq
    have ha : (0x0f9c#32 + BitVec.ofNat 32 off).toNat = 3996 + off :=
      addr_add_toNat (a := 0x0f9c#32)
        (by simp only [show (0x0f9c#32 : BitVec 32).toNat = 3996 from rfl]; omega)
    rw [addr_wordIdx_toNat (by omega), ha] at h
    omega
  · exact hbHi
  · exact hbAl
  · omega


private noncomputable def c1MaskPopOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c28, .fifoPop .x12 1, 4)]

private noncomputable def c1LoopDecOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ef4, .lw .x13 .x2 96, 2), (0x0ef6, .imm .addi .x13 .x13 (-1), 4),
   (0x0efa, .sw .x13 .x2 96, 2)]

private theorem c1MaskPop_chk : c1Img.decodeSLBlock 0x0c28 1 = some c1MaskPopOps := rfl
private theorem c1LoopDec_chk : c1Img.decodeSLBlock 0x0ef4 3 = some c1LoopDecOps := rfl
private theorem c1LoopBr_chk : c1Img.checkBranchAt 0x0efc 1 .x13 .x0 (-724) 4 = true := rfl

public theorem c1_ladder_round_exec {im : Imem} {c : BioCoreState} {iter : Nat}
    {mask : BitVec 32} {x2W z3W aW cbW t2W eW : List (BitVec 32)}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0c28#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hIterPos : 1 ≤ iter) (hIterLe : iter ≤ 255)
    (hIterMem : im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 iter) :
    let x3W := readWords im 0x0f9c#32 8
    let z2W := readWords im (0x0f9c#32 + 32#32) 8
    let x3New := List.ofFn fun i : Fin 8 =>
      x3W.getD i.1 0#32 ^^^ ((x2W.getD i.1 0#32 ^^^ x3W.getD i.1 0#32) &&& mask)
    let z2New := List.ofFn fun i : Fin 8 =>
      z2W.getD i.1 0#32 ^^^ ((z3W.getD i.1 0#32 ^^^ z2W.getD i.1 0#32) &&& mask)
    let z3New := List.ofFn fun i : Fin 8 =>
      z3W.getD i.1 0#32 ^^^ ((z3W.getD i.1 0#32 ^^^ z2W.getD i.1 0#32) &&& mask)
    ∃ daW c' im',
      daW.length = 8 ∧
      limbs32Val daW % p25519 =
        (limbs32Val (List.ofFn fun i : Fin 8 => aW.getD i.1 0#32) *
          (limbs32Val x3New + (p25519 - limbs32Val z3New % p25519))) % p25519 ∧
      CoreExec c1Img 1 (c1LadderRoundEvs mask x3W x2W x3New z2W z3W z2New aW daW cbW t2W eW)
        c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if iter = 1 then 0x0f00#32 else 0x0c28#32) ∧
      c'.regs.X2 = 0x0f9c#32 ∧
      im'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter - 1) ∧
      limbs32Val (readWords im' 0x0f9c#32 8) % p25519 =
        ((limbs32Val daW + limbs32Val (List.ofFn fun i : Fin 8 => cbW.getD i.1 0#32)) *
         (limbs32Val daW + limbs32Val (List.ofFn fun i : Fin 8 => cbW.getD i.1 0#32))) % p25519 ∧
      limbs32Val (readWords im' (0x0f9c#32 + 32#32) 8) % p25519 =
        (limbs32Val (List.ofFn fun i : Fin 8 => t2W.getD i.1 0#32) *
         limbs32Val (List.ofFn fun i : Fin 8 => eW.getD i.1 0#32)) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heM, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0c28 1 c1MaskPopOps c1MaskPop_chk
    (c := ⟨0x0c28#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [mask]) hload rfl rfl rfl
    (by dsimp only [c1MaskPopOps, SLBlockPre3, MiniPre3]; exact ⟨List.cons_ne_nil _ _, trivial⟩)
  dsimp only [c1MaskPopOps, evalSLBlock3, execMini3, setSReg, BioRegs.set,
    List.headD, List.tail] at heM
  rw [show (0x0c28#32 : BitVec 32) + 4#32 = 0x0c2c#32 from rfl] at heM
  obtain ⟨c1, im1, heP0x, hld1, ht1, hp1, hpc1, hsp1, h12_1, hX3_1, hZ2_1, hIt1⟩ :=
    c1_p0x_all8_exec (c := ⟨0x0c2c#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
      x13, x14, x15⟩, x26, x27, false, none⟩)
      (x2_0 := x2W.getD 0 0#32) (x2_1 := x2W.getD 1 0#32)
      (x2_2 := x2W.getD 2 0#32) (x2_3 := x2W.getD 3 0#32) (x2_4 := x2W.getD 4 0#32)
      (x2_5 := x2W.getD 5 0#32) (x2_6 := x2W.getD 6 0#32) (x2_7 := x2W.getD 7 0#32)
      hload rfl rfl rfl rfl
  obtain ⟨c2, heP0z, ht2, hp2, hpc2, hsp2, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ :=
    c1_p0z_all8_exec (z3_0 := z3W.getD 0 0#32) (z3_1 := z3W.getD 1 0#32)
      (z3_2 := z3W.getD 2 0#32) (z3_3 := z3W.getD 3 0#32) (z3_4 := z3W.getD 4 0#32)
      (z3_5 := z3W.getD 5 0#32) (z3_6 := z3W.getD 6 0#32) (z3_7 := z3W.getD 7 0#32)
      hld1 ht1 hp1 hpc1 hsp1
  obtain ⟨c3, im3, heD, hld3, ht3, hp3, hpc3, hsp3, h12_3, _, _, hIt3, hModD⟩ :=
    c1_d_phase_exec (a0 := aW.getD 0 0#32) (a1 := aW.getD 1 0#32)
      (a2 := aW.getD 2 0#32) (a3 := aW.getD 3 0#32) (a4 := aW.getD 4 0#32)
      (a5 := aW.getD 5 0#32) (a6 := aW.getD 6 0#32) (a7 := aW.getD 7 0#32)
      hld1 ht2 hp2 hpc2 hsp2
  let daW := readWords im3 (0x0f9c#32 + 64#32) 8
  obtain ⟨c4, im4, heDacb, hld4, ht4, hp4, hpc4, hsp4, hIt4, hModX3, hModZ2⟩ :=
    c1_dacb_phase_exec
      (cb0 := cbW.getD 0 0#32) (cb1 := cbW.getD 1 0#32) (cb2 := cbW.getD 2 0#32)
      (cb3 := cbW.getD 3 0#32) (cb4 := cbW.getD 4 0#32) (cb5 := cbW.getD 5 0#32)
      (cb6 := cbW.getD 6 0#32) (cb7 := cbW.getD 7 0#32)
      (t2_0 := t2W.getD 0 0#32) (t2_1 := t2W.getD 1 0#32) (t2_2 := t2W.getD 2 0#32)
      (t2_3 := t2W.getD 3 0#32) (t2_4 := t2W.getD 4 0#32) (t2_5 := t2W.getD 5 0#32)
      (t2_6 := t2W.getD 6 0#32) (t2_7 := t2W.getD 7 0#32)
      (e0 := eW.getD 0 0#32) (e1 := eW.getD 1 0#32) (e2 := eW.getD 2 0#32)
      (e3 := eW.getD 3 0#32) (e4 := eW.getD 4 0#32) (e5 := eW.getD 5 0#32)
      (e6 := eW.getD 6 0#32) (e7 := eW.getD 7 0#32)
      hld3 ht3 hp3 hpc3 hsp3 h12_3
  rcases c4 with ⟨c4pc, ⟨c4r1, c4r2, c4r3, c4r4, c4r5, c4r6, c4r7, c4r8, c4r9, c4r10, c4r11,
    c4r12, c4r13, c4r14, c4r15⟩, c4x26, c4x27, c4tr, c4pw⟩
  dsimp only at ht4 hp4 hpc4 hsp4
  rcases ht4 with rfl; rcases hp4 with rfl; rcases hpc4 with rfl; rcases hsp4 with rfl
  obtain ⟨heDec, hld5, _, _⟩ := c1_coreExec_of_sl_eq 0x0ef4 3 c1LoopDecOps c1LoopDec_chk
    (c := ⟨0x0ef4#32, ⟨c4r1, 0x0f9c#32, c4r3, c4r4, c4r5, c4r6, c4r7, c4r8, c4r9, c4r10, c4r11,
      c4r12, c4r13, c4r14, c4r15⟩, c4x26, c4x27, false, none⟩) (im := im4) (inVals := [])
    hld4 rfl rfl rfl
    (by dsimp only [c1LoopDecOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 96 (by decide) (by decide), trivial,
          c1_sp_stk 96 (by decide) (by decide), trivial⟩)
  dsimp only [c1LoopDecOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDec hld5
  rw [show (0x0ef4#32 : BitVec 32) + 2#32 + 4#32 + 2#32 = 0x0efc#32 from rfl] at heDec
  rw [show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    hIt4, hIt3, hIt1, hIterMem, bv32_sub_one_eq_ofNat hIterPos (by omega)] at heDec hld5
  let im5 := im4.writeWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) (BitVec.ofNat 32 (iter - 1))
  have hBr :=
    heDec.trans (coreExec_branch_tgt c1Img 1 0x0efc 1 .x13 .x0 (-724) 4 0x0c28#32 0x0f00#32
    c1LoopBr_chk (by decide) (by decide) hld5 rfl rfl rfl)
  simp only [branchTaken, getSReg, BioRegs.get] at hBr
  have hBrPc : (if (BitVec.ofNat 32 (iter - 1) != 0#32) = true then 0x0c28#32 else 0x0f00#32) =
      if iter = 1 then 0x0f00#32 else 0x0c28#32 := by
    by_cases h1 : iter = 1
    · subst h1; decide
    · rw [bv32_ofNat_bne_zero (by omega) (by omega)]; simp [h1]
  rw [hBrPc] at hBr
  have hRwX3_5 : readWords im5 0x0f9c#32 8 = readWords im4 0x0f9c#32 8 :=
    readWords_write_outside_sp im4 0x0f9c#32 96 _ (Or.inl rfl) (by decide) (by decide)
      (Or.inr (by decide))
  have hRwZ2_5 : readWords im5 (0x0f9c#32 + 32#32) 8 = readWords im4 (0x0f9c#32 + 32#32) 8 :=
    readWords_write_outside_sp im4 (0x0f9c#32 + 32#32) 96 _ (Or.inr (Or.inl rfl)) (by decide)
      (by decide) (Or.inr (by decide))
  have hList8 : ∀ (f : Fin 8 → BitVec 32), List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := fun _ => rfl
  have hX3NewEq : (List.ofFn fun i : Fin 8 => (readWords im 0x0f9c#32 8).getD i.1 0#32 ^^^
      ((x2W.getD i.1 0#32 ^^^ (readWords im 0x0f9c#32 8).getD i.1 0#32) &&& mask)) =
      readWords im1 0x0f9c#32 8 := by rw [hX3_1]; rfl
  have hZ3NewEq : (List.ofFn fun i : Fin 8 => z3W.getD i.1 0#32 ^^^
      ((z3W.getD i.1 0#32 ^^^ (readWords im (0x0f9c#32 + 32#32) 8).getD i.1 0#32) &&& mask)) =
      [c2.regs.X10, c2.regs.X11, c2.regs.X3, c2.regs.X4, c2.regs.X5, c2.regs.X6, c2.regs.X7,
       c2.eventMask] := by
    rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hZ2_1, h12_1]; rfl
  have hDaLen : daW.length = 8 := by dsimp only [daW]; rw [readWords8_of_sp]; rfl
  have heAll := ((((heM.trans heP0x).trans heP0z).trans heD).trans heDacb).trans hBr
  refine ⟨daW, _, im5, hDaLen, ?_, coreExec_castEvs heAll ?_, hld5, rfl, rfl, rfl, rfl,
    WordMem.readWord_writeWord_same im4 _ _, ?_, ?_⟩
  · rw [hList8, hX3NewEq, hZ3NewEq]; exact hModD
  · have hX3n : ∀ i : Nat, i < 8 →
        (List.ofFn fun j : Fin 8 => (readWords im 0x0f9c#32 8).getD j.1 0#32 ^^^
          ((x2W.getD j.1 0#32 ^^^ (readWords im 0x0f9c#32 8).getD j.1 0#32) &&& mask)).getD i 0#32 =
        (readWords im 0x0f9c#32 8).getD i 0#32 ^^^
          ((x2W.getD i 0#32 ^^^ (readWords im 0x0f9c#32 8).getD i 0#32) &&& mask) := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hZ2n : ∀ i : Nat, i < 8 →
        (List.ofFn fun j : Fin 8 => (readWords im (0x0f9c#32 + 32#32) 8).getD j.1 0#32 ^^^
          ((z3W.getD j.1 0#32 ^^^ (readWords im (0x0f9c#32 +
            32#32) 8).getD j.1 0#32) &&& mask)).getD i 0#32 =
        (readWords im (0x0f9c#32 + 32#32) 8).getD i 0#32 ^^^
          ((z3W.getD i 0#32 ^^^ (readWords im (0x0f9c#32 + 32#32) 8).getD i 0#32) &&& mask) := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hDecEvs : ([(0x0ef4#32, .local), (0x0ef6#32, .local), (0x0efa#32, .local)] ++
        [(0x0efc#32, .local)] : List (BitVec 32 × CommEvent)) =
        c1LocEvs [0x0ef4, 0x0ef6, 0x0efa, 0x0efc] := rfl
    have hX3n0 := hX3n 0 (by decide); have hX3n1 := hX3n 1 (by decide)
    have hX3n2 := hX3n 2 (by decide); have hX3n3 := hX3n 3 (by decide)
    have hX3n4 := hX3n 4 (by decide); have hX3n5 := hX3n 5 (by decide)
    have hX3n6 := hX3n 6 (by decide); have hX3n7 := hX3n 7 (by decide)
    have hZ2n0 := hZ2n 0 (by decide); have hZ2n1 := hZ2n 1 (by decide)
    have hZ2n2 := hZ2n 2 (by decide); have hZ2n3 := hZ2n 3 (by decide)
    have hZ2n4 := hZ2n 4 (by decide); have hZ2n5 := hZ2n 5 (by decide)
    have hZ2n6 := hZ2n 6 (by decide); have hZ2n7 := hZ2n 7 (by decide)
    dsimp only [c1LadderRoundEvs, daW]
    rw [hDecEvs, hZ2_1, h12_1, hX3n0, hX3n1, hX3n2, hX3n3, hX3n4, hX3n5, hX3n6, hX3n7,
      hZ2n0, hZ2n1, hZ2n2, hZ2n3, hZ2n4, hZ2n5, hZ2n6, hZ2n7]
    dsimp only
    simp only [List.append_assoc]
  · rw [hRwX3_5, hList8]; exact hModX3
  · rw [hRwZ2_5, hList8, hList8]; exact hModZ2

/-! ## 6. Core 1 Final Swap (`0x0f00` → `0x0f26`) and SafeGCD Loop (`0x0f26` → `0x0f58`) -/

private noncomputable def c1FswHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f00, .fifoPop .x12 1, 2), (0x0f02, .bin .add .x10 .x0 .x2, 2),
   (0x0f04, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1FpushBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f06, .lw .x13 .x10 0, 2), (0x0f08, .fifoPush 0 .x13, 2),
   (0x0f0a, .fifoPop .x14 1, 2), (0x0f0c, .imm .addi .x10 .x10 4, 2),
   (0x0f0e, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1FswMidOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f12, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1FswZBody1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0f14, .lw .x13 .x10 0, 2), (0x0f16, .fifoPop .x14 3, 2),
   (0x0f18, .bin .xor .x14 .x14 .x13, 2), (0x0f1a, .bin .and .x14 .x14 .x12, 2)]

private noncomputable def c1FswZBody2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0f1c, .bin .xor .x13 .x13 .x14, 2), (0x0f1e, .fifoPush 2 .x13, 2),
   (0x0f20, .imm .addi .x10 .x10 4, 2), (0x0f22, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1SgInitOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f26, .imm .addi .x10 .x0 (-1), 2), (0x0f28, .imm .addi .x11 .x0 (-19), 2),
   (0x0f2a, .fifoPop .x12 1, 2), (0x0f2c, .imm .addi .x13 .x0 20, 2),
   (0x0f2e, .sw .x13 .x2 4, 2)]

private noncomputable def c1SgHeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f30, .lw .x13 .x2 4, 2), (0x0f32, .imm .addi .x13 .x13 (-1), 2),
   (0x0f34, .sw .x13 .x2 4, 2), (0x0f36, .imm .addi .x7 .x0 15, 2)]

private noncomputable def c1SgK10Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0f3a, .imm .addi .x7 .x0 10, 2)]

private noncomputable def c1SgUvOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f3e, .fifoPush 2 .x8, 2), (0x0f40, .fifoPush 2 .x9, 2),
   (0x0f42, .fifoPush 0 .x8, 2), (0x0f44, .fifoPush 0 .x9, 2),
   (0x0f46, .lw .x13 .x2 4, 2)]

private noncomputable def c1SgQrOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0f4a, .fifoPush 2 .x5, 2), (0x0f4c, .fifoPush 2 .x6, 2),
   (0x0f4e, .fifoPush 0 .x5, 2), (0x0f50, .fifoPush 0 .x6, 2),
   (0x0f52, .fifoPop .x11 1, 2), (0x0f54, .fifoPop .x12 1, 2)]

private theorem c1FswHead_chk : c1Img.decodeSLBlock 0x0f00 3 = some c1FswHeadOps := rfl
private theorem c1FpushBody_chk : c1Img.decodeSLBlock 0x0f06 5 = some c1FpushBodyOps := rfl
private theorem c1FpushBr_chk : c1Img.checkBranchAt 0x0f10 1 .x11 .x0 (-10) 2 = true := rfl
private theorem c1FswMid_chk : c1Img.decodeSLBlock 0x0f12 1 = some c1FswMidOps := rfl
private theorem c1FswZ1_chk : c1Img.decodeSLBlock 0x0f14 4 = some c1FswZBody1Ops := rfl
private theorem c1FswZ2_chk : c1Img.decodeSLBlock 0x0f1c 4 = some c1FswZBody2Ops := rfl
private theorem c1FswZBr_chk : c1Img.checkBranchAt 0x0f24 1 .x11 .x0 (-16) 2 = true := rfl
private theorem c1SgInit_chk : c1Img.decodeSLBlock 0x0f26 5 = some c1SgInitOps := rfl
private theorem c1SgHead_chk : c1Img.decodeSLBlock 0x0f30 4 = some c1SgHeadOps := rfl
private theorem c1SgK10Br_chk : c1Img.checkBranchAt 0x0f38 1 .x13 .x0 4 2 = true := rfl
private theorem c1SgK10_chk : c1Img.decodeSLBlock 0x0f3a 1 = some c1SgK10Ops := rfl
private theorem c1SgJal_chk : c1Img.checkJalAt 0x0f3c .x1 (-896) 2 = true := rfl
private theorem c1SgUv_chk : c1Img.decodeSLBlock 0x0f3e 5 = some c1SgUvOps := rfl
private theorem c1SgDoneBr_chk : c1Img.checkBranchAt 0x0f48 0 .x13 .x0 16 2 = true := rfl
private theorem c1SgQr_chk : c1Img.decodeSLBlock 0x0f4a 6 = some c1SgQrOps := rfl
private theorem c1SgBackJal_chk : c1Img.checkJalAt 0x0f56 .x0 (-38) 2 = true := rfl
private theorem c1ParkJal_chk : c1Img.checkJalAt 0x0f58 .x0 0 2 = true := rfl

private theorem c1_fpush_loop_exec {im : Imem} {ra sp x3 x4 x5 x6 x7 x8 x9 x12 x15 x26 x27 : BitVec
    32} :
    ∀ (ws : List (BitVec 32)), ws ≠ [] → ws.length ≤ 8 →
      ∀ (ptr x13 x14 : BitVec 32),
        c1Img.Loaded im → ptr.toNat + 4 * ws.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ x13' x14',
          CoreExec c1Img 1 (c1FpushLoopEvs (readWords im ptr ws.length) ws)
            ⟨0x0f06#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, BitVec.ofNat 32 ws.length,
              x12, x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0f12#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * ws.length),
              0#32, x12, x13', x14', x15⟩, x26, x27, false, none⟩ im := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    intro _ hLen ptr x13 x14 hload hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    obtain ⟨heB, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0f06 5 c1FpushBodyOps c1FpushBody_chk
      (c := ⟨0x0f06#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr,
        BitVec.ofNat 32 (rest.length + 1), x12, x13, x14, x15⟩, x26, x27, false, none⟩)
      (im := im) (inVals := [w]) hload rfl rfl rfl
      (by dsimp only [c1FpushBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
    dsimp only [c1FpushBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      show (0x0f06#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f10#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega),
      Nat.succ_sub_one] at heB
    have heBr :=
      heB.trans (coreExec_branch_tgt c1Img 1 0x0f10 1 .x11 .x0 (-10) 2 0x0f06#32 0x0f12#32
      c1FpushBr_chk (by decide) (by decide) hload rfl rfl rfl)
    simp only [branchTaken, getSReg, BioRegs.get] at heBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr
      refine ⟨im.readWord (ptr.extractLsb' 2 10), w, coreExec_castEvs heBr ?_⟩
      simp only [List.length_nil, readWords, c1FpushLoopEvs, List.cons_append, List.nil_append]
    | cons w2 rest2 =>
      have hne : (w2 :: rest2) ≠ [] := List.cons_ne_nil _ _
      simp only [List.length_cons] at hLen hHi heBr ⊢
      simp only [bv32_ofNat_bne_zero (n := rest2.length + 1) (by omega) (by omega),
        ↓reduceIte] at heBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨x13', x14', heR⟩ := ih hne (by simp only [List.length_cons]; omega)
        (ptr + 4#32) (im.readWord (ptr.extractLsb' 2 10)) w hload
        (by simp only [List.length_cons]; omega) (by omega)
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * ((w2 :: rest2).length + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [hpEnd] at heR
      refine ⟨x13', x14', coreExec_castEvs (heBr.trans heR) ?_⟩
      simp only [List.length_cons, readWords, c1FpushLoopEvs, List.cons_append, List.nil_append]

private theorem c1_fsw_z_loop_exec {im : Imem} {ra sp x3 x4 x5 x6 x7 x8 x9 mask x15 x26 x27 :
    BitVec 32} :
    ∀ (ws : List (BitVec 32)), ws ≠ [] → ws.length ≤ 8 →
      ∀ (ptr x13 x14 : BitVec 32),
        c1Img.Loaded im → ptr.toNat + 4 * ws.length ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ x13' x14',
          CoreExec c1Img 1
            (c1FswZLoopEvs ws (List.zipWith (fun z2i z3i => z2i ^^^ ((z3i ^^^ z2i) &&& mask))
              (readWords im ptr ws.length) ws))
            ⟨0x0f14#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, BitVec.ofNat 32 ws.length,
              mask, x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0f26#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * ws.length),
              0#32, mask, x13', x14', x15⟩, x26, x27, false, none⟩ im := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    intro _ hLen ptr x13 x14 hload hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    obtain ⟨he1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0f14 4 c1FswZBody1Ops c1FswZ1_chk
      (c := ⟨0x0f14#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr,
        BitVec.ofNat 32 (rest.length + 1), mask, x13, x14, x15⟩, x26, x27, false, none⟩)
      (im := im) (inVals := [w]) hload rfl rfl rfl
      (by dsimp only [c1FswZBody1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨hLoc, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
    dsimp only [c1FswZBody1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (0x0f14#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f1c#32 from rfl] at he1
    obtain ⟨he12, _, _, _⟩ := c1_sl_then 0x0f1c 4 c1FswZBody2Ops c1FswZ2_chk he1 hload rfl rfl rfl
      (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
    dsimp only [c1FswZBody2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at he12
    simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      show (0x0f1c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f24#32 from rfl,
      bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega), Nat.succ_sub_one] at he12
    have heBr :=
      he12.trans (coreExec_branch_tgt c1Img 1 0x0f24 1 .x11 .x0 (-16) 2 0x0f14#32 0x0f26#32
      c1FswZBr_chk (by decide) (by decide) hload rfl rfl rfl)
    simp only [branchTaken, getSReg, BioRegs.get] at heBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr
      refine ⟨_, _, coreExec_castEvs heBr ?_⟩
      simp only [List.length_nil, readWords, List.zipWith, c1FswZLoopEvs, List.cons_append,
        List.nil_append]
    | cons w2 rest2 =>
      have hne : (w2 :: rest2) ≠ [] := List.cons_ne_nil _ _
      simp only [List.length_cons] at hLen hHi heBr ⊢
      simp only [bv32_ofNat_bne_zero (n := rest2.length + 1) (by omega) (by omega),
        ↓reduceIte] at heBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨x13', x14', heR⟩ := ih hne (by simp only [List.length_cons]; omega)
        (ptr + 4#32) _ _ hload (by simp only [List.length_cons]; omega) (by omega)
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * ((w2 :: rest2).length + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [hpEnd] at heR
      refine ⟨x13', x14', coreExec_castEvs (heBr.trans heR) ?_⟩
      simp only [List.length_cons, readWords, List.zipWith, c1FswZLoopEvs, List.cons_append,
        List.nil_append]

public theorem c1_final_swap_exec {im : Imem} {c : BioCoreState}
    {finalMask : BitVec 32} {x2W z3W : List (BitVec 32)}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f00#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hx2Len : x2W.length = 8) (hz3Len : z3W.length = 8) :
    let x3W := readWords im 0x0f9c#32 8
    let z2W := readWords im (0x0f9c#32 + 32#32) 8
    let z2Fin := List.zipWith (fun z2i z3i => z2i ^^^ ((z3i ^^^ z2i) &&& finalMask)) z2W z3W
    ∃ c',
      CoreExec c1Img 1 (c1FinalSwapEvs finalMask x3W x2W z3W z2Fin) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f26#32 ∧ c'.regs.X2 = 0x0f9c#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0f00 3 c1FswHeadOps c1FswHead_chk
    (c := ⟨0x0f00#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [finalMask]) hload rfl rfl rfl
    (by dsimp only [c1FswHeadOps, SLBlockPre3, MiniPre3]; exact ⟨List.cons_ne_nil _ _, trivial,
      trivial, trivial⟩)
  dsimp only [c1FswHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH
  rw [BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0f00#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0f06#32 from rfl] at heH
  have hx2Ne : x2W ≠ [] := by intro h; rw [h] at hx2Len; simp at hx2Len
  have hz3Ne : z3W ≠ [] := by intro h; rw [h] at hz3Len; simp at hz3Len
  obtain ⟨x13a, x14a, heL1⟩ := c1_fpush_loop_exec (im := im) x2W hx2Ne (by omega)
    0x0f9c#32 x13 x14 hload (by rw [hx2Len]; decide) (by decide)
  rw [hx2Len] at heL1
  have heHL1 := heH.trans heL1
  obtain ⟨heM, _, _, _⟩ := c1_sl_then 0x0f12 1 c1FswMidOps c1FswMid_chk heHL1 hload rfl rfl rfl
    (inVals := []) (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1FswMidOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heM
  rw [show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, BitVec.zero_add,
    show (0x0f12#32 : BitVec 32) + 2#32 = 0x0f14#32 from rfl] at heM
  obtain ⟨x13b, x14b, heL2⟩ := c1_fsw_z_loop_exec (im := im) z3W hz3Ne (by omega)
    (0x0f9c#32 + 32#32) x13a x14a hload (by rw [hz3Len]; decide) (by decide)
  rw [hz3Len] at heL2
  have heAll := heM.trans heL2
  refine ⟨_, coreExec_castEvs heAll ?_, rfl, rfl, rfl, rfl⟩
  simp only [c1FinalSwapEvs, List.cons_append, List.nil_append, List.append_assoc]

public theorem c1_sg_init_exec {im : Imem} {c : BioCoreState} {g0 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f26#32) (hsp : c.regs.X2 = 0x0f9c#32) :
    ∃ c' im',
      CoreExec c1Img 1 (c1SgInitEvs g0) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f30#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      c'.regs.X10 = BitVec.ofInt 32 (-1) ∧
      c'.regs.X11 = BitVec.ofInt 32 (-19) ∧
      c'.regs.X12 = g0 ∧
      im'.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 20#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he, hld', _, _⟩ := c1_coreExec_of_sl_eq 0x0f26 5 c1SgInitOps c1SgInit_chk
    (c := ⟨0x0f26#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [g0]) hload rfl rfl rfl
    (by dsimp only [c1SgInitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, List.cons_ne_nil _ _, trivial,
          c1_sp_stk 4 (by decide) (by decide), trivial⟩)
  dsimp only [c1SgInitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he hld'
  rw [show (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) from rfl,
    show (-19 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-19) from rfl,
    show (0x0f26#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f30#32 from rfl] at he
  rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl] at he hld'
  simp only [BitVec.zero_add] at he hld'
  exact ⟨_, _, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    WordMem.readWord_writeWord_same im _ 20#32⟩

public theorem c1_sg_round_full_exec {im : Imem} {c : BioCoreState} {rem : Nat}
    {m f g : Int} {f0' g0' : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f30#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ 19)
    (hIterMem : im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 (rem + 1))
    (hmEq : c.regs.X10 = BitVec.ofInt 32 m)
    (hmlo : -(2 ^ 30 : Int) + 30 ≤ m) (hmhi : m ≤ (2 ^ 30 : Int) - 30)
    (hf0 : (c.regs.X11.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (c.regs.X12.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int)) :
    let (d', _, _, mat) := divstep2Iter 30 (-(2 * m + 1)) f g
    let m' := (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).m
    ∃ c' im',
      CoreExec c1Img 1 (c1SgRoundFullEvs (BitVec.ofInt 32 mat.u) (BitVec.ofInt 32 mat.v)
        (BitVec.ofInt 32 mat.q) (BitVec.ofInt 32 mat.r) f0' g0') c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f30#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      im'.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 rem ∧
      -(2 * m' + 1) = d' ∧
      c'.regs.X10 = BitVec.ofInt 32 m' ∧
      c'.regs.X11 = f0' ∧ c'.regs.X12 = g0' ∧
      (BitVec.ofInt 32 mat.u).toInt = mat.u ∧ (BitVec.ofInt 32 mat.v).toInt = mat.v ∧
      (BitVec.ofInt 32 mat.q).toInt = mat.q ∧ (BitVec.ofInt 32 mat.r).toInt = mat.r ∧
      mat.u.natAbs + mat.v.natAbs ≤ 2 ^ 30 ∧ mat.q.natAbs + mat.r.natAbs ≤ 2 ^ 30 := by
  generalize hdiv : divstep2Iter 30 (-(2 * m + 1)) f g = divRes
  generalize hmDiv : (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).m = m'
  rcases divRes with ⟨d', f', g', mat⟩
  dsimp only
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp hmEq hf0 hg0
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, hld1, _, _⟩ := c1_coreExec_of_sl_eq 0x0f30 4 c1SgHeadOps c1SgHead_chk
    (c := ⟨0x0f30#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1SgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 4 (by decide) (by decide), trivial,
          c1_sp_stk 4 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c1SgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH hld1
  rw [show (15 : Int64).toBitVec.setWidth 32 = 15#32 from rfl, BitVec.zero_add,
    show (0x0f30#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f38#32 from rfl] at heH
  rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hIterMem,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (Nat.succ_pos rem) (by omega), Nat.succ_sub_one] at heH hld1
  have heBr1 := c1_branch_then 0x0f38 1 .x13 .x0 4 2 0x0f3c#32 0x0f3a#32
    c1SgK10Br_chk (by decide) (by decide) heH hld1 rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, bv32_ofNat_bne_zero hRemPos (by omega),
    ↓reduceIte] at heBr1
  obtain ⟨cCall, hcCall, heJ⟩ := c1_jal_call 0x0f3c .x1 (-896) 2 0x0f3e#32 0x0bbc#32
    c1SgJal_chk (by decide) (by decide) heBr1 hld1 rfl rfl rfl
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = 15 := ⟨15, rfl⟩
  have h2k : 2 * k = 30 := by omega
  have hDivSpec :=
    c1_divsteps_n_spec (c := cCall) (sp := 0x0f9c#32) (k := k) (m := m) (f := f) (g := g)
      hld1 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
      (by rw [hcCall]; rfl) (by decide) (by decide) (by decide) (by omega) (by omega)
      (by rw [hcCall, hk]; rfl) (by rw [hcCall]; exact hmEq) (by omega) (by omega)
      (by rw [hcCall, h2k]; exact hf0) (by rw [hcCall, h2k]; exact hg0)
  rw [h2k, hk, hdiv, hmDiv] at hDivSpec
  dsimp only at hDivSpec
  obtain ⟨cD, imD, heDiv, hldD, htD, hpD, hpcD, _, hspD, _, hAgD, hd', hm', hu, hv, hq, hr,
    hui, hvi, hqi, hri, huvB, hqrB⟩ := hDivSpec
  have heDivAll := heJ.trans heDiv
  rw [hcCall] at hpcD; dsimp only [setSReg, BioRegs.set] at hpcD
  rw [show (0x0f3e#32 : BitVec 32) &&& ~~~1#32 = 0x0f3e#32 from rfl] at hpcD
  have hIterD : imD.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = BitVec.ofNat 32 rem := by
    rw [hAgD _ (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same im _ _
  rcases cD with ⟨dpc, ⟨dra, dsp, dx3, dx4, dx5, dx6, dx7, dx8, dx9, dx10, dx11, dx12, dx13,
    dx14, dx15⟩, dx26, dx27, dtr, dpw⟩
  dsimp only at htD hpD hpcD hspD hm' hu hv hq hr hui hvi hqi hri
  rcases htD with rfl; rcases hpD with rfl; rcases hpcD with rfl; rcases hspD with rfl
  obtain ⟨heUv, _, _, _⟩ := c1_sl_then 0x0f3e 5 c1SgUvOps c1SgUv_chk heDivAll hldD rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1SgUvOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, trivial, trivial,
          c1_sp_loc 4 (by decide) (by decide), trivial⟩)
  dsimp only [c1SgUvOps, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get] at heUv
  rw [hu, hv, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hIterD,
    show (0x0f3e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f48#32 from rfl] at heUv
  have heBr2 := c1_branch_then 0x0f48 0 .x13 .x0 16 2 0x0f58#32 0x0f4a#32
    c1SgDoneBr_chk (by decide) (by decide) heUv hldD rfl rfl rfl
  have hNe0 : (BitVec.ofNat 32 rem == 0#32) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  simp only [branchTaken, getSReg, BioRegs.get, hNe0, Bool.false_eq_true, ↓reduceIte] at heBr2
  obtain ⟨heQr, _, _, _⟩ := c1_sl_then 0x0f4a 6 c1SgQrOps c1SgQr_chk heBr2 hldD rfl rfl rfl
    (inVals := [f0', g0'])
    (by dsimp only [c1SgQrOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, trivial, trivial, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
          trivial⟩)
  dsimp only [c1SgQrOps, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heQr
  rw [hq, hr, show (0x0f4a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0f56#32 from rfl] at heQr
  obtain ⟨_, hcJB, heJB⟩ := c1_jal_call 0x0f56 .x0 (-38) 2 0x0f58#32 0x0f30#32
    c1SgBackJal_chk (by decide) (by decide) heQr hldD rfl rfl rfl
  rw [hcJB] at heJB; dsimp only [setSReg, BioRegs.set] at heJB
  rw [hu] at hui; rw [hv] at hvi; rw [hq] at hqi; rw [hr] at hri
  refine ⟨_, imD, coreExec_castEvs heJB ?_, hldD, rfl, rfl, rfl, rfl, hIterD, hd', hm',
    rfl, rfl, hui, hvi, hqi, hri, huvB, hqrB⟩
  simp only [c1SgRoundFullEvs, c1LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

public theorem c1_sg_round_last_exec {im : Imem} {c : BioCoreState} {m f g : Int}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f30#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (hIterMem : im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 1#32)
    (hmEq : c.regs.X10 = BitVec.ofInt 32 m)
    (hmlo : -(2 ^ 30 : Int) + 20 ≤ m) (hmhi : m ≤ (2 ^ 30 : Int) - 20)
    (hf0 : (c.regs.X11.toNat : Int) % (2 ^ 20 : Int) = f % (2 ^ 20 : Int))
    (hg0 : (c.regs.X12.toNat : Int) % (2 ^ 20 : Int) = g % (2 ^ 20 : Int)) :
    let (d', _, _, mat) := divstep2Iter 20 (-(2 * m + 1)) f g
    let m' := (mDivstep2N 20 ⟨m, f, g, SwarMat.id⟩).m
    ∃ c' im',
      CoreExec c1Img 1 (c1SgRoundLastEvs (BitVec.ofInt 32 mat.u) (BitVec.ofInt 32 mat.v)) c im c'
        im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0f58#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      -(2 * m' + 1) = d' ∧
      (BitVec.ofInt 32 mat.u).toInt = mat.u ∧ (BitVec.ofInt 32 mat.v).toInt = mat.v ∧
      mat.u.natAbs + mat.v.natAbs ≤ 2 ^ 20 := by
  generalize hdiv : divstep2Iter 20 (-(2 * m + 1)) f g = divRes
  generalize hmDiv : (mDivstep2N 20 ⟨m, f, g, SwarMat.id⟩).m = m'
  rcases divRes with ⟨d', f', g', mat⟩
  dsimp only
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp hmEq hf0 hg0
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨heH, hld1, _, _⟩ := c1_coreExec_of_sl_eq 0x0f30 4 c1SgHeadOps c1SgHead_chk
    (c := ⟨0x0f30#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1SgHeadOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 4 (by decide) (by decide), trivial,
          c1_sp_stk 4 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c1SgHeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heH hld1
  rw [show (15 : Int64).toBitVec.setWidth 32 = 15#32 from rfl, BitVec.zero_add,
    show (0x0f30#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f38#32 from rfl] at heH
  rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hIterMem,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl] at heH hld1
  have heBr1 := c1_branch_then 0x0f38 1 .x13 .x0 4 2 0x0f3c#32 0x0f3a#32
    c1SgK10Br_chk (by decide) (by decide) heH hld1 rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte] at heBr1
  obtain ⟨heK10, _, _, _⟩ := c1_sl_then 0x0f3a 1 c1SgK10Ops c1SgK10_chk heBr1 hld1 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1SgK10Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heK10
  rw [show (10 : Int64).toBitVec.setWidth 32 = 10#32 from rfl, BitVec.zero_add,
    show (0x0f3a#32 : BitVec 32) + 2#32 = 0x0f3c#32 from rfl] at heK10
  obtain ⟨cCall, hcCall, heJ⟩ := c1_jal_call 0x0f3c .x1 (-896) 2 0x0f3e#32 0x0bbc#32
    c1SgJal_chk (by decide) (by decide) heK10 hld1 rfl rfl rfl
  have hDivSpec :=
    c1_divsteps_n_spec (c := cCall) (sp := 0x0f9c#32) (k := 10) (m := m) (f := f) (g := g)
      hld1 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
      (by rw [hcCall]; rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hcCall]; rfl) (by rw [hcCall]; exact hmEq) hmlo hmhi
      (by rw [hcCall]; exact hf0) (by rw [hcCall]; exact hg0)
  rw [show 2 * 10 = 20 from rfl, hdiv, hmDiv] at hDivSpec
  dsimp only at hDivSpec
  obtain ⟨cD, imD, heDiv, hldD, htD, hpD, hpcD, _, hspD, _, hAgD, hd', _, hu, hv, _, _,
    hui, hvi, _, _, huvB, _⟩ := hDivSpec
  have heDivAll := heJ.trans heDiv
  rw [hcCall] at hpcD; dsimp only [setSReg, BioRegs.set] at hpcD
  rw [show (0x0f3e#32 : BitVec 32) &&& ~~~1#32 = 0x0f3e#32 from rfl] at hpcD
  have hIterD : imD.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = 0#32 := by
    rw [hAgD _ (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same im _ _
  rcases cD with ⟨dpc, ⟨dra, dsp, dx3, dx4, dx5, dx6, dx7, dx8, dx9, dx10, dx11, dx12, dx13,
    dx14, dx15⟩, dx26, dx27, dtr, dpw⟩
  dsimp only at htD hpD hpcD hspD hu hv hui hvi
  rcases htD with rfl; rcases hpD with rfl; rcases hpcD with rfl; rcases hspD with rfl
  obtain ⟨heUv, _, _, _⟩ := c1_sl_then 0x0f3e 5 c1SgUvOps c1SgUv_chk heDivAll hldD rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1SgUvOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, trivial, trivial,
          c1_sp_loc 4 (by decide) (by decide), trivial⟩)
  dsimp only [c1SgUvOps, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get] at heUv
  rw [hu, hv, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hIterD,
    show (0x0f3e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0f48#32 from rfl] at heUv
  have heBr2 := c1_branch_then 0x0f48 0 .x13 .x0 16 2 0x0f58#32 0x0f4a#32
    c1SgDoneBr_chk (by decide) (by decide) heUv hldD rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get, beq_self_eq_true, ↓reduceIte] at heBr2
  rw [hu] at hui; rw [hv] at hvi
  refine ⟨_, imD, coreExec_castEvs heBr2 ?_, hldD, rfl, rfl, rfl, rfl, hd', hui, hvi, huvB⟩
  simp only [c1SgRoundLastEvs, c1LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

public theorem c1_park_exec {c : BioCoreState} {im : Imem}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0f58#32) : CorePark 1 c im :=
  corePark_jal_self c1Img 1 0x0f58 2 c1ParkJal_chk (by decide) hload hnt hnp hpc

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
