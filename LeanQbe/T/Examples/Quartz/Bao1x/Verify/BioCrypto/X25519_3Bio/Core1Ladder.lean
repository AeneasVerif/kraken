/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.LadderMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldMulInst
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core1Subroutines
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Core 1 Full Execution Driver (`X25519_3Bio.Core1Driver`)

Zero-Kraken-TCB `CoreExec` + `CorePark 1` specifications for the entire `x25519_3core_c1` binary:
1. `_start` (`0x0000`) → `main` (`0x0c04`) → `evWait 0` (`0x0c0c`) → `.Lpop_x1_1` → `0x0c28`.
2. One Montgomery ladder round (`.Lc1_loop` at `0x0c28..0x0efc`): `cswap(x3, x2)`, `cswap(z2, z3)`,
   `D = x3_new - z3_new`, `DA = A * D`, `x3' = (DA + CB)^2`, `z2' = t2 * E`.
3. Final swap (`.Lc1_loop_done` at `0x0f00..0x0f24`).
4. 20-round / 590-step SWAR SafeGCD master (`.Lc1_sg_loop` at `0x0f26..0x0f56`) → permanent
   `CorePark 1` at `.Lc1_done` (`0x0f58`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Common Private Helpers -/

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

/-! ## 2. Public Event Traces for Core 1 -/

@[expose] public section

def c1PopX1LoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0c12#32, .pop 1 w), (0x0c14#32, .local), (0x0c16#32, .local),
     (0x0c1a#32, .local), (0x0c1c#32, .local), (0x0c1e#32, .local)] ++ c1PopX1LoopEvs ws

def c1StartToLoopEvs (obs : BitVec 32) (x1 : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0000#32, .local), (0x0004#32, .local),
   (0x0c04#32, .local), (0x0c08#32, .local), (0x0c0a#32, .local),
   (0x0c0c#32, .waitEv 1#32 obs), (0x0c0e#32, .local), (0x0c10#32, .local)] ++
  c1PopX1LoopEvs x1 ++ [(0x0c20#32, .local), (0x0c24#32, .local), (0x0c26#32, .local)]

def c1P0xLimbEvs (pc0 : Nat) (x3i x2i x3Newi : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2), .push 0 x3i),
   (BitVec.ofNat 32 (pc0 + 4), .pop 1 x2i), (BitVec.ofNat 32 (pc0 + 6), .local),
   (BitVec.ofNat 32 (pc0 + 8), .local), (BitVec.ofNat 32 (pc0 + 10), .local),
   (BitVec.ofNat 32 (pc0 + 12), .local), (BitVec.ofNat 32 (pc0 + 14), .push 2 x3Newi)]

def c1P0zLimbEvs (pc0 : Nat) (z2i z3i z2Newi : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2), .pop 3 z3i),
   (BitVec.ofNat 32 (pc0 + 4), .local), (BitVec.ofNat 32 (pc0 + 8), .push 2 z2i),
   (BitVec.ofNat 32 (pc0 + 10), .local), (BitVec.ofNat 32 (pc0 + 12), .local),
   (BitVec.ofNat 32 (pc0 + 14), .push 0 z2Newi), (BitVec.ofNat 32 (pc0 + 16), .local)]

def c1DPhaseEvs : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0d4c, 0x0d50, 0x0d54, 0x0d58, 0x0d5c, 0x0d5e, 0x0d60, 0x0d62, 0x0d64, 0x0d68, 0x0d6c,
    0x0d6e, 0x0d70, 0x0d74, 0x0d78, 0x0d7c, 0x0d7e, 0x0d80,
    0x0d82, 0x0d84, 0x0d88, 0x0d8c, 0x0d90, 0x0d92, 0x0d94,
    0x0d96, 0x0d98, 0x0d9c, 0x0da0, 0x0da4, 0x0da8, 0x0daa,
    0x0dac, 0x0db0, 0x0db4, 0x0db8, 0x0dbc, 0x0dc0, 0x0dc2,
    0x0dc4, 0x0dc8, 0x0dcc, 0x0dd0, 0x0dd4, 0x0dd8, 0x0dda, 0x0ddc,
    0x0de0, 0x0de4, 0x0de8, 0x0dec, 0x0df0, 0x0df2,
    0x0df4, 0x0df8, 0x0dfc, 0x0e00, 0x0e04, 0x0e08, 0x0e0a,
    0x0e0c, 0x0e0e, 0x0e10, 0x0e12, 0x0e14]

def c1DacbLimbEvs (pc0 : Nat) (szAdd : Nat) (daI cbI : BitVec 32) :
    List (BitVec 32 × CommEvent) :=
  let p3 := pc0 + 6
  let p4 := p3 + szAdd
  [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2), .push 2 daI),
   (BitVec.ofNat 32 (pc0 + 4), .pop 3 cbI), (BitVec.ofNat 32 p3, .local),
   (BitVec.ofNat 32 p4, .local), (BitVec.ofNat 32 (p4 + 4), .local),
   (BitVec.ofNat 32 (p4 + 6), .local), (BitVec.ofNat 32 (p4 + 8), .local),
   (BitVec.ofNat 32 (p4 + 12), .local)]

def c1LadderRoundEvs (mask : BitVec 32)
    (x3 x2 x3New z2 z3 z2New aWords daWords cbWords t2Words eWords : List (BitVec 32)) :
    List (BitVec 32 × CommEvent) :=
  [(0x0c28#32, .pop 1 mask)] ++
  c1P0xLimbEvs 0x0c2c (x3.getD 0 0#32) (x2.getD 0 0#32) (x3New.getD 0 0#32) ++
  c1P0xLimbEvs 0x0c3c (x3.getD 1 0#32) (x2.getD 1 0#32) (x3New.getD 1 0#32) ++
  c1P0xLimbEvs 0x0c4c (x3.getD 2 0#32) (x2.getD 2 0#32) (x3New.getD 2 0#32) ++
  c1P0xLimbEvs 0x0c5c (x3.getD 3 0#32) (x2.getD 3 0#32) (x3New.getD 3 0#32) ++
  c1P0xLimbEvs 0x0c6c (x3.getD 4 0#32) (x2.getD 4 0#32) (x3New.getD 4 0#32) ++
  c1P0xLimbEvs 0x0c7c (x3.getD 5 0#32) (x2.getD 5 0#32) (x3New.getD 5 0#32) ++
  c1P0xLimbEvs 0x0c8c (x3.getD 6 0#32) (x2.getD 6 0#32) (x3New.getD 6 0#32) ++
  c1P0xLimbEvs 0x0c9c (x3.getD 7 0#32) (x2.getD 7 0#32) (x3New.getD 7 0#32) ++
  c1P0zLimbEvs 0x0cac (z2.getD 7 0#32) (z3.getD 7 0#32) (z2New.getD 7 0#32) ++
  c1P0zLimbEvs 0x0cc0 (z2.getD 0 0#32) (z3.getD 0 0#32) (z2New.getD 0 0#32) ++
  c1P0zLimbEvs 0x0cd4 (z2.getD 1 0#32) (z3.getD 1 0#32) (z2New.getD 1 0#32) ++
  c1P0zLimbEvs 0x0ce8 (z2.getD 2 0#32) (z3.getD 2 0#32) (z2New.getD 2 0#32) ++
  c1P0zLimbEvs 0x0cfc (z2.getD 3 0#32) (z3.getD 3 0#32) (z2New.getD 3 0#32) ++
  c1P0zLimbEvs 0x0d10 (z2.getD 4 0#32) (z3.getD 4 0#32) (z2New.getD 4 0#32) ++
  c1P0zLimbEvs 0x0d24 (z2.getD 5 0#32) (z3.getD 5 0#32) (z2New.getD 5 0#32) ++
  c1P0zLimbEvs 0x0d38 (z2.getD 6 0#32) (z3.getD 6 0#32) (z2New.getD 6 0#32) ++
  c1DPhaseEvs ++
  c1FeMulEvs (aWords.getD 0 0#32) (aWords.getD 1 0#32) (aWords.getD 2 0#32) (aWords.getD 3 0#32)
    (aWords.getD 4 0#32) (aWords.getD 5 0#32) (aWords.getD 6 0#32) (aWords.getD 7 0#32) ++
  [(0x0e18#32, .push 2 (daWords.getD 7 0#32)), (0x0e1a#32, .local),
   (0x0e1c#32, .pop 3 (cbWords.getD 7 0#32))] ++
  c1LocEvs [0x0e1e, 0x0e20, 0x0e24, 0x0e28, 0x0e2c, 0x0e2e, 0x0e30, 0x0e34, 0x0e38] ++
  c1DacbLimbEvs 0x0e3c 2 (daWords.getD 0 0#32) (cbWords.getD 0 0#32) ++
  c1DacbLimbEvs 0x0e52 4 (daWords.getD 1 0#32) (cbWords.getD 1 0#32) ++
  c1DacbLimbEvs 0x0e6c 2 (daWords.getD 2 0#32) (cbWords.getD 2 0#32) ++
  c1DacbLimbEvs 0x0e82 4 (daWords.getD 3 0#32) (cbWords.getD 3 0#32) ++
  c1DacbLimbEvs 0x0e9c 2 (daWords.getD 4 0#32) (cbWords.getD 4 0#32) ++
  c1DacbLimbEvs 0x0eb2 4 (daWords.getD 5 0#32) (cbWords.getD 5 0#32) ++
  c1DacbLimbEvs 0x0ecc 2 (daWords.getD 6 0#32) (cbWords.getD 6 0#32) ++
  c1LocEvs [0x0ee2, 0x0ee4, 0x0ee6, 0x0ee8] ++
  feSqrRegEvs 0x0648 0x0544 ++
  c1LocEvs [0x0eec, 0x0eee, 0x0ef0] ++
  c1FeMulBfifoEvs (t2Words.getD 0 0#32) (t2Words.getD 1 0#32) (t2Words.getD 2 0#32)
    (t2Words.getD 3 0#32) (t2Words.getD 4 0#32) (t2Words.getD 5 0#32) (t2Words.getD 6 0#32)
    (t2Words.getD 7 0#32) (eWords.getD 0 0#32) (eWords.getD 1 0#32) (eWords.getD 2 0#32)
    (eWords.getD 3 0#32) (eWords.getD 4 0#32) (eWords.getD 5 0#32) (eWords.getD 6 0#32)
    (eWords.getD 7 0#32) ++
  c1LocEvs [0x0ef4, 0x0ef6, 0x0efa, 0x0efc]

def c1FpushLoopEvs : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent)
  | x3 :: x3s, x2 :: x2s =>
    [(0x0f06#32, .local), (0x0f08#32, .push 0 x3), (0x0f0a#32, .pop 1 x2),
     (0x0f0c#32, .local), (0x0f0e#32, .local), (0x0f10#32, .local)] ++ c1FpushLoopEvs x3s x2s
  | _, _ => []

def c1FswZLoopEvs : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent)
  | z3 :: z3s, zOut :: zOuts =>
    [(0x0f14#32, .local), (0x0f16#32, .pop 3 z3), (0x0f18#32, .local), (0x0f1a#32, .local),
     (0x0f1c#32, .local), (0x0f1e#32, .push 2 zOut), (0x0f20#32, .local), (0x0f22#32, .local),
     (0x0f24#32, .local)] ++ c1FswZLoopEvs z3s zOuts
  | _, _ => []

def c1FinalSwapEvs (finalMask : BitVec 32) (x3 x2 z3 z2Fin : List (BitVec 32)) :
    List (BitVec 32 × CommEvent) :=
  [(0x0f00#32, .pop 1 finalMask), (0x0f02#32, .local), (0x0f04#32, .local)] ++
  c1FpushLoopEvs x3 x2 ++ [(0x0f12#32, .local)] ++ c1FswZLoopEvs z3 z2Fin

def c1SgInitEvs (g0 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x0f26#32, .local), (0x0f28#32, .local), (0x0f2a#32, .pop 1 g0),
   (0x0f2c#32, .local), (0x0f2e#32, .local)]

def c1SgRoundFullEvs (u v q r f0' g0' : BitVec 32) : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0f30, 0x0f32, 0x0f34, 0x0f36, 0x0f38, 0x0f3c] ++ c1DivstepsNEvs 15 ++
  [(0x0f3e#32, .push 2 u), (0x0f40#32, .push 2 v), (0x0f42#32, .push 0 u), (0x0f44#32, .push 0 v),
   (0x0f46#32, .local), (0x0f48#32, .local),
   (0x0f4a#32, .push 2 q), (0x0f4c#32, .push 2 r), (0x0f4e#32, .push 0 q), (0x0f50#32, .push 0 r),
   (0x0f52#32, .pop 1 f0'), (0x0f54#32, .pop 1 g0'), (0x0f56#32, .local)]

def c1SgRoundLastEvs (u v : BitVec 32) : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0f30, 0x0f32, 0x0f34, 0x0f36, 0x0f38, 0x0f3a, 0x0f3c] ++ c1DivstepsNEvs 10 ++
  [(0x0f3e#32, .push 2 u), (0x0f40#32, .push 2 v), (0x0f42#32, .push 0 u), (0x0f44#32, .push 0 v),
   (0x0f46#32, .local), (0x0f48#32, .local)]

end

/-! ## 3. Core 1 Startup (`0x0000` → `0x0c28`) -/

private noncomputable def c1StartLuiOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c1MainProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c04, .imm .addi .x2 .x2 (-100), 4), (0x0c08, .imm .addi .x10 .x0 1, 2),
   (0x0c0a, .bin .add .x27 .x0 .x10, 2), (0x0c0c, .evWait .x10, 2),
   (0x0c0e, .bin .add .x10 .x0 .x2, 2), (0x0c10, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1PopX1BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c12, .fifoPop .x14 1, 2), (0x0c14, .sw .x14 .x10 0, 2),
   (0x0c16, .sw .x0 .x10 32, 4), (0x0c1a, .imm .addi .x10 .x10 4, 2),
   (0x0c1c, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1IterInitOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c20, .imm .addi .x13 .x0 255, 4), (0x0c24, .sw .x13 .x2 96, 2), (0x0c26, .nop, 2)]

private theorem c1StartLui_chk : c1Img.decodeSLBlock 0x0000 1 = some c1StartLuiOps := rfl
private theorem c1StartJal_chk : c1Img.checkJalAt 0x0004 .x0 3072 4 = true := rfl
private theorem c1MainPro_chk : c1Img.decodeSLBlock 0x0c04 6 = some c1MainProOps := rfl
private theorem c1PopX1Body_chk : c1Img.decodeSLBlock 0x0c12 5 = some c1PopX1BodyOps := rfl
private theorem c1PopX1Br_chk : c1Img.checkBranchAt 0x0c1e 1 .x11 .x0 (-12) 2 = true := rfl
private theorem c1IterInit_chk : c1Img.decodeSLBlock 0x0c20 3 = some c1IterInitOps := rfl

private theorem c1_pop_x1_loop_exec {ra sp x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x26 x27 : BitVec 32} :
    ∀ (ws : List (BitVec 32)) (_hne : ws ≠ []) (_hLen : ws.length ≤ 8)
      (im : Imem) (ptr x14 : BitVec 32)
      (_hload : c1Img.Loaded im)
      (_hLo : 0x0F64 ≤ ptr.toNat) (_hHi : ptr.toNat + 32 + 4 * ws.length ≤ 0x1000)
      (_hAl : ptr.toNat % 4 = 0),
    ∃ (im' : Imem) (x14' : BitVec 32),
      CoreExec c1Img 1 (c1PopX1LoopEvs ws)
        ⟨0x0c12#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, BitVec.ofNat 32 ws.length,
          x12, x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0c20#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * ws.length),
          0#32, x12, x13, x14', x15⟩, x26, x27, false, none⟩ im' ∧
      c1Img.Loaded im' ∧
      readWords im' ptr ws.length = ws ∧
      readWords im' (ptr + 32#32) ws.length = List.replicate ws.length 0#32 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < ptr.toNat / 4 ∨ ptr.toNat / 4 + ws.length ≤ idx.toNat) →
        (idx.toNat < (ptr.toNat + 32) / 4 ∨ (ptr.toNat + 32) / 4 + ws.length ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) := by
  intro ws
  induction ws with
  | nil => intro hne; exact absurd rfl hne
  | cons w rest ih =>
    intro _ hLen im ptr x14 hload hLo hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have hStk0 : c1Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c1Img]; omega, by omega, hAl⟩
    have hStk32 : c1Img.isStackAddr (ptr + (32 : Int64).toBitVec.setWidth 32) := by
      simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
      have h32 : (ptr + 32#32).toNat = ptr.toNat + 32 := addr_add_toNat (by omega)
      exact ⟨by dsimp only [c1Img]; omega, by omega, by omega⟩
    obtain ⟨heB, hld1, _, _⟩ := c1_coreExec_of_sl_eq 0x0c12 5 c1PopX1BodyOps c1PopX1Body_chk
      (c := ⟨0x0c12#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr,
        BitVec.ofNat 32 (rest.length + 1), x12, x13, x14, x15⟩, x26, x27, false, none⟩)
      (im := im) (inVals := [w]) hload rfl rfl rfl
      (by dsimp only [c1PopX1BodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨List.cons_ne_nil _ _, hStk0, hStk32, trivial, trivial, trivial⟩)
    dsimp only [c1PopX1BodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at heB hld1
    simp only [
      show (0x0c12#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 = 0x0c1e#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega)] at heB hld1
    let im1 := (im.writeWord (ptr.extractLsb' 2 10) w).writeWord ((ptr +
      32#32).extractLsb' 2 10) 0#32
    have h32 : (ptr + 32#32).toNat = ptr.toNat + 32 := addr_add_toNat (by omega)
    have hNe32 : (ptr + 32#32).extractLsb' 2 10 ≠ ptr.extractLsb' 2 10 := by
      intro heq
      have h := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h32] at h; omega
    have hBr := coreExec_branch_tgt c1Img 1 (c := ⟨0x0c1e#32,
      ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + 4#32, BitVec.ofNat 32 rest.length,
        x12, x13, w, x15⟩, x26, x27, false, none⟩) (im := im1)
      0x0c1e 1 .x11 .x0 (-12) 2 0x0c12#32 0x0c20#32 c1PopX1Br_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, w, coreExec_castEvs (heB.trans hBr) rfl, hld1, ?_, ?_, ?_⟩
      · rw [readWords]; dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ hNe32, WordMem.readWord_writeWord_same]; rfl
      · rw [readWords]; dsimp only [im1]; rw [WordMem.readWord_writeWord_same]; rfl
      · intro idx h1 h2
        dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ (by
          intro heq; have h := congrArg BitVec.toNat heq
          rw [addr_wordIdx_toNat (by omega), h32] at h; omega)]
        apply WordMem.readWord_writeWord_ne
        intro heq; have h := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at h; omega
    | cons w2 rest2 =>
      simp only [List.length_cons] at hBr hLen hHi ih ⊢
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos rest2.length) (by omega), ↓reduceIte] at hBr
      have h4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im2, x14', heRest, hld2, hRw1, hRw2, hFr⟩ :=
        ih (List.cons_ne_nil _ _) (by omega) im1 (ptr + 4#32) w hld1
          (by rw [h4]; omega) (by rw [h4]; omega) (by rw [h4]; omega)
      have hPtrEq : ptr + 4#32 + BitVec.ofNat 32 (4 * (rest2.length + 1)) =
          ptr + BitVec.ofNat 32 (4 * (rest2.length + 1 + 1)) := by
        rw [show ∀ a b c : BitVec 32, a + b + c = a + (b + c) from fun _ _ _ => by grind]
        congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrEq] at heRest
      have hP32 : ptr + 4#32 + 32#32 = ptr + 32#32 + 4#32 := by grind
      rw [hP32] at hRw2
      refine ⟨im2, x14', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_, hld2, ?_, ?_, ?_⟩
      · simp only [c1PopX1LoopEvs, List.cons_append, List.nil_append]
      · rw [readWords, hRw1]; congr 1
        rw [hFr (ptr.extractLsb' 2 10)
          (Or.inl (by rw [addr_wordIdx_toNat (by omega), h4]; omega))
          (Or.inl (by rw [addr_wordIdx_toNat (by omega), h4]; omega))]
        dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ hNe32, WordMem.readWord_writeWord_same]
      · rw [readWords, hRw2]; congr 1
        rw [hFr ((ptr + 32#32).extractLsb' 2 10)
          (Or.inr (by rw [addr_wordIdx_toNat (by omega), h32, h4]; omega))
          (Or.inl (by rw [addr_wordIdx_toNat (by omega), h32, h4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ 0#32
      · intro idx h1 h2
        rw [hFr idx (by rw [h4]; omega) (by rw [h4]; omega)]
        dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ (by
          intro heq; have h := congrArg BitVec.toNat heq
          rw [addr_wordIdx_toNat (by omega), h32] at h; omega)]
        apply WordMem.readWord_writeWord_ne
        intro heq; have h := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at h; omega

public theorem c1_start_to_loop_exec {c : BioCoreState} {im : Imem} {obs : BitVec 32}
    {x1 : List (BitVec 32)}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0#32) (hx1Len : x1.length = 8) :
    ∃ c' im',
      CoreExec c1Img 1 (c1StartToLoopEvs obs x1) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0c28#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      readWords im' 0x0f9c#32 8 = x1 ∧
      readWords im' (0x0f9c#32 + 32#32) 8 = List.replicate 8 0#32 ∧
      im'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) = 255#32 := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl
  obtain ⟨he0, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0000 1 c1StartLuiOps c1StartLui_chk
    (c := ⟨0#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1StartLuiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he0
  simp only [show (0#32 : BitVec 32) + 4#32 = 4#32 from rfl,
    show ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 from rfl] at he0
  have heJ := coreExec_jal_tgt c1Img 1 (c := ⟨4#32,
    ⟨ra, 0x1000#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, false, none⟩) 0x0004 .x0 3072 4 0x0008#32 0x0c04#32 c1StartJal_chk
    (by decide) (by decide) hload rfl rfl rfl
  dsimp only [setSReg] at heJ
  obtain ⟨heP, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0c04 6 c1MainProOps c1MainPro_chk
    (c := ⟨0x0c04#32, ⟨ra, 0x1000#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [obs]) hload rfl rfl rfl
    (by dsimp only [c1MainProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        refine ⟨trivial, trivial, trivial, ⟨List.cons_ne_nil _ _, ?_⟩, trivial, trivial, trivial⟩
        decide)
  dsimp only [c1MainProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heP
  simp only [
    show (0x0c04#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0c12#32 from rfl,
    show (0x1000#32 : BitVec 32) + (-100 : Int64).toBitVec.setWidth 32 = 0x0f9c#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 x1.length by rw [hx1Len]; rfl,
    BitVec.zero_add] at heP
  have hne : x1 ≠ [] := fun h => by simp [h] at hx1Len
  obtain ⟨im1, x14', heL, hld1, hRwX1, hRwZ2, _⟩ :=
    c1_pop_x1_loop_exec x1 hne (by omega) im 0x0f9c#32 x14 hload (by decide)
      (by rw [hx1Len]; decide) (by decide)
  rw [hx1Len] at hRwX1 hRwZ2
  have hStk96 : c1Img.isStackAddr (0x0f9c#32 + (96 : Int64).toBitVec.setWidth 32) := by
    simpa only [show (96 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 96 from rfl] using
      c1_sp_addr_stk 96 (by decide) (by decide)
  obtain ⟨heI, hld2, _, _⟩ := c1_coreExec_of_sl_eq 0x0c20 3 c1IterInitOps c1IterInit_chk
    (c := ⟨0x0c20#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9,
      0x0f9c#32 + BitVec.ofNat 32 (4 * x1.length), 0#32, x12, x13, x14', x15⟩,
      x26, 1#32, false, none⟩) (im := im1) (inVals := []) hld1 rfl rfl rfl
    (by dsimp only [c1IterInitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, hStk96, trivial, trivial⟩)
  dsimp only [c1IterInitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heI hld2
  simp only [show (0x0c20#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0c28#32 from rfl,
    show (255 : Int64).toBitVec.setWidth 32 = 255#32 from rfl,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, BitVec.zero_add] at heI hld2
  let im2 := im1.writeWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) 255#32
  have hRwX1' : readWords im2 0x0f9c#32 8 = x1 := by
    rw [← hRwX1]
    exact readWords_write_outside_sp im1 0x0f9c#32 96 255#32 (Or.inl rfl) (by decide) (by decide)
      (Or.inr (by decide))
  have hRwZ2' : readWords im2 (0x0f9c#32 + 32#32) 8 = List.replicate 8 0#32 := by
    rw [← hRwZ2]
    exact readWords_write_outside_sp im1 (0x0f9c#32 + 32#32) 96 255#32 (Or.inr (Or.inl rfl))
      (by decide) (by decide) (Or.inr (by decide))
  refine ⟨_, im2, coreExec_castEvs ((((he0.trans heJ).trans heP).trans heL).trans heI) ?_,
    hld2, rfl, rfl, rfl, rfl, hRwX1', hRwZ2', WordMem.readWord_writeWord_same im1 _ 255#32⟩
  simp only [c1StartToLoopEvs, List.cons_append, List.nil_append]

/-! ## 4. Parametric Ladder Sub-Step Executors (Phase 0x, 0z, D, DA+CB) -/

private noncomputable def c1P0xOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 2, .fifoPush 0 .x13, 2),
   (pc0 + 4, .fifoPop .x14 1, 2), (pc0 + 6, .bin .xor .x14 .x14 .x13, 2)]

private noncomputable def c1P0xOps2 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 8, .bin .and .x14 .x14 .x12, 2), (pc0 + 10, .bin .xor .x13 .x13 .x14, 2),
   (pc0 + 12, .sw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 14, .fifoPush 2 .x13, 2)]

private theorem c1_p0x_limb_exec (pc0 off : Nat) (hOff : off ≤ 28) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 4 = some (c1P0xOps1 pc0 off))
    (h2 : c1Img.decodeSLBlock (pc0 + 8) 4 = some (c1P0xOps2 pc0 off))
    {im : Imem} {ra x3 x4 x5 x6 x7 x8 x9 x10 x11 mask x13 x14 x15 x26 x27 x2i : BitVec 32}
    (hload : c1Img.Loaded im) (_hPcLt : pc0 + 16 < 2 ^ 32) :
    let x3i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let x3New := x3i ^^^ ((x2i ^^^ x3i) &&& mask)
    ∃ x14',
      CoreExec c1Img 1 (c1P0xLimbEvs pc0 x3i x2i x3New)
        ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨BitVec.ofNat 32 (pc0 + 16), ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
          x3New, x14', x15⟩, x26, x27, false, none⟩
        (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) x3New) ∧
      c1Img.Loaded (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) x3New) := by
  have hOfEq : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth off (by omega)
  have hLoc : isLocalWordAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]; exact c1_sp_addr_loc off (by omega) hMod
  have hStk : c1Img.isStackAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]; exact c1_sp_addr_stk off (by omega) hMod
  have hPc8 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc0 + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc16 : BitVec.ofNat 32 (pc0 + 8) + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc0 +
    16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨he1, _, _, _⟩ := c1_coreExec_of_sl_eq pc0 4 (c1P0xOps1 pc0 off) h1
    (c := ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [x2i]) hload rfl rfl rfl
    (by dsimp only [c1P0xOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [c1P0xOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc8, hOfEq] at he1
  let x3i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  obtain ⟨he2, hld2, _, _⟩ := c1_coreExec_of_sl_eq (pc0 + 8) 4 (c1P0xOps2 pc0 off) h2
    (c := ⟨BitVec.ofNat 32 (pc0 + 8), ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
      x3i, x2i ^^^ x3i, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1P0xOps2, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hStk, trivial, trivial⟩)
  dsimp only [c1P0xOps2, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [hPc16, hOfEq] at he2; rw [hOfEq] at hld2
  refine ⟨(x2i ^^^ x3i) &&& mask, coreExec_castEvs (he1.trans he2) ?_, hld2⟩
  simp only [c1P0xLimbEvs, List.cons_append, List.nil_append, x3i]

private noncomputable def c1P0zOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 2, .fifoPop .x14 3, 2),
   (pc0 + 4, .bin .xor .x15 .x14 .x13, 4), (pc0 + 8, .fifoPush 2 .x13, 2)]

private noncomputable def c1P0zOps2 (pc0 : Nat) (rd : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 10, .bin .and .x15 .x15 .x12, 2), (pc0 + 12, .bin .xor .x13 .x13 .x15, 2),
   (pc0 + 14, .fifoPush 0 .x13, 2), (pc0 + 16, .bin .xor rd .x14 .x15, 4)]

private theorem c1_p0z_limb_exec (pc0 off : Nat) (rd : Kraken.RISCV.Reg)
    (hOff : off ≤ 60) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 4 = some (c1P0zOps1 pc0 off))
    (h2 : c1Img.decodeSLBlock (pc0 + 10) 4 = some (c1P0zOps2 pc0 rd))
    {im : Imem} {c : BioCoreState} {z3i : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc0) (hsp : c.regs.X2 = 0x0f9c#32) (_hPcLt : pc0 + 20 < 2 ^ 32) :
    let mask := c.regs.X12
    let z2i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let diff := (z3i ^^^ z2i) &&& mask
    let z2New := z2i ^^^ diff
    let z3New := z3i ^^^ diff
    let c' := { setSReg (setSReg (setSReg (setSReg c .x13 z2New) .x14 z3i) .x15 diff) rd z3New with
      pc := BitVec.ofNat 32 (pc0 + 20) }
    CoreExec c1Img 1 (c1P0zLimbEvs pc0 z2i z3i z2New) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOfEq : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth off (by omega)
  have hLoc : isLocalWordAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]; exact c1_sp_addr_loc off (by omega) hMod
  have hPc10 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 4#32 + 2#32 = BitVec.ofNat 32 (pc0 + 10) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc20 : BitVec.ofNat 32 (pc0 + 10) + 2#32 + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (pc0 +
    20) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c1_coreExec_of_sl_eq pc0 4 (c1P0zOps1 pc0 off) h1
    (c := ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [z3i]) hload rfl rfl rfl
    (by dsimp only [c1P0zOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hLoc, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
  dsimp only [c1P0zOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc10, hOfEq] at he1
  let z2i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  obtain ⟨he2, _, _, _⟩ := c1_coreExec_of_sl_eq (pc0 + 10) 4 (c1P0zOps2 pc0 rd) h2
    (c := ⟨BitVec.ofNat 32 (pc0 + 10), ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
      z2i, z3i, z3i ^^^ z2i⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by simp [c1P0zOps2, isPureMiniOp3]) _ _ _)
  dsimp only [c1P0zOps2, evalSLBlock3, execMini3, evalBinOp, getSReg, BioRegs.get] at he2
  simp only [setSReg_with_pc, setSReg_x13, setSReg_x15, hPc20] at he2 ⊢
  simp only [setSReg_x14]
  refine ⟨coreExec_castEvs (he1.trans he2) ?_, by cases rd <;> rfl, by cases rd <;> rfl⟩
  simp only [c1P0zLimbEvs, List.cons_append, List.nil_append, z2i]

-- Decode certificates for Phase 0x (8 limbs) and Phase 0z (8 limbs)
private theorem c1P0x0_1 : c1Img.decodeSLBlock 0x0c2c 4 = some (c1P0xOps1 0x0c2c 0) := rfl
private theorem c1P0x0_2 : c1Img.decodeSLBlock 0x0c34 4 = some (c1P0xOps2 0x0c2c 0) := rfl
private theorem c1P0x1_1 : c1Img.decodeSLBlock 0x0c3c 4 = some (c1P0xOps1 0x0c3c 4) := rfl
private theorem c1P0x1_2 : c1Img.decodeSLBlock 0x0c44 4 = some (c1P0xOps2 0x0c3c 4) := rfl
private theorem c1P0x2_1 : c1Img.decodeSLBlock 0x0c4c 4 = some (c1P0xOps1 0x0c4c 8) := rfl
private theorem c1P0x2_2 : c1Img.decodeSLBlock 0x0c54 4 = some (c1P0xOps2 0x0c4c 8) := rfl
private theorem c1P0x3_1 : c1Img.decodeSLBlock 0x0c5c 4 = some (c1P0xOps1 0x0c5c 12) := rfl
private theorem c1P0x3_2 : c1Img.decodeSLBlock 0x0c64 4 = some (c1P0xOps2 0x0c5c 12) := rfl
private theorem c1P0x4_1 : c1Img.decodeSLBlock 0x0c6c 4 = some (c1P0xOps1 0x0c6c 16) := rfl
private theorem c1P0x4_2 : c1Img.decodeSLBlock 0x0c74 4 = some (c1P0xOps2 0x0c6c 16) := rfl
private theorem c1P0x5_1 : c1Img.decodeSLBlock 0x0c7c 4 = some (c1P0xOps1 0x0c7c 20) := rfl
private theorem c1P0x5_2 : c1Img.decodeSLBlock 0x0c84 4 = some (c1P0xOps2 0x0c7c 20) := rfl
private theorem c1P0x6_1 : c1Img.decodeSLBlock 0x0c8c 4 = some (c1P0xOps1 0x0c8c 24) := rfl
private theorem c1P0x6_2 : c1Img.decodeSLBlock 0x0c94 4 = some (c1P0xOps2 0x0c8c 24) := rfl
private theorem c1P0x7_1 : c1Img.decodeSLBlock 0x0c9c 4 = some (c1P0xOps1 0x0c9c 28) := rfl
private theorem c1P0x7_2 : c1Img.decodeSLBlock 0x0ca4 4 = some (c1P0xOps2 0x0c9c 28) := rfl

private theorem c1P0z7_1 : c1Img.decodeSLBlock 0x0cac 4 = some (c1P0zOps1 0x0cac 60) := rfl
private theorem c1P0z7_2 : c1Img.decodeSLBlock 0x0cb6 4 = some (c1P0zOps2 0x0cac .x27) := rfl
private theorem c1P0z0_1 : c1Img.decodeSLBlock 0x0cc0 4 = some (c1P0zOps1 0x0cc0 32) := rfl
private theorem c1P0z0_2 : c1Img.decodeSLBlock 0x0cca 4 = some (c1P0zOps2 0x0cc0 .x10) := rfl
private theorem c1P0z1_1 : c1Img.decodeSLBlock 0x0cd4 4 = some (c1P0zOps1 0x0cd4 36) := rfl
private theorem c1P0z1_2 : c1Img.decodeSLBlock 0x0cde 4 = some (c1P0zOps2 0x0cd4 .x11) := rfl
private theorem c1P0z2_1 : c1Img.decodeSLBlock 0x0ce8 4 = some (c1P0zOps1 0x0ce8 40) := rfl
private theorem c1P0z2_2 : c1Img.decodeSLBlock 0x0cf2 4 = some (c1P0zOps2 0x0ce8 .x3) := rfl
private theorem c1P0z3_1 : c1Img.decodeSLBlock 0x0cfc 4 = some (c1P0zOps1 0x0cfc 44) := rfl
private theorem c1P0z3_2 : c1Img.decodeSLBlock 0x0d06 4 = some (c1P0zOps2 0x0cfc .x4) := rfl
private theorem c1P0z4_1 : c1Img.decodeSLBlock 0x0d10 4 = some (c1P0zOps1 0x0d10 48) := rfl
private theorem c1P0z4_2 : c1Img.decodeSLBlock 0x0d1a 4 = some (c1P0zOps2 0x0d10 .x5) := rfl
private theorem c1P0z5_1 : c1Img.decodeSLBlock 0x0d24 4 = some (c1P0zOps1 0x0d24 52) := rfl
private theorem c1P0z5_2 : c1Img.decodeSLBlock 0x0d2e 4 = some (c1P0zOps2 0x0d24 .x6) := rfl
private theorem c1P0z6_1 : c1Img.decodeSLBlock 0x0d38 4 = some (c1P0zOps1 0x0d38 56) := rfl
private theorem c1P0z6_2 : c1Img.decodeSLBlock 0x0d42 4 = some (c1P0zOps2 0x0d38 .x7) := rfl

-- Phase 2: D = x3_new - z3_new
private noncomputable def c1DTop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d4c, .lw .x13 .x2 28, 4), (0x0d50, .bin .sltu .x8 .x13 .x27, 4),
   (0x0d54, .bin .sub .x13 .x13 .x27, 4), (0x0d58, .imm .srli .x9 .x13 31, 4),
   (0x0d5c, .imm .slli .x8 .x8 1, 2)]

private noncomputable def c1DTop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d5e, .bin .sub .x8 .x8 .x9, 2), (0x0d60, .imm .addi .x8 .x8 1, 2),
   (0x0d62, .imm .addi .x9 .x0 19, 2), (0x0d64, .bin .mul .x8 .x8 .x9, 4),
   (0x0d68, .imm .lui .x15 .x0 524288, 4), (0x0d6c, .bin .or .x15 .x15 .x13, 2)]

private noncomputable def c1DLimbOps1 (pc0 off szLw : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), szLw),
   (pc0 + szLw, .bin .sltu .x9 .x13 .x8, 4),
   (pc0 + szLw + 4, .bin .sub .x13 .x13 .x8, 4)]

private noncomputable def c1DLimbOps2 (pc1 off szSub : Nat) (rSrc : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc1, .bin .sltu .x8 .x13 rSrc, 4),
   (pc1 + 4, .bin .sub .x13 .x13 rSrc, szSub),
   (pc1 + 4 + szSub, .sw .x13 .x2 (Int64.ofNat (64 + off)), 2),
   (pc1 + 6 + szSub, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def c1DLimb45OpsA : List (Nat × MiniOp3 × Nat) :=
  [(0x0dc4, .lw .x13 .x2 16, 4), (0x0dc8, .bin .sltu .x9 .x13 .x8, 4),
   (0x0dcc, .bin .sub .x13 .x13 .x8, 4), (0x0dd0, .bin .sltu .x8 .x13 .x5, 4),
   (0x0dd4, .bin .sub .x13 .x13 .x5, 4), (0x0dd8, .sw .x13 .x2 80, 2)]

private noncomputable def c1DLimb45OpsB : List (Nat × MiniOp3 × Nat) :=
  [(0x0dda, .lw .x13 .x2 20, 2), (0x0ddc, .bin .add .x8 .x8 .x9, 4),
   (0x0de0, .bin .sltu .x9 .x13 .x8, 4), (0x0de4, .bin .sub .x13 .x13 .x8, 4)]

private noncomputable def c1DLimb45OpsC : List (Nat × MiniOp3 × Nat) :=
  [(0x0de8, .bin .sltu .x8 .x13 .x6, 4), (0x0dec, .bin .sub .x13 .x13 .x6, 4),
   (0x0df0, .sw .x13 .x2 84, 2), (0x0df2, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def c1DTailOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0e0c, .bin .sub .x15 .x15 .x8, 2), (0x0e0e, .sw .x15 .x2 92, 2),
   (0x0e10, .imm .addi .x10 .x2 64, 2), (0x0e12, .imm .addi .x12 .x2 64, 2)]

private theorem c1DTop1_chk : c1Img.decodeSLBlock 0x0d4c 5 = some c1DTop1Ops := rfl
private theorem c1DTop2_chk : c1Img.decodeSLBlock 0x0d5e 6 = some c1DTop2Ops := rfl
private theorem c1D0_1 : c1Img.decodeSLBlock 0x0d6e 3 = some (c1DLimbOps1 0x0d6e 0 2) := rfl
private theorem c1D0_2 : c1Img.decodeSLBlock 0x0d78 4 = some (c1DLimbOps2 0x0d78 0 2 .x10) := rfl
private theorem c1D1_1 : c1Img.decodeSLBlock 0x0d82 3 = some (c1DLimbOps1 0x0d82 4 2) := rfl
private theorem c1D1_2 : c1Img.decodeSLBlock 0x0d8c 4 = some (c1DLimbOps2 0x0d8c 4 2 .x11) := rfl
private theorem c1D2_1 : c1Img.decodeSLBlock 0x0d96 3 = some (c1DLimbOps1 0x0d96 8 2) := rfl
private theorem c1D2_2 : c1Img.decodeSLBlock 0x0da0 4 = some (c1DLimbOps2 0x0da0 8 4 .x3) := rfl
private theorem c1D3_1 : c1Img.decodeSLBlock 0x0dac 3 = some (c1DLimbOps1 0x0dac 12 4) := rfl
private theorem c1D3_2 : c1Img.decodeSLBlock 0x0db8 4 = some (c1DLimbOps2 0x0db8 12 4 .x4) := rfl
private theorem c1D45A_chk : c1Img.decodeSLBlock 0x0dc4 6 = some c1DLimb45OpsA := rfl
private theorem c1D45B_chk : c1Img.decodeSLBlock 0x0dda 4 = some c1DLimb45OpsB := rfl
private theorem c1D45C_chk : c1Img.decodeSLBlock 0x0de8 4 = some c1DLimb45OpsC := rfl
private theorem c1D6_1 : c1Img.decodeSLBlock 0x0df4 3 = some (c1DLimbOps1 0x0df4 24 4) := rfl
private theorem c1D6_2 : c1Img.decodeSLBlock 0x0e00 4 = some (c1DLimbOps2 0x0e00 24 4 .x7) := rfl
private theorem c1DTail_chk : c1Img.decodeSLBlock 0x0e0c 4 = some c1DTailOps := rfl

-- Phase 4: DA + CB -> regs
private noncomputable def c1DacbTop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e18, .fifoPush 2 .x12, 2), (0x0e1a, .nop, 2), (0x0e1c, .fifoPop .x14 3, 2),
   (0x0e1e, .imm .addi .x6 .x0 19, 2), (0x0e20, .bin .add .x15 .x12 .x14, 4),
   (0x0e24, .bin .sltu .x5 .x15 .x14, 4)]

private noncomputable def c1DacbTop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0e28, .imm .srli .x13 .x15 31, 4), (0x0e2c, .imm .slli .x5 .x5 1, 2),
   (0x0e2e, .imm .slli .x15 .x15 1, 2), (0x0e30, .bin .or .x5 .x5 .x13, 4),
   (0x0e34, .bin .mul .x5 .x5 .x6, 4), (0x0e38, .imm .srli .x15 .x15 1, 4)]

private noncomputable def c1DacbOps1 (pc0 off szAdd : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 2, .fifoPush 2 .x13, 2),
   (pc0 + 4, .fifoPop .x14 3, 2), (pc0 + 6, .bin .add .x13 .x13 .x14, szAdd),
   (pc0 + 6 + szAdd, .bin .sltu .x6 .x13 .x14, 4)]

private noncomputable def c1DacbOps2 (pc1 szEnd : Nat) (rd : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc1, .bin .add .x13 .x13 .x5, 2), (pc1 + 2, .bin .add rd .x0 .x13, 2),
   (pc1 + 4, .bin .sltu .x5 .x13 .x5, 4), (pc1 + 8, .bin .add .x5 .x5 .x6, szEnd)]

private noncomputable def c1DacbFootOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ee2, .bin .add .x15 .x15 .x5, 2), (0x0ee4, .bin .add .x27 .x0 .x15, 2),
   (0x0ee6, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c1BfifoArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0eec, .imm .addi .x10 .x2 32, 2), (0x0eee, .imm .addi .x12 .x2 64, 2)]

private noncomputable def c1LoopDecOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ef4, .lw .x13 .x2 96, 2), (0x0ef6, .imm .addi .x13 .x13 (-1), 4),
   (0x0efa, .sw .x13 .x2 96, 2)]

private noncomputable def c1MaskPopOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c28, .fifoPop .x12 1, 4)]

private theorem c1MaskPop_chk : c1Img.decodeSLBlock 0x0c28 1 = some c1MaskPopOps := rfl
private theorem c1FeMulJal_chk : c1Img.checkJalAt 0x0e14 .x1 (-3152) 4 = true := rfl
private theorem c1DacbTop1_chk : c1Img.decodeSLBlock 0x0e18 6 = some c1DacbTop1Ops := rfl
private theorem c1DacbTop2_chk : c1Img.decodeSLBlock 0x0e28 6 = some c1DacbTop2Ops := rfl
private theorem c1Dacb0_1 : c1Img.decodeSLBlock 0x0e3c 5 = some (c1DacbOps1 0x0e3c 64 2) := rfl
private theorem c1Dacb0_2 : c1Img.decodeSLBlock 0x0e48 4 = some (c1DacbOps2 0x0e48 2 .x11) := rfl
private theorem c1Dacb1_1 : c1Img.decodeSLBlock 0x0e52 5 = some (c1DacbOps1 0x0e52 68 4) := rfl
private theorem c1Dacb1_2 : c1Img.decodeSLBlock 0x0e60 4 = some (c1DacbOps2 0x0e60 4 .x12) := rfl
private theorem c1Dacb2_1 : c1Img.decodeSLBlock 0x0e6c 5 = some (c1DacbOps1 0x0e6c 72 2) := rfl
private theorem c1Dacb2_2 : c1Img.decodeSLBlock 0x0e78 4 = some (c1DacbOps2 0x0e78 2 .x8) := rfl
private theorem c1Dacb3_1 : c1Img.decodeSLBlock 0x0e82 5 = some (c1DacbOps1 0x0e82 76 4) := rfl
private theorem c1Dacb3_2 : c1Img.decodeSLBlock 0x0e90 4 = some (c1DacbOps2 0x0e90 4 .x9) := rfl
private theorem c1Dacb4_1 : c1Img.decodeSLBlock 0x0e9c 5 = some (c1DacbOps1 0x0e9c 80 2) := rfl
private theorem c1Dacb4_2 : c1Img.decodeSLBlock 0x0ea8 4 = some (c1DacbOps2 0x0ea8 2 .x3) := rfl
private theorem c1Dacb5_1 : c1Img.decodeSLBlock 0x0eb2 5 = some (c1DacbOps1 0x0eb2 84 4) := rfl
private theorem c1Dacb5_2 : c1Img.decodeSLBlock 0x0ec0 4 = some (c1DacbOps2 0x0ec0 4 .x4) := rfl
private theorem c1Dacb6_1 : c1Img.decodeSLBlock 0x0ecc 5 = some (c1DacbOps1 0x0ecc 88 2) := rfl
private theorem c1Dacb6_2 : c1Img.decodeSLBlock 0x0ed8 4 = some (c1DacbOps2 0x0ed8 2 .x26) := rfl
private theorem c1DacbFoot_chk : c1Img.decodeSLBlock 0x0ee2 3 = some c1DacbFootOps := rfl
private theorem c1FeSqrJal_chk : c1Img.checkJalAt 0x0ee8 .x1 (-2208) 4 = true := rfl
private theorem c1BfifoArg_chk : c1Img.decodeSLBlock 0x0eec 2 = some c1BfifoArgOps := rfl
private theorem c1BfifoJal_chk : c1Img.checkJalAt 0x0ef0 .x1 (-3816) 4 = true := rfl
private theorem c1LoopDec_chk : c1Img.decodeSLBlock 0x0ef4 3 = some c1LoopDecOps := rfl
private theorem c1LoopBr_chk : c1Img.checkBranchAt 0x0efc 1 .x13 .x0 (-724) 4 = true := rfl

private theorem c1_d_limb_exec (pc0 off szLw szSub : Nat) (rSrc : Kraken.RISCV.Reg)
    (hOff : off ≤ 24) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 3 = some (c1DLimbOps1 pc0 off szLw))
    (h2 : c1Img.decodeSLBlock (pc0 + szLw + 8) 4 = some (c1DLimbOps2 (pc0 + szLw +
      8) off szSub rSrc))
    {im : Imem} {c : BioCoreState}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc0) (hsp : c.regs.X2 = 0x0f9c#32)
    (_hPcLt : pc0 + szLw + szSub + 16 < 2 ^ 32)
    (hRne : rSrc ≠ .x8 ∧ rSrc ≠ .x9 ∧ rSrc ≠ .x13) :
    let x3i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let (ri, bout) := subStep3 x3i (getSReg c rSrc) c.regs.X8
    let c' := { setSReg (setSReg (setSReg c .x13 ri) .x9 (if x3i.ult c.regs.X8 then 1#32 else 0#32))
      .x8 bout with pc := BitVec.ofNat 32 (pc0 + szLw + szSub + 16) }
    CoreExec c1Img 1 (c1LocEvs [pc0, pc0 + szLw, pc0 + szLw + 4, pc0 + szLw + 8,
        pc0 + szLw + 12, pc0 + szLw + 12 + szSub, pc0 + szLw + 14 + szSub])
      c im c' (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c1Img.Loaded (im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOf1 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth off (by omega)
  have hOf2 : (Int64.ofNat (64 + off)).toBitVec.setWidth 32 = BitVec.ofNat 32 (64 + off) :=
    int64_ofNat_setWidth (64 + off) (by omega)
  have hLoc : isLocalWordAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOf1]; exact c1_sp_addr_loc off (by omega) hMod
  have hStk : c1Img.isStackAddr (0x0f9c#32 + (Int64.ofNat (64 + off)).toBitVec.setWidth 32) := by
    rw [hOf2]; exact c1_sp_addr_stk (64 + off) (by omega) (by omega)
  have hPcA : BitVec.ofNat 32 pc0 + BitVec.ofNat 32 szLw + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc0 + szLw + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPcB : BitVec.ofNat 32 (pc0 + szLw + 8) + 4#32 + BitVec.ofNat 32 szSub + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc0 + szLw + szSub + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, bin, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c1_coreExec_of_sl_eq pc0 3 (c1DLimbOps1 pc0 off szLw) h1
    (c := ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, bin, x9, x10, x11, x12,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1DLimbOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hLoc, trivial, trivial, trivial⟩)
  dsimp only [c1DLimbOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he1
  rw [hPcA, hOf1] at he1
  let x3i := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  let b1 : BitVec 32 := if x3i.ult bin then 1#32 else 0#32
  let tmp := x3i - bin
  let cMid : BioCoreState := ⟨BitVec.ofNat 32 (pc0 + szLw + 8),
    ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, bin, b1, x10, x11, x12, tmp, x14, x15⟩,
    x26, x27, false, none⟩
  let c0 : BioCoreState := ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, bin, x9,
    x10, x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩
  have hGetSrc1 : getSReg cMid rSrc = getSReg c0 rSrc := by
    cases rSrc <;> first | rfl | exact absurd rfl hRne.1 | exact absurd rfl hRne.2.1 |
      exact absurd rfl hRne.2.2
  have hGetSrc2 : ∀ p v, getSReg { setSReg cMid .x8 v with pc := p } rSrc = getSReg c0 rSrc := by
    intro p v; cases rSrc <;> first | rfl | exact absurd rfl hRne.1 | exact absurd rfl hRne.2.1 |
      exact absurd rfl hRne.2.2
  obtain ⟨he2, hld2, _, _⟩ := c1_coreExec_of_sl_eq (pc0 + szLw + 8) 4
    (c1DLimbOps2 (pc0 + szLw + 8) off szSub rSrc) h2
    (c := cMid) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1DLimbOps2, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, BioRegs.set, BioRegs.get, cMid]
        exact ⟨trivial, trivial, hStk, trivial, trivial⟩)
  dsimp only [c1DLimbOps2, evalSLBlock3, execMini3, evalBinOp] at he2 hld2
  rw [hGetSrc2, hGetSrc1] at he2 hld2
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get, cMid] at he2 hld2
  rw [hPcB, hOf2] at he2; rw [hOf2] at hld2
  refine ⟨coreExec_castEvs (he1.trans he2) ?_, hld2, rfl, rfl⟩
  have ha : pc0 + szLw + 8 + 4 = pc0 + szLw + 12 := by omega
  have hc : pc0 + szLw + 8 + 6 + szSub = pc0 + szLw + 14 + szSub := by omega
  simp only [c1LocEvs, List.map, List.cons_append, List.nil_append, ha, hc]

private theorem c1_dacb_limb_exec (pc0 off szAdd szEnd : Nat) (rd : Kraken.RISCV.Reg)
    (hOff : 64 ≤ off ∧ off ≤ 88) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 5 = some (c1DacbOps1 pc0 off szAdd))
    (h2 : c1Img.decodeSLBlock (pc0 + 10 + szAdd) 4 =
      some (c1DacbOps2 (pc0 + 10 + szAdd) szEnd rd))
    {im : Imem} {c : BioCoreState} {cbI : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc0) (hsp : c.regs.X2 = 0x0f9c#32)
    (_hPcLt : pc0 + 18 + szAdd + szEnd < 2 ^ 32)
    (hRdNe : rd ≠ .x5 ∧ rd ≠ .x6 ∧ rd ≠ .x13 ∧ rd ≠ .x14) :
    let daI := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let (ri, cout) := addStep3 daI cbI c.regs.X5
    let k1 : BitVec 32 := if (daI + cbI).ult cbI then 1#32 else 0#32
    let c' := { setSReg (setSReg (setSReg (setSReg (setSReg c .x13 ri) .x14 cbI) .x6 k1) rd ri)
      .x5 cout with pc := BitVec.ofNat 32 (pc0 + 18 + szAdd + szEnd) }
    CoreExec c1Img 1 (c1DacbLimbEvs pc0 szAdd daI cbI) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOfEq : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off :=
    int64_ofNat_setWidth off (by omega)
  have hLoc : isLocalWordAddr (0x0f9c#32 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]; exact c1_sp_addr_loc off (by omega) hMod
  have hPc1 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 2#32 + BitVec.ofNat 32 szAdd + 4#32 =
      BitVec.ofNat 32 (pc0 + 10 + szAdd) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc2 : BitVec.ofNat 32 (pc0 + 10 + szAdd) + 2#32 + 2#32 + 4#32 + BitVec.ofNat 32 szEnd =
      BitVec.ofNat 32 (pc0 + 18 + szAdd + szEnd) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, cin, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c1_coreExec_of_sl_eq pc0 5 (c1DacbOps1 pc0 off szAdd) h1
    (c := ⟨BitVec.ofNat 32 pc0, ⟨ra, 0x0f9c#32, x3, x4, cin, x6, x7, x8, x9, x10, x11, x12,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [cbI]) hload rfl rfl rfl
    (by dsimp only [c1DacbOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
  dsimp only [c1DacbOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc1, hOfEq] at he1
  let daI := im.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  let s1 := daI + cbI
  let k1 : BitVec 32 := if s1.ult cbI then 1#32 else 0#32
  obtain ⟨he2, _, _, _⟩ := c1_coreExec_of_sl_eq (pc0 + 10 + szAdd) 4
    (c1DacbOps2 (pc0 + 10 + szAdd) szEnd rd) h2
    (c := ⟨BitVec.ofNat 32 (pc0 + 10 + szAdd), ⟨ra, 0x0f9c#32, x3, x4, cin, k1, x7, x8, x9,
      x10, x11, x12, s1, cbI, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload
    rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by simp [c1DacbOps2, isPureMiniOp3]) _ _ _)
  dsimp only [c1DacbOps2, evalSLBlock3, execMini3, evalBinOp, getSReg, BioRegs.get] at he2
  simp only [setSReg_with_pc, setSReg_x13, setSReg_x5, hPc2, BitVec.zero_add] at he2 ⊢
  have he2' : CoreExec c1Img 1
      [(BitVec.ofNat 32 (pc0 + 10 + szAdd), .local),
       (BitVec.ofNat 32 (pc0 + 10 + szAdd + 2), .local),
       (BitVec.ofNat 32 (pc0 + 10 + szAdd + 4), .local),
       (BitVec.ofNat 32 (pc0 + 10 + szAdd + 8), .local)]
      ⟨BitVec.ofNat 32 (pc0 + 10 + szAdd), ⟨ra, 0x0f9c#32, x3, x4, cin, k1, x7, x8, x9,
        x10, x11, x12, s1, cbI, x15⟩, x26, x27, false, none⟩ im
      { setSReg (setSReg (setSReg (setSReg (setSReg ⟨BitVec.ofNat 32 pc0,
          ⟨ra, 0x0f9c#32, x3, x4, cin, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ .x13 (s1 + cin)) .x14 cbI) .x6 k1) rd (s1 + cin))
        .x5 ((if (s1 + cin).ult cin then 1#32 else 0#32) + k1) with
        pc := BitVec.ofNat 32 (pc0 + 18 + szAdd + szEnd) } im := by
    cases rd <;> first | exact he2 | exact absurd rfl hRdNe.1 | exact absurd rfl hRdNe.2.1 |
      exact absurd rfl hRdNe.2.2.1 | exact absurd rfl hRdNe.2.2.2
  refine ⟨coreExec_castEvs (he1.trans he2') ?_, by cases rd <;> rfl, by cases rd <;> rfl⟩
  have ha : pc0 + 10 + szAdd = pc0 + 6 + szAdd + 4 := by omega
  simp only [c1DacbLimbEvs, List.cons_append, List.nil_append, ha]

/-! ## 5. One Complete Core 1 Montgomery Ladder Round (`0x0c28` → `0x0c28`/`0x0f00`) -/

public theorem c1_p0x_all8_exec {im : Imem} {c : BioCoreState}
    {x2_0 x2_1 x2_2 x2_3 x2_4 x2_5 x2_6 x2_7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0c2c#32) (hsp : c.regs.X2 = 0x0f9c#32) :
    let x3 := readWords im 0x0f9c#32 8
    let mask := c.regs.X12
    let x3n0 := x3.getD 0 0#32 ^^^ ((x2_0 ^^^ x3.getD 0 0#32) &&& mask)
    let x3n1 := x3.getD 1 0#32 ^^^ ((x2_1 ^^^ x3.getD 1 0#32) &&& mask)
    let x3n2 := x3.getD 2 0#32 ^^^ ((x2_2 ^^^ x3.getD 2 0#32) &&& mask)
    let x3n3 := x3.getD 3 0#32 ^^^ ((x2_3 ^^^ x3.getD 3 0#32) &&& mask)
    let x3n4 := x3.getD 4 0#32 ^^^ ((x2_4 ^^^ x3.getD 4 0#32) &&& mask)
    let x3n5 := x3.getD 5 0#32 ^^^ ((x2_5 ^^^ x3.getD 5 0#32) &&& mask)
    let x3n6 := x3.getD 6 0#32 ^^^ ((x2_6 ^^^ x3.getD 6 0#32) &&& mask)
    let x3n7 := x3.getD 7 0#32 ^^^ ((x2_7 ^^^ x3.getD 7 0#32) &&& mask)
    ∃ c' im',
      CoreExec c1Img 1
        (c1P0xLimbEvs 0x0c2c (x3.getD 0 0#32) x2_0 x3n0 ++
         c1P0xLimbEvs 0x0c3c (x3.getD 1 0#32) x2_1 x3n1 ++
         c1P0xLimbEvs 0x0c4c (x3.getD 2 0#32) x2_2 x3n2 ++
         c1P0xLimbEvs 0x0c5c (x3.getD 3 0#32) x2_3 x3n3 ++
         c1P0xLimbEvs 0x0c6c (x3.getD 4 0#32) x2_4 x3n4 ++
         c1P0xLimbEvs 0x0c7c (x3.getD 5 0#32) x2_5 x3n5 ++
         c1P0xLimbEvs 0x0c8c (x3.getD 6 0#32) x2_6 x3n6 ++
         c1P0xLimbEvs 0x0c9c (x3.getD 7 0#32) x2_7 x3n7) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0cac#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧ c'.regs.X12 = mask ∧
      readWords im' 0x0f9c#32 8 = [x3n0, x3n1, x3n2, x3n3, x3n4, x3n5, x3n6, x3n7] ∧
      readWords im' (0x0f9c#32 + 32#32) 8 = readWords im (0x0f9c#32 + 32#32) 8 ∧
      im'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
        im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  have hR8 := readWords8_of_sp im 0x0f9c#32
  have hGd : ∀ i, i < 8 → (readWords im 0x0f9c#32 8).getD i 0#32 =
      im.readWord ((0x0f9c#32 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) := by
    intro i hi; rw [hR8]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let x3w0 := im.readWord ((0x0f9c#32 + 0#32).extractLsb' 2 10)
  let x3w1 := im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10)
  let x3w2 := im.readWord ((0x0f9c#32 + 8#32).extractLsb' 2 10)
  let x3w3 := im.readWord ((0x0f9c#32 + 12#32).extractLsb' 2 10)
  let x3w4 := im.readWord ((0x0f9c#32 + 16#32).extractLsb' 2 10)
  let x3w5 := im.readWord ((0x0f9c#32 + 20#32).extractLsb' 2 10)
  let x3w6 := im.readWord ((0x0f9c#32 + 24#32).extractLsb' 2 10)
  let x3w7 := im.readWord ((0x0f9c#32 + 28#32).extractLsb' 2 10)
  let w0 := x3w0 ^^^ ((x2_0 ^^^ x3w0) &&& mask)
  let w1 := x3w1 ^^^ ((x2_1 ^^^ x3w1) &&& mask)
  let w2 := x3w2 ^^^ ((x2_2 ^^^ x3w2) &&& mask)
  let w3 := x3w3 ^^^ ((x2_3 ^^^ x3w3) &&& mask)
  let w4 := x3w4 ^^^ ((x2_4 ^^^ x3w4) &&& mask)
  let w5 := x3w5 ^^^ ((x2_5 ^^^ x3w5) &&& mask)
  let w6 := x3w6 ^^^ ((x2_6 ^^^ x3w6) &&& mask)
  let w7 := x3w7 ^^^ ((x2_7 ^^^ x3w7) &&& mask)
  let im0 := im.writeWord ((0x0f9c#32 + 0#32).extractLsb' 2 10) w0
  let im1 := im0.writeWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) w1
  let im2 := im1.writeWord ((0x0f9c#32 + 8#32).extractLsb' 2 10) w2
  let im3 := im2.writeWord ((0x0f9c#32 + 12#32).extractLsb' 2 10) w3
  let im4 := im3.writeWord ((0x0f9c#32 + 16#32).extractLsb' 2 10) w4
  let im5 := im4.writeWord ((0x0f9c#32 + 20#32).extractLsb' 2 10) w5
  let im6 := im5.writeWord ((0x0f9c#32 + 24#32).extractLsb' 2 10) w6
  let im7 := im6.writeWord ((0x0f9c#32 + 28#32).extractLsb' 2 10) w7
  have hr1 : im0.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10) = x3w1 :=
    imem_write_sp_ne im 0 4 w0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr2 : im1.readWord ((0x0f9c#32 + 8#32).extractLsb' 2 10) = x3w2 := by
    dsimp only [im1, im0]; simp (disch := decide) only [imem_write_sp_ne]; rfl
  have hr3 : im2.readWord ((0x0f9c#32 + 12#32).extractLsb' 2 10) = x3w3 := by
    dsimp only [im2, im1, im0]; simp (disch := decide) only [imem_write_sp_ne]; rfl
  have hr4 : im3.readWord ((0x0f9c#32 + 16#32).extractLsb' 2 10) = x3w4 := by
    dsimp only [im3, im2, im1, im0]; simp (disch := decide) only [imem_write_sp_ne]; rfl
  have hr5 : im4.readWord ((0x0f9c#32 + 20#32).extractLsb' 2 10) = x3w5 := by
    dsimp only [im4, im3, im2, im1, im0]; simp (disch := decide) only [imem_write_sp_ne]; rfl
  have hr6 : im5.readWord ((0x0f9c#32 + 24#32).extractLsb' 2 10) = x3w6 := by
    dsimp only [im5, im4, im3, im2, im1, im0]; simp (disch := decide) only [imem_write_sp_ne]; rfl
  have hr7 : im6.readWord ((0x0f9c#32 + 28#32).extractLsb' 2 10) = x3w7 := by
    dsimp only [im6, im5, im4, im3, im2, im1, im0]; simp (disch := decide) only [imem_write_sp_ne]
    rfl
  obtain ⟨e14_0, he0, hld0⟩ := c1_p0x_limb_exec 0x0c2c 0 (by decide) (by decide) c1P0x0_1 c1P0x0_2
    (im := im) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := x13) (x14 := x14) (x15 := x15)
    (x26 := x26) (x27 := x27) (x2i := x2_0) hload (by decide)
  obtain ⟨e14_1, he1, hld1⟩ := c1_p0x_limb_exec 0x0c3c 4 (by decide) (by decide) c1P0x1_1 c1P0x1_2
    (im := im0) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w0)
    (x14 := e14_0) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_1) hld0 (by decide)
  rw [hr1] at he1 hld1
  obtain ⟨e14_2, he2, hld2⟩ := c1_p0x_limb_exec 0x0c4c 8 (by decide) (by decide) c1P0x2_1 c1P0x2_2
    (im := im1) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w1)
    (x14 := e14_1) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_2) hld1 (by decide)
  rw [hr2] at he2 hld2
  obtain ⟨e14_3, he3, hld3⟩ := c1_p0x_limb_exec 0x0c5c 12 (by decide) (by decide) c1P0x3_1 c1P0x3_2
    (im := im2) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w2)
    (x14 := e14_2) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_3) hld2 (by decide)
  rw [hr3] at he3 hld3
  obtain ⟨e14_4, he4, hld4⟩ := c1_p0x_limb_exec 0x0c6c 16 (by decide) (by decide) c1P0x4_1 c1P0x4_2
    (im := im3) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w3)
    (x14 := e14_3) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_4) hld3 (by decide)
  rw [hr4] at he4 hld4
  obtain ⟨e14_5, he5, hld5⟩ := c1_p0x_limb_exec 0x0c7c 20 (by decide) (by decide) c1P0x5_1 c1P0x5_2
    (im := im4) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w4)
    (x14 := e14_4) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_5) hld4 (by decide)
  rw [hr5] at he5 hld5
  obtain ⟨e14_6, he6, hld6⟩ := c1_p0x_limb_exec 0x0c8c 24 (by decide) (by decide) c1P0x6_1 c1P0x6_2
    (im := im5) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w5)
    (x14 := e14_5) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_6) hld5 (by decide)
  rw [hr6] at he6 hld6
  obtain ⟨e14_7, he7, hld7⟩ := c1_p0x_limb_exec 0x0c9c 28 (by decide) (by decide) c1P0x7_1 c1P0x7_2
    (im := im6) (ra := ra) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8)
    (x9 := x9) (x10 := x10) (x11 := x11) (mask := mask) (x13 := w6)
    (x14 := e14_6) (x15 := x15) (x26 := x26) (x27 := x27) (x2i := x2_7) hld6 (by decide)
  rw [hr7] at he7 hld7
  have heAll :=
    ((((((he0.trans he1).trans he2).trans he3).trans he4).trans he5).trans he6).trans he7
  have hRwNew : readWords im7 0x0f9c#32 8 = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    rw [readWords8_of_sp]
    have h0a : (0x0f9c#32 : BitVec 32).extractLsb' 2 10 =
        (0x0f9c#32 + BitVec.ofNat 32 0).extractLsb' 2 10 := rfl
    dsimp only [im7, im6, im5, im4, im3, im2, im1, im0]
    rw [h0a]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
  have hRwZ2 : readWords im7 (0x0f9c#32 + 32#32) 8 = readWords im (0x0f9c#32 + 32#32) 8 := by
    dsimp only [im7, im6, im5, im4, im3, im2, im1, im0]
    simp (disch := first | decide | exact Or.inr (Or.inl rfl) | exact Or.inl (by decide)) only
      [readWords_write_outside_sp]
  have hIter : im7.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
      im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) := by
    dsimp only [im7, im6, im5, im4, im3, im2, im1, im0]
    simp (disch := decide) only [imem_write_sp_ne]
  rw [hGd 0 (by decide), hGd 1 (by decide), hGd 2 (by decide), hGd 3 (by decide),
    hGd 4 (by decide), hGd 5 (by decide), hGd 6 (by decide), hGd 7 (by decide)]
  exact ⟨_, im7, heAll, hld7, rfl, rfl, rfl, rfl, rfl, hRwNew, hRwZ2, hIter⟩

public theorem c1_p0z_all8_exec {im : Imem} {c : BioCoreState}
    {z3_0 z3_1 z3_2 z3_3 z3_4 z3_5 z3_6 z3_7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0cac#32) (hsp : c.regs.X2 = 0x0f9c#32) :
    let z2 := readWords im (0x0f9c#32 + 32#32) 8
    let mask := c.regs.X12
    let z2n0 := z2.getD 0 0#32 ^^^ ((z3_0 ^^^ z2.getD 0 0#32) &&& mask)
    let z2n1 := z2.getD 1 0#32 ^^^ ((z3_1 ^^^ z2.getD 1 0#32) &&& mask)
    let z2n2 := z2.getD 2 0#32 ^^^ ((z3_2 ^^^ z2.getD 2 0#32) &&& mask)
    let z2n3 := z2.getD 3 0#32 ^^^ ((z3_3 ^^^ z2.getD 3 0#32) &&& mask)
    let z2n4 := z2.getD 4 0#32 ^^^ ((z3_4 ^^^ z2.getD 4 0#32) &&& mask)
    let z2n5 := z2.getD 5 0#32 ^^^ ((z3_5 ^^^ z2.getD 5 0#32) &&& mask)
    let z2n6 := z2.getD 6 0#32 ^^^ ((z3_6 ^^^ z2.getD 6 0#32) &&& mask)
    let z2n7 := z2.getD 7 0#32 ^^^ ((z3_7 ^^^ z2.getD 7 0#32) &&& mask)
    let z3n0 := z3_0 ^^^ ((z3_0 ^^^ z2.getD 0 0#32) &&& mask)
    let z3n1 := z3_1 ^^^ ((z3_1 ^^^ z2.getD 1 0#32) &&& mask)
    let z3n2 := z3_2 ^^^ ((z3_2 ^^^ z2.getD 2 0#32) &&& mask)
    let z3n3 := z3_3 ^^^ ((z3_3 ^^^ z2.getD 3 0#32) &&& mask)
    let z3n4 := z3_4 ^^^ ((z3_4 ^^^ z2.getD 4 0#32) &&& mask)
    let z3n5 := z3_5 ^^^ ((z3_5 ^^^ z2.getD 5 0#32) &&& mask)
    let z3n6 := z3_6 ^^^ ((z3_6 ^^^ z2.getD 6 0#32) &&& mask)
    let z3n7 := z3_7 ^^^ ((z3_7 ^^^ z2.getD 7 0#32) &&& mask)
    ∃ c',
      CoreExec c1Img 1
        (c1P0zLimbEvs 0x0cac (z2.getD 7 0#32) z3_7 z2n7 ++
         c1P0zLimbEvs 0x0cc0 (z2.getD 0 0#32) z3_0 z2n0 ++
         c1P0zLimbEvs 0x0cd4 (z2.getD 1 0#32) z3_1 z2n1 ++
         c1P0zLimbEvs 0x0ce8 (z2.getD 2 0#32) z3_2 z2n2 ++
         c1P0zLimbEvs 0x0cfc (z2.getD 3 0#32) z3_3 z2n3 ++
         c1P0zLimbEvs 0x0d10 (z2.getD 4 0#32) z3_4 z2n4 ++
         c1P0zLimbEvs 0x0d24 (z2.getD 5 0#32) z3_5 z2n5 ++
         c1P0zLimbEvs 0x0d38 (z2.getD 6 0#32) z3_6 z2n6) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0d4c#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      c'.regs.X10 = z3n0 ∧ c'.regs.X11 = z3n1 ∧ c'.regs.X3 = z3n2 ∧ c'.regs.X4 = z3n3 ∧
      c'.regs.X5 = z3n4 ∧ c'.regs.X6 = z3n5 ∧ c'.regs.X7 = z3n6 ∧ c'.eventMask = z3n7 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  have hR8 := readWords8_of_sp im (0x0f9c#32 + 32#32)
  have hGd : ∀ i, i < 8 → (readWords im (0x0f9c#32 + 32#32) 8).getD i 0#32 =
      im.readWord ((0x0f9c#32 + BitVec.ofNat 32 (32 + 4 * i)).extractLsb' 2 10) := by
    intro i hi; rw [hR8]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let w0 := im.readWord ((0x0f9c#32 + 32#32).extractLsb' 2 10)
  let w1 := im.readWord ((0x0f9c#32 + 36#32).extractLsb' 2 10)
  let w2 := im.readWord ((0x0f9c#32 + 40#32).extractLsb' 2 10)
  let w3 := im.readWord ((0x0f9c#32 + 44#32).extractLsb' 2 10)
  let w4 := im.readWord ((0x0f9c#32 + 48#32).extractLsb' 2 10)
  let w5 := im.readWord ((0x0f9c#32 + 52#32).extractLsb' 2 10)
  let w6 := im.readWord ((0x0f9c#32 + 56#32).extractLsb' 2 10)
  let w7 := im.readWord ((0x0f9c#32 + 60#32).extractLsb' 2 10)
  let d0 := (z3_0 ^^^ w0) &&& mask; let d1 := (z3_1 ^^^ w1) &&& mask
  let d2 := (z3_2 ^^^ w2) &&& mask; let d3 := (z3_3 ^^^ w3) &&& mask
  let d4 := (z3_4 ^^^ w4) &&& mask; let d5 := (z3_5 ^^^ w5) &&& mask
  let d6 := (z3_6 ^^^ w6) &&& mask; let d7 := (z3_7 ^^^ w7) &&& mask
  let c0 : BioCoreState := ⟨0x0cac#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
    x13, x14, x15⟩, x26, x27, false, none⟩
  let c1 : BioCoreState := ⟨0x0cc0#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask,
    w7 ^^^ d7, z3_7, d7⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c2 : BioCoreState := ⟨0x0cd4#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, z3_0 ^^^ d0, x11,
    mask, w0 ^^^ d0, z3_0, d0⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c3 : BioCoreState := ⟨0x0ce8#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, z3_0 ^^^ d0,
    z3_1 ^^^ d1, mask, w1 ^^^ d1, z3_1, d1⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c4 : BioCoreState := ⟨0x0cfc#32, ⟨ra, 0x0f9c#32, z3_2 ^^^ d2, x4, x5, x6, x7, x8, x9,
    z3_0 ^^^ d0, z3_1 ^^^ d1, mask, w2 ^^^ d2, z3_2, d2⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c5 : BioCoreState := ⟨0x0d10#32, ⟨ra, 0x0f9c#32, z3_2 ^^^ d2, z3_3 ^^^ d3, x5, x6, x7, x8, x9,
    z3_0 ^^^ d0, z3_1 ^^^ d1, mask, w3 ^^^ d3, z3_3, d3⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c6 : BioCoreState := ⟨0x0d24#32, ⟨ra, 0x0f9c#32, z3_2 ^^^ d2, z3_3 ^^^ d3, z3_4 ^^^ d4, x6,
    x7, x8, x9, z3_0 ^^^ d0, z3_1 ^^^ d1, mask, w4 ^^^ d4, z3_4, d4⟩, x26, z3_7 ^^^ d7, false, none⟩
  let c7 : BioCoreState := ⟨0x0d38#32, ⟨ra, 0x0f9c#32, z3_2 ^^^ d2, z3_3 ^^^ d3, z3_4 ^^^ d4,
    z3_5 ^^^ d5, x7, x8, x9, z3_0 ^^^ d0, z3_1 ^^^ d1, mask, w5 ^^^ d5, z3_5, d5⟩,
    x26, z3_7 ^^^ d7, false, none⟩
  let c8 : BioCoreState := ⟨0x0d4c#32, ⟨ra, 0x0f9c#32, z3_2 ^^^ d2, z3_3 ^^^ d3, z3_4 ^^^ d4,
    z3_5 ^^^ d5, z3_6 ^^^ d6, x8, x9, z3_0 ^^^ d0, z3_1 ^^^ d1, mask, w6 ^^^ d6, z3_6, d6⟩,
    x26, z3_7 ^^^ d7, false, none⟩
  have h7 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0cac w7 z3_7 (w7 ^^^ d7)) c0 im c1 im :=
    (c1_p0z_limb_exec 0x0cac 60 .x27 (by decide) (by decide) c1P0z7_1 c1P0z7_2
      (c := c0) (z3i := z3_7) hload rfl rfl rfl rfl (by decide)).1
  have h0 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0cc0 w0 z3_0 (w0 ^^^ d0)) c1 im c2 im :=
    (c1_p0z_limb_exec 0x0cc0 32 .x10 (by decide) (by decide) c1P0z0_1 c1P0z0_2
      (c := c1) (z3i := z3_0) hload rfl rfl rfl rfl (by decide)).1
  have h1 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0cd4 w1 z3_1 (w1 ^^^ d1)) c2 im c3 im :=
    (c1_p0z_limb_exec 0x0cd4 36 .x11 (by decide) (by decide) c1P0z1_1 c1P0z1_2
      (c := c2) (z3i := z3_1) hload rfl rfl rfl rfl (by decide)).1
  have h2 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0ce8 w2 z3_2 (w2 ^^^ d2)) c3 im c4 im :=
    (c1_p0z_limb_exec 0x0ce8 40 .x3 (by decide) (by decide) c1P0z2_1 c1P0z2_2
      (c := c3) (z3i := z3_2) hload rfl rfl rfl rfl (by decide)).1
  have h3 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0cfc w3 z3_3 (w3 ^^^ d3)) c4 im c5 im :=
    (c1_p0z_limb_exec 0x0cfc 44 .x4 (by decide) (by decide) c1P0z3_1 c1P0z3_2
      (c := c4) (z3i := z3_3) hload rfl rfl rfl rfl (by decide)).1
  have h4 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0d10 w4 z3_4 (w4 ^^^ d4)) c5 im c6 im :=
    (c1_p0z_limb_exec 0x0d10 48 .x5 (by decide) (by decide) c1P0z4_1 c1P0z4_2
      (c := c5) (z3i := z3_4) hload rfl rfl rfl rfl (by decide)).1
  have h5 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0d24 w5 z3_5 (w5 ^^^ d5)) c6 im c7 im :=
    (c1_p0z_limb_exec 0x0d24 52 .x6 (by decide) (by decide) c1P0z5_1 c1P0z5_2
      (c := c6) (z3i := z3_5) hload rfl rfl rfl rfl (by decide)).1
  have h6 : CoreExec c1Img 1 (c1P0zLimbEvs 0x0d38 w6 z3_6 (w6 ^^^ d6)) c7 im c8 im :=
    (c1_p0z_limb_exec 0x0d38 56 .x7 (by decide) (by decide) c1P0z6_1 c1P0z6_2
      (c := c7) (z3i := z3_6) hload rfl rfl rfl rfl (by decide)).1
  rw [hGd 0 (by decide), hGd 1 (by decide), hGd 2 (by decide), hGd 3 (by decide),
    hGd 4 (by decide), hGd 5 (by decide), hGd 6 (by decide), hGd 7 (by decide)]
  exact ⟨c8, (((((((h7.trans h0).trans h1).trans h2).trans h3).trans h4).trans h5).trans h6),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1_d_limb_then (pc0 off szLw szSub : Nat) (rSrc : Kraken.RISCV.Reg)
    (hOff : off ≤ 24) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 3 = some (c1DLimbOps1 pc0 off szLw))
    (h2 : c1Img.decodeSLBlock (pc0 + szLw + 8) 4 = some (c1DLimbOps2 (pc0 + szLw +
      8) off szSub rSrc))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {ri bout : BitVec 32}
    (he0 : CoreExec c1Img 1 evs0 c0 im0 c1 im1)
    (hload : c1Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0) (hsp : c1.regs.X2 = 0x0f9c#32)
    (hPcLt : pc0 + szLw + szSub + 16 < 2 ^ 32)
    (hRne : rSrc ≠ .x8 ∧ rSrc ≠ .x9 ∧ rSrc ≠ .x13)
    (hStep : subStep3 (im1.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10))
      (getSReg c1 rSrc) c1.regs.X8 = (ri, bout)) :
    let x3i := im1.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let c' := { setSReg (setSReg (setSReg c1 .x13 ri) .x9 (if x3i.ult c1.regs.X8 then 1#32 else
      0#32))
      .x8 bout with pc := BitVec.ofNat 32 (pc0 + szLw + szSub + 16) }
    CoreExec c1Img 1 (evs0 ++ c1LocEvs [pc0, pc0 + szLw, pc0 + szLw + 4, pc0 + szLw + 8,
        pc0 + szLw + 12, pc0 + szLw + 12 + szSub, pc0 + szLw + 14 + szSub])
      c0 im0 c' (im1.writeWord ((0x0f9c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c1Img.Loaded (im1.writeWord ((0x0f9c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  obtain ⟨he1, hld1, ht1, hp1⟩ :=
    c1_d_limb_exec pc0 off szLw szSub rSrc hOff hMod h1 h2 hload hnt hnp hpc hsp hPcLt hRne
  have hFst := congrArg Prod.fst hStep
  have hSnd := congrArg Prod.snd hStep
  dsimp only [subStep3] at hFst hSnd
  dsimp only at he1 hld1 ht1 hp1
  rw [hFst, hSnd] at he1 ht1 hp1
  rw [hFst] at hld1
  exact ⟨he0.trans he1, hld1, ht1, hp1⟩

private theorem c1_dacb_limb_then (pc0 off szAdd szEnd : Nat) (rd : Kraken.RISCV.Reg)
    (hOff : 64 ≤ off ∧ off ≤ 88) (hMod : off % 4 = 0)
    (h1 : c1Img.decodeSLBlock pc0 5 = some (c1DacbOps1 pc0 off szAdd))
    (h2 : c1Img.decodeSLBlock (pc0 + 10 + szAdd) 4 =
      some (c1DacbOps2 (pc0 + 10 + szAdd) szEnd rd))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {cbI ri cout : BitVec 32}
    (he0 : CoreExec c1Img 1 evs0 c0 im0 c1 im1)
    (hload : c1Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0) (hsp : c1.regs.X2 = 0x0f9c#32)
    (hPcLt : pc0 + 18 + szAdd + szEnd < 2 ^ 32)
    (hRdNe : rd ≠ .x5 ∧ rd ≠ .x6 ∧ rd ≠ .x13 ∧ rd ≠ .x14)
    (hStep : addStep3 (im1.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10))
      cbI c1.regs.X5 = (ri, cout)) :
    let daI := im1.readWord ((0x0f9c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let k1 : BitVec 32 := if (daI + cbI).ult cbI then 1#32 else 0#32
    let c' := { setSReg (setSReg (setSReg (setSReg (setSReg c1 .x13 ri) .x14 cbI) .x6 k1) rd ri)
      .x5 cout with pc := BitVec.ofNat 32 (pc0 + 18 + szAdd + szEnd) }
    CoreExec c1Img 1 (evs0 ++ c1DacbLimbEvs pc0 szAdd daI cbI) c0 im0 c' im1 ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  obtain ⟨he1, ht1, hp1⟩ :=
    c1_dacb_limb_exec pc0 off szAdd szEnd rd hOff hMod h1 h2 (cbI := cbI)
      hload hnt hnp hpc hsp hPcLt hRdNe
  have hFst := congrArg Prod.fst hStep
  have hSnd := congrArg Prod.snd hStep
  dsimp only [addStep3] at hFst hSnd
  dsimp only at he1 ht1 hp1
  rw [hSnd, hFst] at he1 ht1 hp1
  exact ⟨he0.trans he1, ht1, hp1⟩

public theorem c1_d_phase_exec {im : Imem} {c : BioCoreState}
    {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d4c#32) (hsp : c.regs.X2 = 0x0f9c#32) :
    let x3New := readWords im 0x0f9c#32 8
    let z3New := [c.regs.X10, c.regs.X11, c.regs.X3, c.regs.X4,
      c.regs.X5, c.regs.X6, c.regs.X7, c.eventMask]
    ∃ c' im',
      CoreExec c1Img 1 (c1DPhaseEvs ++ c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0e18#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      c'.regs.X12 = (readWords im' (0x0f9c#32 + 64#32) 8).getD 7 0#32 ∧
      readWords im' 0x0f9c#32 8 = x3New ∧
      readWords im' (0x0f9c#32 + 32#32) 8 = readWords im (0x0f9c#32 + 32#32) 8 ∧
      im'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
        im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) ∧
      limbs32Val (readWords im' (0x0f9c#32 + 64#32) 8) % p25519 =
        (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
          (limbs32Val x3New + (p25519 - limbs32Val z3New % p25519))) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, z2, z3, z4, z5, z6, x8, x9, z0, z1, x12, x13, x14, x15⟩,
    x26, z7, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let x0 := im.readWord ((0x0f9c#32 + 0#32).extractLsb' 2 10)
  let x1 := im.readWord ((0x0f9c#32 + 4#32).extractLsb' 2 10)
  let x2 := im.readWord ((0x0f9c#32 + 8#32).extractLsb' 2 10)
  let x3 := im.readWord ((0x0f9c#32 + 12#32).extractLsb' 2 10)
  let x4 := im.readWord ((0x0f9c#32 + 16#32).extractLsb' 2 10)
  let x5 := im.readWord ((0x0f9c#32 + 20#32).extractLsb' 2 10)
  let x6 := im.readWord ((0x0f9c#32 + 24#32).extractLsb' 2 10)
  let x7 := im.readWord ((0x0f9c#32 + 28#32).extractLsb' 2 10)
  have hX3Eq : readWords im 0x0f9c#32 8 = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    rw [readWords8_of_sp]; rfl
  obtain ⟨heT1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0d4c 5 c1DTop1Ops c1DTop1_chk
    (c := ⟨0x0d4c#32, ⟨ra, 0x0f9c#32, z2, z3, z4, z5, z6, x8, x9, z0, z1, x12, x13, x14, x15⟩,
      x26, z7, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [c1DTop1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 28 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c1DTop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT1
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (0x0d4c#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x0d5e#32 from rfl] at heT1
  obtain ⟨heT12, _, _, _⟩ := c1_sl_then 0x0d5e 6 c1DTop2Ops c1DTop2_chk heT1 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1DTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT12
  simp only [BitVec.zero_add,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = (0x80000000#32 : BitVec 32) from rfl,
    show im.readWord ((0x0f9c#32 + 28#32).extractLsb' 2 10) = x7 from rfl,
    show (0x0d5e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 = 0x0d6e#32 from rfl]
    at heT12
  rcases hTop : subPreFoldTop x7 z7 with ⟨b0, base7⟩
  have hb0Eq : (((if x7.ult z7 then 1#32 else 0#32) <<< 1) - (x7 - z7).ushiftRight 31 + 1#32) *
      19#32 = b0 := by have := congrArg Prod.fst hTop; exact this
  have hbase7Eq : 0x80000000#32 ||| (x7 - z7) = base7 := by
    have := congrArg Prod.snd hTop; exact this
  rw [hb0Eq, hbase7Eq] at heT12
  rcases hs0 : subStep3 x0 z0 b0 with ⟨d0, b1⟩
  rcases hs1 : subStep3 x1 z1 b1 with ⟨d1, b2⟩
  rcases hs2 : subStep3 x2 z2 b2 with ⟨d2, b3⟩
  rcases hs3 : subStep3 x3 z3 b3 with ⟨d3, b4⟩
  rcases hs4 : subStep3 x4 z4 b4 with ⟨d4, b5⟩
  rcases hs5 : subStep3 x5 z5 b5 with ⟨d5, b6⟩
  rcases hs6 : subStep3 x6 z6 b6 with ⟨d6, b7⟩
  obtain ⟨heT0, hld0, ht0, hp0⟩ := c1_d_limb_then 0x0d6e 0 2 2 .x10 (by decide) (by decide)
    c1D0_1 c1D0_2 heT12 hload rfl rfl rfl rfl (by decide) (by decide) hs0
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get] at heT0 hld0
  obtain ⟨heT1b, hld1, ht1, hp1⟩ := c1_d_limb_then 0x0d82 4 2 2 .x11 (by decide) (by decide)
    c1D1_1 c1D1_2 heT0 hld0 ht0 hp0 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs1)
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get] at heT1b hld1
  obtain ⟨heT2b, hld2, ht2, hp2⟩ := c1_d_limb_then 0x0d96 8 2 4 .x3 (by decide) (by decide)
    c1D2_1 c1D2_2 heT1b hld1 ht1 hp1 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs2)
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get] at heT2b hld2
  obtain ⟨heT3, hld3, ht3, hp3⟩ := c1_d_limb_then 0x0dac 12 4 4 .x4 (by decide) (by decide)
    c1D3_1 c1D3_2 heT2b hld2 ht2 hp2 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs3)
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get] at heT3 hld3
  obtain ⟨he45a, hld4, _, _⟩ := c1_sl_then 0x0dc4 6 c1DLimb45OpsA c1D45A_chk heT3 hld3 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1DLimb45OpsA, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 16 (by decide) (by decide), trivial, trivial, trivial, trivial,
          c1_sp_stk 80 (by decide) (by decide), trivial⟩)
  dsimp only [c1DLimb45OpsA, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he45a hld4
  simp only [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (80 : Int64).toBitVec.setWidth 32 = 80#32 from rfl,
    show (0x0dc4#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x0dda#32 from rfl]
    at he45a hld4
  simp (disch := decide) only [imem_write_sp_ne] at he45a hld4
  have hd4Eq : (x4 - b4) - z4 = d4 := by have := congrArg Prod.fst hs4; exact this
  rw [show im.readWord ((0x0f9c#32 + 16#32).extractLsb' 2 10) = x4 from rfl, hd4Eq] at he45a hld4
  obtain ⟨he45b, _, _, _⟩ := c1_sl_then 0x0dda 4 c1DLimb45OpsB c1D45B_chk he45a hld4 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1DLimb45OpsB, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c1_sp_loc 20 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
  dsimp only [c1DLimb45OpsB, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he45b
  simp only [show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (0x0dda#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32 = 0x0de8#32 from rfl] at he45b
  simp (disch := decide) only [imem_write_sp_ne] at he45b
  have hb5Eq : (if (x4 - b4).ult z4 then 1#32 else 0#32) + (if x4.ult b4 then 1#32 else 0#32) =
    b5 :=
    congrArg Prod.snd hs4
  rw [show im.readWord ((0x0f9c#32 + 20#32).extractLsb' 2 10) = x5 from rfl, hb5Eq] at he45b
  obtain ⟨he45c, hld5, _, _⟩ := c1_sl_then 0x0de8 4 c1DLimb45OpsC c1D45C_chk he45b hld4 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1DLimb45OpsC, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, c1_sp_stk 84 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c1DLimb45OpsC, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he45c hld5
  simp only [show (84 : Int64).toBitVec.setWidth 32 = 84#32 from rfl,
    show (0x0de8#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0df4#32 from rfl] at he45c hld5
  have hd5Eq : (x5 - b5) - z5 = d5 := congrArg Prod.fst hs5
  have hb6Eq : (if (x5 - b5).ult z5 then 1#32 else 0#32) + (if x5.ult b5 then 1#32 else 0#32) =
    b6 :=
    congrArg Prod.snd hs5
  rw [hd5Eq, hb6Eq] at he45c
  rw [hd5Eq] at hld5
  obtain ⟨heT6, hld6, _, _⟩ := c1_d_limb_then 0x0df4 24 4 4 .x7 (by decide) (by decide)
    c1D6_1 c1D6_2 he45c hld5 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs6)
  dsimp only [setSReg, getSReg, BioRegs.set, BioRegs.get] at heT6 hld6
  obtain ⟨heTl, hld7, _, _⟩ := c1_sl_then 0x0e0c 4 c1DTailOps c1DTail_chk heT6 hld6 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c1DTailOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, c1_sp_stk 92 (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [c1DTailOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heTl hld7
  simp only [show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (0x0e0c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0e14#32 from rfl] at heTl hld7
  obtain ⟨cCall, hcCall, heJ⟩ := c1_jal_call 0x0e14 .x1 (-3152) 4 0x0e18#32 0x01c4#32
    c1FeMulJal_chk (by decide) (by decide) heTl hld7 rfl rfl rfl
  let imD := (((((((im.writeWord ((0x0f9c#32 + BitVec.ofNat 32 (64 +
    0)).extractLsb' 2 10) d0).writeWord
    ((0x0f9c#32 + BitVec.ofNat 32 (64 + 4)).extractLsb' 2 10) d1).writeWord
    ((0x0f9c#32 + BitVec.ofNat 32 (64 + 8)).extractLsb' 2 10) d2).writeWord
    ((0x0f9c#32 + BitVec.ofNat 32 (64 + 12)).extractLsb' 2 10) d3).writeWord
    ((0x0f9c#32 + 80#32).extractLsb' 2 10) d4).writeWord
    ((0x0f9c#32 + 84#32).extractLsb' 2 10) d5).writeWord
    ((0x0f9c#32 + BitVec.ofNat 32 (64 + 24)).extractLsb' 2 10) d6).writeWord
    ((0x0f9c#32 + 92#32).extractLsb' 2 10) (base7 - b7)
  obtain ⟨cF, imF, heMul, hldF, htF, hpF, hpcF, _, hspF, _, h12F, hAgF, hModF⟩ :=
    c1_fe_mul_spec (c := cCall) (im := imD) (sp := 0x0f9c#32) (out := 0x0f9c#32 + 64#32)
      (bPtr := 0x0f9c#32 + 64#32) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3)
      (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7)
      hld7 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have heAll := heJ.trans heMul
  rw [hcCall] at hpcF; dsimp only [setSReg, BioRegs.set] at hpcF
  rw [show (0x0e18#32 : BitVec 32) &&& ~~~1#32 = 0x0e18#32 from rfl] at hpcF
  have hDRead : readWords imD (0x0f9c#32 + 64#32) 8 =
      subPreFold8 x0 x1 x2 x3 x4 x5 x6 x7 z0 z1 z2 z3 z4 z5 z6 z7 := by
    rw [readWords8_of_sp]
    simp only [subPreFold8, hTop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, imD]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same,
      show (0x0f9c#32 + 64#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 64 from rfl,
      show (0x0f9c#32 + 64#32 + 4#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 68 from rfl,
      show (0x0f9c#32 + 64#32 + 8#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 72 from rfl,
      show (0x0f9c#32 + 64#32 + 12#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 76 from rfl,
      show (0x0f9c#32 + 64#32 + 16#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 80 from rfl,
      show (0x0f9c#32 + 64#32 + 20#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 84 from rfl,
      show (0x0f9c#32 + 64#32 + 24#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 88 from rfl,
      show (0x0f9c#32 + 64#32 + 28#32 : BitVec 32) = 0x0f9c#32 + BitVec.ofNat 32 92 from rfl]
  have hModOut : limbs32Val (readWords imF (0x0f9c#32 + 64#32) 8) % p25519 =
      (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
        (limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] +
          (p25519 - limbs32Val [z0, z1, z2, z3, z4, z5, z6, z7] % p25519))) % p25519 := by
    rw [hModF, hDRead, Nat.mul_mod,
      feSub_mod_eq (subPreFold8_mod_p25519 x0 x1 x2 x3 x4 x5 x6 x7 z0 z1 z2 z3 z4 z5 z6 z7),
      feSub_mod_eq_add_sub, ← Nat.mul_mod]
  have hPreX3 : readWords imD 0x0f9c#32 8 = readWords im 0x0f9c#32 8 := by
    dsimp only [imD]
    simp (disch := first | decide | exact Or.inl rfl | exact Or.inr (by decide)) only
      [readWords_write_outside_sp]
  have hPreZ2 : readWords imD (0x0f9c#32 + 32#32) 8 = readWords im (0x0f9c#32 + 32#32) 8 := by
    dsimp only [imD]
    simp (disch := first | decide | exact Or.inr (Or.inl rfl) | exact Or.inr (by decide)) only
      [readWords_write_outside_sp]
  have hPreIt : imD.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
      im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) := by
    dsimp only [imD]
    simp (disch := decide) only [imem_write_sp_ne]
  have hX3F : readWords imF 0x0f9c#32 8 = readWords im 0x0f9c#32 8 := by
    rw [← hPreX3, readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgF ((0x0f9c#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide))]
  have hZ2F : readWords imF (0x0f9c#32 + 32#32) 8 = readWords im (0x0f9c#32 + 32#32) 8 := by
    rw [← hPreZ2, readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgF ((0x0f9c#32 + 32#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgF ((0x0f9c#32 + 32#32 + 28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide))]
  have hItF : imF.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
      im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) := by
    rw [← hPreIt]
    exact hAgF _ (Or.inr (by decide)) (Or.inr (by decide))
  have h12Gd : (readWords imF (0x0f9c#32 + 64#32) 8).getD 7 0#32 =
      imF.readWord ((0x0f9c#32 + 64#32 + 28#32).extractLsb' 2 10) := by
    rw [readWords8_of_sp]; rfl
  rw [hX3Eq]
  refine ⟨cF, imF, coreExec_castEvs heAll ?_, hldF, htF, hpF, hpcF, hspF, by rw [h12Gd]; exact h12F,
    by rw [hX3F, hX3Eq], hZ2F, hItF, hModOut⟩
  have hPre :
      ((((((((((([(0x0d4c#32, .local), (0x0d50#32, .local), (0x0d54#32, .local),
        (0x0d58#32, .local), (0x0d5c#32, .local)] ++
        [(0x0d5e#32, .local), (0x0d60#32, .local), (0x0d62#32, .local),
         (0x0d64#32, .local), (0x0d68#32, .local), (0x0d6c#32, .local)]) ++
        c1LocEvs [0x0d6e, 0x0d6e + 2, 0x0d6e + 2 + 4, 0x0d6e + 2 + 8, 0x0d6e + 2 + 12,
          0x0d6e + 2 + 12 + 2, 0x0d6e + 2 + 14 + 2]) ++
        c1LocEvs [0x0d82, 0x0d82 + 2, 0x0d82 + 2 + 4, 0x0d82 + 2 + 8, 0x0d82 + 2 + 12,
          0x0d82 + 2 + 12 + 2, 0x0d82 + 2 + 14 + 2]) ++
        c1LocEvs [0x0d96, 0x0d96 + 2, 0x0d96 + 2 + 4, 0x0d96 + 2 + 8, 0x0d96 + 2 + 12,
          0x0d96 + 2 + 12 + 4, 0x0d96 + 2 + 14 + 4]) ++
        c1LocEvs [0x0dac, 0x0dac + 4, 0x0dac + 4 + 4, 0x0dac + 4 + 8, 0x0dac + 4 + 12,
          0x0dac + 4 + 12 + 4, 0x0dac + 4 + 14 + 4]) ++
        [(0x0dc4#32, .local), (0x0dc8#32, .local), (0x0dcc#32, .local), (0x0dd0#32, .local),
         (0x0dd4#32, .local), (0x0dd8#32, .local)]) ++
        [(0x0dda#32, .local), (0x0ddc#32, .local), (0x0de0#32, .local), (0x0de4#32, .local)]) ++
        [(0x0de8#32, .local), (0x0dec#32, .local), (0x0df0#32, .local), (0x0df2#32, .local)]) ++
        c1LocEvs [0x0df4, 0x0df4 + 4, 0x0df4 + 4 + 4, 0x0df4 + 4 + 8, 0x0df4 + 4 + 12,
          0x0df4 + 4 + 12 + 4, 0x0df4 + 4 + 14 + 4]) ++
        [(0x0e0c#32, .local), (0x0e0e#32, .local), (0x0e10#32, .local), (0x0e12#32, .local)]) ++
        [(0x0e14#32, .local)] : List (BitVec 32 × CommEvent)) = c1DPhaseEvs := rfl
  rw [hPre]

public theorem c1_dacb_phase_exec {im : Imem} {c : BioCoreState}
    {cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7 t2_0 t2_1 t2_2 t2_3 t2_4 t2_5 t2_6 t2_7
      e0 e1 e2 e3 e4 e5 e6 e7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e18#32) (hsp : c.regs.X2 = 0x0f9c#32)
    (h12 : c.regs.X12 = (readWords im (0x0f9c#32 + 64#32) 8).getD 7 0#32) :
    let da := readWords im (0x0f9c#32 + 64#32) 8
    ∃ c' im',
      CoreExec c1Img 1
        ([(0x0e18#32, CommEvent.push 2 (da.getD 7 0#32)), (0x0e1a#32, CommEvent.local),
          (0x0e1c#32, CommEvent.pop 3 cb7)] ++
         c1LocEvs [0x0e1e, 0x0e20, 0x0e24, 0x0e28, 0x0e2c, 0x0e2e, 0x0e30, 0x0e34, 0x0e38] ++
         c1DacbLimbEvs 0x0e3c 2 (da.getD 0 0#32) cb0 ++
         c1DacbLimbEvs 0x0e52 4 (da.getD 1 0#32) cb1 ++
         c1DacbLimbEvs 0x0e6c 2 (da.getD 2 0#32) cb2 ++
         c1DacbLimbEvs 0x0e82 4 (da.getD 3 0#32) cb3 ++
         c1DacbLimbEvs 0x0e9c 2 (da.getD 4 0#32) cb4 ++
         c1DacbLimbEvs 0x0eb2 4 (da.getD 5 0#32) cb5 ++
         c1DacbLimbEvs 0x0ecc 2 (da.getD 6 0#32) cb6 ++
         c1LocEvs [0x0ee2, 0x0ee4, 0x0ee6, 0x0ee8] ++
         feSqrRegEvs 0x0648 0x0544 ++
         c1LocEvs [0x0eec, 0x0eee, 0x0ef0] ++
         c1FeMulBfifoEvs t2_0 t2_1 t2_2 t2_3 t2_4 t2_5 t2_6 t2_7 e0 e1 e2 e3 e4 e5 e6 e7)
        c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0ef4#32 ∧ c'.regs.X2 = 0x0f9c#32 ∧
      im'.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
        im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) ∧
      limbs32Val (readWords im' 0x0f9c#32 8) % p25519 =
        ((limbs32Val da + limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]) *
         (limbs32Val da + limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7])) % p25519 ∧
      limbs32Val (readWords im' (0x0f9c#32 + 32#32) 8) % p25519 =
        (limbs32Val [t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7] *
         limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7]) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp h12 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let d0 := im.readWord ((0x0f9c#32 + 64#32).extractLsb' 2 10)
  let d1 := im.readWord ((0x0f9c#32 + 68#32).extractLsb' 2 10)
  let d2 := im.readWord ((0x0f9c#32 + 72#32).extractLsb' 2 10)
  let d3 := im.readWord ((0x0f9c#32 + 76#32).extractLsb' 2 10)
  let d4 := im.readWord ((0x0f9c#32 + 80#32).extractLsb' 2 10)
  let d5 := im.readWord ((0x0f9c#32 + 84#32).extractLsb' 2 10)
  let d6 := im.readWord ((0x0f9c#32 + 88#32).extractLsb' 2 10)
  let d7 := im.readWord ((0x0f9c#32 + 92#32).extractLsb' 2 10)
  have hDaEq : readWords im (0x0f9c#32 + 64#32) 8 = [d0, d1, d2, d3, d4, d5, d6, d7] := by
    rw [readWords8_of_sp]; rfl
  rw [hDaEq] at h12 ⊢; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at h12 ⊢
  rcases h12 with rfl
  obtain ⟨heT1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0e18 6 c1DacbTop1Ops c1DacbTop1_chk
    (c := ⟨0x0e18#32, ⟨ra, 0x0f9c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, d7, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [cb7]) hload rfl rfl rfl
    (by dsimp only [c1DacbTop1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩)
  dsimp only [c1DacbTop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heT1
  simp only [BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (0x0e18#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 = 0x0e28#32 from rfl]
    at heT1
  obtain ⟨heT12, _, _, _⟩ := c1_sl_then 0x0e28 6 c1DacbTop2Ops c1DacbTop2_chk heT1 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1DacbTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT12
  simp only [show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0x0e28#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 =
    0x0e3c#32 from rfl] at heT12
  rcases hTop : addPreFoldTop d7 cb7 with ⟨c0, base7⟩
  have hc0Eq : (((if (d7 + cb7).ult cb7 then 1#32 else 0#32) <<< 1) |||
      (d7 + cb7).ushiftRight 31) * 19#32 = c0 := congrArg Prod.fst hTop
  have hbase7Eq : ((d7 + cb7) <<< 1).ushiftRight 1 = base7 := congrArg Prod.snd hTop
  rw [hc0Eq, hbase7Eq] at heT12
  rcases ha0 : addStep3 d0 cb0 c0 with ⟨r0, c1⟩
  rcases ha1 : addStep3 d1 cb1 c1 with ⟨r1, c2⟩
  rcases ha2 : addStep3 d2 cb2 c2 with ⟨r2, c3⟩
  rcases ha3 : addStep3 d3 cb3 c3 with ⟨r3, c4⟩
  rcases ha4 : addStep3 d4 cb4 c4 with ⟨r4, c5⟩
  rcases ha5 : addStep3 d5 cb5 c5 with ⟨r5, c6⟩
  rcases ha6 : addStep3 d6 cb6 c6 with ⟨r6, c7⟩
  obtain ⟨heL0, ht0, hp0⟩ := c1_dacb_limb_then 0x0e3c 64 2 2 .x11 (by decide) (by decide)
    c1Dacb0_1 c1Dacb0_2 (cbI := cb0) heT12 hload rfl rfl rfl rfl (by decide) (by decide) ha0
  dsimp only [setSReg, BioRegs.set] at heL0
  obtain ⟨heL1, ht1, hp1⟩ := c1_dacb_limb_then 0x0e52 68 4 4 .x12 (by decide) (by decide)
    c1Dacb1_1 c1Dacb1_2 (cbI := cb1) heL0 hload ht0 hp0 rfl rfl (by decide) (by decide) ha1
  dsimp only [setSReg, BioRegs.set] at heL1
  obtain ⟨heL2, ht2, hp2⟩ := c1_dacb_limb_then 0x0e6c 72 2 2 .x8 (by decide) (by decide)
    c1Dacb2_1 c1Dacb2_2 (cbI := cb2) heL1 hload ht1 hp1 rfl rfl (by decide) (by decide) ha2
  dsimp only [setSReg, BioRegs.set] at heL2
  obtain ⟨heL3, ht3, hp3⟩ := c1_dacb_limb_then 0x0e82 76 4 4 .x9 (by decide) (by decide)
    c1Dacb3_1 c1Dacb3_2 (cbI := cb3) heL2 hload ht2 hp2 rfl rfl (by decide) (by decide) ha3
  dsimp only [setSReg, BioRegs.set] at heL3
  obtain ⟨heL4, ht4, hp4⟩ := c1_dacb_limb_then 0x0e9c 80 2 2 .x3 (by decide) (by decide)
    c1Dacb4_1 c1Dacb4_2 (cbI := cb4) heL3 hload ht3 hp3 rfl rfl (by decide) (by decide) ha4
  dsimp only [setSReg, BioRegs.set] at heL4
  obtain ⟨heL5, ht5, hp5⟩ := c1_dacb_limb_then 0x0eb2 84 4 4 .x4 (by decide) (by decide)
    c1Dacb5_1 c1Dacb5_2 (cbI := cb5) heL4 hload ht4 hp4 rfl rfl (by decide) (by decide) ha5
  dsimp only [setSReg, BioRegs.set] at heL5
  obtain ⟨heL6, ht6, hp6⟩ := c1_dacb_limb_then 0x0ecc 88 2 2 .x26 (by decide) (by decide)
    c1Dacb6_1 c1Dacb6_2 (cbI := cb6) heL5 hload ht5 hp5 rfl rfl (by decide) (by decide) ha6
  dsimp only [setSReg, BioRegs.set] at heL6
  obtain ⟨heFt, _, _, _⟩ := c1_sl_then 0x0ee2 3 c1DacbFootOps c1DacbFoot_chk heL6 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1DacbFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heFt
  simp only [BitVec.zero_add,
    show (0x0ee2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0ee8#32 from rfl] at heFt
  obtain ⟨cCallS, hcCallS, heJSqr⟩ := c1_jal_call 0x0ee8 .x1 (-2208) 4 0x0eec#32 0x0648#32
    c1FeSqrJal_chk (by decide) (by decide) heFt hload rfl rfl rfl
  obtain ⟨cS, imS, heSqr, hldS, htS, hpS, hpcS, _, hspS, _, hAgS, hModS⟩ :=
    c1_fe_sqr_spec (c := cCallS) (sp := 0x0f9c#32) (out := 0x0f9c#32)
      hload (by rw [hcCallS]; rfl) (by rw [hcCallS]; rfl)
      (by rw [hcCallS]) (by rw [hcCallS]; rfl) (by rw [hcCallS]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have heSqAll := heJSqr.trans heSqr
  rw [hcCallS] at hpcS hModS
  dsimp only [setSReg, BioRegs.set] at hpcS hModS
  rw [show (0x0eec#32 : BitVec 32) &&& ~~~1#32 = 0x0eec#32 from rfl] at hpcS
  obtain ⟨heBf, _, _, _⟩ :=
    c1_sl_then 0x0eec 2 c1BfifoArgOps c1BfifoArg_chk heSqAll hldS htS hpS hpcS
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c1BfifoArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heBf
  simp only [hspS, hpcS, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (0x0eec#32 : BitVec 32) + 2#32 + 2#32 = 0x0ef0#32 from rfl] at heBf
  obtain ⟨cCallM, hcCallM, heJMul⟩ := c1_jal_call 0x0ef0 .x1 (-3816) 4 0x0ef4#32 0x0008#32
    c1BfifoJal_chk (by decide) (by decide) heBf hldS htS hpS rfl
  obtain ⟨cM, imM, heMul, hldM, htM, hpM, hpcM, _, hspM, _, _, hAgM, hModM⟩ :=
    c1_fe_mul_bfifo_spec (c := cCallM) (sp := 0x0f9c#32) (out := 0x0f9c#32 + 32#32)
      (bPtr := 0x0f9c#32 + 64#32) (a0 := t2_0) (a1 := t2_1) (a2 := t2_2) (a3 := t2_3)
      (a4 := t2_4) (a5 := t2_5) (a6 := t2_6) (a7 := t2_7)
      (b0 := e0) (b1 := e1) (b2 := e2) (b3 := e3) (b4 := e4) (b5 := e5) (b6 := e6) (b7 := e7)
      hldS (by rw [hcCallM]; exact htS) (by rw [hcCallM]; exact hpS) (by rw [hcCallM])
      (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have heAll := heJMul.trans heMul
  rw [hcCallM] at hpcM
  dsimp only [setSReg, BioRegs.set] at hpcM
  rw [show (0x0ef4#32 : BitVec 32) &&& ~~~1#32 = 0x0ef4#32 from rfl] at hpcM
  have hX3Pres : readWords imM 0x0f9c#32 8 = readWords imS 0x0f9c#32 8 := by
    rw [readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgM ((0x0f9c#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by
        decide)),
      hAgM ((0x0f9c#32 +
        4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      hAgM ((0x0f9c#32 +
        28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))]
  have hItPres : imM.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) =
      im.readWord ((0x0f9c#32 + 96#32).extractLsb' 2 10) := by
    rw [hAgM _ (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS _ (Or.inr (by decide)) (Or.inr (by decide))]
  have hSqrMod : limbs32Val (readWords imM 0x0f9c#32 8) % p25519 =
      ((limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
        limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]) *
       (limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
        limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7])) % p25519 := by
    rw [hX3Pres, hModS]
    have hPf : limbs32Val
        (addPreFold8 d0 d1 d2 d3 d4 d5 d6 d7 cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7) % p25519 =
        (limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
         limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]) % p25519 :=
      addPreFold8_mod_p25519 d0 d1 d2 d3 d4 d5 d6 d7 cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7
    simp only [addPreFold8, hTop, ha0, ha1, ha2, ha3, ha4, ha5, ha6] at hPf
    rw [Nat.mul_mod, hPf, ← Nat.mul_mod]
  refine ⟨cM, imM, coreExec_castEvs heAll ?_, hldM, htM, hpM, hpcM, hspM, hItPres, hSqrMod, hModM⟩
  have hT : ([(0x0e18#32, .push 2 d7), (0x0e1a#32, .local), (0x0e1c#32, .pop 3 cb7),
      (0x0e1e#32, .local), (0x0e20#32, .local), (0x0e24#32, .local)] ++
      [(0x0e28#32, .local), (0x0e2c#32, .local), (0x0e2e#32, .local), (0x0e30#32, .local),
       (0x0e34#32, .local), (0x0e38#32, .local)] : List (BitVec 32 × CommEvent)) =
      [(0x0e18#32, .push 2 d7), (0x0e1a#32, .local), (0x0e1c#32, .pop 3 cb7)] ++
      c1LocEvs [0x0e1e, 0x0e20, 0x0e24, 0x0e28, 0x0e2c, 0x0e2e, 0x0e30, 0x0e34, 0x0e38] := rfl
  have hFt : ([(0x0ee2#32, .local), (0x0ee4#32, .local), (0x0ee6#32, .local)] ++
      [(0x0ee8#32, .local)] : List (BitVec 32 × CommEvent)) =
      c1LocEvs [0x0ee2, 0x0ee4, 0x0ee6, 0x0ee8] := rfl
  have hBf : ([(0x0eec#32, .local), (0x0eee#32, .local)] ++ [(0x0ef0#32, .local)] :
      List (BitVec 32 × CommEvent)) = c1LocEvs [0x0eec, 0x0eee, 0x0ef0] := rfl
  have hD0 : im.readWord ((0x0f9c#32 + 64#32).extractLsb' 2 10) = d0 := rfl
  have hD1 : im.readWord ((0x0f9c#32 + 68#32).extractLsb' 2 10) = d1 := rfl
  have hD2 : im.readWord ((0x0f9c#32 + 72#32).extractLsb' 2 10) = d2 := rfl
  have hD3 : im.readWord ((0x0f9c#32 + 76#32).extractLsb' 2 10) = d3 := rfl
  have hD4 : im.readWord ((0x0f9c#32 + 80#32).extractLsb' 2 10) = d4 := rfl
  have hD5 : im.readWord ((0x0f9c#32 + 84#32).extractLsb' 2 10) = d5 := rfl
  have hD6 : im.readWord ((0x0f9c#32 + 88#32).extractLsb' 2 10) = d6 := rfl
  simp only [hD0, hD1, hD2, hD3, hD4, hD5, hD6, List.append_assoc,
    append_head_eq hT, append_head_eq hFt, append_head_eq hBf]


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
