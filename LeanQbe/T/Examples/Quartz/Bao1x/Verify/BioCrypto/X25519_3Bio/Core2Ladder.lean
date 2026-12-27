module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldMulInst
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core2Freeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core2SafeGcd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.LadderMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-! # Core 2 Full Main-Loop Driver (`x25519_3core_c2`)

Verifies Core 2 (`x25519_3core_c2`) instruction-by-instruction from `_start` (`0x0000`) through:
1. Startup & `x1` receive (`0x0000` → `0x0a90`, `sp = 0x0f78`, `z3 = 1`, `iter = 255`, `ev_bit =
2`).
2. 255 Montgomery ladder rounds (`0x0a90` → `0x0a90`/`0x0d0c`): `z3` send, `x3_new` pop,
   fused `C = x3_new + cswap(z3, z2)`, `CB = C * B`, `evSet`, fused `DA - CB`, `fe_sqr`,
   `z3' = x1 * t`.
3. Final swap & `fe_freeze(z2)` (`0x0d0c` → `0x0d2c`): pushes canonical `g` to F0 and `g[0]` to F1.
4. SafeGCD `d/e` update (`0x0d2c` → `0x0dd4`): `d = 0`, `e = inv2_590`, 10 double-rounds (20 steps).
5. Final `fe_freeze(d)`, CT conditional negation (`cneg`), `z_inv` send, `out` receive & canonical
   `fe_freeze`, output push to host FIFO2, ack `0` to FIFO0, and parking at `0x0e24`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Common Local Helpers -/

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

/-! ## 2. Public Event Traces for Core 2 -/

@[expose] public section

def c2InitLoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0a70#32, .pop 2 w), (0x0a72#32, .local), (0x0a76#32, .local),
     (0x0a7a#32, .local), (0x0a7c#32, .local), (0x0a7e#32, .local)] ++ c2InitLoopEvs ws

def c2StartToLoopEvs (x1 : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0000, 0x0004, 0x0a68, 0x0a6c, 0x0a6e] ++ c2InitLoopEvs x1 ++
  c2LocEvs [0x0a82, 0x0a84, 0x0a86, 0x0a8a, 0x0a8c, 0x0a8e]

def c2PushZ3Evs (z3 : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0a92#32, .local), (0x0a94#32, .local), (0x0a96#32, .push 3 (z3.getD 7 0#32)),
   (0x0a98#32, .local), (0x0a9a#32, .push 3 (z3.getD 0 0#32)),
   (0x0a9c#32, .local), (0x0a9e#32, .push 3 (z3.getD 1 0#32)),
   (0x0aa0#32, .local), (0x0aa2#32, .push 3 (z3.getD 2 0#32)),
   (0x0aa4#32, .local), (0x0aa6#32, .push 3 (z3.getD 3 0#32)),
   (0x0aa8#32, .local), (0x0aaa#32, .push 3 (z3.getD 4 0#32)),
   (0x0aac#32, .local), (0x0aae#32, .push 3 (z3.getD 5 0#32)),
   (0x0ab0#32, .local), (0x0ab2#32, .push 3 (z3.getD 6 0#32))]

def c2PopX3Evs (x3New : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0ab4#32, .local),
   (0x0ab6#32, .pop 2 (x3New.getD 0 0#32)), (0x0ab8#32, .local),
   (0x0aba#32, .pop 2 (x3New.getD 1 0#32)), (0x0abc#32, .local),
   (0x0abe#32, .pop 2 (x3New.getD 2 0#32)), (0x0ac0#32, .local),
   (0x0ac2#32, .pop 2 (x3New.getD 3 0#32)), (0x0ac4#32, .local),
   (0x0ac6#32, .pop 2 (x3New.getD 4 0#32)), (0x0ac8#32, .local),
   (0x0aca#32, .pop 2 (x3New.getD 5 0#32)), (0x0acc#32, .local),
   (0x0ace#32, .pop 2 (x3New.getD 6 0#32)), (0x0ad0#32, .local),
   (0x0ad2#32, .pop 2 (x3New.getD 7 0#32)), (0x0ad4#32, .local), (0x0ad6#32, .local)]

def c2CLimbEvs (pc0 : Nat) (z2i : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2), .pop 2 z2i)] ++
  c2LocEvs [pc0 + 4, pc0 + 8, pc0 + 10, pc0 + 12, pc0 + 14, pc0 + 16, pc0 + 20, pc0 + 22,
    pc0 + 24, pc0 + 28]

def c2PushCbEvs (cb : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0bf0#32, .push 3 (cb.getD 7 0#32)),
   (0x0bf2#32, .local), (0x0bf4#32, .push 3 (cb.getD 0 0#32)),
   (0x0bf6#32, .local), (0x0bf8#32, .push 3 (cb.getD 1 0#32)),
   (0x0bfa#32, .local), (0x0bfc#32, .push 3 (cb.getD 2 0#32)),
   (0x0bfe#32, .local), (0x0c00#32, .push 3 (cb.getD 3 0#32)),
   (0x0c02#32, .local), (0x0c04#32, .push 3 (cb.getD 4 0#32)),
   (0x0c06#32, .local), (0x0c08#32, .push 3 (cb.getD 5 0#32)),
   (0x0c0a#32, .local), (0x0c0c#32, .push 3 (cb.getD 6 0#32)), (0x0c0e#32, .local)]

def c2DaCbLimbEvs (pc0 : Nat) (daI : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc0, .pop 2 daI)] ++
  c2LocEvs [pc0 + 2, pc0 + 4, pc0 + 8, pc0 + 12, pc0 + 16, pc0 + 18, pc0 + 20]

def c2LadderRoundEvs (mask evBit : BitVec 32)
    (z3 x3New z2 bW cbW daW : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0a90#32, .pop 2 mask)] ++ c2PushZ3Evs z3 ++ c2PopX3Evs x3New ++
  [(0x0ad8#32, .local), (0x0ada#32, .pop 2 (z2.getD 7 0#32))] ++
  c2LocEvs [0x0adc, 0x0ae0, 0x0ae2, 0x0ae4, 0x0ae6, 0x0ae8, 0x0aec, 0x0af0, 0x0af4, 0x0af6,
    0x0af8, 0x0afc, 0x0b00] ++
  c2CLimbEvs 0x0b04 (z2.getD 0 0#32) ++ c2CLimbEvs 0x0b24 (z2.getD 1 0#32) ++
  c2CLimbEvs 0x0b44 (z2.getD 2 0#32) ++ c2CLimbEvs 0x0b64 (z2.getD 3 0#32) ++
  c2CLimbEvs 0x0b84 (z2.getD 4 0#32) ++ c2CLimbEvs 0x0ba4 (z2.getD 5 0#32) ++
  c2CLimbEvs 0x0bc4 (z2.getD 6 0#32) ++
  c2LocEvs [0x0be4, 0x0be6, 0x0be8, 0x0bea, 0x0bec] ++
  c2FeMulEvs (bW.getD 0 0#32) (bW.getD 1 0#32) (bW.getD 2 0#32) (bW.getD 3 0#32)
    (bW.getD 4 0#32) (bW.getD 5 0#32) (bW.getD 6 0#32) (bW.getD 7 0#32) ++
  c2PushCbEvs cbW ++
  [(0x0c10#32, .local), (0x0c12#32, .setEv (evBit.extractLsb' 0 24)), (0x0c14#32, .local),
   (0x0c18#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .pop 2 (daW.getD 7 0#32))] ++
  c2LocEvs [0x0c1e, 0x0c20, 0x0c24, 0x0c26, 0x0c28, 0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3c] ++
  c2DaCbLimbEvs 0x0c40 (daW.getD 0 0#32) ++ c2DaCbLimbEvs 0x0c58 (daW.getD 1 0#32) ++
  c2DaCbLimbEvs 0x0c70 (daW.getD 2 0#32) ++ c2DaCbLimbEvs 0x0c88 (daW.getD 3 0#32) ++
  c2DaCbLimbEvs 0x0ca0 (daW.getD 4 0#32) ++ c2DaCbLimbEvs 0x0cb8 (daW.getD 5 0#32) ++
  c2DaCbLimbEvs 0x0cd0 (daW.getD 6 0#32) ++
  c2LocEvs [0x0ce8, 0x0cec, 0x0cf0] ++ feSqrRegEvs 0x04c0 0x03bc ++
  c2LocEvs [0x0cf4, 0x0cf6, 0x0cf8, 0x0cfc] ++ c2FeMulMemEvs ++
  c2LocEvs [0x0d00, 0x0d02, 0x0d06, 0x0d08]

def c2PushZ3FinLoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0d12#32, .local), (0x0d16#32, .push 3 w), (0x0d18#32, .local),
     (0x0d1a#32, .local), (0x0d1c#32, .local)] ++ c2PushZ3FinLoopEvs ws

def c2FinalSwapFreezeEvs (finalMask : BitVec 32) (z3 z2Fin gW : List (BitVec 32)) :
    List (BitVec 32 × CommEvent) :=
  [(0x0d0c#32, .pop 2 finalMask), (0x0d0e#32, .local), (0x0d10#32, .local)] ++
  c2PushZ3FinLoopEvs z3 ++ [(0x0d20#32, .local)] ++ c2PopX18Evs z2Fin ++
  [(0x0d22#32, .local), (0x0d24#32, .local)] ++ c2FeFreezeEvs ++
  [(0x0d26#32, .local)] ++ c2PushX16Evs gW ++
  [(0x0d28#32, .local), (0x0d2a#32, .push 1 (gW.getD 0 0#32))]

def c2SgInitEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0d2c, 0x0d2e] ++
  (List.replicate 8 (c2LocEvs [0x0d30, 0x0d34, 0x0d36, 0x0d38])).flatten ++
  c2LocEvs [0x0d3c, 0x0d40, 0x0d44, 0x0d46, 0x0d4a, 0x0d4e, 0x0d50, 0x0d54,
    0x0d56, 0x0d5a, 0x0d5e, 0x0d60, 0x0d64, 0x0d68, 0x0d6a, 0x0d6e, 0x0d72,
    0x0d74, 0x0d78, 0x0d7c, 0x0d7e, 0x0d82, 0x0d86, 0x0d88, 0x0d8c, 0x0d90,
    0x0d92, 0x0d94, 0x0d96]

def c2SgPairFullEvs (u0 v0 q0 r0 u1 v1 q1 r1 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x0d98#32, .pop 2 u0), (0x0d9a#32, .pop 2 v0)] ++ c2LocEvs [0x0d9c, 0x0d9e, 0x0da0, 0x0da2] ++
  c2SgUpdateDeEvs ++
  [(0x0da4#32, .pop 2 q0), (0x0da6#32, .pop 2 r0)] ++ c2LocEvs [0x0da8, 0x0daa, 0x0dac, 0x0dae] ++
  c2SgUpdateDeEvs ++
  [(0x0db0#32, .pop 2 u1), (0x0db2#32, .pop 2 v1)] ++ c2LocEvs [0x0db4, 0x0db6, 0x0db8, 0x0dba] ++
  c2SgUpdateDeEvs ++ c2LocEvs [0x0dbc, 0x0dbe, 0x0dc0, 0x0dc2] ++
  [(0x0dc6#32, .pop 2 q1), (0x0dc8#32, .pop 2 r1)] ++ c2LocEvs [0x0dca, 0x0dcc, 0x0dce, 0x0dd0] ++
  c2SgUpdateDeEvs ++ [(0x0dd2#32, .local)]

def c2SgPairLastEvs (u0 v0 q0 r0 u1 v1 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x0d98#32, .pop 2 u0), (0x0d9a#32, .pop 2 v0)] ++ c2LocEvs [0x0d9c, 0x0d9e, 0x0da0, 0x0da2] ++
  c2SgUpdateDeEvs ++
  [(0x0da4#32, .pop 2 q0), (0x0da6#32, .pop 2 r0)] ++ c2LocEvs [0x0da8, 0x0daa, 0x0dac, 0x0dae] ++
  c2SgUpdateDeEvs ++
  [(0x0db0#32, .pop 2 u1), (0x0db2#32, .pop 2 v1)] ++ c2LocEvs [0x0db4, 0x0db6, 0x0db8, 0x0dba] ++
  c2SgUpdateDeEvs ++ c2LocEvs [0x0dbc, 0x0dbe, 0x0dc0, 0x0dc2]

def c2OutPushLoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0e14#32, .local), (0x0e18#32, .push 2 w), (0x0e1a#32, .local),
     (0x0e1c#32, .local), (0x0e1e#32, .local)] ++ c2OutPushLoopEvs ws

def c2FinishOutEvs (fSign : BitVec 32) (zInv outIn outCanon : List (BitVec 32)) :
    List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0dd4, 0x0dd6] ++ c2FeFreezeEvs ++
  [(0x0dd8#32, .pop 2 fSign)] ++ c2LocEvs [0x0dda, 0x0ddc, 0x0dde, 0x0de0] ++
  (List.replicate 8 (c2LocEvs [0x0de2, 0x0de4, 0x0de8, 0x0dec, 0x0df0, 0x0df2, 0x0df4,
    0x0df6, 0x0df8, 0x0dfa, 0x0dfc, 0x0dfe])).flatten ++
  c2LocEvs [0x0e02, 0x0e04, 0x0e06, 0x0e08] ++ c2PushX16Evs zInv ++
  [(0x0e0a#32, .local)] ++ c2PopX18Evs outIn ++
  c2LocEvs [0x0e0c, 0x0e0e] ++ c2FeFreezeEvs ++
  c2LocEvs [0x0e10, 0x0e12] ++ c2OutPushLoopEvs outCanon ++ [(0x0e22#32, .push 0 0#32)]

end

/-! ## 3. Core 2 Startup (`0x0000` → `0x0a90`) -/

private noncomputable def c2StartOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c2ProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a68, .imm .addi .x2 .x2 (-136), 4), (0x0a6c, .bin .add .x3 .x0 .x2, 2),
   (0x0a6e, .imm .addi .x5 .x0 8, 2)]

private noncomputable def c2InitBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a70, .fifoPop .x14 2, 2), (0x0a72, .sw .x14 .x3 96, 4), (0x0a76, .sw .x0 .x3 0, 4),
   (0x0a7a, .imm .addi .x3 .x3 4, 2), (0x0a7c, .imm .addi .x5 .x5 (-1), 2)]

private noncomputable def c2InitPostOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a82, .imm .addi .x10 .x0 1, 2), (0x0a84, .sw .x10 .x2 0, 2),
   (0x0a86, .imm .addi .x13 .x0 255, 4), (0x0a8a, .sw .x13 .x2 128, 2),
   (0x0a8c, .imm .addi .x13 .x0 2, 2), (0x0a8e, .sw .x13 .x2 132, 2)]

private theorem c2Start_chk : c2Img.decodeSLBlock 0x0000 1 = some c2StartOps := rfl
private theorem c2StartJal_chk : c2Img.checkJalAt 0x0004 .x0 2660 4 = true := rfl
private theorem c2Pro_chk : c2Img.decodeSLBlock 0x0a68 3 = some c2ProOps := rfl
private theorem c2InitBody_chk : c2Img.decodeSLBlock 0x0a70 5 = some c2InitBodyOps := rfl
private theorem c2InitBr_chk : c2Img.checkBranchAt 0x0a7e 1 .x5 .x0 (-14) 4 = true := rfl
private theorem c2InitPost_chk : c2Img.decodeSLBlock 0x0a82 6 = some c2InitPostOps := rfl

private theorem c2_init_loop_exec {ra sp x4 x6 x7 x8 x9 x10 x11 x12 x13 x15 x26 x27 : BitVec 32} :
    ∀ (ws : List (BitVec 32)), ws ≠ [] → ws.length ≤ 8 →
      ∀ (im : Imem) (ptr x14 : BitVec 32),
        c2Img.Loaded im → 0x0F3C ≤ ptr.toNat → ptr.toNat + 96 + 4 * ws.length ≤ 0x1000 →
        ptr.toNat % 4 = 0 →
        ∃ im' x14',
          CoreExec c2Img 2 (c2InitLoopEvs ws)
            ⟨0x0a70#32, ⟨ra, sp, ptr, x4, BitVec.ofNat 32 ws.length, x6, x7, x8, x9, x10, x11,
              x12, x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0a82#32, ⟨ra, sp, ptr + BitVec.ofNat 32 (4 * ws.length), x4, 0#32, x6, x7, x8, x9,
              x10, x11, x12, x13, x14', x15⟩, x26, x27, false, none⟩ im' ∧
          c2Img.Loaded im' ∧
          readWords im' (ptr + 96#32) ws.length = ws ∧
          readWords im' ptr ws.length = List.replicate ws.length 0#32 ∧
          (∀ idx : BitVec 10,
            (idx.toNat < ptr.toNat / 4 ∨ ptr.toNat / 4 + ws.length ≤ idx.toNat) →
            (idx.toNat < (ptr.toNat + 96) / 4 ∨ (ptr.toNat + 96) / 4 + ws.length ≤ idx.toNat) →
            im'.readWord idx = im.readWord idx) := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    intro _ hLen im ptr x14 hload hLo hHi hAl
    simp only [List.length_cons] at hLen hHi ⊢
    have h96 : (ptr + 96#32).toNat = ptr.toNat + 96 := addr_add_toNat (by omega)
    have hStk96 : c2Img.isStackAddr (ptr + (96 : Int64).toBitVec.setWidth 32) := by
      simp only [show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl]
      exact ⟨by dsimp only [c2Img]; omega, by omega, by omega⟩
    have hStk0 : c2Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c2Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0a70 5 c2InitBodyOps c2InitBody_chk
      (c := ⟨0x0a70#32, ⟨ra, sp, ptr, x4, BitVec.ofNat 32 (rest.length + 1), x6, x7, x8, x9,
        x10, x11, x12, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [w])
      hload rfl rfl rfl
      (by dsimp only [c2InitBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            BioRegs.set, BioRegs.get]
          exact ⟨List.cons_ne_nil _ _, hStk96, hStk0, trivial, trivial, trivial⟩)
    dsimp only [c2InitBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at heB hld1
    simp only [show (0x0a70#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = 0x0a7e#32 from rfl,
      show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega),
      Nat.succ_sub_one] at heB hld1
    let im1 := (im.writeWord ((ptr +
      96#32).extractLsb' 2 10) w).writeWord (ptr.extractLsb' 2 10) 0#32
    have hNe96 : ptr.extractLsb' 2 10 ≠ (ptr + 96#32).extractLsb' 2 10 := by
      intro heq; have h := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h96] at h; omega
    have hBr := heB.trans (coreExec_branch_tgt c2Img 2 0x0a7e 1 .x5 .x0 (-14) 4 0x0a70#32 0x0a82#32
      c2InitBr_chk (by decide) (by decide) hld1 rfl rfl rfl)
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im1, w, coreExec_castEvs hBr rfl, hld1, ?_, ?_, ?_⟩
      · rw [readWords]; dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ hNe96, WordMem.readWord_writeWord_same]; rfl
      · rw [readWords]; dsimp only [im1]; rw [WordMem.readWord_writeWord_same]; rfl
      · intro idx h1 h2; dsimp only [im1]
        have hne1 : ptr.extractLsb' 2 10 ≠ idx := by
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega)] at this; omega
        have hne2 : (ptr + 96#32).extractLsb' 2 10 ≠ idx := by
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega), h96] at this; omega
        rw [WordMem.readWord_writeWord_ne _ hne1, WordMem.readWord_writeWord_ne _ hne2]
    | cons w2 rest2 =>
      have hne : (w2 :: rest2) ≠ [] := List.cons_ne_nil _ _
      simp only [List.length_cons] at hLen hHi hBr ⊢
      simp only [bv32_ofNat_bne_zero (n := rest2.length + 1) (by omega) (by omega),
        ↓reduceIte] at hBr
      have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨im', x14', heR, hld', hRwX1, hRwZ3, hAg⟩ := ih hne
        (by simp only [List.length_cons]; omega) im1 (ptr + 4#32) w hld1 (by omega)
        (by simp only [List.length_cons]; omega) (by omega)
      simp only [List.length_cons] at hRwX1 hRwZ3
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * ((w2 :: rest2).length + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [hpEnd] at heR
      have h96Comm : ptr + 96#32 + 4#32 = ptr + 4#32 + 96#32 := by grind
      refine ⟨im', x14', coreExec_castEvs (hBr.trans heR) ?_, hld', ?_, ?_, ?_⟩
      · simp only [c2InitLoopEvs, List.cons_append, List.nil_append]
      · rw [readWords, h96Comm, hRwX1]; congr 1
        rw [hAg _ (Or.inr (by
            rw [addr_wordIdx_toNat (by omega), h96, hp4]
            simp only [List.length_cons]
            omega))
          (Or.inl (by rw [addr_wordIdx_toNat (by omega), h96, hp4]; omega))]
        dsimp only [im1]
        rw [WordMem.readWord_writeWord_ne _ hNe96, WordMem.readWord_writeWord_same]
      · rw [readWords, hRwZ3]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))
          (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        dsimp only [im1]; exact WordMem.readWord_writeWord_same _ _ _
      · intro idx h1 h2
        rw [hAg idx (by simp only [List.length_cons] at h1 ⊢; rw [hp4]; omega)
          (by simp only [List.length_cons] at h2 ⊢; rw [hp4]; omega)]
        dsimp only [im1]
        have hne1 : ptr.extractLsb' 2 10 ≠ idx := by
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega)] at this; omega
        have hne2 : (ptr + 96#32).extractLsb' 2 10 ≠ idx := by
          intro h; have := congrArg BitVec.toNat h
          rw [addr_wordIdx_toNat (by omega), h96] at this; omega
        rw [WordMem.readWord_writeWord_ne _ hne1, WordMem.readWord_writeWord_ne _ hne2]

public theorem c2_start_to_loop_exec {c : BioCoreState} {im : Imem} {x1 : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0#32) (hx1Len : x1.length = 8) :
    ∃ c' im',
      CoreExec c2Img 2 (c2StartToLoopEvs x1) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0a90#32 ∧ c'.regs.X2 = 0x0f78#32 ∧
      readWords im' 0x0f78#32 8 = [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] ∧
      readWords im' (0x0f78#32 + 96#32) 8 = x1 ∧
      im'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 255#32 ∧
      im'.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = 2#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl
  obtain ⟨he0, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0000 1 c2StartOps c2Start_chk
    (c := ⟨0#32, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2StartOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he0
  simp only [show (0#32 : BitVec 32) + 4#32 = 4#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 <<< 12 = (0x1000#32 : BitVec 32) from rfl] at he0
  obtain ⟨_, hcJ, heJ⟩ := c2_jal_call 0x0004 .x0 2660 4 8#32 0x0a68#32
    c2StartJal_chk (by decide) (by decide) he0 hload rfl rfl rfl
  rw [hcJ] at heJ; dsimp only [setSReg, BioRegs.set] at heJ
  obtain ⟨heP, _, _, _⟩ := c2_sl_then 0x0a68 3 c2ProOps c2Pro_chk heJ hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2ProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3, evalBinOp,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x1000#32 : BitVec 32) + (-136 : Int64).toBitVec.setWidth 32 =
    0x0f78#32 from rfl,
    BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0a68#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0a70#32 from rfl] at heP
  have hx1Ne : x1 ≠ [] := by intro h; rw [h] at hx1Len; simp at hx1Len
  obtain ⟨im1, _, heL, hld1, hRwX1, hRwZ3, _⟩ := c2_init_loop_exec x1 hx1Ne (by omega)
    im 0x0f78#32 x14 hload (by decide) (by rw [hx1Len]; decide) (by decide)
  rw [hx1Len] at heL hRwX1 hRwZ3
  obtain ⟨hePost, hld2, _, _⟩ := c2_sl_then 0x0a82 6 c2InitPostOps c2InitPost_chk
    (heP.trans heL) hld1 rfl rfl rfl (inVals := [])
    (by dsimp only [c2InitPostOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, c2_sp_stk 0 (by decide) (by decide), trivial,
          c2_sp_stk 128 (by decide) (by decide), trivial,
          c2_sp_stk 132 (by decide) (by decide), trivial⟩)
  dsimp only [c2InitPostOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePost hld2
  rw [show (0x0a82#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x0a90#32 from rfl]
    at hePost
  simp only [BitVec.zero_add,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (255 : Int64).toBitVec.setWidth 32 = 255#32 from rfl] at hePost hld2
  let im2 := ((im1.writeWord ((0x0f78#32 + 0#32).extractLsb' 2 10) 1#32).writeWord
    ((0x0f78#32 + 128#32).extractLsb' 2 10) 255#32).writeWord
    ((0x0f78#32 + 132#32).extractLsb' 2 10) 2#32
  have hRwX1' : readWords im2 (0x0f78#32 + 96#32) 8 = x1 := by
    rw [← hRwX1]; dsimp only [im2]
    rw [readWords_write_outside_sp _ _ 132 _ (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)
      (Or.inr (by decide)),
      readWords_write_outside_sp _ _ 128 _ (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)
      (Or.inr (by decide)),
      readWords_write_outside_sp _ _ 0 _ (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)
      (Or.inl (by decide))]
  have hRwZ3' : readWords im2 0x0f78#32 8 = [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] := by
    dsimp only [im2]
    rw [readWords_write_outside_sp _ _ 132 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by
      decide)),
      readWords_write_outside_sp _ _ 128 _ (Or.inl rfl) (by decide) (by decide) (Or.inr (by
        decide)),
      readWords8_of_sp]
    have h0a : (0x0f78#32 : BitVec 32).extractLsb' 2 10 =
        (0x0f78#32 + BitVec.ofNat 32 0).extractLsb' 2 10 := rfl
    rw [h0a, WordMem.readWord_writeWord_same]
    have hZ3R := hRwZ3
    rw [readWords8_of_sp] at hZ3R
    simp only [List.replicate, List.cons.injEq] at hZ3R
    simp (disch := decide) only [imem_write_sp_ne, hZ3R]
  have hIt : im2.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = 255#32 := by
    dsimp only [im2]
    rw [imem_write_sp_ne _ 132 128 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  refine ⟨_, im2, coreExec_castEvs hePost ?_, hld2, rfl, rfl, rfl, rfl, hRwZ3', hRwX1', hIt,
    WordMem.readWord_writeWord_same _ _ 2#32⟩
  simp only [c2StartToLoopEvs, c2LocEvs, List.map, List.cons_append, List.nil_append]

/-! ## 4. Parametric Ladder Sub-Step Executors for Core 2 -/

private noncomputable def c2CLimbOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 2, .fifoPop .x14 2, 2),
   (pc0 + 4, .bin .xor .x8 .x14 .x13, 4), (pc0 + 8, .bin .and .x8 .x8 .x12, 2),
   (pc0 + 10, .bin .xor .x13 .x13 .x8, 2), (pc0 + 12, .lw .x14 .x2 (Int64.ofNat (32 + off)), 2)]

private noncomputable def c2CLimbOps2 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 14, .bin .add .x13 .x13 .x14, 2), (pc0 + 16, .bin .sltu .x9 .x13 .x14, 4),
   (pc0 + 20, .bin .add .x13 .x13 .x5, 2), (pc0 + 22, .sw .x13 .x2 (Int64.ofNat (64 + off)), 2),
   (pc0 + 24, .bin .sltu .x5 .x13 .x5, 4), (pc0 + 28, .bin .add .x5 .x5 .x9, 4)]

private theorem c2_c_limb_then (pc0 off : Nat) (hOff : off ≤ 24) (hMod : off % 4 = 0)
    (h1 : c2Img.decodeSLBlock pc0 6 = some (c2CLimbOps1 pc0 off))
    (h2 : c2Img.decodeSLBlock (pc0 + 14) 6 = some (c2CLimbOps2 pc0 off))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {z2i ri cout : BitVec 32}
    (he0 : CoreExec c2Img 2 evs0 c0 im0 c1 im1)
    (hload : c2Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0) (hsp : c1.regs.X2 = 0x0f78#32)
    (_hPcLt : pc0 + 32 < 2 ^ 32)
    (hStep : addStep3
      (im1.readWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10) ^^^
        ((z2i ^^^ im1.readWord ((0x0f78#32 +
          BitVec.ofNat 32 off).extractLsb' 2 10)) &&& c1.regs.X12))
      (im1.readWord ((0x0f78#32 + BitVec.ofNat 32 (32 + off)).extractLsb' 2 10)) c1.regs.X5 =
      (ri, cout)) :
    let z3i := im1.readWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let x3i := im1.readWord ((0x0f78#32 + BitVec.ofNat 32 (32 + off)).extractLsb' 2 10)
    let z3New := z3i ^^^ ((z2i ^^^ z3i) &&& c1.regs.X12)
    let k1 : BitVec 32 := if (z3New + x3i).ult x3i then 1#32 else 0#32
    let c' := { setSReg (setSReg (setSReg (setSReg (setSReg c1 .x8 ((z2i ^^^ z3i) &&& c1.regs.X12))
      .x13 ri) .x14 x3i) .x9 k1) .x5 cout with pc := BitVec.ofNat 32 (pc0 + 32) }
    CoreExec c2Img 2 (evs0 ++ c2CLimbEvs pc0 z2i) c0 im0 c'
      (im1.writeWord ((0x0f78#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c2Img.Loaded (im1.writeWord ((0x0f78#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) ri) ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOf0 := int64_ofNat_setWidth off (by omega)
  have hOf32 := int64_ofNat_setWidth (32 + off) (by omega)
  have hOf64 := int64_ofNat_setWidth (64 + off) (by omega)
  have hPc14 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc0 + 14) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc32 : BitVec.ofNat 32 (pc0 + 14) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc0 + 32) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c1 with ⟨cpc, ⟨ra, csp, x3, x4, cin, x6, x7, x8, x9, x10, x11, mask, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp hStep ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c2_sl_then pc0 6 (c2CLimbOps1 pc0 off) h1 he0 hload rfl rfl rfl
    (inVals := [z2i])
    (by dsimp only [c2CLimbOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc off (by omega) hMod, List.cons_ne_nil _ _, trivial, trivial, trivial,
          c2_sp_loc (32 + off) (by omega) (by omega), trivial⟩)
  dsimp only [c2CLimbOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc14, hOf0, hOf32] at he1
  obtain ⟨he2, hld2, _, _⟩ := c2_sl_then (pc0 + 14) 6 (c2CLimbOps2 pc0 off) h2 he1 hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2CLimbOps2, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, trivial, c2_sp_stk (64 + off) (by omega) (by omega),
          trivial, trivial, trivial⟩)
  dsimp only [c2CLimbOps2, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [hPc32, hOf64] at he2; rw [hOf64] at hld2
  have hR := congrArg Prod.fst hStep
  have hC := congrArg Prod.snd hStep
  dsimp only [addStep3] at hR hC
  rw [hC, hR] at he2; rw [hR] at hld2
  refine ⟨coreExec_castEvs he2 ?_, hld2, rfl, rfl⟩
  simp only [c2CLimbEvs, c2LocEvs, List.map, List.cons_append, List.nil_append, List.append_assoc]

private noncomputable def c2DaCbOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .fifoPop .x13 2, 2), (pc0 + 2, .lw .x14 .x2 (Int64.ofNat off), 2),
   (pc0 + 4, .bin .sltu .x6 .x13 .x5, 4), (pc0 + 8, .bin .sub .x13 .x13 .x5, 4)]

private noncomputable def c2DaCbOps2 (pc0 : Nat) (rd : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 12, .bin .sltu .x5 .x13 .x14, 4), (pc0 + 16, .bin .sub .x13 .x13 .x14, 2),
   (pc0 + 18, .bin .add rd .x0 .x13, 2), (pc0 + 20, .bin .add .x5 .x5 .x6, 4)]

private theorem c2_dacb_limb_then (pc0 off : Nat) (rd : Kraken.RISCV.Reg)
    (hOff : 64 ≤ off ∧ off ≤ 88) (hMod : off % 4 = 0)
    (h1 : c2Img.decodeSLBlock pc0 4 = some (c2DaCbOps1 pc0 off))
    (h2 : c2Img.decodeSLBlock (pc0 + 12) 4 = some (c2DaCbOps2 pc0 rd))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {daI ri bout : BitVec 32}
    (he0 : CoreExec c2Img 2 evs0 c0 im0 c1 im1)
    (hload : c2Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0) (hsp : c1.regs.X2 = 0x0f78#32)
    (_hPcLt : pc0 + 24 < 2 ^ 32)
    (hRdNe : rd ≠ .x5 ∧ rd ≠ .x6 ∧ rd ≠ .x13 ∧ rd ≠ .x14)
    (hStep : subStep3 daI (im1.readWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10))
      c1.regs.X5 = (ri, bout)) :
    let cbI := im1.readWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let b1 : BitVec 32 := if daI.ult c1.regs.X5 then 1#32 else 0#32
    let c' := { setSReg (setSReg (setSReg (setSReg (setSReg c1 .x13 ri) .x14 cbI) .x6 b1) rd ri)
      .x5 bout with pc := BitVec.ofNat 32 (pc0 + 24) }
    CoreExec c2Img 2 (evs0 ++ c2DaCbLimbEvs pc0 daI) c0 im0 c' im1 ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOfEq := int64_ofNat_setWidth off (by omega)
  have hPc12 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 4#32 + 4#32 = BitVec.ofNat 32 (pc0 + 12) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc24 : BitVec.ofNat 32 (pc0 + 12) + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (pc0 + 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c1 with ⟨cpc, ⟨ra, csp, x3, x4, bin, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp hStep ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c2_sl_then pc0 4 (c2DaCbOps1 pc0 off) h1 he0 hload rfl rfl rfl
    (inVals := [daI])
    (by dsimp only [c2DaCbOps1, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨List.cons_ne_nil _ _, c2_sp_loc off (by omega) hMod, trivial, trivial, trivial⟩)
  dsimp only [c2DaCbOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc12, hOfEq] at he1
  let cbI := im1.readWord ((0x0f78#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  let tmp := daI - bin
  let b1 : BitVec 32 := if daI.ult bin then 1#32 else 0#32
  obtain ⟨he2, _, _, _⟩ := c2_coreExec_of_sl_eq (pc0 + 12) 4 (c2DaCbOps2 pc0 rd) h2
    (c := ⟨BitVec.ofNat 32 (pc0 + 12), ⟨ra, 0x0f78#32, x3, x4, bin, b1, x7, x8, x9, x10, x11,
      x12, tmp, cbI, x15⟩, x26, x27, false, none⟩) (im := im1) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by simp [c2DaCbOps2, isPureMiniOp3]) _ _ [])
  dsimp only [c2DaCbOps2, evalSLBlock3, execMini3, evalBinOp, getSReg, BioRegs.get] at he2
  simp only [setSReg_with_pc, setSReg_x13, setSReg_x5, hPc24, BitVec.zero_add] at he2 ⊢
  have hR := congrArg Prod.fst hStep
  have hB := congrArg Prod.snd hStep
  dsimp only [subStep3] at hR hB
  have he2' : CoreExec c2Img 2
      [(BitVec.ofNat 32 (pc0 + 12), .local), (BitVec.ofNat 32 (pc0 + 16), .local),
       (BitVec.ofNat 32 (pc0 + 18), .local), (BitVec.ofNat 32 (pc0 + 20), .local)]
      ⟨BitVec.ofNat 32 (pc0 + 12), ⟨ra, 0x0f78#32, x3, x4, bin, b1, x7, x8, x9, x10, x11,
        x12, tmp, cbI, x15⟩, x26, x27, false, none⟩ im1
      { setSReg (setSReg (setSReg (setSReg (setSReg ⟨BitVec.ofNat 32 pc0,
          ⟨ra, 0x0f78#32, x3, x4, bin, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ .x13 ri) .x14 cbI) .x6 b1) rd ri)
        .x5 bout with pc := BitVec.ofNat 32 (pc0 + 24) } im1 := by
    rw [← hR, ← hB]
    cases rd <;> first | exact he2 | exact absurd rfl hRdNe.1 | exact absurd rfl hRdNe.2.1 |
      exact absurd rfl hRdNe.2.2.1 | exact absurd rfl hRdNe.2.2.2
  refine ⟨coreExec_castEvs (he1.trans he2') ?_, by cases rd <;> rfl, by cases rd <;> rfl⟩
  simp only [c2DaCbLimbEvs, c2LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

/-! ## 5. One Complete Core 2 Montgomery Ladder Round (`0x0a90` → `0x0a90`/`0x0d0c`) -/

private noncomputable def c2RHead1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0a90, .fifoPop .x12 2, 2), (0x0a92, .bin .add .x10 .x0 .x2, 2),
   (0x0a94, .lw .x14 .x10 28, 2), (0x0a96, .fifoPush 3 .x14, 2),
   (0x0a98, .lw .x14 .x10 0, 2), (0x0a9a, .fifoPush 3 .x14, 2)]

private noncomputable def c2RHead2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0a9c, .lw .x14 .x10 4, 2), (0x0a9e, .fifoPush 3 .x14, 2),
   (0x0aa0, .lw .x14 .x10 8, 2), (0x0aa2, .fifoPush 3 .x14, 2),
   (0x0aa4, .lw .x14 .x10 12, 2), (0x0aa6, .fifoPush 3 .x14, 2)]

private noncomputable def c2RHead3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0aa8, .lw .x14 .x10 16, 2), (0x0aaa, .fifoPush 3 .x14, 2),
   (0x0aac, .lw .x14 .x10 20, 2), (0x0aae, .fifoPush 3 .x14, 2),
   (0x0ab0, .lw .x14 .x10 24, 2), (0x0ab2, .fifoPush 3 .x14, 2)]

private noncomputable def c2PopX3_1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0ab4, .imm .addi .x10 .x2 32, 2), (0x0ab6, .fifoPop .x14 2, 2),
   (0x0ab8, .sw .x14 .x10 0, 2), (0x0aba, .fifoPop .x14 2, 2), (0x0abc, .sw .x14 .x10 4, 2)]

private noncomputable def c2PopX3_2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0abe, .fifoPop .x14 2, 2), (0x0ac0, .sw .x14 .x10 8, 2),
   (0x0ac2, .fifoPop .x14 2, 2), (0x0ac4, .sw .x14 .x10 12, 2),
   (0x0ac6, .fifoPop .x14 2, 2), (0x0ac8, .sw .x14 .x10 16, 2)]

private noncomputable def c2PopX3_3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0aca, .fifoPop .x14 2, 2), (0x0acc, .sw .x14 .x10 20, 2),
   (0x0ace, .fifoPop .x14 2, 2), (0x0ad0, .sw .x14 .x10 24, 2),
   (0x0ad2, .fifoPop .x14 2, 2), (0x0ad4, .sw .x14 .x10 28, 2)]

private noncomputable def c2CTop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0ad6, .nop, 2), (0x0ad8, .lw .x13 .x2 28, 2), (0x0ada, .fifoPop .x14 2, 2),
   (0x0adc, .bin .xor .x8 .x14 .x13, 4), (0x0ae0, .bin .and .x8 .x8 .x12, 2),
   (0x0ae2, .bin .xor .x13 .x13 .x8, 2)]

private noncomputable def c2CTop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0ae4, .lw .x14 .x2 60, 2), (0x0ae6, .imm .addi .x9 .x0 19, 2),
   (0x0ae8, .bin .add .x15 .x13 .x14, 4), (0x0aec, .bin .sltu .x5 .x15 .x14, 4),
   (0x0af0, .imm .srli .x13 .x15 31, 4)]

private noncomputable def c2CTop3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0af4, .imm .slli .x5 .x5 1, 2), (0x0af6, .imm .slli .x15 .x15 1, 2),
   (0x0af8, .bin .or .x5 .x5 .x13, 4), (0x0afc, .bin .mul .x5 .x5 .x9, 4),
   (0x0b00, .imm .srli .x15 .x15 1, 4)]

private noncomputable def c2CTailOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0be4, .bin .add .x15 .x15 .x5, 2), (0x0be6, .sw .x15 .x2 92, 2),
   (0x0be8, .imm .addi .x10 .x2 64, 2), (0x0bea, .imm .addi .x12 .x2 64, 2)]

private noncomputable def c2PushCb1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bf0, .fifoPush 3 .x12, 2), (0x0bf2, .lw .x14 .x10 0, 2), (0x0bf4, .fifoPush 3 .x14, 2),
   (0x0bf6, .lw .x14 .x10 4, 2), (0x0bf8, .fifoPush 3 .x14, 2)]

private noncomputable def c2PushCb2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bfa, .lw .x14 .x10 8, 2), (0x0bfc, .fifoPush 3 .x14, 2),
   (0x0bfe, .lw .x14 .x10 12, 2), (0x0c00, .fifoPush 3 .x14, 2),
   (0x0c02, .lw .x14 .x10 16, 2), (0x0c04, .fifoPush 3 .x14, 2)]

private noncomputable def c2PushCb3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c06, .lw .x14 .x10 20, 2), (0x0c08, .fifoPush 3 .x14, 2),
   (0x0c0a, .lw .x14 .x10 24, 2), (0x0c0c, .fifoPush 3 .x14, 2), (0x0c0e, .nop, 2)]

private noncomputable def c2EvSetOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c10, .lw .x13 .x2 132, 2), (0x0c12, .evSet .x13, 2),
   (0x0c14, .imm .xori .x13 .x13 6, 4), (0x0c18, .sw .x13 .x2 132, 2), (0x0c1a, .nop, 2)]

private noncomputable def c2DaCbTop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c1c, .fifoPop .x13 2, 2), (0x0c1e, .imm .addi .x6 .x0 19, 2),
   (0x0c20, .bin .sltu .x5 .x13 .x12, 4), (0x0c24, .bin .sub .x13 .x13 .x12, 2),
   (0x0c26, .imm .slli .x5 .x5 1, 2), (0x0c28, .imm .srli .x14 .x13 31, 4)]

private noncomputable def c2DaCbTop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c2c, .bin .sub .x5 .x5 .x14, 4), (0x0c30, .imm .addi .x5 .x5 1, 4),
   (0x0c34, .bin .mul .x5 .x5 .x6, 4), (0x0c38, .imm .lui .x15 .x0 524288, 4),
   (0x0c3c, .bin .or .x15 .x15 .x13, 4)]

private noncomputable def c2DaCbFootOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ce8, .bin .sub .x27 .x15 .x5, 4), (0x0cec, .imm .addi .x10 .x2 32, 4)]

private noncomputable def c2MulMemArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0cf4, .bin .add .x10 .x0 .x2, 2), (0x0cf6, .imm .addi .x11 .x2 96, 2),
   (0x0cf8, .imm .addi .x12 .x2 32, 4)]

private noncomputable def c2LoopDecOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0d00, .lw .x13 .x2 128, 2), (0x0d02, .imm .addi .x13 .x13 (-1), 4),
   (0x0d06, .sw .x13 .x2 128, 2)]

private theorem c2RHead1_chk : c2Img.decodeSLBlock 0x0a90 6 = some c2RHead1Ops := rfl
private theorem c2RHead2_chk : c2Img.decodeSLBlock 0x0a9c 6 = some c2RHead2Ops := rfl
private theorem c2RHead3_chk : c2Img.decodeSLBlock 0x0aa8 6 = some c2RHead3Ops := rfl
private theorem c2PopX3_1_chk : c2Img.decodeSLBlock 0x0ab4 5 = some c2PopX3_1Ops := rfl
private theorem c2PopX3_2_chk : c2Img.decodeSLBlock 0x0abe 6 = some c2PopX3_2Ops := rfl
private theorem c2PopX3_3_chk : c2Img.decodeSLBlock 0x0aca 6 = some c2PopX3_3Ops := rfl
private theorem c2CTop1_chk : c2Img.decodeSLBlock 0x0ad6 6 = some c2CTop1Ops := rfl
private theorem c2CTop2_chk : c2Img.decodeSLBlock 0x0ae4 5 = some c2CTop2Ops := rfl
private theorem c2CTop3_chk : c2Img.decodeSLBlock 0x0af4 5 = some c2CTop3Ops := rfl
private theorem c2C0_1 : c2Img.decodeSLBlock 0x0b04 6 = some (c2CLimbOps1 0x0b04 0) := rfl
private theorem c2C0_2 : c2Img.decodeSLBlock 0x0b12 6 = some (c2CLimbOps2 0x0b04 0) := rfl
private theorem c2C1_1 : c2Img.decodeSLBlock 0x0b24 6 = some (c2CLimbOps1 0x0b24 4) := rfl
private theorem c2C1_2 : c2Img.decodeSLBlock 0x0b32 6 = some (c2CLimbOps2 0x0b24 4) := rfl
private theorem c2C2_1 : c2Img.decodeSLBlock 0x0b44 6 = some (c2CLimbOps1 0x0b44 8) := rfl
private theorem c2C2_2 : c2Img.decodeSLBlock 0x0b52 6 = some (c2CLimbOps2 0x0b44 8) := rfl
private theorem c2C3_1 : c2Img.decodeSLBlock 0x0b64 6 = some (c2CLimbOps1 0x0b64 12) := rfl
private theorem c2C3_2 : c2Img.decodeSLBlock 0x0b72 6 = some (c2CLimbOps2 0x0b64 12) := rfl
private theorem c2C4_1 : c2Img.decodeSLBlock 0x0b84 6 = some (c2CLimbOps1 0x0b84 16) := rfl
private theorem c2C4_2 : c2Img.decodeSLBlock 0x0b92 6 = some (c2CLimbOps2 0x0b84 16) := rfl
private theorem c2C5_1 : c2Img.decodeSLBlock 0x0ba4 6 = some (c2CLimbOps1 0x0ba4 20) := rfl
private theorem c2C5_2 : c2Img.decodeSLBlock 0x0bb2 6 = some (c2CLimbOps2 0x0ba4 20) := rfl
private theorem c2C6_1 : c2Img.decodeSLBlock 0x0bc4 6 = some (c2CLimbOps1 0x0bc4 24) := rfl
private theorem c2C6_2 : c2Img.decodeSLBlock 0x0bd2 6 = some (c2CLimbOps2 0x0bc4 24) := rfl
private theorem c2CTail_chk : c2Img.decodeSLBlock 0x0be4 4 = some c2CTailOps := rfl
private theorem c2FeMulJal_chk : c2Img.checkJalAt 0x0bec .x1 (-3016) 4 = true := rfl
private theorem c2PushCb1_chk : c2Img.decodeSLBlock 0x0bf0 5 = some c2PushCb1Ops := rfl
private theorem c2PushCb2_chk : c2Img.decodeSLBlock 0x0bfa 6 = some c2PushCb2Ops := rfl
private theorem c2PushCb3_chk : c2Img.decodeSLBlock 0x0c06 5 = some c2PushCb3Ops := rfl
private theorem c2EvSet_chk : c2Img.decodeSLBlock 0x0c10 5 = some c2EvSetOps := rfl
private theorem c2DaCbTop1_chk : c2Img.decodeSLBlock 0x0c1c 6 = some c2DaCbTop1Ops := rfl
private theorem c2DaCbTop2_chk : c2Img.decodeSLBlock 0x0c2c 5 = some c2DaCbTop2Ops := rfl
private theorem c2DaCb0_1 : c2Img.decodeSLBlock 0x0c40 4 = some (c2DaCbOps1 0x0c40 64) := rfl
private theorem c2DaCb0_2 : c2Img.decodeSLBlock 0x0c4c 4 = some (c2DaCbOps2 0x0c40 .x11) := rfl
private theorem c2DaCb1_1 : c2Img.decodeSLBlock 0x0c58 4 = some (c2DaCbOps1 0x0c58 68) := rfl
private theorem c2DaCb1_2 : c2Img.decodeSLBlock 0x0c64 4 = some (c2DaCbOps2 0x0c58 .x12) := rfl
private theorem c2DaCb2_1 : c2Img.decodeSLBlock 0x0c70 4 = some (c2DaCbOps1 0x0c70 72) := rfl
private theorem c2DaCb2_2 : c2Img.decodeSLBlock 0x0c7c 4 = some (c2DaCbOps2 0x0c70 .x8) := rfl
private theorem c2DaCb3_1 : c2Img.decodeSLBlock 0x0c88 4 = some (c2DaCbOps1 0x0c88 76) := rfl
private theorem c2DaCb3_2 : c2Img.decodeSLBlock 0x0c94 4 = some (c2DaCbOps2 0x0c88 .x9) := rfl
private theorem c2DaCb4_1 : c2Img.decodeSLBlock 0x0ca0 4 = some (c2DaCbOps1 0x0ca0 80) := rfl
private theorem c2DaCb4_2 : c2Img.decodeSLBlock 0x0cac 4 = some (c2DaCbOps2 0x0ca0 .x3) := rfl
private theorem c2DaCb5_1 : c2Img.decodeSLBlock 0x0cb8 4 = some (c2DaCbOps1 0x0cb8 84) := rfl
private theorem c2DaCb5_2 : c2Img.decodeSLBlock 0x0cc4 4 = some (c2DaCbOps2 0x0cb8 .x4) := rfl
private theorem c2DaCb6_1 : c2Img.decodeSLBlock 0x0cd0 4 = some (c2DaCbOps1 0x0cd0 88) := rfl
private theorem c2DaCb6_2 : c2Img.decodeSLBlock 0x0cdc 4 = some (c2DaCbOps2 0x0cd0 .x26) := rfl
private theorem c2DaCbFoot_chk : c2Img.decodeSLBlock 0x0ce8 2 = some c2DaCbFootOps := rfl
private theorem c2FeSqrJal_chk : c2Img.checkJalAt 0x0cf0 .x1 (-2096) 4 = true := rfl
private theorem c2MulMemArg_chk : c2Img.decodeSLBlock 0x0cf4 3 = some c2MulMemArgOps := rfl
private theorem c2MulMemJal_chk : c2Img.checkJalAt 0x0cfc .x1 (-3316) 4 = true := rfl
private theorem c2LoopDec_chk : c2Img.decodeSLBlock 0x0d00 3 = some c2LoopDecOps := rfl
private theorem c2LoopBr_chk : c2Img.checkBranchAt 0x0d08 1 .x13 .x0 (-632) 4 = true := rfl

private theorem c2_c_and_cb_exec {im : Imem} {c : BioCoreState}
    {mask : BitVec 32} {x3New z2W bW : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0a90#32) (hsp : c.regs.X2 = 0x0f78#32) :
    let z3W := readWords im 0x0f78#32 8
    let z3New := List.ofFn fun i : Fin 8 =>
      z3W.getD i.1 0#32 ^^^ ((z2W.getD i.1 0#32 ^^^ z3W.getD i.1 0#32) &&& mask)
    ∃ c' im',
      CoreExec c2Img 2
        ([(0x0a90#32, .pop 2 mask)] ++ c2PushZ3Evs z3W ++ c2PopX3Evs x3New ++
         [(0x0ad8#32, .local), (0x0ada#32, .pop 2 (z2W.getD 7 0#32))] ++
         c2LocEvs [0x0adc, 0x0ae0, 0x0ae2, 0x0ae4, 0x0ae6, 0x0ae8, 0x0aec, 0x0af0, 0x0af4,
           0x0af6, 0x0af8, 0x0afc, 0x0b00] ++
         c2CLimbEvs 0x0b04 (z2W.getD 0 0#32) ++ c2CLimbEvs 0x0b24 (z2W.getD 1 0#32) ++
         c2CLimbEvs 0x0b44 (z2W.getD 2 0#32) ++ c2CLimbEvs 0x0b64 (z2W.getD 3 0#32) ++
         c2CLimbEvs 0x0b84 (z2W.getD 4 0#32) ++ c2CLimbEvs 0x0ba4 (z2W.getD 5 0#32) ++
         c2CLimbEvs 0x0bc4 (z2W.getD 6 0#32) ++
         c2LocEvs [0x0be4, 0x0be6, 0x0be8, 0x0bea, 0x0bec] ++
         c2FeMulEvs (bW.getD 0 0#32) (bW.getD 1 0#32) (bW.getD 2 0#32) (bW.getD 3 0#32)
           (bW.getD 4 0#32) (bW.getD 5 0#32) (bW.getD 6 0#32) (bW.getD 7 0#32))
        c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0bf0#32 ∧ c'.regs.X2 = 0x0f78#32 ∧ c'.regs.X10 = 0x0f78#32 + 64#32 ∧
      c'.regs.X12 = (readWords im' (0x0f78#32 + 64#32) 8).getD 7 0#32 ∧
      readWords im' (0x0f78#32 + 96#32) 8 = readWords im (0x0f78#32 + 96#32) 8 ∧
      im'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) =
        im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) ∧
      im'.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) =
        im.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) ∧
      limbs32Val (readWords im' (0x0f78#32 + 64#32) 8) % p25519 =
        (limbs32Val (List.ofFn fun i : Fin 8 => bW.getD i.1 0#32) *
          (limbs32Val z3New + limbs32Val (List.ofFn fun i : Fin 8 => x3New.getD i.1 0#32))) %
          p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let z0 := im.readWord ((0x0f78#32 + 0#32).extractLsb' 2 10)
  let z1 := im.readWord ((0x0f78#32 + 4#32).extractLsb' 2 10)
  let z2 := im.readWord ((0x0f78#32 + 8#32).extractLsb' 2 10)
  let z3 := im.readWord ((0x0f78#32 + 12#32).extractLsb' 2 10)
  let z4 := im.readWord ((0x0f78#32 + 16#32).extractLsb' 2 10)
  let z5 := im.readWord ((0x0f78#32 + 20#32).extractLsb' 2 10)
  let z6 := im.readWord ((0x0f78#32 + 24#32).extractLsb' 2 10)
  let z7 := im.readWord ((0x0f78#32 + 28#32).extractLsb' 2 10)
  have hZ3Eq : readWords im 0x0f78#32 8 = [z0, z1, z2, z3, z4, z5, z6, z7] := by
    rw [readWords8_of_sp]; rfl
  obtain ⟨heH1, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0a90 6 c2RHead1Ops c2RHead1_chk
    (c := ⟨0x0a90#32, ⟨ra, 0x0f78#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [mask]) hload rfl rfl rfl
    (by dsimp only [c2RHead1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalBinOp,
          BioRegs.set, BioRegs.get]
        rw [BitVec.zero_add]
        exact ⟨List.cons_ne_nil _ _, trivial, c2_sp_loc 28 (by decide) (by decide), trivial,
          c2_sp_loc 0 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2RHead1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heH1
  simp only [BitVec.zero_add,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (0x0a90#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0a9c#32 from rfl]
    at heH1
  obtain ⟨heH2, _, _, _⟩ := c2_sl_then 0x0a9c 6 c2RHead2Ops c2RHead2_chk heH1 hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2RHead2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc 4 (by decide) (by decide), trivial, c2_sp_loc 8 (by decide) (by decide),
          trivial, c2_sp_loc 12 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2RHead2Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heH2
  simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (0x0a9c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0aa8#32 from rfl]
    at heH2
  obtain ⟨heH3, _, _, _⟩ := c2_sl_then 0x0aa8 6 c2RHead3Ops c2RHead3_chk heH2 hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2RHead3Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc 16 (by decide) (by decide), trivial, c2_sp_loc 20 (by decide) (by decide),
          trivial, c2_sp_loc 24 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2RHead3Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heH3
  simp only [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
    show (0x0aa8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ab4#32 from rfl]
    at heH3
  let x0 := x3New.getD 0 0#32; let x1 := x3New.getD 1 0#32; let x2 := x3New.getD 2 0#32
  let x3v := x3New.getD 3 0#32; let x4v := x3New.getD 4 0#32; let x5v := x3New.getD 5 0#32
  let x6v := x3New.getD 6 0#32; let x7v := x3New.getD 7 0#32
  obtain ⟨heP1, hldP1, _, _⟩ :=
    c2_sl_then 0x0ab4 5 c2PopX3_1Ops c2PopX3_1_chk heH3 hload rfl rfl rfl
    (inVals := [x0, x1])
    (by dsimp only [c2PopX3_1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalImmOp3,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, List.cons_ne_nil _ _, by
          rw [show (0x0f78#32 + (32 : Int64).toBitVec.setWidth 32 +
            (0 : Int64).toBitVec.setWidth 32 :
            BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 32 from rfl]
          exact c2_sp_addr_stk 32 (by decide) (by decide),
          List.cons_ne_nil _ _, by
          rw [show (0x0f78#32 + (32 : Int64).toBitVec.setWidth 32 +
            (4 : Int64).toBitVec.setWidth 32 :
            BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 36 from rfl]
          exact c2_sp_addr_stk 36 (by decide) (by decide), trivial⟩)
  dsimp only [c2PopX3_1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heP1 hldP1
  rw [show (0x0ab4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0abe#32 from rfl] at heP1
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (0x0f78#32 + 32#32 + 0#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 32 from rfl,
    show (0x0f78#32 + 32#32 + 4#32 : BitVec 32) = 0x0f78#32 +
      BitVec.ofNat 32 36 from rfl] at heP1 hldP1
  obtain ⟨heP2, hldP2, _, _⟩ :=
    c2_sl_then 0x0abe 6 c2PopX3_2Ops c2PopX3_2_chk heP1 hldP1 rfl rfl rfl
    (inVals := [x2, x3v, x4v])
    (by dsimp only [c2PopX3_2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 40 from rfl]
            exact c2_sp_addr_stk 40 (by decide) (by decide),
          List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (12 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 44 from rfl]
            exact c2_sp_addr_stk 44 (by decide) (by decide),
          List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (16 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 48 from rfl]
            exact c2_sp_addr_stk 48 (by decide) (by decide),
          trivial⟩)
  dsimp only [c2PopX3_2Ops, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heP2 hldP2
  rw [show (0x0abe#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0aca#32 from rfl]
    at heP2
  simp only [
    show (0x0f78#32 + 32#32 + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 40 from rfl,
    show (0x0f78#32 + 32#32 + (12 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 44 from rfl,
    show (0x0f78#32 + 32#32 + (16 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 48 from rfl] at heP2 hldP2
  obtain ⟨heP3, hldP3, _, _⟩ :=
    c2_sl_then 0x0aca 6 c2PopX3_3Ops c2PopX3_3_chk heP2 hldP2 rfl rfl rfl
    (inVals := [x5v, x6v, x7v])
    (by dsimp only [c2PopX3_3Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (20 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 52 from rfl]
            exact c2_sp_addr_stk 52 (by decide) (by decide),
          List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (24 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 56 from rfl]
            exact c2_sp_addr_stk 56 (by decide) (by decide),
          List.cons_ne_nil _ _, by
            rw [show (0x0f78#32 + 32#32 + (28 : Int64).toBitVec.setWidth 32 : BitVec 32) =
              0x0f78#32 + BitVec.ofNat 32 60 from rfl]
            exact c2_sp_addr_stk 60 (by decide) (by decide),
          trivial⟩)
  dsimp only [c2PopX3_3Ops, evalSLBlock3, execMini3, setSReg, getSReg,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heP3 hldP3
  rw [show (0x0aca#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ad6#32 from rfl]
    at heP3
  simp only [
    show (0x0f78#32 + 32#32 + (20 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 52 from rfl,
    show (0x0f78#32 + 32#32 + (24 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 56 from rfl,
    show (0x0f78#32 + 32#32 + (28 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + BitVec.ofNat 32 60 from rfl] at heP3 hldP3
  let zn0 := z0 ^^^ ((z2W.getD 0 0#32 ^^^ z0) &&& mask)
  let zn1 := z1 ^^^ ((z2W.getD 1 0#32 ^^^ z1) &&& mask)
  let zn2 := z2 ^^^ ((z2W.getD 2 0#32 ^^^ z2) &&& mask)
  let zn3 := z3 ^^^ ((z2W.getD 3 0#32 ^^^ z3) &&& mask)
  let zn4 := z4 ^^^ ((z2W.getD 4 0#32 ^^^ z4) &&& mask)
  let zn5 := z5 ^^^ ((z2W.getD 5 0#32 ^^^ z5) &&& mask)
  let zn6 := z6 ^^^ ((z2W.getD 6 0#32 ^^^ z6) &&& mask)
  let zn7 := z7 ^^^ ((z2W.getD 7 0#32 ^^^ z7) &&& mask)
  obtain ⟨heT1, _, _, _⟩ := c2_sl_then 0x0ad6 6 c2CTop1Ops c2CTop1_chk heP3 hldP3 rfl rfl rfl
    (inVals := [z2W.getD 7 0#32])
    (by dsimp only [c2CTop1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, c2_sp_loc 28 (by decide) (by decide), List.cons_ne_nil _ _,
          trivial, trivial, trivial, trivial⟩)
  dsimp only [c2CTop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heT1
  rw [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (0x0ad6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 = 0x0ae4#32 from rfl]
    at heT1
  simp (disch := decide) only [imem_write_sp_ne] at heT1
  obtain ⟨heT2, _, _, _⟩ := c2_sl_then 0x0ae4 5 c2CTop2Ops c2CTop2_chk heT1 hldP3 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2CTop2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc 60 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2CTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT2
  rw [show (60 : Int64).toBitVec.setWidth 32 = 60#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl, BitVec.zero_add,
    WordMem.readWord_writeWord_same,
    show (0x0ae4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 = 0x0af4#32 from rfl] at heT2
  obtain ⟨heT3, _, _, _⟩ := c2_sl_then 0x0af4 5 c2CTop3Ops c2CTop3_chk heT2 hldP3 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2CTop3Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT3
  simp only [show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show im.readWord ((0x0f78#32 + 28#32).extractLsb' 2 10) = z7 from rfl,
    show (0x0af4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 = 0x0b04#32 from rfl] at heT3
  rcases hTop : addPreFoldTop zn7 x7v with ⟨c0, base7⟩
  have hc0Eq : (((if (zn7 + x7v).ult x7v then 1#32 else 0#32) <<< 1) |||
      (zn7 + x7v).ushiftRight 31) * 19#32 = c0 := congrArg Prod.fst hTop
  have hbase7Eq : ((zn7 + x7v) <<< 1).ushiftRight 1 = base7 := congrArg Prod.snd hTop
  dsimp only [zn7] at hc0Eq hbase7Eq
  rw [hc0Eq, hbase7Eq] at heT3
  rcases ha0 : addStep3 zn0 x0 c0 with ⟨r0, c1⟩
  rcases ha1 : addStep3 zn1 x1 c1 with ⟨r1, c2⟩
  rcases ha2 : addStep3 zn2 x2 c2 with ⟨r2, c3⟩
  rcases ha3 : addStep3 zn3 x3v c3 with ⟨r3, c4⟩
  rcases ha4 : addStep3 zn4 x4v c4 with ⟨r4, c5⟩
  rcases ha5 : addStep3 zn5 x5v c5 with ⟨r5, c6⟩
  rcases ha6 : addStep3 zn6 x6v c6 with ⟨r6, c7⟩
  obtain ⟨heC0, hld0, _, _⟩ := c2_c_limb_then 0x0b04 0 (by decide) (by decide) c2C0_1 c2C0_2
    (z2i := z2W.getD 0 0#32) heT3 hldP3 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha0)
  dsimp only [setSReg, BioRegs.set] at heC0 hld0
  obtain ⟨heC1, hld1, _, _⟩ := c2_c_limb_then 0x0b24 4 (by decide) (by decide) c2C1_1 c2C1_2
    (z2i := z2W.getD 1 0#32) heC0 hld0 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha1)
  dsimp only [setSReg, BioRegs.set] at heC1 hld1
  obtain ⟨heC2, hld2, _, _⟩ := c2_c_limb_then 0x0b44 8 (by decide) (by decide) c2C2_1 c2C2_2
    (z2i := z2W.getD 2 0#32) heC1 hld1 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha2)
  dsimp only [setSReg, BioRegs.set] at heC2 hld2
  obtain ⟨heC3, hld3, _, _⟩ := c2_c_limb_then 0x0b64 12 (by decide) (by decide) c2C3_1 c2C3_2
    (z2i := z2W.getD 3 0#32) heC2 hld2 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha3)
  dsimp only [setSReg, BioRegs.set] at heC3 hld3
  obtain ⟨heC4, hld4, _, _⟩ := c2_c_limb_then 0x0b84 16 (by decide) (by decide) c2C4_1 c2C4_2
    (z2i := z2W.getD 4 0#32) heC3 hld3 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha4)
  dsimp only [setSReg, BioRegs.set] at heC4 hld4
  obtain ⟨heC5, hld5, _, _⟩ := c2_c_limb_then 0x0ba4 20 (by decide) (by decide) c2C5_1 c2C5_2
    (z2i := z2W.getD 5 0#32) heC4 hld4 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha5)
  dsimp only [setSReg, BioRegs.set] at heC5 hld5
  obtain ⟨heC6, hld6, _, _⟩ := c2_c_limb_then 0x0bc4 24 (by decide) (by decide) c2C6_1 c2C6_2
    (z2i := z2W.getD 6 0#32) heC5 hld5 rfl rfl rfl rfl (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]; exact ha6)
  dsimp only [setSReg, BioRegs.set] at heC6 hld6
  obtain ⟨heTl, hld7, _, _⟩ := c2_sl_then 0x0be4 4 c2CTailOps c2CTail_chk heC6 hld6 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2CTailOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, c2_sp_stk 92 (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [c2CTailOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heTl hld7
  rw [show (0x0be4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bec#32 from rfl] at heTl
  simp only [show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl] at heTl hld7
  obtain ⟨cCall, hcCall, heJ⟩ := c2_jal_call 0x0bec .x1 (-3016) 4 0x0bf0#32 0x0024#32
    c2FeMulJal_chk (by decide) (by decide) heTl hld7 rfl rfl rfl
  let imP3 := (((((((im.writeWord ((0x0f78#32 + BitVec.ofNat 32 32).extractLsb' 2 10) x0).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 36).extractLsb' 2 10) x1).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 40).extractLsb' 2 10) x2).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 44).extractLsb' 2 10) x3v).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 48).extractLsb' 2 10) x4v).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 52).extractLsb' 2 10) x5v).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 56).extractLsb' 2 10) x6v).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 60).extractLsb' 2 10) x7v
  let imC := (((((((imP3.writeWord ((0x0f78#32 + BitVec.ofNat 32 (64 +
    0)).extractLsb' 2 10) r0).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 4)).extractLsb' 2 10) r1).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 8)).extractLsb' 2 10) r2).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 12)).extractLsb' 2 10) r3).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 16)).extractLsb' 2 10) r4).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 20)).extractLsb' 2 10) r5).writeWord
    ((0x0f78#32 + BitVec.ofNat 32 (64 + 24)).extractLsb' 2 10) r6).writeWord
    ((0x0f78#32 + 92#32).extractLsb' 2 10) (base7 + c7)
  obtain ⟨cF, imF, heMul, hldF, htF, hpF, hpcF, _, hspF, h10F, h12F, hAgF, hModF⟩ :=
    c2_fe_mul_spec (c := cCall) (im := imC) (sp := 0x0f78#32) (out := 0x0f78#32 + 64#32)
      (bPtr := 0x0f78#32 + 64#32) (a0 := bW.getD 0 0#32) (a1 := bW.getD 1 0#32)
      (a2 := bW.getD 2 0#32) (a3 := bW.getD 3 0#32) (a4 := bW.getD 4 0#32)
      (a5 := bW.getD 5 0#32) (a6 := bW.getD 6 0#32) (a7 := bW.getD 7 0#32)
      hld7 (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall])
      (by rw [hcCall]; rfl) (by rw [hcCall]; rfl) (by rw [hcCall]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have heAll := heJ.trans heMul
  rw [hcCall] at hpcF; dsimp only [setSReg, BioRegs.set] at hpcF
  rw [show (0x0bf0#32 : BitVec 32) &&& ~~~1#32 = 0x0bf0#32 from rfl] at hpcF
  have hCRead : readWords imC (0x0f78#32 + 64#32) 8 =
      addPreFold8 zn0 zn1 zn2 zn3 zn4 zn5 zn6 zn7 x0 x1 x2 x3v x4v x5v x6v x7v := by
    rw [readWords8_of_sp]
    simp only [addPreFold8, hTop, ha0, ha1, ha2, ha3, ha4, ha5, ha6, imC, imP3]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same,
      show (0x0f78#32 + 64#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 64 from rfl,
      show (0x0f78#32 + 64#32 + 4#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 68 from rfl,
      show (0x0f78#32 + 64#32 + 8#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 72 from rfl,
      show (0x0f78#32 + 64#32 + 12#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 76 from rfl,
      show (0x0f78#32 + 64#32 + 16#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 80 from rfl,
      show (0x0f78#32 + 64#32 + 20#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 84 from rfl,
      show (0x0f78#32 + 64#32 + 24#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 88 from rfl,
      show (0x0f78#32 + 64#32 + 28#32 : BitVec 32) = 0x0f78#32 + BitVec.ofNat 32 92 from rfl]
  have hPreX1 : readWords imC (0x0f78#32 + 96#32) 8 = readWords im (0x0f78#32 + 96#32) 8 := by
    dsimp only [imC, imP3]
    simp (disch := first | decide | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inl (by decide))
      only [readWords_write_outside_sp]
  have hPre128 : imC.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) =
      im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) := by
    dsimp only [imC, imP3]; simp (disch := decide) only [imem_write_sp_ne]
  have hPre132 : imC.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) =
      im.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) := by
    dsimp only [imC, imP3]; simp (disch := decide) only [imem_write_sp_ne]
  have hX1F : readWords imF (0x0f78#32 + 96#32) 8 = readWords im (0x0f78#32 + 96#32) 8 := by
    rw [← hPreX1, readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgF ((0x0f78#32 + 96#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgF ((0x0f78#32 + 96#32 + 28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide))]
  have h128F : imF.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) =
      im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) := by
    rw [← hPre128]; exact hAgF _ (Or.inr (by decide)) (Or.inr (by decide))
  have h132F : imF.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) =
      im.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) := by
    rw [← hPre132]; exact hAgF _ (Or.inr (by decide)) (Or.inr (by decide))
  have h12Gd : (readWords imF (0x0f78#32 + 64#32) 8).getD 7 0#32 =
      imF.readWord ((0x0f78#32 + 64#32 + 28#32).extractLsb' 2 10) := by
    rw [readWords8_of_sp]; rfl
  have hList8 : ∀ (f : Fin 8 → BitVec 32), List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := fun _ => rfl
  have hModOut : limbs32Val (readWords imF (0x0f78#32 + 64#32) 8) % p25519 =
      (limbs32Val (List.ofFn fun i : Fin 8 => bW.getD i.1 0#32) *
        (limbs32Val [zn0, zn1, zn2, zn3, zn4, zn5, zn6, zn7] +
          limbs32Val (List.ofFn fun i : Fin 8 => x3New.getD i.1 0#32))) % p25519 := by
    rw [hModF, hCRead, hList8, hList8, Nat.mul_mod, addPreFold8_mod_p25519, ← Nat.mul_mod]
    rfl
  rw [hZ3Eq]
  refine ⟨cF, imF, coreExec_castEvs heAll ?_, hldF, htF, hpF, hpcF, hspF, h10F,
    by rw [h12Gd]; exact h12F, hX1F, h128F, h132F, ?_⟩
  · simp only [c2PushZ3Evs, c2PopX3Evs, c2LocEvs, List.map, List.cons_append, List.nil_append,
      List.append_assoc, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      z0, z1, z2, z3, z4, z5, z6, z7, x0, x1, x2, x3v, x4v, x5v, x6v, x7v]
  · rw [hList8]
    exact hModOut

public theorem c2_ladder_round_exec {im : Imem} {c : BioCoreState} {iter : Nat}
    {mask evBit : BitVec 32} {x3New z2W bW daW : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0a90#32) (hsp : c.regs.X2 = 0x0f78#32)
    (hIterPos : 1 ≤ iter) (hIterLe : iter ≤ 255)
    (hIterMem : im.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 iter)
    (hEvMem : im.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = evBit) :
    let z3W := readWords im 0x0f78#32 8
    let x1W := readWords im (0x0f78#32 + 96#32) 8
    let z3New := List.ofFn fun i : Fin 8 =>
      z3W.getD i.1 0#32 ^^^ ((z2W.getD i.1 0#32 ^^^ z3W.getD i.1 0#32) &&& mask)
    ∃ cbW c' im',
      cbW.length = 8 ∧
      limbs32Val cbW % p25519 =
        (limbs32Val (List.ofFn fun i : Fin 8 => bW.getD i.1 0#32) *
          (limbs32Val z3New + limbs32Val (List.ofFn fun i : Fin 8 => x3New.getD i.1 0#32))) %
          p25519 ∧
      CoreExec c2Img 2 (c2LadderRoundEvs mask evBit z3W x3New z2W bW cbW daW) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if iter = 1 then 0x0d0c#32 else 0x0a90#32) ∧ c'.regs.X2 = 0x0f78#32 ∧
      readWords im' (0x0f78#32 + 96#32) 8 = x1W ∧
      im'.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter - 1) ∧
      im'.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = evBit ^^^ 6#32 ∧
      limbs32Val (readWords im' 0x0f78#32 8) % p25519 =
        (limbs32Val x1W *
          (((limbs32Val (List.ofFn fun i : Fin 8 => daW.getD i.1 0#32) +
              (p25519 - limbs32Val cbW % p25519)) *
            (limbs32Val (List.ofFn fun i : Fin 8 => daW.getD i.1 0#32) +
              (p25519 - limbs32Val cbW % p25519))) % p25519)) % p25519 := by
  obtain ⟨c1, im1, heC, hld1, ht1, hp1, hpc1, hsp1, h10_1, h12_1, hX1_1, hIt1, hEv1, hModCb⟩ :=
    c2_c_and_cb_exec (mask := mask) (x3New := x3New) (z2W := z2W) (bW := bW) hload hnt hnp hpc hsp
  let cb0 := im1.readWord ((0x0f78#32 + 64#32).extractLsb' 2 10)
  let cb1 := im1.readWord ((0x0f78#32 + 68#32).extractLsb' 2 10)
  let cb2 := im1.readWord ((0x0f78#32 + 72#32).extractLsb' 2 10)
  let cb3 := im1.readWord ((0x0f78#32 + 76#32).extractLsb' 2 10)
  let cb4 := im1.readWord ((0x0f78#32 + 80#32).extractLsb' 2 10)
  let cb5 := im1.readWord ((0x0f78#32 + 84#32).extractLsb' 2 10)
  let cb6 := im1.readWord ((0x0f78#32 + 88#32).extractLsb' 2 10)
  let cb7 := im1.readWord ((0x0f78#32 + 92#32).extractLsb' 2 10)
  have hCbEq : readWords im1 (0x0f78#32 + 64#32) 8 = [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7] := by
    rw [readWords8_of_sp]; rfl
  have h12Val : c1.regs.X12 = cb7 := by rw [h12_1, hCbEq]; rfl
  rcases c1 with ⟨c1pc, ⟨c1r1, c1r2, c1r3, c1r4, c1r5, c1r6, c1r7, c1r8, c1r9, c1r10, c1r11,
    c1r12, c1r13, c1r14, c1r15⟩, c1x26, c1x27, c1tr, c1pw⟩
  dsimp only at ht1 hp1 hpc1 hsp1 h10_1 h12Val
  rcases ht1 with rfl; rcases hp1 with rfl; rcases hpc1 with rfl; rcases hsp1 with rfl
  rcases h10_1 with rfl; rcases h12Val with rfl
  obtain ⟨heCb1, _, _, _⟩ := c2_sl_then 0x0bf0 5 c2PushCb1Ops c2PushCb1_chk heC hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2PushCb1Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨trivial, by rw [show (0x0f78#32 + 64#32 +
          (0 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 64 from rfl]; exact c2_sp_addr_loc 64 (by decide) (by decide),
          trivial, by rw [show (0x0f78#32 + 64#32 + (4 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 68 from rfl]; exact c2_sp_addr_loc 68 (by decide) (by decide),
          trivial, trivial⟩)
  dsimp only [c2PushCb1Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heCb1
  rw [show (0x0bf0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bfa#32 from rfl,
    show (0x0f78#32 + 64#32 + (0 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + 64#32 from rfl,
    show (0x0f78#32 + 64#32 + (4 : Int64).toBitVec.setWidth 32 : BitVec 32) =
      0x0f78#32 + 68#32 from rfl] at heCb1
  obtain ⟨heCb2, _, _, _⟩ := c2_sl_then 0x0bfa 6 c2PushCb2Ops c2PushCb2_chk heCb1 hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2PushCb2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨by rw [show (0x0f78#32 + 64#32 + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 72 from rfl]; exact c2_sp_addr_loc 72 (by decide) (by decide),
          trivial, by rw [show (0x0f78#32 + 64#32 + (12 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 76 from rfl]; exact c2_sp_addr_loc 76 (by decide) (by decide),
          trivial, by rw [show (0x0f78#32 + 64#32 + (16 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 80 from rfl]; exact c2_sp_addr_loc 80 (by decide) (by decide),
          trivial, trivial⟩)
  dsimp only [c2PushCb2Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heCb2
  rw [show (0x0bfa#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0c06#32 from rfl,
    show (0x0f78#32 + 64#32 + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0x0f78#32 +
      72#32 from rfl,
    show (0x0f78#32 + 64#32 + (12 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0x0f78#32 +
      76#32 from rfl,
    show (0x0f78#32 + 64#32 + (16 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0x0f78#32 +
      80#32 from rfl]
    at heCb2
  obtain ⟨heCb3, _, _, _⟩ := c2_sl_then 0x0c06 5 c2PushCb3Ops c2PushCb3_chk heCb2 hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2PushCb3Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨by rw [show (0x0f78#32 + 64#32 + (20 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 84 from rfl]; exact c2_sp_addr_loc 84 (by decide) (by decide),
          trivial, by rw [show (0x0f78#32 + 64#32 + (24 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0x0f78#32 + BitVec.ofNat 32 88 from rfl]; exact c2_sp_addr_loc 88 (by decide) (by decide),
          trivial, trivial, trivial⟩)
  dsimp only [c2PushCb3Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heCb3
  rw [show (0x0c06#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0c10#32 from rfl,
    show (0x0f78#32 + 64#32 + (20 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0x0f78#32 +
      84#32 from rfl,
    show (0x0f78#32 + 64#32 + (24 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0x0f78#32 +
      88#32 from rfl]
    at heCb3
  obtain ⟨heEv, hld2, _, _⟩ := c2_sl_then 0x0c10 5 c2EvSetOps c2EvSet_chk heCb3 hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2EvSetOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc 132 (by decide) (by decide), trivial, trivial,
          c2_sp_stk 132 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c2EvSetOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heEv hld2
  rw [show (0x0c10#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 = 0x0c1c#32 from rfl] at heEv
  rw [show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl, hEv1, hEvMem] at heEv hld2
  let im2 := im1.writeWord ((0x0f78#32 + 132#32).extractLsb' 2 10) (evBit ^^^ 6#32)
  let d0 := daW.getD 0 0#32; let d1 := daW.getD 1 0#32; let d2 := daW.getD 2 0#32
  let d3 := daW.getD 3 0#32; let d4 := daW.getD 4 0#32; let d5 := daW.getD 5 0#32
  let d6 := daW.getD 6 0#32; let d7 := daW.getD 7 0#32
  obtain ⟨heDT1, _, _, _⟩ := c2_sl_then 0x0c1c 6 c2DaCbTop1Ops c2DaCbTop1_chk heEv hld2 rfl rfl rfl
    (inVals := [d7])
    (by dsimp only [c2DaCbTop1Ops, SLBlockPre3, MiniPre3, execMini3]; exact ⟨List.cons_ne_nil _ _,
      trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2DaCbTop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heDT1
  rw [show (0x0c1c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0c2c#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl, BitVec.zero_add] at heDT1
  obtain ⟨heDT2, _, _, _⟩ := c2_sl_then 0x0c2c 5 c2DaCbTop2Ops c2DaCbTop2_chk heDT1 hld2 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2DaCbTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDT2
  simp only [show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = (0x80000000#32 : BitVec 32) from rfl,
    show (0x0c2c#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = 0x0c40#32 from rfl] at heDT2
  rcases hTop : subPreFoldTop d7 cb7 with ⟨b0, base7⟩
  have hb0Eq : (((if d7.ult cb7 then 1#32 else 0#32) <<< 1) - (d7 - cb7).ushiftRight 31 + 1#32) *
      19#32 = b0 := congrArg Prod.fst hTop
  have hbase7Eq : 0x80000000#32 ||| (d7 - cb7) = base7 := congrArg Prod.snd hTop
  rw [hb0Eq, hbase7Eq] at heDT2
  rcases hs0 : subStep3 d0 cb0 b0 with ⟨s0, b1⟩
  rcases hs1 : subStep3 d1 cb1 b1 with ⟨s1, b2⟩
  rcases hs2 : subStep3 d2 cb2 b2 with ⟨s2, b3⟩
  rcases hs3 : subStep3 d3 cb3 b3 with ⟨s3, b4⟩
  rcases hs4 : subStep3 d4 cb4 b4 with ⟨s4, b5⟩
  rcases hs5 : subStep3 d5 cb5 b5 with ⟨s5, b6⟩
  rcases hs6 : subStep3 d6 cb6 b6 with ⟨s6, b7⟩
  obtain ⟨heD0, htD0, hpD0⟩ := c2_dacb_limb_then 0x0c40 64 .x11 (by decide) (by decide)
    c2DaCb0_1 c2DaCb0_2 (daI := d0) heDT2 hld2 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs0)
  dsimp only [setSReg, BioRegs.set] at heD0
  obtain ⟨heD1, htD1, hpD1⟩ := c2_dacb_limb_then 0x0c58 68 .x12 (by decide) (by decide)
    c2DaCb1_1 c2DaCb1_2 (daI := d1) heD0 hld2 htD0 hpD0 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs1)
  dsimp only [setSReg, BioRegs.set] at heD1
  obtain ⟨heD2, htD2, hpD2⟩ := c2_dacb_limb_then 0x0c70 72 .x8 (by decide) (by decide)
    c2DaCb2_1 c2DaCb2_2 (daI := d2) heD1 hld2 htD1 hpD1 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs2)
  dsimp only [setSReg, BioRegs.set] at heD2
  obtain ⟨heD3, htD3, hpD3⟩ := c2_dacb_limb_then 0x0c88 76 .x9 (by decide) (by decide)
    c2DaCb3_1 c2DaCb3_2 (daI := d3) heD2 hld2 htD2 hpD2 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs3)
  dsimp only [setSReg, BioRegs.set] at heD3
  obtain ⟨heD4, htD4, hpD4⟩ := c2_dacb_limb_then 0x0ca0 80 .x3 (by decide) (by decide)
    c2DaCb4_1 c2DaCb4_2 (daI := d4) heD3 hld2 htD3 hpD3 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs4)
  dsimp only [setSReg, BioRegs.set] at heD4
  obtain ⟨heD5, htD5, hpD5⟩ := c2_dacb_limb_then 0x0cb8 84 .x4 (by decide) (by decide)
    c2DaCb5_1 c2DaCb5_2 (daI := d5) heD4 hld2 htD4 hpD4 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs5)
  dsimp only [setSReg, BioRegs.set] at heD5
  obtain ⟨heD6, htD6, hpD6⟩ := c2_dacb_limb_then 0x0cd0 88 .x26 (by decide) (by decide)
    c2DaCb6_1 c2DaCb6_2 (daI := d6) heD5 hld2 htD5 hpD5 rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs6)
  dsimp only [setSReg, BioRegs.set] at heD6
  obtain ⟨heFt, _, _, _⟩ := c2_sl_then 0x0ce8 2 c2DaCbFootOps c2DaCbFoot_chk heD6 hld2 htD6 hpD6 rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2DaCbFootOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heFt
  rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0x0ce8#32 : BitVec 32) + 4#32 + 4#32 = 0x0cf0#32 from rfl] at heFt
  obtain ⟨cCallS, hcCallS, heJSqr⟩ := c2_jal_call 0x0cf0 .x1 (-2096) 4 0x0cf4#32 0x04c0#32
    c2FeSqrJal_chk (by decide) (by decide) heFt hld2 htD6 hpD6 rfl
  obtain ⟨cS, imS, heSqr, hldS, htS, hpS, hpcS, _, hspS, _, hAgS, hModS⟩ :=
    c2_fe_sqr_spec (c := cCallS) (sp := 0x0f78#32) (out := 0x0f78#32 + 32#32)
      hld2 (by rw [hcCallS]; exact htD6) (by rw [hcCallS]; exact hpD6)
      (by rw [hcCallS]) (by rw [hcCallS]; rfl) (by rw [hcCallS]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have heSqAll := heJSqr.trans heSqr
  rw [hcCallS] at hpcS hModS; dsimp only [setSReg, BioRegs.set] at hpcS hModS
  rw [show (0x0cf4#32 : BitVec 32) &&& ~~~1#32 = 0x0cf4#32 from rfl] at hpcS
  obtain ⟨heMA, _, _, _⟩ :=
    c2_sl_then 0x0cf4 3 c2MulMemArgOps c2MulMemArg_chk heSqAll hldS htS hpS hpcS
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c2MulMemArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMA
  rw [hpcS, hspS, BitVec.zero_add,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0x0cf4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x0cfc#32 from rfl] at heMA
  obtain ⟨cCallM, hcCallM, heJM⟩ := c2_jal_call 0x0cfc .x1 (-3316) 4 0x0d00#32 0x0008#32
    c2MulMemJal_chk (by decide) (by decide) heMA hldS htS hpS rfl
  obtain ⟨cM, imM, heMulM, hldM, htM, hpM, hpcM, _, hspM, _, _, hAgM, hModM⟩ :=
    c2_fe_mul_mem_spec (c := cCallM) (sp := 0x0f78#32) (out := 0x0f78#32)
      (aPtr := 0x0f78#32 + 96#32) (bPtr := 0x0f78#32 + 32#32)
      hldS (by rw [hcCallM]; exact htS) (by rw [hcCallM]; exact hpS)
      (by rw [hcCallM]) (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl) (by rw [hcCallM]; rfl)
      (by rw [hcCallM]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have heMAll := heJM.trans heMulM
  rw [hcCallM] at hpcM; dsimp only [setSReg, BioRegs.set] at hpcM
  rw [show (0x0d00#32 : BitVec 32) &&& ~~~1#32 = 0x0d00#32 from rfl] at hpcM
  have hX1S : readWords imS (0x0f78#32 + 96#32) 8 = readWords im (0x0f78#32 + 96#32) 8 := by
    rw [← hX1_1]
    have hX1_2 : readWords im2 (0x0f78#32 + 96#32) 8 = readWords im1 (0x0f78#32 + 96#32) 8 :=
      readWords_write_outside_sp im1 (0x0f78#32 + 96#32) 132 _ (Or.inr (Or.inr (Or.inr rfl)))
        (by decide) (by decide) (Or.inr (by decide))
    rw [← hX1_2, readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgS ((0x0f78#32 + 96#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS ((0x0f78#32 + 96#32 + 28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide))]
    rfl
  have hItM : imM.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = BitVec.ofNat 32 iter := by
    rw [hAgM _ (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS _ (Or.inr (by decide)) (Or.inr (by decide)),
      imem_write_sp_ne im1 132 128 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hIt1, hIterMem]
  have hEvM : imM.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = evBit ^^^ 6#32 := by
    rw [hAgM _ (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS _ (Or.inr (by decide)) (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same im1 _ _
  rcases cM with ⟨cmpc, ⟨cmr1, cmr2, cmr3, cmr4, cmr5, cmr6, cmr7, cmr8, cmr9, cmr10, cmr11,
    cmr12, cmr13, cmr14, cmr15⟩, cmx26, cmx27, cmtr, cmpw⟩
  dsimp only at htM hpM hpcM hspM
  rcases htM with rfl; rcases hpM with rfl; rcases hpcM with rfl; rcases hspM with rfl
  obtain ⟨heDec, hldD, _, _⟩ :=
    c2_sl_then 0x0d00 3 c2LoopDecOps c2LoopDec_chk heMAll hldM rfl rfl rfl
    (inVals := [])
    (by dsimp only [c2LoopDecOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          BioRegs.set, BioRegs.get]
        exact ⟨c2_sp_loc 128 (by decide) (by decide), trivial,
          c2_sp_stk 128 (by decide) (by decide), trivial⟩)
  dsimp only [c2LoopDecOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heDec hldD
  rw [show (0x0d00#32 : BitVec 32) + 2#32 + 4#32 + 2#32 = 0x0d08#32 from rfl] at heDec
  rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    hItM, bv32_sub_one_eq_ofNat hIterPos (by omega)] at heDec hldD
  let imD := imM.writeWord ((0x0f78#32 + 128#32).extractLsb' 2 10) (BitVec.ofNat 32 (iter - 1))
  have hBr :=
    heDec.trans (coreExec_branch_tgt c2Img 2 0x0d08 1 .x13 .x0 (-632) 4 0x0a90#32 0x0d0c#32
    c2LoopBr_chk (by decide) (by decide) hldD rfl rfl rfl)
  simp only [branchTaken, getSReg, BioRegs.get] at hBr
  have hBrPc : (if (BitVec.ofNat 32 (iter - 1) != 0#32) = true then 0x0a90#32 else 0x0d0c#32) =
      if iter = 1 then 0x0d0c#32 else 0x0a90#32 := by
    by_cases h1 : iter = 1
    · subst h1; decide
    · rw [bv32_ofNat_bne_zero (by omega) (by omega)]; simp [h1]
  rw [hBrPc] at hBr
  have hZ3D : readWords imD 0x0f78#32 8 = readWords imM 0x0f78#32 8 :=
    readWords_write_outside_sp imM 0x0f78#32 128 _ (Or.inl rfl) (by decide) (by decide)
      (Or.inr (by decide))
  have hX1D : readWords imD (0x0f78#32 + 96#32) 8 = readWords im (0x0f78#32 + 96#32) 8 := by
    rw [readWords_write_outside_sp imM (0x0f78#32 + 96#32) 128 _ (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (by decide) (Or.inr (by decide)), ← hX1S, readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgM ((0x0f78#32 + 96#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgM ((0x0f78#32 + 96#32 + 28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide))]
  have hEvD : imD.readWord ((0x0f78#32 + 132#32).extractLsb' 2 10) = evBit ^^^ 6#32 := by
    rw [imem_write_sp_ne imM 128 132 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hEvM]
  have hSqrMod : limbs32Val (readWords imS (0x0f78#32 + 32#32) 8) % p25519 =
      ((limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
        (p25519 - limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7] % p25519)) *
       (limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
        (p25519 - limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7] % p25519))) % p25519 := by
    rw [hModS]
    have hPf :=
      feSub_mod_eq (subPreFold8_mod_p25519 d0 d1 d2 d3 d4 d5 d6 d7 cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7)
    simp only [subPreFold8, hTop, hs0, hs1, hs2, hs3, hs4, hs5, hs6] at hPf
    rw [feSub_mod_eq_add_sub] at hPf
    rw [Nat.mul_mod, hPf, ← Nat.mul_mod]
  have hList8 : ∀ (f : Fin 8 → BitVec 32), List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := fun _ => rfl
  let cbW := readWords im1 (0x0f78#32 + 64#32) 8
  have hCbLen : cbW.length = 8 := by dsimp only [cbW]; rw [hCbEq]; rfl
  refine ⟨cbW, _, imD, hCbLen, hModCb, coreExec_castEvs hBr ?_, hldD, rfl, rfl, rfl, rfl,
    hX1D, WordMem.readWord_writeWord_same imM _ _, hEvD, ?_⟩
  · have hApp3 : ∀ {α : Type} {a b c d r : List α}, a ++ (b ++ c) = d →
        a ++ (b ++ (c ++ r)) = d ++ r := fun h => by
      rw [← h]; simp only [List.append_assoc]
    have hCb : ([(0x0bf0#32, .push 3 cb7), (0x0bf2#32, .local), (0x0bf4#32, .push 3 cb0),
        (0x0bf6#32, .local), (0x0bf8#32, .push 3 cb1)] ++
        ([(0x0bfa#32, .local), (0x0bfc#32, .push 3 cb2), (0x0bfe#32, .local), (0x0c00#32,
          .push 3 cb3),
         (0x0c02#32, .local), (0x0c04#32, .push 3 cb4)] ++
        [(0x0c06#32, .local), (0x0c08#32, .push 3 cb5), (0x0c0a#32, .local), (0x0c0c#32,
          .push 3 cb6),
         (0x0c0e#32, .local)]) : List (BitVec 32 × CommEvent)) = c2PushCbEvs cbW := by
      simp only [c2PushCbEvs, cbW, hCbEq, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD, List.cons_append, List.nil_append]
    have hEv : ([(0x0c10#32, .local), (0x0c12#32, .setEv (evBit.extractLsb' 0 24)), (0x0c14#32,
      .local),
        (0x0c18#32, .local), (0x0c1a#32, .local)] ++
        ([(0x0c1c#32, .pop 2 d7), (0x0c1e#32, .local), (0x0c20#32, .local), (0x0c24#32, .local),
         (0x0c26#32, .local), (0x0c28#32, .local)] ++
        [(0x0c2c#32, .local), (0x0c30#32, .local), (0x0c34#32, .local), (0x0c38#32, .local),
         (0x0c3c#32, .local)]) : List (BitVec 32 × CommEvent)) =
        [(0x0c10#32, .local), (0x0c12#32, .setEv (evBit.extractLsb' 0 24)), (0x0c14#32, .local),
         (0x0c18#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .pop 2 (daW.getD 7 0#32))] ++
        c2LocEvs [0x0c1e, 0x0c20, 0x0c24, 0x0c26, 0x0c28, 0x0c2c, 0x0c30, 0x0c34, 0x0c38,
          0x0c3c] := rfl
    have hFt : ([(0x0ce8#32, .local), (0x0cec#32, .local)] ++ [(0x0cf0#32, .local)] :
        List (BitVec 32 × CommEvent)) = c2LocEvs [0x0ce8, 0x0cec, 0x0cf0] := rfl
    have hMa : ([(0x0cf4#32, .local), (0x0cf6#32, .local), (0x0cf8#32, .local)] ++
        [(0x0cfc#32, .local)] : List (BitVec 32 × CommEvent)) =
        c2LocEvs [0x0cf4, 0x0cf6, 0x0cf8, 0x0cfc] := rfl
    have hDc : ([(0x0d00#32, .local), (0x0d02#32, .local), (0x0d06#32, .local)] ++
        [(0x0d08#32, .local)] : List (BitVec 32 × CommEvent)) =
        c2LocEvs [0x0d00, 0x0d02, 0x0d06, 0x0d08] := rfl
    have hCb0 : im1.readWord ((0x0f78#32 + 64#32).extractLsb' 2 10) = cb0 := rfl
    have hCb1 : im1.readWord ((0x0f78#32 + 68#32).extractLsb' 2 10) = cb1 := rfl
    have hCb2 : im1.readWord ((0x0f78#32 + 72#32).extractLsb' 2 10) = cb2 := rfl
    have hCb3 : im1.readWord ((0x0f78#32 + 76#32).extractLsb' 2 10) = cb3 := rfl
    have hCb4 : im1.readWord ((0x0f78#32 + 80#32).extractLsb' 2 10) = cb4 := rfl
    have hCb5 : im1.readWord ((0x0f78#32 + 84#32).extractLsb' 2 10) = cb5 := rfl
    have hCb6 : im1.readWord ((0x0f78#32 + 88#32).extractLsb' 2 10) = cb6 := rfl
    dsimp only [c2LadderRoundEvs]
    simp only [List.append_assoc]
    rw [hCb0, hCb1, hCb2, hCb3, hCb4, hCb5, hCb6, hApp3 hCb, hApp3 hEv,
      append_head_eq hFt, append_head_eq hMa, hDc]
    dsimp only [d0, d1, d2, d3, d4, d5, d6]
    simp only [List.append_assoc]
  · have hDa : (List.ofFn fun i : Fin 8 => daW.getD i.1 0#32) = [d0, d1, d2, d3, d4, d5, d6, d7] :=
      rfl
    dsimp only [cbW]
    rw [hZ3D, hModM, hX1S, hDa, hCbEq]
    calc limbs32Val (readWords im (0x0f78#32 + 96#32) 8) *
            limbs32Val (readWords imS (0x0f78#32 + 32#32) 8) % p25519
        = (limbs32Val (readWords im (0x0f78#32 + 96#32) 8) % p25519 *
            (limbs32Val (readWords imS (0x0f78#32 + 32#32) 8) % p25519)) % p25519 :=
              Nat.mul_mod _ _ _
      _ = (limbs32Val (readWords im (0x0f78#32 + 96#32) 8) % p25519 *
            (((limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
              (p25519 - limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7] % p25519)) *
             (limbs32Val [d0, d1, d2, d3, d4, d5, d6, d7] +
              (p25519 - limbs32Val [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7] % p25519))) %
              p25519 % p25519)) % p25519 := by rw [hSqrMod, Nat.mod_mod]
      _ = _ := (Nat.mul_mod _ _ _).symm


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
