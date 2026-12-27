module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldMulInst
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Subroutines
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0SgN
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.LadderMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-! # Core 0 Full Main-Loop Driver (`x25519_3core_c0`)

Verifies Core 0 (`x25519_3core_c0`) instruction-by-instruction from `_start` (`0x0000`) through:
- Stage A (`0x0000` → `0x0b72`): pop `k` (F0) and `u` (F1), `evSet 1`.
- Stage B (`0x0b72` → `0x0eec`, parameterized by `clk0`): read `clk0`, clamp `k` & clear bit 255 of
`u`,
  broadcast `x1` to F1/F2, 255 Montgomery ladder rounds (with 7 word-reloads), final swap,
  20-round SafeGCD (`f/g` update with shrinking limb count `n ∈ {8..2}`), final `out = x2 * z_inv`,
  send `out` to F2, pop `0` ack from F0.
- Stage C (`0x0eec` → `0x0ef8`, parameterized by `clk1`): read `clk1`, push `((clk1 - clk0) << 2)
>>> 2`
  to F3, and halt at `0x0ef8`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Common Private Helpers -/

private theorem c0_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c0Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c0Img 0 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 0 ops c im inVals
    CoreExec c0Img 0 evs c im c' im' ∧ c0Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c0Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c0Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c0Img 0 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h; exact h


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
      c0Img.Loaded res.2.1 ∧ res.1.trapped = false ∧ res.1.pendingWb = none := by
  obtain ⟨he1, hld1, ht1, hp1⟩ :=
    c0_coreExec_of_sl_eq pc n ops hdec (c := c1) (im := im1) (inVals := inVals)
      hload hnt hnp hpc hpre
  exact ⟨he0.trans he1, hld1, ht1, hp1⟩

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

/-! ## 2. Public Event Traces for Core 0 -/

@[expose] public section

def clampScalarWords : List (BitVec 32) → List (BitVec 32)
  | [w0, w1, w2, w3, w4, w5, w6, w7] =>
    [w0 &&& 0xfffffff8#32, w1, w2, w3, w4, w5, w6, (w7 &&& 0x7fffffff#32) ||| 0x40000000#32]
  | ws => ws

def clearTopBitWords : List (BitVec 32) → List (BitVec 32)
  | [w0, w1, w2, w3, w4, w5, w6, w7] =>
    [w0, w1, w2, w3, w4, w5, w6, w7 &&& 0x7fffffff#32]
  | ws => ws

def c0PopKuLoopEvs : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent)
  | k :: ks, u :: us =>
    [(0x0b60#32, .pop 0 k), (0x0b62#32, .local), (0x0b64#32, .pop 1 u),
     (0x0b66#32, .local), (0x0b68#32, .local), (0x0b6a#32, .local), (0x0b6c#32, .local)] ++
    c0PopKuLoopEvs ks us
  | _, _ => []

/-- Core 0 Stage A (`0x0000` → `0x0b72`, stopping right before `clkRd` at `0x0b72`). -/
def c0StageAEvs (k u : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0000, 0x0004, 0x0b58, 0x0b5c, 0x0b5e] ++ c0PopKuLoopEvs k u ++
  [(0x0b6e#32, .local), (0x0b70#32, .setEv 1#24)]

def c0BcastX1LoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0b96#32, .local), (0x0b98#32, .push 1 w), (0x0b9a#32, .push 2 w),
     (0x0b9c#32, .local), (0x0b9e#32, .local), (0x0ba0#32, .local)] ++ c0BcastX1LoopEvs ws

/-- Core 0 Stage B initialization (`0x0b72` → `0x0bc8`, reading `clk0`). -/
def c0StageBInitEvs (clk0 : BitVec 30) (x1 : List (BitVec 32)) : List (BitVec 32 × CommEvent) :=
  [(0x0b72#32, .readClk clk0)] ++
  c0LocEvs [0x0b74, 0x0b76, 0x0b78, 0x0b7a, 0x0b7c, 0x0b7e, 0x0b80, 0x0b82, 0x0b86, 0x0b88,
    0x0b8a, 0x0b8c, 0x0b8e, 0x0b90, 0x0b92, 0x0b94] ++
  c0BcastX1LoopEvs x1 ++ c0LocEvs [0x0ba2, 0x0ba4] ++
  (List.replicate 8 (c0LocEvs [0x0ba6, 0x0baa, 0x0bac, 0x0bae])).flatten ++
  c0LocEvs [0x0bb0, 0x0bb2, 0x0bb4, 0x0bb6, 0x0bb8, 0x0bba, 0x0bbc, 0x0bbe, 0x0bc0, 0x0bc2,
    0x0bc4, 0x0bc6]

def c0P0LoopEvs : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent)
  | x2 :: x2s, x3 :: x3s =>
    [(0x0bf2#32, .local), (0x0bf4#32, .push 1 x2), (0x0bf6#32, .pop 0 x3)] ++
    c0LocEvs [0x0bf8, 0x0bfa, 0x0bfc, 0x0bfe, 0x0c00, 0x0c02, 0x0c04] ++ c0P0LoopEvs x2s x3s
  | _, _ => []

def c0BaLimbEvs (pc0 : Nat) (z2i aI : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2), .pop 0 z2i)] ++
  c0LocEvs [pc0 + 4, pc0 + 8, pc0 + 12, pc0 + 16, pc0 + 20, pc0 + 22, pc0 + 24, pc0 + 28,
    pc0 + 32, pc0 + 34, pc0 + 36] ++
  [(BitVec.ofNat 32 (pc0 + 40), .push 1 aI), (BitVec.ofNat 32 (pc0 + 42), .local)]

def c0PushBEvs (bW : List (BitVec 32)) (a7 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x0d78#32, .local), (0x0d7c#32, .local), (0x0d7e#32, .local),
   (0x0d80#32, .local), (0x0d82#32, .push 2 (bW.getD 0 0#32)),
   (0x0d84#32, .local), (0x0d86#32, .push 2 (bW.getD 1 0#32)),
   (0x0d88#32, .local), (0x0d8a#32, .push 2 (bW.getD 2 0#32)),
   (0x0d8c#32, .local), (0x0d8e#32, .push 2 (bW.getD 3 0#32)),
   (0x0d90#32, .local), (0x0d92#32, .push 2 (bW.getD 4 0#32)),
   (0x0d94#32, .local), (0x0d96#32, .push 2 (bW.getD 5 0#32)),
   (0x0d98#32, .local), (0x0d9a#32, .push 2 (bW.getD 6 0#32)),
   (0x0d9c#32, .push 2 (bW.getD 7 0#32)), (0x0d9e#32, .push 1 a7)]

/-- Core 0 ladder round tail: `kind = 0` (inner != 0), `1` (reload word), `2` (done -> 0x0df8). -/
def c0LadderTailEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => c0LocEvs [0x0dd6, 0x0dd8, 0x0dda, 0x0ddc]
  | 1 => c0LocEvs [0x0dd6, 0x0dd8, 0x0dda, 0x0ddc, 0x0de0, 0x0de2, 0x0de4, 0x0de6, 0x0de8,
    0x0dec, 0x0dee, 0x0df0, 0x0df4, 0x0df6]
  | _ => c0LocEvs [0x0dd6, 0x0dd8, 0x0dda, 0x0ddc, 0x0de0, 0x0de2, 0x0de4, 0x0de6, 0x0de8]

def c0LadderRoundEvs (mask evBit waitObs : BitVec 32)
    (x2 x3 z2New aW bW eW t2W : List (BitVec 32)) (tailKind : Nat) :
    List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0bc8, 0x0bca, 0x0bcc, 0x0bd0, 0x0bd2, 0x0bd4, 0x0bd6, 0x0bd8] ++
  [(0x0bdc#32, .push 1 mask), (0x0bde#32, .pop 0 (x3.getD 0 0#32)), (0x0be0#32, .push 2 mask),
   (0x0be2#32, .local), (0x0be4#32, .push 1 (x2.getD 0 0#32))] ++
  c0LocEvs [0x0be6, 0x0be8, 0x0bea, 0x0bec, 0x0bee, 0x0bf0] ++
  c0P0LoopEvs (x2.drop 1) (x3.drop 1) ++
  [(0x0c08#32, .local), (0x0c0a#32, .pop 0 (z2New.getD 7 0#32))] ++
  c0LocEvs [0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20, 0x0c22, 0x0c24,
    0x0c28, 0x0c2c, 0x0c2e, 0x0c30, 0x0c34, 0x0c36, 0x0c38, 0x0c3c, 0x0c40] ++
  c0BaLimbEvs 0x0c44 (z2New.getD 0 0#32) (aW.getD 0 0#32) ++
  c0BaLimbEvs 0x0c70 (z2New.getD 1 0#32) (aW.getD 1 0#32) ++
  c0BaLimbEvs 0x0c9c (z2New.getD 2 0#32) (aW.getD 2 0#32) ++
  c0BaLimbEvs 0x0cc8 (z2New.getD 3 0#32) (aW.getD 3 0#32) ++
  c0BaLimbEvs 0x0cf4 (z2New.getD 4 0#32) (aW.getD 4 0#32) ++
  c0BaLimbEvs 0x0d20 (z2New.getD 5 0#32) (aW.getD 5 0#32) ++
  c0BaLimbEvs 0x0d4c (z2New.getD 6 0#32) (aW.getD 6 0#32) ++
  c0PushBEvs bW (aW.getD 7 0#32) ++
  c0LocEvs [0x0da0, 0x0da2, 0x0da4, 0x0da6, 0x0da8, 0x0daa, 0x0dac, 0x0dae] ++
  feSqrRegEvs 0x05b0 0x0494 ++
  c0LocEvs [0x0db0, 0x0db2, 0x0db4] ++ c0FeSqrEvs ++
  [(0x0db8#32, .local), (0x0dba#32, .local), (0x0dbc#32, .waitEv evBit waitObs),
   (0x0dbe#32, .clrEv (evBit.extractLsb' 0 24)), (0x0dc0#32, .local), (0x0dc4#32, .local),
   (0x0dc6#32, .local), (0x0dc8#32, .local)] ++
  c0FeET2Evs (eW.getD 0 0#32) (eW.getD 1 0#32) (eW.getD 2 0#32) (eW.getD 3 0#32)
    (eW.getD 4 0#32) (eW.getD 5 0#32) (eW.getD 6 0#32) (eW.getD 7 0#32)
    (t2W.getD 0 0#32) (t2W.getD 1 0#32) (t2W.getD 2 0#32) (t2W.getD 3 0#32)
    (t2W.getD 4 0#32) (t2W.getD 5 0#32) (t2W.getD 6 0#32) (t2W.getD 7 0#32) ++
  c0LocEvs [0x0dcc, 0x0dce, 0x0dd0, 0x0dd2] ++ c0FeMulEvs ++
  c0LadderTailEvs tailKind

def c0FswLoopEvs : List (BitVec 32) → List (BitVec 32) → List (BitVec 32 × CommEvent)
  | x2 :: x2s, x3 :: x3s =>
    [(0x0e14#32, .local), (0x0e16#32, .push 1 x2), (0x0e18#32, .pop 0 x3)] ++
    c0LocEvs [0x0e1a, 0x0e1c, 0x0e1e, 0x0e20, 0x0e22, 0x0e24, 0x0e26] ++ c0FswLoopEvs x2s x3s
  | _, _ => []

def c0FinalSwapSgInitEvs (finalMask : BitVec 32) (x2 x3 gW : List (BitVec 32)) :
    List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0df8, 0x0dfa] ++
  [(0x0dfe#32, .push 1 finalMask), (0x0e00#32, .pop 0 (x3.getD 0 0#32)),
   (0x0e02#32, .push 2 finalMask), (0x0e04#32, .local), (0x0e06#32, .push 1 (x2.getD 0 0#32))] ++
  c0LocEvs [0x0e08, 0x0e0a, 0x0e0c, 0x0e0e, 0x0e10, 0x0e12] ++
  c0FswLoopEvs (x2.drop 1) (x3.drop 1) ++ c0LocEvs [0x0e2a, 0x0e2c, 0x0e2e, 0x0e30] ++
    c0PopF0Evs gW ++
  c0LocEvs [0x0e32, 0x0e34, 0x0e36, 0x0e38, 0x0e3a, 0x0e3c] ++
  (List.replicate 6 (c0LocEvs [0x0e3e, 0x0e40, 0x0e42, 0x0e44])).flatten ++
  c0LocEvs [0x0e46, 0x0e48, 0x0e4a, 0x0e4c, 0x0e4e]

def c0SgRoundFullEvs (rem : Nat) (u v q r f0' g0' : BitVec 32) : List (BitVec 32 × CommEvent) :=
  let n := min (rem / 2 + 2) 8
  let nClampEvs := if rem / 2 + 2 < 8 then c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e8a]
    else c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a]
  [(0x0e50#32, .pop 0 u), (0x0e52#32, .pop 0 v)] ++ c0LocEvs [0x0e54, 0x0e56, 0x0e58, 0x0e5a] ++
  [(0x0e5e#32, .pop 0 q), (0x0e60#32, .pop 0 r)] ++
  c0LocEvs [0x0e62, 0x0e64, 0x0e66, 0x0e68, 0x0e6a, 0x0e6c, 0x0e6e] ++ c0SgLimb0Evs ++
  [(0x0e70#32, .push 1 f0')] ++ c0LocEvs [0x0e72, 0x0e74, 0x0e76] ++ c0SgLimb0Evs ++
  [(0x0e78#32, .push 1 g0')] ++ nClampEvs ++
  c0LocEvs [0x0e8c, 0x0e8e, 0x0e90, 0x0e92, 0x0e94, 0x0e96] ++ c0SgUpdateFgNEvs n ++
  c0LocEvs [0x0e98, 0x0e9a, 0x0e9c, 0x0e9e, 0x0ea0, 0x0ea2, 0x0ea4] ++ c0SgUpdateFgNEvs n ++
  c0LocEvs [0x0ea6, 0x0ea8, 0x0eaa, 0x0eac] ++
  (List.replicate (n + 1) (c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4, 0x0eb6, 0x0eb8])).flatten ++
  [(0x0ebc#32, .local)]

def c0SgRoundLastEvs (u v fSign : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x0e50#32, .pop 0 u), (0x0e52#32, .pop 0 v)] ++
  c0LocEvs [0x0e54, 0x0e56, 0x0e58, 0x0e5a, 0x0ebe, 0x0ec0, 0x0ec2, 0x0ec4, 0x0ec6] ++
  c0SgUpdateFgNEvs 2 ++ [(0x0ec8#32, .push 2 fSign), (0x0eca#32, .local)]

def c0OutLoopEvs : List (BitVec 32) → List (BitVec 32 × CommEvent)
  | [] => []
  | w :: ws =>
    [(0x0ee0#32, .local), (0x0ee2#32, .push 2 w), (0x0ee4#32, .local),
     (0x0ee6#32, .local), (0x0ee8#32, .local)] ++ c0OutLoopEvs ws

/-- Core 0 Stage B finish (`0x0ecc` → `0x0eec`, stopping right before `clkRd` at `0x0eec`). -/
def c0StageBFinishEvs (zInv outW : List (BitVec 32)) (ack : BitVec 32) :
    List (BitVec 32 × CommEvent) :=
  c0LocEvs [0x0ecc, 0x0ece, 0x0ed0] ++ c0PopF0Evs zInv ++
  c0LocEvs [0x0ed2, 0x0ed4, 0x0ed6, 0x0ed8] ++ c0FeMulEvs ++
  c0LocEvs [0x0edc, 0x0ede] ++ c0OutLoopEvs outW ++ [(0x0eea#32, .pop 0 ack)]

/-- Core 0 Stage C (`0x0eec` → `0x0ef8`, reading `clk1`, pushing cycle count to F3, halting). -/
def c0StageCEvs (clk0 clk1 : BitVec 30) : List (BitVec 32 × CommEvent) :=
  [(0x0eec#32, .readClk clk1), (0x0eee#32, .local), (0x0ef0#32, .local),
   (0x0ef2#32, .local), (0x0ef4#32, .local),
   (0x0ef6#32, .push 3 ((((0#2 ++ clk1) - (0#2 ++ clk0)) <<< 2).ushiftRight 2)), (0x0ef8#32, .halt)]

end

/-! ## 3. Core 0 Stage A (`0x0000` → `0x0b72`) & Stage B Init (`0x0b72` → `0x0bc8`) -/

private noncomputable def c0StartOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c0ProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b58, .imm .addi .x2 .x2 (-148), 4), (0x0b5c, .imm .addi .x10 .x2 64, 2),
   (0x0b5e, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0PopKuBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b60, .fifoPop .x14 0, 2), (0x0b62, .sw .x14 .x10 32, 2),
   (0x0b64, .fifoPop .x14 1, 2), (0x0b66, .sw .x14 .x10 0, 2),
   (0x0b68, .imm .addi .x10 .x10 4, 2), (0x0b6a, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0Ev0Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b6e, .imm .addi .x10 .x0 1, 2), (0x0b70, .evSet .x10, 2)]

private noncomputable def c0Clk0Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b72, .clkRd .x10, 2), (0x0b74, .sw .x10 .x2 140, 2),
   (0x0b76, .lw .x10 .x2 96, 2), (0x0b78, .imm .andi .x10 .x10 (-8), 2),
   (0x0b7a, .sw .x10 .x2 96, 2)]

private noncomputable def c0ClampK7Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b7c, .lw .x10 .x2 124, 2), (0x0b7e, .imm .slli .x10 .x10 1, 2),
   (0x0b80, .imm .srli .x10 .x10 1, 2), (0x0b82, .imm .lui .x11 .x0 262144, 4),
   (0x0b86, .bin .or .x10 .x10 .x11, 2), (0x0b88, .sw .x10 .x2 124, 2)]

private noncomputable def c0ClearU7Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b8a, .lw .x10 .x2 92, 2), (0x0b8c, .imm .slli .x10 .x10 1, 2),
   (0x0b8e, .imm .srli .x10 .x10 1, 2), (0x0b90, .sw .x10 .x2 92, 2),
   (0x0b92, .imm .addi .x10 .x2 64, 2), (0x0b94, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0BcastBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b96, .lw .x14 .x10 0, 2), (0x0b98, .fifoPush 1 .x14, 2),
   (0x0b9a, .fifoPush 2 .x14, 2), (0x0b9c, .imm .addi .x10 .x10 4, 2),
   (0x0b9e, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0InitX2HeadOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ba2, .bin .add .x10 .x0 .x2, 2), (0x0ba4, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0InitX2BodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0ba6, .sw .x0 .x10 0, 4), (0x0baa, .imm .addi .x10 .x10 4, 2),
   (0x0bac, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0InitLoop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bb0, .imm .addi .x10 .x0 1, 2), (0x0bb2, .sw .x10 .x2 0, 2),
   (0x0bb4, .lw .x13 .x2 124, 2), (0x0bb6, .imm .slli .x13 .x13 1, 2),
   (0x0bb8, .sw .x13 .x2 124, 2), (0x0bba, .imm .addi .x13 .x2 124, 2)]

private noncomputable def c0InitLoop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bbc, .sw .x13 .x2 136, 2), (0x0bbe, .imm .addi .x13 .x0 31, 2),
   (0x0bc0, .sw .x13 .x2 128, 2), (0x0bc2, .sw .x0 .x2 132, 2),
   (0x0bc4, .imm .addi .x13 .x0 2, 2), (0x0bc6, .sw .x13 .x2 144, 2)]

private theorem c0Start_chk : c0Img.decodeSLBlock 0x0000 1 = some c0StartOps := rfl
private theorem c0StartJal_chk : c0Img.checkJalAt 0x0004 .x0 2900 4 = true := rfl
private theorem c0Pro_chk : c0Img.decodeSLBlock 0x0b58 3 = some c0ProOps := rfl
private theorem c0PopKuBody_chk : c0Img.decodeSLBlock 0x0b60 6 = some c0PopKuBodyOps := rfl
private theorem c0PopKuBr_chk : c0Img.checkBranchAt 0x0b6c 1 .x12 .x0 (-12) 2 = true := rfl
private theorem c0Ev0_chk : c0Img.decodeSLBlock 0x0b6e 2 = some c0Ev0Ops := rfl
private theorem c0Clk0_chk : c0Img.decodeSLBlock 0x0b72 5 = some c0Clk0Ops := rfl
private theorem c0ClampK7_chk : c0Img.decodeSLBlock 0x0b7c 6 = some c0ClampK7Ops := rfl
private theorem c0ClearU7_chk : c0Img.decodeSLBlock 0x0b8a 6 = some c0ClearU7Ops := rfl
private theorem c0BcastBody_chk : c0Img.decodeSLBlock 0x0b96 5 = some c0BcastBodyOps := rfl
private theorem c0BcastBr_chk : c0Img.checkBranchAt 0x0ba0 1 .x12 .x0 (-10) 2 = true := rfl
private theorem c0InitX2Head_chk : c0Img.decodeSLBlock 0x0ba2 2 = some c0InitX2HeadOps := rfl
private theorem c0InitX2Body_chk : c0Img.decodeSLBlock 0x0ba6 3 = some c0InitX2BodyOps := rfl
private theorem c0InitX2Br_chk : c0Img.checkBranchAt 0x0bae 1 .x12 .x0 (-8) 2 = true := rfl
private theorem c0InitLoop1_chk : c0Img.decodeSLBlock 0x0bb0 6 = some c0InitLoop1Ops := rfl
private theorem c0InitLoop2_chk : c0Img.decodeSLBlock 0x0bbc 6 = some c0InitLoop2Ops := rfl

private theorem c0_pop_ku_loop_exec {ra sp x3 x4 x5 x6 x7 x8 x9 x11 x13 x15 x26 x27 : BitVec 32} :
    ∀ (ks us : List (BitVec 32)), ks ≠ [] → ks.length = us.length → ks.length ≤ 8 →
      ∀ (im : Imem) (ptr x14 : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ ptr.toNat → ptr.toNat + 32 + 4 * ks.length ≤ 0x1000 →
        ptr.toNat % 4 = 0 →
        ∃ im' x14',
          CoreExec c0Img 0 (c0PopKuLoopEvs ks us)
            ⟨0x0b60#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, BitVec.ofNat 32 ks.length,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0b6e#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * ks.length),
              x11, 0#32, x13, x14', x15⟩, x26, x27, false, none⟩ im' ∧
          c0Img.Loaded im' ∧
          readWords im' (ptr + 32#32) ks.length = ks ∧
          readWords im' ptr ks.length = us ∧
          (∀ idx : BitVec 10,
            (idx.toNat < ptr.toNat / 4 ∨ ptr.toNat / 4 + ks.length ≤ idx.toNat) →
            (idx.toNat < (ptr.toNat + 32) / 4 ∨ (ptr.toNat + 32) / 4 + ks.length ≤ idx.toNat) →
            im'.readWord idx = im.readWord idx) := by
  intro ks
  induction ks with
  | nil => intro _ h; exact absurd rfl h
  | cons k krest ih =>
    intro us _ hEqLen hLen im ptr x14 hload hLo hHi hAl
    cases us with
    | nil => simp at hEqLen
    | cons u urest =>
      simp only [List.length_cons, Nat.succ.injEq] at hEqLen hLen hHi ⊢
      have h32 : (ptr + 32#32).toNat = ptr.toNat + 32 := addr_add_toNat (by omega)
      have hStk32 : c0Img.isStackAddr (ptr + (32 : Int64).toBitVec.setWidth 32) := by
        simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl]
        exact ⟨by dsimp only [c0Img]; omega, by omega, by omega⟩
      have hStk0 : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨by dsimp only [c0Img]; omega, by omega, hAl⟩
      obtain ⟨heB, hld1, _, _⟩ := c0_coreExec_of_sl_eq 0x0b60 6 c0PopKuBodyOps c0PopKuBody_chk
        (c := ⟨0x0b60#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11,
          BitVec.ofNat 32 (krest.length + 1), x13, x14, x15⟩, x26, x27, false, none⟩)
        (im := im) (inVals := [k, u]) hload rfl rfl rfl
        (by dsimp only [c0PopKuBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
              BioRegs.set, BioRegs.get, List.tail]
            exact ⟨List.cons_ne_nil _ _, hStk32, List.cons_ne_nil _ _, hStk0, trivial, trivial,
              trivial⟩)
      dsimp only [c0PopKuBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
        BioRegs.set, BioRegs.get, List.headD, List.tail] at heB hld1
      rw [show (0x0b60#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        0x0b6c#32 from rfl]
        at heB
      simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
        BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos krest.length) (by omega),
        Nat.succ_sub_one] at heB hld1
      let im1 := (im.writeWord ((ptr +
        32#32).extractLsb' 2 10) k).writeWord (ptr.extractLsb' 2 10) u
      have hNe32 : ptr.extractLsb' 2 10 ≠ (ptr + 32#32).extractLsb' 2 10 := by
        intro heq; have h := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), h32] at h; omega
      have hBr := c0_branch_then 0x0b6c 1 .x12 .x0 (-12) 2 0x0b60#32 0x0b6e#32
        c0PopKuBr_chk (by decide) (by decide) heB hld1 rfl rfl rfl
      simp only [branchTaken, getSReg, BioRegs.get] at hBr
      cases krest with
      | nil =>
        cases urest with
        | cons _ _ => simp at hEqLen
        | nil =>
          simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
          refine ⟨im1, u, coreExec_castEvs hBr rfl, hld1, ?_, ?_, ?_⟩
          · rw [readWords]; dsimp only [im1]
            rw [WordMem.readWord_writeWord_ne _ hNe32, WordMem.readWord_writeWord_same]; rfl
          · rw [readWords]; dsimp only [im1]; rw [WordMem.readWord_writeWord_same]; rfl
          · intro idx h1 h2; dsimp only [im1]
            have hne1 : ptr.extractLsb' 2 10 ≠ idx := by
              intro h; have := congrArg BitVec.toNat h
              rw [addr_wordIdx_toNat (by omega)] at this; omega
            have hne2 : (ptr + 32#32).extractLsb' 2 10 ≠ idx := by
              intro h; have := congrArg BitVec.toNat h
              rw [addr_wordIdx_toNat (by omega), h32] at this; omega
            rw [WordMem.readWord_writeWord_ne _ hne1, WordMem.readWord_writeWord_ne _ hne2]
      | cons k2 krest2 =>
        have hne : (k2 :: krest2) ≠ [] := List.cons_ne_nil _ _
        simp only [List.length_cons] at hLen hHi hBr ⊢
        simp only [bv32_ofNat_bne_zero (n := krest2.length + 1) (by omega) (by omega),
          ↓reduceIte] at hBr
        have hp4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
        obtain ⟨im', x14', heR, hld', hRwK, hRwU, hAg⟩ := ih urest hne hEqLen
          (by simp only [List.length_cons]; omega) im1 (ptr + 4#32) u hld1 (by omega)
          (by simp only [List.length_cons]; omega) (by omega)
        simp only [List.length_cons] at hRwK hRwU
        have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (k2 :: krest2).length) =
            ptr + BitVec.ofNat 32 (4 * ((k2 :: krest2).length + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
        rw [hpEnd] at heR
        have h32Comm : ptr + 32#32 + 4#32 = ptr + 4#32 + 32#32 := by grind
        refine ⟨im', x14', coreExec_castEvs (hBr.trans heR) ?_, hld', ?_, ?_, ?_⟩
        · cases urest with
          | nil => simp at hEqLen
          | cons u2 urest2 =>
            simp only [c0PopKuLoopEvs, List.cons_append, List.nil_append]
        · rw [readWords, h32Comm, hRwK]; congr 1
          rw [hAg _ (Or.inr (by
              rw [addr_wordIdx_toNat (by omega), h32, hp4]
              simp only [List.length_cons]
              omega))
            (Or.inl (by rw [addr_wordIdx_toNat (by omega), h32, hp4]; omega))]
          dsimp only [im1]
          rw [WordMem.readWord_writeWord_ne _ hNe32, WordMem.readWord_writeWord_same]
        · rw [readWords, hRwU]; congr 1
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
          have hne2 : (ptr + 32#32).extractLsb' 2 10 ≠ idx := by
            intro h; have := congrArg BitVec.toNat h
            rw [addr_wordIdx_toNat (by omega), h32] at this; omega
          rw [WordMem.readWord_writeWord_ne _ hne1, WordMem.readWord_writeWord_ne _ hne2]

public theorem c0_stageA_exec {c : BioCoreState} {im : Imem} {kW uW : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0#32) (hkLen : kW.length = 8) (huLen : uW.length = 8) :
    ∃ c' im',
      CoreExec c0Img 0 (c0StageAEvs kW uW) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0b72#32 ∧ c'.regs.X2 = 0x0f6c#32 ∧
      readWords im' (0x0f6c#32 + 96#32) 8 = kW ∧
      readWords im' (0x0f6c#32 + 64#32) 8 = uW := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl
  obtain ⟨he0, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0000 1 c0StartOps c0Start_chk
    (c := ⟨0#32, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0StartOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he0
  simp only [show (0#32 : BitVec 32) + 4#32 = 4#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 <<< 12 = (0x1000#32 : BitVec 32) from rfl] at he0
  obtain ⟨_, hcJ, heJ⟩ := c0_jal_call 0x0004 .x0 2900 4 8#32 0x0b58#32
    c0StartJal_chk (by decide) (by decide) he0 hload rfl rfl rfl
  rw [hcJ] at heJ; dsimp only [setSReg, BioRegs.set] at heJ
  obtain ⟨heP, _, _, _⟩ := c0_sl_then 0x0b58 3 c0ProOps c0Pro_chk heJ hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0ProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x1000#32 : BitVec 32) + (-148 : Int64).toBitVec.setWidth 32 =
    0x0f6c#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, BitVec.zero_add,
    show (0x0b58#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0b60#32 from rfl] at heP
  have hkNe : kW ≠ [] := by intro h; rw [h] at hkLen; simp at hkLen
  obtain ⟨im1, _, heL, hld1, hRwK, hRwU, _⟩ := c0_pop_ku_loop_exec kW uW hkNe (by omega)
    (by omega) im (0x0f6c#32 + 64#32) x14 hload (by decide) (by rw [hkLen]; decide) (by decide)
  rw [hkLen] at heL hRwK hRwU
  rw [show (0x0f6c#32 + 64#32 + 32#32 : BitVec 32) = 0x0f6c#32 + 96#32 from rfl] at hRwK
  obtain ⟨heEv, _, _, _⟩ := c0_sl_then 0x0b6e 2 c0Ev0Ops c0Ev0_chk (heP.trans heL) hld1 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0Ev0Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heEv
  rw [BitVec.zero_add, show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (0x0b6e#32 : BitVec 32) + 2#32 + 2#32 = 0x0b72#32 from rfl] at heEv
  refine ⟨_, im1, coreExec_castEvs heEv ?_, hld1, rfl, rfl, rfl, rfl, hRwK, hRwU⟩
  simp only [c0StageAEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]; rfl

private theorem c0_bcast_loop_exec {im : Imem} {ra sp x3 x4 x5 x6 x7 x8 x9 x11 x13 x15 x26 x27 :
    BitVec 32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (ptr x14 : BitVec 32),
        c0Img.Loaded im → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ x14',
          CoreExec c0Img 0 (c0BcastX1LoopEvs (readWords im ptr k))
            ⟨0x0b96#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, BitVec.ofNat 32 k,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0ba2#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * k),
              x11, 0#32, x13, x14', x15⟩, x26, x27, false, none⟩ im := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe ptr x14 hload hHi hAl
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    obtain ⟨heB, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0b96 5 c0BcastBodyOps c0BcastBody_chk
      (c := ⟨0x0b96#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11,
        BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [])
      hload rfl rfl rfl
      (by dsimp only [c0BcastBodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [c0BcastBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one,
      show (0x0b96#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0ba0#32 from rfl] at heB
    have hBr := c0_branch_then 0x0ba0 1 .x12 .x0 (-10) 2 0x0b96#32 0x0ba2#32
      c0BcastBr_chk (by decide) (by decide) heB hload rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨im.readWord (ptr.extractLsb' 2 10), coreExec_castEvs hBr ?_⟩
      simp only [readWords, c0BcastX1LoopEvs, List.cons_append, List.nil_append]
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
      simp only [readWords, c0BcastX1LoopEvs, List.cons_append, List.nil_append]

private theorem c0_zero_x2_loop_exec {ra sp x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x26 x27 : BitVec
    32} :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
      ∀ (im : Imem) (ptr : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ ptr.toNat → ptr.toNat + 4 * k ≤ 0x1000 → ptr.toNat % 4 = 0 →
        ∃ im',
          CoreExec c0Img 0
            ((List.replicate k (c0LocEvs [0x0ba6, 0x0baa, 0x0bac, 0x0bae])).flatten)
            ⟨0x0ba6#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, BitVec.ofNat 32 k,
              x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0bb0#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr + BitVec.ofNat 32 (4 * k),
              x11, 0#32, x13, x14, x15⟩, x26, x27, false, none⟩ im' ∧
          c0Img.Loaded im' ∧ readWords im' ptr k = List.replicate k 0#32 ∧
          imemAgreeOutside im im' (ptr.toNat / 4) (ptr.toNat / 4 + k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe im ptr hload hLo hHi hAl
    have hStk : c0Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp only [c0Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c0_coreExec_of_sl_eq 0x0ba6 3 c0InitX2BodyOps c0InitX2Body_chk
      (c := ⟨0x0ba6#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11,
        BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [])
      hload rfl rfl rfl
      (by dsimp only [c0InitX2BodyOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hStk, trivial, trivial, trivial⟩)
    dsimp only [c0InitX2BodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    rw [show (0x0ba6#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0x0bae#32 from rfl] at heB
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) (by omega), Nat.succ_sub_one] at heB hld1
    let im1 := im.writeWord (ptr.extractLsb' 2 10) 0#32
    have hBr := c0_branch_then 0x0bae 1 .x12 .x0 (-8) 2 0x0ba6#32 0x0bb0#32
      c0InitX2Br_chk (by decide) (by decide) heB hld1 rfl rfl rfl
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

public theorem c0_stageB_init_exec {im : Imem} {c : BioCoreState} {clk0 : BitVec 30}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0b72#32) (hsp : c.regs.X2 = 0x0f6c#32) :
    let kW := readWords im (0x0f6c#32 + 96#32) 8
    let uW := readWords im (0x0f6c#32 + 64#32) 8
    let kC := clampScalarWords kW
    let x1W := clearTopBitWords uW
    ∃ c' im',
      CoreExec c0Img 0 (c0StageBInitEvs clk0 x1W) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0bc8#32 ∧ c'.regs.X2 = 0x0f6c#32 ∧
      readWords im' 0x0f6c#32 8 = [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] ∧
      (∀ i : Fin 7, im'.readWord ((0x0f6c#32 + BitVec.ofNat 32 (96 + 4 * i.1)).extractLsb' 2 10) =
        kC.getD i.1 0#32) ∧
      im'.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) = kC.getD 7 0#32 <<< 1 ∧
      im'.readWord ((0x0f6c#32 + 128#32).extractLsb' 2 10) = 31#32 ∧
      im'.readWord ((0x0f6c#32 + 132#32).extractLsb' 2 10) = 0#32 ∧
      im'.readWord ((0x0f6c#32 + 136#32).extractLsb' 2 10) = 0x0f6c#32 + 124#32 ∧
      im'.readWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) = 0#2 ++ clk0 ∧
      im'.readWord ((0x0f6c#32 + 144#32).extractLsb' 2 10) = 2#32 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  have hClkExt : (0#2 ++ clk0 : BitVec 32).extractLsb' 0 30 = clk0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append, Nat.shiftRight_zero]
    rw [show (0 % 2 ^ 2) <<< 30 = 0 from rfl, Nat.zero_or, Nat.mod_eq_of_lt clk0.isLt]
  obtain ⟨he1, hld1, _, _⟩ := c0_coreExec_of_sl_eq 0x0b72 5 c0Clk0Ops c0Clk0_chk
    (c := ⟨0x0b72#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [0#2 ++ clk0]) hload rfl rfl rfl
    (by dsimp only [c0Clk0Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨List.cons_ne_nil _ _, c0_sp_stk 140 (by decide) (by decide),
          c0_sp_loc 96 (by decide) (by decide), trivial,
          c0_sp_stk 96 (by decide) (by decide), trivial⟩)
  dsimp only [c0Clk0Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1 hld1
  rw [hClkExt, show (BitVec.ofNat 2 (0 : CoreId).val) = 0#2 from rfl,
    show (0x0b72#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b7c#32 from rfl] at he1
  rw [hClkExt, show (BitVec.ofNat 2 (0 : CoreId).val) = 0#2 from rfl] at hld1
  simp only [show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    show (-8 : Int64).toBitVec.setWidth 32 = 0xfffffff8#32 from rfl] at he1 hld1
  simp (disch := decide) only [imem_write_sp_ne] at he1 hld1
  obtain ⟨he2, hld2, _, _⟩ := c0_sl_then 0x0b7c 6 c0ClampK7Ops c0ClampK7_chk he1 hld1 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0ClampK7Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 124 (by decide) (by decide), trivial, trivial, trivial, trivial,
          c0_sp_stk 124 (by decide) (by decide), trivial⟩)
  dsimp only [c0ClampK7Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [show (0x0b7c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
    0x0b8a#32 from rfl] at he2
  simp only [show (124 : Int64).toBitVec.setWidth 32 = 124#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (262144 : Int64).toBitVec.setWidth 32 <<< 12 =
      (0x40000000#32 : BitVec 32) from rfl] at he2 hld2
  simp (disch := decide) only [imem_write_sp_ne] at he2 hld2
  obtain ⟨he3, hld3, _, _⟩ := c0_sl_then 0x0b8a 6 c0ClearU7Ops c0ClearU7_chk he2 hld2 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0ClearU7Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 92 (by decide) (by decide), trivial, trivial,
          c0_sp_stk 92 (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only [c0ClearU7Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at he3 hld3
  rw [show (0x0b8a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0b96#32 from rfl] at he3
  simp only [show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, BitVec.zero_add,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at he3 hld3
  simp (disch := decide) only [imem_write_sp_ne] at he3 hld3
  let k0c := im.readWord ((0x0f6c#32 + 96#32).extractLsb' 2 10) &&& 0xfffffff8#32
  let k7c := ((im.readWord ((0x0f6c#32 +
    124#32).extractLsb' 2 10) <<< 1).ushiftRight 1) ||| 0x40000000#32
  let u7c := (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) <<< 1).ushiftRight 1
  let im3 := (((im.writeWord ((0x0f6c#32 + 140#32).extractLsb' 2 10) (0#2 ++ clk0)).writeWord
    ((0x0f6c#32 + 96#32).extractLsb' 2 10) k0c).writeWord
    ((0x0f6c#32 + 124#32).extractLsb' 2 10) k7c).writeWord
    ((0x0f6c#32 + 92#32).extractLsb' 2 10) u7c
  have hX1Eq : readWords im3 (0x0f6c#32 + 64#32) 8 = clearTopBitWords (readWords im (0x0f6c#32 +
    64#32) 8) := by
    rw [readWords8_of_sp, readWords8_of_sp]
    dsimp only [im3, clearTopBitWords, u7c]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same,
      show (0x0f6c#32 + 64#32 + 4#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 68 from rfl,
      show (0x0f6c#32 + 64#32 + 8#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 72 from rfl,
      show (0x0f6c#32 + 64#32 + 12#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 76 from rfl,
      show (0x0f6c#32 + 64#32 + 16#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 80 from rfl,
      show (0x0f6c#32 + 64#32 + 20#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 84 from rfl,
      show (0x0f6c#32 + 64#32 + 24#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 88 from rfl,
      show (0x0f6c#32 + 64#32 + 28#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 92 from rfl]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    apply BitVec.eq_of_toNat_eq
    have hw := (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10)).isLt
    have h1 : ((im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) <<< 1).ushiftRight 1).toNat =
        (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10)).toNat % 2 ^ 31 := by
      have ha : (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) <<< 1).toNat =
          ((im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10)).toNat * 2) % 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
      have hb : ((im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) <<< 1).ushiftRight 1).toNat =
          (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) <<< 1).toNat / 2 := by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [hb, ha]; omega
    have h2 : (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10) &&& 0x7fffffff#32).toNat =
        (im.readWord ((0x0f6c#32 + 92#32).extractLsb' 2 10)).toNat % 2 ^ 31 := by
      rw [BitVec.toNat_and, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [h1, h2]
  obtain ⟨x14b, heBc⟩ := c0_bcast_loop_exec (im := im3) 8 (by decide) (by decide)
    (0x0f6c#32 + 64#32) x14 hld3 (by decide) (by decide)
  obtain ⟨heZ0, _, _, _⟩ := c0_sl_then 0x0ba2 2 c0InitX2HeadOps c0InitX2Head_chk
    (he3.trans heBc) hld3 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0InitX2HeadOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heZ0
  rw [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (0x0ba2#32 : BitVec 32) + 2#32 + 2#32 = 0x0ba6#32 from rfl] at heZ0
  obtain ⟨im4, heZ, hld4, hRwX2z, hAg4⟩ := c0_zero_x2_loop_exec 8 (by decide) (by decide)
    im3 0x0f6c#32 hld3 (by decide) (by decide) (by decide)
  obtain ⟨heL1, hld5, _, _⟩ := c0_sl_then 0x0bb0 6 c0InitLoop1Ops c0InitLoop1_chk
    (heZ0.trans heZ) hld4 rfl rfl rfl (inVals := [])
    (by dsimp only [c0InitLoop1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sp_stk 0 (by decide) (by decide), c0_sp_loc 124 (by decide) (by decide),
          trivial, c0_sp_stk 124 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c0InitLoop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heL1 hld5
  rw [show (0x0bb0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bbc#32 from rfl]
    at heL1
  simp only [BitVec.zero_add,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (124 : Int64).toBitVec.setWidth 32 = 124#32 from rfl] at heL1 hld5
  have h124_4 : im4.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) = k7c := by
    rw [hAg4 _ (Or.inr (by decide))]
    dsimp only [im3]
    rw [imem_write_sp_ne _ 92 124 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  rw [imem_write_sp_ne _ 0 124 _ (by decide) (by decide) (by decide) (by decide) (by decide),
    h124_4] at heL1 hld5
  obtain ⟨heL2, hld6, _, _⟩ :=
    c0_sl_then 0x0bbc 6 c0InitLoop2Ops c0InitLoop2_chk heL1 hld5 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0InitLoop2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_stk 136 (by decide) (by decide), trivial,
          c0_sp_stk 128 (by decide) (by decide),
          c0_sp_stk 132 (by decide) (by decide), trivial, c0_sp_stk 144 (by decide) (by decide),
            trivial⟩)
  dsimp only [c0InitLoop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heL2 hld6
  rw [show (0x0bbc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bc8#32 from rfl]
    at heL2
  simp only [BitVec.zero_add,
    show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl,
    show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl,
    show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
    show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (144 : Int64).toBitVec.setWidth 32 = 144#32 from rfl] at heL2 hld6
  have hk7cEq : k7c = (clampScalarWords (readWords im (0x0f6c#32 + 96#32) 8)).getD 7 0#32 := by
    rw [readWords8_of_sp]; dsimp only [clampScalarWords, k7c, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    apply BitVec.eq_of_toNat_eq
    have hw := (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10)).isLt
    have h1 : ((im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) <<< 1).ushiftRight 1).toNat =
        (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10)).toNat % 2 ^ 31 := by
      have ha : (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) <<< 1).toNat =
          ((im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10)).toNat * 2) % 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
      have hb : ((im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) <<< 1).ushiftRight 1).toNat =
          (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) <<< 1).toNat / 2 := by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [hb, ha]; omega
    have h2 : (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10) &&& 0x7fffffff#32).toNat =
        (im.readWord ((0x0f6c#32 + 124#32).extractLsb' 2 10)).toNat % 2 ^ 31 := by
      rw [BitVec.toNat_and, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [show (0x0f6c#32 + 96#32 + 28#32 : BitVec 32) = 0x0f6c#32 + 124#32 from rfl,
      BitVec.toNat_or, BitVec.toNat_or, h1, h2]
  refine ⟨_, _, coreExec_castEvs heL2 ?_, hld6, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX1Eq]
    simp only [c0StageBInitEvs, c0LocEvs, List.map, List.cons_append, List.nil_append,
      List.append_assoc]
  · rw [readWords8_of_sp]
    have h0a : (0x0f6c#32 : BitVec 32).extractLsb' 2 10 =
        (0x0f6c#32 + BitVec.ofNat 32 0).extractLsb' 2 10 := rfl
    rw [h0a]
    have hZ := hRwX2z; rw [readWords8_of_sp] at hZ
    simp only [List.replicate, List.cons.injEq] at hZ
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same, hZ]
  · intro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp (disch := decide) only [imem_write_sp_ne]
      rw [hAg4 _ (Or.inr (by decide))]; dsimp only [im3]
      simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
      rw [readWords8_of_sp]; rfl
    all_goals
      (simp (disch := decide) only [imem_write_sp_ne]
       rw [hAg4 _ (Or.inr (by decide))]; dsimp only [im3]
       simp (disch := decide) only [imem_write_sp_ne]
       rw [readWords8_of_sp]; rfl)
  · simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same, hk7cEq]
  · simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
  · simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
  · simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
  · simp (disch := decide) only [imem_write_sp_ne]
    rw [hAg4 _ (Or.inr (by decide))]; dsimp only [im3]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same]
  · exact WordMem.readWord_writeWord_same _ _ 2#32

/-! ## 4. Parametric Ladder Sub-Step Executors for Core 0 -/

private noncomputable def c0P0LimbOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x10 (Int64.ofNat off), 2), (pc0 + 2, .fifoPush 1 .x13, 2),
   (pc0 + 4, .fifoPop .x14 0, 2), (pc0 + 6, .bin .xor .x14 .x14 .x13, 2)]

private noncomputable def c0P0LimbOps2 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 8, .bin .and .x14 .x14 .x12, 2), (pc0 + 10, .bin .xor .x13 .x13 .x14, 2),
   (pc0 + 12, .sw .x13 .x10 (Int64.ofNat off), 2)]

private theorem c0_p0_limb_then (pc0 off : Nat) (hOff : off ≤ 12) (hMod : off % 4 = 0)
    (h1 : c0Img.decodeSLBlock pc0 4 = some (c0P0LimbOps1 pc0 off))
    (h2 : c0Img.decodeSLBlock (pc0 + 8) 3 = some (c0P0LimbOps2 pc0 off))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem} {x3i : BitVec 32}
    (he0 : CoreExec c0Img 0 evs0 c0 im0 c1 im1)
    (hload : c0Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0)
    (hPtr : c1.regs.X10 = 0x0f6c#32 ∨ c1.regs.X10 = 0x0f6c#32 + 16#32)
    (_hPcLt : pc0 + 14 < 2 ^ 32) :
    let x2i := im1.readWord ((c1.regs.X10 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let x2New := x2i ^^^ ((x3i ^^^ x2i) &&& c1.regs.X12)
    let c' := { setSReg (setSReg c1 .x13 x2New) .x14 ((x3i ^^^ x2i) &&& c1.regs.X12) with
      pc := BitVec.ofNat 32 (pc0 + 14) }
    CoreExec c0Img 0 (evs0 ++ [(BitVec.ofNat 32 pc0, .local), (BitVec.ofNat 32 (pc0 + 2),
      .push 1 x2i),
        (BitVec.ofNat 32 (pc0 + 4), .pop 0 x3i), (BitVec.ofNat 32 (pc0 + 6), .local),
        (BitVec.ofNat 32 (pc0 + 8), .local), (BitVec.ofNat 32 (pc0 + 10), .local),
        (BitVec.ofNat 32 (pc0 + 12), .local)]) c0 im0 c'
      (im1.writeWord ((c1.regs.X10 + BitVec.ofNat 32 off).extractLsb' 2 10) x2New) ∧
      c0Img.Loaded (im1.writeWord ((c1.regs.X10 + BitVec.ofNat 32 off).extractLsb' 2 10) x2New) ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOfEq := int64_ofNat_setWidth off (by omega)
  have hLoc : isLocalWordAddr (c1.regs.X10 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]
    rcases hPtr with hp | hp <;> rw [hp]
    · exact c0_sp_addr_loc off (by omega) hMod
    · rw [show (0x0f6c#32 + 16#32 + BitVec.ofNat 32 off : BitVec 32) =
        0x0f6c#32 + BitVec.ofNat 32 (16 + off) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      exact c0_sp_addr_loc (16 + off) (by omega) (by omega)
  have hStk : c0Img.isStackAddr (c1.regs.X10 + (Int64.ofNat off).toBitVec.setWidth 32) := by
    rw [hOfEq]
    rcases hPtr with hp | hp <;> rw [hp]
    · exact c0_sp_addr_stk off (by omega) hMod
    · rw [show (0x0f6c#32 + 16#32 + BitVec.ofNat 32 off : BitVec 32) =
        0x0f6c#32 + BitVec.ofNat 32 (16 + off) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      exact c0_sp_addr_stk (16 + off) (by omega) (by omega)
  have hPc8 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc0 + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc14 : BitVec.ofNat 32 (pc0 + 8) + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc0 + 14) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c1 with ⟨cpc, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, ptr, x11, mask, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hLoc hStk ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl
  obtain ⟨he1, _, _, _⟩ := c0_sl_then pc0 4 (c0P0LimbOps1 pc0 off) h1 (inVals := [x3i]) he0
    hload rfl rfl rfl
    (by dsimp only [c0P0LimbOps1, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial⟩)
  dsimp only [c0P0LimbOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc8, hOfEq] at he1
  obtain ⟨he2, hld2, _, _⟩ := c0_sl_then (pc0 + 8) 3 (c0P0LimbOps2 pc0 off) h2 he1 hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0P0LimbOps2, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, trivial, hStk, trivial⟩)
  dsimp only [c0P0LimbOps2, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [hPc14, hOfEq] at he2; rw [hOfEq] at hld2
  refine ⟨coreExec_castEvs he2 ?_, hld2, rfl, rfl⟩
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private noncomputable def c0BaOps1 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0, .lw .x13 .x2 (Int64.ofNat off), 2), (pc0 + 2, .fifoPop .x14 0, 2),
   (pc0 + 4, .bin .sltu .x9 .x13 .x8, 4), (pc0 + 8, .bin .sub .x7 .x13 .x8, 4),
   (pc0 + 12, .bin .sltu .x8 .x7 .x14, 4)]

private noncomputable def c0BaOps2 (pc0 off : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 16, .bin .sub .x7 .x7 .x14, 4), (pc0 + 20, .sw .x7 .x2 (Int64.ofNat (64 + off)), 2),
   (pc0 + 22, .bin .add .x8 .x8 .x9, 2), (pc0 + 24, .bin .add .x13 .x13 .x14, 4),
   (pc0 + 28, .bin .sltu .x9 .x13 .x14, 4)]

private noncomputable def c0BaOps3 (pc0 : Nat) (rd : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc0 + 32, .bin .add .x13 .x13 .x5, 2), (pc0 + 34, .bin .add rd .x0 .x13, 2),
   (pc0 + 36, .bin .sltu .x5 .x13 .x5, 4), (pc0 + 40, .fifoPush 1 .x13, 2),
   (pc0 + 42, .bin .add .x5 .x5 .x9, 2)]

private theorem c0_ba_limb_then (pc0 off : Nat) (rd : Kraken.RISCV.Reg)
    (hOff : off ≤ 24) (hMod : off % 4 = 0)
    (h1 : c0Img.decodeSLBlock pc0 5 = some (c0BaOps1 pc0 off))
    (h2 : c0Img.decodeSLBlock (pc0 + 16) 5 = some (c0BaOps2 pc0 off))
    (h3 : c0Img.decodeSLBlock (pc0 + 32) 5 = some (c0BaOps3 pc0 rd))
    {evs0 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    {z2i bI bOut aI aOut : BitVec 32}
    (he0 : CoreExec c0Img 0 evs0 c0 im0 c1 im1)
    (hload : c0Img.Loaded im1) (hnt : c1.trapped = false) (hnp : c1.pendingWb = none)
    (hpc : c1.pc = BitVec.ofNat 32 pc0) (hsp : c1.regs.X2 = 0x0f6c#32)
    (_hPcLt : pc0 + 44 < 2 ^ 32)
    (hRdNe : rd ≠ .x5 ∧ rd ≠ .x7 ∧ rd ≠ .x8 ∧ rd ≠ .x9 ∧ rd ≠ .x13 ∧ rd ≠ .x14)
    (hSub : subStep3 (im1.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10))
      z2i c1.regs.X8 = (bI, bOut))
    (hAdd : addStep3 (im1.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10))
      z2i c1.regs.X5 = (aI, aOut)) :
    let x2i := im1.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
    let k1 : BitVec 32 := if (x2i + z2i).ult z2i then 1#32 else 0#32
    let c' := { setSReg (setSReg (setSReg (setSReg (setSReg (setSReg (setSReg c1 .x7 bI)
      .x8 bOut) .x9 k1) .x13 aI) .x14 z2i) rd aI) .x5 aOut with pc := BitVec.ofNat 32 (pc0 + 44) }
    CoreExec c0Img 0 (evs0 ++ c0BaLimbEvs pc0 z2i aI) c0 im0 c'
      (im1.writeWord ((0x0f6c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) bI) ∧
      c0Img.Loaded (im1.writeWord ((0x0f6c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) bI) ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hOf0 := int64_ofNat_setWidth off (by omega)
  have hOf64 := int64_ofNat_setWidth (64 + off) (by omega)
  have hPc16 : BitVec.ofNat 32 pc0 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc0 + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc32 : BitVec.ofNat 32 (pc0 + 16) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc0 + 32) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPc44 : BitVec.ofNat 32 (pc0 + 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc0 + 44) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases c1 with ⟨cpc, ⟨ra, csp, x3, x4, cin, x6, x7, bin, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp hSub hAdd ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  obtain ⟨he1, _, _, _⟩ := c0_sl_then pc0 5 (c0BaOps1 pc0 off) h1 (inVals := [z2i]) he0
    hload rfl rfl rfl
    (by dsimp only [c0BaOps1, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc off (by omega) hMod, List.cons_ne_nil _ _, trivial, trivial, trivial,
          trivial⟩)
  dsimp only [c0BaOps1, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
  rw [hPc16, hOf0] at he1
  obtain ⟨he2, hld2, _, _⟩ := c0_sl_then (pc0 + 16) 5 (c0BaOps2 pc0 off) h2 he1 hload rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0BaOps2, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sp_stk (64 + off) (by omega) (by omega), trivial, trivial, trivial,
          trivial⟩)
  dsimp only [c0BaOps2, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at he2 hld2
  rw [hPc32, hOf64] at he2; rw [hOf64] at hld2
  have hbFst := congrArg Prod.fst hSub; have hbSnd := congrArg Prod.snd hSub
  dsimp only [subStep3] at hbFst hbSnd
  rw [hbSnd, hbFst] at he2; rw [hbFst] at hld2
  let x2i := im1.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)
  let s1 := x2i + z2i
  let k1 : BitVec 32 := if s1.ult z2i then 1#32 else 0#32
  let im2 := im1.writeWord ((0x0f6c#32 + BitVec.ofNat 32 (64 + off)).extractLsb' 2 10) bI
  obtain ⟨he3, _, _, _⟩ := c0_coreExec_of_sl_eq (pc0 + 32) 5 (c0BaOps3 pc0 rd) h3
    (c := ⟨BitVec.ofNat 32 (pc0 + 32), ⟨ra, 0x0f6c#32, x3, x4, cin, x6, bI, bOut, k1,
      x10, x11, x12, s1, z2i, x15⟩, x26, x27, false, none⟩) (im := im2) (inVals := []) hld2
    rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by simp [c0BaOps3, isPureMiniOp3]) _ _ [])
  dsimp only [c0BaOps3, evalSLBlock3, execMini3, evalBinOp, getSReg, BioRegs.get] at he3
  simp only [setSReg_with_pc, setSReg_x13, setSReg_x5, hPc44, BitVec.zero_add] at he3 ⊢
  have haFst := congrArg Prod.fst hAdd; have haSnd := congrArg Prod.snd hAdd
  dsimp only [addStep3] at haFst haSnd
  have he3' : CoreExec c0Img 0
      [(BitVec.ofNat 32 (pc0 + 32), .local), (BitVec.ofNat 32 (pc0 + 34), .local),
       (BitVec.ofNat 32 (pc0 + 36), .local), (BitVec.ofNat 32 (pc0 + 40), .push 1 aI),
       (BitVec.ofNat 32 (pc0 + 42), .local)]
      ⟨BitVec.ofNat 32 (pc0 + 32), ⟨ra, 0x0f6c#32, x3, x4, cin, x6, bI, bOut, k1,
        x10, x11, x12, s1, z2i, x15⟩, x26, x27, false, none⟩ im2
      { setSReg (setSReg (setSReg (setSReg (setSReg (setSReg (setSReg ⟨BitVec.ofNat 32 pc0,
          ⟨ra, 0x0f6c#32, x3, x4, cin, x6, x7, bin, x9, x10, x11, x12, x13, x14, x15⟩,
          x26, x27, false, none⟩ .x7 bI) .x8 bOut) .x9 k1) .x13 aI) .x14 z2i) rd aI)
        .x5 aOut with pc := BitVec.ofNat 32 (pc0 + 44) } im2 := by
    rw [← haSnd, ← haFst]
    cases rd <;> first | exact he3 | exact absurd rfl hRdNe.1 | exact absurd rfl hRdNe.2.1 |
      exact absurd rfl hRdNe.2.2.1 | exact absurd rfl hRdNe.2.2.2.1 |
      exact absurd rfl hRdNe.2.2.2.2.1 | exact absurd rfl hRdNe.2.2.2.2.2
  refine ⟨coreExec_castEvs (he2.trans he3') ?_, hld2, by cases rd <;> rfl, by cases rd <;> rfl⟩
  simp only [c0BaLimbEvs, c0LocEvs, List.map, List.cons_append, List.nil_append, List.append_assoc]

/-! ## 5. One Complete Core 0 Montgomery Ladder Round (`0x0bc8` → `0x0bc8`/`0x0df8`) -/

private noncomputable def c0RdHead1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bc8, .lw .x14 .x2 124, 2), (0x0bca, .lw .x15 .x2 132, 2),
   (0x0bcc, .imm .srli .x13 .x14 31, 4), (0x0bd0, .imm .slli .x14 .x14 1, 2),
   (0x0bd2, .sw .x14 .x2 124, 2), (0x0bd4, .sw .x13 .x2 132, 2)]

private noncomputable def c0RdHead2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bd6, .bin .xor .x15 .x15 .x13, 2), (0x0bd8, .bin .sub .x12 .x0 .x15, 4),
   (0x0bdc, .fifoPush 1 .x12, 2), (0x0bde, .fifoPush 2 .x12, 2),
   (0x0be0, .bin .add .x10 .x0 .x2, 2), (0x0be2, .imm .addi .x6 .x0 2, 2)]

private noncomputable def c0P0EndOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0c1c, .imm .addi .x10 .x10 16, 2), (0x0c1e, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c0BaTop1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c08, .lw .x13 .x2 28, 2), (0x0c0a, .fifoPop .x14 0, 2),
   (0x0c0c, .bin .add .x15 .x13 .x14, 4), (0x0c10, .bin .sltu .x5 .x15 .x14, 4),
   (0x0c14, .imm .srli .x9 .x15 31, 4)]

private noncomputable def c0BaTop2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c18, .imm .slli .x5 .x5 1, 2), (0x0c1a, .imm .slli .x15 .x15 1, 2),
   (0x0c1c, .bin .or .x5 .x5 .x9, 4), (0x0c20, .imm .addi .x7 .x0 19, 2),
   (0x0c22, .imm .srli .x15 .x15 1, 2)]

private noncomputable def c0BaTop3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c24, .bin .mul .x5 .x5 .x7, 4), (0x0c28, .bin .sltu .x8 .x13 .x14, 4),
   (0x0c2c, .bin .sub .x13 .x13 .x14, 2), (0x0c2e, .imm .slli .x8 .x8 1, 2),
   (0x0c30, .imm .srli .x9 .x13 31, 4)]

private noncomputable def c0BaTop4Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0c34, .bin .sub .x8 .x8 .x9, 2), (0x0c36, .imm .addi .x8 .x8 1, 2),
   (0x0c38, .bin .mul .x8 .x8 .x7, 4), (0x0c3c, .imm .lui .x6 .x0 524288, 4),
   (0x0c40, .bin .or .x6 .x6 .x13, 4)]

private noncomputable def c0PushB1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d78, .bin .sub .x6 .x6 .x8, 4), (0x0d7c, .sw .x6 .x2 92, 2),
   (0x0d7e, .bin .add .x15 .x15 .x5, 2), (0x0d80, .lw .x14 .x2 64, 2),
   (0x0d82, .fifoPush 2 .x14, 2)]

private noncomputable def c0PushB2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d84, .lw .x14 .x2 68, 2), (0x0d86, .fifoPush 2 .x14, 2),
   (0x0d88, .lw .x14 .x2 72, 2), (0x0d8a, .fifoPush 2 .x14, 2),
   (0x0d8c, .lw .x14 .x2 76, 2), (0x0d8e, .fifoPush 2 .x14, 2)]

private noncomputable def c0PushB3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d90, .lw .x14 .x2 80, 2), (0x0d92, .fifoPush 2 .x14, 2),
   (0x0d94, .lw .x14 .x2 84, 2), (0x0d96, .fifoPush 2 .x14, 2),
   (0x0d98, .lw .x14 .x2 88, 2), (0x0d9a, .fifoPush 2 .x14, 2)]

private noncomputable def c0PushB4Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0d9c, .fifoPush 2 .x6, 2), (0x0d9e, .fifoPush 1 .x15, 2),
   (0x0da0, .bin .add .x8 .x0 .x10, 2), (0x0da2, .bin .add .x9 .x0 .x3, 2),
   (0x0da4, .bin .add .x3 .x0 .x4, 2)]

private noncomputable def c0Sqr1ArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0da6, .bin .add .x4 .x0 .x26, 2), (0x0da8, .bin .add .x26 .x0 .x27, 2),
   (0x0daa, .bin .add .x27 .x0 .x15, 2), (0x0dac, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c0Sqr2ArgOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0db0, .imm .addi .x10 .x2 64, 2), (0x0db2, .imm .addi .x11 .x2 64, 2)]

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

private noncomputable def c0P0B1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bf2, .lw .x13 .x10 0, 2), (0x0bf4, .fifoPush 1 .x13, 2), (0x0bf6, .fifoPop .x14 0, 2),
   (0x0bf8, .bin .xor .x14 .x14 .x13, 2), (0x0bfa, .bin .and .x14 .x14 .x12, 2)]

private noncomputable def c0P0B2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bfc, .bin .xor .x13 .x13 .x14, 2), (0x0bfe, .sw .x13 .x10 0, 2),
   (0x0c00, .imm .addi .x10 .x10 4, 2), (0x0c02, .imm .addi .x6 .x6 (-1), 2)]

private theorem c0P0B1_chk : c0Img.decodeSLBlock 0x0bf2 5 = some c0P0B1Ops := rfl
private theorem c0P0B2_chk : c0Img.decodeSLBlock 0x0bfc 4 = some c0P0B2Ops := rfl
private theorem c0P0Br_chk : c0Img.checkBranchAt 0x0c04 1 .x6 .x0 (-18) 4 = true := rfl
private theorem c0BaTop1_chk : c0Img.decodeSLBlock 0x0c08 5 = some c0BaTop1Ops := rfl
private theorem c0BaTop2_chk : c0Img.decodeSLBlock 0x0c18 5 = some c0BaTop2Ops := rfl
private theorem c0BaTop3_chk : c0Img.decodeSLBlock 0x0c24 5 = some c0BaTop3Ops := rfl
private theorem c0BaTop4_chk : c0Img.decodeSLBlock 0x0c34 5 = some c0BaTop4Ops := rfl
private theorem c0Ba0_1 : c0Img.decodeSLBlock 0x0c44 5 = some (c0BaOps1 0x0c44 0) := rfl
private theorem c0Ba0_2 : c0Img.decodeSLBlock 0x0c54 5 = some (c0BaOps2 0x0c44 0) := rfl
private theorem c0Ba0_3 : c0Img.decodeSLBlock 0x0c64 5 = some (c0BaOps3 0x0c44 .x11) := rfl
private theorem c0Ba1_1 : c0Img.decodeSLBlock 0x0c70 5 = some (c0BaOps1 0x0c70 4) := rfl
private theorem c0Ba1_2 : c0Img.decodeSLBlock 0x0c80 5 = some (c0BaOps2 0x0c70 4) := rfl
private theorem c0Ba1_3 : c0Img.decodeSLBlock 0x0c90 5 = some (c0BaOps3 0x0c70 .x12) := rfl
private theorem c0Ba2_1 : c0Img.decodeSLBlock 0x0c9c 5 = some (c0BaOps1 0x0c9c 8) := rfl
private theorem c0Ba2_2 : c0Img.decodeSLBlock 0x0cac 5 = some (c0BaOps2 0x0c9c 8) := rfl
private theorem c0Ba2_3 : c0Img.decodeSLBlock 0x0cbc 5 = some (c0BaOps3 0x0c9c .x10) := rfl
private theorem c0Ba3_1 : c0Img.decodeSLBlock 0x0cc8 5 = some (c0BaOps1 0x0cc8 12) := rfl
private theorem c0Ba3_2 : c0Img.decodeSLBlock 0x0cd8 5 = some (c0BaOps2 0x0cc8 12) := rfl
private theorem c0Ba3_3 : c0Img.decodeSLBlock 0x0ce8 5 = some (c0BaOps3 0x0cc8 .x3) := rfl
private theorem c0Ba4_1 : c0Img.decodeSLBlock 0x0cf4 5 = some (c0BaOps1 0x0cf4 16) := rfl
private theorem c0Ba4_2 : c0Img.decodeSLBlock 0x0d04 5 = some (c0BaOps2 0x0cf4 16) := rfl
private theorem c0Ba4_3 : c0Img.decodeSLBlock 0x0d14 5 = some (c0BaOps3 0x0cf4 .x4) := rfl
private theorem c0Ba5_1 : c0Img.decodeSLBlock 0x0d20 5 = some (c0BaOps1 0x0d20 20) := rfl
private theorem c0Ba5_2 : c0Img.decodeSLBlock 0x0d30 5 = some (c0BaOps2 0x0d20 20) := rfl
private theorem c0Ba5_3 : c0Img.decodeSLBlock 0x0d40 5 = some (c0BaOps3 0x0d20 .x26) := rfl
private theorem c0Ba6_1 : c0Img.decodeSLBlock 0x0d4c 5 = some (c0BaOps1 0x0d4c 24) := rfl
private theorem c0Ba6_2 : c0Img.decodeSLBlock 0x0d5c 5 = some (c0BaOps2 0x0d4c 24) := rfl
private theorem c0Ba6_3 : c0Img.decodeSLBlock 0x0d6c 5 = some (c0BaOps3 0x0d4c .x27) := rfl
private theorem c0PushB1_chk : c0Img.decodeSLBlock 0x0d78 5 = some c0PushB1Ops := rfl
private theorem c0PushB2_chk : c0Img.decodeSLBlock 0x0d84 6 = some c0PushB2Ops := rfl
private theorem c0PushB3_chk : c0Img.decodeSLBlock 0x0d90 6 = some c0PushB3Ops := rfl
private theorem c0PushB4_chk : c0Img.decodeSLBlock 0x0d9c 5 = some c0PushB4Ops := rfl
private theorem c0Sqr1Arg_chk : c0Img.decodeSLBlock 0x0da6 4 = some c0Sqr1ArgOps := rfl
private theorem c0Sqr1Jal_chk : c0Img.checkJalAt 0x0dae .x1 (-2046) 2 = true := rfl
private theorem c0Sqr2Arg_chk : c0Img.decodeSLBlock 0x0db0 2 = some c0Sqr2ArgOps := rfl
private theorem c0Sqr2Jal_chk : c0Img.checkJalAt 0x0db4 .x1 (-2076) 4 = true := rfl

public theorem c0_p0_loop_exec {ra sp x3 x4 x5 x7 x8 x9 x11 mask x15 x26 x27 : BitVec 32} :
    ∀ (x3s : List (BitVec 32)), x3s ≠ [] → x3s.length ≤ 7 →
      ∀ (im : Imem) (ptr x13 x14 : BitVec 32),
        c0Img.Loaded im → 0x0F30 ≤ ptr.toNat → ptr.toNat + 4 * x3s.length ≤ 0x1000 →
        ptr.toNat % 4 = 0 →
        ∃ im' x13' x14',
          CoreExec c0Img 0 (c0P0LoopEvs (readWords im ptr x3s.length) x3s)
            ⟨0x0bf2#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 x3s.length, x7, x8, x9, ptr, x11,
              mask, x13, x14, x15⟩, x26, x27, false, none⟩ im
            ⟨0x0c08#32, ⟨ra, sp, x3, x4, x5, 0#32, x7, x8, x9,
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
    obtain ⟨he1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0bf2 5 c0P0B1Ops c0P0B1_chk
      (c := ⟨0x0bf2#32, ⟨ra, sp, x3, x4, x5, BitVec.ofNat 32 (rest.length + 1), x7, x8, x9,
        ptr, x11, mask, x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := [w])
      hload rfl rfl rfl
      (by dsimp only [c0P0B1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨hLoc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial⟩)
    dsimp only [c0P0B1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      BioRegs.set, BioRegs.get, List.headD, List.tail] at he1
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (0x0bf2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bfc#32 from rfl] at he1
    obtain ⟨he2, hld1, _, _⟩ := c0_sl_then 0x0bfc 4 c0P0B2Ops c0P0B2_chk he1 hload rfl rfl rfl
      (inVals := [])
      (by dsimp only [c0P0B2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
          exact ⟨trivial, hStk, trivial, trivial, trivial⟩)
    dsimp only [c0P0B2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at he2 hld1
    rw [show (0x0bfc#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0c04#32 from rfl] at he2
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl, BitVec.add_zero,
      bv32_sub_one_eq_ofNat (Nat.succ_pos rest.length) (by omega), Nat.succ_sub_one] at he2 hld1
    let a0 := im.readWord (ptr.extractLsb' 2 10)
    let a0' := a0 ^^^ ((w ^^^ a0) &&& mask)
    let im1 := im.writeWord (ptr.extractLsb' 2 10) a0'
    have heBr := c0_branch_then 0x0c04 1 .x6 .x0 (-18) 4 0x0bf2#32 0x0c08#32
      c0P0Br_chk (by decide) (by decide) he2 hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at heBr
    cases rest with
    | nil =>
      simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heBr
      refine ⟨im1, a0', (w ^^^ a0) &&& mask, coreExec_castEvs heBr ?_, hld1, ?_, ?_⟩
      · simp only [List.length_nil, readWords, c0P0LoopEvs, c0LocEvs, List.map,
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
      simp only [List.length_cons] at hRw heR hAg
      have hpEnd : ptr + 4#32 + BitVec.ofNat 32 (4 * (rest2.length + 1)) =
          ptr + BitVec.ofNat 32 (4 * (rest2.length + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
      rw [hRw1] at heR hRw
      refine ⟨im', x13', x14', coreExec_castEvs (heBr.trans heR) ?_, hld', ?_, ?_⟩
      · have hR0 : readWords im ptr (rest2.length + 1 + 1) =
            a0 :: readWords im (ptr + 4#32) (rest2.length + 1) := rfl
        rw [hR0]; simp only [c0P0LoopEvs, c0LocEvs, List.map, List.cons_append, List.nil_append]
        rfl
      · have hL : readWords im' ptr (rest2.length + 1 + 1) =
            im'.readWord (ptr.extractLsb' 2 10) :: readWords im' (ptr + 4#32) (rest2.length + 1) :=
              rfl
        have hR : readWords im ptr (rest2.length + 1 + 1) =
            a0 :: readWords im (ptr + 4#32) (rest2.length + 1) := rfl
        rw [hL, hR, List.zipWith, hRw]; congr 1
        rw [hAg _ (Or.inl (by rw [addr_wordIdx_toNat (by omega), hp4]; omega))]
        exact WordMem.readWord_writeWord_same _ _ _
      · intro idx hout
        rw [hAg idx (by rw [hp4]; omega)]
        dsimp only [im1]; apply WordMem.readWord_writeWord_ne
        intro h; have := congrArg BitVec.toNat h; rw [addr_wordIdx_toNat (by omega)] at this; omega

public theorem c0_ba_sqr_exec {im : Imem} {c : BioCoreState} {z2New : List (BitVec 32)}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0c08#32) (hsp : c.regs.X2 = 0x0f6c#32) :
    let x2New := readWords im 0x0f6c#32 8
    let z2L := List.ofFn fun i : Fin 8 => z2New.getD i.1 0#32
    ∃ aW bW c' im',
      aW.length = 8 ∧ bW.length = 8 ∧
      limbs32Val aW % p25519 = (limbs32Val x2New + limbs32Val z2L) % p25519 ∧
      (limbs32Val bW + limbs32Val z2L) % p25519 = limbs32Val x2New % p25519 ∧
      CoreExec c0Img 0
        ([(0x0c08#32, CommEvent.local), (0x0c0a#32, CommEvent.pop 0 (z2New.getD 7 0#32))] ++
         c0LocEvs [0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20, 0x0c22, 0x0c24,
           0x0c28, 0x0c2c, 0x0c2e, 0x0c30, 0x0c34, 0x0c36, 0x0c38, 0x0c3c, 0x0c40] ++
         c0BaLimbEvs 0x0c44 (z2New.getD 0 0#32) (aW.getD 0 0#32) ++
         c0BaLimbEvs 0x0c70 (z2New.getD 1 0#32) (aW.getD 1 0#32) ++
         c0BaLimbEvs 0x0c9c (z2New.getD 2 0#32) (aW.getD 2 0#32) ++
         c0BaLimbEvs 0x0cc8 (z2New.getD 3 0#32) (aW.getD 3 0#32) ++
         c0BaLimbEvs 0x0cf4 (z2New.getD 4 0#32) (aW.getD 4 0#32) ++
         c0BaLimbEvs 0x0d20 (z2New.getD 5 0#32) (aW.getD 5 0#32) ++
         c0BaLimbEvs 0x0d4c (z2New.getD 6 0#32) (aW.getD 6 0#32) ++
         c0PushBEvs bW (aW.getD 7 0#32) ++
         c0LocEvs [0x0da0, 0x0da2, 0x0da4, 0x0da6, 0x0da8, 0x0daa, 0x0dac, 0x0dae] ++
         feSqrRegEvs 0x05b0 0x0494 ++
         c0LocEvs [0x0db0, 0x0db2, 0x0db4] ++ c0FeSqrEvs) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0db8#32 ∧ c'.regs.X2 = 0x0f6c#32 ∧
      (∀ off : Nat, 96 ≤ off → off ≤ 144 → off % 4 = 0 →
        im'.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
          im.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10)) ∧
      limbs32Val (readWords im' (0x0f6c#32 + 32#32) 8) % p25519 =
        (limbs32Val aW * limbs32Val aW) % p25519 ∧
      limbs32Val (readWords im' (0x0f6c#32 + 64#32) 8) % p25519 =
        (limbs32Val bW * limbs32Val bW) % p25519 := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl; rcases hsp with rfl
  let x0 := im.readWord ((0x0f6c#32 + 0#32).extractLsb' 2 10)
  let x1 := im.readWord ((0x0f6c#32 + 4#32).extractLsb' 2 10)
  let x2 := im.readWord ((0x0f6c#32 + 8#32).extractLsb' 2 10)
  let x3v := im.readWord ((0x0f6c#32 + 12#32).extractLsb' 2 10)
  let x4v := im.readWord ((0x0f6c#32 + 16#32).extractLsb' 2 10)
  let x5v := im.readWord ((0x0f6c#32 + 20#32).extractLsb' 2 10)
  let x6v := im.readWord ((0x0f6c#32 + 24#32).extractLsb' 2 10)
  let x7v := im.readWord ((0x0f6c#32 + 28#32).extractLsb' 2 10)
  let z0 := z2New.getD 0 0#32; let z1 := z2New.getD 1 0#32; let z2 := z2New.getD 2 0#32
  let z3 := z2New.getD 3 0#32; let z4 := z2New.getD 4 0#32; let z5 := z2New.getD 5 0#32
  let z6 := z2New.getD 6 0#32; let z7 := z2New.getD 7 0#32
  have hX2Eq : readWords im 0x0f6c#32 8 = [x0, x1, x2, x3v, x4v, x5v, x6v, x7v] := by
    rw [readWords8_of_sp]; rfl
  obtain ⟨heT1, _, _, _⟩ := c0_coreExec_of_sl_eq 0x0c08 5 c0BaTop1Ops c0BaTop1_chk
    (c := ⟨0x0c08#32, ⟨ra, 0x0f6c#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := [z7]) hload rfl rfl rfl
    (by dsimp only [c0BaTop1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 28 (by decide) (by decide), List.cons_ne_nil _ _, trivial, trivial,
          trivial, trivial⟩)
  dsimp only [c0BaTop1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD, List.tail] at heT1
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0x0c08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 = 0x0c18#32 from rfl] at heT1
  obtain ⟨heT2, _, _, _⟩ := c0_sl_then 0x0c18 5 c0BaTop2Ops c0BaTop2_chk heT1 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0BaTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT2
  simp only [BitVec.zero_add, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (0x0c18#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 = 0x0c24#32 from rfl] at heT2
  obtain ⟨heT3, _, _, _⟩ := c0_sl_then 0x0c24 5 c0BaTop3Ops c0BaTop3_chk heT2 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0BaTop3Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT3
  simp only [show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0x0c24#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x0c34#32 from rfl] at heT3
  obtain ⟨heT4, _, _, _⟩ := c0_sl_then 0x0c34 5 c0BaTop4Ops c0BaTop4_chk heT3 hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0BaTop4Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT4
  simp only [show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = (0x80000000#32 : BitVec 32) from rfl,
    show im.readWord ((0x0f6c#32 + 28#32).extractLsb' 2 10) = x7v from rfl,
    show (0x0c34#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 = 0x0c44#32 from rfl] at heT4
  rcases hATop : addPreFoldTop x7v z7 with ⟨c0, a7Base⟩
  rcases hBTop : subPreFoldTop x7v z7 with ⟨b0, b7Base⟩
  have hc0Eq : (((if (x7v + z7).ult z7 then 1#32 else 0#32) <<< 1) |||
      (x7v + z7).ushiftRight 31) * 19#32 = c0 := congrArg Prod.fst hATop
  have ha7BaseEq : ((x7v + z7) <<< 1).ushiftRight 1 = a7Base := congrArg Prod.snd hATop
  have hb0Eq : (((if x7v.ult z7 then 1#32 else 0#32) <<< 1) - (x7v - z7).ushiftRight 31 + 1#32) *
      19#32 = b0 := congrArg Prod.fst hBTop
  have hb7BaseEq : 0x80000000#32 ||| (x7v - z7) = b7Base := congrArg Prod.snd hBTop
  rw [hc0Eq, ha7BaseEq, hb0Eq, hb7BaseEq] at heT4
  rcases hs0 : subStep3 x0 z0 b0 with ⟨bw0, br1⟩
  rcases hs1 : subStep3 x1 z1 br1 with ⟨bw1, br2⟩
  rcases hs2 : subStep3 x2 z2 br2 with ⟨bw2, br3⟩
  rcases hs3 : subStep3 x3v z3 br3 with ⟨bw3, br4⟩
  rcases hs4 : subStep3 x4v z4 br4 with ⟨bw4, br5⟩
  rcases hs5 : subStep3 x5v z5 br5 with ⟨bw5, br6⟩
  rcases hs6 : subStep3 x6v z6 br6 with ⟨bw6, br7⟩
  rcases ha0 : addStep3 x0 z0 c0 with ⟨aw0, cr1⟩
  rcases ha1 : addStep3 x1 z1 cr1 with ⟨aw1, cr2⟩
  rcases ha2 : addStep3 x2 z2 cr2 with ⟨aw2, cr3⟩
  rcases ha3 : addStep3 x3v z3 cr3 with ⟨aw3, cr4⟩
  rcases ha4 : addStep3 x4v z4 cr4 with ⟨aw4, cr5⟩
  rcases ha5 : addStep3 x5v z5 cr5 with ⟨aw5, cr6⟩
  rcases ha6 : addStep3 x6v z6 cr6 with ⟨aw6, cr7⟩
  obtain ⟨heL0, hld0, _, _⟩ := c0_ba_limb_then 0x0c44 0 .x11 (by decide) (by decide)
    c0Ba0_1 c0Ba0_2 c0Ba0_3 (z2i := z0) heT4 hload rfl rfl rfl rfl (by decide) (by decide) hs0 ha0
  dsimp only [setSReg, BioRegs.set] at heL0 hld0
  obtain ⟨heL1, hld1, _, _⟩ := c0_ba_limb_then 0x0c70 4 .x12 (by decide) (by decide)
    c0Ba1_1 c0Ba1_2 c0Ba1_3 (z2i := z1) heL0 hld0 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs1)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha1)
  dsimp only [setSReg, BioRegs.set] at heL1 hld1
  obtain ⟨heL2, hld2, _, _⟩ := c0_ba_limb_then 0x0c9c 8 .x10 (by decide) (by decide)
    c0Ba2_1 c0Ba2_2 c0Ba2_3 (z2i := z2) heL1 hld1 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs2)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha2)
  dsimp only [setSReg, BioRegs.set] at heL2 hld2
  obtain ⟨heL3, hld3, _, _⟩ := c0_ba_limb_then 0x0cc8 12 .x3 (by decide) (by decide)
    c0Ba3_1 c0Ba3_2 c0Ba3_3 (z2i := z3) heL2 hld2 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs3)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha3)
  dsimp only [setSReg, BioRegs.set] at heL3 hld3
  obtain ⟨heL4, hld4, _, _⟩ := c0_ba_limb_then 0x0cf4 16 .x4 (by decide) (by decide)
    c0Ba4_1 c0Ba4_2 c0Ba4_3 (z2i := z4) heL3 hld3 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs4)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha4)
  dsimp only [setSReg, BioRegs.set] at heL4 hld4
  obtain ⟨heL5, hld5, _, _⟩ := c0_ba_limb_then 0x0d20 20 .x26 (by decide) (by decide)
    c0Ba5_1 c0Ba5_2 c0Ba5_3 (z2i := z5) heL4 hld4 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs5)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha5)
  dsimp only [setSReg, BioRegs.set] at heL5 hld5
  obtain ⟨heL6, hld6, _, _⟩ := c0_ba_limb_then 0x0d4c 24 .x27 (by decide) (by decide)
    c0Ba6_1 c0Ba6_2 c0Ba6_3 (z2i := z6) heL5 hld5 rfl rfl rfl rfl (by decide) (by decide)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact hs6)
    (by simp (disch := decide) only [imem_write_sp_ne]; exact ha6)
  dsimp only [setSReg, BioRegs.set] at heL6 hld6
  obtain ⟨hePB1, hld7, _, _⟩ := c0_sl_then 0x0d78 5 c0PushB1Ops c0PushB1_chk heL6 hld6 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0PushB1Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨trivial, c0_sp_stk 92 (by decide) (by decide), trivial,
          c0_sp_loc 64 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c0PushB1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at hePB1 hld7
  rw [show (0x0d78#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0d84#32 from rfl] at hePB1
  simp only [show (92 : Int64).toBitVec.setWidth 32 = 92#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl] at hePB1 hld7
  simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same] at hePB1
  obtain ⟨hePB2, _, _, _⟩ := c0_sl_then 0x0d84 6 c0PushB2Ops c0PushB2_chk hePB1 hld7 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0PushB2Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 68 (by decide) (by decide), trivial, c0_sp_loc 72 (by decide) (by decide),
          trivial, c0_sp_loc 76 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c0PushB2Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at hePB2
  rw [show (0x0d84#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0d90#32 from rfl] at hePB2
  simp only [show (68 : Int64).toBitVec.setWidth 32 = 68#32 from rfl,
    show (72 : Int64).toBitVec.setWidth 32 = 72#32 from rfl,
    show (76 : Int64).toBitVec.setWidth 32 = 76#32 from rfl] at hePB2
  simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same] at hePB2
  obtain ⟨hePB3, _, _, _⟩ := c0_sl_then 0x0d90 6 c0PushB3Ops c0PushB3_chk hePB2 hld7 rfl rfl rfl
    (inVals := [])
    (by dsimp only [c0PushB3Ops, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨c0_sp_loc 80 (by decide) (by decide), trivial, c0_sp_loc 84 (by decide) (by decide),
          trivial, c0_sp_loc 88 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [c0PushB3Ops, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at hePB3
  rw [show (0x0d90#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
    0x0d9c#32 from rfl] at hePB3
  simp only [show (80 : Int64).toBitVec.setWidth 32 = 80#32 from rfl,
    show (84 : Int64).toBitVec.setWidth 32 = 84#32 from rfl,
    show (88 : Int64).toBitVec.setWidth 32 = 88#32 from rfl] at hePB3
  simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same] at hePB3
  obtain ⟨hePB4, _, _, _⟩ := c0_sl_then 0x0d9c 5 c0PushB4Ops c0PushB4_chk hePB3 hld7 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0PushB4Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at hePB4
  simp only [BitVec.zero_add,
    show (0x0d9c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0da6#32 from rfl] at hePB4
  obtain ⟨heSq1A, _, _, _⟩ := c0_sl_then 0x0da6 4 c0Sqr1ArgOps c0Sqr1Arg_chk hePB4 hld7 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0Sqr1ArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heSq1A
  simp only [BitVec.zero_add, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0x0da6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0dae#32 from rfl] at heSq1A
  let bw7 := b7Base - br7
  let aw7 := a7Base + cr7
  let imB := (((((((im.writeWord ((0x0f6c#32 + BitVec.ofNat 32 (64 +
    0)).extractLsb' 2 10) bw0).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 4)).extractLsb' 2 10) bw1).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 8)).extractLsb' 2 10) bw2).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 12)).extractLsb' 2 10) bw3).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 16)).extractLsb' 2 10) bw4).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 20)).extractLsb' 2 10) bw5).writeWord
    ((0x0f6c#32 + BitVec.ofNat 32 (64 + 24)).extractLsb' 2 10) bw6).writeWord
    ((0x0f6c#32 + 92#32).extractLsb' 2 10) bw7
  obtain ⟨cCall1, hcCall1, heJ1⟩ := c0_jal_call 0x0dae .x1 (-2046) 2 0x0db0#32 0x05b0#32
    c0Sqr1Jal_chk (by decide) (by decide) heSq1A hld7 rfl rfl rfl
  obtain ⟨cS1, imS1, heSqr1, hldS1, htS1, hpS1, hpcS1, _, hspS1, _, hAgS1, hModS1⟩ :=
    c0_fe_sqr_reg_spec (c := cCall1) (im := imB) (sp := 0x0f6c#32) (out := 0x0f6c#32 + 32#32)
      hld7 (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl) (by rw [hcCall1])
      (by rw [hcCall1]; rfl) (by rw [hcCall1]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [hcCall1] at hpcS1 hModS1; dsimp only [setSReg, BioRegs.set] at hpcS1 hModS1
  rw [show (0x0db0#32 : BitVec 32) &&& ~~~1#32 = 0x0db0#32 from rfl] at hpcS1
  rcases cS1 with ⟨s1pc, ⟨s1r1, s1r2, s1r3, s1r4, s1r5, s1r6, s1r7, s1r8, s1r9, s1r10, s1r11,
    s1r12, s1r13, s1r14, s1r15⟩, s1x26, s1x27, s1tr, s1pw⟩
  dsimp only at htS1 hpS1 hpcS1 hspS1
  rcases htS1 with rfl; rcases hpS1 with rfl; rcases hpcS1 with rfl; rcases hspS1 with rfl
  obtain ⟨heSq2A, _, _, _⟩ := c0_sl_then 0x0db0 2 c0Sqr2ArgOps c0Sqr2Arg_chk (heJ1.trans heSqr1)
    hldS1 rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ [])
  dsimp only [c0Sqr2ArgOps, evalSLBlock3, execMini3, setSReg, getSReg, evalImmOp3,
    BioRegs.set, BioRegs.get] at heSq2A
  simp only [show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (0x0db0#32 : BitVec 32) + 2#32 + 2#32 = 0x0db4#32 from rfl] at heSq2A
  obtain ⟨cCall2, hcCall2, heJ2⟩ := c0_jal_call 0x0db4 .x1 (-2076) 4 0x0db8#32 0x0598#32
    c0Sqr2Jal_chk (by decide) (by decide) heSq2A hldS1 rfl rfl rfl
  obtain ⟨cS2, imS2, heSqr2, hldS2, htS2, hpS2, hpcS2, _, hspS2, _, hAgS2, hModS2⟩ :=
    c0_fe_sqr_spec (c := cCall2) (im := imS1) (sp := 0x0f6c#32) (out := 0x0f6c#32 + 64#32)
      (aPtr := 0x0f6c#32 + 64#32)
      hldS1 (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by rw [hcCall2])
      (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl) (by rw [hcCall2]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by decide))
  rw [hcCall2] at hpcS2; dsimp only [setSReg, BioRegs.set] at hpcS2
  rw [show (0x0db8#32 : BitVec 32) &&& ~~~1#32 = 0x0db8#32 from rfl] at hpcS2
  have hBRead : readWords imS1 (0x0f6c#32 + 64#32) 8 = [bw0, bw1, bw2, bw3, bw4, bw5, bw6, bw7] :=
    by
    rw [readWords8_of_sp]
    simp only [
      hAgS1 ((0x0f6c#32 + 64#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 +
        12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 +
        16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 +
        20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 +
        24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide)),
      hAgS1 ((0x0f6c#32 + 64#32 +
        28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inr (by decide))]
    dsimp only [imB]
    simp (disch := decide) only [imem_write_sp_ne, WordMem.readWord_writeWord_same,
      show (0x0f6c#32 + 64#32 + 4#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 68 from rfl,
      show (0x0f6c#32 + 64#32 + 8#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 72 from rfl,
      show (0x0f6c#32 + 64#32 + 12#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 76 from rfl,
      show (0x0f6c#32 + 64#32 + 16#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 80 from rfl,
      show (0x0f6c#32 + 64#32 + 20#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 84 from rfl,
      show (0x0f6c#32 + 64#32 + 24#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 88 from rfl,
      show (0x0f6c#32 + 64#32 + 28#32 : BitVec 32) = 0x0f6c#32 + BitVec.ofNat 32 92 from rfl]
  have hAAPres : readWords imS2 (0x0f6c#32 + 32#32) 8 = readWords imS1 (0x0f6c#32 + 32#32) 8 := by
    rw [readWords8_of_sp, readWords8_of_sp]
    simp only [
      hAgS2 ((0x0f6c#32 + 32#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 + 4#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 + 8#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 +
        12#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 +
        16#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 +
        20#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 +
        24#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide)),
      hAgS2 ((0x0f6c#32 + 32#32 +
        28#32).extractLsb' 2 10) (Or.inr (by decide)) (Or.inl (by decide))]
  have hHighPres : ∀ off : Nat, 96 ≤ off → off ≤ 144 → off % 4 = 0 →
      imS2.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) =
        im.readWord ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10) := by
    intro off hlo hhi hm
    have hNat : (0x0f6c#32 + BitVec.ofNat 32 off).toNat = 3948 + off :=
      addr_add_toNat (a := 0x0f6c#32)
        (by simp only [show (0x0f6c#32 : BitVec 32).toNat = 3948 from rfl]; omega)
    have hIdx : ((0x0f6c#32 + BitVec.ofNat 32 off).extractLsb' 2 10).toNat = (3948 + off) / 4 := by
      rw [addr_wordIdx_toNat (by omega), hNat]
    have hspN : (0x0f6c#32 : BitVec 32).toNat = 3948 := rfl
    have h32N : (0x0f6c#32 + 32#32 : BitVec 32).toNat = 3980 := rfl
    have h64N : (0x0f6c#32 + 64#32 : BitVec 32).toNat = 4012 := rfl
    rw [hAgS2 _ (Or.inr (by rw [hIdx, hspN]; omega)) (Or.inr (by rw [hIdx, h64N]; omega)),
      hAgS1 _ (Or.inr (by rw [hIdx, hspN]; omega)) (Or.inr (by rw [hIdx, h32N]; omega))]
    dsimp only [imB]
    simp (disch := omega) only [imem_write_sp_ne]
  have hAMod : limbs32Val [aw0, aw1, aw2, aw3, aw4, aw5, aw6, aw7] % p25519 =
      (limbs32Val [x0, x1, x2, x3v, x4v, x5v, x6v, x7v] +
        limbs32Val [z0, z1, z2, z3, z4, z5, z6, z7]) % p25519 := by
    have h := addPreFold8_mod_p25519 x0 x1 x2 x3v x4v x5v x6v x7v z0 z1 z2 z3 z4 z5 z6 z7
    simp only [addPreFold8, hATop, ha0, ha1, ha2, ha3, ha4, ha5, ha6] at h
    exact h
  have hBMod : (limbs32Val [bw0, bw1, bw2, bw3, bw4, bw5, bw6, bw7] +
      limbs32Val [z0, z1, z2, z3, z4, z5, z6, z7]) % p25519 =
      limbs32Val [x0, x1, x2, x3v, x4v, x5v, x6v, x7v] % p25519 := by
    have h := subPreFold8_mod_p25519 x0 x1 x2 x3v x4v x5v x6v x7v z0 z1 z2 z3 z4 z5 z6 z7
    simp only [subPreFold8, hBTop, hs0, hs1, hs2, hs3, hs4, hs5, hs6] at h
    exact h
  have hZ2L : (List.ofFn fun i : Fin 8 => z2New.getD i.1 0#32) =
      [z0, z1, z2, z3, z4, z5, z6, z7] := rfl
  refine ⟨[aw0, aw1, aw2, aw3, aw4, aw5, aw6, aw7], [bw0, bw1, bw2, bw3, bw4, bw5, bw6, bw7],
    cS2, imS2, rfl, rfl, by rw [hX2Eq, hZ2L]; exact hAMod, by rw [hX2Eq, hZ2L]; exact hBMod,
    coreExec_castEvs (heJ2.trans heSqr2) ?_, hldS2, htS2, hpS2, hpcS2, hspS2, hHighPres,
    by rw [hAAPres]; exact hModS1, by rw [hModS2, hBRead]⟩
  have hApp4 : ∀ {α : Type} {a b c d e r : List α}, a ++ (b ++ (c ++ d)) = e →
      a ++ (b ++ (c ++ (d ++ r))) = e ++ r := fun h => by rw [← h]; simp only [List.append_assoc]
  have hApp6 : ∀ {α : Type} {a b c d e f g r : List α}, a ++ (b ++ (c ++ (d ++ (e ++ f)))) = g →
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ r))))) = g ++ r := fun h => by
    rw [← h]; simp only [List.append_assoc]
  have hTop : ([(0x0c08#32, .local), (0x0c0a#32, .pop 0 z7), (0x0c0c#32, .local),
      (0x0c10#32, .local), (0x0c14#32, .local)] ++
      ([(0x0c18#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .local), (0x0c20#32, .local),
        (0x0c22#32, .local)] ++
      ([(0x0c24#32, .local), (0x0c28#32, .local), (0x0c2c#32, .local), (0x0c2e#32, .local),
        (0x0c30#32, .local)] ++
      [(0x0c34#32, .local), (0x0c36#32, .local), (0x0c38#32, .local), (0x0c3c#32, .local),
       (0x0c40#32, .local)])) : List (BitVec 32 × CommEvent)) =
      [(0x0c08#32, .local), (0x0c0a#32, .pop 0 z7)] ++
      c0LocEvs [0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20, 0x0c22, 0x0c24,
        0x0c28, 0x0c2c, 0x0c2e, 0x0c30, 0x0c34, 0x0c36, 0x0c38, 0x0c3c, 0x0c40] := rfl
  have hPush : ([(0x0d78#32, .local), (0x0d7c#32, .local), (0x0d7e#32, .local), (0x0d80#32, .local),
      (0x0d82#32, .push 2 bw0)] ++
      ([(0x0d84#32, .local), (0x0d86#32, .push 2 bw1), (0x0d88#32, .local), (0x0d8a#32,
        .push 2 bw2),
        (0x0d8c#32, .local), (0x0d8e#32, .push 2 bw3)] ++
      ([(0x0d90#32, .local), (0x0d92#32, .push 2 bw4), (0x0d94#32, .local), (0x0d96#32,
        .push 2 bw5),
        (0x0d98#32, .local), (0x0d9a#32, .push 2 bw6)] ++
      ([(0x0d9c#32, .push 2 bw7), (0x0d9e#32, .push 1 aw7), (0x0da0#32, .local),
        (0x0da2#32, .local), (0x0da4#32, .local)] ++
      ([(0x0da6#32, .local), (0x0da8#32, .local), (0x0daa#32, .local), (0x0dac#32, .local)] ++
      [(0x0dae#32, .local)])))) : List (BitVec 32 × CommEvent)) =
      c0PushBEvs [bw0, bw1, bw2, bw3, bw4, bw5, bw6, bw7] aw7 ++
      c0LocEvs [0x0da0, 0x0da2, 0x0da4, 0x0da6, 0x0da8, 0x0daa, 0x0dac, 0x0dae] := rfl
  have hSq2 : ([(0x0db0#32, .local), (0x0db2#32, .local)] ++ [(0x0db4#32, .local)] :
      List (BitVec 32 × CommEvent)) = c0LocEvs [0x0db0, 0x0db2, 0x0db4] := rfl
  simp only [List.append_assoc]
  rw [hApp4 hTop, hApp6 hPush, append_head_eq hSq2]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    List.append_assoc]
  rfl


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
