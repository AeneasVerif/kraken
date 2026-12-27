/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedFieldMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Linked `fe_mul` Instantiations for All 3 Cores (`X25519_3Bio.SharedFieldMulInst`)

Instantiates `SharedFieldMul` + `SharedReduce` for all 5 linked `MUL_WIN4` entry points across
`x25519_3core_c{0,1,2}`:
- `c0_fe_mul_spec` (`c0 @ 0x0108`, mem `a`, mem `b`)
- `c1_fe_mul_spec` (`c1 @ 0x01c4`, FIFO1 `a`, mem `b`)
- `c1_fe_mul_bfifo_spec` (`c1 @ 0x0008`, FIFO1 `a`, FIFO3 `b` stored to `a2`)
- `c2_fe_mul_spec` (`c2 @ 0x0024`, FIFO2 `a`, mem `b`)
- `c2_fe_mul_mem_spec` (`c2 @ 0x0008`, mem `a`, mem `b`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Pure Recombination & Address Helpers -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤ a.toNat)
    (hk32 : k < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32)]
  rw [show a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem addr_idx_ne {a b : BitVec 32} (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : a.toNat / 4 ≠ b.toNat / 4) : a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 := by
  intro heq; have := congrArg BitVec.toNat heq
  rw [addr_wordIdx_toNat ha, addr_wordIdx_toNat hb] at this; exact hne this

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem bv32_add32_sub32 (x : BitVec 32) : x + 32#32 + 0xffffffe0#32 = x := by grind

private theorem limbs32Val_eq_evalLimbs32 (ws : List (BitVec 32)) :
    limbs32Val ws = evalLimbs32 (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [limbs32Val, evalLimbs32, ih]

private theorem limbs32Bounded_map_toNat (ws : List (BitVec 32)) :
    Limbs32Bounded (ws.map BitVec.toNat) := by
  intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact w.isLt

private theorem feMul_recombine_val
    {a0 a1 a2 a3 a4 a5 a6 a7 o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 u4 u5 u6 u7 u8 u9 u10 u11
     t12 t13 t14 t15 : BitVec 32} {bs : List (BitVec 32)} (hbs : bs.length = 8)
    (hp1 : [o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3].map BitVec.toNat =
      win4Pass a0.toNat a1.toNat a2.toNat a3.toNat (bs.map BitVec.toNat)
        (List.replicate 8 0) 0 0 0 0)
    (hp2 : [u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15].map BitVec.toNat =
      win4Pass a4.toNat a5.toNat a6.toNat a7.toNat (bs.map BitVec.toNat)
        ([o4, o5, o6, o7, w0, w1, w2, w3].map BitVec.toNat) 0 0 0 0) :
    limbs32Val ([o0, o1, o2, o3, u4, u5, u6, u7, u8, u9, u10, u11] ++ [t12, t13, t14, t15]) =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] * limbs32Val bs := by
  rw [limbs32Val_eq_evalLimbs32, limbs32Val_eq_evalLimbs32, limbs32Val_eq_evalLimbs32]
  have hc := feMulWin4Prod_correct ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat)
    (bs.map BitVec.toNat) rfl (by simp [hbs])
    (limbs32Bounded_map_toNat _) (limbs32Bounded_map_toNat _)
  rw [← hc.2.2]
  congr 1
  unfold feMulWin4Prod
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append]
  rw [← hp1]
  simp only [List.map, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  simp only [List.map] at hp2
  rw [← hp2]
  rfl

private theorem coreExec_of_sl_eq (ci : CoreImg) (cid : CoreId) (pc n : Nat)
    (ops : List (Nat × MiniOp3 × Nat))
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hdec : ci.decodeSLBlock pc n = some ops)
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hpre : SLBlockPre3 ci cid ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 cid ops c im inVals
    CoreExec ci cid evs c im c' im' ∧ ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (ci.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc n).get hs = ops := by simp only [hdec, Option.get_some]
  have h := coreExec_of_sl ci cid pc n hload hnt hnp hpc hs (hg.symm ▸ hpre)
  simpa only [hg] using h

private theorem coreExec_cast_evs {ci : CoreImg} {cid : CoreId} {e1 e2 : List (BitVec 32 ×
    CommEvent)}
    {c0 c1 : BioCoreState} {im0 im1 : Imem} (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 := heq ▸ h

private theorem readWords_12_split (im : Imem) (sp : BitVec 32) :
    readWords im sp 12 = readWords im sp 4 ++ readWords im (sp + 16#32) 8 := by
  simp only [readWords, bv32_add_assoc_const, List.cons_append, List.nil_append]
  rfl

private theorem imemAgreeOutside_readWords {im₁ im₂ : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im₁ im₂ lo hi) {base : BitVec 32} {n : Nat}
    (hHi : base.toNat + 4 * n ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hDisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords im₂ base n = readWords im₁ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : im₂.readWord (base.extractLsb' 2 10) = im₁.readWord (base.extractLsb' 2 10) := by
      have hi0 := addr_wordIdx_toNat (a := base) (by omega)
      exact hag (base.extractLsb' 2 10) (by omega)
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    rw [h0, ih (by omega) (by omega) (by omega)]

/-! ## 2. Decode Certificates for All 5 `fe_mul` Entry Points -/

private noncomputable def c0MulProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x108, .imm .addi .x2 .x2 (-60), 4), (0x10c, .sw .x1 .x2 48, 2), (0x10e, .sw .x10 .x2 52, 2),
   (0x110, .lw .x3 .x11 8, 4), (0x114, .lw .x4 .x11 12, 4), (0x118, .sw .x11 .x2 56, 2),
   (0x11a, .lw .x8 .x11 0, 2), (0x11c, .imm .addi .x26 .x0 0, 2), (0x11e, .lw .x9 .x11 4, 2),
   (0x120, .imm .addi .x5 .x0 0, 2), (0x122, .imm .addi .x6 .x0 0, 2),
   (0x124, .imm .addi .x7 .x0 0, 2), (0x126, .imm .addi .x11 .x2 0, 4),
   (0x12a, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c0MulMidOpsA : List (Nat × MiniOp3 × Nat) :=
  [(0x2b8, .sw .x5 .x2 32, 2), (0x2ba, .sw .x6 .x2 36, 2), (0x2bc, .sw .x7 .x2 40, 2),
   (0x2be, .sw .x26 .x2 44, 2), (0x2c0, .imm .addi .x12 .x12 (-32), 2), (0x2c2, .lw .x11 .x2 56, 2)]

private noncomputable def c0MulMidOpsB : List (Nat × MiniOp3 × Nat) :=
  [(0x2c4, .lw .x8 .x11 16, 2), (0x2c6, .lw .x9 .x11 20, 2), (0x2c8, .lw .x3 .x11 24, 4),
   (0x2cc, .lw .x4 .x11 28, 4), (0x2d0, .imm .addi .x5 .x0 0, 2), (0x2d2, .imm .addi .x6 .x0 0, 2),
   (0x2d4, .imm .addi .x7 .x0 0, 2), (0x2d6, .imm .addi .x26 .x0 0, 2),
   (0x2d8, .imm .addi .x11 .x2 16, 2), (0x2da, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c1MulProOps (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .imm .addi .x2 .x2 (-56), 4), (pc + 4, .sw .x1 .x2 48, 2), (pc + 6, .sw .x10 .x2 52, 2),
   (pc + 8, .fifoPop .x8 1, 2), (pc + 10, .fifoPop .x9 1, 2), (pc + 12, .fifoPop .x3 1, 2),
   (pc + 14, .fifoPop .x4 1, 2), (pc + 16, .imm .addi .x5 .x0 0, 2),
   (pc + 18, .imm .addi .x6 .x0 0, 2), (pc + 20, .imm .addi .x7 .x0 0, 2),
   (pc + 22, .imm .addi .x26 .x0 0, 2), (pc + 24, .bin .add .x11 .x0 .x2, 2),
   (pc + 26, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c1MulMidOps : List (Nat × MiniOp3 × Nat) :=
  [(0x36c, .sw .x5 .x2 32, 2), (0x36e, .sw .x6 .x2 36, 2), (0x370, .sw .x7 .x2 40, 2),
   (0x372, .sw .x26 .x2 44, 2), (0x374, .imm .addi .x12 .x12 (-32), 2),
   (0x376, .fifoPop .x8 1, 2), (0x378, .fifoPop .x9 1, 2), (0x37a, .fifoPop .x3 1, 2),
   (0x37c, .fifoPop .x4 1, 2), (0x37e, .imm .addi .x5 .x0 0, 2), (0x380, .imm .addi .x6 .x0 0, 2),
   (0x382, .imm .addi .x7 .x0 0, 2), (0x384, .imm .addi .x26 .x0 0, 2),
   (0x386, .imm .addi .x11 .x2 16, 2), (0x388, .imm .addi .x10 .x0 2, 2), (0x38a, .nop, 2)]

private noncomputable def c2MulMemProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x008, .imm .addi .x2 .x2 (-60), 4), (0x00c, .sw .x1 .x2 48, 2), (0x00e, .sw .x10 .x2 52, 2),
   (0x010, .sw .x11 .x2 56, 4), (0x014, .lw .x8 .x11 0, 2), (0x016, .lw .x9 .x11 4, 2),
   (0x018, .lw .x3 .x11 8, 4), (0x01c, .lw .x4 .x11 12, 4)]

private noncomputable def c2MulFifoProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x024, .imm .addi .x2 .x2 (-60), 4), (0x028, .sw .x1 .x2 48, 2), (0x02a, .sw .x10 .x2 52, 2),
   (0x02c, .sw .x0 .x2 56, 2), (0x02e, .fifoPop .x8 2, 2), (0x030, .fifoPop .x9 2, 2),
   (0x032, .fifoPop .x3 2, 2), (0x034, .fifoPop .x4 2, 2)]

private noncomputable def c2MulP1InitOps : List (Nat × MiniOp3 × Nat) :=
  [(0x036, .imm .addi .x5 .x0 0, 2), (0x038, .imm .addi .x6 .x0 0, 2),
   (0x03a, .imm .addi .x7 .x0 0, 2), (0x03c, .imm .addi .x26 .x0 0, 2),
   (0x03e, .bin .add .x11 .x0 .x2, 2), (0x040, .imm .addi .x10 .x0 2, 2), (0x042, .nop, 2)]

private noncomputable def c2MulMidPreOps : List (Nat × MiniOp3 × Nat) :=
  [(0x1d0, .sw .x5 .x2 32, 2), (0x1d2, .sw .x6 .x2 36, 2), (0x1d4, .sw .x7 .x2 40, 2),
   (0x1d6, .sw .x26 .x2 44, 2), (0x1d8, .imm .addi .x12 .x12 (-32), 2), (0x1da, .nop, 2),
   (0x1dc, .lw .x11 .x2 56, 2)]

private noncomputable def c2MulMidMemOps : List (Nat × MiniOp3 × Nat) :=
  [(0x1e0, .lw .x8 .x11 16, 2), (0x1e2, .lw .x9 .x11 20, 2),
   (0x1e4, .lw .x3 .x11 24, 4), (0x1e8, .lw .x4 .x11 28, 4)]

private noncomputable def c2MulMidFifoOps : List (Nat × MiniOp3 × Nat) :=
  [(0x1ee, .fifoPop .x8 2, 2), (0x1f0, .fifoPop .x9 2, 2),
   (0x1f2, .fifoPop .x3 2, 2), (0x1f4, .fifoPop .x4 2, 2)]

private noncomputable def c2MulP2InitOps : List (Nat × MiniOp3 × Nat) :=
  [(0x1f6, .imm .addi .x5 .x0 0, 2), (0x1f8, .imm .addi .x6 .x0 0, 2),
   (0x1fa, .imm .addi .x7 .x0 0, 2), (0x1fc, .imm .addi .x26 .x0 0, 2),
   (0x1fe, .imm .addi .x11 .x2 16, 2), (0x200, .imm .addi .x10 .x0 2, 2), (0x202, .nop, 2)]

private theorem c0_p1_chk : P1LoopDecOk c0Img 0x012c :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

private theorem c0_p2_chk : P2LoopDecOk c0Img 0x02dc :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

private theorem c1_bfifo_chk : P1BfifoLoopDecOk c1Img 0x0024 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

private theorem c1_p1_chk : P1LoopDecOk c1Img 0x01e0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

private theorem c1_p2_chk : P2LoopDecOk c1Img 0x038c :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

private theorem c2_p1_chk : P1LoopDecOk c2Img 0x0044 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

private theorem c2_p2_chk : P2LoopDecOk c2Img 0x0204 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

@[expose] public section

def c0FeMulEvs : List (BitVec 32 × CommEvent) :=
  ([0x108, 0x10c, 0x10e, 0x110, 0x114, 0x118, 0x11a, 0x11c, 0x11e, 0x120, 0x122, 0x124, 0x126,
    0x12a].map fun a => (BitVec.ofNat 32 a, .local)) ++
  p1LoopEvs 0x012c ++
  ([0x2b8, 0x2ba, 0x2bc, 0x2be, 0x2c0, 0x2c2, 0x2c4, 0x2c6, 0x2c8, 0x2cc, 0x2d0, 0x2d2, 0x2d4,
    0x2d6, 0x2d8, 0x2da].map fun a => (BitVec.ofNat 32 a, .local)) ++
  p2LoopEpiEvs 0x02dc ++ reduce512Evs 0x0494

def c1FeMulEvs (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x1c4#32, .local), (0x1c8#32, .local), (0x1ca#32, .local),
   (0x1cc#32, .pop 1 a0), (0x1ce#32, .pop 1 a1), (0x1d0#32, .pop 1 a2), (0x1d2#32, .pop 1 a3),
   (0x1d4#32, .local), (0x1d6#32, .local), (0x1d8#32, .local), (0x1da#32, .local),
   (0x1dc#32, .local), (0x1de#32, .local)] ++
  p1LoopEvs 0x01e0 ++
  [(0x36c#32, .local), (0x36e#32, .local), (0x370#32, .local), (0x372#32, .local),
   (0x374#32, .local),
   (0x376#32, .pop 1 a4), (0x378#32, .pop 1 a5), (0x37a#32, .pop 1 a6), (0x37c#32, .pop 1 a7),
   (0x37e#32, .local), (0x380#32, .local), (0x382#32, .local), (0x384#32, .local),
   (0x386#32, .local), (0x388#32, .local), (0x38a#32, .local)] ++
  p2LoopEpiEvs 0x038c ++ reduce512Evs 0x0544

def c1FeMulBfifoEvs (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32) :
    List (BitVec 32 × CommEvent) :=
  [(0x008#32, .local), (0x00c#32, .local), (0x00e#32, .local),
   (0x010#32, .pop 1 a0), (0x012#32, .pop 1 a1), (0x014#32, .pop 1 a2), (0x016#32, .pop 1 a3),
   (0x018#32, .local), (0x01a#32, .local), (0x01c#32, .local), (0x01e#32, .local),
   (0x020#32, .local), (0x022#32, .local)] ++
  p1BfifoLoopEvs 0x0024 b0 b1 b2 b3 b4 b5 b6 b7 ++
  [(0x1c0#32, .local)] ++
  [(0x36c#32, .local), (0x36e#32, .local), (0x370#32, .local), (0x372#32, .local),
   (0x374#32, .local),
   (0x376#32, .pop 1 a4), (0x378#32, .pop 1 a5), (0x37a#32, .pop 1 a6), (0x37c#32, .pop 1 a7),
   (0x37e#32, .local), (0x380#32, .local), (0x382#32, .local), (0x384#32, .local),
   (0x386#32, .local), (0x388#32, .local), (0x38a#32, .local)] ++
  p2LoopEpiEvs 0x038c ++ reduce512Evs 0x0544

def c2FeMulEvs (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  [(0x024#32, .local), (0x028#32, .local), (0x02a#32, .local), (0x02c#32, .local),
   (0x02e#32, .pop 2 a0), (0x030#32, .pop 2 a1), (0x032#32, .pop 2 a2), (0x034#32, .pop 2 a3),
   (0x036#32, .local), (0x038#32, .local), (0x03a#32, .local), (0x03c#32, .local),
   (0x03e#32, .local), (0x040#32, .local), (0x042#32, .local)] ++
  p1LoopEvs 0x0044 ++
  [(0x1d0#32, .local), (0x1d2#32, .local), (0x1d4#32, .local), (0x1d6#32, .local),
   (0x1d8#32, .local), (0x1da#32, .local), (0x1dc#32, .local), (0x1de#32, .local),
   (0x1ee#32, .pop 2 a4), (0x1f0#32, .pop 2 a5), (0x1f2#32, .pop 2 a6), (0x1f4#32, .pop 2 a7),
   (0x1f6#32, .local), (0x1f8#32, .local), (0x1fa#32, .local), (0x1fc#32, .local),
   (0x1fe#32, .local), (0x200#32, .local), (0x202#32, .local)] ++
  p2LoopEpiEvs 0x0204 ++ reduce512Evs 0x03bc

def c2FeMulMemEvs : List (BitVec 32 × CommEvent) :=
  ([0x008, 0x00c, 0x00e, 0x010, 0x014, 0x016, 0x018, 0x01c, 0x020,
    0x036, 0x038, 0x03a, 0x03c, 0x03e, 0x040, 0x042].map fun a => (BitVec.ofNat 32 a, .local)) ++
  p1LoopEvs 0x0044 ++
  ([0x1d0, 0x1d2, 0x1d4, 0x1d6, 0x1d8, 0x1da, 0x1dc, 0x1de,
    0x1e0, 0x1e2, 0x1e4, 0x1e8, 0x1ec,
    0x1f6, 0x1f8, 0x1fa, 0x1fc, 0x1fe, 0x200, 0x202].map fun a => (BitVec.ofNat 32 a, .local)) ++
  p2LoopEpiEvs 0x0204 ++ reduce512Evs 0x03bc

end

/-! ## 3. Shared Pass-2 + `.Lreduce512` Tail & All 5 Entry-Point Specs -/

private theorem readWords_4_eq (im : Imem) (b : BitVec 32) :
    readWords im b 4 =
      [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]; rfl

private theorem readWords_8_eq (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10), im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10), im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]; rfl

private theorem c0_pro_dec : c0Img.decodeSLBlock 0x0108 14 = some c0MulProOps := by decide
private theorem c0_midA_dec : c0Img.decodeSLBlock 0x02b8 6 = some c0MulMidOpsA := by decide
private theorem c0_midB_dec : c0Img.decodeSLBlock 0x02c4 10 = some c0MulMidOpsB := by decide
private theorem c1_bfifo_pro_dec : c1Img.decodeSLBlock 0x0008 13 = some (c1MulProOps 0x0008) := by
  decide
private theorem c1_pro_dec : c1Img.decodeSLBlock 0x01c4 13 = some (c1MulProOps 0x01c4) := by decide
private theorem c1_mid_dec : c1Img.decodeSLBlock 0x036c 16 = some c1MulMidOps := by decide
private theorem c1_bfifo_jal_chk : c1Img.checkJalAt 0x01c0 .x0 428 2 = true := by decide
private theorem c2_mem_pro_dec : c2Img.decodeSLBlock 0x0008 8 = some c2MulMemProOps := by decide
private theorem c2_mem_jal_chk : c2Img.checkJalAt 0x0020 .x0 22 2 = true := by decide
private theorem c2_fifo_pro_dec : c2Img.decodeSLBlock 0x0024 8 = some c2MulFifoProOps := by decide
private theorem c2_p1init_dec : c2Img.decodeSLBlock 0x0036 7 = some c2MulP1InitOps := by decide
private theorem c2_midpre_dec : c2Img.decodeSLBlock 0x01d0 7 = some c2MulMidPreOps := by decide
private theorem c2_midbeq_chk : c2Img.checkBranchAt 0x01de 0 .x11 .x0 16 2 = true := by decide
private theorem c2_midmem_dec : c2Img.decodeSLBlock 0x01e0 4 = some c2MulMidMemOps := by decide
private theorem c2_midjal_chk : c2Img.checkJalAt 0x01ec .x0 10 2 = true := by decide
private theorem c2_midfifo_dec : c2Img.decodeSLBlock 0x01ee 4 = some c2MulMidFifoOps := by decide
private theorem c2_p2init_dec : c2Img.decodeSLBlock 0x01f6 7 = some c2MulP2InitOps := by decide

private def write8Words (im : Imem) (sp o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32) : Imem :=
  (((((((im.writeWord (sp.extractLsb' 2 10) o0).writeWord ((sp +
    4#32).extractLsb' 2 10) o1).writeWord
    ((sp + 8#32).extractLsb' 2 10) o2).writeWord ((sp + 12#32).extractLsb' 2 10) o3).writeWord
    ((sp + 16#32).extractLsb' 2 10) o4).writeWord ((sp + 20#32).extractLsb' 2 10) o5).writeWord
    ((sp + 24#32).extractLsb' 2 10) o6).writeWord ((sp + 28#32).extractLsb' 2 10) o7

private def write4HiWords (im : Imem) (sp w0 w1 w2 w3 : BitVec 32) : Imem :=
  (((im.writeWord ((sp + 32#32).extractLsb' 2 10) w0).writeWord ((sp +
    36#32).extractLsb' 2 10) w1).writeWord
    ((sp + 40#32).extractLsb' 2 10) w2).writeWord ((sp + 44#32).extractLsb' 2 10) w3

private theorem c0_mul_mid_exec {im : Imem} {ra sp' x3 x4 w0 w1 w2 x8 x9 x10 x11 bPtr aPtr
    x13 x14 x15 w3 em : BitVec 32}
    (hload : c0Img.Loaded im)
    (hfrStk : ∀ k, k ≤ 56 → k % 4 = 0 → c0Img.isStackAddr (sp' + BitVec.ofNat 32 k))
    (haLoc : ∀ k, k ≤ 28 → k % 4 = 0 → isLocalWordAddr (aPtr + BitVec.ofNat 32 k))
    (h56 : (write4HiWords im sp' w0 w1 w2 w3).readWord ((sp' + 56#32).extractLsb' 2 10) = aPtr) :
    let imMid := write4HiWords im sp' w0 w1 w2 w3
    CoreExec c0Img 0
      (([0x2b8, 0x2ba, 0x2bc, 0x2be, 0x2c0, 0x2c2, 0x2c4, 0x2c6, 0x2c8, 0x2cc, 0x2d0, 0x2d2,
        0x2d4, 0x2d6, 0x2d8, 0x2da].map fun a => (BitVec.ofNat 32 a, .local)))
      ⟨0x02b8#32, ⟨ra, sp', x3, x4, w0, w1, w2, x8, x9, x10, x11, bPtr + 32#32, x13, x14, x15⟩,
        w3, em, false, none⟩ im
      ⟨0x02dc#32, ⟨ra, sp', imMid.readWord ((aPtr + 24#32).extractLsb' 2 10),
        imMid.readWord ((aPtr + 28#32).extractLsb' 2 10), 0#32, 0#32, 0#32,
        imMid.readWord ((aPtr + 16#32).extractLsb' 2 10),
        imMid.readWord ((aPtr + 20#32).extractLsb' 2 10), 2#32, sp' + 16#32, bPtr, x13, x14, x15⟩,
        0#32, em, false, none⟩ imMid ∧
    c0Img.Loaded imMid := by
  have hpA : SLBlockPre3 c0Img 0 c0MulMidOpsA
      ⟨0x02b8#32, ⟨ra, sp', x3, x4, w0, w1, w2, x8, x9, x10, x11, bPtr + 32#32, x13, x14, x15⟩,
        w3, em, false, none⟩ im [] := by
    dsimp only [c0MulMidOpsA, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
      show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
      show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
      show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
      show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl]
    exact ⟨hfrStk 32 (by omega) rfl, hfrStk 36 (by omega) rfl, hfrStk 40 (by omega) rfl,
      hfrStk 44 (by omega) rfl, trivial, c0Img.isStackAddr_to_local (hfrStk 56 (by omega) rfl),
      trivial⟩
  obtain ⟨heA, hldMid, _, _⟩ := coreExec_of_sl_eq c0Img 0 0x02b8 6 c0MulMidOpsA c0_midA_dec
    hload rfl rfl rfl hpA
  dsimp only [c0MulMidOpsA, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA hldMid
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
    show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
    show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    show (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 from rfl,
    bv32_add32_sub32 bPtr] at heA hldMid
  have hpcA : (0x02b8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x02c4#32 := by
    decide
  rw [hpcA] at heA
  dsimp only [write4HiWords] at h56
  rw [h56] at heA
  let imMid := write4HiWords im sp' w0 w1 w2 w3
  have hpB : SLBlockPre3 c0Img 0 c0MulMidOpsB
      ⟨0x02c4#32, ⟨ra, sp', x3, x4, w0, w1, w2, x8, x9, x10, aPtr, bPtr, x13, x14, x15⟩,
        w3, em, false, none⟩ imMid [] := by
    dsimp only [c0MulMidOpsB, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
      show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
      show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
      show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
    exact ⟨haLoc 16 (by omega) rfl, haLoc 20 (by omega) rfl, haLoc 24 (by omega) rfl,
      haLoc 28 (by omega) rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨heB, _, _, _⟩ := coreExec_of_sl_eq c0Img 0 0x02c4 10 c0MulMidOpsB c0_midB_dec
    hldMid rfl rfl rfl hpB
  dsimp only [c0MulMidOpsB, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heB
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl, BitVec.zero_add] at heB
  have hpcB : (0x02c4#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 = 0x02dc#32 := by decide
  rw [hpcB] at heB
  exact ⟨coreExec_cast_evs (heA.trans heB) (by decide), hldMid⟩

private theorem c1_mul_mid_exec {im : Imem} {ra sp' x3 x4 w0 w1 w2 x8 x9 x10 x11 bPtr
    x13 x14 x15 w3 em a4 a5 a6 a7 : BitVec 32}
    (hload : c1Img.Loaded im)
    (hfrStk : ∀ k, k ≤ 52 → k % 4 = 0 → c1Img.isStackAddr (sp' + BitVec.ofNat 32 k)) :
    let imMid := write4HiWords im sp' w0 w1 w2 w3
    CoreExec c1Img 1
      [(0x36c#32, .local), (0x36e#32, .local), (0x370#32, .local), (0x372#32, .local),
       (0x374#32, .local), (0x376#32, .pop 1 a4), (0x378#32, .pop 1 a5),
       (0x37a#32, .pop 1 a6), (0x37c#32, .pop 1 a7), (0x37e#32, .local), (0x380#32, .local),
       (0x382#32, .local), (0x384#32, .local), (0x386#32, .local), (0x388#32, .local),
       (0x38a#32, .local)]
      ⟨0x036c#32, ⟨ra, sp', x3, x4, w0, w1, w2, x8, x9, x10, x11, bPtr + 32#32, x13, x14, x15⟩,
        w3, em, false, none⟩ im
      ⟨0x038c#32, ⟨ra, sp', a6, a7, 0#32, 0#32, 0#32, a4, a5, 2#32, sp' + 16#32, bPtr,
        x13, x14, x15⟩, 0#32, em, false, none⟩ imMid ∧
    c1Img.Loaded imMid := by
  have hpM : SLBlockPre3 c1Img 1 c1MulMidOps
      ⟨0x036c#32, ⟨ra, sp', x3, x4, w0, w1, w2, x8, x9, x10, x11, bPtr + 32#32, x13, x14, x15⟩,
        w3, em, false, none⟩ im [a4, a5, a6, a7] := by
    dsimp only [c1MulMidOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set, List.tail_cons]
    rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
      show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
      show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
      show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl]
    exact ⟨hfrStk 32 (by omega) rfl, hfrStk 36 (by omega) rfl, hfrStk 40 (by omega) rfl,
      hfrStk 44 (by omega) rfl, trivial, by simp, by simp, by simp, by simp,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨heMid, hldMid, _, _⟩ := coreExec_of_sl_eq c1Img 1 0x036c 16 c1MulMidOps c1_mid_dec
    hload rfl rfl rfl hpM
  dsimp only [c1MulMidOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at heMid hldMid
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
    show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
    show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
    show (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 from rfl,
    bv32_add32_sub32 bPtr, BitVec.zero_add] at heMid hldMid
  have hpcMid : (0x036c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x038c#32 := by decide
  rw [hpcMid] at heMid
  exact ⟨heMid, hldMid⟩

private theorem sp_off_ne {sp : BitVec 32} (hHi : sp.toNat + 48 ≤ 0x1000) (hAl : sp.toNat % 4 = 0)
    {k1 k2 : Nat} (h1 : k1 < 48) (h2 : k2 < 48) (m1 : k1 % 4 = 0) (m2 : k2 % 4 = 0)
    (hne : k1 ≠ k2) :
    (sp + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (sp + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
  addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
    (by rw [addr_add_toNat (by omega)]; omega)
    (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)

private theorem write4Hi_read4 (im : Imem) (sp w0 w1 w2 w3 : BitVec 32)
    (hHi : sp.toNat + 48 ≤ 0x1000) (hAl : sp.toNat % 4 = 0) :
    readWords (write4HiWords im sp w0 w1 w2 w3) (sp + 32#32) 4 = [w0, w1, w2, w3] := by
  rw [readWords_4_eq]
  simp only [bv32_add_assoc_const, write4HiWords,
    show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
    show (32#32 : BitVec 32) + 8#32 = 40#32 from rfl,
    show (32#32 : BitVec 32) + 12#32 = 44#32 from rfl]
  have hne : ∀ k1 k2, k1 < 48 → k2 < 48 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (sp + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (sp + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
    fun _ _ h1 h2 m1 m2 hn => sp_off_ne hHi hAl h1 h2 m1 m2 hn
  repeat (first
    | rw [WordMem.readWord_writeWord_same]
    | rw [WordMem.readWord_writeWord_ne _ (hne _ _ (by decide) (by decide) rfl rfl (by decide))])

private theorem write8_readLo4 (im : Imem) (sp o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (hHi : sp.toNat + 48 ≤ 0x1000) (hAl : sp.toNat % 4 = 0) :
    readWords (write8Words im sp o0 o1 o2 o3 o4 o5 o6 o7) sp 4 = [o0, o1, o2, o3] := by
  rw [readWords_4_eq]
  simp only [write8Words, show sp.extractLsb' 2 10 = (sp + BitVec.ofNat 32 0).extractLsb' 2 10 by
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]]
  have hne : ∀ k1 k2, k1 < 48 → k2 < 48 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (sp + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (sp + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
    fun _ _ h1 h2 m1 m2 hn => sp_off_ne hHi hAl h1 h2 m1 m2 hn
  repeat (first
    | rw [WordMem.readWord_writeWord_same]
    | rw [WordMem.readWord_writeWord_ne _ (hne _ _ (by decide) (by decide) rfl rfl (by decide))])

private theorem write8_readHi4 (im : Imem) (sp o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (hHi : sp.toNat + 48 ≤ 0x1000) (hAl : sp.toNat % 4 = 0) :
    readWords (write8Words im sp o0 o1 o2 o3 o4 o5 o6 o7) (sp + 16#32) 4 = [o4, o5, o6, o7] := by
  rw [readWords_4_eq]
  simp only [bv32_add_assoc_const, write8Words,
    show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl]
  have hne : ∀ k1 k2, k1 < 48 → k2 < 48 → k1 % 4 = 0 → k2 % 4 = 0 → k1 ≠ k2 →
      (sp + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (sp + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
    fun _ _ h1 h2 m1 m2 hn => sp_off_ne hHi hAl h1 h2 m1 m2 hn
  repeat (first
    | rw [WordMem.readWord_writeWord_same]
    | rw [WordMem.readWord_writeWord_ne _ (hne _ _ (by decide) (by decide) rfl rfl (by decide))])

private theorem readWords_8_split4 (im : Imem) (b : BitVec 32) :
    readWords im b 8 = readWords im b 4 ++ readWords im (b + 16#32) 4 := by
  simp only [readWords, bv32_add_assoc_const, List.cons_append, List.nil_append]; rfl

private theorem write4Hi_write8_readHi8 (im : Imem) (sp o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 :
    BitVec 32)
    (hHi : sp.toNat + 48 ≤ 0x1000) (hAl : sp.toNat % 4 = 0)
    (h4 : imemAgreeOutside (write8Words im sp o0 o1 o2 o3 o4 o5 o6 o7)
      (write4HiWords (write8Words im sp o0 o1 o2 o3 o4 o5 o6 o7) sp w0 w1 w2 w3)
      (sp.toNat / 4 + 8) (sp.toNat / 4 + 12)) :
    readWords (write4HiWords (write8Words im sp o0 o1 o2 o3 o4 o5 o6 o7) sp w0 w1 w2 w3)
      (sp + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] := by
  rw [readWords_8_split4, bv32_add_assoc_const, show (16#32 : BitVec 32) + 16#32 = 32#32 from rfl,
    imemAgreeOutside_readWords h4 (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega)
      (Or.inl (by rw [addr_add_toNat (by omega)]; omega)),
    write8_readHi4 im sp o0 o1 o2 o3 o4 o5 o6 o7 hHi hAl,
    write4Hi_read4 _ sp w0 w1 w2 w3 hHi hAl]
  rfl

private theorem imem_write4_agreeOutside {im : Imem} {sp w0 w1 w2 w3 : BitVec 32}
    (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0) :
    imemAgreeOutside im
      ((((im.writeWord ((sp + 32#32).extractLsb' 2 10) w0).writeWord
        ((sp + 36#32).extractLsb' 2 10) w1).writeWord
        ((sp + 40#32).extractLsb' 2 10) w2).writeWord
        ((sp + 44#32).extractLsb' 2 10) w3) (sp.toNat / 4 + 8) (sp.toNat / 4 + 12) := by
  have hR : ∀ k, 32 ≤ k → k ≤ 44 → k % 4 = 0 →
      sp.toNat / 4 + 8 ≤ ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
      ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp.toNat / 4 + 12 := by
    intro k h1 h2 hm
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
    omega
  exact
    (imemAgreeOutside_writeWord (hR 32 (by omega) (by omega) rfl).1 (hR 32 (by omega) (by omega)
      rfl).2 w0).trans <|
    (imemAgreeOutside_writeWord (hR 36 (by omega) (by omega) rfl).1 (hR 36 (by omega) (by omega)
      rfl).2 w1).trans <|
    (imemAgreeOutside_writeWord (hR 40 (by omega) (by omega) rfl).1 (hR 40 (by omega) (by omega)
      rfl).2 w2).trans <|
    imemAgreeOutside_writeWord (hR 44 (by omega) (by omega) rfl).1 (hR 44 (by omega) (by omega)
      rfl).2 w3

private theorem imem_write8_agreeOutside {im : Imem} {sp o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32}
    (hspHi : sp.toNat + 32 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0) :
    imemAgreeOutside im
      ((((((((im.writeWord (sp.extractLsb' 2 10) o0).writeWord
        ((sp + 4#32).extractLsb' 2 10) o1).writeWord
        ((sp + 8#32).extractLsb' 2 10) o2).writeWord
        ((sp + 12#32).extractLsb' 2 10) o3).writeWord
        ((sp + 16#32).extractLsb' 2 10) o4).writeWord
        ((sp + 20#32).extractLsb' 2 10) o5).writeWord
        ((sp + 24#32).extractLsb' 2 10) o6).writeWord
        ((sp + 28#32).extractLsb' 2 10) o7) (sp.toNat / 4) (sp.toNat / 4 + 8) := by
  have hR : ∀ k, k ≤ 28 → k % 4 = 0 →
      sp.toNat / 4 ≤ ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
      ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp.toNat / 4 + 8 := by
    intro k hk hm
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
    omega
  have h0 := hR 0 (by omega) rfl; simp only [BitVec.add_zero] at h0
  exact
    (imemAgreeOutside_writeWord h0.1 h0.2 o0).trans <|
    (imemAgreeOutside_writeWord (hR 4 (by omega) rfl).1 (hR 4 (by omega) rfl).2 o1).trans <|
    (imemAgreeOutside_writeWord (hR 8 (by omega) rfl).1 (hR 8 (by omega) rfl).2 o2).trans <|
    (imemAgreeOutside_writeWord (hR 12 (by omega) rfl).1 (hR 12 (by omega) rfl).2 o3).trans <|
    (imemAgreeOutside_writeWord (hR 16 (by omega) rfl).1 (hR 16 (by omega) rfl).2 o4).trans <|
    (imemAgreeOutside_writeWord (hR 20 (by omega) rfl).1 (hR 20 (by omega) rfl).2 o5).trans <|
    (imemAgreeOutside_writeWord (hR 24 (by omega) rfl).1 (hR 24 (by omega) rfl).2 o6).trans <|
    imemAgreeOutside_writeWord (hR 28 (by omega) rfl).1 (hR 28 (by omega) rfl).2 o7

private theorem imemAgreeOutside_widen {im₁ im₂ : Imem} {lo hi lo' hi' : Nat}
    (h : imemAgreeOutside im₁ im₂ lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    imemAgreeOutside im₁ im₂ lo' hi' :=
  fun idx hOut => h idx (by omega)

private theorem imemAgreeOutside_combine2 {im₀ im₁ im₂ : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : imemAgreeOutside im₀ im₁ lo1 hi1) (h2 : imemAgreeOutside im₁ im₂ lo2 hi2) :
    ∀ idx : BitVec 10,
      (idx.toNat < lo1 ∨ hi1 ≤ idx.toNat) → (idx.toNat < lo2 ∨ hi2 ≤ idx.toNat) →
      im₂.readWord idx = im₀.readWord idx :=
  fun idx hA hB => (h2 idx hB).trans (h1 idx hA)

public section

/-- **Core 0 `fe_mul` (`0x0108`, mem `a`, mem `b`, 60 B stack frame):**
Computes `out = (a * b) mod p25519`, preserves all RAM outside `[sp - 60, sp)` and `[out, out +
32)`,
keeps `a2 = out[7]`, restores `sp`, and returns to `ra`. -/
theorem c0_fe_mul_spec {c : BioCoreState} {im : Imem} {sp out aPtr bPtr : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0108#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha1 : c.regs.X11 = aPtr) (ha2 : c.regs.X12 = bPtr)
    (hspLo : 0x0F30 + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (haLo : sp.toNat ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haAl : aPtr.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c0Img 0 c0FeMulEvs c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val (readWords im aPtr 8) * limbs32Val (readWords im bPtr 8)) % p25519 := by
  rcases c with ⟨pc0, ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha1 ha2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x11; subst x12
  let sp' := sp + (-60 : Int64).toBitVec.setWidth 32
  have hsp'N : sp'.toNat = sp.toNat - 60 := by
    dsimp only [sp']
    rw [show (-60 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 60) from rfl]
    exact addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Back : sp' + 60#32 = sp := by
    apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega), hsp'N]; omega
  have hfrStk : ∀ k, k ≤ 56 → k % 4 = 0 → c0Img.isStackAddr (sp' + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; change 4 * 972 ≤ _; omega,
     by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have haLoc : ∀ k, k ≤ 28 → k % 4 = 0 → isLocalWordAddr (aPtr + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  -- 1. Prologue (14 insns at 0x0108)
  have hpP : SLBlockPre3 c0Img 0 c0MulProOps
      ⟨0x0108#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, aPtr, bPtr, x13, x14, x15⟩,
        gm, em, false, none⟩ im [] := by
    dsimp only [c0MulProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, hfrStk 48 (by omega) rfl, hfrStk 52 (by omega) rfl,
      haLoc 8 (by omega) rfl, haLoc 12 (by omega) rfl, hfrStk 56 (by omega) rfl,
      haLoc 0 (by omega) rfl, trivial, haLoc 4 (by omega) rfl,
      trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hePro, hldPro, _, _⟩ := coreExec_of_sl_eq c0Img 0 0x0108 14 c0MulProOps c0_pro_dec
    hload rfl rfl rfl hpP
  dsimp only [c0MulProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at hePro hldPro
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    BitVec.zero_add, BitVec.add_zero] at hePro hldPro
  have hpcPro : 0x0108#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 4#32 + 2#32 = 0x012c#32 := by decide
  rw [hpcPro] at hePro
  have hePro' := coreExec_cast_evs hePro (e2 := ([0x108, 0x10c, 0x10e, 0x110, 0x114, 0x118,
    0x11a, 0x11c, 0x11e, 0x120, 0x122, 0x124, 0x126, 0x12a].map fun a => (BitVec.ofNat 32 a,
      .local)))
    (by decide)
  let imPro := ((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out).writeWord ((sp' + 56#32).extractLsb' 2 10) aPtr
  have hProAg : imemAgreeOutside im imPro (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 15) := by
    have hR : ∀ k, 48 ≤ k → k ≤ 56 → k % 4 = 0 →
        sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 15 := by
      intro k h1 h2 hm
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    exact
      (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by omega)
        rfl).2 ra).trans <|
      (imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
        rfl).2 out).trans <|
      imemAgreeOutside_writeWord (hR 56 (by omega) (by omega) rfl).1 (hR 56 (by omega) (by omega)
        rfl).2 aPtr
  have hProA : readWords imPro aPtr 8 = readWords im aPtr 8 :=
    imemAgreeOutside_readWords hProAg haHi haAl (Or.inr (by omega))
  have hProB : readWords imPro bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hProAg hbHi hbAl (Or.inr (by omega))
  have hProA0 : (((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out).writeWord ((sp' + 56#32).extractLsb' 2 10)
      aPtr).readWord (aPtr.extractLsb' 2 10) = im.readWord (aPtr.extractLsb' 2 10) := by
    have := congrArg (·.getD 0 0#32) hProA; simpa [readWords] using this
  have hProA1 : (((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out).writeWord ((sp' + 56#32).extractLsb' 2 10)
      aPtr).readWord ((aPtr + 4#32).extractLsb' 2 10) = im.readWord ((aPtr +
        4#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 1 0#32) hProA; simpa [readWords] using this
  have hProA2 : ((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out).readWord ((aPtr + 8#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 8#32).extractLsb' 2 10) := by
    let im2 := (im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out
    have hAg2 : imemAgreeOutside im im2 (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 15) := by
      have hR : ∀ k, 48 ≤ k → k ≤ 56 → k % 4 = 0 →
          sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
          ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 15 := by
        intro k h1 h2 hm
        rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
          addr_add_toNat (by omega)]
        omega
      exact
        (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by
          omega) rfl).2 ra).trans <|
        imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
          rfl).2 out
    exact hAg2 _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega))
  have hProA3 : ((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out).readWord ((aPtr + 12#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 12#32).extractLsb' 2 10) := by
    let im2 := (im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
      ((sp' + 52#32).extractLsb' 2 10) out
    have hAg2 : imemAgreeOutside im im2 (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 15) := by
      have hR : ∀ k, 48 ≤ k → k ≤ 56 → k % 4 = 0 →
          sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
          ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 15 := by
        intro k h1 h2 hm
        rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
          addr_add_toNat (by omega)]
        omega
      exact
        (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by
          omega) rfl).2 ra).trans <|
        imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
          rfl).2 out
    exact hAg2 _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega))
  rw [hProA0, hProA1, hProA2, hProA3] at hePro'
  -- 2. Pass 1 loop (0x012c -> 0x02b8)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, sP1, heP1, hldP1, htrP1, hpwP1, hpcP1,
    h2P1, h5P1, h6P1, h7P1, h12P1, hgmP1, hmP1⟩ :=
    p1Loop_exec c0Img 0 c0_p1_chk (im := imPro)
      (ra := ra) (sp := sp') (a2 := im.readWord ((aPtr + 8#32).extractLsb' 2 10))
      (a3 := im.readWord ((aPtr + 12#32).extractLsb' 2 10))
      (a0 := im.readWord (aPtr.extractLsb' 2 10))
      (a1 := im.readWord ((aPtr + 4#32).extractLsb' 2 10))
      (bPtr := bPtr) (x13 := x13) (x14 := x14) (x15 := x15) (em := em)
      hldPro hbHi hbAl (by change 4 * 972 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hProB] at hmP1
  let imP1 := write8Words imPro sp' o0 o1 o2 o3 o4 o5 o6 o7
  have hP1Ag : imemAgreeOutside imPro imP1 (sp'.toNat / 4) (sp'.toNat / 4 + 8) :=
    imem_write8_agreeOutside (by omega) (by omega)
  rcases sP1 with ⟨_, ⟨ra1, _, x3_1, x4_1, _, _, _, x8_1, x9_1, x10_1, x11_1, _, x13_1, x14_1,
    x15_1⟩,
    _, em1, _, _⟩
  dsimp only at htrP1 hpwP1 hpcP1 h2P1 h5P1 h6P1 h7P1 h12P1 hgmP1
  rcases htrP1 with rfl; rcases hpwP1 with rfl; rcases hpcP1 with rfl; rcases h2P1.symm with rfl
  rcases h5P1.symm with rfl; rcases h6P1.symm with rfl; rcases h7P1.symm with rfl
  rcases h12P1 with rfl; rcases hgmP1.symm with rfl
  -- 3. Mid section (16 insns at 0x02b8 -> 0x02dc)
  have hP1Save : ∀ k, (k = 48 ∨ k = 52 ∨ k = 56) →
      imP1.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) =
        imPro.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk =>
    hP1Ag _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl | rfl <;> omega))
  have hP1Save56 : imPro.readWord ((sp' + 56#32).extractLsb' 2 10) = aPtr :=
    WordMem.readWord_writeWord_same _ _ _
  have hP1Save52 : imPro.readWord ((sp' + 52#32).extractLsb' 2 10) = out := by
    rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
      WordMem.readWord_writeWord_same]
  have hP1Save48 : imPro.readWord ((sp' + 48#32).extractLsb' 2 10) = ra := by
    rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
      WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega)]; omega)
      (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
      WordMem.readWord_writeWord_same]
  let imMid := write4HiWords imP1 sp' w0 w1 w2 w3
  have h4Mid : imemAgreeOutside imP1 imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    imem_write4_agreeOutside (by omega) (by omega)
  have hMid56 : imMid.readWord ((sp' + 56#32).extractLsb' 2 10) = aPtr := by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega)), hP1Save 56 (Or.inr (Or.inr rfl)), hP1Save56]
  obtain ⟨heMid, hldMid⟩ := c0_mul_mid_exec (im := imP1) (ra := ra1) (sp' := sp') (x3 := x3_1)
    (x4 := x4_1) (w0 := w0) (w1 := w1) (w2 := w2) (x8 := x8_1) (x9 := x9_1) (x10 := x10_1)
    (x11 := x11_1) (bPtr := bPtr) (aPtr := aPtr) (x13 := x13_1) (x14 := x14_1) (x15 := x15_1)
    (w3 := w3) (em := em1) hldP1 hfrStk haLoc hMid56
  have hMidAg : imemAgreeOutside im imMid (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    (imemAgreeOutside_widen hProAg (by omega) (by omega)).trans <|
      (imemAgreeOutside_widen hP1Ag (by omega) (by omega)).trans <|
      imemAgreeOutside_widen h4Mid (by omega) (by omega)
  have hMidB : readWords imMid bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hMidAg hbHi hbAl (Or.inr (by omega))
  have hMidA : readWords imMid aPtr 8 = readWords im aPtr 8 :=
    imemAgreeOutside_readWords hMidAg haHi haAl (Or.inr (by omega))
  have hMid52 : imMid.readWord ((sp' + 52#32).extractLsb' 2 10) = out := by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega)), hP1Save 52 (Or.inr (Or.inl rfl)), hP1Save52]
  have hMid48 : imMid.readWord ((sp' + 48#32).extractLsb' 2 10) = ra := by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; omega)), hP1Save 48 (Or.inl rfl), hP1Save48]
  have hMidA4 : imMid.readWord ((aPtr + 16#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 16#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 4 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA5 : imMid.readWord ((aPtr + 20#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 20#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 5 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA6 : imMid.readWord ((aPtr + 24#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 24#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 6 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA7 : imMid.readWord ((aPtr + 28#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 28#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 7 0#32) hMidA; simpa [readWords_8_eq] using this
  rw [hMidA4, hMidA5, hMidA6, hMidA7] at heMid
  -- 4. Pass 2 loop + epilogue (0x02dc -> 0x0494)
  have hMidLo4 : readWords imMid sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords h4Mid (by omega) (by omega) (Or.inl (by omega)),
      write8_readLo4 _ sp' o0 o1 o2 o3 o4 o5 o6 o7 (by omega) (by omega)]
  have hMidHi8 : readWords imMid (sp' + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] :=
    write4Hi_write8_readHi8 imPro sp' o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 (by omega) (by omega)
      h4Mid
  obtain ⟨u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15, imP2, sP2, heP2, hldP2,
    htrP2, hpwP2, hpcP2, h1P2, h2P2, h3P2, h5P2, h6P2, h10P2, hemP2, hP2Ag, hP2Hi8, hmP2⟩ :=
    p2LoopEpi_exec c0Img 0 c0_p2_chk (im := imMid) (sp := sp') (bPtr := bPtr)
      (a4 := im.readWord ((aPtr + 16#32).extractLsb' 2 10))
      (a5 := im.readWord ((aPtr + 20#32).extractLsb' 2 10))
      (a6 := im.readWord ((aPtr + 24#32).extractLsb' 2 10))
      (a7 := im.readWord ((aPtr + 28#32).extractLsb' 2 10))
      hldMid hbHi hbAl
      (by change 4 * 972 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hMid48] at h1P2; rw [hMid52] at h10P2; rw [hMidB, hMidHi8] at hmP2
  -- 5. .Lreduce512 (0x0494 -> ret)
  obtain ⟨cF, imF, heRed, hldF, htrF, hpwF, hpcF, h1F, h2F, h10F, _, _, hRedAg, h12F, hMod⟩ :=
    c0_reduce512_spec hldP2 htrP2 hpwP2 hpcP2 h2P2 h10P2
      (by omega) (by omega) (by omega) (by omega) hoHi hoAl (Or.inl (by omega))
  have hP2Lo4 : readWords imP2 sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords hP2Ag (by omega) (by omega) (Or.inl (by omega)), hMidLo4]
  have hAllFrame : imemAgreeOutside im imP2 (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    hMidAg.trans (imemAgreeOutside_widen hP2Ag (by omega) (by omega))
  have heAll := coreExec_cast_evs (e2 := c0FeMulEvs)
    (hePro'.trans (heP1.trans (heMid.trans (heP2.trans heRed)))) (by
      simp only [c0FeMulEvs, List.append_assoc])
  refine ⟨cF, imF, heAll, hldF, htrF, hpwF, by rw [hpcF, h1P2], by rw [h1F, h1P2],
    by rw [h2F, hsp'Back], h10F, h12F, ?_, ?_⟩
  · intro idx hFr hOut
    exact imemAgreeOutside_combine2 hAllFrame hRedAg idx (by omega) hOut
  · rw [hMod, readWords_12_split, hP2Lo4, hP2Hi8, h3P2, hemP2, h6P2, h5P2]
    have hBsLen : (readWords im bPtr 8).length = 8 := rfl
    have hRec := feMul_recombine_val hBsLen hmP1 hmP2
    simp only [List.cons_append, List.nil_append] at hRec ⊢
    rw [hRec, readWords_8_eq im aPtr]

/-- **Core 1 `fe_mul` (`0x01c4`, FIFO1 `a[0..7]`, mem `b`, 56 B stack frame):**
Pops `a[0..3]` before Pass 1 and `a[4..7]` before Pass 2 from FIFO 1, computes
`out = (a * b) mod p25519`, preserves all RAM outside `[sp - 56, sp)` and `[out, out + 32)`,
keeps `a2 = out[7]`, restores `sp`, and returns to `ra`. -/
theorem c1_fe_mul_spec {c : BioCoreState} {im : Imem}
    {sp out bPtr a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x01c4#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha2 : c.regs.X12 = bPtr)
    (hspLo : 0x0F64 + 56 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c1Img 1 (c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 56) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] * limbs32Val (readWords im bPtr 8)) %
          p25519 := by
  rcases c with ⟨pc0, ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x12
  let sp' := sp + (-56 : Int64).toBitVec.setWidth 32
  have hsp'N : sp'.toNat = sp.toNat - 56 := by
    dsimp only [sp']
    rw [show (-56 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 56) from rfl]
    exact addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Back : sp' + 56#32 = sp := by
    apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega), hsp'N]; omega
  have hfrStk : ∀ k, k ≤ 52 → k % 4 = 0 → c1Img.isStackAddr (sp' + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; change 4 * 985 ≤ _; omega,
     by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  -- 1. Prologue (13 insns at 0x01c4)
  have hpP : SLBlockPre3 c1Img 1 (c1MulProOps 0x01c4)
      ⟨0x01c4#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, x11, bPtr, x13, x14, x15⟩,
        gm, em, false, none⟩ im [a0, a1, a2, a3] := by
    dsimp only [c1MulProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set, List.tail_cons]
    exact ⟨trivial, hfrStk 48 (by omega) rfl, hfrStk 52 (by omega) rfl,
      by simp, by simp, by simp, by simp, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  obtain ⟨hePro, hldPro, _, _⟩ := coreExec_of_sl_eq c1Img 1 0x01c4 13 (c1MulProOps 0x01c4)
    c1_pro_dec hload rfl rfl rfl hpP
  dsimp only [c1MulProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at hePro hldPro
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl, BitVec.zero_add] at hePro hldPro
  have hpcPro : 0x01c4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 = 0x01e0#32 := by decide
  rw [hpcPro] at hePro
  have hePro' := coreExec_cast_evs hePro (e2 := [(0x1c4#32, .local), (0x1c8#32, .local),
    (0x1ca#32, .local), (0x1cc#32, .pop 1 a0), (0x1ce#32, .pop 1 a1), (0x1d0#32, .pop 1 a2),
    (0x1d2#32, .pop 1 a3), (0x1d4#32, .local), (0x1d6#32, .local), (0x1d8#32, .local),
    (0x1da#32, .local), (0x1dc#32, .local), (0x1de#32, .local)]) rfl
  let imPro := (im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out
  have hProAg : imemAgreeOutside im imPro (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 14) := by
    have hR : ∀ k, 48 ≤ k → k ≤ 52 → k % 4 = 0 →
        sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 14 := by
      intro k h1 h2 hm
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    exact
      (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by omega)
        rfl).2 ra).trans <|
      imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
        rfl).2 out
  have hProB : readWords imPro bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hProAg hbHi hbAl (Or.inr (by omega))
  -- 2. Pass 1 loop (0x01e0 -> 0x036c)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, sP1, heP1, hldP1, htrP1, hpwP1, hpcP1,
    h2P1, h5P1, h6P1, h7P1, h12P1, hgmP1, hmP1⟩ :=
    p1Loop_exec c1Img 1 c1_p1_chk (im := imPro)
      (ra := ra) (sp := sp') (a2 := a2) (a3 := a3) (a0 := a0) (a1 := a1)
      (bPtr := bPtr) (x13 := x13) (x14 := x14) (x15 := x15) (em := em)
      hldPro hbHi hbAl (by change 4 * 985 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hProB] at hmP1
  let imP1 := write8Words imPro sp' o0 o1 o2 o3 o4 o5 o6 o7
  have hP1Ag : imemAgreeOutside imPro imP1 (sp'.toNat / 4) (sp'.toNat / 4 + 8) :=
    imem_write8_agreeOutside (by omega) (by omega)
  rcases sP1 with ⟨_, ⟨ra1, _, x3_1, x4_1, _, _, _, x8_1, x9_1, x10_1, x11_1, _, x13_1, x14_1,
    x15_1⟩,
    _, em1, _, _⟩
  dsimp only at htrP1 hpwP1 hpcP1 h2P1 h5P1 h6P1 h7P1 h12P1 hgmP1
  rcases htrP1 with rfl; rcases hpwP1 with rfl; rcases hpcP1 with rfl; rcases h2P1.symm with rfl
  rcases h5P1.symm with rfl; rcases h6P1.symm with rfl; rcases h7P1.symm with rfl
  rcases h12P1 with rfl; rcases hgmP1.symm with rfl
  -- 3. Mid section (16 insns at 0x036c -> 0x038c)
  obtain ⟨heMid, hldMid⟩ := c1_mul_mid_exec (im := imP1) (ra := ra1) (sp' := sp') (x3 := x3_1)
    (x4 := x4_1) (w0 := w0) (w1 := w1) (w2 := w2) (x8 := x8_1) (x9 := x9_1) (x10 := x10_1)
    (x11 := x11_1) (bPtr := bPtr) (x13 := x13_1) (x14 := x14_1) (x15 := x15_1) (w3 := w3)
    (em := em1) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) hldP1 hfrStk
  let imMid := write4HiWords imP1 sp' w0 w1 w2 w3
  have h4Mid : imemAgreeOutside imP1 imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    imem_write4_agreeOutside (by omega) (by omega)
  have hMidAg : imemAgreeOutside im imMid (sp'.toNat / 4) (sp'.toNat / 4 + 14) :=
    (imemAgreeOutside_widen hProAg (by omega) (by omega)).trans <|
      (imemAgreeOutside_widen hP1Ag (by omega) (by omega)).trans <|
      imemAgreeOutside_widen h4Mid (by omega) (by omega)
  have hMidB : readWords imMid bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hMidAg hbHi hbAl (Or.inr (by omega))
  have hMidSave : ∀ k, (k = 48 ∨ k = 52) →
      imMid.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) =
        imPro.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk => by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl <;> omega)),
      hP1Ag _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl <;> omega))]
  have hMid52 : imMid.readWord ((sp' + 52#32).extractLsb' 2 10) = out :=
    (hMidSave 52 (Or.inr rfl)).trans (WordMem.readWord_writeWord_same _ _ _)
  have hMid48 : imMid.readWord ((sp' + 48#32).extractLsb' 2 10) = ra :=
    (hMidSave 48 (Or.inl rfl)).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  -- 4. Pass 2 loop + epilogue (0x038c -> 0x0544)
  have hMidLo4 : readWords imMid sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords h4Mid (by omega) (by omega) (Or.inl (by omega)),
      write8_readLo4 _ sp' o0 o1 o2 o3 o4 o5 o6 o7 (by omega) (by omega)]
  have hMidHi8 : readWords imMid (sp' + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] :=
    write4Hi_write8_readHi8 imPro sp' o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 (by omega) (by omega)
      h4Mid
  obtain ⟨u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15, imP2, sP2, heP2, hldP2,
    htrP2, hpwP2, hpcP2, h1P2, h2P2, h3P2, h5P2, h6P2, h10P2, hemP2, hP2Ag, hP2Hi8, hmP2⟩ :=
    p2LoopEpi_exec c1Img 1 c1_p2_chk (im := imMid) (sp := sp') (bPtr := bPtr)
      (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) hldMid hbHi hbAl
      (by change 4 * 985 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hMid48] at h1P2; rw [hMid52] at h10P2; rw [hMidB, hMidHi8] at hmP2
  -- 5. .Lreduce512 (0x0544 -> ret)
  obtain ⟨cF, imF, heRed, hldF, htrF, hpwF, hpcF, h1F, h2F, h10F, _, _, hRedAg, h12F, hMod⟩ :=
    c1_reduce512_spec hldP2 htrP2 hpwP2 hpcP2 h2P2 h10P2
      (by omega) (by omega) (by omega) (by omega) hoHi hoAl (Or.inl (by omega))
  have hP2Lo4 : readWords imP2 sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords hP2Ag (by omega) (by omega) (Or.inl (by omega)), hMidLo4]
  have hAllFrame : imemAgreeOutside im imP2 (sp'.toNat / 4) (sp'.toNat / 4 + 14) :=
    hMidAg.trans (imemAgreeOutside_widen hP2Ag (by omega) (by omega))
  have heAll := coreExec_cast_evs (e2 := c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7)
    (hePro'.trans (heP1.trans (heMid.trans (heP2.trans heRed)))) (by
      simp only [c1FeMulEvs, List.append_assoc])
  refine ⟨cF, imF, heAll, hldF, htrF, hpwF, by rw [hpcF, h1P2], by rw [h1F, h1P2],
    by rw [h2F, hsp'Back], h10F, h12F, ?_, ?_⟩
  · intro idx hFr hOut
    exact imemAgreeOutside_combine2 hAllFrame hRedAg idx (by omega) hOut
  · rw [hMod, readWords_12_split, hP2Lo4, hP2Hi8, h3P2, hemP2, h6P2, h5P2]
    have hBsLen : (readWords im bPtr 8).length = 8 := rfl
    have hRec := feMul_recombine_val hBsLen hmP1 hmP2
    simp only [List.cons_append, List.nil_append] at hRec ⊢
    rw [hRec]

/-- **Core 1 `fe_mul_bfifo` (`0x0008`, FIFO1 `a[0..7]`, FIFO3 `b[0..7]` stored to `bPtr`):**
Pops `a[0..3]` from FIFO 1, pops `b[0..7]` from FIFO 3 (storing to `0..28(bPtr)` for Pass 2),
pops `a[4..7]` from FIFO 1, computes `out = (a * b) mod p25519`, preserves all RAM outside
`[sp - 56, sp)`, `[bPtr, bPtr + 32)`, and `[out, out + 32)`. -/
theorem c1_fe_mul_bfifo_spec {c : BioCoreState} {im : Imem}
    {sp out bPtr a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0008#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha2 : c.regs.X12 = bPtr)
    (hspLo : 0x0F64 + 56 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c1Img 1 (c1FeMulBfifoEvs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) c im c'
        im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 56) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < bPtr.toNat / 4 ∨ bPtr.toNat / 4 + 8 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
         limbs32Val [b0, b1, b2, b3, b4, b5, b6, b7]) % p25519 := by
  rcases c with ⟨pc0, ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x12
  let sp' := sp + (-56 : Int64).toBitVec.setWidth 32
  have hsp'N : sp'.toNat = sp.toNat - 56 := by
    dsimp only [sp']
    rw [show (-56 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 56) from rfl]
    exact addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Back : sp' + 56#32 = sp := by
    apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega), hsp'N]; omega
  have hfrStk : ∀ k, k ≤ 52 → k % 4 = 0 → c1Img.isStackAddr (sp' + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; change 4 * 985 ≤ _; omega,
     by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  -- 1. Prologue (13 insns at 0x0008)
  have hpP : SLBlockPre3 c1Img 1 (c1MulProOps 0x0008)
      ⟨0x0008#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, x11, bPtr, x13, x14, x15⟩,
        gm, em, false, none⟩ im [a0, a1, a2, a3] := by
    dsimp only [c1MulProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set, List.tail_cons]
    exact ⟨trivial, hfrStk 48 (by omega) rfl, hfrStk 52 (by omega) rfl,
      by simp, by simp, by simp, by simp, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  obtain ⟨hePro, hldPro, _, _⟩ := coreExec_of_sl_eq c1Img 1 0x0008 13 (c1MulProOps 0x0008)
    c1_bfifo_pro_dec hload rfl rfl rfl hpP
  dsimp only [c1MulProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at hePro hldPro
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl, BitVec.zero_add] at hePro hldPro
  have hpcPro : 0x0008#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 = 0x0024#32 := by decide
  rw [hpcPro] at hePro
  have hePro' := coreExec_cast_evs hePro (e2 := [(0x008#32, .local), (0x00c#32, .local),
    (0x00e#32, .local), (0x010#32, .pop 1 a0), (0x012#32, .pop 1 a1), (0x014#32, .pop 1 a2),
    (0x016#32, .pop 1 a3), (0x018#32, .local), (0x01a#32, .local), (0x01c#32, .local),
    (0x01e#32, .local), (0x020#32, .local), (0x022#32, .local)]) rfl
  let imPro := (im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out
  have hProAg : imemAgreeOutside im imPro (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 14) := by
    have hR : ∀ k, 48 ≤ k → k ≤ 52 → k % 4 = 0 →
        sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 14 := by
      intro k h1 h2 hm
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    exact
      (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by omega)
        rfl).2 ra).trans <|
      imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
        rfl).2 out
  -- 2. Pass 1 bfifo loop (0x0024 -> 0x01c0) + jal 0x036c
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, imP1, sP1, heP1, hldP1, htrP1, hpwP1,
    hpcP1, h2P1, h5P1, h6P1, h7P1, h12P1, hgmP1, hP1B, hP1Sp, hP1Fr, hmP1⟩ :=
    p1BfifoLoop_exec c1Img 1 c1_bfifo_chk (im := imPro)
      (ra := ra) (sp := sp') (a2 := a2) (a3 := a3) (a0 := a0) (a1 := a1)
      (bPtr := bPtr) (x13 := x13) (x14 := x14) (x15 := x15) (em := em)
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5) (b6 := b6) (b7 := b7)
      hldPro (by change 4 * 985 ≤ _; omega) hbHi hbAl
      (by change 4 * 985 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rcases sP1 with ⟨_, ⟨ra1, _, x3_1, x4_1, _, _, _, x8_1, x9_1, x10_1, x11_1, _, x13_1, x14_1,
    x15_1⟩,
    _, em1, _, _⟩
  dsimp only at htrP1 hpwP1 hpcP1 h2P1 h5P1 h6P1 h7P1 h12P1 hgmP1
  rcases htrP1 with rfl; rcases hpwP1 with rfl; rcases hpcP1 with rfl; rcases h2P1.symm with rfl
  rcases h5P1.symm with rfl; rcases h6P1.symm with rfl; rcases h7P1.symm with rfl
  rcases h12P1 with rfl; rcases hgmP1.symm with rfl
  have heJal := coreExec_jal_tgt c1Img 1 0x01c0 .x0 428 2 0x01c2#32 0x036c#32
    c1_bfifo_jal_chk (by decide) (by decide) hldP1 (c := ⟨0x01c0#32,
      ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, x11_1, bPtr + 32#32, x13_1, x14_1,
        x15_1⟩, w3, em1, false, none⟩) rfl rfl rfl
  dsimp only [setSReg] at heJal
  -- 3. Mid section (16 insns at 0x036c -> 0x038c)
  obtain ⟨heMid, hldMid⟩ := c1_mul_mid_exec (im := imP1) (ra := ra1) (sp' := sp') (x3 := x3_1)
    (x4 := x4_1) (w0 := w0) (w1 := w1) (w2 := w2) (x8 := x8_1) (x9 := x9_1) (x10 := x10_1)
    (x11 := x11_1) (bPtr := bPtr) (x13 := x13_1) (x14 := x14_1) (x15 := x15_1) (w3 := w3)
    (em := em1) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) hldP1 hfrStk
  let imMid := write4HiWords imP1 sp' w0 w1 w2 w3
  have h4Ag : imemAgreeOutside imP1 imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    imem_write4_agreeOutside (by omega) (by omega)
  have hMidB : readWords imMid bPtr 8 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    rw [imemAgreeOutside_readWords h4Ag hbHi hbAl (Or.inr (by omega)), hP1B]
  have hMidSave : ∀ k, (k = 48 ∨ k = 52) →
      imMid.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) =
        imPro.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk => by
    have hidx : ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = sp'.toNat / 4 + k / 4 := by
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    rw [h4Ag _ (Or.inr (by rcases hk with rfl | rfl <;> omega)),
      hP1Fr _ (Or.inr (by rcases hk with rfl | rfl <;> omega))
        (Or.inl (by rcases hk with rfl | rfl <;> omega))]
  have hMid52 : imMid.readWord ((sp' + 52#32).extractLsb' 2 10) = out :=
    (hMidSave 52 (Or.inr rfl)).trans (WordMem.readWord_writeWord_same _ _ _)
  have hMid48 : imMid.readWord ((sp' + 48#32).extractLsb' 2 10) = ra :=
    (hMidSave 48 (Or.inl rfl)).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  have hP1Lo4 : readWords imP1 sp' 4 = [o0, o1, o2, o3] := by
    have h1 := congrArg (List.take 4) hP1Sp
    simp only [readWords, bv32_add_assoc_const, List.take] at h1 ⊢; exact h1
  have hP1Hi4 : readWords imP1 (sp' + 16#32) 4 = [o4, o5, o6, o7] := by
    have h1 := congrArg (List.drop 4) hP1Sp
    simp only [readWords, bv32_add_assoc_const, List.drop,
      show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
      show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl,
      show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl] at h1 ⊢
    exact h1
  have hMidLo4 : readWords imMid sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords h4Ag (by omega) (by omega) (Or.inl (by omega)), hP1Lo4]
  have hMidHi8 : readWords imMid (sp' + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] := by
    rw [readWords_8_split4,
      show sp' + 16#32 + 16#32 = sp' + 32#32 by rw [bv32_add_assoc_const]; rfl,
      imemAgreeOutside_readWords h4Ag (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (Or.inl (by rw [addr_add_toNat (by omega)]; omega)),
      hP1Hi4]
    have h4R := write4Hi_read4 imP1 sp' w0 w1 w2 w3 (by omega) (by omega)
    rw [h4R]; rfl
  -- 4. Pass 2 loop + epilogue (0x038c -> 0x0544)
  obtain ⟨u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15, imP2, sP2, heP2, hldP2,
    htrP2, hpwP2, hpcP2, h1P2, h2P2, h3P2, h5P2, h6P2, h10P2, hemP2, hP2Ag, hP2Hi8, hmP2⟩ :=
    p2LoopEpi_exec c1Img 1 c1_p2_chk (im := imMid) (sp := sp') (bPtr := bPtr)
      (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) hldMid hbHi hbAl
      (by change 4 * 985 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hMid48] at h1P2; rw [hMid52] at h10P2; rw [hMidB, hMidHi8] at hmP2
  -- 5. .Lreduce512 (0x0544 -> ret)
  obtain ⟨cF, imF, heRed, hldF, htrF, hpwF, hpcF, h1F, h2F, h10F, _, _, hRedAg, h12F, hMod⟩ :=
    c1_reduce512_spec hldP2 htrP2 hpwP2 hpcP2 h2P2 h10P2
      (by omega) (by omega) (by omega) (by omega) hoHi hoAl (Or.inl (by omega))
  have hP2Lo4 : readWords imP2 sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords hP2Ag (by omega) (by omega) (Or.inl (by omega)), hMidLo4]
  have heAll := coreExec_cast_evs
    (e2 := c1FeMulBfifoEvs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
    (hePro'.trans (heP1.trans (heJal.trans (heMid.trans (heP2.trans heRed))))) (by
      simp only [c1FeMulBfifoEvs, List.append_assoc])
  refine ⟨cF, imF, heAll, hldF, htrF, hpwF, by rw [hpcF, h1P2], by rw [h1F, h1P2],
    by rw [h2F, hsp'Back], h10F, h12F, ?_, ?_⟩
  · intro idx hFr hB hOut
    rw [hRedAg idx hOut, hP2Ag idx (by omega), h4Ag idx (by omega),
      hP1Fr idx (by omega) hB, hProAg idx (by omega)]
  · rw [hMod, readWords_12_split, hP2Lo4, hP2Hi8, h3P2, hemP2, h6P2, h5P2]
    have hRec := feMul_recombine_val (bs := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl hmP1 hmP2
    simp only [List.cons_append, List.nil_append] at hRec ⊢
    rw [hRec]

/-- **Core 2 `fe_mul` (`0x0024`, FIFO2 `a[0..7]`, mem `b`, 60 B stack frame):**
Pops `a[0..3]` before Pass 1 and `a[4..7]` before Pass 2 from FIFO 2, computes
`out = (a * b) mod p25519`, preserves all RAM outside `[sp - 60, sp)` and `[out, out + 32)`,
keeps `a2 = out[7]`, restores `sp`, and returns to `ra`. -/
theorem c2_fe_mul_spec {c : BioCoreState} {im : Imem}
    {sp out bPtr a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0024#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha2 : c.regs.X12 = bPtr)
    (hspLo : 0x0F3C + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c2Img 2 (c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] * limbs32Val (readWords im bPtr 8)) %
          p25519 := by
  rcases c with ⟨pc0, ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x12
  let sp' := sp + (-60 : Int64).toBitVec.setWidth 32
  have hsp'N : sp'.toNat = sp.toNat - 60 := by
    dsimp only [sp']
    rw [show (-60 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 60) from rfl]
    exact addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Back : sp' + 60#32 = sp := by
    apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega), hsp'N]; omega
  have hfrStk : ∀ k, k ≤ 56 → k % 4 = 0 → c2Img.isStackAddr (sp' + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; change 4 * 975 ≤ _; omega,
     by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  -- 1a. Prologue (8 insns at 0x0024 -> 0x0036)
  have hpP : SLBlockPre3 c2Img 2 c2MulFifoProOps
      ⟨0x0024#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, x11, bPtr, x13, x14, x15⟩,
        gm, em, false, none⟩ im [a0, a1, a2, a3] := by
    dsimp only [c2MulFifoProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set, List.tail_cons]
    exact ⟨trivial, hfrStk 48 (by omega) rfl, hfrStk 52 (by omega) rfl, hfrStk 56 (by omega) rfl,
      by simp, by simp, by simp, by simp, trivial⟩
  obtain ⟨heP1a, hldP1a, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x0024 8 c2MulFifoProOps
    c2_fifo_pro_dec hload rfl rfl rfl hpP
  dsimp only [c2MulFifoProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at heP1a hldP1a
  simp only [show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl] at heP1a hldP1a
  have hpc1a : 0x0024#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0036#32 := by
    decide
  rw [hpc1a] at heP1a
  let imPro := ((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out).writeWord ((sp' + 56#32).extractLsb' 2 10) 0#32
  -- 1b. P1 init (7 insns at 0x0036 -> 0x0044)
  obtain ⟨heP1b, hldPro, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x0036 7 c2MulP1InitOps c2_p1init_dec
    (c := ⟨0x0036#32, ⟨ra, sp', a2, a3, x5, x6, x7, a0, a1, out, x11, bPtr, x13, x14, x15⟩,
      gm, em, false, none⟩) (im := imPro) (inVals := []) hldP1a rfl rfl rfl (by
      dsimp only [c2MulP1InitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2MulP1InitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP1b hldPro
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, BitVec.zero_add] at heP1b hldPro
  have hpc1b : 0x0036#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0044#32 := by decide
  rw [hpc1b] at heP1b
  have hProAg : imemAgreeOutside im imPro (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 15) := by
    have hR : ∀ k, 48 ≤ k → k ≤ 56 → k % 4 = 0 →
        sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 15 := by
      intro k h1 h2 hm
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    exact
      (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by omega)
        rfl).2 ra).trans <|
      (imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
        rfl).2 out).trans <|
      imemAgreeOutside_writeWord (hR 56 (by omega) (by omega) rfl).1 (hR 56 (by omega) (by omega)
        rfl).2 0#32
  have hProB : readWords imPro bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hProAg hbHi hbAl (Or.inr (by omega))
  -- 2. Pass 1 loop (0x0044 -> 0x01d0)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, sP1, heP1, hldP1, htrP1, hpwP1, hpcP1,
    h2P1, h5P1, h6P1, h7P1, h12P1, hgmP1, hmP1⟩ :=
    p1Loop_exec c2Img 2 c2_p1_chk (im := imPro)
      (ra := ra) (sp := sp') (a2 := a2) (a3 := a3) (a0 := a0) (a1 := a1)
      (bPtr := bPtr) (x13 := x13) (x14 := x14) (x15 := x15) (em := em)
      hldPro hbHi hbAl (by change 4 * 975 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hProB] at hmP1
  let imP1 := write8Words imPro sp' o0 o1 o2 o3 o4 o5 o6 o7
  have hP1Ag : imemAgreeOutside imPro imP1 (sp'.toNat / 4) (sp'.toNat / 4 + 8) :=
    imem_write8_agreeOutside (by omega) (by omega)
  rcases sP1 with ⟨_, ⟨ra1, _, x3_1, x4_1, _, _, _, x8_1, x9_1, x10_1, x11_1, _, x13_1, x14_1,
    x15_1⟩,
    _, em1, _, _⟩
  dsimp only at htrP1 hpwP1 hpcP1 h2P1 h5P1 h6P1 h7P1 h12P1 hgmP1
  rcases htrP1 with rfl; rcases hpwP1 with rfl; rcases hpcP1 with rfl; rcases h2P1.symm with rfl
  rcases h5P1.symm with rfl; rcases h6P1.symm with rfl; rcases h7P1.symm with rfl
  rcases h12P1 with rfl; rcases hgmP1.symm with rfl
  -- 3. Mid pre (7 insns at 0x01d0 -> 0x01de) + beq taken (0x01de -> 0x01ee) + fifo pop (4 insns) +
  -- p2init (7 insns)
  obtain ⟨heMP, hldMid, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01d0 7 c2MulMidPreOps c2_midpre_dec
    (c := ⟨0x01d0#32, ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, x11_1, bPtr + 32#32,
      x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) (im := imP1) (inVals := []) hldP1 rfl rfl rfl (by
      dsimp only [c2MulMidPreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
        show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
        show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl]
      exact ⟨hfrStk 32 (by omega) rfl, hfrStk 36 (by omega) rfl, hfrStk 40 (by omega) rfl,
        hfrStk 44 (by omega) rfl, trivial, trivial,
        c2Img.isStackAddr_to_local (hfrStk 56 (by omega) rfl), trivial⟩)
  dsimp only [c2MulMidPreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMP hldMid
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
    show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
    show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    show (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 from rfl,
    bv32_add32_sub32 bPtr] at heMP hldMid
  have hpcMP : 0x01d0#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x01de#32 := by decide
  rw [hpcMP] at heMP
  let imMid := write4HiWords imP1 sp' w0 w1 w2 w3
  have h4Mid : imemAgreeOutside imP1 imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    imem_write4_agreeOutside (by omega) (by omega)
  have hMidAg : imemAgreeOutside im imMid (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    (imemAgreeOutside_widen hProAg (by omega) (by omega)).trans <|
      (imemAgreeOutside_widen hP1Ag (by omega) (by omega)).trans <|
      imemAgreeOutside_widen h4Mid (by omega) (by omega)
  have hMidB : readWords imMid bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hMidAg hbHi hbAl (Or.inr (by omega))
  have hMidSave : ∀ k, (k = 48 ∨ k = 52 ∨ k = 56) →
      imMid.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) =
        imPro.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk => by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl | rfl <;> omega)),
      hP1Ag _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl | rfl <;> omega))]
  have hMid56 : imMid.readWord ((sp' + 56#32).extractLsb' 2 10) = 0#32 :=
    (hMidSave 56 (Or.inr (Or.inr rfl))).trans (WordMem.readWord_writeWord_same _ _ _)
  have hMid52 : imMid.readWord ((sp' + 52#32).extractLsb' 2 10) = out :=
    (hMidSave 52 (Or.inr (Or.inl rfl))).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  have hMid48 : imMid.readWord ((sp' + 48#32).extractLsb' 2 10) = ra :=
    (hMidSave 48 (Or.inl rfl)).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  dsimp only [imMid, write4HiWords] at hMid56
  rw [hMid56] at heMP
  have heBeq := coreExec_branch_tgt c2Img 2 0x01de 0 .x11 .x0 16 2 0x01ee#32 0x01e0#32
    c2_midbeq_chk (by decide) (by decide) hldMid (c := ⟨0x01de#32,
      ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, 0#32, bPtr,
        x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) rfl rfl rfl
  simp only [getSReg, BioRegs.get, show branchTaken 0 0#32 0#32 = true from rfl,
    ↓reduceIte] at heBeq
  obtain ⟨heMF, _, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01ee 4 c2MulMidFifoOps c2_midfifo_dec
    (c := ⟨0x01ee#32, ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, 0#32, bPtr,
      x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) (im := imMid) (inVals := [a4, a5, a6, a7])
    hldMid rfl rfl rfl (by
      dsimp only [c2MulMidFifoOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set, List.tail_cons]
      exact ⟨by simp, by simp, by simp, by simp, trivial⟩)
  dsimp only [c2MulMidFifoOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at heMF
  have hpcMF : 0x01ee#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x01f6#32 := by decide
  rw [hpcMF] at heMF
  obtain ⟨heI2, _, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01f6 7 c2MulP2InitOps c2_p2init_dec
    (c := ⟨0x01f6#32, ⟨ra1, sp', a6, a7, w0, w1, w2, a4, a5, x10_1, 0#32, bPtr,
      x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) (im := imMid) (inVals :=
        []) hldMid rfl rfl rfl (by
      dsimp only [c2MulP2InitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2MulP2InitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heI2
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, BitVec.zero_add] at heI2
  have hpcI2 : 0x01f6#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0204#32 := by decide
  rw [hpcI2] at heI2
  -- 4. Pass 2 loop + epilogue (0x0204 -> 0x03bc)
  have hMidLo4 : readWords imMid sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords h4Mid (by omega) (by omega) (Or.inl (by omega)),
      write8_readLo4 _ sp' o0 o1 o2 o3 o4 o5 o6 o7 (by omega) (by omega)]
  have hMidHi8 : readWords imMid (sp' + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] :=
    write4Hi_write8_readHi8 imPro sp' o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 (by omega) (by omega)
      h4Mid
  obtain ⟨u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15, imP2, sP2, heP2, hldP2,
    htrP2, hpwP2, hpcP2, h1P2, h2P2, h3P2, h5P2, h6P2, h10P2, hemP2, hP2Ag, hP2Hi8, hmP2⟩ :=
    p2LoopEpi_exec c2Img 2 c2_p2_chk (im := imMid) (sp := sp') (bPtr := bPtr)
      (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) hldMid hbHi hbAl
      (by change 4 * 975 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hMid48] at h1P2; rw [hMid52] at h10P2; rw [hMidB, hMidHi8] at hmP2
  -- 5. .Lreduce512 (0x03bc -> ret)
  obtain ⟨cF, imF, heRed, hldF, htrF, hpwF, hpcF, h1F, h2F, h10F, _, _, hRedAg, h12F, hMod⟩ :=
    c2_reduce512_spec hldP2 htrP2 hpwP2 hpcP2 h2P2 h10P2
      (by omega) (by omega) (by omega) (by omega) hoHi hoAl (Or.inl (by omega))
  have hP2Lo4 : readWords imP2 sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords hP2Ag (by omega) (by omega) (Or.inl (by omega)), hMidLo4]
  have hAllFrame : imemAgreeOutside im imP2 (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    hMidAg.trans (imemAgreeOutside_widen hP2Ag (by omega) (by omega))
  have heAll := coreExec_cast_evs (e2 := c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7)
    (heP1a.trans (heP1b.trans (heP1.trans (heMP.trans (heBeq.trans (heMF.trans (heI2.trans
      (heP2.trans heRed)))))))) (by
      simp only [c2FeMulEvs, List.cons_append, List.nil_append, List.append_assoc])
  refine ⟨cF, imF, heAll, hldF, htrF, hpwF, by rw [hpcF, h1P2], by rw [h1F, h1P2],
    by rw [h2F, hsp'Back], h10F, h12F, ?_, ?_⟩
  · intro idx hFr hOut
    exact imemAgreeOutside_combine2 hAllFrame hRedAg idx (by omega) hOut
  · rw [hMod, readWords_12_split, hP2Lo4, hP2Hi8, h3P2, hemP2, h6P2, h5P2]
    have hBsLen : (readWords im bPtr 8).length = 8 := rfl
    have hRec := feMul_recombine_val hBsLen hmP1 hmP2
    simp only [List.cons_append, List.nil_append] at hRec ⊢
    rw [hRec]

/-- **Core 2 `fe_mul_mem` (`0x0008`, mem `a ≠ 0`, mem `b`, 60 B stack frame, ZERO FIFO ops!):**
Computes `out = (a * b) mod p25519` directly from local RAM (`aPtr ≠ 0`), bypassing `x18`,
preserves all RAM outside `[sp - 60, sp)` and `[out, out + 32)`. -/
theorem c2_fe_mul_mem_spec {c : BioCoreState} {im : Imem} {sp out aPtr bPtr : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0008#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (ha1 : c.regs.X11 = aPtr) (ha2 : c.regs.X12 = bPtr)
    (hspLo : 0x0F3C + 60 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : sp.toNat ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (haLo : sp.toNat ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haAl : aPtr.toNat % 4 = 0)
    (hbLo : sp.toNat ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0) :
    ∃ c' im',
      CoreExec c2Img 2 c2FeMulMemEvs c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X10 = out ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp.toNat - 60) / 4 ∨ sp.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        im'.readWord idx = im.readWord idx) ∧
      limbs32Val (readWords im' out 8) % p25519 =
        (limbs32Val (readWords im aPtr 8) * limbs32Val (readWords im bPtr 8)) % p25519 := by
  rcases c with ⟨pc0, ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 ha1 ha2
  subst tr; subst pw; subst pc0; subst x2; subst x10; subst x11; subst x12
  let sp' := sp + (-60 : Int64).toBitVec.setWidth 32
  have hsp'N : sp'.toNat = sp.toNat - 60 := by
    dsimp only [sp']
    rw [show (-60 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 60) from rfl]
    exact addr_sub_toNat (by omega) (by omega) (by omega)
  have hsp'Back : sp' + 60#32 = sp := by
    apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega), hsp'N]; omega
  have hfrStk : ∀ k, k ≤ 56 → k % 4 = 0 → c2Img.isStackAddr (sp' + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; change 4 * 975 ≤ _; omega,
     by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have haLoc : ∀ k, k ≤ 28 → k % 4 = 0 → isLocalWordAddr (aPtr + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have haNz : aPtr ≠ 0#32 := fun h => by
    have := congrArg BitVec.toNat h; simp at this; omega
  -- 1a. Prologue (8 insns at 0x0008 -> 0x0020) + jal 0x0036 + p1init (7 insns -> 0x0044)
  have hpP : SLBlockPre3 c2Img 2 c2MulMemProOps
      ⟨0x0008#32, ⟨ra, sp, x3, x4, x5, x6, x7, x8, x9, out, aPtr, bPtr, x13, x14, x15⟩,
        gm, em, false, none⟩ im [] := by
    dsimp only [c2MulMemProOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, hfrStk 48 (by omega) rfl, hfrStk 52 (by omega) rfl, hfrStk 56 (by omega) rfl,
      haLoc 0 (by omega) rfl, haLoc 4 (by omega) rfl, haLoc 8 (by omega) rfl,
      haLoc 12 (by omega) rfl, trivial⟩
  obtain ⟨heP1a, hldP1a, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x0008 8 c2MulMemProOps
    c2_mem_pro_dec hload rfl rfl rfl hpP
  dsimp only [c2MulMemProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP1a hldP1a
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl, BitVec.add_zero] at heP1a hldP1a
  have hpc1a : 0x0008#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 = 0x0020#32 := by
    decide
  rw [hpc1a] at heP1a
  let imPro := ((im.writeWord ((sp' + 48#32).extractLsb' 2 10) ra).writeWord
    ((sp' + 52#32).extractLsb' 2 10) out).writeWord ((sp' + 56#32).extractLsb' 2 10) aPtr
  have hProAg : imemAgreeOutside im imPro (sp'.toNat / 4 + 12) (sp'.toNat / 4 + 15) := by
    have hR : ∀ k, 48 ≤ k → k ≤ 56 → k % 4 = 0 →
        sp'.toNat / 4 + 12 ≤ ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
        ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp'.toNat / 4 + 15 := by
      intro k h1 h2 hm
      rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
      omega
    exact
      (imemAgreeOutside_writeWord (hR 48 (by omega) (by omega) rfl).1 (hR 48 (by omega) (by omega)
        rfl).2 ra).trans <|
      (imemAgreeOutside_writeWord (hR 52 (by omega) (by omega) rfl).1 (hR 52 (by omega) (by omega)
        rfl).2 out).trans <|
      imemAgreeOutside_writeWord (hR 56 (by omega) (by omega) rfl).1 (hR 56 (by omega) (by omega)
        rfl).2 aPtr
  have hProA : readWords imPro aPtr 8 = readWords im aPtr 8 :=
    imemAgreeOutside_readWords hProAg haHi haAl (Or.inr (by omega))
  have hProB : readWords imPro bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hProAg hbHi hbAl (Or.inr (by omega))
  have hProA0 : imPro.readWord (aPtr.extractLsb' 2 10) = im.readWord (aPtr.extractLsb' 2 10) := by
    have := congrArg (·.getD 0 0#32) hProA; simpa [readWords] using this
  have hProA1 : imPro.readWord ((aPtr + 4#32).extractLsb' 2 10) = im.readWord ((aPtr +
    4#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 1 0#32) hProA; simpa [readWords] using this
  have hProA2 : imPro.readWord ((aPtr + 8#32).extractLsb' 2 10) = im.readWord ((aPtr +
    8#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 2 0#32) hProA; simpa [readWords_8_eq] using this
  have hProA3 : imPro.readWord ((aPtr + 12#32).extractLsb' 2 10) = im.readWord ((aPtr +
    12#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 3 0#32) hProA; simpa [readWords_8_eq] using this
  rw [hProA0, hProA1, hProA2, hProA3] at heP1a
  have heJ1 := coreExec_jal_tgt c2Img 2 0x0020 .x0 22 2 0x0022#32 0x0036#32
    c2_mem_jal_chk (by decide) (by decide) hldP1a (c := ⟨0x0020#32,
      ⟨ra, sp', im.readWord ((aPtr + 8#32).extractLsb' 2 10),
        im.readWord ((aPtr + 12#32).extractLsb' 2 10), x5, x6, x7,
        im.readWord (aPtr.extractLsb' 2 10),
        im.readWord ((aPtr + 4#32).extractLsb' 2 10), out, aPtr, bPtr, x13, x14, x15⟩,
      gm, em, false, none⟩) rfl rfl rfl
  simp only [setSReg] at heJ1
  obtain ⟨heP1b, hldPro, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x0036 7 c2MulP1InitOps c2_p1init_dec
    (c := ⟨0x0036#32, ⟨ra, sp', im.readWord ((aPtr + 8#32).extractLsb' 2 10),
      im.readWord ((aPtr + 12#32).extractLsb' 2 10), x5, x6, x7,
      im.readWord (aPtr.extractLsb' 2 10),
      im.readWord ((aPtr + 4#32).extractLsb' 2 10), out, aPtr, bPtr, x13, x14, x15⟩,
      gm, em, false, none⟩)
    (im := imPro) (inVals := []) hldP1a rfl rfl rfl (by
      dsimp only [c2MulP1InitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2MulP1InitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP1b hldPro
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl, BitVec.zero_add] at heP1b hldPro
  have hpc1b : 0x0036#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0044#32 := by decide
  rw [hpc1b] at heP1b
  -- 2. Pass 1 loop (0x0044 -> 0x01d0)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, sP1, heP1, hldP1, htrP1, hpwP1, hpcP1,
    h2P1, h5P1, h6P1, h7P1, h12P1, hgmP1, hmP1⟩ :=
    p1Loop_exec c2Img 2 c2_p1_chk (im := imPro)
      (ra := ra) (sp := sp') (a2 := im.readWord ((aPtr + 8#32).extractLsb' 2 10))
      (a3 := im.readWord ((aPtr + 12#32).extractLsb' 2 10))
      (a0 := im.readWord (aPtr.extractLsb' 2 10))
      (a1 := im.readWord ((aPtr + 4#32).extractLsb' 2 10))
      (bPtr := bPtr) (x13 := x13) (x14 := x14) (x15 := x15) (em := em)
      hldPro hbHi hbAl (by change 4 * 975 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hProB] at hmP1
  let imP1 := write8Words imPro sp' o0 o1 o2 o3 o4 o5 o6 o7
  have hP1Ag : imemAgreeOutside imPro imP1 (sp'.toNat / 4) (sp'.toNat / 4 + 8) :=
    imem_write8_agreeOutside (by omega) (by omega)
  rcases sP1 with ⟨_, ⟨ra1, _, x3_1, x4_1, _, _, _, x8_1, x9_1, x10_1, x11_1, _, x13_1, x14_1,
    x15_1⟩,
    _, em1, _, _⟩
  dsimp only at htrP1 hpwP1 hpcP1 h2P1 h5P1 h6P1 h7P1 h12P1 hgmP1
  rcases htrP1 with rfl; rcases hpwP1 with rfl; rcases hpcP1 with rfl; rcases h2P1.symm with rfl
  rcases h5P1.symm with rfl; rcases h6P1.symm with rfl; rcases h7P1.symm with rfl
  rcases h12P1 with rfl; rcases hgmP1.symm with rfl
  -- 3. Mid pre (0x01d0 -> 0x01de) + beq NOT taken (0x01de -> 0x01e0) + mem load + jal 0x01f6 +
  -- p2init
  obtain ⟨heMP, hldMid, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01d0 7 c2MulMidPreOps c2_midpre_dec
    (c := ⟨0x01d0#32, ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, x11_1, bPtr + 32#32,
      x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) (im := imP1) (inVals := []) hldP1 rfl rfl rfl (by
      dsimp only [c2MulMidPreOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
        show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
        show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl]
      exact ⟨hfrStk 32 (by omega) rfl, hfrStk 36 (by omega) rfl, hfrStk 40 (by omega) rfl,
        hfrStk 44 (by omega) rfl, trivial, trivial,
        c2Img.isStackAddr_to_local (hfrStk 56 (by omega) rfl), trivial⟩)
  dsimp only [c2MulMidPreOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMP hldMid
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
    show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
    show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    show (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 from rfl,
    bv32_add32_sub32 bPtr] at heMP hldMid
  have hpcMP : 0x01d0#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x01de#32 := by decide
  rw [hpcMP] at heMP
  let imMid := write4HiWords imP1 sp' w0 w1 w2 w3
  have h4Mid : imemAgreeOutside imP1 imMid (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) :=
    imem_write4_agreeOutside (by omega) (by omega)
  have hMidAg : imemAgreeOutside im imMid (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    (imemAgreeOutside_widen hProAg (by omega) (by omega)).trans <|
      (imemAgreeOutside_widen hP1Ag (by omega) (by omega)).trans <|
      imemAgreeOutside_widen h4Mid (by omega) (by omega)
  have hMidB : readWords imMid bPtr 8 = readWords im bPtr 8 :=
    imemAgreeOutside_readWords hMidAg hbHi hbAl (Or.inr (by omega))
  have hMidA : readWords imMid aPtr 8 = readWords im aPtr 8 :=
    imemAgreeOutside_readWords hMidAg haHi haAl (Or.inr (by omega))
  have hMidSave : ∀ k, (k = 48 ∨ k = 52 ∨ k = 56) →
      imMid.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) =
        imPro.readWord ((sp' + BitVec.ofNat 32 k).extractLsb' 2 10) := fun k hk => by
    rw [h4Mid _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl | rfl <;> omega)),
      hP1Ag _ (Or.inr (by rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega),
      addr_add_toNat (by omega)]; rcases hk with rfl | rfl | rfl <;> omega))]
  have hMid56 : imMid.readWord ((sp' + 56#32).extractLsb' 2 10) = aPtr :=
    (hMidSave 56 (Or.inr (Or.inr rfl))).trans (WordMem.readWord_writeWord_same _ _ _)
  have hMid52 : imMid.readWord ((sp' + 52#32).extractLsb' 2 10) = out :=
    (hMidSave 52 (Or.inr (Or.inl rfl))).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  have hMid48 : imMid.readWord ((sp' + 48#32).extractLsb' 2 10) = ra :=
    (hMidSave 48 (Or.inl rfl)).trans (by
      rw [WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_ne _ (addr_idx_ne (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega)]; omega)
        (by rw [addr_add_toNat (by omega), addr_add_toNat (by omega)]; omega)),
        WordMem.readWord_writeWord_same])
  dsimp only [imMid, write4HiWords] at hMid56
  rw [hMid56] at heMP
  have heBeq := coreExec_branch_tgt c2Img 2 0x01de 0 .x11 .x0 16 2 0x01ee#32 0x01e0#32
    c2_midbeq_chk (by decide) (by decide) hldMid (c := ⟨0x01de#32,
      ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, aPtr, bPtr,
        x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) rfl rfl rfl
  have hBrF : branchTaken 0 aPtr 0#32 = false := by simp [branchTaken, beq_false_of_ne haNz]
  simp only [getSReg, BioRegs.get, hBrF, Bool.false_eq_true, ↓reduceIte] at heBeq
  obtain ⟨heMM, _, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01e0 4 c2MulMidMemOps c2_midmem_dec
    (c := ⟨0x01e0#32, ⟨ra1, sp', x3_1, x4_1, w0, w1, w2, x8_1, x9_1, x10_1, aPtr, bPtr,
      x13_1, x14_1, x15_1⟩, w3, em1, false, none⟩) (im := imMid) (inVals :=
        []) hldMid rfl rfl rfl (by
      dsimp only [c2MulMidMemOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
      exact ⟨haLoc 16 (by omega) rfl, haLoc 20 (by omega) rfl, haLoc 24 (by omega) rfl,
        haLoc 28 (by omega) rfl, trivial⟩)
  dsimp only [c2MulMidMemOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heMM
  simp only [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl] at heMM
  have hpcMM : 0x01e0#32 + 2#32 + 2#32 + 4#32 + 4#32 = 0x01ec#32 := by decide
  rw [hpcMM] at heMM
  have hMidA4 : imMid.readWord ((aPtr + 16#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 16#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 4 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA5 : imMid.readWord ((aPtr + 20#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 20#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 5 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA6 : imMid.readWord ((aPtr + 24#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 24#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 6 0#32) hMidA; simpa [readWords_8_eq] using this
  have hMidA7 : imMid.readWord ((aPtr + 28#32).extractLsb' 2 10) =
      im.readWord ((aPtr + 28#32).extractLsb' 2 10) := by
    have := congrArg (·.getD 7 0#32) hMidA; simpa [readWords_8_eq] using this
  rw [hMidA4, hMidA5, hMidA6, hMidA7] at heMM
  have heJ2 := coreExec_jal_tgt c2Img 2 0x01ec .x0 10 2 0x01ee#32 0x01f6#32
    c2_midjal_chk (by decide) (by decide) hldMid (c := ⟨0x01ec#32,
      ⟨ra1, sp', im.readWord ((aPtr + 24#32).extractLsb' 2 10),
        im.readWord ((aPtr + 28#32).extractLsb' 2 10), w0, w1, w2,
        im.readWord ((aPtr + 16#32).extractLsb' 2 10),
        im.readWord ((aPtr + 20#32).extractLsb' 2 10), x10_1, aPtr, bPtr, x13_1, x14_1, x15_1⟩,
      w3, em1, false, none⟩) rfl rfl rfl
  simp only [setSReg] at heJ2
  obtain ⟨heI2, _, _, _⟩ := coreExec_of_sl_eq c2Img 2 0x01f6 7 c2MulP2InitOps c2_p2init_dec
    (c := ⟨0x01f6#32, ⟨ra1, sp', im.readWord ((aPtr + 24#32).extractLsb' 2 10),
      im.readWord ((aPtr + 28#32).extractLsb' 2 10), w0, w1, w2,
      im.readWord ((aPtr + 16#32).extractLsb' 2 10),
      im.readWord ((aPtr + 20#32).extractLsb' 2 10), x10_1, aPtr, bPtr, x13_1, x14_1, x15_1⟩,
      w3, em1, false, none⟩)
    (im := imMid) (inVals := []) hldMid rfl rfl rfl (by
      dsimp only [c2MulP2InitOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [c2MulP2InitOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heI2
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, BitVec.zero_add] at heI2
  have hpcI2 : 0x01f6#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0204#32 := by decide
  rw [hpcI2] at heI2
  -- 4. Pass 2 loop + epilogue (0x0204 -> 0x03bc)
  have hMidLo4 : readWords imMid sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords h4Mid (by omega) (by omega) (Or.inl (by omega)),
      write8_readLo4 _ sp' o0 o1 o2 o3 o4 o5 o6 o7 (by omega) (by omega)]
  have hMidHi8 : readWords imMid (sp' + 16#32) 8 = [o4, o5, o6, o7, w0, w1, w2, w3] :=
    write4Hi_write8_readHi8 imPro sp' o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 (by omega) (by omega)
      h4Mid
  obtain ⟨u4, u5, u6, u7, u8, u9, u10, u11, t12, t13, t14, t15, imP2, sP2, heP2, hldP2,
    htrP2, hpwP2, hpcP2, h1P2, h2P2, h3P2, h5P2, h6P2, h10P2, hemP2, hP2Ag, hP2Hi8, hmP2⟩ :=
    p2LoopEpi_exec c2Img 2 c2_p2_chk (im := imMid) (sp := sp') (bPtr := bPtr)
      (a4 := im.readWord ((aPtr + 16#32).extractLsb' 2 10))
      (a5 := im.readWord ((aPtr + 20#32).extractLsb' 2 10))
      (a6 := im.readWord ((aPtr + 24#32).extractLsb' 2 10))
      (a7 := im.readWord ((aPtr + 28#32).extractLsb' 2 10))
      hldMid hbHi hbAl
      (by change 4 * 975 ≤ _; omega) (by omega) (by omega) (Or.inl (by omega))
  rw [hMid48] at h1P2; rw [hMid52] at h10P2; rw [hMidB, hMidHi8] at hmP2
  -- 5. .Lreduce512 (0x03bc -> ret)
  obtain ⟨cF, imF, heRed, hldF, htrF, hpwF, hpcF, h1F, h2F, h10F, _, _, hRedAg, h12F, hMod⟩ :=
    c2_reduce512_spec hldP2 htrP2 hpwP2 hpcP2 h2P2 h10P2
      (by omega) (by omega) (by omega) (by omega) hoHi hoAl (Or.inl (by omega))
  have hP2Lo4 : readWords imP2 sp' 4 = [o0, o1, o2, o3] := by
    rw [imemAgreeOutside_readWords hP2Ag (by omega) (by omega) (Or.inl (by omega)), hMidLo4]
  have hAllFrame : imemAgreeOutside im imP2 (sp'.toNat / 4) (sp'.toNat / 4 + 15) :=
    hMidAg.trans (imemAgreeOutside_widen hP2Ag (by omega) (by omega))
  have heAll := coreExec_cast_evs (e2 := c2FeMulMemEvs)
    (heP1a.trans (heJ1.trans (heP1b.trans (heP1.trans (heMP.trans (heBeq.trans (heMM.trans
      (heJ2.trans (heI2.trans (heP2.trans heRed)))))))))) (by
      simp only [c2FeMulMemEvs, List.map, List.cons_append, List.nil_append, List.append_assoc])
  refine ⟨cF, imF, heAll, hldF, htrF, hpwF, by rw [hpcF, h1P2], by rw [h1F, h1P2],
    by rw [h2F, hsp'Back], h10F, h12F, ?_, ?_⟩
  · intro idx hFr hOut
    exact imemAgreeOutside_combine2 hAllFrame hRedAg idx (by omega) hOut
  · rw [hMod, readWords_12_split, hP2Lo4, hP2Hi8, h3P2, hemP2, h6P2, h5P2]
    have hBsLen : (readWords im bPtr 8).length = 8 := rfl
    have hRec := feMul_recombine_val hBsLen hmP1 hmP2
    simp only [List.cons_append, List.nil_append] at hRec ⊢
    rw [hRec, readWords_8_eq im aPtr]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
