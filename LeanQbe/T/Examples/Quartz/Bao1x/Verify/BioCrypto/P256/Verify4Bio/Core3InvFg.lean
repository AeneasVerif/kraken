/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvFgDe

/-!
# Core 3 SafeGCD `iv_update_fg` (`P256.Verify4Bio.Core3InvFg`)

Exact `CoreIoExec 3` verification of `iv_update_fg` (`0x6b0..0x77a`), computing
`out = (s0 * f + s1 * g) / 2^30` in `k + 1` signed 32-bit limbs (`1 ≤ k ≤ 8`), supporting both
disjoint output (`f'`) and in-place output (`pOut = pG`, for `g'`), returning `a4 = out[k]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
     readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpB {cid b d r1 r2 c p} : MegaMiniPre cid (.bin b d r1 r2) c p = True := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem mpL {cid d b o c p} :
    MegaMiniPre cid (.lw d b o) c p = isLocalWordAddr (getSReg c b + o.toBitVec.setWidth 32) :=
  rfl
private theorem mpS {cid s b o c p} :
    MegaMiniPre cid (.sw s b o) c p =
      isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32) := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exB {b d r1 r2 sz c im p} :
    execMegaMini (.bin b d r1 r2) sz c im p =
      ({ setSReg c d (evalMegaBinOp b (getSReg c r1) (getSReg c r2))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exI {i d r1 v sz c im p} :
    execMegaMini (.imm i d r1 v) sz c im p =
      ({ setSReg c d (evalMegaImmOp c.pc i (getSReg c r1) v)
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exL {d b o sz c im p} :
    execMegaMini (.lw d b o) sz c im p =
      ({ setSReg c d (im.readWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exS {s b o sz c im p} :
    execMegaMini (.sw s b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c s),
       p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebO {a b} : evalMegaBinOp .or a b = (a ||| b) := rfl
private theorem ebU {a b} : evalMegaBinOp .sltu a b = (if a.ult b then 1#32 else 0#32) := rfl
private theorem ebM {a b} : evalMegaBinOp .mul a b = a * b := rfl
private theorem ebH {a b} : evalMegaBinOp .mulh a b = rvMulh a b := rfl
private theorem ebHs {a b} : evalMegaBinOp .mulhsu a b = rvMulhsu a b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiSl {pc a v} : evalMegaImmOp pc .slli a v = a <<< v.toBitVec.toNat := rfl
private theorem eiSr {pc a v} :
    evalMegaImmOp pc .srli a v = a.ushiftRight v.toBitVec.toNat := rfl
private theorem eiSa {pc a v} :
    evalMegaImmOp pc .srai a v = a.sshiftRight v.toBitVec.toNat := rfl


private theorem c3fg2_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3fg2_dec_step (pc : Nat) (rd : Reg) (sz : Nat)
    (hdec : decodeMegaBlock 3 pc 1 = some [(pc, .imm .addi rd rd (-1), sz)])
    (hw : isWritableSReg rd = true) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = w32 pc + w32 sz ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 rd = getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32 ∧
      ∀ r, r ≠ rd → getSReg c1 r = getSReg c0 r := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi rd rd (-1), sz)]
  let r := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 3 1 pc ops hdec c0 im0 [] hpc hnt hnp hld (by trivial)
  refine ⟨r.2.2.2, r.1, rfl, hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by change c0.pc + w32 sz = w32 pc + w32 sz; rw [hpc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    by change getSReg { setSReg c0 rd (getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32)
         with pc := c0.pc + w32 sz } rd = _
       rw [getSReg_with_pc, getSReg_setSReg_same _ hw],
    fun reg hne => by
      change getSReg { setSReg c0 rd _ with pc := _ } reg = getSReg c0 reg
      rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]⟩

private theorem c3fg2_dec_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-! ## 1. 30-bit Shift-Right Word-Combine Arithmetic -/

/-- Combine adjacent words shifted right by 30: `(lo >>> 15 >>> 15) ||| (hi <<< 2)`. -/
def shr30Combine (lo hi : W32) : W32 :=
  (lo.ushiftRight 15).ushiftRight 15 ||| (hi <<< 2)

theorem shr30Combine_toNat (lo hi : W32) :
    (shr30Combine lo hi).toNat = lo.toNat / 2 ^ 30 + (hi.toNat % 2 ^ 30) * 4 := by
  unfold shr30Combine
  have h1 : ((lo.ushiftRight 15).ushiftRight 15).toNat = lo.toNat / 2 ^ 30 := by
    rw [show (lo.ushiftRight 15).ushiftRight 15 = (lo >>> 15) >>> 15 from rfl,
      BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h2 : (hi <<< 2).toNat = (hi.toNat % 2 ^ 30) * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hhi := hi.isLt
    lia
  have hloLt : lo.toNat / 2 ^ 30 < 4 := by have := lo.isLt; lia
  have hdisj : ((lo.ushiftRight 15).ushiftRight 15 &&& (hi <<< 2)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h2lt : i < 2
    · rw [BitVec.getLsbD_shiftLeft]
      have : ¬ 2 ≤ i := by lia
      simp [this]
    · have : ((lo.ushiftRight 15).ushiftRight 15).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hiLt, BitVec.getElem_eq_testBit_toNat, h1]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat / 2 ^ 30 < 2 ^ 2 by lia)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)))
      rw [this]; rfl
  have hadd : (lo.ushiftRight 15).ushiftRight 15 ||| (hi <<< 2) =
      (lo.ushiftRight 15).ushiftRight 15 + (hi <<< 2) :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hadd, BitVec.toNat_add, h1, h2]
  have hhi := hi.isLt
  lia

theorem shr30Combine_toInt_top (lo top : W32)
    (hloB : -(2 ^ 29 : Int) ≤ top.toInt) (hhiB : top.toInt < 2 ^ 29) :
    (shr30Combine lo top).toInt = (lo.toNat / 2 ^ 30 : Int) + 4 * top.toInt := by
  have hn := shr30Combine_toNat lo top
  have hloLt : lo.toNat / 2 ^ 30 < 4 := by have := lo.isLt; lia
  have htopEq := bv32_toInt_eq top
  have htopLt := top.isLt
  rw [bv32_toInt_eq, hn]
  split at htopEq <;> split <;> lia

theorem shr30Combine_exact_step (lo hi : W32) :
    ((shr30Combine lo hi).toNat : Int) * 2 ^ 30 + (lo.toNat % 2 ^ 30 : Int) =
      (lo.toNat : Int) + (hi.toNat % 2 ^ 30 : Int) * 2 ^ 32 := by
  have hn := shr30Combine_toNat lo hi
  have hdiv : (lo.toNat / 2 ^ 30) * 2 ^ 30 + lo.toNat % 2 ^ 30 = lo.toNat := by lia
  lia

/-! ## 2. Certified `iv_update_fg` Blocks (`0x6b0..0x77a`) -/

private noncomputable def c3FgInitOpsA1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x6b0, .lw .x13 .x11 0, 2), (0x6b2, .lw .x14 .x12 0, 2),
   (0x6b4, .bin .mul .x7 .x8 .x13, 4), (0x6b8, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x6bc, .bin .mul .x13 .x9 .x14, 4)]
private noncomputable def c3FgInitOpsA2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x6c0, .bin .mulhsu .x4 .x9 .x14, 4), (0x6c4, .bin .add .x7 .x7 .x13, 2),
   (0x6c6, .imm .addi .x11 .x11 4, 2), (0x6c8, .bin .sltu .x13 .x7 .x13, 4),
   (0x6cc, .imm .addi .x12 .x12 4, 2)]

private noncomputable def c3FgInitOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x6d0, .bin .add .x5 .x3 .x4, 4), (0x6d4, .bin .add .x5 .x5 .x13, 4)]

private noncomputable def c3FgLoopOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x6dc, .lw .x13 .x11 0, 2), (0x6de, .lw .x14 .x12 0, 2),
   (0x6e0, .bin .mul .x15 .x8 .x13, 4), (0x6e4, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x6e8, .bin .mul .x13 .x9 .x14, 4), (0x6ec, .bin .mulhsu .x4 .x9 .x14, 4)]
private noncomputable def c3FgLoopOps2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x6f0, .bin .add .x15 .x15 .x13, 2), (0x6f2, .imm .addi .x11 .x11 4, 2),
   (0x6f4, .bin .sltu .x13 .x15 .x13, 4), (0x6f8, .bin .add .x15 .x15 .x5, 2),
   (0x6fa, .imm .addi .x12 .x12 4, 2), (0x6fc, .bin .sltu .x14 .x15 .x5, 4)]
private noncomputable def c3FgLoopOps3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x700, .imm .srai .x5 .x5 31, 4), (0x704, .bin .add .x3 .x3 .x4, 2),
   (0x706, .bin .add .x5 .x5 .x3, 2), (0x708, .bin .add .x5 .x5 .x13, 2),
   (0x70a, .bin .add .x5 .x5 .x14, 2), (0x70c, .imm .srli .x7 .x7 15, 4)]
private noncomputable def c3FgLoopOps4 : List (Nat × MegaMiniOp × Nat) :=
  [(0x710, .imm .srli .x7 .x7 15, 4), (0x714, .imm .slli .x13 .x15 2, 4),
   (0x718, .bin .or .x7 .x7 .x13, 4), (0x71c, .sw .x7 .x10 0, 4),
   (0x720, .bin .add .x7 .x0 .x15, 2), (0x722, .imm .addi .x10 .x10 4, 2)]

private noncomputable def c3FgTopOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x72a, .lw .x13 .x11 0, 2), (0x72c, .lw .x14 .x12 0, 2),
   (0x72e, .bin .mul .x15 .x8 .x13, 4), (0x732, .bin .mulh .x3 .x8 .x13, 4),
   (0x736, .bin .mul .x13 .x9 .x14, 4), (0x73a, .bin .mulh .x4 .x9 .x14, 4)]
private noncomputable def c3FgTopOps2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x73e, .bin .add .x15 .x15 .x13, 2), (0x740, .bin .sltu .x13 .x15 .x13, 4),
   (0x744, .bin .add .x15 .x15 .x5, 2), (0x746, .bin .sltu .x14 .x15 .x5, 4),
   (0x74a, .imm .srai .x5 .x5 31, 4), (0x74e, .bin .add .x3 .x3 .x4, 2)]
private noncomputable def c3FgTopOps3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x750, .bin .add .x5 .x5 .x3, 2), (0x752, .bin .add .x5 .x5 .x13, 2),
   (0x754, .bin .add .x5 .x5 .x14, 2), (0x756, .imm .srli .x7 .x7 15, 4),
   (0x75a, .imm .srli .x7 .x7 15, 4)]
private noncomputable def c3FgTopOps4 : List (Nat × MegaMiniOp × Nat) :=
  [(0x75e, .imm .slli .x13 .x15 2, 4), (0x762, .bin .or .x7 .x7 .x13, 4),
   (0x766, .sw .x7 .x10 0, 4), (0x76a, .imm .srli .x15 .x15 15, 2),
   (0x76c, .imm .srli .x15 .x15 15, 2)]
private noncomputable def c3FgTopOps5 : List (Nat × MegaMiniOp × Nat) :=
  [(0x76e, .imm .slli .x5 .x5 2, 4), (0x772, .bin .or .x15 .x15 .x5, 4),
   (0x776, .sw .x15 .x10 4, 2), (0x778, .bin .add .x14 .x0 .x15, 2)]

private theorem cert_fgInitA1 : decodeMegaBlock 3 0x6b0 5 = some c3FgInitOpsA1 := by decide
private theorem cert_fgInitA2 : decodeMegaBlock 3 0x6c0 5 = some c3FgInitOpsA2 := by decide
private theorem cert_fgDec0 :
    decodeMegaBlock 3 0x6ce 1 = some [(0x6ce, .imm .addi .x6 .x6 (-1), 2)] := by decide
private theorem cert_fgInitB : decodeMegaBlock 3 0x6d0 2 = some c3FgInitOpsB := by decide
private theorem cert_fgBrTop : checkBranchAt 3 0x6d8 0 .x6 .x0 82 4 = true := by decide
private theorem cert_fgLoop1 : decodeMegaBlock 3 0x6dc 6 = some c3FgLoopOps1 := by decide
private theorem cert_fgLoop2 : decodeMegaBlock 3 0x6f0 6 = some c3FgLoopOps2 := by decide
private theorem cert_fgLoop3 : decodeMegaBlock 3 0x700 6 = some c3FgLoopOps3 := by decide
private theorem cert_fgLoop4 : decodeMegaBlock 3 0x710 6 = some c3FgLoopOps4 := by decide
private theorem cert_fgDec1 :
    decodeMegaBlock 3 0x724 1 = some [(0x724, .imm .addi .x6 .x6 (-1), 2)] := by decide
private theorem cert_fgBrLoop : checkBranchAt 3 0x726 1 .x6 .x0 (-74) 4 = true := by decide
private theorem cert_fgTop1 : decodeMegaBlock 3 0x72a 6 = some c3FgTopOps1 := by decide
private theorem cert_fgTop2 : decodeMegaBlock 3 0x73e 6 = some c3FgTopOps2 := by decide
private theorem cert_fgTop3 : decodeMegaBlock 3 0x750 5 = some c3FgTopOps3 := by decide
private theorem cert_fgTop4 : decodeMegaBlock 3 0x75e 5 = some c3FgTopOps4 := by decide
private theorem cert_fgTop5 : decodeMegaBlock 3 0x76e 4 = some c3FgTopOps5 := by decide
private theorem cert_fgRet : checkJalrAt 3 0x77a .x1 = true := by decide

private theorem addr_off_local_fg (p : W32) (off : Nat) (_hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isLocalWordAddr (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  exact ⟨by lia, by lia⟩

private theorem addr_off_stack_fg (p : W32) (off : Nat) (hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isMegaStackWordAddr 3 (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  exact ⟨by lia, by lia, by lia⟩

private theorem fg_mid_step_alg {osTl comb prev outW prevMod outMod lastRem tTop tMid tIn
    s0 s1 f0 g0 fTl gTl B P : Int}
    (hlin : osTl * 2 ^ 30 + outMod + lastRem * P + tTop * (B * P) =
      outW + B * (s0 * fTl + s1 * gTl + tMid))
    (hcomb : comb * 2 ^ 30 + prevMod = prev + outMod * B)
    (hst : outW + tMid * B = s0 * f0 + s1 * g0 + tIn) :
    (comb + B * osTl) * 2 ^ 30 + prevMod + lastRem * (B * P) + tTop * (B * (B * P)) =
      prev + B * (s0 * (f0 + B * fTl) + s1 * (g0 + B * gTl) + tIn) := by
  grobner

private theorem fg_big_eq_alg {osMid wPen w0 w0Mod lastW lastMod topLo topDiv topMod topHi
    t0 tTop s0 s1 f0 g0 fMid gMid fTop gTop P : Int}
    (hstep0 : w0 + t0 * 2 ^ 32 = s0 * f0 + s1 * g0)
    (hlinMid : osMid * 2 ^ 30 + w0Mod + (lastW - lastMod) * P + tTop * (2 ^ 32 * P) =
      w0 + 2 ^ 32 * (s0 * fMid + s1 * gMid + t0))
    (htop : topLo + topHi * 2 ^ 32 = s0 * fTop + s1 * gTop + tTop)
    (hcomb : wPen * 2 ^ 30 + lastMod = lastW + topMod * 2 ^ 32)
    (hdiv : topDiv * 2 ^ 30 + topMod = topLo) :
    (osMid + wPen * P) * 2 ^ 30 + w0Mod + (topDiv + 4 * topHi) * 2 ^ 30 * (2 ^ 32 * P) =
      s0 * (f0 + 2 ^ 32 * (fMid + fTop * P)) + s1 * (g0 + 2 ^ 32 * (gMid + gTop * P)) := by
  grobner

private theorem fg_mod30_alg {K a b c d z : Int} (h : a * K + b + c * K * d = K * z) :
    b = K * (z - a - c * d) := by
  grind

private theorem fg_div30_alg {K a c d z : Int} (h : a * K + 0 + c * K * d = K * z) :
    K * (a + c * d) = K * z := by
  grind

private theorem fg_pre_lt_alg {m w P : Int} (hm : m < P) (hP : 0 ≤ P) (hw : w + 1 ≤ 2 ^ 32) :
    m + w * P < 2 ^ 32 * P := by
  have h1 := Int.mul_le_mul_of_nonneg_right hw hP
  rw [Int.add_mul, Int.one_mul] at h1
  lia

private theorem fg_top_bound_alg {pre top z P : Int}
    (hP : 0 < P) (hpre0 : 0 ≤ pre) (hpreP : pre < P)
    (heq : pre + top * P = z)
    (hlo : -(2 ^ 31 * P) ≤ z) (hhi : z < 2 ^ 31 * P) :
    -(2 ^ 31 : Int) ≤ top ∧ top < 2 ^ 31 := by
  constructor
  · exact Classical.byContradiction fun hlt => by
      have hle : top ≤ -(2 ^ 31 : Int) - 1 := by lia
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hP)
      have : (-(2 ^ 31 : Int) - 1) * P = -(2 ^ 31 * P) - P := by grobner
      lia
  · exact Classical.byContradiction fun hge => by
      have hge' : (2 ^ 31 : Int) ≤ top := by lia
      have hm := Int.mul_le_mul_of_nonneg_right hge' (Int.le_of_lt hP)
      lia

private theorem fg_os_int_eq (osMid : L32) (wPen wFin : W32) (k : Nat) (hk1 : 1 ≤ k)
    (hosMidL : osMid.length = k - 1) :
    words32Int (osMid ++ [wPen, wFin]) =
      (words32Nat osMid : Int) + (wPen.toNat : Int) * 2 ^ (32 * (k - 1)) +
        wFin.toInt * 2 ^ (32 * k) := by
  have hsplit : ∀ (l : L32) (n : Nat) (hn1 : 1 ≤ n) (hl : l.length = n),
      words32Int l = (words32Nat (l.take (n - 1)) : Int) +
        (l[n - 1]'(by lia)).toInt * 2 ^ (32 * (n - 1)) := by
    intro l n hn1 hl
    induction l generalizing n with
    | nil => simp at hl; lia
    | cons a tl ih =>
      cases tl with
      | nil =>
        have : n = 1 := by simpa using hl.symm
        subst this; simp [words32Int, words32Nat]
      | cons b tl2 =>
        have hn2 : 2 ≤ n := by simp at hl; lia
        have htlL : (b :: tl2).length = n - 1 := by simp only [List.length_cons] at hl ⊢; lia
        rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _), ih (n - 1) (by lia) htlL]
        have hidx : (a :: b :: tl2)[n - 1]'(by lia) = (b :: tl2)[n - 1 - 1]'(by lia) := by
          cases n with | zero => lia | succ n1 => cases n1 with | zero => lia | succ n2 => rfl
        have htk : (a :: b :: tl2).take (n - 1) = a :: (b :: tl2).take (n - 1 - 1) := by
          cases n with | zero => lia | succ n1 => cases n1 with | zero => lia | succ n2 => rfl
        rw [hidx, htk, words32Nat_cons]
        have hp : (2 : Int) ^ (32 * (n - 1)) = 2 ^ 32 * 2 ^ (32 * (n - 1 - 1)) := by
          rw [show 32 * (n - 1) = 32 + 32 * (n - 1 - 1) by lia, Int.pow_add]
        rw [hp]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        grobner
  have hosL : (osMid ++ [wPen, wFin]).length = k + 1 := by simp [hosMidL]; lia
  rw [hsplit (osMid ++ [wPen, wFin]) (k + 1) (by lia) hosL]
  have htake : (osMid ++ [wPen, wFin]).take (k + 1 - 1) = osMid ++ [wPen] := by
    rw [show k + 1 - 1 = (k - 1) + 1 by lia,
      show osMid ++ [wPen, wFin] = (osMid ++ [wPen]) ++ [wFin] by simp,
      List.take_left' (by simp [hosMidL])]
  have hlast : (osMid ++ [wPen, wFin])[k + 1 - 1]'(by lia) = wFin := by
    rw [List.getElem_append_right (by lia)]
    simp [hosMidL, show k - (k - 1) = 1 by lia]
  have hnatTake : words32Nat (osMid ++ [wPen]) =
    words32Nat osMid + wPen.toNat * 2 ^ (32 * (k - 1)) := by
    rw [words32Nat_append, hosMidL]; simp [words32Nat, Nat.mul_comm]
  rw [htake, hlast, hnatTake, show k + 1 - 1 = k by lia]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]

private theorem fg_top_hi_bound {osMidN wPenN topLoN k : Nat} {topHiI zOut : Int}
    (hk1 : 1 ≤ k) (hosMidLt : osMidN < 2 ^ (32 * (k - 1))) (hwPenLt : wPenN < 2 ^ 32)
    (htopLoLt : topLoN < 2 ^ 32)
    (hDiv30 : (osMidN : Int) + (wPenN : Int) * 2 ^ (32 * (k - 1)) +
      ((topLoN / 2 ^ 30 : Int) + 4 * topHiI) * 2 ^ (32 * k) = zOut)
    (hRange : -(2 ^ (32 * (k + 1) - 1) : Int) ≤ zOut ∧ zOut < 2 ^ (32 * (k + 1) - 1)) :
    -(2 ^ 29 : Int) ≤ topHiI ∧ topHiI < 2 ^ 29 := by
  have hpreGe : (0 : Int) ≤ (osMidN : Int) + (wPenN : Int) * 2 ^ (32 * (k - 1)) := by
    have h1 : (0 : Int) ≤ 2 ^ (32 * (k - 1)) := Int.pow_nonneg (by decide)
    have h2 := Int.mul_nonneg (Int.natCast_nonneg wPenN) h1
    lia
  have hpreLt : (osMidN : Int) + (wPenN : Int) * 2 ^ (32 * (k - 1)) < 2 ^ (32 * k) := by
    have hpEq : (2 : Int) ^ (32 * k) = 2 ^ 32 * 2 ^ (32 * (k - 1)) := by
      rw [show 32 * k = 32 * (k - 1) + 32 by lia, Int.pow_add, Int.mul_comm]
    have hmI : (osMidN : Int) < (2 : Int) ^ (32 * (k - 1)) := by
      have hltI := Int.ofNat_lt.mpr hosMidLt
      simpa only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] using hltI
    rw [hpEq]
    exact fg_pre_lt_alg hmI (Int.pow_nonneg (by decide)) (by lia)
  have hPowEq : (2 : Int) ^ (32 * (k + 1) - 1) = 2 ^ 31 * 2 ^ (32 * k) := by
    rw [show 32 * (k + 1) - 1 = 32 * k + 31 by lia, Int.pow_add, Int.mul_comm]
  have hPowPos : (0 : Int) < 2 ^ (32 * k) := Int.pow_pos (by decide)
  have hloDiv : (0 : Int) ≤ (topLoN / 2 ^ 30 : Int) ∧ (topLoN / 2 ^ 30 : Int) < 4 := by lia
  rw [hPowEq] at hRange
  have hm := fg_top_bound_alg hPowPos hpreGe hpreLt hDiv30 hRange.1 hRange.2
  omega

private theorem c3_fg_mid_loop_exec (m : Nat) (hm : m ≤ 7) :
    ∀ (c0 : CSt) (im0 : Imem) (pOut pF pG s0 s1 prevW tIn : W32) (fs gs : L32),
      fs.length = m + 1 → gs.length = m + 1 →
      s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30 → tIn.toInt.natAbs ≤ 2 ^ 30 →
      c0.pc = (if m = 0 then 0x72a#32 else 0x6dc#32) →
      c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pOut → getSReg c0 .x11 = pF → getSReg c0 .x12 = pG →
      getSReg c0 .x8 = s0 → getSReg c0 .x9 = s1 → getSReg c0 .x7 = prevW →
      getSReg c0 .x5 = tIn → getSReg c0 .x6 = w32 m →
      megaImageBytes 3 ≤ pOut.toNat → pOut.toNat % 4 = 0 → pOut.toNat + 4 * (m + 2) ≤ 0x1000 →
      megaImageBytes 3 ≤ pF.toNat → pF.toNat % 4 = 0 → pF.toNat + 4 * (m + 1) ≤ 0x1000 →
      readWords im0 pF (m + 1) = fs →
      megaImageBytes 3 ≤ pG.toNat → pG.toNat % 4 = 0 → pG.toNat + 4 * (m + 1) ≤ 0x1000 →
      readWords im0 pG (m + 1) = gs →
      (pOut.toNat + 4 * (m + 2) ≤ pF.toNat ∨ pF.toNat + 4 * (m + 1) ≤ pOut.toNat) →
      (pOut + 4#32 = pG ∨ pOut.toNat + 4 * (m + 2) ≤ pG.toNat ∨
        pG.toNat + 4 * (m + 1) ≤ pOut.toNat) →
      ∃ tr c1 im1 os lastW tTop,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x72a#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + m) ∧
        os.length = m ∧ readWords im1 pOut m = os ∧
        getSReg c1 .x10 = pOut + w32 (4 * m) ∧
        getSReg c1 .x11 = pF + w32 (4 * m) ∧
        getSReg c1 .x12 = pG + w32 (4 * m) ∧
        getSReg c1 .x7 = lastW ∧ getSReg c1 .x5 = tTop ∧
        tTop.toInt.natAbs ≤ 2 ^ 30 ∧
        (words32Nat os : Int) * 2 ^ 30 + (prevW.toNat % 2 ^ 30 : Int) +
          ((lastW.toNat : Int) - (lastW.toNat % 2 ^ 30 : Int)) * 2 ^ (32 * m) +
          tTop.toInt * 2 ^ (32 * (m + 1)) =
          (prevW.toNat : Int) + 2 ^ 32 * (s0.toInt * (words32Nat (fs.take m) : Int) +
            s1.toInt * (words32Nat (gs.take m) : Int) + tIn.toInt) ∧
        getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
        getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧
        getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction m with
  | zero =>
    intro c0 im0 pOut pF pG s0 s1 prevW tIn fs gs _ _ _ ht hpc hnt hnp hld
      h10 h11 h12 h8 h9 h7 h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [↓reduceIte] at hpc
    refine ⟨[], c0, im0, [], prevW, tIn, rfl,
      CoreIoExec.nil (fun c im h => ⟨h.1, h.2, h.1 ▸ hnt, h.1 ▸ hnp, h.2 ▸ hld⟩),
      hpc, hnt, hnp, hld, fun _ _ => rfl, rfl, rfl,
      by simp [h10], by simp [h11], by simp [h12], h7, h5, ht, ?_, rfl, rfl, h8, h9, rfl, rfl⟩
    simp only [words32Nat, List.take_zero, Nat.mul_zero, Int.natCast_zero]
    lia
  | succ m' ih =>
    intro c0 im0 pOut pF pG s0 s1 prevW tIn fs gs hfsL hgsL hs ht hpc hnt hnp hld
      h10 h11 h12 h8 h9 h7 h5 h6 hoLo ho4 hoHi hfLo hf4 hfHi hfRd hgLo hg4 hgHi hgRd hdisjF hdisjG
    rw [ite_eq_right (by lia)] at hpc
    rcases fs with _ | ⟨f0, fsTl⟩; · simp at hfsL
    rcases gs with _ | ⟨g0, gsTl⟩; · simp at hgsL
    have hfsTlL : fsTl.length = m' + 1 := by simpa using hfsL
    have hgsTlL : gsTl.length = m' + 1 := by simpa using hgsL
    have hf0Rd : im0.readWord (pF.extractLsb' 2 10) = f0 := by
      have h := congrArg List.head? hfRd
      rw [readWords_cons im0 pF (m' + 1) (by lia)] at h
      simpa using h
    have hg0Rd : im0.readWord (pG.extractLsb' 2 10) = g0 := by
      have h := congrArg List.head? hgRd
      rw [readWords_cons im0 pG (m' + 1) (by lia)] at h
      simpa using h
    have hfTlRd : readWords im0 (pF + 4#32) (m' + 1) = fsTl := by
      have h := congrArg List.tail hfRd
      rw [readWords_cons im0 pF (m' + 1) (by lia)] at h
      simpa using h
    have hgTlRd : readWords im0 (pG + 4#32) (m' + 1) = gsTl := by
      have h := congrArg List.tail hgRd
      rw [readWords_cons im0 pG (m' + 1) (by lia)] at h
      simpa using h
    have hfLoc : isLocalWordAddr pF := by
      have h := addr_off_local_fg pF 0 hfLo hf4 (by lia); simpa using h
    have hgLoc : isLocalWordAddr pG := by
      have h := addr_off_local_fg pG 0 hgLo hg4 (by lia); simpa using h
    have hoStk : isMegaStackWordAddr 3 pOut := by
      have h := addr_off_stack_fg pOut 0 hoLo ho4 (by lia); simpa using h
    let outW := s0 * f0 + s1 * g0 + tIn
    let c1w : W32 := if (s0 * f0 + s1 * g0).ult (s1 * g0) then 1#32 else 0#32
    let c2w : W32 := if outW.ult tIn then 1#32 else 0#32
    let tMid := tIn.sshiftRight 31 + (rvMulhsu s0 f0 + rvMulhsu s1 g0) + c1w + c2w
    let combW := shr30Combine prevW outW
    let im1 := im0.writeWord (pOut.extractLsb' 2 10) combW
    have hsh15 : (15 : Int64).toBitVec.toNat = 15 := rfl
    have hsh2 : (2 : Int64).toBitVec.toNat = 2 := rfl
    have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    let rB1 := evalMegaBlock c3FgLoopOps1 c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 6 0x6dc c3FgLoopOps1 cert_fgLoop1 c0 im0 []
      hpc hnt hnp hld (by simp only [c3FgLoopOps1, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hfLoc, hgLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x6f0#32 := hcB1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := hcB1 ▸ (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none := hcB1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x1 = getSReg c0 .x1 ∧ getSReg cB1 .x2 = getSReg c0 .x2 ∧
        getSReg cB1 .x3 = rvMulhsu s0 f0 ∧ getSReg cB1 .x4 = rvMulhsu s1 g0 ∧
        getSReg cB1 .x5 = tIn ∧ getSReg cB1 .x6 = w32 (m' + 1) ∧ getSReg cB1 .x7 = prevW ∧
        getSReg cB1 .x8 = s0 ∧ getSReg cB1 .x9 = s1 ∧ getSReg cB1 .x10 = pOut ∧
        getSReg cB1 .x11 = pF ∧ getSReg cB1 .x12 = pG ∧
        getSReg cB1 .x13 = s1 * g0 ∧ getSReg cB1 .x15 = s0 * f0 := by
      rw [← hcB1]
      simp only [rB1, c3FgLoopOps1, evC, ev0, exB, exL, ebM, ebHs,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h6, h7, h8, h9, h10,
          h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hf0Rd, hg0Rd, and_self]
    let rB2 := evalMegaBlock c3FgLoopOps2 cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 6 0x6f0 c3FgLoopOps2 cert_fgLoop2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp [c3FgLoopOps2, mpC, mp0, mpB, mpI])
    dsimp only at hblkB2
    obtain ⟨cB2, hcB2⟩ : ∃ c, rB2.1 = c := ⟨_, rfl⟩
    have hpcB2 : cB2.pc = 0x700#32 := hcB2 ▸ by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB2 : cB2.trapped = false := hcB2 ▸ (evalMegaBlock_trapped ..).trans hntB1
    have hnpB2 : cB2.pendingWb = none := hcB2 ▸ (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB2 : getSReg cB2 .x1 = getSReg c0 .x1 ∧ getSReg cB2 .x2 = getSReg c0 .x2 ∧
        getSReg cB2 .x3 = rvMulhsu s0 f0 ∧ getSReg cB2 .x4 = rvMulhsu s1 g0 ∧
        getSReg cB2 .x5 = tIn ∧ getSReg cB2 .x6 = w32 (m' + 1) ∧ getSReg cB2 .x7 = prevW ∧
        getSReg cB2 .x8 = s0 ∧ getSReg cB2 .x9 = s1 ∧ getSReg cB2 .x10 = pOut ∧
        getSReg cB2 .x11 = pF + 4#32 ∧ getSReg cB2 .x12 = pG + 4#32 ∧
        getSReg cB2 .x13 = c1w ∧ getSReg cB2 .x14 = c2w ∧ getSReg cB2 .x15 = outW := by
      rw [← hcB2]
      simp only [rB2, c3FgLoopOps2, evC, ev0, exB, exI, ebA, ebU,
          eiA, getSReg_with_pc, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1,
          hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.2.2.2.2,
          i64w (4 : Int64) 4#32, c1w, c2w, outW, and_self]
    let rB3 := evalMegaBlock c3FgLoopOps3 cB2 im0 []
    have hblkB3 := coreIoExec_of_megaBlock 3 6 0x700 c3FgLoopOps3 cert_fgLoop3 cB2 im0 []
      hpcB2 hntB2 hnpB2 hld (by simp [c3FgLoopOps3, mpC, mp0, mpB, mpI])
    dsimp only at hblkB3
    obtain ⟨cB3, hcB3⟩ : ∃ c, rB3.1 = c := ⟨_, rfl⟩
    have hpcB3 : cB3.pc = 0x710#32 := hcB3 ▸ by rw [evalMegaBlock_pc, hpcB2]; decide
    have hntB3 : cB3.trapped = false := hcB3 ▸ (evalMegaBlock_trapped ..).trans hntB2
    have hnpB3 : cB3.pendingWb = none := hcB3 ▸ (evalMegaBlock_pendingWb ..).trans hnpB2
    have hregB3 : getSReg cB3 .x1 = getSReg c0 .x1 ∧ getSReg cB3 .x2 = getSReg c0 .x2 ∧
        getSReg cB3 .x5 = tMid ∧ getSReg cB3 .x6 = w32 (m' + 1) ∧
        getSReg cB3 .x7 = prevW.ushiftRight 15 ∧ getSReg cB3 .x8 = s0 ∧ getSReg cB3 .x9 = s1 ∧
        getSReg cB3 .x10 = pOut ∧ getSReg cB3 .x11 = pF + 4#32 ∧ getSReg cB3 .x12 = pG + 4#32 ∧
        getSReg cB3 .x15 = outW := by
      rw [← hcB3]
      simp only [rB3, c3FgLoopOps3, evC, ev0, exB, exI, ebA, eiSa,
          eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw3,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte,
          hregB2.1, hregB2.2.1, hregB2.2.2.1, hregB2.2.2.2.1, hregB2.2.2.2.2.1,
          hregB2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hsh15, hsh31, tMid, and_self]
    let rB := evalMegaBlock c3FgLoopOps4 cB3 im0 []
    have hblkB4 := coreIoExec_of_megaBlock 3 6 0x710 c3FgLoopOps4 cert_fgLoop4 cB3 im0 []
      hpcB3 hntB3 hnpB3 hld (by simp only [c3FgLoopOps4, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw7,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
                hregB3.2.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hoStk, and_self])
    dsimp only at hblkB4
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3FgLoopOps4, evC, ev0, exB, exI, exS, ebA, ebO,
          eiA, eiSl, eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw7,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregB3.2.2.2.2.1,
          hregB3.2.2.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.2.2.2.2, i64w (0 : Int64) 0#32,
          BitVec.add_zero, hsh15, hsh2, combW, shr30Combine, im1]
    have hblkB : CoreIoExec 3 (((rB1.2.2.2 ++ rB2.2.2.2) ++ rB3.2.2.2) ++ rB.2.2.2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      (((hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB2 ▸ h.1, h.2.1⟩))).trans
        (hblkB3.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB3 ▸ h.1, h.2.1⟩))).trans
        (hblkB4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))
    have hcmB : commProj (((rB1.2.2.2 ++ rB2.2.2.2) ++ rB3.2.2.2) ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB2, rB3, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3FgLoopOps1 (by decide),
        c3_commProj_evalMegaBlock_free c3FgLoopOps2 (by decide),
        c3_commProj_evalMegaBlock_free c3FgLoopOps3 (by decide),
        c3_commProj_evalMegaBlock_free c3FgLoopOps4 (by decide), List.nil_append]
    have hag1 : imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hoStk
    have hpcB : rB.1.pc = 0x724#32 := by rw [evalMegaBlock_pc, hpcB3]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB3
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB3
    have hregB : getSReg rB.1 .x1 = getSReg c0 .x1 ∧ getSReg rB.1 .x2 = getSReg c0 .x2 ∧
        getSReg rB.1 .x5 = tMid ∧ getSReg rB.1 .x6 = w32 (m' + 1) ∧
        getSReg rB.1 .x7 = outW ∧ getSReg rB.1 .x8 = s0 ∧ getSReg rB.1 .x9 = s1 ∧
        getSReg rB.1 .x10 = pOut + 4#32 ∧ getSReg rB.1 .x11 = pF + 4#32 ∧
        getSReg rB.1 .x12 = pG + 4#32 := by
      simp only [rB, c3FgLoopOps4, evC, ev0, exB, exI, exS, ebA, ebO,
          eiA, eiSl, eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw7,
          getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, c3fg2_getSReg_x0, BitVec.zero_add, hregB3.1, hregB3.2.1,
          hregB3.2.2.1, hregB3.2.2.2.1, hregB3.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.1,
          hregB3.2.2.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.2.2.2.1,
          hregB3.2.2.2.2.2.2.2.2.2.2, i64w (4 : Int64) 4#32, and_self]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3fg2_dec_step 0x724 .x6 2 cert_fgDec1 hw6 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x726#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = w32 m' := by rw [h6D, hregB.2.2.2.1, c3fg2_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x726 1 .x6 .x0 (-74) 4 0x6dc#32 0x72a#32 cert_fgBrLoop
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hbc : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = decide (m' ≠ 0) := by
      rw [h6D', c3fg2_getSReg_x0]
      simp only [branchCond]
      by_cases hm0 : m' = 0
      · subst hm0; decide
      · simp only [ne_eq, hm0, not_false_eq_true, decide_true, bne_iff_ne]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        lia
    let pcN : W32 := if m' = 0 then 0x72a#32 else 0x6dc#32
    have hbr' : CoreIoExec 3 [(0x726#32, .pure)] (fun c im => c = cD ∧ im = im1)
        (fun c im => c = { cD with pc := pcN } ∧ im = im1 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by
      have hpcEq : (if decide (m' ≠ 0) = true then 0x6dc#32 else 0x72a#32) = pcN := by
        dsimp only [pcN]; by_cases hm0 : m' = 0
        · simp [hm0]
        · simp [hm0, ne_eq]
      rw [hbc, hpcEq] at hbr
      exact hbr
    have ho4N : (pOut + 4#32).toNat = pOut.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hf4N : (pF + 4#32).toNat = pF.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hg4N : (pG + 4#32).toNat = pG.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hstep := bv32_lincomb_step_hsu s0 s1 f0 g0 tIn hs ht
    have hfTl1 : readWords im1 (pF + 4#32) (m' + 1) = fsTl :=
      (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
        (by rcases hdisjF with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans
          hfTlRd
    have hgTl1 : readWords im1 (pG + 4#32) (m' + 1) = gsTl :=
      (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
        (by rcases hdisjG with h0 | h1 | h2
            · have : pG.toNat = pOut.toNat + 4 := by rw [← h0]; exact ho4N
              exact Or.inr (by lia)
            · exact Or.inr (by lia)
            · exact Or.inl (by lia))).trans hgTlRd
    have h26B : getSReg rB.1 .x26 = getSReg c0 .x26 := by
      dsimp only [rB]
      rw [c3_evalMegaBlock_preserves_reg .x26 c3FgLoopOps4 (by decide), ← hcB3]
      dsimp only [rB3]
      rw [c3_evalMegaBlock_preserves_reg .x26 c3FgLoopOps3 (by decide), ← hcB2]
      dsimp only [rB2]
      rw [c3_evalMegaBlock_preserves_reg .x26 c3FgLoopOps2 (by decide), ← hcB1]
      exact c3_evalMegaBlock_preserves_reg .x26 c3FgLoopOps1 (by decide) c0 im0
    have h27B : getSReg rB.1 .x27 = getSReg c0 .x27 := by
      dsimp only [rB]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3FgLoopOps4 (by decide), ← hcB3]
      dsimp only [rB3]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3FgLoopOps3 (by decide), ← hcB2]
      dsimp only [rB2]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3FgLoopOps2 (by decide), ← hcB1]
      exact c3_evalMegaBlock_preserves_reg .x27 c3FgLoopOps1 (by decide) c0 im0
    obtain ⟨trR, c1, imEnd, osTl, lastW, tTop, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR,
      hosTlL, hrdTl, h10_1, h11_1, h12_1, h7_1, h5_1, htTopB, hlinR, h1_1, h2_1, h8_1, h9_1,
      h26_1, h27_1⟩ :=
      ih (by lia) { cD with pc := pcN } im1 (pOut + 4#32) (pF + 4#32) (pG + 4#32) s0 s1
        outW tMid fsTl gsTl hfsTlL hgsTlL hs hstep.2 rfl hntD hnpD hld1
        (by rw [getSReg_with_pc, hfrD .x10 (by decide), hregB.2.2.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x11 (by decide), hregB.2.2.2.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.2.2.2.2.2.2])
        (by rw [getSReg_with_pc, hfrD .x8 (by decide), hregB.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x9 (by decide), hregB.2.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x7 (by decide), hregB.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.1])
        (by rw [getSReg_with_pc]; exact h6D')
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hfTl1
        (by omega) (by omega) (by omega) hgTl1
        (by rcases hdisjF with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
        (by rcases hdisjG with h0 | h1 | h2
            · exact Or.inl (by rw [h0])
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega)))
    have hrdAll : readWords imEnd pOut (m' + 1) = combW :: osTl := by
      rw [readWords_cons imEnd pOut m' (by omega), hrdTl]
      have h0 : imEnd.readWord (pOut.extractLsb' 2 10) = combW := by
        rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
        exact WordMem.readWord_writeWord_same ..
      rw [h0]
    refine ⟨_, c1, imEnd, combW :: osTl, lastW, tTop, ?_,
      ((hblkB.trans hexD).trans
        (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
      hpc1, hnt1, hnp1, hldEnd,
      imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
        (imemAgreeOutside_mono hagR (by lia) (by lia)),
      by simp [hosTlL], hrdAll,
      by rw [h10_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
        BitVec.toNat_ofNat]; lia,
      by rw [h11_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
        BitVec.toNat_ofNat]; lia,
      by rw [h12_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
        BitVec.toNat_ofNat]; lia,
      h7_1, h5_1, htTopB, ?_,
      h1_1.trans (by rw [getSReg_with_pc, hfrD .x1 (by decide), hregB.1]),
      h2_1.trans (by rw [getSReg_with_pc, hfrD .x2 (by decide), hregB.2.1]), h8_1, h9_1,
      h26_1.trans (by rw [getSReg_with_pc, hfrD .x26 (by decide), h26B]),
      h27_1.trans (by rw [getSReg_with_pc, hfrD .x27 (by decide), h27B])⟩
    · simp only [commProj_append, hcmB, hcmD,
        show commProj [(0x726#32, .pure)] = [] from rfl, hcmR, List.nil_append]
    · have hcomb := shr30Combine_exact_step prevW outW
      have hst1 := hstep.1
      rw [words32Nat_cons, List.take_succ_cons, List.take_succ_cons,
        words32Nat_cons, words32Nat_cons]
      have hp1 : (2 : Int) ^ (32 * (m' + 1)) = 2 ^ 32 * 2 ^ (32 * m') := by
        rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
      have hp2 : (2 : Int) ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
        rw [show 32 * (m' + 2) = 32 * (m' + 1) + 32 by lia, Int.pow_add, Int.mul_comm]
      rw [hp1] at hlinR
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl]
      rw [hp2, hp1]
      exact fg_mid_step_alg hlinR hcomb hst1

private theorem c3_fg_os_exact_int (k : Nat) (hk1 : 1 ≤ k) (s0 s1 f0 g0 : W32)
    (fsTl gsTl osMid : L32) (hfsTlL : fsTl.length = k) (hgsTlL : gsTl.length = k)
    (hosMidL : osMid.length = k - 1) (w0 t0 lastW tTop topLo topHi wPen wFin : W32)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (htTopB : tTop.toInt.natAbs ≤ 2 ^ 30)
    (hstep0E : (w0.toNat : Int) + t0.toInt * 2 ^ 32 =
      s0.toInt * (f0.toNat : Int) + s1.toInt * (g0.toNat : Int))
    (hlinMid : (words32Nat osMid : Int) * 2 ^ 30 + (w0.toNat % 2 ^ 30 : Int) +
      ((lastW.toNat : Int) - (lastW.toNat % 2 ^ 30 : Int)) * 2 ^ (32 * (k - 1)) +
      tTop.toInt * 2 ^ (32 * (k - 1 + 1)) =
      (w0.toNat : Int) +
      2 ^ 32 * (s0.toInt * (words32Nat (fsTl.take (k - 1)) : Int) +
        s1.toInt * (words32Nat (gsTl.take (k - 1)) : Int) + t0.toInt))
    (hwPenDef : wPen = shr30Combine lastW topLo)
    (hwFinDef : wFin = shr30Combine topLo topHi)
    (htopLoDef : topLo = s0 * (fsTl[k - 1]'(by lia)) + s1 * (gsTl[k - 1]'(by lia)) + tTop)
    (htopHiDef : topHi = tTop.sshiftRight 31 +
      (rvMulh s0 (fsTl[k - 1]'(by lia)) + rvMulh s1 (gsTl[k - 1]'(by lia))) +
      (if (s0 * (fsTl[k - 1]'(by lia)) + s1 * (gsTl[k - 1]'(by lia))).ult
          (s1 * (gsTl[k - 1]'(by lia))) then 1#32 else 0#32) +
      (if (s0 * (fsTl[k - 1]'(by lia)) + s1 * (gsTl[k - 1]'(by lia)) + tTop).ult tTop
        then 1#32 else 0#32))
    (zOut : Int)
    (hDiv : s0.toInt * words32Int (f0 :: fsTl) + s1.toInt * words32Int (g0 :: gsTl) =
      2 ^ 30 * zOut)
    (hRange : -(2 ^ (32 * (k + 1) - 1) : Int) ≤ zOut ∧ zOut < 2 ^ (32 * (k + 1) - 1)) :
    words32Int (osMid ++ [wPen, wFin]) = zOut := by
  let fTop := fsTl[k - 1]'(by lia)
  let gTop := gsTl[k - 1]'(by lia)
  have htopStep := bv32_lincomb_step_mulh s0 s1 fTop gTop tTop hs htTopB
  have hsplitInt : ∀ (l : L32) (n : Nat) (hn1 : 1 ≤ n) (hl : l.length = n),
      words32Int l = (words32Nat (l.take (n - 1)) : Int) +
        (l[n - 1]'(by lia)).toInt * 2 ^ (32 * (n - 1)) := by
    intro l n hn1 hl
    induction l generalizing n with
    | nil => simp at hl; lia
    | cons a tl ih =>
      cases tl with
      | nil =>
        have : n = 1 := by simpa using hl.symm
        subst this
        simp [words32Int, words32Nat]
      | cons b tl2 =>
        have hn2 : 2 ≤ n := by simp at hl; lia
        have htlL : (b :: tl2).length = n - 1 := by simp only [List.length_cons] at hl ⊢; lia
        rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _), ih (n - 1) (by lia) htlL]
        have hidx : (a :: b :: tl2)[n - 1]'(by lia) = (b :: tl2)[n - 1 - 1]'(by lia) := by
          cases n with
          | zero => lia
          | succ n1 =>
            cases n1 with
            | zero => lia
            | succ n2 => rfl
        have htk : (a :: b :: tl2).take (n - 1) = a :: (b :: tl2).take (n - 1 - 1) := by
          cases n with
          | zero => lia
          | succ n1 =>
            cases n1 with
            | zero => lia
            | succ n2 => rfl
        rw [hidx, htk, words32Nat_cons]
        have hp : (2 : Int) ^ (32 * (n - 1)) = 2 ^ 32 * 2 ^ (32 * (n - 1 - 1)) := by
          rw [show 32 * (n - 1) = 32 + 32 * (n - 1 - 1) by lia, Int.pow_add]
        rw [hp]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        grobner
  have hfsInt : words32Int (f0 :: fsTl) = (f0.toNat : Int) +
      2 ^ 32 * ((words32Nat (fsTl.take (k - 1)) : Int) + fTop.toInt * 2 ^ (32 * (k - 1))) := by
    rw [words32Int_cons_ne_nil f0 (by intro h; simp [h] at hfsTlL; lia),
      hsplitInt fsTl k hk1 hfsTlL]
  have hgsInt : words32Int (g0 :: gsTl) = (g0.toNat : Int) +
      2 ^ 32 * ((words32Nat (gsTl.take (k - 1)) : Int) + gTop.toInt * 2 ^ (32 * (k - 1))) := by
    rw [words32Int_cons_ne_nil g0 (by intro h; simp [h] at hgsTlL; lia),
      hsplitInt gsTl k hk1 hgsTlL]
  have hcombPen : (wPen.toNat : Int) * 2 ^ 30 + (lastW.toNat % 2 ^ 30 : Int) =
      (lastW.toNat : Int) + (topLo.toNat % 2 ^ 30 : Int) * 2 ^ 32 := by
    rw [hwPenDef]
    exact shr30Combine_exact_step lastW topLo
  have hBigEq : ((words32Nat osMid : Int) + (wPen.toNat : Int) * 2 ^ (32 * (k - 1))) * 2 ^ 30 +
      (w0.toNat % 2 ^ 30 : Int) +
      ((topLo.toNat / 2 ^ 30 : Int) + 4 * topHi.toInt) * 2 ^ 30 * 2 ^ (32 * k) =
      2 ^ 30 * zOut := by
    have h1 : (topLo.toNat : Int) + topHi.toInt * 2 ^ 32 =
        s0.toInt * fTop.toInt + s1.toInt * gTop.toInt + tTop.toInt := by
      rw [htopLoDef, htopHiDef]
      exact htopStep.1
    have hdivTop : (topLo.toNat / 2 ^ 30 : Int) * 2 ^ 30 + (topLo.toNat % 2 ^ 30 : Int) =
        (topLo.toNat : Int) := by lia
    have hpA : (2 : Int) ^ (32 * k) = 2 ^ 32 * 2 ^ (32 * (k - 1)) := by
      rw [show 32 * k = 32 * (k - 1) + 32 by lia, Int.pow_add, Int.mul_comm]
    have hpB : (2 : Int) ^ (32 * (k - 1 + 1)) = 2 ^ (32 * k) := by
      congr 1; lia
    rw [hpB] at hlinMid
    rw [← hDiv, hfsInt, hgsInt]
    rw [hpA] at hlinMid ⊢
    exact fg_big_eq_alg hstep0E hlinMid h1 hcombPen hdivTop
  have hw0Mod : (w0.toNat % 2 ^ 30 : Int) = 0 := by
    have hd : (2 ^ 30 : Int) ∣ (w0.toNat % 2 ^ 30 : Int) := ⟨_, fg_mod30_alg hBigEq⟩
    have hlt : w0.toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
    rcases hd with ⟨q, hq⟩
    clear hBigEq hfsInt hgsInt hlinMid htopStep hcombPen hDiv hRange hstep0E
    lia
  have hDiv30 : (words32Nat osMid : Int) + (wPen.toNat : Int) * 2 ^ (32 * (k - 1)) +
      ((topLo.toNat / 2 ^ 30 : Int) + 4 * topHi.toInt) * 2 ^ (32 * k) = zOut := by
    rw [hw0Mod] at hBigEq
    exact Int.eq_of_mul_eq_mul_left (by decide) (fg_div30_alg hBigEq)
  have htopHiB : -(2 ^ 29 : Int) ≤ topHi.toInt ∧ topHi.toInt < 2 ^ 29 :=
    fg_top_hi_bound hk1 (by simpa [hosMidL] using words32Nat_lt_pow osMid) wPen.isLt topLo.isLt
      hDiv30 hRange
  have hwFinInt : wFin.toInt = (topLo.toNat / 2 ^ 30 : Int) + 4 * topHi.toInt := by
    rw [hwFinDef]
    exact shr30Combine_toInt_top topLo topHi htopHiB.1 htopHiB.2
  rw [fg_os_int_eq osMid wPen wFin k hk1 hosMidL, hwFinInt]
  exact hDiv30

private theorem c3_fg_init_exec (c0 : CSt) (im0 : Imem) (pOut pF pG s0 s1 ra f0 g0 : W32)
    (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (hfLoc : isLocalWordAddr pF) (hgLoc : isLocalWordAddr pG)
    (hf0Rd : im0.readWord (pF.extractLsb' 2 10) = f0)
    (hg0Rd : im0.readWord (pG.extractLsb' 2 10) = g0)
    (hpc : c0.pc = 0x6b0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hra : getSReg c0 .x1 = ra)
    (h6 : getSReg c0 .x6 = w32 k) (h8 : getSReg c0 .x8 = s0) (h9 : getSReg c0 .x9 = s1)
    (h10 : getSReg c0 .x10 = pOut) (h11 : getSReg c0 .x11 = pF) (h12 : getSReg c0 .x12 = pG) :
    let w0 := s0 * f0 + s1 * g0
    let c0w : W32 := if w0.ult (s1 * g0) then 1#32 else 0#32
    let t0 := rvMulhsu s0 f0 + rvMulhsu s1 g0 + c0w
    let pcM : W32 := if k - 1 = 0 then 0x72a#32 else 0x6dc#32
    ∃ trInit cM,
      commProj trInit = [] ∧
      CoreIoExec 3 trInit (fun c im => c = c0 ∧ im = im0) (fun c im => c = cM ∧ im = im0) ∧
      cM.pc = pcM ∧ cM.trapped = false ∧ cM.pendingWb = none ∧
      getSReg cM .x1 = ra ∧ getSReg cM .x2 = getSReg c0 .x2 ∧
      getSReg cM .x5 = t0 ∧ getSReg cM .x6 = w32 (k - 1) ∧ getSReg cM .x7 = w0 ∧
      getSReg cM .x8 = s0 ∧ getSReg cM .x9 = s1 ∧ getSReg cM .x10 = pOut ∧
      getSReg cM .x11 = pF + 4#32 ∧ getSReg cM .x12 = pG + 4#32 ∧
      getSReg cM .x26 = getSReg c0 .x26 ∧ getSReg cM .x27 = getSReg c0 .x27 ∧
      ((w0.toNat : Int) + t0.toInt * 2 ^ 32 =
        s0.toInt * (f0.toNat : Int) + s1.toInt * (g0.toNat : Int)) ∧
      t0.toInt.natAbs ≤ 2 ^ 30 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let w0 := s0 * f0 + s1 * g0
  let c0w : W32 := if w0.ult (s1 * g0) then 1#32 else 0#32
  let t0 := rvMulhsu s0 f0 + rvMulhsu s1 g0 + c0w
  let rA1 := evalMegaBlock c3FgInitOpsA1 c0 im0 []
  have hblkA1 := coreIoExec_of_megaBlock 3 5 0x6b0 c3FgInitOpsA1 cert_fgInitA1 c0 im0 []
    hpc hnt hnp hld (by simp only [c3FgInitOpsA1, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hfLoc, hgLoc, and_self])
  dsimp only at hblkA1
  obtain ⟨cA1, hcA1⟩ : ∃ c, rA1.1 = c := ⟨_, rfl⟩
  have hpcA1 : cA1.pc = 0x6c0#32 := hcA1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
  have hntA1 : cA1.trapped = false := hcA1 ▸ (evalMegaBlock_trapped ..).trans hnt
  have hnpA1 : cA1.pendingWb = none := hcA1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
  have hregA1 : getSReg cA1 .x1 = ra ∧ getSReg cA1 .x2 = getSReg c0 .x2 ∧
      getSReg cA1 .x3 = rvMulhsu s0 f0 ∧ getSReg cA1 .x6 = w32 k ∧ getSReg cA1 .x7 = s0 * f0 ∧
      getSReg cA1 .x8 = s0 ∧ getSReg cA1 .x9 = s1 ∧ getSReg cA1 .x10 = pOut ∧
      getSReg cA1 .x11 = pF ∧ getSReg cA1 .x12 = pG ∧
      getSReg cA1 .x13 = s1 * g0 ∧ getSReg cA1 .x14 = g0 := by
    rw [← hcA1]
    simp only [rA1, c3FgInitOpsA1, evC, ev0, exB, exL, ebM, ebHs,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw7,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hra, h6, h8, h9, h10, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hf0Rd,
        hg0Rd, and_self]
  let rA := evalMegaBlock c3FgInitOpsA2 cA1 im0 []
  have hblkA2 := coreIoExec_of_megaBlock 3 5 0x6c0 c3FgInitOpsA2 cert_fgInitA2 cA1 im0 []
    hpcA1 hntA1 hnpA1 hld (by simp [c3FgInitOpsA2, mpC, mp0, mpB, mpI])
  dsimp only at hblkA2
  have hblkA : CoreIoExec 3 (rA1.2.2.2 ++ rA.2.2.2) (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = rA.1 ∧ im = im0) :=
    (hblkA1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcA1 ▸ h.1, h.2.1⟩)).trans
      (hblkA2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
  have hcmA : commProj (rA1.2.2.2 ++ rA.2.2.2) = [] := by
    dsimp only [rA1, rA]
    simp only [commProj_append, c3_commProj_evalMegaBlock_free c3FgInitOpsA1 (by decide),
      c3_commProj_evalMegaBlock_free c3FgInitOpsA2 (by decide), List.nil_append]
  have hpcA : rA.1.pc = 0x6ce#32 := by rw [evalMegaBlock_pc, hpcA1]; decide
  have hntA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA1
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA1
  have hregA : getSReg rA.1 .x1 = ra ∧ getSReg rA.1 .x2 = getSReg c0 .x2 ∧
      getSReg rA.1 .x3 = rvMulhsu s0 f0 ∧ getSReg rA.1 .x4 = rvMulhsu s1 g0 ∧
      getSReg rA.1 .x6 = w32 k ∧ getSReg rA.1 .x7 = w0 ∧
      getSReg rA.1 .x8 = s0 ∧ getSReg rA.1 .x9 = s1 ∧ getSReg rA.1 .x10 = pOut ∧
      getSReg rA.1 .x11 = pF + 4#32 ∧ getSReg rA.1 .x12 = pG + 4#32 ∧
      getSReg rA.1 .x13 = c0w := by
    simp only [rA, c3FgInitOpsA2, evC, ev0, exB, exI, ebA, ebHs,
        ebU, eiA, getSReg_with_pc, getSReg_setSReg_ite _ hw4,
        getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregA1.1, hregA1.2.1,
        hregA1.2.2.1, hregA1.2.2.2.1, hregA1.2.2.2.2.1, hregA1.2.2.2.2.2.1,
        hregA1.2.2.2.2.2.2.1, hregA1.2.2.2.2.2.2.2.1, hregA1.2.2.2.2.2.2.2.2.1,
        hregA1.2.2.2.2.2.2.2.2.2.1, hregA1.2.2.2.2.2.2.2.2.2.2.1,
        hregA1.2.2.2.2.2.2.2.2.2.2.2, i64w (4 : Int64) 4#32, w0, c0w, and_self]
  obtain ⟨trD0, cD0, hcmD0, hexD0, hpcD0, hntD0, hnpD0, h6D0, hfrD0⟩ :=
    c3fg2_dec_step 0x6ce .x6 2 cert_fgDec0 hw6 rA.1 im0 hpcA hntA hnpA hld
  have hpcD0' : cD0.pc = 0x6d0#32 := by rw [hpcD0]; decide
  have h6D0' : getSReg cD0 .x6 = w32 (k - 1) := by
    have hk' : (w32 k : W32) = w32 ((k - 1) + 1) := by congr 1; lia
    rw [h6D0, hregA.2.2.2.2.1, hk', c3fg2_dec_nat]
  let rB0 := evalMegaBlock c3FgInitOpsB cD0 im0 []
  have hblkB0 := coreIoExec_of_megaBlock 3 2 0x6d0 c3FgInitOpsB cert_fgInitB cD0 im0 []
    hpcD0' hntD0 hnpD0 hld (by simp [c3FgInitOpsB, mpC, mp0, mpB])
  dsimp only at hblkB0
  have hpcB0 : rB0.1.pc = 0x6d8#32 := by rw [evalMegaBlock_pc, hpcD0']; decide
  have hntB0 : rB0.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD0
  have hnpB0 : rB0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD0
  have hregB0 : getSReg rB0.1 .x1 = ra ∧ getSReg rB0.1 .x2 = getSReg c0 .x2 ∧
      getSReg rB0.1 .x5 = t0 ∧ getSReg rB0.1 .x6 = w32 (k - 1) ∧
      getSReg rB0.1 .x7 = w0 ∧ getSReg rB0.1 .x8 = s0 ∧ getSReg rB0.1 .x9 = s1 ∧
      getSReg rB0.1 .x10 = pOut ∧ getSReg rB0.1 .x11 = pF + 4#32 ∧
      getSReg rB0.1 .x12 = pG + 4#32 := by
    simp only [rB0, c3FgInitOpsB, evC, ev0, exB, ebA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, hfrD0 .x1 (by decide),
        hfrD0 .x2 (by decide), hfrD0 .x3 (by decide), hfrD0 .x4 (by decide),
        hfrD0 .x7 (by decide), hfrD0 .x8 (by decide), hfrD0 .x9 (by decide),
        hfrD0 .x10 (by decide), hfrD0 .x11 (by decide), hfrD0 .x12 (by decide),
        hfrD0 .x13 (by decide), h6D0', hregA.1, hregA.2.1, hregA.2.2.1, hregA.2.2.2.1,
        hregA.2.2.2.2.2.1, hregA.2.2.2.2.2.2.1, hregA.2.2.2.2.2.2.2.1,
        hregA.2.2.2.2.2.2.2.2.1, hregA.2.2.2.2.2.2.2.2.2.1, hregA.2.2.2.2.2.2.2.2.2.2.1,
        hregA.2.2.2.2.2.2.2.2.2.2.2, t0, and_self]
  have hbr0 := coreIoExec_branch_tgt 3 0x6d8 0 .x6 .x0 82 4 0x72a#32 0x6dc#32 cert_fgBrTop
    (by decide) (by decide) (by decide) rB0.1 im0 hpcB0 hntB0 hnpB0 hld
  have hbc0 : branchCond 0 (getSReg rB0.1 .x6) (getSReg rB0.1 .x0) = decide (k - 1 = 0) := by
    rw [hregB0.2.2.2.1, c3fg2_getSReg_x0]
    simp only [branchCond]
    by_cases hk0 : k - 1 = 0
    · rw [hk0]; decide
    · simp only [hk0, decide_false, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
  let pcM : W32 := if k - 1 = 0 then 0x72a#32 else 0x6dc#32
  have hbr0' : CoreIoExec 3 [(0x6d8#32, .pure)] (fun c im => c = rB0.1 ∧ im = im0)
      (fun c im => c = { rB0.1 with pc := pcM } ∧ im = im0 ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by
    have h1 := hbr0
    rw [hbc0] at h1
    by_cases hk0 : k - 1 = 0 <;> simpa [hk0, pcM] using h1
  have hstep0 := bv32_lincomb_step_hsu s0 s1 f0 g0 0#32 hs (by decide)
  dsimp only at hstep0
  have hz : BitVec.ult (s0 * f0 + s1 * g0) 0#32 = false := by
    simp [BitVec.ult, BitVec.toNat_ofNat]
  simp only [BitVec.add_zero, hz, Bool.false_eq_true, ↓reduceIte,
    show (0#32 : W32).sshiftRight 31 = 0#32 from by decide,
    BitVec.zero_add, BitVec.toInt_zero, Int.add_zero] at hstep0
  have h26B0 : getSReg rB0.1 .x26 = getSReg c0 .x26 := by
    dsimp only [rB0]
    rw [c3_evalMegaBlock_preserves_reg .x26 c3FgInitOpsB (by decide), hfrD0 .x26 (by decide)]
    dsimp only [rA]
    rw [c3_evalMegaBlock_preserves_reg .x26 c3FgInitOpsA2 (by decide), ← hcA1]
    exact c3_evalMegaBlock_preserves_reg .x26 c3FgInitOpsA1 (by decide) c0 im0
  have h27B0 : getSReg rB0.1 .x27 = getSReg c0 .x27 := by
    dsimp only [rB0]
    rw [c3_evalMegaBlock_preserves_reg .x27 c3FgInitOpsB (by decide), hfrD0 .x27 (by decide)]
    dsimp only [rA]
    rw [c3_evalMegaBlock_preserves_reg .x27 c3FgInitOpsA2 (by decide), ← hcA1]
    exact c3_evalMegaBlock_preserves_reg .x27 c3FgInitOpsA1 (by decide) c0 im0
  refine ⟨_, { rB0.1 with pc := pcM }, ?_,
    (((hblkA.trans hexD0).trans
      (hblkB0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hbr0'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))),
    rfl, hntB0, hnpB0,
    by rw [getSReg_with_pc]; exact hregB0.1,
    by rw [getSReg_with_pc]; exact hregB0.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregB0.2.2.2.2.2.2.2.2.2,
    by rw [getSReg_with_pc]; exact h26B0,
    by rw [getSReg_with_pc]; exact h27B0,
    hstep0.1, hstep0.2⟩
  simp only [commProj_append, hcmA, hcmD0,
    c3_commProj_evalMegaBlock_free c3FgInitOpsB (by decide),
    show commProj [(0x6d8#32, .pure)] = [] from rfl, List.nil_append]

theorem c3_iv_update_fg_exec (c0 : CSt) (im0 : Imem) (pOut pF pG s0 s1 ra : W32)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (fs gs : L32) (zOut : Int)
    (hfsL : fs.length = k + 1) (hgsL : gs.length = k + 1)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (hDiv : s0.toInt * words32Int fs + s1.toInt * words32Int gs = 2 ^ 30 * zOut)
    (hRange : -(2 ^ (32 * (k + 1) - 1) : Int) ≤ zOut ∧ zOut < 2 ^ (32 * (k + 1) - 1))
    (hpc : c0.pc = 0x6b0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = pOut) (h11 : getSReg c0 .x11 = pF) (h12 : getSReg c0 .x12 = pG)
    (h8 : getSReg c0 .x8 = s0) (h9 : getSReg c0 .x9 = s1) (h6 : getSReg c0 .x6 = w32 k)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 4 * (k + 1) ≤ 0x1000)
    (hfLo : megaImageBytes 3 ≤ pF.toNat) (hf4 : pF.toNat % 4 = 0)
    (hfHi : pF.toNat + 4 * (k + 1) ≤ 0x1000) (hfRd : readWords im0 pF (k + 1) = fs)
    (hgLo : megaImageBytes 3 ≤ pG.toNat) (hg4 : pG.toNat % 4 = 0)
    (hgHi : pG.toNat + 4 * (k + 1) ≤ 0x1000) (hgRd : readWords im0 pG (k + 1) = gs)
    (hdisjF : pOut.toNat + 4 * (k + 1) ≤ pF.toNat ∨ pF.toNat + 4 * (k + 1) ≤ pOut.toNat)
    (hdisjG : pOut = pG ∨ pOut.toNat + 4 * (k + 1) ≤ pG.toNat ∨
              pG.toNat + 4 * (k + 1) ≤ pOut.toNat) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + (k + 1)) ∧
      os.length = k + 1 ∧ readWords im1 pOut (k + 1) = os ∧
      words32Int os = zOut ∧
      os.getLast? = some (getSReg c1 .x14) ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  rcases fs with _ | ⟨f0, fsTl⟩; · simp at hfsL
  rcases gs with _ | ⟨g0, gsTl⟩; · simp at hgsL
  have hfsTlL : fsTl.length = k := by simpa using hfsL
  have hgsTlL : gsTl.length = k := by simpa using hgsL
  have hf0Rd : im0.readWord (pF.extractLsb' 2 10) = f0 := by
    have h := congrArg List.head? hfRd
    rw [readWords_cons im0 pF k (by lia)] at h
    simpa using h
  have hg0Rd : im0.readWord (pG.extractLsb' 2 10) = g0 := by
    have h := congrArg List.head? hgRd
    rw [readWords_cons im0 pG k (by lia)] at h
    simpa using h
  have hfTlRd : readWords im0 (pF + 4#32) k = fsTl := by
    have h := congrArg List.tail hfRd
    rw [readWords_cons im0 pF k (by lia)] at h
    simpa using h
  have hgTlRd : readWords im0 (pG + 4#32) k = gsTl := by
    have h := congrArg List.tail hgRd
    rw [readWords_cons im0 pG k (by lia)] at h
    simpa using h
  have hfLoc : isLocalWordAddr pF := by
    have h := addr_off_local_fg pF 0 hfLo hf4 (by lia); simpa using h
  have hgLoc : isLocalWordAddr pG := by
    have h := addr_off_local_fg pG 0 hgLo hg4 (by lia); simpa using h
  -- 1. Init word 0 (`0x6b0..0x6d8`)
  let w0 := s0 * f0 + s1 * g0
  let c0w : W32 := if w0.ult (s1 * g0) then 1#32 else 0#32
  let t0 := rvMulhsu s0 f0 + rvMulhsu s1 g0 + c0w
  let pcM : W32 := if k - 1 = 0 then 0x72a#32 else 0x6dc#32
  obtain ⟨trInit, cM, hcmInit, hexInit, hpcM, hntM, hnpM, h1M, h2M, h5M, h6M, h7M, h8M, h9M,
    h10M, h11M, h12M, h26M, h27M, hstep0E, ht0B⟩ :=
    c3_fg_init_exec c0 im0 pOut pF pG s0 s1 ra f0 g0 k hk1 (by lia) hs hfLoc hgLoc hf0Rd hg0Rd
      hpc hnt hnp hld hra h6 h8 h9 h10 h11 h12
  -- 2. Middle loop (`k - 1` iterations)
  have hf4N : (pF + 4#32).toNat = pF.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hg4N : (pG + 4#32).toNat = pG.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  obtain ⟨trL, cL, imL, osMid, lastW, tTop, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, hosMidL,
    hrdMid, h10L, h11L, h12L, h7L, h5L, htTopB, hlinMid, h1L, h2L, h8L, h9L, h26L, h27L⟩ :=
    c3_fg_mid_loop_exec (k - 1) (by lia) cM im0 pOut (pF + 4#32)
      (pG + 4#32) s0 s1 w0 t0 fsTl gsTl (by lia) (by lia) hs ht0B hpcM hntM hnpM hld
      h10M h11M h12M h8M h9M h7M h5M h6M
      hoLo ho4 (by lia) (by lia) (by lia) (by lia)
      (by rw [show k - 1 + 1 = k by lia]; exact hfTlRd)
      (by lia) (by lia) (by lia)
      (by rw [show k - 1 + 1 = k by lia]; exact hgTlRd)
      (by rcases hdisjF with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
      (by rcases hdisjG with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by lia))
          · exact Or.inr (Or.inr (by lia)))
  -- 3. Top limb + epilogue (`0x72a..0x77a`)
  have hfsTop : fsTl.getLast (by intro h; simp [h] at hfsTlL; lia) = fsTl[k - 1]'(by lia) := by
    rw [List.getLast_eq_getElem]; congr 1; lia
  have hgsTop : gsTl.getLast (by intro h; simp [h] at hgsTlL; lia) = gsTl[k - 1]'(by lia) := by
    rw [List.getLast_eq_getElem]; congr 1; lia
  let fTop := fsTl[k - 1]'(by lia)
  let gTop := gsTl[k - 1]'(by lia)
  have hfTopAddr : pF + 4#32 + w32 (4 * (k - 1)) = pF + w32 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hgTopAddr : pG + 4#32 + w32 (4 * (k - 1)) = pG + w32 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hfTopRd : imL.readWord ((pF + 4#32 + w32 (4 * (k - 1))).extractLsb' 2 10) = fTop := by
    rw [hfTopAddr]
    have hidx : ((pF + w32 (4 * k)).extractLsb' 2 10).toNat = pF.toNat / 4 + k := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; lia
    rw [hagL _ (by rcases hdisjF with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))]
    have h0 := readWords_getElem im0 pF (k + 1) k (by lia) (by lia)
    have hq := congrArg (·[k]?) hfRd
    rw [List.getElem?_eq_getElem (by rw [readWords_length]; lia),
      List.getElem?_eq_getElem (by lia)] at hq
    have h1 := Option.some.inj hq
    have he : (f0 :: fsTl)[k]'(by lia) = fTop := by
      cases k with
      | zero => lia
      | succ k' => rfl
    rw [← he, ← h1, h0]
  have hgTopRd : imL.readWord ((pG + 4#32 + w32 (4 * (k - 1))).extractLsb' 2 10) = gTop := by
    rw [hgTopAddr]
    have hidx : ((pG + w32 (4 * k)).extractLsb' 2 10).toNat = pG.toNat / 4 + k := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; lia
    rw [hagL _ (by rcases hdisjG with rfl | h1 | h2
                   · exact Or.inr (by lia)
                   · exact Or.inr (by lia)
                   · exact Or.inl (by lia))]
    have h0 := readWords_getElem im0 pG (k + 1) k (by lia) (by lia)
    have hq := congrArg (·[k]?) hgRd
    rw [List.getElem?_eq_getElem (by rw [readWords_length]; lia),
      List.getElem?_eq_getElem (by lia)] at hq
    have h1 := Option.some.inj hq
    have he : (g0 :: gsTl)[k]'(by lia) = gTop := by
      cases k with
      | zero => lia
      | succ k' => rfl
    rw [← he, ← h1, h0]
  have hfTopLoc : isLocalWordAddr (pF + 4#32 + w32 (4 * (k - 1))) := by
    rw [hfTopAddr]; exact addr_off_local_fg pF k hfLo hf4 (by lia)
  have hgTopLoc : isLocalWordAddr (pG + 4#32 + w32 (4 * (k - 1))) := by
    rw [hgTopAddr]; exact addr_off_local_fg pG k hgLo hg4 (by lia)
  have hoStk1 : isMegaStackWordAddr 3 (pOut + w32 (4 * (k - 1))) :=
    addr_off_stack_fg pOut (k - 1) hoLo ho4 (by lia)
  have hoStk2 : isMegaStackWordAddr 3 (pOut + w32 (4 * (k - 1)) + 4#32) := by
    have heq : pOut + w32 (4 * (k - 1)) + 4#32 = pOut + w32 (4 * k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [heq]; exact addr_off_stack_fg pOut k hoLo ho4 (by lia)
  let topLo := s0 * fTop + s1 * gTop + tTop
  let tc1 : W32 := if (s0 * fTop + s1 * gTop).ult (s1 * gTop) then 1#32 else 0#32
  let tc2 : W32 := if topLo.ult tTop then 1#32 else 0#32
  let topHi := tTop.sshiftRight 31 + (rvMulh s0 fTop + rvMulh s1 gTop) + tc1 + tc2
  let wPen := shr30Combine lastW topLo
  let wFin := shr30Combine topLo topHi
  let imE1 := imL.writeWord ((pOut + w32 (4 * (k - 1))).extractLsb' 2 10) wPen
  let imEnd := imE1.writeWord ((pOut + w32 (4 * (k - 1)) + 4#32).extractLsb' 2 10) wFin
  have hsh15 : (15 : Int64).toBitVec.toNat = 15 := rfl
  have hsh2 : (2 : Int64).toBitVec.toNat = 2 := rfl
  have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have h1L' : getSReg cL .x1 = ra := h1L.trans h1M
  have h2L' : getSReg cL .x2 = getSReg c0 .x2 := h2L.trans h2M
  let rT1 := evalMegaBlock c3FgTopOps1 cL imL []
  have hblkT1 := coreIoExec_of_megaBlock 3 6 0x72a c3FgTopOps1 cert_fgTop1 cL imL []
    hpcL hntL hnpL hldL (by simp only [c3FgTopOps1, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, h11L, h12L, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hfTopLoc, hgTopLoc, and_self])
  dsimp only at hblkT1
  obtain ⟨cT1, hcT1⟩ : ∃ c, rT1.1 = c := ⟨_, rfl⟩
  have hpcT1 : cT1.pc = 0x73e#32 := hcT1 ▸ by rw [evalMegaBlock_pc, hpcL]; decide
  have hntT1 : cT1.trapped = false := hcT1 ▸ (evalMegaBlock_trapped ..).trans hntL
  have hnpT1 : cT1.pendingWb = none := hcT1 ▸ (evalMegaBlock_pendingWb ..).trans hnpL
  have hregT1 : getSReg cT1 .x1 = ra ∧ getSReg cT1 .x2 = getSReg c0 .x2 ∧
      getSReg cT1 .x3 = rvMulh s0 fTop ∧ getSReg cT1 .x4 = rvMulh s1 gTop ∧
      getSReg cT1 .x5 = tTop ∧ getSReg cT1 .x7 = lastW ∧ getSReg cT1 .x8 = s0 ∧
      getSReg cT1 .x9 = s1 ∧ getSReg cT1 .x10 = pOut + w32 (4 * (k - 1)) ∧
      getSReg cT1 .x13 = s1 * gTop ∧ getSReg cT1 .x15 = s0 * fTop := by
    rw [← hcT1]
    simp only [rT1, c3FgTopOps1, evC, ev0, exB, exL, ebM, ebH,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, h1L', h2L', h5L, h7L, h8L, h9L, h10L, h11L, h12L,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hfTopRd, hgTopRd, and_self]
  let rT2 := evalMegaBlock c3FgTopOps2 cT1 imL []
  have hblkT2 := coreIoExec_of_megaBlock 3 6 0x73e c3FgTopOps2 cert_fgTop2 cT1 imL []
    hpcT1 hntT1 hnpT1 hldL (by simp [c3FgTopOps2, mpC, mp0, mpB, mpI])
  dsimp only at hblkT2
  obtain ⟨cT2, hcT2⟩ : ∃ c, rT2.1 = c := ⟨_, rfl⟩
  have hpcT2 : cT2.pc = 0x750#32 := hcT2 ▸ by rw [evalMegaBlock_pc, hpcT1]; decide
  have hntT2 : cT2.trapped = false := hcT2 ▸ (evalMegaBlock_trapped ..).trans hntT1
  have hnpT2 : cT2.pendingWb = none := hcT2 ▸ (evalMegaBlock_pendingWb ..).trans hnpT1
  have hregT2 : getSReg cT2 .x1 = ra ∧ getSReg cT2 .x2 = getSReg c0 .x2 ∧
      getSReg cT2 .x3 = rvMulh s0 fTop + rvMulh s1 gTop ∧ getSReg cT2 .x5 = tTop.sshiftRight 31 ∧
      getSReg cT2 .x7 = lastW ∧ getSReg cT2 .x8 = s0 ∧ getSReg cT2 .x9 = s1 ∧
      getSReg cT2 .x10 = pOut + w32 (4 * (k - 1)) ∧ getSReg cT2 .x13 = tc1 ∧
      getSReg cT2 .x14 = tc2 ∧ getSReg cT2 .x15 = topLo := by
    rw [← hcT2]
    simp only [rT2, c3FgTopOps2, evC, ev0, exB, exI, ebA, ebU, eiSa,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw5,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, hregT1.1, hregT1.2.1, hregT1.2.2.1, hregT1.2.2.2.1,
        hregT1.2.2.2.2.1, hregT1.2.2.2.2.2.1, hregT1.2.2.2.2.2.2.1, hregT1.2.2.2.2.2.2.2.1,
        hregT1.2.2.2.2.2.2.2.2.1, hregT1.2.2.2.2.2.2.2.2.2.1, hregT1.2.2.2.2.2.2.2.2.2.2,
        hsh31, tc1, tc2, topLo, and_self]
  let rT3 := evalMegaBlock c3FgTopOps3 cT2 imL []
  have hblkT3 := coreIoExec_of_megaBlock 3 5 0x750 c3FgTopOps3 cert_fgTop3 cT2 imL []
    hpcT2 hntT2 hnpT2 hldL (by simp [c3FgTopOps3, mpC, mp0, mpB, mpI])
  dsimp only at hblkT3
  obtain ⟨cT3, hcT3⟩ : ∃ c, rT3.1 = c := ⟨_, rfl⟩
  have hpcT3 : cT3.pc = 0x75e#32 := hcT3 ▸ by rw [evalMegaBlock_pc, hpcT2]; decide
  have hntT3 : cT3.trapped = false := hcT3 ▸ (evalMegaBlock_trapped ..).trans hntT2
  have hnpT3 : cT3.pendingWb = none := hcT3 ▸ (evalMegaBlock_pendingWb ..).trans hnpT2
  have hregT3 : getSReg cT3 .x1 = ra ∧ getSReg cT3 .x2 = getSReg c0 .x2 ∧
      getSReg cT3 .x5 = topHi ∧ getSReg cT3 .x7 = (lastW.ushiftRight 15).ushiftRight 15 ∧
      getSReg cT3 .x8 = s0 ∧ getSReg cT3 .x9 = s1 ∧
      getSReg cT3 .x10 = pOut + w32 (4 * (k - 1)) ∧ getSReg cT3 .x15 = topLo := by
    rw [← hcT3]
    simp only [rT3, c3FgTopOps3, evC, ev0, exB, exI, ebA, eiSr,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7,
        reduceCtorEq, ↓reduceIte, hregT2.1, hregT2.2.1, hregT2.2.2.1, hregT2.2.2.2.1,
        hregT2.2.2.2.2.1, hregT2.2.2.2.2.2.1, hregT2.2.2.2.2.2.2.1, hregT2.2.2.2.2.2.2.2.1,
        hregT2.2.2.2.2.2.2.2.2.1, hregT2.2.2.2.2.2.2.2.2.2.1, hregT2.2.2.2.2.2.2.2.2.2.2,
        hsh15, topHi, and_self]
  let rT4 := evalMegaBlock c3FgTopOps4 cT3 imL []
  have hblkT4 := coreIoExec_of_megaBlock 3 5 0x75e c3FgTopOps4 cert_fgTop4 cT3 imL []
    hpcT3 hntT3 hnpT3 hldL (by simp only [c3FgTopOps4, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw7,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
                hregT3.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hoStk1, and_self])
  dsimp only at hblkT4
  obtain ⟨cT4, hcT4⟩ : ∃ c, rT4.1 = c := ⟨_, rfl⟩
  have himE1 : rT4.2.1 = imE1 := by
    simp only [rT4, c3FgTopOps4, evC, ev0, exB, exI, exS, ebO, eiSl,
        eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hregT3.2.2.2.1, hregT3.2.2.2.2.2.2.1,
        hregT3.2.2.2.2.2.2.2, i64w (0 : Int64) 0#32, BitVec.add_zero, hsh2, wPen,
        shr30Combine, imE1]
  have hldE1 : MegaImemLoaded 3 imE1 := megaImemLoaded_writeWord_stack hldL hoStk1
  have hpcT4 : cT4.pc = 0x76e#32 := hcT4 ▸ by rw [evalMegaBlock_pc, hpcT3]; decide
  have hntT4 : cT4.trapped = false := hcT4 ▸ (evalMegaBlock_trapped ..).trans hntT3
  have hnpT4 : cT4.pendingWb = none := hcT4 ▸ (evalMegaBlock_pendingWb ..).trans hnpT3
  have hregT4 : getSReg cT4 .x1 = ra ∧ getSReg cT4 .x2 = getSReg c0 .x2 ∧
      getSReg cT4 .x5 = topHi ∧ getSReg cT4 .x8 = s0 ∧ getSReg cT4 .x9 = s1 ∧
      getSReg cT4 .x10 = pOut + w32 (4 * (k - 1)) ∧
      getSReg cT4 .x15 = (topLo.ushiftRight 15).ushiftRight 15 := by
    rw [← hcT4]
    simp only [rT4, c3FgTopOps4, evC, ev0, exB, exI, exS, ebO, eiSl,
        eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregT3.1, hregT3.2.1,
        hregT3.2.2.1, hregT3.2.2.2.2.1, hregT3.2.2.2.2.2.1, hregT3.2.2.2.2.2.2.1,
        hregT3.2.2.2.2.2.2.2, hsh15, and_self]
  let rTop := evalMegaBlock c3FgTopOps5 cT4 imE1 []
  have hblkT5 := coreIoExec_of_megaBlock 3 4 0x76e c3FgTopOps5 cert_fgTop5 cT4 imE1 []
    hpcT4 hntT4 hnpT4 hldE1 (by simp only [c3FgTopOps5, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
                getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
                hregT4.2.2.2.2.2.1, i64w (4 : Int64) 4#32, hoStk2, and_self])
  dsimp only at hblkT5
  have himEnd : rTop.2.1 = imEnd := by
    simp only [rTop, c3FgTopOps5, evC, ev0, exB, exI, exS, ebA, ebO,
        eiSl, getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, hregT4.2.2.1, hregT4.2.2.2.2.2.1, hregT4.2.2.2.2.2.2,
        i64w (4 : Int64) 4#32, hsh2, wFin, shr30Combine, imEnd]
  have hblkTop : CoreIoExec 3
      ((((rT1.2.2.2 ++ rT2.2.2.2) ++ rT3.2.2.2) ++ rT4.2.2.2) ++ rTop.2.2.2)
      (fun c im => c = cL ∧ im = imL) (fun c im => c = rTop.1 ∧ im = imEnd) :=
    ((((hblkT1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT1 ▸ h.1, h.2.1⟩)).trans
      (hblkT2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT2 ▸ h.1, h.2.1⟩))).trans
      (hblkT3.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT3 ▸ h.1, h.2.1⟩))).trans
      (hblkT4.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcT4 ▸ h.1, himE1 ▸ h.2.1⟩))).trans
      (hblkT5.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩))
  have hcmTop : commProj ((((rT1.2.2.2 ++ rT2.2.2.2) ++ rT3.2.2.2) ++ rT4.2.2.2) ++ rTop.2.2.2) =
    [] := by
    dsimp only [rT1, rT2, rT3, rT4, rTop]
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3FgTopOps1 (by decide),
      c3_commProj_evalMegaBlock_free c3FgTopOps2 (by decide),
      c3_commProj_evalMegaBlock_free c3FgTopOps3 (by decide),
      c3_commProj_evalMegaBlock_free c3FgTopOps4 (by decide),
      c3_commProj_evalMegaBlock_free c3FgTopOps5 (by decide), List.nil_append]
  have hldEnd : MegaImemLoaded 3 imEnd := megaImemLoaded_writeWord_stack hldE1 hoStk2
  have hpcTop : rTop.1.pc = 0x77a#32 := by rw [evalMegaBlock_pc, hpcT4]; decide
  have hntTop : rTop.1.trapped = false := (evalMegaBlock_trapped ..).trans hntT4
  have hnpTop : rTop.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpT4
  have hregTop : getSReg rTop.1 .x1 = ra ∧ getSReg rTop.1 .x2 = getSReg c0 .x2 ∧
      getSReg rTop.1 .x8 = s0 ∧ getSReg rTop.1 .x9 = s1 ∧ getSReg rTop.1 .x14 = wFin := by
    simp only [rTop, c3FgTopOps5, evC, ev0, exB, exI, exS, ebA, ebO,
        eiSl, getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c3fg2_getSReg_x0,
        BitVec.zero_add, hregT4.1, hregT4.2.1, hregT4.2.2.1, hregT4.2.2.2.1,
        hregT4.2.2.2.2.1, hregT4.2.2.2.2.2.2, hsh2, wFin, shr30Combine, and_self]
  have hret := coreIoExec_jalr 3 0x77a .x1 cert_fgRet rTop.1 imEnd hpcTop hntTop hnpTop hldEnd
    (by rw [hregTop.1]; exact hraEv)
  have hret' : CoreIoExec 3 [(0x77a#32, .pure)] (fun c im => c = rTop.1 ∧ im = imEnd)
      (fun c im => c = { rTop.1 with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hregTop.1] using hret
  have hoK1N : (pOut + w32 (4 * (k - 1))).toNat = pOut.toNat + 4 * (k - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hoKN : (pOut + w32 (4 * (k - 1)) + 4#32).toNat = pOut.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hoK1N]; lia
  have hagE1 : imemAgreeOutside imL imE1 (pOut.toNat / 4 + (k - 1)) (pOut.toNat / 4 + k) :=
    imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
  have hagE2 : imemAgreeOutside imE1 imEnd (pOut.toNat / 4 + k) (pOut.toNat / 4 + (k + 1)) :=
    imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
  have hagAll : imemAgreeOutside im0 imEnd (pOut.toNat / 4) (pOut.toNat / 4 + (k + 1)) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagL (Nat.le_refl _) (by lia))
      (imemAgreeOutside_trans
        (imemAgreeOutside_mono hagE1 (by lia) (by lia))
        (imemAgreeOutside_mono hagE2 (by lia) (Nat.le_refl _)))
  let os := osMid ++ [wPen, wFin]
  have hosL : os.length = k + 1 := by simp [os, hosMidL]; lia
  have hrdOs : readWords imEnd pOut (k + 1) = os := by
    rw [show k + 1 = (k - 1) + 2 by lia, readWords_append imEnd pOut (k - 1) 2 (by lia)]
    have hpre : readWords imEnd pOut (k - 1) = osMid :=
      (readWords_eq_of_agreeOutside hagE2 (by lia) (by lia) (Or.inl (by lia))).trans
        ((readWords_eq_of_agreeOutside hagE1 (by lia) (by lia) (Or.inl (by lia))).trans
          hrdMid)
    have htail : readWords imEnd (pOut + w32 (4 * (k - 1))) 2 = [wPen, wFin] := by
      rw [readWords_cons imEnd _ 1 (by lia)]
      have h0 : imEnd.readWord ((pOut + w32 (4 * (k - 1))).extractLsb' 2 10) = wPen := by
        rw [hagE2 _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
        exact WordMem.readWord_writeWord_same ..
      have h1 : readWords imEnd (pOut + w32 (4 * (k - 1)) + 4#32) 1 = [wFin] := by
        rw [readWords_cons imEnd _ 0 (by lia)]
        exact congrArg (· :: []) (WordMem.readWord_writeWord_same ..)
      rw [h0, h1]
    rw [hpre, htail]
  -- 4. Exact algebraic assembly: `words32Int os = zOut`
  have hosInt : words32Int os = zOut :=
    c3_fg_os_exact_int k hk1 s0 s1 f0 g0 fsTl gsTl osMid hfsTlL hgsTlL hosMidL w0 t0 lastW tTop
      topLo topHi wPen wFin hs htTopB hstep0E hlinMid rfl rfl rfl rfl zOut hDiv hRange
  have hlastOs : os.getLast? = some wFin := by
    simp [os, List.getLast?_append]
  refine ⟨_, { rTop.1 with pc := ra }, imEnd, os, ?_,
    ((hexInit.trans (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hblkTop).trans hret',
    rfl, hntTop, hnpTop, hldEnd, hagAll, hosL, hrdOs, hosInt,
    by rw [getSReg_with_pc, hregTop.2.2.2.2, hlastOs],
    by rw [getSReg_with_pc]; exact hregTop.2.1,
    by rw [getSReg_with_pc]; exact hregTop.2.2.1,
    by rw [getSReg_with_pc]; exact hregTop.2.2.2.1,
    by rw [getSReg_with_pc]; dsimp only [rTop]
       rw [c3_evalMegaBlock_preserves_reg .x26 c3FgTopOps5 (by decide), ← hcT4]
       dsimp only [rT4]
       rw [c3_evalMegaBlock_preserves_reg .x26 c3FgTopOps4 (by decide), ← hcT3]
       dsimp only [rT3]
       rw [c3_evalMegaBlock_preserves_reg .x26 c3FgTopOps3 (by decide), ← hcT2]
       dsimp only [rT2]
       rw [c3_evalMegaBlock_preserves_reg .x26 c3FgTopOps2 (by decide), ← hcT1]
       rw [c3_evalMegaBlock_preserves_reg .x26 c3FgTopOps1 (by decide), h26L, h26M],
    by rw [getSReg_with_pc]; dsimp only [rTop]
       rw [c3_evalMegaBlock_preserves_reg .x27 c3FgTopOps5 (by decide), ← hcT4]
       dsimp only [rT4]
       rw [c3_evalMegaBlock_preserves_reg .x27 c3FgTopOps4 (by decide), ← hcT3]
       dsimp only [rT3]
       rw [c3_evalMegaBlock_preserves_reg .x27 c3FgTopOps3 (by decide), ← hcT2]
       dsimp only [rT2]
       rw [c3_evalMegaBlock_preserves_reg .x27 c3FgTopOps2 (by decide), ← hcT1]
       rw [c3_evalMegaBlock_preserves_reg .x27 c3FgTopOps1 (by decide), h27L, h27M]⟩
  simp only [commProj_append, hcmInit, hcmL, hcmTop,
    show commProj [(0x77a#32, .pure)] = [] from rfl, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
