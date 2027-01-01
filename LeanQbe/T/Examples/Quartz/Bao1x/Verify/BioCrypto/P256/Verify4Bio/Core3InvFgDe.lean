/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvSubrsA

/-!
# Core 3 SafeGCD `de_update_unred`, `promote_signed_to_mod`,
  & `iv_update_fg` (`P256.Verify4Bio.Core3InvFgDe`)

Exact `CoreIoExec 3` proofs of:
1. `de_update_unred` (`0x60c..0x664`): exact signed `(s0*d + s1*e)` in `k+1` words.
2. `promote_signed_to_mod` (`0x668..0x6ae`): sign-extend `k`-word signed value to 8 words and
   conditionally add modulus `M` if negative.
3. `iv_update_fg` (`0x6b0..0x77a`): exact signed `(s0*f + s1*g) / 2^30` in `len+1` words.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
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
private theorem exH {d b o sz c im p} :
    execMegaMini (.lhu d b o) sz c im p =
      let addr := getSReg c b + o.toBitVec.setWidth 32
      let w := im.readWord (addr.extractLsb' 2 10)
      let h := if addr.getLsbD 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16
      ({ setSReg c d (h.zeroExtend 32) with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebS {a b} : evalMegaBinOp .sub a b = a - b := rfl
private theorem ebU {a b} : evalMegaBinOp .sltu a b = (if a.ult b then 1#32 else 0#32) := rfl
private theorem ebM {a b} : evalMegaBinOp .mul a b = a * b := rfl
private theorem ebH {a b} : evalMegaBinOp .mulh a b = rvMulh a b := rfl
private theorem ebHs {a b} : evalMegaBinOp .mulhsu a b = rvMulhsu a b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiSl {pc a v} : evalMegaImmOp pc .slli a v = a <<< v.toBitVec.toNat := rfl
private theorem eiSa {pc a v} :
    evalMegaImmOp pc .srai a v = a.sshiftRight v.toBitVec.toNat := rfl


private theorem c3fg_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

def c3MiniCommFree : MegaMiniOp → Bool
  | .nop | .bin .. | .imm .. | .lw .. | .lhu .. | .sw .. | .sh .. => true
  | _ => false

theorem c3_commProj_evalMegaBlock_free (ops : List (Nat × MegaMiniOp × Nat))
    (h : ops.all (fun x => c3MiniCommFree x.2.1) = true) (c : CSt) (im : Imem) :
    commProj (evalMegaBlock ops c im []).2.2.2 = [] := by
  induction ops generalizing c im with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩
    have hio : (execMegaMini op sz c im []).2.2.2.isComm = false := by
      cases op <;> first | rfl | cases h1
    have hpop : (execMegaMini op sz c im []).2.2.1 = [] := by
      cases op <;> first | rfl | cases h1
    dsimp only [evalMegaBlock]
    rw [hpop]
    simp only [commProj, hio, Bool.false_eq_true, ↓reduceIte]
    exact ih h2 _ _

def c3MiniNoWrite (r : Reg) : MegaMiniOp → Bool
  | .nop | .sw .. | .sh .. => true
  | .bin _ rd _ _ | .imm _ rd _ _ | .lw rd _ _ | .lhu rd _ _ => decide (rd ≠ r)
  | _ => false

theorem c3_evalMegaBlock_preserves_reg (r : Reg) (ops : List (Nat × MegaMiniOp × Nat))
    (h : ops.all (fun x => c3MiniNoWrite r x.2.1) = true) (c : CSt) (im : Imem) :
    getSReg (evalMegaBlock ops c im []).1 r = getSReg c r := by
  induction ops generalizing c im with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩
    have hpop : (execMegaMini op sz c im []).2.2.1 = [] := by
      cases op <;> first | rfl | cases h1
    have hreg : getSReg (execMegaMini op sz c im []).1 r = getSReg c r := by
      cases op with
      | nop | sw _ _ _ | sh _ _ _ => rfl
      | bin _ rd _ _ | imm _ rd _ _ | lw rd _ _ | lhu rd _ _ =>
        simp only [exB, exI, exH, exL, getSReg_with_pc]
        exact getSReg_setSReg_ne c (of_decide_eq_true h1) _
      | _ => cases h1
    dsimp only [evalMegaBlock]
    rw [hpop]
    exact (ih h2 _ _).trans hreg

theorem words32Nat_lt_pow (ws : L32) : words32Nat ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => decide
  | cons w tl ih =>
    rw [words32Nat_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add,
      Nat.mul_comm (2 ^ (32 * tl.length))]
    have hw := w.isLt
    have h1 : words32Nat tl + 1 ≤ 2 ^ (32 * tl.length) := ih
    have h2 : 2 ^ 32 * (words32Nat tl + 1) ≤ 2 ^ 32 * 2 ^ (32 * tl.length) :=
      Nat.mul_le_mul_left _ h1
    lia

private theorem nat_add_carry_combine {B a m car s1 out c1 c2 cOut : Nat}
    (h1 : s1 + c1 * B = m + car) (h2 : out + c2 * B = a + s1)
    (h3 : cOut = c2 + c1) : out + cOut * B = a + m + car := by
  rw [h3, Nat.add_mul]
  generalize c1 * B = x1 at h1 ⊢
  generalize c2 * B = x2 at h2 ⊢
  lia

private theorem nat_add_limb_step {a0 m0 car outW cMid cOut wOs wAs wMs P : Nat}
    (h1 : outW + cMid * 2 ^ 32 = a0 + m0 + car)
    (h2 : wOs + cOut * P = wAs + wMs + cMid) :
    outW + 2 ^ 32 * wOs + cOut * (2 ^ 32 * P) =
      a0 + 2 ^ 32 * wAs + (m0 + 2 ^ 32 * wMs) + car := by
  have hL : outW + 2 ^ 32 * wOs + cOut * (2 ^ 32 * P) =
      outW + 2 ^ 32 * (wOs + cOut * P) := by
    rw [Nat.mul_add, Nat.add_assoc]; congr 2; rw [Nat.mul_left_comm]
  rw [hL, h2, Nat.mul_add, Nat.mul_add]
  have h1' : outW + 2 ^ 32 * cMid = a0 + m0 + car := by rw [Nat.mul_comm] at h1; exact h1
  generalize 2 ^ 32 * cMid = x1 at h1' ⊢
  generalize 2 ^ 32 * wAs = x2
  generalize 2 ^ 32 * wMs = x3
  lia

private theorem int_prom_neg_add {P osN cN wsZ ws8N msN : Int}
    (hsum : osN + cN * P = ws8N + msN) (hws : wsZ = ws8N - P)
    (hos : osN < P) (hrng : -msN ≤ wsZ) (h01 : cN = 0 ∨ cN = 1) :
    osN = wsZ + msN := by
  rcases h01 with rfl | rfl
  · simp only [Int.zero_mul, Int.add_zero] at hsum; lia
  · simp only [Int.one_mul] at hsum; lia

private theorem readWords_one_write (im : Imem) (p v : W32) (hp : p.toNat + 4 ≤ 0x1000) :
    readWords (im.writeWord (p.extractLsb' 2 10) v) p 1 = [v] := by
  have _ := hp
  simp [readWords, WordMem.readWord_writeWord_same]

private theorem c3fg_dec_step (pc : Nat) (rd : Reg) (sz : Nat)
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

private theorem c3fg_dec_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

/-! ## 1. `de_update_unred` (`0x60c..0x664`) -/

private noncomputable def c3DeUInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x60c, .imm .addi .x5 .x0 0, 2)]
private noncomputable def c3DeUHeadOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x610, .lw .x13 .x11 0, 2), (0x612, .lw .x14 .x12 0, 2), (0x614, .bin .mul .x15 .x8 .x13, 4)]
private noncomputable def c3DeUHsuOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x61c, .bin .mulhsu .x3 .x8 .x13, 4), (0x620, .bin .mul .x13 .x9 .x14, 4),
   (0x624, .bin .mulhsu .x4 .x9 .x14, 4)]
private noncomputable def c3DeUMulhOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x658, .bin .mulh .x3 .x8 .x13, 4), (0x65c, .bin .mul .x13 .x9 .x14, 4),
   (0x660, .bin .mulh .x4 .x9 .x14, 4)]
private theorem int_lincomb_cons_step {o t s0 s1 d0 e0 dT eT tIn B : Int}
    (h1 : o + t * B = s0 * d0 + s1 * e0 + tIn) :
    o + B * (s0 * dT + s1 * eT + t) =
      s0 * (d0 + B * dT) + s1 * (e0 + B * eT) + tIn := by
  grobner

private noncomputable def c3DeUTail1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x628, .bin .add .x15 .x15 .x13, 2), (0x62a, .bin .add .x3 .x3 .x4, 2),
   (0x62c, .bin .sltu .x13 .x15 .x13, 4), (0x630, .bin .add .x15 .x15 .x5, 2),
   (0x632, .sw .x15 .x10 0, 2)]
private noncomputable def c3DeUTail2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x634, .bin .sltu .x14 .x15 .x5, 4), (0x638, .imm .srai .x5 .x5 31, 4),
   (0x63c, .bin .add .x5 .x5 .x3, 2), (0x63e, .bin .add .x5 .x5 .x13, 2),
   (0x640, .bin .add .x5 .x5 .x14, 2)]
private noncomputable def c3DeUTail3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x642, .imm .addi .x10 .x10 4, 2), (0x644, .imm .addi .x11 .x11 4, 2),
   (0x646, .imm .addi .x12 .x12 4, 2)]
private noncomputable def c3DeUEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x650, .sw .x5 .x10 0, 4), (0x654, .bin .add .x14 .x0 .x5, 2)]

private theorem cert_deUInit : decodeMegaBlock 3 0x60c 1 = some c3DeUInitOps := by decide
private theorem cert_deUDec0 : decodeMegaBlock 3 0x60e 1 = some [(0x60e, .imm .addi .x6 .x6 (-1),
    2)] := by decide
private theorem cert_deUHead : decodeMegaBlock 3 0x610 3 = some c3DeUHeadOps := by decide
private theorem cert_deUBrLast : checkBranchAt 3 0x618 0 .x6 .x0 64 4 = true := by decide
private theorem cert_deUHsu : decodeMegaBlock 3 0x61c 3 = some c3DeUHsuOps := by decide
private theorem cert_deUMulh : decodeMegaBlock 3 0x658 3 = some c3DeUMulhOps := by decide
private theorem cert_deUJTail : checkJalAt 3 0x664 .x0 (-60) 2 = true := by decide
private theorem cert_deUTail1 : decodeMegaBlock 3 0x628 5 = some c3DeUTail1Ops := by decide
private theorem cert_deUTail2 : decodeMegaBlock 3 0x634 5 = some c3DeUTail2Ops := by decide
private theorem cert_deUTail3 : decodeMegaBlock 3 0x642 3 = some c3DeUTail3Ops := by decide
private theorem cert_deUDec1 : decodeMegaBlock 3 0x648 1 = some [(0x648, .imm .addi .x6 .x6 (-1),
    4)] := by decide
private theorem cert_deUBrLoop : checkBranchAt 3 0x64c 3 .x6 .x0 (-60) 4 = true := by decide
private theorem cert_deUEpi : decodeMegaBlock 3 0x650 2 = some c3DeUEpiOps := by decide
private theorem cert_deURet : checkJalrAt 3 0x656 .x1 = true := by decide

private theorem c3_de_u_tail_exec (c0 : CSt) (im0 : Imem)
    (hi0 hi1 lo0 lo1 tIn pOut pD pE : W32)
    (hpc : c0.pc = 0x628#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (h3 : getSReg c0 .x3 = hi0) (h4 : getSReg c0 .x4 = hi1)
    (h5 : getSReg c0 .x5 = tIn) (h10 : getSReg c0 .x10 = pOut)
    (h11 : getSReg c0 .x11 = pD) (h12 : getSReg c0 .x12 = pE)
    (h13 : getSReg c0 .x13 = lo1) (h15 : getSReg c0 .x15 = lo0)
    (hoStk : isMegaStackWordAddr 3 pOut) :
    let outW := lo0 + lo1 + tIn
    let tOut := tIn.sshiftRight 31 + (hi0 + hi1) +
      (if (lo0 + lo1).ult lo1 then 1#32 else 0#32) +
      (if outW.ult tIn then 1#32 else 0#32)
    let im1 := im0.writeWord (pOut.extractLsb' 2 10) outW
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      c1.pc = 0x648#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x5 = tOut ∧ getSReg c1 .x6 = getSReg c0 .x6 ∧
      getSReg c1 .x8 = getSReg c0 .x8 ∧ getSReg c1 .x9 = getSReg c0 .x9 ∧
      getSReg c1 .x10 = pOut + 4#32 ∧ getSReg c1 .x11 = pD + 4#32 ∧
      getSReg c1 .x12 = pE + 4#32 ∧ getSReg c1 .x15 = outW ∧
      getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let s01 := lo0 + lo1
  let c01 : W32 := if s01.ult lo1 then 1#32 else 0#32
  let outW := s01 + tIn
  let im1 := im0.writeWord (pOut.extractLsb' 2 10) outW
  let r1 := evalMegaBlock c3DeUTail1Ops c0 im0 []
  have hblk1 := coreIoExec_of_megaBlock 3 5 0x628 c3DeUTail1Ops cert_deUTail1 c0 im0 []
    hpc hnt hnp hld (by simp only [c3DeUTail1Ops, mpC, mp0, mpB, mpS, exB, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw3,
                getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
                reduceCtorEq, ↓reduceIte, h10, i64w (0 : Int64) 0#32,
                BitVec.add_zero]; exact ⟨trivial, trivial, trivial, trivial, hoStk, trivial⟩)
  dsimp only at hblk1
  obtain ⟨c1, hc1⟩ : ∃ c, r1.1 = c := ⟨_, rfl⟩
  have him1 : r1.2.1 = im1 := by
    simp only [r1, c3DeUTail1Ops, evC, ev0, exB, exS, ebA, ebU,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h10, h13, h15,
        i64w (0 : Int64) 0#32, BitVec.add_zero, s01, outW, im1]
  have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hoStk
  have hpc1 : c1.pc = 0x634#32 := hc1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
  have hnt1 : c1.trapped = false := hc1 ▸ (evalMegaBlock_trapped ..).trans hnt
  have hnp1 : c1.pendingWb = none := hc1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
  have hreg1 : getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x3 = hi0 + hi1 ∧ getSReg c1 .x5 = tIn ∧ getSReg c1 .x6 = getSReg c0 .x6 ∧
      getSReg c1 .x8 = getSReg c0 .x8 ∧ getSReg c1 .x9 = getSReg c0 .x9 ∧
      getSReg c1 .x10 = pOut ∧ getSReg c1 .x11 = pD ∧ getSReg c1 .x12 = pE ∧
      getSReg c1 .x13 = c01 ∧ getSReg c1 .x15 = outW := by
    rw [← hc1]
    simp only [r1, c3DeUTail1Ops, evC, ev0, exB, exS, ebA, ebU,
        getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h3, h4, h5, h10, h11, h12,
        h13, h15, s01, c01, outW, and_self]
  have h27_1 : getSReg c1 .x27 = getSReg c0 .x27 := by
    rw [← hc1]
    simp only [r1, c3DeUTail1Ops, evC, ev0, exB, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte]
  let r2 := evalMegaBlock c3DeUTail2Ops c1 im1 []
  have hblk2 := coreIoExec_of_megaBlock 3 5 0x634 c3DeUTail2Ops cert_deUTail2 c1 im1 []
    hpc1 hnt1 hnp1 hld1 (by simp [c3DeUTail2Ops, mpC, mp0, mpB, mpI])
  dsimp only at hblk2
  obtain ⟨c2, hc2⟩ : ∃ c, r2.1 = c := ⟨_, rfl⟩
  have hpc2 : c2.pc = 0x642#32 := hc2 ▸ by rw [evalMegaBlock_pc, hpc1]; decide
  have hnt2 : c2.trapped = false := hc2 ▸ (evalMegaBlock_trapped ..).trans hnt1
  have hnp2 : c2.pendingWb = none := hc2 ▸ (evalMegaBlock_pendingWb ..).trans hnp1
  let tOut := tIn.sshiftRight 31 + (hi0 + hi1) + c01 + (if outW.ult tIn then 1#32 else 0#32)
  have hreg2 : getSReg c2 .x1 = getSReg c0 .x1 ∧ getSReg c2 .x2 = getSReg c0 .x2 ∧
      getSReg c2 .x5 = tOut ∧ getSReg c2 .x6 = getSReg c0 .x6 ∧
      getSReg c2 .x8 = getSReg c0 .x8 ∧ getSReg c2 .x9 = getSReg c0 .x9 ∧
      getSReg c2 .x10 = pOut ∧ getSReg c2 .x11 = pD ∧ getSReg c2 .x12 = pE ∧
      getSReg c2 .x15 = outW := by
    rw [← hc2]
    simp only [r2, c3DeUTail2Ops, evC, ev0, exB, exI, ebA, ebU, eiSa,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14,
        reduceCtorEq, ↓reduceIte, hreg1.1, hreg1.2.1, hreg1.2.2.1, hreg1.2.2.2.1,
        hreg1.2.2.2.2.1, hreg1.2.2.2.2.2.1, hreg1.2.2.2.2.2.2.1, hreg1.2.2.2.2.2.2.2.1,
        hreg1.2.2.2.2.2.2.2.2.1, hreg1.2.2.2.2.2.2.2.2.2.1, hreg1.2.2.2.2.2.2.2.2.2.2.1,
        hreg1.2.2.2.2.2.2.2.2.2.2.2, show (31 : Int64).toBitVec.toNat = 31 from rfl, tOut,
        and_self]
  have h27_2 : getSReg c2 .x27 = getSReg c0 .x27 := by
    rw [← hc2]
    simp only [r2, c3DeUTail2Ops, evC, ev0, exB, exI, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h27_1]
  let r3 := evalMegaBlock c3DeUTail3Ops c2 im1 []
  have hblk3 := coreIoExec_of_megaBlock 3 3 0x642 c3DeUTail3Ops cert_deUTail3 c2 im1 []
    hpc2 hnt2 hnp2 hld1 (by simp [c3DeUTail3Ops, mpC, mp0, mpI])
  dsimp only at hblk3
  have hpc3 : r3.1.pc = 0x648#32 := by rw [evalMegaBlock_pc, hpc2]; decide
  have hnt3 : r3.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt2
  have hnp3 : r3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp2
  have hreg3 : getSReg r3.1 .x1 = getSReg c0 .x1 ∧ getSReg r3.1 .x2 = getSReg c0 .x2 ∧
      getSReg r3.1 .x5 = tOut ∧ getSReg r3.1 .x6 = getSReg c0 .x6 ∧
      getSReg r3.1 .x8 = getSReg c0 .x8 ∧ getSReg r3.1 .x9 = getSReg c0 .x9 ∧
      getSReg r3.1 .x10 = pOut + 4#32 ∧ getSReg r3.1 .x11 = pD + 4#32 ∧
      getSReg r3.1 .x12 = pE + 4#32 ∧ getSReg r3.1 .x15 = outW := by
    simp only [r3, c3DeUTail3Ops, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, hreg2.1, hreg2.2.1, hreg2.2.2.1, hreg2.2.2.2.1,
        hreg2.2.2.2.2.1, hreg2.2.2.2.2.2.1, hreg2.2.2.2.2.2.2.1, hreg2.2.2.2.2.2.2.2.1,
        hreg2.2.2.2.2.2.2.2.2.1, hreg2.2.2.2.2.2.2.2.2.2, i64w (4 : Int64) 4#32, and_self]
  have h27_3 : getSReg r3.1 .x27 = getSReg c0 .x27 := by
    simp only [r3, c3DeUTail3Ops, evC, ev0, exI, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, h27_2]
  refine ⟨_, r3.1, ?_,
    ((hblk1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hc1 ▸ h.1, him1 ▸ h.2.1⟩)).trans
      (hblk2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hc2 ▸ h.1, h.2.1⟩))).trans
      (hblk3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
    hpc3, hnt3, hnp3, hld1, hreg3.1, hreg3.2.1, hreg3.2.2.1, hreg3.2.2.2.1, hreg3.2.2.2.2.1,
    hreg3.2.2.2.2.2.1, hreg3.2.2.2.2.2.2.1, hreg3.2.2.2.2.2.2.2.1, hreg3.2.2.2.2.2.2.2.2.1,
    hreg3.2.2.2.2.2.2.2.2.2, h27_3⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3DeUTail1Ops (by decide),
    c3_commProj_evalMegaBlock_free c3DeUTail2Ops (by decide),
    c3_commProj_evalMegaBlock_free c3DeUTail3Ops (by decide), List.nil_append]

private theorem c3_de_unred_loop_exec (m : Nat) (hm : m ≤ 6) :
    ∀ (c0 : CSt) (im0 : Imem) (pOut pD pE s0 s1 tIn : W32) (ds es : L32),
      ds.length = m + 1 → es.length = m + 1 →
      s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30 → tIn.toInt.natAbs ≤ 2 ^ 30 →
      c0.pc = 0x610#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pOut → getSReg c0 .x11 = pD → getSReg c0 .x12 = pE →
      getSReg c0 .x8 = s0 → getSReg c0 .x9 = s1 → getSReg c0 .x5 = tIn →
      getSReg c0 .x6 = w32 m →
      megaImageBytes 3 ≤ pOut.toNat → pOut.toNat % 4 = 0 →
      pOut.toNat + 4 * (m + 2) ≤ 0x1000 →
      pD.toNat % 4 = 0 → pD.toNat + 4 * (m + 1) ≤ 0x1000 → readWords im0 pD (m + 1) = ds →
      pE.toNat % 4 = 0 → pE.toNat + 4 * (m + 1) ≤ 0x1000 → readWords im0 pE (m + 1) = es →
      (pOut.toNat + 4 * (m + 2) ≤ pD.toNat ∨ pD.toNat + 4 * (m + 1) ≤ pOut.toNat) →
      (pOut = pE ∨ pOut.toNat + 4 * (m + 2) ≤ pE.toNat ∨ pE.toNat + 4 * (m + 1) ≤ pOut.toNat) →
      ∃ tr c1 im1 os,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x650#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + (m + 1)) ∧
        os.length = m + 1 ∧ readWords im1 pOut (m + 1) = os ∧
        getSReg c1 .x10 = pOut + w32 (4 * (m + 1)) ∧
        os.getLast? = some (getSReg c1 .x15) ∧
        (getSReg c1 .x5).toInt.natAbs ≤ 2 ^ 30 ∧
        words32Int (os ++ [getSReg c1 .x5]) =
          s0.toInt * words32Int ds + s1.toInt * words32Int es + tIn.toInt ∧
        getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
        getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction m with
  | zero =>
    intro c0 im0 pOut pD pE s0 s1 tIn ds es hdsL hesL hs ht hpc hnt hnp hld h10 h11 h12 h8 h9 h5 h6
      hoLo ho4 hoHi hd4 hdHi hdRd he4 heHi heRd _ _
    rcases ds with _ | ⟨d0, _ | _⟩ <;> try (simp at hdsL)
    rcases es with _ | ⟨e0, _ | _⟩ <;> try (simp at hesL)
    have hd0V : im0.readWord (pD.extractLsb' 2 10) = d0 := by
      have h := congrArg List.head? hdRd
      rw [readWords_cons im0 pD 0 (by lia)] at h
      simpa using h
    have he0V : im0.readWord (pE.extractLsb' 2 10) = e0 := by
      have h := congrArg List.head? heRd
      rw [readWords_cons im0 pE 0 (by lia)] at h
      simpa using h
    have hdLoc : isLocalWordAddr pD := ⟨by lia, hd4⟩
    have heLoc : isLocalWordAddr pE := ⟨by lia, he4⟩
    have hoStk : isMegaStackWordAddr 3 pOut := ⟨hoLo, by lia, ho4⟩
    let rH := evalMegaBlock c3DeUHeadOps c0 im0 []
    have hblkH := coreIoExec_of_megaBlock 3 3 0x610 c3DeUHeadOps cert_deUHead c0 im0 []
      hpc hnt hnp hld (by
        simp only [c3DeUHeadOps, mpC, mp0, mpB, mpL, exB, exL,
          getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero]
        exact ⟨hdLoc, heLoc, trivial, trivial⟩)
    dsimp only at hblkH
    have hpcH : rH.1.pc = 0x618#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntH : rH.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpH : rH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregH : getSReg rH.1 .x1 = getSReg c0 .x1 ∧ getSReg rH.1 .x2 = getSReg c0 .x2 ∧
        getSReg rH.1 .x5 = tIn ∧ getSReg rH.1 .x6 = 0#32 ∧ getSReg rH.1 .x8 = s0 ∧
        getSReg rH.1 .x9 = s1 ∧ getSReg rH.1 .x10 = pOut ∧ getSReg rH.1 .x11 = pD ∧
        getSReg rH.1 .x12 = pE ∧ getSReg rH.1 .x13 = d0 ∧ getSReg rH.1 .x14 = e0 ∧
        getSReg rH.1 .x15 = s0 * d0 := by
      simp only [rH, c3DeUHeadOps, evC, ev0, exB, exL, ebM, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h6, h8, h9, h10, h11,
          h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hd0V, he0V, and_self]
    have hbrL := coreIoExec_branch_tgt 3 0x618 0 .x6 .x0 64 4 0x658#32 0x61c#32 cert_deUBrLast
      (by decide) (by decide) (by decide) rH.1 im0 hpcH hntH hnpH hld
    have hcT : branchCond 0 (getSReg rH.1 .x6) (getSReg rH.1 .x0) = true := by
      rw [hregH.2.2.2.1, c3fg_getSReg_x0]; rfl
    have hbrL' : CoreIoExec 3 [(0x618#32, .pure)] (fun c im => c = rH.1 ∧ im = im0)
        (fun c im => c = { rH.1 with pc := 0x658#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrL
    let rM := evalMegaBlock c3DeUMulhOps { rH.1 with pc := 0x658#32 } im0 []
    have hblkM := coreIoExec_of_megaBlock 3 3 0x658 c3DeUMulhOps cert_deUMulh
      { rH.1 with pc := 0x658#32 } im0 [] rfl hntH hnpH hld
      (by simp [c3DeUMulhOps, mpC, mp0, mpB])
    dsimp only at hblkM
    have hpcM : rM.1.pc = 0x664#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntH
    have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpH
    have hjT := coreIoExec_jal_tgt 3 0x664 .x0 (-60) 2 0x628#32 0x666#32 cert_deUJTail
      (by decide) (by decide) (by decide) rM.1 im0 hpcM hntM hnpM hld
    let cT0 := { rM.1 with pc := 0x628#32 }
    have hregT0 : getSReg cT0 .x1 = getSReg c0 .x1 ∧ getSReg cT0 .x2 = getSReg c0 .x2 ∧
        getSReg cT0 .x3 = rvMulh s0 d0 ∧ getSReg cT0 .x4 = rvMulh s1 e0 ∧
        getSReg cT0 .x5 = tIn ∧ getSReg cT0 .x6 = 0#32 ∧ getSReg cT0 .x8 = s0 ∧
        getSReg cT0 .x9 = s1 ∧ getSReg cT0 .x10 = pOut ∧ getSReg cT0 .x11 = pD ∧
        getSReg cT0 .x12 = pE ∧ getSReg cT0 .x13 = s1 * e0 ∧ getSReg cT0 .x15 = s0 * d0 := by
      simp only [cT0, rM, c3DeUMulhOps, evC, ev0, exB, ebM, ebH,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregH.1, hregH.2.1,
          hregH.2.2.1, hregH.2.2.2.1, hregH.2.2.2.2.1, hregH.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.2.2.2.2.2, and_self]
    let outW := s0 * d0 + s1 * e0 + tIn
    let tOut := tIn.sshiftRight 31 + (rvMulh s0 d0 + rvMulh s1 e0) +
      (if (s0 * d0 + s1 * e0).ult (s1 * e0) then 1#32 else 0#32) +
      (if outW.ult tIn then 1#32 else 0#32)
    let im1 := im0.writeWord (pOut.extractLsb' 2 10) outW
    have h27T0 : getSReg cT0 .x27 = getSReg c0 .x27 := by
      simp only [cT0, rM, rH, c3DeUMulhOps, c3DeUHeadOps, evC, ev0, exB, exL,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte]
    obtain ⟨trT, cT, hcmT, hexT, hpcT, hntT, hnpT, hld1, h1T, h2T, h5T, h6T, h8T, h9T,
      h10T, _, _, h15T, h27T⟩ :=
      c3_de_u_tail_exec cT0 im0 (rvMulh s0 d0) (rvMulh s1 e0) (s0 * d0) (s1 * e0) tIn pOut pD pE
        rfl hntM hnpM hld hregT0.2.2.1 hregT0.2.2.2.1 hregT0.2.2.2.2.1 hregT0.2.2.2.2.2.2.2.2.1
        hregT0.2.2.2.2.2.2.2.2.2.1 hregT0.2.2.2.2.2.2.2.2.2.2.1 hregT0.2.2.2.2.2.2.2.2.2.2.2.1
        hregT0.2.2.2.2.2.2.2.2.2.2.2.2 hoStk
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3fg_dec_step 0x648 .x6 4 cert_deUDec1 hw6 cT im1 hpcT hntT hnpT hld1
    have hpcD' : cD.pc = 0x64c#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = 0xffffffff#32 := by rw [h6D, h6T, hregT0.2.2.2.2.2.1]; decide
    have hbrLoop := coreIoExec_branch_tgt 3 0x64c 3 .x6 .x0 (-60) 4 0x610#32 0x650#32 cert_deUBrLoop
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hcF : branchCond 3 (getSReg cD .x6) (getSReg cD .x0) = false := by
      rw [h6D', c3fg_getSReg_x0]; decide
    have hbrLoop' : CoreIoExec 3 [(0x64c#32, .pure)] (fun c im => c = cD ∧ im = im1)
        (fun c im => c = { cD with pc := 0x650#32 } ∧ im = im1 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrLoop
    have hstep := bv32_lincomb_step_mulh s0 s1 d0 e0 tIn hs ht
    refine ⟨_, { cD with pc := 0x650#32 }, im1, [outW], ?_,
      ((((((hblkH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hbrL'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjT.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        hexT).trans hexD).trans hbrLoop',
      rfl, hntD, hnpD, hld1,
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia), rfl,
      readWords_one_write im0 pOut outW (by lia),
      by rw [getSReg_with_pc, hfrD .x10 (by decide), h10T],
      by rw [getSReg_with_pc, hfrD .x15 (by decide), h15T]; rfl,
      by rw [getSReg_with_pc, hfrD .x5 (by decide), h5T]; exact hstep.2,
      by rw [getSReg_with_pc, hfrD .x5 (by decide), h5T]
         change (outW.toNat : Int) + 2 ^ 32 * tOut.toInt =
           s0.toInt * d0.toInt + s1.toInt * e0.toInt + tIn.toInt
         rw [Int.mul_comm (2 ^ 32 : Int)]
         exact hstep.1,
      by rw [getSReg_with_pc, hfrD .x1 (by decide), h1T, hregT0.1],
      by rw [getSReg_with_pc, hfrD .x2 (by decide), h2T, hregT0.2.1],
      by rw [getSReg_with_pc, hfrD .x8 (by decide), h8T, hregT0.2.2.2.2.2.2.1],
      by rw [getSReg_with_pc, hfrD .x9 (by decide), h9T, hregT0.2.2.2.2.2.2.2.1],
      by rw [getSReg_with_pc, hfrD .x27 (by decide), h27T, h27T0]⟩
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3DeUHeadOps (by decide),
      show commProj [(0x618#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3DeUMulhOps (by decide),
      show commProj [(0x664#32, .pure)] = [] from rfl, hcmT,
      hcmD, show commProj [(0x64c#32, .pure)] = [] from rfl, List.nil_append]
  | succ m' ih =>
    intro c0 im0 pOut pD pE s0 s1 tIn ds es hdsL hesL hs ht hpc hnt hnp hld h10 h11 h12 h8 h9 h5 h6
      hoLo ho4 hoHi hd4 hdHi hdRd he4 heHi heRd hdisjD hdisjE
    rcases ds with _ | ⟨d0, dsTl⟩; · simp at hdsL
    rcases es with _ | ⟨e0, esTl⟩; · simp at hesL
    have hdsTlL : dsTl.length = m' + 1 := by simpa using hdsL
    have hesTlL : esTl.length = m' + 1 := by simpa using hesL
    have hspD := readWords_cons im0 pD (m' + 1) hdHi; rw [hdRd] at hspD; injection hspD with hd0V
      hdTlRd
    have hspE := readWords_cons im0 pE (m' + 1) heHi; rw [heRd] at hspE; injection hspE with he0V
      heTlRd
    have hdLoc : isLocalWordAddr pD := ⟨by lia, hd4⟩
    have heLoc : isLocalWordAddr pE := ⟨by lia, he4⟩
    have hoStk : isMegaStackWordAddr 3 pOut := ⟨hoLo, by lia, ho4⟩
    let rH := evalMegaBlock c3DeUHeadOps c0 im0 []
    have hblkH := coreIoExec_of_megaBlock 3 3 0x610 c3DeUHeadOps cert_deUHead c0 im0 []
      hpc hnt hnp hld (by
        simp only [c3DeUHeadOps, mpC, mp0, mpB, mpL, exB, exL,
          getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero]
        exact ⟨hdLoc, heLoc, trivial, trivial⟩)
    dsimp only at hblkH
    have hpcH : rH.1.pc = 0x618#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntH : rH.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpH : rH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hregH : getSReg rH.1 .x1 = getSReg c0 .x1 ∧ getSReg rH.1 .x2 = getSReg c0 .x2 ∧
        getSReg rH.1 .x5 = tIn ∧ getSReg rH.1 .x6 = w32 (m' + 1) ∧ getSReg rH.1 .x8 = s0 ∧
        getSReg rH.1 .x9 = s1 ∧ getSReg rH.1 .x10 = pOut ∧ getSReg rH.1 .x11 = pD ∧
        getSReg rH.1 .x12 = pE ∧ getSReg rH.1 .x13 = d0 ∧ getSReg rH.1 .x14 = e0 ∧
        getSReg rH.1 .x15 = s0 * d0 := by
      simp only [rH, c3DeUHeadOps, evC, ev0, exB, exL, ebM, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h6, h8, h9, h10, h11,
          h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hd0V, he0V, and_self]
    have hbrL := coreIoExec_branch_tgt 3 0x618 0 .x6 .x0 64 4 0x658#32 0x61c#32 cert_deUBrLast
      (by decide) (by decide) (by decide) rH.1 im0 hpcH hntH hnpH hld
    have hcF : branchCond 0 (getSReg rH.1 .x6) (getSReg rH.1 .x0) = false := by
      rw [hregH.2.2.2.1, c3fg_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]
      intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
    have hbrL' : CoreIoExec 3 [(0x618#32, .pure)] (fun c im => c = rH.1 ∧ im = im0)
        (fun c im => c = { rH.1 with pc := 0x61c#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrL
    let rM := evalMegaBlock c3DeUHsuOps { rH.1 with pc := 0x61c#32 } im0 []
    have hblkM := coreIoExec_of_megaBlock 3 3 0x61c c3DeUHsuOps cert_deUHsu
      { rH.1 with pc := 0x61c#32 } im0 [] rfl hntH hnpH hld
      (by simp [c3DeUHsuOps, mpC, mp0, mpB])
    dsimp only at hblkM
    have hpcM : rM.1.pc = 0x628#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntH
    have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpH
    have hregM : getSReg rM.1 .x1 = getSReg c0 .x1 ∧ getSReg rM.1 .x2 = getSReg c0 .x2 ∧
        getSReg rM.1 .x3 = rvMulhsu s0 d0 ∧ getSReg rM.1 .x4 = rvMulhsu s1 e0 ∧
        getSReg rM.1 .x5 = tIn ∧ getSReg rM.1 .x6 = w32 (m' + 1) ∧ getSReg rM.1 .x8 = s0 ∧
        getSReg rM.1 .x9 = s1 ∧ getSReg rM.1 .x10 = pOut ∧ getSReg rM.1 .x11 = pD ∧
        getSReg rM.1 .x12 = pE ∧ getSReg rM.1 .x13 = s1 * e0 ∧ getSReg rM.1 .x15 = s0 * d0 := by
      simp only [rM, c3DeUHsuOps, evC, ev0, exB, ebM, ebHs, getSReg_with_pc,
          getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregH.1, hregH.2.1,
          hregH.2.2.1, hregH.2.2.2.1, hregH.2.2.2.2.1, hregH.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.2.2.2.1, hregH.2.2.2.2.2.2.2.2.2.2.1,
          hregH.2.2.2.2.2.2.2.2.2.2.2, and_self]
    let outW := s0 * d0 + s1 * e0 + tIn
    let tMid := tIn.sshiftRight 31 + (rvMulhsu s0 d0 + rvMulhsu s1 e0) +
      (if (s0 * d0 + s1 * e0).ult (s1 * e0) then 1#32 else 0#32) +
      (if outW.ult tIn then 1#32 else 0#32)
    let im1 := im0.writeWord (pOut.extractLsb' 2 10) outW
    have h27M : getSReg rM.1 .x27 = getSReg c0 .x27 := by
      simp only [rM, rH, c3DeUHsuOps, c3DeUHeadOps, evC, ev0, exB, exL,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte]
    obtain ⟨trT, cT, hcmT, hexT, hpcT, hntT, hnpT, hld1, h1T, h2T, h5T, h6T, h8T, h9T,
      h10T, h11T, h12T, _, h27T⟩ :=
      c3_de_u_tail_exec rM.1 im0 (rvMulhsu s0 d0) (rvMulhsu s1 e0) (s0 * d0) (s1 * e0) tIn pOut pD
        pE
        hpcM hntM hnpM hld hregM.2.2.1 hregM.2.2.2.1 hregM.2.2.2.2.1 hregM.2.2.2.2.2.2.2.2.1
        hregM.2.2.2.2.2.2.2.2.2.1 hregM.2.2.2.2.2.2.2.2.2.2.1 hregM.2.2.2.2.2.2.2.2.2.2.2.1
        hregM.2.2.2.2.2.2.2.2.2.2.2.2 hoStk
    have hag1 : imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3fg_dec_step 0x648 .x6 4 cert_deUDec1 hw6 cT im1 hpcT hntT hnpT hld1
    have hpcD' : cD.pc = 0x64c#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = w32 m' := by rw [h6D, h6T, hregM.2.2.2.2.2.1, c3fg_dec_nat]
    have hbrLoop := coreIoExec_branch_tgt 3 0x64c 3 .x6 .x0 (-60) 4 0x610#32 0x650#32 cert_deUBrLoop
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hcT : branchCond 3 (getSReg cD .x6) (getSReg cD .x0) = true := by
      rw [h6D', c3fg_getSReg_x0]
      simp only [branchCond, BitVec.slt, bv32_toInt_eq, BitVec.toNat_ofNat]
      have hlt : m' % 2 ^ 32 < 2 ^ 31 := by lia
      simp only [hlt, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
      lia
    have hbrLoop' : CoreIoExec 3 [(0x64c#32, .pure)] (fun c im => c = cD ∧ im = im1)
        (fun c im => c = { cD with pc := 0x610#32 } ∧ im = im1 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrLoop
    have ho4N : (pOut + 4#32).toNat = pOut.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have he4N : (pE + 4#32).toNat = pE.toNat + 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hstep := bv32_lincomb_step_hsu s0 s1 d0 e0 tIn hs ht
    have hdTl1 : readWords im1 (pD + 4#32) (m' + 1) = dsTl :=
      (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
        (by rcases hdisjD with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans
          hdTlRd.symm
    have heTl1 : readWords im1 (pE + 4#32) (m' + 1) = esTl :=
      (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
        (by rcases hdisjE with rfl | h1 | h2
            · exact Or.inr (by lia)
            · exact Or.inr (by lia)
            · exact Or.inl (by lia))).trans heTlRd.symm
    obtain ⟨trR, cEnd, imEnd, osTl, hcmR, hexR, hpcE, hntE, hnpE, hldE, hagR, hosTlL, hrdTl,
      h10E, h15E, h5B, hlinR, h1E, h2E, h8E, h9E, h27E⟩ :=
      ih (by lia) { cD with pc := 0x610#32 } im1 (pOut + 4#32) (pD + 4#32) (pE + 4#32) s0 s1 tMid
        dsTl esTl hdsTlL hesTlL hs hstep.2 rfl hntD hnpD hld1
        (by rw [getSReg_with_pc, hfrD .x10 (by decide), h10T])
        (by rw [getSReg_with_pc, hfrD .x11 (by decide), h11T])
        (by rw [getSReg_with_pc, hfrD .x12 (by decide), h12T])
        (by rw [getSReg_with_pc, hfrD .x8 (by decide), h8T, hregM.2.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x9 (by decide), h9T, hregM.2.2.2.2.2.2.2.1])
        (by rw [getSReg_with_pc, hfrD .x5 (by decide), h5T])
        (by rw [getSReg_with_pc]; exact h6D')
        (by lia) (by lia) (by lia) (by lia) (by lia) hdTl1 (by lia) (by lia) heTl1
        (by rcases hdisjD with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
        (by rcases hdisjE with rfl | h1 | h2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by lia))
            · exact Or.inr (Or.inr (by lia)))
    have hrdAll : readWords imEnd pOut (m' + 2) = outW :: osTl := by
      rw [readWords_cons imEnd pOut (m' + 1) (by lia), hrdTl]
      have h0 : imEnd.readWord (pOut.extractLsb' 2 10) = outW := by
        rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
        exact WordMem.readWord_writeWord_same ..
      rw [h0]
    refine ⟨_, cEnd, imEnd, outW :: osTl, ?_,
      ((((((hblkH.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hbrL'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        hexT).trans hexD).trans
        (hbrLoop'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
      hpcE, hntE, hnpE, hldE,
      imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
        (imemAgreeOutside_mono hagR (by lia) (by lia)),
      by simp [hosTlL], hrdAll,
      by rw [h10E]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; lia,
      by rw [List.getLast?_cons, h15E]; simp, h5B, ?_,
      h1E.trans (by rw [getSReg_with_pc, hfrD .x1 (by decide), h1T, hregM.1]),
      h2E.trans (by rw [getSReg_with_pc, hfrD .x2 (by decide), h2T, hregM.2.1]), h8E, h9E,
      h27E.trans (by rw [getSReg_with_pc, hfrD .x27 (by decide), h27T, h27M])⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3DeUHeadOps (by decide),
        show commProj [(0x618#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3DeUHsuOps (by decide), hcmT, hcmD,
        show commProj [(0x64c#32, .pure)] = [] from rfl, hcmR, List.nil_append]
    · have hdsNe : dsTl ≠ [] := fun h => by simp [h] at hdsTlL
      have hesNe : esTl ≠ [] := fun h => by simp [h] at hesTlL
      rw [List.cons_append, words32Int_cons_ne_nil outW (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _)),
        hlinR, words32Int_cons_ne_nil d0 hdsNe, words32Int_cons_ne_nil e0 hesNe]
      exact int_lincomb_cons_step hstep.1

theorem c3_de_update_unred_exec (c0 : CSt) (im0 : Imem) (pOut pD pE s0 s1 ra : W32)
    (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (ds es : L32)
    (hdsL : ds.length = k) (hesL : es.length = k)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (hpc : c0.pc = 0x60c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = pOut) (h11 : getSReg c0 .x11 = pD) (h12 : getSReg c0 .x12 = pE)
    (h8 : getSReg c0 .x8 = s0) (h9 : getSReg c0 .x9 = s1) (h6 : getSReg c0 .x6 = w32 k)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 4 * (k + 1) ≤ 0x1000)
    (hd4 : pD.toNat % 4 = 0) (hdHi : pD.toNat + 4 * k ≤ 0x1000) (hdRd : readWords im0 pD k = ds)
    (he4 : pE.toNat % 4 = 0) (heHi : pE.toNat + 4 * k ≤ 0x1000) (heRd : readWords im0 pE k = es)
    (hdisjD : pOut.toNat + 4 * (k + 1) ≤ pD.toNat ∨ pD.toNat + 4 * k ≤ pOut.toNat)
    (hdisjE : pOut = pE ∨ pOut.toNat + 4 * (k + 1) ≤ pE.toNat ∨ pE.toNat + 4 * k ≤ pOut.toNat) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + (k + 1)) ∧
      os.length = k + 1 ∧ readWords im1 pOut (k + 1) = os ∧
      words32Int os = s0.toInt * words32Int ds + s1.toInt * words32Int es ∧
      os[k]? = some (getSReg c1 .x14) ∧
      os[k - 1]? = some (getSReg c1 .x15) ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧
      getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by lia⟩
  let rI := evalMegaBlock c3DeUInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 1 0x60c c3DeUInitOps cert_deUInit c0 im0 []
    hpc hnt hnp hld (by simp [c3DeUInitOps, mpC, mp0, mpI])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x60e#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
    c3fg_dec_step 0x60e .x6 2 cert_deUDec0 hw6 rI.1 im0 hpcI hntI hnpI hld
  have hgetI : ∀ reg, reg ≠ .x5 → getSReg rI.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [rI, c3DeUInitOps, evC, ev0, exI, getSReg_with_pc,
        getSReg_setSReg_ne _ hne.symm]
  have h5I : getSReg rI.1 .x5 = 0#32 := by
    simp only [rI, c3DeUInitOps, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_same _ hw5, c3fg_getSReg_x0, BitVec.zero_add,
        i64w (0 : Int64) 0#32]
  obtain ⟨trL, cL, imL, osL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, hosL, hrdL,
    h10L, h15L, _, hlinL, h1L, h2L, h8L, h9L, h27L⟩ :=
    c3_de_unred_loop_exec m (by lia) cD im0 pOut pD pE s0 s1 0#32 ds es hdsL hesL hs
      (by decide) (by rw [hpcD]; decide) hntD hnpD hld
      (by rw [hfrD .x10 (by decide), hgetI .x10 (by decide)]; exact h10)
      (by rw [hfrD .x11 (by decide), hgetI .x11 (by decide)]; exact h11)
      (by rw [hfrD .x12 (by decide), hgetI .x12 (by decide)]; exact h12)
      (by rw [hfrD .x8 (by decide), hgetI .x8 (by decide)]; exact h8)
      (by rw [hfrD .x9 (by decide), hgetI .x9 (by decide)]; exact h9)
      (by rw [hfrD .x5 (by decide)]; exact h5I)
      (by rw [h6D, hgetI .x6 (by decide), h6, c3fg_dec_nat])
      hoLo ho4 hoHi hd4 hdHi hdRd he4 heHi heRd hdisjD hdisjE
  have hoTopStk : isMegaStackWordAddr 3 (pOut + w32 (4 * (m + 1))) :=
    addr_off_stack 3 pOut (4 * (m + 1)) (by lia) (by lia) ho4 (by lia)
  let rE := evalMegaBlock c3DeUEpiOps cL imL []
  have hblkE := coreIoExec_of_megaBlock 3 2 0x650 c3DeUEpiOps cert_deUEpi cL imL []
    hpcL hntL hnpL hldL (by simp only [c3DeUEpiOps, mpC, mp0, mpB, mpS, h10L, i64w (0 : Int64) 0#32,
                BitVec.add_zero]; exact ⟨hoTopStk, trivial, trivial⟩)
  dsimp only at hblkE
  let topW := getSReg cL .x5
  let imEnd := imL.writeWord ((pOut + w32 (4 * (m + 1))).extractLsb' 2 10) topW
  have himEnd : rE.2.1 = imEnd := by
    simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, h10L, i64w (0 : Int64) 0#32,
        BitVec.add_zero, topW, imEnd]
  have hldEnd : MegaImemLoaded 3 imEnd := megaImemLoaded_writeWord_stack hldL hoTopStk
  have hagTop : imemAgreeOutside imL imEnd (pOut.toNat / 4 + (m + 1)) (pOut.toNat / 4 + (m + 2)) :=
    imemAgreeOutside_writeWord_addr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hpcE : rE.1.pc = 0x656#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have h1E : getSReg rE.1 .x1 = ra := by
    simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h1L, hfrD .x1 (by decide),
        hgetI .x1 (by decide), hra]
  have hret := coreIoExec_jalr 3 0x656 .x1 cert_deURet rE.1 imEnd hpcE hntE hnpE hldEnd
    (by rw [h1E]; exact hraEv)
  have hret' : CoreIoExec 3 [(0x656#32, .pure)] (fun c im => c = rE.1 ∧ im = imEnd)
      (fun c im => c = { rE.1 with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1E] using hret
  have hrdEnd : readWords imEnd pOut (m + 2) = osL ++ [topW] := by
    rw [show m + 2 = (m + 1) + 1 by lia, readWords_append imEnd pOut (m + 1) 1 (by lia)]
    have hlo : readWords imEnd pOut (m + 1) = osL :=
      (readWords_eq_of_agreeOutside hagTop (by lia) (by lia) (Or.inl (by lia))).trans hrdL
    have hhi : readWords imEnd (pOut + w32 (4 * (m + 1))) 1 = [topW] :=
      readWords_one_write imL (pOut + w32 (4 * (m + 1))) topW
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
    rw [hlo, hhi]
  refine ⟨_, { rE.1 with pc := ra }, imEnd, osL ++ [topW], ?_,
    ((((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexD).trans
      (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩))).trans hret',
    rfl, hntE, hnpE, hldEnd,
    imemAgreeOutside_trans (imemAgreeOutside_mono hagL (Nat.le_refl _) (by lia))
      (imemAgreeOutside_mono hagTop (by lia) (Nat.le_refl _)),
    by simp [hosL], hrdEnd, by simpa [topW] using hlinL,
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, ebA, getSReg_with_pc,
                getSReg_setSReg_same _ hw14, c3fg_getSReg_x0, BitVec.zero_add,
                topW]
       rw [List.getElem?_append_right (by lia), hosL, Nat.sub_self]; rfl,
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte]
       rw [show m + 1 - 1 = m by lia, List.getElem?_append_left (by lia)]
       rw [List.getLast?_eq_getElem?, hosL, show m + 1 - 1 = m by lia] at h15L
       exact h15L,
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h2L,
                hfrD .x2 (by decide), hgetI .x2 (by decide)],
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h8L],
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h9L],
    by rw [getSReg_with_pc]; simp only [rE, c3DeUEpiOps, evC, ev0, exB, exS, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, h27L,
                hfrD .x27 (by decide), hgetI .x27 (by decide)]⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3DeUInitOps (by decide), hcmD, hcmL,
    c3_commProj_evalMegaBlock_free c3DeUEpiOps (by decide),
    show commProj [(0x656#32, .pure)] = [] from rfl, List.nil_append]

/-! ## 2. `promote_signed_to_mod` (`0x668..0x6ae`) -/

theorem words32Int_signExt_eq (ws : L32) (hne : ws ≠ []) (n : Nat) :
    let top := ws.getLast hne
    let s : W32 := if top.toInt < 0 then 0xffffffff#32 else 0#32
    words32Int (ws ++ List.replicate n s) = words32Int ws := by
  induction n with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ', ← List.append_assoc]
    have hstep : ∀ (xs : L32) (hx : xs ≠ []) (s : W32),
        s = (if (xs.getLast hx).toInt < 0 then 0xffffffff#32 else 0#32) →
        words32Int (xs ++ [s]) = words32Int xs := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a tl ihl =>
        intro _ s hs
        cases tl with
        | nil =>
          simp only [List.getLast_singleton] at hs
          simp only [List.cons_append, List.nil_append, words32Int]
          have ha := bv32_toInt_eq a
          subst hs; by_cases h : a.toInt < 0
          · simp only [h, ↓reduceIte]
            have : (0xffffffff#32 : W32).toInt = -1 := by decide
            rw [this]; split at ha <;> lia
          · simp only [h, ↓reduceIte]
            have : (0#32 : W32).toInt = 0 := rfl
            rw [this]; split at ha <;> lia
        | cons b tl2 =>
          rw [List.cons_append, words32Int_cons_ne_nil a (by simp),
            words32Int_cons_ne_nil a (List.cons_ne_nil _ _),
            ihl (List.cons_ne_nil _ _) s (by simpa [List.getLast_cons] using hs)]
    have hlast : (ws ++ List.replicate k (if (ws.getLast hne).toInt <
      0 then 0xffffffff#32 else 0#32)).getLast
        (List.append_ne_nil_of_left_ne_nil hne _) =
        if k = 0 then ws.getLast hne
        else (if (ws.getLast hne).toInt < 0 then 0xffffffff#32 else 0#32) := by
      cases k with
      | zero => simp
      | succ k' => simp [List.getLast_append_of_ne_nil]
    have hsEq : (if (ws.getLast hne).toInt < 0 then (0xffffffff#32 : W32) else 0#32) =
        if ((ws ++ List.replicate k (if (ws.getLast hne).toInt <
          0 then 0xffffffff#32 else 0#32)).getLast
          (List.append_ne_nil_of_left_ne_nil hne _)).toInt < 0 then 0xffffffff#32 else 0#32 := by
      rw [hlast]; cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases h : (ws.getLast hne).toInt < 0 <;> simp [h] <;> decide
    rw [hstep _ (List.append_ne_nil_of_left_ne_nil hne _) _ hsEq, ih]

theorem words32Int_eq_words32Nat_sub (ws : L32) (hne : ws ≠ []) :
    words32Int ws = (words32Nat ws : Int) -
      if (ws.getLast hne).toInt < 0 then (2 : Int) ^ (32 * ws.length) else 0 := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast_singleton, words32Int, words32Nat, List.length_singleton,
        Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      have ha := bv32_toInt_eq a
      by_cases h : a.toInt < 0 <;> split at ha <;> simp [h] <;> lia
    | cons b tl2 =>
      rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _), words32Nat_cons,
        ih (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Int.natCast_add,
        Int.natCast_mul]
      have hp : (2 : Int) ^ (32 * tl2.length + 32 + 32) =
          (2 : Int) ^ 32 * (2 : Int) ^ (32 * tl2.length + 32) := by
        rw [Int.pow_add, Int.mul_comm]
      rw [hp]
      split
      · rw [Int.mul_sub]; lia
      · simp only [Int.sub_zero]; lia

private noncomputable def c3PromPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x668, .imm .slli .x13 .x11 2, 4), (0x66c, .bin .add .x14 .x10 .x13, 4)]
private noncomputable def c3PromLwTopOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x670, .lw .x15 .x14 (-4), 4)]
private noncomputable def c3PromMaskOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x674, .imm .srai .x15 .x15 31, 2), (0x676, .imm .addi .x5 .x0 8, 2),
   (0x678, .bin .sub .x5 .x5 .x11, 4)]
private noncomputable def c3PromExtBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x680, .sw .x15 .x14 0, 2), (0x682, .imm .addi .x14 .x14 4, 2)]
private noncomputable def c3PromAddInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x68c, .imm .addi .x5 .x0 0, 2), (0x68e, .imm .addi .x6 .x0 8, 2)]
private noncomputable def c3PromAddBody1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x690, .lw .x13 .x10 0, 2), (0x692, .lw .x14 .x12 0, 2),
   (0x694, .bin .add .x14 .x14 .x5, 2), (0x696, .bin .sltu .x15 .x14 .x5, 4),
   (0x69a, .bin .add .x13 .x13 .x14, 2)]
private noncomputable def c3PromAddBody2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x69c, .bin .sltu .x5 .x13 .x14, 4), (0x6a0, .sw .x13 .x10 0, 2),
   (0x6a2, .bin .add .x5 .x5 .x15, 2), (0x6a4, .imm .addi .x10 .x10 4, 2),
   (0x6a6, .imm .addi .x12 .x12 4, 2)]

private theorem cert_promPre : decodeMegaBlock 3 0x668 2 = some c3PromPreOps := by decide
private theorem cert_promLwTop : decodeMegaBlock 3 0x670 1 = some c3PromLwTopOps := by decide
private theorem cert_promMask : decodeMegaBlock 3 0x674 3 = some c3PromMaskOps := by decide
private theorem cert_promBrSkipExt : checkBranchAt 3 0x67c 0 .x5 .x0 14 4 = true := by decide
private theorem cert_promExtBody : decodeMegaBlock 3 0x680 2 = some c3PromExtBodyOps := by decide
private theorem cert_promExtDec : decodeMegaBlock 3 0x684 1 = some [(0x684, .imm .addi .x5 .x5 (-1),
    2)] := by decide
private theorem cert_promBrExt : checkBranchAt 3 0x686 1 .x5 .x0 (-6) 4 = true := by decide
private theorem cert_promBrPos : checkBranchAt 3 0x68a 0 .x15 .x0 36 2 = true := by decide
private theorem cert_promAddInit : decodeMegaBlock 3 0x68c 2 = some c3PromAddInitOps := by decide
private theorem cert_promAddBody1 : decodeMegaBlock 3 0x690 5 = some c3PromAddBody1Ops := by decide
private theorem cert_promAddBody2 : decodeMegaBlock 3 0x69c 5 = some c3PromAddBody2Ops := by decide
private theorem cert_promAddDec : decodeMegaBlock 3 0x6a8 1 = some [(0x6a8, .imm .addi .x6 .x6 (-1),
    2)] := by decide
private theorem cert_promBrAdd : checkBranchAt 3 0x6aa 1 .x6 .x0 (-26) 4 = true := by decide
private theorem cert_promRet : checkJalrAt 3 0x6ae .x1 = true := by decide

private theorem c3_prom_ext_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (ptr fill : W32),
      c0.pc = 0x680#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 → getSReg c0 .x14 = ptr → getSReg c0 .x15 = fill →
      getSReg c0 .x5 = w32 n →
      megaImageBytes 3 ≤ ptr.toNat → ptr.toNat % 4 = 0 →
      ptr.toNat + 4 * n ≤ 0x1000 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x68a#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + n) ∧
        readWords im1 ptr n = List.replicate n fill ∧
        getSReg c1 .x15 = fill ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x14 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  induction n with
  | zero => lia
  | succ m ih =>
    intro c0 im0 ptr fill hpc hnt hnp hld h14 h15 h5 hpLo hp4 hpHi
    have hpStk : isMegaStackWordAddr 3 ptr := ⟨hpLo, by lia, hp4⟩
    let rB := evalMegaBlock c3PromExtBodyOps c0 im0 []
    have hblkB := coreIoExec_of_megaBlock 3 2 0x680 c3PromExtBodyOps cert_promExtBody c0 im0 []
      hpc hnt hnp hld (by simp only [c3PromExtBodyOps, mpC, mp0, mpI, mpS, h14,
                i64w (0 : Int64) 0#32, BitVec.add_zero]; exact ⟨hpStk, trivial, trivial⟩)
    dsimp only at hblkB
    let im1 := im0.writeWord (ptr.extractLsb' 2 10) fill
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3PromExtBodyOps, evC, ev0, exI, exS, h14, h15,
          i64w (0 : Int64) 0#32, BitVec.add_zero, im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hpStk
    have hag1 : imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x684#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h5D, hfrD⟩ :=
      c3fg_dec_step 0x684 .x5 2 cert_promExtDec hw5 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x686#32 := by rw [hpcD]; decide
    have hgetB : ∀ reg, reg ≠ .x14 → getSReg rB.1 reg = getSReg c0 reg := fun reg hne => by
      simp only [rB, c3PromExtBodyOps, evC, ev0, exI, exS, getSReg_with_pc,
          getSReg_setSReg_ne _ hne.symm]
    have h14B : getSReg rB.1 .x14 = ptr + 4#32 := by
      simp only [rB, c3PromExtBodyOps, evC, ev0, exI, exS, eiA, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, h14, i64w (4 : Int64) 4#32]
    have h5D' : getSReg cD .x5 = w32 m := by rw [h5D, hgetB .x5 (by decide), h5, c3fg_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x686 1 .x5 .x0 (-6) 4 0x680#32 0x68a#32 cert_promBrExt
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    cases m with
    | zero =>
      have hcF : branchCond 1 (getSReg cD .x5) (getSReg cD .x0) = false := by
        rw [h5D', c3fg_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x686#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x68a#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { cD with pc := 0x68a#32 }, im1, ?_,
        ((hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)).trans hexD).trans hbr',
        rfl, hntD, hnpD, hld1, hag1,
        by rw [List.replicate_one]; exact readWords_one_write im0 ptr fill (by lia),
        by rw [getSReg_with_pc, hfrD .x15 (by decide), hgetB .x15 (by decide), h15],
        fun reg hr5 hr14 => by rw [getSReg_with_pc, hfrD reg hr5, hgetB reg hr14]⟩
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3PromExtBodyOps (by decide), hcmD,
        show commProj [(0x686#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x5) (getSReg cD .x0) = true := by
        rw [h5D', c3fg_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x686#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x680#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      obtain ⟨trR, c1, imEnd, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hrdR, h15_1, hfr1⟩ :=
        ih (by lia) (by lia) { cD with pc := 0x680#32 } im1 (ptr + 4#32) fill rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x14 (by decide), h14B])
          (by rw [getSReg_with_pc, hfrD .x15 (by decide), hgetB .x15 (by decide), h15])
          (by rw [getSReg_with_pc]; exact h5D') (by lia) (by lia) (by lia)
      refine ⟨_, c1, imEnd, ?_,
        (((hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)).trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagR (by lia) (by lia)),
        by rw [readWords_cons imEnd ptr (m' + 1) (by lia), hrdR]
           have h0 : imEnd.readWord (ptr.extractLsb' 2 10) = fill := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0]; rfl,
        h15_1, fun reg hr5 hr14 => by
          rw [hfr1 reg hr5 hr14, getSReg_with_pc, hfrD reg hr5, hgetB reg hr14]⟩
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3PromExtBodyOps (by decide), hcmD,
        show commProj [(0x686#32, .pure)] = [] from rfl, hcmR, List.nil_append]

private theorem c3_prom_add_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pA pM carry : W32) (as ms : L32),
      as.length = n → ms.length = n → (carry = 0#32 ∨ carry = 1#32) →
      c0.pc = 0x690#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pA → getSReg c0 .x12 = pM →
      getSReg c0 .x5 = carry → getSReg c0 .x6 = w32 n →
      megaImageBytes 3 ≤ pA.toNat → pA.toNat % 4 = 0 → pA.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pA n = as →
      pM.toNat % 4 = 0 → pM.toNat + 4 * n ≤ 0x1000 → readWords im0 pM n = ms →
      (pA.toNat + 4 * n ≤ pM.toNat ∨ pM.toNat + 4 * n ≤ pA.toNat) →
      ∃ tr c1 im1 os,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pA n = os ∧
        (getSReg c1 .x5 = 0#32 ∨ getSReg c1 .x5 = 1#32) ∧
        words32Nat os + (getSReg c1 .x5).toNat * 2 ^ (32 * n) =
          words32Nat as + words32Nat ms + carry.toNat ∧
        getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
        getSReg c1 .x8 = getSReg c0 .x8 ∧ getSReg c1 .x9 = getSReg c0 .x9 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction n with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pA pM carry as ms hasL hmsL hc01 hpc hnt hnp hld h10 h12 h5 h6
      haLo ha4 haHi haRd hm4 hmHi hmRd hdisj
    rcases as with _ | ⟨a0, asTl⟩; · simp at hasL
    rcases ms with _ | ⟨m0, msTl⟩; · simp at hmsL
    have hasTlL : asTl.length = m := by simpa using hasL
    have hmsTlL : msTl.length = m := by simpa using hmsL
    have ha0V : im0.readWord (pA.extractLsb' 2 10) = a0 := by
      have h := congrArg List.head? haRd; rw [readWords_cons im0 pA m haHi] at h; simpa using h
    have hm0V : im0.readWord (pM.extractLsb' 2 10) = m0 := by
      have h := congrArg List.head? hmRd; rw [readWords_cons im0 pM m hmHi] at h; simpa using h
    have haTlRd : readWords im0 (pA + 4#32) m = asTl := by
      have h := congrArg List.tail haRd; rw [readWords_cons im0 pA m haHi] at h; simpa using h
    have hmTlRd : readWords im0 (pM + 4#32) m = msTl := by
      have h := congrArg List.tail hmRd; rw [readWords_cons im0 pM m hmHi] at h; simpa using h
    have haStk : isMegaStackWordAddr 3 pA := ⟨haLo, by lia, ha4⟩
    have hmLoc : isLocalWordAddr pM := ⟨by lia, hm4⟩
    let s1 := m0 + carry
    let c1w : W32 := if s1.ult carry then 1#32 else 0#32
    let outW := a0 + s1
    let c2w : W32 := if outW.ult s1 then 1#32 else 0#32
    let cOut := c2w + c1w
    let im1 := im0.writeWord (pA.extractLsb' 2 10) outW
    let rB1 := evalMegaBlock c3PromAddBody1Ops c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 5 0x690 c3PromAddBody1Ops cert_promAddBody1 c0 im0 []
      hpc hnt hnp hld (by
        simp only [c3PromAddBody1Ops, mpC, mp0, mpB, mpL, exB, exL,
            getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10,
            h12, i64w (0 : Int64) 0#32, BitVec.add_zero]
        exact ⟨⟨by lia, ha4⟩, hmLoc, trivial, trivial, trivial, trivial⟩)
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x69c#32 := hcB1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := hcB1 ▸ (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none := hcB1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x1 = getSReg c0 .x1 ∧ getSReg cB1 .x2 = getSReg c0 .x2 ∧
        getSReg cB1 .x8 = getSReg c0 .x8 ∧ getSReg cB1 .x9 = getSReg c0 .x9 ∧
        getSReg cB1 .x6 = w32 (m + 1) ∧ getSReg cB1 .x10 = pA ∧ getSReg cB1 .x12 = pM ∧
        getSReg cB1 .x13 = outW ∧ getSReg cB1 .x14 = s1 ∧ getSReg cB1 .x15 = c1w := by
      rw [← hcB1]
      simp only [rB1, c3PromAddBody1Ops, evC, ev0, exB, exL, ebA, ebU,
          getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h6, h10, h12,
          i64w (0 : Int64) 0#32, BitVec.add_zero, ha0V, hm0V, s1, c1w, outW, and_self]
    let rB := evalMegaBlock c3PromAddBody2Ops cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x69c c3PromAddBody2Ops cert_promAddBody2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by
        simp only [c3PromAddBody2Ops, mpC, mp0, mpB, mpI, mpS, exB,
            exI, exS, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
            reduceCtorEq, ↓reduceIte, hregB1.2.2.2.2.2.1, i64w (0 : Int64) 0#32,
            BitVec.add_zero]
        exact ⟨trivial, haStk, trivial, trivial, trivial, trivial⟩)
    dsimp only at hblkB2
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3PromAddBody2Ops, evC, ev0, exB, exI, exS, ebA,
          ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw5, reduceCtorEq,
          ↓reduceIte, hregB1.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32,
          BitVec.add_zero, im1]
    have hblkB : CoreIoExec 3 (rB1.2.2.2 ++ rB.2.2.2) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = rB.1 ∧ im = im1) :=
      (hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))
    have hcmB : commProj (rB1.2.2.2 ++ rB.2.2.2) = [] := by
      rw [commProj_append, c3_commProj_evalMegaBlock_free c3PromAddBody1Ops (by decide),
        c3_commProj_evalMegaBlock_free c3PromAddBody2Ops (by decide)]; rfl
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld haStk
    have hag1 : imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x6a8#32 := by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB1
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB : getSReg rB.1 .x1 = getSReg c0 .x1 ∧ getSReg rB.1 .x2 = getSReg c0 .x2 ∧
        getSReg rB.1 .x8 = getSReg c0 .x8 ∧ getSReg rB.1 .x9 = getSReg c0 .x9 ∧
        getSReg rB.1 .x5 = cOut ∧ getSReg rB.1 .x6 = w32 (m + 1) ∧
        getSReg rB.1 .x10 = pA + 4#32 ∧ getSReg rB.1 .x12 = pM + 4#32 := by
      simp only [rB, c3PromAddBody2Ops, evC, ev0, exB, exI, exS, ebA,
          ebU, eiA, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, reduceCtorEq,
          ↓reduceIte, hregB1.1, hregB1.2.1, hregB1.2.2.1, hregB1.2.2.2.1,
          hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2,
          i64w (4 : Int64) 4#32, c2w, cOut, and_self]
    have hcar : (cOut = 0#32 ∨ cOut = 1#32) ∧
        outW.toNat + cOut.toNat * 2 ^ 32 = a0.toNat + m0.toNat + carry.toNat := by
      have ha1 := bv32_add_carry m0 carry
      have ha2 := bv32_add_carry a0 (m0 + carry)
      have hc1n : c1w.toNat = if s1.ult carry then 1 else 0 := by dsimp only [c1w]; split <;> rfl
      have hc2n : c2w.toNat = if outW.ult s1 then 1 else 0 := by dsimp only [c2w]; split <;> rfl
      have hc1v : c1w = 0#32 ∨ c1w = 1#32 := by dsimp only [c1w]; split <;> simp
      have hc2v : c2w = 0#32 ∨ c2w = 1#32 := by dsimp only [c2w]; split <;> simp
      have h1' : s1.toNat + c1w.toNat * 2 ^ 32 = m0.toNat + carry.toNat := by rw [hc1n]; exact ha1
      have h2' : outW.toNat + c2w.toNat * 2 ^ 32 = a0.toNat + s1.toNat := by rw [hc2n]; exact ha2
      have hne11 : ¬ (c1w = 1#32 ∧ c2w = 1#32) := by
        rintro ⟨h1, h2⟩
        have hcar1 : carry.toNat ≤ 1 := by rcases hc01 with rfl | rfl <;> decide
        have := m0.isLt; have := a0.isLt
        rw [h1] at h1'; rw [h2] at h2'
        simp only [show (1#32 : W32).toNat = 1 from rfl] at h1' h2'
        lia
      have hco01 : cOut = 0#32 ∨ cOut = 1#32 := by
        rcases hc1v with h1 | h1 <;> rcases hc2v with h2 | h2
        · left; simp [cOut, h1, h2]
        · right; simp [cOut, h1, h2]
        · right; simp [cOut, h1, h2]
        · exact absurd ⟨h1, h2⟩ hne11
      have hcoN : cOut.toNat = c2w.toNat + c1w.toNat := by
        rcases hc1v with h1 | h1 <;> rcases hc2v with h2 | h2
        · simp [cOut, h1, h2]
        · simp [cOut, h1, h2]
        · simp [cOut, h1, h2]
        · exact absurd ⟨h1, h2⟩ hne11
      exact ⟨hco01, nat_add_carry_combine h1' h2' hcoN⟩
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3fg_dec_step 0x6a8 .x6 2 cert_promAddDec hw6 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x6aa#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = w32 m := by rw [h6D, hregB.2.2.2.2.2.1, c3fg_dec_nat]
    have hbr := coreIoExec_branch_tgt 3 0x6aa 1 .x6 .x0 (-26) 4 0x690#32 0x6ae#32 cert_promBrAdd
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    cases m with
    | zero =>
      rcases asTl with _ | _
      · rcases msTl with _ | _
        · have hcF : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = false := by
            rw [h6D', c3fg_getSReg_x0]; rfl
          have hbr' : CoreIoExec 3 [(0x6aa#32, .pure)] (fun c im => c = cD ∧ im = im1)
              (fun c im => c = { cD with pc := 0x6ae#32 } ∧ im = im1 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
          refine ⟨_, { cD with pc := 0x6ae#32 }, im1, [outW], ?_,
            ((hblkB.trans hexD).trans hbr'),
            rfl, hntD, hnpD, hld1, hag1, rfl,
            readWords_one_write im0 pA outW (by lia),
            by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.2.2.1]; exact hcar.1,
            by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.2.2.1]
               simpa [words32Nat] using hcar.2,
            by rw [getSReg_with_pc, hfrD .x1 (by decide), hregB.1],
            by rw [getSReg_with_pc, hfrD .x2 (by decide), hregB.2.1],
            by rw [getSReg_with_pc, hfrD .x8 (by decide), hregB.2.2.1],
            by rw [getSReg_with_pc, hfrD .x9 (by decide), hregB.2.2.2.1]⟩
          simp only [commProj_append, hcmB, hcmD,
            show commProj [(0x6aa#32, .pure)] = [] from rfl, List.nil_append]
        · simp at hmsTlL
      · simp at hasTlL
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = true := by
        rw [h6D', c3fg_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x6aa#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x690#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have ha4N : (pA + 4#32).toNat = pA.toNat + 4 :=
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hm4N : (pM + 4#32).toNat = pM.toNat + 4 :=
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have haTl1 : readWords im1 (pA + 4#32) (m' + 1) = asTl :=
        (readWords_eq_of_agreeOutside hag1 (by lia) (by lia) (Or.inr (by lia))).trans haTlRd
      have hmTl1 : readWords im1 (pM + 4#32) (m' + 1) = msTl :=
        (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hdisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans
            hmTlRd
      obtain ⟨trR, c1, imEnd, osTl, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL, hrdTl,
        h5_1, hsumR, h1_1, h2_1, h8_1, h9_1⟩ :=
        ih (by lia) (by lia) { cD with pc := 0x690#32 } im1 (pA + 4#32) (pM + 4#32) cOut
          asTl msTl hasTlL hmsTlL hcar.1 rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x10 (by decide), hregB.2.2.2.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.2.2.2.2])
          (by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.2.2.1])
          (by rw [getSReg_with_pc]; exact h6D')
          (by lia) (by lia) (by lia) haTl1 (by lia) (by lia) hmTl1
          (by rcases hdisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
      refine ⟨_, c1, imEnd, outW :: osTl, ?_,
        (((hblkB.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR),
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagR (by lia) (by lia)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pA (m' + 1) (by lia), hrdTl]
           have h0 : imEnd.readWord (pA.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        h5_1, ?_,
        h1_1.trans (by rw [getSReg_with_pc, hfrD .x1 (by decide), hregB.1]),
        h2_1.trans (by rw [getSReg_with_pc, hfrD .x2 (by decide), hregB.2.1]),
        h8_1.trans (by rw [getSReg_with_pc, hfrD .x8 (by decide), hregB.2.2.1]),
        h9_1.trans (by rw [getSReg_with_pc, hfrD .x9 (by decide), hregB.2.2.2.1])⟩
      · simp only [commProj_append, hcmB, hcmD,
          show commProj [(0x6aa#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by lia, Nat.pow_add]
        exact nat_add_limb_step hcar.2 hsumR

private theorem c3_prom_neg_target_lt {w : Int} {m : Nat}
    (hR : -(m : Int) ≤ w ∧ w < (m : Int)) (hNeg : w < 0) :
    (w + (m : Int)).toNat < m := by omega

private theorem c3_prom_pos_target_lt {w : Int} {m : Nat}
    (hR : -(m : Int) ≤ w ∧ w < (m : Int)) (hPos : ¬ w < 0) :
    w.toNat < m := by omega

private theorem c3_prom_ofNat_eq_toNat {a : Nat} {z : Int} (h : (a : Int) = z) :
    a = z.toNat := by omega

theorem c3_promote_signed_to_mod_exec (c0 : CSt) (im0 : Imem) (pBuf pM ra : W32)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (ws ms : L32)
    (hwsL : ws.length = k) (hmsL : ms.length = 8)
    (hRange : -(words32Nat ms : Int) ≤ words32Int ws ∧ words32Int ws < (words32Nat ms : Int))
    (_hmLt : words32Nat ms < 2 ^ 256)
    (hpc : c0.pc = 0x668#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = pBuf) (h11 : getSReg c0 .x11 = w32 k) (h12 : getSReg c0 .x12 = pM)
    (hbLo : megaImageBytes 3 ≤ pBuf.toNat) (hb4 : pBuf.toNat % 4 = 0) (hbHi : pBuf.toNat + 32 ≤
      0x1000)
    (hbRd : readWords im0 pBuf k = ws)
    (hm4 : pM.toNat % 4 = 0) (hmHi : pM.toNat + 32 ≤ 0x1000) (hmRd : readWords im0 pM 8 = ms)
    (hdisj : pBuf.toNat + 32 ≤ pM.toNat ∨ pM.toNat + 32 ≤ pBuf.toNat) :
    let target : Nat := if words32Int ws < 0 then (words32Int ws + words32Nat ms).toNat
                        else (words32Int ws).toNat
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pBuf.toNat / 4) (pBuf.toNat / 4 + 8) ∧
      readWords im1 pBuf 8 = natToWords32 8 target ∧
      target < words32Nat ms ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x8 = getSReg c0 .x8 ∧
      getSReg c1 .x9 = getSReg c0 .x9 := by
  clear _hmLt
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hwsNe : ws ≠ [] := fun h => by simp [h] at hwsL; lia
  let topW := ws.getLast hwsNe
  let signMask : W32 := if topW.toInt < 0 then 0xffffffff#32 else 0#32
  have h4k : w32 k <<< (2 : Int64).toBitVec.toNat = w32 (4 * k) := by
    have h2 : (2 : Int64).toBitVec.toNat = 2 := rfl
    rw [h2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have hpEnd : (pBuf + w32 (4 * k)).toNat = pBuf.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hpTopEq : (pBuf + w32 (4 * k)) + (-4 : Int64).toBitVec.setWidth 32 =
    pBuf + w32 (4 * (k - 1)) := by
    rw [BitVec.add_assoc]
    refine congrArg (pBuf + ·) ?_
    have h4 : (w32 (4 * k) : W32) = w32 (4 * (k - 1)) + 4#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [h4, BitVec.add_assoc,
      show (4#32 : W32) + (-4 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
      BitVec.add_zero]
  have htopRd : im0.readWord ((pBuf + w32 (4 * (k - 1))).extractLsb' 2 10) = topW := by
    have h := readWords_getElem im0 pBuf k (k - 1) (by lia) (by lia)
    have hopt : (readWords im0 pBuf k)[k - 1]? = ws[ws.length - 1]? := by rw [hbRd, hwsL]
    rw [List.getElem?_eq_getElem (by rw [readWords_length]; lia),
      List.getElem?_eq_getElem (by lia)] at hopt
    exact h.symm.trans ((Option.some.inj hopt).trans (List.getLast_eq_getElem hwsNe).symm)
  -- 1. slli a3, a1, 2; add a4, a0, a3
  let rP := evalMegaBlock c3PromPreOps c0 im0 []
  have hblkP := coreIoExec_of_megaBlock 3 2 0x668 c3PromPreOps cert_promPre c0 im0 []
    hpc hnt hnp hld (by simp [c3PromPreOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0x670#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h14P : getSReg rP.1 .x14 = pBuf + w32 (4 * k) := by
    simp only [rP, c3PromPreOps, evC, ev0, exB, exI, eiSl, ebA,
        getSReg_with_pc, getSReg_setSReg_same _ hw14, getSReg_setSReg_same _ hw13,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10, h11, h4k]
  have hgetP : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → getSReg rP.1 reg = getSReg c0 reg :=
    fun reg h13n h14n => by
    simp only [rP, c3PromPreOps, evC, ev0, exB, exI, getSReg_with_pc,
        getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h13n.symm]
  -- 2. Isolated lw a5, -4(a4) at 0x670
  have htopLoc : isLocalWordAddr (pBuf + w32 (4 * (k - 1))) :=
    addr_off_local pBuf (4 * (k - 1)) (by lia) hb4 (by lia)
  let rL := evalMegaBlock c3PromLwTopOps rP.1 im0 []
  have hblkL := coreIoExec_of_megaBlock 3 1 0x670 c3PromLwTopOps cert_promLwTop rP.1 im0 []
    hpcP hntP hnpP hld (by change isLocalWordAddr (getSReg rP.1 .x14 +
      (-4 : Int64).toBitVec.setWidth 32) ∧ True
                           rw [h14P, hpTopEq]; exact ⟨htopLoc, trivial⟩)
  have htrL : commProj rL.2.2.2 = [] :=
    c3_commProj_evalMegaBlock_free c3PromLwTopOps (by decide) _ _
  have hpcL : rL.1.pc = 0x674#32 := by rw [evalMegaBlock_pc, hpcP]; decide
  have h15L : getSReg rL.1 .x15 = topW := by
    change getSReg { setSReg rP.1 .x15 (im0.readWord ((getSReg rP.1 .x14 +
      (-4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)) with pc := rP.1.pc + 4#32 } .x15 = topW
    rw [getSReg_with_pc, getSReg_setSReg_same _ hw15, h14P, hpTopEq, htopRd]
  have hgetL : ∀ reg, reg ≠ .x15 → getSReg rL.1 reg = getSReg rP.1 reg := fun reg hne => by
    change getSReg { setSReg rP.1 .x15 _ with pc := _ } reg = getSReg rP.1 reg
    rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]
  obtain ⟨cL, hcL⟩ : ∃ c, rL.1 = c := ⟨_, rfl⟩
  have hblkL' : CoreIoExec 3 rL.2.2.2 (fun c im => c = rP.1 ∧ im = im0)
      (fun c im => c = cL ∧ im = im0) :=
    hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcL ▸ h.1, h.2.1⟩)
  rw [hcL] at hpcL h15L hgetL
  have hntL : cL.trapped = false := hcL ▸ (evalMegaBlock_trapped ..).trans hntP
  have hnpL : cL.pendingWb = none := hcL ▸ (evalMegaBlock_pendingWb ..).trans hnpP
  -- 3. srai a5, a5, 31; li t0, 8; sub t0, t0, a1
  let rM := evalMegaBlock c3PromMaskOps cL im0 []
  have hblkM := coreIoExec_of_megaBlock 3 3 0x674 c3PromMaskOps cert_promMask cL im0 []
    hpcL hntL hnpL hld (by simp [c3PromMaskOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkM
  have hpcM : rM.1.pc = 0x67c#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntM : rM.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpM : rM.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have hsrEq : topW.sshiftRight 31 = signMask := by
    have h := bv32_sshiftRight_31 topW
    apply BitVec.eq_of_toInt_eq; rw [h]; dsimp only [signMask]
    by_cases hneg : topW.toInt < 0 <;> simp [hneg] <;> decide
  have h8subk : (8#32 : W32) - w32 k = w32 (8 - k) := by
    apply BitVec.eq_of_toNat_eq
    have hle : w32 k ≤ 8#32 := by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; lia
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have h15M : getSReg rM.1 .x15 = signMask := by
    simp only [rM, c3PromMaskOps, evC, ev0, exB, exI, eiA, eiSa,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_same _ hw15,
        reduceCtorEq, ↓reduceIte, h15L, show (31 : Int64).toBitVec.toNat = 31 from rfl,
        hsrEq]
  have h5M : getSReg rM.1 .x5 = w32 (8 - k) := by
    simp only [rM, c3PromMaskOps, evC, ev0, exB, exI, eiA, eiSa, ebS,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, c3fg_getSReg_x0, BitVec.zero_add, i64w (8 : Int64) 8#32,
        hgetL .x11 (by decide), hgetP .x11 (by decide) (by decide), h11, h8subk]
  have hgetM : ∀ reg, reg ≠ .x5 → reg ≠ .x15 → getSReg rM.1 reg = getSReg cL reg :=
    fun reg h5n h15n => by
    simp only [rM, c3PromMaskOps, evC, ev0, exB, exI, getSReg_with_pc,
        getSReg_setSReg_ne _ h5n.symm, getSReg_setSReg_ne _ h15n.symm]
  -- 4. Optional sign-extend loop -> 0x68a with readWords imE pBuf 8 = ws ++ replicate (8-k)
  -- signMask
  have hbrExt := coreIoExec_branch_tgt 3 0x67c 0 .x5 .x0 14 4 0x68a#32 0x680#32 cert_promBrSkipExt
    (by decide) (by decide) (by decide) rM.1 im0 hpcM hntM hnpM hld
  obtain ⟨trE, cE, imE, hcmE, hexE, hpcE, hntE, hnpE, hldE, hagE, hrdE, h15E, hfrE⟩ :
      ∃ trE cE imE,
        commProj trE = [] ∧
        CoreIoExec 3 trE (fun c im => c = rM.1 ∧ im = im0) (fun c im => c = cE ∧ im = imE) ∧
        cE.pc = 0x68a#32 ∧ cE.trapped = false ∧ cE.pendingWb = none ∧ MegaImemLoaded 3 imE ∧
        imemAgreeOutside im0 imE (pBuf.toNat / 4) (pBuf.toNat / 4 + 8) ∧
        readWords imE pBuf 8 = ws ++ List.replicate (8 - k) signMask ∧
        getSReg cE .x15 = signMask ∧
        (getSReg cE .x1 = ra ∧ getSReg cE .x2 = getSReg c0 .x2 ∧ getSReg cE .x8 = getSReg c0 .x8 ∧
         getSReg cE .x9 = getSReg c0 .x9 ∧ getSReg cE .x10 = pBuf ∧ getSReg cE .x12 = pM) := by
    by_cases hkEq8 : k = 8
    · subst hkEq8
      have hcT : branchCond 0 (getSReg rM.1 .x5) (getSReg rM.1 .x0) = true := by
        rw [h5M, c3fg_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x67c#32, .pure)] (fun c im => c = rM.1 ∧ im = im0)
          (fun c im => c = { rM.1 with pc := 0x68a#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrExt
      refine ⟨_, { rM.1 with pc := 0x68a#32 }, im0, rfl,
        hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩), rfl, hntM, hnpM, hld,
        fun _ _ => rfl, by simpa using hbRd, by rw [getSReg_with_pc]; exact h15M,
        ⟨by rw [getSReg_with_pc, hgetM .x1 (by decide) (by decide), hgetL .x1 (by decide),
          hgetP .x1 (by decide) (by decide), hra],
         by rw [getSReg_with_pc, hgetM .x2 (by decide) (by decide), hgetL .x2 (by decide),
           hgetP .x2 (by decide) (by decide)],
         by rw [getSReg_with_pc, hgetM .x8 (by decide) (by decide), hgetL .x8 (by decide),
           hgetP .x8 (by decide) (by decide)],
         by rw [getSReg_with_pc, hgetM .x9 (by decide) (by decide), hgetL .x9 (by decide),
           hgetP .x9 (by decide) (by decide)],
         by rw [getSReg_with_pc, hgetM .x10 (by decide) (by decide), hgetL .x10 (by decide),
           hgetP .x10 (by decide) (by decide), h10],
         by rw [getSReg_with_pc, hgetM .x12 (by decide) (by decide), hgetL .x12 (by decide),
           hgetP .x12 (by decide) (by decide), h12]⟩⟩
    · have hcF : branchCond 0 (getSReg rM.1 .x5) (getSReg rM.1 .x0) = false := by
        rw [h5M, c3fg_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x67c#32, .pure)] (fun c im => c = rM.1 ∧ im = im0)
          (fun c im => c = { rM.1 with pc := 0x680#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrExt
      obtain ⟨trL, cE, imE, hcmL, hexL, hpcE, hntE, hnpE, hldE, hagL, hrdL, h15E, hfrL⟩ :=
        c3_prom_ext_loop_exec (8 - k) (by lia) (by lia) { rM.1 with pc := 0x680#32 } im0
          (pBuf + w32 (4 * k)) signMask rfl hntM hnpM hld
          (by rw [getSReg_with_pc, hgetM .x14 (by decide) (by decide), hgetL .x14 (by decide),
            h14P])
          (by rw [getSReg_with_pc]; exact h15M) (by rw [getSReg_with_pc]; exact h5M)
          (by lia) (by lia) (by lia)
      refine ⟨_, cE, imE, by rw [commProj_append, hcmL]; rfl,
        (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        hpcE, hntE, hnpE, hldE, imemAgreeOutside_mono hagL (by lia) (by lia),
        by have h8 := readWords_append imE pBuf k (8 - k) (by lia)
           rw [show k + (8 - k) = 8 by lia] at h8
           rw [h8, (readWords_eq_of_agreeOutside hagL (by lia) (by lia) (Or.inl (by
             lia))).trans hbRd, hrdL],
        h15E,
        ⟨by rw [hfrL .x1 (by decide) (by decide), getSReg_with_pc,
          hgetM .x1 (by decide) (by decide), hgetL .x1 (by decide),
            hgetP .x1 (by decide) (by decide), hra],
         by rw [hfrL .x2 (by decide) (by decide), getSReg_with_pc,
           hgetM .x2 (by decide) (by decide), hgetL .x2 (by decide),
             hgetP .x2 (by decide) (by decide)],
         by rw [hfrL .x8 (by decide) (by decide), getSReg_with_pc,
           hgetM .x8 (by decide) (by decide), hgetL .x8 (by decide),
             hgetP .x8 (by decide) (by decide)],
         by rw [hfrL .x9 (by decide) (by decide), getSReg_with_pc,
           hgetM .x9 (by decide) (by decide), hgetL .x9 (by decide),
             hgetP .x9 (by decide) (by decide)],
         by rw [hfrL .x10 (by decide) (by decide), getSReg_with_pc,
           hgetM .x10 (by decide) (by decide), hgetL .x10 (by decide),
             hgetP .x10 (by decide) (by decide), h10],
         by rw [hfrL .x12 (by decide) (by decide), getSReg_with_pc,
           hgetM .x12 (by decide) (by decide), hgetL .x12 (by decide),
             hgetP .x12 (by decide) (by decide), h12]⟩⟩
  -- 5. Branch on signMask: if 0 -> ret; else add M (8 words) -> ret!
  let ws8 := ws ++ List.replicate (8 - k) signMask
  have hws8L : ws8.length = 8 := by simp [ws8, hwsL]; lia
  have hws8Int : words32Int ws8 = words32Int ws := words32Int_signExt_eq ws hwsNe (8 - k)
  have hws8Top : (ws8.getLast (by intro h; simp [h] at hws8L)).toInt < 0 ↔ topW.toInt < 0 := by
    have hgen : ∀ n, ((ws ++ List.replicate n signMask).getLast
        (List.append_ne_nil_of_left_ne_nil hwsNe _)).toInt < 0 ↔ topW.toInt < 0 := by
      intro n
      cases n with
      | zero => simp [topW]
      | succ m' =>
        rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_replicate]
        dsimp only [signMask]; by_cases h : topW.toInt < 0 <;> simp [h] <;> decide
    exact hgen (8 - k)
  have hwsNegIff : words32Int ws < 0 ↔ topW.toInt < 0 := by
    have h1 := words32Int_eq_words32Nat_sub ws hwsNe
    have h2 : words32Nat ws < 2 ^ (32 * ws.length) := words32Nat_lt_pow ws
    have h2' : (words32Nat ws : Int) < (2 : Int) ^ (32 * ws.length) := by exact_mod_cast h2
    by_cases h : topW.toInt < 0
    · rw [ite_eq_left h] at h1; constructor <;> intro _ <;> lia
    · rw [ite_eq_right h] at h1; constructor <;> intro h' <;> lia
  have hws8Eq := words32Int_eq_words32Nat_sub ws8 (by intro h; simp [h] at hws8L)
  rw [hws8Int, show 32 * ws8.length = 256 by lia] at hws8Eq
  have hPreAll :=
    (((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hblkL').trans
      (hblkM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE
  have hbrP := coreIoExec_branch_tgt 3 0x68a 0 .x15 .x0 36 2 0x6ae#32 0x68c#32 cert_promBrPos
    (by decide) (by decide) (by decide) cE imE hpcE hntE hnpE hldE
  by_cases hNeg : words32Int ws < 0
  · have hTopNeg : topW.toInt < 0 := hwsNegIff.mp hNeg
    have hSign1 : signMask = 0xffffffff#32 := by dsimp only [signMask]; rw [ite_eq_left hTopNeg]
    have hcF : branchCond 0 (getSReg cE .x15) (getSReg cE .x0) = false := by
      rw [h15E, hSign1, c3fg_getSReg_x0]; rfl
    have hbrP' : CoreIoExec 3 [(0x68a#32, .pure)] (fun c im => c = cE ∧ im = imE)
        (fun c im => c = { cE with pc := 0x68c#32 } ∧ im = imE ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrP
    let rAI := evalMegaBlock c3PromAddInitOps { cE with pc := 0x68c#32 } imE []
    have hblkAI := coreIoExec_of_megaBlock 3 2 0x68c c3PromAddInitOps cert_promAddInit
      { cE with pc := 0x68c#32 } imE [] rfl hntE hnpE hldE
      (by simp [c3PromAddInitOps, mpC, mp0, mpI])
    dsimp only at hblkAI
    have hpcAI : rAI.1.pc = 0x690#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntAI : rAI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntE
    have hnpAI : rAI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpE
    have hmRdE : readWords imE pM 8 = ms :=
      (readWords_eq_of_agreeOutside hagE (by lia) (by lia)
        (by rcases hdisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans hmRd
    obtain ⟨trA, cA, imA, osA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hagA, hosAL, hrdA,
      h5A, hsumA, h1A, h2A, h8A, h9A⟩ :=
      c3_prom_add_loop_exec 8 (by decide) (by decide) rAI.1 imE pBuf pM 0#32 ws8 ms hws8L hmsL
        (Or.inl rfl) hpcAI hntAI hnpAI hldE
        (by simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.2.2.2.2.1])
        (by simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.2.2.2.2.2])
        (by simp only [rAI, c3PromAddInitOps, evC, ev0, exI, eiA, getSReg_with_pc,
                getSReg_setSReg_ite _ hw6, getSReg_setSReg_same _ hw5,
                reduceCtorEq, ↓reduceIte, c3fg_getSReg_x0, BitVec.zero_add,
                i64w (0 : Int64) 0#32])
        (by simp only [rAI, c3PromAddInitOps, evC, ev0, exI, eiA, getSReg_with_pc,
                getSReg_setSReg_same _ hw6, c3fg_getSReg_x0, BitVec.zero_add,
                i64w (8 : Int64) 8#32])
        hbLo hb4 hbHi hrdE hm4 hmHi hmRdE hdisj
    have h1A' : getSReg cA .x1 = ra := by
      rw [h1A]; simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.1]
    have hret := coreIoExec_jalr 3 0x6ae .x1 cert_promRet cA imA hpcA hntA hnpA hldA
      (by rw [h1A']; exact hraEv)
    have hret' : CoreIoExec 3 [(0x6ae#32, .pure)] (fun c im => c = cA ∧ im = imA)
        (fun c im => c = { cA with pc := ra } ∧ im = imA ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1A'] using hret
    have hosAEq : osA = natToWords32 8 (words32Int ws + words32Nat ms).toNat := by
      have htop8 : (ws8.getLast (by intro h; simp [h] at hws8L)).toInt < 0 := hws8Top.mpr hTopNeg
      rw [ite_eq_left htop8] at hws8Eq
      have hosLt : (words32Nat osA : Int) < (2 : Int) ^ 256 := by
        have h := words32Nat_lt_pow256 hosAL
        exact_mod_cast h
      simp only [show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at hsumA
      have h1 : (words32Nat osA : Int) + ((getSReg cA .x5).toNat : Int) * (2 : Int) ^ 256 =
          (words32Nat ws8 : Int) + (words32Nat ms : Int) := by
        rw [show (32 * 8 : Nat) = 256 by decide] at hsumA
        exact_mod_cast hsumA
      have hc01 : ((getSReg cA .x5).toNat : Int) = 0 ∨ ((getSReg cA .x5).toNat : Int) = 1 := by
        rcases h5A with h0 | h1'
        · left; rw [h0]; rfl
        · right; rw [h1']; rfl
      have hosZ : (words32Nat osA : Int) = words32Int ws + (words32Nat ms : Int) :=
        int_prom_neg_add h1 hws8Eq hosLt hRange.1 hc01
      have hosNat : words32Nat osA = (words32Int ws + words32Nat ms).toNat :=
        c3_prom_ofNat_eq_toNat hosZ
      rw [← hosNat, ← hosAL]; exact (natToWords32_words32Nat osA).symm
    refine ⟨_, { cA with pc := ra }, imA, ?_,
      (((hPreAll.trans (hbrP'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkAI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntA, hnpA, hldA, imemAgreeOutside_trans hagE hagA,
      by rw [ite_eq_left hNeg, ← hosAEq]; exact hrdA,
      by rw [ite_eq_left hNeg]; exact c3_prom_neg_target_lt hRange hNeg,
      by
        rw [getSReg_with_pc, h2A]
        simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.2.1],
      by
        rw [getSReg_with_pc, h8A]
        simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.2.2.1],
      by
        rw [getSReg_with_pc, h9A]
        simp only [rAI, c3PromAddInitOps, evC, ev0, exI, getSReg_with_pc,
                getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq,
                ↓reduceIte, hfrE.2.2.2.1]⟩
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3PromPreOps (by decide), htrL,
      c3_commProj_evalMegaBlock_free c3PromMaskOps (by decide), hcmE,
      show commProj [(0x68a#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3PromAddInitOps (by decide),
      hcmA, show commProj [(0x6ae#32, .pure)] = [] from rfl, List.nil_append]
  · have hTopPos : ¬ topW.toInt < 0 := fun h => hNeg (hwsNegIff.mpr h)
    have hSign0 : signMask = 0#32 := by dsimp only [signMask]; rw [ite_eq_right hTopPos]
    have hcT : branchCond 0 (getSReg cE .x15) (getSReg cE .x0) = true := by
      rw [h15E, hSign0, c3fg_getSReg_x0]; rfl
    have hbrP' : CoreIoExec 3 [(0x68a#32, .pure)] (fun c im => c = cE ∧ im = imE)
        (fun c im => c = { cE with pc := 0x6ae#32 } ∧ im = imE ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrP
    have hret := coreIoExec_jalr 3 0x6ae .x1 cert_promRet { cE with pc := 0x6ae#32 } imE
      rfl hntE hnpE hldE (by rw [getSReg_with_pc, hfrE.1]; exact hraEv)
    have hret' : CoreIoExec 3 [(0x6ae#32, .pure)] (fun c im => c = { cE with pc := 0x6ae#32 } ∧
      im = imE)
        (fun c im => c = { cE with pc := ra } ∧ im = imE ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [getSReg_with_pc, hfrE.1] using hret
    have hws8Eq' : ws8 = natToWords32 8 (words32Int ws).toNat := by
      have htop8 : ¬ (ws8.getLast (by intro h; simp [h] at hws8L)).toInt < 0 := fun h =>
        hTopPos (hws8Top.mp h)
      rw [ite_eq_right htop8] at hws8Eq
      have hnat : words32Nat ws8 = (words32Int ws).toNat := c3_prom_ofNat_eq_toNat hws8Eq.symm
      rw [← hnat, ← hws8L]; exact (natToWords32_words32Nat ws8).symm
    refine ⟨_, { cE with pc := ra }, imE, ?_,
      (hPreAll.trans (hbrP'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntE, hnpE, hldE, hagE,
      by rw [ite_eq_right hNeg, ← hws8Eq']; exact hrdE,
      by rw [ite_eq_right hNeg]; exact c3_prom_pos_target_lt hRange hNeg,
      by rw [getSReg_with_pc]; exact hfrE.2.1,
      by rw [getSReg_with_pc]; exact hfrE.2.2.1,
      by rw [getSReg_with_pc]; exact hfrE.2.2.2.1⟩
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3PromPreOps (by decide), htrL,
      c3_commProj_evalMegaBlock_free c3PromMaskOps (by decide), hcmE,
      show commProj [(0x68a#32, .pure)] = [] from rfl,
      show commProj [(0x6ae#32, .pure)] = [] from rfl, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
