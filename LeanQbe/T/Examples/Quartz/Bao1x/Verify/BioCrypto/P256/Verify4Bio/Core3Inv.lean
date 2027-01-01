/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath

/-!
# Core 3 Unified Variable-Time SafeGCD Inverter (`P256.Verify4Bio.Core3Inv`)

Complete `CoreIoExec 3` proof of `inv_var_unified` (`0x37c..0x594`) for both `mode = 0` (mod `n256`,
returning `s⁻¹ * R mod n256`) and `mode = 1` (mod `p256`, returning `d < p256` with
`d * x ≡ 2^600 (mod p256)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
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
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl


/-! ## 1. Certified Blocks & Branches for `inv_var_unified` (`0x37c..0x540`) -/

private theorem c3iv2_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3iv2_add_nonneg_of_neg_le {a b : Int} (h : -b ≤ a) : 0 ≤ a + b := by lia

private theorem c3iv2_prod4_eta {α β γ δ : Type} (x : α × β × γ × δ) :
    ∃ a b c d, x = (a, b, c, d) := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, rfl⟩

private theorem c3iv2_divstep2Iter_add_eq {a b ab : Nat} {d f g da fa ga dab fab gab db fb gb : Int}
    {ma mab mb : DivstepMat} (hab : a + b = ab)
    (ha : divstep2Iter a d f g = (da, fa, ga, ma))
    (h1 : divstep2Iter ab d f g = (dab, fab, gab, mab))
    (h2 : divstep2Iter b da fa ga = (db, fb, gb, mb)) :
    dab = db ∧ fab = fb ∧ gab = gb := by
  have h := divstep2Iter_add a b d f g
  rw [hab, ha, h1] at h
  dsimp only at h
  rw [h2] at h
  exact h

private noncomputable def c3IvPro1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x37c, .imm .addi .x2 .x2 (-288), 2), (0x37e, .sw .x1 .x2 208, 2),
   (0x380, .sw .x10 .x2 216, 2), (0x382, .sw .x12 .x2 268, 4),
   (0x386, .imm .auipc .x13 .x0 0, 4), (0x38a, .imm .addi .x13 .x13 1802, 4)]
private noncomputable def c3IvLdPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x390, .imm .auipc .x13 .x0 0, 4), (0x394, .imm .addi .x13 .x13 1760, 4)]
private noncomputable def c3IvCopyGOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x398, .sw .x13 .x2 264, 4), (0x39c, .bin .add .x10 .x0 .x2, 2),
   (0x39e, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3IvCopyFOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x3a2, .sw .x0 .x2 32, 2), (0x3a4, .imm .addi .x10 .x2 36, 2),
   (0x3a6, .lw .x11 .x2 264, 4), (0x3aa, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3IvInit1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3ae, .sw .x0 .x2 68, 2), (0x3b0, .imm .addi .x13 .x2 36, 2),
   (0x3b2, .sw .x13 .x2 224, 2), (0x3b4, .imm .addi .x13 .x2 72, 2),
   (0x3b6, .sw .x13 .x2 228, 2), (0x3b8, .imm .addi .x13 .x2 108, 2)]
private noncomputable def c3IvInit2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3ba, .sw .x13 .x2 232, 2), (0x3bc, .imm .addi .x13 .x2 140, 2),
   (0x3be, .sw .x13 .x2 236, 2), (0x3c0, .imm .addi .x13 .x0 (-1), 2),
   (0x3c2, .sw .x13 .x2 220, 2), (0x3c4, .imm .addi .x13 .x0 8, 2)]
private noncomputable def c3IvInit3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3c6, .sw .x13 .x2 240, 2), (0x3c8, .sw .x0 .x2 248, 2),
   (0x3ca, .imm .addi .x13 .x0 1, 2), (0x3cc, .sw .x13 .x2 260, 4)]

private noncomputable def c3IvDvPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x3d0, .lw .x10 .x2 220, 2), (0x3d2, .lw .x13 .x2 224, 2),
   (0x3d4, .lw .x11 .x13 0, 2), (0x3d6, .lw .x12 .x2 0, 2)]
private noncomputable def c3IvDvSaveOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x3da, .sw .x10 .x2 220, 2), (0x3dc, .sw .x5 .x2 252, 2), (0x3de, .sw .x6 .x2 256, 4)]
private noncomputable def c3IvFg1PrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x3e2, .lw .x10 .x2 228, 2), (0x3e4, .lw .x11 .x2 224, 2),
   (0x3e6, .bin .add .x12 .x0 .x2, 2), (0x3e8, .lw .x6 .x2 240, 2)]
private noncomputable def c3IvFg2Prep1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3ec, .bin .add .x26 .x0 .x8, 2), (0x3ee, .bin .add .x27 .x0 .x9, 2),
   (0x3f0, .lw .x8 .x2 252, 2), (0x3f2, .lw .x9 .x2 256, 4)]
private noncomputable def c3IvFg2Prep2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3f6, .bin .add .x10 .x0 .x2, 2), (0x3f8, .lw .x11 .x2 224, 2),
   (0x3fa, .bin .add .x12 .x0 .x2, 2), (0x3fc, .lw .x6 .x2 240, 2)]
private noncomputable def c3IvSwapF1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x410, .lw .x11 .x2 224, 2), (0x412, .lw .x12 .x2 228, 2),
   (0x414, .sw .x12 .x2 224, 2), (0x416, .sw .x11 .x2 228, 2)]
private noncomputable def c3IvSwapF2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x418, .lw .x13 .x2 248, 2), (0x41a, .imm .addi .x13 .x13 1, 2),
   (0x41c, .sw .x13 .x2 248, 2)]
private noncomputable def c3IvSwapF3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x41e, .bin .add .x8 .x0 .x26, 2), (0x420, .bin .add .x9 .x0 .x27, 2),
   (0x422, .bin .add .x27 .x0 .x14, 2), (0x424, .imm .addi .x14 .x0 1, 2)]

private noncomputable def c3IvB1StDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x42a, .lw .x10 .x2 236, 2), (0x42c, .sw .x9 .x10 0, 2)]
private noncomputable def c3IvB1StEOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x432, .lw .x11 .x2 256, 4), (0x436, .sw .x11 .x2 172, 2),
   (0x438, .lw .x11 .x2 232, 2), (0x43a, .sw .x10 .x2 232, 2),
   (0x43c, .sw .x11 .x2 236, 2)]

private noncomputable def c3IvLdNdeOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x440, .lw .x6 .x2 260, 4)]
private noncomputable def c3IvUnredDPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x448, .lw .x10 .x2 236, 2), (0x44a, .lw .x11 .x2 232, 2),
   (0x44c, .imm .addi .x12 .x2 172, 2)]
private noncomputable def c3IvModDPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4a8, .lw .x10 .x2 236, 2), (0x4aa, .lw .x11 .x2 232, 2),
   (0x4ac, .imm .addi .x12 .x2 172, 2), (0x4ae, .lw .x7 .x2 268, 4)]
private noncomputable def c3IvModEPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4b8, .lw .x8 .x2 252, 2), (0x4ba, .lw .x9 .x2 256, 4),
   (0x4be, .imm .addi .x10 .x2 172, 2), (0x4c0, .lw .x11 .x2 232, 2),
   (0x4c2, .imm .addi .x12 .x2 172, 2), (0x4c4, .lw .x7 .x2 268, 4)]
private noncomputable def c3IvModSwapDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4ca, .lw .x11 .x2 232, 2), (0x4cc, .lw .x12 .x2 236, 2),
   (0x4ce, .sw .x12 .x2 232, 2), (0x4d0, .sw .x11 .x2 236, 2)]

private noncomputable def c3IvUnredDoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x524, .lw .x10 .x2 236, 2), (0x526, .lw .x11 .x2 260, 4),
   (0x52a, .imm .addi .x11 .x11 1, 2), (0x52c, .lw .x12 .x2 264, 4)]
private noncomputable def c3IvUnredLdA0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x532, .lw .x10 .x2 236, 2)]
private noncomputable def c3IvModDoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x536, .lw .x8 .x2 236, 2), (0x538, .lw .x12 .x2 264, 4)]
private noncomputable def c3IvModMvA0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x53e, .bin .add .x10 .x0 .x8, 2)]

private theorem cert_ivPro1 : decodeMegaBlock 3 0x37c 6 = some c3IvPro1Ops := by decide
private theorem cert_ivBrModN : checkBranchAt 3 0x38e 0 .x12 .x0 10 2 = true := by decide
private theorem cert_ivLdP : decodeMegaBlock 3 0x390 2 = some c3IvLdPOps := by decide
private theorem cert_ivCopyG : decodeMegaBlock 3 0x398 3 = some c3IvCopyGOps := by decide
private theorem cert_ivJCopyG : checkJalAt 3 0x3a0 .x1 (-376) 2 = true := by decide
private theorem cert_ivCopyF : decodeMegaBlock 3 0x3a2 4 = some c3IvCopyFOps := by decide
private theorem cert_ivJCopyF : checkJalAt 3 0x3ac .x1 (-388) 2 = true := by decide
private theorem cert_ivInit1 : decodeMegaBlock 3 0x3ae 6 = some c3IvInit1Ops := by decide
private theorem cert_ivInit2 : decodeMegaBlock 3 0x3ba 6 = some c3IvInit2Ops := by decide
private theorem cert_ivInit3 : decodeMegaBlock 3 0x3c6 4 = some c3IvInit3Ops := by decide

private theorem cert_ivDvPrep : decodeMegaBlock 3 0x3d0 4 = some c3IvDvPrepOps := by decide
private theorem cert_ivJDv : checkJalAt 3 0x3d8 .x1 448 2 = true := by decide
private theorem cert_ivDvSave : decodeMegaBlock 3 0x3da 3 = some c3IvDvSaveOps := by decide
private theorem cert_ivFg1Prep : decodeMegaBlock 3 0x3e2 4 = some c3IvFg1PrepOps := by decide
private theorem cert_ivJFg1 : checkJalAt 3 0x3ea .x1 710 2 = true := by decide
private theorem cert_ivFg2Prep1 : decodeMegaBlock 3 0x3ec 4 = some c3IvFg2Prep1Ops := by decide
private theorem cert_ivFg2Prep2 : decodeMegaBlock 3 0x3f6 4 = some c3IvFg2Prep2Ops := by decide
private theorem cert_ivJFg2 : checkJalAt 3 0x3fe .x1 690 2 = true := by decide
private theorem cert_ivSwapF1 : decodeMegaBlock 3 0x410 4 = some c3IvSwapF1Ops := by decide
private theorem cert_ivSwapF2 : decodeMegaBlock 3 0x418 3 = some c3IvSwapF2Ops := by decide
private theorem cert_ivSwapF3 : decodeMegaBlock 3 0x41e 4 = some c3IvSwapF3Ops := by decide
private theorem cert_ivBrNotB1 : checkBranchAt 3 0x426 1 .x13 .x14 26 4 = true := by decide

private theorem cert_ivB1StD : decodeMegaBlock 3 0x42a 2 = some c3IvB1StDOps := by decide
private theorem cert_ivBrB1Done : checkBranchAt 3 0x42e 0 .x27 .x0 246 4 = true := by decide
private theorem cert_ivB1StE : decodeMegaBlock 3 0x432 5 = some c3IvB1StEOps := by decide
private theorem cert_ivJB1Trim : checkJalAt 3 0x43e .x0 148 2 = true := by decide

private theorem cert_ivLdNde : decodeMegaBlock 3 0x440 1 = some c3IvLdNdeOps := by decide
private theorem cert_ivBrModDe : checkBranchAt 3 0x444 0 .x6 .x0 100 4 = true := by decide
private theorem cert_ivUnredDPrep : decodeMegaBlock 3 0x448 3 = some c3IvUnredDPrepOps := by decide
private theorem cert_ivJUnredD : checkJalAt 3 0x44e .x1 446 2 = true := by decide
private theorem cert_ivBrUnredDone : checkBranchAt 3 0x450 0 .x27 .x0 212 4 = true := by decide

private theorem cert_ivModDPrep : decodeMegaBlock 3 0x4a8 4 = some c3IvModDPrepOps := by decide
private theorem cert_ivJModD : checkJalAt 3 0x4b2 .x1 714 2 = true := by decide
private theorem cert_ivBrModDone : checkBranchAt 3 0x4b4 0 .x27 .x0 130 4 = true := by decide
private theorem cert_ivModEPrep : decodeMegaBlock 3 0x4b8 6 = some c3IvModEPrepOps := by decide
private theorem cert_ivJModE : checkJalAt 3 0x4c8 .x1 692 2 = true := by decide
private theorem cert_ivModSwapD : decodeMegaBlock 3 0x4ca 4 = some c3IvModSwapDOps := by decide

private theorem cert_ivUnredDone : decodeMegaBlock 3 0x524 4 = some c3IvUnredDoneOps := by decide
private theorem cert_ivJUnredProm : checkJalAt 3 0x530 .x1 312 2 = true := by decide
private theorem cert_ivUnredLdA0 : decodeMegaBlock 3 0x532 1 = some c3IvUnredLdA0Ops := by decide
private theorem cert_ivJSignScale : checkJalAt 3 0x534 .x0 12 2 = true := by decide
private theorem cert_ivModDone : decodeMegaBlock 3 0x536 2 = some c3IvModDoneOps := by decide
private theorem cert_ivJModRed : checkJalAt 3 0x53c .x1 (-728) 2 = true := by decide
private theorem cert_ivModMvA0 : decodeMegaBlock 3 0x53e 1 = some c3IvModMvA0Ops := by decide

/-! ## 2. Stack Slot & Frame Invariant at `.Liv_loop` (`0x3d0`) -/

theorem sp_slot_idx (sp : W32) (off : Nat) (h4 : sp.toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hhi : sp.toNat + off + 4 ≤ 0x1000) :
    ((sp + w32 off).extractLsb' 2 10).toNat = sp.toNat / 4 + off / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

theorem rw_writeWord_ne (im : Imem) (sp : W32) (o1 o2 : Nat) (v : W32)
    (h4 : sp.toNat % 4 = 0) (ho1 : o1 % 4 = 0) (ho2 : o2 % 4 = 0)
    (hh1 : sp.toNat + o1 + 4 ≤ 0x1000) (hh2 : sp.toNat + o2 + 4 ≤ 0x1000) (hne : o1 ≠ o2) :
    (im.writeWord ((sp + w32 o1).extractLsb' 2 10) v).readWord ((sp + w32 o2).extractLsb' 2 10) =
      im.readWord ((sp + w32 o2).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have := congrArg BitVec.toNat heq
  rw [sp_slot_idx sp o1 h4 ho1 hh1, sp_slot_idx sp o2 h4 ho2 hh2] at this
  lia

theorem readWords_writeWord_outside (im : Imem) (sp p : W32) (off n : Nat) (v : W32)
    (h4 : sp.toNat % 4 = 0) (ho4 : off % 4 = 0) (hsh : sp.toNat + off + 4 ≤ 0x1000)
    (hp4 : p.toNat % 4 = 0) (hph : p.toNat + 4 * n ≤ 0x1000)
    (hdisj : sp.toNat + off + 4 ≤ p.toNat ∨ p.toNat + 4 * n ≤ sp.toNat + off) :
    readWords (im.writeWord ((sp + w32 off).extractLsb' 2 10) v) p n = readWords im p n := by
  have h1 : (sp + w32 off).toNat = sp.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hag : imemAgreeOutside im (im.writeWord ((sp + w32 off).extractLsb' 2 10) v)
      (sp.toNat / 4 + off / 4) (sp.toNat / 4 + off / 4 + 1) :=
    imemAgreeOutside_writeWord_addr (by rw [h1]; lia) (by rw [h1]; lia) (by rw [h1]; lia)
  exact readWords_eq_of_agreeOutside hag hph hp4
    (by rcases hdisj with h | h; exact Or.inr (by lia); exact Or.inl (by lia))

def c3IvSp (sp0 : W32) : W32 := sp0 + (-288 : Int64).toBitVec.setWidth 32

structure IvLoopInv (sp0 dstPtr ra mode : W32) (x0 : Nat) (im : Imem)
    (B nFg : Nat) (pF pFAlt pD pDAlt : W32) (eta : Int) (nDe : Nat) : Prop where
  hB20 : B ≤ 20
  hnFg1 : 1 ≤ nFg
  hnFg8 : nFg ≤ 8
  hfPair : (pF = c3IvSp sp0 + 36#32 ∧ pFAlt = c3IvSp sp0 + 72#32) ∨
    (pF = c3IvSp sp0 + 72#32 ∧ pFAlt = c3IvSp sp0 + 36#32)
  hdPair : (pD = c3IvSp sp0 + 108#32 ∧ pDAlt = c3IvSp sp0 + 140#32) ∨
    (pD = c3IvSp sp0 + 140#32 ∧ pDAlt = c3IvSp sp0 + 108#32)
  hetaB : eta.natAbs ≤ 60 * B + 1
  hra : im.readWord ((c3IvSp sp0 + 208#32).extractLsb' 2 10) = ra
  hdst : im.readWord ((c3IvSp sp0 + 216#32).extractLsb' 2 10) = dstPtr
  heta : (im.readWord ((c3IvSp sp0 + 220#32).extractLsb' 2 10)).toInt = eta
  hpf : im.readWord ((c3IvSp sp0 + 224#32).extractLsb' 2 10) = pF
  hpfa : im.readWord ((c3IvSp sp0 + 228#32).extractLsb' 2 10) = pFAlt
  hpd : im.readWord ((c3IvSp sp0 + 232#32).extractLsb' 2 10) = pD
  hpda : im.readWord ((c3IvSp sp0 + 236#32).extractLsb' 2 10) = pDAlt
  hnfg : im.readWord ((c3IvSp sp0 + 240#32).extractLsb' 2 10) = w32 nFg
  hB : im.readWord ((c3IvSp sp0 + 248#32).extractLsb' 2 10) = w32 B
  hnde : im.readWord ((c3IvSp sp0 + 260#32).extractLsb' 2 10) = w32 nDe
  hmodPtr : im.readWord ((c3IvSp sp0 + 264#32).extractLsb' 2 10) =
    (if mode = 0#32 then 0x0a90#32 else 0x0a70#32)
  hmode : im.readWord ((c3IvSp sp0 + 268#32).extractLsb' 2 10) = mode
  hiter : let M : Nat := if mode = 0#32 then n256 else p256
    let (dB, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
    dB = -(2 * eta + 1) ∧ fB % 2 = 1 ∧
    words32Int (readWords im pF (nFg + 1)) = fB ∧
    words32Int (readWords im (c3IvSp sp0) (nFg + 1)) = gB ∧
    fB.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧ gB.natAbs < 2 ^ (32 * (nFg + 1) - 1)
  hde0 : B = 0 → nDe = 1
  hdePos : 1 ≤ B →
    let M : Nat := if mode = 0#32 then n256 else p256
    let (_, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
    (1 ≤ nDe ∧ nDe ≤ 6 ∧
      (words32Int (readWords im pD nDe) * (x0 : Int)) % (M : Int) =
        (2 ^ (30 * B) * fB) % (M : Int) ∧
      (words32Int (readWords im (c3IvSp sp0 + 172#32) nDe) * (x0 : Int)) % (M : Int) =
        (2 ^ (30 * B) * gB) % (M : Int)) ∨
    (nDe = 0 ∧
      ((words32Nat (readWords im pD 8) : Int) * (x0 : Int)) % (M : Int) =
        (2 ^ (30 * B) * fB) % (M : Int) ∧
      ((words32Nat (readWords im (c3IvSp sp0 + 172#32) 8) : Int) * (x0 : Int)) % (M : Int) =
        (2 ^ (30 * B) * gB) % (M : Int))

theorem c3iv_conv_of_mode (mode : W32) (hmode : mode = 0#32 ∨ mode = 1#32)
    (x0 : Nat) (hx1 : 1 ≤ x0) (hxM : x0 < if mode = 0#32 then n256 else p256) :
    let M : Nat := if mode = 0#32 then n256 else p256
    ∀ dk fk gk mat, divstep2Iter safeGcdSteps600 1 (M : Int) (x0 : Int) = (dk, fk, gk, mat) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0 := by
  rcases hmode with rfl | rfl
  · intro M dk fk gk mat h
    have hxN : x0 < n256 := hxM
    have hne : x0 % n256 ≠ 0 := by rw [Nat.mod_eq_of_lt hxN]; lia
    exact divstep2_600_converges_n256 x0 hne dk fk gk mat (by rw [Nat.mod_eq_of_lt hxN]; exact h)
  · intro M dk fk gk mat h
    have hxP : x0 < p256 := hxM
    have hne : x0 % p256 ≠ 0 := by rw [Nat.mod_eq_of_lt hxP]; lia
    exact divstep2_600_converges_p256 x0 hne dk fk gk mat (by rw [Nat.mod_eq_of_lt hxP]; exact h)

theorem c3iv_M_prime (mode : W32) (hmode : mode = 0#32 ∨ mode = 1#32) :
    Boot0.IsPrime (if mode = 0#32 then n256 else p256) := by
  rcases hmode with rfl | rfl
  · exact n256_isPrime
  · exact p256_isPrime

private theorem c3iv_words32Int_mod_eq_nat (ws : L32) (hne : ws ≠ []) :
    words32Int ws % 2 ^ 30 = ((ws.head hne).toNat : Int) % 2 ^ 30 := by
  rcases ws with _ | ⟨a, tl⟩; · exact absurd rfl hne
  cases tl with
  | nil =>
    simp only [words32Int, List.head_cons]
    have h := bv32_toInt_eq a
    split at h
    · rw [h]
    · rw [h]
      have h1 : (a.toNat : Int) - 2 ^ 32 = (a.toNat : Int) + (-4) * 2 ^ 30 := by lia
      rw [h1, Int.add_mul_emod_self_right]
  | cons b tl2 =>
    rw [words32Int_cons_ne_nil a (List.cons_ne_nil _ _)]
    simp only [List.head_cons]
    have h1 : (a.toNat : Int) + 2 ^ 32 * words32Int (b :: tl2) =
        (a.toNat : Int) + (4 * words32Int (b :: tl2)) * 2 ^ 30 := by grobner
    rw [h1, Int.add_mul_emod_self_right]

/-! ## 3. Batch Header Stage (`0x3d0..0x426`) -/

private theorem c3_iv_eta_step_bnd {a b B : Nat} (h1 : a ≤ b + 2 * 30) (h2 : b ≤ 60 * B + 1) :
    a ≤ 60 * (B + 1) + 1 := by lia

private theorem c3_iv_int_bounds {x : Int} {n : Nat} (h : x.natAbs < 2 ^ n) :
    -(2 : Int) ^ n ≤ x ∧ x < (2 : Int) ^ n := by
  have h1 : (x.natAbs : Int) < (2 : Int) ^ n := by
    have h2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by rw [Int.natCast_pow]; rfl
    exact h2 ▸ Int.ofNat_lt.mpr h
  lia

private theorem c3iv2_divstepMatRun_30 (eta fB gB : Int) (hfOdd : fB % 2 = 1) :
    let stEnd := divstepMatRun 30 { eta := eta, f := fB, g := gB, u := 1, v := 0, q := 0, r := 1 }
    ∃ d30 f30 g30 m30, divstep2Iter 30 (-(2 * eta + 1)) fB gB = (d30, f30, g30, m30) ∧
      d30 = -(2 * stEnd.eta + 1) ∧ f30 = stEnd.f ∧ g30 = stEnd.g ∧
      stEnd.f % 2 = 1 ∧
      stEnd.u * fB + stEnd.v * gB = 2 ^ 30 * stEnd.f ∧
      stEnd.q * fB + stEnd.r * gB = 2 ^ 30 * stEnd.g ∧
      stEnd.u.natAbs + stEnd.v.natAbs ≤ 2 ^ 30 ∧
      stEnd.q.natAbs + stEnd.r.natAbs ≤ 2 ^ 30 ∧
      (stEnd.u * stEnd.r - stEnd.v * stEnd.q = 2 ^ 30 ∨
       stEnd.u * stEnd.r - stEnd.v * stEnd.q = -(2 ^ 30)) ∧
      stEnd.eta.natAbs ≤ eta.natAbs + 2 * 30 ∧
      stEnd.f.natAbs ≤ max fB.natAbs gB.natAbs ∧
      stEnd.g.natAbs ≤ max fB.natAbs gB.natAbs := by
  have hgen : ∀ n : Nat,
      let st := divstepMatRun n { eta := eta, f := fB, g := gB, u := 1, v := 0, q := 0, r := 1 }
      ∃ d30 f30 g30 m30, divstep2Iter n (-(2 * eta + 1)) fB gB = (d30, f30, g30, m30) ∧
        d30 = -(2 * st.eta + 1) ∧ f30 = st.f ∧ g30 = st.g ∧
        st.f % 2 = 1 ∧
        st.u * fB + st.v * gB = 2 ^ n * st.f ∧
        st.q * fB + st.r * gB = 2 ^ n * st.g ∧
        st.u.natAbs + st.v.natAbs ≤ 2 ^ n ∧
        st.q.natAbs + st.r.natAbs ≤ 2 ^ n ∧
        (st.u * st.r - st.v * st.q = 2 ^ n ∨ st.u * st.r - st.v * st.q = -(2 ^ n)) ∧
        st.eta.natAbs ≤ eta.natAbs + 2 * n ∧
        st.f.natAbs ≤ max fB.natAbs gB.natAbs ∧
        st.g.natAbs ≤ max fB.natAbs gB.natAbs := fun n => by
    have hm := divstepMatRun_batch n eta fB gB hfOdd
    obtain ⟨dn, fn, gn, mn, hn⟩ := c3iv2_prod4_eta (divstep2Iter n (-(2 * eta + 1)) fB gB)
    rw [hn] at hm
    exact ⟨dn, fn, gn, mn, hn, hm⟩
  exact hgen 30

private theorem c3_iv_fg_stage_part1_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg nDe : Nat) (pF pFAlt pD pDAlt : W32) (eta : Int)
    (_hmode : mode = 0#32 ∨ mode = 1#32)
    (hB20 : B < 20)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hinv : IvLoopInv sp0 dstPtr ra mode x0 im0 B nFg pF pFAlt pD pDAlt eta nDe)
    (hpc : c0.pc = 0x3d0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
    let M : Nat := if mode = 0#32 then n256 else p256
    let (_, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
    let stEnd := divstepMatRun 30 { eta := eta, f := fB, g := gB, u := 1, v := 0, q := 0, r := 1 }
    ∃ tr c1 im1 uW vW qW rW,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x3ec#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = uW ∧ getSReg c1 .x9 = vW ∧
      uW.toInt = stEnd.u ∧ vW.toInt = stEnd.v ∧ qW.toInt = stEnd.q ∧ rW.toInt = stEnd.r ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 72) ∧
      im1.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im1.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      (im1.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = stEnd.eta ∧
      im1.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im1.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt ∧
      im1.readWord ((sp + 232#32).extractLsb' 2 10) = pD ∧
      im1.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im1.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg ∧
      im1.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      im1.readWord ((sp + 252#32).extractLsb' 2 10) = qW ∧
      im1.readWord ((sp + 256#32).extractLsb' 2 10) = rW ∧
      im1.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe ∧
      im1.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im1.readWord ((sp + 268#32).extractLsb' 2 10) = mode ∧
      readWords im1 pD 8 = readWords im0 pD 8 ∧
      readWords im1 pDAlt 8 = readWords im0 pDAlt 8 ∧
      readWords im1 (sp + 172#32) 8 = readWords im0 (sp + 172#32) 8 ∧
      readWords im1 pF (nFg + 1) = readWords im0 pF (nFg + 1) ∧
      readWords im1 sp (nFg + 1) = readWords im0 sp (nFg + 1) ∧
      words32Int (readWords im1 pFAlt (nFg + 1)) = stEnd.f ∧
      stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      stEnd.eta.natAbs ≤ 60 * (B + 1) + 1 ∧
      stEnd.f % 2 = 1 ∧
      stEnd.u.natAbs + stEnd.v.natAbs ≤ 2 ^ 30 ∧
      stEnd.q.natAbs + stEnd.r.natAbs ≤ 2 ^ 30 ∧
      stEnd.u * fB + stEnd.v * gB = 2 ^ 30 * stEnd.f ∧
      stEnd.q * fB + stEnd.r * gB = 2 ^ 30 * stEnd.g ∧
      (let (d1, f1, g1, _) := divstep2Iter (30 * (B + 1)) 1 (M : Int) (x0 : Int)
       d1 = -(2 * stEnd.eta + 1) ∧ f1 = stEnd.f ∧ g1 = stEnd.g) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  dsimp only
  rw [← hspDef] at hsp ⊢
  have hspN : sp.toNat = sp0.toNat - 288 := by
    have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
    rw [hspDef, BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hspLo' : megaImageBytes 3 ≤ sp.toNat := by
    rw [hspN]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤
      0x160) _) hspLo)
  have hspHi' : sp.toNat + 288 ≤ 0x1000 := by lia
  have hspC : c3IvSp sp0 = sp := hspDef.symm
  rcases hBiter : divstep2Iter (30 * B) 1 ((if mode =
    0#32 then n256 else p256 : Nat) : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
  dsimp only
  have hIt := hinv.hiter
  dsimp only at hIt; rw [hBiter, hspC] at hIt
  rcases hIt with ⟨hdB, hfOdd, hfInt, hgInt, hfBnd, hgBnd⟩
  have hinvHf := hinv.hfPair; rw [hspC] at hinvHf
  have hinvHd := hinv.hdPair; rw [hspC] at hinvHd
  have hinvHra := hinv.hra; rw [hspC] at hinvHra
  have hinvHdst := hinv.hdst; rw [hspC] at hinvHdst
  have hinvHpf := hinv.hpf; rw [hspC] at hinvHpf
  have hinvHpfa := hinv.hpfa; rw [hspC] at hinvHpfa
  have hinvHpd := hinv.hpd; rw [hspC] at hinvHpd
  have hinvHpda := hinv.hpda; rw [hspC] at hinvHpda
  have hinvHnfg := hinv.hnfg; rw [hspC] at hinvHnfg
  have hinvHB := hinv.hB; rw [hspC] at hinvHB
  have hinvHnde := hinv.hnde; rw [hspC] at hinvHnde
  have hinvHmodPtr := hinv.hmodPtr; rw [hspC] at hinvHmodPtr
  have hinvHmode := hinv.hmode; rw [hspC] at hinvHmode
  have hinvHeta := hinv.heta; rw [hspC] at hinvHeta
  have hpFProps : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hinvHf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDProps : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108) := by
    rcases hinvHd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpfLo : megaImageBytes 3 ≤ pF.toNat := Nat.le_trans hspLo' (by lia)
  have hpf4 : pF.toNat % 4 = 0 := by lia
  have hpfaLo : megaImageBytes 3 ≤ pFAlt.toNat := Nat.le_trans hspLo' (by lia)
  have hpfa4 : pFAlt.toNat % 4 = 0 := by lia
  have h220Loc : isLocalWordAddr (sp + 220#32) :=
    c3iv_addr_local sp 220 hspLo' hsp4' (by decide) (by lia)
  have h224Loc : isLocalWordAddr (sp + 224#32) :=
    c3iv_addr_local sp 224 hspLo' hsp4' (by decide) (by lia)
  have h228Loc : isLocalWordAddr (sp + 228#32) :=
    c3iv_addr_local sp 228 hspLo' hsp4' (by decide) (by lia)
  have h240Loc : isLocalWordAddr (sp + 240#32) :=
    c3iv_addr_local sp 240 hspLo' hsp4' (by decide) (by lia)
  have h220Stk : isMegaStackWordAddr 3 (sp + 220#32) :=
    c3iv_addr_stack sp 220 hspLo' hsp4' (by decide) (by lia)
  have h252Stk : isMegaStackWordAddr 3 (sp + 252#32) :=
    c3iv_addr_stack sp 252 hspLo' hsp4' (by decide) (by lia)
  have h256Stk : isMegaStackWordAddr 3 (sp + 256#32) :=
    c3iv_addr_stack sp 256 hspLo' hsp4' (by decide) (by lia)
  have hpfLoc : isLocalWordAddr pF := by
    have h := c3iv_addr_local pF 0 hpfLo hpf4 (by decide) (by lia); simpa using h
  have hspLoc : isLocalWordAddr sp := by
    have h := c3iv_addr_local sp 0 hspLo' hsp4' (by decide) (by lia); simpa using h
  have h220N : (sp + 220#32).toNat = sp.toNat + 220 := by
    rw [BitVec.toNat_add, show (220#32).toNat = 220 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h252N : (sp + 252#32).toNat = sp.toNat + 252 := by
    rw [BitVec.toNat_add, show (252#32).toNat = 252 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h256N : (sp + 256#32).toNat = sp.toNat + 256 := by
    rw [BitVec.toNat_add, show (256#32).toNat = 256 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h172N : (sp + 172#32).toNat = sp.toNat + 172 := by
    rw [BitVec.toNat_add, show (172#32).toNat = 172 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hS1B : (4 * (sp.toNat / 4 + 55) ≤ (sp + 220#32).toNat ∧
    (sp + 220#32).toNat < 4 * (sp.toNat / 4 + 56) ∧
      (sp + 220#32).toNat < 0x1000) ∧
      (4 * (sp.toNat / 4 + 63) ≤ (sp + 252#32).toNat ∧
        (sp + 252#32).toNat < 4 * (sp.toNat / 4 + 64) ∧
      (sp + 252#32).toNat < 0x1000) ∧
      (4 * (sp.toNat / 4 + 64) ≤ (sp + 256#32).toNat ∧
        (sp + 256#32).toNat < 4 * (sp.toNat / 4 + 65) ∧
      (sp + 256#32).toNat < 0x1000) ∧
      (sp.toNat / 4 + 56 ≤ sp.toNat / 4 + 65 ∧ sp.toNat / 4 + 55 ≤ sp.toNat / 4 + 63 ∧
      sp.toNat / 4 + 64 ≤ sp.toNat / 4 + 65 ∧ sp.toNat / 4 + 55 ≤ sp.toNat / 4 + 64) ∧
      (sp.toNat + 220 + 4 ≤ 0x1000 ∧ sp.toNat + 252 + 4 ≤ 0x1000 ∧ sp.toNat + 256 + 4 ≤ 0x1000) :=
        by
    lia
  have hFgB : (pF.toNat + 4 * (nFg + 1) ≤ 0x1000 ∧ pFAlt.toNat + 4 * (nFg + 1) ≤ 0x1000 ∧
      sp.toNat + 4 * (nFg + 1) ≤ 0x1000) ∧
      (pF.toNat / 4 + (nFg + 1) ≤ sp.toNat / 4 + 55 ∧
        sp.toNat / 4 + (nFg + 1) ≤ sp.toNat / 4 + 55) ∧
      (pFAlt.toNat / 4 + (nFg + 1) ≤ pF.toNat / 4 ∨ pF.toNat / 4 + (nFg + 1) ≤ pFAlt.toNat / 4) ∧
      (sp.toNat / 4 + (nFg + 1) ≤ pFAlt.toNat / 4) ∧
      (pFAlt.toNat + 4 * (nFg + 1) ≤ pF.toNat ∨ pF.toNat + 4 * (nFg + 1) ≤ pFAlt.toNat) ∧
      (sp.toNat + 4 * (nFg + 1) ≤ pFAlt.toNat) ∧
      (sp.toNat / 4 ≤ sp.toNat / 4 + 55 ∧ sp.toNat / 4 + 65 ≤ sp.toNat / 4 + 72 ∧
      sp.toNat / 4 ≤ pFAlt.toNat / 4 ∧ pFAlt.toNat / 4 + (nFg + 1) ≤ sp.toNat / 4 + 72) ∧
      (sp.toNat + 108 ≤ pD.toNat ∧ pD.toNat % 4 = 0 ∧ pD.toNat + 4 * 8 ≤ sp.toNat + 204) ∧
      (sp.toNat + 108 ≤ pDAlt.toNat ∧ pDAlt.toNat % 4 = 0 ∧ pDAlt.toNat + 4 * 8 ≤ sp.toNat + 204) ∧
      (sp.toNat + 108 ≤ (sp + 172#32).toNat ∧ (sp + 172#32).toNat % 4 = 0 ∧
        (sp + 172#32).toNat + 4 * 8 ≤ sp.toNat + 204) := by
    have := hinv.hnFg8
    refine ⟨⟨by lia, by lia, by lia⟩, ⟨by lia, by lia⟩, ?_, by lia, ?_, by lia,
      ⟨by lia, by lia, by lia, by lia⟩, ⟨by lia, by lia, by lia⟩,
      ⟨by lia, by lia, by lia⟩, ⟨by lia, by lia, by lia⟩⟩
    · rcases hpFProps with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (by lia)
      · exact Or.inl (by lia)
    · rcases hpFProps with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (by lia)
      · exact Or.inl (by lia)
  have hetaB19 : eta.natAbs ≤ 2 ^ 19 := by have := hinv.hetaB; lia
  have hSlotHi : ∀ off, off ∈ ([208, 216, 224, 228, 232, 236, 240, 248, 260, 264, 268] : List Nat) →
      sp.toNat + off + 4 ≤ 0x1000 := by
    intro off hm; simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lia
  have hSlotF1 : ∀ off, 208 ≤ off → off + 4 ≤ 288 →
      sp.toNat + off + 4 ≤ 0x1000 ∧ pFAlt.toNat / 4 + (nFg + 1) ≤ sp.toNat / 4 + off / 4 := by
    intro off h1 h2; have := hinv.hnFg8; exact ⟨by lia, by lia⟩
  have hBufCheck : ∀ (p : W32) (n : Nat), sp.toNat + 108 ≤ p.toNat →
    p.toNat + 4 * n ≤ sp.toNat + 204 →
      p.toNat + 4 * n ≤ 0x1000 ∧ pFAlt.toNat / 4 + (nFg + 1) ≤ p.toNat / 4 ∧
      p.toNat / 4 + n ≤ sp.toNat / 4 + 55 := by
    intro p n h1 h2; have := hinv.hnFg8; exact ⟨by lia, by lia, by lia⟩
  -- 1. divsteps_30_vt (`0x3d0..0x3da`)
  let rDP := evalMegaBlock c3IvDvPrepOps c0 im0 []
  have hblkDP := coreIoExec_of_megaBlock 3 4 0x3d0 c3IvDvPrepOps cert_ivDvPrep c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvDvPrepOps, mpC, mp0, mpL, exL, getSReg_with_pc,
                getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp,
                i64w (220 : Int64) 220#32, i64w (224 : Int64) 224#32,
                i64w (0 : Int64) 0#32, BitVec.add_zero, h220Loc, h224Loc, hinvHpf,
                hpfLoc, hspLoc, and_self])
  dsimp only at hblkDP
  have hpcDP : rDP.1.pc = 0x3d8#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntDP : rDP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpDP : rDP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregDP : getSReg rDP.1 .x2 = sp ∧
      getSReg rDP.1 .x10 = im0.readWord ((sp + 220#32).extractLsb' 2 10) ∧
      getSReg rDP.1 .x11 = im0.readWord (pF.extractLsb' 2 10) ∧
      getSReg rDP.1 .x12 = im0.readWord (sp.extractLsb' 2 10) := by
    simp only [rDP, c3IvDvPrepOps, evC, ev0, exL, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp,
        i64w (220 : Int64) 220#32, i64w (224 : Int64) 224#32, i64w (0 : Int64) 0#32,
        BitVec.add_zero, hinvHpf, and_self]
  have hjDv := coreIoExec_jal_tgt 3 0x3d8 .x1 448 2 0x598#32 0x3da#32 cert_ivJDv
    (by decide) (by decide) (by decide) rDP.1 im0 hpcDP hntDP hnpDP hld
  let cJDv := { setSReg rDP.1 .x1 0x3da#32 with pc := 0x598#32 }
  have hf0Mod : ((im0.readWord (pF.extractLsb' 2 10)).toNat : Int) % 2 ^ 30 = fB % 2 ^ 30 := by
    have hne : readWords im0 pF (nFg + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [readWords_length] at this
    have hhd : (readWords im0 pF (nFg + 1)).head hne = im0.readWord (pF.extractLsb' 2 10) := by
      have h := readWords_cons im0 pF nFg hFgB.1.1; simp [h]
    rw [← hhd]
    exact (c3iv_words32Int_mod_eq_nat _ hne).symm.trans (congrArg (· % 2 ^ 30) hfInt)
  have hg0Mod : ((im0.readWord (sp.extractLsb' 2 10)).toNat : Int) % 2 ^ 30 = gB % 2 ^ 30 := by
    have hne : readWords im0 sp (nFg + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [readWords_length] at this
    have hhd : (readWords im0 sp (nFg + 1)).head hne = im0.readWord (sp.extractLsb' 2 10) := by
      have h := readWords_cons im0 sp nFg hFgB.1.2.2; simp [h]
    rw [← hhd]
    exact (c3iv_words32Int_mod_eq_nat _ hne).symm.trans (congrArg (· % 2 ^ 30) hgInt)
  obtain ⟨trDv, cDv, hcmDv, hexDv, hpcDv, hntDv, hnpDv, h10Dv, h8Dv, h9Dv, h5Dv, h6Dv, hspDv⟩ :=
    c3_divsteps_30_vt_exec cJDv im0 0x3da#32 eta fB gB (by decide) rfl
      (by simp only [cJDv, setSReg_trapped, hntDP])
      (by simp only [cJDv, setSReg_pendingWb, hnpDP]) hld
      (by simp only [cJDv, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJDv, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregDP.2.1, hinvHeta]) hetaB19 hfOdd
      (by simp only [cJDv, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregDP.2.2.1]; exact hf0Mod)
      (by simp only [cJDv, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregDP.2.2.2]; exact hg0Mod)
  have hspDv' : getSReg cDv .x2 = sp := by
    rw [hspDv]; simp only [cJDv, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregDP.1]
  let stEnd := divstepMatRun 30 { eta := eta, f := fB, g := gB, u := 1, v := 0, q := 0, r := 1 }
  obtain ⟨d1, f1, g1, m1, hB1iter⟩ :=
    c3iv2_prod4_eta (divstep2Iter (30 * (B + 1)) 1 ((if mode =
      0#32 then n256 else p256 : Nat) : Int) (x0 : Int))
  obtain ⟨d30, f30, g30, m30, h30iter, hmat⟩ := c3iv2_divstepMatRun_30 eta fB gB hfOdd
  rcases hmat with ⟨hd30, hf30, hg30, hfOdd1, huf, hqg, huvB, hqrB, hdet, hetaB1, hfMax, hgMax⟩
  have hadd : d1 = d30 ∧ f1 = f30 ∧ g1 = g30 :=
    c3iv2_divstep2Iter_add_eq (Nat.mul_succ 30 B).symm hBiter hB1iter (hdB ▸ h30iter)
  have hf1Bnd : stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1) :=
    Nat.lt_of_le_of_lt hfMax (Nat.max_lt.mpr ⟨hfBnd, hgBnd⟩)
  have hg1Bnd : stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1) :=
    Nat.lt_of_le_of_lt hgMax (Nat.max_lt.mpr ⟨hfBnd, hgBnd⟩)
  -- 2. Save eta, q, r (`0x3da..0x3e2`) + prep & call iv_update_fg for f' (`0x3e2..0x3ec`)
  let rDS := evalMegaBlock c3IvDvSaveOps cDv im0 []
  have hblkDS := coreIoExec_of_megaBlock 3 3 0x3da c3IvDvSaveOps cert_ivDvSave cDv im0 []
    hpcDv hntDv hnpDv hld (by simp only [c3IvDvSaveOps, mpC, mp0, mpS, exS, getSReg_with_pc, hspDv',
                i64w (220 : Int64) 220#32, i64w (252 : Int64) 252#32,
                i64w (256 : Int64) 256#32, h220Stk, h252Stk, h256Stk, and_self])
  dsimp only at hblkDS
  let imS1 := ((im0.writeWord ((sp + 220#32).extractLsb' 2 10) (getSReg cDv .x10)).writeWord
    ((sp + 252#32).extractLsb' 2 10) (getSReg cDv .x5)).writeWord
    ((sp + 256#32).extractLsb' 2 10) (getSReg cDv .x6)
  have himS1 : rDS.2.1 = imS1 := by
    simp only [rDS, c3IvDvSaveOps, evC, ev0, exS, getSReg_with_pc, hspDv',
        i64w (220 : Int64) 220#32, i64w (252 : Int64) 252#32, i64w (256 : Int64) 256#32,
        imS1]
  have hldS1 : MegaImemLoaded 3 imS1 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld h220Stk) h252Stk) h256Stk
  have hagS1 : imemAgreeOutside im0 imS1 (sp.toNat / 4 + 55) (sp.toNat / 4 + 65) := by
    have ha1 := imemAgreeOutside_writeWord_addr (im := im0) (v := getSReg cDv .x10)
      hS1B.1.2.2 hS1B.1.1 hS1B.1.2.1
    have ha2 := imemAgreeOutside_writeWord_addr
      (im := im0.writeWord ((sp + 220#32).extractLsb' 2 10) (getSReg cDv .x10))
      (v := getSReg cDv .x5) hS1B.2.1.2.2 hS1B.2.1.1 hS1B.2.1.2.1
    have ha3 := imemAgreeOutside_writeWord_addr
      (im := (im0.writeWord ((sp + 220#32).extractLsb' 2 10) (getSReg cDv .x10)).writeWord
        ((sp + 252#32).extractLsb' 2 10) (getSReg cDv .x5))
      (v := getSReg cDv .x6) hS1B.2.2.1.2.2 hS1B.2.2.1.1 hS1B.2.2.1.2.1
    exact imemAgreeOutside_trans (imemAgreeOutside_mono ha1 (Nat.le_refl _) hS1B.2.2.2.1.1)
      (imemAgreeOutside_trans (imemAgreeOutside_mono ha2 hS1B.2.2.2.1.2.1 hS1B.2.2.2.1.2.2.1)
        (imemAgreeOutside_mono ha3 hS1B.2.2.2.1.2.2.2 (Nat.le_refl _)))
  have hpcDS : rDS.1.pc = 0x3e2#32 := by rw [evalMegaBlock_pc, hpcDv]; decide
  have hntDS : rDS.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDv
  have hnpDS : rDS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDv
  have hspDS : getSReg rDS.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvDvSaveOps (by decide) cDv im0).trans hspDv'
  have h8DS : getSReg rDS.1 .x8 = getSReg cDv .x8 :=
    c3_evalMegaBlock_preserves_reg .x8 c3IvDvSaveOps (by decide) cDv im0
  have h9DS : getSReg rDS.1 .x9 = getSReg cDv .x9 :=
    c3_evalMegaBlock_preserves_reg .x9 c3IvDvSaveOps (by decide) cDv im0
  have hagS1Not : ∀ off, off % 4 = 0 →
      off ∈ ([208, 216, 224, 228, 232, 236, 240, 248, 260, 264, 268] : List Nat) →
      imS1.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := by
    intro off ho4 hmem
    have hhi := hSlotHi off hmem
    have hne : off ≠ 220 ∧ off ≠ 252 ∧ off ≠ 256 := by
      simp at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [imS1]
    rw [rw_writeWord_ne _ sp 256 off _ hsp4' (by decide) ho4 hS1B.2.2.2.2.2.2 hhi hne.2.2.symm,
      rw_writeWord_ne _ sp 252 off _ hsp4' (by decide) ho4 hS1B.2.2.2.2.2.1 hhi hne.2.1.symm,
      rw_writeWord_ne _ sp 220 off _ hsp4' (by decide) ho4 hS1B.2.2.2.2.1 hhi hne.1.symm]
  have hpfS1 : imS1.readWord ((sp + 224#32).extractLsb' 2 10) = pF :=
    (hagS1Not 224 (by decide) (by decide)).trans hinvHpf
  have hpfaS1 : imS1.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt :=
    (hagS1Not 228 (by decide) (by decide)).trans hinvHpfa
  have hnfgS1 : imS1.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg :=
    (hagS1Not 240 (by decide) (by decide)).trans hinvHnfg
  let rF1P := evalMegaBlock c3IvFg1PrepOps rDS.1 imS1 []
  have hblkF1P := coreIoExec_of_megaBlock 3 4 0x3e2 c3IvFg1PrepOps cert_ivFg1Prep rDS.1 imS1 []
    hpcDS hntDS hnpDS hldS1 (by simp only [c3IvFg1PrepOps, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
                reduceCtorEq, ↓reduceIte, hspDS, i64w (228 : Int64) 228#32,
                i64w (224 : Int64) 224#32, i64w (240 : Int64) 240#32, h228Loc,
                h224Loc, h240Loc, and_self])
  dsimp only at hblkF1P
  have hpcF1P : rF1P.1.pc = 0x3ea#32 := by rw [evalMegaBlock_pc, hpcDS]; decide
  have hntF1P : rF1P.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDS
  have hnpF1P : rF1P.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDS
  have hregF1P : getSReg rF1P.1 .x2 = sp ∧ getSReg rF1P.1 .x6 = w32 nFg ∧
      getSReg rF1P.1 .x8 = getSReg cDv .x8 ∧ getSReg rF1P.1 .x9 = getSReg cDv .x9 ∧
      getSReg rF1P.1 .x10 = pFAlt ∧ getSReg rF1P.1 .x11 = pF ∧ getSReg rF1P.1 .x12 = sp := by
    simp only [rF1P, c3IvFg1PrepOps, evC, ev0, exB, exL, ebA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0,
        BitVec.zero_add, hspDS, h8DS, h9DS, i64w (228 : Int64) 228#32,
        i64w (224 : Int64) 224#32, i64w (240 : Int64) 240#32, hpfaS1, hpfS1, hnfgS1,
        and_self]
  have hjF1 := coreIoExec_jal_tgt 3 0x3ea .x1 710 2 0x6b0#32 0x3ec#32 cert_ivJFg1
    (by decide) (by decide) (by decide) rF1P.1 imS1 hpcF1P hntF1P hnpF1P hldS1
  let cJF1 := { setSReg rF1P.1 .x1 0x3ec#32 with pc := 0x6b0#32 }
  have hfRdS1 : readWords imS1 pF (nFg + 1) = readWords im0 pF (nFg + 1) :=
    readWords_eq_of_agreeOutside hagS1 hFgB.1.1 hpf4 (Or.inl hFgB.2.1.1)
  have hgRdS1 : readWords imS1 sp (nFg + 1) = readWords im0 sp (nFg + 1) :=
    readWords_eq_of_agreeOutside hagS1 hFgB.1.2.2 hsp4' (Or.inl hFgB.2.1.2)
  obtain ⟨trF1, cF1, imF1, osF1, hcmF1, hexF1, hpcF1, hntF1, hnpF1, hldF1, hagF1, hosF1L,
    hrdF1, hF1Int, _, hspF1, h8F1, h9F1, _, _⟩ :=
    c3_iv_update_fg_exec cJF1 imS1 pFAlt pF sp (getSReg cDv .x8) (getSReg cDv .x9) 0x3ec#32
      nFg hinv.hnFg1 hinv.hnFg8 (readWords im0 pF (nFg + 1)) (readWords im0 sp (nFg + 1)) stEnd.f
      (readWords_length ..) (readWords_length ..)
      (by rw [h8Dv, h9Dv]; exact huvB)
      (by rw [h8Dv, h9Dv, hfInt, hgInt]; exact huf)
      (c3_iv_int_bounds hf1Bnd) rfl
      (by simp only [cJF1, setSReg_trapped, hntF1P])
      (by simp only [cJF1, setSReg_pendingWb, hnpF1P]) hldS1
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.2.2.2.1])
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.2.2.2.2.1])
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.2.2.2.2.2])
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.2.1])
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.2.2.1])
      (by simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF1P.2.1])
      hpfaLo hpfa4 hFgB.1.2.1 hpfLo hpf4 hFgB.1.1 hfRdS1
      hspLo' hsp4' hFgB.1.2.2 hgRdS1 hFgB.2.2.2.2.1 (Or.inr (Or.inr hFgB.2.2.2.2.2.1))
  have hspF1' : getSReg cF1 .x2 = sp := by
    rw [hspF1]; simp only [cJF1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregF1P.1]
  have hagF1Slot : ∀ off, off % 4 = 0 → 208 ≤ off → off + 4 ≤ 288 →
      imF1.readWord ((sp + w32 off).extractLsb' 2 10) =
        imS1.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 hge hle =>
    hagF1 _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (hSlotF1 off hge hle).1]; exact (hSlotF1
      off hge hle).2))
  have hagAll1 : imemAgreeOutside im0 imF1 (sp.toNat / 4) (sp.toNat / 4 + 72) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagS1 hFgB.2.2.2.2.2.2.1.1 hFgB.2.2.2.2.2.2.1.2.1)
      (imemAgreeOutside_mono hagF1 hFgB.2.2.2.2.2.2.1.2.2.1 hFgB.2.2.2.2.2.2.1.2.2.2)
  have hagBuf1 : ∀ (p : W32) (n : Nat), sp.toNat + 108 ≤ p.toNat → p.toNat % 4 = 0 →
      p.toNat + 4 * n ≤ sp.toNat + 204 → readWords imF1 p n = readWords im0 p n :=
        fun p n hpLo hp4 hpHi =>
    (readWords_eq_of_agreeOutside hagF1 (hBufCheck p n hpLo hpHi).1 hp4
      (Or.inr (hBufCheck p n hpLo hpHi).2.1)).trans
      (readWords_eq_of_agreeOutside hagS1 (hBufCheck p n hpLo hpHi).1 hp4
        (Or.inl (hBufCheck p n hpLo hpHi).2.2))
  refine ⟨_, cF1, imF1, getSReg cDv .x8, getSReg cDv .x9, getSReg cDv .x5, getSReg cDv .x6,
    ?_,
    ((((((hblkDP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjDv.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexDv.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkDS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himS1 ▸ h.2.1⟩))).trans
      (hblkF1P.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hjF1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hexF1),
    hpcF1, hntF1, hnpF1, hldF1, hspF1', h8F1, h9F1, h8Dv, h9Dv, h5Dv, h6Dv, hagAll1,
    (hagF1Slot 208 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 208 (by decide) (by decide)).trans hinvHra),
    (hagF1Slot 216 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 216 (by decide) (by decide)).trans hinvHdst),
    by rw [hagF1Slot 220 (by decide) (by decide) (by decide)]
       dsimp only [imS1]
       rw [rw_writeWord_ne _ sp 256 220 _ hsp4' (by decide) (by decide) hS1B.2.2.2.2.2.2
         hS1B.2.2.2.2.1 (by decide),
         rw_writeWord_ne _ sp 252 220 _ hsp4' (by decide) (by decide) hS1B.2.2.2.2.2.1
           hS1B.2.2.2.2.1 (by decide),
         WordMem.readWord_writeWord_same, h10Dv],
    (hagF1Slot 224 (by decide) (by decide) (by decide)).trans hpfS1,
    (hagF1Slot 228 (by decide) (by decide) (by decide)).trans hpfaS1,
    (hagF1Slot 232 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 232 (by decide) (by decide)).trans hinvHpd),
    (hagF1Slot 236 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 236 (by decide) (by decide)).trans hinvHpda),
    (hagF1Slot 240 (by decide) (by decide) (by decide)).trans hnfgS1,
    (hagF1Slot 248 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 248 (by decide) (by decide)).trans hinvHB),
    by rw [hagF1Slot 252 (by decide) (by decide) (by decide)]
       dsimp only [imS1]
       rw [rw_writeWord_ne _ sp 256 252 _ hsp4' (by decide) (by decide) hS1B.2.2.2.2.2.2
         hS1B.2.2.2.2.2.1 (by decide),
         WordMem.readWord_writeWord_same],
    (by rw [hagF1Slot 256 (by decide) (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same ..),
    (hagF1Slot 260 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 260 (by decide) (by decide)).trans hinvHnde),
    (hagF1Slot 264 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 264 (by decide) (by decide)).trans hinvHmodPtr),
    (hagF1Slot 268 (by decide) (by decide) (by decide)).trans
      ((hagS1Not 268 (by decide) (by decide)).trans hinvHmode),
    hagBuf1 pD 8 hFgB.2.2.2.2.2.2.2.1.1 hFgB.2.2.2.2.2.2.2.1.2.1 hFgB.2.2.2.2.2.2.2.1.2.2,
    hagBuf1 pDAlt 8 hFgB.2.2.2.2.2.2.2.2.1.1 hFgB.2.2.2.2.2.2.2.2.1.2.1 hFgB.2.2.2.2.2.2.2.2.1.2.2,
    hagBuf1 (sp + 172#32) 8 hFgB.2.2.2.2.2.2.2.2.2.1 hFgB.2.2.2.2.2.2.2.2.2.2.1
      hFgB.2.2.2.2.2.2.2.2.2.2.2,
    (readWords_eq_of_agreeOutside hagF1 hFgB.1.1 hpf4 hFgB.2.2.1.symm).trans hfRdS1,
    (readWords_eq_of_agreeOutside hagF1 hFgB.1.2.2 hsp4' (Or.inl hFgB.2.2.2.1)).trans hgRdS1,
    by rw [hrdF1, hF1Int],
    hf1Bnd, hg1Bnd, c3_iv_eta_step_bnd hetaB1 hinv.hetaB,
    hfOdd1, huvB, hqrB, huf, hqg,
    by rw [hB1iter]; exact ⟨hadd.1.trans hd30, hadd.2.1.trans hf30, hadd.2.2.trans hg30⟩⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3IvDvPrepOps (by decide),
    show commProj [(0x3d8#32, .pure)] = [] from rfl, hcmDv,
    c3_commProj_evalMegaBlock_free c3IvDvSaveOps (by decide),
    c3_commProj_evalMegaBlock_free c3IvFg1PrepOps (by decide),
    show commProj [(0x3ea#32, .pure)] = [] from rfl, hcmF1, List.nil_append]

private theorem c3_iv_fg_stage_part2_exec (cF1 : CSt) (imF1 : Imem)
    (sp pF pFAlt uW vW qW rW : W32) (B nFg : Nat) (fB gB g1 : Int)
    (_hB20 : B < 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0)
    (hspHi : sp.toNat + 288 ≤ 0x1000)
    (hpFPair : (pF = sp + 36#32 ∧ pFAlt = sp + 72#32) ∨
      (pF = sp + 72#32 ∧ pFAlt = sp + 36#32))
    (hfInt : words32Int (readWords imF1 pF (nFg + 1)) = fB)
    (hgInt : words32Int (readWords imF1 sp (nFg + 1)) = gB)
    (hqr : qW.toInt.natAbs + rW.toInt.natAbs ≤ 2 ^ 30)
    (hqg : qW.toInt * fB + rW.toInt * gB = 2 ^ 30 * g1)
    (hg1Bnd : g1.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hpfF1 : imF1.readWord ((sp + 224#32).extractLsb' 2 10) = pF)
    (hpfaF1 : imF1.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt)
    (hnfgF1 : imF1.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg)
    (hBF1 : imF1.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B)
    (h252F1 : imF1.readWord ((sp + 252#32).extractLsb' 2 10) = qW)
    (h256F1 : imF1.readWord ((sp + 256#32).extractLsb' 2 10) = rW)
    (hpcF1 : cF1.pc = 0x3ec#32) (hntF1 : cF1.trapped = false) (hnpF1 : cF1.pendingWb = none)
    (hldF1 : MegaImemLoaded 3 imF1)
    (hspF1 : getSReg cF1 .x2 = sp) (h8F1 : getSReg cF1 .x8 = uW) (h9F1 : getSReg cF1 .x9 = vW) :
    ∃ tr c1 im1 gOr,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = cF1 ∧ im = imF1)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x426#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = uW ∧ getSReg c1 .x9 = vW ∧
      getSReg c1 .x13 = w32 (B + 1) ∧ getSReg c1 .x14 = 1#32 ∧ getSReg c1 .x27 = gOr ∧
      (gOr = 0#32 ↔ g1 = 0) ∧
      imemAgreeOutside imF1 im1 (sp.toNat / 4) (sp.toNat / 4 + 72) ∧
      (∀ off, off % 4 = 0 → 36 ≤ off → off + 4 ≤ 288 → off ≠ 224 → off ≠ 228 → off ≠ 248 →
        im1.readWord ((sp + w32 off).extractLsb' 2 10) =
          imF1.readWord ((sp + w32 off).extractLsb' 2 10)) ∧
      (∀ (p : W32) (n : Nat), sp.toNat + 36 ≤ p.toNat → p.toNat % 4 = 0 →
        p.toNat + 4 * n ≤ sp.toNat + 224 → readWords im1 p n = readWords imF1 p n) ∧
      im1.readWord ((sp + 224#32).extractLsb' 2 10) = pFAlt ∧
      im1.readWord ((sp + 228#32).extractLsb' 2 10) = pF ∧
      im1.readWord ((sp + 248#32).extractLsb' 2 10) = w32 (B + 1) ∧
      words32Int (readWords im1 sp (nFg + 1)) = g1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  have hpFProps : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hpFPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpfLo : megaImageBytes 3 ≤ pF.toNat := Nat.le_trans hspLo (by lia)
  have hpf4 : pF.toNat % 4 = 0 := by lia
  have h224Loc : isLocalWordAddr (sp + 224#32) :=
    c3iv_addr_local sp 224 hspLo hsp4 (by decide) (by lia)
  have h228Loc : isLocalWordAddr (sp + 228#32) :=
    c3iv_addr_local sp 228 hspLo hsp4 (by decide) (by lia)
  have h240Loc : isLocalWordAddr (sp + 240#32) :=
    c3iv_addr_local sp 240 hspLo hsp4 (by decide) (by lia)
  have h248Loc : isLocalWordAddr (sp + 248#32) :=
    c3iv_addr_local sp 248 hspLo hsp4 (by decide) (by lia)
  have h252Loc : isLocalWordAddr (sp + 252#32) :=
    c3iv_addr_local sp 252 hspLo hsp4 (by decide) (by lia)
  have h256Loc : isLocalWordAddr (sp + 256#32) :=
    c3iv_addr_local sp 256 hspLo hsp4 (by decide) (by lia)
  have h224Stk : isMegaStackWordAddr 3 (sp + 224#32) :=
    c3iv_addr_stack sp 224 hspLo hsp4 (by decide) (by lia)
  have h228Stk : isMegaStackWordAddr 3 (sp + 228#32) :=
    c3iv_addr_stack sp 228 hspLo hsp4 (by decide) (by lia)
  have h248Stk : isMegaStackWordAddr 3 (sp + 248#32) :=
    c3iv_addr_stack sp 248 hspLo hsp4 (by decide) (by lia)
  let rF2P1 := evalMegaBlock c3IvFg2Prep1Ops cF1 imF1 []
  have hblkF2P1 := coreIoExec_of_megaBlock 3 4 0x3ec c3IvFg2Prep1Ops cert_ivFg2Prep1 cF1 imF1 []
    hpcF1 hntF1 hnpF1 hldF1 (by simp only [c3IvFg2Prep1Ops, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw8,
                getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27,
                reduceCtorEq, ↓reduceIte, hspF1, i64w (252 : Int64) 252#32,
                i64w (256 : Int64) 256#32, h252Loc, h256Loc, and_self])
  dsimp only at hblkF2P1
  obtain ⟨cF2P1, hcF2P1⟩ : ∃ c, rF2P1.1 = c := ⟨_, rfl⟩
  have hpcF2P1 : cF2P1.pc = 0x3f6#32 := hcF2P1 ▸ by rw [evalMegaBlock_pc, hpcF1]; decide
  have hntF2P1 : cF2P1.trapped = false := hcF2P1 ▸ (evalMegaBlock_trapped ..).trans hntF1
  have hnpF2P1 : cF2P1.pendingWb = none := hcF2P1 ▸ (evalMegaBlock_pendingWb ..).trans hnpF1
  have hregF2P1 : getSReg cF2P1 .x2 = sp ∧ getSReg cF2P1 .x8 = qW ∧
      getSReg cF2P1 .x9 = rW ∧ getSReg cF2P1 .x26 = uW ∧ getSReg cF2P1 .x27 = vW := by
    rw [← hcF2P1]
    simp only [rF2P1, c3IvFg2Prep1Ops, evC, ev0, exB, exL, ebA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw26,
        getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0,
        BitVec.zero_add, hspF1, h8F1, h9F1, i64w (252 : Int64) 252#32,
        i64w (256 : Int64) 256#32, h252F1, h256F1, and_self]
  let rF2P2 := evalMegaBlock c3IvFg2Prep2Ops cF2P1 imF1 []
  have hblkF2P2 := coreIoExec_of_megaBlock 3 4 0x3f6 c3IvFg2Prep2Ops cert_ivFg2Prep2 cF2P1 imF1 []
    hpcF2P1 hntF2P1 hnpF2P1 hldF1 (by simp only [c3IvFg2Prep2Ops, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
                reduceCtorEq, ↓reduceIte, hregF2P1.1, i64w (224 : Int64) 224#32,
                i64w (240 : Int64) 240#32, h224Loc, h240Loc, and_self])
  dsimp only at hblkF2P2
  have hpcF2P2 : rF2P2.1.pc = 0x3fe#32 := by rw [evalMegaBlock_pc, hpcF2P1]; decide
  have hntF2P2 : rF2P2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF2P1
  have hnpF2P2 : rF2P2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF2P1
  have hregF2P2 : getSReg rF2P2.1 .x2 = sp ∧ getSReg rF2P2.1 .x6 = w32 nFg ∧
      getSReg rF2P2.1 .x8 = qW ∧ getSReg rF2P2.1 .x9 = rW ∧
      getSReg rF2P2.1 .x10 = sp ∧ getSReg rF2P2.1 .x11 = pF ∧ getSReg rF2P2.1 .x12 = sp ∧
      getSReg rF2P2.1 .x26 = uW ∧ getSReg rF2P2.1 .x27 = vW := by
    simp only [rF2P2, c3IvFg2Prep2Ops, evC, ev0, exB, exL, ebA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0,
        BitVec.zero_add, hregF2P1.1, hregF2P1.2.1, hregF2P1.2.2.1, hregF2P1.2.2.2.1,
        hregF2P1.2.2.2.2, i64w (224 : Int64) 224#32, i64w (240 : Int64) 240#32, hpfF1,
        hnfgF1, and_self]
  have hjF2 := coreIoExec_jal_tgt 3 0x3fe .x1 690 2 0x6b0#32 0x400#32 cert_ivJFg2
    (by decide) (by decide) (by decide) rF2P2.1 imF1 hpcF2P2 hntF2P2 hnpF2P2 hldF1
  let cJF2 := { setSReg rF2P2.1 .x1 0x400#32 with pc := 0x6b0#32 }
  have hg1BndI : (g1.natAbs : Int) < (2 : Int) ^ (32 * (nFg + 1) - 1) := by
    have h := Int.ofNat_lt.mpr hg1Bnd; rwa [Int.natCast_pow] at h
  obtain ⟨trF2, cF2, imF2, osG1, hcmF2, hexF2, hpcF2, hntF2, hnpF2, hldF2, hagF2, hosG1L,
    hrdG1, hG1Int, h14G1, hspF2, _, _, h26F2, h27F2⟩ :=
    c3_iv_update_fg_exec cJF2 imF1 sp pF sp qW rW 0x400#32
      nFg hnFg1 hnFg8 (readWords imF1 pF (nFg + 1)) (readWords imF1 sp (nFg + 1)) g1
      (readWords_length ..) (readWords_length ..) hqr
      (by rw [hfInt, hgInt]; exact hqg) ⟨by lia, by lia⟩ rfl
      (by simp only [cJF2, setSReg_trapped, hntF2P2])
      (by simp only [cJF2, setSReg_pendingWb, hnpF2P2]) hldF1
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.2.2.2.1])
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.2.2.2.2.1])
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.2.2.2.2.2.1])
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.2.1])
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.2.2.1])
      (by simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregF2P2.2.1])
      hspLo hsp4 (by lia) hpfLo hpf4 (by lia) rfl hspLo hsp4 (by lia) rfl
      (Or.inl (by lia)) (Or.inl rfl)
  have hspF2' : getSReg cF2 .x2 = sp := by
    rw [hspF2]; simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregF2P2.1]
  have h26F2' : getSReg cF2 .x26 = uW := by
    rw [h26F2]; simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregF2P2.2.2.2.2.2.2.2.1]
  have h27F2' : getSReg cF2 .x27 = vW := by
    rw [h27F2]; simp only [cJF2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregF2P2.2.2.2.2.2.2.2.2]
  have hagF2Slot : ∀ off, off % 4 = 0 → 36 ≤ off → off + 4 ≤ 288 →
      imF2.readWord ((sp + w32 off).extractLsb' 2 10) =
        imF1.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 hge hle =>
    hagF2 _ (Or.inr (by rw [sp_slot_idx sp off hsp4 ho4 (by lia)]; lia))
  have hnfgF2 : imF2.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg :=
    (hagF2Slot 240 (by decide) (by decide) (by decide)).trans hnfgF1
  obtain ⟨trOr, cOr, gOr, hcmOr, hexOr, hpcOr, hntOr, hnpOr, h14Or, hgOrIff, hspOr, h26Or, h27Or⟩ :=
    c3_iv_g_or_loop_exec cF2 imF2 sp nFg osG1 hnFg1 hnFg8 hosG1L hspLo hsp4 (by lia)
      hrdG1 hnfgF2 h14G1 hpcF2 hntF2 hnpF2 hldF2 hspF2'
  have hpfF2 : imF2.readWord ((sp + 224#32).extractLsb' 2 10) = pF :=
    (hagF2Slot 224 (by decide) (by decide) (by decide)).trans hpfF1
  have hpfaF2 : imF2.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt :=
    (hagF2Slot 228 (by decide) (by decide) (by decide)).trans hpfaF1
  have hBF2 : imF2.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B :=
    (hagF2Slot 248 (by decide) (by decide) (by decide)).trans hBF1
  let rSw1 := evalMegaBlock c3IvSwapF1Ops cOr imF2 []
  have hblkSw1 := coreIoExec_of_megaBlock 3 4 0x410 c3IvSwapF1Ops cert_ivSwapF1 cOr imF2 []
    hpcOr hntOr hnpOr hldF2 (by simp only [c3IvSwapF1Ops, mpC, mp0, mpL, mpS, exL, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw11,
                getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspOr,
                i64w (224 : Int64) 224#32, i64w (228 : Int64) 228#32, h224Loc,
                h228Loc, h224Stk, h228Stk, and_self])
  dsimp only at hblkSw1
  let imSw1 := (imF2.writeWord ((sp + 224#32).extractLsb' 2 10) pFAlt).writeWord
    ((sp + 228#32).extractLsb' 2 10) pF
  have himSw1 : rSw1.2.1 = imSw1 := by
    simp only [rSw1, c3IvSwapF1Ops, evC, ev0, exL, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hspOr, i64w (224 : Int64) 224#32, i64w (228 : Int64) 228#32, hpfF2, hpfaF2, imSw1]
  have hldSw1 : MegaImemLoaded 3 imSw1 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldF2 h224Stk) h228Stk
  have hpcSw1 : rSw1.1.pc = 0x418#32 := by rw [evalMegaBlock_pc, hpcOr]; decide
  have hntSw1 : rSw1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOr
  have hnpSw1 : rSw1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOr
  have hspSw1 : getSReg rSw1.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvSwapF1Ops (by decide) cOr imF2).trans hspOr
  have h14Sw1 : getSReg rSw1.1 .x14 = gOr :=
    (c3_evalMegaBlock_preserves_reg .x14 c3IvSwapF1Ops (by decide) cOr imF2).trans h14Or
  have h26Sw1 : getSReg rSw1.1 .x26 = uW :=
    (c3_evalMegaBlock_preserves_reg .x26 c3IvSwapF1Ops (by decide) cOr imF2).trans
      (h26Or.trans h26F2')
  have h27Sw1 : getSReg rSw1.1 .x27 = vW :=
    (c3_evalMegaBlock_preserves_reg .x27 c3IvSwapF1Ops (by decide) cOr imF2).trans
      (h27Or.trans h27F2')
  have hBSw1 : imSw1.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B := by
    dsimp only [imSw1]
    rw [rw_writeWord_ne _ sp 228 248 _ hsp4 (by decide) (by decide) (by lia) (by lia) (by
      decide),
      rw_writeWord_ne _ sp 224 248 _ hsp4 (by decide) (by decide) (by lia) (by lia) (by decide),
        hBF2]
  let rSw2 := evalMegaBlock c3IvSwapF2Ops rSw1.1 imSw1 []
  have hblkSw2 := coreIoExec_of_megaBlock 3 3 0x418 c3IvSwapF2Ops cert_ivSwapF2 rSw1.1 imSw1 []
    hpcSw1 hntSw1 hnpSw1 hldSw1 (by simp only [c3IvSwapF2Ops, mpC, mp0, mpI, mpL, mpS, exI, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, hspSw1, i64w (248 : Int64) 248#32, h248Loc, h248Stk,
                and_self])
  dsimp only at hblkSw2
  have hBAdd1 : w32 B + 1#32 = w32 (B + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  let imEnd := imSw1.writeWord ((sp + 248#32).extractLsb' 2 10) (w32 (B + 1))
  have himEnd : rSw2.2.1 = imEnd := by
    simp only [rSw2, c3IvSwapF2Ops, evC, ev0, exI, exL, exS, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspSw1,
        i64w (248 : Int64) 248#32, i64w (1 : Int64) 1#32, hBSw1, hBAdd1, imEnd]
  have hldEnd : MegaImemLoaded 3 imEnd := megaImemLoaded_writeWord_stack hldSw1 h248Stk
  have hpcSw2 : rSw2.1.pc = 0x41e#32 := by rw [evalMegaBlock_pc, hpcSw1]; decide
  have hntSw2 : rSw2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSw1
  have hnpSw2 : rSw2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSw1
  have h13Sw2 : getSReg rSw2.1 .x13 = w32 (B + 1) := by
    simp only [rSw2, c3IvSwapF2Ops, evC, ev0, exI, exL, exS, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspSw1,
        i64w (248 : Int64) 248#32, i64w (1 : Int64) 1#32, hBSw1, hBAdd1]
  have hspSw2 : getSReg rSw2.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvSwapF2Ops (by decide) rSw1.1 imSw1).trans hspSw1
  have h14Sw2 : getSReg rSw2.1 .x14 = gOr :=
    (c3_evalMegaBlock_preserves_reg .x14 c3IvSwapF2Ops (by decide) rSw1.1 imSw1).trans h14Sw1
  have h26Sw2 : getSReg rSw2.1 .x26 = uW :=
    (c3_evalMegaBlock_preserves_reg .x26 c3IvSwapF2Ops (by decide) rSw1.1 imSw1).trans h26Sw1
  have h27Sw2 : getSReg rSw2.1 .x27 = vW :=
    (c3_evalMegaBlock_preserves_reg .x27 c3IvSwapF2Ops (by decide) rSw1.1 imSw1).trans h27Sw1
  let rSw3 := evalMegaBlock c3IvSwapF3Ops rSw2.1 imEnd []
  have hblkSw3 := coreIoExec_of_megaBlock 3 4 0x41e c3IvSwapF3Ops cert_ivSwapF3 rSw2.1 imEnd []
    hpcSw2 hntSw2 hnpSw2 hldEnd (by simp [c3IvSwapF3Ops, mpC, mp0, mpB, mpI])
  dsimp only at hblkSw3
  have hpcSw3 : rSw3.1.pc = 0x426#32 := by rw [evalMegaBlock_pc, hpcSw2]; decide
  have hntSw3 : rSw3.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSw2
  have hnpSw3 : rSw3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSw2
  have hregSw3 : getSReg rSw3.1 .x2 = sp ∧ getSReg rSw3.1 .x8 = uW ∧
      getSReg rSw3.1 .x9 = vW ∧ getSReg rSw3.1 .x13 = w32 (B + 1) ∧
      getSReg rSw3.1 .x14 = 1#32 ∧ getSReg rSw3.1 .x27 = gOr := by
    simp only [rSw3, c3IvSwapF3Ops, evC, ev0, exB, exI, ebA, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
        c3iv2_getSReg_x0, BitVec.zero_add, hspSw2, h13Sw2, h14Sw2, h26Sw2, h27Sw2,
        i64w (1 : Int64) 1#32, and_self]
  have hagAll2 : imemAgreeOutside imF1 imEnd (sp.toNat / 4) (sp.toNat / 4 + 72) := by
    have hagSw : imemAgreeOutside imF2 imEnd (sp.toNat / 4 + 56) (sp.toNat / 4 + 63) := by
      have h224N : (sp + 224#32).toNat = sp.toNat + 224 := by
        rw [BitVec.toNat_add, show (224#32).toNat = 224 from rfl, Nat.mod_eq_of_lt (by lia)]
      have h228N : (sp + 228#32).toNat = sp.toNat + 228 := by
        rw [BitVec.toNat_add, show (228#32).toNat = 228 from rfl, Nat.mod_eq_of_lt (by lia)]
      have h248N : (sp + 248#32).toNat = sp.toNat + 248 := by
        rw [BitVec.toNat_add, show (248#32).toNat = 248 from rfl, Nat.mod_eq_of_lt (by lia)]
      have ha1 : imemAgreeOutside imF2 (imF2.writeWord ((sp + 224#32).extractLsb' 2 10) pFAlt)
          (sp.toNat / 4 + 56) (sp.toNat / 4 + 57) :=
        imemAgreeOutside_writeWord_addr (by rw [h224N]; lia) (by rw [h224N]; lia)
          (by rw [h224N]; lia)
      have ha2 : imemAgreeOutside (imF2.writeWord ((sp + 224#32).extractLsb' 2 10) pFAlt) imSw1
          (sp.toNat / 4 + 57) (sp.toNat / 4 + 58) :=
        imemAgreeOutside_writeWord_addr (by rw [h228N]; lia) (by rw [h228N]; lia)
          (by rw [h228N]; lia)
      have ha3 : imemAgreeOutside imSw1 imEnd (sp.toNat / 4 + 62) (sp.toNat / 4 + 63) :=
        imemAgreeOutside_writeWord_addr (by rw [h248N]; lia) (by rw [h248N]; lia)
          (by rw [h248N]; lia)
      exact imemAgreeOutside_trans (imemAgreeOutside_mono ha1 (Nat.le_refl _) (by lia))
        (imemAgreeOutside_trans (imemAgreeOutside_mono ha2 (by lia) (by lia))
          (imemAgreeOutside_mono ha3 (by lia) (Nat.le_refl _)))
    exact imemAgreeOutside_trans (imemAgreeOutside_mono hagF2 (Nat.le_refl _) (by lia))
      (imemAgreeOutside_mono hagSw (by lia) (by lia))
  have hhex2 : CoreIoExec 3 _ (fun c im => c = cF1 ∧ im = imF1)
      (fun c im => c = rSw3.1 ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 3 im) :=
    ((((((hblkF2P1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcF2P1 ▸ h.1, h.2.1⟩)).trans
      (hblkF2P2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexF2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexOr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkSw1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSw1 ▸ h.2.1⟩))) |>.trans
      (hblkSw2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEnd ▸ h.2.1⟩)) |>.trans hblkSw3
  refine ⟨_, rSw3.1, imEnd, gOr, ?_, hhex2, hpcSw3, hntSw3, hnpSw3, hldEnd,
    hregSw3.1, hregSw3.2.1, hregSw3.2.2.1, hregSw3.2.2.2.1, hregSw3.2.2.2.2.1,
    hregSw3.2.2.2.2.2, by rw [hgOrIff, hG1Int], hagAll2,
    fun off ho4 hge hle h224 h228 h248 => by
      dsimp only [imEnd, imSw1]
      rw [rw_writeWord_ne _ sp 248 off _ hsp4 (by decide) ho4 (by lia) (by lia) h248.symm,
        rw_writeWord_ne _ sp 228 off _ hsp4 (by decide) ho4 (by lia) (by lia) h228.symm,
        rw_writeWord_ne _ sp 224 off _ hsp4 (by decide) ho4 (by lia) (by lia) h224.symm]
      exact hagF2Slot off ho4 hge hle,
    fun p n hpLo hp4 hpHi => by
      dsimp only [imEnd, imSw1]
      rw [readWords_writeWord_outside _ sp p 248 n _ hsp4 (by decide) (by lia) hp4 (by lia)
        (Or.inr (by lia)),
        readWords_writeWord_outside _ sp p 228 n _ hsp4 (by decide) (by lia) hp4 (by lia)
          (Or.inr (by lia)),
        readWords_writeWord_outside _ sp p 224 n _ hsp4 (by decide) (by lia) hp4 (by lia)
          (Or.inr (by lia))]
      exact readWords_eq_of_agreeOutside hagF2 (by lia) hp4 (Or.inr (by lia)),
    by dsimp only [imEnd, imSw1]
       rw [rw_writeWord_ne _ sp 248 224 _ hsp4 (by decide) (by decide) (by lia) (by lia) (by
         decide),
         rw_writeWord_ne _ sp 228 224 _ hsp4 (by decide) (by decide) (by lia) (by lia)
           (by decide),
         WordMem.readWord_writeWord_same],
    by dsimp only [imEnd, imSw1]
       rw [rw_writeWord_ne _ sp 248 228 _ hsp4 (by decide) (by decide) (by lia) (by lia) (by
         decide),
         WordMem.readWord_writeWord_same],
    WordMem.readWord_writeWord_same ..,
    by have hr : readWords imEnd sp (nFg + 1) = osG1 := by
         dsimp only [imEnd, imSw1]
         rw [readWords_writeWord_outside _ sp sp 248 (nFg +
           1) _ hsp4 (by decide) (by lia) hsp4 (by lia) (Or.inr (by lia)),
           readWords_writeWord_outside _ sp sp 228 (nFg + 1) _ hsp4 (by decide) (by lia) hsp4
             (by lia) (Or.inr (by lia)),
           readWords_writeWord_outside _ sp sp 224 (nFg + 1) _ hsp4 (by decide) (by lia) hsp4
             (by lia) (Or.inr (by lia))]
         exact hrdG1
       rw [hr, hG1Int]⟩
  dsimp only [rF2P1, rSw1, rSw2, rSw3]
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3IvFg2Prep1Ops (by decide),
    c3_commProj_evalMegaBlock_free c3IvFg2Prep2Ops (by decide),
    show commProj [(0x3fe#32, .pure)] = [] from rfl, hcmF2, hcmOr,
    c3_commProj_evalMegaBlock_free c3IvSwapF1Ops (by decide),
    c3_commProj_evalMegaBlock_free c3IvSwapF2Ops (by decide),
    c3_commProj_evalMegaBlock_free c3IvSwapF3Ops (by decide), List.nil_append]

theorem c3_iv_fg_stage_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg nDe : Nat) (pF pFAlt pD pDAlt : W32) (eta : Int)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB20 : B < 20)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hinv : IvLoopInv sp0 dstPtr ra mode x0 im0 B nFg pF pFAlt pD pDAlt eta nDe)
    (hpc : c0.pc = 0x3d0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
    let M : Nat := if mode = 0#32 then n256 else p256
    let (_, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
    ∃ (stEnd : DivstepMatState), ∃ tr c1 im1 gOr,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x426#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      (getSReg c1 .x8).toInt = stEnd.u ∧ (getSReg c1 .x9).toInt = stEnd.v ∧
      getSReg c1 .x13 = w32 (B + 1) ∧ getSReg c1 .x14 = 1#32 ∧ getSReg c1 .x27 = gOr ∧
      (gOr = 0#32 ↔ stEnd.g = 0) ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 72) ∧
      im1.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im1.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      (im1.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = stEnd.eta ∧
      im1.readWord ((sp + 224#32).extractLsb' 2 10) = pFAlt ∧
      im1.readWord ((sp + 228#32).extractLsb' 2 10) = pF ∧
      im1.readWord ((sp + 232#32).extractLsb' 2 10) = pD ∧
      im1.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im1.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg ∧
      im1.readWord ((sp + 248#32).extractLsb' 2 10) = w32 (B + 1) ∧
      (im1.readWord ((sp + 252#32).extractLsb' 2 10)).toInt = stEnd.q ∧
      (im1.readWord ((sp + 256#32).extractLsb' 2 10)).toInt = stEnd.r ∧
      im1.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe ∧
      im1.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im1.readWord ((sp + 268#32).extractLsb' 2 10) = mode ∧
      readWords im1 pD 8 = readWords im0 pD 8 ∧
      readWords im1 pDAlt 8 = readWords im0 pDAlt 8 ∧
      readWords im1 (sp + 172#32) 8 = readWords im0 (sp + 172#32) 8 ∧
      words32Int (readWords im1 pFAlt (nFg + 1)) = stEnd.f ∧
      words32Int (readWords im1 sp (nFg + 1)) = stEnd.g ∧
      stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      stEnd.eta.natAbs ≤ 60 * (B + 1) + 1 ∧
      stEnd.f % 2 = 1 ∧
      stEnd.u.natAbs + stEnd.v.natAbs ≤ 2 ^ 30 ∧
      stEnd.q.natAbs + stEnd.r.natAbs ≤ 2 ^ 30 ∧
      stEnd.u * fB + stEnd.v * gB = 2 ^ 30 * stEnd.f ∧
      stEnd.q * fB + stEnd.r * gB = 2 ^ 30 * stEnd.g ∧
      (let (d1, f1, g1, _) := divstep2Iter (30 * (B + 1)) 1 (M : Int) (x0 : Int)
       d1 = -(2 * stEnd.eta + 1) ∧ f1 = stEnd.f ∧ g1 = stEnd.g) := by
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  dsimp only
  rw [← hspDef] at hsp ⊢
  have hspN : sp.toNat = sp0.toNat - 288 := by
    have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
    rw [hspDef, BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hspLo' : megaImageBytes 3 ≤ sp.toNat := by
    rw [hspN]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤
      0x160) _) hspLo)
  have hspHi' : sp.toNat + 288 ≤ 0x1000 := by lia
  have hspC : c3IvSp sp0 = sp := hspDef.symm
  have hinvHf := hinv.hfPair; rw [hspC] at hinvHf
  have hinvHd := hinv.hdPair; rw [hspC] at hinvHd
  have hpFProps : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hinvHf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDProps : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108) := by
    rcases hinvHd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hBufBnds : (sp.toNat + 36 ≤ pD.toNat ∧ pD.toNat % 4 = 0 ∧
    pD.toNat + 4 * 8 ≤ sp.toNat + 224) ∧
      (sp.toNat + 36 ≤ pDAlt.toNat ∧ pDAlt.toNat % 4 = 0 ∧ pDAlt.toNat + 4 * 8 ≤ sp.toNat + 224) ∧
      (sp.toNat + 36 ≤ (sp + 172#32).toNat ∧ (sp + 172#32).toNat % 4 = 0 ∧
        (sp + 172#32).toNat + 4 * 8 ≤ sp.toNat + 224) ∧
      (sp.toNat + 36 ≤ pFAlt.toNat ∧ pFAlt.toNat % 4 = 0 ∧
        pFAlt.toNat + 4 * (nFg + 1) ≤ sp.toNat + 224) := by
    have h172N : (sp + 172#32).toNat = sp.toNat + 172 := by
      rw [BitVec.toNat_add, show (172#32).toNat = 172 from rfl, Nat.mod_eq_of_lt (by lia)]
    have := hinv.hnFg8
    exact ⟨⟨by lia, by lia, by lia⟩, ⟨by lia, by lia, by lia⟩,
      ⟨by lia, by lia, by lia⟩, ⟨by lia, by lia, by lia⟩⟩
  have hp1 := c3_iv_fg_stage_part1_exec c0 im0 sp0 dstPtr ra mode x0 B nFg nDe pF pFAlt pD pDAlt
    eta hmode hB20 hspLo hsp4 hspHi hinv hpc hnt hnp hld (hspDef ▸ hsp)
  dsimp only at hp1
  rw [← hspDef] at hp1
  rcases hBiter : divstep2Iter (30 * B) 1 ((if mode =
    0#32 then n256 else p256 : Nat) : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
  dsimp only
  rw [hBiter] at hp1
  let stEnd := divstepMatRun 30 { eta := eta, f := fB, g := gB, u := 1, v := 0, q := 0, r := 1 }
  rcases hp1 with ⟨tr1, cF1, imF1, uW, vW, qW, rW, hcm1, hex1, hpcF1, hntF1, hnpF1, hldF1,
    hspF1, h8F1, h9F1, huW, hvW, hqW, hrW, hag1, hra1, hdst1, heta1, hpf1, hpfa1, hpd1, hpda1,
    hnfg1, hB1, hqRd1, hrRd1, hnde1, hmodPtr1, hmode1, hpDRd1, hpDAltRd1, h172Rd1,
    hfRd1, hgRd1, hF1Int, hf1Bnd, hg1Bnd, hetaB1, hfOdd1, huvB, hqrB, huf, hqg, hB1Eq⟩
  have hIt := hinv.hiter; dsimp only at hIt; rw [hBiter, hspC] at hIt
  obtain ⟨tr2, c1, im1, gOr, hcm2, hex2, hpc1, hnt1, hnp1, hld1, hsp1, h81, h91, h131, h141,
    h271, hgOrIff, hag2, hagSlot2, hagBuf2, hpf2, hpfa2, hB2, hG1Int⟩ :=
    c3_iv_fg_stage_part2_exec cF1 imF1 sp pF pFAlt uW vW qW rW B nFg fB gB stEnd.g
      hB20 hinv.hnFg1 hinv.hnFg8 hspLo' hsp4' hspHi' hinvHf
      (by rw [hfRd1]; exact hIt.2.2.1) (by rw [hgRd1]; exact hIt.2.2.2.1)
      (by rw [hqW, hrW]; exact hqrB) (by rw [hqW, hrW]; exact hqg) hg1Bnd
      hpf1 hpfa1 hnfg1 hB1 hqRd1 hrRd1 hpcF1 hntF1 hnpF1 hldF1 hspF1 h8F1 h9F1
  refine ⟨stEnd, tr1 ++ tr2, c1, im1, gOr, by rw [commProj_append, hcm1, hcm2]; rfl,
    (hex1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hex2,
    hpc1, hnt1, hnp1, hld1, hsp1, by rw [h81]; exact huW, by rw [h91]; exact hvW,
    h131, h141, h271, hgOrIff, imemAgreeOutside_trans hag1 hag2,
    (hagSlot2 208 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hra1,
    (hagSlot2 216 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hdst1,
    (by rw [hagSlot2 220 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact heta1),
    hpf2, hpfa2,
    (hagSlot2 232 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hpd1,
    (hagSlot2 236 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hpda1,
    (hagSlot2 240 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hnfg1,
    hB2,
    (by rw [hagSlot2 252 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hqRd1]
        exact hqW),
    (by rw [hagSlot2 256 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hrRd1]
        exact hrW),
    (hagSlot2 260 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hnde1,
    (hagSlot2 264 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hmodPtr1,
    (hagSlot2 268 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hmode1,
    (hagBuf2 pD 8 hBufBnds.1.1 hBufBnds.1.2.1 hBufBnds.1.2.2).trans hpDRd1,
    (hagBuf2 pDAlt 8 hBufBnds.2.1.1 hBufBnds.2.1.2.1 hBufBnds.2.1.2.2).trans hpDAltRd1,
    (hagBuf2 (sp + 172#32) 8 hBufBnds.2.2.1.1 hBufBnds.2.2.1.2.1 hBufBnds.2.2.1.2.2).trans h172Rd1,
    (by rw [hagBuf2 pFAlt (nFg + 1) hBufBnds.2.2.2.1 hBufBnds.2.2.2.2.1 hBufBnds.2.2.2.2.2]
        exact hF1Int),
    hG1Int, hf1Bnd, hg1Bnd, hetaB1, hfOdd1, huvB, hqrB, huf, hqg, hB1Eq⟩

/-! ## 4. Batch Loop (`0x3d0..0x594`) & Main Unified Inverter (`0x37c..0x594`) -/

theorem readWords_take_prefix (im : Imem) (p : W32) (n k : Nat) (hkn : k ≤ n)
    (hpHi : p.toNat + 4 * n ≤ 0x1000) :
    readWords im p k = (readWords im p n).take k := by
  have h := readWords_append im p k (n - k) (by lia)
  rw [show k + (n - k) = n by lia] at h
  have h1 := congrArg (List.take k) h
  rw [List.take_left' (readWords_length ..)] at h1
  exact h1.symm

theorem c3iv_unred_early_done_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg nDe : Nat) (pF pD pDAlt : W32) (f1 : Int) (dsNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hnDe1 : 1 ≤ nDe) (hnDe6 : nDe ≤ 6)
    (hx1 : 1 ≤ x0) (hxM : x0 < if mode = 0#32 then n256 else p256)
    (hfUnit : f1 = 1 ∨ f1 = -1)
    (hdsL : dsNew.length = nDe + 1)
    (hdMod : (words32Int dsNew * (x0 : Int)) % ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hmem : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      (pF = sp + 36#32 ∨ pF = sp + 72#32) ∧
      ((pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32)) ∧
      readWords im0 pDAlt (nDe + 1) = dsNew ∧
      words32Int (readWords im0 pF (nFg + 1)) = f1 ∧
      im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im0.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      im0.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe ∧
      im0.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hpc : c0.pc = 0x524#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        im1.readWord w = im0.readWord w) ∧
      os.length = 8 ∧ readWords im1 dstPtr 8 = os ∧
      (if mode = 0#32 then
         words32Nat os = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * x0) % p256 = 2 ^ 600 % p256) := by
  have _ := hnFg1
  have _ := hnDe1
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  rw [← hspDef] at hsp hmem
  have hspN : sp.toNat = sp0.toNat - 288 := by
    have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
    rw [hspDef, BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hspLo' : megaImageBytes 3 ≤ sp.toNat := by
    rw [hspN]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤
      0x160) _) hspLo)
  have hspHi' : sp.toNat + 288 ≤ 0x1000 := by lia
  rcases hmem with ⟨hpFC, hpDC, hdRd, hfInt, hraRd, hdstRd, hpfRd, hpdaRd, hBRd, hndeRd, hmodPtrRd,
    hmodeRd⟩
  have hpFN : pF.toNat = sp.toNat + 36 ∨ pF.toNat = sp.toNat + 72 := by
    rcases hpFC with rfl | rfl
    · left; rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDAN : pDAlt.toNat = sp.toNat + 140 ∨ pDAlt.toNat = sp.toNat + 108 := by
    rcases hpDC with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · left; rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h236Loc : isLocalWordAddr (sp + 236#32) :=
    c3iv_addr_local sp 236 hspLo' hsp4' (by decide) (by lia)
  have h260Loc : isLocalWordAddr (sp + 260#32) :=
    c3iv_addr_local sp 260 hspLo' hsp4' (by decide) (by lia)
  have h264Loc : isLocalWordAddr (sp + 264#32) :=
    c3iv_addr_local sp 264 hspLo' hsp4' (by decide) (by lia)
  let M : Nat := if mode = 0#32 then n256 else p256
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have hmsVal : words32Nat ms = M := by
    rcases hmode with rfl | rfl
    · simpa [ms, M] using words32Nat_constN
    · simpa [ms, M] using words32Nat_constP
  have hmsRd : readWords im0 pM 8 = ms := by
    rcases hmode with rfl | rfl; exact c3_rodata_const_N hld; exact c3_rodata_const_P hld
  let rP := evalMegaBlock c3IvUnredDoneOps c0 im0 []
  have hblkP := coreIoExec_of_megaBlock 3 4 0x524 c3IvUnredDoneOps cert_ivUnredDone c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvUnredDoneOps, mpC, mp0, mpI, mpL, exI, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp,
                i64w (236 : Int64) 236#32, i64w (260 : Int64) 260#32,
                i64w (264 : Int64) 264#32, h236Loc, h260Loc, h264Loc, and_self])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0x530#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hnde1 : w32 nDe + 1#32 = w32 (nDe + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hregP : getSReg rP.1 .x2 = sp ∧ getSReg rP.1 .x10 = pDAlt ∧
      getSReg rP.1 .x11 = w32 (nDe + 1) ∧ getSReg rP.1 .x12 = pM := by
    simp only [rP, c3IvUnredDoneOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, hsp, i64w (236 : Int64) 236#32,
        i64w (260 : Int64) 260#32, i64w (264 : Int64) 264#32, i64w (1 : Int64) 1#32,
        hpdaRd, hndeRd, hnde1, hmodPtrRd, pM, and_self]
  have hjPr := coreIoExec_jal_tgt 3 0x530 .x1 312 2 0x668#32 0x532#32 cert_ivJUnredProm
    (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
  let cJPr := { setSReg rP.1 .x1 0x532#32 with pc := 0x668#32 }
  have hRangeD : -(words32Nat ms : Int) ≤ words32Int dsNew ∧
    words32Int dsNew < (words32Nat ms : Int) := by
    have hb := c3iv_words32Int_bound_of_len_le7 dsNew (by lia)
    have hbig : (2 ^ 223 : Int) ≤ (words32Nat ms : Int) :=
      by rw [hmsVal]; rcases hmode with rfl | rfl <;> decide
    lia
  have hmLt : words32Nat ms < 2 ^ 256 := by rw [hmsVal]; rcases hmode with rfl | rfl <;> decide
  have hpMDisj : pM.toNat + 32 ≤ pDAlt.toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    lia
  have hpDAltLo : megaImageBytes 3 ≤ pDAlt.toNat :=
    Nat.le_trans hspLo' (by clear hdMod hRangeD hmLt hmsVal; lia)
  have hpFLo : megaImageBytes 3 ≤ pF.toNat :=
    Nat.le_trans hspLo' (by clear hdMod hRangeD hmLt hmsVal; lia)
  obtain ⟨trPr, cPr, imPr, hcmPr, hexPr, hpcPr, hntPr, hnpPr, hldPr, hagPr, hrdPr, htgtLt, hspPr, _,
    _⟩ :=
    c3_promote_signed_to_mod_exec cJPr im0 pDAlt pM 0x532#32 (nDe + 1) (by lia) (by lia)
      dsNew ms hdsL hmsL hRangeD hmLt rfl
      (by simp only [cJPr, setSReg_trapped, hntP])
      (by simp only [cJPr, setSReg_pendingWb, hnpP]) hld
      (by simp only [cJPr, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPr, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregP.2.1])
      (by simp only [cJPr, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregP.2.2.1])
      (by simp only [cJPr, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregP.2.2.2])
      hpDAltLo (by clear hdMod hRangeD hmLt hmsVal; lia)
        (by clear hdMod hRangeD hmLt hmsVal; lia) hdRd
      (by rcases hmode with rfl | rfl <;> decide) (by rcases hmode with rfl | rfl <;> decide)
      hmsRd (Or.inr hpMDisj)
  have hspPr' : getSReg cPr .x2 = sp := by
    rw [hspPr]; simp only [cJPr, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregP.1]
  have hpdaPr : imPr.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt := by
    rw [hagPr _ (Or.inr (by rw [sp_slot_idx sp 236 hsp4' (by decide) (by lia)]; lia)), hpdaRd]
  let rLd := evalMegaBlock c3IvUnredLdA0Ops cPr imPr []
  have hblkLd := coreIoExec_of_megaBlock 3 1 0x532 c3IvUnredLdA0Ops cert_ivUnredLdA0 cPr imPr []
    hpcPr hntPr hnpPr hldPr (by
      simp only [c3IvUnredLdA0Ops, mpC, mp0, mpL, hspPr', i64w (236 : Int64) 236#32,
                h236Loc, and_self])
  dsimp only at hblkLd
  have hpcLd : rLd.1.pc = 0x534#32 := by rw [evalMegaBlock_pc, hpcPr]; decide
  have hntLd : rLd.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPr
  have hnpLd : rLd.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPr
  have h10Ld : getSReg rLd.1 .x10 = pDAlt := by
    simp only [rLd, c3IvUnredLdA0Ops, evC, ev0, exL, getSReg_with_pc,
        getSReg_setSReg_same _ hw10, hspPr', i64w (236 : Int64) 236#32, hpdaPr]
  have hspLd : getSReg rLd.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvUnredLdA0Ops (by decide) cPr imPr).trans hspPr'
  have hjEx := coreIoExec_jal_tgt 3 0x534 .x0 12 2 0x540#32 0x536#32 cert_ivJSignScale
    (by decide) (by decide) (by decide) rLd.1 imPr hpcLd hntLd hnpLd hldPr
  let tgt : Nat := if words32Int dsNew <
    0 then (words32Int dsNew + words32Nat ms).toNat else (words32Int dsNew).toNat
  have htgtLtM : tgt < M := by rw [← hmsVal]; exact htgtLt
  have hdsVal : words32Nat (natToWords32 8 tgt) = tgt := by
    rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans htgtLt hmLt)]
  have htgtMod : ((tgt : Int) * (x0 : Int)) % (M : Int) = (2 ^ (30 * B) * f1) % (M : Int) := by
    have h1 : (tgt : Int) % (M : Int) = words32Int dsNew % (M : Int) := by
      dsimp only [tgt]
      by_cases hneg : words32Int dsNew < 0
      · have hnn : 0 ≤ words32Int dsNew + (words32Nat ms : Int) :=
          c3iv2_add_nonneg_of_neg_le hRangeD.1
        rw [ite_eq_left hneg, Int.toNat_of_nonneg hnn, hmsVal, Int.add_emod_right]
      · rw [ite_eq_right hneg, Int.toNat_of_nonneg (Int.not_lt.mp hneg)]
    rw [Int.mul_emod, h1, ← Int.mul_emod]; exact hdMod
  have hf0Pr : (imPr.readWord (pF.extractLsb' 2 10)).toInt = f1 := by
    have hne : readWords im0 pF (nFg + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [readWords_length] at this
    have hhd : (readWords im0 pF (nFg + 1)).head hne = im0.readWord (pF.extractLsb' 2 10) := by
      have h := readWords_cons im0 pF nFg (by lia); simp [h]
    have h0 := c3iv_words32Int_head_of_unit _ hne hfUnit hfInt
    rw [hhd] at h0
    have hidx : (pF.extractLsb' 2 10).toNat = pF.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
    rw [hagPr _ (Or.inl (by lia)), h0]
  have hagLocPr : ∀ off, off % 4 = 0 → 208 ≤ off → off ≤ 268 →
      imPr.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 h1 h2 =>
    hagPr _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia))
  obtain ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, hpresEx,
    hosL, hrdEx, hspecEx⟩ :=
    c3_iv_exit_exec { rLd.1 with pc := 0x540#32 } imPr sp0 dstPtr pDAlt pF ra mode B hB1 hB20
      hmode x0 hx1 hxM (natToWords32 8 tgt) (natToWords32_length ..) (by rw [hdsVal]; exact htgtLtM)
      f1 hfUnit (by rw [hdsVal]; exact htgtMod) hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj
      (by dsimp only; rw [← hspDef]
          exact ⟨by clear hdMod htgtMod hRangeD hmLt hmsVal; lia,
            by clear hdMod htgtMod hRangeD hmLt hmsVal; lia,
            by clear hdMod htgtMod hRangeD hmLt hmsVal; lia, hrdPr, hpFLo,
            by clear hdMod htgtMod hRangeD hmLt hmsVal; lia,
            by clear hdMod htgtMod hRangeD hmLt hmsVal; lia, hf0Pr,
            (hagLocPr 208 (by decide) (by decide) (by decide)).trans hraRd,
            (hagLocPr 216 (by decide) (by decide) (by decide)).trans hdstRd,
            (hagLocPr 224 (by decide) (by decide) (by decide)).trans hpfRd,
            (hagLocPr 248 (by decide) (by decide) (by decide)).trans hBRd,
            (hagLocPr 264 (by decide) (by decide) (by decide)).trans hmodPtrRd,
            (hagLocPr 268 (by decide) (by decide) (by decide)).trans hmodeRd⟩)
      hraEv rfl hntLd hnpLd hldPr (by rw [getSReg_with_pc, ← hspDef]; exact hspLd)
      (by rw [getSReg_with_pc]; exact h10Ld)
  refine ⟨_, cEx, imEnd, os, ?_,
    (((((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkLd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjEx.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexEx,
    hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, ?_, hosL, hrdEx, hspecEx⟩
  · simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvUnredDoneOps (by decide),
      show commProj [(0x530#32, .pure)] = [] from rfl, hcmPr,
      c3_commProj_evalMegaBlock_free c3IvUnredLdA0Ops (by decide),
      show commProj [(0x534#32, .pure)] = [] from rfl, hcmEx, List.nil_append]
  · intro w hw1 hw2
    rw [hpresEx w hw1 hw2, hagPr w (by
      rcases hw1 with h | h; exact Or.inl (by lia); exact Or.inr (by lia))]

theorem c3iv_mod_early_done_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg : Nat) (pF pD pDAlt : W32) (f1 : Int) (dsNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hx1 : 1 ≤ x0) (hxM : x0 < if mode = 0#32 then n256 else p256)
    (hfUnit : f1 = 1 ∨ f1 = -1)
    (hdsL : dsNew.length = 8)
    (hdMod : ((words32Nat dsNew : Int) * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hmem : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      (pF = sp + 36#32 ∨ pF = sp + 72#32) ∧
      ((pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32)) ∧
      readWords im0 pDAlt 8 = dsNew ∧
      words32Int (readWords im0 pF (nFg + 1)) = f1 ∧
      im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im0.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      im0.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hpc : c0.pc = 0x536#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        im1.readWord w = im0.readWord w) ∧
      os.length = 8 ∧ readWords im1 dstPtr 8 = os ∧
      (if mode = 0#32 then
         words32Nat os = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * x0) % p256 = 2 ^ 600 % p256) := by
  have _ := hnFg1
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  rw [← hspDef] at hsp hmem
  have hspN : sp.toNat = sp0.toNat - 288 := by
    have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
    rw [hspDef, BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hspLo' : megaImageBytes 3 ≤ sp.toNat := by
    rw [hspN]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤
      0x160) _) hspLo)
  have hspHi' : sp.toNat + 288 ≤ 0x1000 := by lia
  rcases hmem with ⟨hpFC, hpDC, hdRd, hfInt, hraRd, hdstRd, hpfRd, hpdaRd, hBRd, hmodPtrRd, hmodeRd⟩
  have hpFN : pF.toNat = sp.toNat + 36 ∨ pF.toNat = sp.toNat + 72 := by
    rcases hpFC with rfl | rfl
    · left; rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDAN : pDAlt.toNat = sp.toNat + 140 ∨ pDAlt.toNat = sp.toNat + 108 := by
    rcases hpDC with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · left; rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h236Loc : isLocalWordAddr (sp + 236#32) :=
    c3iv_addr_local sp 236 hspLo' hsp4' (by decide) (by lia)
  have h264Loc : isLocalWordAddr (sp + 264#32) :=
    c3iv_addr_local sp 264 hspLo' hsp4' (by decide) (by lia)
  let M : Nat := if mode = 0#32 then n256 else p256
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have hmsVal : words32Nat ms = M := by
    rcases hmode with rfl | rfl
    · simpa [ms, M] using words32Nat_constN
    · simpa [ms, M] using words32Nat_constP
  have hmsRd : readWords im0 pM 8 = ms := by
    rcases hmode with rfl | rfl; exact c3_rodata_const_N hld; exact c3_rodata_const_P hld
  let rP := evalMegaBlock c3IvModDoneOps c0 im0 []
  have hblkP := coreIoExec_of_megaBlock 3 2 0x536 c3IvModDoneOps cert_ivModDone c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvModDoneOps, mpC, mp0, mpL, exL, getSReg_with_pc,
                getSReg_setSReg_ite _ hw8, reduceCtorEq, ↓reduceIte, hsp,
                i64w (236 : Int64) 236#32, i64w (264 : Int64) 264#32, h236Loc,
                h264Loc, and_self])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0x53c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregP : getSReg rP.1 .x2 = sp ∧ getSReg rP.1 .x8 = pDAlt ∧ getSReg rP.1 .x12 = pM := by
    simp only [rP, c3IvModDoneOps, evC, ev0, exL, getSReg_with_pc,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hsp, i64w (236 : Int64) 236#32, i64w (264 : Int64) 264#32, hpdaRd, hmodPtrRd, pM,
        and_self]
  have hjRd := coreIoExec_jal_tgt 3 0x53c .x1 (-728) 2 0x264#32 0x53e#32 cert_ivJModRed
    (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
  let cJRd := { setSReg rP.1 .x1 0x53e#32 with pc := 0x264#32 }
  have hpMDisj : pM.toNat + 32 ≤ pDAlt.toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    lia
  have hpDAltLo : megaImageBytes 3 ≤ pDAlt.toNat :=
    Nat.le_trans hspLo' (by clear hdMod hmsVal; lia)
  have hpFLo : megaImageBytes 3 ≤ pF.toNat :=
    Nat.le_trans hspLo' (by clear hdMod hmsVal; lia)
  obtain ⟨trRd, cRd, imRd, hcmRd, hexRd, hpcRd, hntRd, hnpRd, hldRd, hagRd, hrdRd, hspRd, h8Rd⟩ :=
    c3_red_once_exec cJRd im0 pDAlt pM 0x53e#32 dsNew ms hdsL hmsL hpDAltLo
      (by clear hdMod hmsVal; lia) (by clear hdMod hmsVal; lia)
      hdRd (by rcases hmode with rfl | rfl <;> decide) (by rcases hmode with rfl | rfl <;> decide)
      hmsRd (Or.inr (Or.inr hpMDisj)) rfl
      (by simp only [cJRd, setSReg_trapped, hntP])
      (by simp only [cJRd, setSReg_pendingWb, hnpP]) hld
      (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregP.2.1])
      (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregP.2.2])
      (by simp only [cJRd, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspRd' : getSReg cRd .x2 = sp := by
    rw [hspRd]; simp only [cJRd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregP.1]
  let rMv := evalMegaBlock c3IvModMvA0Ops cRd imRd []
  have hblkMv := coreIoExec_of_megaBlock 3 1 0x53e c3IvModMvA0Ops cert_ivModMvA0 cRd imRd []
    hpcRd hntRd hnpRd hldRd (by simp [c3IvModMvA0Ops, mpC, mp0, mpB])
  dsimp only at hblkMv
  have hpcMv : rMv.1.pc = 0x540#32 := by rw [evalMegaBlock_pc, hpcRd]; decide
  have hntMv : rMv.1.trapped = false := (evalMegaBlock_trapped ..).trans hntRd
  have hnpMv : rMv.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpRd
  have h10Mv : getSReg rMv.1 .x10 = pDAlt := by
    simp only [rMv, c3IvModMvA0Ops, evC, ev0, exB, ebA, getSReg_with_pc,
        getSReg_setSReg_same _ hw10, c3iv2_getSReg_x0, BitVec.zero_add, h8Rd]
  have hspMv : getSReg rMv.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvModMvA0Ops (by decide) cRd imRd).trans hspRd'
  let dsRed := if words32Nat dsNew < M then dsNew else natToWords32 8 (words32Nat dsNew - M)
  have hds256 : words32Nat dsNew < 2 ^ 256 := words32Nat_lt_pow256 hdsL
  have h2M : 2 ^ 256 < 2 * M := by rcases hmode with rfl | rfl <;> decide
  have hM256 : M < 2 ^ 256 := by rcases hmode with rfl | rfl <;> decide
  have hdsRedP : dsRed.length = 8 ∧ words32Nat dsRed < M ∧
      ((words32Nat dsRed : Int) * (x0 : Int)) % (M : Int) = (2 ^ (30 * B) * f1) % (M : Int) := by
    dsimp only [dsRed]
    by_cases hlt : words32Nat dsNew < M
    · rw [ite_eq_left hlt]; exact ⟨hdsL, hlt, hdMod⟩
    · rw [ite_eq_right hlt]
      have hv : words32Nat (natToWords32 8 (words32Nat dsNew - M)) = words32Nat dsNew - M := by
        rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (by lia)]
      refine ⟨natToWords32_length .., by rw [hv]; lia, ?_⟩
      rw [hv, Int.natCast_sub (by lia)]
      have heq : ((words32Nat dsNew : Int) - (M : Int)) * (x0 : Int) =
          (words32Nat dsNew : Int) * (x0 : Int) + (-(x0 : Int)) * (M : Int) := by grobner
      rw [heq, Int.add_mul_emod_self_right]; exact hdMod
  have hf0Rd : (imRd.readWord (pF.extractLsb' 2 10)).toInt = f1 := by
    have hne : readWords im0 pF (nFg + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [readWords_length] at this
    have hhd : (readWords im0 pF (nFg + 1)).head hne = im0.readWord (pF.extractLsb' 2 10) := by
      have h := readWords_cons im0 pF nFg (by lia); simp [h]
    have h0 := c3iv_words32Int_head_of_unit _ hne hfUnit hfInt
    rw [hhd] at h0
    have hidx : (pF.extractLsb' 2 10).toNat = pF.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
    rw [hagRd _ (Or.inl (by lia)), h0]
  have hagLocRd : ∀ off, off % 4 = 0 → 208 ≤ off → off ≤ 268 →
      imRd.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 h1 h2 =>
    hagRd _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia))
  obtain ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, hpresEx,
    hosL, hrdEx, hspecEx⟩ :=
    c3_iv_exit_exec rMv.1 imRd sp0 dstPtr pDAlt pF ra mode B hB1 hB20 hmode x0 hx1 hxM dsRed
      hdsRedP.1 hdsRedP.2.1 f1 hfUnit hdsRedP.2.2 hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj
      (by dsimp only; rw [← hspDef]
          exact ⟨by clear hdMod hdsRedP hmsVal; lia,
            by clear hdMod hdsRedP hmsVal; lia,
            by clear hdMod hdsRedP hmsVal; lia, by rw [hmsVal] at hrdRd; exact hrdRd,
            hpFLo, by clear hdMod hdsRedP hmsVal; lia,
            by clear hdMod hdsRedP hmsVal; lia, hf0Rd,
            (hagLocRd 208 (by decide) (by decide) (by decide)).trans hraRd,
            (hagLocRd 216 (by decide) (by decide) (by decide)).trans hdstRd,
            (hagLocRd 224 (by decide) (by decide) (by decide)).trans hpfRd,
            (hagLocRd 248 (by decide) (by decide) (by decide)).trans hBRd,
            (hagLocRd 264 (by decide) (by decide) (by decide)).trans hmodPtrRd,
            (hagLocRd 268 (by decide) (by decide) (by decide)).trans hmodeRd⟩)
      hraEv hpcMv hntMv hnpMv hldRd (by rw [← hspDef]; exact hspMv) h10Mv
  refine ⟨_, cEx, imEnd, os, ?_,
    ((((hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjRd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexRd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkMv.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexEx,
    hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, ?_, hosL, hrdEx, hspecEx⟩
  · simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvModDoneOps (by decide),
      show commProj [(0x53c#32, .pure)] = [] from rfl, hcmRd,
      c3_commProj_evalMegaBlock_free c3IvModMvA0Ops (by decide), hcmEx, List.nil_append]
  · intro w hw1 hw2
    rw [hpresEx w hw1 hw2, hagRd w (by
      rcases hw1 with h | h; exact Or.inl (by lia); exact Or.inr (by lia))]
end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
