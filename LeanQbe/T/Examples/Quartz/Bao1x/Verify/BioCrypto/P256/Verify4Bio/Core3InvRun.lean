/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3Inv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvUnred

/-!
# Core 3 Unified Inverter Main Loop & Entry (`P256.Verify4Bio.Core3InvRun`)

Completes `c3_inv_var_unified_exec` (`0x37c..0x594`) by composing `Core3Inv` (`c3_iv_fg_stage_exec`,
`c3iv_unred_early_done_exec`, `c3iv_mod_early_done_exec`, `c3iv_de_unred_cont_exec`) and
`Core3InvHelpers` (`c3_iv_trim_loop_exec`).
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

/-! ## 1. Small Context-Isolated Arithmetic, Frame, & Block Helpers -/

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem mpS {cid s b o c p} :
    MegaMiniPre cid (.sw s b o) c p =
      isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32) := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exA {d s v sz c im p} :
    execMegaMini (.imm .addi d s v) sz c im p =
      ({ setSReg c d (getSReg c s + v.toBitVec.setWidth 32) with pc := c.pc + w32 sz },
       im, p, .pure) := rfl
private theorem exU {d v sz c im p} :
    execMegaMini (.imm .auipc d .x0 v) sz c im p =
      ({ setSReg c d (c.pc + (v.toBitVec.setWidth 32 <<< 12)) with pc := c.pc + w32 sz },
       im, p, .pure) := rfl
private theorem exS {s b o sz c im p} :
    execMegaMini (.sw s b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c s),
       p, .pure) := rfl

private theorem c3ivr_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem readWords_one_write (im : Imem) (p v : W32) (hpHi : p.toNat + 4 ≤ 0x1000) :
    readWords (im.writeWord (p.extractLsb' 2 10) v) p 1 = [v] := by
  rw [readWords_cons _ p 0 (by lia)]
  exact congrArg (· :: []) (WordMem.readWord_writeWord_same ..)

private theorem lt_pow_of_lt_pow256 {n k : Nat} (h : n < 2 ^ 256) (hk : 256 < k) : n < 2 ^ k :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) hk)

private theorem br_drop_post {cid : CoreId} {pc : W32} {c0 c1 : CSt} {im0 : Imem}
    (h : CoreIoExec cid [(pc, .pure)] (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im)) :
    CoreIoExec cid [(pc, .pure)] (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0) :=
  h.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)

private theorem sp_props {sp0 sp : W32} (hspC : sp = c3IvSp sp0)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000) :
    sp.toNat = sp0.toNat - 288 ∧ sp.toNat % 4 = 0 ∧
    megaImageBytes 3 ≤ sp.toNat ∧ sp.toNat + 288 ≤ 0x1000 ∧ 288 ≤ sp0.toNat := by
  have hm : ((-288 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 288 := by decide
  have hN : sp.toNat = sp0.toNat - 288 := by
    rw [hspC]
    unfold c3IvSp
    rw [BitVec.toNat_add, hm]
    have heq : sp0.toNat + (2 ^ 32 - 288) = (sp0.toNat - 288) + 2 ^ 32 := by lia
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hlo : megaImageBytes 3 ≤ sp.toNat := by
    rw [hN]
    exact Nat.le_sub_of_add_le
      (Nat.le_trans (Nat.add_le_add_left (by decide : 288 ≤ 0x160) _) hspLo)
  have h288 : 288 ≤ sp0.toNat :=
    Nat.le_trans (by decide : 288 ≤ megaImageBytes 3 + 0x160) hspLo
  exact ⟨hN, by lia, hlo, by lia, h288⟩

private theorem sp_add_toNat {sp : W32} {off : Nat} (hhi : sp.toNat + 288 ≤ 0x1000)
    (ho : off ≤ 288) : (sp + w32 off).toNat = sp.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia),
    Nat.mod_eq_of_lt (by lia)]

private theorem pair_toNat {sp p1 p2 : W32} {a b : Nat}
    (hhi : sp.toNat + 288 ≤ 0x1000) (ha : a ≤ 288) (hb : b ≤ 288)
    (hp : (p1 = sp + w32 a ∧ p2 = sp + w32 b) ∨ (p1 = sp + w32 b ∧ p2 = sp + w32 a)) :
    (p1.toNat = sp.toNat + a ∧ p2.toNat = sp.toNat + b) ∨
    (p1.toNat = sp.toNat + b ∧ p2.toNat = sp.toNat + a) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨sp_add_toNat hhi ha, sp_add_toNat hhi hb⟩
  · exact Or.inr ⟨sp_add_toNat hhi hb, sp_add_toNat hhi ha⟩

private theorem sp_loc {sp : W32} (hlo : megaImageBytes 3 ≤ sp.toNat) (h4 : sp.toNat % 4 = 0)
    (hhi : sp.toNat + 288 ≤ 0x1000) (off : Nat) (ho4 : off % 4 = 0) (ho : off ≤ 284) :
    isLocalWordAddr (sp + w32 off) :=
  c3iv_addr_local sp off hlo h4 ho4 (by lia)

private theorem sp_stk {sp : W32} (hlo : megaImageBytes 3 ≤ sp.toNat) (h4 : sp.toNat % 4 = 0)
    (hhi : sp.toNat + 288 ≤ 0x1000) (off : Nat) (ho4 : off % 4 = 0) (ho : off ≤ 284) :
    isMegaStackWordAddr 3 (sp + w32 off) :=
  c3iv_addr_stack sp off hlo h4 ho4 (by lia)

private theorem rw_wr_sp (im : Imem) {sp : W32} (a b : Nat) (v : W32)
    (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000)
    (ha4 : a % 4 = 0) (hb4 : b % 4 = 0) (ha : a ≤ 284) (hb : b ≤ 284) (hne : a ≠ b) :
    (im.writeWord ((sp + w32 a).extractLsb' 2 10) v).readWord ((sp + w32 b).extractLsb' 2 10) =
      im.readWord ((sp + w32 b).extractLsb' 2 10) :=
  rw_writeWord_ne im sp a b v h4 ha4 hb4 (by lia) (by lia) hne

private theorem wr_sp_agree (im : Imem) {sp : W32} (off : Nat) (v : W32)
    (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000) (ho4 : off % 4 = 0)
    {lo hi : Nat} (hlo : 4 * lo ≤ off) (hhi' : off < 4 * hi) (ho : off ≤ 284) :
    imemAgreeOutside im (im.writeWord ((sp + w32 off).extractLsb' 2 10) v)
      (sp.toNat / 4 + lo) (sp.toNat / 4 + hi) := by
  have hn := sp_add_toNat hhi (by lia : off ≤ 288)
  exact imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)

private theorem rd_wr_sp_hi (im : Imem) {sp p : W32} (off n : Nat) (v : W32)
    (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000)
    (ho4 : off % 4 = 0) (ho : off ≤ 284)
    (hp4 : p.toNat % 4 = 0) (hpHi : p.toNat + 4 * n ≤ sp.toNat + off) :
    readWords (im.writeWord ((sp + w32 off).extractLsb' 2 10) v) p n = readWords im p n :=
  readWords_writeWord_outside im sp p off n v h4 ho4 (by omega) hp4 (by omega) (Or.inr hpHi)

private theorem agree_frame_lift {sp0 sp : W32} {im0 im1 : Imem} {lo hi : Nat}
    (hspN : sp.toNat = sp0.toNat - 288) (hspHi : sp0.toNat ≤ 0x1000)
    (hlo : 288 ≤ sp0.toNat) (hhi : hi ≤ 72)
    (hag : imemAgreeOutside im0 im1 (sp.toNat / 4 + lo) (sp.toNat / 4 + hi)) :
    ∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
      im1.readWord w = im0.readWord w := fun w hw =>
  hag w (by rcases hw with h | h; exact Or.inl (by omega); exact Or.inr (by omega))

private theorem agree_frame_sp {sp0 sp : W32} {im0 im1 : Imem}
    (hspN : sp.toNat = sp0.toNat - 288) (hspHi : sp0.toNat ≤ 0x1000) (hlo : 288 ≤ sp0.toNat)
    (hag : imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 72)) :
    ∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
      im1.readWord w = im0.readWord w := fun w hw =>
  hag w (by rcases hw with h | h; exact Or.inl (by omega); exact Or.inr (by omega))

private theorem pD_bounds {sp pD pDAlt : W32}
    (hlo : megaImageBytes 3 ≤ sp.toNat) (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000)
    (hpDN : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108)) :
    (megaImageBytes 3 ≤ pDAlt.toNat ∧ pDAlt.toNat % 4 = 0 ∧ pDAlt.toNat + 32 ≤ 0x1000 ∧
     sp.toNat + 108 ≤ pDAlt.toNat ∧ pDAlt.toNat + 32 ≤ sp.toNat + 172) ∧
    (megaImageBytes 3 ≤ pD.toNat ∧ pD.toNat % 4 = 0 ∧ pD.toNat + 32 ≤ 0x1000 ∧
     sp.toNat + 108 ≤ pD.toNat ∧ pD.toNat + 32 ≤ sp.toNat + 172) ∧
    (pDAlt.toNat + 32 ≤ pD.toNat ∨ pD.toNat + 32 ≤ pDAlt.toNat) := by
  rcases hpDN with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first | lia | (right; lia) | (left; lia)

private theorem pF_bounds {sp pF pFAlt : W32} {nFg : Nat}
    (hlo : megaImageBytes 3 ≤ sp.toNat) (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000)
    (hn8 : nFg ≤ 8)
    (hpFN : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36)) :
    (megaImageBytes 3 ≤ pFAlt.toNat ∧ pFAlt.toNat % 4 = 0 ∧
     pFAlt.toNat + 4 * (nFg + 1) ≤ sp.toNat + 108 ∧ pFAlt.toNat + 4 * (nFg + 1) ≤ 0x1000) ∧
    (megaImageBytes 3 ≤ pF.toNat ∧ pF.toNat % 4 = 0 ∧
     pF.toNat + 4 * (nFg + 1) ≤ sp.toNat + 108 ∧ pF.toNat + 4 * (nFg + 1) ≤ 0x1000) := by
  rcases hpFN with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨⟨by lia, by lia, by lia, by lia⟩, ⟨by lia, by lia, by lia, by lia⟩⟩

private theorem hagD_slot {sp pDAlt : W32} {imFg imD : Imem} {n : Nat}
    (h4 : sp.toNat % 4 = 0) (hhi : sp.toNat + 288 ≤ 0x1000)
    (hpaHi : pDAlt.toNat + 32 ≤ sp.toNat + 172) (hn8 : n ≤ 8)
    (hagD : imemAgreeOutside imFg imD (pDAlt.toNat / 4) (pDAlt.toNat / 4 + n))
    (off : Nat) (ho4 : off % 4 = 0) (hge : 172 ≤ off) (hle : off ≤ 284) :
    imD.readWord ((sp + w32 off).extractLsb' 2 10) =
      imFg.readWord ((sp + w32 off).extractLsb' 2 10) :=
  hagD _ (Or.inr (by rw [sp_slot_idx sp off h4 ho4 (by omega)]; omega))

private theorem hagD_frame {sp0 sp pDAlt : W32} {imFg imD : Imem} {n : Nat}
    (hspN : sp.toNat = sp0.toNat - 288) (hspHi : sp0.toNat ≤ 0x1000) (hlo : 288 ≤ sp0.toNat)
    (hpaLo : sp.toNat + 108 ≤ pDAlt.toNat) (hpaHi : pDAlt.toNat + 32 ≤ sp.toNat + 172)
    (hn8 : n ≤ 8)
    (hagD : imemAgreeOutside imFg imD (pDAlt.toNat / 4) (pDAlt.toNat / 4 + n))
    {w : BitVec 10} (hw : w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) :
    imD.readWord w = imFg.readWord w :=
  hagD w (by rcases hw with h | h; exact Or.inl (by omega); exact Or.inr (by omega))

private theorem rw_readWords_lt {im0 im1 : Imem} {p : W32} {lo hi n : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hpHi : p.toNat + 4 * n ≤ 0x1000)
    (hp4 : p.toNat % 4 = 0) (hlt : p.toNat + 4 * n ≤ 4 * lo) :
    readWords im1 p n = readWords im0 p n :=
  readWords_eq_of_agreeOutside hag hpHi hp4 (Or.inl (by lia))

private theorem rw_readWords_gt {im0 im1 : Imem} {p : W32} {lo hi n : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hpHi : p.toNat + 4 * n ≤ 0x1000)
    (hp4 : p.toNat % 4 = 0) (hgt : 4 * hi ≤ p.toNat) :
    readWords im1 p n = readWords im0 p n :=
  readWords_eq_of_agreeOutside hag hpHi hp4 (Or.inr (by lia))

private theorem rw_readWords_disj {im0 im1 : Imem} {p q : W32} {n m : Nat}
    (hag : imemAgreeOutside im0 im1 (q.toNat / 4) (q.toNat / 4 + m))
    (hpHi : p.toNat + 4 * n ≤ 0x1000) (hp4 : p.toNat % 4 = 0) (hq4 : q.toNat % 4 = 0)
    (hm : m ≤ 8) (hn : n ≤ 8)
    (hdisj : q.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ q.toNat) :
    readWords im1 p n = readWords im0 p n :=
  readWords_eq_of_agreeOutside hag hpHi hp4
    (by rcases hdisj with h | h; exact Or.inr (by lia); exact Or.inl (by lia))

private theorem c3ivr_w32_ne0 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) : w32 n ≠ 0#32 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

private theorem c3ivr_w32_ne1 {n : Nat} (hne : n ≠ 1) (h2 : n < 2 ^ 32) : w32 n ≠ 1#32 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
  exact hne this

private noncomputable def c3IvrPro1aOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x37c, .imm .addi .x2 .x2 (-288), 2), (0x37e, .sw .x1 .x2 208, 2),
   (0x380, .sw .x10 .x2 216, 2)]
private noncomputable def c3IvrPro1bOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x382, .sw .x12 .x2 268, 4), (0x386, .imm .auipc .x13 .x0 0, 4),
   (0x38a, .imm .addi .x13 .x13 1802, 4)]
private noncomputable def c3IvrLdPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x390, .imm .auipc .x13 .x0 0, 4), (0x394, .imm .addi .x13 .x13 1760, 4)]
private noncomputable def c3IvrCopyGOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x398, .sw .x13 .x2 264, 4), (0x39c, .bin .add .x10 .x0 .x2, 2),
   (0x39e, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3IvrCopyFOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x3a2, .sw .x0 .x2 32, 2), (0x3a4, .imm .addi .x10 .x2 36, 2),
   (0x3a6, .lw .x11 .x2 264, 4), (0x3aa, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3IvrInit1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3ae, .sw .x0 .x2 68, 2), (0x3b0, .imm .addi .x13 .x2 36, 2),
   (0x3b2, .sw .x13 .x2 224, 2), (0x3b4, .imm .addi .x13 .x2 72, 2),
   (0x3b6, .sw .x13 .x2 228, 2), (0x3b8, .imm .addi .x13 .x2 108, 2)]
private noncomputable def c3IvrInit2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3ba, .sw .x13 .x2 232, 2), (0x3bc, .imm .addi .x13 .x2 140, 2),
   (0x3be, .sw .x13 .x2 236, 2), (0x3c0, .imm .addi .x13 .x0 (-1), 2),
   (0x3c2, .sw .x13 .x2 220, 2), (0x3c4, .imm .addi .x13 .x0 8, 2)]
private noncomputable def c3IvrInit3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x3c6, .sw .x13 .x2 240, 2), (0x3c8, .sw .x0 .x2 248, 2),
   (0x3ca, .imm .addi .x13 .x0 1, 2), (0x3cc, .sw .x13 .x2 260, 4)]

private noncomputable def c3IvrB1StDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x42a, .lw .x10 .x2 236, 2), (0x42c, .sw .x9 .x10 0, 2)]
private noncomputable def c3IvrB1StEOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x432, .lw .x11 .x2 256, 4), (0x436, .sw .x11 .x2 172, 2),
   (0x438, .lw .x11 .x2 232, 2), (0x43a, .sw .x10 .x2 232, 2),
   (0x43c, .sw .x11 .x2 236, 2)]
private noncomputable def c3IvrLdNdeOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x440, .lw .x6 .x2 260, 4)]
private noncomputable def c3IvrUnredDPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x448, .lw .x10 .x2 236, 2), (0x44a, .lw .x11 .x2 232, 2),
   (0x44c, .imm .addi .x12 .x2 172, 2)]
private noncomputable def c3IvrModDPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4a8, .lw .x10 .x2 236, 2), (0x4aa, .lw .x11 .x2 232, 2),
   (0x4ac, .imm .addi .x12 .x2 172, 2), (0x4ae, .lw .x7 .x2 268, 4)]
private theorem cert_ivrPro1a : decodeMegaBlock 3 0x37c 3 = some c3IvrPro1aOps := by decide
private theorem cert_ivrPro1b : decodeMegaBlock 3 0x382 3 = some c3IvrPro1bOps := by decide
private theorem cert_ivrBrModN : checkBranchAt 3 0x38e 0 .x12 .x0 10 2 = true := by decide
private theorem cert_ivrLdP : decodeMegaBlock 3 0x390 2 = some c3IvrLdPOps := by decide
private theorem cert_ivrCopyG : decodeMegaBlock 3 0x398 3 = some c3IvrCopyGOps := by decide
private theorem cert_ivrJCopyG : checkJalAt 3 0x3a0 .x1 (-376) 2 = true := by decide
private theorem cert_ivrCopyF : decodeMegaBlock 3 0x3a2 4 = some c3IvrCopyFOps := by decide
private theorem cert_ivrJCopyF : checkJalAt 3 0x3ac .x1 (-388) 2 = true := by decide
private theorem cert_ivrInit1 : decodeMegaBlock 3 0x3ae 6 = some c3IvrInit1Ops := by decide
private theorem cert_ivrInit2 : decodeMegaBlock 3 0x3ba 6 = some c3IvrInit2Ops := by decide
private theorem cert_ivrInit3 : decodeMegaBlock 3 0x3c6 4 = some c3IvrInit3Ops := by decide
private theorem cert_ivrBrNotB1 : checkBranchAt 3 0x426 1 .x13 .x14 26 4 = true := by decide
private theorem cert_ivrB1StD : decodeMegaBlock 3 0x42a 2 = some c3IvrB1StDOps := by decide
private theorem cert_ivrBrB1Done : checkBranchAt 3 0x42e 0 .x27 .x0 246 4 = true := by decide
private theorem cert_ivrB1StE : decodeMegaBlock 3 0x432 5 = some c3IvrB1StEOps := by decide
private theorem cert_ivrJB1Trim : checkJalAt 3 0x43e .x0 148 2 = true := by decide
private theorem cert_ivrLdNde : decodeMegaBlock 3 0x440 1 = some c3IvrLdNdeOps := by decide
private theorem cert_ivrBrModDe : checkBranchAt 3 0x444 0 .x6 .x0 100 4 = true := by decide
private theorem cert_ivrUnredDPrep : decodeMegaBlock 3 0x448 3 = some c3IvrUnredDPrepOps :=
    by decide
private theorem cert_ivrJUnredD : checkJalAt 3 0x44e .x1 446 2 = true := by decide
private theorem cert_ivrBrUnredDone : checkBranchAt 3 0x450 0 .x27 .x0 212 4 = true := by decide
private theorem cert_ivrModDPrep : decodeMegaBlock 3 0x4a8 4 = some c3IvrModDPrepOps := by decide
private theorem cert_ivrJModD : checkJalAt 3 0x4b2 .x1 714 2 = true := by decide
private theorem cert_ivrBrModDone : checkBranchAt 3 0x4b4 0 .x27 .x0 130 4 = true := by decide

/-! ## 2. Main Batch Loop Induction (`0x3d0..0x594`) -/

private theorem c3_iv_trim_step_exec (cT : CSt) (imT : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B1 nFg nDe' : Nat) (pFAlt pF pDAlt pD : W32) (eta1 : Int)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hinvT : IvLoopInv sp0 dstPtr ra mode x0 imT B1 nFg pFAlt pF pDAlt pD eta1 nDe')
    (hpcT : cT.pc = 0x4d2#32) (hntT : cT.trapped = false) (hnpT : cT.pendingWb = none)
    (hldT : MegaImemLoaded 3 imT) (hspT : getSReg cT .x2 = c3IvSp sp0) :
    ∃ trTr cTr imTr k',
      commProj trTr = [] ∧
      CoreIoExec 3 trTr (fun c im => c = cT ∧ im = imT)
        (fun c im => c = cTr ∧ im = imTr ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cTr.pc = 0x3d0#32 ∧ cTr.trapped = false ∧ cTr.pendingWb = none ∧ MegaImemLoaded 3 imTr ∧
      getSReg cTr .x2 = c3IvSp sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        imTr.readWord w = imT.readWord w) ∧
      IvLoopInv sp0 dstPtr ra mode x0 imTr B1 k' pFAlt pF pDAlt pD eta1 nDe' := by
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  have hspC : sp = c3IvSp sp0 := hspDef
  have ⟨hspN, hsp4', hspLo', hspHi', h288⟩ := sp_props hspC hspLo hsp4 hspHi
  have hinvHf := hinvT.hfPair; rw [← hspC] at hinvHf
  have hinvHd := hinvT.hdPair; rw [← hspC] at hinvHd
  have hpFN := pair_toNat hspHi' (by decide) (by decide) hinvHf
  have hpDN := pair_toNat hspHi' (by decide) (by decide) hinvHd
  have heN := sp_add_toNat hspHi' (by decide : 172 ≤ 288)
  have ⟨_, hpFAltLo, hpFAlt4, hpFAltSp, hpFAltHi⟩ :=
    pF_bounds hspLo' hsp4' hspHi' hinvT.hnFg8 hpFN
  have ⟨_, ⟨_, hpD4, hpDHi, _, hpDSp⟩, _⟩ :=
    pD_bounds hspLo' hsp4' hspHi' hpDN
  let M : Nat := if mode = 0#32 then n256 else p256
  rcases hB1iter : divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int) with ⟨d1, f1, g1, m1⟩
  have hItT := hinvT.hiter; dsimp only at hItT; rw [hB1iter, ← hspC] at hItT
  have hinvT_hnfg := hinvT.hnfg; rw [← hspC] at hinvT_hnfg
  have hinvT_hpf := hinvT.hpf; rw [← hspC] at hinvT_hpf
  rw [← hspC] at hspT
  obtain ⟨trTr, cTr, imTr, k', fs', gs', hcmTr, hexTr, hpcTr, hntTr, hnpTr, hldTr, hspTr,
    himTrEq, hagTr, hk1', hkLe', _hfsL', _hgsL', hfRd', hgRd', hfEq', hgEq', hfB', hgB'⟩ :=
    c3_iv_trim_loop_exec cT imT sp pFAlt nFg (readWords imT pFAlt (nFg + 1))
      (readWords imT sp (nFg + 1)) hinvT.hnFg1 hinvT.hnFg8 (readWords_length ..)
      (readWords_length ..) (by rw [hItT.2.2.1]; exact hItT.2.2.2.2.1)
      (by rw [hItT.2.2.2.1]; exact hItT.2.2.2.2.2) hspLo' hsp4' hspHi'
      hpFAltLo hpFAlt4 hpFAltHi rfl rfl hinvT_hnfg hinvT_hpf hpcT hntT hnpT hldT hspT
  have hagTrLoc : ∀ off, off % 4 = 0 → off ≠ 240 → off ≤ 284 →
      imTr.readWord ((sp + w32 off).extractLsb' 2 10) =
      imT.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 hne hle => by
    rw [himTrEq]
    exact rw_wr_sp imT 240 off _ hsp4' hspHi' (by decide) ho4 (by decide) hle hne.symm
  have htr : ∀ off, off % 4 = 0 → off ≠ 240 → off ≤ 284 → ∀ {v},
      imT.readWord ((c3IvSp sp0 + w32 off).extractLsb' 2 10) = v →
      imTr.readWord ((c3IvSp sp0 + w32 off).extractLsb' 2 10) = v :=
    fun off h4 hne hle {_} hv => by
      rw [← hspC, hagTrLoc off h4 hne hle, hspC]; exact hv
  have hinvTr : IvLoopInv sp0 dstPtr ra mode x0 imTr B1 k' pFAlt pF pDAlt pD eta1 nDe' := by
    refine ⟨hinvT.hB20, hk1', Nat.le_trans hkLe' hinvT.hnFg8, hinvT.hfPair, hinvT.hdPair,
      hinvT.hetaB,
      htr 208 (by decide) (by decide) (by decide) hinvT.hra,
      htr 216 (by decide) (by decide) (by decide) hinvT.hdst,
      (by rw [← hspC, hagTrLoc 220 (by decide) (by decide) (by decide), hspC]; exact hinvT.heta),
      htr 224 (by decide) (by decide) (by decide) hinvT.hpf,
      htr 228 (by decide) (by decide) (by decide) hinvT.hpfa,
      htr 232 (by decide) (by decide) (by decide) hinvT.hpd,
      htr 236 (by decide) (by decide) (by decide) hinvT.hpda,
      (by rw [← hspC, himTrEq]; exact WordMem.readWord_writeWord_same ..),
      htr 248 (by decide) (by decide) (by decide) hinvT.hB,
      htr 260 (by decide) (by decide) (by decide) hinvT.hnde,
      htr 264 (by decide) (by decide) (by decide) hinvT.hmodPtr,
      htr 268 (by decide) (by decide) (by decide) hinvT.hmode,
      ?_, hinvT.hde0, ?_⟩
    · dsimp only
      have hfTr : readWords imTr pFAlt (k' + 1) = readWords imT pFAlt (k' + 1) :=
        rw_readWords_lt hagTr (by lia) hpFAlt4 (by lia)
      have hgTr : readWords imTr sp (k' + 1) = readWords imT sp (k' + 1) :=
        rw_readWords_lt hagTr (by lia) hsp4' (by lia)
      rw [hB1iter, ← hspC, hfTr, hgTr, hfRd', hgRd', hfEq', hgEq', hItT.2.2.1, hItT.2.2.2.1]
      exact ⟨hItT.1, hItT.2.1, rfl, rfl,
        by rw [← hItT.2.2.1, ← hfEq']; exact hfB',
        by rw [← hItT.2.2.2.1, ← hgEq']; exact hgB'⟩
    · intro hBp
      have hdeT := hinvT.hdePos hBp; dsimp only at hdeT; dsimp only
      rw [hB1iter, ← hspC] at hdeT ⊢
      have he4 : (sp + 172#32).toNat % 4 = 0 := by lia
      have heHi8 : (sp + 172#32).toNat + 32 ≤ 0x1000 := by lia
      have heSp : (sp + 172#32).toNat + 32 ≤ 4 * (sp.toNat / 4 + 60) := by lia
      have hpDSp' : pDAlt.toNat + 32 ≤ 4 * (sp.toNat / 4 + 60) := by lia
      rcases hdeT with ⟨h1', h6', hd', he'⟩ | ⟨h0', hd', he'⟩
      · left
        refine ⟨h1', h6', ?_, ?_⟩
        · rw [rw_readWords_lt hagTr (by lia) hpD4 (by lia)]; exact hd'
        · rw [rw_readWords_lt hagTr (by lia) he4 (by lia)]; exact he'
      · right
        refine ⟨h0', ?_, ?_⟩
        · rw [rw_readWords_lt hagTr hpDHi hpD4 hpDSp']; exact hd'
        · rw [rw_readWords_lt hagTr heHi8 he4 heSp]; exact he'
  exact ⟨trTr, cTr, imTr, k', hcmTr, hexTr, hpcTr, hntTr, hnpTr, hldTr, hspC ▸ hspTr,
    agree_frame_lift hspN hspHi h288 (by decide) hagTr, hinvTr⟩

private theorem c3_iv_batch_b0_exec (cFg : CSt) (imFg : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B1 nFg : Nat) (pF pFAlt pD pDAlt : W32) (stEnd : DivstepMatState) (gOr : W32)
    (hB1Eq1 : B1 = 1) (hmode : mode = 0#32 ∨ mode = 1#32)
    (hx1 : 1 ≤ x0) (hxM : x0 < (if mode = 0#32 then n256 else p256))
    (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hinvHf : (pF = c3IvSp sp0 + 36#32 ∧ pFAlt = c3IvSp sp0 + 72#32) ∨
      (pF = c3IvSp sp0 + 72#32 ∧ pFAlt = c3IvSp sp0 + 36#32))
    (hinvHd : (pD = c3IvSp sp0 + 108#32 ∧ pDAlt = c3IvSp sp0 + 140#32) ∨
      (pD = c3IvSp sp0 + 140#32 ∧ pDAlt = c3IvSp sp0 + 108#32))
    (hpcFg : cFg.pc = 0x426#32) (hntFg : cFg.trapped = false) (hnpFg : cFg.pendingWb = none)
    (hldFg : MegaImemLoaded 3 imFg) (hspFg : getSReg cFg .x2 = c3IvSp sp0)
    (hvFg : (getSReg cFg .x9).toInt = stEnd.v) (h13Fg : getSReg cFg .x13 = w32 B1)
    (h14Fg : getSReg cFg .x14 = 1#32) (h27Fg : getSReg cFg .x27 = gOr)
    (hgOrIff : gOr = 0#32 ↔ stEnd.g = 0)
    (hraFg : imFg.readWord ((c3IvSp sp0 + 208#32).extractLsb' 2 10) = ra)
    (hdstFg : imFg.readWord ((c3IvSp sp0 + 216#32).extractLsb' 2 10) = dstPtr)
    (hetaFg : (imFg.readWord ((c3IvSp sp0 + 220#32).extractLsb' 2 10)).toInt = stEnd.eta)
    (hpfFg : imFg.readWord ((c3IvSp sp0 + 224#32).extractLsb' 2 10) = pFAlt)
    (hpfaFg : imFg.readWord ((c3IvSp sp0 + 228#32).extractLsb' 2 10) = pF)
    (hpdFg : imFg.readWord ((c3IvSp sp0 + 232#32).extractLsb' 2 10) = pD)
    (hpdaFg : imFg.readWord ((c3IvSp sp0 + 236#32).extractLsb' 2 10) = pDAlt)
    (hnfgFg : imFg.readWord ((c3IvSp sp0 + 240#32).extractLsb' 2 10) = w32 nFg)
    (hBFg : imFg.readWord ((c3IvSp sp0 + 248#32).extractLsb' 2 10) = w32 B1)
    (hrFg : (imFg.readWord ((c3IvSp sp0 + 256#32).extractLsb' 2 10)).toInt = stEnd.r)
    (hndeFg : imFg.readWord ((c3IvSp sp0 + 260#32).extractLsb' 2 10) = w32 1)
    (hmodPtrFg : imFg.readWord ((c3IvSp sp0 + 264#32).extractLsb' 2 10) =
      (if mode = 0#32 then 0x0a90#32 else 0x0a70#32))
    (hmodeFg : imFg.readWord ((c3IvSp sp0 + 268#32).extractLsb' 2 10) = mode)
    (hf1Int : words32Int (readWords imFg pFAlt (nFg + 1)) = stEnd.f)
    (hg1Int : words32Int (readWords imFg (c3IvSp sp0) (nFg + 1)) = stEnd.g)
    (hf1Bnd : stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hg1Bnd : stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (heta1B : stEnd.eta.natAbs ≤ 60 * B1 + 1)
    (hf1Odd : stEnd.f % 2 = 1)
    (hlinF1 : stEnd.u * ((if mode = 0#32 then n256 else p256 : Nat) : Int) +
      stEnd.v * (x0 : Int) = 2 ^ 30 * stEnd.f)
    (hlinG1 : stEnd.q * ((if mode = 0#32 then n256 else p256 : Nat) : Int) +
      stEnd.r * (x0 : Int) = 2 ^ 30 * stEnd.g)
    (hiter1 : let M : Nat := if mode = 0#32 then n256 else p256
      let (d1, f1, g1, _) := divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int)
      d1 = -(2 * stEnd.eta + 1) ∧ f1 = stEnd.f ∧ g1 = stEnd.g) :
    ∃ tr cE1 imE1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = cFg ∧ im = imFg)
        (fun c im => c = cE1 ∧ im = imE1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cE1.pc = 0x4d2#32 ∧ cE1.trapped = false ∧ cE1.pendingWb = none ∧ MegaImemLoaded 3 imE1 ∧
      getSReg cE1 .x2 = c3IvSp sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        imE1.readWord w = imFg.readWord w) ∧
      IvLoopInv sp0 dstPtr ra mode x0 imE1 B1 nFg pFAlt pF pDAlt pD stEnd.eta 1 := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  rw [← hspC] at hinvHf hinvHd hspFg hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg
  rw [← hspC] at hnfgFg hBFg hrFg hndeFg hmodPtrFg hmodeFg hg1Int
  have ⟨hspN, hsp4', hspLo', hspHi', h288⟩ := sp_props hspC hspLo hsp4 hspHi
  have hpFN := pair_toNat hspHi' (by decide) (by decide) hinvHf
  have hpDN := pair_toNat hspHi' (by decide) (by decide) hinvHd
  have heN := sp_add_toNat hspHi' (by decide : 172 ≤ 288)
  have ⟨⟨hpdaLo, hpda4, hpdaHi32, hpdaGe, hpdaLe⟩, _, _⟩ := pD_bounds hspLo' hsp4' hspHi' hpDN
  have ⟨⟨_, hpfa4, hpfaSp, hpfaHi⟩, _⟩ := pF_bounds hspLo' hsp4' hspHi' hnFg8 hpFN
  let M : Nat := if mode = 0#32 then n256 else p256
  have hbrB1 := coreIoExec_branch_tgt 3 0x426 1 .x13 .x14 26 4 0x440#32 0x42a#32 cert_ivrBrNotB1
    (by decide) (by decide) (by decide) cFg imFg hpcFg hntFg hnpFg hldFg
  have hcF : branchCond 1 (getSReg cFg .x13) (getSReg cFg .x14) = false := by
    rw [h13Fg, h14Fg, hB1Eq1]; rfl
  have hbrB1' : CoreIoExec 3 [(0x426#32, .pure)] (fun c im => c = cFg ∧ im = imFg)
      (fun c im => c = { cFg with pc := 0x42a#32 } ∧ im = imFg) :=
    br_drop_post (by simpa [hcF] using hbrB1)
  have hpdaStk : isMegaStackWordAddr 3 pDAlt := ⟨hpdaLo, by lia, hpda4⟩
  have h172Stk := sp_stk hspLo' hsp4' hspHi' 172 (by decide) (by decide)
  have h232Stk := sp_stk hspLo' hsp4' hspHi' 232 (by decide) (by decide)
  have h236Stk := sp_stk hspLo' hsp4' hspHi' 236 (by decide) (by decide)
  let rD1 := evalMegaBlock c3IvrB1StDOps { cFg with pc := 0x42a#32 } imFg []
  have hblkD1 := coreIoExec_of_megaBlock 3 2 0x42a c3IvrB1StDOps cert_ivrB1StD
    { cFg with pc := 0x42a#32 } imFg [] rfl hntFg hnpFg hldFg (by
      dsimp only [c3IvrB1StDOps, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_same _ hw10, hspFg,
        i64w (236 : Int64) 236#32, i64w (0 : Int64) 0#32, BitVec.add_zero,
        sp_loc hspLo' hsp4' hspHi' 236 (by decide) (by decide), hpdaFg, hpdaStk, and_self])
  dsimp only at hblkD1
  let imD1 := imFg.writeWord (pDAlt.extractLsb' 2 10) (getSReg cFg .x9)
  have himD1 : rD1.2.1 = imD1 := by
    dsimp only [rD1, c3IvrB1StDOps, evalMegaBlock, execMegaMini]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspFg,
      i64w (236 : Int64) 236#32, i64w (0 : Int64) 0#32, BitVec.add_zero, hpdaFg, imD1]
  have hldD1 : MegaImemLoaded 3 imD1 := megaImemLoaded_writeWord_stack hldFg hpdaStk
  have hpcD1 : rD1.1.pc = 0x42e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
  have hntD1 : rD1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFg
  have hnpD1 : rD1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFg
  have hspD1 : getSReg rD1.1 .x2 = sp := by
    rw [c3_evalMegaBlock_preserves_reg .x2 c3IvrB1StDOps (by decide), getSReg_with_pc, hspFg]
  have h27D1 : getSReg rD1.1 .x27 = gOr := by
    rw [c3_evalMegaBlock_preserves_reg .x27 c3IvrB1StDOps (by decide), getSReg_with_pc, h27Fg]
  have h10D1 : getSReg rD1.1 .x10 = pDAlt := by
    dsimp only [rD1, c3IvrB1StDOps, evalMegaBlock, execMegaMini]
    simp only [getSReg_with_pc, getSReg_setSReg_same _ hw10, hspFg,
      i64w (236 : Int64) 236#32, hpdaFg]
  rcases hB1iter : divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int) with ⟨d1, f1, g1, m1⟩
  dsimp only at hiter1; rw [hB1iter] at hiter1
  have h30eq : (30 : Nat) = 30 * B1 := by rw [hB1Eq1]
  have hg1Ne0 : stEnd.g ≠ 0 := by
    have hMbig : 2 ^ 30 < M := by rcases hmode with rfl | rfl <;> decide
    have hne := divstep2Iter_batch1_g_ne_zero (c3iv_M_prime mode hmode) hMbig hx1 hxM
    rw [h30eq, hB1iter] at hne; rw [← hiter1.2.2]; exact hne
  have hgOrNe0 : gOr ≠ 0#32 := fun h0 => hg1Ne0 (hgOrIff.mp h0)
  have hbrD := coreIoExec_branch_tgt 3 0x42e 0 .x27 .x0 246 4 0x524#32 0x432#32 cert_ivrBrB1Done
    (by decide) (by decide) (by decide) rD1.1 imD1 hpcD1 hntD1 hnpD1 hldD1
  have hcDF : branchCond 0 (getSReg rD1.1 .x27) (getSReg rD1.1 .x0) = false := by
    rw [h27D1, c3ivr_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hgOrNe0
  have hbrD' : CoreIoExec 3 [(0x42e#32, .pure)] (fun c im => c = rD1.1 ∧ im = imD1)
      (fun c im => c = { rD1.1 with pc := 0x432#32 } ∧ im = imD1) :=
    br_drop_post (by simpa [hcDF] using hbrD)
  have hagD1 : imemAgreeOutside imFg imD1 (pDAlt.toNat / 4) (pDAlt.toNat / 4 + 1) :=
    imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
  have h256D1 := hagD_slot hsp4' hspHi' hpdaLe (by decide) hagD1 256 (by decide) (by decide)
    (by decide)
  have h232D1 : imD1.readWord ((sp + 232#32).extractLsb' 2 10) = pD :=
    (hagD_slot hsp4' hspHi' hpdaLe (by decide) hagD1 232 (by decide) (by decide) (by decide)).trans
      hpdFg
  let rE1 := evalMegaBlock c3IvrB1StEOps { rD1.1 with pc := 0x432#32 } imD1 []
  have hblkE1 := coreIoExec_of_megaBlock 3 5 0x432 c3IvrB1StEOps cert_ivrB1StE
    { rD1.1 with pc := 0x432#32 } imD1 [] rfl hntD1 hnpD1 hldD1 (by
      dsimp only [c3IvrB1StEOps, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspD1,
        i64w (256 : Int64) 256#32, i64w (172 : Int64) 172#32, i64w (232 : Int64) 232#32,
        i64w (236 : Int64) 236#32, sp_loc hspLo' hsp4' hspHi' 256 (by decide) (by decide),
        h172Stk, sp_loc hspLo' hsp4' hspHi' 232 (by decide) (by decide), h232Stk, h236Stk,
        and_self])
  dsimp only at hblkE1
  let rW := imFg.readWord ((sp + 256#32).extractLsb' 2 10)
  let imE1 := ((imD1.writeWord ((sp + 172#32).extractLsb' 2 10) rW).writeWord
    ((sp + 232#32).extractLsb' 2 10) pDAlt).writeWord ((sp + 236#32).extractLsb' 2 10) pD
  have himE1 : rE1.2.1 = imE1 := by
    dsimp only [rE1, c3IvrB1StEOps, evalMegaBlock, execMegaMini]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspD1, h10D1,
      i64w (256 : Int64) 256#32, i64w (172 : Int64) 172#32, i64w (232 : Int64) 232#32,
      i64w (236 : Int64) 236#32, h256D1,
      rw_wr_sp imD1 172 232 rW hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
        (by decide),
      h232D1, rW, imE1]
  have hldE1 : MegaImemLoaded 3 imE1 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldD1 h172Stk) h232Stk)
        h236Stk
  have hpcE1 : rE1.1.pc = 0x43e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
  have hntE1 : rE1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD1
  have hnpE1 : rE1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD1
  have hspE1 : getSReg rE1.1 .x2 = sp := by
    rw [c3_evalMegaBlock_preserves_reg .x2 c3IvrB1StEOps (by decide), getSReg_with_pc, hspD1]
  have hjT := coreIoExec_jal_tgt 3 0x43e .x0 148 2 0x4d2#32 0x440#32 cert_ivrJB1Trim
    (by decide) (by decide) (by decide) rE1.1 imE1 hpcE1 hntE1 hnpE1 hldE1
  have hagB1 : imemAgreeOutside imFg imE1 (sp.toNat / 4 + 27) (sp.toNat / 4 + 60) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagD1 (by lia) (by lia))
      (imemAgreeOutside_trans
        (wr_sp_agree _ 172 rW hsp4' hspHi' (by decide) (by decide) (by decide) (by decide))
        (imemAgreeOutside_trans
          (wr_sp_agree _ 232 pDAlt hsp4' hspHi' (by decide) (by decide) (by decide) (by decide))
          (wr_sp_agree _ 236 pD hsp4' hspHi' (by decide) (by decide) (by decide) (by decide))))
  have hagB1Loc : ∀ off, off % 4 = 0 → 172 ≤ off → off ≤ 284 →
      off ≠ 172 → off ≠ 232 → off ≠ 236 →
      imE1.readWord ((sp + w32 off).extractLsb' 2 10) =
      imFg.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 hge hle h1 h2 h3 => by
    dsimp only [imE1]
    rw [rw_wr_sp _ 236 off _ hsp4' hspHi' (by decide) ho4 (by decide) hle h3.symm,
      rw_wr_sp _ 232 off _ hsp4' hspHi' (by decide) ho4 (by decide) hle h2.symm,
      rw_wr_sp _ 172 off _ hsp4' hspHi' (by decide) ho4 (by decide) hle h1.symm,
      hagD_slot hsp4' hspHi' hpdaLe (by decide) hagD1 off ho4 hge hle]
  have hinv1 : IvLoopInv sp0 dstPtr ra mode x0 imE1 B1 nFg pFAlt pF pDAlt pD stEnd.eta 1 := by
    refine ⟨(by rw [hB1Eq1]; decide), hnFg1, hnFg8,
      (by rw [← hspC]; exact hinvHf.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
      (by rw [← hspC]; exact hinvHd.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
      heta1B,
      (by rw [← hspC]; exact (hagB1Loc 208 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hraFg),
      (by rw [← hspC]; exact (hagB1Loc 216 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hdstFg),
      (by rw [← hspC, hagB1Loc 220 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact hetaFg),
      (by rw [← hspC]; exact (hagB1Loc 224 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hpfFg),
      (by rw [← hspC]; exact (hagB1Loc 228 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hpfaFg),
      (by rw [← hspC]; dsimp only [imE1]
          rw [rw_wr_sp _ 236 232 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
            (by decide), WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; exact WordMem.readWord_writeWord_same ..),
      (by rw [← hspC]; exact (hagB1Loc 240 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hnfgFg),
      (by rw [← hspC]; exact (hagB1Loc 248 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hBFg),
      (by rw [← hspC]; exact (hagB1Loc 260 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hndeFg),
      (by rw [← hspC]; exact (hagB1Loc 264 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hmodPtrFg),
      (by rw [← hspC]; exact (hagB1Loc 268 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hmodeFg),
      ?_, (fun h => by lia), fun _ => Or.inl ⟨by decide, by decide, ?_, ?_⟩⟩
    · dsimp only
      rw [hB1iter, ← hspC, rw_readWords_lt hagB1 hpfaHi hpfa4 (by lia),
        rw_readWords_lt hagB1 (by lia) hsp4' (by lia), hf1Int, hg1Int, hiter1.2.1, hiter1.2.2]
      exact ⟨hiter1.1, hf1Odd, rfl, rfl, hf1Bnd, hg1Bnd⟩
    · rw [hB1iter, hiter1.2.1]
      have hrD : readWords imE1 pDAlt 1 = [getSReg cFg .x9] := by
        dsimp only [imE1]
        rw [rd_wr_sp_hi _ 236 1 _ hsp4' hspHi' (by decide) (by decide) hpda4 (by lia),
          rd_wr_sp_hi _ 232 1 _ hsp4' hspHi' (by decide) (by decide) hpda4 (by lia),
          rd_wr_sp_hi _ 172 1 _ hsp4' hspHi' (by decide) (by decide) hpda4 (by lia)]
        exact readWords_one_write imFg pDAlt (getSReg cFg .x9) (by lia)
      rw [hrD, words32Int_singleton, hvFg, ← h30eq]
      exact de_mod_batch1 hlinF1
    · rw [hB1iter, hiter1.2.2, ← hspC]
      have hrE : readWords imE1 (sp + 172#32) 1 = [rW] := by
        dsimp only [imE1]
        rw [rd_wr_sp_hi _ 236 1 _ hsp4' hspHi' (by decide) (by decide) (by lia) (by lia),
          rd_wr_sp_hi _ 232 1 _ hsp4' hspHi' (by decide) (by decide) (by lia) (by lia)]
        exact readWords_one_write imD1 (sp + 172#32) rW (by lia)
      rw [hrE, words32Int_singleton, hrFg, ← h30eq]
      exact de_mod_batch1 hlinG1
  refine ⟨_, { rE1.1 with pc := 0x4d2#32 }, imE1, ?_,
    (((hbrB1'.trans (hblkD1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himD1 ▸ h.2.1⟩))).trans
      hbrD').trans (hblkE1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himE1 ▸ h.2.1⟩))).trans
      hjT,
    rfl, hntE1, hnpE1, hldE1, by rw [getSReg_with_pc, ← hspC]; exact hspE1,
    agree_frame_lift hspN hspHi h288 (by decide) hagB1, hinv1⟩
  simp only [commProj_append, show commProj [(0x426#32, .pure)] = [] from rfl,
    c3_commProj_evalMegaBlock_free c3IvrB1StDOps (by decide),
    show commProj [(0x42e#32, .pure)] = [] from rfl,
    c3_commProj_evalMegaBlock_free c3IvrB1StEOps (by decide),
    show commProj [(0x43e#32, .pure)] = [] from rfl, List.nil_append]

private theorem c3_iv_batch_unred_exec (rLd1 : CSt) (imFg : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B B1 nFg nDe : Nat) (pF pFAlt pD pDAlt : W32) (stEnd : DivstepMatState) (gOr : W32)
    (ds0 es0 : L32) (fB gB : Int)
    (hB1Def : B1 = B + 1) (hB20 : B < 20) (hmode : mode = 0#32 ∨ mode = 1#32)
    (hx1 : 1 ≤ x0) (hxM : x0 < (if mode = 0#32 then n256 else p256))
    (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8) (hnDe1 : 1 ≤ nDe) (hnDe6 : nDe ≤ 6)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hinvHf : (pF = c3IvSp sp0 + 36#32 ∧ pFAlt = c3IvSp sp0 + 72#32) ∨
      (pF = c3IvSp sp0 + 72#32 ∧ pFAlt = c3IvSp sp0 + 36#32))
    (hinvHd : (pD = c3IvSp sp0 + 108#32 ∧ pDAlt = c3IvSp sp0 + 140#32) ∨
      (pD = c3IvSp sp0 + 140#32 ∧ pDAlt = c3IvSp sp0 + 108#32))
    (hds0L : ds0.length = nDe) (hes0L : es0.length = nDe)
    (hdFgN : readWords imFg pD nDe = ds0) (heFgN : readWords imFg (c3IvSp sp0 + 172#32) nDe = es0)
    (hdInv : (words32Int ds0 * (x0 : Int)) % ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * fB) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (heInv : (words32Int es0 * (x0 : Int)) % ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * gB) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hpcLd : rLd1.pc = 0x444#32) (hntLd : rLd1.trapped = false) (hnpLd : rLd1.pendingWb = none)
    (hldFg : MegaImemLoaded 3 imFg)
    (hregLd : getSReg rLd1 .x2 = c3IvSp sp0 ∧ getSReg rLd1 .x6 = w32 nDe ∧
      (getSReg rLd1 .x8).toInt = stEnd.u ∧ (getSReg rLd1 .x9).toInt = stEnd.v ∧
      getSReg rLd1 .x27 = gOr)
    (huvB : stEnd.u.natAbs + stEnd.v.natAbs ≤ 2 ^ 30)
    (hqrB : stEnd.q.natAbs + stEnd.r.natAbs ≤ 2 ^ 30)
    (hgOrIff : gOr = 0#32 ↔ stEnd.g = 0)
    (hraFg : imFg.readWord ((c3IvSp sp0 + 208#32).extractLsb' 2 10) = ra)
    (hdstFg : imFg.readWord ((c3IvSp sp0 + 216#32).extractLsb' 2 10) = dstPtr)
    (hetaFg : (imFg.readWord ((c3IvSp sp0 + 220#32).extractLsb' 2 10)).toInt = stEnd.eta)
    (hpfFg : imFg.readWord ((c3IvSp sp0 + 224#32).extractLsb' 2 10) = pFAlt)
    (hpfaFg : imFg.readWord ((c3IvSp sp0 + 228#32).extractLsb' 2 10) = pF)
    (hpdFg : imFg.readWord ((c3IvSp sp0 + 232#32).extractLsb' 2 10) = pD)
    (hpdaFg : imFg.readWord ((c3IvSp sp0 + 236#32).extractLsb' 2 10) = pDAlt)
    (hnfgFg : imFg.readWord ((c3IvSp sp0 + 240#32).extractLsb' 2 10) = w32 nFg)
    (hBFg : imFg.readWord ((c3IvSp sp0 + 248#32).extractLsb' 2 10) = w32 B1)
    (hqFg : (imFg.readWord ((c3IvSp sp0 + 252#32).extractLsb' 2 10)).toInt = stEnd.q)
    (hrFg : (imFg.readWord ((c3IvSp sp0 + 256#32).extractLsb' 2 10)).toInt = stEnd.r)
    (hndeFg : imFg.readWord ((c3IvSp sp0 + 260#32).extractLsb' 2 10) = w32 nDe)
    (hmodPtrFg : imFg.readWord ((c3IvSp sp0 + 264#32).extractLsb' 2 10) =
      (if mode = 0#32 then 0x0a90#32 else 0x0a70#32))
    (hmodeFg : imFg.readWord ((c3IvSp sp0 + 268#32).extractLsb' 2 10) = mode)
    (hf1Int : words32Int (readWords imFg pFAlt (nFg + 1)) = stEnd.f)
    (hg1Int : words32Int (readWords imFg (c3IvSp sp0) (nFg + 1)) = stEnd.g)
    (hf1Bnd : stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hg1Bnd : stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (heta1B : stEnd.eta.natAbs ≤ 60 * B1 + 1) (hf1Odd : stEnd.f % 2 = 1)
    (hlinF1 : stEnd.u * fB + stEnd.v * gB = 2 ^ 30 * stEnd.f)
    (hlinG1 : stEnd.q * fB + stEnd.r * gB = 2 ^ 30 * stEnd.g)
    (hiter1 : let M : Nat := if mode = 0#32 then n256 else p256
      let (d1, f1, g1, _) := divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int)
      d1 = -(2 * stEnd.eta + 1) ∧ f1 = stEnd.f ∧ g1 = stEnd.g) :
    (∃ tr cEx imEnd os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg)
        (fun c im => c = cEx ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cEx.pc = ra ∧ cEx.trapped = false ∧ cEx.pendingWb = none ∧ MegaImemLoaded 3 imEnd ∧
      getSReg cEx .x1 = ra ∧ getSReg cEx .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        imEnd.readWord w = imFg.readWord w) ∧
      os.length = 8 ∧ readWords imEnd dstPtr 8 = os ∧
      (if mode = 0#32 then
         words32Nat os = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * x0) % p256 = 2 ^ 600 % p256)) ∨
    (B1 < 20 ∧ ∃ tr cC imC nDe',
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg)
        (fun c im => c = cC ∧ im = imC ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cC.pc = 0x4d2#32 ∧ cC.trapped = false ∧ cC.pendingWb = none ∧ MegaImemLoaded 3 imC ∧
      getSReg cC .x2 = c3IvSp sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        imC.readWord w = imFg.readWord w) ∧
      IvLoopInv sp0 dstPtr ra mode x0 imC B1 nFg pFAlt pF pDAlt pD stEnd.eta nDe') := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  have hspC : sp = c3IvSp sp0 := hspDef
  rw [← hspC] at hinvHf hinvHd heFgN hregLd hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg
  rw [← hspC] at hnfgFg hBFg hqFg hrFg hndeFg hmodPtrFg hmodeFg hg1Int
  have ⟨hspN, hsp4', hspLo', hspHi', h288⟩ := sp_props hspC hspLo hsp4 hspHi
  have hpFN := pair_toNat hspHi' (by decide) (by decide) hinvHf
  have hpDN := pair_toNat hspHi' (by decide) (by decide) hinvHd
  have heN := sp_add_toNat hspHi' (by decide : 172 ≤ 288)
  have ⟨⟨hpdaLo, hpda4, hpdaHi32, hpdaGe, hpdaLe⟩, ⟨_, hpD4, hpDHi32, _, _⟩, hpdDisj⟩ :=
    pD_bounds hspLo' hsp4' hspHi' hpDN
  have ⟨⟨_, hpfa4, hpfaSp, hpfaHi⟩, _⟩ := pF_bounds hspLo' hsp4' hspHi' hnFg8 hpFN
  let M : Nat := if mode = 0#32 then n256 else p256
  rcases hB1iter : divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int) with ⟨d1, f1, g1, m1⟩
  dsimp only at hiter1; rw [hB1iter] at hiter1
  have hbrMd := coreIoExec_branch_tgt 3 0x444 0 .x6 .x0 100 4 0x4a8#32 0x448#32 cert_ivrBrModDe
    (by decide) (by decide) (by decide) rLd1 imFg hpcLd hntLd hnpLd hldFg
  have hcF : branchCond 0 (getSReg rLd1 .x6) (getSReg rLd1 .x0) = false := by
    rw [hregLd.2.1, c3ivr_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]
    exact c3ivr_w32_ne0 hnDe1 (by lia)
  have hbrMd' : CoreIoExec 3 [(0x444#32, .pure)] (fun c im => c = rLd1 ∧ im = imFg)
      (fun c im => c = { rLd1 with pc := 0x448#32 } ∧ im = imFg) :=
    br_drop_post (by simpa [hcF] using hbrMd)
  let rDP := evalMegaBlock c3IvrUnredDPrepOps { rLd1 with pc := 0x448#32 } imFg []
  have hblkDP := coreIoExec_of_megaBlock 3 3 0x448 c3IvrUnredDPrepOps cert_ivrUnredDPrep
    { rLd1 with pc := 0x448#32 } imFg [] rfl hntLd hnpLd hldFg (by
      dsimp only [c3IvrUnredDPrepOps, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hregLd.1,
        i64w (236 : Int64) 236#32, i64w (232 : Int64) 232#32,
        sp_loc hspLo' hsp4' hspHi' 236 (by decide) (by decide),
        sp_loc hspLo' hsp4' hspHi' 232 (by decide) (by decide), and_self])
  dsimp only at hblkDP
  have hpcDP : rDP.1.pc = 0x44e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
  have hntDP : rDP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLd
  have hnpDP : rDP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLd
  have hregDP : getSReg rDP.1 .x2 = sp ∧ getSReg rDP.1 .x6 = w32 nDe ∧
      getSReg rDP.1 .x8 = getSReg rLd1 .x8 ∧ getSReg rDP.1 .x9 = getSReg rLd1 .x9 ∧
      getSReg rDP.1 .x10 = pDAlt ∧ getSReg rDP.1 .x11 = pD ∧
      getSReg rDP.1 .x12 = sp + 172#32 ∧ getSReg rDP.1 .x27 = gOr := by
    dsimp only [rDP, c3IvrUnredDPrepOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregLd.1, hregLd.2.1,
      hregLd.2.2.2.2, i64w (236 : Int64) 236#32, i64w (232 : Int64) 232#32,
      i64w (172 : Int64) 172#32, hpdaFg, hpdFg, and_self]
  have hjD := coreIoExec_jal_tgt 3 0x44e .x1 446 2 0x60c#32 0x450#32 cert_ivrJUnredD
    (by decide) (by decide) (by decide) rDP.1 imFg hpcDP hntDP hnpDP hldFg
  let cJD := { setSReg rDP.1 .x1 0x450#32 with pc := 0x60c#32 }
  obtain ⟨trD, cD, imD, dsNew, hcmD, hexD, hpcD, hntD, hnpD, hldD, hagD, hdsNewL, hrdD,
    hdsNewInt, h14D, h15D, hspD, _, _, h27D⟩ :=
    c3_de_update_unred_exec cJD imFg pDAlt pD (sp + 172#32) (getSReg rLd1 .x8)
      (getSReg rLd1 .x9) 0x450#32 nDe hnDe1 (by lia) ds0 es0 hds0L hes0L
      (by rw [hregLd.2.2.1, hregLd.2.2.2.1]; exact huvB) rfl
      (by simp only [cJD, setSReg_trapped, hntDP])
      (by simp only [cJD, setSReg_pendingWb, hnpDP]) hldFg
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.1)
      hpdaLo hpda4 (by lia) hpD4 (by lia) hdFgN (by lia) (by lia) heFgN
      (hpdDisj.elim (fun h => Or.inl (by lia)) (fun h => Or.inr (by lia)))
      (Or.inr (Or.inl (by lia)))
  have hspD' : getSReg cD .x2 = sp :=
    hspD.trans (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.1)
  have h27D' : getSReg cD .x27 = gOr :=
    h27D.trans (by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      exact hregDP.2.2.2.2.2.2.2)
  have hdNewMod : (words32Int dsNew * (x0 : Int)) % (M : Int) =
      (2 ^ (30 * B1) * stEnd.f) % (M : Int) := by
    rw [hdsNewInt, hregLd.2.2.1, hregLd.2.2.2.1, hB1Def]
    exact de_mod_invariant_step (_g' := 0) hlinF1 hdInv heInv rfl
  have hbrDone := coreIoExec_branch_tgt 3 0x450 0 .x27 .x0 212 4 0x524#32 0x454#32
    cert_ivrBrUnredDone (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
  have hagDLoc := hagD_slot hsp4' hspHi' hpdaLe (by lia) hagD
  have hfD : readWords imD pFAlt (nFg + 1) = readWords imFg pFAlt (nFg + 1) :=
    rw_readWords_lt hagD hpfaHi hpfa4 (by lia)
  have hgD : readWords imD sp (nFg + 1) = readWords imFg sp (nFg + 1) :=
    rw_readWords_lt hagD (by lia) hsp4' (by lia)
  obtain ⟨trPreU, hcmPreU, hpreU⟩ : ∃ tr, commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg) (fun c im => c = cD ∧ im = imD) := by
    refine ⟨_, ?_,
      ((hbrMd'.trans (hblkDP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    simp only [commProj_append, show commProj [(0x444#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3IvrUnredDPrepOps (by decide),
      show commProj [(0x44e#32, .pure)] = [] from rfl, hcmD, List.nil_append]
  by_cases hg0 : gOr = 0#32
  · left
    have hcDT : branchCond 0 (getSReg cD .x27) (getSReg cD .x0) = true := by
      rw [h27D', hg0, c3ivr_getSReg_x0]; rfl
    have hbrDone' := br_drop_post (by simpa [hcDT] using hbrDone)
    have hf1Unit : stEnd.f = 1 ∨ stEnd.f = -1 := by
      have h := divstep2Iter_early_exit_f_unit (B := B1) (by lia)
        (c3iv_conv_of_mode mode hmode x0 hx1 hxM) hB1iter (hiter1.2.2.trans (hgOrIff.mp hg0))
      rw [← hiter1.2.1]; exact h
    obtain ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
      hpresEx, hosL, hrdEx, hspecEx⟩ :=
      c3iv_unred_early_done_exec { cD with pc := 0x524#32 } imD sp0 dstPtr ra mode x0
        B1 nFg nDe pFAlt pD pDAlt stEnd.f dsNew hmode (by lia) (by lia)
        hnFg1 hnFg8 hnDe1 hnDe6 hx1 hxM hf1Unit hdsNewL hdNewMod
        hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv
        (by dsimp only; rw [← hspDef]
            exact ⟨hinvHf.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2), hinvHd, hrdD,
              hfD ▸ hf1Int,
              (hagDLoc 208 (by decide) (by decide) (by decide)).trans hraFg,
              (hagDLoc 216 (by decide) (by decide) (by decide)).trans hdstFg,
              (hagDLoc 224 (by decide) (by decide) (by decide)).trans hpfFg,
              (hagDLoc 236 (by decide) (by decide) (by decide)).trans hpdaFg,
              (hagDLoc 248 (by decide) (by decide) (by decide)).trans hBFg,
              (hagDLoc 260 (by decide) (by decide) (by decide)).trans hndeFg,
              (hagDLoc 264 (by decide) (by decide) (by decide)).trans hmodPtrFg,
              (hagDLoc 268 (by decide) (by decide) (by decide)).trans hmodeFg⟩)
        rfl hntD hnpD hldD (by rw [getSReg_with_pc, ← hspDef]; exact hspD')
    refine ⟨_, cEx, imEnd, os, ?_, (hpreU.trans hbrDone').trans hexEx,
      hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
      fun w hw1 hw2 => (hpresEx w hw1 hw2).trans
        (hagD_frame hspN hspHi h288 hpdaGe hpdaLe (by lia) hagD hw1),
      hosL, hrdEx, hspecEx⟩
    simp only [commProj_append, hcmPreU, show commProj [(0x450#32, .pure)] = [] from rfl, hcmEx,
      List.nil_append]
  · right
    have hB1Lt20 : B1 < 20 := by
      by_cases h20 : B1 = 20
      · have hc := c3iv_conv_of_mode mode hmode x0 hx1 hxM d1 f1 g1 m1
          (by rw [show safeGcdSteps600 = 30 * B1 by rw [h20]; rfl]; exact hB1iter)
        exact absurd (hgOrIff.mpr (hiter1.2.2.symm.trans hc.2)) hg0
      · lia
    have hcDF : branchCond 0 (getSReg cD .x27) (getSReg cD .x0) = false := by
      rw [h27D', c3ivr_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hg0
    have hbrDone' := br_drop_post (by simpa [hcDF] using hbrDone)
    have heNewMod : ((stEnd.q * words32Int ds0 + stEnd.r * words32Int es0) * (x0 : Int)) %
        (M : Int) = (2 ^ (30 * B1) * stEnd.g) % (M : Int) := by
      rw [hB1Def]
      exact de_mod_invariant_step (_g' := 0) hlinG1 hdInv heInv rfl
    obtain ⟨trC, cC, imC, nDe', hcmC, hexC, hpcC, hntC, hnpC, hldC, hspCont, hagC, hinvC⟩ :=
      c3iv_de_unred_cont_exec { cD with pc := 0x454#32 } imD sp0 dstPtr ra mode x0
        B1 nFg nDe pFAlt pF pD pDAlt stEnd.eta stEnd.f stEnd.g stEnd.q stEnd.r
        ds0 es0 dsNew hmode (by lia) (Nat.le_of_lt hB1Lt20) hnFg1 hnFg8 hnDe1 hnDe6 hds0L hes0L
        hdsNewL hqrB hdNewMod heNewMod hspLo hsp4 hspHi
        (by dsimp only; rw [← hspDef]
            exact ⟨hinvHf.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩), hinvHd,
              (rw_readWords_disj hagD (by lia) hpD4 hpda4 (by lia) (by lia) hpdDisj).trans hdFgN,
              (rw_readWords_gt hagD (by lia) (by lia) (by lia)).trans heFgN,
              hrdD, hfD ▸ hf1Int, hgD ▸ hg1Int,
              (hagDLoc 208 (by decide) (by decide) (by decide)).trans hraFg,
              (hagDLoc 216 (by decide) (by decide) (by decide)).trans hdstFg,
              (by rw [hagDLoc 220 (by decide) (by decide) (by decide)]; exact hetaFg),
              (hagDLoc 224 (by decide) (by decide) (by decide)).trans hpfFg,
              (hagDLoc 228 (by decide) (by decide) (by decide)).trans hpfaFg,
              (hagDLoc 232 (by decide) (by decide) (by decide)).trans hpdFg,
              (hagDLoc 236 (by decide) (by decide) (by decide)).trans hpdaFg,
              (hagDLoc 240 (by decide) (by decide) (by decide)).trans hnfgFg,
              (hagDLoc 248 (by decide) (by decide) (by decide)).trans hBFg,
              (by rw [hagDLoc 252 (by decide) (by decide) (by decide)]; exact hqFg),
              (by rw [hagDLoc 256 (by decide) (by decide) (by decide)]; exact hrFg),
              (hagDLoc 260 (by decide) (by decide) (by decide)).trans hndeFg,
              (hagDLoc 264 (by decide) (by decide) (by decide)).trans hmodPtrFg,
              (hagDLoc 268 (by decide) (by decide) (by decide)).trans hmodeFg⟩)
        (by rw [getSReg_with_pc]; exact h14D) (by rw [getSReg_with_pc]; exact h15D)
        (by dsimp only; rw [hB1iter]; exact ⟨hiter1.1, hiter1.2.1, hiter1.2.2, hf1Odd, hf1Bnd,
          hg1Bnd, heta1B⟩)
        rfl hntD hnpD hldD (by rw [getSReg_with_pc, ← hspDef]; exact hspD')
    refine ⟨hB1Lt20, _, cC, imC, nDe', ?_, (hpreU.trans hbrDone').trans hexC,
      hpcC, hntC, hnpC, hldC, hspCont,
      fun w hw1 => (agree_frame_lift hspN hspHi h288 (by decide) (hspDef ▸ hagC) w hw1).trans
        (hagD_frame hspN hspHi h288 hpdaGe hpdaLe (by lia) hagD hw1),
      hinvC⟩
    simp only [commProj_append, hcmPreU, show commProj [(0x450#32, .pure)] = [] from rfl, hcmC,
      List.nil_append]

private theorem c3_iv_batch_mod_exec (rLd1 : CSt) (imFg : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B B1 nFg : Nat) (pF pFAlt pD pDAlt : W32) (stEnd : DivstepMatState) (gOr : W32)
    (ds0 es0 : L32) (fB gB : Int)
    (hB1Def : B1 = B + 1) (hB20 : B < 20) (hmode : mode = 0#32 ∨ mode = 1#32)
    (hx1 : 1 ≤ x0) (hxM : x0 < (if mode = 0#32 then n256 else p256))
    (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdstLo : megaImageBytes 3 ≤ dstPtr.toNat) (hdst4 : dstPtr.toNat % 4 = 0)
    (hdstHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdstDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hinvHf : (pF = c3IvSp sp0 + 36#32 ∧ pFAlt = c3IvSp sp0 + 72#32) ∨
      (pF = c3IvSp sp0 + 72#32 ∧ pFAlt = c3IvSp sp0 + 36#32))
    (hinvHd : (pD = c3IvSp sp0 + 108#32 ∧ pDAlt = c3IvSp sp0 + 140#32) ∨
      (pD = c3IvSp sp0 + 140#32 ∧ pDAlt = c3IvSp sp0 + 108#32))
    (hds0L : ds0.length = 8) (hes0L : es0.length = 8)
    (hdRdFg : readWords imFg pD 8 = ds0) (heRdFg : readWords imFg (c3IvSp sp0 + 172#32) 8 = es0)
    (hdInv : ((words32Nat ds0 : Int) * (x0 : Int)) %
        ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * fB) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (heInv : ((words32Nat es0 : Int) * (x0 : Int)) %
        ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * gB) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hpcLd : rLd1.pc = 0x444#32) (hntLd : rLd1.trapped = false) (hnpLd : rLd1.pendingWb = none)
    (hldFg : MegaImemLoaded 3 imFg)
    (hregLd : getSReg rLd1 .x2 = c3IvSp sp0 ∧ getSReg rLd1 .x6 = 0#32 ∧
      (getSReg rLd1 .x8).toInt = stEnd.u ∧ (getSReg rLd1 .x9).toInt = stEnd.v ∧
      getSReg rLd1 .x27 = gOr)
    (huvB : stEnd.u.natAbs + stEnd.v.natAbs ≤ 2 ^ 30)
    (hqrB : stEnd.q.natAbs + stEnd.r.natAbs ≤ 2 ^ 30)
    (hgOrIff : gOr = 0#32 ↔ stEnd.g = 0)
    (hraFg : imFg.readWord ((c3IvSp sp0 + 208#32).extractLsb' 2 10) = ra)
    (hdstFg : imFg.readWord ((c3IvSp sp0 + 216#32).extractLsb' 2 10) = dstPtr)
    (hetaFg : (imFg.readWord ((c3IvSp sp0 + 220#32).extractLsb' 2 10)).toInt = stEnd.eta)
    (hpfFg : imFg.readWord ((c3IvSp sp0 + 224#32).extractLsb' 2 10) = pFAlt)
    (hpfaFg : imFg.readWord ((c3IvSp sp0 + 228#32).extractLsb' 2 10) = pF)
    (hpdFg : imFg.readWord ((c3IvSp sp0 + 232#32).extractLsb' 2 10) = pD)
    (hpdaFg : imFg.readWord ((c3IvSp sp0 + 236#32).extractLsb' 2 10) = pDAlt)
    (hnfgFg : imFg.readWord ((c3IvSp sp0 + 240#32).extractLsb' 2 10) = w32 nFg)
    (hBFg : imFg.readWord ((c3IvSp sp0 + 248#32).extractLsb' 2 10) = w32 B1)
    (hqFg : (imFg.readWord ((c3IvSp sp0 + 252#32).extractLsb' 2 10)).toInt = stEnd.q)
    (hrFg : (imFg.readWord ((c3IvSp sp0 + 256#32).extractLsb' 2 10)).toInt = stEnd.r)
    (hndeFg : imFg.readWord ((c3IvSp sp0 + 260#32).extractLsb' 2 10) = 0#32)
    (hmodPtrFg : imFg.readWord ((c3IvSp sp0 + 264#32).extractLsb' 2 10) =
      (if mode = 0#32 then 0x0a90#32 else 0x0a70#32))
    (hmodeFg : imFg.readWord ((c3IvSp sp0 + 268#32).extractLsb' 2 10) = mode)
    (hf1Int : words32Int (readWords imFg pFAlt (nFg + 1)) = stEnd.f)
    (hg1Int : words32Int (readWords imFg (c3IvSp sp0) (nFg + 1)) = stEnd.g)
    (hf1Bnd : stEnd.f.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (hg1Bnd : stEnd.g.natAbs < 2 ^ (32 * (nFg + 1) - 1))
    (heta1B : stEnd.eta.natAbs ≤ 60 * B1 + 1) (hf1Odd : stEnd.f % 2 = 1)
    (hlinF1 : stEnd.u * fB + stEnd.v * gB = 2 ^ 30 * stEnd.f)
    (hlinG1 : stEnd.q * fB + stEnd.r * gB = 2 ^ 30 * stEnd.g)
    (hiter1 : let M : Nat := if mode = 0#32 then n256 else p256
      let (d1, f1, g1, _) := divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int)
      d1 = -(2 * stEnd.eta + 1) ∧ f1 = stEnd.f ∧ g1 = stEnd.g) :
    (∃ tr cEx imEnd os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg)
        (fun c im => c = cEx ∧ im = imEnd ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cEx.pc = ra ∧ cEx.trapped = false ∧ cEx.pendingWb = none ∧ MegaImemLoaded 3 imEnd ∧
      getSReg cEx .x1 = ra ∧ getSReg cEx .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        imEnd.readWord w = imFg.readWord w) ∧
      os.length = 8 ∧ readWords imEnd dstPtr 8 = os ∧
      (if mode = 0#32 then
         words32Nat os = (ordInvChain x0 * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * x0) % p256 = 2 ^ 600 % p256)) ∨
    (B1 < 20 ∧ ∃ tr cC imC,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg)
        (fun c im => c = cC ∧ im = imC ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cC.pc = 0x4d2#32 ∧ cC.trapped = false ∧ cC.pendingWb = none ∧ MegaImemLoaded 3 imC ∧
      getSReg cC .x2 = c3IvSp sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 0x160) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        imC.readWord w = imFg.readWord w) ∧
      IvLoopInv sp0 dstPtr ra mode x0 imC B1 nFg pFAlt pF pDAlt pD stEnd.eta 0) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  have hspC : sp = c3IvSp sp0 := hspDef
  rw [← hspC] at hinvHf hinvHd heRdFg hregLd hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg
  rw [← hspC] at hnfgFg hBFg hqFg hrFg hndeFg hmodPtrFg hmodeFg hg1Int
  have ⟨hspN, hsp4', hspLo', hspHi', h288⟩ := sp_props hspC hspLo hsp4 hspHi
  have hpFN := pair_toNat hspHi' (by decide) (by decide) hinvHf
  have hpDN := pair_toNat hspHi' (by decide) (by decide) hinvHd
  have heN := sp_add_toNat hspHi' (by decide : 172 ≤ 288)
  have ⟨⟨hpdaLo, hpda4, hpdaHi32, hpdaGe, hpdaLe⟩, ⟨hpDLo, hpD4, hpDHi32, _, _⟩, hpdDisj⟩ :=
    pD_bounds hspLo' hsp4' hspHi' hpDN
  have ⟨⟨_, hpfa4, hpfaSp, hpfaHi⟩, _⟩ := pF_bounds hspLo' hsp4' hspHi' hnFg8 hpFN
  let M : Nat := if mode = 0#32 then n256 else p256
  rcases hB1iter : divstep2Iter (30 * B1) 1 (M : Int) (x0 : Int) with ⟨d1, f1, g1, m1⟩
  dsimp only at hiter1; rw [hB1iter] at hiter1
  have hbrMd := coreIoExec_branch_tgt 3 0x444 0 .x6 .x0 100 4 0x4a8#32 0x448#32 cert_ivrBrModDe
    (by decide) (by decide) (by decide) rLd1 imFg hpcLd hntLd hnpLd hldFg
  have hcT : branchCond 0 (getSReg rLd1 .x6) (getSReg rLd1 .x0) = true := by
    rw [hregLd.2.1, c3ivr_getSReg_x0]; rfl
  have hbrMd' := br_drop_post (by simpa [hcT] using hbrMd)
  let rDP := evalMegaBlock c3IvrModDPrepOps { rLd1 with pc := 0x4a8#32 } imFg []
  have hblkDP := coreIoExec_of_megaBlock 3 4 0x4a8 c3IvrModDPrepOps cert_ivrModDPrep
    { rLd1 with pc := 0x4a8#32 } imFg [] rfl hntLd hnpLd hldFg (by
      dsimp only [c3IvrModDPrepOps, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregLd.1,
        i64w (236 : Int64) 236#32, i64w (232 : Int64) 232#32, i64w (268 : Int64) 268#32,
        sp_loc hspLo' hsp4' hspHi' 236 (by decide) (by decide),
        sp_loc hspLo' hsp4' hspHi' 232 (by decide) (by decide),
        sp_loc hspLo' hsp4' hspHi' 268 (by decide) (by decide), and_self])
  dsimp only at hblkDP
  have hpcDP : rDP.1.pc = 0x4b2#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
  have hntDP : rDP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLd
  have hnpDP : rDP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLd
  have hregDP : getSReg rDP.1 .x2 = sp ∧ getSReg rDP.1 .x7 = mode ∧
      getSReg rDP.1 .x8 = getSReg rLd1 .x8 ∧ getSReg rDP.1 .x9 = getSReg rLd1 .x9 ∧
      getSReg rDP.1 .x10 = pDAlt ∧ getSReg rDP.1 .x11 = pD ∧
      getSReg rDP.1 .x12 = sp + 172#32 ∧ getSReg rDP.1 .x27 = gOr := by
    dsimp only [rDP, c3IvrModDPrepOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
      hregLd.1, hregLd.2.2.2.2, i64w (236 : Int64) 236#32, i64w (232 : Int64) 232#32,
      i64w (172 : Int64) 172#32, i64w (268 : Int64) 268#32, hpdaFg, hpdFg, hmodeFg, and_self]
  have hjD := coreIoExec_jal_tgt 3 0x4b2 .x1 714 2 0x77c#32 0x4b4#32 cert_ivrJModD
    (by decide) (by decide) (by decide) rDP.1 imFg hpcDP hntDP hnpDP hldFg
  let cJD := { setSReg rDP.1 .x1 0x4b4#32 with pc := 0x77c#32 }
  obtain ⟨trD, cD, imD, dsNew, hcmD, hexD, hpcD, hntD, hnpD, hldD, hagD, hdsNewL, hrdD,
    hmodD, hspD, _, _, _, h27D⟩ :=
    c3_iv_update_de_exec cJD imFg pDAlt pD (sp + 172#32) (getSReg rLd1 .x8)
      (getSReg rLd1 .x9) mode 0x4b4#32 ds0 es0 hds0L hes0L
      (by rw [hregLd.2.2.1, hregLd.2.2.2.1]; exact huvB) rfl
      (by simp only [cJD, setSReg_trapped, hntDP])
      (by simp only [cJD, setSReg_pendingWb, hnpDP]) hldFg
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.2.1)
      hpdaLo hpda4 hpdaHi32 hpDLo hpD4 hpDHi32 hdRdFg
      (Nat.le_trans hspLo' (by lia)) (by lia) (by lia) heRdFg hpdDisj
      (Or.inr (Or.inl (by lia)))
  have hspD' : getSReg cD .x2 = sp :=
    hspD.trans (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregDP.1)
  have h27D' : getSReg cD .x27 = gOr :=
    h27D.trans (by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      exact hregDP.2.2.2.2.2.2.2)
  have hMcast : (if mode = 0#32 then (n256 : Int) else (p256 : Int)) = (M : Int) := by
    rcases hmode with rfl | rfl <;> rfl
  have hdNewMod : ((words32Nat dsNew : Int) * (x0 : Int)) % (M : Int) =
      (2 ^ (30 * B1) * stEnd.f) % (M : Int) := by
    rw [hMcast, hregLd.2.2.1, hregLd.2.2.2.1] at hmodD
    rw [hB1Def]
    exact de_mod_invariant_step (_g' := 0) hlinF1 hdInv heInv hmodD
  have hbrDone := coreIoExec_branch_tgt 3 0x4b4 0 .x27 .x0 130 4 0x536#32 0x4b8#32 cert_ivrBrModDone
    (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
  have hagDLoc := hagD_slot hsp4' hspHi' hpdaLe (by decide) hagD
  have hfD : readWords imD pFAlt (nFg + 1) = readWords imFg pFAlt (nFg + 1) :=
    rw_readWords_lt hagD hpfaHi hpfa4 (by lia)
  have hgD : readWords imD sp (nFg + 1) = readWords imFg sp (nFg + 1) :=
    rw_readWords_lt hagD (by lia) hsp4' (by lia)
  obtain ⟨trPreM, hcmPreM, hpreM⟩ : ∃ tr, commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = rLd1 ∧ im = imFg) (fun c im => c = cD ∧ im = imD) := by
    refine ⟨_, ?_,
      ((hbrMd'.trans (hblkDP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    simp only [commProj_append, show commProj [(0x444#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3IvrModDPrepOps (by decide),
      show commProj [(0x4b2#32, .pure)] = [] from rfl, hcmD, List.nil_append]
  by_cases hg0 : gOr = 0#32
  · left
    have hcDT : branchCond 0 (getSReg cD .x27) (getSReg cD .x0) = true := by
      rw [h27D', hg0, c3ivr_getSReg_x0]; rfl
    have hbrDone' := br_drop_post (by simpa [hcDT] using hbrDone)
    have hf1Unit : stEnd.f = 1 ∨ stEnd.f = -1 := by
      have h := divstep2Iter_early_exit_f_unit (B := B1) (by lia)
        (c3iv_conv_of_mode mode hmode x0 hx1 hxM) hB1iter (hiter1.2.2.trans (hgOrIff.mp hg0))
      rw [← hiter1.2.1]; exact h
    obtain ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
      hpresEx, hosL, hrdEx, hspecEx⟩ :=
      c3iv_mod_early_done_exec { cD with pc := 0x536#32 } imD sp0 dstPtr ra mode x0
        B1 nFg pFAlt pD pDAlt stEnd.f dsNew hmode (by lia) (by lia)
        hnFg1 hnFg8 hx1 hxM hf1Unit hdsNewL hdNewMod
        hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv
        (by dsimp only; rw [← hspDef]
            exact ⟨hinvHf.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2), hinvHd, hrdD,
              hfD ▸ hf1Int,
              (hagDLoc 208 (by decide) (by decide) (by decide)).trans hraFg,
              (hagDLoc 216 (by decide) (by decide) (by decide)).trans hdstFg,
              (hagDLoc 224 (by decide) (by decide) (by decide)).trans hpfFg,
              (hagDLoc 236 (by decide) (by decide) (by decide)).trans hpdaFg,
              (hagDLoc 248 (by decide) (by decide) (by decide)).trans hBFg,
              (hagDLoc 264 (by decide) (by decide) (by decide)).trans hmodPtrFg,
              (hagDLoc 268 (by decide) (by decide) (by decide)).trans hmodeFg⟩)
        rfl hntD hnpD hldD (by rw [getSReg_with_pc, ← hspDef]; exact hspD')
    refine ⟨_, cEx, imEnd, os, ?_, (hpreM.trans hbrDone').trans hexEx,
      hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
      fun w hw1 hw2 => (hpresEx w hw1 hw2).trans
        (hagD_frame hspN hspHi h288 hpdaGe hpdaLe (by decide) hagD hw1),
      hosL, hrdEx, hspecEx⟩
    simp only [commProj_append, hcmPreM, show commProj [(0x4b4#32, .pure)] = [] from rfl, hcmEx,
      List.nil_append]
  · right
    have hB1Lt20 : B1 < 20 := by
      by_cases h20 : B1 = 20
      · have hc := c3iv_conv_of_mode mode hmode x0 hx1 hxM d1 f1 g1 m1
          (by rw [show safeGcdSteps600 = 30 * B1 by rw [h20]; rfl]; exact hB1iter)
        exact absurd (hgOrIff.mpr (hiter1.2.2.symm.trans hc.2)) hg0
      · lia
    have hcDF : branchCond 0 (getSReg cD .x27) (getSReg cD .x0) = false := by
      rw [h27D', c3ivr_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hg0
    have hbrDone' := br_drop_post (by simpa [hcDF] using hbrDone)
    have heNewMod : ((stEnd.q * (words32Nat ds0 : Int) + stEnd.r * (words32Nat es0 : Int)) *
        (x0 : Int)) % (M : Int) = (2 ^ (30 * B1) * stEnd.g) % (M : Int) := by
      rw [hB1Def]
      exact de_mod_invariant_step (_g' := 0) hlinG1 hdInv heInv rfl
    obtain ⟨trC, cC, imC, hcmC, hexC, hpcC, hntC, hnpC, hldC, hspCont, hagC, hinvC⟩ :=
      c3iv_de_mod_cont_exec { cD with pc := 0x4b8#32 } imD sp0 dstPtr ra mode x0
        B1 nFg pFAlt pF pD pDAlt stEnd.eta stEnd.f stEnd.g stEnd.q stEnd.r
        ds0 es0 dsNew hmode (by lia) (Nat.le_of_lt hB1Lt20) hnFg1 hnFg8 hds0L hes0L
        hdsNewL hqrB hdNewMod heNewMod hspLo hsp4 hspHi
        (by dsimp only; rw [← hspDef]
            exact ⟨hinvHf.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩), hinvHd,
              (rw_readWords_disj hagD hpDHi32 hpD4 hpda4 (by decide) (by decide) hpdDisj).trans
                hdRdFg,
              (rw_readWords_gt hagD (by lia) (by lia) (by lia)).trans heRdFg,
              hrdD, hfD ▸ hf1Int, hgD ▸ hg1Int,
              (hagDLoc 208 (by decide) (by decide) (by decide)).trans hraFg,
              (hagDLoc 216 (by decide) (by decide) (by decide)).trans hdstFg,
              (by rw [hagDLoc 220 (by decide) (by decide) (by decide)]; exact hetaFg),
              (hagDLoc 224 (by decide) (by decide) (by decide)).trans hpfFg,
              (hagDLoc 228 (by decide) (by decide) (by decide)).trans hpfaFg,
              (hagDLoc 232 (by decide) (by decide) (by decide)).trans hpdFg,
              (hagDLoc 236 (by decide) (by decide) (by decide)).trans hpdaFg,
              (hagDLoc 240 (by decide) (by decide) (by decide)).trans hnfgFg,
              (hagDLoc 248 (by decide) (by decide) (by decide)).trans hBFg,
              (by rw [hagDLoc 252 (by decide) (by decide) (by decide)]; exact hqFg),
              (by rw [hagDLoc 256 (by decide) (by decide) (by decide)]; exact hrFg),
              (hagDLoc 260 (by decide) (by decide) (by decide)).trans hndeFg,
              (hagDLoc 264 (by decide) (by decide) (by decide)).trans hmodPtrFg,
              (hagDLoc 268 (by decide) (by decide) (by decide)).trans hmodeFg⟩)
        (by dsimp only; rw [hB1iter]; exact ⟨hiter1.1, hiter1.2.1, hiter1.2.2, hf1Odd, hf1Bnd,
          hg1Bnd, heta1B⟩)
        rfl hntD hnpD hldD (by rw [getSReg_with_pc, ← hspDef]; exact hspD')
    refine ⟨hB1Lt20, _, cC, imC, ?_, (hpreM.trans hbrDone').trans hexC,
      hpcC, hntC, hnpC, hldC, hspCont,
      fun w hw1 => (agree_frame_lift hspN hspHi h288 (by decide) (hspDef ▸ hagC) w hw1).trans
        (hagD_frame hspN hspHi h288 hpdaGe hpdaLe (by decide) hagD hw1),
      hinvC⟩
    simp only [commProj_append, hcmPreM, show commProj [(0x4b4#32, .pure)] = [] from rfl, hcmC,
      List.nil_append]

private theorem c3_iv_batch_loop_exec (rem : Nat) (hrem20 : rem ≤ 20) :
    ∀ (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
      (x0 B nFg nDe : Nat) (pF pFAlt pD pDAlt : W32) (eta : Int),
      rem = 20 - B → B < 20 →
      (mode = 0#32 ∨ mode = 1#32) →
      1 ≤ x0 → x0 < (if mode = 0#32 then n256 else p256) →
      megaImageBytes 3 + 0x160 ≤ sp0.toNat → sp0.toNat % 4 = 0 → sp0.toNat ≤ 0x1000 →
      megaImageBytes 3 ≤ dstPtr.toNat → dstPtr.toNat % 4 = 0 → dstPtr.toNat + 32 ≤ 0x1000 →
      (sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160) →
      ra &&& ~~~1#32 = ra →
      IvLoopInv sp0 dstPtr ra mode x0 im0 B nFg pF pFAlt pD pDAlt eta nDe →
      c0.pc = 0x3d0#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x2 = c3IvSp sp0 →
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
  have hw6 : isWritableSReg .x6 = true := by decide
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrem hB20; lia
  | succ rem' ih =>
    intro c0 im0 sp0 dstPtr ra mode x0 B nFg nDe pF pFAlt pD pDAlt eta hrem hB20 hmode hx1 hxM
      hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv hinv hpc hnt hnp hld hsp
    obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
    have hspC : sp = c3IvSp sp0 := hspDef
    have ⟨hspN, hsp4', hspLo', hspHi', h288⟩ := sp_props hspC hspLo hsp4 hspHi
    have hinvHd := hinv.hdPair; rw [← hspC] at hinvHd
    have hpDN := pair_toNat hspHi' (by decide) (by decide) hinvHd
    have heN := sp_add_toNat hspHi' (by decide : 172 ≤ 288)
    have ⟨_, ⟨_, _, hpDHi8, _, _⟩, _⟩ := pD_bounds hspLo' hsp4' hspHi' hpDN
    let M : Nat := if mode = 0#32 then n256 else p256
    obtain ⟨B1, hB1Def⟩ : ∃ x, x = B + 1 := ⟨_, rfl⟩
    have hremLe : rem' ≤ 20 := by lia
    have hremB1 : rem' = 20 - B1 := by lia
    have hfg0 := c3_iv_fg_stage_exec c0 im0 sp0 dstPtr ra mode x0 B nFg nDe pF pFAlt pD pDAlt
      eta hmode hB20 hspLo hsp4 hspHi hinv hpc hnt hnp hld hsp
    rcases hBiter : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
    rw [← hB1Def] at hfg0
    dsimp only at hfg0
    rw [hBiter] at hfg0
    rcases hfg0 with ⟨stEnd, trFg, cFg, imFg, gOr, hcmFg, hexFg, hpcFg, hntFg, hnpFg, hldFg, hspFg,
      huFg, hvFg, h13Fg, h14Fg, h27Fg, hgOrIff, hagFg, hraFg, hdstFg, hetaFg, hpfFg, hpfaFg,
      hpdFg, hpdaFg, hnfgFg, hBFg, hqFg, hrFg, hndeFg, hmodPtrFg, hmodeFg, hdRdFg, _, heRdFg,
      hf1Int, hg1Int, hf1Bnd, hg1Bnd, heta1B, hf1Odd, huvB, hqrB, hlinF1, hlinG1, hiter1⟩
    have hfgFrame := agree_frame_sp hspN hspHi h288 (hspDef ▸ hagFg)
    by_cases hB0 : B = 0
    · have hB1Eq1 : B1 = 1 := by lia
      have h0eq : fB = (M : Int) ∧ gB = (x0 : Int) := by
        have h0 := hBiter; rw [hB0, Nat.mul_zero] at h0
        simp only [divstep2Iter, Prod.mk.injEq] at h0; exact ⟨h0.2.1.symm, h0.2.2.1.symm⟩
      rw [h0eq.1, h0eq.2] at hlinF1 hlinG1
      rw [hinv.hde0 hB0] at hndeFg
      obtain ⟨trB0, cE1, imE1, hcmB0, hexB0, hpcE1, hntE1, hnpE1, hldE1, hspE1, hpresB0, hinv1⟩ :=
        c3_iv_batch_b0_exec cFg imFg sp0 dstPtr ra mode x0 B1 nFg pF pFAlt pD pDAlt stEnd gOr
          hB1Eq1 hmode hx1 hxM hinv.hnFg1 hinv.hnFg8 hspLo hsp4 hspHi hinv.hfPair hinv.hdPair
          hpcFg hntFg hnpFg hldFg hspFg hvFg h13Fg h14Fg h27Fg hgOrIff
          hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg hnfgFg hBFg
          hrFg hndeFg hmodPtrFg hmodeFg hf1Int hg1Int
          hf1Bnd hg1Bnd heta1B hf1Odd hlinF1 hlinG1 hiter1
      obtain ⟨trTr, cTr, imTr, k', hcmTr, hexTr, hpcTr, hntTr, hnpTr, hldTr, hspTr, hpresTr,
        hinvTr⟩ :=
        c3_iv_trim_step_exec cE1 imE1 sp0 dstPtr ra mode x0 B1 nFg 1 pFAlt pF pDAlt pD stEnd.eta
          hspLo hsp4 hspHi hinv1 hpcE1 hntE1 hnpE1 hldE1 hspE1
      obtain ⟨trR, c1, im1, os, hcmR, hexR, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hpresR, hosL, hrd1,
        hspec1⟩ :=
        ih hremLe cTr imTr sp0 dstPtr ra mode x0 B1 k' 1 pFAlt pF pDAlt pD stEnd.eta
          hremB1 (by lia) hmode hx1 hxM hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv
          hinvTr hpcTr hntTr hnpTr hldTr hspTr
      refine ⟨_, c1, im1, os, ?_,
        (((hexFg.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hexB0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexTr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hld1, h1_1, h2_1,
        fun w hw1 hw2 => by rw [hpresR w hw1 hw2, hpresTr w hw1, hpresB0 w hw1, hfgFrame w hw1],
        hosL, hrd1, hspec1⟩
      simp only [commProj_append, hcmFg, hcmB0, hcmTr, hcmR, List.nil_append]
    · have hbrB1 := coreIoExec_branch_tgt 3 0x426 1 .x13 .x14 26 4 0x440#32 0x42a#32 cert_ivrBrNotB1
        (by decide) (by decide) (by decide) cFg imFg hpcFg hntFg hnpFg hldFg
      have hcT : branchCond 1 (getSReg cFg .x13) (getSReg cFg .x14) = true := by
        rw [h13Fg, h14Fg]; simp only [branchCond, bne_iff_ne]
        exact c3ivr_w32_ne1 (by lia) (by lia)
      have hbrB1' := br_drop_post (by simpa [hcT] using hbrB1)
      have hspFg' : getSReg cFg .x2 = sp := hspFg.trans hspC.symm
      have hndeFg' : imFg.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe := by
        rw [hspC]; exact hndeFg
      let rLd := evalMegaBlock c3IvrLdNdeOps { cFg with pc := 0x440#32 } imFg []
      have hblkLd := coreIoExec_of_megaBlock 3 1 0x440 c3IvrLdNdeOps cert_ivrLdNde
        { cFg with pc := 0x440#32 } imFg [] rfl hntFg hnpFg hldFg (by
          dsimp only [c3IvrLdNdeOps, MegaBlockPre, MegaMiniPre]
          simp only [getSReg_with_pc, hspFg', i64w (260 : Int64) 260#32,
            sp_loc hspLo' hsp4' hspHi' 260 (by decide) (by decide), and_self])
      dsimp only at hblkLd
      have hpcLd : rLd.1.pc = 0x444#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntLd : rLd.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFg
      have hnpLd : rLd.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFg
      have hregLd : getSReg rLd.1 .x2 = c3IvSp sp0 ∧ getSReg rLd.1 .x6 = w32 nDe ∧
          (getSReg rLd.1 .x8).toInt = stEnd.u ∧ (getSReg rLd.1 .x9).toInt = stEnd.v ∧
          getSReg rLd.1 .x27 = gOr := by
        dsimp only [rLd, c3IvrLdNdeOps, evalMegaBlock, execMegaMini]
        simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte,
          hspFg', h27Fg, i64w (260 : Int64) 260#32 (by decide), hndeFg', huFg, hvFg, and_self]
        exact ⟨hspC, trivial⟩
      obtain ⟨trPreLd, hcmPreLd, hpreLd⟩ : ∃ tr, commProj tr = [] ∧
          CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = rLd.1 ∧ im = imFg) := by
        refine ⟨_, ?_,
          ((hexFg.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrB1').trans
            (hblkLd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
        simp only [commProj_append, hcmFg, show commProj [(0x426#32, .pure)] = [] from rfl,
          c3_commProj_evalMegaBlock_free c3IvrLdNdeOps (by decide), List.nil_append]
      have hdeP := hinv.hdePos (Nat.pos_of_ne_zero hB0); dsimp only at hdeP
      rw [hBiter, ← hspC] at hdeP
      rcases hdeP with ⟨hnDe1, hnDe6, hdInv, heInv⟩ | ⟨hnDe0, hdInv, heInv⟩
      · have hnDeLe8 : nDe ≤ 8 := Nat.le_trans hnDe6 (by decide)
        have hdFgN : readWords imFg pD nDe = readWords im0 pD nDe := by
          rw [readWords_take_prefix imFg pD 8 nDe hnDeLe8 hpDHi8,
            hdRdFg, ← readWords_take_prefix im0 pD 8 nDe hnDeLe8 hpDHi8]
        have heFgN : readWords imFg (c3IvSp sp0 + 172#32) nDe =
            readWords im0 (sp + 172#32) nDe := by
          have heRdSp : readWords imFg (sp + 172#32) 8 = readWords im0 (sp + 172#32) 8 := by
            rw [hspDef]; exact heRdFg
          rw [← hspC, readWords_take_prefix imFg (sp + 172#32) 8 nDe hnDeLe8 (by lia),
            heRdSp, ← readWords_take_prefix im0 (sp + 172#32) 8 nDe hnDeLe8 (by lia)]
        rcases c3_iv_batch_unred_exec rLd.1 imFg sp0 dstPtr ra mode x0 B B1 nFg nDe
            pF pFAlt pD pDAlt stEnd gOr (readWords im0 pD nDe) (readWords im0 (sp + 172#32) nDe)
            fB gB hB1Def hB20 hmode hx1 hxM hinv.hnFg1 hinv.hnFg8 hnDe1 hnDe6
            hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv hinv.hfPair hinv.hdPair
            (readWords_length ..) (readWords_length ..) hdFgN heFgN hdInv heInv
            hpcLd hntLd hnpLd hldFg hregLd huvB hqrB hgOrIff
            hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg hnfgFg hBFg
            hqFg hrFg hndeFg hmodPtrFg hmodeFg hf1Int hg1Int
            hf1Bnd hg1Bnd heta1B hf1Odd hlinF1 hlinG1 hiter1 with
          ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, hpresEx,
            hosL, hrdEx, hspecEx⟩ |
          ⟨hB1Lt20, trC, cC, imC, nDe', hcmC, hexC, hpcC, hntC, hnpC, hldC, hspC', hpresC, hinvC⟩
        · exact ⟨_, cEx, imEnd, os,
            by simp only [commProj_append, hcmPreLd, hcmEx, List.nil_append],
            hpreLd.trans hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
            fun w hw1 hw2 => (hpresEx w hw1 hw2).trans (hfgFrame w hw1), hosL, hrdEx, hspecEx⟩
        · obtain ⟨trTr, cTr, imTr, k', hcmTr, hexTr, hpcTr, hntTr, hnpTr, hldTr, hspTr, hpresTr,
            hinvTr⟩ :=
            c3_iv_trim_step_exec cC imC sp0 dstPtr ra mode x0 B1 nFg nDe' pFAlt pF pDAlt pD
              stEnd.eta hspLo hsp4 hspHi hinvC hpcC hntC hnpC hldC hspC'
          obtain ⟨trR, c1, im1, os, hcmR, hexR, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hpresR, hosL,
            hrd1, hspec1⟩ :=
            ih hremLe cTr imTr sp0 dstPtr ra mode x0 B1 k' nDe' pFAlt pF pDAlt pD stEnd.eta
              hremB1 hB1Lt20 hmode hx1 hxM hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv
              hinvTr hpcTr hntTr hnpTr hldTr hspTr
          exact ⟨_, c1, im1, os,
            by simp only [commProj_append, hcmPreLd, hcmC, hcmTr, hcmR, List.nil_append],
            ((hpreLd.trans (hexC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
              (hexTr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
            hpc1, hnt1, hnp1, hld1, h1_1, h2_1,
            fun w hw1 hw2 => by rw [hpresR w hw1 hw2, hpresTr w hw1, hpresC w hw1, hfgFrame w hw1],
            hosL, hrd1, hspec1⟩
      · subst hnDe0
        have heRdMod : readWords imFg (c3IvSp sp0 + 172#32) 8 = readWords im0 (sp + 172#32) 8 := by
          rw [hspC]; exact heRdFg
        rcases c3_iv_batch_mod_exec rLd.1 imFg sp0 dstPtr ra mode x0 B B1 nFg
            pF pFAlt pD pDAlt stEnd gOr (readWords im0 pD 8) (readWords im0 (sp + 172#32) 8)
            fB gB hB1Def hB20 hmode hx1 hxM hinv.hnFg1 hinv.hnFg8
            hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv hinv.hfPair hinv.hdPair
            (readWords_length ..) (readWords_length ..) hdRdFg heRdMod hdInv heInv
            hpcLd hntLd hnpLd hldFg hregLd huvB hqrB hgOrIff
            hraFg hdstFg hetaFg hpfFg hpfaFg hpdFg hpdaFg hnfgFg hBFg
            hqFg hrFg hndeFg hmodPtrFg hmodeFg hf1Int hg1Int
            hf1Bnd hg1Bnd heta1B hf1Odd hlinF1 hlinG1 hiter1 with
          ⟨trEx, cEx, imEnd, os, hcmEx, hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex, hpresEx,
            hosL, hrdEx, hspecEx⟩ |
          ⟨hB1Lt20, trC, cC, imC, hcmC, hexC, hpcC, hntC, hnpC, hldC, hspC', hpresC, hinvC⟩
        · exact ⟨_, cEx, imEnd, os,
            by simp only [commProj_append, hcmPreLd, hcmEx, List.nil_append],
            hpreLd.trans hexEx, hpcEx, hntEx, hnpEx, hldEnd, h1Ex, h2Ex,
            fun w hw1 hw2 => (hpresEx w hw1 hw2).trans (hfgFrame w hw1), hosL, hrdEx, hspecEx⟩
        · obtain ⟨trTr, cTr, imTr, k', hcmTr, hexTr, hpcTr, hntTr, hnpTr, hldTr, hspTr, hpresTr,
            hinvTr⟩ :=
            c3_iv_trim_step_exec cC imC sp0 dstPtr ra mode x0 B1 nFg 0 pFAlt pF pDAlt pD stEnd.eta
              hspLo hsp4 hspHi hinvC hpcC hntC hnpC hldC hspC'
          obtain ⟨trR, c1, im1, os, hcmR, hexR, hpc1, hnt1, hnp1, hld1, h1_1, h2_1, hpresR, hosL,
            hrd1, hspec1⟩ :=
            ih hremLe cTr imTr sp0 dstPtr ra mode x0 B1 k' 0 pFAlt pF pDAlt pD stEnd.eta
              hremB1 hB1Lt20 hmode hx1 hxM hspLo hsp4 hspHi hdstLo hdst4 hdstHi hdstDisj hraEv
              hinvTr hpcTr hntTr hnpTr hldTr hspTr
          exact ⟨_, c1, im1, os,
            by simp only [commProj_append, hcmPreLd, hcmC, hcmTr, hcmR, List.nil_append],
            ((hpreLd.trans (hexC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
              (hexTr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
            hpc1, hnt1, hnp1, hld1, h1_1, h2_1,
            fun w hw1 hw2 => by rw [hpresR w hw1 hw2, hpresTr w hw1, hpresC w hw1, hfgFrame w hw1],
            hosL, hrd1, hspec1⟩

/-! ## 3. Complete Unified Inverter Theorem (`0x37c..0x594`) -/

private theorem c3_inv_var_pro1_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr sp0 ra mode : W32)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hpc : c0.pc = 0x37c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = mode) :
    let sp := c3IvSp sp0
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      c1.pc = 0x38e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x11 = srcPtr ∧
      getSReg c1 .x12 = mode ∧ getSReg c1 .x13 = 0x0a90#32 ∧
      im1 = ((im0.writeWord ((sp + 208#32).extractLsb' 2 10) ra).writeWord
        ((sp + 216#32).extractLsb' 2 10) dstPtr).writeWord
        ((sp + 268#32).extractLsb' 2 10) mode := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  dsimp only
  rw [← hspC]
  have ⟨_, hsp4', hspLo', hspHi', _⟩ := sp_props hspC hspLo hsp4 hspHi
  have hStk := sp_stk hspLo' hsp4' hspHi'
  have hspEq : sp0 + (-288 : Int64).toBitVec.setWidth 32 = sp := hspC.symm
  let rP1a := evalMegaBlock c3IvrPro1aOps c0 im0 []
  have hblkP1a := coreIoExec_of_megaBlock 3 3 0x37c c3IvrPro1aOps cert_ivrPro1a c0 im0 []
    hpc hnt hnp hld (by
      simp only [c3IvrPro1aOps, mpC, mp0, mpI, mpS, exA, exS,
        getSReg_with_pc, getSReg_setSReg_same _ hw2, hsp, hspEq,
        i64w (208 : Int64) 208#32 (by decide), i64w (216 : Int64) 216#32 (by decide),
        hStk 208 (by decide) (by decide), hStk 216 (by decide) (by decide), and_self])
  dsimp only at hblkP1a
  let imP1a := (im0.writeWord ((sp + 208#32).extractLsb' 2 10) ra).writeWord
    ((sp + 216#32).extractLsb' 2 10) dstPtr
  have himP1a : rP1a.2.1 = imP1a := by
    simp only [rP1a, c3IvrPro1aOps, evC, ev0, exA, exS, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hra, h10, hspEq,
      i64w (208 : Int64) 208#32 (by decide), i64w (216 : Int64) 216#32 (by decide), imP1a]
  have hldP1a : MegaImemLoaded 3 imP1a :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hld (hStk 208 (by decide) (by decide)))
      (hStk 216 (by decide) (by decide))
  obtain ⟨cP1a, hcP1a⟩ : ∃ c, rP1a.1 = c := ⟨_, rfl⟩
  have hpcP1a : cP1a.pc = 0x382#32 := hcP1a ▸ by rw [evalMegaBlock_pc, hpc]; decide
  have hntP1a : cP1a.trapped = false := hcP1a ▸ (evalMegaBlock_trapped ..).trans hnt
  have hnpP1a : cP1a.pendingWb = none := hcP1a ▸ (evalMegaBlock_pendingWb ..).trans hnp
  have hregP1a : getSReg cP1a .x2 = sp ∧ getSReg cP1a .x11 = srcPtr ∧ getSReg cP1a .x12 = mode := by
    rw [← hcP1a]
    simp only [rP1a, c3IvrPro1aOps, evC, ev0, exA, exS, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, h11, h12, hspEq, and_self]
  let rP1b := evalMegaBlock c3IvrPro1bOps cP1a imP1a []
  have hblkP1b := coreIoExec_of_megaBlock 3 3 0x382 c3IvrPro1bOps cert_ivrPro1b cP1a imP1a []
    hpcP1a hntP1a hnpP1a hldP1a (by
      simp only [c3IvrPro1bOps, mpC, mp0, mpI, mpS, exS, exU,
        hregP1a.1, i64w (268 : Int64) 268#32 (by decide), hStk 268 (by decide) (by decide),
        and_self])
  dsimp only at hblkP1b
  let imP1 := imP1a.writeWord ((sp + 268#32).extractLsb' 2 10) mode
  have himP1 : rP1b.2.1 = imP1 := by
    simp only [rP1b, c3IvrPro1bOps, evC, ev0, exS, exU, exA,
      hregP1a.1, hregP1a.2.2, i64w (268 : Int64) 268#32 (by decide), imP1]
  have hldP1 : MegaImemLoaded 3 imP1 :=
    megaImemLoaded_writeWord_stack hldP1a (hStk 268 (by decide) (by decide))
  have hpcP1 : rP1b.1.pc = 0x38e#32 := by rw [evalMegaBlock_pc, hpcP1a]; decide
  have hntP1 : rP1b.1.trapped = false := (evalMegaBlock_trapped ..).trans hntP1a
  have hnpP1 : rP1b.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP1a
  have hpcN : (0x382#32 + 4#32 + (0#32 <<< 12) + 1802#32 : W32) = 0x0a90#32 := by
    rw [BitVec.zero_shiftLeft, BitVec.add_zero]; decide
  have hregP1 : getSReg rP1b.1 .x2 = sp ∧ getSReg rP1b.1 .x11 = srcPtr ∧
      getSReg rP1b.1 .x12 = mode ∧ getSReg rP1b.1 .x13 = 0x0a90#32 := by
    simp only [rP1b, c3IvrPro1bOps, evC, ev0, exS, exU, exA,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregP1a.1,
      hregP1a.2.1, hregP1a.2.2, hpcP1a, i64w (0 : Int64) 0#32 (by decide),
      i64w (1802 : Int64) 1802#32 (by decide), hpcN, and_self]
  refine ⟨_, rP1b.1, imP1, ?_,
    (hblkP1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcP1a ▸ h.1, himP1a ▸ h.2.1⟩)).trans
      (hblkP1b.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP1 ▸ h.2.1⟩)),
    hpcP1, hntP1, hnpP1, hldP1, hregP1.1, hregP1.2.1, hregP1.2.2.1, hregP1.2.2.2, rfl⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3IvrPro1aOps (by decide),
    c3_commProj_evalMegaBlock_free c3IvrPro1bOps (by decide), List.nil_append]

private theorem c3_inv_var_pro_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr sp0 ra mode : W32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hpc : c0.pc = 0x37c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = mode) :
    let sp := c3IvSp sp0
    let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      c1.pc = 0x398#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x11 = srcPtr ∧ getSReg c1 .x13 = pM ∧
      im1 = ((im0.writeWord ((sp + 208#32).extractLsb' 2 10) ra).writeWord
        ((sp + 216#32).extractLsb' 2 10) dstPtr).writeWord
        ((sp + 268#32).extractLsb' 2 10) mode := by
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  dsimp only
  rw [← hspC]
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  obtain ⟨tr1, cP1, imP1, hcm1, hex1, hpcP1, hntP1, hnpP1, hldP1, hspP1, h11P1, h12P1, h13P1,
    himP1⟩ :=
    c3_inv_var_pro1_exec c0 im0 dstPtr srcPtr sp0 ra mode hspLo hsp4 hspHi hpc hnt hnp hld
      hsp hra h10 h11 h12
  rw [← hspC] at hspP1 himP1
  have hbrM := coreIoExec_branch_tgt 3 0x38e 0 .x12 .x0 10 2 0x398#32 0x390#32 cert_ivrBrModN
    (by decide) (by decide) (by decide) cP1 imP1 hpcP1 hntP1 hnpP1 hldP1
  obtain ⟨trPM, cPM, hcmPM, hexPM, hpcPM, hntPM, hnpPM, hspPM, h11PM, h13PM⟩ :
      ∃ trPM cPM, commProj trPM = [] ∧
        CoreIoExec 3 trPM (fun c im => c = cP1 ∧ im = imP1) (fun c im => c = cPM ∧ im = imP1) ∧
        cPM.pc = 0x398#32 ∧ cPM.trapped = false ∧ cPM.pendingWb = none ∧
        getSReg cPM .x2 = sp ∧ getSReg cPM .x11 = srcPtr ∧ getSReg cPM .x13 = pM := by
    rcases hmode with rfl | rfl
    · have hcT : branchCond 0 (getSReg cP1 .x12) (getSReg cP1 .x0) = true := by
        rw [h12P1, c3ivr_getSReg_x0]; rfl
      exact ⟨_, { cP1 with pc := 0x398#32 }, rfl, br_drop_post (by simpa [hcT] using hbrM), rfl,
        hntP1, hnpP1, by rw [getSReg_with_pc]; exact hspP1, by rw [getSReg_with_pc]; exact h11P1,
        by rw [getSReg_with_pc]; simpa [pM] using h13P1⟩
    · have hcF : branchCond 0 (getSReg cP1 .x12) (getSReg cP1 .x0) = false := by
        rw [h12P1, c3ivr_getSReg_x0]; decide
      have hbrM' := br_drop_post (by simpa [hcF] using hbrM)
      let rLP := evalMegaBlock c3IvrLdPOps { cP1 with pc := 0x390#32 } imP1 []
      have hblkLP := coreIoExec_of_megaBlock 3 2 0x390 c3IvrLdPOps cert_ivrLdP
        { cP1 with pc := 0x390#32 } imP1 [] rfl hntP1 hnpP1 hldP1 ⟨trivial, trivial, trivial⟩
      dsimp only at hblkLP
      have hpcP : (0x390#32 + (0#32 <<< 12) + 1760#32 : W32) = 0x0a70#32 := by
        rw [BitVec.zero_shiftLeft, BitVec.add_zero]; decide
      refine ⟨_, rLP.1, ?_,
        hbrM'.trans (hblkLP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        by rw [evalMegaBlock_pc]; dsimp only; decide,
        (evalMegaBlock_trapped ..).trans hntP1, (evalMegaBlock_pendingWb ..).trans hnpP1,
        by rw [c3_evalMegaBlock_preserves_reg .x2 c3IvrLdPOps (by decide), getSReg_with_pc]
           exact hspP1,
        by rw [c3_evalMegaBlock_preserves_reg .x11 c3IvrLdPOps (by decide), getSReg_with_pc]
           exact h11P1,
        by dsimp only [rLP, c3IvrLdPOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
           simp only [getSReg_with_pc, getSReg_setSReg_same _ hw13,
             i64w (0 : Int64) 0#32 (by decide), i64w (1760 : Int64) 1760#32 (by decide), hpcP, pM]
           decide⟩
      simp only [commProj_append, show commProj [(0x38e#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvrLdPOps (by decide), List.nil_append]
  exact ⟨_, cPM, imP1, by rw [commProj_append, hcm1, hcmPM]; rfl, hex1.trans hexPM,
    hpcPM, hntPM, hnpPM, hldP1, hspPM, h11PM, h13PM, himP1⟩

private theorem c3_inv_var_init1_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr sp0 ra mode : W32)
    (xs : L32) (hxsL : xs.length = 8)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRd : readWords im0 srcPtr 8 = xs)
    (hsDisj : sp0.toNat ≤ srcPtr.toNat ∨ srcPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hpc : c0.pc = 0x37c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = mode) :
    let sp := c3IvSp sp0
    let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
    let ms : L32 := if mode = 0#32 then constNWords else constPWords
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      c1.pc = 0x3ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 72) ∧
      im1.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im1.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      im1.readWord ((sp + 264#32).extractLsb' 2 10) = pM ∧
      im1.readWord ((sp + 268#32).extractLsb' 2 10) = mode ∧
      readWords im1 (sp + 36#32) 8 = ms ∧
      readWords im1 sp 9 = xs ++ [0#32] := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  dsimp only
  rw [← hspC]
  have ⟨hspN, hsp4', hspLo', hspHi', _⟩ := sp_props hspC hspLo hsp4 hspHi
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hStk := sp_stk hspLo' hsp4' hspHi'
  have hwrSp := fun im off v ho4 hle =>
    wr_sp_agree im off v hsp4' hspHi' ho4 (lo := 0) (hi := 72) (Nat.zero_le _) (by lia) hle
  obtain ⟨trPro, cPM, imP1, hcmPro, hexPro, hpcPM, hntPM, hnpPM, hldP1, hspPM, h11PM, h13PM,
    himP1Eq⟩ :=
    c3_inv_var_pro_exec c0 im0 dstPtr srcPtr sp0 ra mode hmode hspLo hsp4 hspHi hpc hnt hnp hld
      hsp hra h10 h11 h12
  rw [← hspC] at hspPM himP1Eq
  let rCG := evalMegaBlock c3IvrCopyGOps cPM imP1 []
  have hblkCG := coreIoExec_of_megaBlock 3 3 0x398 c3IvrCopyGOps cert_ivrCopyG cPM imP1 []
    hpcPM hntPM hnpPM hldP1 (by
      dsimp only [c3IvrCopyGOps, MegaBlockPre, MegaMiniPre]
      simp only [hspPM, i64w (264 : Int64) 264#32, hStk 264 (by decide) (by decide), and_self])
  dsimp only at hblkCG
  let imCG := imP1.writeWord ((sp + 264#32).extractLsb' 2 10) pM
  have himCG : rCG.2.1 = imCG := by
    dsimp only [rCG, c3IvrCopyGOps, evalMegaBlock, execMegaMini]
    simp only [hspPM, h13PM, i64w (264 : Int64) 264#32, imCG, pM]
  have hldCG : MegaImemLoaded 3 imCG :=
    megaImemLoaded_writeWord_stack hldP1 (hStk 264 (by decide) (by decide))
  have hpcCG : rCG.1.pc = 0x3a0#32 := by rw [evalMegaBlock_pc, hpcPM]; decide
  have hntCG : rCG.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPM
  have hnpCG : rCG.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPM
  have hregCG : getSReg rCG.1 .x2 = sp ∧ getSReg rCG.1 .x10 = sp ∧
      getSReg rCG.1 .x11 = srcPtr ∧ getSReg rCG.1 .x12 = 8#32 := by
    dsimp only [rCG, c3IvrCopyGOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12,
      reduceCtorEq, ↓reduceIte, c3ivr_getSReg_x0, BitVec.zero_add, hspPM, h11PM,
      i64w (8 : Int64) 8#32, and_self]
  have hjCG := coreIoExec_jal_tgt 3 0x3a0 .x1 (-376) 2 0x228#32 0x3a2#32 cert_ivrJCopyG
    (by decide) (by decide) (by decide) rCG.1 imCG hpcCG hntCG hnpCG hldCG
  let cJCG := { setSReg rCG.1 .x1 0x3a2#32 with pc := 0x228#32 }
  have hagCG : imemAgreeOutside im0 imCG (sp.toNat / 4) (sp.toNat / 4 + 72) := by
    dsimp only [imCG]; rw [himP1Eq]
    exact imemAgreeOutside_trans (hwrSp _ 208 ra (by decide) (by decide))
      (imemAgreeOutside_trans (hwrSp _ 216 dstPtr (by decide) (by decide))
        (imemAgreeOutside_trans (hwrSp _ 268 mode (by decide) (by decide))
          (hwrSp _ 264 pM (by decide) (by decide))))
  have hsrcCG : readWords imCG srcPtr 8 = xs :=
    (readWords_eq_of_agreeOutside hagCG hsHi hs4
      (by rcases hsDisj with h | h; exact Or.inr (by lia); exact Or.inl (by lia))).trans hsRd
  obtain ⟨trCG, cCG, imG, hcmCG, hexCG, hpcCG', hntCG', hnpCG', hldG, hagG, hrdG, hfrCG⟩ :=
    c3_copy_w_exec 8 (by decide) (by decide) cJCG imCG sp srcPtr 0x3a2#32 xs hxsL rfl
      (by simp only [cJCG, setSReg_trapped, hntCG])
      (by simp only [cJCG, setSReg_pendingWb, hnpCG]) hldCG
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCG.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCG.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCG.2.2.2)
      hs4 hsHi hsrcCG hspLo' hsp4' (by lia)
      (by rcases hsDisj with h | h; exact Or.inr (Or.inl (by lia))
          exact Or.inr (Or.inr (by lia)))
  have hspCG' : getSReg cCG .x2 = sp :=
    (hfrCG .x2 (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCG.1)
  have h264G : imG.readWord ((sp + 264#32).extractLsb' 2 10) = pM := by
    rw [hagG _ (Or.inr (by rw [sp_slot_idx sp 264 hsp4' (by decide) (by lia)]; lia))]
    exact WordMem.readWord_writeWord_same ..
  let rCF := evalMegaBlock c3IvrCopyFOps cCG imG []
  have hblkCF := coreIoExec_of_megaBlock 3 4 0x3a2 c3IvrCopyFOps cert_ivrCopyF cCG imG []
    hpcCG' hntCG' hnpCG' hldG (by
      dsimp only [c3IvrCopyFOps, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspCG',
        i64w (32 : Int64) 32#32, i64w (264 : Int64) 264#32, hStk 32 (by decide) (by decide),
        sp_loc hspLo' hsp4' hspHi' 264 (by decide) (by decide), and_self])
  dsimp only at hblkCF
  let imG9 := imG.writeWord ((sp + 32#32).extractLsb' 2 10) 0#32
  have himG9 : rCF.2.1 = imG9 := by
    dsimp only [rCF, c3IvrCopyFOps, evalMegaBlock, execMegaMini]
    simp only [c3ivr_getSReg_x0, hspCG', i64w (32 : Int64) 32#32, imG9]
  have hldG9 : MegaImemLoaded 3 imG9 :=
    megaImemLoaded_writeWord_stack hldG (hStk 32 (by decide) (by decide))
  have hpcCF : rCF.1.pc = 0x3ac#32 := by rw [evalMegaBlock_pc, hpcCG']; decide
  have hntCF : rCF.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCG'
  have hnpCF : rCF.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCG'
  have hregCF : getSReg rCF.1 .x2 = sp ∧ getSReg rCF.1 .x10 = sp + 36#32 ∧
      getSReg rCF.1 .x11 = pM ∧ getSReg rCF.1 .x12 = 8#32 := by
    dsimp only [rCF, c3IvrCopyFOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3ivr_getSReg_x0, BitVec.zero_add,
      hspCG', i64w (32 : Int64) 32#32, i64w (36 : Int64) 36#32, i64w (264 : Int64) 264#32,
      i64w (8 : Int64) 8#32,
      rw_wr_sp imG 32 264 0#32 hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
        (by decide),
      h264G, and_self]
  have hjCF := coreIoExec_jal_tgt 3 0x3ac .x1 (-388) 2 0x228#32 0x3ae#32 cert_ivrJCopyF
    (by decide) (by decide) (by decide) rCF.1 imG9 hpcCF hntCF hnpCF hldG9
  let cJCF := { setSReg rCF.1 .x1 0x3ae#32 with pc := 0x228#32 }
  have hmsRdG9 : readWords imG9 pM 8 = ms := by
    rcases hmode with rfl | rfl; exact c3_rodata_const_N hldG9; exact c3_rodata_const_P hldG9
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have h36N := sp_add_toNat hspHi' (by decide : 36 ≤ 288)
  have hpMDisj : pM.toNat + 32 ≤ (sp + 36#32).toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    lia
  obtain ⟨trCF, cCF, imF, hcmCF, hexCF, hpcCF', hntCF', hnpCF', hldF, hagF, hrdF, hfrCF⟩ :=
    c3_copy_w_exec 8 (by decide) (by decide) cJCF imG9 (sp + 36#32) pM 0x3ae#32 ms hmsL rfl
      (by simp only [cJCF, setSReg_trapped, hntCF])
      (by simp only [cJCF, setSReg_pendingWb, hnpCF]) hldG9
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCF.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCF.2.2.1)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCF.2.2.2)
      (by rcases hmode with rfl | rfl <;> decide) (by rcases hmode with rfl | rfl <;> decide)
      hmsRdG9 (Nat.le_trans hspLo' (by lia)) (by lia) (by lia) (Or.inr (Or.inr hpMDisj))
  have hspCF' : getSReg cCF .x2 = sp :=
    (hfrCF .x2 (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hregCF.1)
  have hag1 : imemAgreeOutside im0 imF (sp.toNat / 4) (sp.toNat / 4 + 72) :=
    imemAgreeOutside_trans hagCG
      (imemAgreeOutside_trans (imemAgreeOutside_mono hagG (Nat.le_refl _) (by lia))
        (imemAgreeOutside_trans (hwrSp _ 32 0#32 (by decide) (by decide))
          (imemAgreeOutside_mono hagF (by lia) (by lia))))
  have hlocF : ∀ off, off % 4 = 0 → 208 ≤ off → off ≤ 268 →
      imF.readWord ((sp + w32 off).extractLsb' 2 10) =
        imCG.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 h1 h2 => by
    rw [hagF _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia)),
      rw_wr_sp _ 32 off _ hsp4' hspHi' (by decide) ho4 (by decide) (by lia) (by lia),
      hagG _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia))]
  have hg9F : readWords imF sp 9 = xs ++ [0#32] := by
    rw [rw_readWords_lt hagF (by lia) hsp4' (by lia),
      readWords_append imG9 sp 8 1 (by lia),
      rd_wr_sp_hi _ 32 8 _ hsp4' hspHi' (by decide) (by decide) hsp4' (by lia), hrdG]
    exact congrArg (xs ++ ·)
      (readWords_one_write imG (sp + 32#32) 0#32
        (by rw [sp_add_toNat hspHi' (by decide : 32 ≤ 288)]; lia))
  have hInitEx1 : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0) (fun c im => c = cCF ∧ im = imF) :=
    (((((hexPro.trans
      (hblkCG.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himCG ▸ h.2.1⟩))).trans
      (hjCG.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexCG.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkCF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himG9 ▸ h.2.1⟩))) |>.trans
      (hjCF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hexCF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)))
  refine ⟨_, cCF, imF, ?_, hInitEx1, hpcCF', hntCF', hnpCF', hldF, hspCF', hag1,
    by rw [hlocF 208 (by decide) (by decide) (by decide)]; dsimp only [imCG]; rw [himP1Eq]
       rw [rw_wr_sp _ 264 208 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
         (by decide),
         rw_wr_sp _ 268 208 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
           (by decide),
         rw_wr_sp _ 216 208 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
           (by decide),
         WordMem.readWord_writeWord_same],
    by rw [hlocF 216 (by decide) (by decide) (by decide)]; dsimp only [imCG]; rw [himP1Eq]
       rw [rw_wr_sp _ 264 216 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
         (by decide),
         rw_wr_sp _ 268 216 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
           (by decide),
         WordMem.readWord_writeWord_same],
    by rw [hlocF 264 (by decide) (by decide) (by decide)]; exact WordMem.readWord_writeWord_same ..,
    by rw [hlocF 268 (by decide) (by decide) (by decide)]; dsimp only [imCG]; rw [himP1Eq]
       rw [rw_wr_sp _ 264 268 _ hsp4' hspHi' (by decide) (by decide) (by decide) (by decide)
         (by decide),
         WordMem.readWord_writeWord_same],
    hrdF, hg9F⟩
  simp only [commProj_append, hcmPro,
    c3_commProj_evalMegaBlock_free c3IvrCopyGOps (by decide),
    show commProj [(0x3a0#32, .pure)] = [] from rfl, hcmCG,
    c3_commProj_evalMegaBlock_free c3IvrCopyFOps (by decide),
    show commProj [(0x3ac#32, .pure)] = [] from rfl, hcmCF, List.nil_append]

private theorem c3_inv_var_init_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr sp0 ra mode : W32)
    (xs : L32) (hxsL : xs.length = 8)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hxM : words32Nat xs < if mode = 0#32 then n256 else p256)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRd : readWords im0 srcPtr 8 = xs)
    (hsDisj : sp0.toNat ≤ srcPtr.toNat ∨ srcPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hpc : c0.pc = 0x37c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = mode) :
    let sp := c3IvSp sp0
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      c1.pc = 0x3d0#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 72) ∧
      IvLoopInv sp0 dstPtr ra mode (words32Nat xs) im1 0 8 (sp + 36#32) (sp + 72#32)
        (sp + 108#32) (sp + 140#32) (-1) 1 := by
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  dsimp only
  rw [← hspC]
  have ⟨_, hsp4', hspLo', hspHi', _⟩ := sp_props hspC hspLo hsp4 hspHi
  have h36N := sp_add_toNat hspHi' (by decide : 36 ≤ 288)
  let M : Nat := if mode = 0#32 then n256 else p256
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hStk := sp_stk hspLo' hsp4' hspHi'
  have hwrSp := fun im off v ho4 hle =>
    wr_sp_agree im off v hsp4' hspHi' ho4 (lo := 0) (hi := 72) (Nat.zero_le _) (by lia) hle
  obtain ⟨tr1, cCF, imF, hcm1, hex1, hpcCF', hntCF', hnpCF', hldF, hspCF', hag1,
    hraF, hdstF, hmodF, hmodeF, hrdF, hg9F⟩ :=
    c3_inv_var_init1_exec c0 im0 dstPtr srcPtr sp0 ra mode xs hxsL hmode hspLo hsp4 hspHi
      hs4 hsHi hsRd hsDisj hpc hnt hnp hld hsp hra h10 h11 h12
  rw [← hspC] at hspCF' hag1 hraF hdstF hmodF hmodeF hrdF hg9F
  let rI1 := evalMegaBlock c3IvrInit1Ops cCF imF []
  have hblkI1 := coreIoExec_of_megaBlock 3 6 0x3ae c3IvrInit1Ops cert_ivrInit1 cCF imF []
    hpcCF' hntCF' hnpCF' hldF (by
      dsimp only [c3IvrInit1Ops, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspCF',
        i64w (68 : Int64) 68#32, i64w (224 : Int64) 224#32, i64w (228 : Int64) 228#32,
        hStk 68 (by decide) (by decide), hStk 224 (by decide) (by decide),
        hStk 228 (by decide) (by decide), and_self])
  dsimp only at hblkI1
  let imI1 := ((imF.writeWord ((sp + 68#32).extractLsb' 2 10) 0#32).writeWord
    ((sp + 224#32).extractLsb' 2 10) (sp + 36#32)).writeWord
    ((sp + 228#32).extractLsb' 2 10) (sp + 72#32)
  have himI1 : rI1.2.1 = imI1 := by
    dsimp only [rI1, c3IvrInit1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c3ivr_getSReg_x0, hspCF', i64w (68 : Int64) 68#32, i64w (36 : Int64) 36#32,
      i64w (224 : Int64) 224#32, i64w (72 : Int64) 72#32, i64w (228 : Int64) 228#32, imI1]
  have hldI1 : MegaImemLoaded 3 imI1 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldF (hStk 68 (by decide) (by decide)))
        (hStk 224 (by decide) (by decide)))
      (hStk 228 (by decide) (by decide))
  obtain ⟨cI1, hcI1⟩ : ∃ c, rI1.1 = c := ⟨_, rfl⟩
  have hpcI1 : cI1.pc = 0x3ba#32 := hcI1 ▸ by rw [evalMegaBlock_pc, hpcCF']; decide
  have hntI1 : cI1.trapped = false := hcI1 ▸ (evalMegaBlock_trapped ..).trans hntCF'
  have hnpI1 : cI1.pendingWb = none := hcI1 ▸ (evalMegaBlock_pendingWb ..).trans hnpCF'
  have hregI1 : getSReg cI1 .x2 = sp ∧ getSReg cI1 .x13 = sp + 108#32 := by
    rw [← hcI1]
    dsimp only [rI1, c3IvrInit1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspCF',
      i64w (108 : Int64) 108#32, and_self]
  let rI2 := evalMegaBlock c3IvrInit2Ops cI1 imI1 []
  have hblkI2 := coreIoExec_of_megaBlock 3 6 0x3ba c3IvrInit2Ops cert_ivrInit2 cI1 imI1 []
    hpcI1 hntI1 hnpI1 hldI1 (by
      dsimp only [c3IvrInit2Ops, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregI1.1,
        i64w (232 : Int64) 232#32, i64w (236 : Int64) 236#32, i64w (220 : Int64) 220#32,
        hStk 232 (by decide) (by decide), hStk 236 (by decide) (by decide),
        hStk 220 (by decide) (by decide), and_self])
  dsimp only at hblkI2
  let imI2 := ((imI1.writeWord ((sp + 232#32).extractLsb' 2 10) (sp + 108#32)).writeWord
    ((sp + 236#32).extractLsb' 2 10) (sp + 140#32)).writeWord
    ((sp + 220#32).extractLsb' 2 10) 0xffffffff#32
  have himI2 : rI2.2.1 = imI2 := by
    dsimp only [rI2, c3IvrInit2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c3ivr_getSReg_x0, BitVec.zero_add, hregI1.1, hregI1.2, i64w (232 : Int64) 232#32,
      i64w (140 : Int64) 140#32, i64w (236 : Int64) 236#32,
      i64w (-1 : Int64) 0xffffffff#32, i64w (220 : Int64) 220#32, imI2]
  have hldI2 : MegaImemLoaded 3 imI2 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldI1 (hStk 232 (by decide) (by decide)))
        (hStk 236 (by decide) (by decide)))
      (hStk 220 (by decide) (by decide))
  obtain ⟨cI2, hcI2⟩ : ∃ c, rI2.1 = c := ⟨_, rfl⟩
  have hpcI2 : cI2.pc = 0x3c6#32 := hcI2 ▸ by rw [evalMegaBlock_pc, hpcI1]; decide
  have hntI2 : cI2.trapped = false := hcI2 ▸ (evalMegaBlock_trapped ..).trans hntI1
  have hnpI2 : cI2.pendingWb = none := hcI2 ▸ (evalMegaBlock_pendingWb ..).trans hnpI1
  have hregI2 : getSReg cI2 .x2 = sp ∧ getSReg cI2 .x13 = 8#32 := by
    rw [← hcI2]
    dsimp only [rI2, c3IvrInit2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c3ivr_getSReg_x0, BitVec.zero_add, hregI1.1, i64w (8 : Int64) 8#32, and_self]
  let rI3 := evalMegaBlock c3IvrInit3Ops cI2 imI2 []
  have hblkI3 := coreIoExec_of_megaBlock 3 4 0x3c6 c3IvrInit3Ops cert_ivrInit3 cI2 imI2 []
    hpcI2 hntI2 hnpI2 hldI2 (by
      dsimp only [c3IvrInit3Ops, MegaBlockPre, MegaMiniPre, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregI2.1,
        i64w (240 : Int64) 240#32, i64w (248 : Int64) 248#32, i64w (260 : Int64) 260#32,
        hStk 240 (by decide) (by decide), hStk 248 (by decide) (by decide),
        hStk 260 (by decide) (by decide), and_self])
  dsimp only at hblkI3
  let imI3 := ((imI2.writeWord ((sp + 240#32).extractLsb' 2 10) 8#32).writeWord
    ((sp + 248#32).extractLsb' 2 10) 0#32).writeWord ((sp + 260#32).extractLsb' 2 10) 1#32
  have himI3 : rI3.2.1 = imI3 := by
    dsimp only [rI3, c3IvrInit3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c3ivr_getSReg_x0, BitVec.zero_add, hregI2.1, hregI2.2, i64w (240 : Int64) 240#32,
      i64w (248 : Int64) 248#32, i64w (1 : Int64) 1#32, i64w (260 : Int64) 260#32, imI3]
  have hldI3 : MegaImemLoaded 3 imI3 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldI2 (hStk 240 (by decide) (by decide)))
        (hStk 248 (by decide) (by decide)))
      (hStk 260 (by decide) (by decide))
  have hpcI3 : rI3.1.pc = 0x3d0#32 := by rw [evalMegaBlock_pc, hpcI2]; decide
  have hntI3 : rI3.1.trapped = false := (evalMegaBlock_trapped ..).trans hntI2
  have hnpI3 : rI3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpI2
  have hspI3 : getSReg rI3.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvrInit3Ops (by decide) cI2 imI2).trans hregI2.1
  have hagInit : imemAgreeOutside im0 imI3 (sp.toNat / 4) (sp.toNat / 4 + 72) :=
    imemAgreeOutside_trans hag1
      (imemAgreeOutside_trans (hwrSp _ 68 0#32 (by decide) (by decide))
        (imemAgreeOutside_trans (hwrSp _ 224 (sp + 36#32) (by decide) (by decide))
          (imemAgreeOutside_trans (hwrSp _ 228 (sp + 72#32) (by decide) (by decide))
            (imemAgreeOutside_trans (hwrSp _ 232 (sp + 108#32) (by decide) (by decide))
              (imemAgreeOutside_trans (hwrSp _ 236 (sp + 140#32) (by decide) (by decide))
                (imemAgreeOutside_trans (hwrSp _ 220 0xffffffff#32 (by decide) (by decide))
                  (imemAgreeOutside_trans (hwrSp _ 240 8#32 (by decide) (by decide))
                    (imemAgreeOutside_trans (hwrSp _ 248 0#32 (by decide) (by decide))
                      (hwrSp _ 260 1#32 (by decide) (by decide))))))))))
  have hwrOutI3 : ∀ p n, p.toNat % 4 = 0 → p.toNat + 4 * n ≤ sp.toNat + 72 →
      readWords imI3 p n = readWords (imF.writeWord ((sp + 68#32).extractLsb' 2 10) 0#32) p n := by
    intro p n hp4 hpHi
    dsimp only [imI3, imI2, imI1]
    rw [rd_wr_sp_hi _ 260 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 248 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 240 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 220 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 236 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 232 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 228 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia),
      rd_wr_sp_hi _ 224 n _ hsp4' hspHi' (by decide) (by decide) hp4 (by lia)]
  have hwrS := fun im a b v ha4 hb4 ha hb hne => rw_wr_sp im a b v hsp4' hspHi' ha4 hb4 ha hb hne
  have hlocPreI1 : ∀ off, off % 4 = 0 → off ≤ 284 →
      off ≠ 260 → off ≠ 248 → off ≠ 240 → off ≠ 220 → off ≠ 236 →
      off ≠ 232 → off ≠ 228 → off ≠ 224 → off ≠ 68 →
      imI3.readWord ((sp + w32 off).extractLsb' 2 10) =
        imF.readWord ((sp + w32 off).extractLsb' 2 10) :=
    fun off ho4 hle h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      dsimp only [imI3, imI2, imI1]
      rw [hwrS _ 260 off _ (by decide) ho4 (by decide) hle h1.symm,
        hwrS _ 248 off _ (by decide) ho4 (by decide) hle h2.symm,
        hwrS _ 240 off _ (by decide) ho4 (by decide) hle h3.symm,
        hwrS _ 220 off _ (by decide) ho4 (by decide) hle h4.symm,
        hwrS _ 236 off _ (by decide) ho4 (by decide) hle h5.symm,
        hwrS _ 232 off _ (by decide) ho4 (by decide) hle h6.symm,
        hwrS _ 228 off _ (by decide) ho4 (by decide) hle h7.symm,
        hwrS _ 224 off _ (by decide) ho4 (by decide) hle h8.symm,
        hwrS _ 68 off _ (by decide) ho4 (by decide) hle h9.symm]
  have hinv0 : IvLoopInv sp0 dstPtr ra mode (words32Nat xs) imI3 0 8 (sp + 36#32) (sp + 72#32)
      (sp + 108#32) (sp + 140#32) (-1) 1 := by
    refine ⟨by decide, by decide, by decide, (by rw [← hspC]; exact Or.inl ⟨rfl, rfl⟩),
      (by rw [← hspC]; exact Or.inl ⟨rfl, rfl⟩), by decide,
      (by rw [← hspC]
          exact (hlocPreI1 208 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hraF),
      (by rw [← hspC]
          exact (hlocPreI1 216 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdstF),
      (by rw [← hspC]; dsimp only [imI3, imI2]
          rw [hwrS _ 260 220 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 220 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 240 220 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]; decide),
      (by rw [← hspC]; dsimp only [imI3, imI2, imI1]
          rw [hwrS _ 260 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 240 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 220 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 236 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 232 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 228 224 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; dsimp only [imI3, imI2, imI1]
          rw [hwrS _ 260 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 240 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 220 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 236 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 232 228 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; dsimp only [imI3, imI2]
          rw [hwrS _ 260 232 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 232 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 240 232 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 220 232 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 236 232 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; dsimp only [imI3, imI2]
          rw [hwrS _ 260 236 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 236 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 240 236 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 220 236 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; dsimp only [imI3]
          rw [hwrS _ 260 240 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hwrS _ 248 240 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; dsimp only [imI3]
          rw [hwrS _ 260 248 _ (by decide) (by decide) (by decide) (by decide) (by decide),
            WordMem.readWord_writeWord_same]),
      (by rw [← hspC]; exact WordMem.readWord_writeWord_same ..),
      (by rw [← hspC]
          exact (hlocPreI1 264 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmodF),
      (by rw [← hspC]
          exact (hlocPreI1 268 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmodeF),
      ?_, fun _ => rfl, fun h => by cases h⟩
    dsimp only; simp only [divstep2Iter]
    have hMval : words32Nat ms = M := by
      rcases hmode with rfl | rfl
      · simpa [ms, M] using words32Nat_constN
      · simpa [ms, M] using words32Nat_constP
    have hModd : (M : Int) % 2 = 1 := by rcases hmode with rfl | rfl <;> decide
    have hMlt := lt_pow_of_lt_pow256 (n := M) (k := 32 * (8 + 1) - 1)
      (by rcases hmode with rfl | rfl <;> decide) (by decide)
    have hf9 : readWords imI3 (sp + 36#32) 9 = ms ++ [0#32] := by
      rw [hwrOutI3 (sp + 36#32) 9 (by lia) (by lia),
        readWords_append _ (sp + 36#32) 8 1 (by lia),
        rd_wr_sp_hi _ 68 8 _ hsp4' hspHi' (by decide) (by decide) (by lia) (by lia), hrdF]
      have h68 : sp + 36#32 + w32 (4 * 8) = sp + 68#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [h68, readWords_one_write imF (sp + 68#32) 0#32
        (by rw [sp_add_toNat hspHi' (by decide : 68 ≤ 288)]; lia)]
    have hg9 : readWords imI3 sp 9 = xs ++ [0#32] := by
      rw [hwrOutI3 sp 9 hsp4' (by lia),
        rd_wr_sp_hi _ 68 9 _ hsp4' hspHi' (by decide) (by decide) hsp4' (by lia), hg9F]
    rw [← hspC, hf9, hg9, c3iv_words32Int_append_zero, c3iv_words32Int_append_zero, hMval]
    exact ⟨rfl, hModd, rfl, rfl, hMlt, Nat.lt_trans hxM hMlt⟩
  have hInitEx2 : CoreIoExec 3 _ (fun c im => c = cCF ∧ im = imF)
      (fun c im => c = rI3.1 ∧ im = imI3) :=
    ((hblkI1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcI1 ▸ h.1, himI1 ▸ h.2.1⟩)).trans
      (hblkI2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcI2 ▸ h.1, himI2 ▸ h.2.1⟩))).trans
      (hblkI3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himI3 ▸ h.2.1⟩))
  refine ⟨_, rI3.1, imI3, ?_, hex1.trans hInitEx2, hpcI3, hntI3, hnpI3, hldI3, hspI3, hagInit,
    hinv0⟩
  simp only [commProj_append, hcm1,
    c3_commProj_evalMegaBlock_free c3IvrInit1Ops (by decide),
    c3_commProj_evalMegaBlock_free c3IvrInit2Ops (by decide),
    c3_commProj_evalMegaBlock_free c3IvrInit3Ops (by decide), List.nil_append]

theorem c3_inv_var_unified_exec (c0 : CSt) (im0 : Imem) (dstPtr srcPtr sp0 ra mode : W32)
    (xs : L32) (hxsL : xs.length = 8)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hx1 : 1 ≤ words32Nat xs)
    (hxM : words32Nat xs < if mode = 0#32 then n256 else p256)
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hdLo : megaImageBytes 3 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRd : readWords im0 srcPtr 8 = xs)
    (hsDisj : sp0.toNat ≤ srcPtr.toNat ∨ srcPtr.toNat + 32 ≤ sp0.toNat - 0x160)
    (hpc : c0.pc = 0x37c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = mode) :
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
         words32Nat os = (ordInvChain (words32Nat xs) * 2 ^ 256) % n256
       else
         words32Nat os < p256 ∧ (words32Nat os * words32Nat xs) % p256 = 2 ^ 600 % p256) := by
  obtain ⟨sp, hspC⟩ : ∃ x, x = c3IvSp sp0 := ⟨_, rfl⟩
  have ⟨hspN, _, _, _, h288⟩ := sp_props hspC hspLo hsp4 hspHi
  obtain ⟨trI, cI, imI, hcmI, hexI, hpcI, hntI, hnpI, hldI, hspI, hagI, hinv0⟩ :=
    c3_inv_var_init_exec c0 im0 dstPtr srcPtr sp0 ra mode xs hxsL hmode hxM hspLo hsp4 hspHi
      hs4 hsHi hsRd hsDisj hpc hnt hnp hld hsp hra h10 h11 h12
  rw [← hspC] at hspI hagI hinv0
  obtain ⟨trL, cEnd, imEnd, os, hcmL, hexL, hpcE, hntE, hnpE, hldE, h1E, h2E, hpresL, hosL, hrdE,
    hspecE⟩ :=
    c3_iv_batch_loop_exec 20 (Nat.le_refl _) cI imI sp0 dstPtr ra mode (words32Nat xs)
      0 8 1 (sp + 36#32) (sp + 72#32) (sp + 108#32) (sp + 140#32) (-1) rfl (by decide)
      hmode hx1 hxM hspLo hsp4 hspHi hdLo hd4 hdHi hdDisj hraEv hinv0 hpcI hntI hnpI hldI
        (hspC ▸ hspI)
  exact ⟨trI ++ trL, cEnd, imEnd, os, by rw [commProj_append, hcmI, hcmL]; rfl,
    hexI.trans hexL, hpcE, hntE, hnpE, hldE, h1E, h2E,
    fun w hw1 hw2 => (hpresL w hw1 hw2).trans (agree_frame_sp hspN hspHi h288 hagI w hw1),
    hosL, hrdE, hspecE⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
