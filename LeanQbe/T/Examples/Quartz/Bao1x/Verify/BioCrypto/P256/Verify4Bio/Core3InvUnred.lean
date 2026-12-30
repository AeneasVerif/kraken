/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3Inv

/-!
# Core 3 Unreduced `d, e` Continue & Promotion (`P256.Verify4Bio.Core3InvUnred`)

Factored out of `Core3Inv.lean`: proves `c3iv_de_unred_cont_exec` (`0x454..0x4d2`) and its
promotion / growth helpers.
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
private theorem ebX {a b} : evalMegaBinOp .xor a b = (a ^^^ b) := rfl
private theorem ebO {a b} : evalMegaBinOp .or a b = (a ||| b) := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiSa {pc a v} :
    evalMegaImmOp pc .srai a v = a.sshiftRight v.toBitVec.toNat := rfl


private theorem c3iv2_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3iv2_add_nonneg_of_neg_le {a b : Int} (h : -b ≤ a) : 0 ≤ a + b := by lia

private noncomputable def c3IvUnredE1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x454, .imm .srai .x15 .x15 31, 2), (0x456, .bin .xor .x27 .x14 .x15, 4),
   (0x45a, .lw .x8 .x2 252, 2), (0x45c, .lw .x9 .x2 256, 4)]
private noncomputable def c3IvUnredE2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x460, .imm .addi .x10 .x2 172, 2), (0x462, .lw .x11 .x2 232, 2),
   (0x464, .imm .addi .x12 .x2 172, 2), (0x466, .lw .x6 .x2 260, 4)]
private noncomputable def c3IvUnredOrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x46c, .imm .srai .x15 .x15 31, 2), (0x46e, .bin .xor .x14 .x14 .x15, 2),
   (0x470, .bin .or .x27 .x27 .x14, 4)]
private noncomputable def c3IvSwapDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x474, .lw .x11 .x2 232, 2), (0x476, .lw .x12 .x2 236, 2),
   (0x478, .sw .x12 .x2 232, 2), (0x47a, .sw .x11 .x2 236, 2)]
private noncomputable def c3IvIncNdeOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x480, .lw .x5 .x2 260, 4), (0x484, .imm .addi .x5 .x5 1, 2),
   (0x486, .imm .addi .x13 .x0 7, 2)]
private noncomputable def c3IvPromDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x48c, .lw .x10 .x2 232, 2), (0x48e, .imm .addi .x11 .x0 7, 2),
   (0x490, .lw .x12 .x2 264, 4)]
private noncomputable def c3IvPromEOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x496, .imm .addi .x10 .x2 172, 2), (0x498, .imm .addi .x11 .x0 7, 2),
   (0x49a, .lw .x12 .x2 264, 4)]
private noncomputable def c3IvZeroNdeOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4a0, .imm .addi .x5 .x0 0, 2)]
private noncomputable def c3IvStNdeOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4a2, .sw .x5 .x2 260, 4)]


private theorem cert_ivUnredE1 : decodeMegaBlock 3 0x454 4 = some c3IvUnredE1Ops := by decide
private theorem cert_ivUnredE2 : decodeMegaBlock 3 0x460 4 = some c3IvUnredE2Ops := by decide
private theorem cert_ivJUnredE : checkJalAt 3 0x46a .x1 418 2 = true := by decide
private theorem cert_ivUnredOr : decodeMegaBlock 3 0x46c 3 = some c3IvUnredOrOps := by decide
private theorem cert_ivSwapD : decodeMegaBlock 3 0x474 4 = some c3IvSwapDOps := by decide
private theorem cert_ivBrNoGrow : checkBranchAt 3 0x47c 0 .x27 .x0 86 4 = true := by decide
private theorem cert_ivIncNde : decodeMegaBlock 3 0x480 3 = some c3IvIncNdeOps := by decide
private theorem cert_ivBrLt7 : checkBranchAt 3 0x488 2 .x5 .x13 26 4 = true := by decide
private theorem cert_ivPromD : decodeMegaBlock 3 0x48c 3 = some c3IvPromDOps := by decide
private theorem cert_ivJPromD : checkJalAt 3 0x494 .x1 468 2 = true := by decide
private theorem cert_ivPromE : decodeMegaBlock 3 0x496 3 = some c3IvPromEOps := by decide
private theorem cert_ivJPromE : checkJalAt 3 0x49e .x1 458 2 = true := by decide
private theorem cert_ivZeroNde : decodeMegaBlock 3 0x4a0 1 = some c3IvZeroNdeOps := by decide
private theorem cert_ivStNde : decodeMegaBlock 3 0x4a2 1 = some c3IvStNdeOps := by decide
private theorem cert_ivJUnredTrim : checkJalAt 3 0x4a6 .x0 44 2 = true := by decide


/-! ## 5. Unreduced & Modular `d, e` Continue Helpers (`0x454..0x4d2`) -/

private theorem c3iv_xor_zero_iff (a b : W32) : a ^^^ b = 0#32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi0
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; exact BitVec.xor_self

private theorem c3iv_or_zero_iff (a b : W32) : (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0 ⊢
      exact hi0.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0 ⊢
      exact hi0.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem c3iv_de_unred_promote_exec (c0 : CSt) (imSw : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg : Nat) (pF pFAlt pD pDAlt : W32) (eta f1 g1 : Int) (dsNew esNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hdsNewL : dsNew.length = 7) (hesNewL : esNew.length = 7)
    (hdNewMod : (words32Int dsNew * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hesNewMod : (words32Int esNew * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * g1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hmem : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      ((pF = sp + 36#32 ∧ pFAlt = sp + 72#32) ∨ (pF = sp + 72#32 ∧ pFAlt = sp + 36#32)) ∧
      ((pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32)) ∧
      readWords imSw pDAlt 7 = dsNew ∧ readWords imSw (sp + 172#32) 7 = esNew ∧
      words32Int (readWords imSw pF (nFg + 1)) = f1 ∧
      words32Int (readWords imSw sp (nFg + 1)) = g1 ∧
      imSw.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      imSw.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      (imSw.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = eta ∧
      imSw.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      imSw.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt ∧
      imSw.readWord ((sp + 232#32).extractLsb' 2 10) = pDAlt ∧
      imSw.readWord ((sp + 236#32).extractLsb' 2 10) = pD ∧
      imSw.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg ∧
      imSw.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      imSw.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      imSw.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hiter : let M : Nat := if mode = 0#32 then n256 else p256
      let (dB, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
      dB = -(2 * eta + 1) ∧ fB = f1 ∧ gB = g1 ∧ f1 % 2 = 1 ∧
      f1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧ g1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      eta.natAbs ≤ 60 * B + 1)
    (hpc : c0.pc = 0x48c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hldSw : MegaImemLoaded 3 imSw)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
    ∃ tr c1 imSt,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = imSw)
        (fun c im => c = c1 ∧ im = imSt ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x4d2#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 imSt ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside imSw imSt (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) ∧
      IvLoopInv sp0 dstPtr ra mode x0 imSt B nFg pF pFAlt pDAlt pD eta 0 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  dsimp only
  rw [← hspDef] at hsp hmem ⊢
  have hspC : c3IvSp sp0 = sp := hspDef.symm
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
  rcases hmem with ⟨hfPair, hdPair, hdNewSw, heNewSw, hfInt, hgInt, hraSw, hdstSw, hetaSw,
    hpfSw, hpfaSw, hpdSw, hpdaSw, hnfgSw, hBSw, hmodSw, hmodeSw⟩
  have hpFN : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hfPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDN : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108) := by
    rcases hdPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have heN : (sp + 172#32).toNat = sp.toNat + 172 := by
    rw [BitVec.toNat_add, show (172#32).toNat = 172 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h232Loc : isLocalWordAddr (sp + 232#32) :=
    c3iv_addr_local sp 232 hspLo' hsp4' (by decide) (by lia)
  have h264Loc : isLocalWordAddr (sp + 264#32) :=
    c3iv_addr_local sp 264 hspLo' hsp4' (by decide) (by lia)
  have h260Stk : isMegaStackWordAddr 3 (sp + 260#32) :=
    c3iv_addr_stack sp 260 hspLo' hsp4' (by decide) (by lia)
  have hpDAltLo : megaImageBytes 3 ≤ pDAlt.toNat := Nat.le_trans hspLo' (by lia)
  have heLoImg : megaImageBytes 3 ≤ (sp + 172#32).toNat := Nat.le_trans hspLo' (by lia)
  let M : Nat := if mode = 0#32 then n256 else p256
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have hmsVal : words32Nat ms = M := by
    rcases hmode with rfl | rfl
    · simpa [ms, M] using words32Nat_constN
    · simpa [ms, M] using words32Nat_constP
  let rPD := evalMegaBlock c3IvPromDOps c0 imSw []
  have hblkPD := coreIoExec_of_megaBlock 3 3 0x48c c3IvPromDOps cert_ivPromD c0 imSw []
    hpc hnt hnp hldSw (by simp only [c3IvPromDOps, mpC, mp0, mpI, mpL, exI, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp,
                i64w (232 : Int64) 232#32, i64w (264 : Int64) 264#32, h232Loc,
                h264Loc, and_self])
  dsimp only at hblkPD
  have hpcPD : rPD.1.pc = 0x494#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntPD : rPD.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpPD : rPD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregPD : getSReg rPD.1 .x2 = sp ∧ getSReg rPD.1 .x10 = pDAlt ∧
      getSReg rPD.1 .x11 = 7#32 ∧ getSReg rPD.1 .x12 = pM := by
    simp only [rPD, c3IvPromDOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0, BitVec.zero_add, hsp,
        i64w (232 : Int64) 232#32, i64w (7 : Int64) 7#32, i64w (264 : Int64) 264#32, hpdSw,
        hmodSw, pM, and_self]
  have hjPD := coreIoExec_jal_tgt 3 0x494 .x1 468 2 0x668#32 0x496#32 cert_ivJPromD
    (by decide) (by decide) (by decide) rPD.1 imSw hpcPD hntPD hnpPD hldSw
  let cJPD := { setSReg rPD.1 .x1 0x496#32 with pc := 0x668#32 }
  have hmsRdSw : readWords imSw pM 8 = ms := by
    rcases hmode with rfl | rfl; exact c3_rodata_const_N hldSw; exact c3_rodata_const_P hldSw
  have hbigM : (2 ^ 223 : Int) ≤ (words32Nat ms : Int) :=
    by rw [hmsVal]; rcases hmode with rfl | rfl <;> decide
  have hmLt : words32Nat ms < 2 ^ 256 := by rw [hmsVal]; rcases hmode with rfl | rfl <;> decide
  have hRangeD : -(words32Nat ms : Int) ≤ words32Int dsNew ∧
    words32Int dsNew < (words32Nat ms : Int) := by
    have := c3iv_words32Int_bound_of_len_le7 dsNew (by lia); lia
  have hRangeE : -(words32Nat ms : Int) ≤ words32Int esNew ∧
    words32Int esNew < (words32Nat ms : Int) := by
    have := c3iv_words32Int_bound_of_len_le7 esNew (by lia); lia
  have hpMDisjD : pM.toNat + 32 ≤ pDAlt.toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    exact Nat.le_trans hlo hpDAltLo
  have hpMDisjE : pM.toNat + 32 ≤ (sp + 172#32).toNat := by
    have hlo : pM.toNat + 32 ≤ megaImageBytes 3 := by rcases hmode with rfl | rfl <;> decide
    exact Nat.le_trans hlo heLoImg
  obtain ⟨trPD, cPD, imPD, hcmPD, hexPD, hpcPD', hntPD', hnpPD', hldPD, hagPD, hrdPD, htgtDLt,
    hspPD, _, _⟩ :=
    c3_promote_signed_to_mod_exec cJPD imSw pDAlt pM 0x496#32 7 (by decide) (by decide)
      dsNew ms hdsNewL hmsL hRangeD hmLt rfl
      (by simp only [cJPD, setSReg_trapped, hntPD])
      (by simp only [cJPD, setSReg_pendingWb, hnpPD]) hldSw
      (by simp only [cJPD, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPD.2.1])
      (by simp only [cJPD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPD.2.2.1])
      (by simp only [cJPD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPD.2.2.2])
      hpDAltLo (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia) hdNewSw
      (by rcases hmode with rfl | rfl <;> decide) (by rcases hmode with rfl | rfl <;> decide)
      hmsRdSw (Or.inr hpMDisjD)
  have hspPD' : getSReg cPD .x2 = sp := by
    rw [hspPD]; simp only [cJPD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregPD.1]
  have hmodPD : imPD.readWord ((sp + 264#32).extractLsb' 2 10) = pM := by
    rw [hagPD _ (Or.inr (by rw [sp_slot_idx sp 264 hsp4' (by decide) (by lia)]; lia)), hmodSw]
  let rPE := evalMegaBlock c3IvPromEOps cPD imPD []
  have hblkPE := coreIoExec_of_megaBlock 3 3 0x496 c3IvPromEOps cert_ivPromE cPD imPD []
    hpcPD' hntPD' hnpPD' hldPD (by simp only [c3IvPromEOps, mpC, mp0, mpI, mpL, exI, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspPD',
                i64w (264 : Int64) 264#32, h264Loc, and_self])
  dsimp only at hblkPE
  have hpcPE : rPE.1.pc = 0x49e#32 := by rw [evalMegaBlock_pc, hpcPD']; decide
  have hntPE : rPE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPD'
  have hnpPE : rPE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPD'
  have hregPE : getSReg rPE.1 .x2 = sp ∧ getSReg rPE.1 .x10 = sp + 172#32 ∧
      getSReg rPE.1 .x11 = 7#32 ∧ getSReg rPE.1 .x12 = pM := by
    simp only [rPE, c3IvPromEOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0, BitVec.zero_add, hspPD',
        i64w (172 : Int64) 172#32, i64w (7 : Int64) 7#32, i64w (264 : Int64) 264#32,
        hmodPD, and_self]
  have hjPE := coreIoExec_jal_tgt 3 0x49e .x1 458 2 0x668#32 0x4a0#32 cert_ivJPromE
    (by decide) (by decide) (by decide) rPE.1 imPD hpcPE hntPE hnpPE hldPD
  let cJPE := { setSReg rPE.1 .x1 0x4a0#32 with pc := 0x668#32 }
  have hmsRdPD : readWords imPD pM 8 = ms := by
    rcases hmode with rfl | rfl; exact c3_rodata_const_N hldPD; exact c3_rodata_const_P hldPD
  have heNewPD : readWords imPD (sp + 172#32) 7 = esNew :=
    (readWords_eq_of_agreeOutside hagPD
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
      (Or.inr (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))).trans heNewSw
  obtain ⟨trPE, cPE, imPE, hcmPE, hexPE, hpcPE', hntPE', hnpPE', hldPE, hagPE, hrdPE, htgtELt,
    hspPE, _, _⟩ :=
    c3_promote_signed_to_mod_exec cJPE imPD (sp + 172#32) pM 0x4a0#32 7 (by decide) (by decide)
      esNew ms hesNewL hmsL hRangeE hmLt rfl
      (by simp only [cJPE, setSReg_trapped, hntPE])
      (by simp only [cJPE, setSReg_pendingWb, hnpPE]) hldPD
      (by simp only [cJPE, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPE.2.1])
      (by simp only [cJPE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPE.2.2.1])
      (by simp only [cJPE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPE.2.2.2])
      heLoImg (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia) heNewPD
      (by rcases hmode with rfl | rfl <;> decide) (by rcases hmode with rfl | rfl <;> decide)
      hmsRdPD (Or.inr hpMDisjE)
  have hspPE' : getSReg cPE .x2 = sp := by
    rw [hspPE]; simp only [cJPE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregPE.1]
  let rZ := evalMegaBlock c3IvZeroNdeOps cPE imPE []
  have hblkZ := coreIoExec_of_megaBlock 3 1 0x4a0 c3IvZeroNdeOps cert_ivZeroNde cPE imPE []
    hpcPE' hntPE' hnpPE' hldPE (by simp [c3IvZeroNdeOps, mpC, mp0, mpI])
  dsimp only at hblkZ
  have hpcZ : rZ.1.pc = 0x4a2#32 := by rw [evalMegaBlock_pc, hpcPE']; decide
  have hntZ : rZ.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPE'
  have hnpZ : rZ.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPE'
  have hregZ : getSReg rZ.1 .x2 = sp ∧ getSReg rZ.1 .x5 = 0#32 := by
    simp only [rZ, c3IvZeroNdeOps, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte, c3iv2_getSReg_x0,
        BitVec.zero_add, hspPE', i64w (0 : Int64) 0#32, and_self]
  let rSt := evalMegaBlock c3IvStNdeOps rZ.1 imPE []
  have hblkSt := coreIoExec_of_megaBlock 3 1 0x4a2 c3IvStNdeOps cert_ivStNde rZ.1 imPE []
    hpcZ hntZ hnpZ hldPE (by
      simp only [c3IvStNdeOps, mpC, mp0, mpS, hregZ.1, i64w (260 : Int64) 260#32,
                h260Stk, and_self])
  dsimp only at hblkSt
  let imSt := imPE.writeWord ((sp + 260#32).extractLsb' 2 10) 0#32
  have himSt : rSt.2.1 = imSt := by
    simp only [rSt, c3IvStNdeOps, evC, ev0, exS, hregZ.1, hregZ.2,
        i64w (260 : Int64) 260#32, imSt]
  have hldSt : MegaImemLoaded 3 imSt := megaImemLoaded_writeWord_stack hldPE h260Stk
  have hpcSt : rSt.1.pc = 0x4a6#32 := by rw [evalMegaBlock_pc, hpcZ]; decide
  have hntSt : rSt.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
  have hnpSt : rSt.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
  have hjT := coreIoExec_jal_tgt 3 0x4a6 .x0 44 2 0x4d2#32 0x4a8#32 cert_ivJUnredTrim
    (by decide) (by decide) (by decide) rSt.1 imSt hpcSt hntSt hnpSt hldSt
  have hagSt : imemAgreeOutside imPE imSt (sp.toNat / 4 + 65) (sp.toNat / 4 + 66) := by
    have h260N : (sp + 260#32).toNat = sp.toNat + 260 := by
      rw [BitVec.toNat_add, show (260#32).toNat = 260 from rfl,
        Nat.mod_eq_of_lt (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)]
    exact imemAgreeOutside_writeWord_addr
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; rw [h260N]; lia)
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; rw [h260N]; lia)
      (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; rw [h260N]; lia)
  have hagPromAll : imemAgreeOutside imSw imSt (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagPD (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
        (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))
      (imemAgreeOutside_trans
        (imemAgreeOutside_mono hagPE
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))
        (imemAgreeOutside_mono hagSt
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia) (Nat.le_refl _)))
  have hagPromLoc : ∀ off, off % 4 = 0 →
      off ∈ ([208, 216, 220, 224, 228, 232, 236, 240, 248, 264, 268] : List Nat) →
      imSt.readWord ((sp + w32 off).extractLsb' 2 10) =
        imSw.readWord ((sp + w32 off).extractLsb' 2 10) := by
    intro off ho4 hmem
    have hhi : sp.toNat + off + 4 ≤ 0x1000 := by
      clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        <;> lia
    have hne : off ≠ 260 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        <;> decide
    have hge : 52 ≤ off / 4 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        <;> lia
    dsimp only [imSt]
    rw [rw_writeWord_ne _ sp 260 off _ hsp4' (by decide) ho4
        (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia) hhi hne.symm,
      hagPE _ (Or.inr (by
        clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE
        rw [sp_slot_idx sp off hsp4' ho4 hhi]; lia)),
      hagPD _ (Or.inr (by
        clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE
        rw [sp_slot_idx sp off hsp4' ho4 hhi]; lia))]
  have hexProm1 : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = imSw) (fun c im => c = cPD ∧
    im = imPD) :=
    ((hblkPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
  have hexProm2 : CoreIoExec 3 _ (fun c im => c = cPD ∧ im = imPD)
      (fun c im => c = { rSt.1 with pc := 0x4d2#32 } ∧ im = imSt ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 3 im) :=
    (((((hblkPE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkSt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSt ▸ h.2.1⟩))).trans hjT
  refine ⟨_, { rSt.1 with pc := 0x4d2#32 }, imSt, ?_, hexProm1.trans hexProm2,
    rfl, hntSt, hnpSt, hldSt,
    (by rw [getSReg_with_pc, c3_evalMegaBlock_preserves_reg .x2 c3IvStNdeOps (by decide)]
        exact hregZ.1),
    hagPromAll, ?_⟩
  · simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3IvPromDOps (by decide),
      show commProj [(0x494#32, .pure)] = [] from rfl, hcmPD,
      c3_commProj_evalMegaBlock_free c3IvPromEOps (by decide),
      show commProj [(0x49e#32, .pure)] = [] from rfl, hcmPE,
      c3_commProj_evalMegaBlock_free c3IvZeroNdeOps (by decide),
      c3_commProj_evalMegaBlock_free c3IvStNdeOps (by decide),
      show commProj [(0x4a6#32, .pure)] = [] from rfl, List.nil_append]
  · refine ⟨hB20, hnFg1, hnFg8, (by rw [hspC]; exact hfPair),
      (by rw [hspC]; exact hdPair.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
      hiter.2.2.2.2.2.2,
      (by rw [hspC]; exact (hagPromLoc 208 (by decide) (by decide)).trans hraSw),
      (by rw [hspC]; exact (hagPromLoc 216 (by decide) (by decide)).trans hdstSw),
      (by rw [hspC, hagPromLoc 220 (by decide) (by decide)]; exact hetaSw),
      (by rw [hspC]; exact (hagPromLoc 224 (by decide) (by decide)).trans hpfSw),
      (by rw [hspC]; exact (hagPromLoc 228 (by decide) (by decide)).trans hpfaSw),
      (by rw [hspC]; exact (hagPromLoc 232 (by decide) (by decide)).trans hpdSw),
      (by rw [hspC]; exact (hagPromLoc 236 (by decide) (by decide)).trans hpdaSw),
      (by rw [hspC]; exact (hagPromLoc 240 (by decide) (by decide)).trans hnfgSw),
      (by rw [hspC]; exact (hagPromLoc 248 (by decide) (by decide)).trans hBSw),
      (by rw [hspC]; exact WordMem.readWord_writeWord_same ..),
      (by rw [hspC]; exact (hagPromLoc 264 (by decide) (by decide)).trans hmodSw),
      (by rw [hspC]; exact (hagPromLoc 268 (by decide) (by decide)).trans hmodeSw),
      ?_, fun h => by lia, fun _ => Or.inr ⟨rfl, ?_, ?_⟩⟩
    · dsimp only at hiter ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      have hfSt : readWords imSt pF (nFg + 1) = readWords imSw pF (nFg + 1) :=
        readWords_eq_of_agreeOutside hagPromAll
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (Or.inl (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))
      have hgSt : readWords imSt sp (nFg + 1) = readWords imSw sp (nFg + 1) :=
        readWords_eq_of_agreeOutside hagPromAll
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia) hsp4'
          (Or.inl (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))
      rw [hspC, hfSt, hgSt, hfInt, hgInt, hiter.2.1, hiter.2.2.1]
      exact ⟨hiter.1, hiter.2.2.2.1, rfl, rfl, hiter.2.2.2.2.1, hiter.2.2.2.2.2.1⟩
    · dsimp only at hiter ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      let tgtD : Nat := if words32Int dsNew <
        0 then (words32Int dsNew + words32Nat ms).toNat else (words32Int dsNew).toNat
      have hrD : readWords imSt pDAlt 8 = natToWords32 8 tgtD :=
        (readWords_eq_of_agreeOutside hagSt
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (Or.inl (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))).trans
          ((readWords_eq_of_agreeOutside hagPE
            (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
            (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
            (Or.inl (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))).trans hrdPD)
      rw [hrD, words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans htgtDLt hmLt)]
      have h1 : (tgtD : Int) % (M : Int) = words32Int dsNew % (M : Int) := by
        dsimp only [tgtD]
        by_cases hneg : words32Int dsNew < 0
        · rw [ite_eq_left hneg, Int.toNat_of_nonneg (c3iv2_add_nonneg_of_neg_le hRangeD.1),
            hmsVal, Int.add_emod_right]
        · rw [ite_eq_right hneg, Int.toNat_of_nonneg (Int.not_lt.mp hneg)]
      rw [Int.mul_emod, h1, ← Int.mul_emod, hiter.2.1]; exact hdNewMod
    · dsimp only at hiter ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      let tgtE : Nat := if words32Int esNew <
        0 then (words32Int esNew + words32Nat ms).toNat else (words32Int esNew).toNat
      have hrE : readWords imSt (sp + 172#32) 8 = natToWords32 8 tgtE :=
        (readWords_eq_of_agreeOutside hagSt
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia)
          (Or.inl (by clear hdNewMod hesNewMod hmsVal hiter hRangeD hRangeE; lia))).trans hrdPE
      rw [hspC, hrE, words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans htgtELt hmLt)]
      have h1 : (tgtE : Int) % (M : Int) = words32Int esNew % (M : Int) := by
        dsimp only [tgtE]
        by_cases hneg : words32Int esNew < 0
        · rw [ite_eq_left hneg, Int.toNat_of_nonneg (c3iv2_add_nonneg_of_neg_le hRangeE.1),
            hmsVal, Int.add_emod_right]
        · rw [ite_eq_right hneg, Int.toNat_of_nonneg (Int.not_lt.mp hneg)]
      rw [Int.mul_emod, h1, ← Int.mul_emod, hiter.2.2.1]; exact hesNewMod


private theorem c3iv_de_unred_cont_grow_exec (c0 : CSt) (im0 imSw : Imem)
    (sp0 sp dstPtr ra mode : W32) (x0 B nFg nDe : Nat) (pF pFAlt pD pDAlt : W32)
    (eta f1 g1 : Int) (dsNew esNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hnDe1 : 1 ≤ nDe) (hnDe6 : nDe ≤ 6)
    (hdsNewL : dsNew.length = nDe + 1) (hesNewL : esNew.length = nDe + 1)
    (hdNewMod : (words32Int dsNew * (x0 : Int)) %
      ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hesNewMod : (words32Int esNew * (x0 : Int)) %
      ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * g1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hspDef : sp = sp0 + (-288 : Int64).toBitVec.setWidth 32)
    (hspN : sp.toNat = sp0.toNat - 288) (hsp4' : sp.toNat % 4 = 0)
    (_hspLo' : megaImageBytes 3 ≤ sp.toNat) (hspHi' : sp.toNat + 288 ≤ 0x1000)
    (hfPair : (pF = sp + 36#32 ∧ pFAlt = sp + 72#32) ∨ (pF = sp + 72#32 ∧ pFAlt = sp + 36#32))
    (hdPair : (pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32))
    (hfInt : words32Int (readWords im0 pF (nFg + 1)) = f1)
    (hgInt : words32Int (readWords im0 sp (nFg + 1)) = g1)
    (hraRd : im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra)
    (hdstRd : im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr)
    (hetaRd : (im0.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = eta)
    (hpfRd : im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF)
    (hpfaRd : im0.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt)
    (hnfgRd : im0.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg)
    (hBRd : im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B)
    (hndeRd : im0.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe)
    (hmodPtrRd : im0.readWord ((sp + 264#32).extractLsb' 2 10) =
      (if mode = 0#32 then 0x0a90#32 else 0x0a70#32))
    (hmodeRd : im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hiter : let M : Nat := if mode = 0#32 then n256 else p256
      let (dB, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
      dB = -(2 * eta + 1) ∧ fB = f1 ∧ gB = g1 ∧ f1 % 2 = 1 ∧
      f1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧ g1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      eta.natAbs ≤ 60 * B + 1)
    (h260Loc : isLocalWordAddr (sp + 260#32))
    (h260Stk : isMegaStackWordAddr 3 (sp + 260#32))
    (hagSwAll : imemAgreeOutside im0 imSw (sp.toNat / 4 + 43) (sp.toNat / 4 + 60))
    (hdNewSw : readWords imSw pDAlt (nDe + 1) = dsNew)
    (heNewSw : readWords imSw (sp + 172#32) (nDe + 1) = esNew)
    (hagSwLoc : ∀ off, off % 4 = 0 →
      off ∈ ([208, 216, 220, 224, 228, 240, 248, 260, 264, 268] : List Nat) →
      imSw.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10))
    (hpdSw : imSw.readWord ((sp + 232#32).extractLsb' 2 10) = pDAlt)
    (hpdaSw : imSw.readWord ((sp + 236#32).extractLsb' 2 10) = pD)
    (hfSw : readWords imSw pF (nFg + 1) = readWords im0 pF (nFg + 1))
    (hgSw : readWords imSw sp (nFg + 1) = readWords im0 sp (nFg + 1))
    (hpda4 : pDAlt.toNat % 4 = 0) (hpdaHi : pDAlt.toNat + 32 ≤ sp.toNat + 172)
    (hpf4 : pF.toNat % 4 = 0) (hpfHi : pF.toNat + 36 ≤ sp.toNat + 108)
    (heN : (sp + 172#32).toNat = sp.toNat + 172)
    (hpc : c0.pc = 0x480#32) (hntSw : c0.trapped = false) (hnpSw : c0.pendingWb = none)
    (hldSw : MegaImemLoaded 3 imSw) (hspSw : getSReg c0 .x2 = sp) :
    ∃ tr c1 im1 nDe',
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = imSw)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x4d2#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) ∧
      IvLoopInv sp0 dstPtr ra mode x0 im1 B nFg pF pFAlt pDAlt pD eta nDe' := by
  have _ := hnDe1
  let M : Nat := if mode = 0#32 then n256 else p256
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hspC : c3IvSp sp0 = sp := hspDef.symm
  let rIn := evalMegaBlock c3IvIncNdeOps c0 imSw []
  have hblkIn := coreIoExec_of_megaBlock 3 3 0x480 c3IvIncNdeOps cert_ivIncNde
    c0 imSw [] hpc hntSw hnpSw hldSw
    (by simp only [c3IvIncNdeOps, mpC, mp0, mpI, mpL, hspSw,
            i64w (260 : Int64) 260#32, h260Loc, and_self])
  dsimp only at hblkIn
  have hpcIn : rIn.1.pc = 0x488#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntIn : rIn.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSw
  have hnpIn : rIn.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSw
  have hnde1 : w32 nDe + 1#32 = w32 (nDe + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hregIn : getSReg rIn.1 .x2 = sp ∧ getSReg rIn.1 .x5 = w32 (nDe + 1) ∧
    getSReg rIn.1 .x13 = 7#32 := by
    simp only [rIn, c3IvIncNdeOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        c3iv2_getSReg_x0, BitVec.zero_add, hspSw, i64w (260 : Int64) 260#32,
        i64w (1 : Int64) 1#32, i64w (7 : Int64) 7#32,
        (hagSwLoc 260 (by decide) (by decide)).trans hndeRd, hnde1, and_self]
  have hbr7 := coreIoExec_branch_tgt 3 0x488 2 .x5 .x13 26 4 0x4a2#32 0x48c#32 cert_ivBrLt7
    (by decide) (by decide) (by decide) rIn.1 imSw hpcIn hntIn hnpIn hldSw
  by_cases hlt7 : nDe + 1 < 7
  · have hcT : branchCond 2 (getSReg rIn.1 .x5) (getSReg rIn.1 .x13) = true := by
      rw [hregIn.2.1, hregIn.2.2]
      have hN : (w32 (nDe + 1)).toNat = nDe + 1 := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by clear hdNewMod hesNewMod hiter; lia)
      have hI : (w32 (nDe + 1)).toInt = ((nDe + 1 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, hN]
        have : 2 * (nDe + 1) < 2 ^ 32 := by clear hdNewMod hesNewMod hiter; lia
        simp [this]
      have hltI : ((nDe + 1 : Nat) : Int) < 7 := by clear hdNewMod hesNewMod hiter; lia
      simp only [branchCond, BitVec.slt, hI, show (7#32 : W32).toInt = 7 from rfl,
        decide_eq_true hltI]
    have hbr70 : CoreIoExec 3 [(0x488#32, .pure)] (fun c im => c = rIn.1 ∧ im = imSw)
        (fun c im => c = { rIn.1 with pc := 0x4a2#32 } ∧ im = imSw ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr7
    have hbr7' : CoreIoExec 3 [(0x488#32, .pure)] (fun c im => c = rIn.1 ∧ im = imSw)
        (fun c im => c = { rIn.1 with pc := 0x4a2#32 } ∧ im = imSw) :=
      hbr70.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    let rSt := evalMegaBlock c3IvStNdeOps { rIn.1 with pc := 0x4a2#32 } imSw []
    have hblkSt := coreIoExec_of_megaBlock 3 1 0x4a2 c3IvStNdeOps cert_ivStNde
      { rIn.1 with pc := 0x4a2#32 } imSw [] rfl hntIn hnpIn hldSw
      (by simp only [c3IvStNdeOps, mpC, mp0, mpS, getSReg_with_pc, hregIn.1,
              i64w (260 : Int64) 260#32, h260Stk, and_self])
    dsimp only at hblkSt
    let imSt := imSw.writeWord ((sp + 260#32).extractLsb' 2 10) (w32 (nDe + 1))
    have himSt : rSt.2.1 = imSt := by
      simp only [rSt, c3IvStNdeOps, evC, ev0, exS, getSReg_with_pc, hregIn.1, hregIn.2.1,
          i64w (260 : Int64) 260#32, imSt]
    have hldSt : MegaImemLoaded 3 imSt := megaImemLoaded_writeWord_stack hldSw h260Stk
    have hpcSt : rSt.1.pc = 0x4a6#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntSt : rSt.1.trapped = false := (evalMegaBlock_trapped ..).trans hntIn
    have hnpSt : rSt.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpIn
    have hjT := coreIoExec_jal_tgt 3 0x4a6 .x0 44 2 0x4d2#32 0x4a8#32 cert_ivJUnredTrim
      (by decide) (by decide) (by decide) rSt.1 imSt hpcSt hntSt hnpSt hldSt
    have hagSt : imemAgreeOutside imSw imSt (sp.toNat / 4 + 65) (sp.toNat / 4 + 66) := by
      have h260N : (sp + 260#32).toNat = sp.toNat + 260 := by
        rw [BitVec.toNat_add, show (260#32).toNat = 260 from rfl, Nat.mod_eq_of_lt (by lia)]
      exact imemAgreeOutside_writeWord_addr (by rw [h260N]; lia) (by rw [h260N]; lia)
        (by rw [h260N]; lia)
    have hagStAll : imemAgreeOutside im0 imSt (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) :=
      imemAgreeOutside_trans (imemAgreeOutside_mono hagSwAll (by lia) (by lia))
        (imemAgreeOutside_mono hagSt (by lia) (Nat.le_refl _))
    refine ⟨_, { rSt.1 with pc := 0x4d2#32 }, imSt, nDe + 1, ?_,
      (((hblkIn.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        hbr7').trans (hblkSt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
          himSt ▸ h.2.1⟩))).trans hjT,
      rfl, hntSt, hnpSt, hldSt,
      by rw [getSReg_with_pc, c3_evalMegaBlock_preserves_reg .x2 c3IvStNdeOps (by decide),
           getSReg_with_pc]; exact hregIn.1, hagStAll, ?_⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3IvIncNdeOps (by decide),
        show commProj [(0x488#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3IvStNdeOps (by decide),
        show commProj [(0x4a6#32, .pure)] = [] from rfl, List.nil_append]
    · refine ⟨hB20, hnFg1, hnFg8, (by rw [hspC]; exact hfPair),
        (by rw [hspC]; exact hdPair.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
        hiter.2.2.2.2.2.2,
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 208 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 208 (by decide) (by decide)).trans hraRd)),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 216 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 216 (by decide) (by decide)).trans hdstRd)),
        (by rw [hspC, rw_writeWord_ne _ sp 260 220 _ hsp4' (by decide) (by decide) (by lia) (by
          lia) (by decide),
              hagSwLoc 220 (by decide) (by decide)]
            exact hetaRd),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 224 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 224 (by decide) (by decide)).trans hpfRd)),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 228 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 228 (by decide) (by decide)).trans hpfaRd)),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 232 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans hpdSw),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 236 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans hpdaSw),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 240 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 240 (by decide) (by decide)).trans hnfgRd)),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 248 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 248 (by decide) (by decide)).trans hBRd)),
        (by rw [hspC]; exact WordMem.readWord_writeWord_same ..),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 264 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 264 (by decide) (by decide)).trans hmodPtrRd)),
        (by rw [hspC]
            exact (rw_writeWord_ne _ sp 260 268 _ hsp4' (by decide) (by decide) (by lia) (by
              lia) (by decide)).trans
              ((hagSwLoc 268 (by decide) (by decide)).trans hmodeRd)),
        ?_, fun h => by lia, fun _ => Or.inl ⟨by lia, by lia, ?_, ?_⟩⟩
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        have hfSt : readWords imSt pF (nFg + 1) = readWords im0 pF (nFg + 1) :=
          (readWords_eq_of_agreeOutside hagSt (by lia) (by lia) (Or.inl (by lia))).trans hfSw
        have hgSt : readWords imSt sp (nFg + 1) = readWords im0 sp (nFg + 1) :=
          (readWords_eq_of_agreeOutside hagSt (by lia) hsp4' (Or.inl (by lia))).trans hgSw
        rw [hspC, hfSt, hgSt, hfInt, hgInt, hiter.2.1, hiter.2.2.1]
        exact ⟨hiter.1, hiter.2.2.2.1, rfl, rfl, hiter.2.2.2.2.1, hiter.2.2.2.2.2.1⟩
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        have hrD : readWords imSt pDAlt (nDe + 1) = dsNew :=
          (readWords_eq_of_agreeOutside hagSt (by lia) (by lia) (Or.inl (by lia))).trans
            hdNewSw
        rw [hrD, hiter.2.1]; exact hdNewMod
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        have hrE : readWords imSt (sp + 172#32) (nDe + 1) = esNew :=
          (readWords_eq_of_agreeOutside hagSt (by lia) (by lia) (Or.inl (by lia))).trans
            heNewSw
        rw [hspC, hrE, hiter.2.2.1]; exact hesNewMod
  · have hndeEq6 : nDe = 6 := by lia
    have hcF : branchCond 2 (getSReg rIn.1 .x5) (getSReg rIn.1 .x13) = false := by
      rw [hregIn.2.1, hregIn.2.2, hndeEq6]; decide
    have hbr70 : CoreIoExec 3 [(0x488#32, .pure)] (fun c im => c = rIn.1 ∧ im = imSw)
        (fun c im => c = { rIn.1 with pc := 0x48c#32 } ∧ im = imSw ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr7
    have hbr7' : CoreIoExec 3 [(0x488#32, .pure)] (fun c im => c = rIn.1 ∧ im = imSw)
        (fun c im => c = { rIn.1 with pc := 0x48c#32 } ∧ im = imSw) :=
      hbr70.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    -- Promote d (`pDAlt`) and e (`sp + 172`), then store `n_de = 0`!

    have hds7 : dsNew.length = 7 := by lia
    have hes7 : esNew.length = 7 := by lia
    obtain ⟨trPr, cPr, imSt, hcmPr, hexPr, hpcPr, hntPr, hnpPr, hldSt, hspPr, hagPr, hinvPr⟩ :=
      c3iv_de_unred_promote_exec { rIn.1 with pc := 0x48c#32 } imSw sp0 dstPtr ra mode x0 B nFg
        pF pFAlt pD pDAlt eta f1 g1 dsNew esNew hmode hB1 hB20 hnFg1 hnFg8 hds7 hes7 hdNewMod
        hesNewMod hspLo hsp4 hspHi
        (by dsimp only; rw [← hspDef]
            exact ⟨hfPair, hdPair,
              (by show readWords imSw pDAlt (6 + 1) = dsNew; rw [← hndeEq6]; exact hdNewSw),
              (by show readWords imSw (sp + 172#32) (6 + 1) = esNew; rw [← hndeEq6]; exact heNewSw),
              (by rw [hfSw]; exact hfInt), (by rw [hgSw]; exact hgInt),
              (hagSwLoc 208 (by decide) (by decide)).trans hraRd,
              (hagSwLoc 216 (by decide) (by decide)).trans hdstRd,
              (by rw [hagSwLoc 220 (by decide) (by decide)]; exact hetaRd),
              (hagSwLoc 224 (by decide) (by decide)).trans hpfRd,
              (hagSwLoc 228 (by decide) (by decide)).trans hpfaRd,
              hpdSw, hpdaSw,
              (hagSwLoc 240 (by decide) (by decide)).trans hnfgRd,
              (hagSwLoc 248 (by decide) (by decide)).trans hBRd,
              (hagSwLoc 264 (by decide) (by decide)).trans hmodPtrRd,
              (hagSwLoc 268 (by decide) (by decide)).trans hmodeRd⟩)
        hiter rfl hntIn hnpIn hldSw (by rw [getSReg_with_pc, ← hspDef]; exact hregIn.1)
    have hagPromAll : imemAgreeOutside im0 imSt (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) :=
      imemAgreeOutside_trans
        (imemAgreeOutside_mono hagSwAll (by lia) (by lia))
        (by rw [← hspDef] at hagPr; exact hagPr)
    refine ⟨_, cPr, imSt, 0, ?_,
      ((hblkIn.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        hbr7').trans hexPr,
      hpcPr, hntPr, hnpPr, hldSt, (by rw [← hspDef] at hspPr; exact hspPr), hagPromAll, hinvPr⟩
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3IvIncNdeOps (by decide),
      show commProj [(0x488#32, .pure)] = [] from rfl, hcmPr, List.nil_append]

private noncomputable def c3IvrModEPrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4b8, .lw .x8 .x2 252, 2), (0x4ba, .lw .x9 .x2 256, 4),
   (0x4be, .imm .addi .x10 .x2 172, 2), (0x4c0, .lw .x11 .x2 232, 2),
   (0x4c2, .imm .addi .x12 .x2 172, 2), (0x4c4, .lw .x7 .x2 268, 4)]
private noncomputable def c3IvrModSwapDOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x4ca, .lw .x11 .x2 232, 2), (0x4cc, .lw .x12 .x2 236, 2),
   (0x4ce, .sw .x12 .x2 232, 2), (0x4d0, .sw .x11 .x2 236, 2)]

private theorem cert_ivrModEPrep : decodeMegaBlock 3 0x4b8 6 = some c3IvrModEPrepOps := by decide
private theorem cert_ivrJModE : checkJalAt 3 0x4c8 .x1 692 2 = true := by decide
private theorem cert_ivrModSwapD : decodeMegaBlock 3 0x4ca 4 = some c3IvrModSwapDOps := by decide

@[expose] public section


theorem c3iv_de_unred_cont_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg nDe : Nat) (pF pFAlt pD pDAlt : W32) (eta f1 g1 q r : Int) (ds es dsNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hnDe1 : 1 ≤ nDe) (hnDe6 : nDe ≤ 6)
    (hdsL : ds.length = nDe) (hesL : es.length = nDe) (hdsNewL : dsNew.length = nDe + 1)
    (hqr : q.natAbs + r.natAbs ≤ 2 ^ 30)
    (hdNewMod : (words32Int dsNew * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (heNewMod : ((q * words32Int ds + r * words32Int es) * (x0 : Int)) %
      ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * g1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hmem : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      ((pF = sp + 36#32 ∧ pFAlt = sp + 72#32) ∨ (pF = sp + 72#32 ∧ pFAlt = sp + 36#32)) ∧
      ((pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32)) ∧
      readWords im0 pD nDe = ds ∧ readWords im0 (sp + 172#32) nDe = es ∧
      readWords im0 pDAlt (nDe + 1) = dsNew ∧
      words32Int (readWords im0 pF (nFg + 1)) = f1 ∧
      words32Int (readWords im0 sp (nFg + 1)) = g1 ∧
      im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      (im0.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = eta ∧
      im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im0.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt ∧
      im0.readWord ((sp + 232#32).extractLsb' 2 10) = pD ∧
      im0.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im0.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg ∧
      im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      (im0.readWord ((sp + 252#32).extractLsb' 2 10)).toInt = q ∧
      (im0.readWord ((sp + 256#32).extractLsb' 2 10)).toInt = r ∧
      im0.readWord ((sp + 260#32).extractLsb' 2 10) = w32 nDe ∧
      im0.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (h14 : dsNew[nDe]? = some (getSReg c0 .x14))
    (h15 : dsNew[nDe - 1]? = some (getSReg c0 .x15))
    (hiter : let M : Nat := if mode = 0#32 then n256 else p256
      let (dB, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
      dB = -(2 * eta + 1) ∧ fB = f1 ∧ gB = g1 ∧ f1 % 2 = 1 ∧
      f1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧ g1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      eta.natAbs ≤ 60 * B + 1)
    (hpc : c0.pc = 0x454#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
    ∃ tr c1 im1 nDe',
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x4d2#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 27) (sp.toNat / 4 + 66) ∧
      IvLoopInv sp0 dstPtr ra mode x0 im1 B nFg pF pFAlt pDAlt pD eta nDe' := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  dsimp only
  rw [← hspDef] at hsp hmem ⊢
  have hspC : c3IvSp sp0 = sp := hspDef.symm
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
  rcases hmem with ⟨hfPair, hdPair, hdRd, heRd, hdNewRd, hfInt, hgInt, hraRd, hdstRd, hetaRd,
    hpfRd, hpfaRd, hpdRd, hpdaRd, hnfgRd, hBRd, hqRd, hrRd, hndeRd, hmodPtrRd, hmodeRd⟩
  have hpFN : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hfPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDN : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108) := by
    rcases hdPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have heN : (sp + 172#32).toNat = sp.toNat + 172 := by
    rw [BitVec.toNat_add, show (172#32).toNat = 172 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h252Loc : isLocalWordAddr (sp + 252#32) :=
    c3iv_addr_local sp 252 hspLo' hsp4' (by decide) (by lia)
  have h256Loc : isLocalWordAddr (sp + 256#32) :=
    c3iv_addr_local sp 256 hspLo' hsp4' (by decide) (by lia)
  have h232Loc : isLocalWordAddr (sp + 232#32) :=
    c3iv_addr_local sp 232 hspLo' hsp4' (by decide) (by lia)
  have h236Loc : isLocalWordAddr (sp + 236#32) :=
    c3iv_addr_local sp 236 hspLo' hsp4' (by decide) (by lia)
  have h260Loc : isLocalWordAddr (sp + 260#32) :=
    c3iv_addr_local sp 260 hspLo' hsp4' (by decide) (by lia)
  have h264Loc : isLocalWordAddr (sp + 264#32) :=
    c3iv_addr_local sp 264 hspLo' hsp4' (by decide) (by lia)
  have h232Stk : isMegaStackWordAddr 3 (sp + 232#32) :=
    c3iv_addr_stack sp 232 hspLo' hsp4' (by decide) (by lia)
  have h236Stk : isMegaStackWordAddr 3 (sp + 236#32) :=
    c3iv_addr_stack sp 236 hspLo' hsp4' (by decide) (by lia)
  have h260Stk : isMegaStackWordAddr 3 (sp + 260#32) :=
    c3iv_addr_stack sp 260 hspLo' hsp4' (by decide) (by lia)
  let M : Nat := if mode = 0#32 then n256 else p256
  let pM : W32 := if mode = 0#32 then 0x0a90#32 else 0x0a70#32
  let ms : L32 := if mode = 0#32 then constNWords else constPWords
  have hmsL : ms.length = 8 := by rcases hmode with rfl | rfl <;> decide
  have hmsVal : words32Nat ms = M := by
    rcases hmode with rfl | rfl
    · simpa [ms, M] using words32Nat_constN
    · simpa [ms, M] using words32Nat_constP
  let qW := im0.readWord ((sp + 252#32).extractLsb' 2 10)
  let rW := im0.readWord ((sp + 256#32).extractLsb' 2 10)
  let dFlag := getSReg c0 .x14 ^^^ (getSReg c0 .x15).sshiftRight 31
  -- 1. Prep & call de_update_unred for e (`0x454..0x46c`)
  let rE1 := evalMegaBlock c3IvUnredE1Ops c0 im0 []
  have hblkE1 := coreIoExec_of_megaBlock 3 4 0x454 c3IvUnredE1Ops cert_ivUnredE1 c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvUnredE1Ops, mpC, mp0, mpB, mpI, mpL, exB,
                exI, exL, getSReg_with_pc, getSReg_setSReg_ite _ hw8,
                getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27,
                reduceCtorEq, ↓reduceIte, hsp, i64w (252 : Int64) 252#32,
                i64w (256 : Int64) 256#32, h252Loc, h256Loc, and_self])
  dsimp only at hblkE1
  obtain ⟨cE1, hcE1⟩ : ∃ c, rE1.1 = c := ⟨_, rfl⟩
  have hpcE1 : cE1.pc = 0x460#32 := hcE1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
  have hntE1 : cE1.trapped = false := hcE1 ▸ (evalMegaBlock_trapped ..).trans hnt
  have hnpE1 : cE1.pendingWb = none := hcE1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
  have hregE1 : getSReg cE1 .x2 = sp ∧ getSReg cE1 .x8 = qW ∧ getSReg cE1 .x9 = rW ∧
      getSReg cE1 .x27 = dFlag := by
    rw [← hcE1]
    simp only [rE1, c3IvUnredE1Ops, evC, ev0, exB, exI, exL, eiSa, ebX,
        getSReg_with_pc, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
        getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
        hsp, hsh31, i64w (252 : Int64) 252#32, i64w (256 : Int64) 256#32, qW, rW, dFlag,
        and_self]
  let rE2 := evalMegaBlock c3IvUnredE2Ops cE1 im0 []
  have hblkE2 := coreIoExec_of_megaBlock 3 4 0x460 c3IvUnredE2Ops cert_ivUnredE2 cE1 im0 []
    hpcE1 hntE1 hnpE1 hld (by simp only [c3IvUnredE2Ops, mpC, mp0, mpI, mpL, exI, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
                reduceCtorEq, ↓reduceIte, hregE1.1, i64w (232 : Int64) 232#32,
                i64w (260 : Int64) 260#32, h232Loc, h260Loc, and_self])
  dsimp only at hblkE2
  have hpcE2 : rE2.1.pc = 0x46a#32 := by rw [evalMegaBlock_pc, hpcE1]; decide
  have hntE2 : rE2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntE1
  have hnpE2 : rE2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpE1
  have hregE2 : getSReg rE2.1 .x2 = sp ∧ getSReg rE2.1 .x6 = w32 nDe ∧
      getSReg rE2.1 .x8 = qW ∧ getSReg rE2.1 .x9 = rW ∧ getSReg rE2.1 .x10 = sp + 172#32 ∧
      getSReg rE2.1 .x11 = pD ∧ getSReg rE2.1 .x12 = sp + 172#32 ∧ getSReg rE2.1 .x27 = dFlag := by
    simp only [rE2, c3IvUnredE2Ops, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregE1.1, hregE1.2.1,
        hregE1.2.2.1, hregE1.2.2.2, i64w (172 : Int64) 172#32, i64w (232 : Int64) 232#32,
        i64w (260 : Int64) 260#32, hpdRd, hndeRd, and_self]
  have hjE := coreIoExec_jal_tgt 3 0x46a .x1 418 2 0x60c#32 0x46c#32 cert_ivJUnredE
    (by decide) (by decide) (by decide) rE2.1 im0 hpcE2 hntE2 hnpE2 hld
  let cJE := { setSReg rE2.1 .x1 0x46c#32 with pc := 0x60c#32 }
  have heLoImg : megaImageBytes 3 ≤ (sp + 172#32).toNat :=
    Nat.le_trans hspLo' (by clear hdNewMod heNewMod hmsVal hiter; lia)
  obtain ⟨trE, cE, imE, esNew, hcmE, hexE, hpcE, hntE, hnpE, hldE, hagE, hesNewL, hrdE,
    hesNewInt, h14E, h15E, hspE, _, _, h27E⟩ :=
    c3_de_update_unred_exec cJE im0 (sp + 172#32) pD (sp + 172#32) qW rW 0x46c#32 nDe
      hnDe1 (by lia) ds es hdsL hesL (by rw [hqRd, hrRd]; exact hqr) rfl
      (by simp only [cJE, setSReg_trapped, hntE2])
      (by simp only [cJE, setSReg_pendingWb, hnpE2]) hld
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.2.2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregE2.2.1])
      heLoImg (by clear hdNewMod heNewMod hmsVal hiter; lia)
        (by clear hdNewMod heNewMod hmsVal hiter; lia)
      (by clear hdNewMod heNewMod hmsVal hiter; lia)
        (by clear hdNewMod heNewMod hmsVal hiter; lia) hdRd
      (by clear hdNewMod heNewMod hmsVal hiter; lia)
        (by clear hdNewMod heNewMod hmsVal hiter; lia) heRd
      (Or.inr (by clear hdNewMod heNewMod hmsVal hiter; lia)) (Or.inl rfl)
  have hspE' : getSReg cE .x2 = sp := by
    rw [hspE]; simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hregE2.1]
  have h27E' : getSReg cE .x27 = dFlag := by
    rw [h27E]; simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hregE2.2.2.2.2.2.2.2]
  -- 2. Combine sign-ext flag + swap pd_cur/pd_alt (`0x46c..0x47c`)
  let eFlag := getSReg cE .x14 ^^^ (getSReg cE .x15).sshiftRight 31
  let bothFlag := dFlag ||| eFlag
  let rOr := evalMegaBlock c3IvUnredOrOps cE imE []
  have hblkOr := coreIoExec_of_megaBlock 3 3 0x46c c3IvUnredOrOps cert_ivUnredOr cE imE []
    hpcE hntE hnpE hldE (by simp [c3IvUnredOrOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkOr
  have hpcOr : rOr.1.pc = 0x474#32 := by rw [evalMegaBlock_pc, hpcE]; decide
  have hntOr : rOr.1.trapped = false := (evalMegaBlock_trapped ..).trans hntE
  have hnpOr : rOr.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpE
  have hspOr : getSReg rOr.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvUnredOrOps (by decide) cE imE).trans hspE'
  have h27Or : getSReg rOr.1 .x27 = bothFlag := by
    simp only [rOr, c3IvUnredOrOps, evC, ev0, exB, exI, eiSa, ebO, ebX,
        getSReg_with_pc, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, h27E', hsh31, eFlag,
        bothFlag]
  have hagELoc : ∀ off, off % 4 = 0 → 208 ≤ off → off ≤ 268 →
      imE.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 h1 h2 =>
    hagE _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia))
  let rSw := evalMegaBlock c3IvSwapDOps rOr.1 imE []
  have hblkSw := coreIoExec_of_megaBlock 3 4 0x474 c3IvSwapDOps cert_ivSwapD rOr.1 imE []
    hpcOr hntOr hnpOr hldE (by simp only [c3IvSwapDOps, mpC, mp0, mpL, mpS, exL, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw11,
                getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspOr,
                i64w (232 : Int64) 232#32, i64w (236 : Int64) 236#32, h232Loc,
                h236Loc, h232Stk, h236Stk, and_self])
  dsimp only at hblkSw
  let imSw := (imE.writeWord ((sp + 232#32).extractLsb' 2 10) pDAlt).writeWord
    ((sp + 236#32).extractLsb' 2 10) pD
  have himSw : rSw.2.1 = imSw := by
    simp only [rSw, c3IvSwapDOps, evC, ev0, exL, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hspOr, i64w (232 : Int64) 232#32, i64w (236 : Int64) 236#32,
        (hagELoc 232 (by decide) (by decide) (by decide)).trans hpdRd,
        (hagELoc 236 (by decide) (by decide) (by decide)).trans hpdaRd, imSw]
  have hldSw : MegaImemLoaded 3 imSw :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldE h232Stk) h236Stk
  have hpcSw : rSw.1.pc = 0x47c#32 := by rw [evalMegaBlock_pc, hpcOr]; decide
  have hntSw : rSw.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOr
  have hnpSw : rSw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOr
  have hspSw : getSReg rSw.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvSwapDOps (by decide) rOr.1 imE).trans hspOr
  have h27Sw : getSReg rSw.1 .x27 = bothFlag :=
    (c3_evalMegaBlock_preserves_reg .x27 c3IvSwapDOps (by decide) rOr.1 imE).trans h27Or
  have hagSwAll : imemAgreeOutside im0 imSw (sp.toNat / 4 + 43) (sp.toNat / 4 + 60) := by
    have h232N : (sp + 232#32).toNat = sp.toNat + 232 := by
      rw [BitVec.toNat_add, show (232#32).toNat = 232 from rfl, Nat.mod_eq_of_lt (by lia)]
    have h236N : (sp + 236#32).toNat = sp.toNat + 236 := by
      rw [BitVec.toNat_add, show (236#32).toNat = 236 from rfl, Nat.mod_eq_of_lt (by lia)]
    have ha1 : imemAgreeOutside imE (imE.writeWord ((sp + 232#32).extractLsb' 2 10) pDAlt)
        (sp.toNat / 4 + 58) (sp.toNat / 4 + 59) :=
      imemAgreeOutside_writeWord_addr (by rw [h232N]; lia) (by rw [h232N]; lia)
        (by rw [h232N]; lia)
    have ha2 : imemAgreeOutside (imE.writeWord ((sp + 232#32).extractLsb' 2 10) pDAlt) imSw
        (sp.toNat / 4 + 59) (sp.toNat / 4 + 60) :=
      imemAgreeOutside_writeWord_addr (by rw [h236N]; lia) (by rw [h236N]; lia)
        (by rw [h236N]; lia)
    exact imemAgreeOutside_trans (imemAgreeOutside_mono hagE (by lia) (by lia))
      (imemAgreeOutside_trans (imemAgreeOutside_mono ha1 (by lia) (by lia))
        (imemAgreeOutside_mono ha2 (by lia) (Nat.le_refl _)))
  obtain ⟨trPre, hpreEx, hcmPre⟩ : ∃ trPre,
      CoreIoExec 3 trPre (fun c im => c = c0 ∧ im = im0) (fun c im => c = rSw.1 ∧ im = imSw) ∧
      commProj trPre = [] := by
    refine ⟨_,
      ((((((hblkE1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcE1 ▸ h.1, h.2.1⟩)).trans
        (hblkE2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkOr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
        (hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSw ▸ h.2.1⟩))), ?_⟩
    dsimp only [rE1, rE2, rOr, rSw]
    simp only [commProj_append,
      c3_commProj_evalMegaBlock_free c3IvUnredE1Ops (by decide),
      c3_commProj_evalMegaBlock_free c3IvUnredE2Ops (by decide),
      show commProj [(0x46a#32, .pure)] = [] from rfl, hcmE,
      c3_commProj_evalMegaBlock_free c3IvUnredOrOps (by decide),
      c3_commProj_evalMegaBlock_free c3IvSwapDOps (by decide), List.nil_append]
  have hdNewSw : readWords imSw pDAlt (nDe + 1) = dsNew :=
    (readWords_eq_of_agreeOutside hagSwAll (by lia) (by lia) (Or.inl (by lia))).trans hdNewRd
  have heNewSw : readWords imSw (sp + 172#32) (nDe + 1) = esNew := by
    dsimp only [imSw]
    rw [readWords_writeWord_outside _ sp (sp + 172#32) 236 (nDe +
      1) _ hsp4' (by decide) (by lia) (by lia) (by lia) (Or.inr (by lia)),
      readWords_writeWord_outside _ sp (sp + 172#32) 232 (nDe + 1) _ hsp4' (by decide) (by lia)
        (by lia) (by lia) (Or.inr (by lia))]
    exact hrdE
  have hesNewMod : (words32Int esNew * (x0 : Int)) % (M : Int) = (2 ^ (30 * B) * g1) % (M : Int) :=
    by
    rw [hesNewInt, hqRd, hrRd]; exact heNewMod
  have hagSwLoc : ∀ off, off % 4 = 0 →
    off ∈ ([208, 216, 220, 224, 228, 240, 248, 260, 264, 268] : List Nat) →
      imSw.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := by
    intro off ho4 hmem
    have hhi : sp.toNat + off + 4 ≤ 0x1000 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        lia
    have hne : off ≠ 232 ∧ off ≠ 236 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hge : 208 ≤ off ∧ off ≤ 268 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        lia
    dsimp only [imSw]
    rw [rw_writeWord_ne _ sp 236 off _ hsp4' (by decide) ho4 (by lia) hhi hne.2.symm,
      rw_writeWord_ne _ sp 232 off _ hsp4' (by decide) ho4 (by lia) hhi hne.1.symm,
      hagELoc off ho4 hge.1 hge.2]
  have hfSw : readWords imSw pF (nFg + 1) = readWords im0 pF (nFg + 1) :=
    readWords_eq_of_agreeOutside hagSwAll (by lia) (by lia) (Or.inl (by lia))
  have hgSw : readWords imSw sp (nFg + 1) = readWords im0 sp (nFg + 1) :=
    readWords_eq_of_agreeOutside hagSwAll (by lia) hsp4' (Or.inl (by lia))
  -- 3. Branch on `bothFlag == 0` (`0x47c`)
  have hbrG := coreIoExec_branch_tgt 3 0x47c 0 .x27 .x0 86 4 0x4d2#32 0x480#32 cert_ivBrNoGrow
    (by decide) (by decide) (by decide) rSw.1 imSw hpcSw hntSw hnpSw hldSw
  by_cases hbf0 : bothFlag = 0#32
  · have hcT : branchCond 0 (getSReg rSw.1 .x27) (getSReg rSw.1 .x0) = true := by
      rw [h27Sw, hbf0, c3iv2_getSReg_x0]; rfl
    have hbrG' : CoreIoExec 3 [(0x47c#32, .pure)] (fun c im => c = rSw.1 ∧ im = imSw)
        (fun c im => c = { rSw.1 with pc := 0x4d2#32 } ∧ im = imSw ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrG
    obtain ⟨hdF0, heF0⟩ := (c3iv_or_zero_iff dFlag eFlag).mp hbf0
    have hdTop : dsNew[nDe]'(by lia) = (dsNew[nDe - 1]'(by lia)).sshiftRight 31 := by
      rw [List.getElem?_eq_getElem (by lia)] at h14 h15
      rw [Option.some.inj h14, Option.some.inj h15]
      exact (c3iv_xor_zero_iff ..).mp hdF0
    have heTop : esNew[nDe]'(by lia) = (esNew[nDe - 1]'(by lia)).sshiftRight 31 := by
      rw [List.getElem?_eq_getElem (by lia)] at h14E h15E
      rw [Option.some.inj h14E, Option.some.inj h15E]
      exact (c3iv_xor_zero_iff ..).mp heF0
    have hdTakeEq := words32Int_take_of_signExt dsNew hnDe1 hdsNewL hdTop
    have heTakeEq := words32Int_take_of_signExt esNew hnDe1 hesNewL heTop
    refine ⟨_, { rSw.1 with pc := 0x4d2#32 }, imSw, nDe, ?_, hpreEx.trans hbrG',
      rfl, hntSw, hnpSw, hldSw, by rw [getSReg_with_pc]; exact hspSw,
      imemAgreeOutside_mono hagSwAll (by lia) (by lia), ?_⟩
    · simp only [commProj_append, hcmPre, show commProj [(0x47c#32, .pure)] = [] from rfl,
        List.nil_append]
    · refine ⟨hB20, hnFg1, hnFg8, (by rw [hspC]; exact hfPair),
        (by rw [hspC]; exact hdPair.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
        hiter.2.2.2.2.2.2,
        (by rw [hspC]; exact (hagSwLoc 208 (by decide) (by decide)).trans hraRd),
        (by rw [hspC]; exact (hagSwLoc 216 (by decide) (by decide)).trans hdstRd),
        (by rw [hspC, hagSwLoc 220 (by decide) (by decide)]; exact hetaRd),
        (by rw [hspC]; exact (hagSwLoc 224 (by decide) (by decide)).trans hpfRd),
        (by rw [hspC]; exact (hagSwLoc 228 (by decide) (by decide)).trans hpfaRd),
        (by rw [hspC]; dsimp only [imSw]
            rw [rw_writeWord_ne _ sp 236 232 _ hsp4' (by decide) (by decide) (by lia) (by lia)
              (by decide),
              WordMem.readWord_writeWord_same]),
        (by rw [hspC]; exact WordMem.readWord_writeWord_same ..),
        (by rw [hspC]; exact (hagSwLoc 240 (by decide) (by decide)).trans hnfgRd),
        (by rw [hspC]; exact (hagSwLoc 248 (by decide) (by decide)).trans hBRd),
        (by rw [hspC]; exact (hagSwLoc 260 (by decide) (by decide)).trans hndeRd),
        (by rw [hspC]; exact (hagSwLoc 264 (by decide) (by decide)).trans hmodPtrRd),
        (by rw [hspC]; exact (hagSwLoc 268 (by decide) (by decide)).trans hmodeRd),
        ?_, fun h => by lia, fun _ => Or.inl ⟨hnDe1, hnDe6, ?_, ?_⟩⟩
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        rw [hspC, hfSw, hgSw, hfInt, hgInt, hiter.2.1, hiter.2.2.1]
        exact ⟨hiter.1, hiter.2.2.2.1, rfl, rfl, hiter.2.2.2.2.1, hiter.2.2.2.2.2.1⟩
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        rw [readWords_take_prefix imSw pDAlt (nDe + 1) nDe (by lia) (by lia), hdNewSw,
          hdTakeEq, hiter.2.1]; exact hdNewMod
      · dsimp only at hiter ⊢
        rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
        rw [hdi] at hiter
        rw [hspC, readWords_take_prefix imSw (sp + 172#32) (nDe + 1) nDe (by lia) (by lia),
          heNewSw,
          heTakeEq, hiter.2.2.1]; exact hesNewMod
  · have hcF : branchCond 0 (getSReg rSw.1 .x27) (getSReg rSw.1 .x0) = false := by
      rw [h27Sw, c3iv2_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hbf0
    have hbrG0 : CoreIoExec 3 [(0x47c#32, .pure)] (fun c im => c = rSw.1 ∧ im = imSw)
        (fun c im => c = { rSw.1 with pc := 0x480#32 } ∧ im = imSw ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrG
    have hbrG' : CoreIoExec 3 [(0x47c#32, .pure)] (fun c im => c = rSw.1 ∧ im = imSw)
        (fun c im => c = { rSw.1 with pc := 0x480#32 } ∧ im = imSw) :=
      hbrG0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    have hpdSw : imSw.readWord ((sp + 232#32).extractLsb' 2 10) = pDAlt := by
      dsimp only [imSw]
      rw [rw_writeWord_ne _ sp 236 232 _ hsp4' (by decide) (by decide) (by lia) (by lia) (by
        decide),
        WordMem.readWord_writeWord_same]
    have hpdaSw : imSw.readWord ((sp + 236#32).extractLsb' 2 10) = pD :=
      WordMem.readWord_writeWord_same ..
    obtain ⟨trG, cG, imG, nDe', hcmG, hexG, hpcG, hntG, hnpG, hldG, hspG, hagG, hinvG⟩ :=
      c3iv_de_unred_cont_grow_exec { rSw.1 with pc := 0x480#32 } im0 imSw sp0 sp dstPtr ra mode
        x0 B nFg nDe pF pFAlt pD pDAlt eta f1 g1 dsNew esNew hmode hB1 hB20 hnFg1 hnFg8 hnDe1
        hnDe6 hdsNewL hesNewL hdNewMod hesNewMod hspLo hsp4 hspHi hspDef hspN hsp4' hspLo' hspHi'
        hfPair hdPair hfInt hgInt hraRd hdstRd hetaRd hpfRd hpfaRd hnfgRd hBRd hndeRd hmodPtrRd
        hmodeRd hiter h260Loc h260Stk hagSwAll hdNewSw heNewSw hagSwLoc hpdSw hpdaSw hfSw hgSw
        (by rcases hpDN with ⟨_, h⟩ | ⟨_, h⟩ <;> lia)
        (by rcases hpDN with ⟨_, h⟩ | ⟨_, h⟩ <;> lia)
        (by rcases hpFN with ⟨h, _⟩ | ⟨h, _⟩ <;> lia)
        (by rcases hpFN with ⟨h, _⟩ | ⟨h, _⟩ <;> lia)
        heN rfl hntSw hnpSw hldSw (by rw [getSReg_with_pc]; exact hspSw)
    refine ⟨_, cG, imG, nDe', ?_, (hpreEx.trans hbrG').trans hexG,
      hpcG, hntG, hnpG, hldG, hspG, hagG, hinvG⟩
    simp only [commProj_append, hcmPre, show commProj [(0x47c#32, .pure)] = [] from rfl,
      hcmG, List.nil_append]


/-! ## 1. Modular `d, e` Continue Helper (`0x4b8..0x4d2`) -/

theorem c3iv_de_mod_cont_exec (c0 : CSt) (im0 : Imem) (sp0 dstPtr ra mode : W32)
    (x0 B nFg : Nat) (pF pFAlt pD pDAlt : W32) (eta f1 g1 q r : Int) (ds es dsNew : L32)
    (hmode : mode = 0#32 ∨ mode = 1#32)
    (hB1 : 1 ≤ B) (hB20 : B ≤ 20) (hnFg1 : 1 ≤ nFg) (hnFg8 : nFg ≤ 8)
    (hdsL : ds.length = 8) (hesL : es.length = 8) (_hdsNewL : dsNew.length = 8)
    (hqr : q.natAbs + r.natAbs ≤ 2 ^ 30)
    (hdNewMod : ((words32Nat dsNew : Int) * (x0 : Int)) % ((if mode =
      0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * f1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (heNewMod : ((q * (words32Nat ds : Int) + r * (words32Nat es : Int)) * (x0 : Int)) %
      ((if mode = 0#32 then n256 else p256 : Nat) : Int) =
      (2 ^ (30 * B) * g1) % ((if mode = 0#32 then n256 else p256 : Nat) : Int))
    (hspLo : megaImageBytes 3 + 0x160 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hmem : let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
      ((pF = sp + 36#32 ∧ pFAlt = sp + 72#32) ∨ (pF = sp + 72#32 ∧ pFAlt = sp + 36#32)) ∧
      ((pD = sp + 108#32 ∧ pDAlt = sp + 140#32) ∨ (pD = sp + 140#32 ∧ pDAlt = sp + 108#32)) ∧
      readWords im0 pD 8 = ds ∧ readWords im0 (sp + 172#32) 8 = es ∧
      readWords im0 pDAlt 8 = dsNew ∧
      words32Int (readWords im0 pF (nFg + 1)) = f1 ∧
      words32Int (readWords im0 sp (nFg + 1)) = g1 ∧
      im0.readWord ((sp + 208#32).extractLsb' 2 10) = ra ∧
      im0.readWord ((sp + 216#32).extractLsb' 2 10) = dstPtr ∧
      (im0.readWord ((sp + 220#32).extractLsb' 2 10)).toInt = eta ∧
      im0.readWord ((sp + 224#32).extractLsb' 2 10) = pF ∧
      im0.readWord ((sp + 228#32).extractLsb' 2 10) = pFAlt ∧
      im0.readWord ((sp + 232#32).extractLsb' 2 10) = pD ∧
      im0.readWord ((sp + 236#32).extractLsb' 2 10) = pDAlt ∧
      im0.readWord ((sp + 240#32).extractLsb' 2 10) = w32 nFg ∧
      im0.readWord ((sp + 248#32).extractLsb' 2 10) = w32 B ∧
      (im0.readWord ((sp + 252#32).extractLsb' 2 10)).toInt = q ∧
      (im0.readWord ((sp + 256#32).extractLsb' 2 10)).toInt = r ∧
      im0.readWord ((sp + 260#32).extractLsb' 2 10) = 0#32 ∧
      im0.readWord ((sp + 264#32).extractLsb' 2 10) =
        (if mode = 0#32 then 0x0a90#32 else 0x0a70#32) ∧
      im0.readWord ((sp + 268#32).extractLsb' 2 10) = mode)
    (hiter : let M : Nat := if mode = 0#32 then n256 else p256
      let (dB, fB, gB, _) := divstep2Iter (30 * B) 1 (M : Int) (x0 : Int)
      dB = -(2 * eta + 1) ∧ fB = f1 ∧ gB = g1 ∧ f1 % 2 = 1 ∧
      f1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧ g1.natAbs < 2 ^ (32 * (nFg + 1) - 1) ∧
      eta.natAbs ≤ 60 * B + 1)
    (hpc : c0.pc = 0x4b8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hsp : getSReg c0 .x2 = sp0 + (-288 : Int64).toBitVec.setWidth 32) :
    let sp := sp0 + (-288 : Int64).toBitVec.setWidth 32
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = 0x4d2#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 43) (sp.toNat / 4 + 60) ∧
      IvLoopInv sp0 dstPtr ra mode x0 im1 B nFg pF pFAlt pDAlt pD eta 0 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  obtain ⟨sp, hspDef⟩ : ∃ x, x = sp0 + (-288 : Int64).toBitVec.setWidth 32 := ⟨_, rfl⟩
  dsimp only
  rw [← hspDef] at hsp hmem ⊢
  have hspC : c3IvSp sp0 = sp := hspDef.symm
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
  rcases hmem with ⟨hfPair, hdPair, hdRd, heRd, hdNewRd, hfInt, hgInt, hraRd, hdstRd, hetaRd,
    hpfRd, hpfaRd, hpdRd, hpdaRd, hnfgRd, hBRd, hqRd, hrRd, hndeRd, hmodPtrRd, hmodeRd⟩
  have hpFN : (pF.toNat = sp.toNat + 36 ∧ pFAlt.toNat = sp.toNat + 72) ∨
      (pF.toNat = sp.toNat + 72 ∧ pFAlt.toNat = sp.toNat + 36) := by
    rcases hfPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (72#32).toNat = 72 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (36#32).toNat = 36 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hpDN : (pD.toNat = sp.toNat + 108 ∧ pDAlt.toNat = sp.toNat + 140) ∨
      (pD.toNat = sp.toNat + 140 ∧ pDAlt.toNat = sp.toNat + 108) := by
    rcases hdPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
    · right; constructor
      · rw [BitVec.toNat_add, show (140#32).toNat = 140 from rfl, Nat.mod_eq_of_lt (by lia)]
      · rw [BitVec.toNat_add, show (108#32).toNat = 108 from rfl, Nat.mod_eq_of_lt (by lia)]
  have heN : (sp + 172#32).toNat = sp.toNat + 172 := by
    rw [BitVec.toNat_add, show (172#32).toNat = 172 from rfl, Nat.mod_eq_of_lt (by lia)]
  have h252Loc : isLocalWordAddr (sp + 252#32) :=
    c3iv_addr_local sp 252 hspLo' hsp4' (by decide) (by lia)
  have h256Loc : isLocalWordAddr (sp + 256#32) :=
    c3iv_addr_local sp 256 hspLo' hsp4' (by decide) (by lia)
  have h232Loc : isLocalWordAddr (sp + 232#32) :=
    c3iv_addr_local sp 232 hspLo' hsp4' (by decide) (by lia)
  have h236Loc : isLocalWordAddr (sp + 236#32) :=
    c3iv_addr_local sp 236 hspLo' hsp4' (by decide) (by lia)
  have h268Loc : isLocalWordAddr (sp + 268#32) :=
    c3iv_addr_local sp 268 hspLo' hsp4' (by decide) (by lia)
  have h232Stk : isMegaStackWordAddr 3 (sp + 232#32) :=
    c3iv_addr_stack sp 232 hspLo' hsp4' (by decide) (by lia)
  have h236Stk : isMegaStackWordAddr 3 (sp + 236#32) :=
    c3iv_addr_stack sp 236 hspLo' hsp4' (by decide) (by lia)
  let qW := im0.readWord ((sp + 252#32).extractLsb' 2 10)
  let rW := im0.readWord ((sp + 256#32).extractLsb' 2 10)
  let rEP := evalMegaBlock c3IvrModEPrepOps c0 im0 []
  have hblkEP := coreIoExec_of_megaBlock 3 6 0x4b8 c3IvrModEPrepOps cert_ivrModEPrep c0 im0 []
    hpc hnt hnp hld (by simp only [c3IvrModEPrepOps, mpC, mp0, mpI, mpL, exI, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw8,
                getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
                getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
                reduceCtorEq, ↓reduceIte, hsp, i64w (252 : Int64) 252#32,
                i64w (256 : Int64) 256#32, i64w (232 : Int64) 232#32,
                i64w (268 : Int64) 268#32, h252Loc, h256Loc, h232Loc, h268Loc,
                and_self])
  dsimp only at hblkEP
  have hpcEP : rEP.1.pc = 0x4c8#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntEP : rEP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpEP : rEP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregEP : getSReg rEP.1 .x2 = sp ∧ getSReg rEP.1 .x7 = mode ∧ getSReg rEP.1 .x8 = qW ∧
      getSReg rEP.1 .x9 = rW ∧ getSReg rEP.1 .x10 = sp + 172#32 ∧ getSReg rEP.1 .x11 = pD ∧
      getSReg rEP.1 .x12 = sp + 172#32 := by
    simp only [rEP, c3IvrModEPrepOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, hsp, i64w (252 : Int64) 252#32,
        i64w (256 : Int64) 256#32, i64w (172 : Int64) 172#32, i64w (232 : Int64) 232#32,
        i64w (268 : Int64) 268#32, hpdRd, hmodeRd, qW, rW, and_self]
  have hjE := coreIoExec_jal_tgt 3 0x4c8 .x1 692 2 0x77c#32 0x4ca#32 cert_ivrJModE
    (by decide) (by decide) (by decide) rEP.1 im0 hpcEP hntEP hnpEP hld
  let cJE := { setSReg rEP.1 .x1 0x4ca#32 with pc := 0x77c#32 }
  obtain ⟨trE, cE, imE, esNew, hcmE, hexE, hpcE, hntE, hnpE, hldE, hagE, _, hrdE, hmodE,
    hspE, _, _, _, _⟩ :=
    c3_iv_update_de_exec cJE im0 (sp + 172#32) pD (sp + 172#32) qW rW mode 0x4ca#32 ds es
      hdsL hesL (by rw [hqRd, hrRd]; exact hqr) rfl
      (by simp only [cJE, setSReg_trapped, hntEP])
      (by simp only [cJE, setSReg_pendingWb, hnpEP]) hld
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.2.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.2.2.2.2.2])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.2.2.1])
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregEP.2.1])
      (Nat.le_trans hspLo' (by lia)) (by lia) (by lia)
      (Nat.le_trans hspLo' (by lia)) (by lia) (by lia) hdRd
      (Nat.le_trans hspLo' (by lia)) (by lia) (by lia) heRd (Or.inr (by lia)) (Or.inl rfl)
  have hspE' : getSReg cE .x2 = sp := by
    rw [hspE]; simp only [cJE, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hregEP.1]
  have hagELoc : ∀ off, off % 4 = 0 → 208 ≤ off → off ≤ 268 →
      imE.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := fun off ho4 h1 h2 =>
    hagE _ (Or.inr (by rw [sp_slot_idx sp off hsp4' ho4 (by lia)]; lia))
  let rSw := evalMegaBlock c3IvrModSwapDOps cE imE []
  have hblkSw := coreIoExec_of_megaBlock 3 4 0x4ca c3IvrModSwapDOps cert_ivrModSwapD cE imE []
    hpcE hntE hnpE hldE (by simp only [c3IvrModSwapDOps, mpC, mp0, mpL, mpS, exL, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw11,
                getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspE',
                i64w (232 : Int64) 232#32, i64w (236 : Int64) 236#32, h232Loc,
                h236Loc, h232Stk, h236Stk, and_self])
  dsimp only at hblkSw
  let imSw := (imE.writeWord ((sp + 232#32).extractLsb' 2 10) pDAlt).writeWord
    ((sp + 236#32).extractLsb' 2 10) pD
  have himSw : rSw.2.1 = imSw := by
    simp only [rSw, c3IvrModSwapDOps, evC, ev0, exL, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hspE', i64w (232 : Int64) 232#32, i64w (236 : Int64) 236#32,
        (hagELoc 232 (by decide) (by decide) (by decide)).trans hpdRd,
        (hagELoc 236 (by decide) (by decide) (by decide)).trans hpdaRd, imSw]
  have hldSw : MegaImemLoaded 3 imSw :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldE h232Stk) h236Stk
  have hpcSw : rSw.1.pc = 0x4d2#32 := by rw [evalMegaBlock_pc, hpcE]; decide
  have hntSw : rSw.1.trapped = false := (evalMegaBlock_trapped ..).trans hntE
  have hnpSw : rSw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpE
  have hspSw : getSReg rSw.1 .x2 = sp :=
    (c3_evalMegaBlock_preserves_reg .x2 c3IvrModSwapDOps (by decide) cE imE).trans hspE'
  have hagAll : imemAgreeOutside im0 imSw (sp.toNat / 4 + 43) (sp.toNat / 4 + 60) := by
    have h232N : (sp + 232#32).toNat = sp.toNat + 232 := by
      rw [BitVec.toNat_add, show (232#32).toNat = 232 from rfl, Nat.mod_eq_of_lt (by lia)]
    have h236N : (sp + 236#32).toNat = sp.toNat + 236 := by
      rw [BitVec.toNat_add, show (236#32).toNat = 236 from rfl, Nat.mod_eq_of_lt (by lia)]
    have ha1 := imemAgreeOutside_writeWord_addr (im := imE) (a := sp + 232#32) (v := pDAlt)
      (lo := sp.toNat / 4 + 58) (hi := sp.toNat / 4 + 59) (by lia) (by lia) (by lia)
    have ha2 := imemAgreeOutside_writeWord_addr (im :=
      imE.writeWord ((sp + 232#32).extractLsb' 2 10) pDAlt)
      (a := sp + 236#32) (v := pD)
      (lo := sp.toNat / 4 + 59) (hi := sp.toNat / 4 + 60) (by lia) (by lia) (by lia)
    exact imemAgreeOutside_trans (imemAgreeOutside_mono hagE (by lia) (by lia))
      (imemAgreeOutside_trans (imemAgreeOutside_mono ha1 (by lia) (by lia))
        (imemAgreeOutside_mono ha2 (by lia) (Nat.le_refl _)))
  have hagSwLoc : ∀ off, off % 4 = 0 →
    off ∈ ([208, 216, 220, 224, 228, 240, 248, 260, 264, 268] : List Nat) →
      imSw.readWord ((sp + w32 off).extractLsb' 2 10) =
        im0.readWord ((sp + w32 off).extractLsb' 2 10) := by
    intro off ho4 hmem
    have hhi : sp.toNat + off + 4 ≤ 0x1000 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        lia
    have hne : off ≠ 232 ∧ off ≠ 236 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hge : 208 ≤ off ∧ off ≤ 268 := by
      simp at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        lia
    dsimp only [imSw]
    rw [rw_writeWord_ne _ sp 236 off _ hsp4' (by decide) ho4 (by lia) hhi hne.2.symm,
      rw_writeWord_ne _ sp 232 off _ hsp4' (by decide) ho4 (by lia) hhi hne.1.symm,
      hagELoc off ho4 hge.1 hge.2]
  refine ⟨_, rSw.1, imSw, ?_,
    (((hblkEP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSw ▸ h.2.1, h.2.2⟩)),
    hpcSw, hntSw, hnpSw, hldSw, hspSw, hagAll, ?_⟩
  · simp only [commProj_append, c3_commProj_evalMegaBlock_free c3IvrModEPrepOps (by decide),
      show commProj [(0x4c8#32, .pure)] = [] from rfl, hcmE,
      c3_commProj_evalMegaBlock_free c3IvrModSwapDOps (by decide), List.nil_append]
  · let M : Nat := if mode = 0#32 then n256 else p256
    refine ⟨hB20, hnFg1, hnFg8,
      (by rw [hspC]; exact hfPair),
      (by rw [hspC]; exact hdPair.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)),
      hiter.2.2.2.2.2.2,
      (by rw [hspC]; exact (hagSwLoc 208 (by decide) (by decide)).trans hraRd),
      (by rw [hspC]; exact (hagSwLoc 216 (by decide) (by decide)).trans hdstRd),
      (by rw [hspC, hagSwLoc 220 (by decide) (by decide)]; exact hetaRd),
      (by rw [hspC]; exact (hagSwLoc 224 (by decide) (by decide)).trans hpfRd),
      (by rw [hspC]; exact (hagSwLoc 228 (by decide) (by decide)).trans hpfaRd),
      (by rw [hspC]; dsimp only [imSw]
          rw [rw_writeWord_ne _ sp 236 232 _ hsp4' (by decide) (by decide) (by lia) (by lia) (by
            decide),
            WordMem.readWord_writeWord_same]),
      (by rw [hspC]; exact WordMem.readWord_writeWord_same ..),
      (by rw [hspC]; exact (hagSwLoc 240 (by decide) (by decide)).trans hnfgRd),
      (by rw [hspC]; exact (hagSwLoc 248 (by decide) (by decide)).trans hBRd),
      (by rw [hspC]; exact (hagSwLoc 260 (by decide) (by decide)).trans hndeRd),
      (by rw [hspC]; exact (hagSwLoc 264 (by decide) (by decide)).trans hmodPtrRd),
      (by rw [hspC]; exact (hagSwLoc 268 (by decide) (by decide)).trans hmodeRd),
      ?_, fun h => by lia, fun _ => Or.inr ⟨rfl, ?_, ?_⟩⟩
    · dsimp only at hiter ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      rw [hspC, readWords_eq_of_agreeOutside hagAll (by lia) (by lia) (Or.inl (by lia)),
        readWords_eq_of_agreeOutside hagAll (by lia) hsp4' (Or.inl (by lia)),
        hfInt, hgInt, hiter.2.1, hiter.2.2.1]
      exact ⟨hiter.1, hiter.2.2.2.1, rfl, rfl, hiter.2.2.2.2.1, hiter.2.2.2.2.2.1⟩
    · dsimp only at hiter ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      rw [readWords_eq_of_agreeOutside hagAll (by lia) (by lia) (Or.inl (by lia)),
        hdNewRd, hiter.2.1]; exact hdNewMod
    · dsimp only at hiter hmodE ⊢
      rcases hdi : divstep2Iter (30 * B) 1 (M : Int) (x0 : Int) with ⟨dB, fB, gB, mB⟩
      rw [hdi] at hiter
      have hrE : readWords imSw (sp + 172#32) 8 = esNew := by
        dsimp only [imSw]
        rw [readWords_writeWord_outside _ sp (sp +
          172#32) 236 8 _ hsp4' (by decide) (by lia) (by lia) (by lia) (Or.inr (by lia)),
          readWords_writeWord_outside _ sp (sp + 172#32) 232 8 _ hsp4' (by decide) (by lia)
            (by lia) (by lia) (Or.inr (by lia))]
        exact hrdE
      have hMcast : (if mode = 0#32 then (n256 : Int) else (p256 : Int)) = (M : Int) := by
        rcases hmode with rfl | rfl <;> rfl
      rw [hMcast, hqRd, hrRd] at hmodE
      rw [hspC, hrE, Int.mul_emod, hmodE, ← Int.mul_emod, hiter.2.2.1]
      exact heNewMod

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
