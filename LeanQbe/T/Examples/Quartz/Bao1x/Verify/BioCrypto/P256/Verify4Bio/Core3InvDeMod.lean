/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvFold

/-!
# Core 3 SafeGCD Modular Update & Shift (`P256.Verify4Bio.Core3InvDeMod`)

Exact `CoreIoExec 3` verification of:
1. `c3_iv_update_de_exec` (`0x77c..0x7e2`): computes `out ≡ s0*d + s1*e (mod M)` in 8 words
   (`M = n256` if `t2 = 0`, `M = p256` if `t2 ≠ 0`), supporting disjoint or in-place (`pOut = pE`).
2. `c3_shift_left_30_mod_exec` (`0x91c..0x96c`): computes `out ≡ 2^30 *
  a (mod M)` in-place in 8 words.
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
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebO {a b} : evalMegaBinOp .or a b = (a ||| b) := rfl
private theorem ebU {a b} : evalMegaBinOp .sltu a b = (if a.ult b then 1#32 else 0#32) := rfl
private theorem ebM {a b} : evalMegaBinOp .mul a b = a * b := rfl
private theorem ebHs {a b} : evalMegaBinOp .mulhsu a b = rvMulhsu a b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiSl {pc a v} : evalMegaImmOp pc .slli a v = a <<< v.toBitVec.toNat := rfl
private theorem eiSr {pc a v} :
    evalMegaImmOp pc .srli a v = a.ushiftRight v.toBitVec.toNat := rfl
private theorem eiSa {pc a v} :
    evalMegaImmOp pc .srai a v = a.sshiftRight v.toBitVec.toNat := rfl
private theorem eiU {pc a v} :
    evalMegaImmOp pc .auipc a v = pc + ((v.toBitVec.setWidth 32) <<< 12) := rfl


private theorem c3dm_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3dm_addi_neg_step (pc : Nat) (rd : Reg) (imm : Int64) (sz : Nat)
    (hdec : decodeMegaBlock 3 pc 1 = some [(pc, .imm .addi rd rd imm, sz)])
    (hw : isWritableSReg rd = true) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = w32 pc + w32 sz ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 rd = getSReg c0 rd + imm.toBitVec.setWidth 32 ∧
      ∀ r, r ≠ rd → getSReg c1 r = getSReg c0 r := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi rd rd imm, sz)]
  let r := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 3 1 pc ops hdec c0 im0 [] hpc hnt hnp hld (by trivial)
  refine ⟨r.2.2.2, r.1, rfl, hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by change c0.pc + w32 sz = w32 pc + w32 sz; rw [hpc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    by change getSReg { setSReg c0 rd (getSReg c0 rd + imm.toBitVec.setWidth 32)
         with pc := c0.pc + w32 sz } rd = _
       rw [getSReg_with_pc, getSReg_setSReg_same _ hw],
    fun reg hne => by
      change getSReg { setSReg c0 rd _ with pc := _ } reg = getSReg c0 reg
      rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]⟩

private theorem c3dm_dec1_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

private theorem c3dm_add4_w32 (p : W32) (m : Nat) :
    p + 4#32 + w32 (4 * (m + 1)) = p + w32 (4 * (m + 2)) := by
  rw [BitVec.add_assoc]
  exact congrArg (p + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, show (4#32).toNat = 4 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia))

private theorem c3dm_dec4_nat (k : Nat) :
    w32 (4 * (k + 1)) + (-4 : Int64).toBitVec.setWidth 32 = w32 (4 * k) := by
  have h4 : (w32 (4 * (k + 1)) : W32) = w32 (4 * k) + 4#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [h4, BitVec.add_assoc,
    show (4#32 : W32) + (-4 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    BitVec.add_zero]

private theorem c3dm_addr_local (p : W32) (off : Nat) (_hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isLocalWordAddr (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact ⟨by lia, by lia⟩

private theorem c3dm_addr_stack (p : W32) (off : Nat) (hlo : megaImageBytes 3 ≤ p.toNat)
    (h4 : p.toNat % 4 = 0) (hhi : p.toNat + 4 * off + 4 ≤ 0x1000) :
    isMegaStackWordAddr 3 (p + w32 (4 * off)) := by
  have hn : (p + w32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact ⟨by lia, by lia, by lia⟩

/-! ## 1. `iv_update_de` (`0x77c..0x7e2`) -/

private noncomputable def c3DeMInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x77c, .imm .addi .x5 .x0 0, 2), (0x77e, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c3DeMLoopOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x780, .lw .x13 .x11 0, 2), (0x782, .lw .x14 .x12 0, 2),
   (0x784, .bin .mul .x15 .x8 .x13, 4), (0x788, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x78c, .bin .mul .x13 .x9 .x14, 4), (0x790, .bin .mulhsu .x4 .x9 .x14, 4)]
private noncomputable def c3DeMLoopOps2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x794, .bin .add .x15 .x15 .x13, 2), (0x796, .bin .add .x3 .x3 .x4, 2),
   (0x798, .bin .sltu .x13 .x15 .x13, 4), (0x79c, .bin .add .x15 .x15 .x5, 2),
   (0x79e, .sw .x15 .x10 0, 2)]
private noncomputable def c3DeMLoopOps3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x7a0, .bin .sltu .x14 .x15 .x5, 4), (0x7a4, .imm .srai .x5 .x5 31, 4),
   (0x7a8, .bin .add .x5 .x5 .x3, 2), (0x7aa, .bin .add .x5 .x5 .x13, 2),
   (0x7ac, .bin .add .x5 .x5 .x14, 2)]
private noncomputable def c3DeMLoopOps4 : List (Nat × MegaMiniOp × Nat) :=
  [(0x7ae, .imm .addi .x11 .x11 4, 2), (0x7b0, .imm .addi .x12 .x12 4, 2),
   (0x7b2, .imm .addi .x10 .x10 4, 2)]

private noncomputable def c3DeMLdNOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7c4, .imm .auipc .x12 .x0 0, 4), (0x7c8, .imm .addi .x12 .x12 716, 4)]
private noncomputable def c3DeMLdPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7d6, .imm .auipc .x12 .x0 0, 4), (0x7da, .imm .addi .x12 .x12 666, 4)]

private theorem cert_deMInit : decodeMegaBlock 3 0x77c 2 = some c3DeMInitOps := by decide
private theorem cert_deMLoop1 : decodeMegaBlock 3 0x780 6 = some c3DeMLoopOps1 := by decide
private theorem cert_deMLoop2 : decodeMegaBlock 3 0x794 5 = some c3DeMLoopOps2 := by decide
private theorem cert_deMLoop3 : decodeMegaBlock 3 0x7a0 5 = some c3DeMLoopOps3 := by decide
private theorem cert_deMLoop4 : decodeMegaBlock 3 0x7ae 3 = some c3DeMLoopOps4 := by decide
private theorem cert_deMDec :
    decodeMegaBlock 3 0x7b4 1 = some [(0x7b4, .imm .addi .x6 .x6 (-1), 2)] := by decide
private theorem cert_deMBrLoop : checkBranchAt 3 0x7b6 1 .x6 .x0 (-54) 4 = true := by decide
private theorem cert_deMSub32 :
    decodeMegaBlock 3 0x7ba 1 = some [(0x7ba, .imm .addi .x10 .x10 (-32), 2)] := by decide
private theorem cert_deMBrMode : checkBranchAt 3 0x7bc 1 .x7 .x0 22 4 = true := by decide
private theorem cert_deMJFoldN : checkJalAt 3 0x7c0 .x26 36 4 = true := by decide
private theorem cert_deMLdN : decodeMegaBlock 3 0x7c4 2 = some c3DeMLdNOps := by decide
private theorem cert_deMJAdjN : checkJalAt 3 0x7cc .x26 260 4 = true := by decide
private theorem cert_deMRetN : checkJalrAt 3 0x7d0 .x1 = true := by decide
private theorem cert_deMJFoldP : checkJalAt 3 0x7d2 .x26 170 4 = true := by decide
private theorem cert_deMLdP : decodeMegaBlock 3 0x7d6 2 = some c3DeMLdPOps := by decide
private theorem cert_deMJAdjP : checkJalAt 3 0x7de .x26 242 4 = true := by decide
private theorem cert_deMRetP : checkJalrAt 3 0x7e2 .x1 = true := by decide

private theorem lincomb_step_alg {o oTl d0 dTl e0 eTl s0 s1 tIn tMid tOut B P : Int}
    (h1 : o + tMid * B = s0 * d0 + s1 * e0 + tIn)
    (h2 : oTl + tOut * P = s0 * dTl + s1 * eTl + tMid) :
    o + B * oTl + tOut * (B * P) =
      s0 * (d0 + B * dTl) + s1 * (e0 + B * eTl) + tIn := by
  grobner

private theorem c3_de_mod_loop_exec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pOut pD pE s0 s1 tIn : W32) (ds es : L32),
      ds.length = n → es.length = n →
      s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30 → tIn.toInt.natAbs ≤ 2 ^ 30 →
      c0.pc = 0x780#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pOut → getSReg c0 .x11 = pD → getSReg c0 .x12 = pE →
      getSReg c0 .x8 = s0 → getSReg c0 .x9 = s1 → getSReg c0 .x5 = tIn →
      getSReg c0 .x6 = w32 n →
      megaImageBytes 3 ≤ pOut.toNat → pOut.toNat % 4 = 0 → pOut.toNat + 4 * n ≤ 0x1000 →
      megaImageBytes 3 ≤ pD.toNat → pD.toNat % 4 = 0 → pD.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pD n = ds →
      megaImageBytes 3 ≤ pE.toNat → pE.toNat % 4 = 0 → pE.toNat + 4 * n ≤ 0x1000 →
      readWords im0 pE n = es →
      (pOut.toNat + 4 * n ≤ pD.toNat ∨ pD.toNat + 4 * n ≤ pOut.toNat) →
      (pOut = pE ∨ pOut.toNat + 4 * n ≤ pE.toNat ∨ pE.toNat + 4 * n ≤ pOut.toNat) →
      ∃ tr c1 im1 os tOut,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x7ba#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + n) ∧
        os.length = n ∧ readWords im1 pOut n = os ∧
        getSReg c1 .x10 = pOut + w32 (4 * n) ∧ getSReg c1 .x5 = tOut ∧
        tOut.toInt.natAbs ≤ 2 ^ 30 ∧
        (words32Nat os : Int) + tOut.toInt * 2 ^ (32 * n) =
          s0.toInt * (words32Nat ds : Int) + s1.toInt * (words32Nat es : Int) + tIn.toInt ∧
        getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
        getSReg c1 .x7 = getSReg c0 .x7 ∧ getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧
        getSReg c1 .x27 = getSReg c0 .x27 := by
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
  induction n with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pOut pD pE s0 s1 tIn ds es hdsL hesL hs ht hpc hnt hnp hld
      h10 h11 h12 h8 h9 h5 h6 hoLo ho4 hoHi hdLo hd4 hdHi hdRd heLo he4 heHi heRd hdisjD hdisjE
    rcases ds with _ | ⟨d0, dsTl⟩; · simp at hdsL
    rcases es with _ | ⟨e0, esTl⟩; · simp at hesL
    have hdsTlL : dsTl.length = m := by simpa using hdsL
    have hesTlL : esTl.length = m := by simpa using hesL
    have hd0Rd : im0.readWord (pD.extractLsb' 2 10) = d0 := by
      have h := congrArg List.head? hdRd; rw [readWords_cons im0 pD m (by lia)] at h;
        simpa using h
    have he0Rd : im0.readWord (pE.extractLsb' 2 10) = e0 := by
      have h := congrArg List.head? heRd; rw [readWords_cons im0 pE m (by lia)] at h;
        simpa using h
    have hdTlRd : readWords im0 (pD + 4#32) m = dsTl := by
      have h := congrArg List.tail hdRd; rw [readWords_cons im0 pD m (by lia)] at h; simpa using h
    have heTlRd : readWords im0 (pE + 4#32) m = esTl := by
      have h := congrArg List.tail heRd; rw [readWords_cons im0 pE m (by lia)] at h; simpa using h
    have hdLoc : isLocalWordAddr pD := by
      have h := c3dm_addr_local pD 0 hdLo hd4 (by lia); simpa using h
    have heLoc : isLocalWordAddr pE := by
      have h := c3dm_addr_local pE 0 heLo he4 (by lia); simpa using h
    have hoStk : isMegaStackWordAddr 3 pOut := by
      have h := c3dm_addr_stack pOut 0 hoLo ho4 (by lia); simpa using h
    let outW := s0 * d0 + s1 * e0 + tIn
    let c1w : W32 := if (s0 * d0 + s1 * e0).ult (s1 * e0) then 1#32 else 0#32
    let c2w : W32 := if outW.ult tIn then 1#32 else 0#32
    let tMid := tIn.sshiftRight 31 + (rvMulhsu s0 d0 + rvMulhsu s1 e0) + c1w + c2w
    let im1 := im0.writeWord (pOut.extractLsb' 2 10) outW
    have hsh31 : (31 : Int64).toBitVec.toNat = 31 := rfl
    let rB1 := evalMegaBlock c3DeMLoopOps1 c0 im0 []
    have hblkB1 := coreIoExec_of_megaBlock 3 6 0x780 c3DeMLoopOps1 cert_deMLoop1 c0 im0 []
      hpc hnt hnp hld (by simp only [c3DeMLoopOps1, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, h11, h12, i64w (0 : Int64) 0#32, BitVec.add_zero,
                hdLoc, heLoc, and_self])
    dsimp only at hblkB1
    obtain ⟨cB1, hcB1⟩ : ∃ c, rB1.1 = c := ⟨_, rfl⟩
    have hpcB1 : cB1.pc = 0x794#32 := hcB1 ▸ by rw [evalMegaBlock_pc, hpc]; decide
    have hntB1 : cB1.trapped = false := hcB1 ▸ (evalMegaBlock_trapped ..).trans hnt
    have hnpB1 : cB1.pendingWb = none := hcB1 ▸ (evalMegaBlock_pendingWb ..).trans hnp
    have hregB1 : getSReg cB1 .x1 = getSReg c0 .x1 ∧ getSReg cB1 .x2 = getSReg c0 .x2 ∧
        getSReg cB1 .x3 = rvMulhsu s0 d0 ∧ getSReg cB1 .x4 = rvMulhsu s1 e0 ∧
        getSReg cB1 .x5 = tIn ∧ getSReg cB1 .x6 = w32 (m + 1) ∧ getSReg cB1 .x7 = getSReg c0 .x7 ∧
        getSReg cB1 .x8 = s0 ∧ getSReg cB1 .x9 = s1 ∧ getSReg cB1 .x10 = pOut ∧
        getSReg cB1 .x11 = pD ∧ getSReg cB1 .x12 = pE ∧
        getSReg cB1 .x13 = s1 * e0 ∧ getSReg cB1 .x15 = s0 * d0 := by
      rw [← hcB1]
      simp only [rB1, c3DeMLoopOps1, evC, ev0, exB, exL, ebM, ebHs,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h5, h6, h8, h9, h10, h11,
          h12, i64w (0 : Int64) 0#32, BitVec.add_zero, hd0Rd, he0Rd, and_self]
    let rB2 := evalMegaBlock c3DeMLoopOps2 cB1 im0 []
    have hblkB2 := coreIoExec_of_megaBlock 3 5 0x794 c3DeMLoopOps2 cert_deMLoop2 cB1 im0 []
      hpcB1 hntB1 hnpB1 hld (by simp only [c3DeMLoopOps2, mpC, mp0, mpB, mpS, exB, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw3,
                getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
                reduceCtorEq, ↓reduceIte, hregB1.2.2.2.2.2.2.2.2.2.1,
                i64w (0 : Int64) 0#32, BitVec.add_zero, hoStk, and_self])
    dsimp only at hblkB2
    obtain ⟨cB2, hcB2⟩ : ∃ c, rB2.1 = c := ⟨_, rfl⟩
    have him1 : rB2.2.1 = im1 := by
      simp only [rB2, c3DeMLoopOps2, evC, ev0, exB, exS, ebA, ebU,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregB1.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.2.2.2.2, i64w (0 : Int64) 0#32, BitVec.add_zero, outW,
          im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hoStk
    have hpcB2 : cB2.pc = 0x7a0#32 := hcB2 ▸ by rw [evalMegaBlock_pc, hpcB1]; decide
    have hntB2 : cB2.trapped = false := hcB2 ▸ (evalMegaBlock_trapped ..).trans hntB1
    have hnpB2 : cB2.pendingWb = none := hcB2 ▸ (evalMegaBlock_pendingWb ..).trans hnpB1
    have hregB2 : getSReg cB2 .x1 = getSReg c0 .x1 ∧ getSReg cB2 .x2 = getSReg c0 .x2 ∧
        getSReg cB2 .x3 = rvMulhsu s0 d0 + rvMulhsu s1 e0 ∧ getSReg cB2 .x5 = tIn ∧
        getSReg cB2 .x6 = w32 (m + 1) ∧ getSReg cB2 .x7 = getSReg c0 .x7 ∧ getSReg cB2 .x8 = s0 ∧
        getSReg cB2 .x9 = s1 ∧ getSReg cB2 .x10 = pOut ∧ getSReg cB2 .x11 = pD ∧
        getSReg cB2 .x12 = pE ∧ getSReg cB2 .x13 = c1w ∧ getSReg cB2 .x15 = outW := by
      rw [← hcB2]
      simp only [rB2, c3DeMLoopOps2, evC, ev0, exB, exS, ebA, ebU,
          getSReg_with_pc, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hregB1.1, hregB1.2.1,
          hregB1.2.2.1, hregB1.2.2.2.1, hregB1.2.2.2.2.1, hregB1.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.2.2.1, hregB1.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hregB1.2.2.2.2.2.2.2.2.2.2.2.2.2, c1w, outW, and_self]
    let rB3 := evalMegaBlock c3DeMLoopOps3 cB2 im1 []
    have hblkB3 := coreIoExec_of_megaBlock 3 5 0x7a0 c3DeMLoopOps3 cert_deMLoop3 cB2 im1 []
      hpcB2 hntB2 hnpB2 hld1 (by simp [c3DeMLoopOps3, mpC, mp0, mpB, mpI])
    dsimp only at hblkB3
    obtain ⟨cB3, hcB3⟩ : ∃ c, rB3.1 = c := ⟨_, rfl⟩
    have hpcB3 : cB3.pc = 0x7ae#32 := hcB3 ▸ by rw [evalMegaBlock_pc, hpcB2]; decide
    have hntB3 : cB3.trapped = false := hcB3 ▸ (evalMegaBlock_trapped ..).trans hntB2
    have hnpB3 : cB3.pendingWb = none := hcB3 ▸ (evalMegaBlock_pendingWb ..).trans hnpB2
    have hregB3 : getSReg cB3 .x1 = getSReg c0 .x1 ∧ getSReg cB3 .x2 = getSReg c0 .x2 ∧
        getSReg cB3 .x5 = tMid ∧ getSReg cB3 .x6 = w32 (m + 1) ∧ getSReg cB3 .x7 = getSReg c0 .x7 ∧
        getSReg cB3 .x8 = s0 ∧ getSReg cB3 .x9 = s1 ∧ getSReg cB3 .x10 = pOut ∧
        getSReg cB3 .x11 = pD ∧ getSReg cB3 .x12 = pE := by
      rw [← hcB3]
      simp only [rB3, c3DeMLoopOps3, evC, ev0, exB, exI, ebA, ebU,
          eiSa, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hregB2.1, hregB2.2.1,
          hregB2.2.2.1, hregB2.2.2.2.1, hregB2.2.2.2.2.1, hregB2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.2.2.1,
          hregB2.2.2.2.2.2.2.2.2.2.2.2.1, hregB2.2.2.2.2.2.2.2.2.2.2.2.2, hsh31, c2w,
          tMid, and_self]
    let rB := evalMegaBlock c3DeMLoopOps4 cB3 im1 []
    have hblkB4 := coreIoExec_of_megaBlock 3 3 0x7ae c3DeMLoopOps4 cert_deMLoop4 cB3 im1 []
      hpcB3 hntB3 hnpB3 hld1 (by simp [c3DeMLoopOps4, mpC, mp0, mpI])
    dsimp only at hblkB4
    have hblkB : CoreIoExec 3 (((rB1.2.2.2 ++ rB2.2.2.2) ++ rB3.2.2.2) ++ rB.2.2.2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      (((hblkB1.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB1 ▸ h.1, h.2.1⟩)).trans
        (hblkB2.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB2 ▸ h.1, him1 ▸ h.2.1⟩))).trans
        (hblkB3.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcB3 ▸ h.1, h.2.1⟩))).trans
        (hblkB4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
    have hcmB : commProj (((rB1.2.2.2 ++ rB2.2.2.2) ++ rB3.2.2.2) ++ rB.2.2.2) = [] := by
      dsimp only [rB1, rB2, rB3, rB]
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3DeMLoopOps1 (by decide),
        c3_commProj_evalMegaBlock_free c3DeMLoopOps2 (by decide),
        c3_commProj_evalMegaBlock_free c3DeMLoopOps3 (by decide),
        c3_commProj_evalMegaBlock_free c3DeMLoopOps4 (by decide), List.nil_append]
    have hag1 : imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x7b4#32 := by rw [evalMegaBlock_pc, hpcB3]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB3
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB3
    have hregB : getSReg rB.1 .x1 = getSReg c0 .x1 ∧ getSReg rB.1 .x2 = getSReg c0 .x2 ∧
        getSReg rB.1 .x7 = getSReg c0 .x7 ∧ getSReg rB.1 .x5 = tMid ∧
        getSReg rB.1 .x6 = w32 (m + 1) ∧ getSReg rB.1 .x8 = s0 ∧ getSReg rB.1 .x9 = s1 ∧
        getSReg rB.1 .x10 = pOut + 4#32 ∧ getSReg rB.1 .x11 = pD + 4#32 ∧
        getSReg rB.1 .x12 = pE + 4#32 := by
      simp only [rB, c3DeMLoopOps4, evC, ev0, exI, eiA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hregB3.1, hregB3.2.1,
          hregB3.2.2.1, hregB3.2.2.2.1, hregB3.2.2.2.2.1, hregB3.2.2.2.2.2.1,
          hregB3.2.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.2.1, hregB3.2.2.2.2.2.2.2.2.1,
          hregB3.2.2.2.2.2.2.2.2.2, i64w (4 : Int64) 4#32, and_self]
    have h27B : getSReg rB.1 .x27 = getSReg c0 .x27 := by
      dsimp only [rB]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3DeMLoopOps4 (by decide), ← hcB3]
      dsimp only [rB3]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3DeMLoopOps3 (by decide), ← hcB2]
      dsimp only [rB2]
      rw [c3_evalMegaBlock_preserves_reg .x27 c3DeMLoopOps2 (by decide), ← hcB1]
      exact c3_evalMegaBlock_preserves_reg .x27 c3DeMLoopOps1 (by decide) c0 im0
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3dm_addi_neg_step 0x7b4 .x6 (-1) 2 cert_deMDec hw6 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x7b6#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = w32 m := by rw [h6D, hregB.2.2.2.2.1, c3dm_dec1_nat]
    have hbr := coreIoExec_branch_tgt 3 0x7b6 1 .x6 .x0 (-54) 4 0x780#32 0x7ba#32 cert_deMBrLoop
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hstep := bv32_lincomb_step_hsu s0 s1 d0 e0 tIn hs ht
    cases m with
    | zero =>
      cases dsTl with
      | cons _ _ => simp at hdsTlL
      | nil =>
        cases esTl with
        | cons _ _ => simp at hesTlL
        | nil =>
          have hcF : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = false := by
            rw [h6D', c3dm_getSReg_x0]; rfl
          have hbr' : CoreIoExec 3 [(0x7b6#32, .pure)] (fun c im => c = cD ∧ im = im1)
              (fun c im => c = { cD with pc := 0x7ba#32 } ∧ im = im1 ∧ c.trapped = false ∧
                c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
          refine ⟨_, { cD with pc := 0x7ba#32 }, im1, [outW], tMid, ?_,
            (hblkB.trans hexD).trans hbr',
            rfl, hntD, hnpD, hld1, hag1, rfl,
            by simp only [readWords, im1, WordMem.readWord_writeWord_same],
            by rw [getSReg_with_pc, hfrD .x10 (by decide), hregB.2.2.2.2.2.2.2.1],
            by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.2.1], hstep.2,
            by simpa only [words32Nat, Nat.mul_zero, Nat.add_zero, Nat.mul_one] using hstep.1,
            by rw [getSReg_with_pc, hfrD .x1 (by decide), hregB.1],
            by rw [getSReg_with_pc, hfrD .x2 (by decide), hregB.2.1],
            by rw [getSReg_with_pc, hfrD .x7 (by decide), hregB.2.2.1],
            by rw [getSReg_with_pc, hfrD .x8 (by decide), hregB.2.2.2.2.2.1],
            by rw [getSReg_with_pc, hfrD .x9 (by decide), hregB.2.2.2.2.2.2.1],
            by rw [getSReg_with_pc, hfrD .x27 (by decide), h27B]⟩
          simp only [commProj_append, hcmB, hcmD,
            show commProj [(0x7b6#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = true := by
        rw [h6D', c3dm_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x7b6#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x780#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have ho4N : (pOut + 4#32).toNat = pOut.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hd4N : (pD + 4#32).toNat = pD.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have he4N : (pE + 4#32).toNat = pE.toNat + 4 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hdTl1 : readWords im1 (pD + 4#32) (m' + 1) = dsTl :=
        (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hdisjD with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans
            hdTlRd
      have heTl1 : readWords im1 (pE + 4#32) (m' + 1) = esTl :=
        (readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hdisjE with rfl | h1 | h2
              · exact Or.inr (by lia)
              · exact Or.inr (by lia)
              · exact Or.inl (by lia))).trans heTlRd
      obtain ⟨trR, c1, imEnd, osTl, tOut, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosTlL,
        hrdTl, h10_1, h5_1, htOutB, hlinR, h1_1, h2_1, h7_1, h8_1, h9_1, h27_1⟩ :=
        ih (by lia) (by lia) { cD with pc := 0x780#32 } im1 (pOut + 4#32) (pD + 4#32)
          (pE + 4#32) s0 s1 tMid dsTl esTl hdsTlL hesTlL hs hstep.2 rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x10 (by decide), hregB.2.2.2.2.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x11 (by decide), hregB.2.2.2.2.2.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x12 (by decide), hregB.2.2.2.2.2.2.2.2.2])
          (by rw [getSReg_with_pc, hfrD .x8 (by decide), hregB.2.2.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x9 (by decide), hregB.2.2.2.2.2.2.1])
          (by rw [getSReg_with_pc, hfrD .x5 (by decide), hregB.2.2.2.1])
          (by rw [getSReg_with_pc]; exact h6D')
          (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) hdTl1
          (by lia) (by lia) (by lia) heTl1
          (by rcases hdisjD with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
          (by rcases hdisjE with rfl | h1 | h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (by lia))
              · exact Or.inr (Or.inr (by lia)))
      refine ⟨_, c1, imEnd, outW :: osTl, tOut, ?_,
        ((hblkB.trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hagR (by lia) (by lia)),
        by simp [hosTlL],
        by rw [readWords_cons imEnd pOut (m' + 1) (by lia), hrdTl]
           have h0 : imEnd.readWord (pOut.extractLsb' 2 10) = outW := by
             rw [hagR _ (Or.inl (by simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; lia))]
             exact WordMem.readWord_writeWord_same ..
           rw [h0],
        by rw [h10_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add,
          BitVec.toNat_ofNat]; lia,
        h5_1, htOutB, ?_,
        h1_1.trans (by rw [getSReg_with_pc, hfrD .x1 (by decide), hregB.1]),
        h2_1.trans (by rw [getSReg_with_pc, hfrD .x2 (by decide), hregB.2.1]),
        h7_1.trans (by rw [getSReg_with_pc, hfrD .x7 (by decide), hregB.2.2.1]), h8_1, h9_1,
        h27_1.trans (by rw [getSReg_with_pc, hfrD .x27 (by decide), h27B])⟩
      · simp only [commProj_append, hcmB, hcmD,
          show commProj [(0x7b6#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [words32Nat_cons, words32Nat_cons, words32Nat_cons]
        have hp : (2 : Int) ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        rw [hp]
        exact lincomb_step_alg hstep.1 hlinR

theorem c3_iv_update_de_exec (c0 : CSt) (im0 : Imem) (pOut pD pE s0 s1 mode ra : W32) (ds es : L32)
    (hdsL : ds.length = 8) (hesL : es.length = 8)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (hpc : c0.pc = 0x77c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = pOut) (h11 : getSReg c0 .x11 = pD) (h12 : getSReg c0 .x12 = pE)
    (h8 : getSReg c0 .x8 = s0) (h9 : getSReg c0 .x9 = s1) (h7 : getSReg c0 .x7 = mode)
    (hoLo : megaImageBytes 3 ≤ pOut.toNat) (ho4 : pOut.toNat % 4 = 0)
    (hoHi : pOut.toNat + 32 ≤ 0x1000)
    (hdLo : megaImageBytes 3 ≤ pD.toNat) (hd4 : pD.toNat % 4 = 0)
    (hdHi : pD.toNat + 32 ≤ 0x1000) (hdRd : readWords im0 pD 8 = ds)
    (heLo : megaImageBytes 3 ≤ pE.toNat) (he4 : pE.toNat % 4 = 0)
    (heHi : pE.toNat + 32 ≤ 0x1000) (heRd : readWords im0 pE 8 = es)
    (hdisjD : pOut.toNat + 32 ≤ pD.toNat ∨ pD.toNat + 32 ≤ pOut.toNat)
    (hdisjE : pOut = pE ∨ pOut.toNat + 32 ≤ pE.toNat ∨ pE.toNat + 32 ≤ pOut.toNat) :
    let M : Int := if mode = 0#32 then (n256 : Int) else (p256 : Int)
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pOut.toNat / 4) (pOut.toNat / 4 + 8) ∧
      os.length = 8 ∧ readWords im1 pOut 8 = os ∧
      (words32Nat os : Int) % M =
        (s0.toInt * (words32Nat ds : Int) + s1.toInt * (words32Nat es : Int)) % M ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = mode ∧
      getSReg c1 .x8 = s0 ∧ getSReg c1 .x9 = s1 ∧ getSReg c1 .x27 = getSReg c0 .x27 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  let rI := evalMegaBlock c3DeMInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 2 0x77c c3DeMInitOps cert_deMInit c0 im0 []
    hpc hnt hnp hld (by simp [c3DeMInitOps, mpC, mp0, mpI])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x780#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x1 = ra ∧ getSReg rI.1 .x2 = getSReg c0 .x2 ∧
      getSReg rI.1 .x5 = 0#32 ∧ getSReg rI.1 .x6 = 8#32 ∧ getSReg rI.1 .x7 = mode ∧
      getSReg rI.1 .x8 = s0 ∧ getSReg rI.1 .x9 = s1 ∧ getSReg rI.1 .x10 = pOut ∧
      getSReg rI.1 .x11 = pD ∧ getSReg rI.1 .x12 = pE := by
    simp only [rI, c3DeMInitOps, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, reduceCtorEq, ↓reduceIte,
        c3dm_getSReg_x0, BitVec.zero_add, hra, h7, h8, h9, h10, h11, h12,
        i64w (0 : Int64) 0#32, i64w (8 : Int64) 8#32, and_self]
  obtain ⟨trL, cL, imL, wsL, tL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, hwsLL, hrdL,
    h10L, h5L, htLB, hlinL, h1L, h2L, h7L, h8L, h9L, h27L⟩ :=
    c3_de_mod_loop_exec 8 (by decide) (by decide) rI.1 im0 pOut pD pE s0 s1 0#32 ds es hdsL hesL
      hs (by decide) hpcI hntI hnpI hld hregI.2.2.2.2.2.2.2.1 hregI.2.2.2.2.2.2.2.2.1
      hregI.2.2.2.2.2.2.2.2.2 hregI.2.2.2.2.2.1 hregI.2.2.2.2.2.2.1 hregI.2.2.1 hregI.2.2.2.1
      hoLo ho4 hoHi hdLo hd4 hdHi hdRd heLo he4 heHi heRd hdisjD hdisjE
  obtain ⟨trS, cS, hcmS, hexS, hpcS, hntS, hnpS, h10S, hfrS⟩ :=
    c3dm_addi_neg_step 0x7ba .x10 (-32) 2 cert_deMSub32 hw10 cL imL hpcL hntL hnpL hldL
  have hpcS' : cS.pc = 0x7bc#32 := by rw [hpcS]; decide
  have h10S' : getSReg cS .x10 = pOut := by
    rw [h10S, h10L, BitVec.add_assoc,
      show (w32 (4 * 8) + (-32 : Int64).toBitVec.setWidth 32 : W32) = 0#32 from by decide,
      BitVec.add_zero]
  have hbrM := coreIoExec_branch_tgt 3 0x7bc 1 .x7 .x0 22 4 0x7d2#32 0x7c0#32 cert_deMBrMode
    (by decide) (by decide) (by decide) cS imL hpcS' hntS hnpS hldL
  have hPreEx : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0) (fun c im => c = cS ∧ im = imL) :=
    ((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexS
  have hlinL' : (words32Nat wsL : Int) + tL.toInt * 2 ^ 256 =
      s0.toInt * (words32Nat ds : Int) + s1.toInt * (words32Nat es : Int) := by
    rw [show (32 * 8 : Nat) = 256 from rfl, show (0#32).toInt = 0 from rfl, Int.add_zero] at hlinL
    exact hlinL
  by_cases hmode0 : mode = 0#32
  · have hcF : branchCond 1 (getSReg cS .x7) (getSReg cS .x0) = false := by
      rw [hfrS .x7 (by decide), h7L, hregI.2.2.2.2.1, hmode0, c3dm_getSReg_x0]; rfl
    have hbrM' : CoreIoExec 3 [(0x7bc#32, .pure)] (fun c im => c = cS ∧ im = imL)
        (fun c im => c = { cS with pc := 0x7c0#32 } ∧ im = imL ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrM
    have hjF := coreIoExec_jal_tgt 3 0x7c0 .x26 36 4 0x7e4#32 0x7c4#32 cert_deMJFoldN
      (by decide) (by decide) (by decide) { cS with pc := 0x7c0#32 } imL rfl hntS hnpS hldL
    let cJF := { setSReg { cS with pc := 0x7c0#32 } .x26 0x7c4#32 with pc := 0x7e4#32 }
    obtain ⟨trF, cF, imF, osF, tF, hcmF, hexF, hpcF, hntF, hnpF, hldF, hagF, hosFL, hrdF,
      h10F, h5F, htFB, hfoldEq, hloF, hhiF, h1F, h2F, h7F, h8F, h9F, h27F⟩ :=
      c3_fold_n_exec cJF imL pOut tL 0x7c4#32 wsL hwsLL htLB rfl
        (by simp only [cJF, setSReg_trapped, hntS]) (by simp only [cJF, setSReg_pendingWb, hnpS])
        hldL (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, h10S'])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrS .x5 (by decide), h5L])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        hoLo ho4 hoHi hrdL
    let rLN := evalMegaBlock c3DeMLdNOps cF imF []
    have hblkLN := coreIoExec_of_megaBlock 3 2 0x7c4 c3DeMLdNOps cert_deMLdN cF imF []
      hpcF hntF hnpF hldF (by simp [c3DeMLdNOps, mpC, mp0, mpI])
    dsimp only at hblkLN
    have hpcLN : rLN.1.pc = 0x7cc#32 := by rw [evalMegaBlock_pc, hpcF]; decide
    have hntLN : rLN.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
    have hnpLN : rLN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
    have h12LN : getSReg rLN.1 .x12 = 0xa90#32 := by
      simp only [rLN, c3DeMLdNOps, evC, ev0, exI, eiA, eiU, getSReg_with_pc,
          getSReg_setSReg_same _ hw12, hpcF, i64w (0 : Int64) 0#32,
          i64w (716 : Int64) 716#32]; decide
    have hfrLN : ∀ r, r ≠ .x12 → getSReg rLN.1 r = getSReg cF r := fun r h12n => by
      simp only [rLN, c3DeMLdNOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ h12n.symm]
    have hjA := coreIoExec_jal_tgt 3 0x7cc .x26 260 4 0x8d0#32 0x7d0#32 cert_deMJAdjN
      (by decide) (by decide) (by decide) rLN.1 imF hpcLN hntLN hnpLN hldF
    let cJA := { setSReg rLN.1 .x26 0x7d0#32 with pc := 0x8d0#32 }
    have hNrd : readWords imF 0xa90#32 8 = constNWords := c3_rodata_const_N hldF
    obtain ⟨trA, cA, imEnd, os, hcmA, hexA, hpcA, hntA, hnpA, hldEnd, hagA, hosL, hrdA,
      hmodA, h1A, h2A, h7A, h8A, h9A, _, h27A⟩ :=
      c3_cond_adj_m_exec cJA imF pOut 0xa90#32 tF 0x7d0#32 osF constNWords hosFL (by decide)
        htFB (by rw [words32Nat_constN]; decide) (by rw [words32Nat_constN]; decide) ⟨hloF, hhiF⟩
        rfl (by simp only [cJA, setSReg_trapped, hntLN])
        (by simp only [cJA, setSReg_pendingWb, hnpLN]) hldF
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLN .x10 (by decide), h10F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          h12LN])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLN .x5 (by decide), h5F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        hoLo ho4 hoHi hrdF (by decide) (by decide) hNrd
        (Or.inr (Nat.le_trans (by decide : (0xa90#32).toNat + 32 ≤ megaImageBytes 3) hoLo))
    have h1A' : getSReg cA .x1 = ra := by
      rw [h1A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
        ↓reduceIte, hfrLN .x1 (by decide), h1F, cJF, hfrS .x1 (by decide), h1L, hregI.1]
    have hret := coreIoExec_jalr 3 0x7d0 .x1 cert_deMRetN cA imEnd hpcA hntA hnpA hldEnd
      (by rw [h1A']; exact hraEv)
    have hret' : CoreIoExec 3 [(0x7d0#32, .pure)] (fun c im => c = cA ∧ im = imEnd)
        (fun c im => c = { cA with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1A'] using hret
    refine ⟨_, { cA with pc := ra }, imEnd, os, ?_,
      ((((((hPreEx.trans (hbrM'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntA, hnpA, hldEnd, imemAgreeOutside_trans (imemAgreeOutside_trans hagL hagF) hagA,
      hosL, hrdA, ?_,
      by rw [getSReg_with_pc, h2A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x2 (by decide), h2F, cJF, hfrS .x2 (by decide),
           h2L, hregI.2.1],
      by rw [getSReg_with_pc, h7A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x7 (by decide), h7F, cJF, hfrS .x7 (by decide),
           h7L, hregI.2.2.2.2.1],
      by rw [getSReg_with_pc, h8A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x8 (by decide), h8F, cJF, hfrS .x8 (by decide), h8L],
      by rw [getSReg_with_pc, h9A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x9 (by decide), h9F, cJF, hfrS .x9 (by decide), h9L],
      by rw [getSReg_with_pc, h27A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x27 (by decide), h27F, cJF, hfrS .x27 (by decide), h27L]
         exact c3_evalMegaBlock_preserves_reg .x27 c3DeMInitOps (by decide) c0 im0⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3DeMInitOps (by decide), hcmL, hcmS,
        show commProj [(0x7bc#32, .pure)] = [] from rfl,
        show commProj [(0x7c0#32, .pure)] = [] from rfl, hcmF,
        c3_commProj_evalMegaBlock_free c3DeMLdNOps (by decide),
        show commProj [(0x7cc#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x7d0#32, .pure)] = [] from rfl, List.nil_append]
    · simp only [hmode0, ↓reduceIte]
      rw [words32Nat_constN] at hmodA
      rw [hmodA, hfoldEq, ← hlinL']
      have h1 : (words32Nat wsL : Int) + tL.toInt * ((2 ^ 256 : Int) - (n256 : Int)) =
          ((words32Nat wsL : Int) + tL.toInt * 2 ^ 256) + (-tL.toInt) * (n256 : Int) := by
        rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]
      rw [h1, Int.add_mul_emod_self_right]
  · have hcT : branchCond 1 (getSReg cS .x7) (getSReg cS .x0) = true := by
      rw [hfrS .x7 (by decide), h7L, hregI.2.2.2.2.1, c3dm_getSReg_x0]
      simp only [branchCond, bne_iff_ne]; exact hmode0
    have hbrM' : CoreIoExec 3 [(0x7bc#32, .pure)] (fun c im => c = cS ∧ im = imL)
        (fun c im => c = { cS with pc := 0x7d2#32 } ∧ im = imL ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrM
    have hjF := coreIoExec_jal_tgt 3 0x7d2 .x26 170 4 0x87c#32 0x7d6#32 cert_deMJFoldP
      (by decide) (by decide) (by decide) { cS with pc := 0x7d2#32 } imL rfl hntS hnpS hldL
    let cJF := { setSReg { cS with pc := 0x7d2#32 } .x26 0x7d6#32 with pc := 0x87c#32 }
    obtain ⟨trF, cF, imF, osF, tF, hcmF, hexF, hpcF, hntF, hnpF, hldF, hagF, hosFL, hrdF,
      h10F, h5F, htFB, hfoldEq, hloF, hhiF, h1F, h2F, h7F, h8F, h9F, h27F⟩ :=
      c3_fold_p_exec cJF imL pOut tL 0x7d6#32 wsL hwsLL htLB rfl
        (by simp only [cJF, setSReg_trapped, hntS]) (by simp only [cJF, setSReg_pendingWb, hnpS])
        hldL (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, h10S'])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrS .x5 (by decide), h5L])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        hoLo ho4 hoHi hrdL
    let rLP := evalMegaBlock c3DeMLdPOps cF imF []
    have hblkLP := coreIoExec_of_megaBlock 3 2 0x7d6 c3DeMLdPOps cert_deMLdP cF imF []
      hpcF hntF hnpF hldF (by simp [c3DeMLdPOps, mpC, mp0, mpI])
    dsimp only at hblkLP
    have hpcLP : rLP.1.pc = 0x7de#32 := by rw [evalMegaBlock_pc, hpcF]; decide
    have hntLP : rLP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
    have hnpLP : rLP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
    have h12LP : getSReg rLP.1 .x12 = 0xa70#32 := by
      simp only [rLP, c3DeMLdPOps, evC, ev0, exI, eiA, eiU, getSReg_with_pc,
          getSReg_setSReg_same _ hw12, hpcF, i64w (0 : Int64) 0#32,
          i64w (666 : Int64) 666#32]; decide
    have hfrLP : ∀ r, r ≠ .x12 → getSReg rLP.1 r = getSReg cF r := fun r h12n => by
      simp only [rLP, c3DeMLdPOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ h12n.symm]
    have hjA := coreIoExec_jal_tgt 3 0x7de .x26 242 4 0x8d0#32 0x7e2#32 cert_deMJAdjP
      (by decide) (by decide) (by decide) rLP.1 imF hpcLP hntLP hnpLP hldF
    let cJA := { setSReg rLP.1 .x26 0x7e2#32 with pc := 0x8d0#32 }
    have hPrd : readWords imF 0xa70#32 8 = constPWords := c3_rodata_const_P hldF
    obtain ⟨trA, cA, imEnd, os, hcmA, hexA, hpcA, hntA, hnpA, hldEnd, hagA, hosL, hrdA,
      hmodA, h1A, h2A, h7A, h8A, h9A, _, h27A⟩ :=
      c3_cond_adj_m_exec cJA imF pOut 0xa70#32 tF 0x7e2#32 osF constPWords hosFL (by decide)
        htFB (by rw [words32Nat_constP]; decide) (by rw [words32Nat_constP]; decide) ⟨hloF, hhiF⟩
        rfl (by simp only [cJA, setSReg_trapped, hntLP])
        (by simp only [cJA, setSReg_pendingWb, hnpLP]) hldF
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLP .x10 (by decide), h10F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          h12LP])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLP .x5 (by decide), h5F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        hoLo ho4 hoHi hrdF (by decide) (by decide) hPrd
        (Or.inr (Nat.le_trans (by decide : (0xa70#32).toNat + 32 ≤ megaImageBytes 3) hoLo))
    have h1A' : getSReg cA .x1 = ra := by
      rw [h1A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
        ↓reduceIte, hfrLP .x1 (by decide), h1F, cJF, hfrS .x1 (by decide), h1L, hregI.1]
    have hret := coreIoExec_jalr 3 0x7e2 .x1 cert_deMRetP cA imEnd hpcA hntA hnpA hldEnd
      (by rw [h1A']; exact hraEv)
    have hret' : CoreIoExec 3 [(0x7e2#32, .pure)] (fun c im => c = cA ∧ im = imEnd)
        (fun c im => c = { cA with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1A'] using hret
    refine ⟨_, { cA with pc := ra }, imEnd, os, ?_,
      ((((((hPreEx.trans (hbrM'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntA, hnpA, hldEnd, imemAgreeOutside_trans (imemAgreeOutside_trans hagL hagF) hagA,
      hosL, hrdA, ?_,
      by rw [getSReg_with_pc, h2A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x2 (by decide), h2F, cJF, hfrS .x2 (by decide),
           h2L, hregI.2.1],
      by rw [getSReg_with_pc, h7A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x7 (by decide), h7F, cJF, hfrS .x7 (by decide),
           h7L, hregI.2.2.2.2.1],
      by rw [getSReg_with_pc, h8A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x8 (by decide), h8F, cJF, hfrS .x8 (by decide), h8L],
      by rw [getSReg_with_pc, h9A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x9 (by decide), h9F, cJF, hfrS .x9 (by decide), h9L],
      by rw [getSReg_with_pc, h27A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x27 (by decide), h27F, cJF, hfrS .x27 (by decide), h27L]
         exact c3_evalMegaBlock_preserves_reg .x27 c3DeMInitOps (by decide) c0 im0⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3DeMInitOps (by decide), hcmL, hcmS,
        show commProj [(0x7bc#32, .pure)] = [] from rfl,
        show commProj [(0x7d2#32, .pure)] = [] from rfl, hcmF,
        c3_commProj_evalMegaBlock_free c3DeMLdPOps (by decide),
        show commProj [(0x7de#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x7e2#32, .pure)] = [] from rfl, List.nil_append]
    · simp only [hmode0, ↓reduceIte]
      rw [words32Nat_constP] at hmodA
      rw [hmodA, hfoldEq, ← hlinL']
      have h1 : (words32Nat wsL : Int) + tL.toInt * ((2 ^ 256 : Int) - (p256 : Int)) =
          ((words32Nat wsL : Int) + tL.toInt * 2 ^ 256) + (-tL.toInt) * (p256 : Int) := by
        rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]
      rw [h1, Int.add_mul_emod_self_right]

/-! ## 2. `shift_left_30_mod` (`0x91c..0x96c`) -/

def shl30Combine (lo hi : W32) : W32 :=
  ((hi <<< 15) <<< 15) ||| (lo.ushiftRight 2)

theorem shl30Combine_toNat (lo hi : W32) :
    (shl30Combine lo hi).toNat = (hi.toNat % 4) * 2 ^ 30 + lo.toNat / 4 := by
  unfold shl30Combine
  have h1 : ((hi <<< 15) <<< 15).toNat = (hi.toNat % 4) * 2 ^ 30 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := hi.isLt; lia
  have h2 : (lo.ushiftRight 2).toNat = lo.toNat / 4 := by
    rw [show lo.ushiftRight 2 = lo >>> 2 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hloLt : lo.toNat / 4 < 2 ^ 30 := by have := lo.isLt; lia
  have hdisj : (((hi <<< 15) <<< 15) &&& lo.ushiftRight 2) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt30 : i < 30
    · rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases h15 : 15 ≤ i
      · have h15' : ¬ 15 ≤ i - 15 := by lia
        simp [h15, h15', hiLt]
      · simp [h15]
    · have h0 : (lo.ushiftRight 2).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hiLt, BitVec.getElem_eq_testBit_toNat, h2]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hloLt
          (Nat.pow_le_pow_right (by decide) (by lia)))
      rw [h0, Bool.and_false]
  have hadd := (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hadd, BitVec.toNat_add, h1, h2]
  have := hi.isLt; lia

private theorem shl30_rev_step_alg {osPre wLo wHi w0 dropPre P : Nat}
    (hsumPre : osPre + wLo / 4 * P = w0 / 4 + 2 ^ 30 * dropPre) :
    osPre + P * ((wHi % 4) * 2 ^ 30 + wLo / 4) + wHi / 4 * (2 ^ 32 * P) =
      w0 / 4 + 2 ^ 30 * (dropPre + P * wHi) := by
  have h1 : 2 ^ 30 * wHi = (wHi % 4) * 2 ^ 30 + (wHi / 4) * 2 ^ 32 := by lia
  have hP : 2 ^ 30 * (P * wHi) = ((wHi % 4) * 2 ^ 30 + (wHi / 4) * 2 ^ 32) * P := by
    rw [Nat.mul_comm P wHi, ← Nat.mul_assoc, h1]
  have hL : osPre + P * ((wHi % 4) * 2 ^ 30 + wLo / 4) + wHi / 4 * (2 ^ 32 * P) =
      (osPre + wLo / 4 * P) + ((wHi % 4) * 2 ^ 30 + (wHi / 4) * 2 ^ 32) * P := by
    rw [Nat.mul_comm P, Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc]; lia
  rw [hL, Nat.mul_add, hP, hsumPre]; lia

private theorem shl30_top_alg {w0 osHi w7 wsDrop P : Nat}
    (hsumHi : osHi + w7 / 4 * P = w0 / 4 + 2 ^ 30 * wsDrop) :
    (w0 % 4) * 2 ^ 30 + 2 ^ 32 * osHi + w7 / 4 * (2 ^ 32 * P) =
      2 ^ 30 * (w0 + 2 ^ 32 * wsDrop) := by
  have hL : (w0 % 4) * 2 ^ 30 + 2 ^ 32 * osHi + w7 / 4 * (2 ^ 32 * P) =
      (w0 % 4) * 2 ^ 30 + 2 ^ 32 * (osHi + w7 / 4 * P) := by
    rw [Nat.mul_add, Nat.add_assoc]; congr 2; rw [Nat.mul_left_comm]
  rw [hL, hsumHi, Nat.mul_add, Nat.mul_add]
  have h0 : 2 ^ 30 * w0 = (w0 % 4) * 2 ^ 30 + 2 ^ 32 * (w0 / 4) := by lia
  have h1 : 2 ^ 32 * (2 ^ 30 * wsDrop) = 2 ^ 30 * (2 ^ 32 * wsDrop) := by rw [Nat.mul_left_comm]
  rw [← Nat.add_assoc, ← h0, h1]

private noncomputable def c3ShlInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x91c, .lw .x15 .x10 0x1c, 2), (0x91e, .imm .srli .x5 .x15 2, 4),
   (0x922, .imm .addi .x6 .x0 0x1c, 2)]

private noncomputable def c3ShlBodyAOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x924, .bin .add .x13 .x10 .x6, 4), (0x928, .lw .x15 .x13 0, 2),
   (0x92a, .imm .slli .x15 .x15 15, 2), (0x92c, .imm .slli .x15 .x15 15, 2)]
private noncomputable def c3ShlLwPrevOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x92e, .lw .x14 .x13 (-4), 4)]
private noncomputable def c3ShlBodyBOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x932, .imm .srli .x14 .x14 2, 2), (0x934, .bin .or .x15 .x15 .x14, 2),
   (0x936, .sw .x15 .x13 0, 2)]

private noncomputable def c3ShlW0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x93e, .lw .x14 .x10 0, 2), (0x940, .imm .slli .x14 .x14 15, 2),
   (0x942, .imm .slli .x14 .x14 15, 2), (0x944, .sw .x14 .x10 0, 2)]

private noncomputable def c3ShlLdNOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x94e, .imm .auipc .x12 .x0 0, 4), (0x952, .imm .addi .x12 .x12 322, 4)]
private noncomputable def c3ShlLdPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x960, .imm .auipc .x12 .x0 0, 4), (0x964, .imm .addi .x12 .x12 272, 4)]

private theorem cert_shlInit : decodeMegaBlock 3 0x91c 3 = some c3ShlInitOps := by decide
private theorem cert_shlBodyA : decodeMegaBlock 3 0x924 4 = some c3ShlBodyAOps := by decide
private theorem cert_shlLwPrev : decodeMegaBlock 3 0x92e 1 = some c3ShlLwPrevOps := by decide
private theorem cert_shlBodyB : decodeMegaBlock 3 0x932 3 = some c3ShlBodyBOps := by decide
private theorem cert_shlDec :
    decodeMegaBlock 3 0x938 1 = some [(0x938, .imm .addi .x6 .x6 (-4), 2)] := by decide
private theorem cert_shlBrLoop : checkBranchAt 3 0x93a 1 .x6 .x0 (-22) 4 = true := by decide
private theorem cert_shlW0 : decodeMegaBlock 3 0x93e 4 = some c3ShlW0Ops := by decide
private theorem cert_shlBrMode : checkBranchAt 3 0x946 1 .x7 .x0 22 4 = true := by decide
private theorem cert_shlJFoldN : checkJalAt 3 0x94a .x26 (-358) 4 = true := by decide
private theorem cert_shlLdN : decodeMegaBlock 3 0x94e 2 = some c3ShlLdNOps := by decide
private theorem cert_shlJAdjN : checkJalAt 3 0x956 .x26 (-134) 4 = true := by decide
private theorem cert_shlRetN : checkJalrAt 3 0x95a .x1 = true := by decide
private theorem cert_shlJFoldP : checkJalAt 3 0x95c .x26 (-224) 4 = true := by decide
private theorem cert_shlLdP : decodeMegaBlock 3 0x960 2 = some c3ShlLdPOps := by decide
private theorem cert_shlJAdjP : checkJalAt 3 0x968 .x26 (-152) 4 = true := by decide
private theorem cert_shlRetP : checkJalrAt 3 0x96c .x1 = true := by decide

private theorem c3_shl30_rev_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    ∀ (c0 : CSt) (im0 : Imem) (pA : W32) (ws : L32) (hwsL : ws.length = k + 1),
      c0.pc = 0x924#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x10 = pA → getSReg c0 .x6 = w32 (4 * k) →
      megaImageBytes 3 ≤ pA.toNat → pA.toNat % 4 = 0 → pA.toNat + 4 * (k + 1) ≤ 0x1000 →
      readWords im0 pA (k + 1) = ws →
      ∃ tr c1 im1 os,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x93e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pA.toNat / 4 + 1) (pA.toNat / 4 + (k + 1)) ∧
        os.length = k ∧ readWords im1 (pA + 4#32) k = os ∧
        words32Nat os + (ws[k]'(by lia)).toNat / 4 * 2 ^ (32 * k) =
          (ws[0]'(by lia)).toNat / 4 + 2 ^ 30 * words32Nat (ws.drop 1) ∧
        (∀ r, r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → getSReg c1 r = getSReg c0 r) := by
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pA ws hwsL hpc hnt hnp hld h10 h6 haLo ha4 haHi haRd
    let wHi := ws[m + 1]'(by lia)
    let wLo := ws[m]'(by lia)
    have hhiLoc : isLocalWordAddr (pA + w32 (4 * (m + 1))) :=
      c3dm_addr_local pA (m + 1) haLo ha4 (by lia)
    have hhiStk : isMegaStackWordAddr 3 (pA + w32 (4 * (m + 1))) :=
      c3dm_addr_stack pA (m + 1) haLo ha4 (by lia)
    have hloLoc : isLocalWordAddr (pA + w32 (4 * m)) :=
      c3dm_addr_local pA m haLo ha4 (by lia)
    have hhiRd : im0.readWord ((pA + w32 (4 * (m + 1))).extractLsb' 2 10) = wHi := by
      have h0 := readWords_getElem im0 pA (m + 2) (m + 1) (by lia) (by lia)
      simp only [haRd] at h0; exact h0.symm
    have hloRd : im0.readWord ((pA + w32 (4 * m)).extractLsb' 2 10) = wLo := by
      have h0 := readWords_getElem im0 pA (m + 2) m (by lia) (by lia)
      simp only [haRd] at h0; exact h0.symm
    have hprevEq : (pA + w32 (4 * (m + 1))) + (-4 : Int64).toBitVec.setWidth 32 =
      pA + w32 (4 * m) := by
      rw [BitVec.add_assoc, c3dm_dec4_nat]
    -- Part A (`0x924..0x92e`)
    let rA := evalMegaBlock c3ShlBodyAOps c0 im0 []
    have hblkA := coreIoExec_of_megaBlock 3 4 0x924 c3ShlBodyAOps cert_shlBodyA c0 im0 []
      hpc hnt hnp hld (by simp only [c3ShlBodyAOps, mpC, mp0, mpB, mpI, mpL, exB,
                exI, exL, ebA, getSReg_with_pc,
                getSReg_setSReg_same _ hw13, h10, h6, i64w (0 : Int64) 0#32,
                BitVec.add_zero, hhiLoc, and_self])
    dsimp only at hblkA
    have hsh15 : (15 : Int64).toBitVec.toNat = 15 := rfl
    have hsh2 : (2 : Int64).toBitVec.toNat = 2 := rfl
    have hpcA : rA.1.pc = 0x92e#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h13A : getSReg rA.1 .x13 = pA + w32 (4 * (m + 1)) := by
      simp only [rA, c3ShlBodyAOps, evC, ev0, exB, exI, exL, ebA,
          getSReg_with_pc, getSReg_setSReg_ite _ hw15, getSReg_setSReg_same _ hw13,
          reduceCtorEq, ↓reduceIte, h10, h6]
    have h15A : getSReg rA.1 .x15 = (wHi <<< 15) <<< 15 := by
      simp only [rA, c3ShlBodyAOps, evC, ev0, exB, exI, exL, ebA, eiSl,
          getSReg_with_pc, getSReg_setSReg_same _ hw15, getSReg_setSReg_same _ hw13, h10,
          h6, i64w (0 : Int64) 0#32, BitVec.add_zero, hhiRd, hsh15]
    have hfrA : ∀ r, r ≠ .x13 → r ≠ .x15 → getSReg rA.1 r = getSReg c0 r := fun r h13n h15n => by
      simp only [rA, c3ShlBodyAOps, evC, ev0, exB, exI, exL, getSReg_with_pc,
          getSReg_setSReg_ne _ h13n.symm, getSReg_setSReg_ne _ h15n.symm]
    -- Isolated lw a4, -4(a3) at 0x92e
    let rL := evalMegaBlock c3ShlLwPrevOps rA.1 im0 []
    have hblkL := coreIoExec_of_megaBlock 3 1 0x92e c3ShlLwPrevOps cert_shlLwPrev rA.1 im0 []
      hpcA hntA hnpA hld (by change isLocalWordAddr (getSReg rA.1 .x13 +
        (-4 : Int64).toBitVec.setWidth 32) ∧ True
                             rw [h13A, hprevEq]; exact ⟨hloLoc, trivial⟩)
    have htrL : commProj rL.2.2.2 = [] :=
      c3_commProj_evalMegaBlock_free c3ShlLwPrevOps (by decide) _ _
    have hpcL : rL.1.pc = 0x932#32 := by rw [evalMegaBlock_pc, hpcA]; decide
    have h14L : getSReg rL.1 .x14 = wLo := by
      change getSReg { setSReg rA.1 .x14 (im0.readWord ((getSReg rA.1 .x13 +
        (-4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)) with pc := rA.1.pc + 4#32 } .x14 = wLo
      rw [getSReg_with_pc, getSReg_setSReg_same _ hw14, h13A, hprevEq, hloRd]
    have hfrL : ∀ r, r ≠ .x14 → getSReg rL.1 r = getSReg rA.1 r := fun r h14n => by
      change getSReg { setSReg rA.1 .x14 _ with pc := _ } r = getSReg rA.1 r
      rw [getSReg_with_pc, getSReg_setSReg_ne _ h14n.symm]
    obtain ⟨cL, hcL⟩ : ∃ c, rL.1 = c := ⟨_, rfl⟩
    have hblkL' : CoreIoExec 3 rL.2.2.2 (fun c im => c = rA.1 ∧ im = im0)
        (fun c im => c = cL ∧ im = im0) :=
      hblkL.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcL ▸ h.1, h.2.1⟩)
    rw [hcL] at hpcL h14L hfrL
    have hntL : cL.trapped = false := hcL ▸ (evalMegaBlock_trapped ..).trans hntA
    have hnpL : cL.pendingWb = none := hcL ▸ (evalMegaBlock_pendingWb ..).trans hnpA
    -- Part B (`0x932..0x938`)
    let combW := shl30Combine wLo wHi
    let rB := evalMegaBlock c3ShlBodyBOps cL im0 []
    have hblkB := coreIoExec_of_megaBlock 3 3 0x932 c3ShlBodyBOps cert_shlBodyB cL im0 []
      hpcL hntL hnpL hld (by simp only [c3ShlBodyBOps, mpC, mp0, mpB, mpI, mpS, exB,
                exI, exS, getSReg_with_pc, getSReg_setSReg_ite _ hw14,
                getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
                hfrL .x13 (by decide), h13A, i64w (0 : Int64) 0#32,
                BitVec.add_zero, hhiStk, and_self])
    dsimp only at hblkB
    let im1 := im0.writeWord ((pA + w32 (4 * (m + 1))).extractLsb' 2 10) combW
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3ShlBodyBOps, evC, ev0, exB, exI, exS, ebO, eiSr,
          getSReg_with_pc, getSReg_setSReg_same _ hw14, getSReg_setSReg_same _ hw15,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, hfrL .x13 (by decide), hfrL .x15 (by decide), h13A, h15A, h14L,
          i64w (0 : Int64) 0#32, BitVec.add_zero, hsh2, combW, shl30Combine, im1]
    have hhiN : (pA + w32 (4 * (m + 1))).toNat = pA.toNat + 4 * (m + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hag1 : imemAgreeOutside im0 im1 (pA.toNat / 4 + (m + 1)) (pA.toNat / 4 + (m + 2)) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld hhiStk
    have hpcB : rB.1.pc = 0x938#32 := by rw [evalMegaBlock_pc, hpcL]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
    have hfrB : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → getSReg rB.1 r = getSReg c0 r :=
      fun r h13n h14n h15n => by
        simp only [rB, c3ShlBodyBOps, evC, ev0, exB, exI, exS, getSReg_with_pc,
            getSReg_setSReg_ne _ h14n.symm, getSReg_setSReg_ne _ h15n.symm,
            hfrL r h14n, hfrA r h13n h15n]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h6D, hfrD⟩ :=
      c3dm_addi_neg_step 0x938 .x6 (-4) 2 cert_shlDec hw6 rB.1 im1 hpcB hntB hnpB hld1
    have hpcD' : cD.pc = 0x93a#32 := by rw [hpcD]; decide
    have h6D' : getSReg cD .x6 = w32 (4 * m) := by
      rw [h6D, hfrB .x6 (by decide) (by decide) (by decide), h6, c3dm_dec4_nat]
    have hbr := coreIoExec_branch_tgt 3 0x93a 1 .x6 .x0 (-22) 4 0x924#32 0x93e#32 cert_shlBrLoop
      (by decide) (by decide) (by decide) cD im1 hpcD' hntD hnpD hld1
    have hcomb := shl30Combine_toNat wLo wHi
    cases m with
    | zero =>
      have hcF : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = false := by
        rw [h6D', c3dm_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x93a#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x93e#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      rcases ws with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hwsL)
      refine ⟨_, { cD with pc := 0x93e#32 }, im1, [combW], ?_,
        ((((hblkA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hblkL').trans
          (hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
            him1 ▸ h.2.1⟩))).trans hexD).trans hbr',
        rfl, hntD, hnpD, hld1, hag1, rfl,
        by simp only [readWords, im1, show pA + w32 (4 * 1) = pA + 4#32 from rfl,
             WordMem.readWord_writeWord_same],
        by rw [show words32Nat [combW] = combW.toNat from by simp [words32Nat], hcomb]
           simp only [List.drop_succ_cons, List.drop_zero, words32Nat, Nat.mul_zero, Nat.add_zero]
           dsimp only [wLo, wHi]; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; lia,
        fun r h6n h13n h14n h15n => by rw [getSReg_with_pc, hfrD r h6n, hfrB r h13n h14n h15n]⟩
      simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3ShlBodyAOps (by decide), htrL,
        c3_commProj_evalMegaBlock_free c3ShlBodyBOps (by decide), hcmD,
        show commProj [(0x93a#32, .pure)] = [] from rfl, List.nil_append]
    | succ m' =>
      have hcT : branchCond 1 (getSReg cD .x6) (getSReg cD .x0) = true := by
        rw [h6D', c3dm_getSReg_x0]; simp only [branchCond, bne_iff_ne]
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; lia
      have hbr' : CoreIoExec 3 [(0x93a#32, .pure)] (fun c im => c = cD ∧ im = im1)
          (fun c im => c = { cD with pc := 0x924#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hwsPre : readWords im1 pA (m' + 2) = ws.take (m' + 2) := by
        have h1 : readWords im0 pA (m' + 2) = ws.take (m' + 2) := by
          have h := congrArg (List.take (m' + 2)) haRd
          rw [show m' + 1 + 2 = (m' + 2) + 1 by lia,
            readWords_append im0 pA (m' + 2) 1 (by lia)] at h
          simpa [List.take_left' (readWords_length im0 pA (m' + 2))] using h
        exact (readWords_eq_of_agreeOutside hag1 (by lia) (by lia) (Or.inl (by lia))).trans h1
      obtain ⟨trR, c1, imEnd, osPre, hcmR, hexR, hpc1, hnt1, hnp1, hldEnd, hagR, hosPreL,
        hrdPre, hsumPre, hfrR⟩ :=
        ih (by lia) (by lia) { cD with pc := 0x924#32 } im1 pA (ws.take (m' + 2))
          (by simp [hwsL]) rfl hntD hnpD hld1
          (by rw [getSReg_with_pc, hfrD .x10 (by decide),
                hfrB .x10 (by decide) (by decide) (by decide), h10])
          (by rw [getSReg_with_pc]; exact h6D') haLo ha4 (by lia) hwsPre
      have hrdAll : readWords imEnd (pA + 4#32) (m' + 2) = osPre ++ [combW] := by
        have hp4N : (pA + 4#32).toNat = pA.toNat + 4 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        rw [show m' + 2 = (m' + 1) + 1 by lia,
          readWords_append imEnd (pA + 4#32) (m' + 1) 1 (by lia), hrdPre]
        have haddr : pA + 4#32 + w32 (4 * (m' + 1)) = pA + w32 (4 * (m' + 2)) :=
          c3dm_add4_w32 pA m'
        rw [haddr]
        have hlast : readWords imEnd (pA + w32 (4 * (m' + 2))) 1 = [combW] := by
          simp only [readWords]
          have hidx : ((pA + w32 (4 * (m' + 2))).extractLsb' 2 10).toNat =
            pA.toNat / 4 + (m' + 2) := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
              Nat.shiftRight_eq_div_pow]; lia
          rw [hagR _ (Or.inr (by lia))]
          simp only [im1, WordMem.readWord_writeWord_same]
        rw [hlast]
      refine ⟨_, c1, imEnd, osPre ++ [combW], ?_,
        (((((hblkA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hblkL').trans
          (hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩))).trans hexD).trans
          (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexR,
        hpc1, hnt1, hnp1, hldEnd,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (by lia) (Nat.le_refl _))
          (imemAgreeOutside_mono hagR (Nat.le_refl _) (by lia)),
        by simp [hosPreL], hrdAll, ?_,
        fun r h6n h13n h14n h15n => by
          rw [hfrR r h6n h13n h14n h15n, getSReg_with_pc, hfrD r h6n, hfrB r h13n h14n h15n]⟩
      · simp only [commProj_append,
          c3_commProj_evalMegaBlock_free c3ShlBodyAOps (by decide), htrL,
          c3_commProj_evalMegaBlock_free c3ShlBodyBOps (by decide), hcmD,
          show commProj [(0x93a#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · have hdropSplit : ws.drop 1 = (ws.take (m' + 2)).drop 1 ++ [wHi] := by
          apply List.ext_getElem (by simp [hwsL])
          intro i hi _
          simp only [List.getElem_drop]
          by_cases hlt : i < m' + 1
          · rw [List.getElem_append_left (by simp [hwsL]; lia), List.getElem_drop,
              List.getElem_take]
          · have hiEq : i = m' + 1 := by simp [hwsL] at hi; lia
            subst hiEq
            rw [List.getElem_append_right (by simp [hwsL])]
            simp [wHi, Nat.add_comm 1 (m' + 1)]
        have htake0 : (ws.take (m' + 2))[0]'(by simp [hwsL]) = ws[0]'(by lia) := List.getElem_take
        have htakeLast : (ws.take (m' + 2))[m' + 1]'(by simp [hwsL]) = wLo := List.getElem_take
        rw [htake0, htakeLast] at hsumPre
        rw [words32Nat_append, hosPreL, hdropSplit, words32Nat_append]
        have hdropL : ((ws.take (m' + 2)).drop 1).length = m' + 1 := by simp [hwsL]
        rw [hdropL]
        simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
        have hp : 2 ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hp, hcomb]
        exact shl30_rev_step_alg hsumPre

theorem c3_shift_left_30_mod_exec (c0 : CSt) (im0 : Imem) (pA mode ra : W32) (ws : L32)
    (hwsL : ws.length = 8)
    (hpc : c0.pc = 0x91c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = pA) (h7 : getSReg c0 .x7 = mode)
    (haLo : megaImageBytes 3 ≤ pA.toNat) (ha4 : pA.toNat % 4 = 0)
    (haHi : pA.toNat + 32 ≤ 0x1000) (haRd : readWords im0 pA 8 = ws) :
    let M : Nat := if mode = 0#32 then n256 else p256
    ∃ tr c1 im1 os,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (pA.toNat / 4) (pA.toNat / 4 + 8) ∧
      os.length = 8 ∧ readWords im1 pA 8 = os ∧
      words32Nat os % M = (2 ^ 30 * words32Nat ws) % M ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = mode ∧
      getSReg c1 .x8 = getSReg c0 .x8 ∧ getSReg c1 .x9 = getSReg c0 .x9 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  -- 1. Init (`0x91c..0x924`)
  have h7Loc : isLocalWordAddr (pA + 0x1c#32) := c3dm_addr_local pA 7 haLo ha4 (by lia)
  have h0Loc : isLocalWordAddr pA := by
    have h := c3dm_addr_local pA 0 haLo ha4 (by lia); simpa using h
  have h0Stk : isMegaStackWordAddr 3 pA := by
    have h := c3dm_addr_stack pA 0 haLo ha4 (by lia); simpa using h
  have hw7Rd : im0.readWord ((pA + 0x1c#32).extractLsb' 2 10) = ws[7]'(by lia) := by
    have h0 := readWords_getElem im0 pA 8 7 (by decide) (by lia)
    simp only [haRd] at h0; exact h0.symm
  let t0 := (ws[7]'(by lia)).ushiftRight 2
  have ht0Nat : t0.toNat = (ws[7]'(by lia)).toNat / 4 := by
    rw [show t0 = (ws[7]'(by lia)) >>> 2 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have ht0Int : t0.toInt = (t0.toNat : Int) := by
    rw [bv32_toInt_eq]
    have hlt : t0.toNat < 2 ^ 30 := by rw [ht0Nat]; have := (ws[7]'(by lia)).isLt; lia
    simp [show t0.toNat < 2 ^ 31 by lia]
  have ht0B : t0.toInt.natAbs ≤ 2 ^ 30 := by
    rw [ht0Int, ht0Nat]; have := (ws[7]'(by lia)).isLt; lia
  let rI := evalMegaBlock c3ShlInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 3 0x91c c3ShlInitOps cert_shlInit c0 im0 []
    hpc hnt hnp hld (by simp only [c3ShlInitOps, mpC, mp0, mpI, mpL, h10,
                i64w (0x1c : Int64) 0x1c#32, h7Loc, and_self])
  dsimp only at hblkI
  have hsh2 : (2 : Int64).toBitVec.toNat = 2 := rfl
  have hsh15 : (15 : Int64).toBitVec.toNat = 15 := rfl
  have hpcI : rI.1.pc = 0x924#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x5 = t0 ∧ getSReg rI.1 .x6 = 0x1c#32 ∧ getSReg rI.1 .x10 = pA := by
    simp only [rI, c3ShlInitOps, evC, ev0, exI, exL, eiA, eiSr,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c3dm_getSReg_x0,
        BitVec.zero_add, h10, i64w (0x1c : Int64) 0x1c#32, hw7Rd, hsh2, t0, and_self]
  have hfrI : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x15 → getSReg rI.1 r = getSReg c0 r :=
    fun r h5n h6n h15n => by
      simp only [rI, c3ShlInitOps, evC, ev0, exI, exL, getSReg_with_pc,
          getSReg_setSReg_ne _ h5n.symm, getSReg_setSReg_ne _ h6n.symm,
          getSReg_setSReg_ne _ h15n.symm]
  -- 2. Reverse loop (`0x924..0x93e`)
  obtain ⟨trL, cL, imL, osHi, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, hosHiL, hrdHi,
    hsumHi, hfrL⟩ :=
    c3_shl30_rev_loop_exec 7 (by decide) (by decide) rI.1 im0 pA ws hwsL hpcI hntI hnpI hld
      hregI.2.2 hregI.2.1 haLo ha4 haHi haRd
  -- 3. Word 0 shift (`0x93e..0x946`)
  have hw0Rd : imL.readWord (pA.extractLsb' 2 10) = ws[0]'(by lia) := by
    have hidx : (pA.extractLsb' 2 10).toNat = pA.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
    rw [hagL _ (Or.inl (by lia))]
    have h0 := readWords_getElem im0 pA 8 0 (by decide) (by lia)
    simp only [haRd, Nat.mul_zero, BitVec.add_zero] at h0; exact h0.symm
  let w0Sh := ((ws[0]'(by lia)) <<< 15) <<< 15
  have hw0ShNat : w0Sh.toNat = ((ws[0]'(by lia)).toNat % 4) * 2 ^ 30 := by
    dsimp only [w0Sh]; simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (ws[0]'(by lia)).isLt; lia
  let rW0 := evalMegaBlock c3ShlW0Ops cL imL []
  have hblkW0 := coreIoExec_of_megaBlock 3 4 0x93e c3ShlW0Ops cert_shlW0 cL imL []
    hpcL hntL hnpL hldL (by simp only [c3ShlW0Ops, mpC, mp0, mpI, mpL, mpS, exI, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq,
                ↓reduceIte,
                hfrL .x10 (by decide) (by decide) (by decide) (by decide),
                hregI.2.2, i64w (0 : Int64) 0#32, BitVec.add_zero, h0Loc, h0Stk,
                and_self])
  dsimp only at hblkW0
  let imS := imL.writeWord (pA.extractLsb' 2 10) w0Sh
  have himS : rW0.2.1 = imS := by
    simp only [rW0, c3ShlW0Ops, evC, ev0, exI, exL, exS, eiSl,
        getSReg_with_pc, getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw14,
        reduceCtorEq, ↓reduceIte,
        hfrL .x10 (by decide) (by decide) (by decide) (by decide), hregI.2.2,
        i64w (0 : Int64) 0#32, BitVec.add_zero, hw0Rd, hsh15, w0Sh, imS]
  have hagS : imemAgreeOutside imL imS (pA.toNat / 4) (pA.toNat / 4 + 1) :=
    imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
  have hldS : MegaImemLoaded 3 imS := megaImemLoaded_writeWord_stack hldL h0Stk
  have hpcW0 : rW0.1.pc = 0x946#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntW0 : rW0.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpW0 : rW0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have hfrW0 : ∀ r, r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → getSReg rW0.1 r = getSReg rI.1 r :=
    fun r h6n h13n h14n h15n => by
      simp only [rW0, c3ShlW0Ops, evC, ev0, exI, exL, exS, getSReg_with_pc,
          getSReg_setSReg_ne _ h14n.symm, hfrL r h6n h13n h14n h15n]
  let wsS := w0Sh :: osHi
  have hwsSL : wsS.length = 8 := by simp [wsS, hosHiL]
  have hrdS : readWords imS pA 8 = wsS := by
    rw [readWords_cons imS pA 7 (by lia)]
    have h0 : imS.readWord (pA.extractLsb' 2 10) = w0Sh := WordMem.readWord_writeWord_same ..
    have h1 : readWords imS (pA + 4#32) 7 = osHi :=
      (readWords_eq_of_agreeOutside hagS (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
        (Or.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia))).trans hrdHi
    rw [h0, h1]
  have hshlEq : (words32Nat wsS : Int) + t0.toInt * 2 ^ 256 = (2 ^ 30 * words32Nat ws : Int) := by
    have hws0 : ws = ws[0]'(by lia) :: ws.drop 1 := by
      cases ws with | nil => simp at hwsL | cons _ _ => rfl
    have hnat : words32Nat wsS + t0.toNat * 2 ^ 256 = 2 ^ 30 * words32Nat ws := by
      dsimp only [wsS]
      rw [words32Nat_cons, hw0ShNat, ht0Nat]
      conv => rhs; rw [hws0, words32Nat_cons]
      have h256 : 2 ^ 256 = 2 ^ 32 * 2 ^ (32 * 7) := by decide
      rw [h256]
      exact shl30_top_alg hsumHi
    rw [ht0Int]
    exact_mod_cast hnat
  have hagPre : imemAgreeOutside im0 imS (pA.toNat / 4) (pA.toNat / 4 + 8) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagL (by lia) (Nat.le_refl _))
      (imemAgreeOutside_mono hagS (Nat.le_refl _) (by lia))
  have hPreEx : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0) (fun c im => c = rW0.1 ∧ im = imS) :=
    ((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hexL.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkW0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himS ▸ h.2.1⟩))
  -- 4. Mode branch + fold + cond_adj_m (`0x946..0x96c`)
  have hbrM := coreIoExec_branch_tgt 3 0x946 1 .x7 .x0 22 4 0x95c#32 0x94a#32 cert_shlBrMode
    (by decide) (by decide) (by decide) rW0.1 imS hpcW0 hntW0 hnpW0 hldS
  have h7W0 : getSReg rW0.1 .x7 = mode := by
    rw [hfrW0 .x7 (by decide) (by decide) (by decide) (by decide),
      hfrI .x7 (by decide) (by decide) (by decide), h7]
  by_cases hmode0 : mode = 0#32
  · have hcF : branchCond 1 (getSReg rW0.1 .x7) (getSReg rW0.1 .x0) = false := by
      rw [h7W0, hmode0, c3dm_getSReg_x0]; rfl
    have hbrM' : CoreIoExec 3 [(0x946#32, .pure)] (fun c im => c = rW0.1 ∧ im = imS)
        (fun c im => c = { rW0.1 with pc := 0x94a#32 } ∧ im = imS ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrM
    have hjF := coreIoExec_jal_tgt 3 0x94a .x26 (-358) 4 0x7e4#32 0x94e#32 cert_shlJFoldN
      (by decide) (by decide) (by decide) { rW0.1 with pc := 0x94a#32 } imS rfl hntW0 hnpW0 hldS
    let cJF := { setSReg { rW0.1 with pc := 0x94a#32 } .x26 0x94e#32 with pc := 0x7e4#32 }
    obtain ⟨trF, cF, imF, osF, tF, hcmF, hexF, hpcF, hntF, hnpF, hldF, hagF, hosFL, hrdF,
      h10F, h5F, htFB, hfoldEq, hloF, hhiF, h1F, h2F, h7F, h8F, h9F, _⟩ :=
      c3_fold_n_exec cJF imS pA t0 0x94e#32 wsS hwsSL ht0B rfl
        (by simp only [cJF, setSReg_trapped, hntW0]) (by simp only [cJF, setSReg_pendingWb, hnpW0])
        hldS (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrW0 .x10 (by decide) (by decide) (by decide) (by decide), hregI.2.2])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrW0 .x5 (by decide) (by decide) (by decide) (by decide), hregI.1])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        haLo ha4 haHi hrdS
    let rLN := evalMegaBlock c3ShlLdNOps cF imF []
    have hblkLN := coreIoExec_of_megaBlock 3 2 0x94e c3ShlLdNOps cert_shlLdN cF imF []
      hpcF hntF hnpF hldF (by simp [c3ShlLdNOps, mpC, mp0, mpI])
    dsimp only at hblkLN
    have hpcLN : rLN.1.pc = 0x956#32 := by rw [evalMegaBlock_pc, hpcF]; decide
    have hntLN : rLN.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
    have hnpLN : rLN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
    have h12LN : getSReg rLN.1 .x12 = 0xa90#32 := by
      simp only [rLN, c3ShlLdNOps, evC, ev0, exI, eiA, eiU, getSReg_with_pc,
          getSReg_setSReg_same _ hw12, hpcF, i64w (0 : Int64) 0#32,
          i64w (322 : Int64) 322#32]; decide
    have hfrLN : ∀ r, r ≠ .x12 → getSReg rLN.1 r = getSReg cF r := fun r h12n => by
      simp only [rLN, c3ShlLdNOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ h12n.symm]
    have hjA := coreIoExec_jal_tgt 3 0x956 .x26 (-134) 4 0x8d0#32 0x95a#32 cert_shlJAdjN
      (by decide) (by decide) (by decide) rLN.1 imF hpcLN hntLN hnpLN hldF
    let cJA := { setSReg rLN.1 .x26 0x95a#32 with pc := 0x8d0#32 }
    have hNrd : readWords imF 0xa90#32 8 = constNWords := c3_rodata_const_N hldF
    obtain ⟨trA, cA, imEnd, os, hcmA, hexA, hpcA, hntA, hnpA, hldEnd, hagA, hosL, hrdA,
      hmodA, h1A, h2A, h7A, h8A, h9A, _, _⟩ :=
      c3_cond_adj_m_exec cJA imF pA 0xa90#32 tF 0x95a#32 osF constNWords hosFL (by decide)
        htFB (by rw [words32Nat_constN]; decide) (by rw [words32Nat_constN]; decide) ⟨hloF, hhiF⟩
        rfl (by simp only [cJA, setSReg_trapped, hntLN])
        (by simp only [cJA, setSReg_pendingWb, hnpLN]) hldF
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLN .x10 (by decide), h10F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          h12LN])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLN .x5 (by decide), h5F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        haLo ha4 haHi hrdF (by decide) (by decide) hNrd
        (Or.inr (Nat.le_trans (by decide : (0xa90#32).toNat + 32 ≤ megaImageBytes 3) haLo))
    have h1A' : getSReg cA .x1 = ra := by
      rw [h1A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
        ↓reduceIte, hfrLN .x1 (by decide), h1F, cJF,
        hfrW0 .x1 (by decide) (by decide) (by decide) (by decide),
        hfrI .x1 (by decide) (by decide) (by decide), hra]
    have hret := coreIoExec_jalr 3 0x95a .x1 cert_shlRetN cA imEnd hpcA hntA hnpA hldEnd
      (by rw [h1A']; exact hraEv)
    have hret' : CoreIoExec 3 [(0x95a#32, .pure)] (fun c im => c = cA ∧ im = imEnd)
        (fun c im => c = { cA with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1A'] using hret
    refine ⟨_, { cA with pc := ra }, imEnd, os, ?_,
      ((((((hPreEx.trans (hbrM'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntA, hnpA, hldEnd, imemAgreeOutside_trans (imemAgreeOutside_trans hagPre hagF) hagA,
      hosL, hrdA, ?_,
      by rw [getSReg_with_pc, h2A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x2 (by decide), h2F, cJF,
           hfrW0 .x2 (by decide) (by decide) (by decide) (by decide),
           hfrI .x2 (by decide) (by decide) (by decide)],
      by rw [getSReg_with_pc, h7A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x7 (by decide), h7F, cJF, h7W0],
      by rw [getSReg_with_pc, h8A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x8 (by decide), h8F, cJF,
           hfrW0 .x8 (by decide) (by decide) (by decide) (by decide),
           hfrI .x8 (by decide) (by decide) (by decide)],
      by rw [getSReg_with_pc, h9A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLN .x9 (by decide), h9F, cJF,
           hfrW0 .x9 (by decide) (by decide) (by decide) (by decide),
           hfrI .x9 (by decide) (by decide) (by decide)]⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3ShlInitOps (by decide), hcmL,
        c3_commProj_evalMegaBlock_free c3ShlW0Ops (by decide),
        show commProj [(0x946#32, .pure)] = [] from rfl,
        show commProj [(0x94a#32, .pure)] = [] from rfl, hcmF,
        c3_commProj_evalMegaBlock_free c3ShlLdNOps (by decide),
        show commProj [(0x956#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x95a#32, .pure)] = [] from rfl, List.nil_append]
    · simp only [hmode0, ↓reduceIte]
      rw [words32Nat_constN] at hmodA
      have hz : ((words32Nat os % n256 : Nat) : Int) =
        ((2 ^ 30 * words32Nat ws % n256 : Nat) : Int) := by
        rw [Int.natCast_emod, Int.natCast_emod, hmodA, hfoldEq]
        have h1 : (words32Nat wsS : Int) + t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) =
            ((words32Nat wsS : Int) + t0.toInt * 2 ^ 256) + (-t0.toInt) * (n256 : Int) := by
          rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]
        rw [h1, Int.add_mul_emod_self_right, hshlEq]
        simp only [Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      exact Int.ofNat.inj hz
  · have hcT : branchCond 1 (getSReg rW0.1 .x7) (getSReg rW0.1 .x0) = true := by
      rw [h7W0, c3dm_getSReg_x0]; simp only [branchCond, bne_iff_ne]; exact hmode0
    have hbrM' : CoreIoExec 3 [(0x946#32, .pure)] (fun c im => c = rW0.1 ∧ im = imS)
        (fun c im => c = { rW0.1 with pc := 0x95c#32 } ∧ im = imS ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrM
    have hjF := coreIoExec_jal_tgt 3 0x95c .x26 (-224) 4 0x87c#32 0x960#32 cert_shlJFoldP
      (by decide) (by decide) (by decide) { rW0.1 with pc := 0x95c#32 } imS rfl hntW0 hnpW0 hldS
    let cJF := { setSReg { rW0.1 with pc := 0x95c#32 } .x26 0x960#32 with pc := 0x87c#32 }
    obtain ⟨trF, cF, imF, osF, tF, hcmF, hexF, hpcF, hntF, hnpF, hldF, hagF, hosFL, hrdF,
      h10F, h5F, htFB, hfoldEq, hloF, hhiF, h1F, h2F, h7F, h8F, h9F, _⟩ :=
      c3_fold_p_exec cJF imS pA t0 0x960#32 wsS hwsSL ht0B rfl
        (by simp only [cJF, setSReg_trapped, hntW0]) (by simp only [cJF, setSReg_pendingWb, hnpW0])
        hldS (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrW0 .x10 (by decide) (by decide) (by decide) (by decide), hregI.2.2])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
          ↓reduceIte, hfrW0 .x5 (by decide) (by decide) (by decide) (by decide), hregI.1])
        (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        haLo ha4 haHi hrdS
    let rLP := evalMegaBlock c3ShlLdPOps cF imF []
    have hblkLP := coreIoExec_of_megaBlock 3 2 0x960 c3ShlLdPOps cert_shlLdP cF imF []
      hpcF hntF hnpF hldF (by simp [c3ShlLdPOps, mpC, mp0, mpI])
    dsimp only at hblkLP
    have hpcLP : rLP.1.pc = 0x968#32 := by rw [evalMegaBlock_pc, hpcF]; decide
    have hntLP : rLP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF
    have hnpLP : rLP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF
    have h12LP : getSReg rLP.1 .x12 = 0xa70#32 := by
      simp only [rLP, c3ShlLdPOps, evC, ev0, exI, eiA, eiU, getSReg_with_pc,
          getSReg_setSReg_same _ hw12, hpcF, i64w (0 : Int64) 0#32,
          i64w (272 : Int64) 272#32]; decide
    have hfrLP : ∀ r, r ≠ .x12 → getSReg rLP.1 r = getSReg cF r := fun r h12n => by
      simp only [rLP, c3ShlLdPOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ h12n.symm]
    have hjA := coreIoExec_jal_tgt 3 0x968 .x26 (-152) 4 0x8d0#32 0x96c#32 cert_shlJAdjP
      (by decide) (by decide) (by decide) rLP.1 imF hpcLP hntLP hnpLP hldF
    let cJA := { setSReg rLP.1 .x26 0x96c#32 with pc := 0x8d0#32 }
    have hPrd : readWords imF 0xa70#32 8 = constPWords := c3_rodata_const_P hldF
    obtain ⟨trA, cA, imEnd, os, hcmA, hexA, hpcA, hntA, hnpA, hldEnd, hagA, hosL, hrdA,
      hmodA, h1A, h2A, h7A, h8A, h9A, _, _⟩ :=
      c3_cond_adj_m_exec cJA imF pA 0xa70#32 tF 0x96c#32 osF constPWords hosFL (by decide)
        htFB (by rw [words32Nat_constP]; decide) (by rw [words32Nat_constP]; decide) ⟨hloF, hhiF⟩
        rfl (by simp only [cJA, setSReg_trapped, hntLP])
        (by simp only [cJA, setSReg_pendingWb, hnpLP]) hldF
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLP .x10 (by decide), h10F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          h12LP])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
          hfrLP .x5 (by decide), h5F])
        (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw26]) (by decide)
        haLo ha4 haHi hrdF (by decide) (by decide) hPrd
        (Or.inr (Nat.le_trans (by decide : (0xa70#32).toNat + 32 ≤ megaImageBytes 3) haLo))
    have h1A' : getSReg cA .x1 = ra := by
      rw [h1A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26, reduceCtorEq,
        ↓reduceIte, hfrLP .x1 (by decide), h1F, cJF,
        hfrW0 .x1 (by decide) (by decide) (by decide) (by decide),
        hfrI .x1 (by decide) (by decide) (by decide), hra]
    have hret := coreIoExec_jalr 3 0x96c .x1 cert_shlRetP cA imEnd hpcA hntA hnpA hldEnd
      (by rw [h1A']; exact hraEv)
    have hret' : CoreIoExec 3 [(0x96c#32, .pure)] (fun c im => c = cA ∧ im = imEnd)
        (fun c im => c = { cA with pc := ra } ∧ im = imEnd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [h1A'] using hret
    refine ⟨_, { cA with pc := ra }, imEnd, os, ?_,
      ((((((hPreEx.trans (hbrM'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      rfl, hntA, hnpA, hldEnd, imemAgreeOutside_trans (imemAgreeOutside_trans hagPre hagF) hagA,
      hosL, hrdA, ?_,
      by rw [getSReg_with_pc, h2A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x2 (by decide), h2F, cJF,
           hfrW0 .x2 (by decide) (by decide) (by decide) (by decide),
           hfrI .x2 (by decide) (by decide) (by decide)],
      by rw [getSReg_with_pc, h7A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x7 (by decide), h7F, cJF, h7W0],
      by rw [getSReg_with_pc, h8A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x8 (by decide), h8F, cJF,
           hfrW0 .x8 (by decide) (by decide) (by decide) (by decide),
           hfrI .x8 (by decide) (by decide) (by decide)],
      by rw [getSReg_with_pc, h9A]; simp only [cJA, getSReg_with_pc, getSReg_setSReg_ite _ hw26,
           reduceCtorEq, ↓reduceIte, hfrLP .x9 (by decide), h9F, cJF,
           hfrW0 .x9 (by decide) (by decide) (by decide) (by decide),
           hfrI .x9 (by decide) (by decide) (by decide)]⟩
    · simp only [commProj_append,
        c3_commProj_evalMegaBlock_free c3ShlInitOps (by decide), hcmL,
        c3_commProj_evalMegaBlock_free c3ShlW0Ops (by decide),
        show commProj [(0x946#32, .pure)] = [] from rfl,
        show commProj [(0x95c#32, .pure)] = [] from rfl, hcmF,
        c3_commProj_evalMegaBlock_free c3ShlLdPOps (by decide),
        show commProj [(0x968#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0x96c#32, .pure)] = [] from rfl, List.nil_append]
    · simp only [hmode0, ↓reduceIte]
      rw [words32Nat_constP] at hmodA
      have hz : ((words32Nat os % p256 : Nat) : Int) =
        ((2 ^ 30 * words32Nat ws % p256 : Nat) : Int) := by
        rw [Int.natCast_emod, Int.natCast_emod, hmodA, hfoldEq]
        have h1 : (words32Nat wsS : Int) + t0.toInt * ((2 ^ 256 : Int) - (p256 : Int)) =
            ((words32Nat wsS : Int) + t0.toInt * 2 ^ 256) + (-t0.toInt) * (p256 : Int) := by
          rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]
        rw [h1, Int.add_mul_emod_self_right, hshlEq]
        simp only [Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      exact Int.ofNat.inj hz

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
