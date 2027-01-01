/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3InvRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlaveRun

/-!
# Core 3 Full End-to-End Driver (`P256.Verify4Bio.Core3Driver`)

Complete `CoreIoExec 3` proof of `p256_verify_mega_c3.S` from reset (`pc = 0x0000`) through
Phase 0A (`s⁻¹ mod n256`, `u1`, `u2`), Phase 0B (`zFinal⁻¹ * 2^600 mod p256`), and Phase 1
Pair-B Slave loop (`fe_mul_2c_slave` & `fe_mul_2c_nodisp_slave`) to clean `.hword 0x0000`
halt (`pc = 0x0a68`).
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
private theorem mpP {cid d f c p} :
    MegaMiniPre cid (.fifoPop d f) c p = (p ≠ []) := rfl
private theorem mpF {cid f b o c p} :
    MegaMiniPre cid (.swFifo f b o) c p =
      (p ≠ [] ∧ isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32)) := rfl
private theorem mpE {cid r c p} : MegaMiniPre cid (.evSet r) c p = True := rfl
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
private theorem exF {f b o sz c im p} :
    execMegaMini (.swFifo f b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (p.headD 0#32),
       p.tail, .fifoPop f (p.headD 0#32)) := rfl
private theorem exE {r sz c im p} :
    execMegaMini (.evSet r) sz c im p =
      ({ c with pc := c.pc + w32 sz }, im, p, .evSet ((getSReg c r).extractLsb' 0 24)) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiL {pc a v} :
    evalMegaImmOp pc .lui a v = ((v.toBitVec.setWidth 32) <<< 12) := rfl


/-! ## 1. Pure Core 3 Input Bundle & Communication Specification -/

inductive C3P1Cmd where
  | dbl (d0 d1 x1 z1Hi : L32)
  | maddCont (cmd : W32) (w2a w2b w3a w3b w4a w4b w5a w5b w6a w6b : L32)
  | maddDbl (cmd : W32) (w2a w2b w3a w3b d0 d1 x1 z1Hi : L32)
  | maddInf (cmd status : W32) (w2a w2b w3a w3b : L32)

def C3P1Cmd.valid : C3P1Cmd → Prop
  | .dbl d0 d1 x1 z1Hi =>
    d0.length = 8 ∧ d1.length = 8 ∧ x1.length = 8 ∧ z1Hi.length = 5
  | .maddCont cmd w2a w2b w3a w3b w4a w4b w5a w5b w6a w6b =>
    cmd ≠ 0#32 ∧ cmd ≠ 1#32 ∧
    w2a.length = 5 ∧ w2b.length = 8 ∧ w3a.length = 5 ∧ w3b.length = 8 ∧
    w4a.length = 5 ∧ w4b.length = 8 ∧ w5a.length = 5 ∧ w5b.length = 8 ∧
    w6a.length = 5 ∧ w6b.length = 8
  | .maddDbl cmd w2a w2b w3a w3b d0 d1 x1 z1Hi =>
    cmd ≠ 0#32 ∧ cmd ≠ 1#32 ∧
    w2a.length = 5 ∧ w2b.length = 8 ∧ w3a.length = 5 ∧ w3b.length = 8 ∧
    d0.length = 8 ∧ d1.length = 8 ∧ x1.length = 8 ∧ z1Hi.length = 5
  | .maddInf cmd status w2a w2b w3a w3b =>
    cmd ≠ 0#32 ∧ cmd ≠ 1#32 ∧ status ≠ 0#32 ∧ status ≠ 1#32 ∧
    w2a.length = 5 ∧ w2b.length = 8 ∧ w3a.length = 5 ∧ w3b.length = 8

noncomputable def c3DblBodyComm (d0 d1 x1 z1Hi : L32) : List BioIoOp :=
  d0.map (.fifoPop 1) ++ [.evSet 0x200#24] ++
  (slaveProdWords (d0.drop 3) d0).map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24] ++
  c3MulDrainComm (d1.drop 3) x1 ++
  c3MulDrainComm (d1.drop 3) d1 ++
  z1Hi.map (.fifoPop 1) ++ [.evSet 0x200#24] ++
  (slaveProdWords z1Hi d0).map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24]

noncomputable def c3P1LoopComm : List C3P1Cmd → List BioIoOp
  | [] => [.fifoPop 1 0#32, .evSet 0x20#24, .halt]
  | .dbl d0 d1 x1 z1Hi :: rest =>
    [.fifoPop 1 1#32] ++ c3DblBodyComm d0 d1 x1 z1Hi ++ c3P1LoopComm rest
  | .maddCont cmd w2a w2b w3a w3b w4a w4b w5a w5b w6a w6b :: rest =>
    [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
    [.fifoPop 1 0#32] ++ c3MulDrainComm w4a w4b ++ c3MulDrainComm w5a w5b ++
    c3MulDrainComm w6a w6b ++ c3P1LoopComm rest
  | .maddDbl cmd w2a w2b w3a w3b d0 d1 x1 z1Hi :: rest =>
    [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
    [.fifoPop 1 1#32] ++ c3DblBodyComm d0 d1 x1 z1Hi ++ c3P1LoopComm rest
  | .maddInf cmd status w2a w2b w3a w3b :: rest =>
    [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
    [.fifoPop 1 status] ++ c3P1LoopComm rest

/-- Unique canonical `dP < p256` with `(dP * z) % p256 = 2^600 % p256`. -/
theorem c3_dP_unique {z d1 d2 : Nat} (_hz1 : 1 ≤ z) (_hzp : z < p256)
    (hd1 : d1 < p256) (hd2 : d2 < p256)
    (hm1 : (d1 * z) % p256 = 2 ^ 600 % p256) (hm2 : (d2 * z) % p256 = 2 ^ 600 % p256) :
    d1 = d2 := by
  have h1 := invVar_modP_spec (zMont := z) (d := d1) hm1
  have hinv : ∃ inv : Fin p256, toFp z * inv = 1 := by
    refine ⟨toFp p256RInv * toFp (fromMont (montMul d1 (words32Nat constInv2PR3Words))), ?_⟩
    have hz : toFp (fromMont z) = toFp z * toFp p256RInv := by
      apply Fin.ext; simp [toFp, fromMont, Fin.val_mul, Nat.mul_mod]
    rw [hz] at h1
    calc toFp z * (toFp p256RInv * _)
        = toFp z * toFp p256RInv * _ := by grobner
      _ = 1 := h1
  rcases hinv with ⟨inv, hinv⟩
  have hfin : toFp d1 * toFp z = toFp d2 * toFp z := by
    apply Fin.ext
    simp only [toFp, Fin.val_mul, ← Nat.mul_mod, hm1, hm2]
  have heq : toFp d1 = toFp d2 := by
    calc toFp d1 = toFp d1 * (toFp z * inv) := by rw [hinv]; grobner
      _ = (toFp d1 * toFp z) * inv := by grobner
      _ = (toFp d2 * toFp z) * inv := by rw [hfin]
      _ = toFp d2 * (toFp z * inv) := by grobner
      _ = toFp d2 := by rw [hinv]; grobner
  have hv := congrArg Fin.val heq
  simp only [toFp, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hv
  exact hv

structure C3RunData where
  okBasic : W32
  s : L32
  r : L32
  zMod : L32
  okCurve : W32
  zFinal : L32
  dP : L32
  cmds : List C3P1Cmd

def C3RunData.valid (d : C3RunData) : Prop :=
  (d.okBasic ≠ 0#32 →
    d.s.length = 8 ∧ 1 ≤ words32Nat d.s ∧ words32Nat d.s < n256 ∧
    d.r.length = 8 ∧ words32Nat d.r < n256 ∧
    d.zMod.length = 8 ∧ words32Nat d.zMod < n256 ∧
    (d.okCurve ≠ 0#32 →
      d.zFinal.length = 8 ∧ 1 ≤ words32Nat d.zFinal ∧ words32Nat d.zFinal < p256 ∧
      d.dP.length = 8 ∧ words32Nat d.dP < p256 ∧
      (words32Nat d.dP * words32Nat d.zFinal) % p256 = 2 ^ 600 % p256 ∧
      ∀ c ∈ d.cmds, c.valid))

noncomputable def c3MainComm (d : C3RunData) : List BioIoOp :=
  let hdr := [.evWait 4#32, .fifoPop 1 d.okBasic]
  if d.okBasic = 0#32 then
    hdr ++ [.evSet 0x20#24, .halt]
  else
    let sInv := ordInvChain (words32Nat d.s)
    let u1 := natToWords32 8 (ordMul (words32Nat d.zMod) sInv)
    let u2 := natToWords32 8 (ordMul (words32Nat d.r) sInv)
    let p0a :=
      d.s.map (.fifoPop 1) ++ d.r.map (.fifoPop 1) ++ d.zMod.map (.fifoPop 1) ++
      [.evSet 0x200#24] ++ u1.map (.fifoPush 1) ++ u2.map (.fifoPush 1) ++
      [.evWait 0x100#32, .evClr 0x100#24, .fifoPop 1 d.okCurve]
    if d.okCurve = 0#32 then
      hdr ++ p0a ++ [.evSet 0x20#24, .halt]
    else
      let p0b :=
        d.zFinal.map (.fifoPop 1) ++ [.evSet 0x200#24] ++
        d.dP.map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24]
      hdr ++ p0a ++ p0b ++ c3P1LoopComm d.cmds

/-! ## 2. Startup Certs & `x13`-Existential Lifting Helpers -/

private theorem c3d_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3d_setSReg_x13_self (c : CSt) : setSReg c .x13 (getSReg c .x13) = c := by
  cases c; rfl

private theorem c3d_setSReg_x13_ow (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c; rfl

private theorem c3d_setSReg_x13_comm (c : CSt) (r : Reg) (v1 v2 : W32) (hr : r ≠ .x13) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> try exact absurd rfl hr
  all_goals rfl

private theorem c3d_to_x13 {c c0 : CSt} (h : c = c0) : ∃ v, c = setSReg c0 .x13 v :=
  ⟨getSReg c0 .x13, h.trans (c3d_setSReg_x13_self c0).symm⟩

private theorem c3d_br_drop {pc : W32} {c0 c1 : CSt} {im0 : Imem}
    (h : CoreIoExec 3 [(pc, .pure)] (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 3 im)) :
    CoreIoExec 3 [(pc, .pure)] (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im0) :=
  h.conseq (fun _ _ hp => hp) (fun _ _ hp => ⟨hp.1, hp.2.1⟩)

private noncomputable def c3StartOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x000, .imm .lui .x2 .x0 1, 4)]
private theorem cert_c3Start : decodeMegaBlock 3 0x000 1 = some c3StartOps := by decide
private theorem cert_c3StartJ : checkJalAt 3 0x004 .x0 2476 4 = true := by decide

private theorem c3_jal_x13 (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) (tgt nextPc : W32)
    (hchk : checkJalAt 3 pc rd ofs sz = true)
    (htgt : w32 pc + ofs.toBitVec.setWidth 32 = tgt)
    (hnext : w32 pc + w32 sz = nextPc) (htgtEv : tgt &&& ~~~1#32 = tgt)
    (hrd : rd ≠ .x13) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    CoreIoExec 3 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg { setSReg c0 rd nextPc with pc := tgt } .x13 v) ∧ im = im0) :=
        by
  apply CoreIoExec.elim_x13
  intro v
  have h := coreIoExec_jal_tgt 3 pc rd ofs sz tgt nextPc hchk hnext htgt htgtEv
    (setSReg c0 .x13 v) im0 (by rw [setSReg_pc]; exact hpc)
    (by rw [setSReg_trapped]; exact hnt) (by rw [setSReg_pendingWb]; exact hnp) hld
  exact h.conseq (fun _ _ hp => hp) fun c im ⟨hc, him, _⟩ =>
    ⟨⟨v, by rw [hc, c3d_setSReg_x13_comm c0 rd v nextPc hrd]; rfl⟩, him⟩

private theorem c3_pop1_x13 (pc : Nat) (val nextPc : W32)
    (hchk : decodeMegaBlock 3 pc 1 = some [(pc, .fifoPop .x13 1, 2)])
    (hnext : w32 pc + 2#32 = nextPc) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    CoreIoExec 3 [(w32 pc, .fifoPop 1 val)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = { setSReg c0 .x13 val with pc := nextPc } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 3 im) := by
  apply CoreIoExec.elim_x13
  intro v
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .fifoPop .x13 1, 2)]
  have h := coreIoExec_of_megaBlock 3 1 pc ops hchk (setSReg c0 .x13 v) im0 [val]
    (by rw [setSReg_pc]; exact hpc) (by rw [setSReg_trapped]; exact hnt)
    (by rw [setSReg_pendingWb]; exact hnp) hld (by simp [ops, mpC, mp0, mpP])
  dsimp only [ops, evalMegaBlock, execMegaMini, List.headD] at h
  rw [setSReg_pc, hpc, hnext, c3d_setSReg_x13_ow] at h
  exact h

private theorem cert_c3MDrPro :
    decodeMegaBlock 3 0x984 1 = some [(0x984, .sw .x1 .x2 88, 2)] := by decide
private theorem cert_c3MDrMul : checkJalAt 3 0x986 .x1 (c3RelI64 0x8 0x986) 4 = true := by decide
private theorem cert_c3MDrWt : checkJalAt 3 0x98a .x1 (c3RelI64 0x970 0x98a) 2 = true := by decide
private theorem cert_c3MDrEpi :
    decodeMegaBlock 3 0x98c 1 = some [(0x98c, .lw .x1 .x2 88, 2)] := by decide
private theorem cert_c3MDrRet : checkJalrAt 3 0x98e .x1 = true := by decide

private theorem c3_mul_drain_x13_exec (c0 : CSt) (im0 : Imem) (sp0 ra : W32) (aHi b : L32)
    (haL : aHi.length = 5) (hbL : b.length = 8)
    (hspLo : megaImageBytes 3 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 92 ≤ 0x1000)
    (hpc : c0.pc = 0x984#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c3MulDrainComm aHi b ∧
      CoreIoExec 3 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        w.toNat ≠ (sp0.toNat + 88) / 4 → im1.readWord w = im0.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h88N : (sp0 + 88#32).toNat = sp0.toNat + 88 := w32_add_nat_eq sp0 88 (by lia)
  have h88S : isMegaStackWordAddr 3 (sp0 + 88#32) := ⟨by lia, by lia, by lia⟩
  have h88L : isLocalWordAddr (sp0 + 88#32) := isMegaStackWordAddr_local h88S
  let imP := im0.writeWord ((sp0 + 88#32).extractLsb' 2 10) ra
  have hldP : MegaImemLoaded 3 imP := megaImemLoaded_writeWord_stack hld h88S
  have hagP : imemAgreeOutside im0 imP ((sp0.toNat + 88) / 4) ((sp0.toNat + 88) / 4 + 1) :=
    imemAgreeOutside_writeWord_addr (a := sp0 + 88#32) (by lia) (by lia) (by lia)
  let cJM := { setSReg c0 .x1 0x98a#32 with pc := 0x8#32 }
  have hpreJM : CoreIoExec 3 [(0x984#32, .pure), (0x986#32, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJM .x13 v) ∧ im = imP) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg c0 .x13 v
    have hspv : getSReg cv .x2 = sp0 := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp]
    have hrav : getSReg cv .x1 = ra := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hra]
    let proOps : List (Nat × MegaMiniOp × Nat) := [(0x984, .sw .x1 .x2 88, 2)]
    have h1 := coreIoExec_of_megaBlock 3 1 0x984 proOps cert_c3MDrPro cv im0 []
      (by rw [setSReg_pc]; exact hpc) (by rw [setSReg_trapped]; exact hnt)
      (by rw [setSReg_pendingWb]; exact hnp) hld
      (by simp only [proOps, mpC, mp0,
              mpS, hspv,
              i64w (88 : Int64) 88#32, h88S, and_self])
    dsimp only [proOps, evalMegaBlock, execMegaMini] at h1
    have hpc2 : cv.pc + 2#32 = 0x986#32 := by rw [setSReg_pc, hpc]; decide
    rw [hpc2, hspv, hrav, i64w (88 : Int64) 88#32] at h1
    have h2 := coreIoExec_jal_tgt 3 0x986 .x1 (c3RelI64 0x8 0x986) 4 0x8#32 0x98a#32 cert_c3MDrMul
      (by decide) (by decide) (by decide) { cv with pc := 0x986#32 } imP rfl
      (by rw [setSReg_trapped]; exact hnt) (by rw [setSReg_pendingWb]; exact hnp) hldP
    exact (h1.trans (h2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun _ _ h => h) fun c im ⟨hc, him, _⟩ =>
        ⟨⟨v, by rw [hc]; dsimp only [cJM, cv]; cases c0; rfl⟩, him⟩
  obtain ⟨trM, cM, im1, hcmM, hexM, hpcM, hntM, hnpM, hld1, hag1, _, hspM⟩ :=
    fe_mul_2c_slave_x13_exec false cJM imP aHi b sp0 0x98a#32 haL hbL rfl
      (by simp only [cJM, setSReg_trapped, hnt]) (by simp only [cJM, setSReg_pendingWb, hnp]) hldP
      (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hsp])
      (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      hspLo hsp4 (by lia) (by decide)
  have hjW := coreIoExec_jal_tgt 3 0x98a .x1 (c3RelI64 0x970 0x98a) 2 0x970#32 0x98c#32 cert_c3MDrWt
    (by decide) (by decide) (by decide) cM im1 hpcM hntM hnpM hld1
  let cJW := { setSReg cM .x1 0x98c#32 with pc := 0x970#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c3_wait_c2_exec cJW im1 0x98c#32 rfl (by simp only [cJW, setSReg_trapped, hntM])
      (by simp only [cJW, setSReg_pendingWb, hnpM]) hld1
      (by simp only [cJW, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW : getSReg cW .x2 = sp0 := by
    rw [hfrW .x2 (by decide) (by decide)]
    simp only [cJW, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspM]
  have hra1 : im1.readWord ((sp0 + 88#32).extractLsb' 2 10) = ra := by
    have hidx : ((sp0 + 88#32).extractLsb' 2 10).toNat = (sp0.toNat + 88) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, h88N, Nat.shiftRight_eq_div_pow]; lia
    rw [hag1 _ (Or.inr (by lia))]
    exact WordMem.readWord_writeWord_same ..
  let cEnd := { setSReg cW .x1 ra with pc := ra }
  have hepiRet : CoreIoExec 3 [(0x98c#32, .pure), (0x98e#32, .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im1)
      (fun c im => (∃ v, c = setSReg cEnd .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg cW .x13 v
    have hspv : getSReg cv .x2 = sp0 := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW]
    let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x98c, .lw .x1 .x2 88, 2)]
    have h1 := coreIoExec_of_megaBlock 3 1 0x98c epiOps cert_c3MDrEpi cv im1 []
      (by simp only [cv, setSReg_pc, hpcW]) (by simp only [cv, setSReg_trapped, hntW])
      (by simp only [cv, setSReg_pendingWb, hnpW]) hld1
      (by simp only [epiOps, mpC, mp0,
              mpL, hspv,
              i64w (88 : Int64) 88#32, h88L, and_self])
    dsimp only [epiOps, evalMegaBlock, execMegaMini] at h1
    have hpc2 : cv.pc + 2#32 = 0x98e#32 := by simp only [cv, setSReg_pc, hpcW]; decide
    rw [hpc2, hspv, i64w (88 : Int64) 88#32, hra1] at h1
    let cv2 := { setSReg cv .x1 ra with pc := 0x98e#32 }
    have hrt := coreIoExec_jalr 3 0x98e .x1 cert_c3MDrRet cv2 im1 rfl
      (by simp only [cv2, cv, setSReg_trapped, hntW])
      (by simp only [cv2, cv, setSReg_pendingWb, hnpW]) hld1
      (by simp only [cv2, getSReg_with_pc, getSReg_setSReg_same _ hw1]; exact hraEv)
    exact (h1.trans (hrt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun _ _ h => h) fun c im ⟨hc, him, _⟩ =>
        ⟨⟨v, by rw [hc]; dsimp only [cEnd, cv2, cv]
                rw [getSReg_with_pc, getSReg_setSReg_same _ hw1,
                  c3d_setSReg_x13_comm cW .x1 v ra (by decide)]
                rfl⟩, him⟩
  refine ⟨_, cEnd, im1, ?_,
    (((hpreJM.trans (hexM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjW.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexW).trans hepiRet,
    rfl, by simp only [cEnd, setSReg_trapped, hntW], by simp only [cEnd, setSReg_pendingWb, hnpW],
      hld1,
    by simp only [cEnd, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspW],
    fun w hw1 hw2 => by rw [hag1 w hw1, hagP w (by lia)]⟩
  simp only [commProj_append, show commProj [(0x984#32, .pure), (0x986#32, .pure)] = [] from rfl,
    hcmM, show commProj [(0x98a#32, .pure)] = [] from rfl, hcmW,
    show commProj [(0x98c#32, .pure), (0x98e#32, .pure)] = [] from rfl,
    slaveFid, slaveAck, Bool.false_eq_true, ↓reduceIte, c3MulDrainComm,
    List.nil_append, List.append_nil, List.append_assoc]

/-! ## 3. Phase-1 Loop (`0xa08..0xa68`) & Full Driver `c3_main_exec` (`0x000..0xa68`) -/

private noncomputable def c3Done32Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa60, .imm .addi .x13 .x0 32, 4), (0xa64, .evSet .x13, 2),
   (0xa66, .imm .addi .x2 .x2 32, 2)]
private noncomputable def c3Done64Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa5e, .imm .addi .x2 .x2 64, 2)]
private noncomputable def c3P1PopCmdOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa08, .fifoPop .x13 1, 2)]
private noncomputable def c3P1Li1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa0c, .imm .addi .x14 .x0 1, 2)]
private noncomputable def c3P1PopStatOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa16, .fifoPop .x13 1, 2), (0xa18, .imm .addi .x14 .x0 1, 2)]
private noncomputable def c3DblPopD0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa28, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3DblW1PrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa2e, .bin .add .x11 .x0 .x2, 2), (0xa30, .bin .add .x12 .x0 .x2, 2)]
private noncomputable def c3DblPopZ1HiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa3c, .swFifo 1 .x2 44, 4), (0xa40, .swFifo 1 .x2 48, 4),
   (0xa44, .swFifo 1 .x2 52, 4), (0xa48, .swFifo 1 .x2 56, 4),
   (0xa4c, .swFifo 1 .x2 60, 4)]
private noncomputable def c3DblW4PrepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa52, .imm .addi .x11 .x2 32, 2), (0xa54, .bin .add .x12 .x0 .x2, 2)]

private theorem cert_c3Done32 : decodeMegaBlock 3 0xa60 3 = some c3Done32Ops := by decide
private theorem cert_c3Halt : checkHaltAt 3 0xa68 = true := by decide
private theorem cert_c3Done64 : decodeMegaBlock 3 0xa5e 1 = some c3Done64Ops := by decide
private theorem cert_c3P1PopCmd : decodeMegaBlock 3 0xa08 1 = some c3P1PopCmdOps := by decide
private theorem cert_c3P1BrDone : checkBranchAt 3 0xa0a 0 .x13 .x0 84 2 = true := by decide
private theorem cert_c3P1Li1 : decodeMegaBlock 3 0xa0c 1 = some c3P1Li1Ops := by decide
private theorem cert_c3P1BrDbl : checkBranchAt 3 0xa0e 0 .x13 .x14 26 4 = true := by decide
private theorem cert_c3P1JW2 : checkJalAt 3 0xa12 .x1 (-142) 2 = true := by decide
private theorem cert_c3P1JW3 : checkJalAt 3 0xa14 .x1 (-144) 2 = true := by decide
private theorem cert_c3P1PopStat : decodeMegaBlock 3 0xa16 2 = some c3P1PopStatOps := by decide
private theorem cert_c3P1BrStDbl : checkBranchAt 3 0xa1a 0 .x13 .x14 14 4 = true := by decide
private theorem cert_c3P1BrStInf : checkBranchAt 3 0xa1e 1 .x13 .x0 (-22) 2 = true := by decide
private theorem cert_c3P1JW4 : checkJalAt 3 0xa20 .x1 (-156) 2 = true := by decide
private theorem cert_c3P1JW5 : checkJalAt 3 0xa22 .x1 (-158) 2 = true := by decide
private theorem cert_c3P1JW6 : checkJalAt 3 0xa24 .x1 (-160) 2 = true := by decide
private theorem cert_c3P1JMaddLp : checkJalAt 3 0xa26 .x0 (-30) 2 = true := by decide
private theorem cert_c3DblPopD0 : decodeMegaBlock 3 0xa28 1 = some c3DblPopD0Ops := by decide
private theorem cert_c3DblJPopD0 : checkJalAt 3 0xa2a .x1 (-154) 2 = true := by decide
private theorem cert_c3DblJAck1 : checkJalAt 3 0xa2c .x1 (-176) 2 = true := by decide
private theorem cert_c3DblW1Prep : decodeMegaBlock 3 0xa2e 2 = some c3DblW1PrepOps := by decide
private theorem cert_c3DblJW1 : checkJalAt 3 0xa32 .x1 (-2542) 4 = true := by decide
private theorem cert_c3DblJWait1 : checkJalAt 3 0xa36 .x1 (-198) 2 = true := by decide
private theorem cert_c3DblJW2 : checkJalAt 3 0xa38 .x1 (-180) 2 = true := by decide
private theorem cert_c3DblJW3 : checkJalAt 3 0xa3a .x1 (-182) 2 = true := by decide
private theorem cert_c3DblPopZ1Hi : decodeMegaBlock 3 0xa3c 5 = some c3DblPopZ1HiOps := by decide
private theorem cert_c3DblJAck2 : checkJalAt 3 0xa50 .x1 (-212) 2 = true := by decide
private theorem cert_c3DblW4Prep : decodeMegaBlock 3 0xa52 2 = some c3DblW4PrepOps := by decide
private theorem cert_c3DblJW4 : checkJalAt 3 0xa56 .x1 (-2578) 4 = true := by decide
private theorem cert_c3DblJWait4 : checkJalAt 3 0xa5a .x1 (-234) 2 = true := by decide
private theorem cert_c3DblJLp : checkJalAt 3 0xa5c .x0 (-84) 2 = true := by decide

private theorem c3_done32_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xa60#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr,
      commProj tr = [.evSet 0x20#24, .halt] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 3 ∧ MegaImemLoaded 3 im) := by
  have hw13 : isWritableSReg .x13 = true := by decide
  let rD := evalMegaBlock c3Done32Ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 3 3 0xa60 c3Done32Ops cert_c3Done32 c0 im0 []
    hpc hnt hnp hld (by simp [c3Done32Ops, mpC, mp0, mpE, mpI])
  dsimp only at hblk
  have hpcD : rD.1.pc = 0xa68#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hhalt := coreIoExec_halt 3 0xa68 cert_c3Halt rD.1 im0 hpcD hntD hnpD hld
  refine ⟨_, ?_, (hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
    (hhalt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))⟩
  simp only [commProj_append, show commProj [(0xa68#32, .halt)] = [.halt] from rfl]
  simp only [c3Done32Ops, evC, ev0, exE, exI, eiA, commProj, BioIoOp.isComm,
      ↓reduceIte, getSReg_with_pc, getSReg_setSReg_same _ hw13, c3d_getSReg_x0,
      BitVec.zero_add, i64w (32 : Int64) 32#32]
  rfl

private theorem c3_dbl_body_exec (c0 : CSt) (im0 : Imem) (d0 d1 x1 z1Hi : L32)
    (hd0L : d0.length = 8) (hd1L : d1.length = 8) (hx1L : x1.length = 8) (hzL : z1Hi.length = 5)
    (hpc : c0.pc = 0xa28#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = 0x0fa0#32) :
    ∃ tr c1 im1,
      commProj tr = c3DblBodyComm d0 d1 x1 z1Hi ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = 0xa08#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = 0x0fa0#32 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  rcases hzEq : z1Hi with _ | ⟨z3, _ | ⟨z4, _ | ⟨z5, _ | ⟨z6, _ | ⟨z7, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp [hzEq] at hzL)
  -- W1: pop d0 -> 0(sp), ack, nodisp_slave(d0, d0), wait
  let rPD := evalMegaBlock c3DblPopD0Ops c0 im0 []
  have hblkPD := coreIoExec_of_megaBlock 3 1 0xa28 c3DblPopD0Ops cert_c3DblPopD0 c0 im0 []
    hpc hnt hnp hld (by simp [c3DblPopD0Ops, mpC, mp0, mpB])
  dsimp only at hblkPD
  have hjPD := coreIoExec_jal_tgt 3 0xa2a .x1 (-154) 2 0x990#32 0xa2c#32 cert_c3DblJPopD0
    (by decide) (by decide) (by decide) rPD.1 im0 (by rw [evalMegaBlock_pc, hpc]; decide)
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
  let cJPD := { setSReg rPD.1 .x1 0xa2c#32 with pc := 0x990#32 }
  obtain ⟨trPD, cPD, imPD, hcmPD, hexPD, hpcPD, hntPD, hnpPD, hldPD, _, hrdD0, hfrPD⟩ :=
    c3_pop8_x17_exec cJPD im0 0x0fa0#32 0xa2c#32 d0 hd0L rfl
      (by dsimp only [cJPD]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hnt)
      (by dsimp only [cJPD]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnp) hld
      (by simp only [cJPD, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPD, rPD, c3DblPopD0Ops, evC, ev0, exB, ebA, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hsp])
      (by decide) (by decide) (by decide)
  have hspPD' : getSReg cPD .x2 = 0x0fa0#32 := by
    rw [hfrPD .x2 (by decide) (by decide) (by decide)]
    simp only [cJPD, rPD, c3DblPopD0Ops, evC, ev0, exB, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hsp]
  have hjA1 := coreIoExec_jal_tgt 3 0xa2c .x1 (-176) 2 0x97c#32 0xa2e#32 cert_c3DblJAck1
    (by decide) (by decide) (by decide) cPD imPD hpcPD hntPD hnpPD hldPD
  let cJA1 := { setSReg cPD .x1 0xa2e#32 with pc := 0x97c#32 }
  obtain ⟨trA1, cA1, hcmA1, hexA1, hpcA1, hntA1, hnpA1, hfrA1⟩ :=
    c3_ack_c2_exec cJA1 imPD 0xa2e#32 rfl
      (by simp only [cJA1, setSReg_trapped, hntPD]) (by simp only [cJA1, setSReg_pendingWb, hnpPD])
      hldPD (by simp only [cJA1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspA1' : getSReg cA1 .x2 = 0x0fa0#32 := by
    rw [hfrA1 .x2 (by decide)]
    simp only [cJA1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspPD']
  let rW1P := evalMegaBlock c3DblW1PrepOps cA1 imPD []
  have hblkW1P := coreIoExec_of_megaBlock 3 2 0xa2e c3DblW1PrepOps cert_c3DblW1Prep cA1 imPD []
    hpcA1 hntA1 hnpA1 hldPD (by simp [c3DblW1PrepOps, mpC, mp0, mpB])
  dsimp only at hblkW1P
  have hjW1 := coreIoExec_jal_tgt 3 0xa32 .x1 (-2542) 4 0x044#32 0xa36#32 cert_c3DblJW1
    (by decide) (by decide) (by decide) rW1P.1 imPD (by rw [evalMegaBlock_pc, hpcA1]; decide)
    ((evalMegaBlock_trapped ..).trans hntA1) ((evalMegaBlock_pendingWb ..).trans hnpA1) hldPD
  let cJW1 := { setSReg rW1P.1 .x1 0xa36#32 with pc := 0x044#32 }
  have hd0HiRd : readWords imPD (0x0fa0#32 + 12#32) 5 = d0.drop 3 := by
    have h := readWords_append imPD 0x0fa0#32 3 5 (by decide)
    rw [hrdD0] at h
    have h1 := congrArg (List.drop 3) h
    rw [List.drop_left' (readWords_length ..)] at h1; exact h1.symm
  obtain ⟨trW1, cW1, imW1, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hldW1, hagW1, _, hspW1⟩ :=
    fe_mul_2c_nodisp_slave_exec false cJW1 imPD (d0.drop 3) d0 0x0fa0#32 0x0fa0#32 0x0fa0#32
      0xa36#32
      (by simp [hd0L]) hd0L rfl
      (by dsimp only [cJW1]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntA1)
      (by dsimp only [cJW1]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpA1) hldPD
      (by simp only [cJW1, rW1P, c3DblW1PrepOps, evC, ev0, exB, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspA1'])
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJW1, rW1P, c3DblW1PrepOps, evC, ev0, exB, ebA, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspA1'])
      (by simp only [cJW1, rW1P, c3DblW1PrepOps, evC, ev0, exB, ebA, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspA1'])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd0HiRd
        (Or.inr (by decide))
      (by decide) (by decide) hrdD0 (Or.inr (by decide))
  have hjWt1 := coreIoExec_jal_tgt 3 0xa36 .x1 (-198) 2 0x970#32 0xa38#32 cert_c3DblJWait1
    (by decide) (by decide) (by decide) cW1 imW1 hpcW1 hntW1 hnpW1 hldW1
  let cJWt1 := { setSReg cW1 .x1 0xa38#32 with pc := 0x970#32 }
  obtain ⟨trWt1, cWt1, hcmWt1, hexWt1, hpcWt1, hntWt1, hnpWt1, hfrWt1⟩ :=
    c3_wait_c2_exec cJWt1 imW1 0xa38#32 rfl
      (by simp only [cJWt1, setSReg_trapped, hntW1]) (by simp only [cJWt1, setSReg_pendingWb,
        hnpW1])
      hldW1 (by simp only [cJWt1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspWt1' : getSReg cWt1 .x2 = 0x0fa0#32 := by
    rw [hfrWt1 .x2 (by decide) (by decide)]
    simp only [cJWt1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspW1]
  -- W2 & W3: c3_mul_drain_x13_exec
  have hjW2 := c3_jal_x13 0xa38 .x1 (-180) 2 0x984#32 0xa3a#32 cert_c3DblJW2
    (by decide) (by decide) (by decide) (by decide) cWt1 imW1 hpcWt1 hntWt1 hnpWt1 hldW1
  let cJW2 := { setSReg cWt1 .x1 0xa3a#32 with pc := 0x984#32 }
  obtain ⟨trW2, cW2, imW2, hcmW2, hexW2, hpcW2, hntW2, hnpW2, hldW2, hspW2, hpresW2⟩ :=
    c3_mul_drain_x13_exec cJW2 imW1 0x0fa0#32 0xa3a#32 (d1.drop 3) x1 (by simp [hd1L]) hx1L
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJW2, setSReg_trapped, hntWt1]) (by simp only [cJW2, setSReg_pendingWb,
        hnpWt1])
      hldW1 (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hspWt1'])
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hjW3 := c3_jal_x13 0xa3a .x1 (-182) 2 0x984#32 0xa3c#32 cert_c3DblJW3
    (by decide) (by decide) (by decide) (by decide) cW2 imW2 hpcW2 hntW2 hnpW2 hldW2
  let cJW3 := { setSReg cW2 .x1 0xa3c#32 with pc := 0x984#32 }
  obtain ⟨trW3, cW3, imW3, hcmW3, hexW3, hpcW3, hntW3, hnpW3, hldW3, hspW3, hpresW3⟩ :=
    c3_mul_drain_x13_exec cJW3 imW2 0x0fa0#32 0xa3c#32 (d1.drop 3) d1 (by simp [hd1L]) hd1L
      (by decide) (by decide) (by decide) rfl
      (by simp only [cJW3, setSReg_trapped, hntW2]) (by simp only [cJW3, setSReg_pendingWb, hnpW2])
      hldW2 (by simp only [cJW3, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hspW2])
      (by simp only [cJW3, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  -- W4: pop Z1[3..7] -> 44..60(sp), ack, nodisp_slave(sp+32, sp), wait, j 0xa08
  let imPZ := ((((imW3.writeWord ((0x0fa0#32 + 44#32).extractLsb' 2 10) z3).writeWord
    ((0x0fa0#32 + 48#32).extractLsb' 2 10) z4).writeWord
    ((0x0fa0#32 + 52#32).extractLsb' 2 10) z5).writeWord
    ((0x0fa0#32 + 56#32).extractLsb' 2 10) z6).writeWord
    ((0x0fa0#32 + 60#32).extractLsb' 2 10) z7
  have hstk44 : isMegaStackWordAddr 3 (0x0fa0#32 + 44#32) := ⟨by decide, by decide, by decide⟩
  have hstk48 : isMegaStackWordAddr 3 (0x0fa0#32 + 48#32) := ⟨by decide, by decide, by decide⟩
  have hstk52 : isMegaStackWordAddr 3 (0x0fa0#32 + 52#32) := ⟨by decide, by decide, by decide⟩
  have hstk56 : isMegaStackWordAddr 3 (0x0fa0#32 + 56#32) := ⟨by decide, by decide, by decide⟩
  have hstk60 : isMegaStackWordAddr 3 (0x0fa0#32 + 60#32) := ⟨by decide, by decide, by decide⟩
  have hldPZ : MegaImemLoaded 3 imPZ :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldW3 hstk44)
        hstk48) hstk52) hstk56) hstk60
  let trPZ : IoTr :=
    [(0xa3c#32, .fifoPop 1 z3), (0xa40#32, .fifoPop 1 z4), (0xa44#32, .fifoPop 1 z5),
     (0xa48#32, .fifoPop 1 z6), (0xa4c#32, .fifoPop 1 z7)]
  have hcmPZ : commProj trPZ = [z3, z4, z5, z6, z7].map (.fifoPop 1) := rfl
  let cPZ := { cW3 with pc := 0xa50#32 }
  have hblkPZ : CoreIoExec 3 trPZ
      (fun c im => (∃ v, c = setSReg cW3 .x13 v) ∧ im = imW3)
      (fun c im => (∃ v, c = setSReg cPZ .x13 v) ∧ im = imPZ) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg cW3 .x13 v
    have hspv : getSReg cv .x2 = 0x0fa0#32 := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW3]
    have h := coreIoExec_of_megaBlock 3 5 0xa3c c3DblPopZ1HiOps cert_c3DblPopZ1Hi cv imW3
      [z3, z4, z5, z6, z7] (by rw [setSReg_pc]; exact hpcW3)
      (by rw [setSReg_trapped]; exact hntW3) (by rw [setSReg_pendingWb]; exact hnpW3) hldW3
      (by simp only [c3DblPopZ1HiOps, mpC, mp0, mpF, exF, getSReg_with_pc,
              hspv, i64w (44 : Int64) 44#32, i64w (48 : Int64) 48#32,
              i64w (52 : Int64) 52#32, i64w (56 : Int64) 56#32,
              i64w (60 : Int64) 60#32, List.tail_cons]
          exact ⟨⟨List.cons_ne_nil _ _, hstk44⟩, ⟨List.cons_ne_nil _ _, hstk48⟩,
            ⟨List.cons_ne_nil _ _, hstk52⟩, ⟨List.cons_ne_nil _ _, hstk56⟩,
            ⟨List.cons_ne_nil _ _, hstk60⟩, trivial⟩)
    dsimp only [c3DblPopZ1HiOps, evalMegaBlock, execMegaMini, List.headD, List.tail_cons] at h
    have hpcv : cv.pc = 0xa3c#32 := by rw [setSReg_pc]; exact hpcW3
    simp only [getSReg_with_pc, hpcv, hspv, i64w (44 : Int64) 44#32, i64w (48 : Int64) 48#32,
      i64w (52 : Int64) 52#32, i64w (56 : Int64) 56#32, i64w (60 : Int64) 60#32] at h
    exact h.conseq (fun _ _ hp => hp) fun c im ⟨hc, him, _⟩ =>
      ⟨⟨v, by rw [hc]; dsimp only [cPZ, cv]; cases cW3; rfl⟩, him⟩
  have hjA2 := c3_jal_x13 0xa50 .x1 (-212) 2 0x97c#32 0xa52#32 cert_c3DblJAck2
    (by decide) (by decide) (by decide) (by decide) cPZ imPZ rfl hntW3 hnpW3 hldPZ
  let cJA2 := { setSReg cPZ .x1 0xa52#32 with pc := 0x97c#32 }
  obtain ⟨trA2, cA2, hcmA2, hexA2, hpcA2, hntA2, hnpA2, hfrA2⟩ :=
    c3_ack_c2_exec cJA2 imPZ 0xa52#32 rfl
      (by simp only [cJA2, setSReg_trapped, cPZ, hntW3])
      (by simp only [cJA2, setSReg_pendingWb, cPZ, hnpW3]) hldPZ
      (by simp only [cJA2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspA2' : getSReg cA2 .x2 = 0x0fa0#32 := by
    rw [hfrA2 .x2 (by decide)]
    simp only [cJA2, cPZ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hspW3]
  let rW4P := evalMegaBlock c3DblW4PrepOps cA2 imPZ []
  have hblkW4P := coreIoExec_of_megaBlock 3 2 0xa52 c3DblW4PrepOps cert_c3DblW4Prep cA2 imPZ []
    hpcA2 hntA2 hnpA2 hldPZ (by simp [c3DblW4PrepOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkW4P
  have hjW4 := coreIoExec_jal_tgt 3 0xa56 .x1 (-2578) 4 0x044#32 0xa5a#32 cert_c3DblJW4
    (by decide) (by decide) (by decide) rW4P.1 imPZ (by rw [evalMegaBlock_pc, hpcA2]; decide)
    ((evalMegaBlock_trapped ..).trans hntA2) ((evalMegaBlock_pendingWb ..).trans hnpA2) hldPZ
  let cJW4 := { setSReg rW4P.1 .x1 0xa5a#32 with pc := 0x044#32 }
  have hzHiRd : readWords imPZ (0x0fa0#32 + 32#32 + 12#32) 5 = [z3, z4, z5, z6, z7] := by
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imPZ _ 5 i hi (by decide)]
    match i, hi with
    | 0, _ => simp [imPZ, WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_same]
    | 1, _ => simp [imPZ, WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_same]
    | 2, _ => simp [imPZ, WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_same]
    | 3, _ => simp [imPZ, WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_same]
    | 4, _ => simp [imPZ, WordMem.readWord_writeWord_same]
  have hd0RdPZ : readWords imPZ 0x0fa0#32 8 = d0 := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdD0
    rw [readWords_length] at hi
    rw [readWords_getElem imPZ _ 8 i hi (by decide), readWords_getElem imPD _ 8 i hi (by decide)]
    have hidx : ((0x0fa0#32 + w32 (4 * i)).extractLsb' 2 10).toNat = 1000 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]; lia
    have hne : ∀ k ∈ ([1011, 1012, 1013, 1014, 1015] : List Nat),
        (0x0fa0#32 + w32 (4 * i)).extractLsb' 2 10 ≠ BitVec.ofNat 10 k := fun k hk heq => by
      have := congrArg BitVec.toNat heq; rw [hidx, BitVec.toNat_ofNat] at this
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> lia
    dsimp only [imPZ]
    rw [WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_ne,
      WordMem.readWord_writeWord_ne, WordMem.readWord_writeWord_ne,
      WordMem.readWord_writeWord_ne,
      hpresW3 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
        (by simp only [BitVec.toNat_ofNat]; lia),
      hpresW2 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
        (by simp only [BitVec.toNat_ofNat]; lia),
      hagW1 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))]
    · exact (hne 1011 (by decide)).symm
    · exact (hne 1012 (by decide)).symm
    · exact (hne 1013 (by decide)).symm
    · exact (hne 1014 (by decide)).symm
    · exact (hne 1015 (by decide)).symm
  obtain ⟨trW4, cW4, imW4, hcmW4, hexW4, hpcW4, hntW4, hnpW4, hldW4, _, _, hspW4⟩ :=
    fe_mul_2c_nodisp_slave_exec false cJW4 imPZ [z3, z4, z5, z6, z7] d0 (0x0fa0#32 + 32#32)
      0x0fa0#32 0x0fa0#32 0xa5a#32 rfl hd0L rfl
      (by dsimp only [cJW4]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntA2)
      (by dsimp only [cJW4]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpA2) hldPZ
      (by simp only [cJW4, rW4P, c3DblW4PrepOps, evC, ev0, exB, exI, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspA2'])
      (by simp only [cJW4, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJW4, rW4P, c3DblW4PrepOps, evC, ev0, exB, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hspA2',
              i64w (32 : Int64) 32#32])
      (by simp only [cJW4, rW4P, c3DblW4PrepOps, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspA2'])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hzHiRd
        (Or.inr (by decide))
      (by decide) (by decide) hd0RdPZ (Or.inr (by decide))
  have hjWt4 := coreIoExec_jal_tgt 3 0xa5a .x1 (-234) 2 0x970#32 0xa5c#32 cert_c3DblJWait4
    (by decide) (by decide) (by decide) cW4 imW4 hpcW4 hntW4 hnpW4 hldW4
  let cJWt4 := { setSReg cW4 .x1 0xa5c#32 with pc := 0x970#32 }
  obtain ⟨trWt4, cWt4, hcmWt4, hexWt4, hpcWt4, hntWt4, hnpWt4, hfrWt4⟩ :=
    c3_wait_c2_exec cJWt4 imW4 0xa5c#32 rfl
      (by simp only [cJWt4, setSReg_trapped, hntW4]) (by simp only [cJWt4, setSReg_pendingWb,
        hnpW4])
      hldW4 (by simp only [cJWt4, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspWt4' : getSReg cWt4 .x2 = 0x0fa0#32 := by
    rw [hfrWt4 .x2 (by decide) (by decide)]
    simp only [cJWt4, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspW4]
  have hjLp := c3_jal_x13 0xa5c .x0 (-84) 2 0xa08#32 0xa5e#32 cert_c3DblJLp
    (by decide) (by decide) (by decide) (by decide) cWt4 imW4 hpcWt4 hntWt4 hnpWt4 hldW4
  have hex1 : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cW3 .x13 v) ∧ im = imW3) :=
    ((((((((((hblkPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjA1.conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1, h.2.1⟩))).trans
      (hexA1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkW1P.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjW1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexW1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjWt1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hexWt1) |>.trans hjW2 |>.trans hexW2 |>.trans hjW3 |>.trans hexW3
  have hex2 : CoreIoExec 3 _
      (fun c im => (∃ v, c = setSReg cW3 .x13 v) ∧ im = imW3)
      (fun c im => (∃ v, c = setSReg { setSReg cWt4 .x0 0xa5e#32 with pc := 0xa08#32 } .x13 v) ∧
        im = imW4) :=
    (((((((hblkPZ.trans hjA2).trans
      (hexA2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkW4P.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjW4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexW4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjWt4.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hexWt4).trans hjLp
  refine ⟨_, { setSReg cWt4 .x0 0xa5e#32 with pc := 0xa08#32 }, imW4, ?_, hex1.trans hex2,
    rfl, by rw [setSReg_trapped]; exact hntWt4, by rw [setSReg_pendingWb]; exact hnpWt4, hldW4,
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hspWt4'⟩
  simp only [commProj_append,
    c3_commProj_evalMegaBlock_free c3DblPopD0Ops (by decide),
    show commProj [(0xa2a#32, .pure)] = [] from rfl, hcmPD,
    show commProj [(0xa2c#32, .pure)] = [] from rfl, hcmA1,
    c3_commProj_evalMegaBlock_free c3DblW1PrepOps (by decide),
    show commProj [(0xa32#32, .pure)] = [] from rfl, hcmW1,
    show commProj [(0xa36#32, .pure)] = [] from rfl, hcmWt1,
    show commProj [(0xa38#32, .pure)] = [] from rfl, hcmW2,
    show commProj [(0xa3a#32, .pure)] = [] from rfl, hcmW3, hcmPZ,
    show commProj [(0xa50#32, .pure)] = [] from rfl, hcmA2,
    c3_commProj_evalMegaBlock_free c3DblW4PrepOps (by decide),
    show commProj [(0xa56#32, .pure)] = [] from rfl, hcmW4,
    show commProj [(0xa5a#32, .pure)] = [] from rfl, hcmWt4,
    show commProj [(0xa5c#32, .pure)] = [] from rfl, List.nil_append, List.append_nil]
  simp only [slaveFid, Bool.false_eq_true, ↓reduceIte, c3DblBodyComm, List.append_assoc]

private theorem c3_p1_loop_exec (cmds : List C3P1Cmd) (hcmds : ∀ c ∈ cmds, c.valid) :
    ∀ (c0 : CSt) (im0 : Imem),
      c0.pc = 0xa08#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 → getSReg c0 .x2 = 0x0fa0#32 →
      ∃ tr,
        commProj tr = c3P1LoopComm cmds ∧
        CoreIoExec 3 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
          (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 3 ∧ MegaImemLoaded 3 im) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  induction cmds with
  | nil =>
    intro c0 im0 hpc hnt hnp hld hsp
    let cC := { setSReg c0 .x13 0#32 with pc := 0xa0a#32 }
    have hblkC := c3_pop1_x13 0xa08 0#32 0xa0a#32 cert_c3P1PopCmd (by decide) c0 im0 hpc hnt hnp hld
    have hntC : cC.trapped = false := by dsimp only [cC]; rw [setSReg_trapped]; exact hnt
    have hnpC : cC.pendingWb = none := by dsimp only [cC]; rw [setSReg_pendingWb]; exact hnp
    have h13C : getSReg cC .x13 = 0#32 := by simp [cC, getSReg_with_pc, getSReg_setSReg_same _ hw13]
    have hbr := coreIoExec_branch_tgt 3 0xa0a 0 .x13 .x0 84 2 0xa5e#32 0xa0c#32 cert_c3P1BrDone
      (by decide) (by decide) (by decide) cC im0 rfl hntC hnpC hld
    have hcT : branchCond 0 (getSReg cC .x13) (getSReg cC .x0) = true := by
      rw [h13C, c3d_getSReg_x0]; rfl
    have hbr' : CoreIoExec 3 [(0xa0a#32, .pure)] (fun c im => c = cC ∧ im = im0)
        (fun c im => c = { cC with pc := 0xa5e#32 } ∧ im = im0) :=
      c3d_br_drop (by simpa [hcT] using hbr)
    let r64 := evalMegaBlock c3Done64Ops { cC with pc := 0xa5e#32 } im0 []
    have hblk64 := coreIoExec_of_megaBlock 3 1 0xa5e c3Done64Ops cert_c3Done64
      { cC with pc := 0xa5e#32 } im0 [] rfl hntC hnpC hld
      (by simp [c3Done64Ops, mpC, mp0, mpI])
    dsimp only at hblk64
    obtain ⟨trD, hcmD, hexD⟩ := c3_done32_exec r64.1 im0
      (by rw [evalMegaBlock_pc]; dsimp only; decide)
      ((evalMegaBlock_trapped ..).trans hntC) ((evalMegaBlock_pendingWb ..).trans hnpC) hld
    refine ⟨_, ?_,
      (((hblkC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr').trans
        (hblk64.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexD⟩
    simp only [commProj_append, show commProj [(0xa08#32,
      .fifoPop 1 0#32)] = [.fifoPop 1 0#32] from rfl,
      show commProj [(0xa0a#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3Done64Ops (by decide), hcmD,
      c3P1LoopComm, List.append_nil]
    rfl
  | cons cmd rest ih =>
    intro c0 im0 hpc hnt hnp hld hsp
    have hcv := hcmds cmd (List.Mem.head ..)
    have hrv := fun c hc => hcmds c (List.Mem.tail _ hc)
    have hPopDispatch : ∀ (cmdW : W32), cmdW ≠ 0#32 →
        ∃ tr c1,
          commProj tr = [.fifoPop 1 cmdW] ∧
          CoreIoExec 3 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
            (fun c im => c = c1 ∧ im = im0) ∧
          c1.pc = (if cmdW = 1#32 then 0xa28#32 else 0xa12#32) ∧
          c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = 0x0fa0#32 := by
      intro cmdW hne0
      let cC := { setSReg c0 .x13 cmdW with pc := 0xa0a#32 }
      have hblkC := c3_pop1_x13 0xa08 cmdW 0xa0a#32 cert_c3P1PopCmd (by decide) c0 im0 hpc hnt hnp
        hld
      have hntC : cC.trapped = false := by dsimp only [cC]; rw [setSReg_trapped]; exact hnt
      have hnpC : cC.pendingWb = none := by dsimp only [cC]; rw [setSReg_pendingWb]; exact hnp
      have h13C : getSReg cC .x13 = cmdW :=
        by simp [cC, getSReg_with_pc, getSReg_setSReg_same _ hw13]
      have hspC : getSReg cC .x2 = 0x0fa0#32 := by
        simp [cC, getSReg_with_pc, getSReg_setSReg_ite _ hw13, hsp]
      have hbr0 := coreIoExec_branch_tgt 3 0xa0a 0 .x13 .x0 84 2 0xa5e#32 0xa0c#32 cert_c3P1BrDone
        (by decide) (by decide) (by decide) cC im0 rfl hntC hnpC hld
      have hc0F : branchCond 0 (getSReg cC .x13) (getSReg cC .x0) = false := by
        rw [h13C, c3d_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hne0
      have hbr0' : CoreIoExec 3 [(0xa0a#32, .pure)] (fun c im => c = cC ∧ im = im0)
          (fun c im => c = { cC with pc := 0xa0c#32 } ∧ im = im0) :=
        c3d_br_drop (by simpa [hc0F] using hbr0)
      let r1 := evalMegaBlock c3P1Li1Ops { cC with pc := 0xa0c#32 } im0 []
      have hblk1 := coreIoExec_of_megaBlock 3 1 0xa0c c3P1Li1Ops cert_c3P1Li1
        { cC with pc := 0xa0c#32 } im0 [] rfl hntC hnpC hld
        (by simp [c3P1Li1Ops, mpC, mp0, mpI])
      dsimp only at hblk1
      have hpc1 : r1.1.pc = 0xa0e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hnt1 : r1.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC
      have hnp1 : r1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC
      have hreg1 : getSReg r1.1 .x2 = 0x0fa0#32 ∧ getSReg r1.1 .x13 = cmdW ∧
        getSReg r1.1 .x14 = 1#32 := by
        simp only [r1, c3P1Li1Ops, evC, ev0, exI, eiA, getSReg_with_pc,
            getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
            BitVec.zero_add, hspC, h13C, i64w (1 : Int64) 1#32, and_self]
      have hbr1 := coreIoExec_branch_tgt 3 0xa0e 0 .x13 .x14 26 4 0xa28#32 0xa12#32 cert_c3P1BrDbl
        (by decide) (by decide) (by decide) r1.1 im0 hpc1 hnt1 hnp1 hld
      have hbc1 : branchCond 0 (getSReg r1.1 .x13) (getSReg r1.1 .x14) = decide (cmdW = 1#32) := by
        rw [hreg1.2.1, hreg1.2.2]; by_cases h : cmdW = 1#32 <;> simp [branchCond, h]
      have hpcEq : (if decide (cmdW = 1#32) = true then 0xa28#32 else 0xa12#32) =
          if cmdW = 1#32 then 0xa28#32 else 0xa12#32 := by by_cases h : cmdW = 1#32 <;> simp [h]
      rw [hbc1, hpcEq] at hbr1
      refine ⟨_, { r1.1 with pc := if cmdW = 1#32 then 0xa28#32 else 0xa12#32 }, ?_,
        (((hblkC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr0').trans
          (hblk1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbr1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
        rfl, hnt1, hnp1, by rw [getSReg_with_pc]; exact hreg1.1⟩
      simp only [commProj_append, show commProj [(0xa08#32,
        .fifoPop 1 cmdW)] = [.fifoPop 1 cmdW] from rfl,
        show commProj [(0xa0a#32, .pure)] = [] from rfl,
        c3_commProj_evalMegaBlock_free c3P1Li1Ops (by decide),
        show commProj [(0xa0e#32, .pure)] = [] from rfl, List.append_nil]
    have hMaddHead : ∀ (cM : CSt) (imM : Imem) (w2a w2b w3a w3b : L32) (stat : W32),
        w2a.length = 5 → w2b.length = 8 → w3a.length = 5 → w3b.length = 8 →
        cM.pc = 0xa12#32 → cM.trapped = false → cM.pendingWb = none → MegaImemLoaded 3 imM →
        getSReg cM .x2 = 0x0fa0#32 →
        ∃ tr c1 im1,
          commProj tr = c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++ [.fifoPop 1 stat] ∧
          CoreIoExec 3 tr (fun c im => c = cM ∧ im = imM) (fun c im => c = c1 ∧ im = im1) ∧
          c1.pc = (if stat = 1#32 then 0xa28#32 else if stat = 0#32 then 0xa20#32 else 0xa08#32) ∧
          c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
          getSReg c1 .x2 = 0x0fa0#32 := by
      intro cM imM w2a w2b w3a w3b stat h2a h2b h3a h3b hpcM hntM hnpM hldM hspM
      have hj2 := coreIoExec_jal_tgt 3 0xa12 .x1 (-142) 2 0x984#32 0xa14#32 cert_c3P1JW2
        (by decide) (by decide) (by decide) cM imM hpcM hntM hnpM hldM
      let cJ2 := { setSReg cM .x1 0xa14#32 with pc := 0x984#32 }
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, _⟩ :=
        c3_mul_drain_x13_exec cJ2 imM 0x0fa0#32 0xa14#32 w2a w2b h2a h2b (by decide) (by decide)
          (by decide) rfl
          (by simp only [cJ2, setSReg_trapped, hntM]) (by simp only [cJ2, setSReg_pendingWb, hnpM])
          hldM (by simp only [cJ2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspM])
          (by simp only [cJ2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hj3 := c3_jal_x13 0xa14 .x1 (-144) 2 0x984#32 0xa16#32 cert_c3P1JW3
        (by decide) (by decide) (by decide) (by decide) c2 im2 hpc2 hnt2 hnp2 hld2
      let cJ3 := { setSReg c2 .x1 0xa16#32 with pc := 0x984#32 }
      obtain ⟨tr3, c3, im3, hcm3, hex3, hpc3, hnt3, hnp3, hld3, hsp3, _⟩ :=
        c3_mul_drain_x13_exec cJ3 im2 0x0fa0#32 0xa16#32 w3a w3b h3a h3b (by decide) (by decide)
          (by decide) rfl
          (by simp only [cJ3, setSReg_trapped, hnt2]) (by simp only [cJ3, setSReg_pendingWb, hnp2])
          hld2 (by simp only [cJ3, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hsp2])
          (by simp only [cJ3, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      let cSt := { setSReg (setSReg c3 .x13 stat) .x14 1#32 with pc := 0xa1a#32 }
      have hblkSt : CoreIoExec 3 [(0xa16#32, .fifoPop 1 stat), (0xa18#32, .pure)]
          (fun c im => (∃ v, c = setSReg c3 .x13 v) ∧ im = im3)
          (fun c im => c = cSt ∧ im = im3 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) := by
        apply CoreIoExec.elim_x13
        intro v
        let cv := setSReg c3 .x13 v
        have h := coreIoExec_of_megaBlock 3 2 0xa16 c3P1PopStatOps cert_c3P1PopStat cv im3 [stat]
          (by rw [setSReg_pc]; exact hpc3) (by rw [setSReg_trapped]; exact hnt3)
          (by rw [setSReg_pendingWb]; exact hnp3) hld3
          (by simp [c3P1PopStatOps, mpC, mp0, mpP, mpI])
        dsimp only [c3P1PopStatOps, evalMegaBlock, execMegaMini, evalMegaImmOp, List.headD] at h
        have hpcv : cv.pc = 0xa16#32 := by rw [setSReg_pc]; exact hpc3
        have hx0v : getSReg { setSReg cv .x13 stat with pc := 0xa16#32 + 2#32 } .x0 = 0#32 := rfl
        rw [hpcv, hx0v, BitVec.zero_add, i64w (1 : Int64) 1#32] at h
        have hce : { setSReg { setSReg cv .x13 stat with pc := 0xa16#32 + 2#32 } .x14 1#32 with
            pc := 0xa16#32 + 2#32 + 2#32 } = cSt := by
          dsimp only [cSt, cv]; cases c3; rfl
        rw [hce] at h; exact h
      have hntSt : cSt.trapped = false := by
        dsimp only [cSt]; rw [setSReg_trapped, setSReg_trapped]; exact hnt3
      have hnpSt : cSt.pendingWb = none := by
        dsimp only [cSt]; rw [setSReg_pendingWb, setSReg_pendingWb]; exact hnp3
      have hregSt : getSReg cSt .x2 = 0x0fa0#32 ∧ getSReg cSt .x13 = stat ∧
        getSReg cSt .x14 = 1#32 := by
        simp only [cSt, getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
          reduceCtorEq, ↓reduceIte, hsp3, and_self]
      have hpre : CoreIoExec 3 _ (fun c im => c = cM ∧ im = imM) (fun c im => c = cSt ∧ im = im3) :=
        ((((hj2.conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1, h.2.1⟩)).trans
          hex2).trans hj3).trans hex3).trans
          (hblkSt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
      have hbrD := coreIoExec_branch_tgt 3 0xa1a 0 .x13 .x14 14 4 0xa28#32 0xa1e#32 cert_c3P1BrStDbl
        (by decide) (by decide) (by decide) cSt im3 rfl hntSt hnpSt hld3
      by_cases hs1 : stat = 1#32
      · have hcT : branchCond 0 (getSReg cSt .x13) (getSReg cSt .x14) = true := by
          rw [hregSt.2.1, hregSt.2.2, hs1]; rfl
        have hbrD' : CoreIoExec 3 [(0xa1a#32, .pure)] (fun c im => c = cSt ∧ im = im3)
            (fun c im => c = { cSt with pc := 0xa28#32 } ∧ im = im3) :=
          c3d_br_drop (by simpa [hcT] using hbrD)
        refine ⟨_, { cSt with pc := 0xa28#32 }, im3, ?_, hpre.trans hbrD',
          by rw [ite_eq_left hs1], hntSt, hnpSt, hld3, by rw [getSReg_with_pc]; exact hregSt.1⟩
        simp only [commProj_append, show commProj [(0xa12#32, .pure)] = [] from rfl, hcm2,
          show commProj [(0xa14#32, .pure)] = [] from rfl, hcm3,
          show commProj [(0xa16#32, .fifoPop 1 stat), (0xa18#32, .pure)] =
            [.fifoPop 1 stat] from rfl,
          show commProj [(0xa1a#32, .pure)] = [] from rfl, List.nil_append, List.append_nil,
          List.append_assoc]
      · have hcF : branchCond 0 (getSReg cSt .x13) (getSReg cSt .x14) = false := by
          rw [hregSt.2.1, hregSt.2.2]; simp only [branchCond, beq_eq_false_iff_ne]; exact hs1
        have hbrD' : CoreIoExec 3 [(0xa1a#32, .pure)] (fun c im => c = cSt ∧ im = im3)
            (fun c im => c = { cSt with pc := 0xa1e#32 } ∧ im = im3) :=
          c3d_br_drop (by simpa [hcF] using hbrD)
        have hbrI := coreIoExec_branch_tgt 3 0xa1e 1 .x13 .x0 (-22) 2 0xa08#32 0xa20#32
          cert_c3P1BrStInf
          (by decide) (by decide) (by decide) { cSt with pc := 0xa1e#32 } im3 rfl hntSt hnpSt hld3
        have hbcI : branchCond 1 (getSReg { cSt with pc := 0xa1e#32 } .x13)
            (getSReg { cSt with pc := 0xa1e#32 } .x0) = decide (stat ≠ 0#32) := by
          have h13 : getSReg { cSt with pc := 0xa1e#32 } .x13 = stat := by
            rw [getSReg_with_pc]; exact hregSt.2.1
          rw [h13, c3d_getSReg_x0]
          by_cases h0 : stat = 0#32 <;> simp [branchCond, h0]
        have hpcEq : (if decide (stat ≠ 0#32) = true then 0xa08#32 else 0xa20#32) =
            if stat = 0#32 then 0xa20#32 else 0xa08#32 := by by_cases h : stat = 0#32 <;> simp [h]
        dsimp only at hbrI
        rw [hbcI, hpcEq] at hbrI
        refine ⟨_, { { cSt with pc := 0xa1e#32 } with pc :=
          if stat = 0#32 then 0xa20#32 else 0xa08#32 },
          im3, ?_, (hpre.trans hbrD').trans (hbrI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
            h.2.1⟩)),
          by rw [ite_eq_right hs1], hntSt, hnpSt, hld3,
          by rw [getSReg_with_pc, getSReg_with_pc]; exact hregSt.1⟩
        simp only [commProj_append, show commProj [(0xa12#32, .pure)] = [] from rfl, hcm2,
          show commProj [(0xa14#32, .pure)] = [] from rfl, hcm3,
          show commProj [(0xa16#32, .fifoPop 1 stat), (0xa18#32, .pure)] =
            [.fifoPop 1 stat] from rfl,
          show commProj [(0xa1a#32, .pure)] = [] from rfl,
          show commProj [(0xa1e#32, .pure)] = [] from rfl, List.nil_append, List.append_nil,
          List.append_assoc]
    cases cmd with
    | dbl d0 d1 x1 z1Hi =>
      obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ := hPopDispatch 1#32 (by decide)
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD⟩ :=
        c3_dbl_body_exec cH im0 d0 d1 x1 z1Hi hcv.1 hcv.2.1 hcv.2.2.1 hcv.2.2.2
          (by simpa using hpcH) hntH hnpH hld hspH
      obtain ⟨trR, hcmR, hexR⟩ := ih hrv cD imD hpcD hntD hnpD hldD hspD
      refine ⟨_, ?_, (hexH.trans hexD).trans hexR⟩
      simp only [commProj_append, hcmH, hcmD, hcmR, c3P1LoopComm, List.append_assoc]
    | maddDbl cmdW w2a w2b w3a w3b d0 d1 x1 z1Hi =>
      obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ := hPopDispatch cmdW hcv.1
      obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM⟩ :=
        hMaddHead cH im0 w2a w2b w3a w3b 1#32 hcv.2.2.1 hcv.2.2.2.1 hcv.2.2.2.2.1 hcv.2.2.2.2.2.1
          (by rw [hpcH, ite_eq_right hcv.2.1]) hntH hnpH hld hspH
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD⟩ :=
        c3_dbl_body_exec cM imM d0 d1 x1 z1Hi hcv.2.2.2.2.2.2.1 hcv.2.2.2.2.2.2.2.1
          hcv.2.2.2.2.2.2.2.2.1 hcv.2.2.2.2.2.2.2.2.2 (by simpa using hpcM) hntM hnpM hldM hspM
      obtain ⟨trR, hcmR, hexR⟩ := ih hrv cD imD hpcD hntD hnpD hldD hspD
      refine ⟨_, ?_, ((hexH.trans hexM).trans hexD).trans hexR⟩
      simp only [commProj_append, hcmH, hcmM, hcmD, hcmR, c3P1LoopComm, List.append_assoc]
    | maddInf cmdW stat w2a w2b w3a w3b =>
      obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ := hPopDispatch cmdW hcv.1
      obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM⟩ :=
        hMaddHead cH im0 w2a w2b w3a w3b stat hcv.2.2.2.2.1 hcv.2.2.2.2.2.1 hcv.2.2.2.2.2.2.1
          hcv.2.2.2.2.2.2.2 (by rw [hpcH, ite_eq_right hcv.2.1]) hntH hnpH hld hspH
      obtain ⟨trR, hcmR, hexR⟩ := ih hrv cM imM
        (by rw [hpcM, ite_eq_right hcv.2.2.2.1, ite_eq_right hcv.2.2.1]) hntM hnpM hldM hspM
      refine ⟨_, ?_, ((hexH.trans hexM).conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1,
        h.2⟩)).trans hexR⟩
      simp only [commProj_append, hcmH, hcmM, hcmR, c3P1LoopComm, List.append_assoc]
    | maddCont cmdW w2a w2b w3a w3b w4a w4b w5a w5b w6a w6b =>
      obtain ⟨trH, cH, hcmH, hexH, hpcH, hntH, hnpH, hspH⟩ := hPopDispatch cmdW hcv.1
      obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM⟩ :=
        hMaddHead cH im0 w2a w2b w3a w3b 0#32 hcv.2.2.1 hcv.2.2.2.1 hcv.2.2.2.2.1 hcv.2.2.2.2.2.1
          (by rw [hpcH, ite_eq_right hcv.2.1]) hntH hnpH hld hspH
      have hpcM' : cM.pc = 0xa20#32 := by simpa using hpcM
      have hj4 := coreIoExec_jal_tgt 3 0xa20 .x1 (-156) 2 0x984#32 0xa22#32 cert_c3P1JW4
        (by decide) (by decide) (by decide) cM imM hpcM' hntM hnpM hldM
      let cJ4 := { setSReg cM .x1 0xa22#32 with pc := 0x984#32 }
      obtain ⟨tr4, c4, im4, hcm4, hex4, hpc4, hnt4, hnp4, hld4, hsp4, _⟩ :=
        c3_mul_drain_x13_exec cJ4 imM 0x0fa0#32 0xa22#32 w4a w4b hcv.2.2.2.2.2.2.1
          hcv.2.2.2.2.2.2.2.1
          (by decide) (by decide) (by decide) rfl
          (by simp only [cJ4, setSReg_trapped, hntM]) (by simp only [cJ4, setSReg_pendingWb, hnpM])
          hldM (by simp only [cJ4, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspM])
          (by simp only [cJ4, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hj5 := c3_jal_x13 0xa22 .x1 (-158) 2 0x984#32 0xa24#32 cert_c3P1JW5
        (by decide) (by decide) (by decide) (by decide) c4 im4 hpc4 hnt4 hnp4 hld4
      let cJ5 := { setSReg c4 .x1 0xa24#32 with pc := 0x984#32 }
      obtain ⟨tr5, c5, im5, hcm5, hex5, hpc5, hnt5, hnp5, hld5, hsp5, _⟩ :=
        c3_mul_drain_x13_exec cJ5 im4 0x0fa0#32 0xa24#32 w5a w5b hcv.2.2.2.2.2.2.2.2.1
          hcv.2.2.2.2.2.2.2.2.2.1
          (by decide) (by decide) (by decide) rfl
          (by simp only [cJ5, setSReg_trapped, hnt4]) (by simp only [cJ5, setSReg_pendingWb, hnp4])
          hld4 (by simp only [cJ5, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hsp4])
          (by simp only [cJ5, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hj6 := c3_jal_x13 0xa24 .x1 (-160) 2 0x984#32 0xa26#32 cert_c3P1JW6
        (by decide) (by decide) (by decide) (by decide) c5 im5 hpc5 hnt5 hnp5 hld5
      let cJ6 := { setSReg c5 .x1 0xa26#32 with pc := 0x984#32 }
      obtain ⟨tr6, c6, im6, hcm6, hex6, hpc6, hnt6, hnp6, hld6, hsp6, _⟩ :=
        c3_mul_drain_x13_exec cJ6 im5 0x0fa0#32 0xa26#32 w6a w6b hcv.2.2.2.2.2.2.2.2.2.2.1
          hcv.2.2.2.2.2.2.2.2.2.2.2
          (by decide) (by decide) (by decide) rfl
          (by simp only [cJ6, setSReg_trapped, hnt5]) (by simp only [cJ6, setSReg_pendingWb, hnp5])
          hld5 (by simp only [cJ6, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hsp5])
          (by simp only [cJ6, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hjLp := c3_jal_x13 0xa26 .x0 (-30) 2 0xa08#32 0xa28#32 cert_c3P1JMaddLp
        (by decide) (by decide) (by decide) (by decide) c6 im6 hpc6 hnt6 hnp6 hld6
      obtain ⟨trR, hcmR, hexR⟩ := ih hrv { setSReg c6 .x0 0xa28#32 with pc := 0xa08#32 } im6
        rfl (by rw [setSReg_trapped]; exact hnt6) (by rw [setSReg_pendingWb]; exact hnp6) hld6
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]; exact hsp6)
      refine ⟨_, ?_,
        ((((((((hexH.trans hexM).trans
          (hj4.conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1, h.2.1⟩))).trans
          hex4).trans hj5).trans hex5).trans hj6).trans hex6).trans hjLp).trans hexR⟩
      simp only [commProj_append, hcmH, hcmM, show commProj [(0xa20#32, .pure)] = [] from rfl, hcm4,
        show commProj [(0xa22#32, .pure)] = [] from rfl, hcm5,
        show commProj [(0xa24#32, .pure)] = [] from rfl, hcm6,
        show commProj [(0xa26#32, .pure)] = [] from rfl, hcmR, List.append_nil]
      simp only [c3P1LoopComm, List.append_assoc]

/-! ## 4. Main Entry (`0x000..0xa68`) -/

private noncomputable def c3MainPro1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x9b0, .imm .addi .x2 .x2 (-32), 2), (0x9b2, .imm .addi .x27 .x0 4, 2)]
private noncomputable def c3MainPopBasicOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9b6, .fifoPop .x13 1, 2)]
private noncomputable def c3MainPopSOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9ba, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3MainInvNOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9be, .bin .add .x10 .x0 .x2, 2), (0x9c0, .bin .add .x11 .x0 .x2, 2),
   (0x9c2, .imm .addi .x12 .x0 0, 2)]
private noncomputable def c3MainPopROps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9c6, .imm .addi .x2 .x2 (-64), 2), (0x9c8, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3MainPopZOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9cc, .imm .addi .x10 .x2 32, 2)]
private noncomputable def c3MainMulU1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x9d2, .imm .addi .x10 .x2 32, 2), (0x9d4, .imm .addi .x11 .x2 32, 2),
   (0x9d6, .imm .addi .x12 .x2 64, 2)]
private noncomputable def c3MainMulU2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x9da, .bin .add .x10 .x0 .x2, 2), (0x9dc, .bin .add .x11 .x0 .x2, 2),
   (0x9de, .imm .addi .x12 .x2 64, 2)]
private noncomputable def c3MainPushU1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x9e2, .imm .addi .x10 .x2 32, 2)]
private noncomputable def c3MainPushU2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x9e6, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3MainShrinkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9ea, .imm .addi .x2 .x2 64, 2)]
private noncomputable def c3MainPopCurOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9ee, .fifoPop .x13 1, 2)]
private noncomputable def c3MainPopZfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9f2, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3MainInvPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x9f8, .bin .add .x10 .x0 .x2, 2), (0x9fa, .bin .add .x11 .x0 .x2, 2),
   (0x9fc, .imm .addi .x12 .x0 1, 2)]
private noncomputable def c3MainPushDpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xa00, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def c3MainExpP1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa06, .imm .addi .x2 .x2 (-64), 2)]

private theorem cert_c3MainPro1 : decodeMegaBlock 3 0x9b0 2 = some c3MainPro1Ops := by decide
private theorem cert_c3MainEvWait : checkEvWaitAt 3 0x9b4 .x13 2 = true := by decide
private theorem cert_c3MainPopBasic : decodeMegaBlock 3 0x9b6 1 = some c3MainPopBasicOps :=
    by decide
private theorem cert_c3MainBrBasic : checkBranchAt 3 0x9b8 0 .x13 .x0 168 2 = true := by decide
private theorem cert_c3MainPopS : decodeMegaBlock 3 0x9ba 1 = some c3MainPopSOps := by decide
private theorem cert_c3MainJPopS : checkJalAt 3 0x9bc .x1 (-44) 2 = true := by decide
private theorem cert_c3MainInvN : decodeMegaBlock 3 0x9be 3 = some c3MainInvNOps := by decide
private theorem cert_c3MainJInvN : checkJalAt 3 0x9c4 .x1 (-1608) 2 = true := by decide
private theorem cert_c3MainPopR : decodeMegaBlock 3 0x9c6 2 = some c3MainPopROps := by decide
private theorem cert_c3MainJPopR : checkJalAt 3 0x9ca .x1 (-58) 2 = true := by decide
private theorem cert_c3MainPopZ : decodeMegaBlock 3 0x9cc 1 = some c3MainPopZOps := by decide
private theorem cert_c3MainJPopZ : checkJalAt 3 0x9ce .x1 (-62) 2 = true := by decide
private theorem cert_c3MainJAck0 : checkJalAt 3 0x9d0 .x1 (-84) 2 = true := by decide
private theorem cert_c3MainMulU1 : decodeMegaBlock 3 0x9d2 3 = some c3MainMulU1Ops := by decide
private theorem cert_c3MainJMulU1 : checkJalAt 3 0x9d8 .x1 (-1872) 2 = true := by decide
private theorem cert_c3MainMulU2 : decodeMegaBlock 3 0x9da 3 = some c3MainMulU2Ops := by decide
private theorem cert_c3MainJMulU2 : checkJalAt 3 0x9e0 .x1 (-1880) 2 = true := by decide
private theorem cert_c3MainPushU1 : decodeMegaBlock 3 0x9e2 1 = some c3MainPushU1Ops := by decide
private theorem cert_c3MainJPushU1 : checkJalAt 3 0x9e4 .x1 (-68) 2 = true := by decide
private theorem cert_c3MainPushU2 : decodeMegaBlock 3 0x9e6 1 = some c3MainPushU2Ops := by decide
private theorem cert_c3MainJPushU2 : checkJalAt 3 0x9e8 .x1 (-72) 2 = true := by decide
private theorem cert_c3MainShrink : decodeMegaBlock 3 0x9ea 1 = some c3MainShrinkOps := by decide
private theorem cert_c3MainJWait0 : checkJalAt 3 0x9ec .x1 (-124) 2 = true := by decide
private theorem cert_c3MainPopCur : decodeMegaBlock 3 0x9ee 1 = some c3MainPopCurOps := by decide
private theorem cert_c3MainBrCur : checkBranchAt 3 0x9f0 0 .x13 .x0 112 2 = true := by decide
private theorem cert_c3MainPopZf : decodeMegaBlock 3 0x9f2 1 = some c3MainPopZfOps := by decide
private theorem cert_c3MainJPopZf : checkJalAt 3 0x9f4 .x1 (-100) 2 = true := by decide
private theorem cert_c3MainJAckP : checkJalAt 3 0x9f6 .x1 (-122) 2 = true := by decide
private theorem cert_c3MainInvP : decodeMegaBlock 3 0x9f8 3 = some c3MainInvPOps := by decide
private theorem cert_c3MainJInvP : checkJalAt 3 0x9fe .x1 (-1666) 2 = true := by decide
private theorem cert_c3MainPushDp : decodeMegaBlock 3 0xa00 1 = some c3MainPushDpOps := by decide
private theorem cert_c3MainJPushDp : checkJalAt 3 0xa02 .x1 (-98) 2 = true := by decide
private theorem cert_c3MainJWaitP : checkJalAt 3 0xa04 .x1 (-148) 2 = true := by decide
private theorem cert_c3MainExpP1 : decodeMegaBlock 3 0xa06 1 = some c3MainExpP1Ops := by decide

private theorem c3_main_p0a1a_exec (cIn : CSt) (im0 : Imem) (s : L32)
    (hsL : s.length = 8) (hs1 : 1 ≤ words32Nat s) (hsN : words32Nat s < n256)
    (hpc : cIn.pc = 0x9ba#32) (hnt : cIn.trapped = false) (hnp : cIn.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg cIn .x2 = 0x0fe0#32) :
    ∃ tr cIN imIN sInvM,
      commProj tr = s.map (.fifoPop 1) ∧
      CoreIoExec 3 tr (fun c im => c = cIn ∧ im = im0) (fun c im => c = cIN ∧ im = imIN) ∧
      cIN.pc = 0x9c6#32 ∧ cIN.trapped = false ∧ cIN.pendingWb = none ∧ MegaImemLoaded 3 imIN ∧
      getSReg cIN .x2 = 0x0fe0#32 ∧
      sInvM.length = 8 ∧ words32Nat sInvM = (ordInvChain (words32Nat s) * 2 ^ 256) % n256 ∧
      readWords imIN 0x0fe0#32 8 = sInvM := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  let rPS := evalMegaBlock c3MainPopSOps cIn im0 []
  have hblkPS := coreIoExec_of_megaBlock 3 1 0x9ba c3MainPopSOps cert_c3MainPopS cIn im0 []
    hpc hnt hnp hld (by simp [c3MainPopSOps, mpC, mp0, mpB])
  dsimp only at hblkPS
  have hjPS := coreIoExec_jal_tgt 3 0x9bc .x1 (-44) 2 0x990#32 0x9be#32 cert_c3MainJPopS
    (by decide) (by decide) (by decide) rPS.1 im0 (by rw [evalMegaBlock_pc, hpc]; decide)
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
  let cJPS := { setSReg rPS.1 .x1 0x9be#32 with pc := 0x990#32 }
  obtain ⟨trPS, cPS, imPS, hcmPS, hexPS, hpcPS, hntPS, hnpPS, hldPS, _, hrdS, hfrPS⟩ :=
    c3_pop8_x17_exec cJPS im0 0x0fe0#32 0x9be#32 s hsL rfl
      (by dsimp only [cJPS]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hnt)
      (by dsimp only [cJPS]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnp) hld
      (by simp only [cJPS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPS, rPS, c3MainPopSOps, evC, ev0, exB, ebA, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hsp])
      (by decide) (by decide) (by decide)
  have hspPS' : getSReg cPS .x2 = 0x0fe0#32 := by
    rw [hfrPS .x2 (by decide) (by decide) (by decide)]
    simp only [cJPS, rPS, c3MainPopSOps, evC, ev0, exB, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hsp]
  let rIN := evalMegaBlock c3MainInvNOps cPS imPS []
  have hblkIN := coreIoExec_of_megaBlock 3 3 0x9be c3MainInvNOps cert_c3MainInvN cPS imPS []
    hpcPS hntPS hnpPS hldPS (by simp [c3MainInvNOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkIN
  have hjIN := coreIoExec_jal_tgt 3 0x9c4 .x1 (-1608) 2 0x37c#32 0x9c6#32 cert_c3MainJInvN
    (by decide) (by decide) (by decide) rIN.1 imPS (by rw [evalMegaBlock_pc, hpcPS]; decide)
    ((evalMegaBlock_trapped ..).trans hntPS) ((evalMegaBlock_pendingWb ..).trans hnpPS) hldPS
  let cJIN := { setSReg rIN.1 .x1 0x9c6#32 with pc := 0x37c#32 }
  obtain ⟨trIN, cIN, imIN, sInvM, hcmIN, hexIN, hpcIN, hntIN, hnpIN, hldIN, _, hspIN, _,
    hsInvL, hrdSInv, hsInvSpec⟩ :=
    c3_inv_var_unified_exec cJIN imPS 0x0fe0#32 0x0fe0#32 0x0fe0#32 0x9c6#32 0#32 s hsL
      (Or.inl rfl) hs1 hsN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (by decide) (by decide) hrdS (Or.inl (by decide)) rfl
      (by dsimp only [cJIN]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntPS)
      (by dsimp only [cJIN]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpPS) hldPS
      (by simp only [cJIN, rIN, c3MainInvNOps, evC, ev0, exB, exI, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspPS'])
      (by simp only [cJIN, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJIN, rIN, c3MainInvNOps, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspPS'])
      (by simp only [cJIN, rIN, c3MainInvNOps, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspPS'])
      (by simp only [cJIN, rIN, c3MainInvNOps, evC, ev0, exB, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, i64w (0 : Int64) 0#32])
  simp only [↓reduceIte] at hsInvSpec
  refine ⟨_, cIN, imIN, sInvM, ?_,
    (((((hblkPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkIN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjIN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexIN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
    hpcIN, hntIN, hnpIN, hldIN, hspIN, hsInvL, hsInvSpec, hrdSInv⟩
  simp only [commProj_append, c3_commProj_evalMegaBlock_free c3MainPopSOps (by decide),
    show commProj [(0x9bc#32, .pure)] = [] from rfl, hcmPS,
    c3_commProj_evalMegaBlock_free c3MainInvNOps (by decide),
    show commProj [(0x9c4#32, .pure)] = [] from rfl, hcmIN, List.nil_append, List.append_nil]

private theorem c3_main_popR_prep_exec (cIN : CSt) (imIN : Imem)
    (hpcIN : cIN.pc = 0x9c6#32) (hntIN : cIN.trapped = false) (hnpIN : cIN.pendingWb = none)
    (hldIN : MegaImemLoaded 3 imIN) (hspIN : getSReg cIN .x2 = 0x0fe0#32) :
    ∃ tr cPR0,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = cIN ∧ im = imIN) (fun c im => c = cPR0 ∧ im = imIN) ∧
      cPR0.pc = 0x9ca#32 ∧ cPR0.trapped = false ∧ cPR0.pendingWb = none ∧
      getSReg cPR0 .x2 = 0x0fa0#32 ∧ getSReg cPR0 .x10 = 0x0fa0#32 := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hm64 : (-64 : Int64).toBitVec.setWidth 32 = 0xffffffc0#32 := by decide
  have hsp64 : (0x0fe0#32 : W32) + 0xffffffc0#32 = 0x0fa0#32 := by decide
  let rPR := evalMegaBlock c3MainPopROps cIN imIN []
  have hblkPR := coreIoExec_of_megaBlock 3 2 0x9c6 c3MainPopROps cert_c3MainPopR cIN imIN []
    hpcIN hntIN hnpIN hldIN (by simp [c3MainPopROps, mpC, mp0, mpB, mpI])
  dsimp only at hblkPR
  refine ⟨_, rPR.1, c3_commProj_evalMegaBlock_free c3MainPopROps (by decide) cIN imIN,
    hblkPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by rw [evalMegaBlock_pc, hpcIN]; decide,
    (evalMegaBlock_trapped ..).trans hntIN, (evalMegaBlock_pendingWb ..).trans hnpIN, ?_, ?_⟩
  · simp only [rPR, c3MainPopROps, evC, ev0, exB, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspIN, hm64, hsp64]
  · simp only [rPR, c3MainPopROps, evC, ev0, exB, exI, eiA, ebA,
        getSReg_with_pc, getSReg_setSReg_same _ hw10, getSReg_setSReg_same _ hw2,
        c3d_getSReg_x0, BitVec.zero_add, hspIN, hm64, hsp64]

private theorem c3_main_p0a1b_exec (cIN : CSt) (imIN : Imem) (r zMod sInvM : L32)
    (hrL : r.length = 8) (hzL : zMod.length = 8)
    (hrdSInv : readWords imIN 0x0fe0#32 8 = sInvM)
    (hpcIN : cIN.pc = 0x9c6#32) (hntIN : cIN.trapped = false) (hnpIN : cIN.pendingWb = none)
    (hldIN : MegaImemLoaded 3 imIN) (hspIN : getSReg cIN .x2 = 0x0fe0#32) :
    ∃ tr cA0 imPZ,
      commProj tr = r.map (.fifoPop 1) ++ zMod.map (.fifoPop 1) ++ [.evSet 0x200#24] ∧
      CoreIoExec 3 tr (fun c im => c = cIN ∧ im = imIN) (fun c im => c = cA0 ∧ im = imPZ) ∧
      cA0.pc = 0x9d2#32 ∧ cA0.trapped = false ∧ cA0.pendingWb = none ∧ MegaImemLoaded 3 imPZ ∧
      getSReg cA0 .x2 = 0x0fa0#32 ∧
      readWords imPZ 0x0fa0#32 8 = r ∧ readWords imPZ 0x0fc0#32 8 = zMod ∧
      readWords imPZ 0x0fe0#32 8 = sInvM := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  obtain ⟨trPR0, cPR0, hcmPR0, hblkPR, hpcPR0, hntPR0, hnpPR0, hspPR0, h10PR0⟩ :=
    c3_main_popR_prep_exec cIN imIN hpcIN hntIN hnpIN hldIN hspIN
  have hjPR := coreIoExec_jal_tgt 3 0x9ca .x1 (-58) 2 0x990#32 0x9cc#32 cert_c3MainJPopR
    (by decide) (by decide) (by decide) cPR0 imIN hpcPR0 hntPR0 hnpPR0 hldIN
  let cJPR := { setSReg cPR0 .x1 0x9cc#32 with pc := 0x990#32 }
  obtain ⟨trPR, cPR, imPR, hcmPR, hexPR, hpcPR, hntPR, hnpPR, hldPR, hagPR, hrdR, hfrPR⟩ :=
    c3_pop8_x17_exec cJPR imIN 0x0fa0#32 0x9cc#32 r hrL rfl
      (by dsimp only [cJPR]; rw [setSReg_trapped]; exact hntPR0)
      (by dsimp only [cJPR]; rw [setSReg_pendingWb]; exact hnpPR0) hldIN
      (by simp only [cJPR, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPR, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h10PR0])
      (by decide) (by decide) (by decide)
  have hspPR' : getSReg cPR .x2 = 0x0fa0#32 := by
    rw [hfrPR .x2 (by decide) (by decide) (by decide)]
    simp only [cJPR, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspPR0]
  let rPZ := evalMegaBlock c3MainPopZOps cPR imPR []
  have hblkPZ := coreIoExec_of_megaBlock 3 1 0x9cc c3MainPopZOps cert_c3MainPopZ cPR imPR []
    hpcPR hntPR hnpPR hldPR (by simp [c3MainPopZOps, mpC, mp0, mpI])
  dsimp only at hblkPZ
  have hjPZ := coreIoExec_jal_tgt 3 0x9ce .x1 (-62) 2 0x990#32 0x9d0#32 cert_c3MainJPopZ
    (by decide) (by decide) (by decide) rPZ.1 imPR (by rw [evalMegaBlock_pc, hpcPR]; decide)
    ((evalMegaBlock_trapped ..).trans hntPR) ((evalMegaBlock_pendingWb ..).trans hnpPR) hldPR
  let cJPZ := { setSReg rPZ.1 .x1 0x9d0#32 with pc := 0x990#32 }
  obtain ⟨trPZ, cPZ, imPZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hldPZ, hagPZ, hrdZ, hfrPZ⟩ :=
    c3_pop8_x17_exec cJPZ imPR 0x0fc0#32 0x9d0#32 zMod hzL rfl
      (by dsimp only [cJPZ]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntPR)
      (by dsimp only [cJPZ]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpPR) hldPR
      (by simp only [cJPZ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPZ, rPZ, c3MainPopZOps, evC, ev0, exI, eiA, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq,
              ↓reduceIte, hspPR', i64w (32 : Int64) 32#32]; decide)
      (by decide) (by decide) (by decide)
  have hspPZ' : getSReg cPZ .x2 = 0x0fa0#32 := by
    rw [hfrPZ .x2 (by decide) (by decide) (by decide)]
    simp only [cJPZ, rPZ, c3MainPopZOps, evC, ev0, exI, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspPR']
  have hjA0 := coreIoExec_jal_tgt 3 0x9d0 .x1 (-84) 2 0x97c#32 0x9d2#32 cert_c3MainJAck0
    (by decide) (by decide) (by decide) cPZ imPZ hpcPZ hntPZ hnpPZ hldPZ
  let cJA0 := { setSReg cPZ .x1 0x9d2#32 with pc := 0x97c#32 }
  obtain ⟨trA0, cA0, hcmA0, hexA0, hpcA0, hntA0, hnpA0, hfrA0⟩ :=
    c3_ack_c2_exec cJA0 imPZ 0x9d2#32 rfl
      (by simp only [cJA0, setSReg_trapped, hntPZ]) (by simp only [cJA0, setSReg_pendingWb, hnpPZ])
      hldPZ (by simp only [cJA0, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspA0' : getSReg cA0 .x2 = 0x0fa0#32 := by
    rw [hfrA0 .x2 (by decide)]
    simp only [cJA0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspPZ']
  have hrdSInvPZ : readWords imPZ 0x0fe0#32 8 = sInvM :=
    (readWords_eq_of_agreeOutside hagPZ (by decide) (by decide) (Or.inr (by decide))).trans
      ((readWords_eq_of_agreeOutside hagPR (by decide) (by decide) (Or.inr (by decide))).trans
        hrdSInv)
  have hrdRPZ : readWords imPZ 0x0fa0#32 8 = r :=
    (readWords_eq_of_agreeOutside hagPZ (by decide) (by decide) (Or.inl (by decide))).trans hrdR
  refine ⟨_, cA0, imPZ, ?_,
    (((((((hblkPR.trans
      (hjPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjA0.conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1, h.2.1⟩))).trans
      (hexA0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))),
    hpcA0, hntA0, hnpA0, hldPZ, hspA0', hrdRPZ, hrdZ, hrdSInvPZ⟩
  simp only [commProj_append, hcmPR0,
    show commProj [(0x9ca#32, .pure)] = [] from rfl, hcmPR,
    c3_commProj_evalMegaBlock_free c3MainPopZOps (by decide),
    show commProj [(0x9ce#32, .pure)] = [] from rfl, hcmPZ,
    show commProj [(0x9d0#32, .pure)] = [] from rfl, hcmA0, List.nil_append, List.append_assoc]

private theorem c3_main_p0a1_exec (cIn : CSt) (im0 : Imem) (s r zMod : L32)
    (hsL : s.length = 8) (hs1 : 1 ≤ words32Nat s) (hsN : words32Nat s < n256)
    (hrL : r.length = 8) (hzL : zMod.length = 8)
    (hpc : cIn.pc = 0x9ba#32) (hnt : cIn.trapped = false) (hnp : cIn.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg cIn .x2 = 0x0fe0#32) :
    ∃ tr cA0 imPZ sInvM,
      commProj tr = s.map (.fifoPop 1) ++ r.map (.fifoPop 1) ++ zMod.map (.fifoPop 1) ++
        [.evSet 0x200#24] ∧
      CoreIoExec 3 tr (fun c im => c = cIn ∧ im = im0) (fun c im => c = cA0 ∧ im = imPZ) ∧
      cA0.pc = 0x9d2#32 ∧ cA0.trapped = false ∧ cA0.pendingWb = none ∧ MegaImemLoaded 3 imPZ ∧
      getSReg cA0 .x2 = 0x0fa0#32 ∧
      sInvM.length = 8 ∧ words32Nat sInvM = (ordInvChain (words32Nat s) * 2 ^ 256) % n256 ∧
      readWords imPZ 0x0fa0#32 8 = r ∧ readWords imPZ 0x0fc0#32 8 = zMod ∧
      readWords imPZ 0x0fe0#32 8 = sInvM := by
  obtain ⟨trA, cIN, imIN, sInvM, hcmA, hexA, hpcIN, hntIN, hnpIN, hldIN, hspIN,
    hsInvL, hsInvSpec, hrdSInv⟩ :=
    c3_main_p0a1a_exec cIn im0 s hsL hs1 hsN hpc hnt hnp hld hsp
  obtain ⟨trB, cA0, imPZ, hcmB, hexB, hpcA0, hntA0, hnpA0, hldPZ, hspA0',
    hrdRPZ, hrdZ, hrdSInvPZ⟩ :=
    c3_main_p0a1b_exec cIN imIN r zMod sInvM hrL hzL hrdSInv hpcIN hntIN hnpIN hldIN hspIN
  exact ⟨_, cA0, imPZ, sInvM, by simp only [commProj_append, hcmA, hcmB, List.append_assoc],
    hexA.trans hexB, hpcA0, hntA0, hnpA0, hldPZ, hspA0', hsInvL, hsInvSpec,
    hrdRPZ, hrdZ, hrdSInvPZ⟩

private theorem c3_main_p0a2_exec (cA0 : CSt) (imPZ : Imem) (s r zMod sInvM : L32) (okCurve : W32)
    (hrL : r.length = 8) (hrN : words32Nat r < n256)
    (hzL : zMod.length = 8) (hzN : words32Nat zMod < n256)
    (hsInvL : sInvM.length = 8) (hsInvSpec : words32Nat sInvM =
      (ordInvChain (words32Nat s) * 2 ^ 256) % n256)
    (hrdRPZ : readWords imPZ 0x0fa0#32 8 = r) (hrdZ : readWords imPZ 0x0fc0#32 8 = zMod)
    (hrdSInvPZ : readWords imPZ 0x0fe0#32 8 = sInvM)
    (hpcA0 : cA0.pc = 0x9d2#32) (hntA0 : cA0.trapped = false) (hnpA0 : cA0.pendingWb = none)
    (hldPZ : MegaImemLoaded 3 imPZ) (hspA0' : getSReg cA0 .x2 = 0x0fa0#32) :
    let u1W := natToWords32 8 (ordMul (words32Nat zMod) (ordInvChain (words32Nat s)))
    let u2W := natToWords32 8 (ordMul (words32Nat r) (ordInvChain (words32Nat s)))
    ∃ tr cCur imU2,
      commProj tr = u1W.map (.fifoPush 1) ++ u2W.map (.fifoPush 1) ++
        [.evWait 0x100#32, .evClr 0x100#24, .fifoPop 1 okCurve] ∧
      CoreIoExec 3 tr (fun c im => c = cA0 ∧ im = imPZ) (fun c im => c = cCur ∧ im = imU2) ∧
      cCur.pc = 0x9f0#32 ∧ cCur.trapped = false ∧ cCur.pendingWb = none ∧ MegaImemLoaded 3 imU2 ∧
      getSReg cCur .x2 = 0x0fe0#32 ∧ getSReg cCur .x13 = okCurve := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hsInvLtN : words32Nat sInvM < n256 := by rw [hsInvSpec]; exact Nat.mod_lt _ n256_pos
  let rMU1 := evalMegaBlock c3MainMulU1Ops cA0 imPZ []
  have hblkMU1 := coreIoExec_of_megaBlock 3 3 0x9d2 c3MainMulU1Ops cert_c3MainMulU1 cA0 imPZ []
    hpcA0 hntA0 hnpA0 hldPZ (by simp [c3MainMulU1Ops, mpC, mp0, mpI])
  dsimp only at hblkMU1
  have hjMU1 := coreIoExec_jal_tgt 3 0x9d8 .x1 (-1872) 2 0x288#32 0x9da#32 cert_c3MainJMulU1
    (by decide) (by decide) (by decide) rMU1.1 imPZ (by rw [evalMegaBlock_pc, hpcA0]; decide)
    ((evalMegaBlock_trapped ..).trans hntA0) ((evalMegaBlock_pendingWb ..).trans hnpA0) hldPZ
  let cJMU1 := { setSReg rMU1.1 .x1 0x9da#32 with pc := 0x288#32 }
  obtain ⟨trMU1, cMU1, imU1, hcmMU1, hexMU1, hpcMU1, hntMU1, hnpMU1, hldU1, _, hspU1, hpresU1,
    hrdU1⟩ :=
    fe_mul_mod_n_exec cJMU1 imPZ 0x0fc0#32 0x0fc0#32 0x0fe0#32 0x0fa0#32 0x9da#32 zMod sInvM
      hzL hsInvL hzN hsInvLtN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (Or.inl (by decide)) (by decide) (by decide) hrdZ (Or.inl (by decide)) (by decide) (by decide)
      hrdSInvPZ (Or.inl (by decide)) rfl
      (by dsimp only [cJMU1]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntA0)
      (by dsimp only [cJMU1]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpA0) hldPZ
      (by simp only [cJMU1, rMU1, c3MainMulU1Ops, evC, ev0, exI, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspA0'])
      (by simp only [cJMU1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJMU1, rMU1, c3MainMulU1Ops, evC, ev0, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspA0', i64w (32 : Int64) 32#32]; decide)
      (by simp only [cJMU1, rMU1, c3MainMulU1Ops, evC, ev0, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspA0', i64w (32 : Int64) 32#32]; decide)
      (by simp only [cJMU1, rMU1, c3MainMulU1Ops, evC, ev0, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspA0', i64w (64 : Int64) 64#32]; decide)
  have hmulEq : ∀ x, ordMontMul x (words32Nat sInvM) = ordMul x (ordInvChain (words32Nat s)) :=
    fun x => by
    rw [hsInvSpec]
    unfold ordMontMul ordMul
    have hRR : (2 ^ 256 * n256RInv) % n256 = 1 := n256R_mul_RInv_mod
    calc (x * ((ordInvChain (words32Nat s) * 2 ^ 256) % n256) * n256RInv) % n256
        = (x * ((ordInvChain (words32Nat s) * 2 ^ 256) % n256 * n256RInv)) % n256 :=
          by rw [Nat.mul_assoc]
      _ = (x * ((ordInvChain (words32Nat s) * 2 ^ 256) % n256 * n256RInv % n256)) % n256 := by
          rw [Nat.mul_mod x, Nat.mul_mod x, Nat.mod_mod]
      _ = (x * (ordInvChain (words32Nat s) * 2 ^ 256 * n256RInv % n256)) % n256 := by
          rw [Nat.mod_mul_mod]
      _ = (x * (ordInvChain (words32Nat s) * 2 ^ 256 * n256RInv)) % n256 := by
          rw [Nat.mul_mod x, Nat.mul_mod x, Nat.mod_mod]
      _ = (x * ordInvChain (words32Nat s) * (2 ^ 256 * n256RInv)) % n256 := by congr 1; grind
      _ = ((x * ordInvChain (words32Nat s)) % n256 * ((2 ^ 256 * n256RInv) % n256)) % n256 :=
          Nat.mul_mod _ _ _
      _ = (x * ordInvChain (words32Nat s)) % n256 := by rw [hRR, Nat.mul_one, Nat.mod_mod]
  rw [hmulEq] at hrdU1
  have hrdRU1 : readWords imU1 0x0fa0#32 8 = r := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdRPZ
    rw [readWords_length] at hi
    rw [readWords_getElem imU1 _ 8 i hi (by decide), readWords_getElem imPZ _ 8 i hi (by decide)]
    have hidx : ((0x0fa0#32 + w32 (4 * i)).extractLsb' 2 10).toNat = 1000 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]; lia
    exact hpresU1 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
      (Or.inl (by simp only [BitVec.toNat_ofNat]; lia))
  have hrdSInvU1 : readWords imU1 0x0fe0#32 8 = sInvM := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdSInvPZ
    rw [readWords_length] at hi
    rw [readWords_getElem imU1 _ 8 i hi (by decide), readWords_getElem imPZ _ 8 i hi (by decide)]
    have hidx : ((0x0fe0#32 + w32 (4 * i)).extractLsb' 2 10).toNat = 1016 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]; lia
    exact hpresU1 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
      (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
  let rMU2 := evalMegaBlock c3MainMulU2Ops cMU1 imU1 []
  have hblkMU2 := coreIoExec_of_megaBlock 3 3 0x9da c3MainMulU2Ops cert_c3MainMulU2 cMU1 imU1 []
    hpcMU1 hntMU1 hnpMU1 hldU1 (by simp [c3MainMulU2Ops, mpC, mp0, mpB, mpI])
  dsimp only at hblkMU2
  have hjMU2 := coreIoExec_jal_tgt 3 0x9e0 .x1 (-1880) 2 0x288#32 0x9e2#32 cert_c3MainJMulU2
    (by decide) (by decide) (by decide) rMU2.1 imU1 (by rw [evalMegaBlock_pc, hpcMU1]; decide)
    ((evalMegaBlock_trapped ..).trans hntMU1) ((evalMegaBlock_pendingWb ..).trans hnpMU1) hldU1
  let cJMU2 := { setSReg rMU2.1 .x1 0x9e2#32 with pc := 0x288#32 }
  obtain ⟨trMU2, cMU2, imU2, hcmMU2, hexMU2, hpcMU2, hntMU2, hnpMU2, hldU2, _, hspU2, hpresU2,
    hrdU2⟩ :=
    fe_mul_mod_n_exec cJMU2 imU1 0x0fa0#32 0x0fa0#32 0x0fe0#32 0x0fa0#32 0x9e2#32 r sInvM
      hrL hsInvL hrN hsInvLtN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (Or.inl (by decide)) (by decide) (by decide) hrdRU1 (Or.inl (by decide)) (by decide)
        (by decide)
      hrdSInvU1 (Or.inl (by decide)) rfl
      (by dsimp only [cJMU2]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntMU1)
      (by dsimp only [cJMU2]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpMU1) hldU1
      (by simp only [cJMU2, rMU2, c3MainMulU2Ops, evC, ev0, exB, exI,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspU1])
      (by simp only [cJMU2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJMU2, rMU2, c3MainMulU2Ops, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspU1])
      (by simp only [cJMU2, rMU2, c3MainMulU2Ops, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspU1])
      (by simp only [cJMU2, rMU2, c3MainMulU2Ops, evC, ev0, exB, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspU1, i64w (64 : Int64) 64#32]; decide)
  rw [hmulEq] at hrdU2
  let u1W := natToWords32 8 (ordMul (words32Nat zMod) (ordInvChain (words32Nat s)))
  let u2W := natToWords32 8 (ordMul (words32Nat r) (ordInvChain (words32Nat s)))
  have hrdU1' : readWords imU2 0x0fc0#32 8 = u1W := by
    refine (List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_).trans hrdU1
    rw [readWords_length] at hi
    rw [readWords_getElem imU2 _ 8 i hi (by decide), readWords_getElem imU1 _ 8 i hi (by decide)]
    have hidx : ((0x0fc0#32 + w32 (4 * i)).extractLsb' 2 10).toNat = 1008 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]; lia
    exact hpresU2 _ (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
      (Or.inr (by simp only [BitVec.toNat_ofNat]; lia))
  let rPU1 := evalMegaBlock c3MainPushU1Ops cMU2 imU2 []
  have hblkPU1 := coreIoExec_of_megaBlock 3 1 0x9e2 c3MainPushU1Ops cert_c3MainPushU1 cMU2 imU2 []
    hpcMU2 hntMU2 hnpMU2 hldU2 (by simp [c3MainPushU1Ops, mpC, mp0, mpI])
  dsimp only at hblkPU1
  have hjPU1 := coreIoExec_jal_tgt 3 0x9e4 .x1 (-68) 2 0x9a0#32 0x9e6#32 cert_c3MainJPushU1
    (by decide) (by decide) (by decide) rPU1.1 imU2 (by rw [evalMegaBlock_pc, hpcMU2]; decide)
    ((evalMegaBlock_trapped ..).trans hntMU2) ((evalMegaBlock_pendingWb ..).trans hnpMU2) hldU2
  let cJPU1 := { setSReg rPU1.1 .x1 0x9e6#32 with pc := 0x9a0#32 }
  obtain ⟨trPU1, cPU1, hcmPU1, hexPU1, hpcPU1, hntPU1, hnpPU1, hfrPU1⟩ :=
    c3_push8_x17_exec cJPU1 imU2 0x0fc0#32 0x9e6#32 u1W (natToWords32_length ..) rfl
      (by dsimp only [cJPU1]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntMU2)
      (by dsimp only [cJPU1]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpMU2) hldU2
      (by simp only [cJPU1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPU1, rPU1, c3MainPushU1Ops, evC, ev0, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspU2,
              i64w (32 : Int64) 32#32]; decide)
      (by decide) (by decide) hrdU1'
  have hspPU1' : getSReg cPU1 .x2 = 0x0fa0#32 := by
    rw [hfrPU1 .x2 (by decide) (by decide) (by decide)]
    simp only [cJPU1, rPU1, c3MainPushU1Ops, evC, ev0, exI, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspU2]
  let rPU2 := evalMegaBlock c3MainPushU2Ops cPU1 imU2 []
  have hblkPU2 := coreIoExec_of_megaBlock 3 1 0x9e6 c3MainPushU2Ops cert_c3MainPushU2 cPU1 imU2 []
    hpcPU1 hntPU1 hnpPU1 hldU2 (by simp [c3MainPushU2Ops, mpC, mp0, mpB])
  dsimp only at hblkPU2
  have hjPU2 := coreIoExec_jal_tgt 3 0x9e8 .x1 (-72) 2 0x9a0#32 0x9ea#32 cert_c3MainJPushU2
    (by decide) (by decide) (by decide) rPU2.1 imU2 (by rw [evalMegaBlock_pc, hpcPU1]; decide)
    ((evalMegaBlock_trapped ..).trans hntPU1) ((evalMegaBlock_pendingWb ..).trans hnpPU1) hldU2
  let cJPU2 := { setSReg rPU2.1 .x1 0x9ea#32 with pc := 0x9a0#32 }
  obtain ⟨trPU2, cPU2, hcmPU2, hexPU2, hpcPU2, hntPU2, hnpPU2, hfrPU2⟩ :=
    c3_push8_x17_exec cJPU2 imU2 0x0fa0#32 0x9ea#32 u2W (natToWords32_length ..) rfl
      (by dsimp only [cJPU2]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntPU1)
      (by dsimp only [cJPU2]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpPU1) hldU2
      (by simp only [cJPU2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPU2, rPU2, c3MainPushU2Ops, evC, ev0, exB, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspPU1'])
      (by decide) (by decide) hrdU2
  have hspPU2' : getSReg cPU2 .x2 = 0x0fa0#32 := by
    rw [hfrPU2 .x2 (by decide) (by decide) (by decide)]
    simp only [cJPU2, rPU2, c3MainPushU2Ops, evC, ev0, exB, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspPU1']
  let rSh := evalMegaBlock c3MainShrinkOps cPU2 imU2 []
  have hblkSh := coreIoExec_of_megaBlock 3 1 0x9ea c3MainShrinkOps cert_c3MainShrink cPU2 imU2 []
    hpcPU2 hntPU2 hnpPU2 hldU2 (by simp [c3MainShrinkOps, mpC, mp0, mpI])
  dsimp only at hblkSh
  have hspSh : getSReg rSh.1 .x2 = 0x0fe0#32 := by
    simp only [rSh, c3MainShrinkOps, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_same _ hw2, hspPU2']; decide
  have hjW0 := coreIoExec_jal_tgt 3 0x9ec .x1 (-124) 2 0x970#32 0x9ee#32 cert_c3MainJWait0
    (by decide) (by decide) (by decide) rSh.1 imU2 (by rw [evalMegaBlock_pc, hpcPU2]; decide)
    ((evalMegaBlock_trapped ..).trans hntPU2) ((evalMegaBlock_pendingWb ..).trans hnpPU2) hldU2
  let cJW0 := { setSReg rSh.1 .x1 0x9ee#32 with pc := 0x970#32 }
  obtain ⟨trW0, cW0, hcmW0, hexW0, hpcW0, hntW0, hnpW0, hfrW0⟩ :=
    c3_wait_c2_exec cJW0 imU2 0x9ee#32 rfl
      (by dsimp only [cJW0]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntPU2)
      (by dsimp only [cJW0]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpPU2) hldU2
      (by simp only [cJW0, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW0' : getSReg cW0 .x2 = 0x0fe0#32 := by
    rw [hfrW0 .x2 (by decide) (by decide)]
    simp only [cJW0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspSh]
  have hblkCur := c3_pop1_x13 0x9ee okCurve 0x9f0#32 cert_c3MainPopCur (by decide)
    cW0 imU2 hpcW0 hntW0 hnpW0 hldU2
  let cCur := { setSReg cW0 .x13 okCurve with pc := 0x9f0#32 }
  refine ⟨_, cCur, imU2, ?_,
    ((((((((((hblkMU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjMU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexMU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkMU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjMU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexMU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjPU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPU1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hjPU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hexPU2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hblkSh.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hjW0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      hexW0 |>.trans
      (hblkCur.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)),
    rfl, by dsimp only [cCur]; rw [setSReg_trapped]; exact hntW0,
    by dsimp only [cCur]; rw [setSReg_pendingWb]; exact hnpW0, hldU2,
    by simp only [cCur, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hspW0'],
    by simp only [cCur, getSReg_with_pc, getSReg_setSReg_same _ hw13]⟩
  simp only [commProj_append, c3_commProj_evalMegaBlock_free c3MainMulU1Ops (by decide),
    show commProj [(0x9d8#32, .pure)] = [] from rfl, hcmMU1,
    c3_commProj_evalMegaBlock_free c3MainMulU2Ops (by decide),
    show commProj [(0x9e0#32, .pure)] = [] from rfl, hcmMU2,
    c3_commProj_evalMegaBlock_free c3MainPushU1Ops (by decide),
    show commProj [(0x9e4#32, .pure)] = [] from rfl, hcmPU1,
    c3_commProj_evalMegaBlock_free c3MainPushU2Ops (by decide),
    show commProj [(0x9e8#32, .pure)] = [] from rfl, hcmPU2,
    c3_commProj_evalMegaBlock_free c3MainShrinkOps (by decide),
    show commProj [(0x9ec#32, .pure)] = [] from rfl, hcmW0,
    show commProj [(0x9ee#32, .fifoPop 1 okCurve)] = [.fifoPop 1 okCurve] from rfl,
    List.nil_append, List.append_assoc]
  rfl

private theorem c3_main_p0b_exec (cIn : CSt) (imU2 : Imem) (zFinal dP : L32)
    (hzfL : zFinal.length = 8) (hzf1 : 1 ≤ words32Nat zFinal) (hzfP : words32Nat zFinal < p256)
    (hdpL : dP.length = 8) (hdpP : words32Nat dP < p256)
    (hdpMod : (words32Nat dP * words32Nat zFinal) % p256 = 2 ^ 600 % p256)
    (hpc : cIn.pc = 0x9f2#32) (hnt : cIn.trapped = false) (hnp : cIn.pendingWb = none)
    (hldU2 : MegaImemLoaded 3 imU2) (hspCur : getSReg cIn .x2 = 0x0fe0#32) :
    ∃ tr cEx imIP,
      commProj tr = zFinal.map (.fifoPop 1) ++ [.evSet 0x200#24] ++
        dP.map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24] ∧
      CoreIoExec 3 tr (fun c im => c = cIn ∧ im = imU2)
        (fun c im => (∃ v, c = setSReg cEx .x13 v) ∧ im = imIP) ∧
      cEx.pc = 0xa08#32 ∧ cEx.trapped = false ∧ cEx.pendingWb = none ∧ MegaImemLoaded 3 imIP ∧
      getSReg cEx .x2 = 0x0fa0#32 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rPZf := evalMegaBlock c3MainPopZfOps cIn imU2 []
  have hblkPZf := coreIoExec_of_megaBlock 3 1 0x9f2 c3MainPopZfOps cert_c3MainPopZf cIn imU2 []
    hpc hnt hnp hldU2 (by simp [c3MainPopZfOps, mpC, mp0, mpB])
  dsimp only at hblkPZf
  have hjPZf := coreIoExec_jal_tgt 3 0x9f4 .x1 (-100) 2 0x990#32 0x9f6#32 cert_c3MainJPopZf
    (by decide) (by decide) (by decide) rPZf.1 imU2 (by rw [evalMegaBlock_pc, hpc]; decide)
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hldU2
  let cJPZf := { setSReg rPZf.1 .x1 0x9f6#32 with pc := 0x990#32 }
  obtain ⟨trPZf, cPZf, imPZf, hcmPZf, hexPZf, hpcPZf, hntPZf, hnpPZf, hldPZf, _, hrdZf, hfrPZf⟩ :=
    c3_pop8_x17_exec cJPZf imU2 0x0fe0#32 0x9f6#32 zFinal hzfL rfl
      (by dsimp only [cJPZf]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hnt)
      (by dsimp only [cJPZf]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnp) hldU2
      (by simp only [cJPZf, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPZf, rPZf, c3MainPopZfOps, evC, ev0, exB, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspCur])
      (by decide) (by decide) (by decide)
  have hspPZf' : getSReg cPZf .x2 = 0x0fe0#32 := by
    rw [hfrPZf .x2 (by decide) (by decide) (by decide)]
    simp only [cJPZf, rPZf, c3MainPopZfOps, evC, ev0, exB, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspCur]
  have hjAP := coreIoExec_jal_tgt 3 0x9f6 .x1 (-122) 2 0x97c#32 0x9f8#32 cert_c3MainJAckP
    (by decide) (by decide) (by decide) cPZf imPZf hpcPZf hntPZf hnpPZf hldPZf
  let cJAP := { setSReg cPZf .x1 0x9f8#32 with pc := 0x97c#32 }
  obtain ⟨trAP, cAP, hcmAP, hexAP, hpcAP, hntAP, hnpAP, hfrAP⟩ :=
    c3_ack_c2_exec cJAP imPZf 0x9f8#32 rfl
      (by simp only [cJAP, setSReg_trapped, hntPZf]) (by simp only [cJAP, setSReg_pendingWb,
        hnpPZf])
      hldPZf (by simp only [cJAP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspAP' : getSReg cAP .x2 = 0x0fe0#32 := by
    rw [hfrAP .x2 (by decide)]
    simp only [cJAP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspPZf']
  let rIP := evalMegaBlock c3MainInvPOps cAP imPZf []
  have hblkIP := coreIoExec_of_megaBlock 3 3 0x9f8 c3MainInvPOps cert_c3MainInvP cAP imPZf []
    hpcAP hntAP hnpAP hldPZf (by simp [c3MainInvPOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkIP
  have hjIP := coreIoExec_jal_tgt 3 0x9fe .x1 (-1666) 2 0x37c#32 0xa00#32 cert_c3MainJInvP
    (by decide) (by decide) (by decide) rIP.1 imPZf (by rw [evalMegaBlock_pc, hpcAP]; decide)
    ((evalMegaBlock_trapped ..).trans hntAP) ((evalMegaBlock_pendingWb ..).trans hnpAP) hldPZf
  let cJIP := { setSReg rIP.1 .x1 0xa00#32 with pc := 0x37c#32 }
  obtain ⟨trIP, cIP, imIP, osDp, hcmIP, hexIP, hpcIP, hntIP, hnpIP, hldIP, _, hspIP, _,
    hosDpL, hrdDp, hdpSpec⟩ :=
    c3_inv_var_unified_exec cJIP imPZf 0x0fe0#32 0x0fe0#32 0x0fe0#32 0xa00#32 1#32 zFinal hzfL
      (Or.inr rfl) hzf1 hzfP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (by decide) (by decide) hrdZf (Or.inl (by decide)) rfl
      (by dsimp only [cJIP]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntAP)
      (by dsimp only [cJIP]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpAP) hldPZf
      (by simp only [cJIP, rIP, c3MainInvPOps, evC, ev0, exB, exI, getSReg_with_pc,
              getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, hspAP'])
      (by simp only [cJIP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJIP, rIP, c3MainInvPOps, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspAP'])
      (by simp only [cJIP, rIP, c3MainInvPOps, evC, ev0, exB, exI, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
              getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq,
              ↓reduceIte, c3d_getSReg_x0, BitVec.zero_add, hspAP'])
      (by simp only [cJIP, rIP, c3MainInvPOps, evC, ev0, exB, exI, eiA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, i64w (1 : Int64) 1#32])
  have hosDpEq : osDp = dP := by
    simp only [show (1#32 : W32) ≠ 0#32 by decide, ↓reduceIte] at hdpSpec
    have hval := c3_dP_unique hzf1 hzfP hdpSpec.1 hdpP hdpSpec.2 hdpMod
    have h1 : natToWords32 8 (words32Nat osDp) = osDp := hosDpL ▸ natToWords32_words32Nat osDp
    have h2 : natToWords32 8 (words32Nat dP) = dP := hdpL ▸ natToWords32_words32Nat dP
    rw [← h1, ← h2, hval]
  rw [hosDpEq] at hrdDp
  let rPDp := evalMegaBlock c3MainPushDpOps cIP imIP []
  have hblkPDp := coreIoExec_of_megaBlock 3 1 0xa00 c3MainPushDpOps cert_c3MainPushDp cIP imIP []
    hpcIP hntIP hnpIP hldIP (by simp [c3MainPushDpOps, mpC, mp0, mpB])
  dsimp only at hblkPDp
  have hjPDp := coreIoExec_jal_tgt 3 0xa02 .x1 (-98) 2 0x9a0#32 0xa04#32 cert_c3MainJPushDp
    (by decide) (by decide) (by decide) rPDp.1 imIP (by rw [evalMegaBlock_pc, hpcIP]; decide)
    ((evalMegaBlock_trapped ..).trans hntIP) ((evalMegaBlock_pendingWb ..).trans hnpIP) hldIP
  let cJPDp := { setSReg rPDp.1 .x1 0xa04#32 with pc := 0x9a0#32 }
  obtain ⟨trPDp, cPDp, hcmPDp, hexPDp, hpcPDp, hntPDp, hnpPDp, hfrPDp⟩ :=
    c3_push8_x17_exec cJPDp imIP 0x0fe0#32 0xa04#32 dP hdpL rfl
      (by dsimp only [cJPDp]; rw [setSReg_trapped, evalMegaBlock_trapped]; exact hntIP)
      (by dsimp only [cJPDp]; rw [setSReg_pendingWb, evalMegaBlock_pendingWb]; exact hnpIP) hldIP
      (by simp only [cJPDp, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPDp, rPDp, c3MainPushDpOps, evC, ev0, exB, ebA,
              getSReg_with_pc, getSReg_setSReg_ite _ hw1,
              getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, c3d_getSReg_x0,
              BitVec.zero_add, hspIP])
      (by decide) (by decide) hrdDp
  have hspPDp' : getSReg cPDp .x2 = 0x0fe0#32 := by
    rw [hfrPDp .x2 (by decide) (by decide) (by decide)]
    simp only [cJPDp, rPDp, c3MainPushDpOps, evC, ev0, exB, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hspIP]
  have hjWP := coreIoExec_jal_tgt 3 0xa04 .x1 (-148) 2 0x970#32 0xa06#32 cert_c3MainJWaitP
    (by decide) (by decide) (by decide) cPDp imIP hpcPDp hntPDp hnpPDp hldIP
  let cJWP := { setSReg cPDp .x1 0xa06#32 with pc := 0x970#32 }
  obtain ⟨trWP, cWP, hcmWP, hexWP, hpcWP, hntWP, hnpWP, hfrWP⟩ :=
    c3_wait_c2_exec cJWP imIP 0xa06#32 rfl
      (by simp only [cJWP, setSReg_trapped, hntPDp]) (by simp only [cJWP, setSReg_pendingWb,
        hnpPDp])
      hldIP (by simp only [cJWP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspWP' : getSReg cWP .x2 = 0x0fe0#32 := by
    rw [hfrWP .x2 (by decide) (by decide)]
    simp only [cJWP, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hspPDp']
  let cEx := { setSReg cWP .x2 0x0fa0#32 with pc := 0xa08#32 }
  have hblkEx : CoreIoExec 3 [(0xa06#32, .pure)]
      (fun c im => (∃ v, c = setSReg cWP .x13 v) ∧ im = imIP)
      (fun c im => (∃ v, c = setSReg cEx .x13 v) ∧ im = imIP) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg cWP .x13 v
    have hspv : getSReg cv .x2 = 0x0fe0#32 := by
      simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspWP']
    have h := coreIoExec_of_megaBlock 3 1 0xa06 c3MainExpP1Ops cert_c3MainExpP1 cv imIP []
      (by rw [setSReg_pc]; exact hpcWP) (by rw [setSReg_trapped]; exact hntWP)
      (by rw [setSReg_pendingWb]; exact hnpWP) hldIP
      (by simp [c3MainExpP1Ops, mpC, mp0, mpI])
    dsimp only [c3MainExpP1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp] at h
    have hpcv : cv.pc = 0xa06#32 := by rw [setSReg_pc]; exact hpcWP
    have hsub : (0x0fe0#32 : W32) + (-64 : Int64).toBitVec.setWidth 32 = 0x0fa0#32 := by decide
    rw [hpcv, hspv, hsub] at h
    exact h.conseq (fun _ _ hp => hp) fun c im ⟨hc, him, _⟩ =>
      ⟨⟨v, by rw [hc]; dsimp only [cEx, cv]
              rw [c3d_setSReg_x13_comm cWP .x2 v 0x0fa0#32 (by decide)]; rfl⟩, him⟩
  refine ⟨_, cEx, imIP, ?_,
    ((((((((((hblkPZf.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hjPZf.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexPZf.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjAP.conseq (fun _ _ h => h) (fun _ _ h => ⟨c3d_to_x13 h.1, h.2.1⟩))).trans
      (hexAP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkIP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjIP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexIP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkPDp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjPDp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
      (hexPDp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hjWP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      hexWP |>.trans hblkEx,
    rfl, by dsimp only [cEx]; rw [setSReg_trapped]; exact hntWP,
    by dsimp only [cEx]; rw [setSReg_pendingWb]; exact hnpWP, hldIP,
    by simp [cEx, getSReg_with_pc, getSReg_setSReg_same _ hw2]⟩
  simp only [commProj_append, c3_commProj_evalMegaBlock_free c3MainPopZfOps (by decide),
    show commProj [(0x9f4#32, .pure)] = [] from rfl, hcmPZf,
    show commProj [(0x9f6#32, .pure)] = [] from rfl, hcmAP,
    c3_commProj_evalMegaBlock_free c3MainInvPOps (by decide),
    show commProj [(0x9fe#32, .pure)] = [] from rfl, hcmIP,
    c3_commProj_evalMegaBlock_free c3MainPushDpOps (by decide),
    show commProj [(0xa02#32, .pure)] = [] from rfl, hcmPDp,
    show commProj [(0xa04#32, .pure)] = [] from rfl, hcmWP,
    show commProj [(0xa06#32, .pure)] = [] from rfl,
    List.nil_append, List.append_nil, List.append_assoc]

theorem c3_main_exec (c0 : CSt) (im0 : Imem) (d : C3RunData) (hv : d.valid)
    (hpc : c0.pc = 0x000#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr,
      commProj tr = c3MainComm d ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 3 ∧ MegaImemLoaded 3 im) := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  let rSt := evalMegaBlock c3StartOps c0 im0 []
  have hblkSt := coreIoExec_of_megaBlock 3 1 0x000 c3StartOps cert_c3Start c0 im0 []
    hpc hnt hnp hld (by simp [c3StartOps, mpC, mp0, mpI])
  dsimp only at hblkSt
  have hspSt : getSReg rSt.1 .x2 = 0x1000#32 := by
    simp only [rSt, c3StartOps, evC, ev0, exI, eiL, getSReg_with_pc,
        getSReg_setSReg_same _ hw2]; decide
  have hjMain := coreIoExec_jal_tgt 3 0x004 .x0 2476 4 0x9b0#32 0x008#32 cert_c3StartJ
    (by decide) (by decide) (by decide) rSt.1 im0 (by rw [evalMegaBlock_pc, hpc]; decide)
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
  let cM0 := { rSt.1 with pc := 0x9b0#32 }
  let rPro1 := evalMegaBlock c3MainPro1Ops cM0 im0 []
  have hblkPro1 := coreIoExec_of_megaBlock 3 2 0x9b0 c3MainPro1Ops cert_c3MainPro1 cM0 im0 []
    rfl ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
    (by simp [c3MainPro1Ops, mpC, mp0, mpI])
  dsimp only at hblkPro1
  have hpcPro1 : rPro1.1.pc = 0x9b4#32 := by rw [evalMegaBlock_pc]; dsimp only [cM0]; decide
  have hntPro1 : rPro1.1.trapped = false :=
    (evalMegaBlock_trapped ..).trans ((evalMegaBlock_trapped ..).trans hnt)
  have hnpPro1 : rPro1.1.pendingWb = none :=
    (evalMegaBlock_pendingWb ..).trans ((evalMegaBlock_pendingWb ..).trans hnp)
  have hspPro1 : getSReg rPro1.1 .x2 = 0x0fe0#32 := by
    simp only [rPro1, c3MainPro1Ops, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
        cM0, hspSt]
    decide
  have hmaskPro1 : rPro1.1.eventMask = 4#32 := by
    change getSReg rPro1.1 .x27 = 4#32
    simp only [rPro1, c3MainPro1Ops, evC, ev0, exI, eiA, getSReg_with_pc,
        getSReg_setSReg_same _ hw27, c3d_getSReg_x0, BitVec.zero_add,
        i64w (4 : Int64) 4#32]
  have hevW := coreIoExec_evWait 3 0x9b4 .x13 2 0x9b6#32 cert_c3MainEvWait (by decide)
    rPro1.1 im0 hpcPro1 hntPro1 hnpPro1 hld (by rw [hmaskPro1]; decide)
  rw [hmaskPro1] at hevW
  let cProW := { rPro1.1 with pc := 0x9b6#32 }
  have hevW' : CoreIoExec 3 [(0x9b4#32, .evWait 4#32)]
      (fun c im => c = rPro1.1 ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cProW .x13 v) ∧ im = im0) :=
    hevW.conseq (fun _ _ h => h) fun c im ⟨v, hc, him, _⟩ =>
      ⟨⟨v, by rw [hc]; dsimp only [cProW]; cases rPro1.1; rfl⟩, him⟩
  have hpopB := c3_pop1_x13 0x9b6 d.okBasic 0x9b8#32 cert_c3MainPopBasic (by decide)
    cProW im0 rfl hntPro1 hnpPro1 hld
  let cPro := { setSReg cProW .x13 d.okBasic with pc := 0x9b8#32 }
  have hntPro : cPro.trapped = false :=
    by dsimp only [cPro, cProW]; rw [setSReg_trapped]; exact hntPro1
  have hnpPro : cPro.pendingWb = none :=
    by dsimp only [cPro, cProW]; rw [setSReg_pendingWb]; exact hnpPro1
  have hspPro : getSReg cPro .x2 = 0x0fe0#32 := by
    simp only [cPro, cProW, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hspPro1]
  have h13Pro : getSReg cPro .x13 = d.okBasic := by
    simp only [cPro, getSReg_with_pc, getSReg_setSReg_same _ hw13]
  obtain ⟨trHdr, hcmHdr, hexHdr⟩ : ∃ tr,
      commProj tr = [.evWait 4#32, .fifoPop 1 d.okBasic] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cPro ∧ im = im0) := by
    refine ⟨_, ?_,
      ((((hblkSt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hjMain.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkPro1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        hevW').trans (hpopB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))⟩
    simp only [commProj_append, c3_commProj_evalMegaBlock_free c3StartOps (by decide),
      show commProj [(0x004#32, .pure)] = [] from rfl,
      c3_commProj_evalMegaBlock_free c3MainPro1Ops (by decide),
      show commProj [(0x9b4#32, .evWait 4#32)] = [.evWait 4#32] from rfl,
      show commProj [(0x9b6#32, .fifoPop 1 d.okBasic)] = [.fifoPop 1 d.okBasic] from rfl,
      List.nil_append, List.cons_append]
  have hbrB := coreIoExec_branch_tgt 3 0x9b8 0 .x13 .x0 168 2 0xa60#32 0x9ba#32 cert_c3MainBrBasic
    (by decide) (by decide) (by decide) cPro im0 rfl hntPro hnpPro hld
  by_cases hB0 : d.okBasic = 0#32
  · have hcT : branchCond 0 (getSReg cPro .x13) (getSReg cPro .x0) = true := by
      rw [h13Pro, hB0, c3d_getSReg_x0]; rfl
    have hbrB' : CoreIoExec 3 [(0x9b8#32, .pure)] (fun c im => c = cPro ∧ im = im0)
        (fun c im => c = { cPro with pc := 0xa60#32 } ∧ im = im0) :=
      c3d_br_drop (by simpa [hcT] using hbrB)
    obtain ⟨trD, hcmD, hexD⟩ := c3_done32_exec { cPro with pc :=
      0xa60#32 } im0 rfl hntPro hnpPro hld
    refine ⟨_, ?_, (hexHdr.trans hbrB').trans hexD⟩
    unfold c3MainComm; rw [ite_eq_left hB0]
    simp only [commProj_append, hcmHdr, show commProj [(0x9b8#32, .pure)] = [] from rfl,
      hcmD, List.nil_append, List.append_assoc]
  · obtain ⟨hsL, hs1, hsN, hrL, hrN, hzL, hzN, hvCur⟩ := hv hB0
    have hcF : branchCond 0 (getSReg cPro .x13) (getSReg cPro .x0) = false := by
      rw [h13Pro, c3d_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hB0
    have hbrB' : CoreIoExec 3 [(0x9b8#32, .pure)] (fun c im => c = cPro ∧ im = im0)
        (fun c im => c = { cPro with pc := 0x9ba#32 } ∧ im = im0) :=
      c3d_br_drop (by simpa [hcF] using hbrB)
    obtain ⟨tr0a1, cA0, imPZ, sInvM, hcm0a1, hex0a1, hpcA0, hntA0, hnpA0, hldPZ, hspA0',
      hsInvL, hsInvSpec, hrdRPZ, hrdZ, hrdSInvPZ⟩ :=
      c3_main_p0a1_exec { cPro with pc := 0x9ba#32 } im0 d.s d.r d.zMod hsL hs1 hsN hrL hzL
        rfl hntPro hnpPro hld (by rw [getSReg_with_pc]; exact hspPro)
    obtain ⟨tr0a2, cCur, imU2, hcm0a2, hex0a2, hpcCur, hntCur, hnpCur, hldU2, hspCur, h13Cur⟩ :=
      c3_main_p0a2_exec cA0 imPZ d.s d.r d.zMod sInvM d.okCurve hrL hrN hzL hzN hsInvL hsInvSpec
        hrdRPZ hrdZ hrdSInvPZ hpcA0 hntA0 hnpA0 hldPZ hspA0'
    have hbrC := coreIoExec_branch_tgt 3 0x9f0 0 .x13 .x0 112 2 0xa60#32 0x9f2#32 cert_c3MainBrCur
      (by decide) (by decide) (by decide) cCur imU2 hpcCur hntCur hnpCur hldU2
    by_cases hC0 : d.okCurve = 0#32
    · have hcT : branchCond 0 (getSReg cCur .x13) (getSReg cCur .x0) = true := by
        rw [h13Cur, hC0, c3d_getSReg_x0]; rfl
      have hbrC' : CoreIoExec 3 [(0x9f0#32, .pure)] (fun c im => c = cCur ∧ im = imU2)
          (fun c im => c = { cCur with pc := 0xa60#32 } ∧ im = imU2) :=
        c3d_br_drop (by simpa [hcT] using hbrC)
      obtain ⟨trD, hcmD, hexD⟩ := c3_done32_exec { cCur with pc :=
        0xa60#32 } imU2 rfl hntCur hnpCur hldU2
      refine ⟨_, ?_, ((((hexHdr.trans hbrB').trans hex0a1).trans hex0a2).trans hbrC').trans hexD⟩
      unfold c3MainComm; rw [ite_eq_right hB0, ite_eq_left hC0]
      simp only [commProj_append, hcmHdr, show commProj [(0x9b8#32, .pure)] = [] from rfl,
        hcm0a1, hcm0a2, show commProj [(0x9f0#32, .pure)] = [] from rfl, hcmD,
        List.nil_append, List.append_assoc]
    · obtain ⟨hzfL, hzf1, hzfP, hdpL, hdpP, hdpMod, hcmdsV⟩ := hvCur hC0
      have hcF : branchCond 0 (getSReg cCur .x13) (getSReg cCur .x0) = false := by
        rw [h13Cur, c3d_getSReg_x0]; simp only [branchCond, beq_eq_false_iff_ne]; exact hC0
      have hbrC' : CoreIoExec 3 [(0x9f0#32, .pure)] (fun c im => c = cCur ∧ im = imU2)
          (fun c im => c = { cCur with pc := 0x9f2#32 } ∧ im = imU2) :=
        c3d_br_drop (by simpa [hcF] using hbrC)
      obtain ⟨tr0b, cEx, imIP, hcm0b, hex0b, hpcEx, hntEx, hnpEx, hldIP, hspEx⟩ :=
        c3_main_p0b_exec { cCur with pc := 0x9f2#32 } imU2 d.zFinal d.dP hzfL hzf1 hzfP
          hdpL hdpP hdpMod rfl hntCur hnpCur hldU2 (by rw [getSReg_with_pc]; exact hspCur)
      obtain ⟨trP1, hcmP1, hexP1⟩ :=
        c3_p1_loop_exec d.cmds hcmdsV cEx imIP hpcEx hntEx hnpEx hldIP hspEx
      refine ⟨_, ?_,
        (((((hexHdr.trans hbrB').trans hex0a1).trans hex0a2).trans hbrC').trans hex0b).trans hexP1⟩
      unfold c3MainComm; rw [ite_eq_right hB0, ite_eq_right hC0]
      simp only [commProj_append, hcmHdr, show commProj [(0x9b8#32, .pure)] = [] from rfl,
        hcm0a1, hcm0a2, show commProj [(0x9f0#32, .pure)] = [] from rfl, hcm0b, hcmP1,
        List.nil_append, List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
