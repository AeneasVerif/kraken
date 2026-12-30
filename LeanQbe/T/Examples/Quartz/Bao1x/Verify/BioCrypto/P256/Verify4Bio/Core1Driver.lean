/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Phase1

/-!
# Core 1 Full End-to-End Driver (`P256.Verify4Bio.Core1Driver`)

Complete `CoreIoExec 1` verification of `p256_verify_mega_c1.S` from reset (`pc = 0x0000`) through
Phase 0 helper loop, `u1`/`u2` sparse wNAF encoding, Shamir MSB-to-LSB merge loop (`.Lc1_sh_lp`),
tail doublings, Phase 2 helper loop, and clean halt (`pc = megaHaltPc 1 = 0x07a0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 1 Merge-Loop Specification & Full Input Bundle -/

inductive C1MergeStep where
  | load
  | madd (dbls : List C1DblData) (m : C1MaddData)

def c1PickEntry (r1 r2 : List WnafRec) : Nat → Nat → Option (BitVec 16 × Nat × Nat)
  | 0, 0 => none
  | 0, m2 + 1 => some (wnafRecHw 16 (r2.getD m2 ⟨0, false, 0⟩), 0, m2)
  | m1 + 1, 0 => some (wnafRecHw 0 (r1.getD m1 ⟨0, false, 0⟩), m1, 0)
  | m1 + 1, m2 + 1 =>
    let a := r1.getD m1 ⟨0, false, 0⟩
    let b := r2.getD m2 ⟨0, false, 0⟩
    if a.bitPos < b.bitPos then some (wnafRecHw 16 b, m1 + 1, m2)
    else some (wnafRecHw 0 a, m1, m2 + 1)

def c1IdxOfHw (hw : BitVec 16) : Nat := ((hw.zeroExtend 32) &&& 31#32).toNat

def c1BitOfHw (hw : BitVec 16) : Nat := ((hw.zeroExtend 32).ushiftRight 7).toNat

def c1ShamirValid (r1 r2 : List WnafRec) :
    Nat → Nat → Nat → Bool → Nat → List C1MergeStep → List C1DblData → Prop
  | 0, _, _, isInf, curPos, steps, tailDbls =>
    steps = [] ∧ tailDbls.length = (if isInf then 0 else curPos) ∧
    ∀ d ∈ tailDbls, d.valid
  | f + 1, n1, n2, isInf, curPos, steps, tailDbls =>
    match c1PickEntry r1 r2 n1 n2 with
    | none => False
    | some (hw, n1', n2') =>
      let tgtBit := c1BitOfHw hw
      match isInf, steps with
      | true, .load :: rest =>
        c1ShamirValid r1 r2 f n1' n2' false tgtBit rest tailDbls
      | false, .madd dbls m :: rest =>
        tgtBit ≤ curPos ∧ dbls.length = curPos - tgtBit ∧
        (∀ d ∈ dbls, d.valid) ∧ m.valid ∧
        let isInf' := match m.resp with | .inf => true | _ => false
        c1ShamirValid r1 r2 f n1' n2' isInf' tgtBit rest tailDbls
      | _, _ => False

noncomputable def c1ShamirComm (tblXQ : Fin 4 → L32) (r1 r2 : List WnafRec) :
    Nat → Nat → Nat → Bool → L32 → List C1MergeStep → List C1DblData → List BioIoOp
  | 0, _, _, isInf, accX, _, tailDbls =>
    if isInf then [] else (c1DblSeqComm accX tailDbls).1
  | f + 1, n1, n2, isInf, accX, steps, tailDbls =>
    match c1PickEntry r1 r2 n1 n2 with
    | none => []
    | some (hw, n1', n2') =>
      let entry := hw.zeroExtend 32
      let idx := c1IdxOfHw hw
      let x2 := if h : idx < 20 then c1XTableWord tblXQ idx h else []
      match isInf, steps with
      | true, .load :: rest =>
        c1LoadBodyComm entry x2 ++ c1ShamirComm tblXQ r1 r2 f n1' n2' false x2 rest tailDbls
      | false, .madd dbls m :: rest =>
        let dRes := c1DblSeqComm accX dbls
        let mRes := c1MaddBodySpec entry x2 dRes.2 m
        dRes.1 ++ mRes.1 ++ c1ShamirComm tblXQ r1 r2 f n1' n2' mRes.2.2 mRes.2.1 rest tailDbls
      | _, _ => []

structure C1RunData where
  okBasic : W32
  p0Ops : List C1HelperOp
  okCurve : W32
  u1 : L32
  u2 : L32
  steps : List C1MergeStep
  tailDbls : List C1DblData
  p2Ops : List C1HelperOp

def C1RunData.valid (d : C1RunData) (st0 : C1HelperState) : Prop :=
  (d.okBasic = 0#32 ∨ d.okBasic = 1#32) ∧
  (d.okBasic ≠ 0#32 →
    (∀ op ∈ d.p0Ops, op.valid) ∧
    (d.okCurve = 0#32 ∨ d.okCurve = 1#32) ∧
    (d.okCurve ≠ 0#32 →
      let stP0 := (c1HelperLoopSpec st0 d.p0Ops).2
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      d.u1.length = 8 ∧ d.u2.length = 8 ∧
      (∀ j : Fin 4, words32Nat (stP0.tblXQ j) < p256) ∧
      c1ShamirValid r1 r2 (r1.length + r2.length) r1.length r2.length
        true 0 d.steps d.tailDbls ∧
      (∀ op ∈ d.p2Ops, op.valid)))

noncomputable def c1MainComm (d : C1RunData) (st0 stP2 : C1HelperState) : List BioIoOp :=
  let hdr := [.evWait 2#32, .fifoPop 0 d.okBasic]
  if d.okBasic = 0#32 then
    hdr ++ [.evSet 8#24, .halt]
  else
    let (p0Comm, stP0) := c1HelperLoopSpec st0 d.p0Ops
    let mid := hdr ++ p0Comm ++ [.fifoPop 0 d.okCurve]
    if d.okCurve = 0#32 then
      mid ++ [.evSet 8#24, .halt]
    else
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      let p1Comm :=
        d.u1.map (.fifoPop 0) ++ d.u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ++
        c1ShamirComm stP0.tblXQ r1 r2 (r1.length + r2.length) r1.length r2.length
          true [] d.steps d.tailDbls ++
        [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 d.p2Ops).1 ++
        [.evSet 8#24, .halt]
      mid ++ p1Comm

/-! ## 2. Pure Halfword & Ordering Helpers -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_lhu {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalHalfAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lhu rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest ((imemReadHalf im (getSReg c base + ofs.toBitVec.setWidth 32)).zeroExtend 32)
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 1 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 1 rest (stepPc c sz) im' pops) :
    MegaBlockPre 1 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_slli {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 <<< imm.toBitVec.toNat = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_srli {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1.ushiftRight imm.toBitVec.toNat = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_add {pc sz rd rs1 rs2 rest c im pops v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops := by
  subst h1 h2 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lui {pc sz rd rs1} {imm : Int64} {rest c im imF pops cm P} {v : W32}
    (hv : (imm.toBitVec.setWidth 32) <<< (12 : Nat) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .lui rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_slli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 <<< imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_srli {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1.ushiftRight imm.toBitVec.toNat = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lhu {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : (imemReadHalf im (bv + ofs32)).zeroExtend 32 = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lhu rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_pop {pc sz rd fid rest c im imF v pops cm P}
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im imF (v :: pops) (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 1 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 1 im)
    (hpre : MegaBlockPre 1 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 1 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 1 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 1 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 1 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 1 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _)

private theorem c1_getSReg_x0_d (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c1_setSReg_x13_ow (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c
  rfl

private theorem c1_tblXQ_read_of_words {im0 im1 : Imem} {tblXQ : Fin 4 → L32}
    (hpres : ∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (j : Fin 4) : readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j := by
  rw [← htbl j]
  have hS := c1Slot_toNat (k := 5 + j.val) (by lia)
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
  have hwi : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c1Slot (5 + j.val)).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    lia
  exact hpres _ (by lia)

private theorem nat_testBit_lt_pow {a k i : Nat} (ha : a < 2 ^ k) (hi : k ≤ i) :
    a.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi))]
  rfl

private theorem list_getD_eq {α : Type} {l : List α} {i : Nat} {d : α} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem nat_shiftLeft_or_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by lia
    rw [decide_eq_false hge, Bool.false_and, Bool.false_or]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by lia)
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ∣ q := by
      have hd2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by lia)
      rw [Nat.pow_succ] at hd2
      rcases hd2 with ⟨q2, hq2⟩
      exact ⟨q2, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
        (by rw [← hq, hq2]; grind)⟩
    rcases hq2 with ⟨q', rfl⟩
    have hmul : a * 2 ^ k + b = b + (a * (2 * q')) * 2 ^ i := by
      rw [hq]
      grind
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    simp only [Nat.one_and_eq_mod_two]
    rw [Nat.mul_left_comm a 2 q', Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := by lia
    rw [decide_eq_true hge, Bool.true_and, nat_testBit_lt_pow hb hge, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [show i = k + (i - k) by lia, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm a (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hb, Nat.add_zero]
      simp [Nat.add_sub_cancel_left]
    rw [hdiv]

private theorem wnafRecHw_fields (baseIdx : Nat) (r : WnafRec)
    (hbp : r.bitPos ≤ 256) (habs : r.absVal < 32)
    (hbase : (baseIdx = 0 ∧ r.absVal < 32) ∨ (baseIdx = 16 ∧ r.absVal < 8)) :
    let hw := wnafRecHw baseIdx r
    (hw.zeroExtend 32).ushiftRight 7 = w32 r.bitPos ∧
    c1BitOfHw hw = r.bitPos ∧
    c1IdxOfHw hw < 20 := by
  let idx := (r.absVal >>> 1) + baseIdx
  have hidxLt : idx < 20 := by
    dsimp only [idx]
    have : r.absVal >>> 1 = r.absVal / 2 := Nat.shiftRight_eq_div_pow ..
    rcases hbase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> lia
  let sgn : Nat := if r.isNeg then 1 else 0
  have hsgnLe : sgn ≤ 1 := by dsimp only [sgn]; cases r.isNeg <;> decide
  have hlow : (if r.isNeg then 1 <<< 5 else 0) ||| idx = sgn * 32 + idx := by
    dsimp only [sgn]
    cases r.isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.zero_or]
    · simp only [↓reduceIte, Nat.one_mul]
      exact nat_shiftLeft_or_add (a := 1) (b := idx) (k := 5) (by lia)
  have hpack : ((r.bitPos <<< 7) ||| (if r.isNeg then 1 <<< 5 else 0) ||| idx) =
      r.bitPos * 128 + (sgn * 32 + idx) := by
    rw [Nat.or_assoc, hlow]
    have hlt128 : sgn * 32 + idx < 2 ^ 7 := by lia
    exact nat_shiftLeft_or_add (a := r.bitPos) (b := sgn * 32 + idx) (k := 7) hlt128
  have hlt16 : r.bitPos * 128 + (sgn * 32 + idx) < 2 ^ 16 := by lia
  have hhwN : (wnafRecHw baseIdx r).toNat = r.bitPos * 128 + (sgn * 32 + idx) := by
    simp only [wnafRecHw, BitVec.toNat_ofNat]
    rw [hpack, Nat.mod_eq_of_lt hlt16]
  have hzN : ((wnafRecHw baseIdx r).zeroExtend 32).toNat = (wnafRecHw baseIdx r).toNat := by
    change ((wnafRecHw baseIdx r).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
  have hlt128 : sgn * 32 + idx < 128 := by lia
  have hsh : ((wnafRecHw baseIdx r).zeroExtend 32).ushiftRight 7 = w32 r.bitPos := by
    apply BitVec.eq_of_toNat_eq
    rw [show ((wnafRecHw baseIdx r).zeroExtend 32).ushiftRight 7 =
      ((wnafRecHw baseIdx r).zeroExtend 32) >>> 7 from rfl, BitVec.toNat_ushiftRight,
      hzN, hhwN, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 from rfl,
      Nat.mul_comm r.bitPos 128, Nat.mul_add_div (by decide : 0 < 128),
      Nat.div_eq_of_lt hlt128, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hidxEq : c1IdxOfHw (wnafRecHw baseIdx r) = idx := by
    dsimp only [c1IdxOfHw]
    rw [BitVec.toNat_and, hzN, hhwN, show (31#32 : W32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 5 = 32 from rfl]
    have hmul : r.bitPos * 128 + (sgn * 32 + idx) = idx + (r.bitPos * 4 + sgn) * 32 := by lia
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by lia)]
  exact ⟨hsh, by simp only [c1BitOfHw, hsh, BitVec.toNat_ofNat]; lia, by rw [hidxEq]; lia⟩

private theorem wnafOrdered_absVal {w minB : Nat} {rs : List WnafRec}
    (ho : WnafOrdered w minB rs) : ∀ r ∈ rs, r.absVal < 2 ^ (w - 1) := by
  induction rs generalizing minB with
  | nil =>
    intro _ h
    simp at h
  | cons x xs ih =>
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact ho.2.2.1
    · exact ih ho.2.2.2 r hr'

private theorem slt_idx_zero (n : Nat) (hn : n ≤ 65) :
    branchCond 2 (w32 n + 0xffffffff#32) 0#32 = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ m =>
    have hEq : w32 (m + 1) + 0xffffffff#32 = w32 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    rw [hEq]
    have hi : (w32 m).toInt = (m : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      lia
    simp only [branchCond, BitVec.slt, hi, show (0#32 : W32).toInt = 0 from rfl]
    simp [show ¬ ((m : Int) < 0) by lia]

private theorem w32_idx_pred (m : Nat) (_hm : m < 65) :
    w32 (m + 1) + 0xffffffff#32 = w32 m ∧
    w32 m + (-1 : Int64).toBitVec.setWidth 32 = w32 m + 0xffffffff#32 := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  refine ⟨?_, by rw [hm1]⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-! ## 3. Merge-Pick Step (`0x652..0x6be`) & Inductive Shamir Loop (`0x652..0x7a0`) -/

private noncomputable def c1ShLdIdxOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x652, .lw .x13 .x2 552, 4), (0x656, .lw .x14 .x2 556, 4)]
private noncomputable def c1ShLd1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x65e, .imm .slli .x15 .x13 1, 4), (0x662, .imm .addi .x5 .x2 288, 4),
   (0x666, .bin .add .x5 .x5 .x15, 2), (0x668, .lhu .x11 .x5 0, 4)]
private noncomputable def c1ShLd2CmpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x670, .imm .slli .x15 .x14 1, 4), (0x674, .imm .addi .x5 .x2 376, 4),
   (0x678, .bin .add .x5 .x5 .x15, 2), (0x67a, .lhu .x12 .x5 0, 4),
   (0x67e, .imm .srli .x5 .x11 7, 4), (0x682, .imm .srli .x6 .x12 7, 4)]
private noncomputable def c1ShTake1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x68a, .bin .add .x9 .x0 .x11, 2), (0x68c, .imm .addi .x13 .x13 (-1), 2),
   (0x68e, .sw .x13 .x2 552, 4)]
private noncomputable def c1ShLd2OnlyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x698, .imm .slli .x15 .x14 1, 4), (0x69c, .imm .addi .x5 .x2 376, 4),
   (0x6a0, .bin .add .x5 .x5 .x15, 2), (0x6a2, .lhu .x12 .x5 0, 4)]
private noncomputable def c1ShTake2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x6a6, .bin .add .x9 .x0 .x12, 2), (0x6a8, .imm .addi .x14 .x14 (-1), 2),
   (0x6aa, .sw .x14 .x2 556, 4)]
private noncomputable def c1ShDispOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6ae, .sw .x9 .x2 572, 4), (0x6b2, .imm .srli .x13 .x9 7, 4),
   (0x6b6, .lw .x14 .x2 568, 4)]
private theorem cert_shLdIdx : decodeMegaBlock 1 0x652 2 = some c1ShLdIdxOps := by decide
private theorem cert_shBrI1 : checkBranchAt 1 0x65a 2 .x13 .x0 58 4 = true := by decide
private theorem cert_shLd1 : decodeMegaBlock 1 0x65e 4 = some c1ShLd1Ops := by decide
private theorem cert_shBrI2a : checkBranchAt 1 0x66c 2 .x14 .x0 30 4 = true := by decide
private theorem cert_shLd2C : decodeMegaBlock 1 0x670 6 = some c1ShLd2CmpOps := by decide
private theorem cert_shBrCmp : checkBranchAt 1 0x686 4 .x5 .x6 32 4 = true := by decide
private theorem cert_shTk1 : decodeMegaBlock 1 0x68a 3 = some c1ShTake1Ops := by decide
private theorem cert_shJTk1 : checkJalAt 1 0x692 .x0 28 2 = true := by decide
private theorem cert_shBrI2b : checkBranchAt 1 0x694 2 .x14 .x0 226 4 = true := by decide
private theorem cert_shLd2O : decodeMegaBlock 1 0x698 4 = some c1ShLd2OnlyOps := by decide
private theorem cert_shTk2 : decodeMegaBlock 1 0x6a6 3 = some c1ShTake2Ops := by decide
private theorem cert_shDisp : decodeMegaBlock 1 0x6ae 3 = some c1ShDispOps := by decide
private theorem cert_shBrInf : checkBranchAt 1 0x6ba 1 .x14 .x0 32 2 = true := by decide

private theorem c1_sh_dispatch_exec (c0 : CSt) (im0 : Imem) (entry : W32) (tgtBit : Nat)
    (isInf : Bool) (hent : entry.ushiftRight 7 = w32 tgtBit)
    (hinfRd : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hpc : c0.pc = 0x6ae#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) (h9 : getSReg c0 .x9 = entry) :
    let im1 := im0.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = (if isInf then 0x6da#32 else 0x6bc#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x13 = w32 tgtBit ∧
      imemAgreeOutside im0 im1 1023 1024 := by
  have h572S : isMegaStackWordAddr 1 (c1Sp + 572#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568L : isLocalWordAddr (c1Sp + 568#32) := by refine ⟨?_, ?_⟩ <;> decide
  let im1 := im0.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
  have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h572S
  have hag1 : imemAgreeOutside im0 im1 1023 1024 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 572#32) (by decide) (by decide) (by decide)
  have hinf1 : im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 := by
    rw [hag1 _ (Or.inl (by decide)), hinfRd]
  obtain ⟨cA, tr0, hcm0, hblk, hpc0, hnt0, hnp0, hsp0, h13_0, h14_0⟩ :=
    run_blk cert_shDisp hpc hnt hnp hld (imF := im1)
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x13 = w32 tgtBit ∧
        getSReg c .x14 = (if isInf then 1#32 else 0#32))
      (pre_sw hsp (i64w 572 572#32) h572S fun _ =>
        pre_srli (v := w32 tgtBit) (by sreg; exact h9) (by rw [i64n 7 7]; exact hent) <|
        pre_lw (by sreg; exact hsp) (i64w 568 568#32) h568L fun _ => trivial)
      (ev_sw hsp h9 (i64w 572 572#32) <|
        ev_srli (v := w32 tgtBit) (by sreg; exact h9) (by rw [i64n 7 7]; exact hent) <|
        ev_lw (by sreg; exact hsp) (i64w 568 568#32) hinf1 <|
        ev_done ⟨by sreg; exact hsp, by sreg, by sreg⟩)
  have hbr := coreIoExec_branch_tgt 1 0x6ba 1 .x14 .x0 32 2 0x6da#32 0x6bc#32 cert_shBrInf
    (by decide) (by decide) (by decide) cA im1 (hpc0.trans (by decide)) hnt0 hnp0 hld1
  have hcond : branchCond 1 (getSReg cA .x14) (getSReg cA .x0) = isInf := by
    rw [h14_0, gr_x0]; cases isInf <;> rfl
  have hbr' : CoreIoExec 1 [(0x6ba#32, .pure)] (fun c im => c = cA ∧ im = im1)
      (fun c im => c = { cA with pc := if isInf then 0x6da#32 else 0x6bc#32 } ∧ im = im1 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
    simpa [hcond] using hbr
  exact ⟨_, { cA with pc := if isInf then 0x6da#32 else 0x6bc#32 },
    by
      rw [commProj_append, hcm0]
      rfl, ct hblk hbr', rfl, hnt0, hnp0, hld1,
    (getSReg_with_pc ..).trans hsp0, (getSReg_with_pc ..).trans h13_0, hag1⟩

private theorem c1_sh_pick_exec (c0 : CSt) (im0 : Imem) (r1 r2 : List WnafRec)
    (n1 n2 : Nat) (hn1 : n1 ≤ r1.length) (hn2 : n2 ≤ r2.length)
    (hr1L : r1.length ≤ 43) (hr2L : r2.length ≤ 65)
    (hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32)
    (hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8)
    (hhw1 : readWnafHws im0 (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0))
    (hhw2 : readWnafHws im0 (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16))
    (hi1 : im0.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32)
    (hi2 : im0.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32)
    (hpc : c0.pc = 0x652#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    match c1PickEntry r1 r2 n1 n2 with
    | none =>
      ∃ tr c1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x776#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c1Sp
    | some (hw, n1', n2') =>
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
  have h552S : isMegaStackWordAddr 1 (c1Sp + 552#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h556S : isMegaStackWordAddr 1 (c1Sp + 556#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h552L : isLocalWordAddr (c1Sp + 552#32) := isMegaStackWordAddr_local h552S
  have h556L : isLocalWordAddr (c1Sp + 556#32) := isMegaStackWordAddr_local h556S
  obtain ⟨c0A, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, hsp0, h13_0, h14_0⟩ :=
    run_blk cert_shLdIdx hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x13 = w32 n1 + 0xffffffff#32 ∧
        getSReg c .x14 = w32 n2 + 0xffffffff#32)
      (pre_lw hsp (i64w 552 552#32) h552L fun _ =>
        pre_lw (by sreg; exact hsp) (i64w 556 556#32) h556L fun _ => trivial)
      (ev_lw hsp (i64w 552 552#32) hi1 <|
        ev_lw (by sreg; exact hsp) (i64w 556 556#32) hi2 <|
        ev_done ⟨by sreg; exact hsp, by sreg, by sreg⟩)
  have hbr1 := coreIoExec_branch_tgt 1 0x65a 2 .x13 .x0 58 4 0x694#32 0x65e#32 cert_shBrI1
    (by decide) (by decide) (by decide) c0A im0 (hpc0.trans (by decide)) hnt0 hnp0 hld
  have hhalf1 : ∀ (m : Nat) (hm : m < r1.length),
      let addr := c1Sp + 288#32 + (w32 m <<< 1)
      isLocalHalfAddr (addr + 0#32) ∧ imemReadHalf im0 (addr + 0#32) = wnafRecHw 0 r1[m] := by
    intro m hm
    have hsh : (w32 m <<< 1) = w32 (2 * m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      lia
    have hbase : (c1Sp + 288#32).toNat = 3808 := by decide
    have hadd : (c1Sp + 288#32 + w32 (2 * m)).toNat = 3808 + 2 * m := by
      rw [w32_add_nat_eq _ _ (by lia), hbase]
    have hrd : imemReadHalf im0 (c1Sp + 288#32 + w32 (2 * m)) = wnafRecHw 0 r1[m] := by
      rw [← readWnafHws_getElem im0 (c1Sp + 288#32) r1.length m hm]
      have h2 := congrArg (fun l => l[m]?) hhw1
      rw [List.getElem?_eq_getElem (by rw [readWnafHws_length]; exact hm),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hm), List.getElem_map] at h2
      exact Option.some.inj h2
    exact ⟨by simp only [hsh, BitVec.add_zero, isLocalHalfAddr]; lia,
      by simp only [hsh, BitVec.add_zero, hrd]⟩
  have hhalf2 : ∀ (m : Nat) (hm : m < r2.length),
      let addr := c1Sp + 376#32 + (w32 m <<< 1)
      isLocalHalfAddr (addr + 0#32) ∧ imemReadHalf im0 (addr + 0#32) = wnafRecHw 16 r2[m] := by
    intro m hm
    have hsh : (w32 m <<< 1) = w32 (2 * m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      lia
    have hbase : (c1Sp + 376#32).toNat = 3896 := by decide
    have hadd : (c1Sp + 376#32 + w32 (2 * m)).toNat = 3896 + 2 * m := by
      rw [w32_add_nat_eq _ _ (by lia), hbase]
    have hrd : imemReadHalf im0 (c1Sp + 376#32 + w32 (2 * m)) = wnafRecHw 16 r2[m] := by
      rw [← readWnafHws_getElem im0 (c1Sp + 376#32) r2.length m hm]
      have h2 := congrArg (fun l => l[m]?) hhw2
      rw [List.getElem?_eq_getElem (by rw [readWnafHws_length]; exact hm),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hm), List.getElem_map] at h2
      exact Option.some.inj h2
    exact ⟨by simp only [hsh, BitVec.add_zero, isLocalHalfAddr]; lia,
      by simp only [hsh, BitVec.add_zero, hrd]⟩
  have hTake2 : ∀ (cT : CSt) (m2 : Nat) (hw : BitVec 16), m2 < 65 →
      cT.pc = 0x6a6#32 → cT.trapped = false → cT.pendingWb = none →
      getSReg cT .x2 = c1Sp → getSReg cT .x12 = hw.zeroExtend 32 →
      getSReg cT .x14 = w32 m2 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = cT ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 m2 + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
    intro cT m2 hw hm2 hpcT hntT hnpT hspT h12T h14T
    let im1 := im0.writeWord ((c1Sp + 556#32).extractLsb' 2 10) (w32 m2 + 0xffffffff#32)
    obtain ⟨cR, trT, hcmT, hblkT, hpc1, hnt1, hnp1, hsp1, h9_1⟩ :=
      run_blk cert_shTk2 hpcT hntT hnpT hld (imF := im1)
        (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x9 = hw.zeroExtend 32)
        (pre_add (gr_x0 _) h12T (BitVec.zero_add _) <|
          pre_addi (by sreg; exact h14T) (w32_idx_pred m2 hm2).2 <|
          pre_sw (by sreg; exact hspT) (i64w 556 556#32) h556S fun _ => trivial)
        (ev_add (gr_x0 _) h12T (BitVec.zero_add _) <|
          ev_addi (by sreg; exact h14T) (w32_idx_pred m2 hm2).2 <|
          ev_sw (by sreg; exact hspT) (by sreg) (i64w 556 556#32) <|
          ev_done ⟨by sreg; exact hspT, by sreg⟩)
    have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h556S
    have hag1 : imemAgreeOutside im0 im1 1019 1020 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 556#32) (by decide) (by decide) (by decide)
    exact ⟨trT, cR, im1, hcmT, hblkT, hpc1.trans (by decide), hnt1, hnp1, hld1, hsp1, h9_1,
      by rw [hag1 _ (Or.inl (by decide)), hi1], WordMem.readWord_writeWord_same ..,
      imemAgreeOutside_mono hag1 (by decide) (Nat.le_refl _)⟩
  have hTake1 : ∀ (cT : CSt) (m1 : Nat) (hw : BitVec 16), m1 < 43 →
      cT.pc = 0x68a#32 → cT.trapped = false → cT.pendingWb = none →
      getSReg cT .x2 = c1Sp → getSReg cT .x11 = hw.zeroExtend 32 →
      getSReg cT .x13 = w32 m1 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = cT ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 m1 + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
    intro cT m1 hw hm1 hpcT hntT hnpT hspT h11T h13T
    let im1 := im0.writeWord ((c1Sp + 552#32).extractLsb' 2 10) (w32 m1 + 0xffffffff#32)
    obtain ⟨cR, trT, hcmT, hblkT, hpc1, hnt1, hnp1, hsp1, h9_1⟩ :=
      run_blk cert_shTk1 hpcT hntT hnpT hld (imF := im1)
        (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x9 = hw.zeroExtend 32)
        (pre_add (gr_x0 _) h11T (BitVec.zero_add _) <|
          pre_addi (by sreg; exact h13T) (w32_idx_pred m1 (by lia)).2 <|
          pre_sw (by sreg; exact hspT) (i64w 552 552#32) h552S fun _ => trivial)
        (ev_add (gr_x0 _) h11T (BitVec.zero_add _) <|
          ev_addi (by sreg; exact h13T) (w32_idx_pred m1 (by lia)).2 <|
          ev_sw (by sreg; exact hspT) (by sreg) (i64w 552 552#32) <|
          ev_done ⟨by sreg; exact hspT, by sreg⟩)
    have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h552S
    have hag1 : imemAgreeOutside im0 im1 1018 1019 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 552#32) (by decide) (by decide) (by decide)
    have hj := coreIoExec_jal_tgt 1 0x692 .x0 28 2 0x6ae#32 0x694#32 cert_shJTk1
      (by decide) (by decide) (by decide) cR im1 (hpc1.trans (by decide)) hnt1 hnp1 hld1
    exact ⟨_, { setSReg cR .x0 0x694#32 with pc := 0x6ae#32 }, im1,
      by
        rw [commProj_append, hcmT]
        rfl, ct hblkT hj, rfl,
      (setSReg_trapped ..).trans hnt1, (setSReg_pendingWb ..).trans hnp1, hld1,
      (getSReg_with_pc ..).trans hsp1, (getSReg_with_pc ..).trans h9_1,
      WordMem.readWord_writeWord_same .., by rw [hag1 _ (Or.inr (by decide)), hi2],
      imemAgreeOutside_mono hag1 (Nat.le_refl _) (by decide)⟩
  cases n1 with
  | zero =>
    have hc1T : branchCond 2 (getSReg c0A .x13) (getSReg c0A .x0) = true := by
      rw [h13_0, gr_x0, slt_idx_zero 0 (by decide)]
      rfl
    let c94 := { c0A with pc := 0x694#32 }
    have hbr1' : CoreIoExec 1 [(0x65a#32, .pure)] (fun c im => c = c0A ∧ im = im0)
        (fun c im => c = c94 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1T, c94] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x694 2 .x14 .x0 226 4 0x776#32 0x698#32 cert_shBrI2b
      (by decide) (by decide) (by decide) c94 im0 rfl hnt0 hnp0 hld
    cases n2 with
    | zero =>
      dsimp only [c1PickEntry]
      have hc2T : branchCond 2 (getSReg c94 .x14) (getSReg c94 .x0) = true := by
        rw [getSReg_with_pc, h14_0, gr_x0, slt_idx_zero 0 (by decide)]
        rfl
      have hbr2' : CoreIoExec 1 [(0x694#32, .pure)] (fun c im => c = c94 ∧ im = im0)
          (fun c im => c = { c94 with pc := 0x776#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hc2T] using hbr2
      exact ⟨_, { c94 with pc := 0x776#32 },
        by
          rw [commProj_append, commProj_append, hcm0]
          rfl,
        ct (ct hblk0 hbr1') hbr2', rfl, hnt0, hnp0,
        (getSReg_with_pc ..).trans ((getSReg_with_pc ..).trans hsp0)⟩
    | succ m2 =>
      dsimp only [c1PickEntry]
      have hm2 : m2 < r2.length := by lia
      rw [list_getD_eq hm2]
      have hc2F : branchCond 2 (getSReg c94 .x14) (getSReg c94 .x0) = false := by
        rw [getSReg_with_pc, h14_0, gr_x0, slt_idx_zero (m2 + 1) (by lia)]
        rfl
      let c98 := { c94 with pc := 0x698#32 }
      have hbr2' : CoreIoExec 1 [(0x694#32, .pure)] (fun c im => c = c94 ∧ im = im0)
          (fun c im => c = c98 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2F, c98] using hbr2
      have ⟨hloc2, hrd2⟩ := hhalf2 m2 hm2
      have hsp98 : getSReg c98 .x2 = c1Sp := (getSReg_with_pc ..).trans
        ((getSReg_with_pc ..).trans hsp0)
      have h14_98 : getSReg c98 .x14 = w32 m2 := by
        rw [getSReg_with_pc, getSReg_with_pc, h14_0, (w32_idx_pred m2 (by lia)).1]
      obtain ⟨c2o, tr2o, hcm2o, hblk2, hpc2, hnt2, hnp2, hsp2o, h12_2o, h14_2o⟩ :=
        run_blk cert_shLd2O (c := c98) rfl hnt0 hnp0 hld
          (P := fun c => getSReg c .x2 = c1Sp ∧
            getSReg c .x12 = (wnafRecHw 16 r2[m2]).zeroExtend 32 ∧ getSReg c .x14 = w32 m2)
          (pre_slli h14_98 (by rw [i64n 1 1]) <|
            pre_addi (by sreg; exact hsp98) (by rw [i64w 376 376#32]) <|
            pre_add (by sreg) (by sreg) rfl <|
            pre_lhu (by sreg) (i64w 0 0#32) hloc2 fun _ => trivial)
          (ev_slli h14_98 (by rw [i64n 1 1]) <|
            ev_addi (by sreg; exact hsp98) (by rw [i64w 376 376#32]) <|
            ev_add (by sreg) (by sreg) rfl <|
            ev_lhu (by sreg) (i64w 0 0#32) (congrArg (BitVec.zeroExtend 32) hrd2) <|
            ev_done ⟨by sreg; exact hsp98, by sreg, by sreg; exact h14_98⟩)
      obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
        hTake2 c2o m2 (wnafRecHw 16 r2[m2]) (by lia) (hpc2.trans (by decide)) hnt2 hnp2
          hsp2o h12_2o h14_2o
      refine ⟨_, cEnd, im1, ?_, ct (ct (ct (ct hblk0 hbr1') hbr2') hblk2) hexT, hrest⟩
      simp only [commProj_append, hcm0, hcm2o, hcmT, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
  | succ m1 =>
    have hm1 : m1 < r1.length := by lia
    have hc1F : branchCond 2 (getSReg c0A .x13) (getSReg c0A .x0) = false := by
      rw [h13_0, gr_x0, slt_idx_zero (m1 + 1) (by lia)]
      rfl
    let c5e := { c0A with pc := 0x65e#32 }
    have hbr1' : CoreIoExec 1 [(0x65a#32, .pure)] (fun c im => c = c0A ∧ im = im0)
        (fun c im => c = c5e ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, c5e] using hbr1
    have ⟨hloc1, hrd1⟩ := hhalf1 m1 hm1
    have hsp5e : getSReg c5e .x2 = c1Sp := (getSReg_with_pc ..).trans hsp0
    have h13_5e : getSReg c5e .x13 = w32 m1 := by
      rw [getSReg_with_pc, h13_0, (w32_idx_pred m1 (by lia)).1]
    have h14_5e : getSReg c5e .x14 = w32 n2 + 0xffffffff#32 := (getSReg_with_pc ..).trans h14_0
    obtain ⟨c1l, tr1l, hcm1l, hblk1, hpc1, hnt1, hnp1, hsp1l, h11_1l, h13_1l, h14_1l⟩ :=
      run_blk cert_shLd1 (c := c5e) rfl hnt0 hnp0 hld
        (P := fun c => getSReg c .x2 = c1Sp ∧
          getSReg c .x11 = (wnafRecHw 0 r1[m1]).zeroExtend 32 ∧
          getSReg c .x13 = w32 m1 ∧ getSReg c .x14 = w32 n2 + 0xffffffff#32)
        (pre_slli h13_5e (by rw [i64n 1 1]) <|
          pre_addi (by sreg; exact hsp5e) (by rw [i64w 288 288#32]) <|
          pre_add (by sreg) (by sreg) rfl <|
          pre_lhu (by sreg) (i64w 0 0#32) hloc1 fun _ => trivial)
        (ev_slli h13_5e (by rw [i64n 1 1]) <|
          ev_addi (by sreg; exact hsp5e) (by rw [i64w 288 288#32]) <|
          ev_add (by sreg) (by sreg) rfl <|
          ev_lhu (by sreg) (i64w 0 0#32) (congrArg (BitVec.zeroExtend 32) hrd1) <|
          ev_done ⟨by sreg; exact hsp5e, by sreg, by sreg; exact h13_5e, by sreg; exact h14_5e⟩)
    have hbr2 := coreIoExec_branch_tgt 1 0x66c 2 .x14 .x0 30 4 0x68a#32 0x670#32 cert_shBrI2a
      (by decide) (by decide) (by decide) c1l im0 (hpc1.trans (by decide)) hnt1 hnp1 hld
    cases n2 with
    | zero =>
      dsimp only [c1PickEntry]
      rw [list_getD_eq hm1]
      have hc2T : branchCond 2 (getSReg c1l .x14) (getSReg c1l .x0) = true := by
        rw [h14_1l, gr_x0, slt_idx_zero 0 (by decide)]
        rfl
      let c8a := { c1l with pc := 0x68a#32 }
      have hbr2' : CoreIoExec 1 [(0x66c#32, .pure)] (fun c im => c = c1l ∧ im = im0)
          (fun c im => c = c8a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2T, c8a] using hbr2
      obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
        hTake1 c8a m1 (wnafRecHw 0 r1[m1]) (by lia) rfl hnt1 hnp1
          ((getSReg_with_pc ..).trans hsp1l) ((getSReg_with_pc ..).trans h11_1l)
          ((getSReg_with_pc ..).trans h13_1l)
      refine ⟨_, cEnd, im1, ?_, ct (ct (ct (ct hblk0 hbr1') hblk1) hbr2') hexT, hrest⟩
      simp only [commProj_append, hcm0, hcm1l, hcmT, commProj, BioIoOp.isComm,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
    | succ m2 =>
      dsimp only [c1PickEntry]
      have hm2 : m2 < r2.length := by lia
      rw [list_getD_eq hm1, list_getD_eq hm2]
      have hc2F : branchCond 2 (getSReg c1l .x14) (getSReg c1l .x0) = false := by
        rw [h14_1l, gr_x0, slt_idx_zero (m2 + 1) (by lia)]
        rfl
      let c70 := { c1l with pc := 0x670#32 }
      have hbr2' : CoreIoExec 1 [(0x66c#32, .pure)] (fun c im => c = c1l ∧ im = im0)
          (fun c im => c = c70 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2F, c70] using hbr2
      have ⟨hloc2, hrd2⟩ := hhalf2 m2 hm2
      have hsp70 : getSReg c70 .x2 = c1Sp := (getSReg_with_pc ..).trans hsp1l
      have h11_70 : getSReg c70 .x11 = (wnafRecHw 0 r1[m1]).zeroExtend 32 :=
        (getSReg_with_pc ..).trans h11_1l
      have h13_70 : getSReg c70 .x13 = w32 m1 := (getSReg_with_pc ..).trans h13_1l
      have h14_70 : getSReg c70 .x14 = w32 m2 := by
        rw [getSReg_with_pc, h14_1l, (w32_idx_pred m2 (by lia)).1]
      have hb1 := hr1B r1[m1] (List.getElem_mem hm1)
      have hb2 := hr2B r2[m2] (List.getElem_mem hm2)
      have hsh1 := (wnafRecHw_fields 0 r1[m1] hb1.1 hb1.2 (Or.inl ⟨rfl, hb1.2⟩)).1
      have hsh2 := (wnafRecHw_fields 16 r2[m2] hb2.1 (by lia) (Or.inr ⟨rfl, hb2.2⟩)).1
      obtain ⟨c2c, tr2c, hcm2c, hblk2, hpc2, hnt2, hnp2, hsp2c, h11_2c, h12_2c, h13_2c, h14_2c,
          h5_2c, h6_2c⟩ :=
        run_blk cert_shLd2C (c := c70) rfl hnt1 hnp1 hld
          (P := fun c => getSReg c .x2 = c1Sp ∧
            getSReg c .x11 = (wnafRecHw 0 r1[m1]).zeroExtend 32 ∧
            getSReg c .x12 = (wnafRecHw 16 r2[m2]).zeroExtend 32 ∧
            getSReg c .x13 = w32 m1 ∧ getSReg c .x14 = w32 m2 ∧
            getSReg c .x5 = w32 r1[m1].bitPos ∧ getSReg c .x6 = w32 r2[m2].bitPos)
          (pre_slli h14_70 (by rw [i64n 1 1]) <|
            pre_addi (by sreg; exact hsp70) (by rw [i64w 376 376#32]) <|
            pre_add (by sreg) (by sreg) rfl <|
            pre_lhu (by sreg) (i64w 0 0#32) hloc2 fun _ => ⟨trivial, trivial, trivial⟩)
          (ev_slli h14_70 (by rw [i64n 1 1]) <|
            ev_addi (by sreg; exact hsp70) (by rw [i64w 376 376#32]) <|
            ev_add (by sreg) (by sreg) rfl <|
            ev_lhu (by sreg) (i64w 0 0#32) (congrArg (BitVec.zeroExtend 32) hrd2) <|
            ev_srli (v := w32 r1[m1].bitPos) (by sreg; exact h11_70) (by rw [i64n 7 7]; exact hsh1)
              <|
            ev_srli (v := w32 r2[m2].bitPos) (by sreg) (by rw [i64n 7 7]; exact hsh2) <|
            ev_done ⟨by sreg; exact hsp70, by sreg; exact h11_70, by sreg,
              by sreg; exact h13_70, by sreg; exact h14_70, by sreg, by sreg⟩)
      have hbr3 := coreIoExec_branch_tgt 1 0x686 4 .x5 .x6 32 4 0x6a6#32 0x68a#32 cert_shBrCmp
        (by decide) (by decide) (by decide) c2c im0 (hpc2.trans (by decide)) hnt2 hnp2 hld
      have hult : branchCond 4 (w32 r1[m1].bitPos) (w32 r2[m2].bitPos) =
          decide (r1[m1].bitPos < r2[m2].bitPos) := by
        simp only [branchCond, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by lia : r1[m1].bitPos < 2 ^ 32),
          Nat.mod_eq_of_lt (by lia : r2[m2].bitPos < 2 ^ 32)]
      have hpreC := ct (ct (ct (ct hblk0 hbr1') hblk1) hbr2') hblk2
      by_cases hlt : r1[m1].bitPos < r2[m2].bitPos
      · rw [ite_eq_left hlt]
        have hc3T : branchCond 4 (getSReg c2c .x5) (getSReg c2c .x6) = true := by
          rw [h5_2c, h6_2c, hult, decide_eq_true hlt]
        let ca6 := { c2c with pc := 0x6a6#32 }
        have hbr3' : CoreIoExec 1 [(0x686#32, .pure)] (fun c im => c = c2c ∧ im = im0)
            (fun c im => c = ca6 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc3T, ca6] using hbr3
        obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
          hTake2 ca6 m2 (wnafRecHw 16 r2[m2]) (by lia) rfl hnt2 hnp2
            ((getSReg_with_pc ..).trans hsp2c) ((getSReg_with_pc ..).trans h12_2c)
            ((getSReg_with_pc ..).trans h14_2c)
        refine ⟨_, cEnd, im1, ?_, ct (ct hpreC hbr3') hexT, hrest⟩
        simp only [commProj_append, hcm0, hcm1l, hcm2c, hcmT, commProj, BioIoOp.isComm,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]
      · rw [ite_eq_right hlt]
        have hc3F : branchCond 4 (getSReg c2c .x5) (getSReg c2c .x6) = false := by
          rw [h5_2c, h6_2c, hult, decide_eq_false hlt]
        let c8a := { c2c with pc := 0x68a#32 }
        have hbr3' : CoreIoExec 1 [(0x686#32, .pure)] (fun c im => c = c2c ∧ im = im0)
            (fun c im => c = c8a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc3F, c8a] using hbr3
        obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
          hTake1 c8a m1 (wnafRecHw 0 r1[m1]) (by lia) rfl hnt2 hnp2
            ((getSReg_with_pc ..).trans hsp2c) ((getSReg_with_pc ..).trans h11_2c)
            ((getSReg_with_pc ..).trans h13_2c)
        refine ⟨_, cEnd, im1, ?_, ct (ct hpreC hbr3') hexT, hrest⟩
        simp only [commProj_append, hcm0, hcm1l, hcm2c, hcmT, commProj, BioIoOp.isComm,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]

theorem c1_sh_lp_exec (tblXQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (htblLt : ∀ j : Fin 4, words32Nat (tblXQ j) < p256)
    (hr1L : r1.length ≤ 43) (hr2L : r2.length ≤ 65)
    (hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32)
    (hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8)
    (stP2 : C1HelperState) (p2Ops : List C1HelperOp) (hp2 : ∀ op ∈ p2Ops, op.valid)
    (fuel : Nat) :
    ∀ (n1 n2 : Nat), n1 + n2 = fuel → n1 ≤ r1.length → n2 ≤ r2.length →
      ∀ (isInf : Bool) (curPos : Nat), curPos ≤ 256 →
      ∀ (accX : L32) (steps : List C1MergeStep) (tailDbls : List C1DblData)
      (c0 : CSt) (im0 : Imem),
      (isInf = false → accX.length = 8 ∧ words32Nat accX < p256) →
      c1ShamirValid r1 r2 fuel n1 n2 isInf curPos steps tailDbls →
      (∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j) →
      readWnafHws im0 (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) →
      readWnafHws im0 (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) →
      (isInf = false → readWords im0 (c1Slot 0) 8 = accX) →
      im0.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32 →
      im0.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32 →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos →
      im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf then 1#32 else 0#32) →
      (∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
        im'.readWord w = im0.readWord w) → C1HelperMem im' stP2) →
      c0.pc = 0x652#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr =
          c1ShamirComm tblXQ r1 r2 fuel n1 n2 isInf accX steps tailDbls ++
          [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 p2Ops).1 ++
          [.evSet 8#24, .halt] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  induction fuel with
  | zero =>
    intro n1 n2 hfuel hn1 hn2 isInf curPos hcur accX steps tailDbls c0 im0 haccV hval
      htbl hhw1 hhw2 haccRd hi1 hi2 hpos hinf hstP2 hpc hnt hnp hld hsp
    have hn10 : n1 = 0 := by lia
    have hn20 : n2 = 0 := by lia
    subst hn10
    subst hn20
    dsimp only [c1ShamirValid] at hval
    obtain ⟨_, htlL, htlV⟩ := hval
    obtain ⟨trP, cP, hcmP, hexP, hpcP, hntP, hnpP, hspP⟩ :=
      c1_sh_pick_exec c0 im0 r1 r2 0 0 hn1 hn2 hr1L hr2L hr1B hr2B hhw1 hhw2 hi1 hi2 hpc hnt hnp hld
        hsp
    obtain ⟨trT, cT, imT, hcmT, hexT, hpcT, hntT, hnpT, hldT, hspT, hpresT⟩ :=
      c1_tail_exec cP im0 isInf curPos hcur accX tailDbls haccV htlL htlV haccRd hinf hpos
        hpcP hntP hnpP hld hspP
    obtain ⟨trE, cE, imE, hcmE, hexE⟩ :=
      c1_sh_end_exec cT imT stP2 p2Ops hp2 (hstP2 imT (fun w hw' => hpresT w (Or.inl hw')))
        hpcT hntT hnpT hldT hspT
    have hrun := (hexP.trans (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, cE, imE, ?_, hrun⟩
    simp only [commProj_append, hcmP, hcmT, hcmE, List.nil_append, List.append_assoc, c1ShamirComm]
  | succ f ih =>
    intro n1 n2 hfuel hn1 hn2 isInf curPos hcur accX steps tailDbls c0 im0 haccV hval
      htbl hhw1 hhw2 haccRd hi1 hi2 hpos hinf hstP2 hpc hnt hnp hld hsp
    have hne00 : ¬ (n1 = 0 ∧ n2 = 0) := by lia
    have hpickSpec : ∃ hw n1' n2',
        c1PickEntry r1 r2 n1 n2 = some (hw, n1', n2') ∧
        n1' + n2' = f ∧ n1' ≤ r1.length ∧ n2' ≤ r2.length ∧
        (hw.zeroExtend 32).ushiftRight 7 = w32 (c1BitOfHw hw) ∧
        c1BitOfHw hw ≤ 256 ∧ c1IdxOfHw hw < 20 := by
      cases n1 with
      | zero =>
        cases n2 with
        | zero => exact absurd ⟨rfl, rfl⟩ hne00
        | succ m2 =>
          have hm2 : m2 < r2.length := by lia
          have hb := hr2B r2[m2] (List.getElem_mem hm2)
          have hf := wnafRecHw_fields 16 r2[m2] hb.1 (by lia) (Or.inr ⟨rfl, hb.2⟩)
          exact ⟨wnafRecHw 16 r2[m2], 0, m2, by simp only [c1PickEntry, list_getD_eq hm2],
            by lia, by lia, by lia,
            by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
      | succ m1 =>
        have hm1 : m1 < r1.length := by lia
        cases n2 with
        | zero =>
          have hb := hr1B r1[m1] (List.getElem_mem hm1)
          have hf := wnafRecHw_fields 0 r1[m1] hb.1 hb.2 (Or.inl ⟨rfl, hb.2⟩)
          exact ⟨wnafRecHw 0 r1[m1], m1, 0, by simp only [c1PickEntry, list_getD_eq hm1],
            by lia, by lia, by lia,
            by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
        | succ m2 =>
          have hm2 : m2 < r2.length := by lia
          dsimp only [c1PickEntry]
          rw [list_getD_eq hm1, list_getD_eq hm2]
          by_cases hlt : r1[m1].bitPos < r2[m2].bitPos
          · rw [ite_eq_left hlt]
            have hb := hr2B r2[m2] (List.getElem_mem hm2)
            have hf := wnafRecHw_fields 16 r2[m2] hb.1 (by lia) (Or.inr ⟨rfl, hb.2⟩)
            exact ⟨wnafRecHw 16 r2[m2], m1 + 1, m2, rfl, by lia, by lia, by lia,
              by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
          · rw [ite_eq_right hlt]
            have hb := hr1B r1[m1] (List.getElem_mem hm1)
            have hf := wnafRecHw_fields 0 r1[m1] hb.1 hb.2 (Or.inl ⟨rfl, hb.2⟩)
            exact ⟨wnafRecHw 0 r1[m1], m1, m2 + 1, rfl, by lia, by lia, by lia,
              by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
    obtain ⟨hw, n1', n2', hpick, hf', hn1', hn2', hshHw, hbitLe, hidxLt⟩ := hpickSpec
    let entry := hw.zeroExtend 32
    let tgtBit := c1BitOfHw hw
    have hpk := c1_sh_pick_exec c0 im0 r1 r2 n1 n2 hn1 hn2 hr1L hr2L hr1B hr2B hhw1 hhw2 hi1 hi2
      hpc hnt hnp hld hsp
    rw [hpick] at hpk
    obtain ⟨trP, cP, imP, hcmP, hexP, hpcP, hntP, hnpP, hldP, hspP, h9P, hi1P, hi2P, hagP⟩ := hpk
    have hinfP : imP.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 :=
      by
      rw [hagP _ (Or.inr (by decide)), hinf]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, h13D, hagD⟩ :=
      c1_sh_dispatch_exec cP imP entry tgtBit isInf hshHw hinfP hpcP hntP hnpP hldP hspP h9P
    let imD := imP.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
    have hpresD : ∀ w : BitVec 10, (920 ≤ w.toNat ∧ w.toNat < 1016) →
      imD.readWord w = im0.readWord w :=
      fun w hw' => by rw [hagD w (Or.inl (by lia)), hagP w (Or.inl (by lia))]
    have htblD : ∀ j : Fin 4, readWords imD (c1Slot (5 + j.val)) 8 = tblXQ j :=
      c1_tblXQ_read_of_words hpresD htbl
    have hentD : imD.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
      WordMem.readWord_writeWord_same ..
    have hi1D : imD.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 := by
      rw [hagD _ (Or.inl (by decide)), hi1P]
    have hi2D : imD.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 := by
      rw [hagD _ (Or.inl (by decide)), hi2P]
    have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos := by
      rw [hagD _ (Or.inl (by decide)), hagP _ (Or.inr (by decide)), hpos]
    have hinfD : imD.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 :=
      by
      rw [hagD _ (Or.inl (by decide)), hinfP]
    have hpresBoth : ∀ {imX : Imem}, c1P1TablePreserves imD imX →
        (∀ j : Fin 4, readWords imX (c1Slot (5 + j.val)) 8 = tblXQ j) ∧
        readWnafHws imX (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
        readWnafHws imX (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
        imX.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 ∧
        imX.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 ∧
        (∀ im', (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
          im'.readWord w = imX.readWord w) → C1HelperMem im' stP2) := by
      intro imX hpx
      have hhwEq : ∀ (base : W32) (n : Nat), base.toNat % 2 = 0 →
          920 * 4 ≤ base.toNat → base.toNat + 2 * n ≤ 1016 * 4 →
          readWnafHws imX base n = readWnafHws im0 base n := by
        intro base n hb2 hlo hhi
        apply List.ext_getElem (by simp [readWnafHws_length])
        intro i hi _
        have hin : i < n := by simpa [readWnafHws_length] using hi
        rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
        unfold imemReadHalf
        have haN := w32_add_nat_eq base (2 * i) (by lia)
        have hex : ((base + w32 (2 * i)).extractLsb' 2 10).toNat = (base.toNat + 2 * i) / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, Nat.shiftRight_eq_div_pow]
          lia
        rw [hpx _ (Or.inl (by lia)), hpresD _ (by lia)]
      refine ⟨c1_tblXQ_read_of_words (fun w hw' => hpx w (Or.inl hw')) htblD,
        (hhwEq (c1Sp + 288#32) r1.length (by decide) (by decide) (by
          have h1 : (c1Sp + 288#32).toNat = 3808 := by decide
          lia)).trans hhw1,
        (hhwEq (c1Sp + 376#32) r2.length (by decide) (by decide) (by
          have h1 : (c1Sp + 376#32).toNat = 3896 := by decide
          lia)).trans hhw2,
        (hpx _ (Or.inr (Or.inl (by decide)))).trans hi1D,
        (hpx _ (Or.inr (Or.inr (Or.inl (by decide))))).trans hi2D,
        fun im' hp' => hstP2 im' (fun w hw' =>
          (hp' w hw').trans ((hpx w (Or.inl hw')).trans (hpresD w hw')))⟩
    cases isInf with
    | true =>
      cases steps with
      | nil =>
        dsimp only [c1ShamirValid] at hval
        rw [hpick] at hval
        exact False.elim hval
      | cons st0 rest =>
        cases st0 with
        | madd _ _ =>
          dsimp only [c1ShamirValid] at hval
          rw [hpick] at hval
          exact False.elim hval
        | load =>
          dsimp only [c1ShamirValid] at hval
          rw [hpick] at hval
          have hval' : c1ShamirValid r1 r2 f n1' n2' false tgtBit rest tailDbls := hval
          have hcommEq : c1ShamirComm tblXQ r1 r2 (f + 1) n1 n2 true accX (.load :: rest) tailDbls =
              c1LoadBodyComm entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt) ++
                c1ShamirComm tblXQ r1 r2 f n1' n2' false
                  (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt) rest tailDbls := by
            dsimp only [c1ShamirComm]
            rw [hpick]
            simp only [dite_eq_left hidxLt, entry]
          obtain ⟨trL, cL, imL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hspL, haccL, hposL, hinfL,
              hpresL⟩ :=
            c1_do_load_exec cD imD tblXQ entry tgtBit htblD hidxLt hentD hpcD hntD hnpD hldD hspD
              h13D
          let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
          have hx2V : x2.length = 8 ∧ words32Nat x2 < p256 := by
            dsimp only [x2, c1XTableWord]
            split
            · rename_i hlt
              exact ⟨by rw [← c1_rodata_tbl_x_G hldL ⟨_, hlt⟩, readWords_length],
                tblXG_lt_p256 ⟨_, hlt⟩⟩
            · exact ⟨by rw [← htblD ⟨_, by lia⟩, readWords_length], htblLt _⟩
          have ⟨htblL, hhw1L, hhw2L, hi1L, hi2L, hstP2L⟩ := hpresBoth hpresL
          obtain ⟨trR, cE, imE, hcmR, hexR⟩ :=
            ih n1' n2' hf' hn1' hn2' false tgtBit hbitLe x2 rest tailDbls cL imL
              (fun _ => hx2V) hval' htblL hhw1L hhw2L (fun _ => haccL) hi1L hi2L hposL hinfL
              hstP2L hpcL hntL hnpL hldL hspL
          have hrun := ((hexP.trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
            h))).trans
            (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          refine ⟨_, cE, imE, ?_, hrun⟩
          rw [hcommEq]
          have hcmL' : commProj trL = c1LoadBodyComm entry x2 := hcmL
          simp only [commProj_append, hcmP, hcmD, hcmL', hcmR, List.nil_append, List.append_assoc,
            x2, entry]
    | false =>
      cases steps with
      | nil =>
        dsimp only [c1ShamirValid] at hval
        rw [hpick] at hval
        exact False.elim hval
      | cons st0 rest =>
        cases st0 with
        | load =>
          dsimp only [c1ShamirValid] at hval
          rw [hpick] at hval
          exact False.elim hval
        | madd dbls m =>
          dsimp only [c1ShamirValid] at hval
          rw [hpick] at hval
          have hval' : tgtBit ≤ curPos ∧ dbls.length = curPos - tgtBit ∧
              (∀ d ∈ dbls, d.valid) ∧ m.valid ∧
              let isInf' := match m.resp with | .inf => true | _ => false
              c1ShamirValid r1 r2 f n1' n2' isInf' tgtBit rest tailDbls := hval
          have hcommEq :
              c1ShamirComm tblXQ r1 r2 (f + 1) n1 n2 false accX (.madd dbls m :: rest) tailDbls =
              (c1DblSeqComm accX dbls).1 ++
                (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                  (c1DblSeqComm accX dbls).2 m).1 ++
                c1ShamirComm tblXQ r1 r2 f n1' n2'
                  (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                    (c1DblSeqComm accX dbls).2 m).2.2
                  (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                    (c1DblSeqComm accX dbls).2 m).2.1 rest tailDbls := by
            dsimp only [c1ShamirComm]
            rw [hpick]
            simp only [dite_eq_left hidxLt, entry]
          obtain ⟨htgtLe, hdL, hdV, hmV, hrestV⟩ := hval'
          have ⟨haccLen, haccLt⟩ := haccV rfl
          have haccD : readWords imD (c1Slot 0) 8 = accX := by
            rw [readWords_eq_of_agreeOutside hagD (by decide) (by decide) (Or.inl (by decide)),
              readWords_eq_of_agreeOutside hagP (by decide) (by decide) (Or.inl (by decide)),
              haccRd rfl]
          obtain ⟨trU, cU, imU, hcmU, hexU, hpcU, hntU, hnpU, hldU, hspU, haccU, hposU, hinfU,
              hpresU⟩ :=
            c1_dbl_until_exec (curPos - tgtBit) tgtBit hbitLe (by lia) cD imD entry accX dbls
              hshHw haccLen haccLt hdL hdV haccD
              (by rw [show tgtBit + (curPos - tgtBit) = curPos by lia]; exact hposD)
              hentD hpcD hntD hnpD hldD hspD
          let accMid := (c1DblSeqComm accX dbls).2
          have haccMidV : accMid.length = 8 ∧ words32Nat accMid < p256 := by
            have hgo : ∀ (a : L32) (ds : List C1DblData),
                a.length = 8 → words32Nat a < p256 → (∀ d ∈ ds, d.valid) →
                (c1DblSeqComm a ds).2.length = 8 ∧ words32Nat (c1DblSeqComm a ds).2 < p256 := by
              intro a ds
              induction ds generalizing a with
              | nil =>
                intro hl hlt _
                exact ⟨hl, hlt⟩
              | cons d tl ihd =>
                intro _ _ hds
                have hd0 := hds d List.mem_cons_self
                exact ihd d.x3New hd0.2.2.2.2.2.2.2.2.2.2.2.2.1 hd0.2.2.2.2.2.2.2.2.2.2.2.2.2
                  (fun x hx => hds x (List.mem_cons_of_mem _ hx))
            exact hgo accX dbls haccLen haccLt hdV
          have htblU : ∀ j : Fin 4, readWords imU (c1Slot (5 + j.val)) 8 = tblXQ j :=
            c1_tblXQ_read_of_words (fun w hw' => hpresU w (Or.inl hw')) htblD
          have hentU : imU.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
            (hpresU _ (Or.inr (Or.inr (Or.inr (by decide))))).trans hentD
          let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
          obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM, haccM, hposM, hinfM,
              hpresM⟩ :=
            c1_do_madd_exec cU imU tblXQ entry accMid m htblU hidxLt haccMidV.1 haccMidV.2
              hmV haccU (hinfU.trans hinfD) hentU hpcU hntU hnpU hldU hspU
          let mRes := c1MaddBodySpec entry x2 accMid m
          have hisInf1Eq : mRes.2.2 = match m.resp with | .inf => true | _ => false := by
            cases hr : m.resp <;>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
          have hacc1V : mRes.2.2 = false → mRes.2.1.length = 8 ∧ words32Nat mRes.2.1 < p256 := by
            intro hf1
            cases hr : m.resp with
            | cont w4a w4b w5a w5b w5f w6a w6b w6f x3n =>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
              have := hmV.2.2.2.2.2
              rw [hr] at this
              exact ⟨this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2⟩
            | dbl d =>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
              have := hmV.2.2.2.2.2
              rw [hr] at this
              exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            | inf =>
              rw [hisInf1Eq, hr] at hf1
              exact absurd hf1 (by decide)
          have ⟨htblM, hhw1M, hhw2M, hi1M, hi2M, hstP2M⟩ :=
            hpresBoth (c1P1TablePreserves_trans hpresU hpresM)
          obtain ⟨trR, cE, imE, hcmR, hexR⟩ :=
            ih n1' n2' hf' hn1' hn2' mRes.2.2 tgtBit hbitLe mRes.2.1 rest tailDbls cM imM
              hacc1V (hisInf1Eq ▸ hrestV) htblM hhw1M hhw2M (fun _ => haccM)
              hi1M hi2M (hposM.trans hposU) hinfM hstP2M hpcM hntM hnpM hldM hspM
          have hrun := (((hexP.trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
            h))).trans
            (hexU.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          refine ⟨_, cE, imE, ?_, hrun⟩
          rw [hcommEq]
          have hcmM' : commProj trM = mRes.1 := hcmM
          simp only [commProj_append, hcmP, hcmD, hcmU, hcmM', hcmR, List.nil_append,
            List.append_assoc, mRes, accMid, x2, entry]

/-! ## 4. Top-Level Core 1 Reset-to-Halt Driver (`c1_full_exec`) -/

private theorem cert_c1StartLui :
    decodeMegaBlock 1 0x000 1 = some [(0x000, .imm .lui .x2 .x0 1, 4)] := by decide
private theorem cert_c1StartJmp : checkJalAt 1 0x004 .x0 (relI64 0x608 0x004) 2 = true := by decide
private noncomputable def c1ProOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x608, .imm .addi .x2 .x2 (-576), 4), (0x60c, .imm .addi .x27 .x0 2, 2)]
private theorem cert_c1Pro : decodeMegaBlock 1 0x608 2 = some c1ProOps := by decide
private theorem cert_c1WakeWait : checkEvWaitAt 1 0x60e .x13 2 = true := by decide
private theorem cert_c1PopOkB :
    decodeMegaBlock 1 0x610 1 = some [(0x610, .fifoPop .x13 0, 2)] := by decide
private theorem cert_c1BrOkB : checkBranchAt 1 0x612 0 .x13 .x0 (relI64 0x798 0x612) 4 = true :=
    by decide
private theorem cert_c1P0Help : checkJalAt 1 0x616 .x1 (relI64 0x4f0 0x616) 2 = true := by decide
private theorem cert_c1PopOkC :
    decodeMegaBlock 1 0x618 1 = some [(0x618, .fifoPop .x13 0, 2)] := by decide
private theorem cert_c1BrOkC : checkBranchAt 1 0x61a 0 .x13 .x0 (relI64 0x798 0x61a) 4 = true :=
    by decide
private theorem cert_c1PopU1A :
    decodeMegaBlock 1 0x61e 1 = some [(0x61e, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1PopU1J : checkJalAt 1 0x620 .x1 (relI64 0x470 0x620) 2 = true := by decide
private theorem cert_c1PopU2A :
    decodeMegaBlock 1 0x622 1 = some [(0x622, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1PopU2J : checkJalAt 1 0x624 .x1 (relI64 0x470 0x624) 2 = true := by decide
private theorem cert_c1AckU : checkJalAt 1 0x626 .x1 (relI64 0x444 0x626) 2 = true := by decide
private noncomputable def c1Wnaf1ArgOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x628, .imm .addi .x10 .x2 288, 2), (0x62a, .bin .add .x11 .x0 .x2, 2),
   (0x62c, .imm .addi .x12 .x0 6, 2), (0x62e, .imm .addi .x13 .x0 0, 2)]
private theorem cert_c1W1A : decodeMegaBlock 1 0x628 4 = some c1Wnaf1ArgOps := by decide
private theorem cert_c1W1J : checkJalAt 1 0x630 .x1 (relI64 0x54c 0x630) 2 = true := by decide
private noncomputable def c1Wnaf1StA : List (Nat × MegaMiniOp × Nat) :=
  [(0x632, .imm .addi .x10 .x10 (-1), 2), (0x634, .sw .x10 .x2 552, 4)]
private noncomputable def c1Wnaf1StB : List (Nat × MegaMiniOp × Nat) :=
  [(0x638, .imm .addi .x10 .x2 376, 2), (0x63a, .imm .addi .x11 .x2 32, 2),
   (0x63c, .imm .addi .x12 .x0 4, 2), (0x63e, .imm .addi .x13 .x0 16, 2)]
private theorem cert_c1W1SA : decodeMegaBlock 1 0x632 2 = some c1Wnaf1StA := by decide
private theorem cert_c1W1SB : decodeMegaBlock 1 0x638 4 = some c1Wnaf1StB := by decide
private theorem cert_c1W2J : checkJalAt 1 0x640 .x1 (relI64 0x54c 0x640) 2 = true := by decide
private noncomputable def c1ShInitA : List (Nat × MegaMiniOp × Nat) :=
  [(0x642, .imm .addi .x10 .x10 (-1), 2), (0x644, .sw .x10 .x2 556, 4)]
private noncomputable def c1ShInitB : List (Nat × MegaMiniOp × Nat) :=
  [(0x648, .imm .addi .x13 .x0 1, 2), (0x64a, .sw .x13 .x2 568, 4),
   (0x64e, .sw .x0 .x2 560, 4)]
private theorem cert_c1ShInitA : decodeMegaBlock 1 0x642 2 = some c1ShInitA := by decide
private theorem cert_c1ShInitB : decodeMegaBlock 1 0x648 3 = some c1ShInitB := by decide

private theorem c1_stage_hdr_exec (c0 : CSt) (im0 : Imem) (okBasic : W32)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) :
    ∃ tr c1,
      commProj tr = [.evWait 2#32, .fifoPop 0 okBasic] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x612#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x13 = okBasic := by
  obtain ⟨cLui, trLui, hcmLui, hblkLui, hpcLui, hntLui, hnpLui, hspLui⟩ :=
    run_blk cert_c1StartLui hpc hnt hnp hld (P := fun c => getSReg c .x2 = 0x1000#32)
      ⟨trivial, trivial⟩ (ev_lui (v := 0x1000#32) (by decide) <| ev_done (by sreg))
  have hjMain := coreIoExec_jal_tgt 1 0x004 .x0 (relI64 0x608 0x004) 2 0x608#32 0x006#32
    cert_c1StartJmp (by decide) (by decide) (by decide) cLui im0 (hpcLui.trans (by decide))
    hntLui hnpLui hld
  let cMain := { setSReg cLui .x0 0x006#32 with pc := 0x608#32 }
  have hspMain : getSReg cMain .x2 = 0x1000#32 := (getSReg_with_pc ..).trans hspLui
  obtain ⟨cPro, trPro, hcmPro, hblkPro, hpcPro, hntPro, hnpPro, hspPro, hmaskPro⟩ :=
    run_blk cert_c1Pro (c := cMain) rfl ((setSReg_trapped ..).trans hntLui)
      ((setSReg_pendingWb ..).trans hnpLui) hld
      (P := fun c => getSReg c .x2 = c1Sp ∧ c.eventMask = 2#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c1Sp) hspMain (by decide) <|
        ev_addi (v := 2#32) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg, by change getSReg _ .x27 = 2#32; sreg⟩)
  have hwait := coreIoExec_evWait 1 0x60e .x13 2 0x610#32 cert_c1WakeWait (by decide)
    cPro im0 (hpcPro.trans (by decide)) hntPro hnpPro hld (by rw [hmaskPro]; decide)
  rw [hmaskPro] at hwait
  let cOkB := { setSReg cPro .x13 okBasic with pc := 0x612#32 }
  have hpopOkB : CoreIoExec 1 [(0x610#32, .fifoPop 0 okBasic)]
      (fun c im => ∃ v, c = { setSReg cPro .x13 v with pc := 0x610#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im)
      (fun c im => c = cOkB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im) := by
    apply CoreIoExec.exists_elim
    intro v
    have h1 := coreIoExec_of_megaBlock 1 1 0x610 [(0x610, .fifoPop .x13 0, 2)] cert_c1PopOkB
      { setSReg cPro .x13 v with pc := 0x610#32 } im0 [okBasic] rfl
      ((setSReg_trapped ..).trans hntPro) ((setSReg_pendingWb ..).trans hnpPro) hld
      ⟨List.cons_ne_nil _ _, trivial⟩
    have hev : evalMegaBlock [(0x610, .fifoPop .x13 0, 2)]
        { setSReg cPro .x13 v with pc := 0x610#32 } im0 [okBasic] =
        (cOkB, im0, [], [(0x610#32, .fifoPop 0 okBasic)]) :=
      eval_cons (by
        have h : { setSReg { setSReg cPro .x13 v with pc := 0x610#32 } .x13 okBasic with
            pc := 0x610#32 + 2#32 } = cOkB := by
              rw [← setSReg_with_pc, c1_setSReg_x13_ow]
              rfl
        exact Prod.ext h rfl) rfl
    rw [hev] at h1
    exact h1.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  refine ⟨_, cOkB, ?_, (ct (ct (ct hblkLui hjMain) hblkPro) hwait).trans hpopOkB, rfl,
    (setSReg_trapped ..).trans hntPro, (setSReg_pendingWb ..).trans hnpPro,
    (getSReg_with_pc ..).trans ((getSReg_setSReg_ne _ (by decide) _).trans hspPro),
    (getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)⟩
  simp only [commProj_append, hcmLui, hcmPro, commProj, BioIoOp.isComm, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_assoc]
  rfl

private theorem c1_stage_pop_u_exec (c61e : CSt) (imH0 : Imem) (u1 u2 : L32)
    (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hpc : c61e.pc = 0x61e#32) (hnt : c61e.trapped = false) (hnp : c61e.pendingWb = none)
    (hld : MegaImemLoaded 1 imH0) (hsp : getSReg c61e .x2 = c1Sp) :
    ∃ tr cU2 imU2,
      commProj tr = u1.map (.fifoPop 0) ++ u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => c = c61e ∧ im = imH0)
        (fun c im => c = cU2 ∧ im = imU2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cU2.pc = 0x628#32 ∧ cU2.trapped = false ∧ cU2.pendingWb = none ∧ MegaImemLoaded 1 imU2 ∧
      getSReg cU2 .x2 = c1Sp ∧
      readWords imU2 (c1Slot 0) 8 = u1 ∧ readWords imU2 (c1Slot 1) 8 = u2 ∧
      imemAgreeOutside imH0 imU2 880 896 := by
  obtain ⟨cU1A, trU1A, hcmU1A, hblkU1A, hpcU1A, hntU1A, hnpU1A, hspU1A, h10U1A⟩ :=
    run_blk cert_c1PopU1A hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Slot 0) ⟨trivial, trivial⟩
      (ev_add (v := c1Slot 0) (gr_x0 _) hsp (by decide) <| ev_done ⟨by sreg; exact hsp, by sreg⟩)
  have hjU1 := coreIoExec_jal_tgt 1 0x620 .x1 (relI64 0x470 0x620) 2 0x470#32 0x622#32
    cert_c1PopU1J (by decide) (by decide) (by decide) cU1A imH0 (hpcU1A.trans (by decide))
    hntU1A hnpU1A hld
  let cJU1 := { setSReg cU1A .x1 0x622#32 with pc := 0x470#32 }
  obtain ⟨trU1, cU1, imU1, hcmU1, hexU1, hpcU1, hntU1, hnpU1, hldU1, hagU1, hu1Rd, hfrU1⟩ :=
    c1_pop8_x16_exec cJU1 imH0 (c1Slot 0) 0x622#32 u1 hu1L rfl
      ((setSReg_trapped ..).trans hntU1A) ((setSReg_pendingWb ..).trans hnpU1A) hld
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10U1A)
      (by decide) (by decide) (by decide)
  have hspU1 : getSReg cU1 .x2 = c1Sp :=
    (hfrU1 .x2).trans <| (getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans
      hspU1A
  obtain ⟨trU2, cU2, imU2, hcmU2, hexU2, hpcU2, hntU2, hnpU2, hldU2, hspU2, hagU2, hu2Rd⟩ :=
    c1_call_pop16_ack_x13_exec 0x622 1 (by decide) (.imm .addi .x10 .x2 32)
      cert_c1PopU2A cert_c1PopU2J (by decide) (by decide) cert_c1AckU (by decide) (by decide)
      (fun c hpc' hsp' im => by
        have hoff : c1Sp + (32 : Int64).toBitVec.setWidth 32 = c1Slot 1 := by decide
        have he : evalMegaBlock [(0x622, .imm .addi .x10 .x2 32, 2)] c im [] =
            (stepC c .x10 (c1Slot 1) 2, im, [], [(w32 0x622, .pure)]) := by
          rw [← hsp'] at hoff
          unfold stepC
          exact eval_cons (by rw [← hoff]; rfl) rfl
        rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc']; rfl, rfl, rfl⟩)
      cU1 imU1 u2 hu2L hpcU1 hntU1 hnpU1 hldU1 hspU1
  have hu1Rd2 : readWords imU2 (c1Slot 0) 8 = u1 :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans hu1Rd
  have hag12 : imemAgreeOutside imH0 imU2 880 896 :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagU1 (by decide) (by decide))
      (imemAgreeOutside_mono hagU2 (by decide) (by decide))
  refine ⟨_, cU2, imU2, ?_,
    (ct (ct hblkU1A hjU1) hexU1).trans
      (hexU2.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h)),
    hpcU2, hntU2, hnpU2, hldU2, hspU2, hu1Rd2, hu2Rd, hag12⟩
  simp only [commProj_append, hcmU1A, hcmU1, hcmU2, commProj, BioIoOp.isComm,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]

private theorem c1_stage_wnaf1_exec (cU2 : CSt) (imU2 : Imem) (u1 : L32) (hu1L : u1.length = 8)
    (hu1Rd : readWords imU2 (c1Slot 0) 8 = u1)
    (hpc : cU2.pc = 0x628#32) (hnt : cU2.trapped = false) (hnp : cU2.pendingWb = none)
    (hld : MegaImemLoaded 1 imU2) (hsp : getSReg cU2 .x2 = c1Sp) :
    let r1 := wnafEnc 6 (words32Nat u1)
    ∃ tr cW1S imW1S,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cU2 ∧ im = imU2)
        (fun c im => c = cW1S ∧ im = imW1S ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cW1S.pc = 0x640#32 ∧ cW1S.trapped = false ∧ cW1S.pendingWb = none ∧ MegaImemLoaded 1 imW1S ∧
      getSReg cW1S .x2 = c1Sp ∧ getSReg cW1S .x10 = c1Sp + 376#32 ∧
      getSReg cW1S .x11 = c1Slot 1 ∧ getSReg cW1S .x12 = w32 4 ∧ getSReg cW1S .x13 = w32 16 ∧
      r1.length ≤ 43 ∧
      readWnafHws imW1S (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
      imW1S.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 r1.length + 0xffffffff#32 ∧
      (∀ w : BitVec 10, ¬ (896 ≤ w.toNat ∧ w.toNat < 905) → w.toNat ≠ 1017 → w.toNat ≠ 1018 →
        (w.toNat < 952 ∨ 974 ≤ w.toNat) → imW1S.readWord w = imU2.readWord w) := by
  obtain ⟨cW1A, trW1A, hcmW1A, hblkW1A, hpcW1A, hntW1A, hnpW1A, h2W1A, h10W1A, h11W1A, h12W1A,
      h13W1A⟩ :=
    run_blk cert_c1W1A hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Sp + 288#32 ∧
        getSReg c .x11 = c1Slot 0 ∧ getSReg c .x12 = w32 6 ∧ getSReg c .x13 = w32 0)
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      (ev_addi (v := c1Sp + 288#32) hsp (by decide) <|
        ev_add (v := c1Slot 0) (gr_x0 _) (by sreg; exact hsp) (by decide) <|
        ev_addi (v := w32 6) (gr_x0 _) (by decide) <|
        ev_addi (v := w32 0) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hsp, by sreg, by sreg, by sreg, by sreg⟩)
  have hjW1 := coreIoExec_jal_tgt 1 0x630 .x1 (relI64 0x54c 0x630) 2 0x54c#32 0x632#32
    cert_c1W1J (by decide) (by decide) (by decide) cW1A imU2 (hpcW1A.trans (by decide))
    hntW1A hnpW1A hld
  let cJW1 := { setSReg cW1A .x1 0x632#32 with pc := 0x54c#32 }
  obtain ⟨trW1, cW1, imW1, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hldW1, hspW1, h10W1, hr1Len,
      hhw1W1, hpresW1⟩ :=
    c1_wnaf_enc_exec 6 0 (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) cJW1 imU2 (c1Sp + 288#32) (c1Slot 0)
      0x632#32 u1 hu1L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) hu1Rd (Or.inl (by decide)) rfl
      ((setSReg_trapped ..).trans hntW1A) ((setSReg_pendingWb ..).trans hnpW1A) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h2W1A)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10W1A)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11W1A)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h12W1A)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h13W1A)
  have h552S : isMegaStackWordAddr 1 (c1Sp + 552#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hm1Eq : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let imW1S := imW1.writeWord ((c1Sp + 552#32).extractLsb' 2 10)
    (w32 (wnafEnc 6 (words32Nat u1)).length + 0xffffffff#32)
  obtain ⟨cW1SA, trW1SA, hcmW1SA, hblkW1SA, hpcW1SA, hntW1SA, hnpW1SA, hspW1SA⟩ :=
    run_blk cert_c1W1SA hpcW1 hntW1 hnpW1 hldW1 (imF := imW1S) (P := fun c => getSReg c .x2 = c1Sp)
      (pre_addi h10W1 (by rw [hm1Eq]) <|
        pre_sw (by sreg; exact hspW1) (i64w 552 552#32) h552S fun _ => trivial)
      (ev_addi h10W1 (by rw [hm1Eq]) <|
        ev_sw (by sreg; exact hspW1) (by sreg) (i64w 552 552#32) <| ev_done (by sreg; exact hspW1))
  have hldW1S : MegaImemLoaded 1 imW1S := megaImemLoaded_writeWord_stack hldW1 h552S
  have hagW1S : imemAgreeOutside imW1 imW1S 1018 1019 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 552#32) (by decide) (by decide) (by decide)
  obtain ⟨cW1S, trW1SB, hcmW1SB, hblkW1SB, hpcW1S, hntW1S, hnpW1S, h2S, h10S, h11S, h12S, h13S⟩ :=
    run_blk cert_c1W1SB (hpcW1SA.trans (by decide)) hntW1SA hnpW1SA hldW1S
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Sp + 376#32 ∧
        getSReg c .x11 = c1Slot 1 ∧ getSReg c .x12 = w32 4 ∧ getSReg c .x13 = w32 16)
      ⟨trivial, trivial, trivial, trivial, trivial⟩
      (ev_addi (v := c1Sp + 376#32) hspW1SA (by decide) <|
        ev_addi (v := c1Slot 1) (by sreg; exact hspW1SA) (by decide) <|
        ev_addi (v := w32 4) (gr_x0 _) (by decide) <|
        ev_addi (v := w32 16) (gr_x0 _) (by decide) <|
        ev_done ⟨by sreg; exact hspW1SA, by sreg, by sreg, by sreg, by sreg⟩)
  have hhw1S : readWnafHws imW1S (c1Sp + 288#32) (wnafEnc 6 (words32Nat u1)).length =
      (wnafEnc 6 (words32Nat u1)).map (wnafRecHw 0) := by
    rw [← hhw1W1]
    have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 6 (words32Nat u1)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 288#32) (2 * i) (by lia)
    have hex : (((c1Sp + 288#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3808 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h952,
        Nat.shiftRight_eq_div_pow]
      lia
    rw [hagW1S _ (Or.inl (by lia))]
  refine ⟨_, cW1S, imW1S, ?_, ct (ct (ct (ct hblkW1A hjW1) hexW1) hblkW1SA) hblkW1SB,
    hpcW1S.trans (by decide), hntW1S, hnpW1S, hldW1S, h2S, h10S, h11S, h12S, h13S,
    hr1Len, hhw1S, WordMem.readWord_writeWord_same .., fun w hlo h17 h18 hout => ?_⟩
  · simp only [commProj_append, hcmW1A, hcmW1, hcmW1SA, hcmW1SB, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    rw [hagW1S w (by lia)]
    exact hpresW1 w hlo h17 (by lia)

private theorem c1_stage_wnaf2_exec (cW1S : CSt) (imW1S : Imem) (u2 : L32) (hu2L : u2.length = 8)
    (hu2Rd : readWords imW1S (c1Slot 1) 8 = u2)
    (hpc : cW1S.pc = 0x640#32) (hnt : cW1S.trapped = false) (hnp : cW1S.pendingWb = none)
    (hld : MegaImemLoaded 1 imW1S) (hsp : getSReg cW1S .x2 = c1Sp)
    (h10 : getSReg cW1S .x10 = c1Sp + 376#32) (h11 : getSReg cW1S .x11 = c1Slot 1)
    (h12 : getSReg cW1S .x12 = w32 4) (h13 : getSReg cW1S .x13 = w32 16) :
    let r2 := wnafEnc 4 (words32Nat u2)
    ∃ tr cSh imSh,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cW1S ∧ im = imW1S)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x652#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      getSReg cSh .x2 = c1Sp ∧
      r2.length ≤ 65 ∧
      readWnafHws imSh (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
      imSh.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 r2.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 0 ∧
      imSh.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 1#32 ∧
      (∀ w : BitVec 10, ¬ (896 ≤ w.toNat ∧ w.toNat < 905) → w.toNat ≠ 1017 → w.toNat ≠ 1019 →
        w.toNat ≠ 1020 → w.toNat ≠ 1022 → (w.toNat < 974 ∨ 1016 ≤ w.toNat) →
        imSh.readWord w = imW1S.readWord w) := by
  have h556S : isMegaStackWordAddr 1 (c1Sp + 556#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hm1Eq : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hjW2 := coreIoExec_jal_tgt 1 0x640 .x1 (relI64 0x54c 0x640) 2 0x54c#32 0x642#32
    cert_c1W2J (by decide) (by decide) (by decide) cW1S imW1S hpc hnt hnp hld
  let cJW2 := { setSReg cW1S .x1 0x642#32 with pc := 0x54c#32 }
  obtain ⟨trW2, cW2, imW2, hcmW2, hexW2, hpcW2, hntW2, hnpW2, hldW2, hspW2, h10W2, hr2Len,
      hhw2W2, hpresW2⟩ :=
    c1_wnaf_enc_exec 4 16 (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) cJW2 imW1S (c1Sp + 376#32) (c1Slot 1)
      0x642#32 u2 hu2L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) hu2Rd (Or.inl (by decide)) rfl
      ((setSReg_trapped ..).trans hnt) ((setSReg_pendingWb ..).trans hnp) hld
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans hsp)
      ((getSReg_with_pc ..).trans (getSReg_setSReg_same _ rfl _)) (by decide)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h10)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h11)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h12)
      ((getSReg_with_pc ..).trans <| (getSReg_setSReg_ne _ (by decide) _).trans h13)
  let imS1 := imW2.writeWord ((c1Sp + 556#32).extractLsb' 2 10)
    (w32 (wnafEnc 4 (words32Nat u2)).length + 0xffffffff#32)
  obtain ⟨cShA, trShA, hcmShA, hblkShA, hpcShA, hntShA, hnpShA, hspShA⟩ :=
    run_blk cert_c1ShInitA hpcW2 hntW2 hnpW2 hldW2 (imF := imS1) (P := fun c => getSReg c .x2 =
      c1Sp)
      (pre_addi h10W2 (by rw [hm1Eq]) <|
        pre_sw (by sreg; exact hspW2) (i64w 556 556#32) h556S fun _ => trivial)
      (ev_addi h10W2 (by rw [hm1Eq]) <|
        ev_sw (by sreg; exact hspW2) (by sreg) (i64w 556 556#32) <| ev_done (by sreg; exact hspW2))
  have hldS1 : MegaImemLoaded 1 imS1 := megaImemLoaded_writeWord_stack hldW2 h556S
  let imS2 := imS1.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 1#32
  let imSh := imS2.writeWord ((c1Sp + 560#32).extractLsb' 2 10) 0#32
  obtain ⟨cSh, trShB, hcmShB, hblkShB, hpcSh, hntSh, hnpSh, hspSh⟩ :=
    run_blk cert_c1ShInitB (hpcShA.trans (by decide)) hntShA hnpShA hldS1 (imF := imSh)
      (P := fun c => getSReg c .x2 = c1Sp)
      (pre_addi (v := 1#32) (gr_x0 _) (by decide) <|
        pre_sw (by sreg; exact hspShA) (i64w 568 568#32) h568S fun _ =>
        pre_sw (by sreg; exact hspShA) (i64w 560 560#32) h560S fun _ => trivial)
      (ev_addi (v := 1#32) (gr_x0 _) (by decide) <|
        ev_sw (by sreg; exact hspShA) (by sreg) (i64w 568 568#32) <|
        ev_sw (by sreg; exact hspShA) (gr_x0 _) (i64w 560 560#32) <|
        ev_done (by sreg; exact hspShA))
  have hldSh : MegaImemLoaded 1 imSh :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldS1 h568S) h560S
  have hagS1 : imemAgreeOutside imW2 imS1 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 556#32) (by decide) (by decide) (by decide)
  have hagS2 : imemAgreeOutside imS1 imS2 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
  have hagS3 : imemAgreeOutside imS2 imSh 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
  have hhw2Sh : readWnafHws imSh (c1Sp + 376#32) (wnafEnc 4 (words32Nat u2)).length =
      (wnafEnc 4 (words32Nat u2)).map (wnafRecHw 16) := by
    rw [← hhw2W2]
    have h974 : (c1Sp + 376#32).toNat = 3896 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 4 (words32Nat u2)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 376#32) (2 * i) (by lia)
    have hex : (((c1Sp + 376#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3896 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h974,
        Nat.shiftRight_eq_div_pow]
      lia
    rw [hagS3 _ (Or.inl (by lia)), hagS2 _ (Or.inl (by lia)), hagS1 _ (Or.inl (by lia))]
  refine ⟨_, cSh, imSh, ?_, ct (ct (ct hjW2 hexW2) hblkShA) hblkShB,
    hpcSh.trans (by decide), hntSh, hnpSh, hldSh, hspSh, hr2Len, hhw2Sh,
    by
      rw [hagS3 _ (Or.inl (by decide)), hagS2 _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same ..,
    WordMem.readWord_writeWord_same ..,
    by
      rw [hagS3 _ (Or.inr (by decide))]
      exact WordMem.readWord_writeWord_same ..,
    fun w hlo h17 h19 h20 h22 hout => ?_⟩
  · simp only [commProj_append, hcmW2, hcmShA, hcmShB, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · have h974 : (c1Sp + 376#32).toNat = 3896 := by decide
    rw [hagS3 w (by lia), hagS2 w (by lia), hagS1 w (by lia)]
    exact hpresW2 w hlo h17 (by lia)

private theorem c1_stage_wnaf_init_exec (c61e : CSt) (imH0 : Imem) (stP0 : C1HelperState)
    (u1 u2 : L32) (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hmemP0 : C1HelperMem imH0 stP0)
    (hpc : c61e.pc = 0x61e#32) (hnt : c61e.trapped = false) (hnp : c61e.pendingWb = none)
    (hld : MegaImemLoaded 1 imH0) (hsp : getSReg c61e .x2 = c1Sp) :
    let r1 := wnafEnc 6 (words32Nat u1)
    let r2 := wnafEnc 4 (words32Nat u2)
    ∃ tr cSh imSh stP2,
      (∀ j : Fin 4, stP2.tblXQ j = stP0.tblXQ j) ∧
      commProj tr = u1.map (.fifoPop 0) ++ u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => c = c61e ∧ im = imH0)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x652#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      getSReg cSh .x2 = c1Sp ∧
      r1.length ≤ 43 ∧ r2.length ≤ 65 ∧
      (∀ j : Fin 4, readWords imSh (c1Slot (5 + j.val)) 8 = stP0.tblXQ j) ∧
      readWnafHws imSh (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
      readWnafHws imSh (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
      imSh.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 r1.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 r2.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 0 ∧
      imSh.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 1#32 ∧
      (∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
        im'.readWord w = imSh.readWord w) → C1HelperMem im' stP2) := by
  obtain ⟨trU, cU2, imU2, hcmU, hexU, hpcU, hntU, hnpU, hldU, hspU, hu1Rd, hu2Rd, hagU⟩ :=
    c1_stage_pop_u_exec c61e imH0 u1 u2 hu1L hu2L hpc hnt hnp hld hsp
  obtain ⟨trW1, cW1S, imW1S, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hldW1, hspW1, h10W1, h11W1,
      h12W1, h13W1, hr1L, hhw1, hi1, hpres1⟩ :=
    c1_stage_wnaf1_exec cU2 imU2 u1 hu1L hu1Rd hpcU hntU hnpU hldU hspU
  have hu2Rd1 : readWords imW1S (c1Slot 1) 8 = u2 := by
    rw [← hu2Rd]
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imW1S _ 8 i hi (by decide), readWords_getElem imU2 _ 8 i hi (by decide)]
    have hidx : ((c1Slot 1 + w32 (4 * i)).extractLsb' 2 10).toNat = 888 + i := by
      have h1 : (c1Slot 1).toNat = 3552 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, h1,
        Nat.shiftRight_eq_div_pow]
      lia
    exact hpres1 _ (by lia) (by lia) (by lia) (Or.inl (by lia))
  obtain ⟨trW2, cSh, imSh, hcmW2, hexW2, hpcSh, hntSh, hnpSh, hldSh, hspSh, hr2L, hhw2,
      hi2, hpos, hinf, hpres2⟩ :=
    c1_stage_wnaf2_exec cW1S imW1S u2 hu2L hu2Rd1 hpcW1 hntW1 hnpW1 hldW1 hspW1
      h10W1 h11W1 h12W1 h13W1
  have htblSh : ∀ j : Fin 4, readWords imSh (c1Slot (5 + j.val)) 8 = stP0.tblXQ j := fun j => by
    rw [← (hmemP0.1 j).1]
    have hS := c1Slot_toNat (k := 5 + j.val) (by lia)
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imSh _ 8 i hi (by lia), readWords_getElem imH0 _ 8 i hi (by lia)]
    have hwi : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
        (c1Slot (5 + j.val)).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      lia
    rw [hpres2 _ (by lia) (by lia) (by lia) (by lia) (by lia) (Or.inl (by lia)),
      hpres1 _ (by lia) (by lia) (by lia) (Or.inl (by lia)), hagU _ (Or.inr (by lia))]
  have hhw1Sh : readWnafHws imSh (c1Sp + 288#32) (wnafEnc 6 (words32Nat u1)).length =
      (wnafEnc 6 (words32Nat u1)).map (wnafRecHw 0) := by
    rw [← hhw1]
    have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 6 (words32Nat u1)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 288#32) (2 * i) (by lia)
    have hex : (((c1Sp + 288#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3808 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h952,
        Nat.shiftRight_eq_div_pow]
      lia
    rw [hpres2 _ (by lia) (by lia) (by lia) (by lia) (by lia) (Or.inl (by lia))]
  have hi1Sh : imSh.readWord ((c1Sp + 552#32).extractLsb' 2 10) =
      w32 (wnafEnc 6 (words32Nat u1)).length + 0xffffffff#32 := by
    have h1018 : ((c1Sp + 552#32).extractLsb' 2 10).toNat = 1018 := by decide
    rw [hpres2 _ (by lia) (by lia) (by lia) (by lia) (by lia) (Or.inr (by lia)), hi1]
  let stP2 : C1HelperState :=
    { tblXQ := stP0.tblXQ, ovl := fun j => readWords imSh (c1Slot (9 + j.val)) 8 }
  have hstP2Mem : ∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
      im'.readWord w = imSh.readWord w) → C1HelperMem im' stP2 :=
    fun im' hp' => ⟨fun j => ⟨c1_tblXQ_read_of_words hp' htblSh j, (hmemP0.1 j).2⟩,
      fun j => by
        refine ⟨?_, readWords_length ..⟩
        have hS := c1Slot_toNat (k := 9 + j.val) (by lia)
        apply List.ext_getElem (by simp [stP2, readWords_length])
        intro i hi _
        rw [readWords_length] at hi
        rw [readWords_getElem im' _ 8 i hi (by lia), readWords_getElem imSh _ 8 i hi (by lia)]
        have hwi : ((c1Slot (9 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
            (c1Slot (9 + j.val)).toNat / 4 + i := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
            Nat.shiftRight_eq_div_pow]
          lia
        exact hp' _ (by lia)⟩
  refine ⟨_, cSh, imSh, stP2, fun _ => rfl, ?_,
    (hexU.trans (hexW1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcSh, hntSh, hnpSh, hldSh, hspSh, hr1L, hr2L, htblSh, hhw1Sh, hhw2, hi1Sh, hi2, hpos, hinf,
    hstP2Mem⟩
  simp only [commProj_append, hcmU, hcmW1, hcmW2, List.append_nil]

theorem c1_full_exec (c0 : CSt) (im0 : Imem) (d : C1RunData)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (st0 : C1HelperState) (hmem0 : C1HelperMem im0 st0) (hv : d.valid st0)
    (hp2Ovl : ∀ op ∈ d.p2Ops, ∀ slot, op ≠ .ldOvl slot) :
    ∃ tr c1 im1 stP2,
      (∀ j : Fin 4, stP2.tblXQ j = (c1HelperLoopSpec st0 d.p0Ops).2.tblXQ j) ∧
      commProj tr = c1MainComm d st0 stP2 ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨trH, cOkB, hcmH, hexH, hpcOkB, hntOkB, hnpOkB, hspOkB, h13OkB⟩ :=
    c1_stage_hdr_exec c0 im0 d.okBasic hpc hnt hnp hld
  have hbrOkB := coreIoExec_branch_tgt 1 0x612 0 .x13 .x0 (relI64 0x798 0x612) 4 0x798#32 0x616#32
    cert_c1BrOkB (by decide) (by decide) (by decide) cOkB im0 hpcOkB hntOkB hnpOkB hld
  by_cases hokB : d.okBasic = 0#32
  · have hcT : branchCond 0 (getSReg cOkB .x13) (getSReg cOkB .x0) = true := by
      rw [h13OkB, hokB, c1_getSReg_x0_d]
      rfl
    have hbr' : CoreIoExec 1 [(0x612#32, .pure)] (fun c im => c = cOkB ∧ im = im0)
        (fun c im => c = { cOkB with pc := 0x798#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbrOkB
    obtain ⟨trD, cD, hcmD, hexD⟩ :=
      c1_done_exec { cOkB with pc := 0x798#32 } im0 rfl hntOkB hnpOkB hld
    refine ⟨_, cD, im0, (c1HelperLoopSpec st0 d.p0Ops).2, fun _ => rfl, ?_,
      (hexH.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))⟩
    simp only [c1MainComm, hokB, ↓reduceIte, commProj_append, hcmH, hcmD,
      show commProj [(0x612#32, .pure)] = [] from rfl, List.nil_append,
      List.append_assoc]
  · obtain ⟨hp0V, _, hcurImpl⟩ := hv.2 hokB
    have hcF : branchCond 0 (getSReg cOkB .x13) (getSReg cOkB .x0) = false := by
      rw [h13OkB, c1_getSReg_x0_d]
      exact beq_false_of_ne hokB
    let c616 := { cOkB with pc := 0x616#32 }
    have hbr' : CoreIoExec 1 [(0x612#32, .pure)] (fun c im => c = cOkB ∧ im = im0)
        (fun c im => c = c616 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcF, c616] using hbrOkB
    have hjH0 := coreIoExec_jal_tgt 1 0x616 .x1 (relI64 0x4f0 0x616) 2 0x4f0#32 0x618#32
      cert_c1P0Help (by decide) (by decide) (by decide) c616 im0 rfl hntOkB hnpOkB hld
    let cJH0 := { setSReg c616 .x1 0x618#32 with pc := 0x4f0#32 }
    rcases hp0Spec : c1HelperLoopSpec st0 d.p0Ops with ⟨p0Comm, stP0⟩
    obtain ⟨trH0, cH0, imH0, hcmH0, hexH0, hpcH0, hntH0, hnpH0, hldH0, hspH0, hmemP0⟩ := by
      have h := c1_helper_lp_exec cJH0 im0 st0 0x618#32 d.p0Ops hp0V hmem0 rfl
        (by simp only [cJH0, c616, setSReg_trapped, hntOkB])
        (by simp only [cJH0, c616, setSReg_pendingWb, hnpOkB]) hld
        (by simp only [cJH0, c616, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hspOkB])
        (by simp only [cJH0, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      rw [hp0Spec] at h
      exact h
    obtain ⟨cOkC, trOkC, hcmOkC, hblkOkC, hpcOkC, hntOkC, hnpOkC, h13OkC, hspOkC⟩ :=
      run_blk cert_c1PopOkC hpcH0 hntH0 hnpH0 hldH0 (pops := [d.okCurve])
        (P := fun c => getSReg c .x13 = d.okCurve ∧ getSReg c .x2 = c1Sp)
        ⟨List.cons_ne_nil _ _, trivial⟩
        (ev_pop <| ev_done ⟨by sreg, by sreg; exact hspH0⟩)
    have hbrOkC := coreIoExec_branch_tgt 1 0x61a 0 .x13 .x0 (relI64 0x798 0x61a) 4 0x798#32 0x61e#32
      cert_c1BrOkC (by decide) (by decide) (by decide) cOkC imH0 (hpcOkC.trans (by decide))
      hntOkC hnpOkC hldH0
    have hpreOkC := ct (ct (ct (ct hexH hbr') hjH0) hexH0) hblkOkC
    by_cases hokC : d.okCurve = 0#32
    · have hcT : branchCond 0 (getSReg cOkC .x13) (getSReg cOkC .x0) = true := by
        rw [h13OkC, hokC, gr_x0]
        rfl
      have hbrC' : CoreIoExec 1 [(0x61a#32, .pure)] (fun c im => c = cOkC ∧ im = imH0)
          (fun c im => c = { cOkC with pc := 0x798#32 } ∧ im = imH0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbrOkC
      obtain ⟨trD, cD, hcmD, hexD⟩ :=
        c1_done_exec { cOkC with pc := 0x798#32 } imH0 rfl hntOkC hnpOkC hldH0
      refine ⟨_, cD, imH0, stP0, fun _ => rfl, ?_, ct (ct hpreOkC hbrC') hexD⟩
      simp only [c1MainComm, hokB, hokC, ↓reduceIte, hp0Spec, commProj_append, hcmH, hcmH0,
        hcmOkC, hcmD, commProj, BioIoOp.isComm, Bool.false_eq_true, List.nil_append,
        List.append_assoc]
    · have hcurV := hcurImpl hokC
      rw [hp0Spec] at hcurV
      obtain ⟨hu1L, hu2L, htblLt, hshVal, hp2V⟩ := hcurV
      have hcF : branchCond 0 (getSReg cOkC .x13) (getSReg cOkC .x0) = false := by
        rw [h13OkC, gr_x0]
        exact beq_false_of_ne hokC
      let c61e := { cOkC with pc := 0x61e#32 }
      have hbrC' : CoreIoExec 1 [(0x61a#32, .pure)] (fun c im => c = cOkC ∧ im = imH0)
          (fun c im => c = c61e ∧ im = imH0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, c61e] using hbrOkC
      obtain ⟨trW, cSh, imSh, stP2, hstEq, hcmW, hexW, hpcSh, hntSh, hnpSh, hldSh, hspSh,
          hr1L, hr2L, htblSh, hhw1Sh, hhw2Sh, hi1Sh, hi2Sh, hposSh, hinfSh, hstP2Mem⟩ :=
        c1_stage_wnaf_init_exec c61e imH0 stP0 d.u1 d.u2 hu1L hu2L hmemP0 rfl hntOkC hnpOkC hldH0
          ((getSReg_with_pc ..).trans hspOkC)
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      have hb1 := wnafEnc_eval_and_bounds (w := 6) (by decide) (words32Nat_lt_pow256 hu1L)
      have hb2 := wnafEnc_eval_and_bounds (w := 4) (by decide) (words32Nat_lt_pow256 hu2L)
      have hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32 := fun r hr =>
        ⟨hb1.2.2.1 r hr, wnafOrdered_absVal hb1.2.1 r hr⟩
      have hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8 := fun r hr =>
        ⟨hb2.2.2.1 r hr, wnafOrdered_absVal hb2.2.1 r hr⟩
      obtain ⟨trSh, cEnd, imEnd, hcmSh, hexSh⟩ :=
        c1_sh_lp_exec stP0.tblXQ r1 r2 htblLt hr1L hr2L hr1B hr2B stP2 d.p2Ops hp2V
          (r1.length + r2.length) r1.length r2.length rfl (Nat.le_refl _) (Nat.le_refl _)
          true 0 (by decide) [] d.steps d.tailDbls cSh imSh
          (fun h => absurd h (by decide)) hshVal htblSh hhw1Sh hhw2Sh
          (fun h => absurd h (by decide)) hi1Sh hi2Sh hposSh hinfSh hstP2Mem
          hpcSh hntSh hnpSh hldSh hspSh
      have _ := hp2Ovl
      refine ⟨_, cEnd, imEnd, stP2, hstEq, ?_, ct (ct (ct hpreOkC hbrC') hexW) hexSh⟩
      simp only [c1MainComm, hokB, hokC, ↓reduceIte, hp0Spec, commProj_append, hcmH, hcmH0,
        hcmOkC, hcmW, hcmSh, commProj, BioIoOp.isComm, Bool.false_eq_true, List.nil_append,
        List.append_assoc, r1, r2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
