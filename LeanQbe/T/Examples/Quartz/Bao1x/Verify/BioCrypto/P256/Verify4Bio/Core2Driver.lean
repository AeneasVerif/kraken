/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Phase1

/-!
# Core 2 Full End-to-End Driver (`P256.Verify4Bio.Core2Driver`)

Complete `CoreIoExec 2` proof of `p256_verify_mega_c2.S` from reset (`pc = 0x0000`) through
Phase 0A/0B/0C handoffs and Phase 1 Pair-B Master loop to clean halt (`pc = 0x0936`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Full Core 2 Input Bundle & Communication Specification -/

structure C2RunData where
  qx : L32
  qy : L32
  okRs : W32
  s : L32
  r : L32
  z : L32
  u1 : L32
  u2 : L32
  okCurve : W32
  y1Q : L32
  zFinal : L32
  dP : L32
  y7Q : L32
  y5Q : L32
  y3Q : L32
  cmds : List C2P1Cmd

def C2RunData.tblYQ (d : C2RunData) : Fin 4 → L32
  | ⟨0, _⟩ => d.y1Q
  | ⟨1, _⟩ => d.y3Q
  | ⟨2, _⟩ => d.y5Q
  | ⟨3, _⟩ => d.y7Q

def C2RunData.valid (d : C2RunData) : Prop :=
  d.qx.length = 8 ∧ d.qy.length = 8 ∧
  (d.okRs = 0#32 ∨ d.okRs = 1#32) ∧
  d.s.length = 8 ∧ d.r.length = 8 ∧ d.z.length = 8 ∧
  d.u1.length = 8 ∧ d.u2.length = 8 ∧
  (d.okCurve = 0#32 ∨ d.okCurve = 1#32) ∧
  d.y1Q.length = 8 ∧ d.zFinal.length = 8 ∧ d.dP.length = 8 ∧
  d.y7Q.length = 8 ∧ d.y5Q.length = 8 ∧ d.y3Q.length = 8 ∧
  (d.okCurve ≠ 0#32 →
    (∀ j : Fin 4, 1 ≤ words32Nat (d.tblYQ j) ∧ words32Nat (d.tblYQ j) < p256) ∧
    (∀ c ∈ d.cmds, c.valid) ∧
    (∀ c, d.cmds.head? = some c → ∃ w nx, c = .load w nx))

noncomputable def c2MainComm (d : C2RunData) (hv : d.valid) : List BioIoOp :=
  let okQx : W32 := if words32Nat d.qx < p256 then 1#32 else 0#32
  let okQy : W32 := if words32Nat d.qy < p256 then 1#32 else 0#32
  let okBasic : W32 := (okQx &&& okQy) &&& d.okRs
  let hdr :=
    d.qx.map (.fifoPop 1) ++ d.qy.map (.fifoPop 1) ++ [.evSet 4#24] ++
    [.fifoPop 2 d.okRs, .fifoPush 3 okBasic, .fifoPush 1 okBasic]
  if okBasic = 0#32 then
    hdr ++ [.evSet 0x10#24, .halt]
  else
    let p0a :=
      d.s.map (.fifoPop 2) ++ d.s.map (.fifoPush 1) ++
      d.r.map (.fifoPop 2) ++ d.z.map (.fifoPop 2) ++
      d.qx.map (.fifoPush 3) ++ d.qy.map (.fifoPush 3) ++
      d.r.map (.fifoPush 1) ++ d.z.map (.fifoPush 1) ++
      [.evWait 0x200#32, .evClr 0x200#24] ++
      d.u1.map (.fifoPop 1) ++ d.u2.map (.fifoPop 1) ++
      [.evSet 0x100#24, .fifoPop 2 d.okCurve, .fifoPush 1 d.okCurve]
    if hcur : d.okCurve = 0#32 then
      hdr ++ p0a ++ [.evSet 0x10#24, .halt]
    else
      let p0bc :=
        d.y1Q.map (.fifoPop 2) ++
        d.zFinal.map (.fifoPop 2) ++ d.zFinal.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.dP.map (.fifoPop 1) ++ [.evSet 0x100#24] ++
        d.dP.map (.fifoPush 3) ++
        d.y7Q.map (.fifoPop 2) ++ d.y5Q.map (.fifoPop 2) ++ d.y3Q.map (.fifoPop 2) ++
        d.u1.map (.fifoPush 3) ++ d.u2.map (.fifoPush 3)
      hdr ++ p0a ++ p0bc ++
        c2P1LoopComm d.tblYQ d.qx d.qy d.zFinal d.cmds
          (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hcur).2.1

/-! ## 2. Compact Step Kit & Certified Phase 0 Blocks -/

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
private theorem pc_stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) :
    (stepC c rd v sz).pc = c.pc + w32 sz := by
  unfold stepC
  rfl
private theorem pc_stepPc (c : CSt) (sz : Nat) : (stepPc c sz).pc = c.pc + w32 sz := by
  unfold stepPc
  rfl
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]

private def isFreeOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop | .fifoPush _ _ | .evSet _ => true
  | _ => false

private theorem pre_free {cid : CoreId} {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isFreeOp p.2.1) = true) :
    ∀ c im pops, MegaBlockPre cid ops c im pops := by
  induction ops with
  | nil =>
    intro _ _ _
    trivial
  | cons hd tl ih =>
    intro c im pops
    rcases hd with ⟨_, op, _⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | bin _ _ _ _ | imm _ _ _ _ | nop | fifoPush _ _ | evSet _ => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1
private theorem pre_pop {cid pc sz rd fid rest c im v pops}
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) := by
  unfold stepC at hrest
  exact ⟨List.cons_ne_nil _ _, hrest⟩
private theorem pre_bin {cid pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, im, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_nop {pc sz rest c im pops cm P}
    (hr : EvBlk rest (stepPc c sz) im pops cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : evalMegaBinOp bop v1 v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_imm {pc sz iop rd rs1 imm rest c im pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops cm P := ev_imm h1 hv hr
private theorem ev_lui {pc sz rd rest c im pops cm P v} {imm : Int64}
    (hv : (imm.toBitVec.setWidth 32) <<< (12 : Nat) = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .imm .lui rd .x0 imm, sz) :: rest) c im pops cm P := ev_imm (gr_x0 c) hv hr
private theorem ev_pop {pc sz rd fid rest c im v pops cm P}
    (hr : EvBlk rest (stepC c rd v sz) im pops cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_push {pc sz fid rs rest c im pops cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im pops cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im pops (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_evSet {pc sz rs rest c im pops cm P v ev}
    (h1 : getSReg c rs = v) (hev : v.extractLsb' 0 24 = ev)
    (hr : EvBlk rest (stepPc c sz) im pops cm P) :
    EvBlk ((pc, .evSet rs, sz) :: rest) c im pops (.evSet ev :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hev
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops cm P}
    (hcert : decodeMegaBlock 2 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 2 im)
    (hpre : MegaBlockPre 2 ops c im pops) (hev : EvBlk ops c im pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 2 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = im ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 2 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 2 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 2 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 2 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 2 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
private theorem ct13 {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 2 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 2 tr2 (fun c im => (∃ v, c = setSReg cM .x13 v) ∧ im = imM) Q') :
    CoreIoExec 2 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
    (fun _ _ h => h))

private theorem c2_call_wait_c3 {pc : Nat} {off : Int64}
    (hjal : checkJalAt 2 pc .x1 off 2 = true)
    (hnext : w32 pc + 2#32 = w32 (pc + 2))
    (htgt : w32 pc + off.toBitVec.setWidth 32 = 0x6a8#32)
    (hev : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = [.evWait 0x200#32, .evClr 0x200#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c2Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj := coreIoExec_jal_tgt 2 pc .x1 off 2 0x6a8#32 (w32 (pc + 2))
    hjal hnext htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x6a8#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c2_wait_c3_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hev
  exact ⟨_, cW, by rw [commProj_append, hcmW]; rfl, ct hj hexW, hpcW, hntW, hnpW,
    by rw [hfrW .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide),
      hsp]⟩

private theorem c2_call_ack_c3 {pc : Nat} {off : Int64}
    (hjal : checkJalAt 2 pc .x1 off 2 = true)
    (hnext : w32 pc + 2#32 = w32 (pc + 2))
    (htgt : w32 pc + off.toBitVec.setWidth 32 = 0x6b4#32)
    (hev : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1,
      commProj tr = [.evSet 0x100#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c2Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj := coreIoExec_jal_tgt 2 pc .x1 off 2 0x6b4#32 (w32 (pc + 2))
    hjal hnext htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x6b4#32 }
  obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hfrA⟩ :=
    c2_ack_c3_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hev
  exact ⟨_, cA, by rw [commProj_append, hcmA]; rfl, ct13 hj hexA, hpcA, hntA, hnpA,
    by rw [hfrA .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]⟩

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private noncomputable def c2WakeLt1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x77a, .imm .addi .x13 .x0 4, 2), (0x77c, .evSet .x13, 2),
   (0x77e, .bin .add .x10 .x0 .x2, 2), (0x780, .imm .auipc .x11 .x0 0, 4),
   (0x784, .imm .addi .x11 .x11 448, 4)]
private noncomputable def c2Lt2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x78a, .bin .add .x9 .x0 .x10, 2), (0x78c, .imm .addi .x10 .x2 32, 2),
   (0x78e, .imm .auipc .x11 .x0 0, 4), (0x792, .imm .addi .x11 .x11 434, 4)]
private noncomputable def c2OkBasicOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x798, .bin .and .x9 .x9 .x10, 2), (0x79a, .fifoPop .x13 2, 2),
   (0x79c, .bin .and .x9 .x9 .x13, 2), (0x79e, .fifoPush 3 .x9, 2),
   (0x7a0, .fifoPush 1 .x9, 2)]
private noncomputable def c2OkCurveOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7d2, .fifoPop .x13 2, 2), (0x7d4, .fifoPush 1 .x13, 2)]

private noncomputable def c2AlignNops : List (Nat × MegaMiniOp × Nat) :=
  [(0x806, .nop, 2), (0x808, .nop, 4), (0x80c, .nop, 4)]

/-! ## 3. Phase 0 Helper Stages (`0x000..0x7a6`, `0x7a6..0x7da`, `0x7da..0x810`) -/

private theorem c2_stage_hdr_exec (c0 : CSt) (im0 : Imem) (qx qy : L32) (okRs : W32)
    (hqxLen : qx.length = 8) (hqyLen : qy.length = 8)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) :
    let okQx : W32 := if words32Nat qx < p256 then 1#32 else 0#32
    let okQy : W32 := if words32Nat qy < p256 then 1#32 else 0#32
    let okBasic : W32 := (okQx &&& okQy) &&& okRs
    ∃ tr c1 im1,
      commProj tr =
        qx.map (.fifoPop 1) ++ qy.map (.fifoPop 1) ++ [.evSet 4#24] ++
        [.fifoPop 2 okRs, .fifoPush 3 okBasic, .fifoPush 1 okBasic] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = (if okBasic = 0#32 then 0x930#32 else 0x7a6#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = qx ∧ readWords im1 (c2Slot 1) 8 = qy := by
  dsimp only
  have hw1 : isWritableSReg .x1 = true := by decide
  obtain ⟨c0', tr0, hcm0, hblk0, hpc0, htr0, hnp0, hsp0⟩ :=
    run_blk (n := 1) (pc := 0x000) (ops := [(0x000, .imm .lui .x2 .x0 1, 4)])
      (P := fun c => getSReg c .x2 = 0x1000#32)
      (by decide) hpc hnt hnp hld (pre_free (by decide) _ _ _)
      (ev_lui (v := 0x1000#32) (by decide) <| ev_done (by sreg))
  have hj0 := coreIoExec_jal_tgt 2 0x004 .x0 1900 2 0x770#32 0x006#32 (by decide)
    (by decide) (by decide) (by decide) c0' im0 (hpc0.trans (by decide)) htr0 hnp0 hld
  let cM := { c0' with pc := 0x770#32 }
  obtain ⟨cP, trP, hcmP, hblkP, hpcP, htrP, hnpP, hspP⟩ :=
    run_blk (n := 1) (pc := 0x770) (ops := [(0x770, .imm .addi .x2 .x2 (-352), 2)])
      (P := fun c => getSReg c .x2 = c2Sp)
      (by decide) (c := cM) rfl htr0 hnp0 hld (pre_free (by decide) _ _ _)
      (ev_addi (v1 := 0x1000#32) (v := c2Sp) (by rw [getSReg_with_pc]; exact hsp0) (by decide) <|
        ev_done (by sreg))
  obtain ⟨trQx, cQx, im1, hcmQx, hexQx, hpcQx, hntQx, hnpQx, hld1, hag1, hqxRd, hspQx⟩ :=
    c2_call_pop17_x13 0x772 0 (-184) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) cP im0 qx hqxLen (hpcP.trans (by decide)) htrP hnpP hld hspP
  obtain ⟨trQy, cQy, im2, hcmQy, hexQy, hpcQy, hntQy, hnpQy, hld2, hag2, hqyRd, hspQy⟩ :=
    c2_call_pop17_x13 0x776 1 (-188) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) cQx im1 qy hqyLen hpcQx hntQx hnpQx hld1 hspQx
  have hqx2 : readWords im2 (c2Slot 0) 8 = qx :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hqxRd
  obtain ⟨cW, trW, hcmW, hblkW, hpcW, htrW, hnpW, h2W, h10W, h11W⟩ :=
    run_blk (n := 5) (pc := 0x77a) (ops := c2WakeLt1Ops)
      (P := fun c => getSReg c .x2 = c2Sp ∧ getSReg c .x10 = c2Slot 0 ∧ getSReg c .x11 = 0x0940#32)
      (by decide) hpcQy hntQy hnpQy hld2 (pre_free (by decide) _ _ _)
      (ev_addi (v := 4#32) (by sreg) (by decide) <|
       ev_evSet (v := 4#32) (ev := 4#24) (by sreg) (by decide) <|
       ev_bin (v := c2Slot 0) (by sreg) (by sreg) (BitVec.zero_add _) <|
       ev_imm (v := 0x780#32) (by sreg) (by
         change (stepC (stepPc (stepC cQy .x13 4#32 2) 2) .x10 (c2Slot 0) 2).pc + _ = _
         rw [pc_stepC, pc_stepPc, pc_stepC, hpcQy]
         decide) <|
       ev_addi (v := 0x0940#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg⟩)
  have hjLt1 := coreIoExec_jal_tgt 2 0x788 .x1 (-260) 2 0x684#32 0x78a#32 (by decide)
    (by decide) (by decide) (by decide) cW im2 (hpcW.trans (by decide)) htrW hnpW hld2
  let cLt1 := { setSReg cW .x1 0x78a#32 with pc := 0x684#32 }
  obtain ⟨trL1, cL1, hcmL1, hexL1, hpcL1, hntL1, hnpL1, h10L1, hfrL1⟩ :=
    c2_lt8_exec cLt1 im2 (c2Slot 0) 0x0940#32 0x78a#32 qx constPWords hqxLen rfl rfl htrW hnpW hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10W])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11W])
      (by decide) (by decide) hqx2 (by decide) (by decide) (c2_rodata_const_P hld2)
  rw [words32Nat_constP] at h10L1
  have hspL1 : getSReg cL1 .x2 = c2Sp := by
    rw [hfrL1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2W]
  let okQx : W32 := if words32Nat qx < p256 then 1#32 else 0#32
  obtain ⟨cL2, trL2p, hcmL2p, hblkL2, hpcL2, htrL2, hnpL2, h2L2, h9L2p, h10L2p, h11L2p⟩ :=
    run_blk (n := 4) (pc := 0x78a) (ops := c2Lt2Ops)
      (P := fun c => getSReg c .x2 = c2Sp ∧ getSReg c .x9 = okQx ∧
        getSReg c .x10 = c2Slot 1 ∧ getSReg c .x11 = 0x0940#32)
      (by decide) hpcL1 hntL1 hnpL1 hld2 (pre_free (by decide) _ _ _)
      (ev_bin (v := okQx) (by sreg) h10L1 (BitVec.zero_add _) <|
       ev_addi (v := c2Slot 1) (by sreg) (by decide) <|
       ev_imm (v := 0x78e#32) (by sreg) (by
         change (stepC (stepC cL1 .x9 okQx 2) .x10 (c2Slot 1) 2).pc + _ = _
         rw [pc_stepC, pc_stepC, hpcL1]
         decide) <|
       ev_addi (v := 0x0940#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
  have hjLt2 := coreIoExec_jal_tgt 2 0x796 .x1 (-274) 2 0x684#32 0x798#32 (by decide)
    (by decide) (by decide) (by decide) cL2 im2 (hpcL2.trans (by decide)) htrL2 hnpL2 hld2
  let cLt2 := { setSReg cL2 .x1 0x798#32 with pc := 0x684#32 }
  obtain ⟨trL2, cL2', hcmL2, hexL2, hpcL2', hntL2', hnpL2', h10L2, hfrL2⟩ :=
    c2_lt8_exec cLt2 im2 (c2Slot 1) 0x0940#32 0x798#32 qy constPWords hqyLen rfl rfl htrL2 hnpL2
      hld2 (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10L2p])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11L2p])
      (by decide) (by decide) hqyRd (by decide) (by decide) (c2_rodata_const_P hld2)
  rw [words32Nat_constP] at h10L2
  have hspL2 : getSReg cL2' .x2 = c2Sp := by
    rw [hfrL2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2L2]
  have h9L2 : getSReg cL2' .x9 = okQx := by
    rw [hfrL2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h9L2p]
  let okB := (okQx &&& (if words32Nat qy < p256 then 1#32 else 0#32)) &&& okRs
  obtain ⟨cB, trB, hcmB, hblkB, hpcB, htrB, hnpB, h9B, h2B⟩ :=
    run_blk (n := 5) (pc := 0x798) (ops := c2OkBasicOps)
      (P := fun c => getSReg c .x9 = okB ∧ getSReg c .x2 = c2Sp)
      (by decide) hpcL2' hntL2' hnpL2' hld2
      (pre_bin fun _ => pre_pop (pre_free (by decide) _ _ _))
      (ev_bin (by sreg) (by sreg) rfl <|
       ev_pop (v := okRs) <|
       ev_bin (v := okB) (by sreg) (by sreg) rfl <|
       ev_push (v := okB) (by sreg) <|
       ev_push (v := okB) (by sreg) <|
       ev_done ⟨by sreg, by sreg⟩)
  have hbr := coreIoExec_branch_tgt 2 0x7a2 0 .x9 .x0 398 4 0x930#32 0x7a6#32 (by decide)
    (by decide) (by decide) (by decide) cB im2 (hpcB.trans (by decide)) htrB hnpB hld2
  have hcond : branchCond 0 (getSReg cB .x9) (getSReg cB .x0) = decide (okB = 0#32) := by
    rw [h9B, gr_x0]
    rfl
  have hbr' : CoreIoExec 2 [(0x7a2#32, .pure)] (fun c im => c = cB ∧ im = im2)
      (fun c im => c = { cB with pc := if okB = 0#32 then 0x930#32 else 0x7a6#32 } ∧
        im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 2 im) := by
    simpa [hcond] using hbr
  refine ⟨_, { cB with pc := if okB = 0#32 then 0x930#32 else 0x7a6#32 }, im2, ?_,
    ct (ct (ct (ct (ct (ct (ct (ct13 (ct13 (ct (ct hblk0 hj0) hblkP) hexQx) hexQy) hblkW)
      hjLt1) hexL1) hblkL2) hjLt2) hexL2) (ct hblkB hbr'),
    rfl, htrB, hnpB, hld2, h2B, hqx2, hqyRd⟩
  simp only [commProj_append, hcm0, hcmP, hcmQx, hcmQy, hcmW, hcmL1, hcmL2p, hcmL2, hcmB,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc, okB, okQx]

private theorem c2_stage_p0a_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hqxRd : readWords im0 (c2Slot 0) 8 = d.qx) (hqyRd : readWords im0 (c2Slot 1) 8 = d.qy)
    (hpc : c0.pc = 0x7a6#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        d.s.map (.fifoPop 2) ++ d.s.map (.fifoPush 1) ++
        d.r.map (.fifoPop 2) ++ d.z.map (.fifoPop 2) ++
        d.qx.map (.fifoPush 3) ++ d.qy.map (.fifoPush 3) ++
        d.r.map (.fifoPush 1) ++ d.z.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.u1.map (.fifoPop 1) ++ d.u2.map (.fifoPop 1) ++
        [.evSet 0x100#24, .fifoPop 2 d.okCurve, .fifoPush 1 d.okCurve] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = (if d.okCurve = 0#32 then 0x930#32 else 0x7da#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 3) 8 = d.u1 ∧ readWords im1 (c2Slot 4) 8 = d.u2 := by
  rcases hv with ⟨hqxL, hqyL, _, hsL, hrL, hzL, hu1L, hu2L, _⟩
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hsRd, hsp1⟩ :=
    c2_call_pop18 0x7a6 3 (-204) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c0 im0 d.s hsL hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c2_call_push17 0x7aa 3 (-224) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c1 im1 d.s hsL hsRd hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, im2, hcm3, hex3, hpc3, hnt3, hnp3, hld2, hag2, hrRd, hsp3⟩ :=
    c2_call_pop18 0x7ae 3 (-212) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c2 im1 d.r hrL hpc2 hnt2 hnp2 hld1 hsp2
  obtain ⟨tr4, c4, im3, hcm4, hex4, hpc4, hnt4, hnp4, hld3, hag3, hzRd, hsp4⟩ :=
    c2_call_pop18 0x7b2 4 (-216) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c3 im2 d.z hzL hpc3 hnt3 hnp3 hld2 hsp3
  have hqx3 : readWords im3 (c2Slot 0) 8 = d.qx :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hqxRd))
  have hqy3 : readWords im3 (c2Slot 1) 8 = d.qy :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hqyRd))
  have hr3 : readWords im3 (c2Slot 3) 8 = d.r :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans hrRd
  obtain ⟨tr5, c5, hcm5, hex5, hpc5, hnt5, hnp5, hsp5⟩ :=
    c2_call_push19 0x7b6 0 (-184) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c4 im3 d.qx hqxL hqx3 hpc4 hnt4 hnp4 hld3 hsp4
  obtain ⟨tr6, c6, hcm6, hex6, hpc6, hnt6, hnp6, hsp6⟩ :=
    c2_call_push19 0x7ba 1 (-188) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c5 im3 d.qy hqyL hqy3 hpc5 hnt5 hnp5 hld3 hsp5
  obtain ⟨tr7, c7, hcm7, hex7, hpc7, hnt7, hnp7, hsp7⟩ :=
    c2_call_push17 0x7be 3 (-244) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c6 im3 d.r hrL hr3 hpc6 hnt6 hnp6 hld3 hsp6
  obtain ⟨tr8, c8, hcm8, hex8, hpc8, hnt8, hnp8, hsp8⟩ :=
    c2_call_push17 0x7c2 4 (-248) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c7 im3 d.z hzL hzRd hpc7 hnt7 hnp7 hld3 hsp7
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
    c2_call_wait_c3 (pc := 0x7c6) (off := -286) (by decide) (by decide) (by decide) (by decide)
      c8 im3 hpc8 hnt8 hnp8 hld3 hsp8
  obtain ⟨tr9, c9, im4, hcm9, hex9, hpc9, hnt9, hnp9, hld4, hag4, hu1Rd, hsp9⟩ :=
    c2_call_pop17_x13 0x7c8 3 (-270) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) cW im3 d.u1 hu1L hpcW hntW hnpW hld3 hspW
  obtain ⟨tr10, c10, im5, hcm10, hex10, hpc10, hnt10, hnp10, hld5, hag5, hu2Rd, hsp10⟩ :=
    c2_call_pop17_x13 0x7cc 4 (-274) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c9 im4 d.u2 hu2L hpc9 hnt9 hnp9 hld4 hsp9
  have hu1_5 : readWords im5 (c2Slot 3) 8 = d.u1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hu1Rd
  obtain ⟨trAck, cAck, hcmAck, hexAck, hpcAck, hntAck, hnpAck, hspAck⟩ :=
    c2_call_ack_c3 (pc := 0x7d0) (off := -284) (by decide) (by decide) (by decide) (by decide)
      c10 im5 hpc10 hnt10 hnp10 hld5 hsp10
  obtain ⟨cC, trC, hcmC, hblkC, hpcC, htrC, hnpC, h13C, h2C⟩ :=
    run_blk (n := 2) (pc := 0x7d2) (ops := c2OkCurveOps)
      (P := fun c => getSReg c .x13 = d.okCurve ∧ getSReg c .x2 = c2Sp)
      (by decide) hpcAck hntAck hnpAck hld5 (pre_pop (pre_free (by decide) _ _ _))
      (ev_pop (v := d.okCurve) <| ev_push (v := d.okCurve) (by sreg) <| ev_done ⟨by sreg, by sreg⟩)
  have hbr := coreIoExec_branch_tgt 2 0x7d6 0 .x13 .x0 346 4 0x930#32 0x7da#32 (by decide)
    (by decide) (by decide) (by decide) cC im5 (hpcC.trans (by decide)) htrC hnpC hld5
  have hcond : branchCond 0 (getSReg cC .x13) (getSReg cC .x0) = decide (d.okCurve = 0#32) := by
    rw [h13C, gr_x0]
    rfl
  have hbr' : CoreIoExec 2 [(0x7d6#32, .pure)] (fun c im => c = cC ∧ im = im5)
      (fun c im => c = { cC with pc := if d.okCurve = 0#32 then 0x930#32 else 0x7da#32 } ∧
        im = im5 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 2 im) := by
    simpa [hcond] using hbr
  refine ⟨_, { cC with pc := if d.okCurve = 0#32 then 0x930#32 else 0x7da#32 }, im5, ?_,
    ct (ct (ct (ct13 ((ct (ct (ct (ct (ct (ct (ct (ct hex1 hex2) hex3) hex4) hex5) hex6) hex7)
      hex8) hexW).trans hex9) hex10) hexAck) hblkC) hbr',
    rfl, htrC, hnpC, hld5, h2C, hu1_5, hu2Rd⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcm8, hcmW,
    hcm9, hcm10, hcmAck, hcmC, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.cons_append, List.append_assoc]

private theorem c2_stage_p0bc_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hu1Rd : readWords im0 (c2Slot 3) 8 = d.u1) (hu2Rd : readWords im0 (c2Slot 4) 8 = d.u2)
    (hpc : c0.pc = 0x7da#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        d.y1Q.map (.fifoPop 2) ++
        d.zFinal.map (.fifoPop 2) ++ d.zFinal.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.dP.map (.fifoPop 1) ++ [.evSet 0x100#24] ++
        d.dP.map (.fifoPush 3) ++
        d.y7Q.map (.fifoPop 2) ++ d.y5Q.map (.fifoPop 2) ++ d.y3Q.map (.fifoPop 2) ++
        d.u1.map (.fifoPush 3) ++ d.u2.map (.fifoPush 3) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = d.tblYQ j := by
  rcases hv with ⟨_, _, _, _, _, _, hu1L, hu2L, _, hy1L, hzFL, hdPL, hy7L, hy5L, hy3L, _⟩
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hy1Rd, hsp1⟩ :=
    c2_call_pop18 0x7da 7 (-256) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c0 im0 d.y1Q hy1L hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hzFRd, hsp2⟩ :=
    c2_call_pop18 0x7de 5 (-260) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c1 im1 d.zFinal hzFL hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, hsp3⟩ :=
    c2_call_push17 0x7e2 5 (-280) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c2 im2 d.zFinal hzFL hzFRd hpc2 hnt2 hnp2 hld2 hsp2
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
    c2_call_wait_c3 (pc := 0x7e6) (off := -318) (by decide) (by decide) (by decide) (by decide)
      c3 im2 hpc3 hnt3 hnp3 hld2 hsp3
  obtain ⟨tr4, c4, im3, hcm4, hex4, hpc4, hnt4, hnp4, hld3, hag3, hdPRd, hsp4⟩ :=
    c2_call_pop17_x13 0x7e8 5 (-302) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) cW im2 d.dP hdPL hpcW hntW hnpW hld2 hspW
  obtain ⟨trAck, cAck, hcmAck, hexAck, hpcAck, hntAck, hnpAck, hspAck⟩ :=
    c2_call_ack_c3 (pc := 0x7ec) (off := -312) (by decide) (by decide) (by decide) (by decide)
      c4 im3 hpc4 hnt4 hnp4 hld3 hsp4
  obtain ⟨tr5, c5, hcm5, hex5, hpc5, hnt5, hnp5, hsp5⟩ :=
    c2_call_push19 0x7ee 5 (-240) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) cAck im3 d.dP hdPL hdPRd hpcAck hntAck hnpAck hld3 hspAck
  obtain ⟨tr6, c6, im4, hcm6, hex6, hpc6, hnt6, hnp6, hld4, hag4, hy7Rd, hsp6⟩ :=
    c2_call_pop18 0x7f2 10 (-280) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c5 im3 d.y7Q hy7L hpc5 hnt5 hnp5 hld3 hsp5
  obtain ⟨tr7, c7, im5, hcm7, hex7, hpc7, hnt7, hnp7, hld5, hag5, hy5Rd, hsp7⟩ :=
    c2_call_pop18 0x7f6 9 (-284) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c6 im4 d.y5Q hy5L hpc6 hnt6 hnp6 hld4 hsp6
  obtain ⟨tr8, c8, im6, hcm8, hex8, hpc8, hnt8, hnp8, hld6, hag6, hy3Rd, hsp8⟩ :=
    c2_call_pop18 0x7fa 8 (-288) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c7 im5 d.y3Q hy3L hpc7 hnt7 hnp7 hld5 hsp7
  have hkeep : ∀ {k}, k ≤ 10 → k ≠ 7 → k ≠ 5 → k ≠ 10 → k ≠ 9 → k ≠ 8 →
      readWords im6 (c2Slot k) 8 = readWords im0 (c2Slot k) 8 := fun hk h7 h5 h10 h9 h8 =>
    (c2Slot_agree_ne (by decide) hk h8 hag6).trans
      ((c2Slot_agree_ne (by decide) hk h9 hag5).trans
        ((c2Slot_agree_ne (by decide) hk h10 hag4).trans
          ((c2Slot_agree_ne (by decide) hk h5 hag3).trans
            ((c2Slot_agree_ne (by decide) hk h5 hag2).trans
              (c2Slot_agree_ne (by decide) hk h7 hag1)))))
  obtain ⟨tr9, c9, hcm9, hex9, hpc9, hnt9, hnp9, hsp9⟩ :=
    c2_call_push19 0x7fe 3 (-256) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c8 im6 d.u1 hu1L
      ((hkeep (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans
        hu1Rd)
      hpc8 hnt8 hnp8 hld6 hsp8
  obtain ⟨tr10, c10, hcm10, hex10, hpc10, hnt10, hnp10, hsp10⟩ :=
    c2_call_push19 0x802 4 (-260) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) c9 im6 d.u2 hu2L
      ((hkeep (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans
        hu2Rd)
      hpc9 hnt9 hnp9 hld6 hsp9
  obtain ⟨cN, trN, hcmN, hblkN, hpcN, htrN, hnpN, hspN⟩ :=
    run_blk (n := 3) (pc := 0x806) (ops := c2AlignNops) (P := fun c => getSReg c .x2 = c2Sp)
      (by decide) hpc10 hnt10 hnp10 hld6 (pre_free (by decide) _ _ _)
      (ev_nop <| ev_nop <| ev_nop <| ev_done (by sreg))
  have hQ6 : ∀ j : Fin 4, readWords im6 (c2Sp + w32 (224 + 32 * j.val)) 8 = d.tblYQ j := by
    rintro ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      change readWords im6 (c2Sp + w32 (32 * 7)) 8 = d.y1Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
            ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
              ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hy1Rd))))
    | 1, _ =>
      change readWords im6 (c2Sp + w32 (32 * 8)) 8 = d.y3Q
      rw [c2Sp_add_slot (by decide)]
      exact hy3Rd
    | 2, _ =>
      change readWords im6 (c2Sp + w32 (32 * 9)) 8 = d.y5Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans hy5Rd
    | 3, _ =>
      change readWords im6 (c2Sp + w32 (32 * 10)) 8 = d.y7Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hy7Rd)
  refine ⟨_, cN, im6, ?_,
    ct (ct (ct (ct (ct (ct (ct (ct ((ct (ct (ct hex1 hex2) hex3) hexW).trans hex4)
      hexAck) hex5) hex6) hex7) hex8) hex9) hex10) hblkN,
    hpcN.trans (by decide), htrN, hnpN, hld6, hspN, hQ6⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcmW, hcm4, hcmAck, hcm5, hcm6, hcm7, hcm8,
    hcm9, hcm10, hcmN, List.append_nil, List.append_assoc]

/-! ## 4. Top-Level Core 2 End-to-End Theorem (`c2_full_exec`) -/

/-- **Complete Core 2 End-to-End Theorem (`c2_full_exec`):**
Starting from any clean reset Core 2 state (`pc = 0#32`, `trapped = false`, `pendingWb = none`,
`MegaImemLoaded 2 im0`), executes `p256_verify_mega_c2.S` with exact communication projection
`c2MainComm d hv` to clean halt trap at `pc = megaHaltPc 2 = 0x0936#32`. -/
theorem c2_full_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) :
    ∃ tr cEnd imEnd,
      commProj tr = c2MainComm d hv ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cEnd ∧ im = imEnd ∧ c.trapped = true ∧ c.pc = megaHaltPc 2 ∧
          MegaImemLoaded 2 im) ∧
      cEnd.trapped = true ∧ cEnd.pc = megaHaltPc 2 := by
  obtain ⟨trH, cH, imH, hcmH, hexH, hpcH, hntH, hnpH, hldH, hspH, hqxH, hqyH⟩ :=
    c2_stage_hdr_exec c0 im0 d.qx d.qy d.okRs hv.1 hv.2.1 hpc hnt hnp hld
  let okB : W32 := ((if words32Nat d.qx < p256 then 1#32 else 0#32) &&&
    (if words32Nat d.qy < p256 then 1#32 else 0#32)) &&& d.okRs
  by_cases hB : okB = 0#32
  · obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ :=
      c2_done_exec cH imH (by simpa [okB, hB] using hpcH) hntH hnpH hldH
    refine ⟨_, cEnd, imH, ?_, ct hexH hexD, htrE, hpcE⟩
    unfold c2MainComm
    dsimp only
    rw [ite_eq_left hB, commProj_append, hcmH, hcmD]
  · obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hspA, hu1A, hu2A⟩ :=
      c2_stage_p0a_exec cH imH d hv hqxH hqyH (by simpa [okB, hB] using hpcH) hntH hnpH hldH hspH
    by_cases hC : d.okCurve = 0#32
    · obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ :=
        c2_done_exec cA imA (by simpa [hC] using hpcA) hntA hnpA hldA
      refine ⟨_, cEnd, imA, ?_, ct (ct hexH hexA) hexD, htrE, hpcE⟩
      unfold c2MainComm
      dsimp only
      rw [ite_eq_right hB, dite_eq_left hC, commProj_append, commProj_append, hcmH, hcmA, hcmD]
    · obtain ⟨trBC, cBC, imBC, hcmBC, hexBC, hpcBC, hntBC, hnpBC, hldBC, hspBC, hQBC⟩ :=
        c2_stage_p0bc_exec cA imA d hv hu1A hu2A (by simpa [hC] using hpcA) hntA hnpA hldA hspA
      have hRest := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hC
      have hQLen : ∀ j : Fin 4, (d.tblYQ j).length = 8 := by
        rintro ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact hv.2.2.2.2.2.2.2.2.2.1
        | 1, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        | 2, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        | 3, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨trL, cEnd, imEnd, hcmL, hexL, htrE, hpcE⟩ :=
        c2_p1_entry_exec d.tblYQ d.qx d.qy d.zFinal d.cmds hRest.2.1 hRest.2.2 hRest.1 hQLen
          cBC imBC hQBC hpcBC hntBC hnpBC hldBC hspBC
      refine ⟨_, cEnd, imEnd, ?_, ct (ct (ct hexH hexA) hexBC) hexL, htrE, hpcE⟩
      unfold c2MainComm
      dsimp only
      rw [ite_eq_right hB, dite_eq_right hC, commProj_append, commProj_append, commProj_append,
        hcmH, hcmA, hcmBC, hcmL]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
