/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMaster

/-!
# Core 0 Fused Multiplier Modes (`P256.Verify4Bio.Core0MulModes`)

Exact `CoreIoExec` proofs for the 3 fused Core 0 Pair-A Master multiplier entry points in
`p256_mega_mul_c0.inc` & `p256_verify_mega_c0.S`:
1. `c0_fe_mul_2c_nodisp_mul3_master_exec` (`0x204`): `3 * montMul(a, b) mod P` strictly in `[0, P)`
   (verifying the Bug 3 fix: exits via `.Lcsub_p_reg` after `t0 * (2^256 - P)` fold).
2. `c0_fe_mul_2c_nodisp_subfifo_master_exec` (`0x208`): `(montMul(a, b) - pop8(F0)) mod P`.
3. `c0_fe_mul_2c_disp_subfifo_master_exec` (`0x20c`) & `c0_mul_subfifo_exec` (`0x7ac`):
   dispatched `(montMul(a, b) - pop8(F0)) mod P`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   imemAgreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Certified Instruction Blocks, Jump Certificates & Compact Step Kit -/

private noncomputable def subfifoCsubOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x5c8, .bin .add .x8 .x8 .x5, 4), (0x5cc, .bin .sltu .x6 .x8 .x5, 4),
   (0x5d0, .bin .add .x9 .x9 .x6, 4), (0x5d4, .bin .sltu .x6 .x9 .x6, 4),
   (0x5d8, .bin .add .x3 .x3 .x6, 4), (0x5dc, .bin .sltu .x6 .x3 .x6, 4),
   (0x5e0, .bin .sub .x6 .x5 .x6, 4)]

private noncomputable def subfifoCsubOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x5e4, .bin .sltu .x13 .x4 .x6, 4), (0x5e8, .bin .sub .x4 .x4 .x6, 4),
   (0x5ec, .bin .sltu .x14 .x26 .x13, 4), (0x5f0, .bin .sub .x26 .x26 .x13, 4),
   (0x5f4, .bin .sltu .x13 .x27 .x14, 4), (0x5f8, .bin .sub .x27 .x27 .x14, 4),
   (0x5fc, .bin .add .x6 .x5 .x13, 4), (0x600, .bin .sltu .x13 .x11 .x6, 4),
   (0x604, .bin .sub .x11 .x11 .x6, 4), (0x608, .bin .sub .x5 .x5 .x13, 4),
   (0x60c, .bin .add .x12 .x12 .x5, 2)]

private noncomputable def subfifoPop0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x60e, .fifoPop .x14 0, 2), (0x610, .bin .sltu .x5 .x8 .x14, 4),
   (0x614, .bin .sub .x8 .x8 .x14, 4)]
private noncomputable def subfifoPop1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x618, .fifoPop .x14 0, 4), (0x61c, .bin .sltu .x15 .x9 .x5, 4),
   (0x620, .bin .sub .x9 .x9 .x5, 4), (0x624, .bin .sltu .x5 .x9 .x14, 4),
   (0x628, .bin .sub .x9 .x9 .x14, 4), (0x62c, .bin .add .x5 .x5 .x15, 2)]
private noncomputable def subfifoPopRegOps (pc : Nat) (reg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc, .fifoPop .x14 0, 2), (pc + 2, .bin .sltu .x15 reg .x5, 4),
   (pc + 6, .bin .sub reg reg .x5, 4), (pc + 10, .bin .sltu .x5 reg .x14, 4),
   (pc + 14, .bin .sub reg reg .x14, 4), (pc + 18, .bin .add .x5 .x5 .x15, 2)]
private noncomputable def subfifoAckOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6a6, .imm .addi .x13 .x0 0x40, 4), (0x6aa, .evSet .x13, 2)]
private noncomputable def mul3InitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6b0, .imm .addi .x7 .x14 0, 4), (0x6b4, .imm .addi .x15 .x0 3, 4),
   (0x6b8, .bin .mul .x13 .x8 .x15, 4), (0x6bc, .bin .mulhu .x5 .x8 .x15, 4),
   (0x6c0, .imm .addi .x8 .x13 0, 4)]
private noncomputable def mul3LimbOps (pc : Nat) (reg : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc, .bin .mul .x13 reg .x15, 4), (pc + 4, .bin .mulhu .x14 reg .x15, 4),
   (pc + 8, .bin .add .x13 .x13 .x5, 2), (pc + 10, .bin .add reg .x0 .x13, 2),
   (pc + 12, .bin .sltu .x5 .x13 .x5, 4), (pc + 16, .bin .add .x5 .x5 .x14, 4)]

private noncomputable def mul3FoldOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x750, .imm .slli .x13 .x7 1, 4), (0x754, .bin .add .x13 .x13 .x7, 4),
   (0x758, .bin .add .x5 .x5 .x13, 4), (0x75c, .bin .add .x8 .x8 .x5, 4),
   (0x760, .bin .sltu .x6 .x8 .x5, 4), (0x764, .bin .add .x9 .x9 .x6, 4),
   (0x768, .bin .sltu .x6 .x9 .x6, 4), (0x76c, .bin .add .x3 .x3 .x6, 4),
   (0x770, .bin .sltu .x6 .x3 .x6, 4), (0x774, .bin .sub .x6 .x5 .x6, 4)]

private noncomputable def mul3FoldOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x778, .bin .sltu .x13 .x4 .x6, 4), (0x77c, .bin .sub .x4 .x4 .x6, 4),
   (0x780, .bin .sltu .x14 .x26 .x13, 4), (0x784, .bin .sub .x26 .x26 .x13, 4),
   (0x788, .bin .sltu .x13 .x27 .x14, 4), (0x78c, .bin .sub .x27 .x27 .x14, 4),
   (0x790, .bin .add .x6 .x5 .x13, 4), (0x794, .bin .sltu .x13 .x11 .x6, 4),
   (0x798, .bin .sub .x11 .x11 .x6, 4), (0x79c, .bin .sub .x6 .x5 .x13, 4),
   (0x7a0, .bin .add .x12 .x12 .x6, 4), (0x7a4, .bin .sltu .x14 .x12 .x6, 4)]

private theorem cert_c0NodispMul3 :
    decodeMegaBlock 0 0x204 1 = some [(0x204, .imm .addi .x5 .x0 1, 2)] := by decide
private theorem cert_c0NodispMul3Jmp : checkJalAt 0 0x206 .x0 62 2 = true := by decide
private theorem cert_c0NodispSubfifo :
    decodeMegaBlock 0 0x208 1 = some [(0x208, .imm .addi .x5 .x0 2, 2)] := by decide
private theorem cert_c0NodispSubfifoJmp : checkJalAt 0 0x20a .x0 58 2 = true := by decide
private theorem cert_c0DispSubA :
    decodeMegaBlock 0 0x20c 8 = some (mDispOpsA 0x20c 0) := by decide
private theorem cert_c0DispSubB :
    decodeMegaBlock 0 0x228 8 = some (mDispOpsB 0x20c 0 6) := by decide
private theorem cert_c0DispSubNop :
    decodeMegaBlock 0 0x242 1 = some [(0x242, .nop, 2)] := by decide
private theorem cert_c0MulSubfifoJmp : checkJalAt 0 0x7ac .x0 (-1440) 2 = true := by decide
private theorem cert_subfifoFlagA :
    decodeMegaBlock 0 0x588 8 = some (csubPFlagOpsA 0x588) := by decide
private theorem cert_subfifoFlagB :
    decodeMegaBlock 0 0x5a8 9 = some (csubPFlagOpsB 0x588) := by decide
private theorem cert_subfifoCsubA : decodeMegaBlock 0 0x5c8 7 = some subfifoCsubOpsA := by decide
private theorem cert_subfifoCsubB : decodeMegaBlock 0 0x5e4 11 = some subfifoCsubOpsB := by decide
private theorem cert_subfifoPop0 : decodeMegaBlock 0 0x60e 3 = some subfifoPop0Ops := by decide
private theorem cert_subfifoPop1 : decodeMegaBlock 0 0x618 6 = some subfifoPop1Ops := by decide
private theorem cert_subfifoPopReg (i : Fin 6) :
    let (pc, reg) := match i.1 with
      | 0 => (0x62e, Reg.x3) | 1 => (0x642, Reg.x4) | 2 => (0x656, Reg.x26)
      | 3 => (0x66a, Reg.x27) | 4 => (0x67e, Reg.x11) | _ => (0x692, Reg.x12)
    decodeMegaBlock 0 pc 6 = some (subfifoPopRegOps pc reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => dsimp only; decide
private theorem cert_subfifoAck : decodeMegaBlock 0 0x6a6 2 = some subfifoAckOps := by decide
private theorem cert_subfifoJmp : checkJalAt 0 0x6ac .x0 (-1512) 2 = true := by decide
private theorem cert_mul3Init : decodeMegaBlock 0 0x6b0 5 = some mul3InitOps := by decide
private theorem cert_mul3Limb (i : Fin 7) :
    let (pc, reg) := match i.1 with
      | 0 => (0x6c4, Reg.x9) | 1 => (0x6d8, Reg.x3) | 2 => (0x6ec, Reg.x4)
      | 3 => (0x700, Reg.x26) | 4 => (0x714, Reg.x27) | 5 => (0x728, Reg.x11)
      | _ => (0x73c, Reg.x12)
    decodeMegaBlock 0 pc 6 = some (mul3LimbOps pc reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => dsimp only; decide
private theorem cert_mul3FoldA : decodeMegaBlock 0 0x750 10 = some mul3FoldOpsA := by decide
private theorem cert_mul3FoldB : decodeMegaBlock 0 0x778 12 = some mul3FoldOpsB := by decide
private theorem cert_mul3Jmp : checkJalAt 0 0x7a8 .x0 (-1660) 2 = true := by decide
@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }

private def regNotIn (r : Reg) (rs : List Reg) : Bool := rs.all (· != r)

private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v, h]
private theorem gr_ne_mem {c : CSt} {r r2 : Reg} {rs : List Reg} {v v' : W32} {sz : Nat}
    (hni : regNotIn r rs = true) (hm : rs.any (· == r2) = true)
    (h : getSReg c r = v') : getSReg (stepC c r2 v sz) r = v' := by
  apply gr_ne_last _ h
  intro heq
  subst heq
  induction rs with
  | nil => cases hm
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_true] at hm
    simp only [regNotIn, List.all_cons, Bool.and_eq_true] at hni
    rcases hm with ha | ht
    · rw [bne, ha] at hni
      cases hni.1
    · exact ih hni.2 ht
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem)
    (pops popsF : L32) (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, im, popsF, trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {pops : L32} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im pops pops [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_and {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 &&& v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .and rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_mul {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 * v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .mul rd rs1 rs2, sz) :: rest) c im pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_mulhu {pc sz rd rs1 rs2 rest c im pops popsF cm P v1 v2}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hrest : EvBlk rest (stepC c rd (mulhu32 v1 v2) sz) im pops popsF cm P) :
    EvBlk ((pc, .bin .mulhu rd rs1 rs2, sz) :: rest) c im pops popsF cm P :=
  ev_bin h1 h2 (rvMulhu_eq_mulhu32 v1 v2) hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im pops popsF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im pops popsF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops popsF cm P := ev_imm h1 hv hrest
private theorem ev_andi {pc sz rd rs1 imm rest c im pops popsF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 &&& imm.toBitVec.setWidth 32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im pops popsF cm P := ev_imm h1 hv hrest
private theorem ev_slli {pc sz rd rs1 imm rest c im pops popsF cm P v1} {n : Nat}
    (h1 : getSReg c rs1 = v1) (hn : imm.toBitVec.toNat = n)
    (hrest : EvBlk rest (stepC c rd (v1 <<< n) sz) im pops popsF cm P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im pops popsF cm P :=
  ev_imm h1 (by change v1 <<< imm.toBitVec.toNat = _; rw [hn]) hrest
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im pops popsF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_pop {pc sz rd fid rest c im pops popsF cm P v}
    (hrest : EvBlk rest (stepC c rd v sz) im pops popsF cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) popsF (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .fifoPop fid v) :: trF, ?_, by rw [← hcm]; rfl, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .fifoPop fid v) :: r.2.2.2)) = _
  dsimp only [List.headD_cons]
  rw [hr]
private theorem ev_evset {pc sz rs rest c im pops popsF cm P v} {m : BitVec 24}
    (h1 : getSReg c rs = v) (hm : v.setWidth 24 = m)
    (hrest : EvBlk rest (stepPc c sz) im pops popsF cm P) :
    EvBlk ((pc, .evSet rs, sz) :: rest) c im pops popsF (.evSet m :: cm) P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hm
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .evSet ((getSReg c rs).setWidth 24)) :: trF, ?_, by rw [← hcm]; rfl, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .evSet ((getSReg c rs).setWidth 24)) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_nop {pc sz rest c im pops popsF cm P}
    (hrest : EvBlk rest (stepPc c sz) im pops popsF cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 0 pc n = some ops) {c0 : CSt} {im0 : Imem} {pops popsF : L32}
    {cm : List BioIoOp} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hpre : MegaBlockPre 0 ops c0 im0 pops)
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 pops popsF cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 0 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c0 im0 pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 pops
  have htrF := (evalMegaBlock_trapped ops c0 im0 pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 : IoTr} {P : CSt → Imem → Prop} {c1 c2 : CSt} {im1 im2 : Imem}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 0 im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = c1 ∧ im = im1)
      (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im)) :
    CoreIoExec 0 (tr1 ++ tr2) P (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 0 im) :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | (apply gr_ne_last; focus (first | assumption | (apply Ne.symm; assumption)))
    | exact gr_same _ rfl _ _
    | (apply gr_same; focus assumption)
    | assumption
    | rfl)

local macro "sframe" h:ident : tactic =>
  `(tactic| (repeat first
    | apply (gr_pc _ _ _).trans
    | apply gr_ne_mem $h rfl
    | (apply gr_ne_last; focus assumption)) <;> rfl)

/-! ## 2. Arithmetic Helpers for `subfifo` & `mul3` -/

private theorem subfifo_limb_exact (ai bi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32) :
    let b1 : W32 := if ai.ult bin then 1#32 else 0#32
    let d1 := ai - bin
    let b2 : W32 := if d1.ult bi then 1#32 else 0#32
    let d2 := d1 - bi
    let bout := b2 + b1
    (bout = 0#32 ∨ bout = 1#32) ∧
    d2.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_sub_borrow ai bin
  have h2 := bv32_sub_borrow (ai - bin) bi
  rcases hbin with rfl | rfl
  · have hlt0 : ai.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
    simp only [hlt0, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.add_zero,
      show (0#32 : W32).toNat = 0 from rfl, Nat.add_zero] at h2 ⊢
    cases hb : ai.ult bi <;> simp [hb] at h2 ⊢ <;> lia
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 ⊢
    cases hb1 : ai.ult 1#32 <;> cases hb2 : (ai - 1#32).ult bi <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · exact ⟨Or.inl rfl, by rw [show (0#32 + 0#32 : W32).toNat = 0 from rfl]; lia⟩
    · exact ⟨Or.inr rfl, by rw [show (1#32 + 0#32 : W32).toNat = 1 from rfl]; lia⟩
    · exact ⟨Or.inr rfl, by rw [show (0#32 + 1#32 : W32).toNat = 1 from rfl]; lia⟩
    · have := ai.isLt
      have := bi.isLt
      lia

private theorem mul3_limb_exact (u cIn : W32) (hcIn : cIn.toNat ≤ 2) :
    let lo := u * 3#32
    let hi := mulhu32 u 3#32
    let s := lo + cIn
    let c1 : W32 := if s.ult cIn then 1#32 else 0#32
    let cOut := c1 + hi
    cOut.toNat ≤ 2 ∧ s.toNat + cOut.toNat * 2 ^ 32 = u.toNat * 3 + cIn.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu32 u 3#32
  rw [show (3#32 : W32).toNat = 3 from rfl] at hm
  have ha := bv32_add_carry (u * 3#32) cIn
  have := u.isLt
  have := (u * 3#32).isLt
  have := (u * 3#32 + cIn).isLt
  have hhiLe : (mulhu32 u 3#32).toNat ≤ 2 := by lia
  cases hb : (u * 3#32 + cIn).ult cIn
  · rw [hb] at ha
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, Nat.zero_mul, Nat.add_zero] at ha ⊢
    exact ⟨hhiLe, by lia⟩
  · rw [hb] at ha
    simp only [↓reduceIte, Nat.one_mul] at ha ⊢
    have hhiLt2 : (mulhu32 u 3#32).toNat ≤ 1 ∨
        (mulhu32 u 3#32).toNat = 2 ∧ (u * 3#32).toNat + cIn.toNat < 2 ^ 32 := by lia
    rcases hhiLt2 with hle1 | ⟨_, _⟩
    · have hadd : (1#32 + mulhu32 u 3#32).toNat = 1 + (mulhu32 u 3#32).toNat := by
        rw [BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hle1 1) (by decide))]
      lia
    · lia

private theorem tele_lin8 {B : Nat}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (e0 : a0 + c0 * B = b0) (e1 : a1 + c1 * B = b1 + c0) (e2 : a2 + c2 * B = b2 + c1)
    (e3 : a3 + c3 * B = b3 + c2) (e4 : a4 + c4 * B = b4 + c3) (e5 : a5 + c5 * B = b5 + c4)
    (e6 : a6 + c6 * B = b6 + c5) (e7 : a7 + c7 * B = b7 + c6) :
    a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))))))) =
      b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7)))))) := by
  have step : ∀ x y k c r : Nat, x + k * B = y + c →
      x + B * (r + k) = y + c + B * r := fun x y k c r h => by
    rw [Nat.mul_add, Nat.add_comm (B * r), ← Nat.add_assoc, Nat.mul_comm B k, h]
  have s7 : a7 + B * c7 = b7 + c6 := by
    rw [Nat.mul_comm]
    exact e7
  have s6 : a6 + B * (a7 + B * c7) = b6 + c5 + B * b7 := by
    rw [s7]
    exact step _ _ _ _ _ e6
  have s5 : a5 + B * (a6 + B * (a7 + B * c7)) = b5 + c4 + B * (b6 + B * b7) := by
    rw [s6, Nat.add_right_comm]
    exact step _ _ _ _ _ e5
  have s4 : a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))) =
      b4 + c3 + B * (b5 + B * (b6 + B * b7)) := by
    rw [s5, Nat.add_right_comm]
    exact step _ _ _ _ _ e4
  have s3 : a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7)))) =
      b3 + c2 + B * (b4 + B * (b5 + B * (b6 + B * b7))) := by
    rw [s4, Nat.add_right_comm]
    exact step _ _ _ _ _ e3
  have s2 : a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7))))) =
      b2 + c1 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7)))) := by
    rw [s3, Nat.add_right_comm]
    exact step _ _ _ _ _ e2
  have s1 : a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * c7)))))) =
      b1 + c0 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7))))) := by
    rw [s2, Nat.add_right_comm]
    exact step _ _ _ _ _ e1
  rw [s1, Nat.add_right_comm, Nat.mul_add, Nat.add_comm (B * _), ← Nat.add_assoc,
    Nat.mul_comm B c0, e0]

private theorem nested8_add_top (x0 x1 x2 x3 x4 x5 x6 x7 c : Nat) :
    x0 + 2 ^ 32 * (x1 + 2 ^ 32 * (x2 + 2 ^ 32 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 *
      (x5 + 2 ^ 32 * (x6 + 2 ^ 32 * (x7 + 2 ^ 32 * c))))))) =
    x0 + 2 ^ 32 * (x1 + 2 ^ 32 * (x2 + 2 ^ 32 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 *
      (x5 + 2 ^ 32 * (x6 + 2 ^ 32 * x7)))))) + c * 2 ^ 256 := by
  have hpow : (2 ^ 32 : Nat) * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 *
      (2 ^ 32 * 2 ^ 32)))))) = 2 ^ 256 := by decide
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.mul_comm _ c]
  rw [← hpow]
  simp only [Nat.mul_assoc]

private theorem words32Nat_mul3_8 (u0 u1 u2 u3 u4 u5 u6 u7 m0 m1 m2 m3 m4 m5 m6 m7
    c0 c1 c2 c3 c4 c5 c6 c7 : W32)
    (e0 : m0.toNat + c0.toNat * 2 ^ 32 = u0.toNat * 3)
    (e1 : m1.toNat + c1.toNat * 2 ^ 32 = u1.toNat * 3 + c0.toNat)
    (e2 : m2.toNat + c2.toNat * 2 ^ 32 = u2.toNat * 3 + c1.toNat)
    (e3 : m3.toNat + c3.toNat * 2 ^ 32 = u3.toNat * 3 + c2.toNat)
    (e4 : m4.toNat + c4.toNat * 2 ^ 32 = u4.toNat * 3 + c3.toNat)
    (e5 : m5.toNat + c5.toNat * 2 ^ 32 = u5.toNat * 3 + c4.toNat)
    (e6 : m6.toNat + c6.toNat * 2 ^ 32 = u6.toNat * 3 + c5.toNat)
    (e7 : m7.toNat + c7.toNat * 2 ^ 32 = u7.toNat * 3 + c6.toNat) :
    words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + c7.toNat * 2 ^ 256 =
      3 * words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] := by
  have ht := tele_lin8 e0 e1 e2 e3 e4 e5 e6 e7
  simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
  rw [← nested8_add_top, ht]
  simp only [Nat.mul_add, Nat.mul_comm _ 3, Nat.mul_left_comm 3]

private theorem words32Nat_sub_8 (a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
    d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7 : W32)
    (e0 : d0.toNat + v0.toNat = a0.toNat + b0.toNat * 2 ^ 32)
    (e1 : d1.toNat + v1.toNat + b0.toNat = a1.toNat + b1.toNat * 2 ^ 32)
    (e2 : d2.toNat + v2.toNat + b1.toNat = a2.toNat + b2.toNat * 2 ^ 32)
    (e3 : d3.toNat + v3.toNat + b2.toNat = a3.toNat + b3.toNat * 2 ^ 32)
    (e4 : d4.toNat + v4.toNat + b3.toNat = a4.toNat + b4.toNat * 2 ^ 32)
    (e5 : d5.toNat + v5.toNat + b4.toNat = a5.toNat + b5.toNat * 2 ^ 32)
    (e6 : d6.toNat + v6.toNat + b5.toNat = a6.toNat + b6.toNat * 2 ^ 32)
    (e7 : d7.toNat + v7.toNat + b6.toNat = a7.toNat + b7.toNat * 2 ^ 32) :
    words32Nat [d0, d1, d2, d3, d4, d5, d6, d7] +
        words32Nat [v0, v1, v2, v3, v4, v5, v6, v7] =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + b7.toNat * 2 ^ 256 := by
  have ht := tele_lin8 (B := 2 ^ 32) e0.symm e1.symm e2.symm e3.symm e4.symm e5.symm e6.symm e7.symm
  have hdist : ∀ (B x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : Nat),
      (x0 + y0) + B * ((x1 + y1) + B * ((x2 + y2) + B * ((x3 + y3) + B * ((x4 + y4) + B *
        ((x5 + y5) + B * ((x6 + y6) + B * (x7 + y7))))))) =
      (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7))))))) +
      (y0 + B * (y1 + B * (y2 + B * (y3 + B * (y4 + B * (y5 + B * (y6 + B * y7))))))) := by
    intro B x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
    have hstep : ∀ u v p q : Nat, (u + v) + B * (p + q) = (u + B * p) + (v + B * q) := by
      intro u v p q
      rw [Nat.mul_add]
      lia
    simp only [hstep]
  simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
  rw [← hdist (2 ^ 32) d0.toNat d1.toNat d2.toNat d3.toNat d4.toNat d5.toNat d6.toNat d7.toNat
    v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat, ← ht,
    nested8_add_top]

private theorem tele_mul3_fold (B m0 m1 m2 m3 m4 m5 m6 m7 r0 r1 r2 r3 r4 r5 r6 r7
    t0 k0 k1 k2 b3 k3 k4 k5 b6 k6 a7 c7 : Nat)
    (h0 : r0 + k0 * B = m0 + t0) (h1 : r1 + k1 * B = m1 + k0) (h2 : r2 + k2 * B = m2 + k1)
    (hb3 : b3 + k2 = t0) (h3 : r3 + b3 = m3 + k3 * B) (h4 : r4 + k3 = m4 + k4 * B)
    (h5 : r5 + k4 = m5 + k5 * B) (hb6 : b6 = t0 + k5) (h6 : r6 + b6 = m6 + k6 * B)
    (ha7 : a7 + k6 = t0) (h7 : r7 + c7 * B = m7 + a7) :
    r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B * c7))))))) +
        t0 * (B ^ 8 + B ^ 6 + B ^ 3) =
      m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * (m7 + B * t0))))))) +
        t0 * (B ^ 7 + 1) := by
  have h7' : (r7 : Int) + B * c7 = m7 + a7 := by exact_mod_cast (by lia : r7 + B * c7 = m7 + a7)
  have h6' : (r6 : Int) + b6 = m6 + B * k6 := by exact_mod_cast (by lia : r6 + b6 = m6 + B * k6)
  have h5' : (r5 : Int) + k4 = m5 + B * k5 := by exact_mod_cast (by lia : r5 + k4 = m5 + B * k5)
  have h4' : (r4 : Int) + k3 = m4 + B * k4 := by exact_mod_cast (by lia : r4 + k3 = m4 + B * k4)
  have h3' : (r3 : Int) + b3 = m3 + B * k3 := by exact_mod_cast (by lia : r3 + b3 = m3 + B * k3)
  have h2' : (r2 : Int) + B * k2 = m2 + k1 := by exact_mod_cast (by lia : r2 + B * k2 = m2 + k1)
  have h1' : (r1 : Int) + B * k1 = m1 + k0 := by exact_mod_cast (by lia : r1 + B * k1 = m1 + k0)
  have h0' : (r0 : Int) + B * k0 = m0 + t0 := by exact_mod_cast (by lia : r0 + B * k0 = m0 + t0)
  have hb3' : (b3 : Int) + k2 = t0 := by exact_mod_cast hb3
  have hb6' : (b6 : Int) = t0 + k5 := by exact_mod_cast hb6
  have ha7' : (a7 : Int) + k6 = t0 := by exact_mod_cast ha7
  have hz : (r0 : Int) + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B *
    c7))))))) + t0 * (B ^ 8 + B ^ 6 + B ^ 3) =
      m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * (m7 + B * t0))))))) +
      t0 * (B ^ 7 + 1) := by
    have e7 : (r7 : Int) + B * c7 = m7 + t0 - k6 := by lia
    have e6 : (r6 : Int) = m6 + B * k6 - t0 - k5 := by lia
    have e5 : (r5 : Int) = m5 + B * k5 - k4 := by lia
    have e4 : (r4 : Int) = m4 + B * k4 - k3 := by lia
    have e3 : (r3 : Int) = m3 + B * k3 - t0 + k2 := by lia
    have e2 : (r2 : Int) = m2 + k1 - B * k2 := by lia
    have e1 : (r1 : Int) = m1 + k0 - B * k1 := by lia
    have e0 : (r0 : Int) = m0 + t0 - B * k0 := by lia
    rw [e7, e6, e5, e4, e3, e2, e1, e0]
    clear h0 h1 h2 hb3 h3 h4 h5 hb6 h6 ha7 h7 h0' h1' h2' h3' h4' h5' h6' h7' hb3' hb6' ha7'
      e0 e1 e2 e3 e4 e5 e6 e7
    grobner
  exact_mod_cast hz

private theorem ult_zero_false (x : W32) : x.ult 0#32 = false := by
  unfold BitVec.ult
  simp [BitVec.toNat_ofNat]

private theorem mul3_fold_spec (m0 m1 m2 m3 m4 m5 m6 m7 t0 : W32)
    (ht0 : t0.toNat ≤ 5) :
    let r0 := m0 + t0
    let k0 : W32 := if r0.ult t0 then 1#32 else 0#32
    let r1 := m1 + k0
    let k1 : W32 := if r1.ult k0 then 1#32 else 0#32
    let r2 := m2 + k1
    let k2 : W32 := if r2.ult k1 then 1#32 else 0#32
    let b3 := t0 - k2
    let k3 : W32 := if m3.ult b3 then 1#32 else 0#32
    let r3 := m3 - b3
    let k4 : W32 := if m4.ult k3 then 1#32 else 0#32
    let r4 := m4 - k3
    let k5 : W32 := if m5.ult k4 then 1#32 else 0#32
    let r5 := m5 - k4
    let b6 := t0 + k5
    let k6 : W32 := if m6.ult b6 then 1#32 else 0#32
    let r6 := m6 - b6
    let a7 := t0 - k6
    let r7 := m7 + a7
    let c7 : W32 := if r7.ult a7 then 1#32 else 0#32
    (c7 = 0#32 ∨ c7 = 1#32) ∧
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] + c7.toNat * 2 ^ 256 < 2 * p256 ∧
    words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] + c7.toNat * 2 ^ 256 + t0.toNat * p256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * 2 ^ 256 := by
  dsimp only
  let k0 : W32 := if (m0 + t0).ult t0 then 1#32 else 0#32
  let k1 : W32 := if (m1 + k0).ult k0 then 1#32 else 0#32
  let k2 : W32 := if (m2 + k1).ult k1 then 1#32 else 0#32
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; split <;> decide
  have hk2LeT0 : k2.toNat ≤ t0.toNat := by
    by_cases h0z : t0.toNat = 0
    · have ht00 : t0 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0z)
      have hk00 : k0 = 0#32 := by simp [k0, ht00, ult_zero_false]
      have hk10 : k1 = 0#32 := by simp [k1, hk00, ult_zero_false]
      have hk20 : k2 = 0#32 := by simp [k2, hk10, ult_zero_false]
      rw [hk20]
      exact Nat.zero_le _
    · lia
  have hb3 : (t0 - k2).toNat + k2.toNat = t0.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    lia
  let k3 : W32 := if m3.ult (t0 - k2) then 1#32 else 0#32
  let k4 : W32 := if m4.ult k3 then 1#32 else 0#32
  let k5 : W32 := if m5.ult k4 then 1#32 else 0#32
  have hk5le : k5.toNat ≤ 1 := by dsimp only [k5]; split <;> decide
  have hb6 : (t0 + k5).toNat = t0.toNat + k5.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by lia)]
  let k6 : W32 := if m6.ult (t0 + k5) then 1#32 else 0#32
  have hk6le : k6.toNat ≤ 1 := by dsimp only [k6]; split <;> decide
  have hk6LeT0 : k6.toNat ≤ t0.toNat := by
    by_cases h0z : t0.toNat = 0
    · have ht00 : t0 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0z)
      have hb3z : (t0 - k2).toNat = 0 := by lia
      have hb30 : t0 - k2 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hb3z)
      have hk30 : k3 = 0#32 := by simp [k3, hb30, ult_zero_false]
      have hk40 : k4 = 0#32 := by simp [k4, hk30, ult_zero_false]
      have hk50 : k5 = 0#32 := by simp [k5, hk40, ult_zero_false]
      have hk60 : k6 = 0#32 := by simp [k6, ht00, hk50, ult_zero_false]
      rw [hk60]
      exact Nat.zero_le _
    · lia
  have ha7 : (t0 - k6).toNat + k6.toNat = t0.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    lia
  let c7 : W32 := if (m7 + (t0 - k6)).ult (t0 - k6) then 1#32 else 0#32
  have hc701 : c7 = 0#32 ∨ c7 = 1#32 := by dsimp only [c7]; split <;> simp
  have hpEq : p256 + ((2 ^ 32) ^ 7 + 1) = (2 ^ 32) ^ 8 + (2 ^ 32) ^ 6 + (2 ^ 32) ^ 3 := by decide
  have hite : ∀ b : Bool, (if b then (1#32 : W32) else 0#32).toNat = if b then 1 else 0 := by
    intro b; cases b <;> rfl
  have htele := tele_mul3_fold (2 ^ 32)
    m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat m7.toNat
    (m0 + t0).toNat (m1 + k0).toNat (m2 + k1).toNat (m3 - (t0 - k2)).toNat
    (m4 - k3).toNat (m5 - k4).toNat (m6 - (t0 + k5)).toNat (m7 + (t0 - k6)).toNat
    t0.toNat k0.toNat k1.toNat k2.toNat (t0 - k2).toNat k3.toNat k4.toNat k5.toNat
    (t0 + k5).toNat k6.toNat (t0 - k6).toNat c7.toNat
    (by dsimp only [k0]; rw [hite]; exact bv32_add_carry m0 t0)
    (by dsimp only [k1]; rw [hite]; exact bv32_add_carry m1 k0)
    (by dsimp only [k2]; rw [hite]; exact bv32_add_carry m2 k1) hb3
    (by dsimp only [k3]; rw [hite (m3.ult (t0 - k2))]; exact bv32_sub_borrow m3 (t0 - k2))
    (by dsimp only [k4]; rw [hite (m4.ult k3)]; exact bv32_sub_borrow m4 k3)
    (by dsimp only [k5]; rw [hite (m5.ult k4)]; exact bv32_sub_borrow m5 k4) hb6
    (by dsimp only [k6]; rw [hite (m6.ult (t0 + k5))]; exact bv32_sub_borrow m6 (t0 + k5)) ha7
    (by dsimp only [c7]; rw [hite ((m7 + (t0 - k6)).ult (t0 - k6))]
        exact bv32_add_carry m7 (t0 - k6))
  have hsumEq : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - (t0 - k2), m4 - k3, m5 - k4,
      m6 - (t0 + k5), m7 + (t0 - k6)] + c7.toNat * 2 ^ 256 + t0.toNat * p256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * 2 ^ 256 := by
    have hmulP : t0.toNat * p256 + t0.toNat * ((2 ^ 32) ^ 7 + 1) =
        t0.toNat * ((2 ^ 32) ^ 8 + (2 ^ 32) ^ 6 + (2 ^ 32) ^ 3) := by rw [← Nat.mul_add, hpEq]
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    rw [nested8_add_top, nested8_add_top, ← hmulP, ← Nat.add_assoc] at htele
    exact Nat.add_right_cancel htele
  have hmLt : words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] < 2 ^ 256 := words32Nat_lt_pow256 rfl
  have hcap : 2 ^ 256 + 5 * (2 ^ 256 - p256) ≤ 2 * p256 := by decide
  have hpLt := p256_lt_pow256
  refine ⟨hc701, ?_, hsumEq⟩
  have hsubDist : t0.toNat * 2 ^ 256 = t0.toNat * p256 + t0.toNat * (2 ^ 256 - p256) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hpLt)]
  have hEqDiff : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - (t0 - k2), m4 - k3, m5 - k4,
      m6 - (t0 + k5), m7 + (t0 - k6)] + c7.toNat * 2 ^ 256 =
      words32Nat [m0, m1, m2, m3, m4, m5, m6, m7] + t0.toNat * (2 ^ 256 - p256) := by
    apply Nat.add_right_cancel (m := t0.toNat * p256)
    rw [hsumEq, hsubDist, Nat.add_comm (t0.toNat * p256), Nat.add_assoc]
  rw [hEqDiff]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hmLt (Nat.mul_le_mul_right _ ht0)) hcap

/-! ## 3. Mode 1 Tail (`.Lc0x_mul3`, `0x6b0..0x7a8` → `.Lcsub_p_reg`) -/

private theorem mul3Limb_exec (pc : Nat) (reg : Reg)
    (hcert : decodeMegaBlock 0 pc 6 = some (mul3LimbOps pc reg))
    (hrW : isWritableSReg reg = true)
    (hr5 : reg ≠ .x5) (hr13 : reg ≠ .x13) (hr14 : reg ≠ .x14) (hr15 : reg ≠ .x15)
    (c0 : CSt) (im0 : Imem) (u cIn : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hr : getSReg c0 reg = u) (h5 : getSReg c0 .x5 = cIn) (h15 : getSReg c0 .x15 = 3#32)
    (hcIn : cIn.toNat ≤ 2) :
    ∃ tr c1 s cOut,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 reg = s ∧ getSReg c1 .x5 = cOut ∧ getSReg c1 .x15 = 3#32 ∧
      cOut.toNat ≤ 2 ∧ s.toNat + cOut.toNat * 2 ^ 32 = u.toNat * 3 + cIn.toNat ∧
      ∀ r, regNotIn r [.x5, .x13, .x14] = true → r ≠ reg → getSReg c1 r = getSReg c0 r := by
  have hpc20 : w32 pc + w32 (blockBytes (mul3LimbOps pc reg)) = w32 (pc + 20) := by
    apply BitVec.eq_of_toNat_eq
    simp only [blockBytes, mul3LimbOps, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  obtain ⟨c1, tr, hcm, hblk, hpc1, htr1, hnp1, hreg, h5', h15', hfr⟩ :=
    run_blk (P := fun s => getSReg s reg = u * 3#32 + cIn ∧
        getSReg s .x5 = (if (u * 3#32 + cIn).ult cIn then 1#32 else 0#32) + mulhu32 u 3#32 ∧
        getSReg s .x15 = 3#32 ∧
        ∀ r, regNotIn r [.x5, .x13, .x14] = true → r ≠ reg → getSReg s r = getSReg c0 r)
      (pops := []) (popsF := []) (cm := []) (pc' := w32 (pc + 20))
      hcert hpc hnt hnp hld ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      hpc20 (by
        dsimp only [mul3LimbOps]
        apply ev_mul hr h15
        apply ev_mulhu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr' hnr => by sframe hr'⟩)
  have hex := mul3_limb_exact u cIn hcIn
  exact ⟨tr, c1, _, _, hcm, hblk, hpc1, htr1, hnp1, hreg, h5', h15', hex.1, hex.2, hfr⟩

private theorem c0_mul3_body_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x6b0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨m0, hm0d⟩ : ∃ v : W32, u0 * 3#32 = v := ⟨_, rfl⟩
  obtain ⟨c0v, hc0d⟩ : ∃ v : W32, mulhu32 u0 3#32 = v := ⟨_, rfl⟩
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, htrI, hnpI, h7I, h15I, h8I, h5I, hfrI⟩ :=
    run_blk (P := fun s => getSReg s .x7 = carry ∧ getSReg s .x15 = 3#32 ∧ getSReg s .x8 = m0 ∧
        getSReg s .x5 = c0v ∧
        ∀ r, regNotIn r [.x5, .x7, .x8, .x13, .x15] = true → getSReg s r = getSReg c0 r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x6c4#32) cert_mul3Init hpc hnt hnp hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [mul3InitOps]
        apply ev_addi h14 (by rw [i64w 0 0#32, BitVec.add_zero])
        apply ev_addi (v := 3#32) (gr_x0 _) (by decide)
        apply ev_mul (by sreg) (by sreg) hm0d
        apply ev_mulhu (by sreg) (by sreg)
        apply ev_addi (by sreg) (by rw [i64w 0 0#32, BitVec.add_zero])
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, (gr_ne' _ rfl _ _).trans ((gr_same _ rfl _ _).trans hc0d),
          fun r hr => by sframe hr⟩)
  have hm0eq : m0.toNat + c0v.toNat * 2 ^ 32 = u0.toNat * 3 := by
    rw [← hm0d, ← hc0d]
    simpa [show (3#32 : W32).toNat = 3 from rfl] using bv32_mul_mulhu32 u0 3#32
  have hc0le : c0v.toNat ≤ 2 := by
    have := u0.isLt
    lia
  obtain ⟨tr1, c1, m1, c1v, hcm1, hex1, hpc1, htr1, hnp1, h9_1, h5_1, h15_1, hc1le, hm1eq, hfr1⟩ :=
    mul3Limb_exec 0x6c4 .x9 (cert_mul3Limb 0) rfl (by decide) (by decide) (by decide) (by decide)
      cI im0 u1 c0v hpcI htrI hnpI hld ((hfrI .x9 rfl).trans h9) h5I h15I hc0le
  obtain ⟨tr2, c2, m2, c2v, hcm2, hex2, hpc2, htr2, hnp2, h3_2, h5_2, h15_2, hc2le, hm2eq, hfr2⟩ :=
    mul3Limb_exec 0x6d8 .x3 (cert_mul3Limb 1) rfl (by decide) (by decide) (by decide) (by decide)
      c1 im0 u2 c1v hpc1 htr1 hnp1 hld ((hfr1 .x3 rfl (by decide)).trans ((hfrI .x3 rfl).trans h3))
      h5_1 h15_1 hc1le
  obtain ⟨tr3, c3, m3, c3v, hcm3, hex3, hpc3, htr3, hnp3, h4_3, h5_3, h15_3, hc3le, hm3eq, hfr3⟩ :=
    mul3Limb_exec 0x6ec .x4 (cert_mul3Limb 2) rfl (by decide) (by decide) (by decide) (by decide)
      c2 im0 u3 c2v hpc2 htr2 hnp2 hld
      ((hfr2 .x4 rfl (by decide)).trans ((hfr1 .x4 rfl (by decide)).trans
        ((hfrI .x4 rfl).trans h4)))
      h5_2 h15_2 hc2le
  obtain ⟨tr4, c4, m4, c4v, hcm4, hex4, hpc4, htr4, hnp4, h26_4, h5_4, h15_4, hc4le, hm4eq,
      hfr4⟩ :=
    mul3Limb_exec 0x700 .x26 (cert_mul3Limb 3) rfl (by decide) (by decide) (by decide) (by decide)
      c3 im0 u4 c3v hpc3 htr3 hnp3 hld
      ((hfr3 .x26 rfl (by decide)).trans ((hfr2 .x26 rfl (by decide)).trans
        ((hfr1 .x26 rfl (by decide)).trans ((hfrI .x26 rfl).trans h26)))) h5_3 h15_3 hc3le
  obtain ⟨tr5, c5, m5, c5v, hcm5, hex5, hpc5, htr5, hnp5, h27_5, h5_5, h15_5, hc5le, hm5eq,
      hfr5⟩ :=
    mul3Limb_exec 0x714 .x27 (cert_mul3Limb 4) rfl (by decide) (by decide) (by decide) (by decide)
      c4 im0 u5 c4v hpc4 htr4 hnp4 hld
      ((hfr4 .x27 rfl (by decide)).trans ((hfr3 .x27 rfl (by decide)).trans
        ((hfr2 .x27 rfl (by decide)).trans ((hfr1 .x27 rfl (by decide)).trans
          ((hfrI .x27 rfl).trans h27))))) h5_4 h15_4 hc4le
  obtain ⟨tr6, c6, m6, c6v, hcm6, hex6, hpc6, htr6, hnp6, h11_6, h5_6, h15_6, hc6le, hm6eq,
      hfr6⟩ :=
    mul3Limb_exec 0x728 .x11 (cert_mul3Limb 5) rfl (by decide) (by decide) (by decide) (by decide)
      c5 im0 u6 c5v hpc5 htr5 hnp5 hld
      ((hfr5 .x11 rfl (by decide)).trans ((hfr4 .x11 rfl (by decide)).trans
        ((hfr3 .x11 rfl (by decide)).trans ((hfr2 .x11 rfl (by decide)).trans
          ((hfr1 .x11 rfl (by decide)).trans ((hfrI .x11 rfl).trans h11)))))) h5_5 h15_5 hc5le
  obtain ⟨tr7, c7, m7, c7v, hcm7, hex7, hpc7, htr7, hnp7, h12_7, h5_7, _, hc7le, hm7eq, hfr7⟩ :=
    mul3Limb_exec 0x73c .x12 (cert_mul3Limb 6) rfl (by decide) (by decide) (by decide) (by decide)
      c6 im0 u7 c6v hpc6 htr6 hnp6 hld
      ((hfr6 .x12 rfl (by decide)).trans ((hfr5 .x12 rfl (by decide)).trans
        ((hfr4 .x12 rfl (by decide)).trans ((hfr3 .x12 rfl (by decide)).trans
          ((hfr2 .x12 rfl (by decide)).trans ((hfr1 .x12 rfl (by decide)).trans
            ((hfrI .x12 rfl).trans h12))))))) h5_6 h15_6 hc6le
  have hfrAll : ∀ r, regNotIn r [.x5, .x13, .x14, .x9, .x3, .x4, .x26, .x27, .x11, .x12] = true →
      getSReg c7 r = getSReg cI r := fun r hr => by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨h5', h13', h14', h9', h3', h4', h26', h27', h11', h12'⟩
    have h3a : regNotIn r [.x5, .x13, .x14] = true := by simp [regNotIn, h5', h13', h14']
    exact (hfr7 r h3a (Ne.symm (reg_bne_ne h12'))).trans
      ((hfr6 r h3a (Ne.symm (reg_bne_ne h11'))).trans
        ((hfr5 r h3a (Ne.symm (reg_bne_ne h27'))).trans
          ((hfr4 r h3a (Ne.symm (reg_bne_ne h26'))).trans
            ((hfr3 r h3a (Ne.symm (reg_bne_ne h4'))).trans
              ((hfr2 r h3a (Ne.symm (reg_bne_ne h3'))).trans
                (hfr1 r h3a (Ne.symm (reg_bne_ne h9'))))))))
  have h1_7 := (hfrAll .x1 rfl).trans ((hfrI .x1 rfl).trans h1)
  have h2_7 := (hfrAll .x2 rfl).trans ((hfrI .x2 rfl).trans h2)
  have h10_7 := (hfrAll .x10 rfl).trans ((hfrI .x10 rfl).trans h10)
  have h7_7 := (hfrAll .x7 rfl).trans h7I
  have h8_7 := (hfrAll .x8 rfl).trans h8I
  have h9_7 := (hfr7 .x9 rfl (by decide)).trans ((hfr6 .x9 rfl (by decide)).trans
    ((hfr5 .x9 rfl (by decide)).trans ((hfr4 .x9 rfl (by decide)).trans
      ((hfr3 .x9 rfl (by decide)).trans ((hfr2 .x9 rfl (by decide)).trans h9_1)))))
  have h3_7 := (hfr7 .x3 rfl (by decide)).trans ((hfr6 .x3 rfl (by decide)).trans
    ((hfr5 .x3 rfl (by decide)).trans ((hfr4 .x3 rfl (by decide)).trans
      ((hfr3 .x3 rfl (by decide)).trans h3_2))))
  have h4_7 := (hfr7 .x4 rfl (by decide)).trans ((hfr6 .x4 rfl (by decide)).trans
    ((hfr5 .x4 rfl (by decide)).trans ((hfr4 .x4 rfl (by decide)).trans h4_3)))
  have h26_7 := (hfr7 .x26 rfl (by decide)).trans ((hfr6 .x26 rfl (by decide)).trans
    ((hfr5 .x26 rfl (by decide)).trans h26_4))
  have h27_7 := (hfr7 .x27 rfl (by decide)).trans ((hfr6 .x27 rfl (by decide)).trans h27_5)
  have h11_7 := (hfr7 .x11 rfl (by decide)).trans h11_6
  have hmul3Sum := words32Nat_mul3_8 u0 u1 u2 u3 u4 u5 u6 u7 m0 m1 m2 m3 m4 m5 m6 m7
    c0v c1v c2v c3v c4v c5v c6v c7v hm0eq hm1eq hm2eq hm3eq hm4eq hm5eq hm6eq hm7eq
  obtain ⟨t0, ht0⟩ : ∃ v : W32, c7v + ((carry <<< 1) + carry) = v := ⟨_, rfl⟩
  have ht0Nat : t0.toNat = c7v.toNat + 3 * carry.toNat := by
    rw [← ht0]
    rcases hc with rfl | rfl
    · simp only [show (0#32 : W32) <<< 1 = 0#32 from rfl, BitVec.add_zero,
        show (0#32 : W32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    · simp only [show (1#32 : W32) <<< 1 + 1#32 = 3#32 from rfl,
        show (1#32 : W32).toNat = 1 from rfl, Nat.mul_one]
      rw [BitVec.toNat_add, show (3#32 : W32).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hc7le 3) (by decide))]
  have ht0Le : t0.toNat ≤ 5 := by
    rcases hc with rfl | rfl <;> simp only [show (0#32 : W32).toNat = 0 from rfl,
      show (1#32 : W32).toNat = 1 from rfl] at ht0Nat <;> lia
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if (m0 + t0).ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if (m1 + k0).ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if (m2 + k1).ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  obtain ⟨cFA, trFA, hcmFA, hblkFA, hpcFA, htrFA, hnpFA, h8FA, h9FA, h3FA, h5FA, h6FA, hfrFA⟩ :=
    run_blk (P := fun s => getSReg s .x8 = m0 + t0 ∧ getSReg s .x9 = m1 + k0 ∧
        getSReg s .x3 = m2 + k1 ∧ getSReg s .x5 = t0 ∧ getSReg s .x6 = b3 ∧
        ∀ r, regNotIn r [.x13, .x5, .x8, .x6, .x9, .x3] = true → getSReg s r = getSReg c7 r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x778#32) cert_mul3FoldA hpc7 htr7 hnp7 hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩ (by decide) (by
        dsimp only [mul3FoldOpsA]
        apply ev_slli h7_7 (i64n 1 1)
        apply ev_add (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) ht0
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk0
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk1
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk2
        apply ev_sub (by sreg) (by sreg) hb3
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have h4FA := (hfrFA .x4 rfl).trans h4_7
  have h26FA := (hfrFA .x26 rfl).trans h26_7
  have h27FA := (hfrFA .x27 rfl).trans h27_7
  have h11FA := (hfrFA .x11 rfl).trans h11_7
  have h12FA := (hfrFA .x12 rfl).trans h12_7
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if m3.ult b3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if m4.ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if m5.ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v : W32, t0 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, (if m6.ult b6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ v : W32, t0 - k6 = v := ⟨_, rfl⟩
  obtain ⟨c7f, hc7f⟩ : ∃ v : W32, (if (m7 + a7).ult a7 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨cFB, trFB, hcmFB, hblkFB, hpcFB, htrFB, hnpFB, h4FB, h26FB, h27FB, h11FB, h12FB, h14FB,
      hfrFB⟩ :=
    run_blk (P := fun s => getSReg s .x4 = m3 - b3 ∧ getSReg s .x26 = m4 - k3 ∧
        getSReg s .x27 = m5 - k4 ∧ getSReg s .x11 = m6 - b6 ∧ getSReg s .x12 = m7 + a7 ∧
        getSReg s .x14 = c7f ∧
        ∀ r, regNotIn r [.x13, .x4, .x14, .x26, .x27, .x6, .x11, .x12] = true →
          getSReg s r = getSReg cFA r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x7a8#32) cert_mul3FoldB hpcFA htrFA hnpFA hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [mul3FoldOpsB]
        apply ev_sltu h4FA h6FA hk3
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk4
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk5
        apply ev_sub (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) hb6
        apply ev_sltu (by sreg) (by sreg) hk6
        apply ev_sub (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) ha7
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hc7f
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hjmp := coreIoExec_jal_tgt 0 0x7a8 .x0 (-1660) 2 0x12c#32 0x7aa#32 cert_mul3Jmp
    (by decide) (by decide) (by decide) cFB im0 hpcFB htrFB hnpFB hld
  let cJ := { cFB with pc := 0x12c#32 }
  have hfold := mul3_fold_spec m0 m1 m2 m3 m4 m5 m6 m7 t0 ht0Le
  dsimp only at hfold
  rw [hk0, hk1, hk2, hb3, hk3, hk4, hk5, hb6, hk6, ha7, hc7f] at hfold
  obtain ⟨trC, cEnd, im1, hcmC, hexC, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End⟩ :=
    csubPReg_exec true cJ im0 dstPtr ra (m0 + t0) (m1 + k0) (m2 + k1) (m3 - b3) (m4 - k3)
      (m5 - k4) (m6 - b6) (m7 + a7) c7f hfold.1 hfold.2.1 rfl htrFB hnpFB hld
      ((getSReg_with_pc ..).trans ((hfrFB .x10 rfl).trans ((hfrFA .x10 rfl).trans h10_7)))
      ((getSReg_with_pc ..).trans ((hfrFB .x1 rfl).trans ((hfrFA .x1 rfl).trans h1_7))) hraEven
      ((getSReg_with_pc ..).trans ((hfrFB .x8 rfl).trans h8FA))
      ((getSReg_with_pc ..).trans ((hfrFB .x9 rfl).trans h9FA))
      ((getSReg_with_pc ..).trans ((hfrFB .x3 rfl).trans h3FA))
      ((getSReg_with_pc ..).trans h4FB) ((getSReg_with_pc ..).trans h26FB)
      ((getSReg_with_pc ..).trans h27FB) ((getSReg_with_pc ..).trans h11FB)
      ((getSReg_with_pc ..).trans h12FB) ((getSReg_with_pc ..).trans h14FB) hdLo hd4 hdHi
  have hmodEq : (words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - b3, m4 - k3, m5 - k4, m6 - b6,
      m7 + a7] + c7f.toNat * 2 ^ 256) % p256 =
      (3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256 := by
    have h1x : words32Nat [m0 + t0, m1 + k0, m2 + k1, m3 - b3, m4 - k3, m5 - k4, m6 - b6,
        m7 + a7] + c7f.toNat * 2 ^ 256 + t0.toNat * p256 =
        3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) := by
      have hmul : t0.toNat * 2 ^ 256 = c7v.toNat * 2 ^ 256 + 3 * (carry.toNat * 2 ^ 256) := by
        rw [ht0Nat, Nat.add_mul, Nat.mul_assoc]
      rw [hfold.2.2, hmul, ← Nat.add_assoc, hmul3Sum, ← Nat.mul_add]
    rw [← h1x, Nat.add_mul_mod_self_right]
  rw [hmodEq] at hrd1
  refine ⟨_, cEnd, im1,
    by
      simp only [commProj_append, hcmI, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcmFA, hcmFB,
        hcmC]
      rfl,
    ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblkI hex1) hex2) hex3) hex4) hex5) hex6) hex7)
      hblkFA) hblkFB) hjmp) hexC,
    hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End,
    h2End.trans ((getSReg_with_pc ..).trans ((hfrFB .x2 rfl).trans ((hfrFA .x2 rfl).trans h2_7)))⟩

/-! ## 4. Mode 2 Tail (`.Lc0x_subfifo`, `0x588..0x6ac` → `.Lfe_sub_cadd_p`) -/

private theorem subfifoPopReg_exec (pc : Nat) (reg : Reg)
    (hcert : decodeMegaBlock 0 pc 6 = some (subfifoPopRegOps pc reg))
    (hrW : isWritableSReg reg = true) (hr5 : reg ≠ .x5) (hr14 : reg ≠ .x14) (hr15 : reg ≠ .x15)
    (c0 : CSt) (im0 : Imem) (ai bi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hr : getSReg c0 reg = ai) (h5 : getSReg c0 .x5 = bin) :
    ∃ tr c1 di bout,
      commProj tr = [.fifoPop 0 bi] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 reg = di ∧ getSReg c1 .x5 = bout ∧
      (bout = 0#32 ∨ bout = 1#32) ∧
      di.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 ∧
      ∀ r, regNotIn r [.x5, .x14, .x15] = true → r ≠ reg → getSReg c1 r = getSReg c0 r := by
  have hpc20 : w32 pc + w32 (blockBytes (subfifoPopRegOps pc reg)) = w32 (pc + 20) := by
    apply BitVec.eq_of_toNat_eq
    simp only [blockBytes, subfifoPopRegOps, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  obtain ⟨c1, tr, hcm, hblk, hpc1, htr1, hnp1, hreg, h5', hfr⟩ :=
    run_blk (P := fun s => getSReg s reg = (ai - bin) - bi ∧
        getSReg s .x5 = (if (ai - bin).ult bi then 1#32 else 0#32) +
          (if ai.ult bin then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x5, .x14, .x15] = true → r ≠ reg → getSReg s r = getSReg c0 r)
      (pops := [bi]) (popsF := []) (cm := [.fifoPop 0 bi]) (pc' := w32 (pc + 20))
      hcert hpc hnt hnp hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
      hpc20 (by
        dsimp only [subfifoPopRegOps]
        apply ev_pop
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr' hnr => by sframe hr'⟩)
  have hex := subfifo_limb_exact ai bi bin hbin
  exact ⟨tr, c1, _, _, hcm, hblk, hpc1, htr1, hnp1, hreg, h5', hex.1, hex.2, hfr⟩

private theorem c0_subfifo_csub_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x588#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry) :
    ∃ tr c1 r0 r1 r2 r3 r4 r5 r6 r7,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0x60e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧ getSReg c1 .x10 = dstPtr ∧
      getSReg c1 .x8 = r0 ∧ getSReg c1 .x9 = r1 ∧ getSReg c1 .x3 = r2 ∧ getSReg c1 .x4 = r3 ∧
      getSReg c1 .x26 = r4 ∧ getSReg c1 .x27 = r5 ∧ getSReg c1 .x11 = r6 ∧ getSReg c1 .x12 = r7 ∧
      words32Nat [r0, r1, r2, r3, r4, r5, r6, r7] =
        (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
  have hlt1 : ∀ x : W32, x.ult 1#32 = (x == 0#32) := fun x => by
    unfold BitVec.ult
    by_cases h0 : x = 0#32
    · subst h0
      decide
    · have : x.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [beq_false_of_ne h0, BitVec.toNat_ofNat]
      lia
  have h0lt : ∀ x : W32, (0#32 : W32).ult x = (x != 0#32) := fun x => by
    unfold BitVec.ult
    by_cases h0 : x = 0#32
    · subst h0
      decide
    · have : x.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      simp [bne, beq_false_of_ne h0, BitVec.toNat_ofNat]
      lia
  obtain ⟨f0, hf0⟩ : ∃ v : W32,
      (if ((if ((u0 &&& u1) &&& u2) + 1#32 == 0#32 then 1#32 else 0#32) |||
        ((u3 ||| u4) ||| u5)) != 0#32 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨cFA, trFA, hcmFA, hblkFA, hpcFA, htrFA, hnpFA, h5FA, hfrFA⟩ :=
    run_blk (P := fun s => getSReg s .x5 = f0 ∧
        ∀ r, regNotIn r [.x13, .x5] = true → getSReg s r = getSReg c0 r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x5a8#32) cert_subfifoFlagA hpc hnt hnp hld
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      (by decide) (by
        dsimp only [csubPFlagOpsA]
        apply ev_and h8 h9
        apply ev_and (by sreg) (by sreg)
        apply ev_addi (by sreg) (by rw [i64w 1 1#32])
        apply ev_imm (by sreg) (show evalMegaImmOp _ .sltiu ((u0 &&& u1 &&& u2) + 1#32) 1 =
            if (u0 &&& u1 &&& u2) + 1#32 == 0#32 then 1#32 else 0#32 by
          change (if ((u0 &&& u1 &&& u2) + 1#32).ult ((1 : Int64).toBitVec.setWidth 32)
            then 1#32 else 0#32) = _
          rw [i64w 1 1#32, hlt1])
        apply ev_or (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_sltu (v := f0) (gr_x0 _) (by sreg) (by rw [h0lt]; exact hf0)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨t0, ht0⟩ : ∃ v : W32, csubPFlag u0 u1 u2 u3 u4 u5 u6 u7 carry = v := ⟨_, rfl⟩
  let q6 := (if (u6 + f0).ult f0 then (1#32 : W32) else 0#32) |||
    (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32)
  have ht0Eq : ((if (u7 + q6).ult q6 then 1#32 else 0#32) ||| carry) = t0 := by
    dsimp only [q6]
    simp only [← hf0]
    exact ht0
  have h11FA := (hfrFA .x11 rfl).trans h11
  have h12FA := (hfrFA .x12 rfl).trans h12
  have h14FA := (hfrFA .x14 rfl).trans h14
  obtain ⟨cFB, trFB, hcmFB, hblkFB, hpcFB, htrFB, hnpFB, h5FB, hfrFB⟩ :=
    run_blk (P := fun s => getSReg s .x5 = t0 ∧
        ∀ r, regNotIn r [.x13, .x6, .x15, .x5] = true → getSReg s r = getSReg cFA r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x5c8#32) cert_subfifoFlagB hpcFA htrFA hnpFA
      hld ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩ (by decide) (by
        dsimp only [csubPFlagOpsB]
        apply ev_add h11FA h5FA
        apply ev_sltu (by sreg) (by sreg)
        apply ev_addi (v := 0xfffffffe#32) (gr_x0 _) (by decide)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg) ht0Eq
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if (u0 + t0).ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if (u1 + k0).ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if (u2 + k1).ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  have h8FB := (hfrFB .x8 rfl).trans ((hfrFA .x8 rfl).trans h8)
  have h9FB := (hfrFB .x9 rfl).trans ((hfrFA .x9 rfl).trans h9)
  have h3FB := (hfrFB .x3 rfl).trans ((hfrFA .x3 rfl).trans h3)
  obtain ⟨cSA, trSA, hcmSA, hblkSA, hpcSA, htrSA, hnpSA, h8SA, h9SA, h3SA, h6SA, hfrSA⟩ :=
    run_blk (P := fun s => getSReg s .x8 = u0 + t0 ∧ getSReg s .x9 = u1 + k0 ∧
        getSReg s .x3 = u2 + k1 ∧ getSReg s .x6 = b3 ∧
        ∀ r, regNotIn r [.x8, .x6, .x9, .x3] = true → getSReg s r = getSReg cFB r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x5e4#32) cert_subfifoCsubA hpcFB htrFB hnpFB
      hld ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [subfifoCsubOpsA]
        apply ev_add h8FB h5FB
        apply ev_sltu (by sreg) (by sreg) hk0
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk1
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk2
        apply ev_sub (by sreg) (by sreg) hb3
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if u3.ult b3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if u4.ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if u5.ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v : W32, t0 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, (if u6.ult b6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ v : W32, t0 - k6 = v := ⟨_, rfl⟩
  have h5SA := (hfrSA .x5 rfl).trans h5FB
  have h4SA := (hfrSA .x4 rfl).trans ((hfrFB .x4 rfl).trans ((hfrFA .x4 rfl).trans h4))
  have h26SA := (hfrSA .x26 rfl).trans ((hfrFB .x26 rfl).trans ((hfrFA .x26 rfl).trans h26))
  have h27SA := (hfrSA .x27 rfl).trans ((hfrFB .x27 rfl).trans ((hfrFA .x27 rfl).trans h27))
  have h11SA := (hfrSA .x11 rfl).trans ((hfrFB .x11 rfl).trans h11FA)
  have h12SA := (hfrSA .x12 rfl).trans ((hfrFB .x12 rfl).trans h12FA)
  obtain ⟨cSB, trSB, hcmSB, hblkSB, hpcSB, htrSB, hnpSB, h4SB, h26SB, h27SB, h11SB, h12SB,
      hfrSB⟩ :=
    run_blk (P := fun s => getSReg s .x4 = u3 - b3 ∧ getSReg s .x26 = u4 - k3 ∧
        getSReg s .x27 = u5 - k4 ∧ getSReg s .x11 = u6 - b6 ∧ getSReg s .x12 = u7 + a7 ∧
        ∀ r, regNotIn r [.x13, .x4, .x14, .x26, .x27, .x6, .x11, .x5, .x12] = true →
          getSReg s r = getSReg cSA r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x60e#32) cert_subfifoCsubB hpcSA htrSA hnpSA
      hld ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩ (by decide) (by
        dsimp only [subfifoCsubOpsB]
        apply ev_sltu h4SA h6SA hk3
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk4
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk5
        apply ev_sub (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) hb6
        apply ev_sltu (by sreg) (by sreg) hk6
        apply ev_sub (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) ha7
        apply ev_add (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hflag := csubPFlag_spec u0 u1 u2 u3 u4 u5 u6 u7 carry hc
  dsimp only at hflag
  rw [ht0] at hflag
  have hsub : words32Nat [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
    let S := words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
    have := p256_lt_pow256
    have hsp := csubP_sub_spec u0 u1 u2 u3 u4 u5 u6 u7 carry.toNat t0
    dsimp only at hsp
    rw [hk0, hk1, hk2, hb3, hk3, hk4, hk5, hb6, hk6, ha7] at hsp
    by_cases hge : p256 ≤ S
    · have ht1 : t0 = 1#32 := by rw [hflag, ite_eq_left hge]
      rw [hsp (Or.inr ht1) (by rw [ht1]; simp [BitVec.toNat_ofNat]; lia)
        (by rw [ht1]; simp [BitVec.toNat_ofNat]; lia), ht1,
        show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul]
      have hsubEq : S = (S - p256) + p256 := by lia
      have hmod : ((S - p256) + p256) % p256 = S - p256 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
      rw [← hsubEq] at hmod
      exact hmod.symm
    · have ht0' : t0 = 0#32 := by rw [hflag, ite_eq_right hge]
      rw [hsp (Or.inl ht0') (by rw [ht0']; simp [BitVec.toNat_ofNat])
        (by rw [ht0']; simp [BitVec.toNat_ofNat]; lia), ht0',
        show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.sub_zero,
        Nat.mod_eq_of_lt (by lia)]
  exact ⟨_, cSB, u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7,
    by
      simp only [commProj_append, hcmFA, hcmFB, hcmSA, hcmSB]
      rfl,
    ct (ct (ct hblkFA hblkFB) hblkSA) hblkSB, hpcSB, htrSB, hnpSB,
    (hfrSB .x1 rfl).trans ((hfrSA .x1 rfl).trans ((hfrFB .x1 rfl).trans
      ((hfrFA .x1 rfl).trans h1))),
    (hfrSB .x2 rfl).trans ((hfrSA .x2 rfl).trans ((hfrFB .x2 rfl).trans
      ((hfrFA .x2 rfl).trans h2))),
    (hfrSB .x10 rfl).trans ((hfrSA .x10 rfl).trans ((hfrFB .x10 rfl).trans
      ((hfrFA .x10 rfl).trans h10))),
    (hfrSB .x8 rfl).trans h8SA, (hfrSB .x9 rfl).trans h9SA, (hfrSB .x3 rfl).trans h3SA,
    h4SB, h26SB, h27SB, h11SB, h12SB, hsub⟩

private theorem c0_subfifo_body_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32) (vs : L32)
    (hvLen : vs.length = 8) (hvLt : words32Nat vs < p256)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x588#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0) (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7)
    (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
          (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases hvEq : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [hvEq] at hvLen)
  subst hvEq
  obtain ⟨trCs, cCs, a0, a1, a2, a3, a4, a5, a6, a7, hcmCs, hexCs, hpcCs, htrCs, hnpCs,
      h1Cs, h2Cs, h10Cs, h8Cs, h9Cs, h3Cs, h4Cs, h26Cs, h27Cs, h11Cs, h12Cs, haEq⟩ :=
    c0_subfifo_csub_exec c0 im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc hlt2p hpc hnt hnp
      hld h2 h1 h10 h8 h9 h3 h4 h26 h27 h11 h12 h14
  obtain ⟨d0, hd0d⟩ : ∃ v : W32, a0 - v0 = v := ⟨_, rfl⟩
  obtain ⟨b0, hb0d⟩ : ∃ v : W32, (if a0.ult v0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨cP0, trP0, hcmP0, hblkP0, hpcP0, htrP0, hnpP0, h8P0, h5P0, hfrP0⟩ :=
    run_blk (P := fun s => getSReg s .x8 = d0 ∧ getSReg s .x5 = b0 ∧
        ∀ r, regNotIn r [.x5, .x8, .x14] = true → getSReg s r = getSReg cCs r)
      (pops := [v0]) (popsF := []) (cm := [.fifoPop 0 v0]) (pc' := 0x618#32) cert_subfifoPop0
      hpcCs htrCs hnpCs hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [subfifoPop0Ops]
        apply ev_pop
        apply ev_sltu (by sreg) (by sreg) hb0d
        apply ev_sub (by sreg) (by sreg) hd0d
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hb0' : b0 = 0#32 ∨ b0 = 1#32 := by rw [← hb0d]; split <;> simp
  have hd0eq : d0.toNat + v0.toNat = a0.toNat + b0.toNat * 2 ^ 32 := by
    have h := bv32_sub_borrow a0 v0
    rw [← hd0d, ← hb0d]
    cases ha : a0.ult v0 <;> simp [ha] at h ⊢ <;> lia
  have h9P0 := (hfrP0 .x9 rfl).trans h9Cs
  obtain ⟨d1, hd1d⟩ : ∃ v : W32, (a1 - b0) - v1 = v := ⟨_, rfl⟩
  obtain ⟨b1, hb1d⟩ : ∃ v : W32,
      (if (a1 - b0).ult v1 then 1#32 else 0#32) + (if a1.ult b0 then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨cP1, trP1, hcmP1, hblkP1, hpcP1, htrP1, hnpP1, h9P1, h5P1, hfrP1⟩ :=
    run_blk (P := fun s => getSReg s .x9 = d1 ∧ getSReg s .x5 = b1 ∧
        ∀ r, regNotIn r [.x5, .x9, .x14, .x15] = true → getSReg s r = getSReg cP0 r)
      (pops := [v1]) (popsF := []) (cm := [.fifoPop 0 v1]) (pc' := 0x62e#32) cert_subfifoPop1
      hpcP0 htrP0 hnpP0 hld ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
      (by decide) (by
        dsimp only [subfifoPop1Ops]
        apply ev_pop
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) hd1d
        apply ev_add (by sreg) (by sreg) hb1d
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hx1 := subfifo_limb_exact a1 v1 b0 hb0'
  dsimp only at hx1
  rw [hd1d, hb1d] at hx1
  obtain ⟨trP2, cP2, d2, b2, hcmP2, hexP2, hpcP2, htrP2, hnpP2, h3P2, h5P2, hb2', hd2eq, hfrP2⟩ :=
    subfifoPopReg_exec 0x62e .x3 (cert_subfifoPopReg 0) rfl (by decide) (by decide) (by decide)
      cP1 im0 a2 v2 b1 hx1.1 hpcP1 htrP1 hnpP1 hld ((hfrP1 .x3 rfl).trans ((hfrP0 .x3 rfl).trans
        h3Cs)) h5P1
  obtain ⟨trP3, cP3, d3, b3, hcmP3, hexP3, hpcP3, htrP3, hnpP3, h4P3, h5P3, hb3', hd3eq, hfrP3⟩ :=
    subfifoPopReg_exec 0x642 .x4 (cert_subfifoPopReg 1) rfl (by decide) (by decide) (by decide)
      cP2 im0 a3 v3 b2 hb2' hpcP2 htrP2 hnpP2 hld
      ((hfrP2 .x4 rfl (by decide)).trans ((hfrP1 .x4 rfl).trans ((hfrP0 .x4 rfl).trans h4Cs))) h5P2
  obtain ⟨trP4, cP4, d4, b4, hcmP4, hexP4, hpcP4, htrP4, hnpP4, h26P4, h5P4, hb4', hd4eq,
      hfrP4⟩ :=
    subfifoPopReg_exec 0x656 .x26 (cert_subfifoPopReg 2) rfl (by decide) (by decide) (by decide)
      cP3 im0 a4 v4 b3 hb3' hpcP3 htrP3 hnpP3 hld
      ((hfrP3 .x26 rfl (by decide)).trans ((hfrP2 .x26 rfl (by decide)).trans
        ((hfrP1 .x26 rfl).trans ((hfrP0 .x26 rfl).trans h26Cs)))) h5P3
  obtain ⟨trP5, cP5, d5, b5, hcmP5, hexP5, hpcP5, htrP5, hnpP5, h27P5, h5P5, hb5', hd5eq,
      hfrP5⟩ :=
    subfifoPopReg_exec 0x66a .x27 (cert_subfifoPopReg 3) rfl (by decide) (by decide) (by decide)
      cP4 im0 a5 v5 b4 hb4' hpcP4 htrP4 hnpP4 hld
      ((hfrP4 .x27 rfl (by decide)).trans ((hfrP3 .x27 rfl (by decide)).trans
        ((hfrP2 .x27 rfl (by decide)).trans ((hfrP1 .x27 rfl).trans
          ((hfrP0 .x27 rfl).trans h27Cs))))) h5P4
  obtain ⟨trP6, cP6, d6, b6, hcmP6, hexP6, hpcP6, htrP6, hnpP6, h11P6, h5P6, hb6', hd6eq,
      hfrP6⟩ :=
    subfifoPopReg_exec 0x67e .x11 (cert_subfifoPopReg 4) rfl (by decide) (by decide) (by decide)
      cP5 im0 a6 v6 b5 hb5' hpcP5 htrP5 hnpP5 hld
      ((hfrP5 .x11 rfl (by decide)).trans ((hfrP4 .x11 rfl (by decide)).trans
        ((hfrP3 .x11 rfl (by decide)).trans ((hfrP2 .x11 rfl (by decide)).trans
          ((hfrP1 .x11 rfl).trans ((hfrP0 .x11 rfl).trans h11Cs)))))) h5P5
  obtain ⟨trP7, cP7, d7, b7, hcmP7, hexP7, hpcP7, htrP7, hnpP7, h12P7, h5P7, hb7', hd7eq,
      hfrP7⟩ :=
    subfifoPopReg_exec 0x692 .x12 (cert_subfifoPopReg 5) rfl (by decide) (by decide) (by decide)
      cP6 im0 a7 v7 b6 hb6' hpcP6 htrP6 hnpP6 hld
      ((hfrP6 .x12 rfl (by decide)).trans ((hfrP5 .x12 rfl (by decide)).trans
        ((hfrP4 .x12 rfl (by decide)).trans ((hfrP3 .x12 rfl (by decide)).trans
          ((hfrP2 .x12 rfl (by decide)).trans ((hfrP1 .x12 rfl).trans
            ((hfrP0 .x12 rfl).trans h12Cs))))))) h5P6
  obtain ⟨cAck, trAck, hcmAck, hblkAck, hpcAck, htrAck, hnpAck, hfrAck⟩ :=
    run_blk (P := fun s => ∀ r, regNotIn r [.x13] = true → getSReg s r = getSReg cP7 r)
      (pops := []) (popsF := []) (cm := [.evSet 0x40#24]) (pc' := 0x6ac#32) cert_subfifoAck
      hpcP7 htrP7 hnpP7 hld ⟨trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [subfifoAckOps]
        apply ev_addi (v := 0x40#32) (gr_x0 _) (by decide)
        apply ev_evset (by sreg) (by decide)
        apply ev_done
        exact fun r hr => by sframe hr)
  have hjmp := coreIoExec_jal_tgt 0 0x6ac .x0 (-1512) 2 0xc4#32 0x6ae#32 cert_subfifoJmp
    (by decide) (by decide) (by decide) cAck im0 hpcAck htrAck hnpAck hld
  let cJ := { cAck with pc := 0xc4#32 }
  have hfrPAll : ∀ r, regNotIn r [.x5, .x14, .x15, .x3, .x4, .x26, .x27, .x11, .x12, .x13] = true →
      getSReg cJ r = getSReg cP1 r := fun r hr => by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨h5', h14', h15', h3', h4', h26', h27', h11', h12', h13'⟩
    have h3a : regNotIn r [.x5, .x14, .x15] = true := by simp [regNotIn, h5', h14', h15']
    exact (getSReg_with_pc ..).trans ((hfrAck r (by simp [regNotIn, h13'])).trans
      ((hfrP7 r h3a (Ne.symm (reg_bne_ne h12'))).trans
        ((hfrP6 r h3a (Ne.symm (reg_bne_ne h11'))).trans
          ((hfrP5 r h3a (Ne.symm (reg_bne_ne h27'))).trans
            ((hfrP4 r h3a (Ne.symm (reg_bne_ne h26'))).trans
              ((hfrP3 r h3a (Ne.symm (reg_bne_ne h4'))).trans
                (hfrP2 r h3a (Ne.symm (reg_bne_ne h3')))))))))
  have hsubEq : words32Nat [d0, d1, d2, d3, d4, d5, d6, d7] +
      words32Nat [v0, v1, v2, v3, v4, v5, v6, v7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 +
      b7.toNat * 2 ^ 256 := by
    rw [← haEq]
    exact words32Nat_sub_8 a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
      d0 d1 d2 d3 d4 d5 d6 d7 b0 b1 b2 b3 b4 b5 b6 b7
      hd0eq hx1.2 hd2eq hd3eq hd4eq hd5eq hd6eq hd7eq
  have h2J := (hfrPAll .x2 rfl).trans ((hfrP1 .x2 rfl).trans ((hfrP0 .x2 rfl).trans h2Cs))
  obtain ⟨trE, cEnd, im1, hcmE, hexE, hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End⟩ :=
    feSubCaddP_exec 0 (Or.inl rfl) cJ im0 dstPtr ra d0 d1 d2 d3 d4 d5 d6 d7 b7
      ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
      (words32Nat [v0, v1, v2, v3, v4, v5, v6, v7]) (Nat.mod_lt _ (by decide)) hvLt hb7' hsubEq
      rfl htrAck hnpAck hld
      ((hfrPAll .x10 rfl).trans ((hfrP1 .x10 rfl).trans ((hfrP0 .x10 rfl).trans h10Cs)))
      ((hfrPAll .x1 rfl).trans ((hfrP1 .x1 rfl).trans ((hfrP0 .x1 rfl).trans h1Cs))) hraEven
      ((hfrPAll .x8 rfl).trans ((hfrP1 .x8 rfl).trans h8P0))
      ((hfrPAll .x9 rfl).trans h9P1)
      ((getSReg_with_pc ..).trans ((hfrAck .x3 rfl).trans ((hfrP7 .x3 rfl (by decide)).trans
        ((hfrP6 .x3 rfl (by decide)).trans ((hfrP5 .x3 rfl (by decide)).trans
          ((hfrP4 .x3 rfl (by decide)).trans ((hfrP3 .x3 rfl (by decide)).trans h3P2)))))))
      ((getSReg_with_pc ..).trans ((hfrAck .x4 rfl).trans ((hfrP7 .x4 rfl (by decide)).trans
        ((hfrP6 .x4 rfl (by decide)).trans ((hfrP5 .x4 rfl (by decide)).trans
          ((hfrP4 .x4 rfl (by decide)).trans h4P3))))))
      ((getSReg_with_pc ..).trans ((hfrAck .x26 rfl).trans ((hfrP7 .x26 rfl (by decide)).trans
        ((hfrP6 .x26 rfl (by decide)).trans ((hfrP5 .x26 rfl (by decide)).trans h26P4)))))
      ((getSReg_with_pc ..).trans ((hfrAck .x27 rfl).trans ((hfrP7 .x27 rfl (by decide)).trans
        ((hfrP6 .x27 rfl (by decide)).trans h27P5))))
      ((getSReg_with_pc ..).trans ((hfrAck .x11 rfl).trans ((hfrP7 .x11 rfl (by decide)).trans
        h11P6)))
      ((getSReg_with_pc ..).trans ((hfrAck .x12 rfl).trans h12P7))
      ((getSReg_with_pc ..).trans ((hfrAck .x5 rfl).trans h5P7)) hdLo hd4 hdHi
  refine ⟨_, cEnd, im1,
    by simp only [commProj_append, hcmCs, hcmP0, hcmP1, hcmP2, hcmP3, hcmP4, hcmP5, hcmP6, hcmP7,
      hcmAck, hcmE, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_nil, List.cons_append, List.map],
    ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hexCs hblkP0) hblkP1) hexP2) hexP3) hexP4) hexP5)
      hexP6) hexP7) hblkAck) hjmp) hexE,
    hpcEnd, hntEnd, hnpEnd, hld1, hag1, hrd1, h1End, h2End.trans h2J⟩

/-! ## 5. Top-Level Core 0 Fused Multiplier Theorems -/

private theorem c0_mode_disp_exec (c0 : CSt) (im0 : Imem) (sp0 mode mval : W32)
    (hm : (mode &&& 3#32) = mval)
    (hpc : c0.pc = 0x570#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (h2 : getSReg c0 .x2 = sp0 - 64#32)
    (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeMem : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode) :
    ∃ tr cD,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cD ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      cD.pc = 0x578#32 ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
      getSReg cD .x2 = sp0 ∧ getSReg cD .x15 = mval ∧ getSReg cD .x13 = 2#32 ∧
      ∀ r, regNotIn r [.x2, .x13, .x15] = true → getSReg cD r = getSReg c0 r := by
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspBack : sp + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [w32_add_nat_eq sp 64 (by lia), hspNat]
    lia
  let dispOps : List (Nat × MegaMiniOp × Nat) :=
    [(0x570, .lw .x15 .x2 56, 2), (0x572, .imm .addi .x2 .x2 64, 2),
     (0x574, .imm .andi .x15 .x15 3, 2), (0x576, .imm .addi .x13 .x0 2, 2)]
  obtain ⟨cD, trD, hcmD, hblkD, hpcD, htrD, hnpD, h2D, h15D, h13D, hfrD⟩ :=
    run_blk (P := fun s => getSReg s .x2 = sp0 ∧ getSReg s .x15 = mval ∧ getSReg s .x13 = 2#32 ∧
        ∀ r, regNotIn r [.x2, .x13, .x15] = true → getSReg s r = getSReg c0 r)
      (pops := []) (popsF := []) (cm := []) (pc' := 0x578#32) cert_c0ModeDispA hpc hnt hnp hld
      (pre_lw h2 (i64w 56 56#32) (addr_off_local sp 56 (by lia) (by lia) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        apply ev_lw h2 (i64w 56 56#32) hmodeMem
        apply ev_addi (v := sp0) (by sreg) (by rw [i64w 64 64#32, hspBack])
        apply ev_andi (v := mval) (by sreg) (by rw [i64w 3 3#32, hm])
        apply ev_addi (v := 2#32) (gr_x0 _) (by decide)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  exact ⟨trD, cD, hcmD, hblkD, hpcD, htrD, hnpD, h2D, h15D, h13D, hfrD⟩

private theorem c0_mode1_tail_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra mode : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hmode1 : (mode &&& 3#32) = 1#32) (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x570#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0 - 64#32)
    (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeMem : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode)
    (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨trD, cD, hcmD, hblkD, hpcD, htrD, hnpD, h2D, h15D, h13D, hfrD⟩ :=
    c0_mode_disp_exec c0 im0 sp0 mode 1#32 hmode1 hpc hnt hnp hld h2 hspLo hsp4 hspHi hmodeMem
  have hbr2 := coreIoExec_branch_tgt 0 0x578 0 .x15 .x13 16 4 0x588#32 0x57c#32
    cert_c0ModeBr2 (by decide) (by decide) (by decide) cD im0 hpcD htrD hnpD hld
  have hcond2 : branchCond 0 (getSReg cD .x15) (getSReg cD .x13) = false := by
    rw [h15D, h13D]
    decide
  let cA0 := { cD with pc := 0x57c#32 }
  have hbr2' : CoreIoExec 0 [(0x578#32, .pure)] (fun c im => c = cD ∧ im = im0)
      (fun c im => c = cA0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond2, cA0] using hbr2
  obtain ⟨cA, trA, hcmA, hblkA, hpcA, htrA, hnpA, hfrA⟩ :=
    run_blk (P := fun s => ∀ r, regNotIn r [.x13] = true → getSReg s r = getSReg cA0 r)
      (pops := []) (popsF := []) (cm := [.evSet 0x40#24]) (pc' := 0x582#32) cert_c0ModeAck
      (c0 := cA0) rfl htrD hnpD hld ⟨trivial, trivial, trivial⟩ (by decide) (by
        apply ev_addi (v := 0x40#32) (gr_x0 _) (by decide)
        apply ev_evset (by sreg) (by decide)
        apply ev_done
        exact fun r hr => by sframe hr)
  have hbr0 := coreIoExec_branch_tgt 0 0x582 0 .x15 .x0 (-1110) 4 0x12c#32 0x586#32
    cert_c0ModeBr0 (by decide) (by decide) (by decide) cA im0 hpcA htrA hnpA hld
  have hcond0 : branchCond 0 (getSReg cA .x15) (getSReg cA .x0) = false := by
    rw [hfrA .x15 rfl, getSReg_with_pc, h15D]
    rfl
  let cJ0 := { cA with pc := 0x586#32 }
  have hbr0' : CoreIoExec 0 [(0x582#32, .pure)] (fun c im => c = cA ∧ im = im0)
      (fun c im => c = cJ0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond0, cJ0] using hbr0
  have hjmp1 := coreIoExec_jal_tgt 0 0x586 .x0 298 2 0x6b0#32 0x588#32 cert_c0ModeJmp1
    (by decide) (by decide) (by decide) cJ0 im0 rfl htrA hnpA hld
  let cM := { cJ0 with pc := 0x6b0#32 }
  have hgetM : ∀ r, regNotIn r [.x2, .x13, .x15] = true → getSReg cM r = getSReg c0 r := fun r hr =>
    by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨hr2, hr13, hr15⟩
    exact (getSReg_with_pc ..).trans ((getSReg_with_pc ..).trans
      ((hfrA r (by simp [regNotIn, hr13])).trans ((getSReg_with_pc ..).trans
        (hfrD r (by simp [regNotIn, hr2, hr13, hr15])))))
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩ :=
    c0_mul3_body_exec cM im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc hlt2p
      rfl htrA hnpA hld
      ((getSReg_with_pc ..).trans ((getSReg_with_pc ..).trans ((hfrA .x2 rfl).trans
        ((getSReg_with_pc ..).trans h2D))))
      ((hgetM .x1 rfl).trans h1) hraEven ((hgetM .x10 rfl).trans h10)
      ((hgetM .x8 rfl).trans h8) ((hgetM .x9 rfl).trans h9) ((hgetM .x3 rfl).trans h3)
      ((hgetM .x4 rfl).trans h4) ((hgetM .x26 rfl).trans h26) ((hgetM .x27 rfl).trans h27)
      ((hgetM .x11 rfl).trans h11) ((hgetM .x12 rfl).trans h12) ((hgetM .x14 rfl).trans h14)
      hdLo hd4 hdHi
  exact ⟨_, c1, im1,
    by simp only [commProj_append, hcmD, hcmA, hcmB, commProj, BioIoOp.isComm,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil],
    ct (ct (ct (ct (ct hblkD hbr2') hblkA) hbr0') hjmp1) hexB,
    hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩

private theorem c0_mode2_tail_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra mode : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32) (vs : L32)
    (hvLen : vs.length = 8) (hvLt : words32Nat vs < p256)
    (hmode2 : (mode &&& 3#32) = 2#32) (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = 0x570#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (h2 : getSReg c0 .x2 = sp0 - 64#32)
    (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeMem : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode)
    (h1 : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256)
          (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨trD, cD, hcmD, hblkD, hpcD, htrD, hnpD, h2D, h15D, h13D, hfrD⟩ :=
    c0_mode_disp_exec c0 im0 sp0 mode 2#32 hmode2 hpc hnt hnp hld h2 hspLo hsp4 hspHi hmodeMem
  have hbr2 := coreIoExec_branch_tgt 0 0x578 0 .x15 .x13 16 4 0x588#32 0x57c#32
    cert_c0ModeBr2 (by decide) (by decide) (by decide) cD im0 hpcD htrD hnpD hld
  have hcond2 : branchCond 0 (getSReg cD .x15) (getSReg cD .x13) = true := by
    rw [h15D, h13D]
    decide
  let cS := { cD with pc := 0x588#32 }
  have hbr2' : CoreIoExec 0 [(0x578#32, .pure)] (fun c im => c = cD ∧ im = im0)
      (fun c im => c = cS ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcond2, cS] using hbr2
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩ :=
    c0_subfifo_body_exec cS im0 dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt hc hlt2p
      rfl htrD hnpD hld ((getSReg_with_pc ..).trans h2D)
      ((getSReg_with_pc ..).trans ((hfrD .x1 rfl).trans h1)) hraEven
      ((getSReg_with_pc ..).trans ((hfrD .x10 rfl).trans h10))
      ((getSReg_with_pc ..).trans ((hfrD .x8 rfl).trans h8))
      ((getSReg_with_pc ..).trans ((hfrD .x9 rfl).trans h9))
      ((getSReg_with_pc ..).trans ((hfrD .x3 rfl).trans h3))
      ((getSReg_with_pc ..).trans ((hfrD .x4 rfl).trans h4))
      ((getSReg_with_pc ..).trans ((hfrD .x26 rfl).trans h26))
      ((getSReg_with_pc ..).trans ((hfrD .x27 rfl).trans h27))
      ((getSReg_with_pc ..).trans ((hfrD .x11 rfl).trans h11))
      ((getSReg_with_pc ..).trans ((hfrD .x12 rfl).trans h12))
      ((getSReg_with_pc ..).trans ((hfrD .x14 rfl).trans h14)) hdLo hd4 hdHi
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_append, hcmD, hcmB]; rfl,
    ct (ct hblkD hbr2') hexB, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h1_1, h2_1⟩

private theorem c0m_readWords_take3 {im : Imem} {ptr : W32} {ws : L32}
    (hHi : ptr.toNat + 32 ≤ 0x1000) (hRd : readWords im ptr 8 = ws) :
    readWords im ptr 3 = ws.take 3 := by
  have h := LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.readWords_append im ptr 3 5
    hHi
  rw [hRd] at h
  have h' := congrArg (List.take 3) h
  simpa [List.take_append_of_le_length,
    LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.readWords_length] using h'.symm

private theorem c0_nodisp_enter_exec (pc : Nat) (imm : Int64) (mode : W32) (jOff : Int64)
    (hcertI : decodeMegaBlock 0 pc 1 = some [(pc, .imm .addi .x5 .x0 imm, 2)])
    (hcertJ : checkJalAt 0 (pc + 2) .x0 jOff 2 = true)
    (hm : imm.toBitVec.setWidth 32 = mode)
    (hpc2 : w32 pc + 2#32 = w32 (pc + 2))
    (hjTgt : w32 (pc + 2) + jOff.toBitVec.setWidth 32 = w32 (masterBodyBase true))
    (hjRet : w32 (pc + 2) + 2#32 = w32 (pc + 4))
    (hjEv : w32 (masterBodyBase true) &&& ~~~1#32 = w32 (masterBodyBase true))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) :
    ∃ tr cJ,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) ∧
      cJ.pc = w32 (masterBodyBase true) ∧ cJ.trapped = false ∧ cJ.pendingWb = none ∧
      getSReg cJ .x5 = mode ∧
      ∀ r, regNotIn r [.x5] = true → getSReg cJ r = getSReg c0 r := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x5 .x0 imm, 2)]
  obtain ⟨c1, tr1, hev1, hcm1, h5_1, hfr1⟩ :
      EvBlk ops c0 im0 [] [] [] (fun s => getSReg s .x5 = mode ∧
        ∀ r, regNotIn r [.x5] = true → getSReg s r = getSReg c0 r) := by
    dsimp only [ops]
    apply ev_addi (v := mode) (gr_x0 _) (by rw [BitVec.zero_add, hm])
    apply ev_done
    exact ⟨by sreg, fun r hr => by sframe hr⟩
  have hblk0 := coreIoExec_of_megaBlock_x13 0 1 pc ops hcertI rfl c0 im0 []
    hpc hnt hnp hld ⟨trivial, trivial⟩
  have hpc1 := evalMegaBlock_pc ops c0 im0 []
  have htr1 := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnp1 := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hev1] at hblk0 hpc1 htr1 hnp1
  dsimp only at hblk0 hpc1 htr1 hnp1
  have hpc1' : c1.pc = w32 (pc + 2) := by
    rw [hpc1, hpc]
    exact hpc2
  let cJ := { c1 with pc := w32 (masterBodyBase true) }
  have hjmp : CoreIoExec 0 [(w32 (pc + 2), .pure)]
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pc + 2) .x0 jOff 2 (w32 (masterBodyBase true)) (w32 (pc + 4))
      hcertJ hjRet hjTgt hjEv (setSReg c1 .x13 v) im0
      (by simp only [setSReg_pc, hpc1']) (by simp only [setSReg_trapped, htr1])
      (by simp only [setSReg_pendingWb, hnp1]) hld
    exact h1.conseq (fun _ _ h => h)
      (fun c im h => ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]⟩, h.2.1⟩)
  exact ⟨_, cJ, by rw [commProj_append, hcm1]; rfl, hblk0.trans hjmp, rfl, htr1, hnp1,
    (getSReg_with_pc ..).trans h5_1, fun r hr => (getSReg_with_pc ..).trans (hfr1 r hr)⟩

theorem c0_fe_mul_2c_nodisp_mul3_master_lo3_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x204#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * montMul (words32Nat as) (words32Nat bs)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trE, cJ, hcmE, hexE, hpcJ, htrJ, hnpJ, h5J, hfrJ⟩ :=
    c0_nodisp_enter_exec 0x204 1 1#32 62 cert_c0NodispMul3 cert_c0NodispMul3Jmp
      (by decide) (by decide) (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_lo3_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 1#32 as bs haLen hbLen haLt hbLt
      hpcJ htrJ hnpJ hld ((hfrJ .x2 rfl).trans hsp) ((hfrJ .x1 rfl).trans hra)
      ((hfrJ .x10 rfl).trans ha0) ((hfrJ .x11 rfl).trans ha1) ((hfrJ .x12 rfl).trans ha2) h5J
      hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode1_tail_exec cM imM dstPtr sp0 ra 1#32 u0 u1 u2 u3 u4 u5 u6 u7 carry
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by lia) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  have h3mod : (3 * (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256)) % p256 =
      (3 * montMul (words32Nat as) (words32Nat bs)) % p256 := by
    have hmLt : montMul (words32Nat as) (words32Nat bs) < p256 := by
      unfold montMul
      exact Nat.mod_lt _ (by decide)
    rw [Nat.mul_mod 3, hmod, Nat.mul_mod 3 (montMul _ _), Nat.mod_eq_of_lt hmLt]
  rw [h3mod] at hrdT
  refine ⟨_, c1, im1, ?_, ct (hexE.trans hexM) hexT, hpc1, hnt1, hnp1, hld1,
    fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut), hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, hcmE, hcmM, hcmT,
    ite_eq_right (by decide : ¬ ((1#32 &&& 4#32 : W32) ≠ 0#32))]
  simp only [masterFid, ↓reduceIte, List.nil_append]

theorem c0_fe_mul_2c_nodisp_mul3_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x204#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        ((3 * montMul (words32Nat as) (words32Nat bs)) % p256) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    c0_fe_mul_2c_nodisp_mul3_master_lo3_exec c0 im0 dstPtr aPtr bPtr sp0 ra as bs haLen hbLen
      haLt hbLt hpc hnt hnp hld hsp hra hraEven ha0 ha1 ha2 hspLo hsp4 hspHi hdLo hd4 hdHi
      ha4 (by lia) (c0m_readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

theorem c0_fe_mul_2c_nodisp_subfifo_master_lo3_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x208#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trE, cJ, hcmE, hexE, hpcJ, htrJ, hnpJ, h5J, hfrJ⟩ :=
    c0_nodisp_enter_exec 0x208 2 2#32 58 cert_c0NodispSubfifo cert_c0NodispSubfifoJmp
      (by decide) (by decide) (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_lo3_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 2#32 as bs haLen hbLen haLt hbLt
      hpcJ htrJ hnpJ hld ((hfrJ .x2 rfl).trans hsp) ((hfrJ .x1 rfl).trans hra)
      ((hfrJ .x10 rfl).trans ha0) ((hfrJ .x11 rfl).trans ha1) ((hfrJ .x12 rfl).trans ha2) h5J
      hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode2_tail_exec cM imM dstPtr sp0 ra 2#32 u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by lia) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_, ct (hexE.trans hexM) hexT, hpc1, hnt1, hnp1, hld1,
    fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut), hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, hcmE, hcmM, hcmT,
    ite_eq_right (by decide : ¬ ((2#32 &&& 4#32 : W32) ≠ 0#32))]
  simp only [masterFid, ↓reduceIte, List.nil_append, List.append_assoc]

theorem c0_fe_mul_2c_nodisp_subfifo_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x208#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    c0_fe_mul_2c_nodisp_subfifo_master_lo3_exec c0 im0 dstPtr aPtr bPtr sp0 ra as bs vs haLen
      hbLen hvLen haLt hbLt hvLt hpc hnt hnp hld hsp hra hraEven ha0 ha1 ha2 hspLo hsp4 hspHi
      hdLo hd4 hdHi ha4 (by lia) (c0m_readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

theorem c0_fe_mul_2c_disp_subfifo_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x20c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 0) ++
        [.evWait 0x80#32, .evClr 0x80#24] ++
        H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h5D, hfrD⟩ :=
    masterDisp_exec true 0x20c 6 cert_c0DispSubA cert_c0DispSubB c0 im0 aPtr bPtr as bs
      haLen hbLen hpc hnt hnp hld ha1 ha2 ha4 haHi haRead hb4 hbHi hbRead
  obtain ⟨cN, trN, hcmN, hblkN, hpcN, htrN, hnpN, hgetN⟩ :=
    run_blk (P := fun s => ∀ r, getSReg s r = getSReg cD r)
      (pops := []) (popsF := []) (cm := []) (pc' := w32 (masterBodyBase true)) cert_c0DispSubNop
      hpcD hntD hnpD hld ⟨trivial, trivial⟩ (by decide) (by
        apply ev_nop
        apply ev_done
        exact fun r => gr_pc _ _ _)
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_exec true cN im0 dstPtr aPtr bPtr sp0 ra 6#32 as bs haLen hbLen haLt hbLt
      hpcN htrN hnpN hld
      ((hgetN .x2).trans ((hfrD .x2 (by decide) (by decide)).trans hsp))
      ((hgetN .x1).trans ((hfrD .x1 (by decide) (by decide)).trans hra))
      ((hgetN .x10).trans ((hfrD .x10 (by decide) (by decide)).trans ha0))
      ((hgetN .x11).trans ((hfrD .x11 (by decide) (by decide)).trans ha1))
      ((hgetN .x12).trans ((hfrD .x12 (by decide) (by decide)).trans ha2))
      ((hgetN .x5).trans h5D) hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_mode2_tail_exec cM imM dstPtr sp0 ra 6#32 u0 u1 u2 u3 u4 u5 u6 u7 carry vs hvLen hvLt
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by lia) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_, ct (ct (ct hexD hblkN) hexM) hexT, hpc1, hnt1, hnp1, hld1,
    fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut), hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcmD, hcmN, hcmM, hcmT,
    ite_eq_left (by decide : (6#32 &&& 4#32 : W32) ≠ 0#32)]
  simp only [masterFid, masterWaitMask, ↓reduceIte,
    show BitVec.setWidth 32 (0x80#24 : BitVec 24) = 0x80#32 from rfl,
    List.append_nil, List.append_assoc]

theorem c0_mul_subfifo_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs vs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8) (hvLen : vs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256) (hvLt : words32Nat vs < p256)
    (hpc : c0.pc = 0x7ac#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 0) ++
        [.evWait 0x80#32, .evClr 0x80#24] ++
        H.map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8
        (fpSub (montMul (words32Nat as) (words32Nat bs)) (words32Nat vs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hjmp := coreIoExec_jal_tgt 0 0x7ac .x0 (-1440) 2 0x20c#32 0x7ae#32 cert_c0MulSubfifoJmp
    (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { c0 with pc := 0x20c#32 }
  obtain ⟨trM, c1, im1, hcmM, hexM, hrest⟩ :=
    c0_fe_mul_2c_disp_subfifo_master_exec cJ im0 dstPtr aPtr bPtr sp0 ra as bs vs
      haLen hbLen hvLen haLt hbLt hvLt rfl hnt hnp hld
      ((getSReg_with_pc ..).trans hsp) ((getSReg_with_pc ..).trans hra) hraEven
      ((getSReg_with_pc ..).trans ha0) ((getSReg_with_pc ..).trans ha1)
      ((getSReg_with_pc ..).trans ha2) hspLo hsp4 hspHi hdLo hd4 hdHi
      ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  exact ⟨_, c1, im1, by rw [commProj_append, hcmM]; rfl, ct hjmp hexM, hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
