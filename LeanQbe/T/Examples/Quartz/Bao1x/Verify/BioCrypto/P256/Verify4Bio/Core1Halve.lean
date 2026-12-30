/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2FieldSubrs

/-!
# Core 1 `fe_halve` (`P256.Verify4Bio.Core1Halve`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
     readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

noncomputable def c1HalveInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x188, .lw .x15 .x11 0, 4), (0x18c, .imm .andi .x5 .x15 1, 4),
   (0x190, .bin .sub .x5 .x0 .x5, 4), (0x194, .bin .add .x15 .x15 .x5, 4),
   (0x198, .bin .sltu .x6 .x15 .x5, 4), (0x19c, .imm .addi .x7 .x10 0, 4),
   (0x1a0, .imm .addi .x3 .x0 67, 4), (0x1a4, .imm .addi .x4 .x0 32, 4),
   (0x1a8, .imm .addi .x9 .x0 7, 4)]

noncomputable def c1HalveBodyOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x1ac, .imm .addi .x11 .x11 4, 4), (0x1b0, .imm .andi .x13 .x3 1, 4),
   (0x1b4, .bin .sub .x13 .x0 .x13, 4), (0x1b8, .imm .andi .x14 .x4 1, 4),
   (0x1bc, .bin .or .x13 .x13 .x14, 4), (0x1c0, .bin .and .x13 .x13 .x5, 4),
   (0x1c4, .lw .x14 .x11 0, 4)]

noncomputable def c1HalveBodyOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x1c8, .bin .add .x14 .x14 .x6, 4), (0x1cc, .bin .sltu .x8 .x14 .x6, 4),
   (0x1d0, .bin .add .x14 .x14 .x13, 4), (0x1d4, .bin .sltu .x6 .x14 .x13, 4),
   (0x1d8, .bin .add .x6 .x6 .x8, 4), (0x1dc, .imm .srli .x15 .x15 1, 4),
   (0x1e0, .imm .slli .x13 .x14 31, 4)]

noncomputable def c1HalveBodyOpsC : List (Nat × MegaMiniOp × Nat) :=
  [(0x1e4, .bin .or .x15 .x15 .x13, 4), (0x1e8, .sw .x15 .x7 0, 4),
   (0x1ec, .imm .addi .x15 .x14 0, 4), (0x1f0, .imm .srli .x3 .x3 1, 4),
   (0x1f4, .imm .srli .x4 .x4 1, 4), (0x1f8, .imm .addi .x7 .x7 4, 4),
   (0x1fc, .imm .addi .x9 .x9 (-1), 4)]

noncomputable def c1HalveBodyOps : List (Nat × MegaMiniOp × Nat) :=
  c1HalveBodyOpsA ++ c1HalveBodyOpsB ++ c1HalveBodyOpsC

noncomputable def c1HalveEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x204, .imm .srli .x15 .x15 1, 4), (0x208, .imm .slli .x6 .x6 31, 4),
   (0x20c, .bin .or .x15 .x15 .x6, 4), (0x210, .sw .x15 .x7 0, 4)]

theorem cert_c1HalveInit : decodeMegaBlock 1 0x188 9 = some c1HalveInitOps := by decide
private theorem cert_c1HalveBodyA : decodeMegaBlock 1 0x1ac 7 = some c1HalveBodyOpsA := by decide
private theorem cert_c1HalveBodyB : decodeMegaBlock 1 0x1c8 7 = some c1HalveBodyOpsB := by decide
private theorem cert_c1HalveBodyC : decodeMegaBlock 1 0x1e4 7 = some c1HalveBodyOpsC := by decide
theorem cert_c1HalveBr : checkBranchAt 1 0x200 1 .x9 .x0 (-84) 4 = true := by decide
theorem cert_c1HalveEpi : decodeMegaBlock 1 0x204 4 = some c1HalveEpiOps := by decide
theorem cert_c1HalveRet : checkJalrAt 1 0x214 .x1 = true := by decide

private theorem cert_halve_p256 :
    words32Nat (List.ofFn (fun i : Fin 7 =>
      ((0#32 - ((67#32 >>> i.1) &&& 1#32)) ||| ((32#32 >>> i.1) &&& 1#32)) &&& 0xffffffff#32)) =
    p256 / 2 ^ 32 := by decide
private theorem cert_halve_zero :
    words32Nat (List.ofFn (fun i : Fin 7 =>
      ((0#32 - ((67#32 >>> i.1) &&& 1#32)) ||| ((32#32 >>> i.1) &&& 1#32)) &&& 0#32)) = 0 := by
  decide
private theorem cert_p256_split : p256 = (2 ^ 32 - 1) + 2 ^ 32 * (p256 / 2 ^ 32) := by decide

/-! ## 1. Continuation Step Kit -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private def isPureOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop => true
  | _ => false
private theorem pre_pure {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isPureOp p.2.1) = true) : ∀ c im pops, MegaBlockPre 1 ops c im pops := by
  induction ops with
  | nil =>
    intro _ _ _
    trivial
  | cons hd tl ih =>
    intro c im pops
    rcases hd with ⟨_, op, _⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | bin _ _ _ _ | imm _ _ _ _ | nop => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1
private theorem pre_bin_skip {pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_imm_skip {pc sz iop rd rs1 imm rest c im pops}
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops := by
  have h := hrest (evalMegaImmOp c.pc iop (getSReg c rs1) imm)
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 1 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 1 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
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
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = [] ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) : EvBlk [] c im im P :=
  ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_and {pc sz rd rs1 rs2 rest c im imF P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 &&& v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .bin .and rd rs1 rs2, sz) :: rest) c im imF P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_andi {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 &&& imm.toBitVec.setWidth 32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_srli {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 >>> imm.toBitVec.toNat) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_slli {pc sz rd rs1 imm rest c im imF P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 <<< imm.toBitVec.toNat) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF P := ev_imm h1 hv hrest
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32) (hv : getSReg c rs2 = v)
    (hrest : EvBlk rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 1 pc n = some ops) {c0 : CSt} {im0 imF : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hpre : MegaBlockPre 1 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 imF P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 1 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 1 n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 []
  have htrF := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

/-! ## 2. Arithmetic & Memory Helpers -/

private theorem halve_epi_imem_aux {im0 imL : Imem} {dstPtr out7 : W32} {outs : L32}
    (hd4 : dstPtr.toNat % 4 = 0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hagL : imemAgreeOutside im0 imL (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 7))
    (hrdL : readWords imL dstPtr 7 = outs) :
    let imF := imL.writeWord ((dstPtr + 28#32).extractLsb' 2 10) out7
    imemAgreeOutside im0 imF (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
    readWords imF dstPtr 8 = outs ++ [out7] := by
  dsimp only
  let imF := imL.writeWord ((dstPtr + 28#32).extractLsb' 2 10) out7
  have h28 : (dstPtr + 28#32).toNat = dstPtr.toNat + 28 := w32_add_nat_eq dstPtr 28 (by lia)
  have hagE : imemAgreeOutside imL imF (dstPtr.toNat / 4 + 7) (dstPtr.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
  refine ⟨imemAgreeOutside_trans
    (imemAgreeOutside_mono hagL (Nat.le_refl _) (by lia))
    (imemAgreeOutside_mono hagE (by lia) (Nat.le_refl _)), ?_⟩
  have hsp := readWords_append imF dstPtr 7 1 hdHi
  have h7eq : readWords imF dstPtr 7 = outs := by
    rw [← hrdL]
    exact readWords_eq_of_agreeOutside hagE (by lia) hd4 (Or.inl (Nat.le_refl _))
  have h1eq : readWords imF (dstPtr + 28#32) 1 = [out7] := by
    rw [readWords_cons imF (dstPtr + 28#32) 0 (by lia)]
    simp [readWords, imF, WordMem.readWord_writeWord_same]
  rw [hsp, h7eq, h1eq]

private theorem nat_or_pow31_eq_add {a : Nat} (hlt : a < 2 ^ 31) : a ||| 2 ^ 31 = a + 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < 31
  · rw [decide_eq_false (by lia), Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 31 = 2 ^ (31 - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by lia)]
    have hev : 2 ^ (31 - i) % 2 = 0 := by
      have : 31 - i = (30 - i) + 1 := by lia
      rw [this, Nat.pow_succ]
      lia
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.and_comm 1, Nat.and_comm 1,
      Nat.and_one_is_mod, Nat.and_one_is_mod, show (a / 2 ^ i + 2 ^ (31 - i)) % 2 =
        (a / 2 ^ i) % 2 by lia]
  · by_cases heq : i = 31
    · subst heq
      rw [Nat.testBit_lt_two_pow hlt, decide_eq_true rfl]
      simp only [Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show (a + 2 ^ 31) / 2 ^ 31 = 1 by lia]
      decide
    · have : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by lia)
      have : 2 ^ 31 + 2 ^ 31 = 2 ^ 32 := by decide
      rw [decide_eq_false (by lia), Nat.testBit_lt_two_pow (by lia),
        Nat.testBit_lt_two_pow (by lia)]
      rfl

private theorem halve_shift_exact (prev next : W32) :
    let out := (prev >>> 1) ||| (next <<< 31)
    2 * out.toNat + prev.toNat % 2 = prev.toNat + (next.toNat % 2) * 2 ^ 32 := by
  have hp := prev.isLt
  have hshr : (prev >>> 1).toNat = prev.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshl : (next <<< 31).toNat = (next.toNat % 2) * 2 ^ 31 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    lia
  have hor : ((prev >>> 1) ||| (next <<< 31)).toNat = (prev >>> 1).toNat + (next <<< 31).toNat := by
    rw [BitVec.toNat_or, hshr, hshl]
    rcases (by lia : next.toNat % 2 = 0 ∨ next.toNat % 2 = 1) with h0 | h1
    · rw [h0]
      simp
    · rw [h1, Nat.one_mul]
      exact nat_or_pow31_eq_add (by lia)
  dsimp only
  rw [hor, hshr, hshl]
  lia

private theorem halve_add_exact (pW ai cin : W32) (hcin : cin = 0#32 ∨ cin = 1#32) :
    let s1 := ai + cin
    let c1v : W32 := if s1.ult cin then 1#32 else 0#32
    let next := s1 + pW
    let c2v : W32 := if next.ult pW then 1#32 else 0#32
    (c2v + c1v = 0#32 ∨ c2v + c1v = 1#32) ∧
    next.toNat + (c2v + c1v).toNat * 2 ^ 32 = pW.toNat + ai.toNat + cin.toNat := by
  have hadd := addLimb_exact pW ai cin hcin
  dsimp only at hadd ⊢
  have hcomm : pW + (ai + cin) = (ai + cin) + pW := BitVec.add_comm _ _
  have hcommU : (pW + (ai + cin)).ult (ai + cin) = ((ai + cin) + pW).ult pW := by
    have hx := bv32_add_carry pW (ai + cin)
    have hy := bv32_add_carry (ai + cin) pW
    rw [hcomm] at hx ⊢
    cases ha : ((ai + cin) + pW).ult (ai + cin) <;> cases hb : ((ai + cin) + pW).ult pW <;>
      simp [ha, hb] at hx hy ⊢ <;> lia
  rwa [hcommU, hcomm] at hadd

private theorem halve_step_alg (P out prev next prevF cinF cin ai pW restSum pRest outsSum c12 :
    Nat)
    (hsh : 2 * out + prev % 2 = prev + next % 2 * 2 ^ 32)
    (hadd : next + c12 * 2 ^ 32 = pW + ai + cin)
    (hih : 2 * outsSum + next % 2 + P * (prevF + cinF * 2 ^ 32) =
      next + P * (prevF % 2) + 2 ^ 32 * (c12 + restSum + pRest)) :
    2 * (out + 2 ^ 32 * outsSum) + prev % 2 + 2 ^ 32 * P * (prevF + cinF * 2 ^ 32) =
      prev + 2 ^ 32 * P * (prevF % 2) +
        2 ^ 32 * (cin + (ai + 2 ^ 32 * restSum) + (pW + 2 ^ 32 * pRest)) := by
  have := congrArg (2 ^ 32 * ·) hih
  grind

private theorem halve_base_alg (out prev next cin ai pW c12 : Nat)
    (hsh : 2 * out + prev % 2 = prev + next % 2 * 2 ^ 32)
    (hadd : next + c12 * 2 ^ 32 = pW + ai + cin) :
    2 * out + prev % 2 + 2 ^ 32 * (next + c12 * 2 ^ 32) =
      prev + 2 ^ 32 * (next % 2) + 2 ^ 32 * (cin + ai + pW) := by
  grind

private theorem halve_final_alg (outsSum out7 prevF cinF s0 c0h a0 restSum odd pHi : Nat)
    (hs0 : s0 + c0h * 2 ^ 32 = a0 + odd * (2 ^ 32 - 1))
    (hsh7 : 2 * out7 + prevF % 2 = prevF + cinF * 2 ^ 32)
    (hme : 2 * outsSum + 0 + 2 ^ 224 * (prevF + cinF * 2 ^ 32) =
      s0 + 2 ^ 224 * (prevF % 2) + 2 ^ 32 * (c0h + restSum + odd * pHi)) :
    2 * (outsSum + 2 ^ 224 * out7) =
      a0 + 2 ^ 32 * restSum + odd * ((2 ^ 32 - 1) + 2 ^ 32 * pHi) := by
  grind

/-! ## 3. Core 1 `fe_halve` (`0x0188` → `ret` at `0x0214`) -/

private theorem c1HalveBody_exec (c0 : CSt) (im0 : Imem)
    (aPtr dstPtr mask prev cin gp tp ai : W32) (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hpc : c0.pc = 0x1ac#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h11 : getSReg c0 .x11 = aPtr) (h7 : getSReg c0 .x7 = dstPtr)
    (h5 : getSReg c0 .x5 = mask) (h15 : getSReg c0 .x15 = prev) (h6 : getSReg c0 .x6 = cin)
    (h3 : getSReg c0 .x3 = gp) (h4 : getSReg c0 .x4 = tp) (h9 : getSReg c0 .x9 = w32 k)
    (haLoc : isLocalWordAddr (aPtr + 4#32))
    (haVal : im0.readWord ((aPtr + 4#32).extractLsb' 2 10) = ai)
    (hdStk : isMegaStackWordAddr 1 dstPtr) :
    let pWord := ((0#32 - (gp &&& 1#32)) ||| (tp &&& 1#32)) &&& mask
    let s1 := ai + cin
    let c1v : W32 := if s1.ult cin then 1#32 else 0#32
    let next := s1 + pWord
    let c2v : W32 := if next.ult pWord then 1#32 else 0#32
    let out := (prev >>> 1) ||| (next <<< 31)
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) out
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x200#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x11 = aPtr + 4#32 ∧ getSReg c1 .x7 = dstPtr + 4#32 ∧
      getSReg c1 .x5 = mask ∧ getSReg c1 .x15 = next ∧ getSReg c1 .x6 = c2v + c1v ∧
      getSReg c1 .x3 = gp >>> 1 ∧ getSReg c1 .x4 = tp >>> 1 ∧
      getSReg c1 .x9 = w32 (k - 1) ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  dsimp only
  obtain ⟨pWord, hpWord⟩ : ∃ v : W32, ((0#32 - (gp &&& 1#32)) ||| (tp &&& 1#32)) &&& mask = v :=
    ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v : W32, ai + cin = v := ⟨_, rfl⟩
  obtain ⟨c1v, hc1v⟩ : ∃ v : W32, (if s1.ult cin then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨next, hnext⟩ : ∃ v : W32, s1 + pWord = v := ⟨_, rfl⟩
  obtain ⟨c2v, hc2v⟩ : ∃ v : W32, (if next.ult pWord then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨out, hout⟩ : ∃ v : W32, (prev >>> 1) ||| (next <<< 31) = v := ⟨_, rfl⟩
  obtain ⟨cA, trA, hcmA, hblkA, hpcA, htrA, hnpA, h11A, h13A, h14A, h7A, h5A, h15A, h6A, h3A,
    h4A, h9A, h1A, h2A⟩ :=
    run_blk (P := fun s =>
        getSReg s .x11 = aPtr + 4#32 ∧ getSReg s .x13 = pWord ∧ getSReg s .x14 = ai ∧
        getSReg s .x7 = dstPtr ∧ getSReg s .x5 = mask ∧ getSReg s .x15 = prev ∧
        getSReg s .x6 = cin ∧ getSReg s .x3 = gp ∧ getSReg s .x4 = tp ∧
        getSReg s .x9 = w32 k ∧ getSReg s .x1 = getSReg c0 .x1 ∧ getSReg s .x2 = getSReg c0 .x2)
      (imF := im0) (pc' := 0x1c8#32) cert_c1HalveBodyA hpc hnt hnp hld
      (pre_addi h11 (by rw [i64w 4 4#32]) (pre_imm_skip fun _ => pre_bin_skip fun _ =>
        pre_imm_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact haLoc) fun _ => trivial))
      (by decide) (by
        dsimp only [c1HalveBodyOpsA]
        apply ev_addi h11 (by rw [i64w 4 4#32])
        apply ev_andi (by sreg) (by rw [i64w 1 1#32])
        apply ev_sub (gr_x0 _) (by sreg)
        apply ev_andi (by sreg) (by rw [i64w 1 1#32])
        apply ev_or (by sreg) (by sreg)
        apply ev_and (by sreg) (by sreg) hpWord
        apply ev_lw (v := ai) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact haVal)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
          by sreg, by sreg, by sreg⟩)
  obtain ⟨cB, trB, hcmB, hblkB, hpcB, htrB, hnpB, h11B, h14B, h6B, h15B, h13B, h7B, h5B, h3B,
    h4B, h9B, h1B, h2B⟩ :=
    run_blk (P := fun s =>
        getSReg s .x11 = aPtr + 4#32 ∧ getSReg s .x14 = next ∧ getSReg s .x6 = c2v + c1v ∧
        getSReg s .x15 = prev >>> 1 ∧ getSReg s .x13 = next <<< 31 ∧ getSReg s .x7 = dstPtr ∧
        getSReg s .x5 = mask ∧ getSReg s .x3 = gp ∧ getSReg s .x4 = tp ∧
        getSReg s .x9 = w32 k ∧ getSReg s .x1 = getSReg c0 .x1 ∧ getSReg s .x2 = getSReg c0 .x2)
      (imF := im0) (pc' := 0x1e4#32) cert_c1HalveBodyB hpcA htrA hnpA hld
      (pre_pure rfl _ _ _) (by decide) (by
        dsimp only [c1HalveBodyOpsB]
        apply ev_add h14A h6A hs1
        apply ev_sltu (by sreg) (by sreg) hc1v
        apply ev_add (by sreg) (by sreg) hnext
        apply ev_sltu (by sreg) (by sreg) hc2v
        apply ev_add (by sreg) (by sreg)
        apply ev_srli (by sreg) rfl
        apply ev_slli (by sreg) rfl
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
          by sreg, by sreg, by sreg⟩)
  let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) out
  obtain ⟨cC, trC, hcmC, hblkC, hpcC, htrC, hnpC, hregC⟩ :=
    run_blk (P := fun s =>
        getSReg s .x11 = aPtr + 4#32 ∧ getSReg s .x7 = dstPtr + 4#32 ∧ getSReg s .x5 = mask ∧
        getSReg s .x15 = next ∧ getSReg s .x6 = c2v + c1v ∧ getSReg s .x3 = gp >>> 1 ∧
        getSReg s .x4 = tp >>> 1 ∧ getSReg s .x9 = w32 (k - 1) ∧
        getSReg s .x1 = getSReg c0 .x1 ∧ getSReg s .x2 = getSReg c0 .x2)
      (imF := im1) (pc' := 0x200#32) cert_c1HalveBodyC hpcB htrB hnpB hld
      (pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hdStk) fun _ =>
        pre_pure rfl _ _ _)
      (by decide) (by
        dsimp only [c1HalveBodyOpsC]
        apply ev_or h15B h13B hout
        apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
        apply ev_addi (by sreg) (by rw [i64w 0 0#32, BitVec.add_zero])
        apply ev_srli (by sreg) rfl
        apply ev_srli (by sreg) rfl
        apply ev_addi (by sreg) (by rw [i64w 4 4#32])
        apply ev_addi (by sreg) (bv32_add_neg1 k hk1 (by lia))
        rw [BitVec.add_zero]
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
          by sreg⟩)
  have hrun := (hblkA.trans (hblkB.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkC.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  rw [hpWord, hs1, hc1v, hnext, hc2v, hout]
  exact ⟨_, cC, by rw [commProj_append, commProj_append, hcmA, hcmB, hcmC]; rfl, hrun,
    hpcC, htrC, hnpC, megaImemLoaded_writeWord_stack hld hdStk, hregC⟩

private theorem c1_halve_loop_exec (c0 : CSt) (im0 : Imem)
    (aPtr dstPtr mask prev cin gp tp : W32) (as : L32)
    (h1 : 1 ≤ as.length) (h7 : as.length ≤ 7)
    (hpc : c0.pc = 0x1ac#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h11 : getSReg c0 .x11 = aPtr) (h7r : getSReg c0 .x7 = dstPtr)
    (h5 : getSReg c0 .x5 = mask) (h15 : getSReg c0 .x15 = prev) (h6 : getSReg c0 .x6 = cin)
    (h3 : getSReg c0 .x3 = gp) (h4 : getSReg c0 .x4 = tp)
    (h9 : getSReg c0 .x9 = w32 as.length)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 4 + 4 * as.length ≤ 0x1000)
    (haRead : readWords im0 (aPtr + 4#32) as.length = as)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 4 * as.length ≤ 0x1000)
    (hdisj : dstPtr.toNat + 4 * as.length ≤ aPtr.toNat + 4 ∨
      aPtr.toNat + 4 + 4 * as.length ≤ dstPtr.toNat ∨ dstPtr = aPtr) :
    ∃ tr c1 im1 outs prevF cinF,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x204#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + as.length) ∧
      outs.length = as.length ∧ readWords im1 dstPtr as.length = outs ∧
      getSReg c1 .x7 = dstPtr + w32 (4 * as.length) ∧
      getSReg c1 .x15 = prevF ∧ getSReg c1 .x6 = cinF ∧
      getSReg c1 .x1 = getSReg c0 .x1 ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧
      ((cin = 0#32 ∨ cin = 1#32) →
        (cinF = 0#32 ∨ cinF = 1#32) ∧
        2 * words32Nat outs + prev.toNat % 2 + 2 ^ (32 * as.length) *
          (prevF.toNat + cinF.toNat * 2 ^ 32) =
          prev.toNat + 2 ^ (32 * as.length) * (prevF.toNat % 2) + 2 ^ 32 *
            (cin.toNat + words32Nat as +
            words32Nat (List.ofFn (fun i : Fin as.length =>
              ((0#32 - ((gp >>> i.1) &&& 1#32)) ||| ((tp >>> i.1) &&& 1#32)) &&& mask)))) := by
  induction as generalizing c0 im0 aPtr dstPtr prev cin gp tp with
  | nil => cases h1
  | cons ai rest ih =>
    simp only [List.length_cons] at h1 h7 h9 haHi haRead hdHi hdisj
    have ha4Nat : (aPtr + 4#32).toNat = aPtr.toNat + 4 := w32_add_nat_eq aPtr 4 (by lia)
    rw [readWords_cons im0 (aPtr + 4#32) rest.length (by lia)] at haRead
    injection haRead with haiVal hrestRead
    obtain ⟨trB, cB, hcmB, hexB, hpcB, hntB, hnpB, hld1, h11B, h7B, h5B, h15B, h6B, h3B, h4B, h9B,
      h1B, h2B⟩ :=
      c1HalveBody_exec c0 im0 aPtr dstPtr mask prev cin gp tp ai (rest.length + 1) (by lia) h7
        hpc hnt hnp hld h11 h7r h5 h15 h6 h3 h4 h9 ⟨by lia, by lia⟩ haiVal
        ⟨hdLo, by lia, hd4⟩
    let pW := ((0#32 - (gp &&& 1#32)) ||| (tp &&& 1#32)) &&& mask
    let s1 := ai + cin
    let c1v : W32 := if s1.ult cin then 1#32 else 0#32
    let next := s1 + pW
    let c2v : W32 := if next.ult pW then 1#32 else 0#32
    let out := (prev >>> 1) ||| (next <<< 31)
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) out
    have hag1 : imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    have hbr := coreIoExec_branch_tgt 1 0x200 1 .x9 .x0 (-84) 4 0x1ac#32 0x204#32 cert_c1HalveBr
      (by decide) (by decide) (by decide) cB im1 hpcB hntB hnpB hld1
    have hrun1 := hexB.trans (hbr.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have hsh := halve_shift_exact prev next
    dsimp only at hsh
    cases rest with
    | nil =>
      have hcond : branchCond 1 (getSReg cB .x9) (getSReg cB .x0) = false := by
        rw [h9B]
        change (w32 (0 + 1 - 1) != 0#32) = false
        decide
      refine ⟨trB ++ [(0x200#32, .pure)], { cB with pc := 0x204#32 }, im1, [out], next, c2v + c1v,
        by rw [commProj_append, hcmB]; rfl, by simpa [hcond] using hrun1, rfl, hntB, hnpB, hld1,
        hag1, rfl,
        (by simp only [List.length_singleton]
            rw [readWords_cons im1 dstPtr 0 (by lia)]
            simp [readWords, im1, WordMem.readWord_writeWord_same]),
        by rw [getSReg_with_pc]; exact h7B, by rw [getSReg_with_pc]; exact h15B,
        by rw [getSReg_with_pc]; exact h6B, by rw [getSReg_with_pc]; exact h1B,
        by rw [getSReg_with_pc]; exact h2B, fun hcin => ?_⟩
      have hadd := halve_add_exact pW ai cin hcin
      dsimp only at hadd
      refine ⟨hadd.1, ?_⟩
      simp only [List.length_nil, words32Nat, List.ofFn_succ, List.ofFn_zero,
        Nat.mul_zero, Nat.add_zero]
      exact halve_base_alg out.toNat prev.toNat next.toNat cin.toNat ai.toNat pW.toNat
        (c2v + c1v).toNat hsh hadd.2
    | cons a2 rest2 =>
      simp only [List.length_cons] at h7 haHi hdHi hrestRead hdisj
      have hcond : branchCond 1 (getSReg cB .x9) (getSReg cB .x0) = true := by
        rw [h9B]
        change (w32 (rest2.length + 1) != 0#32) = true
        have hne : w32 (rest2.length + 1) ≠ 0#32 := by
          intro h0
          have := congrArg BitVec.toNat h0
          simp [BitVec.toNat_ofNat] at this
          lia
        simp [bne, beq_false_of_ne hne]
      let c1s := { cB with pc := if branchCond 1 (getSReg cB .x9) (getSReg cB .x0)
          then 0x1ac#32 else 0x204#32 }
      have hpc1s : c1s.pc = 0x1ac#32 := by simp [c1s, hcond]
      have hd4Nat : (dstPtr + 4#32).toNat = dstPtr.toNat + 4 := w32_add_nat_eq dstPtr 4 (by lia)
      have hrestRead1 : readWords im1 (aPtr + 4#32 + 4#32) (rest2.length + 1) = a2 :: rest2 := by
        rw [← hrestRead]
        have ha8 : (aPtr + 4#32 + 4#32).toNat = aPtr.toNat + 8 := by
          rw [w32_add_nat_eq (aPtr + 4#32) 4 (by rw [ha4Nat]; lia), ha4Nat]
        apply readWords_eq_of_agreeOutside hag1 (by rw [ha8]; lia) (by rw [ha8]; lia)
        rw [ha8]
        rcases hdisj with hA | hB | rfl
        · exact Or.inr (by lia)
        · exact Or.inl (by lia)
        · exact Or.inr (by lia)
      have hdisj2 : (dstPtr + 4#32).toNat + 4 * (rest2.length + 1) ≤ (aPtr + 4#32).toNat + 4 ∨
          (aPtr + 4#32).toNat + 4 + 4 * (rest2.length + 1) ≤ (dstPtr + 4#32).toNat ∨
          dstPtr + 4#32 = aPtr + 4#32 := by
        rcases hdisj with hA | hB | rfl
        · exact Or.inl (by rw [ha4Nat, hd4Nat]; lia)
        · exact Or.inr (Or.inl (by rw [ha4Nat, hd4Nat]; lia))
        · exact Or.inr (Or.inr rfl)
      obtain ⟨tr2, c2, im2, outs2, prevF, cinF, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2,
        houtsL, hrd2, h7_2, h15_2, h6_2, h1_2, h2_2, hmath2⟩ :=
        ih c1s im1 (aPtr + 4#32) (dstPtr + 4#32) next (c2v + c1v) (gp >>> 1) (tp >>> 1)
          (by simp) (by simp; lia) hpc1s hntB hnpB hld1
          (by rw [getSReg_with_pc]; exact h11B) (by rw [getSReg_with_pc]; exact h7B)
          (by rw [getSReg_with_pc]; exact h5B) (by rw [getSReg_with_pc]; exact h15B)
          (by rw [getSReg_with_pc]; exact h6B) (by rw [getSReg_with_pc]; exact h3B)
          (by rw [getSReg_with_pc]; exact h4B) (by rw [getSReg_with_pc, h9B]; simp)
          (by lia) (by simp; lia) (by simpa using hrestRead1)
          (by lia) (by lia) (by simp; lia) (by simpa using hdisj2)
      have hag12 : imemAgreeOutside im0 im2 (dstPtr.toNat / 4)
          (dstPtr.toNat / 4 + (rest2.length + 1 + 1)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by simp [hd4Nat]; lia))
      have hout0 : im2.readWord (dstPtr.extractLsb' 2 10) = out := by
        have hi : (dstPtr.extractLsb' 2 10).toNat < (dstPtr + 4#32).toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
          lia
        rw [hag2 _ (Or.inl hi)]
        exact WordMem.readWord_writeWord_same _ _ _
      have hrd12 : readWords im2 dstPtr (rest2.length + 1 + 1) = out :: outs2 := by
        rw [readWords_cons im2 dstPtr (rest2.length + 1) (by lia), hout0]
        simpa using congrArg (out :: ·) hrd2
      have hptr : dstPtr + 4#32 + w32 (4 * (rest2.length + 1)) =
          dstPtr + w32 (4 * (rest2.length + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      refine ⟨trB ++ [(0x200#32, .pure)] ++ tr2, c2, im2, out :: outs2, prevF, cinF,
        by
          rw [commProj_append, commProj_append, hcmB, hcm2]
          rfl,
        hrun1.trans (hex2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, hld2, hag12, by simpa using houtsL, hrd12,
        by simpa [hptr] using h7_2, h15_2, h6_2, h1_2.trans (by rw [getSReg_with_pc]; exact h1B),
        h2_2.trans (by rw [getSReg_with_pc]; exact h2B), fun hcin => ?_⟩
      have hadd := halve_add_exact pW ai cin hcin
      dsimp only at hadd
      obtain ⟨hcinF, hme2⟩ := hmath2 hadd.1
      refine ⟨hcinF, ?_⟩
      simp only [List.length_cons] at hme2 ⊢
      have hof : List.ofFn (fun i : Fin (rest2.length + 1 + 1) =>
          ((0#32 - ((gp >>> i.1) &&& 1#32)) ||| ((tp >>> i.1) &&& 1#32)) &&& mask) =
          pW :: List.ofFn (fun i : Fin (rest2.length + 1) =>
            ((0#32 - (((gp >>> 1) >>> i.1) &&& 1#32)) ||| (((tp >>> 1) >>> i.1) &&& 1#32)) &&&
              mask) := by
        rw [List.ofFn_succ]
        have hhd : ((0#32 - ((gp >>> 0) &&& 1#32)) ||| ((tp >>> 0) &&& 1#32)) &&& mask = pW := by
          simp [pW]
        have htl : (fun i : Fin (rest2.length + 1) =>
            ((0#32 - ((gp >>> (i.1 + 1)) &&& 1#32)) ||| ((tp >>> (i.1 + 1)) &&& 1#32)) &&& mask) =
            (fun i : Fin (rest2.length + 1) =>
              ((0#32 - (((gp >>> 1) >>> i.1) &&& 1#32)) ||| (((tp >>> 1) >>> i.1) &&& 1#32)) &&&
                mask) := by
          funext i
          have hshf : ∀ (x : W32), (x >>> 1) >>> i.1 = x >>> (i.1 + 1) := fun x => by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
              ← Nat.pow_add, Nat.add_comm 1 i.1]
          simp only [hshf]
        simp only [Fin.val_zero, Fin.val_succ, hhd, htl]
      rw [hof, words32Nat_cons, words32Nat_cons, words32Nat_cons]
      have hpow : 2 ^ (32 * (rest2.length + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (rest2.length + 1)) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm]
      rw [hpow]
      exact halve_step_alg (2 ^ (32 * (rest2.length + 1))) out.toNat prev.toNat next.toNat
        prevF.toNat cinF.toNat cin.toNat ai.toNat pW.toNat (words32Nat (a2 :: rest2))
        (words32Nat (List.ofFn (fun i : Fin (rest2.length + 1) =>
          ((0#32 - (((gp >>> 1) >>> i.1) &&& 1#32)) ||| (((tp >>> 1) >>> i.1) &&& 1#32)) &&& mask)))
        (words32Nat outs2) (c2v + c1v).toNat hsh hadd.2 hme2

private theorem c1_halve_init_eq (a0 : W32) :
    let mask : W32 := 0#32 - (a0 &&& 1#32)
    let s0 : W32 := a0 + mask
    let c0h : W32 := if s0.ult mask then 1#32 else 0#32
    s0.toNat % 2 = 0 ∧
    s0.toNat + c0h.toNat * 2 ^ 32 = a0.toNat + (a0.toNat % 2) * (2 ^ 32 - 1) ∧
    words32Nat (List.ofFn (fun i : Fin 7 =>
      ((0#32 - ((67#32 >>> i.1) &&& 1#32)) ||| ((32#32 >>> i.1) &&& 1#32)) &&& mask)) =
      (a0.toNat % 2) * (p256 / 2 ^ 32) := by
  dsimp only
  have hband : a0 &&& 1#32 = w32 (a0.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, show (1#32 : W32).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : a0.toNat % 2 < 2 ^ 32)]
  rcases (by lia : a0.toNat % 2 = 0 ∨ a0.toNat % 2 = 1) with hev | hodd
  · have hm0 : (0#32 - (a0 &&& 1#32) : W32) = 0#32 := by rw [hband, hev]; decide
    rw [hm0, BitVec.add_zero]
    have hult0 : a0.ult 0#32 = false := by
      unfold BitVec.ult
      simp only [show (0#32 : W32).toNat = 0 from rfl]
      exact decide_eq_false (Nat.not_lt_zero _)
    refine ⟨hev, by rw [hult0, hev]; simp, ?_⟩
    rw [hev, Nat.zero_mul]
    exact cert_halve_zero
  · have hm1 : (0#32 - (a0 &&& 1#32) : W32) = 0xffffffff#32 := by rw [hband, hodd]; decide
    rw [hm1]
    have := a0.isLt
    have hff : (0xffffffff#32 : W32).toNat = 2 ^ 32 - 1 := by decide
    have hs0n : (a0 + 0xffffffff#32).toNat = a0.toNat - 1 := by
      rw [BitVec.toNat_add, hff]
      lia
    have hu : (a0 + 0xffffffff#32).ult 0xffffffff#32 = true := by
      unfold BitVec.ult
      rw [hs0n, hff]
      exact decide_eq_true (by lia)
    refine ⟨by lia, ?_, ?_⟩
    · rw [hs0n, hu, hodd, ite_eq_left rfl, show (1#32 : W32).toNat = 1 from rfl]
      lia
    · rw [hodd, Nat.one_mul]
      exact cert_halve_p256

theorem c1_fe_halve_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr ra : W32) (as : L32)
    (haLen : as.length = 8) (haLt : words32Nat as < p256)
    (hpc : c0.pc = 0x188#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (hdisj : dstPtr.toNat + 32 ≤ aPtr.toNat + 4 ∨ aPtr.toNat + 32 ≤ dstPtr.toNat ∨ dstPtr = aPtr) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 =
        natToWords32 8 ((words32Nat as + (words32Nat as % 2) * p256) / 2) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  rcases haEq : as with _ | ⟨a0, rest⟩
  · simp [haEq] at haLen
  subst haEq
  have hrestL : rest.length = 7 := by
    simp at haLen
    lia
  rw [readWords_cons im0 aPtr 7 haHi] at haRead
  injection haRead with ha0Val hrestRead
  let mask : W32 := 0#32 - (a0 &&& 1#32)
  let s0 : W32 := a0 + mask
  let c0h : W32 := if s0.ult mask then 1#32 else 0#32
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, htrI, hnpI, h11I, h7I, h5I, h15I, h6I, h3I, h4I, h9I, h1I,
    h2I⟩ :=
    run_blk (P := fun s =>
        getSReg s .x11 = aPtr ∧ getSReg s .x7 = dstPtr ∧ getSReg s .x5 = mask ∧
        getSReg s .x15 = s0 ∧ getSReg s .x6 = c0h ∧ getSReg s .x3 = 67#32 ∧
        getSReg s .x4 = 32#32 ∧ getSReg s .x9 = 7#32 ∧
        getSReg s .x1 = ra ∧ getSReg s .x2 = getSReg c0 .x2)
      (imF := im0) (pc' := 0x1ac#32) cert_c1HalveInit hpc hnt hnp hld
      (pre_lw ha1 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ⟨by lia, ha4⟩) fun _ =>
        pre_pure rfl _ _ _)
      (by decide) (by
        dsimp only [c1HalveInitOps]
        apply ev_lw (v := a0) ha1 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact ha0Val)
        apply ev_andi (by sreg) (by rw [i64w 1 1#32])
        apply ev_sub (gr_x0 _) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_addi (by sreg) (by rw [i64w 0 0#32, BitVec.add_zero])
        apply ev_addi (gr_x0 _) (by rw [i64w 67 67#32, BitVec.zero_add])
        apply ev_addi (gr_x0 _) (by rw [i64w 32 32#32, BitVec.zero_add])
        apply ev_addi (gr_x0 _) (by rw [i64w 7 7#32, BitVec.zero_add])
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
          by sreg⟩)
  obtain ⟨trL, cL, imL, outs, prevF, cinF, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, houtsL,
    hrdL, h7L, h15L, h6L, h1L, h2L, hmathL⟩ :=
    c1_halve_loop_exec cI im0 aPtr dstPtr mask s0 c0h 67#32 32#32 rest (by lia) (by lia)
      hpcI htrI hnpI hld h11I h7I h5I h15I h6I h3I h4I (by rw [hrestL]; exact h9I)
      ha4 (by lia) (by rw [hrestL]; exact hrestRead) hdLo hd4 (by lia)
      (by rcases hdisj with h | h | rfl
          · exact Or.inl (by lia)
          · exact Or.inr (Or.inl (by lia))
          · exact Or.inr (Or.inr rfl))
  rw [hrestL] at hagL houtsL hrdL h7L hmathL
  have hdStk7 : isMegaStackWordAddr 1 (dstPtr + 28#32) :=
    addr_off_stack 1 dstPtr 28 hdLo (by lia) hd4 (by decide)
  let out7 : W32 := (prevF >>> 1) ||| (cinF <<< 31)
  let imF := imL.writeWord ((dstPtr + 28#32).extractLsb' 2 10) out7
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, htrE, hnpE, h1E, h2E⟩ :=
    run_blk (P := fun s => getSReg s .x1 = ra ∧ getSReg s .x2 = getSReg c0 .x2)
      (imF := imF) (pc' := 0x214#32) cert_c1HalveEpi hpcL hntL hnpL hldL
      (pre_imm_skip fun _ => pre_imm_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hdStk7) fun _ => trivial)
      (by decide) (by
        dsimp only [c1HalveEpiOps]
        apply ev_srli h15L rfl
        apply ev_slli (by sreg) rfl
        apply ev_or (by sreg) (by sreg)
        apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
        rw [BitVec.add_zero]
        apply ev_done
        exact ⟨(by sreg : getSReg _ .x1 = getSReg cL .x1).trans (h1L.trans h1I),
          (by sreg : getSReg _ .x2 = getSReg cL .x2).trans (h2L.trans h2I)⟩)
  have hldF : MegaImemLoaded 1 imF := megaImemLoaded_writeWord_stack hldL hdStk7
  obtain ⟨hagAll, hrdF⟩ := halve_epi_imem_aux (out7 := out7) hd4 hdHi hagL hrdL
  have hc0h01 : c0h = 0#32 ∨ c0h = 1#32 := by
    dsimp only [c0h]
    by_cases h : s0.ult mask = true
    · rw [ite_eq_left h]
      exact Or.inr rfl
    · rw [ite_eq_right h]
      exact Or.inl rfl
  obtain ⟨hcinF, hme⟩ := hmathL hc0h01
  have hsh7 := halve_shift_exact prevF cinF
  dsimp only at hsh7
  have hcinFmod : cinF.toNat % 2 = cinF.toNat := by rcases hcinF with rfl | rfl <;> decide
  have ha0mod : words32Nat (a0 :: rest) % 2 = a0.toNat % 2 := by
    rw [words32Nat_cons, show (2 ^ 32 : Nat) = 2 * 2 ^ 31 from by decide, Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  have hinitEq := c1_halve_init_eq a0
  dsimp only at hinitEq
  have h2eq : 2 * words32Nat (outs ++ [out7]) =
      words32Nat (a0 :: rest) + (words32Nat (a0 :: rest) % 2) * p256 := by
    rw [words32Nat_append, houtsL, words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero,
      ha0mod, words32Nat_cons]
    rw [hinitEq.1, hinitEq.2.2] at hme
    have h224 : 32 * 7 = 224 := rfl
    rw [h224] at hme ⊢
    have hsh7' : 2 * out7.toNat + prevF.toNat % 2 = prevF.toNat + cinF.toNat * 2 ^ 32 := by
      rw [hcinFmod] at hsh7
      exact hsh7
    rw [cert_p256_split]
    exact halve_final_alg (words32Nat outs) out7.toNat prevF.toNat cinF.toNat s0.toNat c0h.toNat
      a0.toNat (words32Nat rest) (a0.toNat % 2) (p256 / 2 ^ 32) hinitEq.2.1 hsh7' hme
  have hret := coreIoExec_jalr 1 0x214 .x1 cert_c1HalveRet cE imF hpcE htrE hnpE hldF
    (by rw [h1E]; exact hraEven)
  have hrun := (hblkI.trans (hexL.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    ((hblkE.trans (hret.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hwsEq : outs ++ [out7] =
      natToWords32 8 ((words32Nat (a0 :: rest) + (words32Nat (a0 :: rest) % 2) * p256) / 2) := by
    apply words32Nat_inj (by simp [houtsL, natToWords32_length])
    have hsp := feHalve_spec haLt
    rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans hsp.1 p256_lt_pow256),
      ← h2eq, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨trI ++ trL ++ (trE ++ [(0x214#32, .pure)]),
    { cE with pc := getSReg cE .x1 }, imF,
    by
      rw [commProj_append, commProj_append, commProj_append, hcmI, hcmL, hcmE]
      rfl,
    hrun, h1E, htrE, hnpE, hldF, hagAll, by rw [hrdF, hwsEq],
    by rw [getSReg_with_pc]; exact h1E, by rw [getSReg_with_pc]; exact h2E⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
