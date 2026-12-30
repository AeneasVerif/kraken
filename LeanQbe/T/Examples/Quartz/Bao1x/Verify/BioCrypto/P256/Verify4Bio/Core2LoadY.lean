/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Subrs

/-!
# Core 2 `c2_load_y` Subroutine (`P256.Verify4Bio.Core2LoadY`)

Exact `CoreIoExec` proof for Core 2 `c2_load_y` (`0x724`): table lookup from `tbl_y_G[0..15]` or
`tbl_y_Q[0..3]` with optional mod-`P` negation via `fe_sub`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Certified Blocks & Compact Continuation Step Kit -/

private noncomputable def c2LoadYProOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x724, .imm .addi .x2 .x2 (-16), 2), (0x726, .sw .x1 .x2 0, 2),
   (0x728, .sw .x10 .x2 4, 2), (0x72a, .imm .srli .x13 .x11 2, 4)]

private noncomputable def c2LoadYProOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x72e, .imm .andi .x13 .x13 31, 2), (0x730, .imm .srli .x14 .x11 7, 4),
   (0x734, .imm .andi .x14 .x14 1, 2), (0x736, .imm .addi .x15 .x0 16, 2)]

private noncomputable def c2LoadYQOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x73c, .imm .addi .x13 .x13 (-16), 2), (0x73e, .imm .slli .x13 .x13 5, 2),
   (0x740, .imm .addi .x11 .x2 240, 2), (0x742, .bin .add .x11 .x11 .x13, 2)]
private noncomputable def c2LoadYGOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x746, .imm .slli .x13 .x13 5, 2), (0x748, .imm .auipc .x11 .x0 0, 4),
   (0x74c, .imm .addi .x11 .x11 568, 4), (0x750, .bin .add .x11 .x11 .x13, 2)]
private noncomputable def c2LoadYNegOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x754, .lw .x10 .x2 4, 2), (0x756, .bin .add .x12 .x0 .x11, 2),
   (0x758, .imm .auipc .x11 .x0 0, 4), (0x75c, .imm .addi .x11 .x11 488, 4)]
private noncomputable def c2LoadYEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x768, .lw .x1 .x2 0, 2), (0x76a, .imm .addi .x2 .x2 16, 2)]
private theorem cert_c2LoadYProA : decodeMegaBlock 2 0x724 4 = some c2LoadYProOpsA := by decide
private theorem cert_c2LoadYProB : decodeMegaBlock 2 0x72e 4 = some c2LoadYProOpsB := by decide
private theorem cert_c2LoadYBrTbl : checkBranchAt 2 0x738 2 .x13 .x15 14 4 = true := by decide
private theorem cert_c2LoadYQ : decodeMegaBlock 2 0x73c 4 = some c2LoadYQOps := by decide
private theorem cert_c2LoadYQJmp : checkJalAt 2 0x744 .x0 14 2 = true := by decide
private theorem cert_c2LoadYG : decodeMegaBlock 2 0x746 4 = some c2LoadYGOps := by decide
private theorem cert_c2LoadYBrNeg : checkBranchAt 2 0x752 0 .x14 .x0 18 2 = true := by decide
private theorem cert_c2LoadYNeg : decodeMegaBlock 2 0x754 4 = some c2LoadYNegOps := by decide
private theorem cert_c2LoadYNegCall : checkJalAt 2 0x760 .x1 (-1880) 2 = true := by decide
private theorem cert_c2LoadYNegJmp : checkJalAt 2 0x762 .x0 6 2 = true := by decide
private theorem cert_c2LoadYPosLd :
    decodeMegaBlock 2 0x764 1 = some [(0x764, .lw .x10 .x2 4, 2)] := by decide
private theorem cert_c2LoadYPosCall : checkJalAt 2 0x766 .x1 (-242) 2 = true := by decide
private theorem cert_c2LoadYEpi : decodeMegaBlock 2 0x768 2 = some c2LoadYEpiOps := by decide
private theorem cert_c2LoadYRet : checkJalrAt 2 0x76c .x1 = true := by decide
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
private theorem pc_stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) :
    (stepC c rd v sz).pc = c.pc + w32 sz := by
  unfold stepC
  rfl
private theorem pre_addi {pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre 2 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 2 ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 2 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 2 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 2 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 2 rest (stepPc c sz) im' pops) :
    MegaBlockPre 2 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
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
private theorem ev_srli {pc sz rd rs1 imm rest c im imF P v1} {n : Nat}
    (h1 : getSReg c rs1 = v1) (hn : imm.toBitVec.toNat = n)
    (hrest : EvBlk rest (stepC c rd (v1 >>> n) sz) im imF P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm h1 (by change v1.ushiftRight imm.toBitVec.toNat = _; rw [hn]; rfl) hrest
private theorem ev_slli {pc sz rd rs1 imm rest c im imF P v1} {n : Nat}
    (h1 : getSReg c rs1 = v1) (hn : imm.toBitVec.toNat = n)
    (hrest : EvBlk rest (stepC c rd (v1 <<< n) sz) im imF P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm h1 (by change v1 <<< imm.toBitVec.toNat = _; rw [hn]) hrest
private theorem ev_auipc {pc sz : Nat} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im imF : Imem} {P : CSt → Prop}
    {pcW v : W32}
    (hpc : c.pc = pcW) (hv : pcW + (imm.toBitVec.setWidth 32 <<< 12) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF P) :
    EvBlk ((pc, .imm .auipc rd rs1 imm, sz) :: rest) c im imF P :=
  ev_imm (v1 := getSReg c rs1) rfl (by change c.pc + _ = v; rw [hpc]; exact hv) hrest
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
    (hcert : decodeMegaBlock 2 pc n = some ops) {c0 : CSt} {im0 imF : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hpre : MegaBlockPre 2 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 imF P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 2 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 2 n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c0 im0 []
  have htrF := (evalMegaBlock_trapped ops c0 im0 []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c0 im0 []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  dsimp only at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF.trans hpc', htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 : IoTr} {P : CSt → Imem → Prop} {c1 c2 : CSt} {im1 im2 : Imem}
    (h1 : CoreIoExec 2 tr1 P (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 2 im))
    (h2 : CoreIoExec 2 tr2 (fun c im => c = c1 ∧ im = im1)
      (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 2 im)) :
    CoreIoExec 2 (tr1 ++ tr2) P (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded 2 im) :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

/-! ## 2. `c2_load_y` (`0x724`): Table Lookup & Optional Mod-`P` Negation -/

private theorem tblYG_head_ne_zero : ∀ i : Fin 16, (tblYGWords i).headD 0#32 ≠ 0#32 := by decide

private theorem tblYG_pos (i : Fin 16) : 1 ≤ words32Nat (tblYGWords i) := by
  have hne := tblYG_head_ne_zero i
  cases h : tblYGWords i with
  | nil => simp [h] at hne
  | cons w rest =>
    rw [h] at hne
    simp only [List.headD_cons] at hne
    have hw : 1 ≤ w.toNat :=
      Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp only [words32Nat]
    lia

private theorem tblYG_len (i : Fin 16) : (tblYGWords i).length = 8 := by
  simp [tblYGWords, rodataSlice]

private theorem c2_load_y_pro_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra cmd : W32)
    (hpc : c0.pc = 0x724#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = cmd)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000) :
    let sp := sp0 - 16#32
    let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
      ((sp + 4#32).extractLsb' 2 10) dstPtr
    ∃ tr cPB,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cPB ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cPB.pc = 0x738#32 ∧ cPB.trapped = false ∧ cPB.pendingWb = none ∧ MegaImemLoaded 2 imS ∧
      imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4) ∧
      getSReg cPB .x2 = sp ∧ getSReg cPB .x13 = (cmd.ushiftRight 2) &&& 31#32 ∧
      getSReg cPB .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧ getSReg cPB .x15 = 16#32 := by
  dsimp only
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspAdd : sp0 + 0xfffffff0#32 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hspNat]
    lia
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hstk0 : isMegaStackWordAddr 2 (sp + 0#32) :=
    addr_off_stack 2 sp 0 (by lia) (by lia) hsp4' (by decide)
  have hstk4 : isMegaStackWordAddr 2 (sp + 4#32) :=
    addr_off_stack 2 sp 4 (by lia) (by lia) hsp4' (by decide)
  let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
    ((sp + 4#32).extractLsb' 2 10) dstPtr
  obtain ⟨cPA, trPA, hcmPA, hblkPA, hpcPA, htrPA, hnpPA, h2PA, h11PA, h13PA⟩ :=
    run_blk (P := fun s => getSReg s .x2 = sp ∧ getSReg s .x11 = cmd ∧
        getSReg s .x13 = cmd.ushiftRight 2)
      (imF := imS) (pc' := 0x72e#32) cert_c2LoadYProA hpc hnt hnp hld
      (pre_addi hsp (v := sp) (by rw [i64w (-16) 0xfffffff0#32]; exact hspAdd)
        (pre_sw (gr_same _ rfl _ _) (i64w 0 0#32) hstk0 fun _ =>
          pre_sw ((gr_pc _ _ _).trans (gr_same _ rfl _ _)) (i64w 4 4#32) hstk4 fun _ =>
            ⟨trivial, trivial⟩))
      (by decide) (by
        dsimp only [c2LoadYProOpsA]
        apply ev_addi (v := sp) hsp (by rw [i64w (-16) 0xfffffff0#32]; exact hspAdd)
        apply ev_sw (gr_same _ rfl _ _) (i64w 0 0#32) ((gr_ne' _ rfl _ _).trans hra)
        apply ev_sw ((gr_pc _ _ _).trans (gr_same _ rfl _ _)) (i64w 4 4#32)
          ((gr_pc _ _ _).trans ((gr_ne' _ rfl _ _).trans h10))
        apply ev_srli ((gr_pc _ _ _).trans ((gr_pc _ _ _).trans ((gr_ne' _ rfl _ _).trans h11)))
          (i64n 2 2)
        apply ev_done
        exact ⟨(gr_ne' _ rfl _ _).trans ((gr_pc _ _ _).trans ((gr_pc _ _ _).trans
            (gr_same _ rfl _ _))),
          (gr_ne' _ rfl _ _).trans ((gr_pc _ _ _).trans ((gr_pc _ _ _).trans
            ((gr_ne' _ rfl _ _).trans h11))),
          gr_same _ rfl _ _⟩)
  have hldS : MegaImemLoaded 2 imS :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld hstk0) hstk4
  have hagS : imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 0 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 0 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 0 (by lia)]; lia))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 4 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 4 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 4 (by lia)]; lia))
  obtain ⟨cPB, trPB, hcmPB, hblkPB, hpcPB, htrPB, hnpPB, h2PB, h13PB, h14PB, h15PB⟩ :=
    run_blk (P := fun s => getSReg s .x2 = sp ∧ getSReg s .x13 = (cmd.ushiftRight 2) &&& 31#32 ∧
        getSReg s .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧ getSReg s .x15 = 16#32)
      (imF := imS) (pc' := 0x738#32) cert_c2LoadYProB hpcPA htrPA hnpPA hldS
      ⟨trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
        dsimp only [c2LoadYProOpsB]
        apply ev_andi h13PA (by rw [i64w 31 31#32])
        apply ev_srli (by sreg) (i64n 7 7)
        apply ev_andi (by sreg) (by rw [i64w 1 1#32])
        apply ev_addi (gr_x0 _) (by rw [i64w 16 16#32, BitVec.zero_add])
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, by sreg⟩)
  exact ⟨trPA ++ trPB, cPB, by rw [commProj_append, hcmPA, hcmPB]; rfl,
    ct hblkPA hblkPB, hpcPB, htrPB, hnpPB, hldS, hagS, h2PB, h13PB, h14PB, h15PB⟩

private theorem c2_load_y_tbl_exec (cPB : CSt) (im0 imS : Imem) (dstPtr sp0 cmd : W32)
    (tblYQ : Fin 4 → L32) (idx : Nat)
    (hidxEq : ((cmd.ushiftRight 2) &&& 31#32).toNat = idx) (hidxLt : idx < 20)
    (hQRead : ∀ j : Fin 4, readWords im0 (sp0 + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hagS : imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4))
    (hpc : cPB.pc = 0x738#32) (hnt : cPB.trapped = false) (hnp : cPB.pendingWb = none)
    (hldS : MegaImemLoaded 2 imS)
    (hsp : getSReg cPB .x2 = sp0 - 16#32)
    (h13 : getSReg cPB .x13 = (cmd.ushiftRight 2) &&& 31#32)
    (h14 : getSReg cPB .x14 = (cmd.ushiftRight 7) &&& 1#32)
    (h15 : getSReg cPB .x15 = 16#32)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat)
    (hdDisjQ : dstPtr.toNat + 32 ≤ sp0.toNat + 224 ∨ sp0.toNat + 352 ≤ dstPtr.toNat) :
    let yWs := if h : idx < 16 then tblYGWords ⟨idx, h⟩ else tblYQ ⟨idx - 16, by lia⟩
    ∃ trT cT yPtr,
      commProj trT = [] ∧
      CoreIoExec 2 trT (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cT ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cT.pc = 0x752#32 ∧ cT.trapped = false ∧ cT.pendingWb = none ∧
      getSReg cT .x2 = sp0 - 16#32 ∧ getSReg cT .x11 = yPtr ∧
      getSReg cT .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧
      yPtr.toNat % 4 = 0 ∧ yPtr.toNat + 32 ≤ 0x1000 ∧ readWords imS yPtr 8 = yWs ∧
      (dstPtr = yPtr ∨ dstPtr.toNat + 32 ≤ yPtr.toNat ∨ yPtr.toNat + 32 ≤ dstPtr.toNat) ∧
      yWs.length = 8 ∧ 1 ≤ words32Nat yWs ∧ words32Nat yWs < p256 := by
  dsimp only
  let isNegW := (cmd.ushiftRight 7) &&& 1#32
  have hspNat : (sp0 - 16#32).toNat = sp0.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hbrTbl := coreIoExec_branch_tgt 2 0x738 2 .x13 .x15 14 4 0x746#32 0x73c#32
    cert_c2LoadYBrTbl (by decide) (by decide) (by decide) cPB imS hpc hnt hnp hldS
  have hidxW : ((cmd.ushiftRight 2) &&& 31#32) = w32 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [hidxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : idx < 2 ^ 32)]
  have hslt : ((cmd.ushiftRight 2) &&& 31#32).slt 16#32 = decide (idx < 16) := by
    rw [hidxW]
    unfold BitVec.slt BitVec.toInt
    simp only [BitVec.toNat_ofNat]
    by_cases h16 : idx < 16 <;> simp [h16] <;> lia
  by_cases h16 : idx < 16
  · have hcond : branchCond 2 (getSReg cPB .x13) (getSReg cPB .x15) = true := by
      rw [h13, h15]
      dsimp only [branchCond]
      rw [hslt]
      simp [h16]
    let cG := { cPB with pc := 0x746#32 }
    have hbrG : CoreIoExec 2 [(0x738#32, .pure)] (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cG ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcond, cG] using hbrTbl
    have hspG : getSReg cG .x2 = sp0 - 16#32 := by
      rw [getSReg_with_pc]
      exact hsp
    have h13G : getSReg cG .x13 = w32 idx := by rw [getSReg_with_pc, h13, hidxW]
    have h14G : getSReg cG .x14 = isNegW := by
      rw [getSReg_with_pc]
      exact h14
    have haddrG : (0x748#32 + 568#32) + (w32 idx <<< 5) = w32 (0x0980 + 32 * idx) := by
      have hc : (0x748#32 + 568#32 : W32) = 0x0980#32 := by decide
      rw [hc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      lia
    obtain ⟨cG1, trG, hcmG, hblkG, hpcG, htrG, hnpG, h2G, h11G, h14G'⟩ :=
      run_blk (P := fun s => getSReg s .x2 = sp0 - 16#32 ∧
          getSReg s .x11 = w32 (0x0980 + 32 * idx) ∧ getSReg s .x14 = isNegW)
        (imF := imS) (pc' := 0x752#32) cert_c2LoadYG (c0 := cG) rfl hnt hnp hldS
        ⟨trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
          dsimp only [c2LoadYGOps]
          apply ev_slli h13G (i64n 5 5)
          apply ev_auipc (pcW := 0x748#32) (v := 0x748#32) (by rw [pc_stepC]; rfl) (by decide)
          apply ev_addi (by sreg) (by rw [i64w 568 568#32])
          apply ev_add (by sreg) (by sreg) haddrG
          apply ev_done
          exact ⟨by sreg, by sreg, by sreg⟩)
    have hdstGt : 0x0980 + 32 * idx + 32 ≤ dstPtr.toNat := by
      change 4 * (590 + 146) ≤ dstPtr.toNat at hdLo
      lia
    refine ⟨_, cG1, w32 (0x0980 + 32 * idx), by rw [commProj_append, hcmG]; rfl,
      ct hbrG hblkG, hpcG, htrG, hnpG, h2G, h11G, h14G',
      by simp only [BitVec.toNat_ofNat]; lia, by simp only [BitVec.toNat_ofNat]; lia,
      by
        rw [dite_eq_left h16]
        exact c2_rodata_tbl_y_G hldS ⟨idx, h16⟩,
      Or.inr (Or.inr (by simp only [BitVec.toNat_ofNat]; lia)),
      by
        rw [dite_eq_left h16]
        exact tblYG_len ⟨idx, h16⟩,
      by
        rw [dite_eq_left h16]
        exact tblYG_pos ⟨idx, h16⟩,
      by
        rw [dite_eq_left h16]
        exact tblYG_lt_p256 ⟨idx, h16⟩⟩
  · have hcond : branchCond 2 (getSReg cPB .x13) (getSReg cPB .x15) = false := by
      rw [h13, h15]
      dsimp only [branchCond]
      rw [hslt]
      simp [h16]
    let cQ := { cPB with pc := 0x73c#32 }
    have hbrQ : CoreIoExec 2 [(0x738#32, .pure)] (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cQ ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcond, cQ] using hbrTbl
    have hspQ : getSReg cQ .x2 = sp0 - 16#32 := by
      rw [getSReg_with_pc]
      exact hsp
    have h13Q : getSReg cQ .x13 = w32 idx := by rw [getSReg_with_pc, h13, hidxW]
    have h14Q : getSReg cQ .x14 = isNegW := by
      rw [getSReg_with_pc]
      exact h14
    have haddrQ : (sp0 - 16#32) + 240#32 + ((w32 idx + 0xfffffff0#32) <<< 5) =
        sp0 + w32 (224 + 32 * (idx - 16)) := by
      have hsp224 : (sp0 - 16#32) + 240#32 = sp0 + 224#32 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-16#32 : W32) + 240#32 = 224#32 from rfl]
      have h4 : idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19 := by lia
      rw [hsp224, BitVec.add_assoc]
      exact congrArg (sp0 + ·) (by rcases h4 with rfl | rfl | rfl | rfl <;> decide)
    obtain ⟨cQ1, trQ, hcmQ, hblkQ, hpcQ, htrQ, hnpQ, h2Q, h11Q, h14Q'⟩ :=
      run_blk (P := fun s => getSReg s .x2 = sp0 - 16#32 ∧
          getSReg s .x11 = sp0 + w32 (224 + 32 * (idx - 16)) ∧ getSReg s .x14 = isNegW)
        (imF := imS) (pc' := 0x744#32) cert_c2LoadYQ (c0 := cQ) rfl hnt hnp hldS
        ⟨trivial, trivial, trivial, trivial, trivial⟩ (by decide) (by
          dsimp only [c2LoadYQOps]
          apply ev_addi h13Q (by rw [i64w (-16) 0xfffffff0#32])
          apply ev_slli (gr_same _ rfl _ _) (i64n 5 5)
          apply ev_addi ((gr_ne' _ rfl _ _).trans ((gr_ne' _ rfl _ _).trans hspQ))
            (by rw [i64w 240 240#32])
          apply ev_add (gr_same _ rfl _ _) ((gr_ne' _ rfl _ _).trans (gr_same _ rfl _ _)) haddrQ
          apply ev_done
          exact ⟨(gr_ne' _ rfl _ _).trans ((gr_ne' _ rfl _ _).trans ((gr_ne' _ rfl _ _).trans
              ((gr_ne' _ rfl _ _).trans hspQ))),
            gr_same _ rfl _ _,
            (gr_ne' _ rfl _ _).trans ((gr_ne' _ rfl _ _).trans ((gr_ne' _ rfl _ _).trans
              ((gr_ne' _ rfl _ _).trans h14Q)))⟩)
    have hjmpQ := coreIoExec_jal_tgt 2 0x744 .x0 14 2 0x752#32 0x746#32
      cert_c2LoadYQJmp (by decide) (by decide) (by decide) cQ1 imS hpcQ htrQ hnpQ hldS
    let qPtr := sp0 + w32 (224 + 32 * (idx - 16))
    have hqNat : qPtr.toNat = sp0.toNat + (224 + 32 * (idx - 16)) :=
      w32_add_nat_eq sp0 (224 + 32 * (idx - 16)) (by lia)
    have hQReadS : readWords imS qPtr 8 = tblYQ ⟨idx - 16, by lia⟩ := by
      rw [← hQRead ⟨idx - 16, by lia⟩]
      exact readWords_eq_of_agreeOutside hagS (by lia) (by lia) (Or.inr (by lia))
    have hQlen : (tblYQ ⟨idx - 16, by lia⟩).length = 8 := by rw [← hQReadS, readWords_length]
    have hQP := hQPos ⟨idx - 16, by lia⟩
    refine ⟨_, { cQ1 with pc := 0x752#32 }, qPtr,
      by
        rw [commProj_append, commProj_append, hcmQ]
        rfl,
      ct (ct hbrQ hblkQ) hjmpQ, rfl, htrQ, hnpQ,
      by rw [getSReg_with_pc]; exact h2Q, by rw [getSReg_with_pc]; exact h11Q,
      by
        rw [getSReg_with_pc]
        exact h14Q',
      by lia, by lia, by rw [dite_eq_right h16]; exact hQReadS,
      by rcases hdDisjQ with h1 | h2
         · exact Or.inr (Or.inl (by lia))
         · exact Or.inr (Or.inr (by lia)),
      by rw [dite_eq_right h16]; exact hQlen, by rw [dite_eq_right h16]; exact hQP.1,
      by
        rw [dite_eq_right h16]
        exact hQP.2⟩

private theorem c2_load_y_copy_exec (cT : CSt) (imS : Imem) (dstPtr sp0 ra yPtr isNegW : W32)
    (yWs : L32)
    (hpc : cT.pc = 0x752#32) (hnt : cT.trapped = false) (hnp : cT.pendingWb = none)
    (hldS : MegaImemLoaded 2 imS)
    (hsp : getSReg cT .x2 = sp0 - 16#32) (h11 : getSReg cT .x11 = yPtr)
    (h14 : getSReg cT .x14 = isNegW) (hraEv : ra &&& ~~~1#32 = ra)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisjSp : dstPtr.toNat + 32 ≤ sp0.toNat - 16 ∨ sp0.toNat ≤ dstPtr.toNat)
    (hy4 : yPtr.toNat % 4 = 0) (hyHi : yPtr.toNat + 32 ≤ 0x1000) (hyRead : readWords imS yPtr 8 =
      yWs)
    (hyDisj : dstPtr = yPtr ∨ dstPtr.toNat + 32 ≤ yPtr.toNat ∨ yPtr.toNat + 32 ≤ dstPtr.toNat)
    (hyLen : yWs.length = 8) (hyPos : 1 ≤ words32Nat yWs) (hyLt : words32Nat yWs < p256)
    (hraS : imS.readWord (((sp0 - 16#32) + 0#32).extractLsb' 2 10) = ra)
    (hdstS : imS.readWord (((sp0 - 16#32) + 4#32).extractLsb' 2 10) = dstPtr) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = cT ∧ im = imS)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside imS im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 =
        (if isNegW != 0#32 then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspBack : sp + 16#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [w32_add_nat_eq sp 16 (by lia), hspNat]
    lia
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hw1 : isWritableSReg .x1 = true := by decide
  have hbrNeg := coreIoExec_branch_tgt 2 0x752 0 .x14 .x0 18 2 0x764#32 0x754#32
    cert_c2LoadYBrNeg (by decide) (by decide) (by decide) cT imS hpc hnt hnp hldS
  have hcopyStep : ∃ trC cC im1,
      commProj trC = [] ∧
      CoreIoExec 2 trC (fun c im => c = cT ∧ im = imS)
        (fun c im => c = cC ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cC.pc = 0x768#32 ∧ cC.trapped = false ∧ cC.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg cC .x2 = sp ∧
      imemAgreeOutside imS im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 =
        (if isNegW != 0#32 then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs) := by
    by_cases hneg : isNegW = 0#32
    · have hcond : branchCond 0 (getSReg cT .x14) (getSReg cT .x0) = true := by
        rw [h14, hneg]
        rfl
      let cP := { cT with pc := 0x764#32 }
      have hbrP : CoreIoExec 2 [(0x752#32, .pure)] (fun c im => c = cT ∧ im = imS)
          (fun c im => c = cP ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) := by simpa [hcond, cP] using hbrNeg
      have hspP : getSReg cP .x2 = sp := by
        rw [getSReg_with_pc]
        exact hsp
      have h11P : getSReg cP .x11 = yPtr := by
        rw [getSReg_with_pc]
        exact h11
      obtain ⟨cLd, trLd, hcmLd, hblkLd, hpcLd, htrLd, hnpLd, h2Ld, h10Ld, h11Ld⟩ :=
        run_blk (P := fun s => getSReg s .x2 = sp ∧ getSReg s .x10 = dstPtr ∧ getSReg s .x11 = yPtr)
          (imF := imS) (pc' := 0x766#32) cert_c2LoadYPosLd (c0 := cP) rfl hnt hnp hldS
          (pre_lw hspP (i64w 4 4#32) (addr_off_local sp 4 (by lia) hsp4' (by decide)) fun _ =>
            trivial)
          (by decide) (by
            apply ev_lw hspP (i64w 4 4#32) hdstS
            apply ev_done
            exact ⟨by sreg, by sreg, by sreg⟩)
      have hcall := coreIoExec_jal_tgt 2 0x766 .x1 (-242) 2 0x674#32 0x768#32
        cert_c2LoadYPosCall (by decide) (by decide) (by decide) cLd imS hpcLd htrLd hnpLd hldS
      let cCall := { setSReg cLd .x1 0x768#32 with pc := 0x674#32 }
      obtain ⟨trCp, cCp, im1, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld1, hag1, hrd1, hfrCp⟩ :=
        c2_copy8_exec cCall imS dstPtr yPtr 0x768#32 yWs hyLen rfl htrLd hnpLd hldS
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h10Ld)
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h11Ld)
          hy4 hyHi hyRead hdLo hd4 hdHi hyDisj
      refine ⟨_, cCp, im1,
        by
          rw [commProj_append, commProj_append, commProj_append, hcmLd, hcmCp]
          rfl,
        ct (ct (ct hbrP hblkLd) hcall) hexCp, hpcCp, hntCp, hnpCp, hld1,
        (hfrCp .x2 (by decide) (by decide) (by decide) (by decide)).trans
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h2Ld),
        hag1, by simpa [hneg] using hrd1⟩
    · have hcond : branchCond 0 (getSReg cT .x14) (getSReg cT .x0) = false := by
        rw [h14]
        exact beq_false_of_ne hneg
      let cN := { cT with pc := 0x754#32 }
      have hbrN : CoreIoExec 2 [(0x752#32, .pure)] (fun c im => c = cT ∧ im = imS)
          (fun c im => c = cN ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) := by simpa [hcond, cN] using hbrNeg
      have hspN : getSReg cN .x2 = sp := by
        rw [getSReg_with_pc]
        exact hsp
      have h11N : getSReg cN .x11 = yPtr := by
        rw [getSReg_with_pc]
        exact h11
      obtain ⟨cN1, trN, hcmN, hblkN, hpcN, htrN, hnpN, h2N, h10N, h11N', h12N⟩ :=
        run_blk (P := fun s => getSReg s .x2 = sp ∧ getSReg s .x10 = dstPtr ∧
            getSReg s .x11 = 0x940#32 ∧ getSReg s .x12 = yPtr)
          (imF := imS) (pc' := 0x760#32) cert_c2LoadYNeg (c0 := cN) rfl hnt hnp hldS
          (pre_lw hspN (i64w 4 4#32) (addr_off_local sp 4 (by lia) hsp4' (by decide)) fun _ =>
            ⟨trivial, trivial, trivial, trivial⟩)
          (by decide) (by
            dsimp only [c2LoadYNegOps]
            apply ev_lw hspN (i64w 4 4#32) hdstS
            apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
            apply ev_auipc (pcW := 0x758#32) (v := 0x758#32) (by rw [pc_stepC, pc_stepC]; rfl)
              (by decide)
            apply ev_addi (by sreg) (v := 0x940#32) (by decide)
            apply ev_done
            exact ⟨by sreg, by sreg, by sreg, by sreg⟩)
      have hcall := coreIoExec_jal_tgt 2 0x760 .x1 (-1880) 2 0x08#32 0x762#32
        cert_c2LoadYNegCall (by decide) (by decide) (by decide) cN1 imS hpcN htrN hnpN hldS
      let cCall := { setSReg cN1 .x1 0x762#32 with pc := 0x08#32 }
      obtain ⟨trSub, cSub, im1, hcmSub, hexSub, hpcSub, hntSub, hnpSub, hld1, hag1, hrd1, _,
        h2Sub⟩ :=
        fe_sub_constP_exec 2 (Or.inr (Or.inr rfl)) cCall imS dstPtr 0x940#32 yPtr 0x762#32 yWs
          hyLen hyPos hyLt rfl htrN hnpN hldS
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h10N)
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h11N')
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
              exact h12N)
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          hdLo hd4 hdHi (by decide) (by decide) (c2_rodata_const_P hldS) hy4 hyHi hyRead
      have hjmpE := coreIoExec_jal_tgt 2 0x762 .x0 6 2 0x768#32 0x764#32
        cert_c2LoadYNegJmp (by decide) (by decide) (by decide) cSub im1 hpcSub hntSub hnpSub hld1
      have h2Sub' : getSReg cSub .x2 = sp :=
        h2Sub.trans (by
          dsimp only [cCall]
          rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
          exact h2N)
      refine ⟨_, { setSReg cSub .x0 0x764#32 with pc := 0x768#32 }, im1,
        by
          rw [commProj_append, commProj_append, commProj_append, commProj_append, hcmN, hcmSub]
          rfl,
        ct (ct (ct (ct hbrN hblkN) hcall) hexSub) hjmpE, rfl, hntSub, hnpSub, hld1,
        by
          rw [getSReg_with_pc]
          exact h2Sub', hag1,
        by
          simp only [bne, beq_false_of_ne hneg, Bool.not_false, ↓reduceIte]
          exact hrd1⟩
  obtain ⟨trC, cC, im1, hcmC, hexC, hpcC, hntC, hnpC, hld1, hspC, hagC, hrd1⟩ := hcopyStep
  have hra1 : im1.readWord ((sp + 0#32).extractLsb' 2 10) = ra := by
    rw [hagC _ (by
      rw [w32_extract_eq_of_add sp 0 (by lia)]
      rcases hdDisjSp with h1 | h2
      · exact Or.inr (by lia)
      · exact Or.inl (by lia))]
    exact hraS
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, htrE, hnpE, h1E, h2E⟩ :=
    run_blk (P := fun s => getSReg s .x1 = ra ∧ getSReg s .x2 = sp0)
      (imF := im1) (pc' := 0x76c#32) cert_c2LoadYEpi hpcC hntC hnpC hld1
      (pre_lw hspC (i64w 0 0#32) (addr_off_local sp 0 (by lia) hsp4' (by decide)) fun _ =>
        ⟨trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2LoadYEpiOps]
        apply ev_lw hspC (i64w 0 0#32) hra1
        apply ev_addi (v := sp0) ((gr_ne' _ rfl _ _).trans hspC) (by rw [i64w 16 16#32, hspBack])
        apply ev_done
        exact ⟨by sreg, by sreg⟩)
  have hretStep := coreIoExec_jalr 2 0x76c .x1 cert_c2LoadYRet cE im1 hpcE htrE hnpE hld1
    (by rw [h1E]; exact hraEv)
  refine ⟨_, { cE with pc := getSReg cE .x1 }, im1,
    by
      rw [commProj_append, commProj_append, hcmC, hcmE]
      rfl,
    ct (ct hexC hblkE) hretStep, h1E, htrE, hnpE, hld1, hagC, hrd1,
    by rw [getSReg_with_pc]; exact h1E, by rw [getSReg_with_pc]; exact h2E⟩

theorem c2_load_y_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra cmd : W32)
    (tblYQ : Fin 4 → L32)
    (hidxLt : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hQRead : ∀ j : Fin 4, readWords im0 (sp0 + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hpc : c0.pc = 0x724#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = cmd)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisjSp : dstPtr.toNat + 32 ≤ sp0.toNat - 16 ∨ sp0.toNat ≤ dstPtr.toNat)
    (hdDisjQ : dstPtr.toNat + 32 ≤ sp0.toNat + 224 ∨ sp0.toNat + 352 ≤ dstPtr.toNat) :
    let idx := ((cmd.ushiftRight 2) &&& 31#32).toNat
    let isNeg := ((cmd.ushiftRight 7) &&& 1#32) != 0#32
    let yWs := if h : idx < 16 then tblYGWords ⟨idx, h⟩ else tblYQ ⟨idx - 16, by lia⟩
    let resWs := if isNeg then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 16) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = resWs ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
    ((sp + 4#32).extractLsb' 2 10) dstPtr
  obtain ⟨trP, cPB, hcmP, hexP, hpcP, hntP, hnpP, hldS, hagS, hspP, h13P, h14P, h15P⟩ :=
    c2_load_y_pro_exec c0 im0 dstPtr sp0 ra cmd hpc hnt hnp hld hsp hra h10 h11 hspLo hsp4 hspHi
  obtain ⟨trT, cT, yPtr, hcmT, hexT, hpcT, hntT, hnpT, hspT, h11T, h14T, hy4, hyHi, hyRead,
    hyDisj, hyLen, hyPos, hyLt⟩ :=
    c2_load_y_tbl_exec cPB im0 imS dstPtr sp0 cmd tblYQ ((cmd.ushiftRight 2) &&& 31#32).toNat
      rfl hidxLt hQRead hQPos hagS
      hpcP hntP hnpP hldS hspP h13P h14P h15P hspLo hsp4 hspHi hdLo hdDisjQ
  have hdstS : imS.readWord ((sp + 4#32).extractLsb' 2 10) = dstPtr :=
    WordMem.readWord_writeWord_same _ _ _
  have hraS : imS.readWord ((sp + 0#32).extractLsb' 2 10) = ra := by
    dsimp only [imS]
    rw [readWord_writeWord_of_ne_addr _ _ _ dstPtr
      (by rw [w32_add_nat_eq sp 4 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 0 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 4 (by lia), w32_add_nat_eq sp 0 (by lia)]; lia)]
    exact WordMem.readWord_writeWord_same _ _ _
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrd1, hra1, hsp1⟩ :=
    c2_load_y_copy_exec cT imS dstPtr sp0 ra yPtr ((cmd.ushiftRight 7) &&& 1#32) _
      hpcT hntT hnpT hldS hspT h11T h14T hraEv hspLo hsp4 hspHi hdLo hd4 hdHi hdDisjSp
      hy4 hyHi hyRead hyDisj hyLen hyPos hyLt hraS hdstS
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_append, hcmP, hcmT, hcmC]; rfl,
    ct (ct hexP hexT) hexC, hpc1, hnt1, hnp1, hld1,
    fun i hspOut hdOut => (hagC i hdOut).trans (hagS i hspOut), hrd1, hra1, hsp1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
