/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlaveLoops

/-!
# Shared P-256 Field Subroutines (`P256.Verify4Bio.SharedFieldSubrs`)

Exact `CoreIoExec` proofs for the byte-identical branchless P-256 field subroutines shared
across Cores 0, 1, and 2:
- `feSubCaddP_exec` (`.Lfe_sub_cadd_p` at `0x00c4`, shared by Core 0, Core 1, Core 2),
- `fe_sub_exec` (`fe_sub` at `0x0008`, shared by Core 0, Core 1, Core 2),
- `csubPReg_exec` (`.Lcsub_p_reg` at `0x012c` on Core 0 and `0x01e4` on Core 2).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Reusable 8-Word Store Frame Lemma & Continuation Step Kit -/

theorem readWords_write8 (im0 : Imem) (dst w0 w1 w2 w3 w4 w5 w6 w7 : W32)
    (halign : dst.toNat % 4 = 0) (hhi : dst.toNat + 32 ≤ 0x1000) :
    let im1 :=
      (((((((im0.writeWord ((dst + 0#32).extractLsb' 2 10) w0).writeWord
        ((dst + 4#32).extractLsb' 2 10) w1).writeWord
        ((dst + 8#32).extractLsb' 2 10) w2).writeWord
        ((dst + 12#32).extractLsb' 2 10) w3).writeWord
        ((dst + 16#32).extractLsb' 2 10) w4).writeWord
        ((dst + 20#32).extractLsb' 2 10) w5).writeWord
        ((dst + 24#32).extractLsb' 2 10) w6).writeWord
        ((dst + 28#32).extractLsb' 2 10) w7
    readWords im1 dst 8 = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
    imemAgreeOutside im0 im1 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
  have hltW : ∀ o : Nat, o < 32 → (dst + w32 o).toNat < 0x1000 := fun o ho => by
    rw [w32_add_nat_eq dst o (by lia)]
    lia
  have hrdNe : ∀ (m : Imem) (o1 o2 : Nat) (v : W32), o1 < 32 → o2 < 32 → o1 / 4 ≠ o2 / 4 →
      (m.writeWord ((dst + w32 o1).extractLsb' 2 10) v).readWord ((dst + w32 o2).extractLsb' 2 10) =
        m.readWord ((dst + w32 o2).extractLsb' 2 10) := fun m o1 o2 v h1 h2 hne =>
    readWord_writeWord_of_ne_addr m _ _ v (hltW o1 h1) (hltW o2 h2) (by
      rw [w32_add_nat_eq dst o1 (by lia), w32_add_nat_eq dst o2 (by lia)]
      lia)
  have hstep : ∀ (m : Imem) (o : Nat) (v : W32), o < 32 →
      imemAgreeOutside im0 m (dst.toNat / 4) (dst.toNat / 4 + 8) →
      imemAgreeOutside im0 (m.writeWord ((dst + w32 o).extractLsb' 2 10) v)
        (dst.toNat / 4) (dst.toNat / 4 + 8) := fun m o v ho hm =>
    imemAgreeOutside_trans hm
      (imemAgreeOutside_writeWord_addr (hltW o ho)
        (by rw [w32_add_nat_eq dst o (by lia)]; lia)
        (by rw [w32_add_nat_eq dst o (by lia)]; lia))
  constructor
  · apply List.ext_getElem (by simp [readWords_length])
    intro k hk _
    have hk8 : k < 8 := by simpa [readWords_length] using hk
    rw [readWords_getElem _ dst 8 k hk8 hhi]
    match k, hk8 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      repeat first
        | rw [hrdNe _ _ _ _ (by decide) (by decide) (by decide)]
        | exact WordMem.readWord_writeWord_same _ _ _
  · exact hstep _ 28 w7 (by decide) (hstep _ 24 w6 (by decide) (hstep _ 20 w5 (by decide)
      (hstep _ 16 w4 (by decide) (hstep _ 12 w3 (by decide) (hstep _ 8 w2 (by decide)
        (hstep _ 4 w1 (by decide) (hstep _ 0 w0 (by decide) (imemAgreeOutside_refl im0 _ _))))))))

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
private def isPureOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop => true
  | _ => false
private theorem pre_pure {cid : CoreId} {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isPureOp p.2.1) = true) :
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
    | bin _ _ _ _ | imm _ _ _ _ | nop => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1
private theorem pre_bin_skip {cid : CoreId} {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_imm_skip {cid : CoreId} {pc sz : Nat} {iop : MegaImmOp} {rd rs1 : Reg}
    {imm : Int64} {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops := by
  have h := hrest (evalMegaImmOp c.pc iop (getSReg c rs1) imm)
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_lw {cid : CoreId} {pc sz : Nat} {rd base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {cid : CoreId} {pc sz : Nat} {rs2 base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr cid (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre cid rest (stepPc c sz) im' pops) :
    MegaBlockPre cid ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (pops popsF : L32) (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, popsF, trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {pops : L32} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im pops pops [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_sub {pc sz rd rs1 rs2 rest c im imF pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 - v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin .sub rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im imF pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P :=
  ev_bin h1 h2 hv hrest
private theorem ev_and {pc sz rd rs1 rs2 rest c im imF pops popsF cm P v1 v2}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hrest : EvBlk rest (stepC c rd (v1 &&& v2) sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin .and rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P :=
  ev_bin h1 h2 rfl hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im imF pops popsF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im imF pops popsF cm P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF pops popsF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops popsF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF pops popsF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF pops popsF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32) (hv : getSReg c rs2 = v)
    (hrest : EvBlk rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops popsF cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF pops popsF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {cid : CoreId} {n pc : Nat} {pc' : W32}
    {ops : List (Nat × MegaMiniOp × Nat)} (hcert : decodeMegaBlock cid pc n = some ops)
    {c0 : CSt} {im0 imF : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) (hpre : MegaBlockPre cid ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 imF [] [] [] P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec cid trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      cF.pc = pc' ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock cid n pc ops hcert c0 im0 [] hpc hnt hnp hld hpre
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

private theorem cexec_trans {cid : CoreId} {tr1 tr2 : IoTr} {P : CSt → Imem → Prop}
    {c1 c2 : CSt} {im1 im2 : Imem}
    (h1 : CoreIoExec cid tr1 P (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded cid im))
    (h2 : CoreIoExec cid tr2 (fun c im => c = c1 ∧ im = im1)
      (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im)) :
    CoreIoExec cid (tr1 ++ tr2) P (fun c im => c = c2 ∧ im = im2 ∧ c.trapped = false ∧
      c.pendingWb = none ∧ MegaImemLoaded cid im) :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

/-! ## 2. Certified Chunked Blocks (`<= 11` Ops Each for Instant Compilation) -/

noncomputable def subLimbOps (pc : Nat) (off : Int64) (dstReg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x13 .x11 off, 2), (pc + 0x02, .lw .x14 .x12 off, 2),
   (pc + 0x04, .bin .sltu .x15 .x13 .x5, 4), (pc + 0x08, .bin .sub .x13 .x13 .x5, 4),
   (pc + 0x0c, .bin .sltu .x5 .x13 .x14, 4), (pc + 0x10, .bin .sub dstReg .x13 .x14, 4),
   (pc + 0x14, .bin .add .x5 .x5 .x15, 4)]

noncomputable def feSub0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x08, .lw .x13 .x11 0, 2), (0x0a, .lw .x14 .x12 0, 2),
   (0x0c, .bin .sltu .x5 .x13 .x14, 4), (0x10, .bin .sub .x8 .x13 .x14, 4)]

noncomputable def feSub7Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xa4, .imm .addi .x15 .x13 0, 4), (0xa8, .lw .x11 .x11 28, 2),
   (0xaa, .lw .x12 .x12 28, 2), (0xac, .bin .sltu .x14 .x11 .x5, 4),
   (0xb0, .bin .sub .x11 .x11 .x5, 4), (0xb4, .bin .sltu .x5 .x11 .x12, 4),
   (0xb8, .bin .sub .x12 .x11 .x12, 4), (0xbc, .bin .add .x5 .x5 .x14, 4),
   (0xc0, .imm .addi .x11 .x15 0, 4)]

noncomputable def feSubCaddPOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0xc4, .bin .sltu .x6 .x8 .x5, 4), (0xc8, .bin .sub .x8 .x8 .x5, 4),
   (0xcc, .sw .x8 .x10 0, 4), (0xd0, .bin .sltu .x13 .x9 .x6, 4),
   (0xd4, .bin .sub .x9 .x9 .x6, 4), (0xd8, .sw .x9 .x10 4, 2),
   (0xda, .bin .add .x6 .x0 .x13, 2), (0xdc, .bin .sltu .x13 .x3 .x6, 4),
   (0xe0, .bin .sub .x3 .x3 .x6, 4), (0xe4, .bin .sub .x6 .x5 .x13, 4),
   (0xe8, .sw .x3 .x10 8, 4)]

noncomputable def feSubCaddPOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0xec, .bin .add .x13 .x4 .x6, 4), (0xf0, .bin .sltu .x6 .x13 .x6, 4),
   (0xf4, .sw .x13 .x10 12, 4), (0xf8, .bin .add .x13 .x26 .x6, 4),
   (0xfc, .bin .sltu .x6 .x13 .x6, 4), (0x100, .sw .x13 .x10 16, 4),
   (0x104, .bin .add .x13 .x27 .x6, 4), (0x108, .bin .sltu .x6 .x13 .x6, 4),
   (0x10c, .sw .x13 .x10 20, 2)]

noncomputable def feSubCaddPOpsC : List (Nat × MegaMiniOp × Nat) :=
  [(0x10e, .bin .add .x11 .x11 .x6, 2), (0x110, .bin .sltu .x13 .x11 .x6, 4),
   (0x114, .bin .add .x11 .x11 .x5, 2), (0x116, .sw .x11 .x10 24, 2),
   (0x118, .bin .sltu .x6 .x11 .x5, 4), (0x11c, .bin .add .x6 .x6 .x13, 2),
   (0x11e, .bin .add .x12 .x12 .x6, 2), (0x120, .bin .sub .x12 .x12 .x5, 4),
   (0x124, .sw .x12 .x10 28, 4)]

def csubBase (isC0 : Bool) : Nat := if isC0 then 0x012c else 0x01e4
def csubCid (isC0 : Bool) : CoreId := if isC0 then 0 else 2

noncomputable def csubPFlagOpsA (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x00, .bin .and .x13 .x8 .x9, 4), (b + 0x04, .bin .and .x13 .x13 .x3, 4),
   (b + 0x08, .imm .addi .x13 .x13 1, 4), (b + 0x0c, .imm .sltiu .x5 .x13 1, 4),
   (b + 0x10, .bin .or .x13 .x4 .x26, 4), (b + 0x14, .bin .or .x13 .x13 .x27, 4),
   (b + 0x18, .bin .or .x5 .x5 .x13, 4), (b + 0x1c, .bin .sltu .x5 .x0 .x5, 4)]

noncomputable def csubPFlagOpsB (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x20, .bin .add .x13 .x11 .x5, 4), (b + 0x24, .bin .sltu .x6 .x13 .x5, 4),
   (b + 0x28, .imm .addi .x15 .x0 (-2), 2), (b + 0x2a, .bin .add .x13 .x13 .x15, 2),
   (b + 0x2c, .bin .sltu .x15 .x13 .x15, 4), (b + 0x30, .bin .or .x5 .x6 .x15, 4),
   (b + 0x34, .bin .add .x13 .x12 .x5, 4), (b + 0x38, .bin .sltu .x5 .x13 .x5, 4),
   (b + 0x3c, .bin .or .x5 .x5 .x14, 4)]

noncomputable def csubPSubOpsA (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x40, .bin .add .x8 .x8 .x5, 4), (b + 0x44, .bin .sltu .x6 .x8 .x5, 4),
   (b + 0x48, .sw .x8 .x10 0, 2), (b + 0x4a, .bin .add .x9 .x9 .x6, 2),
   (b + 0x4c, .bin .sltu .x6 .x9 .x6, 4), (b + 0x50, .sw .x9 .x10 4, 2),
   (b + 0x52, .bin .add .x3 .x3 .x6, 2), (b + 0x54, .bin .sltu .x6 .x3 .x6, 4),
   (b + 0x58, .bin .sub .x6 .x5 .x6, 4), (b + 0x5c, .sw .x3 .x10 8, 4)]

noncomputable def csubPSubOpsB (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x60, .bin .sub .x13 .x4 .x6, 4), (b + 0x64, .bin .sltu .x6 .x4 .x6, 4),
   (b + 0x68, .sw .x13 .x10 12, 4), (b + 0x6c, .bin .sub .x13 .x26 .x6, 4),
   (b + 0x70, .bin .sltu .x6 .x26 .x6, 4), (b + 0x74, .sw .x13 .x10 16, 4),
   (b + 0x78, .bin .sub .x13 .x27 .x6, 4), (b + 0x7c, .bin .sltu .x6 .x27 .x6, 4),
   (b + 0x80, .sw .x13 .x10 20, 2)]

noncomputable def csubPSubOpsC (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x82, .bin .add .x6 .x6 .x5, 2), (b + 0x84, .bin .sub .x13 .x11 .x6, 4),
   (b + 0x88, .bin .sltu .x6 .x11 .x6, 4), (b + 0x8c, .sw .x13 .x10 24, 4),
   (b + 0x90, .bin .sub .x5 .x5 .x6, 4), (b + 0x94, .bin .add .x12 .x12 .x5, 2),
   (b + 0x96, .sw .x12 .x10 28, 2)]

private theorem cert_feSub0 (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0x08 4 = some feSub0Ops := by rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubLimb (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) (i : Fin 6) :
    let (pc, off, reg) := match i.1 with
      | 0 => (0x14, (4 : Int64), Reg.x9) | 1 => (0x2c, (8 : Int64), Reg.x3)
      | 2 => (0x44, (12 : Int64), Reg.x4) | 3 => (0x5c, (16 : Int64), Reg.x26)
      | 4 => (0x74, (20 : Int64), Reg.x27) | _ => (0x8c, (24 : Int64), Reg.x13)
    decodeMegaBlock cid pc 7 = some (subLimbOps pc off reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    dsimp only
    rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSub7 (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xa4 9 = some feSub7Ops := by rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPA (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xc4 11 = some feSubCaddPOpsA := by
  rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPB (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xec 9 = some feSubCaddPOpsB := by
  rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPC (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0x10e 9 = some feSubCaddPOpsC := by
  rcases hcid with rfl | rfl | rfl <;> decide
theorem cert_feSubRet (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    checkJalrAt cid 0x128 .x1 = true := by rcases hcid with rfl | rfl | rfl <;> decide

private theorem cert_csubPFA (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0) 8 = some (csubPFlagOpsA (csubBase isC0)) := by
  cases isC0 <;> decide
private theorem cert_csubPFB (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x20) 9 =
      some (csubPFlagOpsB (csubBase isC0)) := by cases isC0 <;> decide
private theorem cert_csubPSA (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x40) 10 =
      some (csubPSubOpsA (csubBase isC0)) := by cases isC0 <;> decide
private theorem cert_csubPSB (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x60) 9 =
      some (csubPSubOpsB (csubBase isC0)) := by cases isC0 <;> decide
private theorem cert_csubPSC (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x82) 7 =
      some (csubPSubOpsC (csubBase isC0)) := by cases isC0 <;> decide
theorem cert_csubPRet (isC0 : Bool) :
    checkJalrAt (csubCid isC0) (csubBase isC0 + 0x98) .x1 = true := by cases isC0 <;> decide

/-! ## 3. `.Lfe_sub_cadd_p` Execution (Shared by C0, C1, C2 & C0 Mode 2) -/

theorem feSubCaddP_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (u0 u1 u2 u3 u4 u5 u6 u7 t0 : W32)
    (a b : Nat) (ha : a < p256) (hb : b < p256) (ht0 : t0 = 0#32 ∨ t0 = 1#32)
    (heq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + b = a + t0.toNat * 2 ^ 256)
    (hpc : c0.pc = 0xc4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h5 : getSReg c0 .x5 = t0)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpSub a b) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr cid (dstPtr + w32 o) := fun o h4 hlt =>
    addr_off_stack cid dstPtr o hdLo (by lia) hd4 h4
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if u0.ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if u1.ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if u2.ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if (u3 + a3).ult a3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if (u4 + k3).ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if (u5 + k4).ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s6a, hs6a⟩ : ∃ v : W32, u6 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6a, hk6a⟩ : ∃ v : W32, (if s6a.ult k5 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ v : W32, s6a + t0 = v := ⟨_, rfl⟩
  obtain ⟨k6b, hk6b⟩ : ∃ v : W32, (if r6.ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, k6b + k6a = v := ⟨_, rfl⟩
  obtain ⟨r7, hr7⟩ : ∃ v : W32, u7 + k6 - t0 = v := ⟨_, rfl⟩
  let imA0 :=
    ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 - t0)).writeWord
      ((dstPtr + 4#32).extractLsb' 2 10) (u1 - k0)).writeWord
      ((dstPtr + 8#32).extractLsb' 2 10) (u2 - k1)
  obtain ⟨cA, trA, hcmA, hblkA, hpcA, htrA, hnpA, h6A, hfrA⟩ :=
    run_blk (P := fun c => getSReg c .x6 = a3 ∧
        ∀ r, regNotIn r [.x6, .x8, .x13, .x9, .x3] = true → getSReg c r = getSReg c0 r)
      (imF := imA0) (pc' := 0xec#32) (cert_feSubCaddPA cid hcid) hpc hnt hnp hld
      (pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ => trivial)
      (by decide) (by
        dsimp only [feSubCaddPOpsA]
        apply ev_sltu h8 h5 hk0
        apply ev_sub (by sreg) (by sreg)
        apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk1
        apply ev_sub (by sreg) (by sreg)
        apply ev_sw (by sreg) (i64w 4 4#32) (by sreg)
        apply ev_add (by sreg) (by sreg) (BitVec.zero_add k1)
        apply ev_sltu (by sreg) (by sreg) hk2
        apply ev_sub (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) ha3
        apply ev_sw (by sreg) (i64w 8 8#32) (by sreg)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have hldA : MegaImemLoaded cid imA0 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hld (hstk 0 (by decide) (by decide)))
      (hstk 4 (by decide) (by decide))) (hstk 8 (by decide) (by decide))
  have ha0A := (hfrA .x10 rfl).trans ha0
  have h4A := (hfrA .x4 rfl).trans h4
  have h26A := (hfrA .x26 rfl).trans h26
  have h27A := (hfrA .x27 rfl).trans h27
  let imB0 :=
    ((imA0.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 + a3)).writeWord
      ((dstPtr + 16#32).extractLsb' 2 10) (u4 + k3)).writeWord
      ((dstPtr + 20#32).extractLsb' 2 10) (u5 + k4)
  obtain ⟨cB, trB, hcmB, hblkB, hpcB, htrB, hnpB, h6B, hfrB⟩ :=
    run_blk (P := fun c => getSReg c .x6 = k5 ∧
        ∀ r, regNotIn r [.x13, .x6] = true → getSReg c r = getSReg cA r)
      (imF := imB0) (pc' := 0x10e#32) (cert_feSubCaddPB cid hcid) hpcA htrA hnpA hldA
      (pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ => trivial)
      (by decide) (by
        dsimp only [feSubCaddPOpsB]
        apply ev_add h4A h6A
        apply ev_sltu (by sreg) (by sreg) hk3
        apply ev_sw (by sreg) (i64w 12 12#32) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk4
        apply ev_sw (by sreg) (i64w 16 16#32) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk5
        apply ev_sw (by sreg) (i64w 20 20#32) (by sreg)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have hldB : MegaImemLoaded cid imB0 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldA (hstk 12 (by decide) (by decide)))
      (hstk 16 (by decide) (by decide))) (hstk 20 (by decide) (by decide))
  have ha0B := (hfrB .x10 rfl).trans ha0A
  have h11B := (hfrB .x11 rfl).trans ((hfrA .x11 rfl).trans h11)
  have h12B := (hfrB .x12 rfl).trans ((hfrA .x12 rfl).trans h12)
  have h5B := (hfrB .x5 rfl).trans ((hfrA .x5 rfl).trans h5)
  let imC0 :=
    (imB0.writeWord ((dstPtr + 24#32).extractLsb' 2 10) r6).writeWord
      ((dstPtr + 28#32).extractLsb' 2 10) r7
  obtain ⟨cC, trC, hcmC, hblkC, hpcC, htrC, hnpC, hfrC⟩ :=
    run_blk (P := fun c =>
        ∀ r, regNotIn r [.x11, .x13, .x6, .x12] = true → getSReg c r = getSReg cB r)
      (imF := imC0) (pc' := 0x128#32) (cert_feSubCaddPC cid hcid) hpcB htrB hnpB hldB
      (pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ => trivial)
      (by decide) (by
        dsimp only [feSubCaddPOpsC]
        apply ev_add h11B h6B hs6a
        apply ev_sltu (by sreg) (by sreg) hk6a
        apply ev_add (by sreg) (by sreg) hr6
        apply ev_sw (by sreg) (i64w 24 24#32) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk6b
        apply ev_add (by sreg) (by sreg) hk6
        apply ev_add (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) hr7
        apply ev_sw (by sreg) (i64w 28 28#32) (by sreg)
        apply ev_done
        exact fun r hr => by sframe hr)
  have h1C := (hfrC .x1 rfl).trans ((hfrB .x1 rfl).trans ((hfrA .x1 rfl).trans hra))
  have h2C := (hfrC .x2 rfl).trans ((hfrB .x2 rfl).trans (hfrA .x2 rfl))
  have hldC : MegaImemLoaded cid imC0 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldB (hstk 24 (by decide) (by decide)))
      (hstk 28 (by decide) (by decide))
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr (u0 - t0) (u1 - k0) (u2 - k1) (u3 + a3)
    (u4 + k3) (u5 + k4) r6 r7 hd4 hdHi
  have hmath := feSub_caddP_spec u0 u1 u2 u3 u4 u5 u6 u7 t0 a b ha hb ht0 heq
  dsimp only at hmath
  rw [hk0, hk1, hk2, ha3, hk3, hk4, hk5, hs6a, hk6a, hr6, hk6b, hk6, hr7] at hmath
  have hwsEq : [u0 - t0, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6, r7] =
      natToWords32 8 (fpSub a b) := by
    apply words32Nat_inj (by simp [natToWords32_length])
    rw [words32Nat_natToWords32,
      Nat.mod_eq_of_lt (Nat.lt_trans (by rw [← hmath.1]; exact hmath.2) p256_lt_pow256)]
    exact hmath.1
  have hret := coreIoExec_jalr cid 0x128 .x1 (cert_feSubRet cid hcid) cC imC0
    hpcC htrC hnpC hldC (by rw [h1C]; exact hraEven)
  refine ⟨_, { cC with pc := getSReg cC .x1 }, imC0,
    by
      rw [commProj_append, commProj_append, commProj_append, hcmA, hcmB, hcmC]
      rfl,
    cexec_trans (cexec_trans (cexec_trans hblkA hblkB) hblkC) hret,
    h1C, htrC, hnpC, hldC, hag8, by rw [hrd8, hwsEq],
    by rw [getSReg_with_pc]; exact h1C, by rw [getSReg_with_pc]; exact h2C⟩

/-! ## 4. `fe_sub` Execution (`pc = 0x0008`, Shared by C0, C1, C2) -/

private theorem subLimb_exact (ai bi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32) :
    let b1 : W32 := if ai.ult bin then 1#32 else 0#32
    let t := ai - bin
    let b2 : W32 := if t.ult bi then 1#32 else 0#32
    let d := t - bi
    let bout := b2 + b1
    (bout = 0#32 ∨ bout = 1#32) ∧
    d.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 := by
  have h1 := bv32_sub_borrow ai bin
  have h2 := bv32_sub_borrow (ai - bin) bi
  rcases hbin with rfl | rfl
  · have hlt0 : ai.ult 0#32 = false := by
      unfold BitVec.ult
      simp [BitVec.toNat_ofNat]
    simp only [show (0#32 : W32).toNat = 0 from rfl, BitVec.sub_zero, hlt0,
      Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    cases hb : ai.ult bi <;> simp [hb] at h2 ⊢ <;> lia
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 h2 ⊢
    cases hb1 : ai.ult 1#32 <;> cases hb2 : (ai - 1#32).ult bi <;>
      simp [hb1, hb2] at h1 h2 ⊢ <;> have := ai.isLt <;> have := bi.isLt <;> lia

private theorem subLimb_step (cid : CoreId) (pc : Nat) (off : Int64) (dstReg : Reg)
    (hcert : decodeMegaBlock cid pc 7 = some (subLimbOps pc off dstReg))
    (c0 : CSt) (im0 : Imem) (aPtr bPtr ai bi bin : W32) (hbin : bin = 0#32 ∨ bin = 1#32)
    (hdst : isWritableSReg dstReg = true)
    (hne : dstReg ≠ .x5 ∧ dstReg ≠ .x11 ∧ dstReg ≠ .x12 ∧ dstReg ≠ .x14 ∧ dstReg ≠ .x15)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (h11 : getSReg c0 .x11 = aPtr) (h12 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = bin)
    (haLoc : isLocalWordAddr (aPtr + off.toBitVec.setWidth 32))
    (hbLoc : isLocalWordAddr (bPtr + off.toBitVec.setWidth 32))
    (haVal : im0.readWord ((aPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = ai)
    (hbVal : im0.readWord ((bPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = bi) :
    ∃ tr c1 u bout,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = w32 (pc + 24) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x11 = aPtr ∧ getSReg c1 .x12 = bPtr ∧
      getSReg c1 dstReg = u ∧ getSReg c1 .x5 = bout ∧
      (bout = 0#32 ∨ bout = 1#32) ∧
      u.toNat + bi.toNat + bin.toNat = ai.toNat + bout.toNat * 2 ^ 32 ∧
      ∀ r, regNotIn r [.x13, .x14, .x15, .x5] = true → r ≠ dstReg →
        getSReg c1 r = getSReg c0 r := by
  rcases hne with ⟨hd5, hd11, hd12, hd14, hd15⟩
  obtain ⟨c1, tr, hcm, hblk, hpc1, htr1, hnp1, hd, h5', hfr⟩ :=
    run_blk (P := fun c => getSReg c dstReg = (ai - bin) - bi ∧
        getSReg c .x5 =
          (if (ai - bin).ult bi then 1#32 else 0#32) + (if ai.ult bin then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x13, .x14, .x15, .x5] = true → r ≠ dstReg →
          getSReg c r = getSReg c0 r)
      (imF := im0) (pc' := w32 (pc + 24)) hcert hpc hnt hnp hld
      (pre_lw h11 rfl haLoc fun _ => pre_lw (by sreg) rfl hbLoc fun _ => pre_pure rfl _ _ _)
      (BitVec.eq_of_toNat_eq (by simp [blockBytes, subLimbOps, BitVec.toNat_add])) (by
        dsimp only [subLimbOps]
        apply ev_lw h11 rfl haVal
        apply ev_lw (by sreg) rfl hbVal
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr hd => by sframe hr⟩)
  have hex := subLimb_exact ai bi bin hbin
  exact ⟨tr, c1, _, _, hcm, hblk, hpc1, htr1, hnp1,
    (hfr .x11 rfl (Ne.symm hd11)).trans h11, (hfr .x12 rfl (Ne.symm hd12)).trans h12,
    hd, h5', hex.1, hex.2, hfr⟩

private theorem fe_sub_core_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : CSt) (im0 : Imem) (dstPtr aPtr bPtr ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haCond : words32Nat as < p256 ∨ (words32Nat as = p256 ∧ 1 ≤ words32Nat bs))
    (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x08#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpSub (words32Nat as % p256) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  rcases haEq : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [haEq] at haLen)
  rcases hbEq : bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [hbEq] at hbLen)
  subst haEq hbEq
  have haC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 aPtr 8 k hk haHi]
    simp only [haRead]
  have hbC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((bPtr + w32 (4 * k)).extractLsb' 2 10) =
        [b0, b1, b2, b3, b4, b5, b6, b7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 bPtr 8 k hk hbHi]
    simp only [hbRead]
  have hlocA : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (aPtr + w32 o) := fun o h4 hlt =>
    addr_off_local aPtr o (by lia) ha4 h4
  have hlocB : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (bPtr + w32 o) := fun o h4 hlt =>
    addr_off_local bPtr o (by lia) hb4 h4
  obtain ⟨u0, hu0⟩ : ∃ v : W32, a0 - b0 = v := ⟨_, rfl⟩
  obtain ⟨c0b, hc0b⟩ : ∃ v : W32, (if a0.ult b0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s0, tr0, hcm0, hblk0, hpc0, htr0, hnp0, h0_8, h0_5, h0fr⟩ :=
    run_blk (P := fun c => getSReg c .x8 = u0 ∧ getSReg c .x5 = c0b ∧
        ∀ r, regNotIn r [.x13, .x14, .x5, .x8] = true → getSReg c r = getSReg c0 r)
      (imF := im0) (pc' := w32 0x14) (cert_feSub0 cid hcid) hpc hnt hnp hld
      (pre_lw ha1 (i64w 0 0#32) (hlocA 0 (by decide) (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 0 0#32) (hlocB 0 (by decide) (by decide)) fun _ =>
        pre_pure rfl _ _ _)
      (by decide) (by
        dsimp only [feSub0Ops]
        apply ev_lw ha1 (i64w 0 0#32) (haC 0 (by decide))
        apply ev_lw (by sreg) (i64w 0 0#32) (hbC 0 (by decide))
        apply ev_sltu (by sreg) (by sreg) hc0b
        apply ev_sub (by sreg) (by sreg) hu0
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hs0 : (c0b = 0#32 ∨ c0b = 1#32) ∧ u0.toNat + b0.toNat = a0.toNat + c0b.toNat * 2 ^ 32 := by
    have h := bv32_sub_borrow a0 b0
    rw [← hu0, ← hc0b]
    cases hb : a0.ult b0 <;> simp [hb] at h ⊢ <;> lia
  obtain ⟨tr1, s1, u1, c1b, hcm1, hex1, hpc1, hnt1, hnp1, s1_11, s1_12, hd1, hb1, hc1, hs1, hfr1⟩ :=
    subLimb_step cid 0x14 4 .x9 (cert_feSubLimb cid hcid 0) s0 im0 aPtr bPtr a1 b1 c0b hs0.1
      rfl (by decide) hpc0 htr0 hnp0 hld ((h0fr .x11 rfl).trans ha1) ((h0fr .x12 rfl).trans ha2)
      h0_5 (by rw [i64w 4 4#32]; exact hlocA 4 (by decide) (by decide))
      (by rw [i64w 4 4#32]; exact hlocB 4 (by decide) (by decide))
      (by rw [i64w 4 4#32]; exact haC 1 (by decide))
      (by rw [i64w 4 4#32]; exact hbC 1 (by decide))
  obtain ⟨tr2, s2, u2, c2b, hcm2, hex2, hpc2, hnt2, hnp2, s2_11, s2_12, hd2, hb2, hc2, hs2, hfr2⟩ :=
    subLimb_step cid 0x2c 8 .x3 (cert_feSubLimb cid hcid 1) s1 im0 aPtr bPtr a2 b2 c1b hc1
      rfl (by decide) hpc1 hnt1 hnp1 hld s1_11 s1_12 hb1
      (by rw [i64w 8 8#32]; exact hlocA 8 (by decide) (by decide))
      (by rw [i64w 8 8#32]; exact hlocB 8 (by decide) (by decide))
      (by rw [i64w 8 8#32]; exact haC 2 (by decide))
      (by rw [i64w 8 8#32]; exact hbC 2 (by decide))
  obtain ⟨tr3, s3, u3, c3b, hcm3, hex3, hpc3, hnt3, hnp3, s3_11, s3_12, hd3, hb3, hc3, hs3, hfr3⟩ :=
    subLimb_step cid 0x44 12 .x4 (cert_feSubLimb cid hcid 2) s2 im0 aPtr bPtr a3 b3 c2b hc2
      rfl (by decide) hpc2 hnt2 hnp2 hld s2_11 s2_12 hb2
      (by rw [i64w 12 12#32]; exact hlocA 12 (by decide) (by decide))
      (by rw [i64w 12 12#32]; exact hlocB 12 (by decide) (by decide))
      (by rw [i64w 12 12#32]; exact haC 3 (by decide))
      (by rw [i64w 12 12#32]; exact hbC 3 (by decide))
  obtain ⟨tr4, s4, u4, c4b, hcm4, hex4, hpc4, hnt4, hnp4, s4_11, s4_12, hd4v, hb4v, hc4, hs4,
      hfr4⟩ :=
    subLimb_step cid 0x5c 16 .x26 (cert_feSubLimb cid hcid 3) s3 im0 aPtr bPtr a4 b4 c3b hc3
      rfl (by decide) hpc3 hnt3 hnp3 hld s3_11 s3_12 hb3
      (by rw [i64w 16 16#32]; exact hlocA 16 (by decide) (by decide))
      (by rw [i64w 16 16#32]; exact hlocB 16 (by decide) (by decide))
      (by rw [i64w 16 16#32]; exact haC 4 (by decide))
      (by rw [i64w 16 16#32]; exact hbC 4 (by decide))
  obtain ⟨tr5, s5, u5, c5b, hcm5, hex5, hpc5, hnt5, hnp5, s5_11, s5_12, hd5, hb5, hc5, hs5, hfr5⟩ :=
    subLimb_step cid 0x74 20 .x27 (cert_feSubLimb cid hcid 4) s4 im0 aPtr bPtr a5 b5 c4b hc4
      rfl (by decide) hpc4 hnt4 hnp4 hld s4_11 s4_12 hb4v
      (by rw [i64w 20 20#32]; exact hlocA 20 (by decide) (by decide))
      (by rw [i64w 20 20#32]; exact hlocB 20 (by decide) (by decide))
      (by rw [i64w 20 20#32]; exact haC 5 (by decide))
      (by rw [i64w 20 20#32]; exact hbC 5 (by decide))
  obtain ⟨tr6, s6, u6, c6b, hcm6, hex6, hpc6, hnt6, hnp6, s6_11, s6_12, hd6, hb6, hc6, hs6, hfr6⟩ :=
    subLimb_step cid 0x8c 24 .x13 (cert_feSubLimb cid hcid 5) s5 im0 aPtr bPtr a6 b6 c5b hc5
      rfl (by decide) hpc5 hnt5 hnp5 hld s5_11 s5_12 hb5
      (by rw [i64w 24 24#32]; exact hlocA 24 (by decide) (by decide))
      (by rw [i64w 24 24#32]; exact hlocB 24 (by decide) (by decide))
      (by rw [i64w 24 24#32]; exact haC 6 (by decide))
      (by rw [i64w 24 24#32]; exact hbC 6 (by decide))
  obtain ⟨u7, hu7⟩ : ∃ v : W32, (a7 - c6b) - b7 = v := ⟨_, rfl⟩
  obtain ⟨c7b, hc7b⟩ : ∃ v : W32,
      (if (a7 - c6b).ult b7 then 1#32 else 0#32) + (if a7.ult c6b then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨s7, tr7, hcm7, hblk7, hpc7, htr7, hnp7, h7_11, h7_12, h7_5, hr7fr⟩ :=
    run_blk (P := fun c => getSReg c .x11 = u6 ∧ getSReg c .x12 = u7 ∧ getSReg c .x5 = c7b ∧
        ∀ r, regNotIn r [.x15, .x11, .x12, .x14, .x5] = true → getSReg c r = getSReg s6 r)
      (imF := im0) (pc' := 0xc4#32) (cert_feSub7 cid hcid) hpc6 hnt6 hnp6 hld
      (pre_imm_skip fun _ =>
        pre_lw (by sreg) (i64w 28 28#32) (hlocA 28 (by decide) (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 28 28#32) (hlocB 28 (by decide) (by decide)) fun _ =>
        pre_pure rfl _ _ _)
      (by decide) (by
        have hadd0 : ∀ pc x, evalMegaImmOp pc .addi x 0 = x := fun _ x => by
          change x + (0 : Int64).toBitVec.setWidth 32 = x
          rw [i64w 0 0#32, BitVec.add_zero]
        dsimp only [feSub7Ops]
        apply ev_imm hd6 (hadd0 _ _)
        apply ev_lw (by sreg) (i64w 28 28#32) (haC 7 (by decide))
        apply ev_lw (by sreg) (i64w 28 28#32) (hbC 7 (by decide))
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_sub (by sreg) (by sreg) hu7
        apply ev_add (by sreg) (by sreg) hc7b
        apply ev_imm (by sreg) (hadd0 _ _)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hs7 := subLimb_exact a7 b7 c6b hc6
  dsimp only at hs7
  rw [hu7, hc7b] at hs7
  have htele : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] +
      words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + c7b.toNat * 2 ^ 256 := by
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 32 *
      (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by decide
    rw [h256]
    grind
  have hf : ∀ r, regNotIn r [.x13, .x14, .x15, .x5, .x8, .x9, .x3, .x4, .x26, .x27, .x11, .x12] =
      true → getSReg s7 r = getSReg c0 r := fun r hr => by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨h13, h14, h15, h5, h8, h9, h3, h4, h26, h27, h11, h12⟩
    have h4a : regNotIn r [.x13, .x14, .x15, .x5] = true := by
      simp [regNotIn, h13, h14, h15, h5]
    exact (hr7fr r (by simp [regNotIn, h15, h11, h12, h14, h5])).trans
      ((hfr6 r h4a (Ne.symm (reg_bne_ne h13))).trans
        ((hfr5 r h4a (Ne.symm (reg_bne_ne h27))).trans
          ((hfr4 r h4a (Ne.symm (reg_bne_ne h26))).trans
            ((hfr3 r h4a (Ne.symm (reg_bne_ne h4))).trans
              ((hfr2 r h4a (Ne.symm (reg_bne_ne h3))).trans
                ((hfr1 r h4a (Ne.symm (reg_bne_ne h9))).trans
                  (h0fr r (by simp [regNotIn, h13, h14, h5, h8]))))))))
  have ⟨a', b', ha'Lt, hb'Lt, htele', hfpEq⟩ :
      ∃ a' b', a' < p256 ∧ b' < p256 ∧
        words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + b' = a' + c7b.toNat * 2 ^ 256 ∧
        fpSub a' b' = fpSub (words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] % p256)
          (words32Nat [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    rcases haCond with hlt | ⟨heqP, hb1⟩
    · exact ⟨_, _, hlt, hbLt, htele, by rw [Nat.mod_eq_of_lt hlt]⟩
    · refine ⟨p256 - 1, words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1, by decide, by lia,
        by lia, ?_⟩
      rw [heqP, Nat.mod_self]
      unfold fpSub
      rw [Nat.mod_eq_of_lt (by decide : p256 - 1 < p256),
        Nat.mod_eq_of_lt (by lia : words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1 < p256),
        Nat.mod_eq_of_lt hbLt, Nat.zero_mod, Nat.zero_add]
      have heq1 : p256 - 1 + (p256 - (words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1)) =
          (p256 - words32Nat [b0, b1, b2, b3, b4, b5, b6, b7]) + p256 := by lia
      rw [heq1, Nat.add_mod_right]
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    feSubCaddP_exec cid hcid s7 im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 c7b
      a' b' ha'Lt hb'Lt hs7.1 htele' hpc7 htr7 hnp7 hld
      ((hf .x10 rfl).trans ha0) ((hf .x1 rfl).trans hra) hraEven
      ((hr7fr .x8 rfl).trans ((hfr6 .x8 rfl (by decide)).trans ((hfr5 .x8 rfl (by decide)).trans
        ((hfr4 .x8 rfl (by decide)).trans ((hfr3 .x8 rfl (by decide)).trans
          ((hfr2 .x8 rfl (by decide)).trans ((hfr1 .x8 rfl (by decide)).trans h0_8)))))))
      ((hr7fr .x9 rfl).trans ((hfr6 .x9 rfl (by decide)).trans ((hfr5 .x9 rfl (by decide)).trans
        ((hfr4 .x9 rfl (by decide)).trans ((hfr3 .x9 rfl (by decide)).trans
          ((hfr2 .x9 rfl (by decide)).trans hd1))))))
      ((hr7fr .x3 rfl).trans ((hfr6 .x3 rfl (by decide)).trans ((hfr5 .x3 rfl (by decide)).trans
        ((hfr4 .x3 rfl (by decide)).trans ((hfr3 .x3 rfl (by decide)).trans hd2)))))
      ((hr7fr .x4 rfl).trans ((hfr6 .x4 rfl (by decide)).trans ((hfr5 .x4 rfl (by decide)).trans
        ((hfr4 .x4 rfl (by decide)).trans hd3))))
      ((hr7fr .x26 rfl).trans ((hfr6 .x26 rfl (by decide)).trans
        ((hfr5 .x26 rfl (by decide)).trans hd4v)))
      ((hr7fr .x27 rfl).trans ((hfr6 .x27 rfl (by decide)).trans hd5))
      h7_11 h7_12 h7_5 hdLo hd4 hdHi
  have hrun := cexec_trans (cexec_trans (cexec_trans (cexec_trans (cexec_trans (cexec_trans
    (cexec_trans hblk0 hex1) hex2) hex3) hex4) hex5) hex6) (cexec_trans hblk7 hexC)
  rw [hfpEq] at hrdC
  exact ⟨_, c1, im1,
    by
      simp only [commProj_append, hcm0, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcmC]
      rfl,
    hrun, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans (hf .x2 rfl)⟩

theorem fe_sub_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : CSt) (im0 : Imem) (dstPtr aPtr bPtr ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x08#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpSub (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  simpa [Nat.mod_eq_of_lt haLt] using
    fe_sub_core_exec cid hcid c0 im0 dstPtr aPtr bPtr ra as bs haLen hbLen (Or.inl haLt) hbLt
      hpc hnt hnp hld ha0 ha1 ha2 hra hraEven hdLo hd4 hdHi ha4 haHi haRead hb4 hbHi hbRead

theorem fe_sub_constP_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : CSt) (im0 : Imem) (dstPtr pPtr bPtr ra : W32) (bs : L32)
    (hbLen : bs.length = 8) (hbPos : 1 ≤ words32Nat bs) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x08#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = pPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hp4 : pPtr.toNat % 4 = 0) (hpHi : pPtr.toNat + 32 ≤ 0x1000)
    (hpRead : readWords im0 pPtr 8 = constPWords)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpSub 0 (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  have hpEq : words32Nat constPWords = p256 := by decide
  simpa [hpEq, Nat.mod_self] using
    fe_sub_core_exec cid hcid c0 im0 dstPtr pPtr bPtr ra constPWords bs rfl hbLen
      (Or.inr ⟨hpEq, hbPos⟩) hbLt hpc hnt hnp hld ha0 ha1 ha2 hra hraEven hdLo hd4 hdHi
      hp4 hpHi hpRead hb4 hbHi hbRead

/-! ## 5. `.Lcsub_p_reg` Execution (Shared by C0 at `0x012c` & C2 at `0x01e4`) -/

private theorem bv32_ult_1_eq_beq0 (x : W32) : x.ult 1#32 = (x == 0#32) := by
  unfold BitVec.ult
  by_cases hx : x = 0#32
  · subst hx
    decide
  · have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
    rw [beq_false_of_ne hx, decide_eq_false (by simp [BitVec.toNat_ofNat]; lia)]

private theorem bv32_zero_ult_eq_bne0 (x : W32) : (0#32 : W32).ult x = (x != 0#32) := by
  unfold BitVec.ult
  by_cases hx : x = 0#32
  · subst hx
    decide
  · have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
    simp [bne, beq_false_of_ne hx, BitVec.toNat_ofNat]
    lia

theorem csubPReg_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (dstPtr ra : W32)
    (u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (h2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = w32 (csubBase isC0)) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (csubCid isC0) im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1)
    (h3 : getSReg c0 .x3 = u2) (h4 : getSReg c0 .x4 = u3)
    (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes (csubCid isC0) ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    let val := (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec (csubCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (csubCid isC0) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (csubCid isC0) im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 val ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  dsimp only
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr (csubCid isC0) (dstPtr + w32 o) :=
    fun o h4 hlt => addr_off_stack (csubCid isC0) dstPtr o hdLo (by lia) hd4 h4
  obtain ⟨f0, hf0⟩ : ∃ v : W32,
      (if ((if (u0 &&& u1 &&& u2) + 1#32 == 0#32 then 1#32 else 0#32) |||
        (u3 ||| u4 ||| u5)) != 0#32 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ v : W32, csubPFlag u0 u1 u2 u3 u4 u5 u6 u7 carry = v := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ v : W32, (if (u0 + t0).ult t0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (if (u1 + k0).ult k0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if (u2 + k1).ult k1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : W32, t0 - k2 = v := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ v : W32, (if u3.ult b3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ v : W32, (if u4.ult k3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ v : W32, (if u5.ult k4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v : W32, t0 + k5 = v := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ v : W32, (if u6.ult b6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ v : W32, t0 - k6 = v := ⟨_, rfl⟩
  obtain ⟨cFA, trFA, hcmFA, hblkFA, hpcFA, htrFA, hnpFA, h5FA, hfrFA⟩ :=
    run_blk (P := fun c => getSReg c .x5 = f0 ∧
        ∀ r, regNotIn r [.x13, .x5] = true → getSReg c r = getSReg c0 r)
      (imF := im0) (pc' := w32 (csubBase isC0 + 0x20)) (cert_csubPFA isC0) hpc hnt hnp hld
      (pre_pure rfl _ _ _) (by cases isC0 <;> decide) (by
        dsimp only [csubPFlagOpsA]
        apply ev_and h8 h9
        apply ev_and (by sreg) (by sreg)
        apply ev_imm (by sreg) (show evalMegaImmOp _ .addi (u0 &&& u1 &&& u2) 1 =
          (u0 &&& u1 &&& u2) + 1#32 by
            change _ + (1 : Int64).toBitVec.setWidth 32 = _
            rw [i64w 1 1#32])
        apply ev_imm (by sreg) (show evalMegaImmOp _ .sltiu ((u0 &&& u1 &&& u2) + 1#32) 1 =
            if (u0 &&& u1 &&& u2) + 1#32 == 0#32 then 1#32 else 0#32 by
          change (if ((u0 &&& u1 &&& u2) + 1#32).ult ((1 : Int64).toBitVec.setWidth 32)
            then 1#32 else 0#32) = _
          rw [i64w 1 1#32, bv32_ult_1_eq_beq0])
        apply ev_or (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_sltu (v := f0) (by sreg) (by sreg) (by rw [bv32_zero_ult_eq_bne0]; exact hf0)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have h11FA := (hfrFA .x11 rfl).trans h11
  have h12FA := (hfrFA .x12 rfl).trans h12
  have h14FA := (hfrFA .x14 rfl).trans h14
  let q6 := (if (u6 + f0).ult f0 then (1#32 : W32) else 0#32) |||
    (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32)
  have ht0f : ((if (u7 + q6).ult q6 then 1#32 else 0#32) ||| carry) = t0 := by
    dsimp only [q6]
    simp only [← hf0]
    exact ht0
  obtain ⟨cFB, trFB, hcmFB, hblkFB, hpcFB, htrFB, hnpFB, h5FB, hfrFB⟩ :=
    run_blk (P := fun c => getSReg c .x5 = t0 ∧
        ∀ r, regNotIn r [.x13, .x6, .x15, .x5] = true → getSReg c r = getSReg cFA r)
      (imF := im0) (pc' := w32 (csubBase isC0 + 0x40)) (cert_csubPFB isC0) hpcFA htrFA hnpFA hld
      (pre_pure rfl _ _ _) (by cases isC0 <;> decide) (by
        dsimp only [csubPFlagOpsB]
        apply ev_add h11FA h5FA
        apply ev_sltu (by sreg) (by sreg)
        apply ev_imm (by sreg) (show evalMegaImmOp _ .addi 0#32 (-2) = 0xfffffffe#32 by
          change 0#32 + (-2 : Int64).toBitVec.setWidth 32 = 0xfffffffe#32
          decide)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_or (by sreg) (by sreg) ht0f
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have ha0FB := (hfrFB .x10 rfl).trans ((hfrFA .x10 rfl).trans ha0)
  have h8FB := (hfrFB .x8 rfl).trans ((hfrFA .x8 rfl).trans h8)
  have h9FB := (hfrFB .x9 rfl).trans ((hfrFA .x9 rfl).trans h9)
  have h3FB := (hfrFB .x3 rfl).trans ((hfrFA .x3 rfl).trans h3)
  let imSA0 :=
    ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 + t0)).writeWord
      ((dstPtr + 4#32).extractLsb' 2 10) (u1 + k0)).writeWord
      ((dstPtr + 8#32).extractLsb' 2 10) (u2 + k1)
  obtain ⟨cSA, trSA, hcmSA, hblkSA, hpcSA, htrSA, hnpSA, h6SA, hfrSA⟩ :=
    run_blk (P := fun c => getSReg c .x6 = b3 ∧
        ∀ r, regNotIn r [.x8, .x6, .x9, .x3] = true → getSReg c r = getSReg cFB r)
      (imF := imSA0) (pc' := w32 (csubBase isC0 + 0x60)) (cert_csubPSA isC0) hpcFB htrFB hnpFB hld
      (pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ => trivial)
      (by cases isC0 <;> decide) (by
        dsimp only [csubPSubOpsA]
        apply ev_add h8FB h5FB
        apply ev_sltu (by sreg) (by sreg) hk0
        apply ev_sw (by sreg) (i64w 0 0#32) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk1
        apply ev_sw (by sreg) (i64w 4 4#32) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk2
        apply ev_sub (by sreg) (by sreg) hb3
        apply ev_sw (by sreg) (i64w 8 8#32) (by sreg)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have hldSA : MegaImemLoaded (csubCid isC0) imSA0 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hld (hstk 0 (by decide) (by decide)))
      (hstk 4 (by decide) (by decide))) (hstk 8 (by decide) (by decide))
  have ha0SA := (hfrSA .x10 rfl).trans ha0FB
  have h4SA := (hfrSA .x4 rfl).trans ((hfrFB .x4 rfl).trans ((hfrFA .x4 rfl).trans h4))
  have h26SA := (hfrSA .x26 rfl).trans ((hfrFB .x26 rfl).trans ((hfrFA .x26 rfl).trans h26))
  have h27SA := (hfrSA .x27 rfl).trans ((hfrFB .x27 rfl).trans ((hfrFA .x27 rfl).trans h27))
  let imSB0 :=
    ((imSA0.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 - b3)).writeWord
      ((dstPtr + 16#32).extractLsb' 2 10) (u4 - k3)).writeWord
      ((dstPtr + 20#32).extractLsb' 2 10) (u5 - k4)
  obtain ⟨cSB, trSB, hcmSB, hblkSB, hpcSB, htrSB, hnpSB, h6SB, hfrSB⟩ :=
    run_blk (P := fun c => getSReg c .x6 = k5 ∧
        ∀ r, regNotIn r [.x13, .x6] = true → getSReg c r = getSReg cSA r)
      (imF := imSB0) (pc' := w32 (csubBase isC0 + 0x82)) (cert_csubPSB isC0) hpcSA htrSA hnpSA hldSA
      (pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ => trivial)
      (by cases isC0 <;> decide) (by
        dsimp only [csubPSubOpsB]
        apply ev_sub h4SA h6SA
        apply ev_sltu (by sreg) (by sreg) hk3
        apply ev_sw (by sreg) (i64w 12 12#32) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk4
        apply ev_sw (by sreg) (i64w 16 16#32) (by sreg)
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk5
        apply ev_sw (by sreg) (i64w 20 20#32) (by sreg)
        apply ev_done
        exact ⟨by sreg, fun r hr => by sframe hr⟩)
  have hldSB : MegaImemLoaded (csubCid isC0) imSB0 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldSA (hstk 12 (by decide) (by decide)))
      (hstk 16 (by decide) (by decide))) (hstk 20 (by decide) (by decide))
  have h5SB := (hfrSB .x5 rfl).trans ((hfrSA .x5 rfl).trans h5FB)
  have ha0SB := (hfrSB .x10 rfl).trans ha0SA
  have h11SB := (hfrSB .x11 rfl).trans ((hfrSA .x11 rfl).trans ((hfrFB .x11 rfl).trans h11FA))
  have h12SB := (hfrSB .x12 rfl).trans ((hfrSA .x12 rfl).trans ((hfrFB .x12 rfl).trans h12FA))
  let imSC0 :=
    (imSB0.writeWord ((dstPtr + 24#32).extractLsb' 2 10) (u6 - b6)).writeWord
      ((dstPtr + 28#32).extractLsb' 2 10) (u7 + a7)
  have hb6c : k5 + t0 = b6 := (BitVec.add_comm k5 t0).trans hb6
  obtain ⟨cSC, trSC, hcmSC, hblkSC, hpcSC, htrSC, hnpSC, hfrSC⟩ :=
    run_blk (P := fun c =>
        ∀ r, regNotIn r [.x6, .x13, .x5, .x12] = true → getSReg c r = getSReg cSB r)
      (imF := imSC0) (pc' := w32 (csubBase isC0 + 0x98)) (cert_csubPSC isC0) hpcSB htrSB hnpSB hldSB
      (pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_bin_skip fun _ =>
        pre_sw (by sreg) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ => trivial)
      (by cases isC0 <;> decide) (by
        dsimp only [csubPSubOpsC]
        apply ev_add h6SB h5SB hb6c
        apply ev_sub (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg) hk6
        apply ev_sw (by sreg) (i64w 24 24#32) (by sreg)
        apply ev_sub (by sreg) (by sreg) ha7
        apply ev_add (by sreg) (by sreg)
        apply ev_sw (by sreg) (i64w 28 28#32) (by sreg)
        apply ev_done
        exact fun r hr => by sframe hr)
  have h1SC := (hfrSC .x1 rfl).trans ((hfrSB .x1 rfl).trans ((hfrSA .x1 rfl).trans
    ((hfrFB .x1 rfl).trans ((hfrFA .x1 rfl).trans hra))))
  have h2SC := (hfrSC .x2 rfl).trans ((hfrSB .x2 rfl).trans ((hfrSA .x2 rfl).trans
    ((hfrFB .x2 rfl).trans (hfrFA .x2 rfl))))
  have hldSC : MegaImemLoaded (csubCid isC0) imSC0 :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldSB (hstk 24 (by decide) (by decide)))
      (hstk 28 (by decide) (by decide))
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr (u0 + t0) (u1 + k0) (u2 + k1) (u3 - b3)
    (u4 - k3) (u5 - k4) (u6 - b6) (u7 + a7) hd4 hdHi
  have hflag := csubPFlag_spec u0 u1 u2 u3 u4 u5 u6 u7 carry hc
  dsimp only at hflag
  rw [ht0] at hflag
  have hsub : words32Nat [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
    let S := words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
    have hpLt := p256_lt_pow256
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
  have hwsEq : [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      natToWords32 8 ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] +
        carry.toNat * 2 ^ 256) % p256) := by
    apply words32Nat_inj (by simp [natToWords32_length])
    rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide))
      p256_lt_pow256)]
    exact hsub
  have hret := coreIoExec_jalr (csubCid isC0) (csubBase isC0 + 0x98) .x1 (cert_csubPRet isC0)
    cSC imSC0 hpcSC htrSC hnpSC hldSC (by rw [h1SC]; exact hraEven)
  refine ⟨_, { cSC with pc := getSReg cSC .x1 }, imSC0,
    by
      rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
        hcmFA, hcmFB, hcmSA, hcmSB, hcmSC]
      rfl,
    cexec_trans (cexec_trans (cexec_trans (cexec_trans (cexec_trans hblkFA hblkFB) hblkSA) hblkSB)
      hblkSC) hret,
    h1SC, htrSC, hnpSC, hldSC, hag8, by rw [hrd8, hwsEq],
    by rw [getSReg_with_pc]; exact h1SC, by rw [getSReg_with_pc]; exact h2SC⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
