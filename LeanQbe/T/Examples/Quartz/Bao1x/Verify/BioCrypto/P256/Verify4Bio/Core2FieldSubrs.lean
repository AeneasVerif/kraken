/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs

/-!
# Core 2 `fe_add` & `fe_double` (`P256.Verify4Bio.Core2FieldSubrs`)

Exact `CoreIoExec` proofs for Core 2's branchless `fe_add` (`0x012c`) and `fe_double`
(`0x0280`), both delegating final conditional subtraction to `csubPReg_exec false` at `0x01e4`.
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

/-! ## 1. Certified Chunked Blocks (`<= 9` Ops Each) -/

noncomputable def addLimbOps (pc : Nat) (off : Int64) (dstReg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x13 .x11 off, 2), (pc + 0x02, .lw .x14 .x12 off, 2),
   (pc + 0x04, .bin .add .x14 .x14 .x5, 4), (pc + 0x08, .bin .sltu .x15 .x14 .x5, 4),
   (pc + 0x0c, .bin .add dstReg .x13 .x14, 4), (pc + 0x10, .bin .sltu .x5 dstReg .x14, 4),
   (pc + 0x14, .bin .add .x5 .x5 .x15, 4)]

noncomputable def c2Add0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x12c, .lw .x13 .x11 0, 2), (0x12e, .lw .x14 .x12 0, 2),
   (0x130, .bin .add .x8 .x13 .x14, 4), (0x134, .bin .sltu .x5 .x8 .x14, 4)]

noncomputable def c2Add6Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x1b0, .lw .x13 .x11 24, 2), (0x1b2, .lw .x14 .x12 24, 2),
   (0x1b4, .bin .add .x14 .x14 .x5, 4), (0x1b8, .bin .sltu .x6 .x14 .x5, 4),
   (0x1bc, .bin .add .x15 .x13 .x14, 4), (0x1c0, .bin .sltu .x5 .x15 .x14, 4),
   (0x1c4, .bin .add .x5 .x5 .x6, 4)]

noncomputable def c2Add7Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x1c8, .lw .x11 .x11 28, 2), (0x1ca, .lw .x12 .x12 28, 2),
   (0x1cc, .bin .add .x12 .x12 .x5, 4), (0x1d0, .bin .sltu .x6 .x12 .x5, 4),
   (0x1d4, .bin .add .x12 .x11 .x12, 4), (0x1d8, .bin .sltu .x5 .x12 .x11, 4),
   (0x1dc, .bin .add .x14 .x5 .x6, 4), (0x1e0, .imm .addi .x11 .x15 0, 4)]

noncomputable def dblLimbOps (pc : Nat) (off : Int64) (dstReg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x13 .x11 off, 4), (pc + 0x04, .imm .slli dstReg .x13 1, 4),
   (pc + 0x08, .bin .or dstReg dstReg .x5, 4), (pc + 0x0c, .imm .srli .x5 .x13 31, 4)]

noncomputable def c2Dbl0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x280, .lw .x13 .x11 0, 4), (0x284, .imm .slli .x8 .x13 1, 4),
   (0x288, .imm .srli .x5 .x13 31, 4)]

noncomputable def c2Dbl56Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x2cc, .lw .x13 .x11 20, 2), (0x2ce, .bin .add .x14 .x0 .x13, 2),
   (0x2d0, .imm .slli .x27 .x14 1, 4), (0x2d4, .bin .or .x27 .x27 .x5, 4),
   (0x2d8, .imm .srli .x5 .x14 31, 4), (0x2dc, .lw .x13 .x11 24, 4),
   (0x2e0, .imm .slli .x14 .x13 1, 4), (0x2e4, .bin .or .x15 .x14 .x5, 4),
   (0x2e8, .imm .srli .x5 .x13 31, 4)]

noncomputable def c2Dbl7Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x2ec, .lw .x13 .x11 28, 4), (0x2f0, .imm .slli .x12 .x13 1, 4),
   (0x2f4, .bin .or .x12 .x12 .x5, 4), (0x2f8, .imm .srli .x14 .x13 31, 4),
   (0x2fc, .bin .add .x11 .x0 .x15, 2)]

private theorem cert_c2Add0 : decodeMegaBlock 2 0x12c 4 = some c2Add0Ops := by decide
private theorem cert_c2AddLimb (i : Fin 5) :
    let (pc, off, reg) := match i.1 with
      | 0 => (0x138, (4 : Int64), Reg.x9) | 1 => (0x150, (8 : Int64), Reg.x3)
      | 2 => (0x168, (12 : Int64), Reg.x4) | 3 => (0x180, (16 : Int64), Reg.x26)
      | _ => (0x198, (20 : Int64), Reg.x27)
    decodeMegaBlock 2 pc 7 = some (addLimbOps pc off reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => dsimp only; decide
private theorem cert_c2Add6 : decodeMegaBlock 2 0x1b0 7 = some c2Add6Ops := by decide
private theorem cert_c2Add7 : decodeMegaBlock 2 0x1c8 8 = some c2Add7Ops := by decide
private theorem cert_c2Dbl0 : decodeMegaBlock 2 0x280 3 = some c2Dbl0Ops := by decide
private theorem cert_c2DblLimb (i : Fin 4) :
    let (pc, off, reg) := match i.1 with
      | 0 => (0x28c, (4 : Int64), Reg.x9) | 1 => (0x29c, (8 : Int64), Reg.x3)
      | 2 => (0x2ac, (12 : Int64), Reg.x4) | _ => (0x2bc, (16 : Int64), Reg.x26)
    decodeMegaBlock 2 pc 4 = some (dblLimbOps pc off reg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only; decide
private theorem cert_c2Dbl56 : decodeMegaBlock 2 0x2cc 9 = some c2Dbl56Ops := by decide
private theorem cert_c2Dbl7 : decodeMegaBlock 2 0x2ec 5 = some c2Dbl7Ops := by decide
private theorem cert_c2FeDblJmp : checkJalAt 2 0x2fe .x0 (-282) 2 = true := by decide

/-! ## 2. Compact Continuation Step Kit -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }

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
private theorem pre_bin_skip {pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre 2 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 2 ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_imm_skip {pc sz iop rd rs1 imm rest c im pops}
    (hrest : ∀ v, MegaBlockPre 2 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 2 ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops := by
  have h := hrest (evalMegaImmOp c.pc iop (getSReg c rs1) imm)
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_lw {pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre 2 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 2 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem) (P : CSt → Prop) :
    Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, im, [], trF) ∧ commProj trF = [] ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) : EvBlk [] c im P :=
  ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_or {pc sz rd rs1 rs2 rest c im P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : (v1 ||| v2) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .bin .or rd rs1 rs2, sz) :: rest) c im P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im P := ev_imm h1 hv hrest
private theorem ev_slli {pc sz rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 <<< imm.toBitVec.toNat) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm .slli rd rs1 imm, sz) :: rest) c im P := ev_imm h1 hv hrest
private theorem ev_srli {pc sz rd rs1 imm rest c im P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 >>> imm.toBitVec.toNat) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .imm .srli rd rs1 imm, sz) :: rest) c im P := ev_imm h1 hv hrest
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {n pc : Nat} {pc' : W32} {ops : List (Nat × MegaMiniOp × Nat)}
    (hcert : decodeMegaBlock 2 pc n = some ops) {c0 : CSt} {im0 : Imem} {P : CSt → Prop}
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hpre : MegaBlockPre 2 ops c0 im0 [])
    (hpc' : w32 pc + w32 (blockBytes ops) = pc') (hev : EvBlk ops c0 im0 P) :
    ∃ cF trF, commProj trF = [] ∧
      CoreIoExec 2 trF (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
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
    | apply (gr_ne' _ rfl _ _).trans
    | (apply gr_ne_last; focus (first | assumption | (apply Ne.symm; assumption)))
    | exact gr_same _ rfl _ _
    | (apply gr_same; focus assumption)
    | assumption
    | rfl)

local macro "sframe" h:ident : tactic =>
  `(tactic| (repeat first
    | apply gr_ne_mem $h rfl
    | (apply gr_ne_last; focus assumption)) <;> rfl)

/-! ## 3. Core 2 `fe_add` (`0x012c` → `.Lcsub_p_reg` at `0x01e4`) -/

theorem addLimb_exact (ai bi cin : W32) (hcin : cin = 0#32 ∨ cin = 1#32) :
    let t := bi + cin
    let c1 : W32 := if t.ult cin then 1#32 else 0#32
    let s := ai + t
    let c2 : W32 := if s.ult t then 1#32 else 0#32
    let cout := c2 + c1
    (cout = 0#32 ∨ cout = 1#32) ∧
    s.toNat + cout.toNat * 2 ^ 32 = ai.toNat + bi.toNat + cin.toNat := by
  have h1 := bv32_add_carry bi cin
  have h2 := bv32_add_carry ai (bi + cin)
  rcases hcin with rfl | rfl
  · have hlt0 : bi.ult 0#32 = false := by
      unfold BitVec.ult
      simp [BitVec.toNat_ofNat]
    simp only [show (0#32 : W32).toNat = 0 from rfl, BitVec.add_zero, hlt0,
      Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    cases hb : (ai + bi).ult bi <;> simp [hb] at h2 ⊢ <;> lia
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 h2 ⊢
    cases hb1 : (bi + 1#32).ult 1#32 <;> cases hb2 : (ai + (bi + 1#32)).ult (bi + 1#32) <;>
      simp [hb1, hb2] at h1 h2 ⊢ <;> have := ai.isLt <;> have := bi.isLt <;> lia

private theorem addLimb_step (pc : Nat) (off : Int64) (dstReg : Reg)
    (hcert : decodeMegaBlock 2 pc 7 = some (addLimbOps pc off dstReg))
    (c0 : CSt) (im0 : Imem) (aPtr bPtr ai bi cin : W32) (hcin : cin = 0#32 ∨ cin = 1#32)
    (hdst : isWritableSReg dstReg = true)
    (hne : dstReg ≠ .x5 ∧ dstReg ≠ .x11 ∧ dstReg ≠ .x12 ∧ dstReg ≠ .x14 ∧ dstReg ≠ .x15)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (h11 : getSReg c0 .x11 = aPtr) (h12 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = cin)
    (haLoc : isLocalWordAddr (aPtr + off.toBitVec.setWidth 32))
    (hbLoc : isLocalWordAddr (bPtr + off.toBitVec.setWidth 32))
    (haVal : im0.readWord ((aPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = ai)
    (hbVal : im0.readWord ((bPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = bi) :
    ∃ tr c1s u cout,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1s ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1s.pc = w32 (pc + 24) ∧ c1s.trapped = false ∧ c1s.pendingWb = none ∧
      getSReg c1s .x11 = aPtr ∧ getSReg c1s .x12 = bPtr ∧
      getSReg c1s dstReg = u ∧ getSReg c1s .x5 = cout ∧
      (cout = 0#32 ∨ cout = 1#32) ∧
      u.toNat + cout.toNat * 2 ^ 32 = ai.toNat + bi.toNat + cin.toNat ∧
      ∀ r, regNotIn r [.x13, .x14, .x15, .x5] = true → r ≠ dstReg →
        getSReg c1s r = getSReg c0 r := by
  rcases hne with ⟨hd5, hd11, hd12, hd14, hd15⟩
  obtain ⟨c1s, tr, hcm, hblk, hpc1, htr1, hnp1, hs, h5', hfr⟩ :=
    run_blk (P := fun s => getSReg s dstReg = ai + (bi + cin) ∧
        getSReg s .x5 = (if (ai + (bi + cin)).ult (bi + cin) then 1#32 else 0#32) +
          (if (bi + cin).ult cin then 1#32 else 0#32) ∧
        ∀ r, regNotIn r [.x13, .x14, .x15, .x5] = true → r ≠ dstReg →
          getSReg s r = getSReg c0 r)
      (pc' := w32 (pc + 24)) hcert hpc hnt hnp hld
      (pre_lw h11 rfl haLoc fun _ => pre_lw (by sreg) rfl hbLoc fun _ =>
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      (BitVec.eq_of_toNat_eq (by simp [blockBytes, addLimbOps, BitVec.toNat_add])) (by
        dsimp only [addLimbOps]
        apply ev_lw h11 rfl haVal
        apply ev_lw (by sreg) rfl hbVal
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr hd => by sframe hr⟩)
  have hex := addLimb_exact ai bi cin hcin
  exact ⟨tr, c1s, _, _, hcm, hblk, hpc1, htr1, hnp1,
    (hfr .x11 rfl (Ne.symm hd11)).trans h11, (hfr .x12 rfl (Ne.symm hd12)).trans h12,
    hs, h5', hex.1, hex.2, hfr⟩

theorem c2_fe_add_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr bPtr ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = 0x12c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpAdd (words32Nat as) (words32Nat bs)) ∧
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
  obtain ⟨u0, hu0⟩ : ∃ v : W32, a0 + b0 = v := ⟨_, rfl⟩
  obtain ⟨c0a, hc0a⟩ : ∃ v : W32, (if (a0 + b0).ult b0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s0, tr0, hcm0, hblk0, hpc0, htr0, hnp0, h0_8, h0_5, h0fr⟩ :=
    run_blk (P := fun s => getSReg s .x8 = u0 ∧ getSReg s .x5 = c0a ∧
        ∀ r, regNotIn r [.x13, .x14, .x5, .x8] = true → getSReg s r = getSReg c0 r)
      (pc' := w32 0x138) cert_c2Add0 hpc hnt hnp hld
      (pre_lw ha1 (i64w 0 0#32) (hlocA 0 (by decide) (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 0 0#32) (hlocB 0 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Add0Ops]
        apply ev_lw ha1 (i64w 0 0#32) (haC 0 (by decide))
        apply ev_lw (by sreg) (i64w 0 0#32) (hbC 0 (by decide))
        apply ev_add (by sreg) (by sreg) hu0
        apply ev_sltu (v := c0a) (by sreg) (by sreg) (by rw [← hu0]; exact hc0a)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have ha0e : (c0a = 0#32 ∨ c0a = 1#32) ∧ u0.toNat + c0a.toNat * 2 ^ 32 = a0.toNat + b0.toNat := by
    have h := bv32_add_carry a0 b0
    rw [← hu0, ← hc0a]
    cases hb : (a0 + b0).ult b0 <;> simp [hb] at h ⊢ <;> lia
  obtain ⟨tr1, s1, u1, c1a, hcm1, hex1, hpc1, hnt1, hnp1, s1_11, s1_12, hs1v, hc1v, hc1, ha1e,
      hfr1⟩ :=
    addLimb_step 0x138 4 .x9 (cert_c2AddLimb 0) s0 im0 aPtr bPtr a1 b1 c0a ha0e.1 rfl (by decide)
      hpc0 htr0 hnp0 hld ((h0fr .x11 rfl).trans ha1) ((h0fr .x12 rfl).trans ha2) h0_5
      (by rw [i64w 4 4#32]; exact hlocA 4 (by decide) (by decide))
      (by rw [i64w 4 4#32]; exact hlocB 4 (by decide) (by decide))
      (by rw [i64w 4 4#32]; exact haC 1 (by decide))
      (by rw [i64w 4 4#32]; exact hbC 1 (by decide))
  obtain ⟨tr2, s2, u2, c2a, hcm2, hex2, hpc2, hnt2, hnp2, s2_11, s2_12, hs2v, hc2v, hc2, ha2e,
      hfr2⟩ :=
    addLimb_step 0x150 8 .x3 (cert_c2AddLimb 1) s1 im0 aPtr bPtr a2 b2 c1a hc1 rfl (by decide)
      hpc1 hnt1 hnp1 hld s1_11 s1_12 hc1v
      (by rw [i64w 8 8#32]; exact hlocA 8 (by decide) (by decide))
      (by rw [i64w 8 8#32]; exact hlocB 8 (by decide) (by decide))
      (by rw [i64w 8 8#32]; exact haC 2 (by decide))
      (by rw [i64w 8 8#32]; exact hbC 2 (by decide))
  obtain ⟨tr3, s3, u3, c3a, hcm3, hex3, hpc3, hnt3, hnp3, s3_11, s3_12, hs3v, hc3v, hc3, ha3e,
      hfr3⟩ :=
    addLimb_step 0x168 12 .x4 (cert_c2AddLimb 2) s2 im0 aPtr bPtr a3 b3 c2a hc2 rfl (by decide)
      hpc2 hnt2 hnp2 hld s2_11 s2_12 hc2v
      (by rw [i64w 12 12#32]; exact hlocA 12 (by decide) (by decide))
      (by rw [i64w 12 12#32]; exact hlocB 12 (by decide) (by decide))
      (by rw [i64w 12 12#32]; exact haC 3 (by decide))
      (by rw [i64w 12 12#32]; exact hbC 3 (by decide))
  obtain ⟨tr4, s4, u4, c4a, hcm4, hex4, hpc4, hnt4, hnp4, s4_11, s4_12, hs4v, hc4v, hc4, ha4e,
      hfr4⟩ :=
    addLimb_step 0x180 16 .x26 (cert_c2AddLimb 3) s3 im0 aPtr bPtr a4 b4 c3a hc3 rfl (by decide)
      hpc3 hnt3 hnp3 hld s3_11 s3_12 hc3v
      (by rw [i64w 16 16#32]; exact hlocA 16 (by decide) (by decide))
      (by rw [i64w 16 16#32]; exact hlocB 16 (by decide) (by decide))
      (by rw [i64w 16 16#32]; exact haC 4 (by decide))
      (by rw [i64w 16 16#32]; exact hbC 4 (by decide))
  obtain ⟨tr5, s5, u5, c5a, hcm5, hex5, hpc5, hnt5, hnp5, s5_11, s5_12, hs5v, hc5v, hc5, ha5e,
      hfr5⟩ :=
    addLimb_step 0x198 20 .x27 (cert_c2AddLimb 4) s4 im0 aPtr bPtr a5 b5 c4a hc4 rfl (by decide)
      hpc4 hnt4 hnp4 hld s4_11 s4_12 hc4v
      (by rw [i64w 20 20#32]; exact hlocA 20 (by decide) (by decide))
      (by rw [i64w 20 20#32]; exact hlocB 20 (by decide) (by decide))
      (by rw [i64w 20 20#32]; exact haC 5 (by decide))
      (by rw [i64w 20 20#32]; exact hbC 5 (by decide))
  obtain ⟨u6, hu6⟩ : ∃ v : W32, a6 + (b6 + c5a) = v := ⟨_, rfl⟩
  obtain ⟨c6a, hc6a⟩ : ∃ v : W32,
      (if (a6 + (b6 + c5a)).ult (b6 + c5a) then 1#32 else 0#32) +
      (if (b6 + c5a).ult c5a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s6, tr6, hcm6, hblk6, hpc6, htr6, hnp6, h6_15, h6_5, hfr6⟩ :=
    run_blk (P := fun s => getSReg s .x15 = u6 ∧ getSReg s .x5 = c6a ∧
        ∀ r, regNotIn r [.x13, .x14, .x6, .x15, .x5] = true → getSReg s r = getSReg s5 r)
      (pc' := 0x1c8#32) cert_c2Add6 hpc5 hnt5 hnp5 hld
      (pre_lw s5_11 (i64w 24 24#32) (hlocA 24 (by decide) (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 24 24#32) (hlocB 24 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Add6Ops]
        apply ev_lw s5_11 (i64w 24 24#32) (haC 6 (by decide))
        apply ev_lw (by sreg) (i64w 24 24#32) (hbC 6 (by decide))
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) hu6
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (v := c6a) (by sreg) (by sreg) (by rw [← hu6]; exact hc6a)
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  have s6_11 := (hfr6 .x11 rfl).trans s5_11
  have s6_12 := (hfr6 .x12 rfl).trans s5_12
  obtain ⟨u7, hu7⟩ : ∃ v : W32, a7 + (b7 + c6a) = v := ⟨_, rfl⟩
  obtain ⟨c7a, hc7a⟩ : ∃ v : W32,
      (if u7.ult a7 then 1#32 else 0#32) + (if (b7 + c6a).ult c6a then 1#32 else 0#32) = v :=
    ⟨_, rfl⟩
  obtain ⟨s7, tr7, hcm7, hblk7, hpc7, htr7, hnp7, h7_11, h7_12, h7_14, hfr7⟩ :=
    run_blk (P := fun s => getSReg s .x11 = u6 ∧ getSReg s .x12 = u7 ∧ getSReg s .x14 = c7a ∧
        ∀ r, regNotIn r [.x11, .x12, .x6, .x5, .x14] = true → getSReg s r = getSReg s6 r)
      (pc' := 0x1e4#32) cert_c2Add7 hpc6 htr6 hnp6 hld
      (pre_lw s6_11 (i64w 28 28#32) (hlocA 28 (by decide) (by decide)) fun _ =>
        pre_lw (by sreg) (i64w 28 28#32) (hlocB 28 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Add7Ops]
        apply ev_lw s6_11 (i64w 28 28#32) (haC 7 (by decide))
        apply ev_lw (by sreg) (i64w 28 28#32) (hbC 7 (by decide))
        apply ev_add (by sreg) (by sreg)
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) hu7
        apply ev_sltu (by sreg) (by sreg)
        apply ev_add (by sreg) (by sreg) hc7a
        apply ev_addi (by sreg) (by rw [i64w 0 0#32, BitVec.add_zero])
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hcommUlt : ∀ x y : W32, (x + y).ult x = (x + y).ult y := fun x y => by
    have h1 := bv32_add_carry x y
    have h2 := bv32_add_carry y x
    rw [BitVec.add_comm y x] at h2
    cases ha : (x + y).ult x <;> cases hb : (x + y).ult y <;> simp [ha, hb] at h1 h2 ⊢ <;> lia
  have ha6e := addLimb_exact a6 b6 c5a hc5
  dsimp only at ha6e
  rw [hc6a, hu6] at ha6e
  have ha7e := addLimb_exact a7 b7 c6a ha6e.1
  dsimp only at ha7e
  rw [← hcommUlt a7 (b7 + c6a), hu7, hc7a] at ha7e
  have htele : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c7a.toNat * 2 ^ 256 =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] :=
        by
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 32 *
      (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by decide
    rw [h256]
    grind
  have hf : ∀ r, regNotIn r [.x13, .x14, .x15, .x5, .x6, .x8, .x9, .x3, .x4, .x26, .x27, .x11,
      .x12] = true → getSReg s7 r = getSReg c0 r := fun r hr => by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨h13, h14, h15, h5, h6, h8, h9, h3, h4, h26, h27, h11, h12⟩
    have h4a : regNotIn r [.x13, .x14, .x15, .x5] = true := by simp [regNotIn, h13, h14, h15, h5]
    exact (hfr7 r (by simp [regNotIn, h11, h12, h6, h5, h14])).trans
      ((hfr6 r (by simp [regNotIn, h13, h14, h6, h15, h5])).trans
        ((hfr5 r h4a (Ne.symm (reg_bne_ne h27))).trans
          ((hfr4 r h4a (Ne.symm (reg_bne_ne h26))).trans
            ((hfr3 r h4a (Ne.symm (reg_bne_ne h4))).trans
              ((hfr2 r h4a (Ne.symm (reg_bne_ne h3))).trans
                ((hfr1 r h4a (Ne.symm (reg_bne_ne h9))).trans
                  (h0fr r (by simp [regNotIn, h13, h14, h5, h8]))))))))
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    csubPReg_exec false s7 im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 c7a ha7e.1 (by lia)
      hpc7 htr7 hnp7 hld ((hf .x10 rfl).trans ha0) ((hf .x1 rfl).trans hra) hraEven
      ((hfr7 .x8 rfl).trans ((hfr6 .x8 rfl).trans ((hfr5 .x8 rfl (by decide)).trans
        ((hfr4 .x8 rfl (by decide)).trans ((hfr3 .x8 rfl (by decide)).trans
          ((hfr2 .x8 rfl (by decide)).trans ((hfr1 .x8 rfl (by decide)).trans h0_8)))))))
      ((hfr7 .x9 rfl).trans ((hfr6 .x9 rfl).trans ((hfr5 .x9 rfl (by decide)).trans
        ((hfr4 .x9 rfl (by decide)).trans ((hfr3 .x9 rfl (by decide)).trans
          ((hfr2 .x9 rfl (by decide)).trans hs1v))))))
      ((hfr7 .x3 rfl).trans ((hfr6 .x3 rfl).trans ((hfr5 .x3 rfl (by decide)).trans
        ((hfr4 .x3 rfl (by decide)).trans ((hfr3 .x3 rfl (by decide)).trans hs2v)))))
      ((hfr7 .x4 rfl).trans ((hfr6 .x4 rfl).trans ((hfr5 .x4 rfl (by decide)).trans
        ((hfr4 .x4 rfl (by decide)).trans hs3v))))
      ((hfr7 .x26 rfl).trans ((hfr6 .x26 rfl).trans ((hfr5 .x26 rfl (by decide)).trans hs4v)))
      ((hfr7 .x27 rfl).trans ((hfr6 .x27 rfl).trans hs5v))
      h7_11 h7_12 h7_14 hdLo hd4 hdHi
  rw [htele] at hrdC
  exact ⟨_, c1, im1,
    by
      simp only [commProj_append, hcm0, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcmC]
      rfl,
    ct (ct (ct (ct (ct (ct (ct (ct hblk0 hex1) hex2) hex3) hex4) hex5) hblk6) hblk7) hexC,
    hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans (hf .x2 rfl)⟩

/-! ## 4. Core 2 `fe_double` (`0x0280` → `c.j 0x01e4` → `.Lcsub_p_reg`) -/

private theorem dblLimb_exact (ai cin : W32) (hcin : cin = 0#32 ∨ cin = 1#32) :
    let lo := (ai <<< 1) ||| cin
    let hi := ai >>> 31
    (hi = 0#32 ∨ hi = 1#32) ∧ lo.toNat + hi.toNat * 2 ^ 32 = 2 * ai.toNat + cin.toNat := by
  have hhi : (ai >>> 31).toNat = ai.toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := ai.isLt
  have hhi01 : ai >>> 31 = 0#32 ∨ ai >>> 31 = 1#32 := by
    by_cases h : ai.toNat / 2 ^ 31 = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hhi, h]; rfl))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [hhi]; simp [BitVec.toNat_ofNat]; lia))
  refine ⟨hhi01, ?_⟩
  have hshl : (ai <<< 1).toNat = (2 * ai.toNat) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mul_comm]
  rcases hcin with rfl | rfl
  · simp [BitVec.or_zero, hshl, hhi]
    lia
  · have hor1 : ((ai <<< 1) ||| 1#32).toNat = (ai <<< 1).toNat + 1 := by
      rw [BitVec.toNat_or, show (1#32 : W32).toNat = 1 from rfl]
      have hev : (ai <<< 1).toNat = 2 * ((ai <<< 1).toNat / 2) := by lia
      have h2k : ∀ k : Nat, (2 * k) ||| 1 = 2 * k + 1 := fun k => by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          have h1z : (1 : Nat).testBit (m + 1) = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : 2 ^ (m + 1) ≥ 2 := by
              rw [Nat.pow_succ]
              have := Nat.one_le_two_pow (n := m)
              lia
            rw [Nat.div_eq_of_lt (by lia)]
          rw [Nat.testBit_or, h1z, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
            show (2 * k) / 2 = k by lia, show (2 * k + 1) / 2 = k by lia]
      have h := h2k ((ai <<< 1).toNat / 2)
      rw [← hev] at h
      exact h
    rw [hor1, hshl, hhi, show (1#32 : W32).toNat = 1 from rfl]
    lia

private theorem dblLimb_step (pc : Nat) (off : Int64) (dstReg : Reg)
    (hcert : decodeMegaBlock 2 pc 4 = some (dblLimbOps pc off dstReg))
    (c0 : CSt) (im0 : Imem) (aPtr ai cin : W32)
    (hdst : isWritableSReg dstReg = true)
    (hne : dstReg ≠ .x5 ∧ dstReg ≠ .x11 ∧ dstReg ≠ .x13)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (h11 : getSReg c0 .x11 = aPtr) (h5 : getSReg c0 .x5 = cin)
    (haLoc : isLocalWordAddr (aPtr + off.toBitVec.setWidth 32))
    (haVal : im0.readWord ((aPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = ai) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = w32 (pc + 16) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x11 = aPtr ∧
      getSReg c1 dstReg = (ai <<< 1) ||| cin ∧ getSReg c1 .x5 = ai >>> 31 ∧
      ∀ r, regNotIn r [.x13, .x5] = true → r ≠ dstReg → getSReg c1 r = getSReg c0 r := by
  rcases hne with ⟨hd5, hd11, hd13⟩
  obtain ⟨c1, tr, hcm, hblk, hpc1, htr1, hnp1, hd, h5', hfr⟩ :=
    run_blk (P := fun s => getSReg s dstReg = (ai <<< 1) ||| cin ∧ getSReg s .x5 = ai >>> 31 ∧
        ∀ r, regNotIn r [.x13, .x5] = true → r ≠ dstReg → getSReg s r = getSReg c0 r)
      (pc' := w32 (pc + 16)) hcert hpc hnt hnp hld
      (pre_lw h11 rfl haLoc fun _ => ⟨trivial, trivial, trivial, trivial⟩)
      (BitVec.eq_of_toNat_eq (by simp [blockBytes, dblLimbOps, BitVec.toNat_add])) (by
        dsimp only [dblLimbOps]
        apply ev_lw h11 rfl haVal
        apply ev_slli (by sreg) rfl
        apply ev_or (by sreg) (by sreg)
        apply ev_srli (by sreg) rfl
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr hd => by sframe hr⟩)
  exact ⟨tr, c1, hcm, hblk, hpc1, htr1, hnp1, (hfr .x11 rfl (Ne.symm hd11)).trans h11, hd, h5', hfr⟩

theorem c2_fe_double_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr ra : W32) (as : L32)
    (haLen : as.length = 8) (haLt : words32Nat as < p256)
    (hpc : c0.pc = 0x280#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (fpAdd (words32Nat as) (words32Nat as)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 := by
  rcases haEq : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [haEq] at haLen)
  subst haEq
  have haC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 aPtr 8 k hk haHi]
    simp only [haRead]
  have hlocA : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (aPtr + w32 o) := fun o h4 hlt =>
    addr_off_local aPtr o (by lia) ha4 h4
  obtain ⟨s0, tr0, hcm0, hblk0, hpc0, htr0, hnp0, h0_8, h0_5, h0fr⟩ :=
    run_blk (P := fun s => getSReg s .x8 = a0 <<< 1 ∧ getSReg s .x5 = a0 >>> 31 ∧
        ∀ r, regNotIn r [.x13, .x8, .x5] = true → getSReg s r = getSReg c0 r)
      (pc' := w32 0x28c) cert_c2Dbl0 hpc hnt hnp hld
      (pre_lw ha1 (i64w 0 0#32) (hlocA 0 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Dbl0Ops]
        apply ev_lw ha1 (i64w 0 0#32) (haC 0 (by decide))
        apply ev_slli (by sreg) rfl
        apply ev_srli (by sreg) rfl
        apply ev_done
        exact ⟨by sreg, by sreg, fun r hr => by sframe hr⟩)
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, s1_11, hd1, hc1, hfr1⟩ :=
    dblLimb_step 0x28c 4 .x9 (cert_c2DblLimb 0) s0 im0 aPtr a1 (a0 >>> 31) rfl (by decide)
      hpc0 htr0 hnp0 hld ((h0fr .x11 rfl).trans ha1) h0_5
      (by rw [i64w 4 4#32]; exact hlocA 4 (by decide) (by decide))
      (by rw [i64w 4 4#32]; exact haC 1 (by decide))
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, s2_11, hd2, hc2, hfr2⟩ :=
    dblLimb_step 0x29c 8 .x3 (cert_c2DblLimb 1) s1 im0 aPtr a2 (a1 >>> 31) rfl (by decide)
      hpc1 hnt1 hnp1 hld s1_11 hc1
      (by rw [i64w 8 8#32]; exact hlocA 8 (by decide) (by decide))
      (by rw [i64w 8 8#32]; exact haC 2 (by decide))
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, s3_11, hd3, hc3, hfr3⟩ :=
    dblLimb_step 0x2ac 12 .x4 (cert_c2DblLimb 2) s2 im0 aPtr a3 (a2 >>> 31) rfl (by decide)
      hpc2 hnt2 hnp2 hld s2_11 hc2
      (by rw [i64w 12 12#32]; exact hlocA 12 (by decide) (by decide))
      (by rw [i64w 12 12#32]; exact haC 3 (by decide))
  obtain ⟨tr4, s4, hcm4, hex4, hpc4, hnt4, hnp4, s4_11, hd4v, hc4, hfr4⟩ :=
    dblLimb_step 0x2bc 16 .x26 (cert_c2DblLimb 3) s3 im0 aPtr a4 (a3 >>> 31) rfl (by decide)
      hpc3 hnt3 hnp3 hld s3_11 hc3
      (by rw [i64w 16 16#32]; exact hlocA 16 (by decide) (by decide))
      (by rw [i64w 16 16#32]; exact haC 4 (by decide))
  obtain ⟨c56, tr56, hcm56, hblk56, hpc56, htr56, hnp56, h27_56, h15_56, h5_56, hfr56⟩ :=
    run_blk (P := fun s => getSReg s .x27 = (a5 <<< 1) ||| (a4 >>> 31) ∧
        getSReg s .x15 = (a6 <<< 1) ||| (a5 >>> 31) ∧ getSReg s .x5 = a6 >>> 31 ∧
        ∀ r, regNotIn r [.x13, .x14, .x27, .x5, .x15] = true → getSReg s r = getSReg s4 r)
      (pc' := 0x2ec#32) cert_c2Dbl56 hpc4 hnt4 hnp4 hld
      (pre_lw s4_11 (i64w 20 20#32) (hlocA 20 (by decide) (by decide)) fun _ =>
        pre_bin_skip fun _ => pre_imm_skip fun _ => pre_bin_skip fun _ => pre_imm_skip fun _ =>
        pre_lw (by sreg) (i64w 24 24#32) (hlocA 24 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Dbl56Ops]
        apply ev_lw s4_11 (i64w 20 20#32) (haC 5 (by decide))
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_slli (by sreg) rfl
        apply ev_or (by sreg) (by sreg)
        apply ev_srli (by sreg) rfl
        apply ev_lw (by sreg) (i64w 24 24#32) (haC 6 (by decide))
        apply ev_slli (by sreg) rfl
        apply ev_or (by sreg) (by sreg)
        apply ev_srli (by sreg) rfl
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have s56_11 := (hfr56 .x11 rfl).trans s4_11
  obtain ⟨s7, tr7, hcm7, hblk7, hpc7, htr7, hnp7, h7_11, h7_12, h7_14, hfr7⟩ :=
    run_blk (P := fun s => getSReg s .x11 = (a6 <<< 1) ||| (a5 >>> 31) ∧
        getSReg s .x12 = (a7 <<< 1) ||| (a6 >>> 31) ∧ getSReg s .x14 = a7 >>> 31 ∧
        ∀ r, regNotIn r [.x13, .x12, .x14, .x11] = true → getSReg s r = getSReg c56 r)
      (pc' := 0x2fe#32) cert_c2Dbl7 hpc56 htr56 hnp56 hld
      (pre_lw s56_11 (i64w 28 28#32) (hlocA 28 (by decide) (by decide)) fun _ =>
        ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (by decide) (by
        dsimp only [c2Dbl7Ops]
        apply ev_lw s56_11 (i64w 28 28#32) (haC 7 (by decide))
        apply ev_slli (by sreg) rfl
        apply ev_or (by sreg) (by sreg)
        apply ev_srli (by sreg) rfl
        apply ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _)
        apply ev_done
        exact ⟨by sreg, by sreg, by sreg, fun r hr => by sframe hr⟩)
  have hd0e := dblLimb_exact a0 0#32 (Or.inl rfl)
  have hd1e := dblLimb_exact a1 (a0 >>> 31) hd0e.1
  have hd2e := dblLimb_exact a2 (a1 >>> 31) hd1e.1
  have hd3e := dblLimb_exact a3 (a2 >>> 31) hd2e.1
  have hd4e := dblLimb_exact a4 (a3 >>> 31) hd3e.1
  have hd5e := dblLimb_exact a5 (a4 >>> 31) hd4e.1
  have hd6e := dblLimb_exact a6 (a5 >>> 31) hd5e.1
  have hd7e := dblLimb_exact a7 (a6 >>> 31) hd6e.1
  dsimp only [BitVec.or_zero] at hd0e hd1e hd2e hd3e hd4e hd5e hd6e hd7e
  have htele : words32Nat [a0 <<< 1, (a1 <<< 1) ||| (a0 >>> 31), (a2 <<< 1) ||| (a1 >>> 31),
      (a3 <<< 1) ||| (a2 >>> 31), (a4 <<< 1) ||| (a3 >>> 31), (a5 <<< 1) ||| (a4 >>> 31),
      (a6 <<< 1) ||| (a5 >>> 31), (a7 <<< 1) ||| (a6 >>> 31)] + (a7 >>> 31).toNat * 2 ^ 256 =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] :=
        by
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 32 *
      (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by decide
    rw [h256]
    grind
  have hjmp := coreIoExec_jal_tgt 2 0x2fe .x0 (-282) 2 0x1e4#32 0x300#32 cert_c2FeDblJmp
    (by decide) (by decide) (by decide) s7 im0 hpc7 htr7 hnp7 hld
  let cJ := { setSReg s7 .x0 0x300#32 with pc := 0x1e4#32 }
  have hgetJ : ∀ r, getSReg cJ r = getSReg s7 r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  have hf : ∀ r, regNotIn r [.x13, .x14, .x15, .x5, .x8, .x9, .x3, .x4, .x26, .x27, .x11, .x12] =
      true → getSReg cJ r = getSReg c0 r := fun r hr => by
    simp only [regNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr
    rcases hr with ⟨h13, h14, h15, h5, h8, h9, h3, h4, h26, h27, h11, h12⟩
    have h2a : regNotIn r [.x13, .x5] = true := by simp [regNotIn, h13, h5]
    exact (hgetJ r).trans ((hfr7 r (by simp [regNotIn, h13, h12, h14, h11])).trans
      ((hfr56 r (by simp [regNotIn, h13, h14, h27, h5, h15])).trans
        ((hfr4 r h2a (Ne.symm (reg_bne_ne h26))).trans
          ((hfr3 r h2a (Ne.symm (reg_bne_ne h4))).trans
            ((hfr2 r h2a (Ne.symm (reg_bne_ne h3))).trans
              ((hfr1 r h2a (Ne.symm (reg_bne_ne h9))).trans
                (h0fr r (by simp [regNotIn, h13, h8, h5]))))))))
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    csubPReg_exec false cJ im0 dstPtr ra _ _ _ _ _ _ _ _ (a7 >>> 31) hd7e.1 (by lia)
      rfl htr7 hnp7 hld ((hf .x10 rfl).trans ha0) ((hf .x1 rfl).trans hra) hraEven
      ((hgetJ .x8).trans ((hfr7 .x8 rfl).trans ((hfr56 .x8 rfl).trans
        ((hfr4 .x8 rfl (by decide)).trans ((hfr3 .x8 rfl (by decide)).trans
          ((hfr2 .x8 rfl (by decide)).trans ((hfr1 .x8 rfl (by decide)).trans h0_8)))))))
      ((hgetJ .x9).trans ((hfr7 .x9 rfl).trans ((hfr56 .x9 rfl).trans
        ((hfr4 .x9 rfl (by decide)).trans ((hfr3 .x9 rfl (by decide)).trans
          ((hfr2 .x9 rfl (by decide)).trans hd1))))))
      ((hgetJ .x3).trans ((hfr7 .x3 rfl).trans ((hfr56 .x3 rfl).trans
        ((hfr4 .x3 rfl (by decide)).trans ((hfr3 .x3 rfl (by decide)).trans hd2)))))
      ((hgetJ .x4).trans ((hfr7 .x4 rfl).trans ((hfr56 .x4 rfl).trans
        ((hfr4 .x4 rfl (by decide)).trans hd3))))
      ((hgetJ .x26).trans ((hfr7 .x26 rfl).trans ((hfr56 .x26 rfl).trans hd4v)))
      ((hgetJ .x27).trans ((hfr7 .x27 rfl).trans h27_56))
      ((hgetJ .x11).trans h7_11) ((hgetJ .x12).trans h7_12) ((hgetJ .x14).trans h7_14)
      hdLo hd4 hdHi
  rw [htele] at hrdC
  exact ⟨_, c1, im1,
    by
      simp only [commProj_append, hcm0, hcm1, hcm2, hcm3, hcm4, hcm56, hcm7, hcmC]
      rfl,
    ct (ct (ct (ct (ct (ct (ct (ct hblk0 hex1) hex2) hex3) hex4) hblk56) hblk7) hjmp) hexC,
    hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans (hf .x2 rfl)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
