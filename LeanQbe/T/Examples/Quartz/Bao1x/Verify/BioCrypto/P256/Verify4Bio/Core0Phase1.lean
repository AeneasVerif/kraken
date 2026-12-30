/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Bytecode

/-!
# Core 0 Phase-1 Pair-A Master Loop (`P256.Verify4Bio.Core0Phase1`)

Exact `CoreIoExec 0` proofs of Core 0's Phase-1 2×2-core Jacobian point arithmetic and command loop
in `p256_verify_mega_c0.S`:
1. Shared tail `.Ldbl_tail` (`0xa54..0xa66`).
2. `do_dbl4c_body` (`0x9e8..0xa66`): 4-core Jacobian doubling (including Bug 3 `mul3` fix).
3. `do_madd4c_body` (`0xa68..0xb1e`): 4-core mixed Jacobian-affine addition with `H=0, r=0`
   doubling tail-call, `H=0, r≠0` infinity flag, and `H≠0` general addition.
4. Phase-1 command loop (`0xcc0..0xcfa`): handles `CMD_LOAD` (`3`), `CMD_DBL` (`1`),
  `CMD_MADD` (`2`),
   and `CMD_DONE` (`0`).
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

/-! ## 1. Pure Communication & State Specifications for Core 0 Phase 1 -/

theorem c0p1_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c0p1_setSReg_x13_comm (c : CSt) (r : Reg) (hr : r ≠ .x13) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c
  cases r <;> first | exact absurd rfl hr | rfl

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
private theorem gr_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v, h]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem stepC_x13_comm (c : CSt) {r : Reg} (hr : r ≠ .x13) (v0 v : W32) (sz : Nat) :
    stepC (setSReg c .x13 v0) r v sz = setSReg (stepC c r v sz) .x13 v0 := by
  unfold stepC
  rw [c0p1_setSReg_x13_comm c r hr v0 v, setSReg_pc, setSReg_with_pc]
private theorem stepPc_x13_comm (c : CSt) (v0 : W32) (sz : Nat) :
    stepPc (setSReg c .x13 v0) sz = setSReg (stepPc c sz) .x13 v0 := by
  unfold stepPc
  rw [setSReg_pc, setSReg_with_pc]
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
    (hrest : ∀ v, MegaBlockPre 0 rest (stepC c rd v sz) im pops) :
    MegaBlockPre 0 ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 0 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 0 rest (stepPc c sz) im' pops) :
    MegaBlockPre 0 ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_swFifo {pc sz fid base ofs ofs32 rest c im v pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 0 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 0 rest (stepPc c sz) im' pops) :
    MegaBlockPre 0 ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) v)
  unfold stepPc at h
  exact ⟨⟨List.cons_ne_nil _ _, hstk⟩, h⟩
private theorem pre_lwFifo {pc sz fid base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : MegaBlockPre 0 rest (stepPc c sz) im []) :
    MegaBlockPre 0 ((pc, .lwFifo fid base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  unfold stepPc at hrest
  exact ⟨hloc, hrest⟩
private theorem pre_push {pc sz fid rs rest c im}
    (hrest : MegaBlockPre 0 rest (stepPc c sz) im []) :
    MegaBlockPre 0 ((pc, .fifoPush fid rs, sz) :: rest) c im [] := by
  unfold stepPc at hrest
  exact ⟨trivial, hrest⟩
private theorem evT_addi {pc sz rd rs1 imm rest c im imF pops cF trF v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hr : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst h1 hv
  unfold stepC at hr
  exact eval_cons rfl hr
private theorem evT_add {pc sz rd rs1 rs2 rest c im imF pops cF trF v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v)
    (hr : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst h1 h2 hv
  unfold stepC at hr
  exact eval_cons rfl hr
private theorem evT_lw {pc sz rd base ofs ofs32 rest c im imF pops cF trF bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .lw rd base ofs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hofs hv
  unfold stepC at hr
  exact eval_cons rfl hr
private theorem evT_lw_x13 {pc sz base ofs ofs32 rest c im imF pops cF trF v0 bv w}
    (hb : getSReg (setSReg c .x13 v0) base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = w)
    (hr : evalMegaBlock rest (stepC c .x13 w sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .lw .x13 base ofs, sz) :: rest) (setSReg c .x13 v0) im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hofs hv
  have heq : { setSReg (setSReg c .x13 v0) .x13
        (im.readWord ((getSReg (setSReg c .x13 v0) base +
          ofs.toBitVec.setWidth 32).extractLsb' 2 10))
        with pc := (setSReg c .x13 v0).pc + w32 sz } =
      stepC c .x13 (im.readWord ((getSReg (setSReg c .x13 v0) base +
        ofs.toBitVec.setWidth 32).extractLsb' 2 10)) sz := by
    unfold stepC
    rw [setSReg_setSReg_same_x13, setSReg_pc]
  rw [← heq] at hr
  exact eval_cons rfl hr
private theorem evT_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cF trF bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .sw rs2 base ofs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hv hofs
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_swFifo {pc sz fid base ofs ofs32 rest c im imF v pops cF trF bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid v) :: trF) := by
  subst hb hofs
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_lwFifo {pc sz fid base ofs ofs32 rest c im imF cF trF bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : evalMegaBlock rest (stepPc c sz) im [] = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .lwFifo fid base ofs, sz) :: rest) c im [] =
      (cF, imF, [], (w32 pc, .fifoPush fid v) :: trF) := by
  subst hb hofs hv
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_push {pc sz fid rs rest c im imF pops cF trF v}
    (h1 : getSReg c rs = v)
    (hr : evalMegaBlock rest (stepPc c sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .fifoPush fid rs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .fifoPush fid v) :: trF) := by
  subst h1
  unfold stepPc at hr
  exact eval_cons rfl hr
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_nop {pc sz rest c im imF pops cm P}
    (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := by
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
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private theorem mk_setup1_add0 (pc : Nat) (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot 0) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.1 = im := fun c im hpc hsp => by
  have he := evT_add (pc := pc) (sz := 2) (rd := .x10) (rest := []) (c := c) (im := im) (pops := [])
    (v := c0Slot 0) (gr_x0 c) hsp (by rw [BitVec.zero_add]; rfl) rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl⟩

private theorem mk_setup1_addi (pc slot : Nat) (ofs : Int64)
    (hofs : c0Sp + ofs.toBitVec.setWidth 32 = c0Slot slot)
    (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, .imm .addi .x10 .x2 ofs, 2)] c im [] ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 ofs, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 ofs, 2)] c im []).2.1 = im := fun c im hpc hsp => by
  have he := evT_addi (pc := pc) (sz := 2) (rd := .x10) (rest := []) (c := c) (im := im) (pops :=
    [])
    hsp hofs rfl
  rw [he]; exact ⟨⟨trivial, trivial⟩, by unfold stepC; rw [hpc, hpc2], rfl⟩

private theorem mk_setup3_ev (ops : List (Nat × MegaMiniOp × Nat)) (pc jalPc d s1 s2 : Nat)
    (hpcJ : w32 pc + w32 (blockBytes ops) = w32 jalPc)
    (hpre : ∀ c im, getSReg c .x2 = c0Sp → MegaBlockPre 0 ops c im [])
    (hev : ∀ c im, getSReg c .x2 = c0Sp →
      EvBlk ops c im im [] [] fun cF =>
        getSReg cF .x2 = c0Sp ∧ getSReg cF .x10 = c0Slot d ∧
        getSReg cF .x11 = c0Slot s1 ∧ getSReg cF .x12 = c0Slot s2) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧ commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 jalPc ∧ (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2 := fun c im hpc hsp => by
  obtain ⟨cF, trF, hr, hcm, h2, h10, h11, h12⟩ := hev c im hsp
  have hpcF := evalMegaBlock_pc ops c im []
  rw [hr, hpc] at hpcF
  rw [hr]
  exact ⟨hpre c im hsp, hcm, hpcF.trans hpcJ, rfl, h2, h10, h11, h12⟩

private theorem mk_setup3_x13_addi3 (pc d s1 s2 : Nat) (od o1 o2 : Int64)
    (hd : c0Sp + od.toBitVec.setWidth 32 = c0Slot d)
    (h1 : c0Sp + o1.toBitVec.setWidth 32 = c0Slot s1)
    (h2 : c0Sp + o2.toBitVec.setWidth 32 = c0Slot s2)
    (hpcJ : w32 pc + 6#32 = w32 (pc + 6)) :
    let ops := [(pc, .imm .addi .x10 .x2 od, 2), (pc + 2, .imm .addi .x11 .x2 o1, 2),
      (pc + 4, .imm .addi .x12 .x2 o2, 2)]
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧ commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 (pc + 6) ∧ (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2 ∧
      ∀ v : W32,
        (evalMegaBlock ops (setSReg c .x13 v) im []).2.2.2 = (evalMegaBlock ops c im []).2.2.2 ∧
        (evalMegaBlock ops (setSReg c .x13 v) im []).1 =
          setSReg (evalMegaBlock ops c im []).1 .x13 v := by
  intro ops c im hpc hsp
  have he : ∀ c', getSReg c' .x2 = c0Sp →
      evalMegaBlock ops c' im [] =
        (stepC (stepC (stepC c' .x10 (c0Slot d) 2) .x11 (c0Slot s1) 2) .x12 (c0Slot s2) 2, im, [],
         [(w32 pc, .pure), (w32 (pc + 2), .pure), (w32 (pc + 4), .pure)]) := fun c' h2' =>
    evT_addi h2' hd <| evT_addi (by sreg) h1 <| evT_addi (by sreg) h2 rfl
  have he0 := he c hsp
  have hpcF := evalMegaBlock_pc ops c im []
  rw [he0, hpc] at hpcF
  rw [he0]
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, rfl, hpcF.trans hpcJ, rfl,
    by sreg, by sreg, by sreg, by sreg, fun v => ?_⟩
  rw [he (setSReg c .x13 v) ((getSReg_setSReg_ne c (by decide) v).trans hsp)]
  refine ⟨rfl, ?_⟩
  rw [stepC_x13_comm c (by decide), stepC_x13_comm _ (by decide), stepC_x13_comm _ (by decide)]

private theorem mk_setup3_x13_dup2 (pc d s1 : Nat) (od o1 : Int64)
    (hd : c0Sp + od.toBitVec.setWidth 32 = c0Slot d)
    (h1 : c0Sp + o1.toBitVec.setWidth 32 = c0Slot s1)
    (hpcJ : w32 pc + 6#32 = w32 (pc + 6)) :
    let ops := [(pc, .imm .addi .x10 .x2 od, 2), (pc + 2, .imm .addi .x11 .x2 o1, 2),
      (pc + 4, .bin .add .x12 .x0 .x11, 2)]
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧ commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 (pc + 6) ∧ (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s1 ∧
      ∀ v : W32,
        (evalMegaBlock ops (setSReg c .x13 v) im []).2.2.2 = (evalMegaBlock ops c im []).2.2.2 ∧
        (evalMegaBlock ops (setSReg c .x13 v) im []).1 =
          setSReg (evalMegaBlock ops c im []).1 .x13 v := by
  intro ops c im hpc hsp
  have he : ∀ c', getSReg c' .x2 = c0Sp →
      evalMegaBlock ops c' im [] =
        (stepC (stepC (stepC c' .x10 (c0Slot d) 2) .x11 (c0Slot s1) 2) .x12 (c0Slot s1) 2, im, [],
         [(w32 pc, .pure), (w32 (pc + 2), .pure), (w32 (pc + 4), .pure)]) := fun c' h2' =>
    evT_addi h2' hd <| evT_addi (by sreg) h1 <|
      evT_add (gr_x0 _) (by sreg) (BitVec.zero_add _) rfl
  have he0 := he c hsp
  have hpcF := evalMegaBlock_pc ops c im []
  rw [he0, hpc] at hpcF
  rw [he0]
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, rfl, hpcF.trans hpcJ, rfl,
    by sreg, by sreg, by sreg, by sreg, fun v => ?_⟩
  rw [he (setSReg c .x13 v) ((getSReg_setSReg_ne c (by decide) v).trans hsp)]
  refine ⟨rfl, ?_⟩
  rw [stepC_x13_comm c (by decide), stepC_x13_comm _ (by decide), stepC_x13_comm _ (by decide)]

noncomputable def c0WaitComm : List BioIoOp :=
  [.evWait 0x80#32, .evClr 0x80#24]

noncomputable def c0NodispComm (as bs : L32) : List BioIoOp :=
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 0) ++ [.evSet 0x40#24]

noncomputable def c0NodispSubfifoComm (as bs vs : L32) : List BioIoOp :=
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24]

noncomputable def c0DispSubfifoComm (as bs vs : L32) : List BioIoOp :=
  (as.drop 3 ++ bs).map (.fifoPush 0) ++ c0WaitComm ++
  (slaveProdWords (as.drop 3) bs).map (.fifoPop 0) ++ vs.map (.fifoPop 0) ++ [.evSet 0x40#24]

noncomputable def c0DblTailComm (x3 y3 z3 : L32) : List BioIoOp :=
  x3.map (.fifoPush 0) ++ z3.map (.fifoPop 3) ++ y3.map (.fifoPush 2) ++ c0WaitComm

structure C0DblData where
  dFull : L32
  d2 : L32
  dxFull : L32
  y0h : L32
  z3 : L32

def C0DblData.valid (d : C0DblData) : Prop :=
  d.dFull.length = 8 ∧ words32Nat d.dFull < p256 ∧
  d.d2.length = 8 ∧ words32Nat d.d2 < p256 ∧
  d.dxFull.length = 8 ∧ words32Nat d.dxFull < p256 ∧
  d.y0h.length = 8 ∧ words32Nat d.y0h < p256 ∧
  d.z3.length = 8 ∧ words32Nat d.z3 < p256

noncomputable def c0DblBodySpec (x1 _y1 z1 : L32) (d : C0DblData) :
    List BioIoOp × L32 × L32 × L32 :=
  let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let a1 := natToWords32 8 (fpAdd (words32Nat x1) (words32Nat zsq))
  let a := natToWords32 8 ((3 * montMul (words32Nat d.dFull) (words32Nat a1)) % p256)
  let a2sq := natToWords32 8 (montMul (words32Nat a) (words32Nat a))
  let x3 := natToWords32 8 (fpSub (words32Nat a2sq) (words32Nat d.d2))
  let y3 := natToWords32 8 (fpSub (montMul (words32Nat d.dxFull) (words32Nat a)) (words32Nat d.y0h))
  let ops :=
    c0MulMasterComm z1 z1 ++
    zsq.map (.fifoPush 0) ++
    c0WaitComm ++
    a1.map (.fifoPush 0) ++
    c0WaitComm ++
    (d.dFull.take 3).map (.fifoPop 0) ++
    c0NodispComm d.dFull a1 ++
    d.d2.map (.fifoPop 3) ++
    a.map (.fifoPush 0) ++
    c0WaitComm ++
    c0NodispComm a a ++
    a2sq.map (.fifoPush 0) ++
    x3.map (.fifoPush 2) ++
    c0WaitComm ++
    (d.dxFull.take 3).map (.fifoPop 0) ++
    c0NodispSubfifoComm d.dxFull a d.y0h ++
    c0DblTailComm x3 y3 d.z3
  (ops, x3, y3, d.z3)

structure C0MaddData where
  x2Full : L32
  rW : L32
  hhh : L32
  t2 : L32
  z3 : L32
  dblData : C0DblData

def C0MaddData.valid (m : C0MaddData) : Prop :=
  m.x2Full.length = 8 ∧ words32Nat m.x2Full < p256 ∧
  m.rW.length = 8 ∧ words32Nat m.rW < p256 ∧
  m.hhh.length = 8 ∧ words32Nat m.hhh < p256 ∧
  m.t2.length = 8 ∧ words32Nat m.t2 < p256 ∧
  m.z3.length = 8 ∧ words32Nat m.z3 < p256 ∧
  m.dblData.valid

noncomputable def c0MaddBodySpec (x1 y1 z1 : L32) (isInf : Bool) (m : C0MaddData) :
    List BioIoOp × L32 × L32 × L32 × Bool :=
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
  let preOps :=
    c0MulMasterComm z1 z1 ++
    z1z1.map (.fifoPush 2) ++
    z1z1.map (.fifoPush 0) ++
    c0WaitComm ++
    (m.x2Full.take 3).map (.fifoPop 0) ++
    c0NodispComm m.x2Full z1z1 ++
    c0MulMasterComm h h ++
    m.rW.map (.fifoPop 3)
  if words32Nat h = 0 then
    if words32Nat m.rW = 0 then
      let dRes := c0DblBodySpec x1 y1 z1 m.dblData
      (preOps ++ [.fifoPush 0 1#32, .fifoPush 2 1#32] ++ dRes.1,
        dRes.2.1, dRes.2.2.1, dRes.2.2.2, isInf)
    else
      (preOps ++ [.fifoPush 0 2#32, .fifoPush 2 2#32] ++ c0WaitComm,
        x1, y1, z1, true)
  else
    let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat hh))
    let x3a := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat m.rW)) (words32Nat
      m.hhh))
    let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
    let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
    let dv := natToWords32 8 (fpSub (words32Nat v) (words32Nat x3))
    let y3 := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat dv)) (words32Nat m.t2))
    let contOps :=
      [.fifoPush 0 0#32, .fifoPush 2 0#32] ++
      h.map (.fifoPush 2) ++
      hh.map (.fifoPush 2) ++
      c0MulMasterComm x1 hh ++
      c0DispSubfifoComm m.rW m.rW m.hhh ++
      x3.map (.fifoPush 2) ++
      c0DispSubfifoComm m.rW dv m.t2 ++
      c0DblTailComm x3 y3 m.z3
    (preOps ++ contOps, x3, y3, m.z3, isInf)

inductive C0P1Cmd where
  | load (cmd : W32) (nx ny nz : L32)
  | dbl (d : C0DblData)
  | madd (cmd : W32) (m : C0MaddData)

def C0P1Cmd.valid : C0P1Cmd → Prop
  | .load cmd nx ny nz =>
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 3#32 ∧
    nx.length = 8 ∧ words32Nat nx < p256 ∧
    ny.length = 8 ∧ words32Nat ny < p256 ∧
    nz.length = 8 ∧ words32Nat nz < p256
  | .dbl d => d.valid
  | .madd cmd m => cmd ≠ 0#32 ∧ (cmd &&& 3#32) = 2#32 ∧ m.valid

noncomputable def c0P1LoopSpec (x1 y1 z1 : L32) (isInf : Bool) :
    List C0P1Cmd → List BioIoOp × L32 × L32 × L32 × Bool
  | [] => ([.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24], x1, y1, z1, isInf)
  | .load cmd nx ny nz :: rest =>
    let stepOps :=
      [.fifoPop 0 cmd, .fifoPush 2 cmd] ++
      nx.map (.fifoPop 0) ++ nx.map (.fifoPush 2) ++
      ny.map (.fifoPop 3) ++ nz.map (.fifoPop 3)
    let rRes := c0P1LoopSpec nx ny nz false rest
    (stepOps ++ rRes.1, rRes.2.1, rRes.2.2.1, rRes.2.2.2.1, rRes.2.2.2.2)
  | .dbl d :: rest =>
    let dRes := c0DblBodySpec x1 y1 z1 d
    let rRes := c0P1LoopSpec dRes.2.1 dRes.2.2.1 dRes.2.2.2 isInf rest
    ([.fifoPop 0 1#32, .fifoPush 2 1#32, .evSet 0x40#24] ++ dRes.1 ++ rRes.1,
      rRes.2.1, rRes.2.2.1, rRes.2.2.2.1, rRes.2.2.2.2)
  | .madd cmd m :: rest =>
    let mRes := c0MaddBodySpec x1 y1 z1 isInf m
    let rRes := c0P1LoopSpec mRes.2.1 mRes.2.2.1 mRes.2.2.2.1 mRes.2.2.2.2 rest
    ([.fifoPop 0 cmd, .fifoPush 2 cmd, .evSet 0x40#24] ++ mRes.1 ++ rRes.1,
      rRes.2.1, rRes.2.2.1, rRes.2.2.2.1, rRes.2.2.2.2)

/-- Memory preservation invariant for Core 0 Phase-1 subroutines:
preserves saved `r` (`c0Slot 8`, words `1008..1015`), start cycle (`0x128(sp)`, word `1018`),
and `isInf` (`0x130(sp)`, word `1020`) when not modified. -/
def c0P1Preserves (im0 im1 : Imem) : Prop :=
  ∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ w.toNat = 1018 ∨ w.toNat = 1020 →
    im1.readWord w = im0.readWord w

def c0P1PreservesNoInf (im0 im1 : Imem) : Prop :=
  ∀ w : BitVec 10, (1008 ≤ w.toNat ∧ w.toNat < 1016) ∨ w.toNat = 1018 →
    im1.readWord w = im0.readWord w

theorem c0P1Preserves_refl (im : Imem) : c0P1Preserves im im := fun _ _ => rfl

theorem c0P1Preserves_trans {im0 im1 im2 : Imem}
    (h1 : c0P1Preserves im0 im1) (h2 : c0P1Preserves im1 im2) : c0P1Preserves im0 im2 :=
  fun w hw => (h2 w hw).trans (h1 w hw)

theorem c0P1PreservesNoInf_trans {im0 im1 im2 : Imem}
    (h1 : c0P1PreservesNoInf im0 im1) (h2 : c0P1PreservesNoInf im1 im2) :
    c0P1PreservesNoInf im0 im2 :=
  fun w hw => (h2 w hw).trans (h1 w hw)

theorem c0P1Preserves_to_noInf {im0 im1 : Imem} (h : c0P1Preserves im0 im1) :
    c0P1PreservesNoInf im0 im1 :=
  fun w hw => h w (by rcases hw with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))

theorem c0Slot_read_of_agree_mul {im0 im1 : Imem} {d k : Nat}
    (hd : d ≤ 6) (hk : k ≤ 8) (hne : k ≠ d)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c0Slot d).toNat / 4 ∨ (c0Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx) :
    readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 := by
  have hkN := c0Slot_toNat hk
  have hdN := c0Slot_toNat (by lia : d ≤ 8)
  have hspN : c0Sp.toNat = 3776 := by decide
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
  have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    lia
  exact hag _ (Or.inr (by lia)) (by lia)

theorem c0Word_agree_mul {im0 im1 : Imem} {d : Nat} (hd : d ≤ 6)
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c0Slot d).toNat / 4 ∨ (c0Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (w : BitVec 10) (hw : 1008 ≤ w.toNat) : im1.readWord w = im0.readWord w := by
  have hdN := c0Slot_toNat (by lia : d ≤ 8)
  have hspN : c0Sp.toNat = 3776 := by decide
  exact hag w (Or.inr (by lia)) (Or.inr (by lia))

theorem c0_natToWords_lt {x : Nat} (hx : x < p256) :
    (natToWords32 8 x).length = 8 ∧ words32Nat (natToWords32 8 x) < p256 := by
  refine ⟨natToWords32_length .., ?_⟩
  rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans hx p256_lt_pow256)]
  exact hx

/-! ## 2. Reusable Core 0 Phase-1 Call Helpers -/

theorem c0_call_1arg_push_exec (pc slot fid : Nat) (hslot : slot ≤ 6)
    (hfid : (fid = 0 ∧ pc + 2 < 0x1000) ∨ (fid = 2 ∧ pc + 2 < 0x1000))
    (setupOp : MegaMiniOp) (hset : decodeMegaBlock 0 pc 1 = some [(pc, setupOp, 2)])
    (hsetupOk : ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, setupOp, 2)] c im [] ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).2.1 = im)
    (tgt : Nat) (htgtEq : tgt = if fid = 0 then 0x8d4 else 0x8f8)
    (hjal : checkJalAt 0 (pc + 2) .x1 (c0RelI64 tgt (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (c0RelI64 tgt (pc + 2)).toBitVec.setWidth 32 = w32 tgt)
    (hret : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsL : ws.length = 8)
    (hrd : readWords im0 (c0Slot slot) 8 = ws)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (hpure : ∀ c im, (execMegaMini setupOp 2 c im []).2.2.2 = .pure := by intros; rfl) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush (if fid = 0 then 0 else 2)) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hsN := c0Slot_toNat (by lia : slot ≤ 8)
  have htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt := by
    subst htgtEq; rcases hfid with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have ⟨hpre, hc1, him1⟩ := hsetupOk c0 im0 hpc hsp
  have hblk := coreIoExec_of_megaBlock 0 1 pc [(pc, setupOp, 2)] hset c0 im0 []
    hpc hnt hnp hld hpre
  dsimp only at hblk
  let cS := { setSReg c0 .x10 (c0Slot slot) with pc := w32 (pc + 2) }
  have hblk' : CoreIoExec 0 (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cS ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1.trans hc1, h.2.1.trans him1⟩)
  have hntS : cS.trapped = false := by simp only [cS, setSReg_trapped, hnt]
  have hnpS : cS.pendingWb = none := by simp only [cS, setSReg_pendingWb, hnp]
  have hj := coreIoExec_jal_tgt 0 (pc + 2) .x1 (c0RelI64 tgt (pc + 2)) 2 (w32 tgt)
    (w32 (pc + 4)) hjal (by
      have hlt : pc + 2 < 0x1000 := by rcases hfid with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia) htgt htgtEv cS im0 rfl hntS hnpS hld
  let cJ := { setSReg cS .x1 (w32 (pc + 4)) with pc := w32 tgt }
  have hntJ : cJ.trapped = false := by simp only [cJ, setSReg_trapped, hntS]
  have hnpJ : cJ.pendingWb = none := by simp only [cJ, setSReg_pendingWb, hnpS]
  have h1J : getSReg cJ .x1 = w32 (pc + 4) := by
    simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]
  have h10J : getSReg cJ .x10 = c0Slot slot := by
    simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
      reduceCtorEq, ↓reduceIte]
  have h2J : getSReg cJ .x2 = c0Sp := by
    simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
      reduceCtorEq, ↓reduceIte, hsp]
  have hcm0 : commProj (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2 = [] := by
    dsimp only [evalMegaBlock]
    rw [commProj_cons_ite, hpure c0 im0]
    rfl
  rcases hfid with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · subst htgtEq
    obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hfr1⟩ :=
      c0_push8_x16_exec cJ im0 (c0Slot slot) (w32 (pc + 4)) ws hwsL rfl hntJ hnpJ hld
        h1J hret h10J (by lia) (by lia) hrd
    refine ⟨_, c1, ?_,
      (hblk'.trans hj).trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpc1, hnt1, hnp1, (hfr1 .x2 (by decide)).trans h2J⟩
    simp only [commProj_append, hcm0, show commProj [(w32 (pc + 2), .pure)] = [] from rfl,
      hcmP, List.nil_append, ↓reduceIte]
  · subst htgtEq
    obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hfr1⟩ :=
      c0_push8_x18_exec cJ im0 (c0Slot slot) (w32 (pc + 4)) ws hwsL rfl hntJ hnpJ hld
        h1J hret h10J (by lia) (by lia) hrd
    refine ⟨_, c1, ?_,
      (hblk'.trans hj).trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpc1, hnt1, hnp1, (hfr1 .x2 (by decide)).trans h2J⟩
    simp only [commProj_append, hcm0, show commProj [(w32 (pc + 2), .pure)] = [] from rfl,
      hcmP, List.nil_append, show (2 = 0) = False from by decide, ↓reduceIte]

theorem c0_call_1arg_pop19_exec (pc slot : Nat) (hslot : slot ≤ 6) (_hlt : pc + 2 < 0x1000)
    (setupOp : MegaMiniOp) (hset : decodeMegaBlock 0 pc 1 = some [(pc, setupOp, 2)])
    (hsetupOk : ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, setupOp, 2)] c im [] ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).2.1 = im)
    (hjal : checkJalAt 0 (pc + 2) .x1 (c0RelI64 0x91c (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (c0RelI64 0x91c (pc + 2)).toBitVec.setWidth 32 = 0x91c#32)
    (hret : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsL : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (hpure : ∀ c im, (execMegaMini setupOp 2 c im []).2.2.2 = .pure := by intros; rfl) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 3) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      imemAgreeOutside im0 im1 ((c0Slot slot).toNat / 4) ((c0Slot slot).toNat / 4 + 8) ∧
      readWords im1 (c0Slot slot) 8 = ws := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hsN := c0Slot_toNat (by lia : slot ≤ 8)
  have hImg0 : megaImageBytes 0 = 3576 := by decide
  have ⟨hpre, hc1, him1⟩ := hsetupOk c0 im0 hpc hsp
  have hblk := coreIoExec_of_megaBlock 0 1 pc [(pc, setupOp, 2)] hset c0 im0 []
    hpc hnt hnp hld hpre
  dsimp only at hblk
  let cS := { setSReg c0 .x10 (c0Slot slot) with pc := w32 (pc + 2) }
  have hblk' : CoreIoExec 0 (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cS ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1.trans hc1, h.2.1.trans him1⟩)
  have hntS : cS.trapped = false := by simp only [cS, setSReg_trapped, hnt]
  have hnpS : cS.pendingWb = none := by simp only [cS, setSReg_pendingWb, hnp]
  have hj := coreIoExec_jal_tgt 0 (pc + 2) .x1 (c0RelI64 0x91c (pc + 2)) 2 0x91c#32
    (w32 (pc + 4)) hjal (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia) htgt (by decide) cS im0 rfl hntS hnpS hld
  let cJ := { setSReg cS .x1 (w32 (pc + 4)) with pc := 0x91c#32 }
  obtain ⟨trP, c1, im1, hcmP, hexP, hpc1, hnt1, hnp1, hld1, hag1, hrd1, hfr1⟩ :=
    c0_pop8_x19_exec cJ im0 (c0Slot slot) (w32 (pc + 4)) ws hwsL rfl
      (by simp only [cJ, setSReg_trapped, hntS]) (by simp only [cJ, setSReg_pendingWb, hnpS]) hld
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
      (by simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte])
      (by lia) (by lia) (by lia)
  have hcm0 : commProj (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2 = [] := by
    dsimp only [evalMegaBlock]
    rw [commProj_cons_ite, hpure c0 im0]
    rfl
  refine ⟨_, c1, im1, ?_,
    (hblk'.trans hj).trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, ?_, hag1, hrd1⟩
  · simp only [commProj_append, hcm0, show commProj [(w32 (pc + 2), .pure)] = [] from rfl,
      hcmP, List.nil_append]
  · rw [hfr1 .x2]
    simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
      reduceCtorEq, ↓reduceIte, hsp]

theorem c0_call_wait_c1_exec (pc : Nat) (_hlt : pc < 0x1000)
    (hjal : checkJalAt 0 pc .x1 (c0RelI64 0x89c pc) 2 = true)
    (htgt : w32 pc + (c0RelI64 0x89c pc).toBitVec.setWidth 32 = 0x89c#32)
    (hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1,
      commProj tr = c0WaitComm ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj := coreIoExec_jal_tgt 0 pc .x1 (c0RelI64 0x89c pc) 2 0x89c#32 (w32 (pc + 2))
    hjal (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia) htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x89c#32 }
  obtain ⟨trW, c1, hcmW, hexW, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_wait_c1_exec cJ im0 (w32 (pc + 2)) rfl (by simp only [cJ, setSReg_trapped, hnt])
      (by simp only [cJ, setSReg_pendingWb, hnp]) hld
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  refine ⟨_, c1, ?_, hj.trans (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, ?_⟩
  · simp only [commProj_append, show commProj [(w32 pc, .pure)] = [] from rfl, hcmW,
      List.nil_append, c0WaitComm]
  · rw [hfr1 .x2 (by decide) (by decide)]
    simp only [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hsp]

private noncomputable def c0p1Push16A : List (Nat × MegaMiniOp × Nat) :=
  [(0x8d4, .lwFifo 0 .x10 0, 4), (0x8d8, .lwFifo 0 .x10 4, 4), (0x8dc, .lwFifo 0 .x10 8, 4),
   (0x8e0, .lwFifo 0 .x10 12, 4), (0x8e4, .lwFifo 0 .x10 16, 4)]

private noncomputable def c0p1Push16B : List (Nat × MegaMiniOp × Nat) :=
  [(0x8e8, .lw .x13 .x10 20, 2), (0x8ea, .fifoPush 0 .x13, 2),
   (0x8ec, .lwFifo 0 .x10 24, 4), (0x8f0, .lwFifo 0 .x10 28, 4)]

private theorem cert_c0p1Push16A : decodeMegaBlock 0 0x8d4 5 = some c0p1Push16A := by decide
private theorem cert_c0p1Push16B : decodeMegaBlock 0 0x8e8 4 = some c0p1Push16B := by decide
private theorem cert_c0p1Push16Ret : checkJalrAt 0 0x8f4 .x1 = true := by decide

private theorem c0_push8_x16_x13_exec (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32)
    (hwsL : ws.length = 8) (hpc : c0.pc = 0x8d4#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 0) ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp at hwsL
    exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  have hloc : ∀ k, k < 8 → isLocalWordAddr (srcPtr + w32 (4 * k)) := fun k hk =>
    addr_off_local srcPtr (4 * k) (by lia) hs4 (by lia)
  have hwi : ∀ k (hk : k < 8),
      im0.readWord ((srcPtr + w32 (4 * k)).extractLsb' 2 10) =
        ([w0, w1, w2, w3, w4, w5, w6, w7] : L32)[k]'(by simpa using hk) := fun k hk => by
    rw [← readWords_getElem im0 srcPtr 8 k hk (by lia)]
    simp only [hsRead]
  let cA := stepPc (stepPc (stepPc (stepPc (stepPc c0 4) 4) 4) 4) 4
  let trA : IoTr := [(0x8d4#32, .fifoPush 0 w0), (0x8d8#32, .fifoPush 0 w1),
    (0x8dc#32, .fifoPush 0 w2), (0x8e0#32, .fifoPush 0 w3), (0x8e4#32, .fifoPush 0 w4)]
  have hevA : ∀ v, evalMegaBlock c0p1Push16A (setSReg c0 .x13 v) im0 [] =
      (setSReg cA .x13 v, im0, [], trA) := fun v => by
    have h10v : getSReg (setSReg c0 .x13 v) .x10 = srcPtr :=
      (getSReg_setSReg_ne c0 (by decide) v).trans h10
    have h : evalMegaBlock c0p1Push16A (setSReg c0 .x13 v) im0 [] =
        (stepPc (stepPc (stepPc (stepPc (stepPc (setSReg c0 .x13 v) 4) 4) 4) 4) 4, im0, [], trA) :=
      evT_lwFifo h10v (i64w 0 0#32) (hwi 0 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 4 4#32) (hwi 1 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 8 8#32) (hwi 2 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 12 12#32) (hwi 3 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 16 16#32) (hwi 4 (by decide)) rfl
    simpa only [stepPc_x13_comm] using h
  have hblkA : CoreIoExec 0 trA
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cA .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h10v : getSReg (setSReg c0 .x13 v) .x10 = srcPtr :=
      (getSReg_setSReg_ne c0 (by decide) v).trans h10
    have hpreA : MegaBlockPre 0 c0p1Push16A (setSReg c0 .x13 v) im0 [] :=
      pre_lwFifo h10v (i64w 0 0#32) (hloc 0 (by decide)) <|
      pre_lwFifo (by sreg) (i64w 4 4#32) (hloc 1 (by decide)) <|
      pre_lwFifo (by sreg) (i64w 8 8#32) (hloc 2 (by decide)) <|
      pre_lwFifo (by sreg) (i64w 12 12#32) (hloc 3 (by decide)) <|
      pre_lwFifo (by sreg) (i64w 16 16#32) (hloc 4 (by decide)) trivial
    have hblk := coreIoExec_of_megaBlock 0 5 0x8d4 c0p1Push16A cert_c0p1Push16A
      (setSReg c0 .x13 v) im0 [] ((setSReg_pc ..).trans hpc)
      ((setSReg_trapped ..).trans hnt) ((setSReg_pendingWb ..).trans hnp) hld hpreA
    rw [hevA v] at hblk
    exact hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, h.1⟩, h.2.1⟩)
  have hpcA : cA.pc = 0x8e8#32 := by
    have h := evalMegaBlock_pc c0p1Push16A (setSReg c0 .x13 0#32) im0 []
    rw [hevA 0#32, setSReg_pc, setSReg_pc, hpc] at h
    exact h.trans (by decide)
  have hntA : cA.trapped = false := by
    unfold cA stepPc
    exact hnt
  have hnpA : cA.pendingWb = none := by
    unfold cA stepPc
    exact hnp
  have hgetA : ∀ r, getSReg cA r = getSReg c0 r := fun r =>
    (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans (gr_pc ..)
  let cB := stepPc (stepPc (stepPc (stepC cA .x13 w5 2) 2) 4) 4
  let trB : IoTr := [(0x8e8#32, .pure), (0x8ea#32, .fifoPush 0 w5),
    (0x8ec#32, .fifoPush 0 w6), (0x8f0#32, .fifoPush 0 w7)]
  have hblkB : CoreIoExec 0 trB
      (fun c im => (∃ v, c = setSReg cA .x13 v) ∧ im = im0)
      (fun c im => c = cB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    apply CoreIoExec.elim_x13
    intro v
    have h10v : getSReg (setSReg cA .x13 v) .x10 = srcPtr :=
      (getSReg_setSReg_ne cA (by decide) v).trans ((hgetA .x10).trans h10)
    have hpreB : MegaBlockPre 0 c0p1Push16B (setSReg cA .x13 v) im0 [] :=
      pre_lw h10v (i64w 20 20#32) (hloc 5 (by decide)) fun _ =>
      pre_push <| pre_lwFifo (by sreg) (i64w 24 24#32) (hloc 6 (by decide)) <|
      pre_lwFifo (by sreg) (i64w 28 28#32) (hloc 7 (by decide)) trivial
    have h10A : getSReg cA .x10 = srcPtr := (hgetA .x10).trans h10
    have hevB : evalMegaBlock c0p1Push16B (setSReg cA .x13 v) im0 [] = (cB, im0, [], trB) :=
      evT_lw_x13 (w := w5) h10v (i64w 20 20#32) (hwi 5 (by decide)) <|
      evT_push (v := w5) (by sreg) <|
      evT_lwFifo (by sreg) (i64w 24 24#32) (hwi 6 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 28 28#32) (hwi 7 (by decide)) rfl
    have hblk := coreIoExec_of_megaBlock 0 4 0x8e8 c0p1Push16B cert_c0p1Push16B
      (setSReg cA .x13 v) im0 [] ((setSReg_pc ..).trans hpcA)
      ((setSReg_trapped ..).trans hntA) ((setSReg_pendingWb ..).trans hnpA) hld hpreB
    rw [hevB] at hblk
    exact hblk
  have hpcB : cB.pc = 0x8f4#32 := by
    have h := evalMegaBlock_pc c0p1Push16B (setSReg cA .x13 0#32) im0 []
    have h10v : getSReg (setSReg cA .x13 0#32) .x10 = srcPtr :=
      (getSReg_setSReg_ne cA (by decide) 0#32).trans ((hgetA .x10).trans h10)
    have h10A : getSReg cA .x10 = srcPtr := (hgetA .x10).trans h10
    have hevB : evalMegaBlock c0p1Push16B (setSReg cA .x13 0#32) im0 [] = (cB, im0, [], trB) :=
      evT_lw_x13 (w := w5) h10v (i64w 20 20#32) (hwi 5 (by decide)) <|
      evT_push (v := w5) (by sreg) <|
      evT_lwFifo (by sreg) (i64w 24 24#32) (hwi 6 (by decide)) <|
      evT_lwFifo (by sreg) (i64w 28 28#32) (hwi 7 (by decide)) rfl
    rw [hevB, setSReg_pc, hpcA] at h
    exact h.trans (by decide)
  have hntB : cB.trapped = false := by
    unfold cB stepPc stepC
    exact hntA
  have hnpB : cB.pendingWb = none := by
    unfold cB stepPc stepC
    exact hnpA
  have hgetB : ∀ r, r ≠ .x13 → getSReg cB r = getSReg c0 r := fun r hr =>
    (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <| gr_ne_last hr (hgetA r)
  have hret := coreIoExec_jalr 0 0x8f4 .x1 cert_c0p1Push16Ret cB im0 hpcB hntB hnpB
    hld (by rw [(hgetB .x1 (by decide)).trans hra]; exact hraEv)
  have hret' : CoreIoExec 0 [(0x8f4#32, .pure)] (fun c im => c = cB ∧ im = im0)
      (fun c im => c = { cB with pc := ra } ∧ im = im0 ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
    simpa [(hgetB .x1 (by decide)).trans hra] using hret
  exact ⟨_, { cB with pc := ra }, rfl, ct (hblkA.trans hblkB) hret', rfl, hntB, hnpB,
    fun r hr => (getSReg_with_pc ..).trans (hgetB r hr)⟩

private theorem c0_call_wait_push16_exec (pcWait slot : Nat) (hslot : slot ≤ 6)
    (hlt : pcWait + 4 < 0x1000)
    (hjalW : checkJalAt 0 pcWait .x1 (c0RelI64 0x89c pcWait) 2 = true)
    (htgtW : w32 pcWait + (c0RelI64 0x89c pcWait).toBitVec.setWidth 32 = 0x89c#32)
    (hretW : w32 (pcWait + 2) &&& ~~~1#32 = w32 (pcWait + 2))
    (setupOp : MegaMiniOp)
    (hset : decodeMegaBlock 0 (pcWait + 2) 1 = some [(pcWait + 2, setupOp, 2)])
    (hsetupOk : ∀ c im, c.pc = w32 (pcWait + 2) → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pcWait + 2, setupOp, 2)] c im [] ∧
      (evalMegaBlock [(pcWait + 2, setupOp, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pcWait + 4) } ∧
      (evalMegaBlock [(pcWait + 2, setupOp, 2)] c im []).2.1 = im)
    (hjalP : checkJalAt 0 (pcWait + 4) .x1 (c0RelI64 0x8d4 (pcWait + 4)) 2 = true)
    (htgtP : w32 (pcWait + 4) + (c0RelI64 0x8d4 (pcWait + 4)).toBitVec.setWidth 32 = 0x8d4#32)
    (hretP : w32 (pcWait + 6) &&& ~~~1#32 = w32 (pcWait + 6))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsL : ws.length = 8)
    (hrd : readWords im0 (c0Slot slot) 8 = ws)
    (hpc : c0.pc = w32 pcWait) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (hpure : ∀ c im, (execMegaMini setupOp 2 c im []).2.2.2 = .pure := by intros; rfl) :
    ∃ tr c1,
      commProj tr = c0WaitComm ++ ws.map (.fifoPush 0) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pcWait + 6) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hsN := c0Slot_toNat (by lia : slot ≤ 8)
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
    c0_call_wait_c1_exec pcWait (by lia) hjalW htgtW hretW c0 im0 hpc hnt hnp hld hsp
  let cS := { setSReg cW .x10 (c0Slot slot) with pc := w32 (pcWait + 4) }
  have htrS_eq : ∀ v, (evalMegaBlock [(pcWait + 2, setupOp, 2)] (setSReg cW .x13 v) im0 []).2.2.2 =
      [(w32 (pcWait + 2), .pure)] := fun v => by
    dsimp only [evalMegaBlock]
    rw [hpure (setSReg cW .x13 v) im0]
  have hblkS : CoreIoExec 0 [(w32 (pcWait + 2), .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hok := hsetupOk (setSReg cW .x13 v) im0 (by simp only [setSReg_pc, hpcW])
      (by simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspW])
    have h1 := coreIoExec_of_megaBlock 0 1 (pcWait + 2) [(pcWait + 2, setupOp, 2)] hset
      (setSReg cW .x13 v) im0 [] (by simp only [setSReg_pc, hpcW])
      (by simp only [setSReg_trapped, hntW]) (by simp only [setSReg_pendingWb, hnpW]) hld hok.1
    dsimp only at h1
    rw [htrS_eq v] at h1
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1, hok.2.1]; dsimp only [cS]; simp only [setSReg]
              rw [regFile_set_x13_comm (r := .x10) (by decide)]⟩, hok.2.2 ▸ h.2.1⟩)
  have hntS : cS.trapped = false := by simp only [cS, setSReg_trapped, hntW]
  have hnpS : cS.pendingWb = none := by simp only [cS, setSReg_pendingWb, hnpW]
  let cJ := { setSReg cS .x1 (w32 (pcWait + 6)) with pc := 0x8d4#32 }
  have hnextP : w32 (pcWait + 4) + w32 2 = w32 (pcWait + 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hjP : CoreIoExec 0 [(w32 (pcWait + 4), .pure)]
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 (pcWait + 4) .x1 (c0RelI64 0x8d4 (pcWait + 4)) 2 0x8d4#32
      (w32 (pcWait + 6)) hjalP hnextP htgtP (by decide) (setSReg cS .x13 v) im0
      (by simp only [setSReg_pc]; rfl) (by simp only [setSReg_trapped, hntS])
      (by simp only [setSReg_pendingWb, hnpS]) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]
              rw [regFile_set_x13_comm (r := .x1) (by decide)]⟩, h.2.1⟩)
  obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_push8_x16_x13_exec cJ im0 (c0Slot slot) (w32 (pcWait + 6)) ws hwsL rfl
      (by simp only [cJ, setSReg_trapped, hntS]) (by simp only [cJ, setSReg_pendingWb, hnpS]) hld
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hretP
      (by simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte])
      (by lia) (by lia) hrd
  refine ⟨_, c1, ?_, ((hexW.trans hblkS).trans hjP).trans hexP, hpc1, hnt1, hnp1, ?_⟩
  · simp only [commProj_append, hcmW, show commProj [(w32 (pcWait + 2), .pure)] = [] from rfl,
      show commProj [(w32 (pcWait + 4), .pure)] = [] from rfl, hcmP, List.append_nil]
  · rw [hfr1 .x2 (by decide)]
    simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
      reduceCtorEq, ↓reduceIte, hspW]

theorem c0_pop3_slot6_x13_exec (pc : Nat) (_hlt : pc + 6 < 0x1000)
    (hdec : decodeMegaBlock 0 pc 3 = some
      [(pc, .swFifo 0 .x2 0xc0, 2), (pc + 2, .swFifo 0 .x2 0xc4, 2),
       (pc + 4, .swFifo 0 .x2 0xc8, 2)])
    (c0 : CSt) (im0 : Imem) (as : L32) (haL : as.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1 im1,
      commProj tr = (as.take 3).map (.fifoPop 0) ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = w32 (pc + 6) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 ((c0Slot 6).toNat / 4) ((c0Slot 6).toNat / 4 + 3) ∧
      readWords im1 (c0Slot 6) 3 = as.take 3 ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg := by
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨a0, a1, a2, tl, rfl⟩ : ∃ a0 a1 a2 tl, as = a0 :: a1 :: a2 :: tl := by
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, tl⟩⟩⟩
    all_goals simp at haL
    exact ⟨a0, a1, a2, tl, rfl⟩
  let ops : List (Nat × MegaMiniOp × Nat) :=
    [(pc, .swFifo 0 .x2 0xc0, 2), (pc + 2, .swFifo 0 .x2 0xc4, 2),
     (pc + 4, .swFifo 0 .x2 0xc8, 2)]
  have hS0 : isMegaStackWordAddr 0 (c0Sp + 0xc0#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hS1 : isMegaStackWordAddr 0 (c0Sp + 0xc4#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hS2 : isMegaStackWordAddr 0 (c0Sp + 0xc8#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hpre : MegaBlockPre 0 ops c0 im0 [a0, a1, a2] :=
    pre_swFifo hsp (i64w 0xc0 0xc0#32) hS0 fun _ =>
    pre_swFifo (by sreg) (i64w 0xc4 0xc4#32) hS1 fun _ =>
    pre_swFifo (by sreg) (i64w 0xc8 0xc8#32) hS2 fun _ => trivial
  let imA := im0.writeWord ((c0Sp + 0xc0#32).extractLsb' 2 10) a0
  let imB := imA.writeWord ((c0Sp + 0xc4#32).extractLsb' 2 10) a1
  let imC := imB.writeWord ((c0Sp + 0xc8#32).extractLsb' 2 10) a2
  let cF := stepPc (stepPc (stepPc c0 2) 2) 2
  have hev : evalMegaBlock ops c0 im0 [a0, a1, a2] =
      (cF, imC, [], [(w32 pc, .fifoPop 0 a0), (w32 (pc + 2), .fifoPop 0 a1),
        (w32 (pc + 4), .fifoPop 0 a2)]) :=
    evT_swFifo hsp (i64w 0xc0 0xc0#32) <| evT_swFifo (by sreg) (i64w 0xc4 0xc4#32) <|
    evT_swFifo (by sreg) (i64w 0xc8 0xc8#32) rfl
  have hblk := coreIoExec_of_megaBlock_x13 0 3 pc ops hdec rfl c0 im0 [a0, a1, a2]
    hpc hnt hnp hld hpre
  have hpc1 : cF.pc = w32 (pc + 6) := by
    have h := evalMegaBlock_pc ops c0 im0 [a0, a1, a2]
    rw [hev, hpc] at h
    rw [h]
    dsimp only [blockBytes, ops]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  rw [hev] at hblk
  have hagA : imemAgreeOutside im0 imA 992 993 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0xc0#32) (by decide) (by decide) (by decide)
  have hagB : imemAgreeOutside imA imB 993 994 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0xc4#32) (by decide) (by decide) (by decide)
  have hagC : imemAgreeOutside imB imC 994 995 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0xc8#32) (by decide) (by decide) (by decide)
  refine ⟨_, cF, imC, rfl, hblk, hpc1, by unfold cF stepPc; exact hnt,
    by
      unfold cF stepPc
      exact hnp,
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hld hS0) hS1) hS2, ?_, ?_,
    fun reg => (gr_pc ..).trans <| (gr_pc ..).trans (gr_pc ..)⟩
  · intro w hw
    have h6N : (c0Slot 6).toNat / 4 = 992 := by decide
    rw [h6N] at hw
    rw [hagC w (by lia), hagB w (by lia), hagA w (by lia)]
  · change readWords imC (c0Slot 6) 3 = [a0, a1, a2]
    have h0 : imC.readWord ((c0Slot 6 + 0#32).extractLsb' 2 10) = a0 := by
      have heq : (c0Slot 6 + 0#32).extractLsb' 2 10 = (c0Sp + 0xc0#32).extractLsb' 2 10 := by decide
      rw [heq, hagC _ (Or.inl (by decide)), hagB _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same ..
    have h1 : imC.readWord ((c0Slot 6 + 4#32).extractLsb' 2 10) = a1 := by
      have heq : (c0Slot 6 + 4#32).extractLsb' 2 10 = (c0Sp + 0xc4#32).extractLsb' 2 10 := by decide
      rw [heq, hagC _ (Or.inl (by decide))]
      exact WordMem.readWord_writeWord_same ..
    have h2 : imC.readWord ((c0Slot 6 + 8#32).extractLsb' 2 10) = a2 := by
      have heq : (c0Slot 6 + 8#32).extractLsb' 2 10 = (c0Sp + 0xc8#32).extractLsb' 2 10 := by decide
      rw [heq]
      exact WordMem.readWord_writeWord_same ..
    have hr3 : readWords imC (c0Slot 6) 3 =
        [imC.readWord ((c0Slot 6 + 0#32).extractLsb' 2 10),
         imC.readWord ((c0Slot 6 + 4#32).extractLsb' 2 10),
         imC.readWord ((c0Slot 6 + 8#32).extractLsb' 2 10)] := rfl
    rw [hr3, h0, h1, h2]

theorem c0_call_setup3_exec (pc jalPc tgt retPc d s1 s2 : Nat)
    (nOps jalSz : Nat) (ops : List (Nat × MegaMiniOp × Nat))
    (hdec : decodeMegaBlock 0 pc nOps = some ops)
    (hsetup : ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧
      commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 jalPc ∧
      (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2)
    (hjal : checkJalAt 0 jalPc .x1 (c0RelI64 tgt jalPc) jalSz = true)
    (htgt : w32 jalPc + (c0RelI64 tgt jalPc).toBitVec.setWidth 32 = w32 tgt)
    (hnext : w32 jalPc + w32 jalSz = w32 retPc)
    (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = w32 tgt ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = w32 retPc ∧ getSReg c1 .x2 = c0Sp ∧
      getSReg c1 .x10 = c0Slot d ∧ getSReg c1 .x11 = c0Slot s1 ∧
      getSReg c1 .x12 = c0Slot s2 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  obtain ⟨hpre, hcm0, hpcS, himS, hspS, h10S, h11S, h12S⟩ := hsetup c0 im0 hpc hsp
  let r := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock 0 nOps pc ops hdec c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hblk' : CoreIoExec 0 r.2.2.2 (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r.1 ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himS ▸ h.2.1⟩)
  have hntS : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 0 jalPc .x1 (c0RelI64 tgt jalPc) jalSz (w32 tgt) (w32 retPc)
    hjal hnext htgt htgtEv r.1 im0 hpcS hntS hnpS hld
  let cJ := { setSReg r.1 .x1 (w32 retPc) with pc := w32 tgt }
  refine ⟨_, cJ, ?_, (hblk'.trans hj).conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    rfl, by simp only [cJ, setSReg_trapped, hntS], by simp only [cJ, setSReg_pendingWb, hnpS],
    by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hspS],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h10S],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h11S],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h12S]⟩
  simp only [commProj_append, show commProj r.2.2.2 = [] from hcm0,
    show commProj [(w32 jalPc, .pure)] = [] from rfl, List.nil_append]

theorem c0_call_setup3_x13_exec (pc jalPc tgt retPc d s1 s2 : Nat)
    (nOps jalSz : Nat) (ops : List (Nat × MegaMiniOp × Nat))
    (hdec : decodeMegaBlock 0 pc nOps = some ops)
    (hsetup : ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧
      commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 jalPc ∧
      (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2 ∧
      ∀ v : W32,
        (evalMegaBlock ops (setSReg c .x13 v) im []).2.2.2 = (evalMegaBlock ops c im []).2.2.2 ∧
        (evalMegaBlock ops (setSReg c .x13 v) im []).1 =
          setSReg (evalMegaBlock ops c im []).1 .x13 v)
    (hjal : checkJalAt 0 jalPc .x1 (c0RelI64 tgt jalPc) jalSz = true)
    (htgt : w32 jalPc + (c0RelI64 tgt jalPc).toBitVec.setWidth 32 = w32 tgt)
    (hnext : w32 jalPc + w32 jalSz = w32 retPc)
    (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = w32 tgt ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = w32 retPc ∧ getSReg c1 .x2 = c0Sp ∧
      getSReg c1 .x10 = c0Slot d ∧ getSReg c1 .x11 = c0Slot s1 ∧
      getSReg c1 .x12 = c0Slot s2 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨_, hcm0, hpcS, himS, hspS, h10S, h11S, h12S, hx13⟩ := hsetup c0 im0 hpc hsp
  let r := evalMegaBlock ops c0 im0 []
  have hblk : CoreIoExec 0 r.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r.1 .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hok := hsetup (setSReg c0 .x13 v) im0 (by simp only [setSReg_pc, hpc])
      (by simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp])
    have h1 := coreIoExec_of_megaBlock 0 nOps pc ops hdec (setSReg c0 .x13 v) im0 []
      (by simp only [setSReg_pc, hpc]) (by simp only [setSReg_trapped, hnt])
      (by simp only [setSReg_pendingWb, hnp]) hld hok.1
    dsimp only at h1
    rw [(hx13 v).1] at h1
    exact h1.conseq (fun _ _ h => h)
      (fun c im h => ⟨⟨v, h.1.trans (hx13 v).2⟩, hok.2.2.2.1 ▸ h.2.1⟩)
  have hntS : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  let cJ := { setSReg r.1 .x1 (w32 retPc) with pc := w32 tgt }
  have hj : CoreIoExec 0 [(w32 jalPc, .pure)]
      (fun c im => (∃ v, c = setSReg r.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 jalPc .x1 (c0RelI64 tgt jalPc) jalSz (w32 tgt) (w32 retPc)
      hjal hnext htgt htgtEv (setSReg r.1 .x13 v) im0 (by simp only [setSReg_pc, r, hpcS])
      (by simp only [setSReg_trapped, hntS]) (by simp only [setSReg_pendingWb, hnpS]) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]
              rw [regFile_set_x13_comm (r := .x1) (by decide)]⟩, h.2.1⟩)
  refine ⟨_, cJ, ?_, hblk.trans hj, rfl,
    by simp only [cJ, setSReg_trapped, hntS], by simp only [cJ, setSReg_pendingWb, hnpS],
    by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hspS],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h10S],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h11S],
    by simp only [cJ, r, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      h12S]⟩
  simp only [commProj_append, show commProj r.2.2.2 = [] from hcm0,
    show commProj [(w32 jalPc, .pure)] = [] from rfl, List.nil_append]

/-! ## 3. Shared Tail `.Ldbl_tail` (`0xa54..0xa66`) -/

private theorem cert_dblTailP16S :
    decodeMegaBlock 0 0xa54 1 = some [(0xa54, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_dblTailP16J : checkJalAt 0 0xa56 .x1 (c0RelI64 0x8d4 0xa56) 2 = true := by
  decide
private theorem cert_dblTailPopS :
    decodeMegaBlock 0 0xa58 1 = some [(0xa58, .imm .addi .x10 .x2 0x40, 2)] := by decide
private theorem cert_dblTailPopJ : checkJalAt 0 0xa5a .x1 (c0RelI64 0x91c 0xa5a) 2 = true := by
  decide
private theorem cert_dblTailP18S :
    decodeMegaBlock 0 0xa5c 1 = some [(0xa5c, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_dblTailP18J : checkJalAt 0 0xa5e .x1 (c0RelI64 0x8f8 0xa5e) 2 = true := by
  decide
private theorem cert_dblTailWait : checkJalAt 0 0xa60 .x1 (c0RelI64 0x89c 0xa60) 2 = true := by
  decide
private theorem cert_dblTailLw :
    decodeMegaBlock 0 0xa62 1 = some [(0xa62, .lw .x1 .x2 0x138, 4)] := by decide
private theorem cert_dblTailRet : checkJalrAt 0 0xa66 .x1 = true := by decide

theorem c0_lw138_ret_x13_exec (pc : Nat) (hdec : decodeMegaBlock 0 pc 1 =
      some [(pc, .lw .x1 .x2 0x138, 4)])
    (hret : checkJalrAt 0 (pc + 4) .x1 = true) (_hlt : pc + 4 < 0x1000)
    (c0 : CSt) (im0 : Imem) (ra : W32) (hraEv : ra &&& ~~~1#32 = ra)
    (hraM : im0.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = c0Sp := by
  have hloc : isLocalWordAddr (c0Sp + 0x138#32) := by refine ⟨?_, ?_⟩ <;> decide
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .lw .x1 .x2 0x138, 4)]
  let cR := stepC c0 .x1 ra 4
  have hev : evalMegaBlock ops c0 im0 [] = (cR, im0, [], [(w32 pc, .pure)]) :=
    evT_lw hsp (i64w 0x138 0x138#32) hraM rfl
  have hblk := coreIoExec_of_megaBlock_x13 0 1 pc ops hdec rfl c0 im0 [] hpc hnt hnp hld
    (pre_lw hsp (i64w 0x138 0x138#32) hloc fun _ => trivial)
  have hpcR : cR.pc = w32 (pc + 4) := by
    have h := evalMegaBlock_pc ops c0 im0 []
    rw [hev, hpc] at h
    rw [h]
    dsimp only [blockBytes, ops]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  rw [hev] at hblk
  have hntR : cR.trapped = false := by
    unfold cR stepC
    exact hnt
  have hnpR : cR.pendingWb = none := by
    unfold cR stepC
    exact hnp
  have h1R : getSReg cR .x1 = ra := by
    dsimp only [cR]
    sreg
  have h2R : getSReg cR .x2 = c0Sp := by
    dsimp only [cR]
    sreg
  let cEnd := { cR with pc := ra }
  have hjr : CoreIoExec 0 [(w32 (pc + 4), .pure)]
      (fun c im => (∃ v, c = setSReg cR .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cEnd .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1v : getSReg (setSReg cR .x13 v) .x1 = ra :=
      (getSReg_setSReg_ne cR (by decide) v).trans h1R
    have h1 := coreIoExec_jalr 0 (pc + 4) .x1 hret (setSReg cR .x13 v) im0
      ((setSReg_pc ..).trans hpcR) ((setSReg_trapped ..).trans hntR)
      ((setSReg_pendingWb ..).trans hnpR) hld (by rw [h1v]; exact hraEv)
    exact h1.conseq (fun _ _ h => h)
      (fun _ _ h => ⟨⟨v, by rw [h.1, h1v]; dsimp only [cEnd]; rfl⟩, h.2.1⟩)
  exact ⟨_, cEnd, rfl, hblk.trans hjr, rfl, hntR, hnpR,
    (getSReg_with_pc ..).trans h1R, (getSReg_with_pc ..).trans h2R⟩

theorem c0_dbl_tail_exec (c0 : CSt) (im0 : Imem) (ra : W32) (x3 y3 z3 : L32)
    (hxL : x3.length = 8) (hyL : y3.length = 8) (hzL : z3.length = 8)
    (hrdX : readWords im0 (c0Slot 0) 8 = x3) (hrdY : readWords im0 (c0Slot 1) 8 = y3)
    (hraEv : ra &&& ~~~1#32 = ra) (hraM : im0.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra)
    (hpc : c0.pc = 0xa54#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1 im1,
      commProj tr = c0DblTailComm x3 y3 z3 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = x3 ∧ readWords im1 (c0Slot 1) 8 = y3 ∧
      readWords im1 (c0Slot 2) 8 = z3 ∧ c0P1Preserves im0 im1 := by
  obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, hsp1⟩ :=
    c0_call_1arg_push_exec 0xa54 0 0 (by decide) (Or.inl ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_dblTailP16S (mk_setup1_add0 0xa54 (by decide))
      0x8d4 rfl cert_dblTailP16J (by decide) (by decide) c0 im0 x3 hxL hrdX hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hag2, hrdZ2⟩ :=
    c0_call_1arg_pop19_exec 0xa58 2 (by decide) (by decide) (.imm .addi .x10 .x2 0x40)
      cert_dblTailPopS (mk_setup1_addi 0xa58 2 0x40 (by decide) (by decide))
      cert_dblTailPopJ (by decide) (by decide) c1 im0 z3 hzL hpc1 hnt1 hnp1 hld hsp1
  have hrdX2 : readWords im2 (c0Slot 0) 8 = x3 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hrdX
  have hrdY2 : readWords im2 (c0Slot 1) 8 = y3 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hrdY
  have hraM2 : im2.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag2 _ (Or.inr (by decide))]
    exact hraM
  obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, hsp3⟩ :=
    c0_call_1arg_push_exec 0xa5c 1 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x20) cert_dblTailP18S
      (mk_setup1_addi 0xa5c 1 0x20 (by decide) (by decide))
      0x8f8 rfl cert_dblTailP18J (by decide) (by decide) c2 im2 y3 hyL hrdY2 hpc2 hnt2 hnp2 hld2
        hsp2
  obtain ⟨tr4, c4, hcm4, hex4, hpc4, hnt4, hnp4, hsp4⟩ :=
    c0_call_wait_c1_exec 0xa60 (by decide) cert_dblTailWait (by decide) (by decide)
      c3 im2 hpc3 hnt3 hnp3 hld2 hsp3
  obtain ⟨tr5, c5, hcm5, hex5, hpc5, hnt5, hnp5, _, hsp5⟩ :=
    c0_lw138_ret_x13_exec 0xa62 cert_dblTailLw cert_dblTailRet (by decide)
      c4 im2 ra hraEv hraM2 hpc4 hnt4 hnp4 hld2 hsp4
  refine ⟨_, c5, im2, ?_,
    ((((hex1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hex2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex4).trans hex5,
    hpc5, hnt5, hnp5, hld2, hsp5, hrdX2, hrdY2, hrdZ2,
    fun w hw => hag2 w (Or.inr (by
      have h2N : (c0Slot 2).toNat / 4 = 960 := by decide
      rcases hw with ⟨h1, _⟩ | h2 | h3 <;> lia))⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, List.append_nil, c0DblTailComm,
    List.append_assoc, ↓reduceIte, show (2 = 0) = False from by decide]

/-! ## 4. `do_dbl4c_body` (`0x9e8..0xa66`) -/

private noncomputable def dblOps0 : List (Nat × MegaMiniOp × Nat) :=
  [(0x9e8, .sw .x1 .x2 0x138, 4)]
private noncomputable def dblOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x9ec, .imm .addi .x10 .x2 0x60, 2), (0x9ee, .imm .addi .x11 .x2 0x40, 2),
   (0x9f0, .bin .add .x12 .x0 .x11, 2)]
private noncomputable def dblOps3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x9fa, .imm .addi .x10 .x2 0x80, 2), (0x9fc, .bin .add .x11 .x0 .x2, 2),
   (0x9fe, .imm .addi .x12 .x2 0x60, 2)]
private noncomputable def dblOps5 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa10, .imm .addi .x10 .x2 0xa0, 2), (0xa12, .imm .addi .x11 .x2 0xc0, 2),
   (0xa14, .imm .addi .x12 .x2 0x80, 2)]
private noncomputable def dblOps8 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa24, .imm .addi .x10 .x2 0x60, 2), (0xa26, .imm .addi .x11 .x2 0xa0, 2),
   (0xa28, .bin .add .x12 .x0 .x11, 2)]
private noncomputable def dblOps10 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa32, .nop, 2), (0xa34, .bin .add .x10 .x0 .x2, 2),
   (0xa36, .imm .addi .x11 .x2 0x60, 2), (0xa38, .imm .addi .x12 .x2 0x80, 2)]
private noncomputable def dblOps12 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa4a, .imm .addi .x10 .x2 0x20, 2), (0xa4c, .imm .addi .x11 .x2 0xc0, 2),
   (0xa4e, .imm .addi .x12 .x2 0xa0, 2)]

private theorem cert_dbl0 : decodeMegaBlock 0 0x9e8 1 = some dblOps0 := by decide
private theorem cert_dbl1 : decodeMegaBlock 0 0x9ec 3 = some dblOps1 := by decide
private theorem cert_dbl1J : checkJalAt 0 0x9f2 .x1 (c0RelI64 0x1c8 0x9f2) 4 = true := by decide
private theorem cert_dbl2S :
    decodeMegaBlock 0 0x9f6 1 = some [(0x9f6, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_dbl2J : checkJalAt 0 0x9f8 .x1 (c0RelI64 0x8d4 0x9f8) 2 = true := by decide
private theorem cert_dbl3 : decodeMegaBlock 0 0x9fa 3 = some dblOps3 := by decide
private theorem cert_dbl3J : checkJalAt 0 0xa00 .x1 (c0RelI64 0x848 0xa00) 2 = true := by decide
private theorem cert_dbl4W : checkJalAt 0 0xa02 .x1 (c0RelI64 0x89c 0xa02) 2 = true := by decide
private theorem cert_dbl4S :
    decodeMegaBlock 0 0xa04 1 = some [(0xa04, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_dbl4J : checkJalAt 0 0xa06 .x1 (c0RelI64 0x8d4 0xa06) 2 = true := by decide
private theorem cert_dbl5W : checkJalAt 0 0xa08 .x1 (c0RelI64 0x89c 0xa08) 2 = true := by decide
private theorem cert_dbl5P : decodeMegaBlock 0 0xa0a 3 = some
    [(0xa0a, .swFifo 0 .x2 0xc0, 2), (0xa0c, .swFifo 0 .x2 0xc4, 2),
     (0xa0e, .swFifo 0 .x2 0xc8, 2)] := by decide
private theorem cert_dbl5 : decodeMegaBlock 0 0xa10 3 = some dblOps5 := by decide
private theorem cert_dbl5J : checkJalAt 0 0xa16 .x1 (c0RelI64 0x204 0xa16) 4 = true := by decide
private theorem cert_dbl6S :
    decodeMegaBlock 0 0xa1a 1 = some [(0xa1a, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_dbl6J : checkJalAt 0 0xa1c .x1 (c0RelI64 0x91c 0xa1c) 2 = true := by decide
private theorem cert_dbl7S :
    decodeMegaBlock 0 0xa1e 1 = some [(0xa1e, .imm .addi .x10 .x2 0xa0, 2)] := by decide
private theorem cert_dbl7J : checkJalAt 0 0xa20 .x1 (c0RelI64 0x8d4 0xa20) 2 = true := by decide
private theorem cert_dbl8W : checkJalAt 0 0xa22 .x1 (c0RelI64 0x89c 0xa22) 2 = true := by decide
private theorem cert_dbl8 : decodeMegaBlock 0 0xa24 3 = some dblOps8 := by decide
private theorem cert_dbl8J : checkJalAt 0 0xa2a .x1 (c0RelI64 0x200 0xa2a) 4 = true := by decide
private theorem cert_dbl9S :
    decodeMegaBlock 0 0xa2e 1 = some [(0xa2e, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_dbl9J : checkJalAt 0 0xa30 .x1 (c0RelI64 0x8d4 0xa30) 2 = true := by decide
private theorem cert_dbl10 : decodeMegaBlock 0 0xa32 4 = some dblOps10 := by decide
private theorem cert_dbl10J : checkJalAt 0 0xa3a .x1 (c0RelI64 0x8 0xa3a) 4 = true := by decide
private theorem cert_dbl11S :
    decodeMegaBlock 0 0xa3e 1 = some [(0xa3e, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_dbl11J : checkJalAt 0 0xa40 .x1 (c0RelI64 0x8f8 0xa40) 2 = true := by decide
private theorem cert_dbl12W : checkJalAt 0 0xa42 .x1 (c0RelI64 0x89c 0xa42) 2 = true := by decide
private theorem cert_dbl12P : decodeMegaBlock 0 0xa44 3 = some
    [(0xa44, .swFifo 0 .x2 0xc0, 2), (0xa46, .swFifo 0 .x2 0xc4, 2),
     (0xa48, .swFifo 0 .x2 0xc8, 2)] := by decide
private theorem cert_dbl12 : decodeMegaBlock 0 0xa4a 3 = some dblOps12 := by decide
private theorem cert_dbl12J : checkJalAt 0 0xa50 .x1 (c0RelI64 0x208 0xa50) 4 = true := by decide

private theorem c0_do_dbl4c_stageA_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (x1 z1 : L32) (d : C0DblData) (hd : d.valid)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hpc : c0.pc = 0x9e8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) :
    let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let a1 := natToWords32 8 (fpAdd (words32Nat x1) (words32Nat zsq))
    let a := natToWords32 8 ((3 * montMul (words32Nat d.dFull) (words32Nat a1)) % p256)
    ∃ tr c1 im1,
      commProj tr =
        c0MulMasterComm z1 z1 ++ zsq.map (.fifoPush 0) ++ c0WaitComm ++ a1.map (.fifoPush 0) ++
        c0WaitComm ++ (d.dFull.take 3).map (.fifoPop 0) ++ c0NodispComm d.dFull a1 ++
        d.d2.map (.fifoPop 3) ++ a.map (.fifoPush 0) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xa22#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      im1.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra ∧
      readWords im1 (c0Slot 4) 8 = d.d2 ∧ readWords im1 (c0Slot 5) 8 = a ∧
      c0P1Preserves im0 im1 := by
  have h138S : isMegaStackWordAddr 0 (c0Sp + 0x138#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let imA := im0.writeWord ((c0Sp + 0x138#32).extractLsb' 2 10) ra
  let c0A := stepPc c0 4
  have hev0 : evalMegaBlock dblOps0 c0 im0 [] = (c0A, imA, [], [(0x9e8#32, .pure)]) :=
    evT_sw hsp hra (i64w 0x138 0x138#32) rfl
  have hblk0 := coreIoExec_of_megaBlock 0 1 0x9e8 dblOps0 cert_dbl0 c0 im0 [] hpc hnt hnp hld
    (pre_sw hsp (i64w 0x138 0x138#32) h138S fun _ => trivial)
  have hpcA : c0A.pc = 0x9ec#32 := by
    have h := evalMegaBlock_pc dblOps0 c0 im0 []
    rw [hev0, hpc] at h
    exact h.trans (by decide)
  rw [hev0] at hblk0
  have hagA : imemAgreeOutside im0 imA 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x138#32) (by decide) (by decide) (by decide)
  have hldA : MegaImemLoaded 0 imA := megaImemLoaded_writeWord_stack hld h138S
  have hntA : c0A.trapped = false := by
    unfold c0A stepPc
    exact hnt
  have hnpA : c0A.pendingWb = none := by
    unfold c0A stepPc
    exact hnp
  have hspA : getSReg c0A .x2 = c0Sp := by
    dsimp only [c0A]
    sreg
  have hrdXA : readWords imA (c0Slot 0) 8 = x1 :=
    (readWords_eq_of_agreeOutside hagA (by decide) (by decide) (Or.inl (by decide))).trans hrdX
  have hrdZA : readWords imA (c0Slot 2) 8 = z1 :=
    (readWords_eq_of_agreeOutside hagA (by decide) (by decide) (Or.inl (by decide))).trans hrdZ
  have hraA : imA.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    WordMem.readWord_writeWord_same ..
  obtain ⟨tr1s, c1s, hcm1s, hex1s, hpc1s, hnt1s, hnp1s, h1_1s, h2_1s, h10_1s, h11_1s, h12_1s⟩ :=
    c0_call_setup3_exec 0x9ec 0x9f2 0x1c8 0x9f6 3 2 2 3 4 dblOps1 cert_dbl1
      (mk_setup3_ev dblOps1 0x9ec 0x9f2 3 2 2 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_addi (v := c0Slot 3) hsp' (by decide) <|
          ev_addi (v := c0Slot 2) (by sreg) (by decide) <|
          ev_add (gr_x0 _) (by sreg) (BitVec.zero_add _) <|
          ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩))
      cert_dbl1J (by decide) (by decide) (by decide) c0A imA hpcA hntA hnpA hldA hspA
  obtain ⟨tr1m, c1, im1, hcm1m, hex1m, hpc1, hnt1, hnp1, hld1, hag1, hrdZsq, _, hsp1⟩ :=
    c0_fe_mul_2c_master_exec c1s imA (c0Slot 3) (c0Slot 2) (c0Slot 2) c0Sp 0x9f6#32 z1 z1
      hzL hzL hzLt hzLt hpc1s hnt1s hnp1s hldA h2_1s h1_1s (by decide) h10_1s h11_1s h12_1s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdZA (by decide) (by decide) (by decide) hrdZA (by decide)
  let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  have ⟨hzsqL, hzsqLt⟩ := c0_natToWords_lt (montMul_lt (words32Nat z1) (words32Nat z1))
  have hrdX1 : readWords im1 (c0Slot 0) 8 = x1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag1).trans hrdXA
  have hra1 : im1.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag1 _ (by decide)).trans hraA
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c0_call_1arg_push_exec 0x9f6 3 0 (by decide) (Or.inl ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x60) cert_dbl2S
      (mk_setup1_addi 0x9f6 3 0x60 (by decide) (by decide))
      0x8d4 rfl cert_dbl2J (by decide) (by decide) c1 im1 zsq hzsqL hrdZsq hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3s, c3s, hcm3s, hex3s, hpc3s, hnt3s, hnp3s, h1_3s, h2_3s, h10_3s, h11_3s, h12_3s⟩ :=
    c0_call_setup3_exec 0x9fa 0xa00 0x848 0xa02 4 0 3 3 2 dblOps3 cert_dbl3
      (mk_setup3_ev dblOps3 0x9fa 0xa00 4 0 3 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_addi (v := c0Slot 4) hsp' (by decide) <|
          ev_add (v := c0Slot 0) (gr_x0 _) (by sreg) (by rw [BitVec.zero_add]; rfl) <|
          ev_addi (v := c0Slot 3) (by sreg) (by decide) <|
          ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩))
      cert_dbl3J (by decide) (by decide) (by decide) c2 im1 hpc2 hnt2 hnp2 hld1 hsp2
  obtain ⟨tr3a, c3, im3, hcm3a, hex3a, hpc3, hnt3, hnp3, hld3, hag3, hrdA1, hfr3⟩ :=
    c0_fe_add_exec c3s im1 (c0Slot 4) (c0Slot 0) (c0Slot 3) 0xa02#32 x1 zsq hxL hzsqL hxLt hzsqLt
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdX1 (by decide) (by decide)
      hrdZsq (by decide) (by decide) hpc3s hnt3s hnp3s hld1 h10_3s h11_3s h12_3s h1_3s (by decide)
  let a1 := natToWords32 8 (fpAdd (words32Nat x1) (words32Nat zsq))
  have ⟨ha1L, ha1Lt⟩ := c0_natToWords_lt (fpAdd_lt (words32Nat x1) (words32Nat zsq))
  have hsp3 : getSReg c3 .x2 = c0Sp := hfr3.2.trans h2_3s
  have hra3 : im3.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag3 _ (Or.inr (by decide))]
    exact hra1
  obtain ⟨tr4, c4, hcm4, hex4, hpc4, hnt4, hnp4, hsp4⟩ :=
    c0_call_wait_push16_exec 0xa02 4 (by decide) (by decide) cert_dbl4W (by decide) (by decide)
      (.imm .addi .x10 .x2 0x80) cert_dbl4S
      (mk_setup1_addi 0xa04 4 0x80 (by decide) (by decide))
      cert_dbl4J (by decide) (by decide) c3 im3 a1 ha1L hrdA1 hpc3 hnt3 hnp3 hld3 hsp3
  obtain ⟨tr5w, c5w, hcm5w, hex5w, hpc5w, hnt5w, hnp5w, hsp5w⟩ :=
    c0_call_wait_c1_exec 0xa08 (by decide) cert_dbl5W (by decide) (by decide)
      c4 im3 hpc4 hnt4 hnp4 hld3 hsp4
  obtain ⟨tr5p, c5p, im5p, hcm5p, hex5p, hpc5p, hnt5p, hnp5p, hld5p, hag5p, hrdD3, hfr5p⟩ :=
    c0_pop3_slot6_x13_exec 0xa0a (by decide) cert_dbl5P c5w im3 d.dFull hd.1 hpc5w hnt5w hnp5w hld3
      hsp5w
  have hrdA1_5p : readWords im5p (c0Slot 4) 8 = a1 :=
    (readWords_eq_of_agreeOutside hag5p (by decide) (by decide) (Or.inl (by decide))).trans hrdA1
  have hra5p : im5p.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag5p _ (Or.inr (by decide))]
    exact hra3
  obtain ⟨tr5s, c5s, hcm5s, hex5s, hpc5s, hnt5s, hnp5s, h1_5s, h2_5s, h10_5s, h11_5s, h12_5s⟩ :=
    c0_call_setup3_x13_exec 0xa10 0xa16 0x204 0xa1a 5 6 4 3 4 dblOps5 cert_dbl5
      (mk_setup3_x13_addi3 0xa10 5 6 4 0xa0 0xc0 0x80 (by decide) (by decide) (by decide)
        (by decide))
      cert_dbl5J (by decide) (by decide) (by decide) c5p im5p hpc5p hnt5p hnp5p hld5p
      ((hfr5p .x2).trans hsp5w)
  obtain ⟨tr5m, c5, im5, hcm5m, hex5m, hpc5, hnt5, hnp5, hld5, hag5, hrdA, _, hsp5⟩ :=
    c0_fe_mul_2c_nodisp_mul3_master_lo3_exec c5s im5p (c0Slot 5) (c0Slot 6) (c0Slot 4) c0Sp
      0xa1a#32 d.dFull a1 hd.1 ha1L hd.2.1 ha1Lt hpc5s hnt5s hnp5s hld5p h2_5s h1_5s (by decide)
      h10_5s h11_5s h12_5s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdD3 (by decide) (by decide) (by decide) hrdA1_5p (by decide)
  let a := natToWords32 8 ((3 * montMul (words32Nat d.dFull) (words32Nat a1)) % p256)
  have ⟨haL, _⟩ := c0_natToWords_lt
    (Nat.mod_lt (3 * montMul (words32Nat d.dFull) (words32Nat a1)) (by decide))
  have hra5 : im5.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag5 _ (by decide)).trans hra5p
  obtain ⟨tr6, c6, im6, hcm6, hex6, hpc6, hnt6, hnp6, hld6, hsp6, hag6, hrdD2⟩ :=
    c0_call_1arg_pop19_exec 0xa1a 4 (by decide) (by decide) (.imm .addi .x10 .x2 0x80)
      cert_dbl6S (mk_setup1_addi 0xa1a 4 0x80 (by decide) (by decide))
      cert_dbl6J (by decide) (by decide) c5 im5 d.d2 hd.2.2.1 hpc5 hnt5 hnp5 hld5 hsp5
  have hrdA6 : readWords im6 (c0Slot 5) 8 = a :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans hrdA
  have hra6 : im6.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag6 _ (Or.inr (by decide))]
    exact hra5
  obtain ⟨tr7, c7, hcm7, hex7, hpc7, hnt7, hnp7, hsp7⟩ :=
    c0_call_1arg_push_exec 0xa1e 5 0 (by decide) (Or.inl ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0xa0) cert_dbl7S
      (mk_setup1_addi 0xa1e 5 0xa0 (by decide) (by decide))
      0x8d4 rfl cert_dbl7J (by decide) (by decide) c6 im6 a haL hrdA6 hpc6 hnt6 hnp6 hld6 hsp6
  have hexAll : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c7 ∧ im = im6 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) :=
    ct (ct ((((ct (ct ((ct (ct ((ct hblk0 hex1s).trans hex1m) hex2) hex3s).trans hex3a) hex4)
      hex5w).trans hex5p).trans hex5s).trans hex5m) hex6) hex7
  refine ⟨_, c7, im6, ?_, hexAll, hpc7, hnt7, hnp7, hld6, hsp7, hra6, hrdD2, hrdA6, ?_⟩
  · simp only [commProj_append, hcm1s, hcm1m, hcm2, hcm3s, hcm3a, hcm4, hcm5w, hcm5p, hcm5s,
      hcm5m, hcm6, hcm7, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_assoc, c0MulMasterComm, c0NodispComm, zsq, a1, a]
  · intro w hw
    have hw1008 : 1008 ≤ w.toNat := by lia
    have hwNot1022 : w.toNat ≠ 1022 := by lia
    have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
    have h6N : (c0Slot 6).toNat / 4 = 992 := by decide
    rw [hag6 w (Or.inr (by lia)), c0Word_agree_mul (by decide) hag5 w hw1008,
      hag5p w (Or.inr (by lia)), hag3 w (Or.inr (by lia)),
      c0Word_agree_mul (by decide) hag1 w hw1008, hagA w (by lia)]

theorem c0_do_dbl4c_exec (c0 : CSt) (im0 : Imem) (ra : W32) (x1 y1 z1 : L32)
    (d : C0DblData) (hd : d.valid)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hpc : c0.pc = 0x9e8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) :
    let res := c0DblBodySpec x1 y1 z1 d
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = res.2.1 ∧
      readWords im1 (c0Slot 1) 8 = res.2.2.1 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2 ∧
      c0P1Preserves im0 im1 := by
  obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hspA, hraA, hrdD2, hrdA, hpresA⟩ :=
    c0_do_dbl4c_stageA_exec c0 im0 ra x1 z1 d hd hxL hxLt hzL hzLt hrdX hrdZ
      hpc hnt hnp hld hsp hra
  let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let a1 := natToWords32 8 (fpAdd (words32Nat x1) (words32Nat zsq))
  let a := natToWords32 8 ((3 * montMul (words32Nat d.dFull) (words32Nat a1)) % p256)
  have ⟨haL, haLt⟩ := c0_natToWords_lt (Nat.mod_lt _ (by decide) :
    (3 * montMul (words32Nat d.dFull) (words32Nat a1)) % p256 < p256)
  obtain ⟨tr8w, c8w, hcm8w, hex8w, hpc8w, hnt8w, hnp8w, hsp8w⟩ :=
    c0_call_wait_c1_exec 0xa22 (by decide) cert_dbl8W (by decide) (by decide)
      cA imA hpcA hntA hnpA hldA hspA
  obtain ⟨tr8s, c8s, hcm8s, hex8s, hpc8s, hnt8s, hnp8s, h1_8s, h2_8s, h10_8s, h11_8s, h12_8s⟩ :=
    c0_call_setup3_x13_exec 0xa24 0xa2a 0x200 0xa2e 3 5 5 3 4 dblOps8 cert_dbl8
      (mk_setup3_x13_dup2 0xa24 3 5 0x60 0xa0 (by decide) (by decide) (by decide))
      cert_dbl8J (by decide) (by decide) (by decide) c8w imA hpc8w hnt8w hnp8w hldA hsp8w
  have hrdA3 : readWords imA (c0Slot 5) 3 = a.take 3 := by
    have h := readWords_append imA (c0Slot 5) 3 5 (by decide)
    rw [hrdA] at h
    have ht := congrArg (List.take 3) h
    rw [List.take_append_of_le_length (by rw [readWords_length]; lia)] at ht
    rw [List.take_of_length_le (l := readWords imA (c0Slot 5) 3)
      (by rw [readWords_length]; lia)] at ht
    exact ht.symm
  obtain ⟨tr8m, c8, im8, hcm8m, hex8m, hpc8, hnt8, hnp8, hld8, hag8, hrdA2sq, _, hsp8⟩ :=
    c0_fe_mul_2c_nodisp_master_lo3_exec c8s imA (c0Slot 3) (c0Slot 5) (c0Slot 5) c0Sp 0xa2e#32
      a a haL haL haLt haLt hpc8s hnt8s hnp8s hldA h2_8s h1_8s (by decide) h10_8s h11_8s h12_8s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdA3 (by decide) (by decide) (by decide) hrdA (by decide)
  let a2sq := natToWords32 8 (montMul (words32Nat a) (words32Nat a))
  have ⟨ha2L, ha2Lt⟩ := c0_natToWords_lt (montMul_lt (words32Nat a) (words32Nat a))
  have hrdD2_8 : readWords im8 (c0Slot 4) 8 = d.d2 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag8).trans hrdD2
  have hrdA_8 : readWords im8 (c0Slot 5) 8 = a :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag8).trans hrdA
  have hra8 : im8.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag8 _ (by decide)).trans hraA
  obtain ⟨tr9, c9, hcm9, hex9, hpc9, hnt9, hnp9, hsp9⟩ :=
    c0_call_1arg_push_exec 0xa2e 3 0 (by decide) (Or.inl ⟨rfl, by decide⟩)
      (.imm .addi .x10 .x2 0x60) cert_dbl9S
      (mk_setup1_addi 0xa2e 3 0x60 (by decide) (by decide))
      0x8d4 rfl cert_dbl9J (by decide) (by decide) c8 im8 a2sq ha2L hrdA2sq hpc8 hnt8 hnp8 hld8 hsp8
  obtain ⟨tr10s, c10s, hcm10s, hex10s, hpc10s, hnt10s, hnp10s, h1_10s, h2_10s, h10_10s, h11_10s,
    h12_10s⟩ :=
    c0_call_setup3_exec 0xa32 0xa3a 0x8 0xa3e 0 3 4 4 4 dblOps10 cert_dbl10
      (mk_setup3_ev dblOps10 0xa32 0xa3a 0 3 4 (by decide)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
        (fun _ _ hsp' => ev_nop <|
          ev_add (v := c0Slot 0) (gr_x0 _) (by sreg) (by rw [BitVec.zero_add]; rfl) <|
          ev_addi (v := c0Slot 3) (by sreg) (by decide) <|
          ev_addi (v := c0Slot 4) (by sreg) (by decide) <|
          ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩))
      cert_dbl10J (by decide) (by decide) (by decide) c9 im8 hpc9 hnt9 hnp9 hld8 hsp9
  obtain ⟨tr10f, c10, im10, hcm10f, hex10f, hpc10, hnt10, hnp10, hld10, hag10, hrdX3, _, hsp10⟩ :=
    fe_sub_exec 0 (Or.inl rfl) c10s im8 (c0Slot 0) (c0Slot 3) (c0Slot 4) 0xa3e#32 a2sq d.d2
      ha2L hd.2.2.1 ha2Lt hd.2.2.2.1 hpc10s hnt10s hnp10s hld8 h10_10s h11_10s h12_10s h1_10s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdA2sq
      (by decide) (by decide) hrdD2_8
  let x3 := natToWords32 8 (fpSub (words32Nat a2sq) (words32Nat d.d2))
  have ⟨hx3L, _⟩ := c0_natToWords_lt (fpSub_lt (words32Nat a2sq) (words32Nat d.d2))
  have hsp10' : getSReg c10 .x2 = c0Sp := hsp10.trans h2_10s
  have hrdA_10 : readWords im10 (c0Slot 5) 8 = a :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag10).trans hrdA_8
  have hra10 : im10.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag10 _ (Or.inr (by decide))]
    exact hra8
  obtain ⟨tr11, c11, hcm11, hex11, hpc11, hnt11, hnp11, hsp11⟩ :=
    c0_call_1arg_push_exec 0xa3e 0 2 (by decide) (Or.inr ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_dbl11S (mk_setup1_add0 0xa3e (by decide))
      0x8f8 rfl cert_dbl11J (by decide) (by decide) c10 im10 x3 hx3L hrdX3 hpc10 hnt10 hnp10 hld10
        hsp10'
  obtain ⟨tr12w, c12w, hcm12w, hex12w, hpc12w, hnt12w, hnp12w, hsp12w⟩ :=
    c0_call_wait_c1_exec 0xa42 (by decide) cert_dbl12W (by decide) (by decide)
      c11 im10 hpc11 hnt11 hnp11 hld10 hsp11
  obtain ⟨tr12p, c12p, im12p, hcm12p, hex12p, hpc12p, hnt12p, hnp12p, hld12p, hag12p, hrdDx3,
    hfr12p⟩ :=
    c0_pop3_slot6_x13_exec 0xa44 (by decide) cert_dbl12P c12w im10 d.dxFull hd.2.2.2.2.1
      hpc12w hnt12w hnp12w hld10 hsp12w
  have hrdX3_12p : readWords im12p (c0Slot 0) 8 = x3 :=
    (readWords_eq_of_agreeOutside hag12p (by decide) (by decide) (Or.inl (by decide))).trans hrdX3
  have hrdA_12p : readWords im12p (c0Slot 5) 8 = a :=
    (readWords_eq_of_agreeOutside hag12p (by decide) (by decide) (Or.inl (by decide))).trans hrdA_10
  have hra12p : im12p.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag12p _ (Or.inr (by decide))]
    exact hra10
  obtain ⟨tr12s, c12s, hcm12s, hex12s, hpc12s, hnt12s, hnp12s, h1_12s, h2_12s, h10_12s, h11_12s,
    h12_12s⟩ :=
    c0_call_setup3_x13_exec 0xa4a 0xa50 0x208 0xa54 1 6 5 3 4 dblOps12 cert_dbl12
      (mk_setup3_x13_addi3 0xa4a 1 6 5 0x20 0xc0 0xa0 (by decide) (by decide) (by decide)
        (by decide))
      cert_dbl12J (by decide) (by decide) (by decide) c12p im12p hpc12p hnt12p hnp12p hld12p
      ((hfr12p .x2).trans hsp12w)
  obtain ⟨tr12m, c12, im12, hcm12m, hex12m, hpc12, hnt12, hnp12, hld12, hag12, hrdY3, _, hsp12⟩ :=
    c0_fe_mul_2c_nodisp_subfifo_master_lo3_exec c12s im12p (c0Slot 1) (c0Slot 6) (c0Slot 5) c0Sp
      0xa54#32 d.dxFull a d.y0h hd.2.2.2.2.1 haL hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.1 haLt
      hd.2.2.2.2.2.2.2.1 hpc12s hnt12s hnp12s hld12p h2_12s h1_12s (by decide) h10_12s h11_12s
        h12_12s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdDx3 (by decide) (by decide) (by decide) hrdA_12p (by decide)
  let y3 := natToWords32 8 (fpSub (montMul (words32Nat d.dxFull) (words32Nat a)) (words32Nat d.y0h))
  have ⟨hy3L, _⟩ := c0_natToWords_lt
    (fpSub_lt (montMul (words32Nat d.dxFull) (words32Nat a)) (words32Nat d.y0h))
  have hrdX3_12 : readWords im12 (c0Slot 0) 8 = x3 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag12).trans hrdX3_12p
  have hra12 : im12.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag12 _ (by decide)).trans hra12p
  obtain ⟨trT, cT, imT, hcmT, hexT, hpcT, hntT, hnpT, hldT, hspT, hrdXT, hrdYT, hrdZT, hpresT⟩ :=
    c0_dbl_tail_exec c12 im12 ra x3 y3 d.z3 hx3L hy3L hd.2.2.2.2.2.2.2.2.1 hrdX3_12 hrdY3
      hraEv hra12 hpc12 hnt12 hnp12 hld12 hsp12
  have hexAll : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cT .x13 v) ∧ im = imT) :=
    ct ((((ct (ct ((ct (ct (((ct hexA hex8w).trans hex8s).trans hex8m) hex9) hex10s).trans hex10f)
      hex11) hex12w).trans hex12p).trans hex12s).trans hex12m) hexT
  refine ⟨_, cT, imT, ?_, hexAll, hpcT, hntT, hnpT, hldT, hspT, hrdXT, hrdYT, hrdZT, ?_⟩
  · simp only [commProj_append, hcmA, hcm8w, hcm8s, hcm8m, hcm9, hcm10s, hcm10f, hcm11, hcm12w,
      hcm12p, hcm12s, hcm12m, hcmT, List.nil_append, List.append_assoc, c0DblBodySpec,
      c0MulMasterComm, c0NodispComm, c0NodispSubfifoComm, c0WaitComm, ↓reduceIte,
      show (2 = 0) = False from by decide, zsq, a1, a, a2sq, x3, y3]
  · intro w hw
    have hw1008 : 1008 ≤ w.toNat := by lia
    have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
    have h6N : (c0Slot 6).toNat / 4 = 992 := by decide
    rw [hpresT w hw, c0Word_agree_mul (by decide) hag12 w hw1008,
      hag12p w (Or.inr (by lia)), hag10 w (Or.inr (by lia)),
      c0Word_agree_mul (by decide) hag8 w hw1008, hpresA w hw]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
