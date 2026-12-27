module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs

/-!
# 4-Core X25519 (`x25519_4bio`): SafeGCD Vector Update Subroutines (Cores 1 & 2)

Proves exact `CoreIoExec` specifications for:
- Core 1 `sg_update_fg` (`0x0bac -> ret`, for `1 ≤ nU ≤ 8`) → `sgUpdateFg`
- Core 2 `sg_update_de` (`0x0c9c -> ret`) → `sgUpdateDeBv`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

/-! ## 1. Shared Helpers -/

private theorem bv32_add4_toNat_sg3 (p : BitVec 32) (h : p.toNat + 4 ≤ 0x1000) :
    (p + 4#32).toNat = p.toNat + 4 := by
  rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega

private theorem bv32_idx0_toNat_sg3 (p : BitVec 32) (h : p.toNat + 4 ≤ 0x1000) :
    (p.extractLsb' 2 10).toNat = p.toNat / 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_ofNat_sub1_sg3 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have h1 : (0xffffffff#32 : BitVec 32) = -1#32 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem bv32_ofNat_bne0_sg3 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat] at this
  have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private theorem bv32_ofNat_beq0_false_sg3 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k == 0#32) = false := by
  cases h : (BitVec.ofNat 32 k == 0#32)
  · rfl
  · exfalso; have heq : BitVec.ofNat 32 k = 0#32 := beq_iff_eq.mp h
    have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat] at this
    have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private theorem bv32_ofNat_slt0_false_sg3 (k : Nat) (hlt : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have : (0#32 : BitVec 32).toInt = 0 := rfl
  have hk : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; simp only [show 2 * k < 2 ^ 32 by omega, ↓reduceIte]; omega

private theorem imemAgreeOutside_mono_sg3 {im0 im1 : Imem} {lo hi lo' hi' : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    imemAgreeOutside im0 im1 lo' hi' :=
  fun idx hidx => h idx (by omega)

private theorem readWords_writeWord_ne_sg3 (im : Imem) (idx : BitVec 10) (v : BitVec 32)
    (p : BitVec 32) (n : Nat) (hhi : p.toNat + 4 * n ≤ 0x1000) (hal : p.toNat % 4 = 0)
    (hout : idx.toNat < p.toNat / 4 ∨ p.toNat / 4 + n ≤ idx.toNat) :
    readWords (im.writeWord idx v) p n = readWords im p n := by
  induction n generalizing p with
  | zero => rfl
  | succ m ih =>
    have h4 := bv32_add4_toNat_sg3 p (by omega)
    have h0 := bv32_idx0_toNat_sg3 p (by omega)
    simp only [readWords, List.cons.injEq]
    refine ⟨?_, ih (p + 4#32) (by omega) (by omega) (by omega)⟩
    rw [readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro heq; have := congrArg BitVec.toNat heq; omega

private theorem readWords_writeWord_single_sg3 (im0 : Imem) (p : BitVec 32) (v : BitVec 32) :
    readWords (im0.writeWord (p.extractLsb' 2 10) v) p 1 = [v] := by
  simp only [readWords, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

/-! ## 2. Core 1 `sg_update_fg` (`0x0bac -> ret`) -/

private noncomputable def c1FgHeadAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bac, .lw .x13 .x11 0, 2), (0x0bae, .lw .x14 .x12 0, 2),
   (0x0bb0, .bin .mul .x7 .x8 .x13, 4), (0x0bb4, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x0bb8, .bin .mul .x13 .x9 .x14, 4), (0x0bbc, .bin .mulhsu .x4 .x9 .x14, 4),
   (0x0bc0, .bin .add .x7 .x7 .x13, 2)]

private noncomputable def c1FgHeadBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bc2, .imm .addi .x11 .x11 4, 2), (0x0bc4, .bin .sltu .x13 .x7 .x13, 4),
   (0x0bc8, .imm .addi .x12 .x12 4, 2), (0x0bca, .imm .addi .x6 .x6 (-1), 2),
   (0x0bcc, .bin .add .x5 .x3 .x4, 4), (0x0bd0, .bin .add .x5 .x5 .x13, 4)]

private noncomputable def c1FgPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bd4, .lw .x13 .x11 0, 2), (0x0bd6, .lw .x14 .x12 0, 2),
   (0x0bd8, .bin .mul .x15 .x8 .x13, 4)]

private noncomputable def c1FgMulUOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0be0, .bin .mulhsu .x3 .x8 .x13, 4), (0x0be4, .bin .mul .x13 .x9 .x14, 4),
   (0x0be8, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def c1FgMulSOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c34, .bin .mulh .x3 .x8 .x13, 4), (0x0c38, .bin .mul .x13 .x9 .x14, 4),
   (0x0c3c, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def c1FgPostA1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0bec, .bin .add .x15 .x15 .x13, 2), (0x0bee, .imm .addi .x11 .x11 4, 2),
   (0x0bf0, .bin .sltu .x13 .x15 .x13, 4), (0x0bf4, .bin .add .x15 .x15 .x5, 2),
   (0x0bf6, .imm .addi .x12 .x12 4, 2), (0x0bf8, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def c1FgPostA2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0bfc, .imm .srai .x5 .x5 31, 4), (0x0c00, .bin .add .x3 .x3 .x4, 2),
   (0x0c02, .bin .add .x5 .x5 .x3, 2), (0x0c04, .bin .add .x5 .x5 .x13, 2),
   (0x0c06, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def c1FgPostBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c08, .imm .srli .x7 .x7 30, 4), (0x0c0c, .imm .slli .x13 .x15 2, 4),
   (0x0c10, .bin .or .x7 .x7 .x13, 4), (0x0c14, .sw .x7 .x10 0, 4),
   (0x0c18, .bin .add .x7 .x0 .x15, 2), (0x0c1a, .imm .addi .x10 .x10 4, 2),
   (0x0c1c, .imm .addi .x6 .x6 (-1), 4)]

private noncomputable def c1FgTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c24, .imm .srli .x15 .x7 30, 4), (0x0c28, .imm .slli .x5 .x5 2, 4),
   (0x0c2c, .bin .or .x15 .x15 .x5, 4), (0x0c30, .sw .x15 .x10 0, 2)]

private theorem c1Fg_dec :
    decodeSLBlock4 1 0x0bac 7 = some c1FgHeadAOps ∧
    decodeSLBlock4 1 0x0bc2 6 = some c1FgHeadBOps ∧
    decodeSLBlock4 1 0x0bd4 3 = some c1FgPreOps ∧
    checkBranch4At 1 0x0bdc 0 .x6 .x0 88 4 = true ∧
    decodeSLBlock4 1 0x0be0 3 = some c1FgMulUOps ∧
    decodeSLBlock4 1 0x0c34 3 = some c1FgMulSOps ∧
    checkJal4At 1 0x0c40 .x0 (-84) 2 = true ∧
    decodeSLBlock4 1 0x0bec 6 = some c1FgPostA1Ops ∧
    decodeSLBlock4 1 0x0bfc 5 = some c1FgPostA2Ops ∧
    decodeSLBlock4 1 0x0c08 7 = some c1FgPostBOps ∧
    checkBranch4At 1 0x0c20 3 .x6 .x0 (-76) 4 = true ∧
    decodeSLBlock4 1 0x0c24 4 = some c1FgTailOps ∧
    checkJalr4At 1 0x0c32 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1FgPost_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bec#32) (hD : isCoreStackAddr 1 c0.regs.X10) :
    let a5b := c0.regs.X15 + c0.regs.X13
    let c1b : BitVec 32 := if a5b.ult c0.regs.X13 then 1#32 else 0#32
    let a5c := a5b + c0.regs.X5
    let c2b : BitVec 32 := if a5c.ult c0.regs.X5 then 1#32 else 0#32
    let acc' := c0.regs.X5.sshiftRight 31 + (c0.regs.X3 + c0.regs.X4) + c1b + c2b
    let w := (c0.regs.X7.ushiftRight 30) ||| (a5c <<< 2)
    let cnt' := c0.regs.X6 + 0xffffffff#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (purePcs ([0x0bec, 0x0bee, 0x0bf0, 0x0bf4, 0x0bf6, 0x0bf8, 0x0bfc, 0x0c00,
        0x0c02, 0x0c04, 0x0c06, 0x0c08, 0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X10.extractLsb' 2 10) w ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if !(cnt'.slt 0#32) then 0x0bd4#32 else 0x0c24#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 + 4#32 ∧
      c1.regs.X11 = c0.regs.X11 + 4#32 ∧ c1.regs.X12 = c0.regs.X12 + 4#32 ∧
      c1.regs.X6 = cnt' ∧ c1.regs.X7 = a5c ∧ c1.regs.X5 = acc' ∧
      c1.gpioMask = c0.gpioMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD ⊢; subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0bec#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA1 := coreIoExec_of_slBlock4 1 6 0x0bec c1FgPostA1Ops c0' im0 []
    c1Fg_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1FgPostA1Ops, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1FgPostA1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hA1
  rcases hA1 with ⟨hexA1, hldA1, _, _, _⟩
  simp only [h4'] at hexA1
  let a5b := x15 + x13
  let c1b : BitVec 32 := if a5b.ult x13 then 1#32 else 0#32
  let a5c := a5b + x5
  let c2b : BitVec 32 := if a5c.ult x5 then 1#32 else 0#32
  let cA1 : BioCoreState :=
    ⟨0x0bfc#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11 + 4#32, x12 + 4#32, c1b, c2b, a5c⟩,
     gm, em, false, none⟩
  have hA2 := coreIoExec_of_slBlock4 1 5 0x0bfc c1FgPostA2Ops cA1 im0 []
    c1Fg_dec.2.2.2.2.2.2.2.2.1 hldA1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1FgPostA2Ops, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1FgPostA2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA1] at hA2
  rcases hA2 with ⟨hexA2, hldA2, _, _, _⟩
  let acc' := x5.sshiftRight 31 + (x3 + x4) + c1b + c2b
  let cA2 : BioCoreState :=
    ⟨0x0c08#32, ⟨x1, x2, x3 + x4, x4, acc', x6, x7, x8, x9, x10, x11 + 4#32, x12 + 4#32,
      c1b, c2b, a5c⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 7 0x0c08 c1FgPostBOps cA2 im0 []
    c1Fg_dec.2.2.2.2.2.2.2.2.2.1 hldA2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1FgPostBOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cA2]
      simp only [h0', BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, hD, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1FgPostBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA2] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h0', h4', hm1, BitVec.add_zero, BitVec.zero_add] at hexB hldB
  let w := (x7.ushiftRight 30) ||| (a5c <<< 2)
  let im1 := im0.writeWord (x10.extractLsb' 2 10) w
  let cB : BioCoreState :=
    ⟨0x0c20#32, ⟨x1, x2, x3 + x4, x4, acc', x6 + 0xffffffff#32, a5c, x8, x9, x10 + 4#32,
      x11 + 4#32, x12 + 4#32, a5c <<< 2, c2b, a5c⟩, gm, em, false, none⟩
  have hexBr := coreIoExec_branch4_tgt 1 0x0c20 3 .x6 .x0 (-76) 4 0x0bd4#32 0x0c24#32 cB im1
    c1Fg_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl hldB rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cB] at hexBr
  have hc := ((hexA1.trans hexA2).trans hexB).trans hexBr
  simp only [List.cons_append, List.nil_append] at hc
  refine ⟨{ cB with pc := (if !((x6 + 0xffffffff#32).slt 0#32) then 0x0bd4#32 else 0x0c24#32) },
    im1, hc, rfl, hldB, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only

private theorem c1FgStep_exec (isLast : Bool) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bd4#32)
    (hbr : (c0.regs.X6 == 0#32) = isLast)
    (hF : isLocalWordAddr c0.regs.X11) (hG : isLocalWordAddr c0.regs.X12)
    (hD : isCoreStackAddr 1 c0.regs.X10) :
    let fi := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let gi := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let st := if isLast then sgMacS c0.regs.X8 c0.regs.X9 fi gi c0.regs.X5
      else sgMacU c0.regs.X8 c0.regs.X9 fi gi c0.regs.X5
    let w := (c0.regs.X7.ushiftRight 30) ||| (st.1 <<< 2)
    let cnt' := c0.regs.X6 + 0xffffffff#32
    let pre := purePcs [0x0bd4#32, 0x0bd6#32, 0x0bd8#32, 0x0bdc#32]
    let mid := if isLast then purePcs [0x0c34#32, 0x0c38#32, 0x0c3c#32, 0x0c40#32]
      else purePcs [0x0be0#32, 0x0be4#32, 0x0be8#32]
    let post := purePcs ([0x0bec, 0x0bee, 0x0bf0, 0x0bf4, 0x0bf6, 0x0bf8, 0x0bfc, 0x0c00,
      0x0c02, 0x0c04, 0x0c06, 0x0c08, 0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20].map
      (BitVec.ofNat 32))
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (pre ++ mid ++ post)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X10.extractLsb' 2 10) w ∧
      coreImemLoaded 1 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if !(cnt'.slt 0#32) then 0x0bd4#32 else 0x0c24#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 + 4#32 ∧
      c1.regs.X11 = c0.regs.X11 + 4#32 ∧ c1.regs.X12 = c0.regs.X12 + 4#32 ∧
      c1.regs.X6 = cnt' ∧ c1.regs.X7 = st.1 ∧ c1.regs.X5 = st.2 ∧
      c1.gpioMask = c0.gpioMask := by
  have hpre : ∃ cA : BioCoreState,
      CoreIoExec 1 (purePcs [0x0bd4#32, 0x0bd6#32, 0x0bd8#32, 0x0bdc#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = im0) ∧
      cA.trapped = false ∧ cA.pendingWb = none ∧
      cA.pc = (if isLast then 0x0c34#32 else 0x0be0#32) ∧
      cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧ cA.regs.X5 = c0.regs.X5 ∧
      cA.regs.X6 = c0.regs.X6 ∧ cA.regs.X7 = c0.regs.X7 ∧ cA.regs.X8 = c0.regs.X8 ∧
      cA.regs.X9 = c0.regs.X9 ∧ cA.regs.X10 = c0.regs.X10 ∧ cA.regs.X11 = c0.regs.X11 ∧
      cA.regs.X12 = c0.regs.X12 ∧
      cA.regs.X13 = im0.readWord (c0.regs.X11.extractLsb' 2 10) ∧
      cA.regs.X14 = im0.readWord (c0.regs.X12.extractLsb' 2 10) ∧
      cA.regs.X15 = c0.regs.X8 * im0.readWord (c0.regs.X11.extractLsb' 2 10) ∧
      cA.gpioMask = c0.gpioMask := by
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hbr hF hG ⊢; subst tr; subst pw; subst pc'
    have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    let c0' : BioCoreState :=
      ⟨0x0bd4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have h1 := coreIoExec_of_slBlock4 1 3 0x0bd4 c1FgPreOps c0' im0 [] c1Fg_dec.2.2.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1FgPreOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        simp only [h0', BitVec.add_zero]; exact ⟨hF, hG, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1FgPreOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h1
    rcases h1 with ⟨hex1, hld1, _, _, _⟩
    simp only [h0', BitVec.add_zero] at hex1
    let fi := im0.readWord (x11.extractLsb' 2 10)
    let gi := im0.readWord (x12.extractLsb' 2 10)
    let cMid : BioCoreState :=
      ⟨0x0bdc#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, fi, gi, x8 * fi⟩,
       gm, em, false, none⟩
    have hexBr := coreIoExec_branch4_tgt 1 0x0bdc 0 .x6 .x0 88 4 0x0c34#32 0x0be0#32 cMid im0
      c1Fg_dec.2.2.2.1 (by decide) rfl hld1 rfl rfl rfl
    dsimp only [getSReg, BioRegs.get, cMid] at hexBr
    rw [hbr] at hexBr
    have hc := hex1.trans hexBr
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  rcases hpre with ⟨cA, hexA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x5, hcA_x6, hcA_x7, hcA_x8,
    hcA_x9, hcA_x10, hcA_x11, hcA_x12, hcA_x13, hcA_x14, hcA_x15, hcA_gm⟩
  cases isLast
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcA_pc ⊢
    have hmul : ∃ cB : BioCoreState,
        CoreIoExec 1 (purePcs [0x0be0#32, 0x0be4#32, 0x0be8#32])
          (fun c im => c = cA ∧ im = im0) (fun c im => c = cB ∧ im = im0) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧ cB.pc = 0x0bec#32 ∧
        cB.regs.X1 = cA.regs.X1 ∧ cB.regs.X2 = cA.regs.X2 ∧ cB.regs.X5 = cA.regs.X5 ∧
        cB.regs.X6 = cA.regs.X6 ∧ cB.regs.X7 = cA.regs.X7 ∧ cB.regs.X8 = cA.regs.X8 ∧
        cB.regs.X9 = cA.regs.X9 ∧ cB.regs.X10 = cA.regs.X10 ∧ cB.regs.X11 = cA.regs.X11 ∧
        cB.regs.X12 = cA.regs.X12 ∧ cB.regs.X15 = cA.regs.X15 ∧
        cB.regs.X3 = bv32Mulhsu cA.regs.X8 cA.regs.X13 ∧
        cB.regs.X13 = cA.regs.X9 * cA.regs.X14 ∧
        cB.regs.X4 = bv32Mulhsu cA.regs.X9 cA.regs.X14 ∧
        cB.gpioMask = cA.gpioMask := by
      rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hntA hnpA hcA_pc ⊢; subst tr; subst pw; subst pc'
      let cA' : BioCoreState :=
        ⟨0x0be0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hx := coreIoExec_of_slBlock4 1 3 0x0be0 c1FgMulUOps cA' im0 [] c1Fg_dec.2.2.2.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1FgMulUOps, Mini4Pre, execMini4]
          exact ⟨trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1FgMulUOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA'] at hx
      rcases hx with ⟨hex, _, _, _, _⟩
      exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    rcases hmul with ⟨cB, hexB, hntB, hnpB, hcB_pc, hcB_x1, hcB_x2, hcB_x5, hcB_x6, hcB_x7, hcB_x8,
      hcB_x9, hcB_x10, hcB_x11, hcB_x12, hcB_x15, hcB_x3, hcB_x13, hcB_x4, hcB_gm⟩
    rcases c1FgPost_exec cB im0 hload hntB hnpB hcB_pc (by rw [hcB_x10, hcA_x10]; exact hD) with
      ⟨cC, im1, hexC, him1, hld1, hntC, hnpC, hcC_pc, hcC_x1, hcC_x2, hcC_x8, hcC_x9, hcC_x10,
       hcC_x11, hcC_x12, hcC_x6, hcC_x7, hcC_x5, hcC_gm⟩
    dsimp only [sgMacU]
    exact ⟨cC, im1, (hexA.trans hexB).trans hexC,
      by rw [him1, hcB_x10, hcA_x10, hcB_x7, hcA_x7, hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14,
        hcB_x5, hcA_x5],
      hld1, hntC, hnpC, by rw [hcC_pc, hcB_x6, hcA_x6], by rw [hcC_x1, hcB_x1, hcA_x1],
      by rw [hcC_x2, hcB_x2, hcA_x2], by rw [hcC_x8, hcB_x8, hcA_x8],
      by rw [hcC_x9, hcB_x9, hcA_x9], by rw [hcC_x10, hcB_x10, hcA_x10],
      by rw [hcC_x11, hcB_x11, hcA_x11], by rw [hcC_x12, hcB_x12, hcA_x12],
      by rw [hcC_x6, hcB_x6, hcA_x6],
      by rw [hcC_x7, hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14, hcB_x5, hcA_x5],
      by rw [hcC_x5, hcB_x5, hcA_x5, hcB_x3, hcA_x8, hcA_x13, hcB_x4, hcA_x9, hcA_x14,
        hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14],
      by rw [hcC_gm, hcB_gm, hcA_gm]⟩
  · simp only [↓reduceIte] at hcA_pc ⊢
    have hmul : ∃ cB : BioCoreState,
        CoreIoExec 1 (purePcs [0x0c34#32, 0x0c38#32, 0x0c3c#32, 0x0c40#32])
          (fun c im => c = cA ∧ im = im0) (fun c im => c = cB ∧ im = im0) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧ cB.pc = 0x0bec#32 ∧
        cB.regs.X1 = cA.regs.X1 ∧ cB.regs.X2 = cA.regs.X2 ∧ cB.regs.X5 = cA.regs.X5 ∧
        cB.regs.X6 = cA.regs.X6 ∧ cB.regs.X7 = cA.regs.X7 ∧ cB.regs.X8 = cA.regs.X8 ∧
        cB.regs.X9 = cA.regs.X9 ∧ cB.regs.X10 = cA.regs.X10 ∧ cB.regs.X11 = cA.regs.X11 ∧
        cB.regs.X12 = cA.regs.X12 ∧ cB.regs.X15 = cA.regs.X15 ∧
        cB.regs.X3 = bv32Mulh cA.regs.X8 cA.regs.X13 ∧
        cB.regs.X13 = cA.regs.X9 * cA.regs.X14 ∧
        cB.regs.X4 = bv32Mulh cA.regs.X9 cA.regs.X14 ∧
        cB.gpioMask = cA.gpioMask := by
      rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hntA hnpA hcA_pc ⊢; subst tr; subst pw; subst pc'
      let cA' : BioCoreState :=
        ⟨0x0c34#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hx := coreIoExec_of_slBlock4 1 3 0x0c34 c1FgMulSOps cA' im0 [] c1Fg_dec.2.2.2.2.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1FgMulSOps, Mini4Pre, execMini4]
          exact ⟨trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1FgMulSOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA'] at hx
      rcases hx with ⟨hex, hldM, _, _, _⟩
      let cM : BioCoreState :=
        ⟨0x0c40#32, ⟨x1, x2, bv32Mulh x8 x13, bv32Mulh x9 x14, x5, x6, x7, x8, x9, x10, x11, x12,
          x9 * x14, x14, x15⟩, gm, em, false, none⟩
      have hexJ := coreIoExec_jal4_tgt 1 0x0c40 .x0 (-84) 2 (0x0c40#32 + 2#32) 0x0bec#32 cM im0
        c1Fg_dec.2.2.2.2.2.2.1 rfl (by decide) hldM rfl rfl rfl
      have hc := hex.trans hexJ
      simp only [List.cons_append, List.nil_append] at hc
      exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    rcases hmul with ⟨cB, hexB, hntB, hnpB, hcB_pc, hcB_x1, hcB_x2, hcB_x5, hcB_x6, hcB_x7, hcB_x8,
      hcB_x9, hcB_x10, hcB_x11, hcB_x12, hcB_x15, hcB_x3, hcB_x13, hcB_x4, hcB_gm⟩
    rcases c1FgPost_exec cB im0 hload hntB hnpB hcB_pc (by rw [hcB_x10, hcA_x10]; exact hD) with
      ⟨cC, im1, hexC, him1, hld1, hntC, hnpC, hcC_pc, hcC_x1, hcC_x2, hcC_x8, hcC_x9, hcC_x10,
       hcC_x11, hcC_x12, hcC_x6, hcC_x7, hcC_x5, hcC_gm⟩
    dsimp only [sgMacS]
    exact ⟨cC, im1, (hexA.trans hexB).trans hexC,
      by rw [him1, hcB_x10, hcA_x10, hcB_x7, hcA_x7, hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14,
        hcB_x5, hcA_x5],
      hld1, hntC, hnpC, by rw [hcC_pc, hcB_x6, hcA_x6], by rw [hcC_x1, hcB_x1, hcA_x1],
      by rw [hcC_x2, hcB_x2, hcA_x2], by rw [hcC_x8, hcB_x8, hcA_x8],
      by rw [hcC_x9, hcB_x9, hcA_x9], by rw [hcC_x10, hcB_x10, hcA_x10],
      by rw [hcC_x11, hcB_x11, hcA_x11], by rw [hcC_x12, hcB_x12, hcA_x12],
      by rw [hcC_x6, hcB_x6, hcA_x6],
      by rw [hcC_x7, hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14, hcB_x5, hcA_x5],
      by rw [hcC_x5, hcB_x5, hcA_x5, hcB_x3, hcA_x8, hcA_x13, hcB_x4, hcA_x9, hcA_x14,
        hcB_x15, hcA_x15, hcB_x13, hcA_x9, hcA_x14],
      by rw [hcC_gm, hcB_gm, hcA_gm]⟩

private theorem c1FgLoop_exec (m : Nat) (hm : m ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bd4#32) (hx6 : c0.regs.X6 = BitVec.ofNat 32 m)
    (hdLo : coreStackBase 1 ≤ c0.regs.X10.toNat)
    (hdHi : c0.regs.X10.toNat + 4 * (m + 2) ≤ 0x1000) (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hfHi : c0.regs.X11.toNat + 4 * (m + 1) ≤ 0x1000) (hfAl : c0.regs.X11.toNat % 4 = 0)
    (hgHi : c0.regs.X12.toNat + 4 * (m + 1) ≤ 0x1000) (hgAl : c0.regs.X12.toNat % 4 = 0)
    (hfDisj : c0.regs.X10.toNat / 4 + (m + 2) ≤ c0.regs.X11.toNat / 4 ∨
      c0.regs.X11.toNat / 4 + (m + 1) ≤ c0.regs.X10.toNat / 4)
    (hgDisj : c0.regs.X10.toNat / 4 < c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + (m + 1) ≤ c0.regs.X10.toNat / 4) :
    let pre := purePcs [0x0bd4#32, 0x0bd6#32, 0x0bd8#32, 0x0bdc#32]
    let post := purePcs ([0x0bec, 0x0bee, 0x0bf0, 0x0bf4, 0x0bf6, 0x0bf8, 0x0bfc, 0x0c00,
      0x0c02, 0x0c04, 0x0c06, 0x0c08, 0x0c0c, 0x0c10, 0x0c14, 0x0c18, 0x0c1a, 0x0c1c, 0x0c20].map
      (BitVec.ofNat 32))
    let iterU := pre ++ purePcs [0x0be0#32, 0x0be4#32, 0x0be8#32] ++ post
    let iterS := pre ++ purePcs [0x0c34#32, 0x0c38#32, 0x0c3c#32, 0x0c40#32] ++ post
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 ((List.replicate m iterU).flatten ++ iterS ++
        purePcs [0x0c24#32, 0x0c28#32, 0x0c2c#32, 0x0c30#32, 0x0c32#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + (m + 2)) ∧
      readWords im1 c0.regs.X10 (m + 2) =
        sgFgLoop c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 (m + 1))
          (readWords im0 c0.regs.X12 (m + 1)) c0.regs.X7 c0.regs.X5 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧
      c1.regs.X15 = (sgFgLoop c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 (m + 1))
        (readWords im0 c0.regs.X12 (m + 1)) c0.regs.X7 c0.regs.X5).getD (m + 1) 0#32 := by
  induction m generalizing c0 im0 with
  | zero =>
    rcases c1FgStep_exec true c0 im0 hload hnt hnp hpc (by rw [hx6]; rfl)
      ⟨by omega, hfAl⟩ ⟨by omega, hgAl⟩ ⟨hdLo, by omega, hdAl⟩ with
      ⟨cA, imA, hexS, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, _, _, hcA_x10, _, _,
       _, hcA_x7, hcA_x5, hcA_gm⟩
    rw [hx6, show (0#32 + 0xffffffff#32 : BitVec 32) = 0xffffffff#32 from by decide,
      show (!((0xffffffff#32 : BitVec 32).slt 0#32)) = false from by decide] at hcA_pc
    simp only [Bool.false_eq_true, ↓reduceIte] at hcA_pc
    have h4d := bv32_add4_toNat_sg3 c0.regs.X10 (by omega)
    have htail : ∃ (cF : BioCoreState) (imF : Imem),
        CoreIoExec 1 (purePcs [0x0c24#32, 0x0c28#32, 0x0c2c#32, 0x0c30#32, 0x0c32#32])
          (fun c im => c = cA ∧ im = imA) (fun c im => c = cF ∧ im = imF) ∧
        imF = imA.writeWord (cA.regs.X10.extractLsb' 2 10)
          ((cA.regs.X7.ushiftRight 30) ||| (cA.regs.X5 <<< 2)) ∧
        coreImemLoaded 1 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
        cF.pc = (cA.regs.X1 &&& ~~~1#32) ∧ cF.regs.X1 = cA.regs.X1 ∧ cF.regs.X2 = cA.regs.X2 ∧
        cF.gpioMask = cA.gpioMask ∧
        cF.regs.X15 = ((cA.regs.X7.ushiftRight 30) ||| (cA.regs.X5 <<< 2)) := by
      have hD1 : isCoreStackAddr 1 cA.regs.X10 := by
        rw [hcA_x10]; exact ⟨by omega, by omega, by omega⟩
      rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hntA hnpA hcA_pc hD1 ⊢; subst tr; subst pw; subst pc'
      have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      let cA' : BioCoreState :=
        ⟨0x0c24#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hT := coreIoExec_of_slBlock4 1 4 0x0c24 c1FgTailOps cA' imA []
        c1Fg_dec.2.2.2.2.2.2.2.2.2.2.2.1 hldA rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1FgTailOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, cA']
          simp only [h0', BitVec.add_zero]; exact ⟨trivial, trivial, trivial, hD1, trivial⟩)
      dsimp only [evalSLBlock4, c1FgTailOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA'] at hT
      rcases hT with ⟨hexT, hldT, _, _, _⟩
      simp only [h0', BitVec.add_zero] at hexT hldT
      let wtop := (x7.ushiftRight 30) ||| (x5 <<< 2)
      let imF := imA.writeWord (x10.extractLsb' 2 10) wtop
      let cM : BioCoreState :=
        ⟨0x0c32#32, ⟨x1, x2, x3, x4, x5 <<< 2, x6, x7, x8, x9, x10, x11, x12, x13, x14, wtop⟩,
         gm, em, false, none⟩
      have hexR :=
        coreIoExec_jalr4 1 0x0c32 .x1 cM imF c1Fg_dec.2.2.2.2.2.2.2.2.2.2.2.2 hldT rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cM] at hexR
      have hc := hexT.trans hexR
      simp only [List.cons_append, List.nil_append] at hc
      exact ⟨_, imF, hc, rfl, hldT, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases htail with ⟨cF, imF, hexT, himF, hldF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_gm,
      hcF_x15⟩
    have h0i := bv32_idx0_toNat_sg3 c0.regs.X10 (by omega)
    have h1i := bv32_idx0_toNat_sg3 (c0.regs.X10 + 4#32) (by omega)
    have hag0A : imemAgreeOutside im0 imA (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 2) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hagAF : imemAgreeOutside imA imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 2) := by
      rw [himF, hcA_x10]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    simp only [List.replicate, List.flatten, List.nil_append]
    refine ⟨cF, imF, hexS.trans hexT, hldF, hag0A.trans hagAF, ?_, hntF, hnpF,
      by rw [hcF_pc, hcA_x1], by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2],
      by rw [hcF_gm, hcA_gm], ?_⟩
    · simp only [readWords, sgFgLoop, List.cons.injEq, and_true]
      rw [himF, hcA_x10, hcA_x7, hcA_x5]
      refine ⟨?_, ?_⟩
      · rw [readWord_writeWord_ite, beq_false_of_ne]
        · rw [himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
        · intro heq; have := congrArg BitVec.toNat heq; omega
      · rw [readWord_writeWord_ite, beq_self_eq_true]; rfl
    · rw [hcF_x15, hcA_x7, hcA_x5]; rfl
  | succ m' ih =>
    rcases c1FgStep_exec false c0 im0 hload hnt hnp hpc
      (by rw [hx6]; exact bv32_ofNat_beq0_false_sg3 (m' + 1) (by omega) (by omega))
      ⟨by omega, hfAl⟩ ⟨by omega, hgAl⟩ ⟨hdLo, by omega, hdAl⟩ with
      ⟨cA, imA, hexU, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x8, hcA_x9, hcA_x10,
       hcA_x11, hcA_x12, hcA_x6, hcA_x7, hcA_x5, hcA_gm⟩
    rw [hx6, bv32_ofNat_sub1_sg3 (m' + 1) (by omega) (by omega),
      Nat.add_sub_cancel] at hcA_pc hcA_x6
    rw [bv32_ofNat_slt0_false_sg3 m' (by omega)] at hcA_pc
    simp only [Bool.not_false, ↓reduceIte] at hcA_pc
    have h4d := bv32_add4_toNat_sg3 c0.regs.X10 (by omega)
    have h4f := bv32_add4_toNat_sg3 c0.regs.X11 (by omega)
    have h4g := bv32_add4_toNat_sg3 c0.regs.X12 (by omega)
    have h0i := bv32_idx0_toNat_sg3 c0.regs.X10 (by omega)
    have hag0A : imemAgreeOutside im0 imA (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + (m' +
      3)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    rcases ih (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x6
      (by rw [hcA_x10, h4d]; omega) (by rw [hcA_x10, h4d]; omega) (by rw [hcA_x10, h4d]; omega)
      (by rw [hcA_x11, h4f]; omega) (by rw [hcA_x11, h4f]; omega)
      (by rw [hcA_x12, h4g]; omega) (by rw [hcA_x12, h4g]; omega)
      (by rw [hcA_x10, hcA_x11, h4d, h4f]; omega)
      (by rw [hcA_x10, hcA_x12, h4d, h4g]; omega) with
      ⟨cF, imF, hexR, hldF, hagAF, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_gm, hcF_x15⟩
    rw [hcA_x10] at hagAF hrdF
    rw [hcA_x11, hcA_x12, hcA_x8, hcA_x9, hcA_x7, hcA_x5] at hrdF hcF_x15
    have hfEq : readWords imA (c0.regs.X11 + 4#32) (m' + 1) =
        readWords im0 (c0.regs.X11 + 4#32) (m' + 1) := by
      rw [himA]; exact readWords_writeWord_ne_sg3 _ _ _ _ (m' + 1) (by omega) (by omega) (by omega)
    have hgEq : readWords imA (c0.regs.X12 + 4#32) (m' + 1) =
        readWords im0 (c0.regs.X12 + 4#32) (m' + 1) := by
      rw [himA]; exact readWords_writeWord_ne_sg3 _ _ _ _ (m' + 1) (by omega) (by omega) (by omega)
    rw [hfEq, hgEq] at hrdF hcF_x15
    have hag0F := hag0A.trans (imemAgreeOutside_mono_sg3 hagAF (by omega) (by omega))
    have h0F : imF.readWord (c0.regs.X10.extractLsb' 2 10) =
        (c0.regs.X7.ushiftRight 30) |||
          ((sgMacU c0.regs.X8 c0.regs.X9 (im0.readWord (c0.regs.X11.extractLsb' 2 10))
            (im0.readWord (c0.regs.X12.extractLsb' 2 10)) c0.regs.X5).1 <<< 2) := by
      rw [hagAF _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
    have hcomp := hexU.trans hexR
    have htr : ∀ (u s t : List (BitVec 32 × BioIoOp)),
        u ++ ((List.replicate m' u).flatten ++ s ++ t) =
          (List.replicate (m' + 1) u).flatten ++ s ++ t := fun u s t => by
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    simp only [Bool.false_eq_true, ↓reduceIte] at hcomp
    rw [htr] at hcomp
    have hcons : ∀ (l1 l2 : List (BitVec 32)), l1.length = m' + 1 → l2.length = m' + 1 →
        ∀ a b prev acc,
          sgFgLoop c0.regs.X8 c0.regs.X9 (a :: l1) (b :: l2) prev acc =
            let st := sgMacU c0.regs.X8 c0.regs.X9 a b acc
            ((prev.ushiftRight 30) ||| (st.1 <<< 2)) ::
              sgFgLoop c0.regs.X8 c0.regs.X9 l1 l2 st.1 st.2 := by
      intro l1 l2 hl1 hl2 a b prev acc
      cases l1 with
      | nil => simp at hl1
      | cons _ _ =>
        cases l2 with
        | nil => simp at hl2
        | cons _ _ => rfl
    have hlen : ∀ (im : Imem) (p : BitVec 32) (n : Nat), (readWords im p n).length = n := by
      intro im p n; induction n generalizing p with
      | zero => rfl
      | succ k ih => simp [readWords, ih]
    refine ⟨cF, imF, hcomp, hldF, hag0F, ?_, hntF, hnpF,
      by rw [hcF_pc, hcA_x1], by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2],
      by rw [hcF_gm, hcA_gm], ?_⟩
    · rw [show readWords imF c0.regs.X10 (m' + 3) =
          imF.readWord (c0.regs.X10.extractLsb' 2 10) :: readWords imF (c0.regs.X10 + 4#32) (m' +
            2) from rfl,
        show readWords im0 c0.regs.X11 (m' + 2) =
          im0.readWord (c0.regs.X11.extractLsb' 2 10) :: readWords im0 (c0.regs.X11 + 4#32) (m' +
            1) from rfl,
        show readWords im0 c0.regs.X12 (m' + 2) =
          im0.readWord (c0.regs.X12.extractLsb' 2 10) :: readWords im0 (c0.regs.X12 + 4#32) (m' +
            1) from rfl,
        h0F, hrdF, hcons _ _ (hlen _ _ _) (hlen _ _ _)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show readWords im0 c0.regs.X11 (m' + 2) =
          im0.readWord (c0.regs.X11.extractLsb' 2 10) :: readWords im0 (c0.regs.X11 + 4#32) (m' +
            1) from rfl,
        show readWords im0 c0.regs.X12 (m' + 2) =
          im0.readWord (c0.regs.X12.extractLsb' 2 10) :: readWords im0 (c0.regs.X12 + 4#32) (m' +
            1) from rfl,
        hcons _ _ (hlen _ _ _) (hlen _ _ _)]
      simp only [List.getD, List.getElem?_cons_succ] at hcF_x15 ⊢
      simpa only [Bool.false_eq_true, ↓reduceIte] using hcF_x15

public section

/-- **Core 1 `sg_update_fg` (`0x0bac -> ret`, `1 ≤ nU ≤ 8`, Zero-Kraken-TCB).** -/
theorem sg_update_fg_c1_exec (nU : Nat) (hn1 : 1 ≤ nU) (hn8 : nU ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bac#32) (hx6 : c0.regs.X6 = BitVec.ofNat 32 nU)
    (hdLo : coreStackBase 1 ≤ c0.regs.X10.toNat)
    (hdHi : c0.regs.X10.toNat + 4 * (nU + 1) ≤ 0x1000) (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hfHi : c0.regs.X11.toNat + 4 * (nU + 1) ≤ 0x1000) (hfAl : c0.regs.X11.toNat % 4 = 0)
    (hgHi : c0.regs.X12.toNat + 4 * (nU + 1) ≤ 0x1000) (hgAl : c0.regs.X12.toNat % 4 = 0)
    (hfDisj : c0.regs.X10.toNat / 4 + (nU + 1) ≤ c0.regs.X11.toNat / 4 ∨
      c0.regs.X11.toNat / 4 + (nU + 1) ≤ c0.regs.X10.toNat / 4)
    (hgDisj : c0.regs.X10 = c0.regs.X12 ∨
      c0.regs.X10.toNat / 4 + (nU + 1) ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + (nU + 1) ≤ c0.regs.X10.toNat / 4) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1SgUpdateFgTr nU)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + (nU + 1)) ∧
      readWords im1 c0.regs.X10 (nU + 1) =
        sgUpdateFg c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 (nU + 1))
          (readWords im0 c0.regs.X12 (nU + 1)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.gpioMask = c0.gpioMask ∧
      c1.regs.X15 = (sgUpdateFg c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 (nU + 1))
        (readWords im0 c0.regs.X12 (nU + 1))).getD nU 0#32 := by
  have hhead : ∃ c1 : BioCoreState,
      CoreIoExec 1 (purePcs ([0x0bac, 0x0bae, 0x0bb0, 0x0bb4, 0x0bb8, 0x0bbc, 0x0bc0, 0x0bc2,
        0x0bc4, 0x0bc8, 0x0bca, 0x0bcc, 0x0bd0].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0bd4#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 + 4#32 ∧ c1.regs.X12 = c0.regs.X12 + 4#32 ∧
      c1.regs.X6 = c0.regs.X6 + 0xffffffff#32 ∧
      c1.regs.X7 = c0.regs.X8 * im0.readWord (c0.regs.X11.extractLsb' 2 10) +
        c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10) ∧
      c1.regs.X5 = (bv32Mulhsu c0.regs.X8 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) +
        bv32Mulhsu c0.regs.X9 (im0.readWord (c0.regs.X12.extractLsb' 2 10))) +
        (if (c0.regs.X8 * im0.readWord (c0.regs.X11.extractLsb' 2 10) +
            c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10)).ult
            (c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10))
          then 1#32 else 0#32) ∧
      c1.gpioMask = c0.gpioMask := by
    have hF0 : isLocalWordAddr c0.regs.X11 := ⟨by omega, hfAl⟩
    have hG0 : isLocalWordAddr c0.regs.X12 := ⟨by omega, hgAl⟩
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hF0 hG0 ⊢; subst tr; subst pw; subst pc'
    have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    let c0' : BioCoreState :=
      ⟨0x0bac#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hA := coreIoExec_of_slBlock4 1 7 0x0bac c1FgHeadAOps c0' im0 [] c1Fg_dec.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1FgHeadAOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        simp only [h0', BitVec.add_zero]
        exact ⟨hF0, hG0, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1FgHeadAOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hA
    rcases hA with ⟨hexA, hldA, _, _, _⟩
    simp only [h0', BitVec.add_zero] at hexA
    let f0 := im0.readWord (x11.extractLsb' 2 10)
    let g0 := im0.readWord (x12.extractLsb' 2 10)
    let cA : BioCoreState :=
      ⟨0x0bc2#32, ⟨x1, x2, bv32Mulhsu x8 f0, bv32Mulhsu x9 g0, x5, x6, x8 * f0 + x9 * g0,
        x8, x9, x10, x11, x12, x9 * g0, g0, x15⟩, gm, em, false, none⟩
    have hB := coreIoExec_of_slBlock4 1 6 0x0bc2 c1FgHeadBOps cA im0 [] c1Fg_dec.2.1
      hldA rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1FgHeadBOps, Mini4Pre, execMini4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1FgHeadBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA] at hB
    rcases hB with ⟨hexB, _, _, _, _⟩
    simp only [h4', hm1] at hexB
    have hc := hexA.trans hexB
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hhead with ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x8, hc1_x9, hc1_x10,
    hc1_x11, hc1_x12, hc1_x6, hc1_x7, hc1_x5, hc1_gm⟩
  rw [hx6, bv32_ofNat_sub1_sg3 nU hn1 (by omega)] at hc1_x6
  have h4f := bv32_add4_toNat_sg3 c0.regs.X11 (by omega)
  have h4g := bv32_add4_toNat_sg3 c0.regs.X12 (by omega)
  rcases c1FgLoop_exec (nU - 1) (by omega) c1 im0 hload hnt1 hnp1 hc1_pc hc1_x6
    (by rw [hc1_x10]; exact hdLo) (by rw [hc1_x10]; omega) (by rw [hc1_x10]; exact hdAl)
    (by rw [hc1_x11, h4f]; omega) (by rw [hc1_x11, h4f]; omega)
    (by rw [hc1_x12, h4g]; omega) (by rw [hc1_x12, h4g]; omega)
    (by rw [hc1_x10, hc1_x11, h4f]; omega)
    (by
      rw [hc1_x10, hc1_x12, h4g]
      rcases hgDisj with h | h | h
      · rw [h]; omega
      · omega
      · omega) with
    ⟨c2, im1, hex1, hld1, hag, hrd, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_gm, hc2_x15⟩
  have hcomp := hex0.trans hex1
  have htr : ∀ (h l s t : List (BitVec 32 × BioIoOp)),
      h ++ (l ++ s ++ t) = h ++ l ++ s ++ t := fun _ _ _ _ => by simp only [List.append_assoc]
  rw [htr] at hcomp
  rw [hc1_x10, show nU - 1 + 2 = nU + 1 by omega] at hag hrd
  rw [hc1_x11, hc1_x12, hc1_x8, hc1_x9, hc1_x7, hc1_x5, show nU - 1 + 1 =
    nU by omega] at hrd hc2_x15
  have heq : sgUpdateFg c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 (nU + 1))
      (readWords im0 c0.regs.X12 (nU + 1)) =
      sgFgLoop c0.regs.X8 c0.regs.X9 (readWords im0 (c0.regs.X11 + 4#32) nU)
        (readWords im0 (c0.regs.X12 + 4#32) nU)
        (c0.regs.X8 * im0.readWord (c0.regs.X11.extractLsb' 2 10) +
          c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10))
        (bv32Mulhsu c0.regs.X8 (im0.readWord (c0.regs.X11.extractLsb' 2 10)) +
          bv32Mulhsu c0.regs.X9 (im0.readWord (c0.regs.X12.extractLsb' 2 10)) +
          if (c0.regs.X8 * im0.readWord (c0.regs.X11.extractLsb' 2 10) +
              c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10)).ult
              (c0.regs.X9 * im0.readWord (c0.regs.X12.extractLsb' 2 10)) = true
          then 1#32 else 0#32) := by
    simp only [readWords, sgUpdateFg]
  exact ⟨c2, im1, hcomp, hld1, hag, by rw [hrd, heq], hnt2, hnp2,
    by rw [hc2_pc, hc1_x1], by rw [hc2_x1, hc1_x1], by rw [hc2_x2, hc1_x2],
    by rw [hc2_gm, hc1_gm], by rw [hc2_x15, heq]⟩

end

/-! ## 3. Core 2 `sg_update_de` (`0x0c9c -> ret`) -/

private noncomputable def c2DeInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c9c, .imm .addi .x5 .x0 0, 2), (0x0c9e, .imm .addi .x6 .x0 8, 2),
   (0x0ca0, .imm .addi .x7 .x10 0, 4)]

private noncomputable def c2DeP1AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ca4, .lw .x13 .x11 0, 2), (0x0ca6, .lw .x14 .x12 0, 2),
   (0x0ca8, .bin .mul .x15 .x8 .x13, 4), (0x0cac, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x0cb0, .bin .mul .x13 .x9 .x14, 4), (0x0cb4, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def c2DeP1BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cb8, .bin .add .x15 .x15 .x13, 2), (0x0cba, .imm .addi .x11 .x11 4, 2),
   (0x0cbc, .bin .sltu .x13 .x15 .x13, 4), (0x0cc0, .bin .add .x15 .x15 .x5, 2),
   (0x0cc2, .imm .addi .x12 .x12 4, 2), (0x0cc4, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def c2DeP1COps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cc8, .imm .srai .x5 .x5 31, 4), (0x0ccc, .bin .add .x3 .x3 .x4, 2),
   (0x0cce, .bin .add .x5 .x5 .x3, 2), (0x0cd0, .bin .add .x5 .x5 .x13, 2),
   (0x0cd2, .bin .add .x5 .x5 .x14, 2), (0x0cd4, .sw .x15 .x7 0, 4),
   (0x0cd8, .imm .addi .x7 .x7 4, 2), (0x0cda, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2DeFoldAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ce0, .imm .srli .x13 .x15 31, 4), (0x0ce4, .imm .slli .x5 .x5 1, 4),
   (0x0ce8, .bin .or .x5 .x5 .x13, 4), (0x0cec, .imm .slli .x13 .x15 1, 4),
   (0x0cf0, .imm .srli .x13 .x13 31, 4), (0x0cf4, .imm .xori .x13 .x13 1, 4),
   (0x0cf8, .bin .sub .x5 .x5 .x13, 4), (0x0cfc, .imm .slli .x15 .x15 1, 2),
   (0x0cfe, .imm .srli .x15 .x15 1, 2), (0x0d00, .imm .slli .x13 .x13 31, 2),
   (0x0d02, .bin .or .x15 .x15 .x13, 2), (0x0d04, .sw .x15 .x10 28, 2)]

private noncomputable def c2DeFoldBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d06, .imm .addi .x13 .x0 19, 2), (0x0d08, .bin .mul .x14 .x5 .x13, 4),
   (0x0d0c, .bin .mulh .x15 .x5 .x13, 4), (0x0d10, .imm .srai .x3 .x15 31, 4),
   (0x0d14, .lw .x13 .x10 0, 2), (0x0d16, .bin .add .x13 .x13 .x14, 2),
   (0x0d18, .bin .sltu .x5 .x13 .x14, 4), (0x0d1c, .sw .x13 .x10 0, 2)]

private noncomputable def c2DeFoldCOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d1e, .lw .x13 .x10 4, 2), (0x0d20, .bin .add .x13 .x13 .x15, 2),
   (0x0d22, .bin .add .x11 .x0 .x10, 2), (0x0d24, .bin .sltu .x4 .x13 .x15, 4),
   (0x0d28, .bin .add .x13 .x13 .x5, 2), (0x0d2a, .sw .x13 .x10 4, 2),
   (0x0d2c, .bin .sltu .x6 .x13 .x5, 4), (0x0d30, .bin .add .x5 .x4 .x6, 4),
   (0x0d34, .imm .addi .x12 .x0 6, 4)]

private noncomputable def c2DeP2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0d38, .lw .x13 .x11 8, 2), (0x0d3a, .bin .add .x13 .x13 .x3, 2),
   (0x0d3c, .bin .sltu .x4 .x13 .x3, 4), (0x0d40, .bin .add .x13 .x13 .x5, 2),
   (0x0d42, .sw .x13 .x11 8, 2), (0x0d44, .bin .sltu .x6 .x13 .x5, 4),
   (0x0d48, .bin .add .x5 .x4 .x6, 4), (0x0d4c, .imm .addi .x11 .x11 4, 2),
   (0x0d4e, .imm .addi .x12 .x12 (-1), 2)]

private theorem c2De_dec :
    decodeSLBlock4 2 0x0c9c 3 = some c2DeInitOps ∧
    decodeSLBlock4 2 0x0ca4 6 = some c2DeP1AOps ∧
    decodeSLBlock4 2 0x0cb8 6 = some c2DeP1BOps ∧
    decodeSLBlock4 2 0x0cc8 8 = some c2DeP1COps ∧
    checkBranch4At 2 0x0cdc 1 .x6 .x0 (-56) 4 = true ∧
    decodeSLBlock4 2 0x0ce0 12 = some c2DeFoldAOps ∧
    decodeSLBlock4 2 0x0d06 8 = some c2DeFoldBOps ∧
    decodeSLBlock4 2 0x0d1e 9 = some c2DeFoldCOps ∧
    decodeSLBlock4 2 0x0d38 9 = some c2DeP2Ops ∧
    checkBranch4At 2 0x0d50 1 .x12 .x0 (-24) 2 = true ∧
    checkJalr4At 2 0x0d52 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2DeP1Step_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0ca4#32)
    (hD : isLocalWordAddr c0.regs.X11) (hE : isLocalWordAddr c0.regs.X12)
    (hO : isCoreStackAddr 2 c0.regs.X7) :
    let di := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let ei := im0.readWord (c0.regs.X12.extractLsb' 2 10)
    let st := sgMacU c0.regs.X8 c0.regs.X9 di ei c0.regs.X5
    let cnt' := c0.regs.X6 + 0xffffffff#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4, 0x0cb8, 0x0cba,
        0x0cbc, 0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2, 0x0cd4, 0x0cd8,
        0x0cda, 0x0cdc].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X7.extractLsb' 2 10) st.1 ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if cnt' != 0#32 then 0x0ca4#32 else 0x0ce0#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X7 = c0.regs.X7 + 4#32 ∧
      c1.regs.X11 = c0.regs.X11 + 4#32 ∧ c1.regs.X12 = c0.regs.X12 + 4#32 ∧
      c1.regs.X6 = cnt' ∧ c1.regs.X15 = st.1 ∧ c1.regs.X5 = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD hE hO ⊢; subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0ca4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 2 6 0x0ca4 c2DeP1AOps c0' im0 [] c2De_dec.2.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeP1AOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      simp only [h0', BitVec.add_zero]; exact ⟨hD, hE, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DeP1AOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h0', BitVec.add_zero] at hexA
  let di := im0.readWord (x11.extractLsb' 2 10)
  let ei := im0.readWord (x12.extractLsb' 2 10)
  let cA : BioCoreState :=
    ⟨0x0cb8#32, ⟨x1, x2, bv32Mulhsu x8 di, bv32Mulhsu x9 ei, x5, x6, x7, x8, x9, x10, x11, x12,
      x9 * ei, ei, x8 * di⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 2 6 0x0cb8 c2DeP1BOps cA im0 [] c2De_dec.2.2.1
    hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeP1BOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DeP1BOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h4'] at hexB
  let a5b := x8 * di + x9 * ei
  let c1b : BitVec 32 := if a5b.ult (x9 * ei) then 1#32 else 0#32
  let a5c := a5b + x5
  let c2b : BitVec 32 := if a5c.ult x5 then 1#32 else 0#32
  let cB : BioCoreState :=
    ⟨0x0cc8#32, ⟨x1, x2, bv32Mulhsu x8 di, bv32Mulhsu x9 ei, x5, x6, x7, x8, x9, x10,
      x11 + 4#32, x12 + 4#32, c1b, c2b, a5c⟩, gm, em, false, none⟩
  have hC := coreIoExec_of_slBlock4 2 8 0x0cc8 c2DeP1COps cB im0 [] c2De_dec.2.2.2.1
    hldB rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeP1COps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cB]
      simp only [h0', BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, hO, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DeP1COps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cB] at hC
  rcases hC with ⟨hexC, hldC, _, _, _⟩
  simp only [h0', h4', hm1, BitVec.add_zero] at hexC hldC
  let acc' := x5.sshiftRight 31 + (bv32Mulhsu x8 di + bv32Mulhsu x9 ei) + c1b + c2b
  let im1 := im0.writeWord (x7.extractLsb' 2 10) a5c
  let cC : BioCoreState :=
    ⟨0x0cdc#32, ⟨x1, x2, bv32Mulhsu x8 di + bv32Mulhsu x9 ei, bv32Mulhsu x9 ei, acc',
      x6 + 0xffffffff#32, x7 + 4#32, x8, x9, x10, x11 + 4#32, x12 + 4#32, c1b, c2b, a5c⟩,
     gm, em, false, none⟩
  have hexBr := coreIoExec_branch4_tgt 2 0x0cdc 1 .x6 .x0 (-56) 4 0x0ca4#32 0x0ce0#32 cC im1
    c2De_dec.2.2.2.2.1 (by decide) rfl hldC rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cC] at hexBr
  have hc := ((hexA.trans hexB).trans hexC).trans hexBr
  simp only [List.cons_append, List.nil_append] at hc
  dsimp only [sgMacU]
  refine ⟨{ cC with pc := (if (x6 + 0xffffffff#32 != 0#32) then 0x0ca4#32 else 0x0ce0#32) },
    im1, hc, rfl, hldC, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only

private theorem c2DeP1Loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0ca4#32) (hx6 : c0.regs.X6 = BitVec.ofNat 32 k)
    (hoLo : coreStackBase 2 ≤ c0.regs.X7.toNat)
    (hoHi : c0.regs.X7.toNat + 4 * k ≤ 0x1000) (hoAl : c0.regs.X7.toNat % 4 = 0)
    (hdHi : c0.regs.X11.toNat + 4 * k ≤ 0x1000) (hdAl : c0.regs.X11.toNat % 4 = 0)
    (heHi : c0.regs.X12.toNat + 4 * k ≤ 0x1000) (heAl : c0.regs.X12.toNat % 4 = 0)
    (hdDisj : c0.regs.X7.toNat / 4 + k ≤ c0.regs.X11.toNat / 4 ∨
      c0.regs.X11.toNat / 4 + k ≤ c0.regs.X7.toNat / 4)
    (heDisj : c0.regs.X7 = c0.regs.X12 ∨
      c0.regs.X7.toNat / 4 + k ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + k ≤ c0.regs.X7.toNat / 4) :
    let p1 := sgDePass1 c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 k)
      (readWords im0 c0.regs.X12 k) c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (List.replicate k (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4,
        0x0cb8, 0x0cba, 0x0cbc, 0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2,
        0x0cd4, 0x0cd8, 0x0cda, 0x0cdc].map (BitVec.ofNat 32)))).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X7.toNat / 4) (c0.regs.X7.toNat / 4 + k) ∧
      readWords im1 c0.regs.X7 k = p1.1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0ce0#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X15 = p1.1.getD (k - 1) 0#32 ∧ c1.regs.X5 = p1.2 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    rcases c2DeP1Step_exec c0 im0 hload hnt hnp hpc ⟨by omega, hdAl⟩ ⟨by omega, heAl⟩
      ⟨hoLo, by omega, hoAl⟩ with
      ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x8, hcA_x9, hcA_x10,
       hcA_x7, hcA_x11, hcA_x12, hcA_x6, hcA_x15, hcA_x5⟩
    rw [hx6, bv32_ofNat_sub1_sg3 (m + 1) (by omega) (by omega), Nat.add_sub_cancel] at hcA_pc hcA_x6
    have h0i := bv32_idx0_toNat_sg3 c0.regs.X7 (by omega)
    have hag0A : imemAgreeOutside im0 imA (c0.regs.X7.toNat / 4) (c0.regs.X7.toNat / 4 + (m +
      1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        at hcA_pc
      simp only [List.replicate, List.flatten, readWords, sgDePass1, List.getD]
      refine ⟨cA, imA, hexA, hldA, hag0A, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10,
        hcA_x15, hcA_x5⟩
      rw [himA]; exact readWords_writeWord_single_sg3 im0 c0.regs.X7 _
    | succ m' =>
      rw [bv32_ofNat_bne0_sg3 (m' + 1) (by omega) (by omega)] at hcA_pc
      simp only [↓reduceIte] at hcA_pc
      have h4o := bv32_add4_toNat_sg3 c0.regs.X7 (by omega)
      have h4d := bv32_add4_toNat_sg3 c0.regs.X11 (by omega)
      have h4e := bv32_add4_toNat_sg3 c0.regs.X12 (by omega)
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x6
        (by rw [hcA_x7, h4o]; omega) (by rw [hcA_x7, h4o]; omega) (by rw [hcA_x7, h4o]; omega)
        (by rw [hcA_x11, h4d]; omega) (by rw [hcA_x11, h4d]; omega)
        (by rw [hcA_x12, h4e]; omega) (by rw [hcA_x12, h4e]; omega)
        (by rw [hcA_x7, hcA_x11, h4o, h4d]; omega)
        (by rw [hcA_x7, hcA_x12]
            rcases heDisj with h | h | h
            · exact Or.inl (congrArg (· + 4#32) h)
            · exact Or.inr (Or.inl (by rw [h4o, h4e]; omega))
            · exact Or.inr (Or.inr (by rw [h4o, h4e]; omega))) with
        ⟨cF, imF, hexR, hldF, hagAF, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x10,
         hcF_x15, hcF_x5⟩
      rw [hcA_x7] at hagAF hrdF
      rw [hcA_x11, hcA_x12, hcA_x8, hcA_x9, hcA_x5] at hrdF hcF_x15 hcF_x5
      have hdEq : readWords imA (c0.regs.X11 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X11 + 4#32) (m' + 1) := by
        rw [himA]
        exact readWords_writeWord_ne_sg3 _ _ _ _ (m' + 1) (by omega) (by omega) (by omega)
      have heEq : readWords imA (c0.regs.X12 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X12 + 4#32) (m' + 1) := by
        rw [himA]
        refine readWords_writeWord_ne_sg3 _ _ _ _ (m' + 1) (by omega) (by omega) ?_
        rcases heDisj with h | h | h
        · rw [h] at h0i ⊢; omega
        · omega
        · omega
      rw [hdEq, heEq] at hrdF hcF_x15 hcF_x5
      have hag0F := hag0A.trans (imemAgreeOutside_mono_sg3 hagAF (by omega) (by omega))
      have h0F : imF.readWord (c0.regs.X7.extractLsb' 2 10) =
          (sgMacU c0.regs.X8 c0.regs.X9 (im0.readWord (c0.regs.X11.extractLsb' 2 10))
            (im0.readWord (c0.regs.X12.extractLsb' 2 10)) c0.regs.X5).1 := by
        rw [hagAF _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4,
          0x0cb8, 0x0cba, 0x0cbc, 0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2,
          0x0cd4, 0x0cd8, 0x0cda, 0x0cdc].map (BitVec.ofNat 32))) =
          (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4, 0x0cb8, 0x0cba, 0x0cbc, 0x0cc0,
            0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2, 0x0cd4, 0x0cd8, 0x0cda,
            0x0cdc].map (BitVec.ofNat 32))) ::
          List.replicate (m' + 1) (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4, 0x0cb8,
            0x0cba, 0x0cbc, 0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2, 0x0cd4,
            0x0cd8, 0x0cda, 0x0cdc].map (BitVec.ofNat 32))) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hag0F, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], by rw [hcF_x10, hcA_x10], ?_, ?_⟩
      · rw [show readWords imF c0.regs.X7 (m' + 2) =
            imF.readWord (c0.regs.X7.extractLsb' 2 10) :: readWords imF (c0.regs.X7 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X11 (m' + 2) =
            im0.readWord (c0.regs.X11.extractLsb' 2 10) :: readWords im0 (c0.regs.X11 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X12 (m' + 2) =
            im0.readWord (c0.regs.X12.extractLsb' 2 10) :: readWords im0 (c0.regs.X12 + 4#32) (m' +
              1) from rfl,
          h0F, hrdF]; rfl
      · rw [show readWords im0 c0.regs.X11 (m' + 2) =
            im0.readWord (c0.regs.X11.extractLsb' 2 10) :: readWords im0 (c0.regs.X11 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X12 (m' + 2) =
            im0.readWord (c0.regs.X12.extractLsb' 2 10) :: readWords im0 (c0.regs.X12 + 4#32) (m' +
              1) from rfl]
        exact hcF_x15
      · rw [show readWords im0 c0.regs.X11 (m' + 2) =
            im0.readWord (c0.regs.X11.extractLsb' 2 10) :: readWords im0 (c0.regs.X11 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X12 (m' + 2) =
            im0.readWord (c0.regs.X12.extractLsb' 2 10) :: readWords im0 (c0.regs.X12 + 4#32) (m' +
              1) from rfl,
          hcF_x5]; rfl

private theorem c2DeP2Loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d38#32) (hx12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hpLo : coreStackBase 2 ≤ (c0.regs.X11 + 8#32).toNat)
    (hpHi : c0.regs.X11.toNat + 8 + 4 * k ≤ 0x1000) (hpAl : c0.regs.X11.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (List.replicate k (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44,
        0x0d48, 0x0d4c, 0x0d4e, 0x0d50].map (BitVec.ofNat 32)))).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X11.toNat / 4 + 2) (c0.regs.X11.toNat / 4 + 2 + k) ∧
      readWords im1 (c0.regs.X11 + 8#32) k =
        sgDeAdd (readWords im0 (c0.regs.X11 + 8#32) k) (List.replicate k c0.regs.X3) c0.regs.X5 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0d52#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have h8Nat : (c0.regs.X11 + 8#32).toNat = c0.regs.X11.toNat + 8 := by
      rw [BitVec.toNat_add]; have : (8#32 : BitVec 32).toNat = 8 := rfl; omega
    have hstep : ∃ (cA : BioCoreState) (imA : Imem),
        CoreIoExec 2 (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44, 0x0d48, 0x0d4c,
          0x0d4e, 0x0d50].map (BitVec.ofNat 32)))
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = imA) ∧
        imA = im0.writeWord ((c0.regs.X11 + 8#32).extractLsb' 2 10)
          (im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) + c0.regs.X3 + c0.regs.X5) ∧
        coreImemLoaded 2 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = (if (c0.regs.X12 + 0xffffffff#32 != 0#32) then 0x0d38#32 else 0x0d52#32) ∧
        cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧ cA.regs.X3 = c0.regs.X3 ∧
        cA.regs.X10 = c0.regs.X10 ∧ cA.regs.X11 = c0.regs.X11 + 4#32 ∧
        cA.regs.X12 = c0.regs.X12 + 0xffffffff#32 ∧
        cA.regs.X5 =
          (if (im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) + c0.regs.X3).ult c0.regs.X3
            then 1#32 else 0#32) +
          (if (im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) + c0.regs.X3 + c0.regs.X5).ult
            c0.regs.X5 then 1#32 else 0#32) := by
      have hp8 : isCoreStackAddr 2 (c0.regs.X11 + 8#32) := ⟨hpLo, by omega, by omega⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hp8 ⊢; subst tr; subst pw; subst pc'
      have h8' : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
      have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      let c0' : BioCoreState :=
        ⟨0x0d38#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have h1 := coreIoExec_of_slBlock4 2 9 0x0d38 c2DeP2Ops c0' im0 []
        c2De_dec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c2DeP2Ops, Mini4Pre, execMini4, evalBinOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          simp only [h8']
          exact ⟨⟨hp8.2.1, hp8.2.2⟩, trivial, trivial, trivial, hp8, trivial, trivial, trivial,
            trivial, trivial⟩)
      dsimp only [evalSLBlock4, c2DeP2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at h1
      rcases h1 with ⟨hex1, hld1, _, _, _⟩
      simp only [h8', h4', hm1] at hex1 hld1
      let s1 := im0.readWord ((x11 + 8#32).extractLsb' 2 10) + x3
      let c1b : BitVec 32 := if s1.ult x3 then 1#32 else 0#32
      let s2 := s1 + x5
      let c2b : BitVec 32 := if s2.ult x5 then 1#32 else 0#32
      let imA := im0.writeWord ((x11 + 8#32).extractLsb' 2 10) s2
      let cMid : BioCoreState :=
        ⟨0x0d50#32, ⟨x1, x2, x3, c1b, c1b + c2b, c2b, x7, x8, x9, x10, x11 + 4#32,
          x12 + 0xffffffff#32, s2, x14, x15⟩, gm, em, false, none⟩
      have hexBr := coreIoExec_branch4_tgt 2 0x0d50 1 .x12 .x0 (-24) 2 0x0d38#32 0x0d52#32 cMid imA
        c2De_dec.2.2.2.2.2.2.2.2.2.1 (by decide) rfl hld1 rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cMid] at hexBr
      have hc := hex1.trans hexBr
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨{ cMid with pc := (if (x12 + 0xffffffff#32 != 0#32) then 0x0d38#32 else 0x0d52#32) },
        imA, hc, rfl, hld1, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
    rcases hstep with ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x3,
      hcA_x10, hcA_x11, hcA_x12, hcA_x5⟩
    rw [hx12, bv32_ofNat_sub1_sg3 (m + 1) (by omega) (by omega),
      Nat.add_sub_cancel] at hcA_pc hcA_x12
    have h8i := bv32_idx0_toNat_sg3 (c0.regs.X11 + 8#32) (by omega)
    have hag0A : imemAgreeOutside im0 imA (c0.regs.X11.toNat / 4 + 2)
        (c0.regs.X11.toNat / 4 + 2 + (m + 1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        at hcA_pc
      simp only [List.replicate, List.flatten, readWords, sgDeAdd]
      refine ⟨cA, imA, hexA, hldA, hag0A, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10⟩
      rw [himA]; exact readWords_writeWord_single_sg3 im0 (c0.regs.X11 + 8#32) _
    | succ m' =>
      rw [bv32_ofNat_bne0_sg3 (m' + 1) (by omega) (by omega)] at hcA_pc
      simp only [↓reduceIte] at hcA_pc
      have h4 := bv32_add4_toNat_sg3 c0.regs.X11 (by omega)
      have h84 : c0.regs.X11 + 4#32 + 8#32 = c0.regs.X11 + 8#32 + 4#32 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      have h12Nat : (c0.regs.X11 + 4#32 + 8#32).toNat = c0.regs.X11.toNat + 12 := by
        rw [BitVec.toNat_add, h4]; have : (8#32 : BitVec 32).toNat = 8 := rfl; omega
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x12
        (by rw [hcA_x11, h12Nat]; omega) (by rw [hcA_x11, h4]; omega)
        (by rw [hcA_x11, h4]; omega) with
        ⟨cF, imF, hexR, hldF, hagAF, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x10⟩
      rw [hcA_x11, h4] at hagAF
      rw [hcA_x11, h84, hcA_x3, hcA_x5] at hrdF
      have htailEq : readWords imA (c0.regs.X11 + 8#32 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X11 + 8#32 + 4#32) (m' + 1) := by
        rw [himA]
        have h48 := bv32_add4_toNat_sg3 (c0.regs.X11 + 8#32) (by omega)
        exact readWords_writeWord_ne_sg3 _ _ _ _ (m' + 1) (by omega) (by omega) (Or.inl (by omega))
      rw [htailEq] at hrdF
      have hag0F := hag0A.trans (imemAgreeOutside_mono_sg3 hagAF (by omega) (by omega))
      have h0F : imF.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) =
          im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) + c0.regs.X3 + c0.regs.X5 := by
        rw [hagAF _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44,
          0x0d48, 0x0d4c, 0x0d4e, 0x0d50].map (BitVec.ofNat 32))) =
          (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44, 0x0d48, 0x0d4c, 0x0d4e,
            0x0d50].map (BitVec.ofNat 32))) ::
          List.replicate (m' + 1) (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44, 0x0d48,
            0x0d4c, 0x0d4e, 0x0d50].map (BitVec.ofNat 32))) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hag0F, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], by rw [hcF_x10, hcA_x10]⟩
      rw [show readWords imF (c0.regs.X11 + 8#32) (m' + 2) =
          imF.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) ::
            readWords imF (c0.regs.X11 + 8#32 + 4#32) (m' + 1) from rfl,
        show readWords im0 (c0.regs.X11 + 8#32) (m' + 2) =
          im0.readWord ((c0.regs.X11 + 8#32).extractLsb' 2 10) ::
            readWords im0 (c0.regs.X11 + 8#32 + 4#32) (m' + 1) from rfl,
        show List.replicate (m' + 2) c0.regs.X3 = c0.regs.X3 :: List.replicate (m' +
          1) c0.regs.X3 from rfl,
        h0F, hrdF]; rfl

private theorem bv32_add_ofNat_sg3 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem c2DeFold_exec (c2 : BioCoreState) (im1 : Imem)
    (hld1 : coreImemLoaded 2 im1) (hnt2 : c2.trapped = false) (hnp2 : c2.pendingWb = none)
    (hpc2 : c2.pc = 0x0ce0#32)
    (hoLo : coreStackBase 2 ≤ c2.regs.X10.toNat)
    (hoHi : c2.regs.X10.toNat + 32 ≤ 0x1000) (hoAl : c2.regs.X10.toNat % 4 = 0) :
    let op := c2.regs.X10
    let q0 := (c2.regs.X5 <<< 1) ||| (c2.regs.X15.ushiftRight 31)
    let addP := ((c2.regs.X15 <<< 1).ushiftRight 31) ^^^ 1#32
    let q := q0 - addP
    let a7' := ((c2.regs.X15 <<< 1).ushiftRight 1) ||| (addP <<< 31)
    let m0 := q * 19#32
    let m1 := bv32Mulh q 19#32
    let sg := m1.sshiftRight 31
    let r0 := im1.readWord (op.extractLsb' 2 10) + m0
    let k1 : BitVec 32 := if r0.ult m0 then 1#32 else 0#32
    let s1 := im1.readWord ((op + 4#32).extractLsb' 2 10) + m1
    let c1a : BitVec 32 := if s1.ult m1 then 1#32 else 0#32
    let r1 := s1 + k1
    let c1b : BitVec 32 := if r1.ult k1 then 1#32 else 0#32
    ∃ (c3 : BioCoreState) (im2 im3 im4 : Imem),
      CoreIoExec 2 (purePcs ([0x0ce0, 0x0ce4, 0x0ce8, 0x0cec, 0x0cf0, 0x0cf4, 0x0cf8, 0x0cfc,
        0x0cfe, 0x0d00, 0x0d02, 0x0d04, 0x0d06, 0x0d08, 0x0d0c, 0x0d10, 0x0d14, 0x0d16, 0x0d18,
        0x0d1c, 0x0d1e, 0x0d20, 0x0d22, 0x0d24, 0x0d28, 0x0d2a, 0x0d2c, 0x0d30, 0x0d34].map
        (BitVec.ofNat 32)))
        (fun c im => c = c2 ∧ im = im1) (fun c im => c = c3 ∧ im = im4) ∧
      im2 = im1.writeWord ((op + 28#32).extractLsb' 2 10) a7' ∧
      im3 = im2.writeWord (op.extractLsb' 2 10) r0 ∧
      im4 = im3.writeWord ((op + 4#32).extractLsb' 2 10) r1 ∧
      coreImemLoaded 2 im4 ∧ c3.trapped = false ∧ c3.pendingWb = none ∧ c3.pc = 0x0d38#32 ∧
      c3.regs.X1 = c2.regs.X1 ∧ c3.regs.X2 = c2.regs.X2 ∧ c3.regs.X10 = op ∧
      c3.regs.X11 = op ∧ c3.regs.X12 = 6#32 ∧ c3.regs.X3 = sg ∧ c3.regs.X5 = c1a + c1b := by
  have h28Nat : (c2.regs.X10 + 28#32).toNat = c2.regs.X10.toNat + 28 := by
    rw [BitVec.toNat_add]; have : (28#32 : BitVec 32).toNat = 28 := rfl; omega
  have h4Nat : (c2.regs.X10 + 4#32).toNat = c2.regs.X10.toNat + 4 :=
    bv32_add4_toNat_sg3 c2.regs.X10 (by omega)
  have ho0 : isCoreStackAddr 2 c2.regs.X10 := ⟨hoLo, by omega, hoAl⟩
  have ho4 : isCoreStackAddr 2 (c2.regs.X10 + 4#32) := ⟨by omega, by omega, by omega⟩
  have ho28 : isCoreStackAddr 2 (c2.regs.X10 + 28#32) := ⟨by omega, by omega, by omega⟩
  have h0i := bv32_idx0_toNat_sg3 c2.regs.X10 (by omega)
  have h4i := bv32_idx0_toNat_sg3 (c2.regs.X10 + 4#32) (by omega)
  have h28i := bv32_idx0_toNat_sg3 (c2.regs.X10 + 28#32) (by omega)
  rcases c2 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt2 hnp2 hpc2 ho0 ho4 ho28 h0i h4i h28i h4Nat h28Nat ⊢
  subst tr; subst pw; subst pc'
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h6' : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  have h31n : (31 : Int64).toBitVec.toNat = 31 := by decide
  let c2' : BioCoreState :=
    ⟨0x0ce0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 2 12 0x0ce0 c2DeFoldAOps c2' im1 []
    c2De_dec.2.2.2.2.2.1 hld1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeFoldAOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c2']
      rw [h28']
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, ho28, trivial⟩)
  dsimp only [evalSLBlock4, c2DeFoldAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2'] at hA
  rcases hA with ⟨hexA, hld2, _, _, _⟩
  simp only [h1', h28', h1n, h31n, bv32_add_ofNat_sg3] at hexA hld2
  let q0 := (x5 <<< 1) ||| (x15.ushiftRight 31)
  let addP := ((x15 <<< 1).ushiftRight 31) ^^^ 1#32
  let q := q0 - addP
  let a7' := ((x15 <<< 1).ushiftRight 1) ||| (addP <<< 31)
  let im2 := im1.writeWord ((x10 + 28#32).extractLsb' 2 10) a7'
  let cA : BioCoreState :=
    ⟨0x0d06#32, ⟨x1, x2, x3, x4, q, x6, x7, x8, x9, x10, x11, x12, addP <<< 31, x14, a7'⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 2 8 0x0d06 c2DeFoldBOps cA im2 []
    c2De_dec.2.2.2.2.2.2.1 hld2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeFoldBOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cA]
      simp only [h0', BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, ⟨ho0.2.1, ho0.2.2⟩, trivial, trivial, ho0,
        trivial⟩)
  dsimp only [evalSLBlock4, c2DeFoldBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hld3, _, _, _⟩
  simp only [h19', h0', h31n, BitVec.zero_add, BitVec.add_zero, bv32_add_ofNat_sg3] at hexB hld3
  have h0Eq : im2.readWord (x10.extractLsb' 2 10) = im1.readWord (x10.extractLsb' 2 10) := by
    dsimp only [im2]; rw [readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro heq; have := congrArg BitVec.toNat heq; omega
  let m0 := q * 19#32
  let m1 := bv32Mulh q 19#32
  let sg := m1.sshiftRight 31
  let r0 := im1.readWord (x10.extractLsb' 2 10) + m0
  let k1 : BitVec 32 := if r0.ult m0 then 1#32 else 0#32
  let im3 := im2.writeWord (x10.extractLsb' 2 10) r0
  let cB : BioCoreState :=
    ⟨0x0d1e#32, ⟨x1, x2, sg, x4, k1, x6, x7, x8, x9, x10, x11, x12, r0, m0, m1⟩,
     gm, em, false, none⟩
  rw [h0Eq] at hexB hld3
  have hC := coreIoExec_of_slBlock4 2 9 0x0d1e c2DeFoldCOps cB im3 []
    c2De_dec.2.2.2.2.2.2.2.1 hld3 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DeFoldCOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cB]
      simp only [h4']
      exact ⟨⟨ho4.2.1, ho4.2.2⟩, trivial, trivial, trivial, trivial, ho4, trivial, trivial,
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DeFoldCOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cB] at hC
  rcases hC with ⟨hexC, hld4, _, _, _⟩
  simp only [h4', h6', BitVec.zero_add, bv32_add_ofNat_sg3] at hexC hld4
  have h4Eq : im3.readWord ((x10 + 4#32).extractLsb' 2 10) =
      im1.readWord ((x10 + 4#32).extractLsb' 2 10) := by
    dsimp only [im3, im2]
    rw [readWord_writeWord_ite, beq_false_of_ne]
    · rw [readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro heq; have := congrArg BitVec.toNat heq; omega
    · intro heq; have := congrArg BitVec.toNat heq; omega
  rw [h4Eq] at hexC hld4
  have hc := (hexA.trans hexB).trans hexC
  have htr : ([(BitVec.ofNat 32 0x0ce0, BioIoOp.pure), (BitVec.ofNat 32 0x0ce4, .pure),
      (BitVec.ofNat 32 0x0ce8, .pure), (BitVec.ofNat 32 0x0cec, .pure),
      (BitVec.ofNat 32 0x0cf0, .pure), (BitVec.ofNat 32 0x0cf4, .pure),
      (BitVec.ofNat 32 0x0cf8, .pure), (BitVec.ofNat 32 0x0cfc, .pure),
      (BitVec.ofNat 32 0x0cfe, .pure), (BitVec.ofNat 32 0x0d00, .pure),
      (BitVec.ofNat 32 0x0d02, .pure), (BitVec.ofNat 32 0x0d04, .pure)] ++
      [(BitVec.ofNat 32 0x0d06, .pure), (BitVec.ofNat 32 0x0d08, .pure),
      (BitVec.ofNat 32 0x0d0c, .pure), (BitVec.ofNat 32 0x0d10, .pure),
      (BitVec.ofNat 32 0x0d14, .pure), (BitVec.ofNat 32 0x0d16, .pure),
      (BitVec.ofNat 32 0x0d18, .pure), (BitVec.ofNat 32 0x0d1c, .pure)]) ++
      [(BitVec.ofNat 32 0x0d1e, .pure), (BitVec.ofNat 32 0x0d20, .pure),
      (BitVec.ofNat 32 0x0d22, .pure), (BitVec.ofNat 32 0x0d24, .pure),
      (BitVec.ofNat 32 0x0d28, .pure), (BitVec.ofNat 32 0x0d2a, .pure),
      (BitVec.ofNat 32 0x0d2c, .pure), (BitVec.ofNat 32 0x0d30, .pure),
      (BitVec.ofNat 32 0x0d34, .pure)] =
      purePcs ([0x0ce0, 0x0ce4, 0x0ce8, 0x0cec, 0x0cf0, 0x0cf4, 0x0cf8, 0x0cfc,
        0x0cfe, 0x0d00, 0x0d02, 0x0d04, 0x0d06, 0x0d08, 0x0d0c, 0x0d10, 0x0d14, 0x0d16, 0x0d18,
        0x0d1c, 0x0d1e, 0x0d20, 0x0d22, 0x0d24, 0x0d28, 0x0d2a, 0x0d2c, 0x0d30, 0x0d34].map
        (BitVec.ofNat 32)) := rfl
  rw [htr] at hc
  exact ⟨_, im2, im3, _, hc, rfl, rfl, rfl, hld4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 2 `sg_update_de` (`0x0c9c -> ret`, single-pass `b30`-centered, Zero-Kraken-TCB).** -/
theorem sg_update_de_c2_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c9c#32)
    (hoLo : coreStackBase 2 ≤ c0.regs.X10.toNat)
    (hoHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hoAl : c0.regs.X10.toNat % 4 = 0)
    (hdHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (hdAl : c0.regs.X11.toNat % 4 = 0)
    (heHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (heAl : c0.regs.X12.toNat % 4 = 0)
    (hdDisj : c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4 ∨
      c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4)
    (heDisj : c0.regs.X10 = c0.regs.X12 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X12.toNat / 4 ∨
      c0.regs.X12.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 c2SgUpdateDeTr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 =
        sgUpdateDeBv c0.regs.X8 c0.regs.X9 (readWords im0 c0.regs.X11 8)
          (readWords im0 c0.regs.X12 8) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  let op := c0.regs.X10; let dp := c0.regs.X11; let ep := c0.regs.X12
  have hoLo' : coreStackBase 2 ≤ op.toNat := hoLo
  have hoHi' : op.toNat + 32 ≤ 0x1000 := hoHi; have hoAl' : op.toNat % 4 = 0 := hoAl
  have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
  have heHi' : ep.toNat + 32 ≤ 0x1000 := heHi; have heAl' : ep.toNat % 4 = 0 := heAl
  have hinit : ∃ c1 : BioCoreState,
      CoreIoExec 2 (purePcs [0x0c9c#32, 0x0c9e#32, 0x0ca0#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0ca4#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X10 = op ∧ c1.regs.X11 = dp ∧ c1.regs.X12 = ep ∧
      c1.regs.X5 = 0#32 ∧ c1.regs.X6 = 8#32 ∧ c1.regs.X7 = op := by
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
    have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h8' : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    let c0' : BioCoreState :=
      ⟨0x0c9c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 2 3 0x0c9c c2DeInitOps c0' im0 [] c2De_dec.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2DeInitOps, Mini4Pre, execMini4]
        exact ⟨trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2DeInitOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hx
    rcases hx with ⟨hex, _, _, _, _⟩
    simp only [h0', h8', BitVec.zero_add, BitVec.add_zero] at hex
    exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hinit with ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x8, hc1_x9, hc1_x10,
    hc1_x11, hc1_x12, hc1_x5, hc1_x6, hc1_x7⟩
  rcases c2DeP1Loop_exec 8 (by decide) (by decide) c1 im0 hload hnt1 hnp1 hc1_pc hc1_x6
    (by rw [hc1_x7]; exact hoLo') (by rw [hc1_x7]; omega) (by rw [hc1_x7]; exact hoAl')
    (by rw [hc1_x11]; omega) (by rw [hc1_x11]; exact hdAl')
    (by rw [hc1_x12]; omega) (by rw [hc1_x12]; exact heAl')
    (by rw [hc1_x7, hc1_x11]; exact hdDisj) (by rw [hc1_x7, hc1_x12]; exact heDisj) with
    ⟨c2, im1, hex1, hld1, hag01, hrd1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15, hc2_x5⟩
  rw [hc1_x7] at hag01 hrd1
  rw [hc1_x11, hc1_x12, hc1_x8, hc1_x9, hc1_x5] at hrd1 hc2_x15 hc2_x5
  have h28Nat : (op + 28#32).toNat = op.toNat + 28 := by
    rw [BitVec.toNat_add]; have : (28#32 : BitVec 32).toNat = 28 := rfl; omega
  have h4Nat : (op + 4#32).toNat = op.toNat + 4 := bv32_add4_toNat_sg3 op (by omega)
  have h8Nat : (op + 8#32).toNat = op.toNat + 8 := by
    rw [BitVec.toNat_add]; have : (8#32 : BitVec 32).toNat = 8 := rfl; omega
  have ho0 : isCoreStackAddr 2 op := ⟨hoLo', by omega, hoAl'⟩
  have ho4 : isCoreStackAddr 2 (op + 4#32) := ⟨by omega, by omega, by omega⟩
  have ho28 : isCoreStackAddr 2 (op + 28#32) := ⟨by omega, by omega, by omega⟩
  have hc2_op : c2.regs.X10 = op := by rw [hc2_x10, hc1_x10]
  rcases c2DeFold_exec c2 im1 hld1 hnt2 hnp2 hc2_pc
    (by rw [hc2_op]; exact hoLo') (by rw [hc2_op]; exact hoHi') (by rw [hc2_op]; exact hoAl') with
    ⟨c3, im2, im3, im4, hex2, him2, him3, him4, hld4, hnt3, hnp3, hc3_pc,
     hc3_x1, hc3_x2, hc3_x10, hc3_x11, hc3_x12, hc3_x3, hc3_x5⟩
  rw [hc2_op] at him2 him3 him4 hc3_x10 hc3_x11 hc3_x5
  rcases c2DeP2Loop_exec 6 (by decide) (by decide) c3 im4 hld4 hnt3 hnp3 hc3_pc hc3_x12
    (by rw [hc3_x11, h8Nat]; omega) (by rw [hc3_x11]; omega) (by rw [hc3_x11]; exact hoAl') with
    ⟨c4, im5, hex3, hld5, hag45, hrd5, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10⟩
  rw [hc3_x11] at hag45 hrd5
  have hret : ∃ c5 : BioCoreState,
      CoreIoExec 2 (purePcs [0x0d52#32])
        (fun c im => c = c4 ∧ im = im5) (fun c im => c = c5 ∧ im = im5) ∧
      c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = (c4.regs.X1 &&& ~~~1#32) ∧ c5.regs.X1 = c4.regs.X1 ∧ c5.regs.X2 = c4.regs.X2 ∧
      c5.regs.X10 = c4.regs.X10 := by
    have hexR :=
      coreIoExec_jalr4 2 0x0d52 .x1 c4 im5 c2De_dec.2.2.2.2.2.2.2.2.2.2 hld5 hnt4 hnp4 hc4_pc
    exact ⟨_, hexR, hnt4, hnp4, rfl, rfl, rfl, rfl⟩
  rcases hret with ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10⟩
  have hcomp := (((hex0.trans hex1).trans hex2).trans hex3).trans hex4
  have htr : ((((purePcs [0x0c9c#32, 0x0c9e#32, 0x0ca0#32] ++
      (List.replicate 8 (purePcs ([0x0ca4, 0x0ca6, 0x0ca8, 0x0cac, 0x0cb0, 0x0cb4, 0x0cb8, 0x0cba,
        0x0cbc, 0x0cc0, 0x0cc2, 0x0cc4, 0x0cc8, 0x0ccc, 0x0cce, 0x0cd0, 0x0cd2, 0x0cd4, 0x0cd8,
        0x0cda, 0x0cdc].map (BitVec.ofNat 32)))).flatten) ++
      purePcs ([0x0ce0, 0x0ce4, 0x0ce8, 0x0cec, 0x0cf0, 0x0cf4, 0x0cf8, 0x0cfc, 0x0cfe, 0x0d00,
        0x0d02, 0x0d04, 0x0d06, 0x0d08, 0x0d0c, 0x0d10, 0x0d14, 0x0d16, 0x0d18, 0x0d1c, 0x0d1e,
        0x0d20, 0x0d22, 0x0d24, 0x0d28, 0x0d2a, 0x0d2c, 0x0d30, 0x0d34].map (BitVec.ofNat 32))) ++
      (List.replicate 6 (purePcs ([0x0d38, 0x0d3a, 0x0d3c, 0x0d40, 0x0d42, 0x0d44, 0x0d48, 0x0d4c,
        0x0d4e, 0x0d50].map (BitVec.ofNat 32)))).flatten) ++
      purePcs [0x0d52#32]) = c2SgUpdateDeTr := by
    simp only [c2SgUpdateDeTr, List.append_assoc]
  rw [htr] at hcomp
  have h0i := bv32_idx0_toNat_sg3 op (by omega)
  have h4i := bv32_idx0_toNat_sg3 (op + 4#32) (by omega)
  have h28i := bv32_idx0_toNat_sg3 (op + 28#32) (by omega)
  have hag12 : imemAgreeOutside im1 im2 (op.toNat / 4) (op.toNat / 4 + 8) := by
    rw [him2]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag23 : imemAgreeOutside im2 im3 (op.toNat / 4) (op.toNat / 4 + 8) := by
    rw [him3]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag34 : imemAgreeOutside im3 im4 (op.toNat / 4) (op.toNat / 4 + 8) := by
    rw [him4]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag05 : imemAgreeOutside im0 im5 (op.toNat / 4) (op.toNat / 4 + 8) :=
    (((hag01.trans hag12).trans hag23).trans hag34).trans
      (imemAgreeOutside_mono_sg3 hag45 (by omega) (by omega))
  have hrdF : readWords im5 op 8 =
      sgUpdateDeBv c0.regs.X8 c0.regs.X9 (readWords im0 dp 8) (readWords im0 ep 8) := by
    have hsplit8 : ∀ (im : Imem), readWords im op 8 =
        im.readWord (op.extractLsb' 2 10) ::
        im.readWord ((op + 4#32).extractLsb' 2 10) :: readWords im (op + 8#32) 6 := fun im => by
      simp only [readWords, BitVec.add_assoc]; rfl
    have h0_5 : im5.readWord (op.extractLsb' 2 10) = im3.readWord (op.extractLsb' 2 10) := by
      rw [hag45 _ (Or.inl (by omega)), him4, readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro heq; have := congrArg BitVec.toNat heq; omega
    have h1_5 : im5.readWord ((op + 4#32).extractLsb' 2 10) =
        im4.readWord ((op + 4#32).extractLsb' 2 10) := hag45 _ (Or.inl (by omega))
    have h27_4 : readWords im4 (op + 8#32) 6 =
        (((readWords im1 op 8).drop 2).take 5) ++
          [((c2.regs.X15 <<< 1).ushiftRight 1) |||
            ((((c2.regs.X15 <<< 1).ushiftRight 31) ^^^ 1#32) <<< 31)] := by
      have h46 : readWords im4 (op + 8#32) 6 = readWords im2 (op + 8#32) 6 := by
        rw [him4, readWords_writeWord_ne_sg3 _ _ _ _ 6 (by omega) (by omega) (Or.inl (by omega)),
          him3, readWords_writeWord_ne_sg3 _ _ _ _ 6 (by omega) (by omega) (Or.inl (by omega))]
      have hsplit6 : ∀ (im : Imem), readWords im (op + 8#32) 6 =
          readWords im (op + 8#32) 5 ++ [im.readWord ((op + 28#32).extractLsb' 2 10)] :=
            fun im => by
        simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
      have htake5 : readWords im1 (op + 8#32) 5 = ((readWords im1 op 8).drop 2).take 5 := by
        simp only [readWords, BitVec.add_assoc, List.drop, List.take]; rfl
      rw [h46, hsplit6, him2,
        readWords_writeWord_ne_sg3 _ _ _ _ 5 (by omega) (by omega) (Or.inr (by omega)),
        htake5, readWord_writeWord_ite, beq_self_eq_true]
      simp only [↓reduceIte]
    have hlenP1 : (sgDePass1 c0.regs.X8 c0.regs.X9 (readWords im0 dp 8) (readWords im0 ep 8)
      0#32).1.length = 8 := by
      rw [← hrd1]; simp only [readWords, List.length_cons, List.length_nil]
    rcases hp1 : sgDePass1 c0.regs.X8 c0.regs.X9 (readWords im0 dp 8) (readWords im0 ep 8)
      0#32 with ⟨aRaw, t0⟩
    rw [hp1] at hlenP1 hrd1 hc2_x15 hc2_x5
    match aRaw, hlenP1 with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
      dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some] at hc2_x15 hc2_x5
      have ha0 : im1.readWord (op.extractLsb' 2 10) = a0 := by
        have := congrArg (fun l => l.getD 0 0#32) hrd1; simpa [readWords] using this
      have ha1 : im1.readWord ((op + 4#32).extractLsb' 2 10) = a1 := by
        have := congrArg (fun l => l.getD 1 0#32) hrd1; simpa [readWords] using this
      rw [hsplit8, h0_5, h1_5, hrd5, h27_4, hrd1, him4, him3]
      simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte,
        List.drop, List.take, List.cons_append, List.nil_append, ha0, ha1, hc3_x3, hc3_x5,
        hc2_x15, hc2_x5]
      dsimp only [sgUpdateDeBv]
      rw [hp1]
      dsimp only [sgDeAdd, List.replicate]
      have hz0 : ∀ x : BitVec 32, x.ult 0#32 = false := fun x => by simp [BitVec.ult]
      simp only [BitVec.add_zero, hz0, Bool.false_eq_true, ↓reduceIte]
  have hx1_4 : c4.regs.X1 = c0.regs.X1 := by rw [hc4_x1, hc3_x1, hc2_x1, hc1_x1]
  have hx2_4 : c4.regs.X2 = c0.regs.X2 := by rw [hc4_x2, hc3_x2, hc2_x2, hc1_x2]
  exact ⟨c5, im5, hcomp, hld5, hag05, hrdF, hnt5, hnp5,
    by rw [hc5_pc, hx1_4], by rw [hc5_x1, hx1_4], by rw [hc5_x2, hx2_4],
    by rw [hc5_x10, hc4_x10, hc3_x10]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
