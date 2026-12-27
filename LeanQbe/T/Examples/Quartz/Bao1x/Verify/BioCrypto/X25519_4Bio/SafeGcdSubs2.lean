module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs

/-!
# 4-Core X25519 (`x25519_4bio`): Remaining SafeGCD & Freeze Subroutines

Proves exact `CoreIoExec` specifications for:
- Core 0 `.Linit_p` (`0x0c70 -> ret`) → `p25519Limbs`
- Core 0 `fe_freeze` (`0x0bf4 -> ret`) → `feFreeze8`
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

/-! ## 1. Shared Memory / Pointer Induction Helpers -/

private theorem bv32_add4_toNat (p : BitVec 32) (h : p.toNat + 4 ≤ 0x1000) :
    (p + 4#32).toNat = p.toNat + 4 := by
  rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega

private theorem bv32_idx0_toNat (p : BitVec 32) (h : p.toNat + 4 ≤ 0x1000) :
    (p.extractLsb' 2 10).toNat = p.toNat / 4 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_ofNat_sub1 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have h1 : (0xffffffff#32 : BitVec 32) = -1#32 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem bv32_ofNat_bne0 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat] at this
  have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private theorem bv32_ofNat_beq0_false (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k == 0#32) = false := by
  cases h : (BitVec.ofNat 32 k == 0#32)
  · rfl
  · exfalso
    have heq : BitVec.ofNat 32 k = 0#32 := beq_iff_eq.mp h
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat] at this
    have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private theorem bv32_ofNat_slt0_false (k : Nat) (hlt : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have : (0#32 : BitVec 32).toInt = 0 := rfl
  have hk : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; simp only [show 2 * k < 2 ^ 32 by omega, ↓reduceIte]; omega

private theorem imemAgreeOutside_mono_sg2 {im0 im1 : Imem} {lo hi lo' hi' : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    imemAgreeOutside im0 im1 lo' hi' :=
  fun idx hidx => h idx (by omega)

private theorem readWords_writeWord_ne_sg2 (im : Imem) (idx : BitVec 10) (v : BitVec 32)
    (p : BitVec 32) (n : Nat) (hhi : p.toNat + 4 * n ≤ 0x1000) (hal : p.toNat % 4 = 0)
    (hout : idx.toNat < p.toNat / 4 ∨ p.toNat / 4 + n ≤ idx.toNat) :
    readWords (im.writeWord idx v) p n = readWords im p n := by
  induction n generalizing p with
  | zero => rfl
  | succ m ih =>
    have h4 := bv32_add4_toNat p (by omega)
    have h0 := bv32_idx0_toNat p (by omega)
    simp only [readWords, List.cons.injEq]
    refine ⟨?_, ih (p + 4#32) (by omega) (by omega) (by omega)⟩
    rw [readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro heq; have := congrArg BitVec.toNat heq; omega

private theorem readWords_eq_of_agree_sg2 {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (p : BitVec 32) (n : Nat)
    (hhi : p.toNat + 4 * n ≤ 0x1000) (hal : p.toNat % 4 = 0)
    (hdisj : p.toNat / 4 + n ≤ lo ∨ hi ≤ p.toNat / 4) :
    readWords im1 p n = readWords im0 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ m ih =>
    have h4 := bv32_add4_toNat p (by omega)
    have h0 := bv32_idx0_toNat p (by omega)
    simp only [readWords, List.cons.injEq]
    exact ⟨hag _ (by omega), ih (p + 4#32) (by omega) (by omega) (by omega)⟩

private theorem readWords_writeWord_single (im0 : Imem) (p : BitVec 32) (v : BitVec 32) :
    readWords (im0.writeWord (p.extractLsb' 2 10) v) p 1 = [v] := by
  simp only [readWords, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

/-! ## 2. Core 0 `.Linit_p` (`0x0c70 -> ret`) -/

private noncomputable def c0InitPHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c70, .imm .addi .x13 .x0 (-19), 2), (0x0c72, .sw .x13 .x2 64, 2),
   (0x0c74, .imm .addi .x10 .x2 68, 2), (0x0c76, .imm .addi .x11 .x0 6, 2),
   (0x0c78, .imm .addi .x13 .x0 (-1), 2)]

private noncomputable def c0InitPLoopOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c7a, .sw .x13 .x10 0, 2), (0x0c7c, .imm .addi .x10 .x10 4, 2),
   (0x0c7e, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c0InitPTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c82, .imm .srli .x13 .x13 1, 2), (0x0c84, .sw .x13 .x2 92, 2)]

private theorem c0InitP_dec :
    decodeSLBlock4 0 0x0c70 5 = some c0InitPHeadOps ∧
    decodeSLBlock4 0 0x0c7a 3 = some c0InitPLoopOps ∧
    checkBranch4At 0 0x0c80 1 .x11 .x0 (-6) 2 = true ∧
    decodeSLBlock4 0 0x0c82 2 = some c0InitPTailOps ∧
    checkJalr4At 0 0x0c86 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem c0InitPLoop_exec (k : Nat) (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c7a#32) (hx11 : c0.regs.X11 = BitVec.ofNat 32 k)
    (hx13 : c0.regs.X13 = 0xffffffff#32)
    (hpLo : coreStackBase 0 ≤ c0.regs.X10.toNat)
    (hpHi : c0.regs.X10.toNat + 4 * k ≤ 0x1000) (hpAl : c0.regs.X10.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (List.replicate k (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32])).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + k) ∧
      readWords im1 c0.regs.X10 k = List.replicate k 0xffffffff#32 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0c82#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X13 = 0xffffffff#32 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have hstep : ∃ (cA : BioCoreState) (imA : Imem),
        CoreIoExec 0 (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32])
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = imA) ∧
        imA = im0.writeWord (c0.regs.X10.extractLsb' 2 10) c0.regs.X13 ∧
        coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = (if (c0.regs.X11 + 0xffffffff#32 != 0#32) then 0x0c7a#32 else 0x0c82#32) ∧
        cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧
        cA.regs.X10 = c0.regs.X10 + 4#32 ∧ cA.regs.X11 = c0.regs.X11 + 0xffffffff#32 ∧
        cA.regs.X13 = c0.regs.X13 := by
      have hp0 : isCoreStackAddr 0 c0.regs.X10 := ⟨hpLo, by omega, hpAl⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hp0 ⊢; subst tr; subst pw; subst pc'
      have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      let c0' : BioCoreState :=
        ⟨0x0c7a#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have h1 := coreIoExec_of_slBlock4 0 3 0x0c7a c0InitPLoopOps c0' im0 [] c0InitP_dec.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0InitPLoopOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
          rw [h0', BitVec.add_zero]; exact ⟨hp0, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c0InitPLoopOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at h1
      rcases h1 with ⟨hex1, hld1, _, _, _⟩
      simp only [h0', h4', hm1, BitVec.add_zero] at hex1 hld1
      let imA := im0.writeWord (x10.extractLsb' 2 10) x13
      let cMid : BioCoreState :=
        ⟨0x0c80#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 + 4#32, x11 + 0xffffffff#32,
          x12, x13, x14, x15⟩, gm, em, false, none⟩
      have hexBr := coreIoExec_branch4_tgt 0 0x0c80 1 .x11 .x0 (-6) 2 0x0c7a#32 0x0c82#32 cMid imA
        c0InitP_dec.2.2.1 (by decide) rfl hld1 rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cMid] at hexBr
      have hc := hex1.trans hexBr
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨{ cMid with pc := (if (x11 + 0xffffffff#32 != 0#32) then 0x0c7a#32 else 0x0c82#32) },
        imA, hc, rfl, hld1, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
    rcases hstep with ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10,
      hcA_x11, hcA_x13⟩
    rw [hx13] at himA hcA_x13
    rw [hx11, bv32_ofNat_sub1 (m + 1) (by omega) (by omega)] at hcA_pc hcA_x11
    have h0i := bv32_idx0_toNat c0.regs.X10 (by omega)
    have hagA : imemAgreeOutside im0 imA (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + (m +
      1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, show (BitVec.ofNat 32 0 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hcA_pc
      simp only [List.replicate, List.flatten]
      refine ⟨cA, imA, hexA, hldA, hagA, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x13⟩
      rw [himA]; exact readWords_writeWord_single im0 c0.regs.X10 0xffffffff#32
    | succ m' =>
      have hne : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne0 (m' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at hcA_pc hcA_x11
      have h4 := bv32_add4_toNat c0.regs.X10 (by omega)
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x11 hcA_x13
        (by rw [hcA_x10, h4]; omega) (by rw [hcA_x10, h4]; omega) (by rw [hcA_x10, h4]; omega) with
        ⟨cF, imF, hexR, hldF, hagR, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x13⟩
      rw [hcA_x10] at hagR hrdF
      have hagF : imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4)
          (c0.regs.X10.toNat / 4 + (m' + 2)) :=
        hagA.trans (imemAgreeOutside_mono_sg2 hagR (by omega) (by omega))
      have h0F : imF.readWord (c0.regs.X10.extractLsb' 2 10) = 0xffffffff#32 := by
        rw [hagR _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32]) =
          (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32]) ::
          List.replicate (m' + 1) (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32]) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hagF, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], hcF_x13⟩
      rw [readWords, h0F, hrdF]; rfl

public section

/-- **Core 0 `.Linit_p` (`0x0c70 -> ret`, writes `p25519Limbs` to `sp + 64..92`, Zero-Kraken-TCB).**
    -/
theorem init_p_c0_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c70#32)
    (hspLo : coreStackBase 0 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 96 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 c0InitPTr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 16) (c0.regs.X2.toNat / 4 + 24) ∧
      readWords im1 (c0.regs.X2 + 64#32) 8 = p25519Limbs ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 := by
  have h64 : isCoreStackAddr 0 (c0.regs.X2 + 64#32) := by
    have h := bv32_add4_toNat c0.regs.X2 (by omega)
    have hto : (c0.regs.X2 + 64#32).toNat = c0.regs.X2.toNat + 64 := by
      rw [BitVec.toNat_add]; have : (64#32 : BitVec 32).toNat = 64 := rfl; omega
    exact ⟨by omega, by omega, by omega⟩
  have h92 : isCoreStackAddr 0 (c0.regs.X2 + 92#32) := by
    have hto : (c0.regs.X2 + 92#32).toNat = c0.regs.X2.toNat + 92 := by
      rw [BitVec.toNat_add]; have : (92#32 : BitVec 32).toNat = 92 := rfl; omega
    exact ⟨by omega, by omega, by omega⟩
  have h64Nat : (c0.regs.X2 + 64#32).toNat = c0.regs.X2.toNat + 64 := by
    rw [BitVec.toNat_add]; have : (64#32 : BitVec 32).toNat = 64 := rfl; omega
  have h68Nat : (c0.regs.X2 + 68#32).toNat = c0.regs.X2.toNat + 68 := by
    rw [BitVec.toNat_add]; have : (68#32 : BitVec 32).toNat = 68 := rfl; omega
  have h92Nat : (c0.regs.X2 + 92#32).toNat = c0.regs.X2.toNat + 92 := by
    rw [BitVec.toNat_add]; have : (92#32 : BitVec 32).toNat = 92 := rfl; omega
  have hhead : ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (purePcs [0x0c70#32, 0x0c72#32, 0x0c74#32, 0x0c76#32, 0x0c78#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + 64#32).extractLsb' 2 10) 0xffffffed#32 ∧
      coreImemLoaded 0 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0c7a#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X2 + 68#32 ∧ c1.regs.X11 = 6#32 ∧ c1.regs.X13 = 0xffffffff#32 := by
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc h64 ⊢; subst tr; subst pw; subst pc'
    have hm19 : (-19 : Int64).toBitVec.setWidth 32 = 0xffffffed#32 := by decide
    have h64' : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
    have h68' : (68 : Int64).toBitVec.setWidth 32 = 68#32 := by decide
    have h6' : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    let c0' : BioCoreState :=
      ⟨0x0c70#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 0 5 0x0c70 c0InitPHeadOps c0' im0 [] c0InitP_dec.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0InitPHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        rw [h64']; exact ⟨trivial, h64, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0InitPHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hx
    rcases hx with ⟨hex, hld, _, _, _⟩
    simp only [hm19, h64', h68', h6', hm1, BitVec.zero_add] at hex hld
    exact ⟨_, _, hex, rfl, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hhead with ⟨c1, im1, hex0, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10,
    hc1_x11, hc1_x13⟩
  rcases c0InitPLoop_exec 6 (by decide) (by decide) c1 im1 hld1 hnt1 hnp1 hc1_pc hc1_x11 hc1_x13
    (by rw [hc1_x10, h68Nat]; omega) (by rw [hc1_x10, h68Nat]; omega)
    (by rw [hc1_x10, h68Nat]; omega) with
    ⟨c2, im2, hex1, hld2, hag12, hrd2, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x13⟩
  rw [hc1_x10, h68Nat] at hag12
  rw [hc1_x10] at hrd2
  have htail : ∃ (c3 : BioCoreState) (im3 : Imem),
      CoreIoExec 0 (purePcs [0x0c82#32, 0x0c84#32, 0x0c86#32])
        (fun c im => c = c2 ∧ im = im2) (fun c im => c = c3 ∧ im = im3) ∧
      im3 = im2.writeWord ((c2.regs.X2 + 92#32).extractLsb' 2 10) 0x7fffffff#32 ∧
      coreImemLoaded 0 im3 ∧ c3.trapped = false ∧ c3.pendingWb = none ∧
      c3.pc = (c2.regs.X1 &&& ~~~1#32) ∧ c3.regs.X1 = c2.regs.X1 ∧ c3.regs.X2 = c2.regs.X2 := by
    have h92' : isCoreStackAddr 0 (c2.regs.X2 + 92#32) := by rw [hc2_x2, hc1_x2]; exact h92
    rcases c2 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt2 hnp2 hc2_pc hc2_x13 h92' ⊢; subst tr; subst pw; subst pc'
    have h92i : (92 : Int64).toBitVec.setWidth 32 = 92#32 := by decide
    let c2' : BioCoreState :=
      ⟨0x0c82#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hT := coreIoExec_of_slBlock4 0 2 0x0c82 c0InitPTailOps c2' im2 [] c0InitP_dec.2.2.2.1
      hld2 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0InitPTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c2']
        rw [h92i]; exact ⟨trivial, h92', trivial⟩)
    dsimp only [evalSLBlock4, c0InitPTailOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2'] at hT
    rcases hT with ⟨hexT, hldT, _, _, _⟩
    simp only [h92i] at hexT hldT
    let im3 := im2.writeWord ((x2 + 92#32).extractLsb' 2 10) (x13.ushiftRight 1)
    let cMid : BioCoreState :=
      ⟨0x0c86#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13.ushiftRight 1, x14, x15⟩,
       gm, em, false, none⟩
    have hexR := coreIoExec_jalr4 0 0x0c86 .x1 cMid im3 c0InitP_dec.2.2.2.2 hldT rfl rfl rfl
    dsimp only [getSReg, BioRegs.get, cMid] at hexR
    have hc := hexT.trans hexR
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨_, im3, hc, by dsimp only [im3]; rw [hc2_x13]; rfl, hldT, rfl, rfl, rfl, rfl, rfl⟩
  rcases htail with ⟨c3, im3, hex2, him3, hld3, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2⟩
  rw [hc2_x2, hc1_x2] at him3
  have h64i := bv32_idx0_toNat (c0.regs.X2 + 64#32) (by omega)
  have h92i := bv32_idx0_toNat (c0.regs.X2 + 92#32) (by omega)
  have hag01 : imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4 + 16) (c0.regs.X2.toNat / 4 +
    24) := by
    rw [him1]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag23 : imemAgreeOutside im2 im3 (c0.regs.X2.toNat / 4 + 16) (c0.regs.X2.toNat / 4 +
    24) := by
    rw [him3]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 := (hag01.trans (imemAgreeOutside_mono_sg2 hag12 (by omega) (by omega))).trans hag23
  have hcomp := (hex0.trans hex1).trans hex2
  have htr : ((purePcs [0x0c70#32, 0x0c72#32, 0x0c74#32, 0x0c76#32, 0x0c78#32] ++
      (List.replicate 6 (purePcs [0x0c7a#32, 0x0c7c#32, 0x0c7e#32, 0x0c80#32])).flatten) ++
      purePcs [0x0c82#32, 0x0c84#32, 0x0c86#32]) = c0InitPTr := by
    simp only [c0InitPTr, List.append_assoc]
  rw [htr] at hcomp
  have hrd : readWords im3 (c0.regs.X2 + 64#32) 8 = p25519Limbs := by
    have h0 : im3.readWord ((c0.regs.X2 + 64#32).extractLsb' 2 10) = 0xffffffed#32 := by
      rw [him3, readWord_writeWord_ite, beq_false_of_ne]
      · rw [hag12 _ (Or.inl (by omega)), him1, readWord_writeWord_ite, beq_self_eq_true]; rfl
      · intro heq; have := congrArg BitVec.toNat heq; omega
    have h16 : readWords im3 (c0.regs.X2 + 68#32) 6 = List.replicate 6 0xffffffff#32 := by
      rw [him3, readWords_writeWord_ne_sg2 _ _ _ _ 6 (by omega) (by omega) (Or.inr (by omega)),
        hrd2]
    have h7 : im3.readWord ((c0.regs.X2 + 92#32).extractLsb' 2 10) = 0x7fffffff#32 := by
      rw [him3, readWord_writeWord_ite, beq_self_eq_true]; rfl
    have heq68 : c0.regs.X2 + 64#32 + 4#32 = c0.regs.X2 + 68#32 := by rw [BitVec.add_assoc]; rfl
    have hsplit : ∀ (im : Imem) (p : BitVec 32),
        readWords im p 8 =
          im.readWord (p.extractLsb' 2 10) ::
          (readWords im (p + 4#32) 6 ++ [im.readWord ((p + 28#32).extractLsb' 2 10)]) := by
      intro im p; simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
    rw [hsplit, h0, heq68, h16, show c0.regs.X2 + 64#32 + 28#32 = c0.regs.X2 + 92#32 by
      rw [BitVec.add_assoc]; rfl, h7]
    rfl
  refine ⟨c3, im3, hcomp, hld3, hag03, hrd, hnt3, hnp3,
    by rw [hc3_pc, hc2_x1, hc1_x1], by rw [hc3_x1, hc2_x1, hc1_x1], by rw [hc3_x2, hc2_x2, hc1_x2]⟩

end

/-! ## 3. Core 0 `fe_freeze` (`0x0bf4 -> ret`) -/

private noncomputable def c0FrzHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0bf4, .lw .x15 .x10 28, 4), (0x0bf8, .imm .srli .x5 .x15 31, 4),
   (0x0bfc, .imm .slli .x15 .x15 1, 2), (0x0bfe, .imm .srli .x15 .x15 1, 2),
   (0x0c00, .imm .addi .x13 .x0 19, 4), (0x0c04, .bin .mul .x5 .x5 .x13, 4),
   (0x0c08, .bin .add .x8 .x0 .x10, 2), (0x0c0a, .imm .addi .x12 .x0 7, 2)]

private noncomputable def c0FrzLp1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0c0c, .lw .x13 .x8 0, 2), (0x0c0e, .bin .add .x13 .x13 .x5, 2),
   (0x0c10, .bin .sltu .x5 .x13 .x5, 4), (0x0c14, .sw .x13 .x8 0, 2),
   (0x0c16, .imm .addi .x8 .x8 4, 2), (0x0c18, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0FrzMid1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0c1c, .bin .add .x15 .x15 .x5, 2), (0x0c1e, .sw .x15 .x8 0, 2),
   (0x0c20, .imm .addi .x2 .x2 (-32), 2), (0x0c22, .imm .addi .x5 .x0 19, 2),
   (0x0c24, .bin .add .x8 .x0 .x10, 2), (0x0c26, .bin .add .x9 .x0 .x2, 2),
   (0x0c28, .imm .addi .x12 .x0 8, 4)]

private noncomputable def c0FrzLp2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0c2c, .lw .x13 .x8 0, 4), (0x0c30, .bin .add .x14 .x13 .x5, 4),
   (0x0c34, .bin .sltu .x5 .x14 .x5, 4), (0x0c38, .sw .x14 .x9 0, 2),
   (0x0c3a, .imm .addi .x8 .x8 4, 2), (0x0c3c, .imm .addi .x9 .x9 4, 2),
   (0x0c3e, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0FrzMid2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0c42, .nop, 2), (0x0c44, .imm .srai .x5 .x14 31, 4),
   (0x0c48, .imm .slli .x14 .x14 1, 2), (0x0c4a, .imm .srli .x14 .x14 1, 2),
   (0x0c4c, .sw .x14 .x9 (-4), 4), (0x0c50, .bin .add .x8 .x0 .x10, 2),
   (0x0c52, .bin .add .x9 .x0 .x2, 2), (0x0c54, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0FrzLp3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0c56, .lw .x13 .x8 0, 2), (0x0c58, .lw .x14 .x9 0, 2),
   (0x0c5a, .bin .xor .x14 .x14 .x13, 2), (0x0c5c, .bin .and .x14 .x14 .x5, 4),
   (0x0c60, .bin .xor .x13 .x13 .x14, 2), (0x0c62, .sw .x13 .x8 0, 2),
   (0x0c64, .imm .addi .x8 .x8 4, 2), (0x0c66, .imm .addi .x9 .x9 4, 2),
   (0x0c68, .imm .addi .x12 .x12 (-1), 2)]

private theorem c0Frz_dec :
    decodeSLBlock4 0 0x0bf4 8 = some c0FrzHeadOps ∧
    decodeSLBlock4 0 0x0c0c 6 = some c0FrzLp1Ops ∧
    checkBranch4At 0 0x0c1a 1 .x12 .x0 (-14) 2 = true ∧
    decodeSLBlock4 0 0x0c1c 7 = some c0FrzMid1Ops ∧
    decodeSLBlock4 0 0x0c2c 7 = some c0FrzLp2Ops ∧
    checkBranch4At 0 0x0c40 1 .x12 .x0 (-20) 2 = true ∧
    decodeSLBlock4 0 0x0c42 8 = some c0FrzMid2Ops ∧
    decodeSLBlock4 0 0x0c56 9 = some c0FrzLp3Ops ∧
    checkBranch4At 0 0x0c6a 1 .x12 .x0 (-20) 2 = true ∧
    decodeSLBlock4 0 0x0c6c 1 = some [(0x0c6c, .imm .addi .x2 .x2 32, 2)] ∧
    checkJalr4At 0 0x0c6e .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0FrzLp1_exec (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c0c#32) (hx12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hpLo : coreStackBase 0 ≤ c0.regs.X8.toNat)
    (hpHi : c0.regs.X8.toNat + 4 * k ≤ 0x1000) (hpAl : c0.regs.X8.toNat % 4 = 0) :
    let fp := freezePass1 (readWords im0 c0.regs.X8 k) c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (List.replicate k (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18,
        0x0c1a].map (BitVec.ofNat 32)))).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X8.toNat / 4) (c0.regs.X8.toNat / 4 + k) ∧
      readWords im1 c0.regs.X8 k = fp.1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0c1c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X15 = c0.regs.X15 ∧ c1.regs.X8 = c0.regs.X8 + BitVec.ofNat 32 (4 * k) ∧
      c1.regs.X5 = fp.2 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have hstep : ∃ (cA : BioCoreState) (imA : Imem),
        CoreIoExec 0 (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18, 0x0c1a].map
          (BitVec.ofNat 32)))
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = imA) ∧
        imA = im0.writeWord (c0.regs.X8.extractLsb' 2 10)
          (im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5) ∧
        coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = (if (c0.regs.X12 + 0xffffffff#32 != 0#32) then 0x0c0c#32 else 0x0c1c#32) ∧
        cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧ cA.regs.X10 = c0.regs.X10 ∧
        cA.regs.X15 = c0.regs.X15 ∧ cA.regs.X8 = c0.regs.X8 + 4#32 ∧
        cA.regs.X12 = c0.regs.X12 + 0xffffffff#32 ∧
        cA.regs.X5 = (if (im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5).ult c0.regs.X5
          then 1#32 else 0#32) := by
      have hp0 : isCoreStackAddr 0 c0.regs.X8 := ⟨hpLo, by omega, hpAl⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hp0 ⊢; subst tr; subst pw; subst pc'
      have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      let c0' : BioCoreState :=
        ⟨0x0c0c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have h1 := coreIoExec_of_slBlock4 0 6 0x0c0c c0FrzLp1Ops c0' im0 [] c0Frz_dec.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0FrzLp1Ops, Mini4Pre, execMini4, evalBinOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          simp only [h0', BitVec.add_zero]
          exact ⟨⟨hp0.2.1, hp0.2.2⟩, trivial, trivial, hp0, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c0FrzLp1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at h1
      rcases h1 with ⟨hex1, hld1, _, _, _⟩
      simp only [h0', h4', hm1, BitVec.add_zero] at hex1 hld1
      let s := im0.readWord (x8.extractLsb' 2 10) + x5
      let imA := im0.writeWord (x8.extractLsb' 2 10) s
      let cMid : BioCoreState :=
        ⟨0x0c1a#32, ⟨x1, x2, x3, x4, if s.ult x5 then 1#32 else 0#32, x6, x7, x8 + 4#32, x9,
          x10, x11, x12 + 0xffffffff#32, s, x14, x15⟩, gm, em, false, none⟩
      have hexBr := coreIoExec_branch4_tgt 0 0x0c1a 1 .x12 .x0 (-14) 2 0x0c0c#32 0x0c1c#32 cMid imA
        c0Frz_dec.2.2.1 (by decide) rfl hld1 rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cMid] at hexBr
      have hc := hex1.trans hexBr
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨{ cMid with pc := (if (x12 + 0xffffffff#32 != 0#32) then 0x0c0c#32 else 0x0c1c#32) },
        imA, hc, rfl, hld1, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
    rcases hstep with ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10,
      hcA_x15, hcA_x8, hcA_x12, hcA_x5⟩
    rw [hx12, bv32_ofNat_sub1 (m + 1) (by omega) (by omega)] at hcA_pc hcA_x12
    have h0i := bv32_idx0_toNat c0.regs.X8 (by omega)
    have hagA : imemAgreeOutside im0 imA (c0.regs.X8.toNat / 4) (c0.regs.X8.toNat / 4 + (m +
      1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, show (BitVec.ofNat 32 0 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hcA_pc
      simp only [List.replicate, List.flatten, readWords, freezePass1]
      refine ⟨cA, imA, hexA, hldA, hagA, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10, hcA_x15,
        hcA_x8, hcA_x5⟩
      rw [himA]; exact readWords_writeWord_single im0 c0.regs.X8 _
    | succ m' =>
      have hne : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne0 (m' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at hcA_pc hcA_x12
      have h4 := bv32_add4_toNat c0.regs.X8 (by omega)
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x12
        (by rw [hcA_x8, h4]; omega) (by rw [hcA_x8, h4]; omega) (by rw [hcA_x8, h4]; omega) with
        ⟨cF, imF, hexR, hldF, hagR, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x10, hcF_x15,
         hcF_x8, hcF_x5⟩
      rw [hcA_x8] at hagR hrdF hcF_x8 hcF_x5
      have htailEq : readWords imA (c0.regs.X8 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X8 + 4#32) (m' + 1) := by
        rw [himA]; exact readWords_writeWord_ne_sg2 _ _ _ _ (m' + 1) (by omega) (by omega)
          (Or.inl (by omega))
      rw [htailEq, hcA_x5] at hrdF hcF_x5
      have hagF := hagA.trans (imemAgreeOutside_mono_sg2 hagR (by omega) (by omega))
      have h0F : imF.readWord (c0.regs.X8.extractLsb' 2 10) =
          im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5 := by
        rw [hagR _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18,
          0x0c1a].map (BitVec.ofNat 32))) =
          (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18,
            0x0c1a].map (BitVec.ofNat 32))) ::
          List.replicate (m' + 1) (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18,
          0x0c1a].map (BitVec.ofNat 32))) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hagF, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], by rw [hcF_x10, hcA_x10],
        by rw [hcF_x15, hcA_x15], ?_, ?_⟩
      · rw [show readWords imF c0.regs.X8 (m' + 2) =
            imF.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords imF (c0.regs.X8 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X8 (m' + 2) =
            im0.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords im0 (c0.regs.X8 + 4#32) (m' +
              1) from rfl,
          h0F, hrdF]; rfl
      · rw [hcF_x8, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
      · rw [show readWords im0 c0.regs.X8 (m' + 2) =
            im0.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords im0 (c0.regs.X8 + 4#32) (m' +
              1) from rfl,
          hcF_x5]; rfl

private theorem c0FrzLp2_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c2c#32) (hx12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hsHi : c0.regs.X8.toNat + 4 * k ≤ 0x1000) (hsAl : c0.regs.X8.toNat % 4 = 0)
    (hdLo : coreStackBase 0 ≤ c0.regs.X9.toNat)
    (hdHi : c0.regs.X9.toNat + 4 * k ≤ 0x1000) (hdAl : c0.regs.X9.toNat % 4 = 0)
    (hdisj : c0.regs.X9.toNat / 4 + k ≤ c0.regs.X8.toNat / 4 ∨
      c0.regs.X8.toNat / 4 + k ≤ c0.regs.X9.toNat / 4) :
    let fp := freezePass1 (readWords im0 c0.regs.X8 k) c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (List.replicate k (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c,
        0x0c3e, 0x0c40].map (BitVec.ofNat 32)))).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X9.toNat / 4) (c0.regs.X9.toNat / 4 + k) ∧
      readWords im1 c0.regs.X9 k = fp.1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0c42#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X9 = c0.regs.X9 + BitVec.ofNat 32 (4 * k) ∧
      c1.regs.X14 = fp.1.getD (k - 1) 0#32 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have hstep : ∃ (cA : BioCoreState) (imA : Imem),
        CoreIoExec 0 (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c, 0x0c3e, 0x0c40].map
          (BitVec.ofNat 32)))
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = imA) ∧
        imA = im0.writeWord (c0.regs.X9.extractLsb' 2 10)
          (im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5) ∧
        coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = (if (c0.regs.X12 + 0xffffffff#32 != 0#32) then 0x0c2c#32 else 0x0c42#32) ∧
        cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧ cA.regs.X10 = c0.regs.X10 ∧
        cA.regs.X8 = c0.regs.X8 + 4#32 ∧ cA.regs.X9 = c0.regs.X9 + 4#32 ∧
        cA.regs.X12 = c0.regs.X12 + 0xffffffff#32 ∧
        cA.regs.X14 = im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5 ∧
        cA.regs.X5 = (if (im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5).ult c0.regs.X5
          then 1#32 else 0#32) := by
      have hs0 : isLocalWordAddr c0.regs.X8 := ⟨by omega, hsAl⟩
      have hd0 : isCoreStackAddr 0 c0.regs.X9 := ⟨hdLo, by omega, hdAl⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hs0 hd0 ⊢; subst tr; subst pw; subst pc'
      have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      let c0' : BioCoreState :=
        ⟨0x0c2c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have h1 := coreIoExec_of_slBlock4 0 7 0x0c2c c0FrzLp2Ops c0' im0 [] c0Frz_dec.2.2.2.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0FrzLp2Ops, Mini4Pre, execMini4, evalBinOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          simp only [h0', BitVec.add_zero]
          exact ⟨hs0, trivial, trivial, hd0, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c0FrzLp2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at h1
      rcases h1 with ⟨hex1, hld1, _, _, _⟩
      simp only [h0', h4', hm1, BitVec.add_zero] at hex1 hld1
      let s := im0.readWord (x8.extractLsb' 2 10) + x5
      let imA := im0.writeWord (x9.extractLsb' 2 10) s
      let cMid : BioCoreState :=
        ⟨0x0c40#32, ⟨x1, x2, x3, x4, if s.ult x5 then 1#32 else 0#32, x6, x7, x8 + 4#32,
          x9 + 4#32, x10, x11, x12 + 0xffffffff#32, im0.readWord (x8.extractLsb' 2 10), s, x15⟩,
         gm, em, false, none⟩
      have hexBr := coreIoExec_branch4_tgt 0 0x0c40 1 .x12 .x0 (-20) 2 0x0c2c#32 0x0c42#32 cMid imA
        c0Frz_dec.2.2.2.2.2.1 (by decide) rfl hld1 rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cMid] at hexBr
      have hc := hex1.trans hexBr
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨{ cMid with pc := (if (x12 + 0xffffffff#32 != 0#32) then 0x0c2c#32 else 0x0c42#32) },
        imA, hc, rfl, hld1, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
    rcases hstep with ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10,
      hcA_x8, hcA_x9, hcA_x12, hcA_x14, hcA_x5⟩
    rw [hx12, bv32_ofNat_sub1 (m + 1) (by omega) (by omega)] at hcA_pc hcA_x12
    have h0i := bv32_idx0_toNat c0.regs.X9 (by omega)
    have hagA : imemAgreeOutside im0 imA (c0.regs.X9.toNat / 4) (c0.regs.X9.toNat / 4 + (m +
      1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, show (BitVec.ofNat 32 0 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hcA_pc
      simp only [List.replicate, List.flatten, readWords, freezePass1, List.getD]
      refine ⟨cA, imA, hexA, hldA, hagA, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10,
        hcA_x9, hcA_x14⟩
      rw [himA]; exact readWords_writeWord_single im0 c0.regs.X9 _
    | succ m' =>
      have hne : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne0 (m' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at hcA_pc hcA_x12
      have h4s := bv32_add4_toNat c0.regs.X8 (by omega)
      have h4d := bv32_add4_toNat c0.regs.X9 (by omega)
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x12
        (by rw [hcA_x8, h4s]; omega) (by rw [hcA_x8, h4s]; omega)
        (by rw [hcA_x9, h4d]; omega) (by rw [hcA_x9, h4d]; omega) (by rw [hcA_x9, h4d]; omega)
        (by rw [hcA_x8, hcA_x9, h4s, h4d]; omega) with
        ⟨cF, imF, hexR, hldF, hagR, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x10, hcF_x9,
          hcF_x14⟩
      rw [hcA_x9] at hagR hrdF hcF_x9; rw [hcA_x8] at hrdF hcF_x14
      have hsrcEq : readWords imA (c0.regs.X8 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X8 + 4#32) (m' + 1) := by
        rw [himA]; exact readWords_writeWord_ne_sg2 _ _ _ _ (m' + 1) (by omega) (by omega)
          (by omega)
      rw [hsrcEq, hcA_x5] at hrdF hcF_x14
      have hagF := hagA.trans (imemAgreeOutside_mono_sg2 hagR (by omega) (by omega))
      have h0F : imF.readWord (c0.regs.X9.extractLsb' 2 10) =
          im0.readWord (c0.regs.X8.extractLsb' 2 10) + c0.regs.X5 := by
        rw [hagR _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c,
          0x0c3e, 0x0c40].map (BitVec.ofNat 32))) =
          (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c, 0x0c3e, 0x0c40].map
            (BitVec.ofNat 32))) ::
          List.replicate (m' + 1) (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c,
          0x0c3e, 0x0c40].map (BitVec.ofNat 32))) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hagF, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], by rw [hcF_x10, hcA_x10], ?_, ?_⟩
      · rw [show readWords imF c0.regs.X9 (m' + 2) =
            imF.readWord (c0.regs.X9.extractLsb' 2 10) :: readWords imF (c0.regs.X9 + 4#32) (m' +
              1) from rfl,
          show readWords im0 c0.regs.X8 (m' + 2) =
            im0.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords im0 (c0.regs.X8 + 4#32) (m' +
              1) from rfl,
          h0F, hrdF]; rfl
      · rw [hcF_x9, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
      · rw [show readWords im0 c0.regs.X8 (m' + 2) =
            im0.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords im0 (c0.regs.X8 + 4#32) (m' +
              1) from rfl]
        exact hcF_x14

private theorem c0FrzLp3_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c56#32) (hx12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hdLo : coreStackBase 0 ≤ c0.regs.X8.toNat)
    (hdHi : c0.regs.X8.toNat + 4 * k ≤ 0x1000) (hdAl : c0.regs.X8.toNat % 4 = 0)
    (hsHi : c0.regs.X9.toNat + 4 * k ≤ 0x1000) (hsAl : c0.regs.X9.toNat % 4 = 0)
    (hdisj : c0.regs.X9.toNat / 4 + k ≤ c0.regs.X8.toNat / 4 ∨
      c0.regs.X8.toNat / 4 + k ≤ c0.regs.X9.toNat / 4) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 (List.replicate k (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62,
        0x0c64, 0x0c66, 0x0c68, 0x0c6a].map (BitVec.ofNat 32)))).flatten
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X8.toNat / 4) (c0.regs.X8.toNat / 4 + k) ∧
      readWords im1 c0.regs.X8 k =
        List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& c0.regs.X5))
          (readWords im0 c0.regs.X8 k) (readWords im0 c0.regs.X9 k) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0c6c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have hstep : ∃ (cA : BioCoreState) (imA : Imem),
        CoreIoExec 0 (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62, 0x0c64, 0x0c66,
          0x0c68, 0x0c6a].map (BitVec.ofNat 32)))
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = cA ∧ im = imA) ∧
        imA = im0.writeWord (c0.regs.X8.extractLsb' 2 10)
          (im0.readWord (c0.regs.X8.extractLsb' 2 10) ^^^
            ((im0.readWord (c0.regs.X9.extractLsb' 2 10) ^^^
              im0.readWord (c0.regs.X8.extractLsb' 2 10)) &&& c0.regs.X5)) ∧
        coreImemLoaded 0 imA ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        cA.pc = (if (c0.regs.X12 + 0xffffffff#32 != 0#32) then 0x0c56#32 else 0x0c6c#32) ∧
        cA.regs.X1 = c0.regs.X1 ∧ cA.regs.X2 = c0.regs.X2 ∧ cA.regs.X5 = c0.regs.X5 ∧
        cA.regs.X10 = c0.regs.X10 ∧ cA.regs.X8 = c0.regs.X8 + 4#32 ∧
        cA.regs.X9 = c0.regs.X9 + 4#32 ∧ cA.regs.X12 = c0.regs.X12 + 0xffffffff#32 := by
      have hd0 : isCoreStackAddr 0 c0.regs.X8 := ⟨hdLo, by omega, hdAl⟩
      have hs0 : isLocalWordAddr c0.regs.X9 := ⟨by omega, hsAl⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hd0 hs0 ⊢; subst tr; subst pw; subst pc'
      have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
      let c0' : BioCoreState :=
        ⟨0x0c56#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have h1 := coreIoExec_of_slBlock4 0 9 0x0c56 c0FrzLp3Ops c0' im0 [] c0Frz_dec.2.2.2.2.2.2.2.1
        hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0FrzLp3Ops, Mini4Pre, execMini4, evalBinOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          simp only [h0', BitVec.add_zero]
          exact ⟨⟨hd0.2.1, hd0.2.2⟩, hs0, trivial, trivial, trivial, hd0, trivial, trivial, trivial,
            trivial⟩)
      dsimp only [evalSLBlock4, c0FrzLp3Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at h1
      rcases h1 with ⟨hex1, hld1, _, _, _⟩
      simp only [h0', h4', hm1, BitVec.add_zero] at hex1 hld1
      let a := im0.readWord (x8.extractLsb' 2 10)
      let b := im0.readWord (x9.extractLsb' 2 10)
      let v := a ^^^ ((b ^^^ a) &&& x5)
      let imA := im0.writeWord (x8.extractLsb' 2 10) v
      let cMid : BioCoreState :=
        ⟨0x0c6a#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8 + 4#32, x9 + 4#32, x10, x11,
          x12 + 0xffffffff#32, v, (b ^^^ a) &&& x5, x15⟩, gm, em, false, none⟩
      have hexBr := coreIoExec_branch4_tgt 0 0x0c6a 1 .x12 .x0 (-20) 2 0x0c56#32 0x0c6c#32 cMid imA
        c0Frz_dec.2.2.2.2.2.2.2.2.1 (by decide) rfl hld1 rfl rfl rfl
      dsimp only [getSReg, BioRegs.get, cMid] at hexBr
      have hc := hex1.trans hexBr
      simp only [List.cons_append, List.nil_append] at hc
      refine ⟨{ cMid with pc := (if (x12 + 0xffffffff#32 != 0#32) then 0x0c56#32 else 0x0c6c#32) },
        imA, hc, rfl, hld1, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
    rcases hstep with ⟨cA, imA, hexA, himA, hldA, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x5,
      hcA_x10, hcA_x8, hcA_x9, hcA_x12⟩
    rw [hx12, bv32_ofNat_sub1 (m + 1) (by omega) (by omega)] at hcA_pc hcA_x12
    have h0i := bv32_idx0_toNat c0.regs.X8 (by omega)
    have hagA : imemAgreeOutside im0 imA (c0.regs.X8.toNat / 4) (c0.regs.X8.toNat / 4 + (m +
      1)) := by
      rw [himA]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, show (BitVec.ofNat 32 0 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hcA_pc
      simp only [List.replicate, List.flatten, readWords, List.zipWith]
      refine ⟨cA, imA, hexA, hldA, hagA, ?_, hntA, hnpA, hcA_pc, hcA_x1, hcA_x2, hcA_x10⟩
      rw [himA]; exact readWords_writeWord_single im0 c0.regs.X8 _
    | succ m' =>
      have hne : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne0 (m' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at hcA_pc hcA_x12
      have h4d := bv32_add4_toNat c0.regs.X8 (by omega)
      have h4s := bv32_add4_toNat c0.regs.X9 (by omega)
      rcases ih (by omega) (by omega) cA imA hldA hntA hnpA hcA_pc hcA_x12
        (by rw [hcA_x8, h4d]; omega) (by rw [hcA_x8, h4d]; omega) (by rw [hcA_x8, h4d]; omega)
        (by rw [hcA_x9, h4s]; omega) (by rw [hcA_x9, h4s]; omega)
        (by rw [hcA_x8, hcA_x9, h4d, h4s]; omega) with
        ⟨cF, imF, hexR, hldF, hagR, hrdF, hntF, hnpF, hcF_pc, hcF_x1, hcF_x2, hcF_x10⟩
      rw [hcA_x8] at hagR hrdF; rw [hcA_x9, hcA_x5] at hrdF
      have h8Eq : readWords imA (c0.regs.X8 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X8 + 4#32) (m' + 1) := by
        rw [himA]; exact readWords_writeWord_ne_sg2 _ _ _ _ (m' + 1) (by omega) (by omega)
          (Or.inl (by omega))
      have h9Eq : readWords imA (c0.regs.X9 + 4#32) (m' + 1) =
          readWords im0 (c0.regs.X9 + 4#32) (m' + 1) := by
        rw [himA]; exact readWords_writeWord_ne_sg2 _ _ _ _ (m' + 1) (by omega) (by omega)
          (by omega)
      rw [h8Eq, h9Eq] at hrdF
      have hagF := hagA.trans (imemAgreeOutside_mono_sg2 hagR (by omega) (by omega))
      have h0F : imF.readWord (c0.regs.X8.extractLsb' 2 10) =
          im0.readWord (c0.regs.X8.extractLsb' 2 10) ^^^
            ((im0.readWord (c0.regs.X9.extractLsb' 2 10) ^^^
              im0.readWord (c0.regs.X8.extractLsb' 2 10)) &&& c0.regs.X5) := by
        rw [hagR _ (Or.inl (by omega)), himA, readWord_writeWord_ite, beq_self_eq_true]; rfl
      have htr : List.replicate (m' + 2) (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62,
          0x0c64, 0x0c66, 0x0c68, 0x0c6a].map (BitVec.ofNat 32))) =
          (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62, 0x0c64, 0x0c66, 0x0c68,
            0x0c6a].map (BitVec.ofNat 32))) ::
          List.replicate (m' + 1) (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62,
          0x0c64, 0x0c66, 0x0c68, 0x0c6a].map (BitVec.ofNat 32))) := rfl
      rw [htr, List.flatten_cons]
      refine ⟨cF, imF, hexA.trans hexR, hldF, hagF, ?_, hntF, hnpF, hcF_pc,
        by rw [hcF_x1, hcA_x1], by rw [hcF_x2, hcA_x2], by rw [hcF_x10, hcA_x10]⟩
      rw [show readWords imF c0.regs.X8 (m' + 2) =
          imF.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords imF (c0.regs.X8 + 4#32) (m' +
            1) from rfl,
        show readWords im0 c0.regs.X8 (m' + 2) =
          im0.readWord (c0.regs.X8.extractLsb' 2 10) :: readWords im0 (c0.regs.X8 + 4#32) (m' +
            1) from rfl,
        show readWords im0 c0.regs.X9 (m' + 2) =
          im0.readWord (c0.regs.X9.extractLsb' 2 10) :: readWords im0 (c0.regs.X9 + 4#32) (m' +
            1) from rfl,
        h0F, hrdF]; rfl

private theorem bv32_add_ofNat_sg2 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem c0FrzMid2_exec (c4 : BioCoreState) (im3 : Imem)
    (hld3 : coreImemLoaded 0 im3) (hnt4 : c4.trapped = false) (hnp4 : c4.pendingWb = none)
    (hpc4 : c4.pc = 0x0c42#32)
    (hm4A : isCoreStackAddr 0 (c4.regs.X9 + (-4 : Int64).toBitVec.setWidth 32)) :
    ∃ (c5 : BioCoreState) (im4 : Imem),
      CoreIoExec 0 (purePcs ([0x0c42, 0x0c44, 0x0c48, 0x0c4a, 0x0c4c, 0x0c50, 0x0c52, 0x0c54].map
        (BitVec.ofNat 32)))
        (fun c im => c = c4 ∧ im = im3) (fun c im => c = c5 ∧ im = im4) ∧
      im4 = im3.writeWord ((c4.regs.X9 + (-4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)
        ((c4.regs.X14 <<< 1).ushiftRight 1) ∧
      coreImemLoaded 0 im4 ∧ c5.trapped = false ∧ c5.pendingWb = none ∧ c5.pc = 0x0c56#32 ∧
      c5.regs.X1 = c4.regs.X1 ∧ c5.regs.X2 = c4.regs.X2 ∧ c5.regs.X10 = c4.regs.X10 ∧
      c5.regs.X8 = c4.regs.X10 ∧ c5.regs.X9 = c4.regs.X2 ∧
      c5.regs.X5 = c4.regs.X14.sshiftRight 31 ∧ c5.regs.X12 = 8#32 := by
  rcases c4 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt4 hnp4 hpc4 hm4A ⊢; subst tr; subst pw; subst pc'
  have h8' : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h31n : (31 : Int64).toBitVec.toNat = 31 := by decide
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  let c4' : BioCoreState :=
    ⟨0x0c42#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 0 8 0x0c42 c0FrzMid2Ops c4' im3 [] c0Frz_dec.2.2.2.2.2.2.1
    hld3 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0FrzMid2Ops, Mini4Pre, execMini4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c4']
      exact ⟨trivial, trivial, trivial, trivial, hm4A, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c0FrzMid2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c4'] at hx
  rcases hx with ⟨hex, hld, _, _, _⟩
  simp only [h8', h31n, h1n, BitVec.zero_add, bv32_add_ofNat_sg2] at hex hld
  have htr : [(BitVec.ofNat 32 0x0c42, BioIoOp.pure), (BitVec.ofNat 32 0x0c44, .pure),
      (BitVec.ofNat 32 0x0c48, .pure), (BitVec.ofNat 32 0x0c4a, .pure),
      (BitVec.ofNat 32 0x0c4c, .pure), (BitVec.ofNat 32 0x0c50, .pure),
      (BitVec.ofNat 32 0x0c52, .pure), (BitVec.ofNat 32 0x0c54, .pure)] =
      purePcs ([0x0c42, 0x0c44, 0x0c48, 0x0c4a, 0x0c4c, 0x0c50, 0x0c52, 0x0c54].map
        (BitVec.ofNat 32)) := rfl
  rw [htr] at hex
  exact ⟨_, _, hex, rfl, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c0FrzTail_exec (c6 : BioCoreState) (im5 : Imem)
    (hld5 : coreImemLoaded 0 im5) (hnt6 : c6.trapped = false) (hnp6 : c6.pendingWb = none)
    (hpc6 : c6.pc = 0x0c6c#32) :
    ∃ c7 : BioCoreState,
      CoreIoExec 0 (purePcs [0x0c6c#32, 0x0c6e#32])
        (fun c im => c = c6 ∧ im = im5) (fun c im => c = c7 ∧ im = im5) ∧
      c7.trapped = false ∧ c7.pendingWb = none ∧
      c7.pc = (c6.regs.X1 &&& ~~~1#32) ∧ c7.regs.X1 = c6.regs.X1 ∧
      c7.regs.X2 = c6.regs.X2 + 32#32 ∧ c7.regs.X10 = c6.regs.X10 := by
  rcases c6 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt6 hnp6 hpc6 ⊢; subst tr; subst pw; subst pc'
  have h32' : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  let c6' : BioCoreState :=
    ⟨0x0c6c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 0 1 0x0c6c [(0x0c6c, .imm .addi .x2 .x2 32, 2)] c6' im5 []
    c0Frz_dec.2.2.2.2.2.2.2.2.2.1 hld5 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    c6'] at h1
  rcases h1 with ⟨hex1, hld1', _, _, _⟩
  simp only [h32', bv32_add_ofNat_sg2] at hex1
  let cMid : BioCoreState :=
    ⟨0x0c6e#32, ⟨x1, x2 + 32#32, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hexR :=
    coreIoExec_jalr4 0 0x0c6e .x1 cMid im5 c0Frz_dec.2.2.2.2.2.2.2.2.2.2 hld1' rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, cMid] at hexR
  have hc := hex1.trans hexR
  have htr : [(BitVec.ofNat 32 0x0c6c, BioIoOp.pure)] ++ [(0x0c6e#32, .pure)] =
      purePcs [0x0c6c#32, 0x0c6e#32] := rfl
  rw [htr] at hc
  exact ⟨_, hc, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 0 `fe_freeze` (`0x0bf4 -> ret`, canonical mod `2^255 - 19`, Zero-Kraken-TCB).** -/
theorem fe_freeze_c0_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0bf4#32)
    (hspLo : coreStackBase 0 + 32 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 0 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hdisj : c0.regs.X10.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - 32) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X10.toNat / 4) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 0 c0FeFreezeTr
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 32) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 c0.regs.X10 8 = feFreeze8 (readWords im0 c0.regs.X10 8) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  let sp := c0.regs.X2; let dp := c0.regs.X10
  have hspLo' : coreStackBase 0 + 32 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ 0x1000 := hspHi; have hspAl' : sp.toNat % 4 = 0 := hspAl
  have hdLo' : coreStackBase 0 ≤ dp.toNat := hdLo
  have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
  have hdisj' : dp.toNat / 4 + 8 ≤ (sp.toNat - 32) / 4 ∨ sp.toNat / 4 ≤ dp.toNat / 4 := hdisj
  have hsp' : (sp + 0xffffffe0#32).toNat = sp.toNat - 32 ∧
      sp + 0xffffffe0#32 + 32#32 = sp := by
    have hto : (sp + 0xffffffe0#32).toNat = sp.toNat - 32 := by
      rw [BitVec.toNat_add]; have : (0xffffffe0#32 : BitVec 32).toNat = 2 ^ 32 - 32 := rfl; omega
    refine ⟨hto, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hto]; have : (32#32 : BitVec 32).toNat = 32 := rfl; omega
  have h28Nat : (dp + 28#32).toNat = dp.toNat + 28 := by
    rw [BitVec.toNat_add]; have : (28#32 : BitVec 32).toNat = 28 := rfl; omega
  have h28D : isCoreStackAddr 0 (dp + 28#32) := ⟨by omega, by omega, by omega⟩
  have hhead : ∃ c1 : BioCoreState,
      CoreIoExec 0 (purePcs ([0x0bf4, 0x0bf8, 0x0bfc, 0x0bfe, 0x0c00, 0x0c04, 0x0c08, 0x0c0a].map
        (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0c0c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = sp ∧ c1.regs.X10 = dp ∧ c1.regs.X8 = dp ∧
      c1.regs.X12 = 7#32 ∧
      c1.regs.X5 = (im0.readWord ((dp + 28#32).extractLsb' 2 10)).ushiftRight 31 * 19#32 ∧
      c1.regs.X15 = ((im0.readWord ((dp + 28#32).extractLsb' 2 10)) <<< 1).ushiftRight 1 := by
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc h28D ⊢; subst tr; subst pw; subst pc'
    have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
    have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h7' : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have h31n : (31 : Int64).toBitVec.toNat = 31 := by decide
    have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
    let c0' : BioCoreState :=
      ⟨0x0bf4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 0 8 0x0bf4 c0FrzHeadOps c0' im0 [] c0Frz_dec.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0FrzHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        rw [h28']; exact ⟨⟨h28D.2.1, h28D.2.2⟩, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0FrzHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hx
    rcases hx with ⟨hex, _, _, _, _⟩
    simp only [h28', h19', h7', h31n, h1n, BitVec.zero_add] at hex
    exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hhead with ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x8, hc1_x12,
    hc1_x5, hc1_x15⟩
  rcases c0FrzLp1_exec 7 (by decide) (by decide) c1 im0 hload hnt1 hnp1 hc1_pc hc1_x12
    (by rw [hc1_x8]; exact hdLo') (by rw [hc1_x8]; omega) (by rw [hc1_x8]; exact hdAl') with
    ⟨c2, im1, hex1, hld1, hag01, hrd1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15,
     hc2_x8, hc2_x5⟩
  rw [hc1_x8] at hag01 hrd1 hc2_x8 hc2_x5
  have hmid1 : ∃ (c3 : BioCoreState) (im2 : Imem),
      CoreIoExec 0 (purePcs ([0x0c1c, 0x0c1e, 0x0c20, 0x0c22, 0x0c24, 0x0c26, 0x0c28].map
        (BitVec.ofNat 32)))
        (fun c im => c = c2 ∧ im = im1) (fun c im => c = c3 ∧ im = im2) ∧
      im2 = im1.writeWord ((dp + 28#32).extractLsb' 2 10) (c2.regs.X15 + c2.regs.X5) ∧
      coreImemLoaded 0 im2 ∧ c3.trapped = false ∧ c3.pendingWb = none ∧ c3.pc = 0x0c2c#32 ∧
      c3.regs.X1 = c2.regs.X1 ∧ c3.regs.X2 = sp + 0xffffffe0#32 ∧ c3.regs.X10 = dp ∧
      c3.regs.X8 = dp ∧ c3.regs.X9 = sp + 0xffffffe0#32 ∧ c3.regs.X5 = 19#32 ∧
      c3.regs.X12 = 8#32 := by
    have hc2_x8' : c2.regs.X8 = dp + 28#32 := hc2_x8
    have hc2_x2' : c2.regs.X2 = sp := by rw [hc2_x2, hc1_x2]
    have hc2_x10' : c2.regs.X10 = dp := by rw [hc2_x10, hc1_x10]
    rcases c2 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt2 hnp2 hc2_pc hc2_x8' hc2_x2' hc2_x10' ⊢; subst tr; subst pw; subst pc'
    have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hm32 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
    have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
    have h8' : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    let c2' : BioCoreState :=
      ⟨0x0c1c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 0 7 0x0c1c c0FrzMid1Ops c2' im1 [] c0Frz_dec.2.2.2.1
      hld1 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0FrzMid1Ops, Mini4Pre, execMini4, evalBinOp4,
          getSReg, setSReg, BioRegs.get, BioRegs.set, c2']
        rw [h0', BitVec.add_zero, hc2_x8']
        exact ⟨trivial, h28D, trivial, trivial, trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0FrzMid1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2'] at hx
    rcases hx with ⟨hex, hld, _, _, _⟩
    simp only [h0', hm32, h19', h8', BitVec.add_zero, BitVec.zero_add] at hex hld
    exact ⟨_, _, hex, by rw [hc2_x8'], hld, rfl, rfl, rfl, rfl, by rw [hc2_x2'], hc2_x10',
      hc2_x10', by rw [hc2_x2'], rfl, rfl⟩
  rcases hmid1 with ⟨c3, im2, hex2, him2, hld2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10,
    hc3_x8, hc3_x9, hc3_x5, hc3_x12⟩
  have h28i := bv32_idx0_toNat (dp + 28#32) (by omega)
  have hag12 : imemAgreeOutside im1 im2 (dp.toNat / 4) (dp.toNat / 4 + 8) := by
    rw [him2]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag02 : imemAgreeOutside im0 im2 (dp.toNat / 4) (dp.toNat / 4 + 8) :=
    (imemAgreeOutside_mono_sg2 hag01 (Nat.le_refl _) (by omega)).trans hag12
  have hp1Eq : readWords im2 dp 8 =
      (freezePass1 (readWords im0 dp 7) c1.regs.X5).1 ++ [c1.regs.X15 +
        (freezePass1 (readWords im0 dp 7) c1.regs.X5).2] := by
    have hsplit : ∀ (im : Imem), readWords im dp 8 =
        readWords im dp 7 ++ [im.readWord ((dp + 28#32).extractLsb' 2 10)] := fun im => by
      simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
    rw [hsplit, him2, readWords_writeWord_ne_sg2 _ _ _ _ 7 (by omega) hdAl' (Or.inr (by omega)),
      hrd1, readWord_writeWord_ite, beq_self_eq_true]
    simp only [↓reduceIte, hc2_x15, hc2_x5]
  rcases c0FrzLp2_exec 8 (by decide) (by decide) c3 im2 hld2 hnt3 hnp3 hc3_pc hc3_x12
    (by rw [hc3_x8]; omega) (by rw [hc3_x8]; exact hdAl')
    (by rw [hc3_x9, hsp'.1]; omega) (by rw [hc3_x9, hsp'.1]; omega) (by rw [hc3_x9, hsp'.1]; omega)
    (by rw [hc3_x8, hc3_x9, hsp'.1]; omega) with
    ⟨c4, im3, hex3, hld3, hag23, hrd3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x9, hc4_x14⟩
  rw [hc3_x9] at hag23 hrd3 hc4_x9; rw [hc3_x8, hc3_x5] at hrd3 hc4_x14
  have hsp28 : (sp + 0xffffffe0#32 + 32#32) + (-4 : Int64).toBitVec.setWidth 32 =
      sp + 0xffffffe0#32 + 28#32 := by
    rw [hsp'.2]; apply BitVec.eq_of_toNat_eq
    have hm4 : ((-4 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 4 := by decide
    have h28c : (28#32 : BitVec 32).toNat = 28 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, hsp'.1, hm4, h28c]; omega
  have hsp28A : isCoreStackAddr 0 (sp + 0xffffffe0#32 + 28#32) := by
    have hto : (sp + 0xffffffe0#32 + 28#32).toNat = sp.toNat - 4 := by
      rw [BitVec.toNat_add, hsp'.1]; have : (28#32 : BitVec 32).toNat = 28 := rfl; omega
    exact ⟨by omega, by omega, by omega⟩
  have hc4_x2' : c4.regs.X2 = sp + 0xffffffe0#32 := by rw [hc4_x2, hc3_x2]
  have hc4_x10' : c4.regs.X10 = dp := by rw [hc4_x10, hc3_x10]
  rcases c0FrzMid2_exec c4 im3 hld3 hnt4 hnp4 hc4_pc (by rw [hc4_x9, hsp28]; exact hsp28A) with
    ⟨c5, im4, hex4, him4, hld4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10,
     hc5_x8, hc5_x9, hc5_x5, hc5_x12⟩
  rw [hc4_x9, hsp28] at him4
  rw [hc4_x2'] at hc5_x2 hc5_x9; rw [hc4_x10'] at hc5_x10 hc5_x8
  have hsp28i : ((sp + 0xffffffe0#32 + 28#32).extractLsb' 2 10).toNat = (sp.toNat - 32) / 4 +
    7 := by
    have hto : (sp + 0xffffffe0#32 + 28#32).toNat = sp.toNat - 4 := by
      rw [BitVec.toNat_add, hsp'.1]; have : (28#32 : BitVec 32).toNat = 28 := rfl; omega
    rw [BitVec.extractLsb'_toNat, hto, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    omega
  have hag34 : imemAgreeOutside im3 im4 ((sp.toNat - 32) / 4) ((sp.toNat - 32) / 4 + 8) := by
    rw [him4]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag24 : imemAgreeOutside im2 im4 ((sp.toNat - 32) / 4) (sp.toNat / 4) := by
    have h23 : imemAgreeOutside im2 im3 ((sp.toNat - 32) / 4) (sp.toNat / 4) := by
      rw [hsp'.1] at hag23; exact imemAgreeOutside_mono_sg2 hag23 (Nat.le_refl _) (by omega)
    exact h23.trans (imemAgreeOutside_mono_sg2 hag34 (Nat.le_refl _) (by omega))
  rcases c0FrzLp3_exec 8 (by decide) (by decide) c5 im4 hld4 hnt5 hnp5 hc5_pc hc5_x12
    (by rw [hc5_x8]; exact hdLo') (by rw [hc5_x8]; omega) (by rw [hc5_x8]; exact hdAl')
    (by rw [hc5_x9, hsp'.1]; omega) (by rw [hc5_x9, hsp'.1]; omega)
    (by rw [hc5_x8, hc5_x9, hsp'.1]; omega) with
    ⟨c6, im5, hex5, hld5, hag45, hrd5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10⟩
  rw [hc5_x8] at hag45 hrd5; rw [hc5_x9, hc5_x5] at hrd5
  rcases c0FrzTail_exec c6 im5 hld5 hnt6 hnp6 hc6_pc with
    ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10⟩
  have hcomp := (((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans hex6
  have htr : ((((((purePcs ([0x0bf4, 0x0bf8, 0x0bfc, 0x0bfe, 0x0c00, 0x0c04, 0x0c08, 0x0c0a].map
      (BitVec.ofNat 32)) ++
      (List.replicate 7 (purePcs ([0x0c0c, 0x0c0e, 0x0c10, 0x0c14, 0x0c16, 0x0c18, 0x0c1a].map
        (BitVec.ofNat 32)))).flatten) ++
      purePcs ([0x0c1c, 0x0c1e, 0x0c20, 0x0c22, 0x0c24, 0x0c26, 0x0c28].map (BitVec.ofNat 32))) ++
      (List.replicate 8 (purePcs ([0x0c2c, 0x0c30, 0x0c34, 0x0c38, 0x0c3a, 0x0c3c, 0x0c3e,
        0x0c40].map (BitVec.ofNat 32)))).flatten) ++
      purePcs ([0x0c42, 0x0c44, 0x0c48, 0x0c4a, 0x0c4c, 0x0c50, 0x0c52, 0x0c54].map
        (BitVec.ofNat 32))) ++
      (List.replicate 8 (purePcs ([0x0c56, 0x0c58, 0x0c5a, 0x0c5c, 0x0c60, 0x0c62, 0x0c64, 0x0c66,
        0x0c68, 0x0c6a].map (BitVec.ofNat 32)))).flatten) ++
      purePcs [0x0c6c#32, 0x0c6e#32]) = c0FeFreezeTr := by
    simp only [c0FeFreezeTr, List.append_assoc]
  rw [htr] at hcomp
  have hp1_4 : readWords im4 dp 8 = readWords im2 dp 8 :=
    readWords_eq_of_agree_sg2 hag24 dp 8 hdHi' hdAl' hdisj
  have hp2_4 : readWords im4 (sp + 0xffffffe0#32) 8 =
      (freezePass1 (readWords im2 dp 8) 19#32).1.take 7 ++
        [((c4.regs.X14 <<< 1).ushiftRight 1)] := by
    have hsplit : ∀ (im : Imem), readWords im (sp + 0xffffffe0#32) 8 =
        readWords im (sp + 0xffffffe0#32) 7 ++
          [im.readWord ((sp + 0xffffffe0#32 + 28#32).extractLsb' 2 10)] := fun im => by
      simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
    have htake : readWords im3 (sp + 0xffffffe0#32) 7 =
        (readWords im3 (sp + 0xffffffe0#32) 8).take 7 := by
      simp only [readWords, List.take]
    rw [hsplit, him4, readWords_writeWord_ne_sg2 _ _ _ _ 7 (by omega) (by omega)
      (Or.inr (by omega)), htake, hrd3, readWord_writeWord_ite, beq_self_eq_true]
    simp only [↓reduceIte]
  have hrdF : readWords im5 dp 8 = feFreeze8 (readWords im0 dp 8) := by
    rw [hrd5, hp1_4, hp2_4, hc4_x14, hp1Eq]
    have hr8 : readWords im0 dp 8 =
        readWords im0 dp 7 ++ [im0.readWord ((dp + 28#32).extractLsb' 2 10)] := by
      simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]; rfl
    have hr7 : ∀ (im : Imem) (b : BitVec 32),
        readWords im b 7 =
          [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
           im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10),
           im.readWord ((b + 16#32).extractLsb' 2 10), im.readWord ((b + 20#32).extractLsb' 2 10),
           im.readWord ((b + 24#32).extractLsb' 2 10)] := fun _ _ => by
      simp only [readWords, BitVec.add_assoc]; rfl
    rw [hr8, hr7]
    dsimp only [List.cons_append, List.nil_append, feFreeze8]
    rw [hc1_x5, hc1_x15]
  have hx1_6 : c6.regs.X1 = c0.regs.X1 := by
    rw [hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1]
  exact ⟨c7, im5, hcomp, hld5,
    fun idx hspOut hdOut => by
      rw [hag45 idx hdOut, hag24 idx hspOut, hag02 idx hdOut],
    hrdF, hnt7, hnp7, by rw [hc7_pc, hx1_6], by rw [hc7_x1, hx1_6],
    by rw [hc7_x2, hc6_x2, hc5_x2, hsp'.2], by rw [hc7_x10, hc6_x10, hc5_x10]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
