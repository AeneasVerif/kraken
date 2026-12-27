module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedAddSub

/-!
# 4-Core X25519 (`x25519_4bio`): Remaining Fused Add / Sub Subroutines (Cores 2 & 3)

Proves exact `CoreIoExec` specifications for:
6. Core 2 `fe_sub_x18_b` (`0x00d0 -> ret`)
7. Core 3 `fe_add_x19` (`0x0008 -> ret`, emitting `ev_x3_done` inside limb 6)
8. Core 3 `fe_sub_x19_a` (`0x00d4 -> 0x0984 = c3_fe_sqr_stream_t`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

/-! ## 1. Local Helpers -/

private theorem bv32_add_ofNat_as2 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem isLocalWordAddr_ofs_as2 (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem isCoreStackAddr_ofs_as2 (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem bv32_idx_ofs_as2 (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem readWord_writeWord_ne_as2 (im : Imem) (i j : BitVec 10) (v : BitVec 32)
    (hne : j ≠ i) : (im.writeWord i v).readWord j = im.readWord j := by
  rw [readWord_writeWord_ite, beq_false_of_ne hne]; rfl

private theorem readWord_writeWord_eq_as2 (im : Imem) (i : BitVec 10) (v : BitVec 32) :
    (im.writeWord i v).readWord i = v := by
  rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem readWords8_eq2 (im : Imem) (base : BitVec 32) :
    readWords im base 8 =
      [im.readWord (base.extractLsb' 2 10),
       im.readWord ((base + 4#32).extractLsb' 2 10),
       im.readWord ((base + 8#32).extractLsb' 2 10),
       im.readWord ((base + 12#32).extractLsb' 2 10),
       im.readWord ((base + 16#32).extractLsb' 2 10),
       im.readWord ((base + 20#32).extractLsb' 2 10),
       im.readWord ((base + 24#32).extractLsb' 2 10),
       im.readWord ((base + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, BitVec.add_assoc]; rfl

private theorem readWord_write8_as2 (im0 : Imem) (base : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (im1 im2 im3 im4 im5 im6 im7 im8 : Imem)
    (h1 : im1 = im0.writeWord (base.extractLsb' 2 10) v0)
    (h2 : im2 = im1.writeWord ((base + 4#32).extractLsb' 2 10) v1)
    (h3 : im3 = im2.writeWord ((base + 8#32).extractLsb' 2 10) v2)
    (h4 : im4 = im3.writeWord ((base + 12#32).extractLsb' 2 10) v3)
    (h5 : im5 = im4.writeWord ((base + 16#32).extractLsb' 2 10) v4)
    (h6 : im6 = im5.writeWord ((base + 20#32).extractLsb' 2 10) v5)
    (h7 : im7 = im6.writeWord ((base + 24#32).extractLsb' 2 10) v6)
    (h8 : im8 = im7.writeWord ((base + 28#32).extractLsb' 2 10) v7) :
    readWords im8 base 8 = [v0, v1, v2, v3, v4, v5, v6, v7] := by
  subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  have hidx : ∀ k, k < 8 →
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_as2 base k (by omega) hal
  have h0eq : base = base + BitVec.ofNat 32 (4 * 0) := by
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hne : ∀ j k, j < 8 → k < 8 → j ≠ k →
      (base + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 ≠
        (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
    intro j k hj hk hne heq
    have := hidx j hj; have := hidx k hk; have := congrArg BitVec.toNat heq; omega
  have hne0 : ∀ k, k < 8 → 0 ≠ k →
      base.extractLsb' 2 10 ≠ (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
    intro k hk h0k; have h := hne 0 k (by decide) hk h0k; rwa [← h0eq] at h
  have h4 : (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) := rfl
  have h8 : (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) := rfl
  have h12 : (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) := rfl
  have h16 : (16#32 : BitVec 32) = BitVec.ofNat 32 (4 * 4) := rfl
  have h20 : (20#32 : BitVec 32) = BitVec.ofNat 32 (4 * 5) := rfl
  have h24 : (24#32 : BitVec 32) = BitVec.ofNat 32 (4 * 6) := rfl
  have h28 : (28#32 : BitVec 32) = BitVec.ofNat 32 (4 * 7) := rfl
  rw [readWords8_eq2, h4, h8, h12, h16, h20, h24, h28]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne0 _ (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 1 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 2 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 3 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 4 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 5 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · repeat (rw [readWord_writeWord_ne_as2 _ _ _ _ (hne 6 _ (by decide) (by decide) (by decide))])
    exact readWord_writeWord_eq_as2 _ _ _
  · exact readWord_writeWord_eq_as2 _ _ _

private theorem agreeOutside_write8_as2 (im0 : Imem) (base : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (im1 im2 im3 im4 im5 im6 im7 im8 : Imem)
    (h1 : im1 = im0.writeWord (base.extractLsb' 2 10) v0)
    (h2 : im2 = im1.writeWord ((base + 4#32).extractLsb' 2 10) v1)
    (h3 : im3 = im2.writeWord ((base + 8#32).extractLsb' 2 10) v2)
    (h4 : im4 = im3.writeWord ((base + 12#32).extractLsb' 2 10) v3)
    (h5 : im5 = im4.writeWord ((base + 16#32).extractLsb' 2 10) v4)
    (h6 : im6 = im5.writeWord ((base + 20#32).extractLsb' 2 10) v5)
    (h7 : im7 = im6.writeWord ((base + 24#32).extractLsb' 2 10) v6)
    (h8 : im8 = im7.writeWord ((base + 28#32).extractLsb' 2 10) v7) :
    imemAgreeOutside im0 im8 (base.toNat / 4) (base.toNat / 4 + 8) := by
  have hidx : ∀ k, k < 8 →
      ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k :=
    fun k hk => bv32_idx_ofs_as2 base k (by omega) hal
  have h0i : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
    have := hidx 0 (by decide)
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at this; omega
  have ha1 : imemAgreeOutside im0 im1 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h1]; exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha2 : imemAgreeOutside im1 im2 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h2]; have h1i := hidx 1 (by decide)
    rw [show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha3 : imemAgreeOutside im2 im3 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h3]; have h2i := hidx 2 (by decide)
    rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at h2i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha4 : imemAgreeOutside im3 im4 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h4]; have h3i := hidx 3 (by decide)
    rw [show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl] at h3i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha5 : imemAgreeOutside im4 im5 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h5]; have h4i := hidx 4 (by decide)
    rw [show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl] at h4i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha6 : imemAgreeOutside im5 im6 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h6]; have h5i := hidx 5 (by decide)
    rw [show BitVec.ofNat 32 (4 * 5) = 20#32 from rfl] at h5i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha7 : imemAgreeOutside im6 im7 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h7]; have h6i := hidx 6 (by decide)
    rw [show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl] at h6i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have ha8 : imemAgreeOutside im7 im8 (base.toNat / 4) (base.toNat / 4 + 8) := by
    rw [h8]; have h7i := hidx 7 (by decide)
    rw [show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl] at h7i
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  exact ((((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans ha8

private theorem agreeFrom_write_k_as2 (im0 im1 : Imem) (base : BitVec 32) (k : Nat) (v : BitVec 32)
    (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hk : k < 8)
    (hw : im1 = im0.writeWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v) :
    ∀ ptr : BitVec 32,
      (ptr = base ∨ ptr.toNat / 4 + 8 ≤ base.toNat / 4 ∨ base.toNat / 4 + 8 ≤ ptr.toNat / 4) →
      ptr.toNat + 32 ≤ 0x1000 → ptr.toNat % 4 = 0 →
      ∀ j, k < j → j < 8 →
        im1.readWord ((ptr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
          im0.readWord ((ptr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
  intro ptr hrel hphi hpal j hkj hj8
  rw [hw]
  have h1 := bv32_idx_ofs_as2 base k (by omega) hal
  have h2 := bv32_idx_ofs_as2 ptr j (by omega) hpal
  apply readWord_writeWord_ne_as2
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rcases hrel with rfl | hlo | hhi' <;> omega

/-! ## 2. Core 2 `fe_sub_x18_b` (`0x00d0 -> ret`) -/

private noncomputable def c2SubHeadAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00d0, .lw .x13 .x11 28, 2), (0x00d2, .fifoPop .x14 2, 2),
   (0x00d4, .fifoPush 3 .x13, 4), (0x00d8, .bin .sltu .x8 .x13 .x14, 4),
   (0x00dc, .bin .sub .x13 .x13 .x14, 2), (0x00de, .imm .slli .x8 .x8 1, 2),
   (0x00e0, .imm .srli .x9 .x13 31, 4)]

private noncomputable def c2SubHeadBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00e4, .bin .sub .x8 .x8 .x9, 2), (0x00e6, .imm .addi .x8 .x8 1, 2),
   (0x00e8, .imm .addi .x9 .x0 19, 4), (0x00ec, .bin .mul .x8 .x8 .x9, 4),
   (0x00f0, .imm .lui .x15 .x0 524288, 4), (0x00f4, .bin .or .x15 .x15 .x13, 4)]

private noncomputable def c2SubLimbOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x11 ofs, 2), (pc + 2, .fifoPush 3 .x13, 2),
   (pc + 4, .bin .sltu .x9 .x13 .x8, 4), (pc + 8, .bin .sub .x13 .x13 .x8, 2),
   (pc + 10, .fifoPop .x14 2, 2), (pc + 12, .bin .sltu .x8 .x13 .x14, 4),
   (pc + 16, .bin .sub .x13 .x13 .x14, 2), (pc + 18, .sw .x13 .x10 ofs, 2),
   (pc + 20, .bin .add .x8 .x8 .x9, 4)]

private noncomputable def c2SubTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x01a0, .bin .sub .x15 .x15 .x8, 2), (0x01a2, .sw .x15 .x10 28, 2)]

private theorem c2Sub_dec :
    decodeSLBlock4 2 0x00d0 7 = some c2SubHeadAOps ∧
    decodeSLBlock4 2 0x00e4 6 = some c2SubHeadBOps ∧
    decodeSLBlock4 2 0x00f8 9 = some (c2SubLimbOps 0x00f8 0) ∧
    decodeSLBlock4 2 0x0110 9 = some (c2SubLimbOps 0x0110 4) ∧
    decodeSLBlock4 2 0x0128 9 = some (c2SubLimbOps 0x0128 8) ∧
    decodeSLBlock4 2 0x0140 9 = some (c2SubLimbOps 0x0140 12) ∧
    decodeSLBlock4 2 0x0158 9 = some (c2SubLimbOps 0x0158 16) ∧
    decodeSLBlock4 2 0x0170 9 = some (c2SubLimbOps 0x0170 20) ∧
    decodeSLBlock4 2 0x0188 9 = some (c2SubLimbOps 0x0188 24) ∧
    decodeSLBlock4 2 0x01a0 2 = some c2SubTailOps ∧
    checkJalr4At 2 0x01a4 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2SubHead_exec (c0 : BioCoreState) (im0 : Imem) (b7 : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00d0#32) (ha7 : isLocalWordAddr (c0.regs.X11 + 28#32)) :
    let a7 := im0.readWord ((c0.regs.X11 + 28#32).extractLsb' 2 10)
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let bor0 := ((br <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
    let hi7 := 0x80000000#32 ||| d7
    ∃ c1 : BioCoreState,
      CoreIoExec 2 ([(0x00d0#32, .pure), (0x00d2#32, .fifoPop 2 b7), (0x00d4#32, .fifoPush 3 a7)] ++
        purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e6, 0x00e8, 0x00ec, 0x00f0,
          0x00f4].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x00f8#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X8 = bor0 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ha7 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h524' : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00d0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 2 7 0x00d0 c2SubHeadAOps c0' im0 [b7] c2Sub_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SubHeadAOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h28']
      exact ⟨ha7, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2SubHeadAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h28'] at hexA
  let a7 := im0.readWord ((x11 + 28#32).extractLsb' 2 10)
  let cA : BioCoreState :=
    ⟨0x00e4#32, ⟨x1, x2, x3, x4, x5, x6, x7,
      (if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1, (a7 - b7).ushiftRight 31,
      x10, x11, x12, a7 - b7, b7, x15⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 2 6 0x00e4 c2SubHeadBOps cA im0 [] c2Sub_dec.2.1
    hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SubHeadBOps, Mini4Pre, execMini4]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2SubHeadBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  simp only [h1', h19', h524', BitVec.zero_add] at hexB
  have hcomp := hexA.trans hexB
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2SubLimb_exec (pc : Nat) (ofs : Int64) (ofsBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (bv : BitVec 32)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 2 pc 9 = some (c2SubLimbOps pc ofs))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hA : isLocalWordAddr (c0.regs.X11 + ofsBv)) (hD : isCoreStackAddr 2 (c0.regs.X10 + ofsBv)) :
    let av := im0.readWord ((c0.regs.X11 + ofsBv).extractLsb' 2 10)
    let st := pfSubStep av bv c0.regs.X8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2SubStepTr pc av bv)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 24) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X15 = c0.regs.X15 ∧
      c1.regs.X8 = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hA hD ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 2 9 pc (c2SubLimbOps pc ofs) c0' im0 [bv] hd hload rfl rfl rfl
    (by
    dsimp only [SLBlock4Pre, c2SubLimbOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
      List.headD, List.tail, c0']
    rw [hofs]
    exact ⟨hA, trivial, trivial, trivial, List.cons_ne_nil _ _, trivial, trivial, hD, trivial,
      trivial⟩)
  dsimp only [evalSLBlock4, c2SubLimbOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, hld, _, _, _⟩
  simp only [hofs, bv32_add_ofNat_as2] at hex hld
  dsimp only [pfSubStep, c2SubStepTr]
  exact ⟨_, _, by simpa only [Nat.add_assoc] using hex, rfl, hld, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c2SubTail_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01a0#32) (hD : isCoreStackAddr 2 (c0.regs.X10 + 28#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (purePcs [0x01a0#32, 0x01a2#32, 0x01a4#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) (c0.regs.X15 - c0.regs.X8) ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hD ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x01a0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 2 2 0x01a0 c2SubTailOps c0' im0 []
    c2Sub_dec.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SubTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28']; exact ⟨trivial, hD, trivial⟩)
  dsimp only [evalSLBlock4, c2SubTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h28'] at hex1 hld1
  let c1' : BioCoreState :=
    ⟨0x01a4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 - x8⟩,
     gm, em, false, none⟩
  let im1 := im0.writeWord ((x10 + 28#32).extractLsb' 2 10) (x15 - x8)
  have hexR := coreIoExec_jalr4 2 0x01a4 .x1 c1' im1 c2Sub_dec.2.2.2.2.2.2.2.2.2.2 hld1 rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, c1'] at hexR
  have hcomp := hex1.trans hexR
  simp only [List.cons_append, List.nil_append] at hcomp
  exact ⟨_, im1, hcomp, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 2 `fe_sub_x18_b` (`0x00d0 -> ret`, Zero-Kraken-TCB).** -/
theorem fe_sub_x18_b_exec (c0 : BioCoreState) (im0 : Imem) (b : List (BitVec 32))
    (hb : b.length = 8)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00d0#32)
    (hdLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (haHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (haAl : c0.regs.X11.toNat % 4 = 0)
    (haRel : c0.regs.X11 = c0.regs.X10 ∨ c0.regs.X11.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X11.toNat / 4) :
    let a := readWords im0 c0.regs.X11 8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2FeSubX18BTr a b)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = pfSub8 a b ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  match b, hb with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    let dp := c0.regs.X10; let ap := c0.regs.X11
    have hdLo' : coreStackBase 2 ≤ dp.toNat := hdLo
    have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
    have haHi' : ap.toNat + 32 ≤ 0x1000 := haHi; have haAl' : ap.toNat % 4 = 0 := haAl
    have hD : ∀ k, k < 8 → isCoreStackAddr 2 (dp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isCoreStackAddr_ofs_as2 2 dp (4 * k) hdLo' (by omega) hdAl' (by omega)
    have hA : ∀ k, k < 8 → isLocalWordAddr (ap + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as2 ap (4 * k) (by omega) haAl' (by omega)
    rcases c2SubHead_exec c0 im0 b7 hload hnt hnp hpc (hA 7 (by decide)) with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x11, hc1_x8, hc1_x15⟩
    rcases c2SubLimb_exec 0x00f8 0 0#32 c1 im0 b0 rfl c2Sub_dec.2.2.1 hload hnt1 hnp1 hc1_pc
      (by rw [hc1_x11]; exact hA 0 (by decide)) (by rw [hc1_x10]; exact hD 0 (by decide)) with
      ⟨c2, im1, hex1, him1, hld1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x11, hc2_x15,
        hc2_x8⟩
    have hd1 : c2.regs.X10 = dp := by rw [hc2_x10, hc1_x10]
    have ha1 : c2.regs.X11 = ap := by rw [hc2_x11, hc1_x11]
    rw [hc1_x10, BitVec.add_zero] at him1
    rw [hc1_x11, BitVec.add_zero] at hex1 him1 hc2_x8
    have him1k : im1 = im0.writeWord ((dp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10)
        (pfSubStep (im0.readWord (ap.extractLsb' 2 10)) b0 c1.regs.X8).1 := by
      rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]; exact him1
    have hr1 := agreeFrom_write_k_as2 im0 im1 dp 0 _ hdHi' hdAl' (by decide) him1k
    rcases c2SubLimb_exec 0x0110 4 4#32 c2 im1 b1 rfl c2Sub_dec.2.2.2.1 hld1 hnt2 hnp2 hc2_pc
      (by rw [ha1]; exact hA 1 (by decide)) (by rw [hd1]; exact hD 1 (by decide)) with
      ⟨c3, im2, hex2, him2, hld2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x11, hc3_x15,
        hc3_x8⟩
    have hd2 : c3.regs.X10 = dp := by rw [hc3_x10, hd1]
    have ha2 : c3.regs.X11 = ap := by rw [hc3_x11, ha1]
    rw [hd1] at him2
    rw [ha1, hr1 ap haRel haHi' haAl' 1 (by decide) (by decide)] at hex2 him2 hc3_x8
    have hr2 := agreeFrom_write_k_as2 im1 im2 dp 1 _ hdHi' hdAl' (by decide) him2
    rcases c2SubLimb_exec 0x0128 8 8#32 c3 im2 b2 rfl c2Sub_dec.2.2.2.2.1 hld2 hnt3 hnp3 hc3_pc
      (by rw [ha2]; exact hA 2 (by decide)) (by rw [hd2]; exact hD 2 (by decide)) with
      ⟨c4, im3, hex3, him3, hld3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x11, hc4_x15,
        hc4_x8⟩
    have hd3 : c4.regs.X10 = dp := by rw [hc4_x10, hd2]
    have ha3 : c4.regs.X11 = ap := by rw [hc4_x11, ha2]
    rw [hd2] at him3
    rw [ha2, hr2 ap haRel haHi' haAl' 2 (by decide) (by decide),
      hr1 ap haRel haHi' haAl' 2 (by decide) (by decide)] at hex3 him3 hc4_x8
    have hr3 := agreeFrom_write_k_as2 im2 im3 dp 2 _ hdHi' hdAl' (by decide) him3
    rcases c2SubLimb_exec 0x0140 12 12#32 c4 im3 b3 rfl c2Sub_dec.2.2.2.2.2.1 hld3 hnt4 hnp4 hc4_pc
      (by rw [ha3]; exact hA 3 (by decide)) (by rw [hd3]; exact hD 3 (by decide)) with
      ⟨c5, im4, hex4, him4, hld4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x11, hc5_x15,
        hc5_x8⟩
    have hd4 : c5.regs.X10 = dp := by rw [hc5_x10, hd3]
    have ha4 : c5.regs.X11 = ap := by rw [hc5_x11, ha3]
    rw [hd3] at him4
    rw [ha3, hr3 ap haRel haHi' haAl' 3 (by decide) (by decide),
      hr2 ap haRel haHi' haAl' 3 (by decide) (by decide),
      hr1 ap haRel haHi' haAl' 3 (by decide) (by decide)] at hex4 him4 hc5_x8
    have hr4 := agreeFrom_write_k_as2 im3 im4 dp 3 _ hdHi' hdAl' (by decide) him4
    rcases c2SubLimb_exec 0x0158 16 16#32 c5 im4 b4 rfl c2Sub_dec.2.2.2.2.2.2.1 hld4 hnt5 hnp5
      hc5_pc
      (by rw [ha4]; exact hA 4 (by decide)) (by rw [hd4]; exact hD 4 (by decide)) with
      ⟨c6, im5, hex5, him5, hld5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x11, hc6_x15,
        hc6_x8⟩
    have hd5 : c6.regs.X10 = dp := by rw [hc6_x10, hd4]
    have ha5 : c6.regs.X11 = ap := by rw [hc6_x11, ha4]
    rw [hd4] at him5
    rw [ha4, hr4 ap haRel haHi' haAl' 4 (by decide) (by decide),
      hr3 ap haRel haHi' haAl' 4 (by decide) (by decide),
      hr2 ap haRel haHi' haAl' 4 (by decide) (by decide),
      hr1 ap haRel haHi' haAl' 4 (by decide) (by decide)] at hex5 him5 hc6_x8
    have hr5 := agreeFrom_write_k_as2 im4 im5 dp 4 _ hdHi' hdAl' (by decide) him5
    rcases c2SubLimb_exec 0x0170 20 20#32 c6 im5 b5 rfl c2Sub_dec.2.2.2.2.2.2.2.1 hld5 hnt6 hnp6
      hc6_pc
      (by rw [ha5]; exact hA 5 (by decide)) (by rw [hd5]; exact hD 5 (by decide)) with
      ⟨c7, im6, hex6, him6, hld6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x11, hc7_x15,
        hc7_x8⟩
    have hd6 : c7.regs.X10 = dp := by rw [hc7_x10, hd5]
    have ha6 : c7.regs.X11 = ap := by rw [hc7_x11, ha5]
    rw [hd5] at him6
    rw [ha5, hr5 ap haRel haHi' haAl' 5 (by decide) (by decide),
      hr4 ap haRel haHi' haAl' 5 (by decide) (by decide),
      hr3 ap haRel haHi' haAl' 5 (by decide) (by decide),
      hr2 ap haRel haHi' haAl' 5 (by decide) (by decide),
      hr1 ap haRel haHi' haAl' 5 (by decide) (by decide)] at hex6 him6 hc7_x8
    have hr6 := agreeFrom_write_k_as2 im5 im6 dp 5 _ hdHi' hdAl' (by decide) him6
    rcases c2SubLimb_exec 0x0188 24 24#32 c7 im6 b6 rfl c2Sub_dec.2.2.2.2.2.2.2.2.1 hld6 hnt7 hnp7
      hc7_pc
      (by rw [ha6]; exact hA 6 (by decide)) (by rw [hd6]; exact hD 6 (by decide)) with
      ⟨c8, im7, hex7, him7, hld7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, _, hc8_x15, hc8_x8⟩
    have hd7 : c8.regs.X10 = dp := by rw [hc8_x10, hd6]
    rw [hd6] at him7
    rw [ha6, hr6 ap haRel haHi' haAl' 6 (by decide) (by decide),
      hr5 ap haRel haHi' haAl' 6 (by decide) (by decide),
      hr4 ap haRel haHi' haAl' 6 (by decide) (by decide),
      hr3 ap haRel haHi' haAl' 6 (by decide) (by decide),
      hr2 ap haRel haHi' haAl' 6 (by decide) (by decide),
      hr1 ap haRel haHi' haAl' 6 (by decide) (by decide)] at hex7 him7 hc8_x8
    rcases c2SubTail_exec c8 im7 hld7 hnt8 hnp8 hc8_pc (by rw [hd7]; exact hD 7 (by decide)) with
      ⟨c9, im8, hex8, him8, hld8, hnt9, hnp9, hc9_pc, hc9_x1, hc9_x2, hc9_x10⟩
    have hx15_8 : c8.regs.X15 = c1.regs.X15 := by
      rw [hc8_x15, hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    rw [hd7, hx15_8] at him8
    have hcomp := (((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7).trans hex8
    dsimp only
    rw [readWords8_eq2]
    have htr : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
        ((((((((([(0x00d0#32, BioIoOp.pure), (0x00d2#32, .fifoPop 2 b7),
            (0x00d4#32, .fifoPush 3 a7)] ++
          purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e6, 0x00e8, 0x00ec, 0x00f0,
            0x00f4].map (BitVec.ofNat 32))) ++
          c2SubStepTr 0x00f8 a0 b0) ++ c2SubStepTr 0x0110 a1 b1) ++ c2SubStepTr 0x0128 a2 b2) ++
          c2SubStepTr 0x0140 a3 b3) ++ c2SubStepTr 0x0158 a4 b4) ++ c2SubStepTr 0x0170 a5 b5) ++
          c2SubStepTr 0x0188 a6 b6) ++ purePcs [0x01a0#32, 0x01a2#32, 0x01a4#32]) =
        c2FeSubX18BTr [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] :=
      fun _ _ _ _ _ _ _ _ => by simp only [c2FeSubX18BTr, List.append_assoc]
    rw [htr] at hcomp
    have hag := agreeOutside_write8_as2 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
      im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8
    have hrd : readWords im8 dp 8 = pfSub8
        [im0.readWord (ap.extractLsb' 2 10), im0.readWord ((ap + 4#32).extractLsb' 2 10),
         im0.readWord ((ap + 8#32).extractLsb' 2 10), im0.readWord ((ap + 12#32).extractLsb' 2 10),
         im0.readWord ((ap + 16#32).extractLsb' 2 10), im0.readWord ((ap + 20#32).extractLsb' 2 10),
         im0.readWord ((ap + 24#32).extractLsb' 2 10), im0.readWord ((ap + 28#32).extractLsb' 2 10)]
        [b0, b1, b2, b3, b4, b5, b6, b7] := by
      rw [readWord_write8_as2 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
        im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8]
      dsimp only [pfSub8]
      rw [hc8_x8, hc7_x8, hc6_x8, hc5_x8, hc4_x8, hc3_x8, hc2_x8, hc1_x8, hc1_x15]
    have hx1_8 : c8.regs.X1 = c0.regs.X1 := by
      rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1]
    have hx2_8 : c8.regs.X2 = c0.regs.X2 := by
      rw [hc8_x2, hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2]
    exact ⟨c9, im8, hcomp, hld8, hag, hrd, hnt9, hnp9,
      by rw [hc9_pc, hx1_8], by rw [hc9_x1, hx1_8], by rw [hc9_x2, hx2_8], by rw [hc9_x10, hd7]⟩

end

/-! ## 3. Core 3 `fe_add_x19` (`0x0008 -> ret`, emits `ev_x3_done`) -/

private noncomputable def c3AddHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0008, .lw .x13 .x2 28, 2), (0x000a, .fifoPush 2 .x13, 2),
   (0x000c, .fifoPop .x14 3, 2), (0x000e, .bin .add .x13 .x13 .x14, 2),
   (0x0010, .bin .sltu .x5 .x13 .x14, 4), (0x0014, .imm .srli .x14 .x13 31, 4),
   (0x0018, .imm .slli .x5 .x5 1, 2), (0x001a, .imm .slli .x13 .x13 1, 2),
   (0x001c, .bin .or .x5 .x5 .x14, 4), (0x0020, .imm .srli .x15 .x13 1, 4),
   (0x0024, .imm .addi .x9 .x0 19, 4), (0x0028, .bin .mul .x5 .x5 .x9, 4)]

private noncomputable def c3AddAMemOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 ofs, 2), (pc + 2, .fifoPush 2 .x13, 2),
   (pc + 4, .fifoPop .x14 3, 2), (pc + 6, .bin .add .x13 .x13 .x14, 2),
   (pc + 8, .bin .sltu .x9 .x13 .x14, 4), (pc + 12, .bin .add .x13 .x13 .x5, 2),
   (pc + 14, .sw .x13 .x10 ofs, 2), (pc + 16, .bin .sltu .x5 .x13 .x5, 4),
   (pc + 20, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def c3AddBMemOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 ofs, 2), (pc + 2, .fifoPush 2 .x13, 2),
   (pc + 4, .bin .add .x13 .x13 .x5, 2), (pc + 6, .bin .sltu .x9 .x13 .x5, 4),
   (pc + 10, .fifoPop .x14 3, 2), (pc + 12, .bin .add .x13 .x13 .x14, 2),
   (pc + 14, .bin .sltu .x5 .x13 .x14, 4), (pc + 18, .sw .x13 .x10 ofs, 2),
   (pc + 20, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def c3AddTailAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00b0, .lw .x13 .x2 24, 2), (0x00b2, .fifoPush 2 .x13, 2),
   (0x00b4, .fifoPop .x14 3, 2), (0x00b6, .bin .add .x13 .x13 .x14, 2),
   (0x00b8, .bin .sltu .x9 .x13 .x14, 4), (0x00bc, .lw .x14 .x2 96, 2),
   (0x00be, .imm .andi .x14 .x14 24, 2), (0x00c0, .evSet .x14, 2)]

private noncomputable def c3AddTailBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00c2, .bin .add .x13 .x13 .x5, 2), (0x00c4, .bin .sltu .x5 .x13 .x5, 4),
   (0x00c8, .sw .x13 .x10 24, 2), (0x00ca, .bin .add .x5 .x5 .x9, 2),
   (0x00cc, .bin .add .x15 .x15 .x5, 2), (0x00ce, .sw .x15 .x10 28, 2)]

private theorem c3Add_dec :
    decodeSLBlock4 3 0x0008 12 = some c3AddHeadOps ∧
    decodeSLBlock4 3 0x002c 9 = some (c3AddAMemOps 0x002c 0) ∧
    decodeSLBlock4 3 0x0042 9 = some (c3AddBMemOps 0x0042 4) ∧
    decodeSLBlock4 3 0x0058 9 = some (c3AddAMemOps 0x0058 8) ∧
    decodeSLBlock4 3 0x006e 9 = some (c3AddBMemOps 0x006e 12) ∧
    decodeSLBlock4 3 0x0084 9 = some (c3AddAMemOps 0x0084 16) ∧
    decodeSLBlock4 3 0x009a 9 = some (c3AddBMemOps 0x009a 20) ∧
    decodeSLBlock4 3 0x00b0 8 = some c3AddTailAOps ∧
    decodeSLBlock4 3 0x00c2 6 = some c3AddTailBOps ∧
    checkJalr4At 3 0x00d0 .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3AddHead_exec (c0 : BioCoreState) (im0 : Imem) (a7 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32) (h28 : isLocalWordAddr (c0.regs.X2 + 28#32)) :
    let b7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let s7 := b7 + a7
    let c7 : BitVec 32 := if s7.ult a7 then 1#32 else 0#32
    let top := (c7 <<< 1) ||| s7.ushiftRight 31
    let hi7 := (s7 <<< 1).ushiftRight 1
    ∃ c1 : BioCoreState,
      CoreIoExec 3 ([(0x0008#32, .pure), (0x000a#32, .fifoPush 2 b7), (0x000c#32, .fifoPop 3 a7)] ++
        purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x002c#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X5 = top * 19#32 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h28 ⊢; subst tr; subst pw; subst pc'
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0008#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 3 12 0x0008 c3AddHeadOps c0' im0 [a7] c3Add_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3AddHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h28']
      exact ⟨h28, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3AddHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h28', h19', BitVec.zero_add] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3AddMemStep_exec (pc : Nat) (isB : Bool) (ofs : Int64) (ofsBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (av : BitVec 32)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 3 pc 9 = some (if isB then c3AddBMemOps pc ofs else c3AddAMemOps pc ofs))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hSrc : isLocalWordAddr (c0.regs.X2 + ofsBv)) (hDst : isCoreStackAddr 3 (c0.regs.X10 + ofsBv)) :
    let bv := im0.readWord ((c0.regs.X2 + ofsBv).extractLsb' 2 10)
    let st := if isB then pfAddStepB bv av c0.regs.X5 else pfAddStepA bv av c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (if isB then pfAddStepBTr pc 2 3 bv av else pfAddStepATr pc 2 3 bv av)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 22) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X15 = c0.regs.X15 ∧ c1.regs.X5 = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hSrc hDst ⊢; subst tr; subst pw; subst pc'
  cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 3 9 pc _ c0' im0 [av] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3AddAMemOps, c3AddBMemOps, Mini4Pre, execMini4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
      rw [hofs]
      first
      | exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, hDst, trivial,
          trivial, trivial⟩
      | exact ⟨hSrc, trivial, trivial, trivial, List.cons_ne_nil _ _, trivial, trivial, hDst,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, c3AddAMemOps, c3AddBMemOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
    rcases hx with ⟨hex, hld, _, _, _⟩
    simp only [hofs, bv32_add_ofNat_as2] at hex hld
    dsimp only [pfAddStepA, pfAddStepB, pfAddStepATr, pfAddStepBTr]
    exact ⟨_, _, by simpa only [Nat.add_assoc] using hex, rfl, hld, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3AddTail_exec (c0 : BioCoreState) (im0 : Imem) (a6 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00b0#32)
    (hb6 : isLocalWordAddr (c0.regs.X2 + 24#32)) (h96 : isLocalWordAddr (c0.regs.X2 + 96#32))
    (hd6 : isCoreStackAddr 3 (c0.regs.X10 + 24#32)) (hd7 : isCoreStackAddr 3 (c0.regs.X10 +
      28#32)) :
    let b6 := im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10)
    let evBits := (im0.readWord ((c0.regs.X2 + 96#32).extractLsb' 2 10) &&& 24#32).extractLsb' 0 24
    let st := pfAddStepA b6 a6 c0.regs.X5
    let r7 := c0.regs.X15 + st.2
    ∃ (c1 : BioCoreState) (im1 im2 : Imem),
      CoreIoExec 3 [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 2 b6), (0x00b4#32, .fifoPop 3 a6),
        (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
        (0x00c0#32, .evSet evBits),
        (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
        (0x00cc#32, .pure), (0x00ce#32, .pure), (0x00d0#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im2) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 24#32).extractLsb' 2 10) st.1 ∧
      im2 = im1.writeWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) r7 ∧
      coreImemLoaded 3 im2 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hb6 h96 hd6 hd7 ⊢; subst tr; subst pw; subst pc'
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28' : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h96' : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00b0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 3 8 0x00b0 c3AddTailAOps c0' im0 [a6]
    c3Add_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3AddTailAOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h24', h96']
      exact ⟨hb6, trivial, List.cons_ne_nil _ _, trivial, trivial, h96, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3AddTailAOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h24', h96'] at hexA
  let b6 := im0.readWord ((x2 + 24#32).extractLsb' 2 10)
  let c1' : BioCoreState :=
    ⟨0x00c2#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8,
      if (b6 + a6).ult a6 then 1#32 else 0#32, x10, x11, x12, b6 + a6,
      im0.readWord ((x2 + 96#32).extractLsb' 2 10) &&& 24#32, x15⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 3 6 0x00c2 c3AddTailBOps c1' im0 []
    c3Add_dec.2.2.2.2.2.2.2.2.1 hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3AddTailBOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c1']
      rw [h24', h28']; exact ⟨trivial, trivial, hd6, trivial, trivial, hd7, trivial⟩)
  dsimp only [evalSLBlock4, c3AddTailBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1'] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h24', h28'] at hexB hldB
  let s1 := b6 + a6
  let c1b : BitVec 32 := if s1.ult a6 then 1#32 else 0#32
  let s2 := s1 + x5
  let c2b : BitVec 32 := if s2.ult x5 then 1#32 else 0#32
  let im1 := im0.writeWord ((x10 + 24#32).extractLsb' 2 10) s2
  let im2 := im1.writeWord ((x10 + 28#32).extractLsb' 2 10) (x15 + (c2b + c1b))
  let c2' : BioCoreState :=
    ⟨0x00d0#32, ⟨x1, x2, x3, x4, c2b + c1b, x6, x7, x8, c1b, x10, x11, x12, s2,
      im0.readWord ((x2 + 96#32).extractLsb' 2 10) &&& 24#32, x15 + (c2b + c1b)⟩,
     gm, em, false, none⟩
  have hexR := coreIoExec_jalr4 3 0x00d0 .x1 c2' im2 c3Add_dec.2.2.2.2.2.2.2.2.2 hldB rfl rfl rfl
  dsimp only [getSReg, BioRegs.get, c2'] at hexR
  have hcomp := (hexA.trans hexB).trans hexR
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [pfAddStepA]
  exact ⟨_, im1, im2, hcomp, rfl, rfl, hldB, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 3 `fe_add_x19` (`0x0008 -> ret`, emits `ev_x3_done`, Zero-Kraken-TCB).** -/
theorem fe_add_x19_exec (c0 : BioCoreState) (im0 : Imem) (a : List (BitVec 32))
    (ha : a.length = 8)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32)
    (hspHi : c0.regs.X2.toNat + 100 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hspRel : c0.regs.X2 = c0.regs.X10 ∨ c0.regs.X2.toNat / 4 + 8 ≤ c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X2.toNat / 4)
    (h96Out : c0.regs.X2.toNat / 4 + 24 < c0.regs.X10.toNat / 4 ∨
      c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X2.toNat / 4 + 24) :
    let b := readWords im0 c0.regs.X2 8
    let evBits := (im0.readWord ((c0.regs.X2 + 96#32).extractLsb' 2 10) &&& 24#32).extractLsb' 0 24
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (c3FeAddX19Tr b a evBits)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = pfAdd8 b a ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 := by
  match a, ha with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    let sp := c0.regs.X2; let dp := c0.regs.X10
    have hspHi' : sp.toNat + 100 ≤ 0x1000 := hspHi; have hspAl' : sp.toNat % 4 = 0 := hspAl
    have hdLo' : coreStackBase 3 ≤ dp.toNat := hdLo
    have hdHi' : dp.toNat + 32 ≤ 0x1000 := hdHi; have hdAl' : dp.toNat % 4 = 0 := hdAl
    have hD : ∀ k, k < 8 → isCoreStackAddr 3 (dp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isCoreStackAddr_ofs_as2 3 dp (4 * k) hdLo' (by omega) hdAl' (by omega)
    have hS : ∀ k, k < 8 → isLocalWordAddr (sp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as2 sp (4 * k) (by omega) hspAl' (by omega)
    have h96 : isLocalWordAddr (sp + 96#32) :=
      isLocalWordAddr_ofs_as2 sp 96 (by omega) hspAl' (by decide)
    have h96Idx : ((sp + 96#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 24 :=
      bv32_idx_ofs_as2 sp 24 (by omega) hspAl'
    have h96Out' : sp.toNat / 4 + 24 < dp.toNat / 4 ∨ dp.toNat / 4 + 8 ≤ sp.toNat / 4 + 24 := h96Out
    have h96Pres : ∀ (imX imY : Imem) (k : Nat) (v : BitVec 32), k < 8 →
        imY = imX.writeWord ((dp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v →
        imY.readWord ((sp + 96#32).extractLsb' 2 10) = imX.readWord ((sp +
          96#32).extractLsb' 2 10) := by
      intro imX imY k v hk hw; rw [hw]
      apply readWord_writeWord_ne_as2; intro heq
      have := bv32_idx_ofs_as2 dp k (by omega) hdAl'
      have := congrArg BitVec.toNat heq; omega
    rcases c3AddHead_exec c0 im0 a7 hload hnt hnp hpc (hS 7 (by decide)) with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x5, hc1_x15⟩
    rcases c3AddMemStep_exec 0x002c false 0 0#32 c1 im0 a0 rfl c3Add_dec.2.1 hload hnt1 hnp1 hc1_pc
      (by rw [hc1_x2]; exact hS 0 (by decide)) (by rw [hc1_x10]; exact hD 0 (by decide)) with
      ⟨c2, im1, hex1, him1, hld1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15, hc2_x5⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hex1 him1 hc2_x5
    have hsp1 : c2.regs.X2 = sp := by rw [hc2_x2, hc1_x2]
    have hd1 : c2.regs.X10 = dp := by rw [hc2_x10, hc1_x10]
    rw [hc1_x10, BitVec.add_zero] at him1
    rw [hc1_x2, BitVec.add_zero] at hex1 him1 hc2_x5
    have him1k : im1 = im0.writeWord ((dp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10)
        (pfAddStepA (im0.readWord (sp.extractLsb' 2 10)) a0 c1.regs.X5).1 := by
      rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]; exact him1
    have hr1 := agreeFrom_write_k_as2 im0 im1 dp 0 _ hdHi' hdAl' (by decide) him1k
    rcases c3AddMemStep_exec 0x0042 true 4 4#32 c2 im1 a1 rfl c3Add_dec.2.2.1 hld1 hnt2 hnp2 hc2_pc
      (by rw [hsp1]; exact hS 1 (by decide)) (by rw [hd1]; exact hD 1 (by decide)) with
      ⟨c3, im2, hex2, him2, hld2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x15, hc3_x5⟩
    simp only [↓reduceIte] at hex2 him2 hc3_x5
    have hsp2 : c3.regs.X2 = sp := by rw [hc3_x2, hsp1]
    have hd2 : c3.regs.X10 = dp := by rw [hc3_x10, hd1]
    rw [hd1] at him2
    rw [hsp1, hr1 sp hspRel (by omega) hspAl' 1 (by decide) (by decide)] at hex2 him2 hc3_x5
    have hr2 := agreeFrom_write_k_as2 im1 im2 dp 1 _ hdHi' hdAl' (by decide) him2
    rcases c3AddMemStep_exec 0x0058 false 8 8#32 c3 im2 a2 rfl c3Add_dec.2.2.2.1 hld2 hnt3 hnp3
      hc3_pc
      (by rw [hsp2]; exact hS 2 (by decide)) (by rw [hd2]; exact hD 2 (by decide)) with
      ⟨c4, im3, hex3, him3, hld3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x15, hc4_x5⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hex3 him3 hc4_x5
    have hsp3 : c4.regs.X2 = sp := by rw [hc4_x2, hsp2]
    have hd3 : c4.regs.X10 = dp := by rw [hc4_x10, hd2]
    rw [hd2] at him3
    rw [hsp2, hr2 sp hspRel (by omega) hspAl' 2 (by decide) (by decide),
      hr1 sp hspRel (by omega) hspAl' 2 (by decide) (by decide)] at hex3 him3 hc4_x5
    have hr3 := agreeFrom_write_k_as2 im2 im3 dp 2 _ hdHi' hdAl' (by decide) him3
    rcases c3AddMemStep_exec 0x006e true 12 12#32 c4 im3 a3 rfl c3Add_dec.2.2.2.2.1 hld3 hnt4 hnp4
      hc4_pc
      (by rw [hsp3]; exact hS 3 (by decide)) (by rw [hd3]; exact hD 3 (by decide)) with
      ⟨c5, im4, hex4, him4, hld4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x15, hc5_x5⟩
    simp only [↓reduceIte] at hex4 him4 hc5_x5
    have hsp4 : c5.regs.X2 = sp := by rw [hc5_x2, hsp3]
    have hd4 : c5.regs.X10 = dp := by rw [hc5_x10, hd3]
    rw [hd3] at him4
    rw [hsp3, hr3 sp hspRel (by omega) hspAl' 3 (by decide) (by decide),
      hr2 sp hspRel (by omega) hspAl' 3 (by decide) (by decide),
      hr1 sp hspRel (by omega) hspAl' 3 (by decide) (by decide)] at hex4 him4 hc5_x5
    have hr4 := agreeFrom_write_k_as2 im3 im4 dp 3 _ hdHi' hdAl' (by decide) him4
    rcases c3AddMemStep_exec 0x0084 false 16 16#32 c5 im4 a4 rfl c3Add_dec.2.2.2.2.2.1 hld4 hnt5
      hnp5 hc5_pc
      (by rw [hsp4]; exact hS 4 (by decide)) (by rw [hd4]; exact hD 4 (by decide)) with
      ⟨c6, im5, hex5, him5, hld5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x15, hc6_x5⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hex5 him5 hc6_x5
    have hsp5 : c6.regs.X2 = sp := by rw [hc6_x2, hsp4]
    have hd5 : c6.regs.X10 = dp := by rw [hc6_x10, hd4]
    rw [hd4] at him5
    rw [hsp4, hr4 sp hspRel (by omega) hspAl' 4 (by decide) (by decide),
      hr3 sp hspRel (by omega) hspAl' 4 (by decide) (by decide),
      hr2 sp hspRel (by omega) hspAl' 4 (by decide) (by decide),
      hr1 sp hspRel (by omega) hspAl' 4 (by decide) (by decide)] at hex5 him5 hc6_x5
    have hr5 := agreeFrom_write_k_as2 im4 im5 dp 4 _ hdHi' hdAl' (by decide) him5
    rcases c3AddMemStep_exec 0x009a true 20 20#32 c6 im5 a5 rfl c3Add_dec.2.2.2.2.2.2.1 hld5 hnt6
      hnp6 hc6_pc
      (by rw [hsp5]; exact hS 5 (by decide)) (by rw [hd5]; exact hD 5 (by decide)) with
      ⟨c7, im6, hex6, him6, hld6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x15, hc7_x5⟩
    simp only [↓reduceIte] at hex6 him6 hc7_x5
    have hsp6 : c7.regs.X2 = sp := by rw [hc7_x2, hsp5]
    have hd6 : c7.regs.X10 = dp := by rw [hc7_x10, hd5]
    rw [hd5] at him6
    rw [hsp5, hr5 sp hspRel (by omega) hspAl' 5 (by decide) (by decide),
      hr4 sp hspRel (by omega) hspAl' 5 (by decide) (by decide),
      hr3 sp hspRel (by omega) hspAl' 5 (by decide) (by decide),
      hr2 sp hspRel (by omega) hspAl' 5 (by decide) (by decide),
      hr1 sp hspRel (by omega) hspAl' 5 (by decide) (by decide)] at hex6 him6 hc7_x5
    have hr6 := agreeFrom_write_k_as2 im5 im6 dp 5 _ hdHi' hdAl' (by decide) him6
    rcases c3AddTail_exec c7 im6 a6 hld6 hnt7 hnp7 hc7_pc
      (by rw [hsp6]; exact hS 6 (by decide)) (by rw [hsp6]; exact h96)
      (by rw [hd6]; exact hD 6 (by decide)) (by rw [hd6]; exact hD 7 (by decide)) with
      ⟨c8, im7, im8, hex7, him7, him8, hld8, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10⟩
    have h96Eq : im6.readWord ((sp + 96#32).extractLsb' 2 10) =
        im0.readWord ((sp + 96#32).extractLsb' 2 10) := by
      rw [h96Pres _ _ 5 _ (by decide) him6, h96Pres _ _ 4 _ (by decide) him5,
        h96Pres _ _ 3 _ (by decide) him4, h96Pres _ _ 2 _ (by decide) him3,
        h96Pres _ _ 1 _ (by decide) him2, h96Pres _ _ 0 _ (by decide) him1k]
    have hx15_7 : c7.regs.X15 = c1.regs.X15 := by
      rw [hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    rw [hd6] at him7 him8
    rw [hx15_7] at him8
    rw [hsp6, h96Eq] at hex7
    rw [hsp6] at him7 him8
    rw [hr6 sp hspRel (by omega) hspAl' 6 (by decide) (by decide),
      hr5 sp hspRel (by omega) hspAl' 6 (by decide) (by decide),
      hr4 sp hspRel (by omega) hspAl' 6 (by decide) (by decide),
      hr3 sp hspRel (by omega) hspAl' 6 (by decide) (by decide),
      hr2 sp hspRel (by omega) hspAl' 6 (by decide) (by decide),
      hr1 sp hspRel (by omega) hspAl' 6 (by decide) (by decide)] at hex7 him7 him8
    have hcomp := ((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7
    dsimp only
    rw [readWords8_eq2]
    have htr : ∀ b0 b1 b2 b3 b4 b5 b6 b7 ev,
        (((((((([(0x0008#32, BioIoOp.pure), (0x000a#32, .fifoPush 2 b7),
            (0x000c#32, .fifoPop 3 a7)] ++
          purePcs ([0x000e, 0x0010, 0x0014, 0x0018, 0x001a, 0x001c, 0x0020, 0x0024, 0x0028].map
            (BitVec.ofNat 32))) ++
          pfAddStepATr 0x002c 2 3 b0 a0) ++ pfAddStepBTr 0x0042 2 3 b1 a1) ++
          pfAddStepATr 0x0058 2 3 b2 a2) ++ pfAddStepBTr 0x006e 2 3 b3 a3) ++
          pfAddStepATr 0x0084 2 3 b4 a4) ++ pfAddStepBTr 0x009a 2 3 b5 a5) ++
          [(0x00b0#32, .pure), (0x00b2#32, .fifoPush 2 b6), (0x00b4#32, .fifoPop 3 a6),
           (0x00b6#32, .pure), (0x00b8#32, .pure), (0x00bc#32, .pure), (0x00be#32, .pure),
           (0x00c0#32, .evSet ev),
           (0x00c2#32, .pure), (0x00c4#32, .pure), (0x00c8#32, .pure), (0x00ca#32, .pure),
           (0x00cc#32, .pure), (0x00ce#32, .pure), (0x00d0#32, .pure)]) =
        c3FeAddX19Tr [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7] ev :=
      fun _ _ _ _ _ _ _ _ _ => by simp only [c3FeAddX19Tr, List.append_assoc]
    rw [htr] at hcomp
    have hag := agreeOutside_write8_as2 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
      im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8
    have hrd : readWords im8 dp 8 = pfAdd8
        [im0.readWord (sp.extractLsb' 2 10), im0.readWord ((sp + 4#32).extractLsb' 2 10),
         im0.readWord ((sp + 8#32).extractLsb' 2 10), im0.readWord ((sp + 12#32).extractLsb' 2 10),
         im0.readWord ((sp + 16#32).extractLsb' 2 10), im0.readWord ((sp + 20#32).extractLsb' 2 10),
         im0.readWord ((sp + 24#32).extractLsb' 2 10), im0.readWord ((sp + 28#32).extractLsb' 2 10)]
        [a0, a1, a2, a3, a4, a5, a6, a7] := by
      rw [readWord_write8_as2 im0 dp hdHi' hdAl' _ _ _ _ _ _ _ _
        im1 im2 im3 im4 im5 im6 im7 im8 him1 him2 him3 him4 him5 him6 him7 him8]
      dsimp only [pfAdd8]
      rw [hc7_x5, hc6_x5, hc5_x5, hc4_x5, hc3_x5, hc2_x5, hc1_x5, hc1_x15]
    have hx1_7 : c7.regs.X1 = c0.regs.X1 := by
      rw [hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1]
    exact ⟨c8, im8, hcomp, hld8, hag, hrd, hnt8, hnp8,
      by rw [hc8_pc, hx1_7], by rw [hc8_x1, hx1_7], by rw [hc8_x2, hsp6], by rw [hc8_x10, hd6]⟩

end

/-! ## 4. Core 3 `fe_sub_x19_a` (`0x00d4 -> 0x0984 = c3_fe_sqr_stream_t`) -/

private noncomputable def c3SubHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x00d4, .fifoPop .x13 3, 2), (0x00d6, .fifoPush 2 .x12, 2),
   (0x00d8, .bin .sltu .x5 .x13 .x12, 4), (0x00dc, .bin .sub .x13 .x13 .x12, 2),
   (0x00de, .imm .slli .x5 .x5 1, 2), (0x00e0, .imm .srli .x6 .x13 31, 4),
   (0x00e4, .bin .sub .x5 .x5 .x6, 4), (0x00e8, .imm .addi .x5 .x5 1, 2),
   (0x00ea, .imm .addi .x6 .x0 19, 2), (0x00ec, .bin .mul .x5 .x5 .x6, 4),
   (0x00f0, .imm .lui .x15 .x0 524288, 4), (0x00f4, .bin .or .x15 .x15 .x13, 2)]

private noncomputable def c3SubLimbOps (pc : Nat) (dst : Kraken.RISCV.Reg) (ofs : Int64) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x14 .x10 ofs, 2), (pc + 2, .fifoPush 2 .x14, 2),
   (pc + 4, .fifoPop .x13 3, 2), (pc + 6, .bin .sltu .x6 .x13 .x5, 4),
   (pc + 10, .bin .sub .x13 .x13 .x5, 4), (pc + 14, .bin .sltu .x5 .x13 .x14, 4),
   (pc + 18, .bin .sub .x13 .x13 .x14, 2), (pc + 20, .bin .add dst .x0 .x13, 2),
   (pc + 22, .bin .add .x5 .x5 .x6, 2)]

private noncomputable def c3SubTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0186, .lw .x14 .x10 24, 2), (0x0188, .fifoPush 2 .x14, 2),
   (0x018a, .fifoPop .x13 3, 2), (0x018c, .bin .sltu .x6 .x13 .x5, 4),
   (0x0190, .bin .sub .x13 .x13 .x5, 4), (0x0194, .bin .sltu .x5 .x13 .x14, 4),
   (0x0198, .bin .sub .x13 .x13 .x14, 2), (0x019a, .bin .add .x26 .x0 .x13, 2),
   (0x019c, .bin .add .x5 .x5 .x6, 4), (0x01a0, .bin .sub .x27 .x15 .x5, 4)]

private theorem c3Sub_dec :
    decodeSLBlock4 3 0x00d4 12 = some c3SubHeadOps ∧
    decodeSLBlock4 3 0x00f6 9 = some (c3SubLimbOps 0x00f6 .x11 0) ∧
    decodeSLBlock4 3 0x010e 9 = some (c3SubLimbOps 0x010e .x12 4) ∧
    decodeSLBlock4 3 0x0126 9 = some (c3SubLimbOps 0x0126 .x8 8) ∧
    decodeSLBlock4 3 0x013e 9 = some (c3SubLimbOps 0x013e .x9 12) ∧
    decodeSLBlock4 3 0x0156 9 = some (c3SubLimbOps 0x0156 .x3 16) ∧
    decodeSLBlock4 3 0x016e 9 = some (c3SubLimbOps 0x016e .x4 20) ∧
    decodeSLBlock4 3 0x0186 10 = some c3SubTailOps ∧
    checkJal4At 3 0x01a4 .x0 2016 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3SubHead_exec (c0 : BioCoreState) (im0 : Imem) (a7 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00d4#32) :
    let b7 := c0.regs.X12
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let bor0 := ((br <<< 1) - d7.ushiftRight 31 + 1#32) * 19#32
    let hi7 := 0x80000000#32 ||| d7
    ∃ c1 : BioCoreState,
      CoreIoExec 3 ([(0x00d4#32, .fifoPop 3 a7), (0x00d6#32, .fifoPush 2 b7)] ++
        purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e8, 0x00ea, 0x00ec, 0x00f0,
          0x00f4].map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x00f6#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X5 = bor0 ∧ c1.regs.X15 = hi7 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  have h1' : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h19' : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h524' : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x00d4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hx := coreIoExec_of_slBlock4 3 12 0x00d4 c3SubHeadOps c0' im0 [a7] c3Sub_dec.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubHeadOps, Mini4Pre, execMini4, List.headD, List.tail]
      exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3SubHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, _, _, _, _⟩
  simp only [h1', h19', h524', BitVec.zero_add] at hex
  exact ⟨_, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3SubLimb_exec (pc : Nat) (dst : Kraken.RISCV.Reg) (ofs : Int64) (ofsBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (av : BitVec 32)
    (hdst : dst = .x11 ∨ dst = .x12 ∨ dst = .x8 ∨ dst = .x9 ∨ dst = .x3 ∨ dst = .x4)
    (hofs : ofs.toBitVec.setWidth 32 = ofsBv)
    (hd : decodeSLBlock4 3 pc 9 = some (c3SubLimbOps pc dst ofs))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hSrc : isLocalWordAddr (c0.regs.X10 + ofsBv)) :
    let bv := im0.readWord ((c0.regs.X10 + ofsBv).extractLsb' 2 10)
    let st := pfSubStep av bv c0.regs.X5
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (pfSubStreamStepTr pc 2 3 bv av)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X15 = c0.regs.X15 ∧ c1.regs.X5 = st.2 ∧ getSReg c1 dst = st.1 ∧
      (dst ≠ .x11 → c1.regs.X11 = c0.regs.X11) ∧ (dst ≠ .x12 → c1.regs.X12 = c0.regs.X12) ∧
      (dst ≠ .x8 → c1.regs.X8 = c0.regs.X8) ∧ (dst ≠ .x9 → c1.regs.X9 = c0.regs.X9) ∧
      (dst ≠ .x3 → c1.regs.X3 = c0.regs.X3) ∧ (dst ≠ .x4 → c1.regs.X4 = c0.regs.X4) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hSrc ⊢; subst tr; subst pw; subst pc'
  rcases hdst with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 3 9 pc _ c0' im0 [av] hd hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubLimbOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [hofs]
      exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)
    dsimp only [evalSLBlock4, c3SubLimbOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at hx
    rcases hx with ⟨hex, _, _, _, _⟩
    simp only [hofs, BitVec.zero_add, bv32_add_ofNat_as2] at hex
    dsimp only [pfSubStep, pfSubStreamStepTr, getSReg, BioRegs.get]
    exact ⟨_, by simpa only [Nat.add_assoc] using hex, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h⟩

private theorem c3SubTail_exec (c0 : BioCoreState) (im0 : Imem) (a6 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0186#32) (h24 : isLocalWordAddr (c0.regs.X10 + 24#32)) :
    let b6 := im0.readWord ((c0.regs.X10 + 24#32).extractLsb' 2 10)
    let st := pfSubStep a6 b6 c0.regs.X5
    let r7 := c0.regs.X15 - st.2
    ∃ c1 : BioCoreState,
      CoreIoExec 3 [(0x0186#32, .pure), (0x0188#32, .fifoPush 2 b6), (0x018a#32, .fifoPop 3 a6),
        (0x018c#32, .pure), (0x0190#32, .pure), (0x0194#32, .pure), (0x0198#32, .pure),
        (0x019a#32, .pure), (0x019c#32, .pure), (0x01a0#32, .pure), (0x01a4#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0984#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
        [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
         c0.regs.X3, c0.regs.X4, st.1, r7] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h24 ⊢; subst tr; subst pw; subst pc'
  have h24' : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0186#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h1 := coreIoExec_of_slBlock4 3 10 0x0186 c3SubTailOps c0' im0 [a6]
    c3Sub_dec.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3SubTailOps, Mini4Pre, execMini4, getSReg, BioRegs.get,
        List.headD, List.tail, c0']
      rw [h24']
      exact ⟨h24, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c3SubTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, c0'] at h1
  rcases h1 with ⟨hex1, hld1, _, _, _⟩
  simp only [h24', BitVec.zero_add] at hex1
  let b6 := im0.readWord ((x10 + 24#32).extractLsb' 2 10)
  let b1 : BitVec 32 := if a6.ult x5 then 1#32 else 0#32
  let d1 := a6 - x5
  let b2 : BitVec 32 := if d1.ult b6 then 1#32 else 0#32
  let c1' : BioCoreState :=
    ⟨0x01a4#32, ⟨x1, x2, x3, x4, b2 + b1, b1, x7, x8, x9, x10, x11, x12, d1 - b6, b6, x15⟩,
     d1 - b6, x15 - (b2 + b1), false, none⟩
  have hexJ := coreIoExec_jal4_tgt 3 0x01a4 .x0 2016 2 (0x01a4#32 + 2#32) 0x0984#32 c1' im0
    c3Sub_dec.2.2.2.2.2.2.2.2 rfl (by decide) hld1 rfl rfl rfl
  have hcomp := hex1.trans hexJ
  simp only [List.cons_append, List.nil_append] at hcomp
  dsimp only [pfSubStep]
  exact ⟨_, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Core 3 `fe_sub_x19_a` (`0x00d4 -> 0x0984 = c3_fe_sqr_stream_t`, reads `a2 = CB[7]` live,
    Zero-Kraken-TCB).** -/
theorem fe_sub_x19_a_head_exec (c0 : BioCoreState) (im0 : Imem) (da : List (BitVec 32))
    (hda : da.length = 8)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x00d4#32)
    (hbHi : c0.regs.X10.toNat + 32 ≤ 0x1000) (hbAl : c0.regs.X10.toNat % 4 = 0)
    (hb7 : c0.regs.X12 = im0.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10)) :
    let cb := readWords im0 c0.regs.X10 8
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (c3FeSubX19AHeadTr da cb)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0984#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] = pfSub8 da cb := by
  match da, hda with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    let bp := c0.regs.X10
    have hbHi' : bp.toNat + 32 ≤ 0x1000 := hbHi; have hbAl' : bp.toNat % 4 = 0 := hbAl
    have hL : ∀ k, k < 8 → isLocalWordAddr (bp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isLocalWordAddr_ofs_as2 bp (4 * k) (by omega) hbAl' (by omega)
    rcases c3SubHead_exec c0 im0 a7 hload hnt hnp hpc with
      ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x10, hc1_x5, hc1_x15⟩
    rcases c3SubLimb_exec 0x00f6 .x11 0 0#32 c1 im0 a0 (Or.inl rfl) rfl c3Sub_dec.2.1
      hload hnt1 hnp1 hc1_pc (by rw [hc1_x10]; exact hL 0 (by decide)) with
      ⟨c2, hex1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x10, hc2_x15, hc2_x5, hc2_r,
       _, _, _, _, _, _⟩
    rcases c3SubLimb_exec 0x010e .x12 4 4#32 c2 im0 a1 (Or.inr (Or.inl rfl)) rfl c3Sub_dec.2.2.1
      hload hnt2 hnp2 hc2_pc (by rw [hc2_x10, hc1_x10]; exact hL 1 (by decide)) with
      ⟨c3, hex2, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_x15, hc3_x5, hc3_r,
       hc3_x11, _, _, _, _, _⟩
    rcases c3SubLimb_exec 0x0126 .x8 8 8#32 c3 im0 a2 (Or.inr (Or.inr (Or.inl rfl))) rfl
      c3Sub_dec.2.2.2.1 hload hnt3 hnp3 hc3_pc
      (by rw [hc3_x10, hc2_x10, hc1_x10]; exact hL 2 (by decide)) with
      ⟨c4, hex3, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x10, hc4_x15, hc4_x5, hc4_r,
       hc4_x11, hc4_x12, _, _, _, _⟩
    rcases c3SubLimb_exec 0x013e .x9 12 12#32 c4 im0 a3
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl c3Sub_dec.2.2.2.2.1 hload hnt4 hnp4 hc4_pc
      (by rw [hc4_x10, hc3_x10, hc2_x10, hc1_x10]; exact hL 3 (by decide)) with
      ⟨c5, hex4, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, hc5_x10, hc5_x15, hc5_x5, hc5_r,
       hc5_x11, hc5_x12, hc5_x8, _, _, _⟩
    rcases c3SubLimb_exec 0x0156 .x3 16 16#32 c5 im0 a4
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl c3Sub_dec.2.2.2.2.2.1 hload hnt5 hnp5
      hc5_pc (by rw [hc5_x10, hc4_x10, hc3_x10, hc2_x10, hc1_x10]; exact hL 4 (by decide)) with
      ⟨c6, hex5, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, hc6_x10, hc6_x15, hc6_x5, hc6_r,
       hc6_x11, hc6_x12, hc6_x8, hc6_x9, _, _⟩
    rcases c3SubLimb_exec 0x016e .x4 20 20#32 c6 im0 a5
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl c3Sub_dec.2.2.2.2.2.2.1 hload hnt6 hnp6
      hc6_pc (by rw [hc6_x10, hc5_x10, hc4_x10, hc3_x10, hc2_x10,
        hc1_x10]; exact hL 5 (by decide)) with
      ⟨c7, hex6, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x15, hc7_x5, hc7_r,
       hc7_x11, hc7_x12, hc7_x8, hc7_x9, hc7_x3, _⟩
    have hc7b : c7.regs.X10 = bp := by
      rw [hc7_x10, hc6_x10, hc5_x10, hc4_x10, hc3_x10, hc2_x10, hc1_x10]
    rcases c3SubTail_exec c7 im0 a6 hload hnt7 hnp7 hc7_pc (by rw [hc7b]; exact hL 6 (by decide))
      with
      ⟨c8, hex7, hnt8, hnp8, hc8_pc, hc8_x1, hc8_x2, hc8_x10, hc8_res⟩
    dsimp only [getSReg, BioRegs.get] at hc2_r hc3_r hc4_r hc5_r hc6_r hc7_r
    have hb2 : c2.regs.X10 = bp := by rw [hc2_x10, hc1_x10]
    have hb3 : c3.regs.X10 = bp := by rw [hc3_x10, hb2]
    have hb4 : c4.regs.X10 = bp := by rw [hc4_x10, hb3]
    have hb5 : c5.regs.X10 = bp := by rw [hc5_x10, hb4]
    have hb6 : c6.regs.X10 = bp := by rw [hc6_x10, hb5]
    have hx15_7 : c7.regs.X15 = c1.regs.X15 := by
      rw [hc7_x15, hc6_x15, hc5_x15, hc4_x15, hc3_x15, hc2_x15]
    have hr0 : c7.regs.X11 = c2.regs.X11 := by
      rw [hc7_x11 (by decide), hc6_x11 (by decide), hc5_x11 (by decide), hc4_x11 (by decide),
        hc3_x11 (by decide)]
    have hr1 : c7.regs.X12 = c3.regs.X12 := by
      rw [hc7_x12 (by decide), hc6_x12 (by decide), hc5_x12 (by decide), hc4_x12 (by decide)]
    have hr2 : c7.regs.X8 = c4.regs.X8 := by
      rw [hc7_x8 (by decide), hc6_x8 (by decide), hc5_x8 (by decide)]
    have hr3 : c7.regs.X9 = c5.regs.X9 := by rw [hc7_x9 (by decide), hc6_x9 (by decide)]
    have hr4 : c7.regs.X3 = c6.regs.X3 := hc7_x3 (by decide)
    rw [hb7] at hex0 hc1_x5 hc1_x15
    rw [hc1_x10, BitVec.add_zero] at hex1 hc2_r hc2_x5
    rw [hb2] at hex2 hc3_r hc3_x5
    rw [hb3] at hex3 hc4_r hc4_x5
    rw [hb4] at hex4 hc5_r hc5_x5
    rw [hb5] at hex5 hc6_r hc6_x5
    rw [hb6] at hex6 hc7_r hc7_x5
    rw [hc7b] at hex7 hc8_res
    rw [hx15_7, hr0, hr1, hr2, hr3, hr4] at hc8_res
    rw [hc1_x5] at hc2_r hc2_x5
    rw [hc2_x5] at hc3_r hc3_x5
    rw [hc3_x5] at hc4_r hc4_x5
    rw [hc4_x5] at hc5_r hc5_x5
    rw [hc5_x5] at hc6_r hc6_x5
    rw [hc6_x5] at hc7_r hc7_x5
    rw [hc2_r, hc3_r, hc4_r, hc5_r, hc6_r, hc7_r, hc7_x5, hc1_x15] at hc8_res
    have hcomp := ((((((hex0.trans hex1).trans hex2).trans hex3).trans hex4).trans hex5).trans
      hex6).trans hex7
    dsimp only
    rw [readWords8_eq2]
    dsimp only [pfSub8]
    have htr : ∀ b0 b1 b2 b3 b4 b5 b6 b7,
        ((((((((([(0x00d4#32, BioIoOp.fifoPop 3 a7), (0x00d6#32, .fifoPush 2 b7)] ++
          purePcs ([0x00d8, 0x00dc, 0x00de, 0x00e0, 0x00e4, 0x00e8, 0x00ea, 0x00ec, 0x00f0,
            0x00f4].map (BitVec.ofNat 32))) ++
          pfSubStreamStepTr 0x00f6 2 3 b0 a0) ++ pfSubStreamStepTr 0x010e 2 3 b1 a1) ++
          pfSubStreamStepTr 0x0126 2 3 b2 a2) ++ pfSubStreamStepTr 0x013e 2 3 b3 a3) ++
          pfSubStreamStepTr 0x0156 2 3 b4 a4) ++ pfSubStreamStepTr 0x016e 2 3 b5 a5) ++
          [(0x0186#32, .pure), (0x0188#32, .fifoPush 2 b6), (0x018a#32, .fifoPop 3 a6),
           (0x018c#32, .pure), (0x0190#32, .pure), (0x0194#32, .pure), (0x0198#32, .pure),
           (0x019a#32, .pure), (0x019c#32, .pure), (0x01a0#32, .pure), (0x01a4#32, .pure)])) =
        c3FeSubX19AHeadTr [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] :=
      fun _ _ _ _ _ _ _ _ => by simp only [c3FeSubX19AHeadTr, List.append_assoc]
    rw [htr] at hcomp
    exact ⟨c8, hcomp, hnt8, hnp8, hc8_pc,
      by rw [hc8_x1, hc7_x1, hc6_x1, hc5_x1, hc4_x1, hc3_x1, hc2_x1, hc1_x1],
      by rw [hc8_x2, hc7_x2, hc6_x2, hc5_x2, hc4_x2, hc3_x2, hc2_x2, hc1_x2],
      by rw [hc8_x10, hc7b], hc8_res⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
