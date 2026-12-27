/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedFifoAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Shared Core 0 / Core 1 `sg_update_de` (`Ed25519_4Bio.SharedSgDe`)

Zero-Kraken-TCB verified `CoreIoExec` specification of `sg_update_de` (`0x0586` on C0, `0x0588`
on C1) proven **once** for both Core 0 and Core 1.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside readWords_eq_of_agreeOutside getSReg setSReg)

/-! ## 5. Shared `sg_update_de` (`0x0586` on C0, `0x0588` on C1) -/

private noncomputable def sgDeInitOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b, .imm .addi .x5 .x0 0, 2), (b + 2, .imm .addi .x6 .x0 8, 2)]

private noncomputable def sgDeP1AOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 4, .lw .x13 .x11 0, 2), (b + 6, .lw .x14 .x12 0, 2),
   (b + 8, .bin .mul .x15 .x8 .x13, 4), (b + 12, .bin .mulhsu .x3 .x8 .x13, 4),
   (b + 16, .bin .mul .x13 .x9 .x14, 4), (b + 20, .bin .mulhsu .x4 .x9 .x14, 4)]

private noncomputable def sgDeP1BOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 24, .bin .add .x15 .x15 .x13, 2), (b + 26, .imm .addi .x11 .x11 4, 2),
   (b + 28, .bin .sltu .x13 .x15 .x13, 4), (b + 32, .bin .add .x15 .x15 .x5, 2),
   (b + 34, .imm .addi .x12 .x12 4, 2), (b + 36, .bin .sltu .x14 .x15 .x5, 4)]

private noncomputable def sgDeP1COps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 40, .imm .srai .x5 .x5 31, 4), (b + 44, .bin .add .x3 .x3 .x4, 2),
   (b + 46, .bin .add .x5 .x5 .x3, 2), (b + 48, .bin .add .x5 .x5 .x13, 2),
   (b + 50, .bin .add .x5 .x5 .x14, 2), (b + 52, .sw .x15 .x10 0, 2),
   (b + 54, .imm .addi .x10 .x10 4, 2), (b + 56, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgDeMidA1Ops (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 62, .imm .addi .x10 .x10 (-32), 2), (b + 64, .bin .add .x8 .x0 .x5, 2),
   (b + 66, .imm .srli .x13 .x15 31, 4), (b + 70, .imm .slli .x8 .x8 1, 2),
   (b + 72, .bin .or .x8 .x8 .x13, 2), (b + 74, .imm .slli .x15 .x15 1, 2),
   (b + 76, .imm .xori .x13 .x15 (-1), 4)]

private noncomputable def sgDeMidA2Ops (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 80, .imm .srli .x13 .x13 31, 2), (b + 82, .bin .sub .x8 .x8 .x13, 2),
   (b + 84, .imm .srli .x15 .x15 1, 2), (b + 86, .imm .slli .x13 .x13 31, 2),
   (b + 88, .bin .or .x15 .x15 .x13, 2), (b + 90, .sw .x15 .x10 28, 2)]

private noncomputable def sgDeMidBOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 92, .imm .addi .x13 .x0 19, 2), (b + 94, .bin .mul .x14 .x8 .x13, 4),
   (b + 98, .bin .mulh .x15 .x8 .x13, 4), (b + 102, .bin .add .x11 .x0 .x10, 2),
   (b + 104, .imm .addi .x5 .x0 0, 2), (b + 106, .imm .addi .x12 .x0 8, 2)]

private noncomputable def sgDeP2AOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 108, .lw .x13 .x11 0, 2), (b + 110, .bin .add .x13 .x13 .x14, 2),
   (b + 112, .bin .sltu .x4 .x13 .x14, 4), (b + 116, .bin .add .x13 .x13 .x5, 2),
   (b + 118, .sw .x13 .x11 0, 2), (b + 120, .bin .sltu .x5 .x13 .x5, 4)]

private noncomputable def sgDeP2BOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 124, .bin .add .x5 .x5 .x4, 2), (b + 126, .bin .add .x14 .x0 .x15, 2),
   (b + 128, .imm .srai .x15 .x15 31, 2), (b + 130, .imm .addi .x11 .x11 4, 2),
   (b + 132, .imm .addi .x12 .x12 (-1), 2)]

private theorem sgDe_dec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1) :
    let b := sgDeBase cid
    decodeSLBlock4 cid b 2 = some (sgDeInitOps b) ∧
    decodeSLBlock4 cid (b + 4) 6 = some (sgDeP1AOps b) ∧
    decodeSLBlock4 cid (b + 24) 6 = some (sgDeP1BOps b) ∧
    decodeSLBlock4 cid (b + 40) 8 = some (sgDeP1COps b) ∧
    checkBranch4At cid (b + 58) 1 .x6 .x0 (-54) 4 = true ∧
    decodeSLBlock4 cid (b + 62) 7 = some (sgDeMidA1Ops b) ∧
    decodeSLBlock4 cid (b + 80) 6 = some (sgDeMidA2Ops b) ∧
    decodeSLBlock4 cid (b + 92) 6 = some (sgDeMidBOps b) ∧
    decodeSLBlock4 cid (b + 108) 6 = some (sgDeP2AOps b) ∧
    decodeSLBlock4 cid (b + 124) 5 = some (sgDeP2BOps b) ∧
    checkBranch4At cid (b + 134) 1 .x12 .x0 (-26) 2 = true ∧
    checkJalr4At cid (b + 136) .x1 = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv32_xori_neg1_srli31 (x : BitVec 32) :
    ((x <<< 1) ^^^ 0xffffffff#32).ushiftRight 31 = (x <<< 1).ushiftRight 31 ^^^ 1#32 := by
  have hx : ((x <<< 1) ^^^ 0xffffffff#32).toNat = 2 ^ 32 - 1 - (x <<< 1).toNat := by
    have hxor : ∀ y : BitVec 32, (y ^^^ 0xffffffff#32).toNat + y.toNat = 2 ^ 32 - 1 := by
      intro y
      have hff : ∀ i < 32, (0xffffffff#32 : BitVec 32).getLsbD i = true := by
        intro i hi
        have : ∀ j : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD j.val = true := by decide
        exact this ⟨i, hi⟩
      have hand : (y ^^^ 0xffffffff#32) &&& y = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, hff i hi]
      have hor : (y ^^^ 0xffffffff#32) ||| y = 0xffffffff#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_or, BitVec.getLsbD_xor, hff i hi]
      have hadd := BitVec.add_eq_or_of_and_eq_zero _ _ hand
      rw [hor] at hadd
      have ht := congrArg BitVec.toNat hadd
      rw [BitVec.toNat_add] at ht
      have hlt1 := (y ^^^ 0xffffffff#32).isLt
      have hlt2 := y.isLt
      have hffN : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
      rw [hffN] at ht
      omega
    have := hxor (x <<< 1)
    omega
  apply BitVec.eq_of_toNat_eq
  have hlt := (x <<< 1).isLt
  have hL : (((x <<< 1) ^^^ 0xffffffff#32).ushiftRight 31).toNat =
      (2 ^ 32 - 1 - (x <<< 1).toNat) / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow, hx]
  have hR1 : ((x <<< 1).ushiftRight 31).toNat = (x <<< 1).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbit : (x <<< 1).ushiftRight 31 = 0#32 ∨ (x <<< 1).ushiftRight 31 = 1#32 := by
    by_cases h : (x <<< 1).toNat < 2 ^ 31
    · left; apply BitVec.eq_of_toNat_eq; rw [hR1]; change _ = 0; omega
    · right; apply BitVec.eq_of_toNat_eq; rw [hR1]; change _ = 1; omega
  rw [hL]
  rcases hbit with hb | hb
  · have : (x <<< 1).toNat / 2 ^ 31 = 0 := by rw [← hR1, hb]; rfl
    rw [hb]; change _ = 1; omega
  · have : (x <<< 1).toNat / 2 ^ 31 = 1 := by rw [← hR1, hb]; rfl
    rw [hb]; change _ = 0; omega

private theorem rvMulhsu_eq_bv32Mulhsu (a b : BitVec 32) :
    Kraken.RISCV.rvMulhsu a b = bv32Mulhsu a b := rfl

private theorem rvMulh_eq_bv32Mulh (a b : BitVec 32) :
    Kraken.RISCV.rvMulh a b = bv32Mulh a b := rfl

private theorem srai31_idem (x : BitVec 32) :
    (x.sshiftRight 31).sshiftRight 31 = x.sshiftRight 31 := by
  have hmask : ∀ y : BitVec 32, y.sshiftRight 31 =
    if y.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
    intro y
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, Int.shiftRight_eq_div_pow]
    have hy := y.isLt
    split
    · have : y.toNat < 2 ^ 31 := by omega
      simp only [this, ↓reduceIte, show (0#32 : BitVec 32).toInt = 0 from rfl]; omega
    · have : ¬(y.toNat < 2 ^ 31) := by omega
      simp only [this, ↓reduceIte, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]; omega
  rw [hmask x]
  split <;> decide

private theorem sgDeP1Step_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (cP : BioCoreState) (imP : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h8 : cnt ≤ 8)
    (hldP : coreImemLoaded cid imP) (hntP : cP.trapped = false) (hnpP : cP.pendingWb = none)
    (hpcP : cP.pc = BitVec.ofNat 32 (sgDeBase cid + 4))
    (hcnt : cP.regs.X6 = BitVec.ofNat 32 cnt)
    (hD1 : isLocalWordAddr cP.regs.X11) (hE1 : isLocalWordAddr cP.regs.X12)
    (hO1 : isCoreStackAddr cid cP.regs.X10) :
    let b := sgDeBase cid
    let di := imP.readWord (cP.regs.X11.extractLsb' 2 10)
    let ei := imP.readWord (cP.regs.X12.extractLsb' 2 10)
    let st := sgMacU cP.regs.X8 cP.regs.X9 di ei cP.regs.X5
    ∃ (cP' : BioCoreState) (imP' : Imem),
      CoreIoExec cid (purePcs ([4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48,
        50, 52, 54, 56, 58].map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = cP ∧ im = imP) (fun c im => c = cP' ∧ im = imP') ∧
      imP' = imP.writeWord (cP.regs.X10.extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid imP' ∧ cP'.trapped = false ∧ cP'.pendingWb = none ∧
      cP'.pc = (if cnt - 1 ≠ 0 then BitVec.ofNat 32 (b + 4) else BitVec.ofNat 32 (b + 62)) ∧
      cP'.regs.X1 = cP.regs.X1 ∧ cP'.regs.X2 = cP.regs.X2 ∧
      cP'.regs.X5 = st.2 ∧ cP'.regs.X6 = BitVec.ofNat 32 (cnt - 1) ∧
      cP'.regs.X8 = cP.regs.X8 ∧ cP'.regs.X9 = cP.regs.X9 ∧
      cP'.regs.X10 = cP.regs.X10 + 4#32 ∧ cP'.regs.X11 = cP.regs.X11 + 4#32 ∧
      cP'.regs.X12 = cP.regs.X12 + 4#32 ∧ cP'.regs.X15 = st.1 ∧
      cP'.gpioMask = cP.gpioMask ∧ cP'.eventMask = cP.eventMask := by
  rcases cP with ⟨pcP, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gmP, emP, trP, pwP⟩
  dsimp only at hntP hnpP hpcP hcnt hD1 hE1 hO1 ⊢
  subst trP; subst pwP; subst pcP; subst y6
  have hdec := sgDe_dec cid hcid
  let b := sgDeBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hA := coreIoExec_of_slBlock4 cid 6 (b + 4) (sgDeP1AOps b)
    ⟨BitVec.ofNat 32 (b + 4), ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 cnt, y7, y8, y9, y10, y11,
      y12, y13, y14, y15⟩, gmP, emP, false, none⟩ imP [] hdec.2.1 hldP rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeP1AOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨hD1, hE1, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgDeP1AOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [h0_64, BitVec.add_zero, rvMulhsu_eq_bv32Mulhsu] at hexA
  let di := imP.readWord (y11.extractLsb' 2 10)
  let ei := imP.readWord (y12.extractLsb' 2 10)
  have hpc24 : BitVec.ofNat 32 (b + 4) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (b + 24) := by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  let cA : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 24), ⟨y1, y2, bv32Mulhsu y8 di, bv32Mulhsu y9 ei, y5,
      BitVec.ofNat 32 cnt, y7, y8, y9, y10, y11, y12, y9 * ei, ei, y8 * di⟩, gmP, emP, false, none⟩
  have hB := coreIoExec_of_slBlock4 cid 6 (b + 24) (sgDeP1BOps b) cA imP [] hdec.2.2.1
    hldA rfl rfl rfl (by dsimp only [SLBlock4Pre, sgDeP1BOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgDeP1BOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hldB, _, _, _⟩
  simp only [h4_64] at hexB
  have hpc40 : BitVec.ofNat 32 (b + 24) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (b + 40) := by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  let s1 := y8 * di + y9 * ei
  let k1 : BitVec 32 := if s1.ult (y9 * ei) then 1#32 else 0#32
  let s2 := s1 + y5
  let k2 : BitVec 32 := if s2.ult y5 then 1#32 else 0#32
  let cB : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 40), ⟨y1, y2, bv32Mulhsu y8 di, bv32Mulhsu y9 ei, y5,
      BitVec.ofNat 32 cnt, y7, y8, y9, y10, y11 + 4#32, y12 + 4#32, k1, k2, s2⟩,
     gmP, emP, false, none⟩
  have hC := coreIoExec_of_slBlock4 cid 8 (b + 40) (sgDeP1COps b) cB imP [] hdec.2.2.2.1
    hldB rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeP1COps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cB]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, trivial, trivial, hO1, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgDeP1COps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cB] at hC
  rcases hC with ⟨hexC, hldC, _, hntC, hnpC⟩
  simp only [h0_64, h4_64, hm1_64, BitVec.add_zero,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at hexC
  have hpc58 : BitVec.ofNat 32 (b + 40) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (b + 58) := by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  have hcnt' : BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) :=
    bv32_ofNat_sub1 cnt h1 (by omega)
  let cC : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 58), ⟨y1, y2, bv32Mulhsu y8 di + bv32Mulhsu y9 ei, bv32Mulhsu y9 ei,
      y5.sshiftRight 31 + (bv32Mulhsu y8 di + bv32Mulhsu y9 ei) + k1 + k2,
      BitVec.ofNat 32 (cnt - 1), y7, y8, y9, y10 + 4#32, y11 + 4#32, y12 + 4#32, k1, k2, s2⟩,
     gmP, emP, false, none⟩
  have hBr := coreIoExec_branch4_tgt cid (b + 58) 1 .x6 .x0 (-54) 4
    (BitVec.ofNat 32 (b + 4)) (BitVec.ofNat 32 (b + 62))
      cC (imP.writeWord (y10.extractLsb' 2 10) s2)
    hdec.2.2.2.2.1
    (by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide)
    (by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide)
    (by simpa only [h0_64, BitVec.add_zero] using hldC) rfl rfl rfl
  have hexAB : CoreIoExec cid (purePcs ([4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36].map
      fun o => BitVec.ofNat 32 (b + o)))
      (fun c im => c = ⟨BitVec.ofNat 32 (b + 4), ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 cnt, y7, y8,
        y9, y10, y11, y12, y13, y14, y15⟩, gmP, emP, false, none⟩ ∧ im = imP)
      (fun c im => c = cB ∧ im = imP) := by
    rw [hpc24] at hexA
    rw [hpc40] at hexB
    simpa only [purePcs, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil] using hexA.trans hexB
  have hexC' : CoreIoExec cid (purePcs ([40, 44, 46, 48, 50, 52, 54, 56].map
      fun o => BitVec.ofNat 32 (b + o)))
      (fun c im => c = cB ∧ im = imP)
      (fun c im => c = cC ∧ im = imP.writeWord (y10.extractLsb' 2 10) s2) := by
    rw [hpc58, hcnt'] at hexC
    simpa only [purePcs, List.map_cons, List.map_nil] using hexC
  have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
    have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨
      cnt = 7 ∨ cnt = 8 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨{ cC with pc := (if (getSReg cC .x6 != getSReg cC .x0) = true then
      BitVec.ofNat 32 (b + 4) else BitVec.ofNat 32 (b + 62)) },
    imP.writeWord (y10.extractLsb' 2 10) s2, ?_, rfl,
    by simpa only [h0_64, BitVec.add_zero] using hldC, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simpa only [purePcs, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil] using (hexAB.trans hexC').trans hBr
  · dsimp only [getSReg, BioRegs.get, cC]
    simp only [hcond]
    by_cases hz : cnt - 1 ≠ 0 <;> simp [hz, b]

private theorem sgDeP1Loop_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (u v x10 x11 x12 : BitVec 32)
    (hDLo : x11.toNat + 32 ≤ 0x1000) (hDAl : x11.toNat % 4 = 0)
    (hELo : x12.toNat + 32 ≤ 0x1000) (hEAl : x12.toNat % 4 = 0)
    (hOLo : coreStackBase cid ≤ x10.toNat) (hOHi : x10.toNat + 32 ≤ 0x1000)
    (hOAl : x10.toNat % 4 = 0)
    (hAliasD : x10 = x11 ∨ x10.toNat + 32 ≤ x11.toNat ∨ x11.toNat + 32 ≤ x10.toNat)
    (hAliasE : x10 = x12 ∨ x10.toNat + 32 ≤ x12.toNat ∨ x12.toNat + 32 ≤ x10.toNat)
    (k : Nat) (cP : BioCoreState) (imP : Imem) (acc : BitVec 32) (ds es : List (BitVec 32))
    (hle : k ≤ 8) (hdl : ds.length = k) (hel : es.length = k) (hk1 : 1 ≤ k)
    (hldP : coreImemLoaded cid imP) (hntP : cP.trapped = false) (hnpP : cP.pendingWb = none)
    (hpcP : cP.pc = BitVec.ofNat 32 (sgDeBase cid + 4))
    (hacc : cP.regs.X5 = acc) (hcnt : cP.regs.X6 = BitVec.ofNat 32 k)
    (hu : cP.regs.X8 = u) (hv : cP.regs.X9 = v)
    (h10 : cP.regs.X10 = x10 + BitVec.ofNat 32 (4 * (8 - k)))
    (h11 : cP.regs.X11 = x11 + BitVec.ofNat 32 (4 * (8 - k)))
    (h12 : cP.regs.X12 = x12 + BitVec.ofNat 32 (4 * (8 - k)))
    (hrD : readWords imP (x11 + BitVec.ofNat 32 (4 * (8 - k))) k = ds)
    (hrE : readWords imP (x12 + BitVec.ofNat 32 (4 * (8 - k))) k = es) :
    let b := sgDeBase cid
    let (outL, carryOut) := sgDePass1 u v ds es acc
    ∃ (cP' : BioCoreState) (imP' : Imem),
      CoreIoExec cid (purePcs ((List.replicate k [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36,
        40, 44, 46, 48, 50, 52, 54, 56, 58]).flatten.map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = cP ∧ im = imP) (fun c im => c = cP' ∧ im = imP') ∧
      readWords imP' (x10 + BitVec.ofNat 32 (4 * (8 - k))) k = outL ∧
      imemAgreeOutside imP imP' (x10.toNat / 4 + (8 - k)) (x10.toNat / 4 + 8) ∧
      coreImemLoaded cid imP' ∧ cP'.trapped = false ∧ cP'.pendingWb = none ∧
      cP'.pc = BitVec.ofNat 32 (b + 62) ∧
      cP'.regs.X1 = cP.regs.X1 ∧ cP'.regs.X2 = cP.regs.X2 ∧
      cP'.regs.X5 = carryOut ∧ cP'.regs.X10 = x10 + 32#32 ∧
      cP'.regs.X15 = outL.getLastD 0#32 ∧
      cP'.gpioMask = cP.gpioMask ∧ cP'.eventMask = cP.eventMask := by
  induction k generalizing cP imP acc ds es with
  | zero => omega
  | succ m ih =>
    rcases ds with _ | ⟨di, drest⟩; · simp at hdl
    rcases es with _ | ⟨ei, erest⟩; · simp at hel
    have hDaddr : isLocalWordAddr cP.regs.X11 := by
      rw [h11]; exact isLocalWordAddr_add (by omega) hDAl (by omega)
    have hEaddr : isLocalWordAddr cP.regs.X12 := by
      rw [h12]; exact isLocalWordAddr_add (by omega) hEAl (by omega)
    have hOaddr : isCoreStackAddr cid cP.regs.X10 := by
      rw [h10]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by omega)
    have ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x6, h1x8, h1x9,
      h1x10, h1x11, h1x12, h1x15, h1gm, h1em⟩ :=
      sgDeP1Step_exec cid hcid cP imP (m + 1) (by omega) hle hldP hntP hnpP hpcP hcnt
        hDaddr hEaddr hOaddr
    have hdi : imP.readWord (cP.regs.X11.extractLsb' 2 10) = di := by
      rw [h11]; simp only [readWords, List.cons.injEq] at hrD; exact hrD.1
    have hei : imP.readWord (cP.regs.X12.extractLsb' 2 10) = ei := by
      rw [h12]; simp only [readWords, List.cons.injEq] at hrE; exact hrE.1
    rw [hdi, hei, hu, hv, hacc] at him1 h1x5 h1x15
    have hag1 : imemAgreeOutside imP im1 (x10.toNat / 4 + (8 - (m + 1)))
        (x10.toNat / 4 + (8 - (m + 1)) + 1) := by
      intro w hw
      rw [him1, readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro heq
        have ht := congrArg BitVec.toNat heq
        rw [h10, bv32_idx_add_k x10 (8 - (m + 1)) (by omega) hOAl] at ht
        omega
    have hadd4 : ∀ (p : BitVec 32), p + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        p + BitVec.ofNat 32 (4 * (8 - m)) := fun p => by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases m with
    | zero =>
      have hdnil : drest = [] := List.eq_nil_of_length_eq_zero (by simpa using hdl)
      have henil : erest = [] := List.eq_nil_of_length_eq_zero (by simpa using hel)
      subst hdnil; subst henil
      simp only [sgDePass1, Nat.add_sub_cancel] at *
      refine ⟨c1, im1, ?_, ?_, hag1, hld1, hnt1, hnp1, by simpa using hpc1,
        h1x1, h1x2, h1x5, ?_, h1x15, h1gm, h1em⟩
      · simpa only [Nat.zero_add, List.replicate_one, List.flatten_singleton, purePcs] using hex1
      · simp only [readWords, him1, h10, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      · rw [h1x10, h10]; exact hadd4 x10
    | succ m' =>
      have hstepNext : ∀ (p : BitVec 32) (hAl : p.toNat % 4 = 0) (hHi : p.toNat + 32 ≤ 0x1000)
          (hAlP : x10 = p ∨ x10.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ x10.toNat)
          (hd : BitVec 32) (rs : List (BitVec 32)),
          readWords imP (p + BitVec.ofNat 32 (4 * (8 - (m' + 1 + 1)))) (m' + 1 + 1) = hd :: rs →
          readWords im1 (p + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = rs := by
        intro p hAl hHi hAlP _ rs hread
        simp only [readWords, List.cons.injEq] at hread
        rw [hadd4 p] at hread
        rw [← hread.2]
        apply readWords_eq_of_agreeOutside hag1
        · rw [bv32_add_k_toNat p (4 * (8 - (m' + 1))) (by omega)]; omega
        · rw [bv32_add_k_toNat p (4 * (8 - (m' + 1))) (by omega)]; omega
        · rw [bv32_add_k_toNat p (4 * (8 - (m' + 1))) (by omega)]
          rcases hAlP with rfl | h1 | h2 <;> omega
      have ⟨c2, im2, hex2, hread2, hag2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x10,
        h2x15, h2gm, h2em⟩ :=
        ih c1 im1 (sgMacU u v di ei acc).2 drest erest (by omega) (by simpa using hdl)
          (by simpa using hel) (by omega) hld1 hnt1 hnp1 (by simpa using hpc1) h1x5 h1x6
          (h1x8.trans hu) (h1x9.trans hv) (h1x10.trans (h10 ▸ hadd4 x10))
          (h1x11.trans (h11 ▸ hadd4 x11)) (h1x12.trans (h12 ▸ hadd4 x12))
          (hstepNext x11 hDAl hDLo hAliasD di drest hrD)
          (hstepNext x12 hEAl hELo hAliasE ei erest hrE)
      simp only [sgDePass1]
      refine ⟨c2, im2, ?_, ?_, (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega)).trans
        (imemAgreeOutside_mono hag2 (by omega) (Nat.le_refl _)), hld2, hnt2, hnp2, hpc2,
        h2x1.trans h1x1, h2x2.trans h1x2, h2x5, h2x10, ?_, h2gm.trans h1gm, h2em.trans h1em⟩
      · have hrep : (List.replicate (m' + 1 + 1) [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36,
            40, 44, 46, 48, 50, 52, 54, 56, 58]).flatten =
          [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48, 50, 52, 54, 56, 58] ++
          (List.replicate (m' + 1) [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46,
            48, 50, 52, 54, 56, 58]).flatten := by simp [List.replicate_succ]
        rw [hrep, List.map_append, purePcs, List.map_append]
        exact hex1.trans hex2
      · conv => lhs; unfold readWords
        rw [hadd4 x10, hread2]
        simp only [List.cons.injEq, and_true]
        rw [hag2 _ (.inl (by rw [bv32_idx_add_k x10 (8 - (m' + 1 + 1)) (by omega) hOAl]; omega)),
          him1, h10]
        simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
      · rw [h2x15]
        cases drest with
        | nil => simp at hdl
        | cons _ _ => cases erest with | nil => simp at hel | cons _ _ =>
            simp [sgDePass1, List.getLastD]

private theorem sgDeP2Step_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (cP : BioCoreState) (imP : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h8 : cnt ≤ 8)
    (hldP : coreImemLoaded cid imP) (hntP : cP.trapped = false) (hnpP : cP.pendingWb = none)
    (hpcP : cP.pc = BitVec.ofNat 32 (sgDeBase cid + 108))
    (hcnt : cP.regs.X12 = BitVec.ofNat 32 cnt) (hO1 : isCoreStackAddr cid cP.regs.X11) :
    let b := sgDeBase cid
    let xi := imP.readWord (cP.regs.X11.extractLsb' 2 10)
    let s1 := xi + cP.regs.X14
    let c1 : BitVec 32 := if s1.ult cP.regs.X14 then 1#32 else 0#32
    let s2 := s1 + cP.regs.X5
    let c2 : BitVec 32 := if s2.ult cP.regs.X5 then 1#32 else 0#32
    ∃ (cP' : BioCoreState) (imP' : Imem),
      CoreIoExec cid (purePcs ([108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132,
        134].map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = cP ∧ im = imP) (fun c im => c = cP' ∧ im = imP') ∧
      imP' = imP.writeWord (cP.regs.X11.extractLsb' 2 10) s2 ∧
      coreImemLoaded cid imP' ∧ cP'.trapped = false ∧ cP'.pendingWb = none ∧
      cP'.pc = (if cnt - 1 ≠ 0 then BitVec.ofNat 32 (b + 108) else BitVec.ofNat 32 (b + 136)) ∧
      cP'.regs.X1 = cP.regs.X1 ∧ cP'.regs.X2 = cP.regs.X2 ∧ cP'.regs.X10 = cP.regs.X10 ∧
      cP'.regs.X5 = c2 + c1 ∧ cP'.regs.X11 = cP.regs.X11 + 4#32 ∧
      cP'.regs.X12 = BitVec.ofNat 32 (cnt - 1) ∧ cP'.regs.X14 = cP.regs.X15 ∧
      cP'.regs.X15 = cP.regs.X15.sshiftRight 31 ∧
      cP'.gpioMask = cP.gpioMask ∧ cP'.eventMask = cP.eventMask := by
  rcases cP with ⟨pcP, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gmP, emP, trP, pwP⟩
  dsimp only at hntP hnpP hpcP hcnt hO1 ⊢
  subst trP; subst pwP; subst pcP; subst y12
  have hdec := sgDe_dec cid hcid
  let b := sgDeBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hBA := coreIoExec_of_slBlock4 cid 6 (b + 108) (sgDeP2AOps b)
    ⟨BitVec.ofNat 32 (b + 108), ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11,
      BitVec.ofNat 32 cnt, y13, y14, y15⟩, gmP, emP, false, none⟩ imP []
    hdec.2.2.2.2.2.2.2.2.1 hldP rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeP2AOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨⟨hO1.2.1, hO1.2.2⟩, trivial, trivial, trivial, hO1, trivial, trivial⟩)
  dsimp only [evalSLBlock4, sgDeP2AOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hBA
  rcases hBA with ⟨hexBA, hldBA, _, _, _⟩
  simp only [h0_64, BitVec.add_zero] at hexBA
  have hpc124 : BitVec.ofNat 32 (b + 108) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (b + 124) := by
        dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  let xi := imP.readWord (y11.extractLsb' 2 10)
  let s1 := xi + y14
  let c1 : BitVec 32 := if s1.ult y14 then 1#32 else 0#32
  let s2 := s1 + y5
  let c2 : BitVec 32 := if s2.ult y5 then 1#32 else 0#32
  let im1 := imP.writeWord (y11.extractLsb' 2 10) s2
  let cBA : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 124), ⟨y1, y2, y3, c1, c2, y6, y7, y8, y9, y10, y11,
      BitVec.ofNat 32 cnt, s2, y14, y15⟩, gmP, emP, false, none⟩
  have hBB := coreIoExec_of_slBlock4 cid 5 (b + 124) (sgDeP2BOps b) cBA im1 []
    hdec.2.2.2.2.2.2.2.2.2.1 (by simpa only [h0_64, BitVec.add_zero] using hldBA) rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeP2BOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgDeP2BOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cBA] at hBB
  rcases hBB with ⟨hexBB, hldB, _, hntB, hnpB⟩
  simp only [h4_64, hm1_64, BitVec.zero_add,
    show (31 : Int64).toBitVec.toNat = 31 from rfl] at hexBB
  have hpc134 : BitVec.ofNat 32 (b + 124) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (b + 134) := by
        dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  have hcnt' : BitVec.ofNat 32 cnt + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) :=
    bv32_ofNat_sub1 cnt h1 (by omega)
  let cBB : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 134), ⟨y1, y2, y3, c1, c2 + c1, y6, y7, y8, y9, y10, y11 + 4#32,
      BitVec.ofNat 32 (cnt - 1), s2, y15, y15.sshiftRight 31⟩, gmP, emP, false, none⟩
  have hBr := coreIoExec_branch4_tgt cid (b + 134) 1 .x12 .x0 (-26) 2
    (BitVec.ofNat 32 (b + 108)) (BitVec.ofNat 32 (b + 136)) cBB im1
    hdec.2.2.2.2.2.2.2.2.2.2.1
    (by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide)
    (by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide)
    hldB rfl rfl rfl
  rw [hpc124] at hexBA
  rw [hpc134, hcnt'] at hexBB
  have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
    have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨
      cnt = 7 ∨ cnt = 8 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨{ cBB with pc := (if (getSReg cBB .x12 != getSReg cBB .x0) = true then
      BitVec.ofNat 32 (b + 108) else BitVec.ofNat 32 (b + 136)) },
    im1, ?_, rfl, hldB, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simpa only [purePcs, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil] using (hexBA.trans hexBB).trans hBr
  · dsimp only [getSReg, BioRegs.get, cBB]
    simp only [hcond]
    by_cases hz : cnt - 1 ≠ 0 <;> simp [hz, b]

private theorem sgDeP2Loop_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (x10 : BitVec 32) (hOLo : coreStackBase cid ≤ x10.toNat) (hOHi : x10.toNat + 32 ≤ 0x1000)
    (hOAl : x10.toNat % 4 = 0)
    (k : Nat) (cP : BioCoreState) (imP : Imem) (cin aCur aNext : BitVec 32) (xs : List (BitVec 32))
    (hle : k ≤ 8) (hxl : xs.length = k) (hk1 : 1 ≤ k)
    (hldP : coreImemLoaded cid imP) (hntP : cP.trapped = false) (hnpP : cP.pendingWb = none)
    (hpcP : cP.pc = BitVec.ofNat 32 (sgDeBase cid + 108)) (hcin : cP.regs.X5 = cin)
    (h10 : cP.regs.X10 = x10) (h11 : cP.regs.X11 = x10 + BitVec.ofNat 32 (4 * (8 - k)))
    (h12 : cP.regs.X12 = BitVec.ofNat 32 k) (h14 : cP.regs.X14 = aCur) (h15 : cP.regs.X15 = aNext)
    (hrX : readWords imP (x10 + BitVec.ofNat 32 (4 * (8 - k))) k = xs) :
    let b := sgDeBase cid
    let ys := aCur :: (if k = 1 then [] else aNext :: List.replicate (k - 2) (aNext.sshiftRight 31))
    ∃ (cP' : BioCoreState) (imP' : Imem),
      CoreIoExec cid (purePcs ((List.replicate k [108, 110, 112, 116, 118, 120, 124, 126, 128,
        130, 132, 134]).flatten.map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = cP ∧ im = imP) (fun c im => c = cP' ∧ im = imP') ∧
      readWords imP' (x10 + BitVec.ofNat 32 (4 * (8 - k))) k = sgDeAdd xs ys cin ∧
      imemAgreeOutside imP imP' (x10.toNat / 4 + (8 - k)) (x10.toNat / 4 + 8) ∧
      coreImemLoaded cid imP' ∧ cP'.trapped = false ∧ cP'.pendingWb = none ∧
      cP'.pc = BitVec.ofNat 32 (b + 136) ∧
      cP'.regs.X1 = cP.regs.X1 ∧ cP'.regs.X2 = cP.regs.X2 ∧ cP'.regs.X10 = x10 ∧
      cP'.gpioMask = cP.gpioMask ∧ cP'.eventMask = cP.eventMask := by
  induction k generalizing cP imP cin aCur aNext xs with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨xi, xrest⟩; · simp at hxl
    have hOaddr : isCoreStackAddr cid cP.regs.X11 := by
      rw [h11]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by omega)
    have ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x10, h1x5, h1x11, h1x12,
      h1x14, h1x15, h1gm, h1em⟩ :=
      sgDeP2Step_exec cid hcid cP imP (m + 1) (by omega) hle hldP hntP hnpP hpcP h12 hOaddr
    have hxi : imP.readWord (cP.regs.X11.extractLsb' 2 10) = xi := by
      rw [h11]; simp only [readWords, List.cons.injEq] at hrX; exact hrX.1
    rw [hxi, h14, hcin] at him1 h1x5
    rw [h15] at h1x14 h1x15
    have hag1 : imemAgreeOutside imP im1 (x10.toNat / 4 + (8 - (m + 1)))
        (x10.toNat / 4 + (8 - (m + 1)) + 1) := by
      intro w hw
      rw [him1, readWord_writeWord_ite, beq_false_of_ne]
      · rfl
      · intro heq
        have ht := congrArg BitVec.toNat heq
        rw [h11, bv32_idx_add_k x10 (8 - (m + 1)) (by omega) hOAl] at ht
        omega
    have hadd4 : x10 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        x10 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases m with
    | zero =>
      have hnil : xrest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      refine ⟨c1, im1, ?_, ?_, hag1, hld1, hnt1, hnp1, by simpa using hpc1,
        h1x1, h1x2, h1x10.trans h10, h1gm, h1em⟩
      · simpa only [Nat.zero_add, List.replicate_one, List.flatten_singleton, purePcs] using hex1
      · simp only [readWords, sgDeAdd, ↓reduceIte, him1, h11, readWord_writeWord_ite,
          beq_self_eq_true, ↓reduceIte]
    | succ m' =>
      have hrNext : readWords im1 (x10 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = xrest :=
        by
        simp only [readWords, List.cons.injEq] at hrX
        rw [hadd4] at hrX
        rw [← hrX.2]
        apply readWords_eq_of_agreeOutside hag1
        · rw [bv32_add_k_toNat x10 (4 * (8 - (m' + 1))) (by omega)]; omega
        · rw [bv32_add_k_toNat x10 (4 * (8 - (m' + 1))) (by omega)]; omega
        · rw [bv32_add_k_toNat x10 (4 * (8 - (m' + 1))) (by omega)]; omega
      have ⟨c2, im2, hex2, hread2, hag2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x10, h2gm, h2em⟩ :=
        ih c1 im1 _ aNext (aNext.sshiftRight 31) xrest (by omega) (by simpa using hxl) (by omega)
          hld1 hnt1 hnp1 (by simpa using hpc1) h1x5 (h1x10.trans h10) (h1x11.trans (h11 ▸ hadd4))
          h1x12 h1x14 h1x15 hrNext
      have hrep : (List.replicate (m' + 1 + 1) [108, 110, 112, 116, 118, 120, 124, 126, 128,
          130, 132, 134]).flatten =
        [108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132, 134] ++
        (List.replicate (m' + 1) [108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132,
          134]).flatten := by simp [List.replicate_succ]
      have hys : (if m' + 1 = 1 then [] else aNext.sshiftRight 31 ::
          List.replicate (m' + 1 - 2) ((aNext.sshiftRight 31).sshiftRight 31)) =
          List.replicate m' (aNext.sshiftRight 31) := by
        rw [srai31_idem]
        cases m' with
        | zero => rfl
        | succ k' => simp [List.replicate_succ]
      have hcomm : (if (xi + aCur + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
          (if (xi + aCur).ult aCur then 1#32 else 0#32) =
          (if (xi + aCur).ult aCur then 1#32 else 0#32) +
            (if (xi + aCur + cin).ult cin then 1#32 else 0#32) := BitVec.add_comm _ _
      refine ⟨c2, im2, ?_, ?_, (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega)).trans
        (imemAgreeOutside_mono hag2 (by omega) (Nat.le_refl _)), hld2, hnt2, hnp2, hpc2,
        h2x1.trans h1x1, h2x2.trans h1x2, h2x10, h2gm.trans h1gm, h2em.trans h1em⟩
      · rw [hrep, List.map_append, purePcs, List.map_append]
        exact hex1.trans hex2
      · conv => lhs; unfold readWords
        rw [hadd4, hread2]
        simp only [show ¬(m' + 1 + 1 = 1) by omega, show m' + 1 + 1 - 2 = m' by omega,
          ↓reduceIte, sgDeAdd, hys, hcomm, List.cons.injEq, and_true]
        rw [hag2 _ (.inl (by rw [bv32_idx_add_k x10 (8 - (m' + 1 + 1)) (by omega) hOAl]; omega)),
          him1, h11]
        simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

private theorem sgDeMid_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (x10 : BitVec 32) (hOLo : coreStackBase cid ≤ x10.toNat) (hOHi : x10.toNat + 32 ≤ 0x1000)
    (hOAl : x10.toNat % 4 = 0) (cP1 : BioCoreState) (imP1 : Imem) (t0 w7 : BitVec 32)
    (hldP1 : coreImemLoaded cid imP1) (hntP1 : cP1.trapped = false) (hnpP1 : cP1.pendingWb = none)
    (hpcP1 : cP1.pc = BitVec.ofNat 32 (sgDeBase cid + 62))
    (hp1x5 : cP1.regs.X5 = t0) (hp1x10 : cP1.regs.X10 = x10 + 32#32) (hw7eq : cP1.regs.X15 = w7) :
    let b := sgDeBase cid
    let addP : BitVec 32 := (w7 <<< 1).ushiftRight 31 ^^^ 1#32
    let q : BitVec 32 := ((t0 <<< 1) ||| w7.ushiftRight 31) - addP
    let w7' : BitVec 32 := (w7 <<< 1).ushiftRight 1 ||| (addP <<< 31)
    ∃ (cMB : BioCoreState) (imMA : Imem),
      CoreIoExec cid (purePcs ([62, 64, 66, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90,
        92, 94, 98, 102, 104, 106].map fun o => BitVec.ofNat 32 (b + o)))
        (fun c im => c = cP1 ∧ im = imP1) (fun c im => c = cMB ∧ im = imMA) ∧
      imMA = imP1.writeWord ((x10 + 28#32).extractLsb' 2 10) w7' ∧
      coreImemLoaded cid imMA ∧ cMB.trapped = false ∧ cMB.pendingWb = none ∧
      cMB.pc = BitVec.ofNat 32 (b + 108) ∧
      cMB.regs.X1 = cP1.regs.X1 ∧ cMB.regs.X2 = cP1.regs.X2 ∧
      cMB.regs.X5 = 0#32 ∧ cMB.regs.X10 = x10 ∧ cMB.regs.X11 = x10 ∧ cMB.regs.X12 = 8#32 ∧
      cMB.regs.X14 = q * 19#32 ∧ cMB.regs.X15 = bv32Mulh q 19#32 ∧
      cMB.gpioMask = cP1.gpioMask ∧ cMB.eventMask = cP1.eventMask := by
  rcases cP1 with ⟨pc1, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩,
    gm1, em1, tr1, pw1⟩
  dsimp only at hntP1 hnpP1 hpcP1 hp1x5 hp1x10 hw7eq ⊢
  subst tr1; subst pw1; subst pc1; subst z5; subst z10; subst z15
  have hdec := sgDe_dec cid hcid
  let b := sgDeBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h19_64 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm32_64 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
  have h32m32 : x10 + 32#32 + 0xffffffe0#32 = x10 := by
    rw [BitVec.add_assoc, show (32#32 : BitVec 32) + 0xffffffe0#32 = 0#32 by decide,
      BitVec.add_zero]
  let addP : BitVec 32 := (w7 <<< 1).ushiftRight 31 ^^^ 1#32
  let q : BitVec 32 := ((t0 <<< 1) ||| w7.ushiftRight 31) - addP
  let w7' : BitVec 32 := (w7 <<< 1).ushiftRight 1 ||| (addP <<< 31)
  have hMidA1 := coreIoExec_of_slBlock4 cid 7 (b + 62) (sgDeMidA1Ops b)
    ⟨BitVec.ofNat 32 (b + 62), ⟨z1, z2, z3, z4, t0, z6, z7, z8, z9, x10 + 32#32, z11, z12, z13,
      z14, w7⟩, gm1, em1, false, none⟩ imP1 [] hdec.2.2.2.2.2.1 hldP1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeMidA1Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgDeMidA1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hMidA1
  rcases hMidA1 with ⟨hexMidA1, hldMA1, _, _, _⟩
  have hpc80 : BitVec.ofNat 32 (b + 62) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (b + 80) := by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  simp only [hpc80, hm32_64, h32m32, hm1_64, BitVec.zero_add,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat =
      1 from rfl] at hexMidA1
  let cMA1 : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 80), ⟨z1, z2, z3, z4, t0, z6, z7, (t0 <<< 1) ||| w7.ushiftRight 31, z9,
      x10, z11, z12, (w7 <<< 1) ^^^ 0xffffffff#32, z14, w7 <<< 1⟩, gm1, em1, false, none⟩
  have hMidA2 := coreIoExec_of_slBlock4 cid 6 (b + 80) (sgDeMidA2Ops b) cMA1 imP1 []
    hdec.2.2.2.2.2.2.1 hldMA1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeMidA2Ops, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cMA1]
      rw [h28_64]
      exact ⟨trivial, trivial, trivial, trivial, trivial,
        isCoreStackAddr_add hOLo (by omega) hOAl (by decide), trivial⟩)
  dsimp only [evalSLBlock4, sgDeMidA2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cMA1] at hMidA2
  rcases hMidA2 with ⟨hexMidA2, hldMA2, _, _, _⟩
  have hpc92 : BitVec.ofNat 32 (b + 80) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (b + 92) := by dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  have haddPEq : ((w7 <<< 1) ^^^ 0xffffffff#32).ushiftRight 31 = addP := bv32_xori_neg1_srli31 w7
  simp only [hpc92, h28_64, haddPEq, show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at hexMidA2 hldMA2
  let imMA := imP1.writeWord ((x10 + 28#32).extractLsb' 2 10) w7'
  let cMA2 : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 92), ⟨z1, z2, z3, z4, t0, z6, z7, q, z9, x10, z11, z12, addP <<< 31,
      z14, w7'⟩, gm1, em1, false, none⟩
  have hMidB := coreIoExec_of_slBlock4 cid 6 (b + 92) (sgDeMidBOps b) cMA2 imMA []
    hdec.2.2.2.2.2.2.2.1 hldMA2 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeMidBOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgDeMidBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cMA2] at hMidB
  rcases hMidB with ⟨hexMidB, hldMB, _, _, _⟩
  have hpc108 : BitVec.ofNat 32 (b + 92) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (b + 108) := by
        dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  simp only [hpc108, h19_64, h0_64, h8_64, BitVec.zero_add, rvMulh_eq_bv32Mulh] at hexMidB
  let cMB : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 108), ⟨z1, z2, z3, z4, 0#32, z6, z7, q, z9, x10, x10, 8#32, 19#32,
      q * 19#32, bv32Mulh q 19#32⟩, gm1, em1, false, none⟩
  have hcomp : CoreIoExec cid (purePcs ([62, 64, 66, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90,
      92, 94, 98, 102, 104, 106].map fun o => BitVec.ofNat 32 (b + o)))
      (fun c im => c = ⟨BitVec.ofNat 32 (b + 62), ⟨z1, z2, z3, z4, t0, z6, z7, z8, z9,
        x10 + 32#32, z11, z12, z13, z14, w7⟩, gm1, em1, false, none⟩ ∧ im = imP1)
      (fun c im => c = cMB ∧ im = imMA) :=
    (hexMidA1.trans hexMidA2).trans hexMidB
  exact ⟨cMB, imMA, hcomp, rfl, hldMB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

public section

/-- **Shared `sg_update_de` (`0x0586` on C0, `0x0588` on C1):**
Computes `out = sgUpdateDeBv u v d e` (in-place safe when `outPtr = dPtr` or `outPtr = ePtr`,
with `dPtr` and `ePtr` disjoint!). Preserves `a0 (X10)`, `sp (X2)`, `ra (X1)`, `x26`, `x27`,
and all IMEM outside `outPtr[0..7]`. -/
theorem sg_update_de_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (c0 : BioCoreState) (im0 : Imem) (d e : List (BitVec 32))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (sgDeBase cid))
    (hDLo : c0.regs.X11.toNat + 32 ≤ 0x1000) (hDAl : c0.regs.X11.toNat % 4 = 0)
    (hELo : c0.regs.X12.toNat + 32 ≤ 0x1000) (hEAl : c0.regs.X12.toNat % 4 = 0)
    (hOLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0)
    (hAliasD : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hAliasE : c0.regs.X10 = c0.regs.X12 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X10.toNat)
    (hD : readWords im0 c0.regs.X11 8 = d) (hE : readWords im0 c0.regs.X12 8 = e) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (sgDeTr (sgDeBase cid))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = sgUpdateDeBv c0.regs.X8 c0.regs.X9 d e ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hdLen : d.length = 8 := by rw [← hD, readWords_length]
  have heLen : e.length = 8 := by rw [← hE, readWords_length]
  have hdec := sgDe_dec cid hcid
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDLo hDAl hELo hEAl hOLo hOHi hOAl hAliasD hAliasE hD hE ⊢
  subst tr; subst pw; subst pc'
  let b := sgDeBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hInit := coreIoExec_of_slBlock4 cid 2 b (sgDeInitOps b)
    ⟨BitVec.ofNat 32 b, ⟨x1, x2, x3, x4, x5, x6, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩ im0 [] hdec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, sgDeInitOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, sgDeInitOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hInit
  rcases hInit with ⟨hexInit, hldInit, _, _, _⟩
  have hpc4 : BitVec.ofNat 32 b + 2#32 + 2#32 = BitVec.ofNat 32 (b + 4) := by
    dsimp only [b, sgDeBase]; rcases hcid with rfl | rfl <;> decide
  simp only [h0_64, h8_64, BitVec.zero_add, hpc4] at hexInit
  let cInit : BioCoreState :=
    ⟨BitVec.ofNat 32 (b + 4), ⟨x1, x2, x3, x4, 0#32, 8#32, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have ⟨cP1, imP1, hexP1, hreadP1, hagP1, hldP1, hntP1, hnpP1, hpcP1, hp1x1, hp1x2, hp1x5,
    hp1x10, hp1x15, hp1gm, hp1em⟩ :=
    sgDeP1Loop_exec cid hcid u v x10 x11 x12 hDLo hDAl hELo hEAl hOLo hOHi hOAl hAliasD hAliasE
      8 cInit im0 0#32 d e (Nat.le_refl _) hdLen heLen (by decide)
        hldInit rfl rfl rfl rfl rfl rfl rfl
      (by simp [cInit]) (by simp [cInit]) (by simp [cInit]) (by simpa using hD) (by simpa using hE)
  rcases hp1eq : sgDePass1 u v d e 0#32 with ⟨rawL, t0⟩
  rw [hp1eq] at hreadP1 hp1x5 hp1x15
  dsimp only at hreadP1 hp1x5 hp1x15
  have hrawLen : rawL.length = 8 := by rw [← hreadP1, readWords_length]
  rcases rawL with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hrawLen
  have hw7eq : cP1.regs.X15 = w7 := by simpa [List.getLastD] using hp1x15
  let addP : BitVec 32 := (w7 <<< 1).ushiftRight 31 ^^^ 1#32
  let q : BitVec 32 := ((t0 <<< 1) ||| w7.ushiftRight 31) - addP
  let w7' : BitVec 32 := (w7 <<< 1).ushiftRight 1 ||| (addP <<< 31)
  have ⟨cMB, imMA, hexMid, himMA, hldMB, hntMB, hnpMB, hpcMB, hmbx1, hmbx2, hmbx5, hmbx10,
    hmbx11, hmbx12, hmbx14, hmbx15, hmbgm, hmbem⟩ :=
    sgDeMid_exec cid hcid x10 hOLo hOHi hOAl cP1 imP1 t0 w7 hldP1 hntP1 hnpP1 hpcP1 hp1x5 hp1x10
      hw7eq
  have hreadMA : readWords imMA x10 8 = [w0, w1, w2, w3, w4, w5, w6, w7'] := by
    have hdisj : ∀ k < 7, (x10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ≠
        (x10 + 28#32).extractLsb' 2 10 := fun k hk =>
      writeWord_idx_ne (i := k) (j := 7) (by omega) hOAl (by omega) hOAl (by omega)
    have hrP1 : ∀ k (hk : k < 8), imP1.readWord ((x10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        [w0, w1, w2, w3, w4, w5, w6, w7][k]'(by simp; omega) :=
      fun k hk => readWord_of_readWords (by simpa using hreadP1) hOHi hOAl k hk
    rw [himMA]
    apply readWords_8_eq _ x10 hOHi hOAl
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 0 (by omega))]; exact hrP1 0 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 1 (by omega))]; exact hrP1 1 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 2 (by omega))]; exact hrP1 2 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 3 (by omega))]; exact hrP1 3 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 4 (by omega))]; exact hrP1 4 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 5 (by omega))]; exact hrP1 5 (by omega)
    · rw [readWord_writeWord_ite, beq_false_of_ne (hdisj 6 (by omega))]; exact hrP1 6 (by omega)
    · simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]; rfl
  obtain ⟨rawM, hrawMEq⟩ : ∃ xs, xs = [w0, w1, w2, w3, w4, w5, w6, w7'] := ⟨_, rfl⟩
  have hrawMLen : rawM.length = 8 := by rw [hrawMEq]; rfl
  have hreadMA' : readWords imMA x10 8 = rawM := hreadMA.trans hrawMEq.symm
  have ⟨cP2, imP2, hexP2, hreadP2, hagP2, hldP2, hntP2, hnpP2, hpcP2, hp2x1, hp2x2, hp2x10,
    hp2gm, hp2em⟩ :=
    sgDeP2Loop_exec cid hcid x10 hOLo hOHi hOAl 8 cMB imMA 0#32 (q * 19#32) (bv32Mulh q 19#32)
      rawM (Nat.le_refl _) hrawMLen (by decide)
      hldMB hntMB hnpMB hpcMB hmbx5 hmbx10 (by simpa using hmbx11) hmbx12 hmbx14 hmbx15
      (by simpa using hreadMA')
  have hRet := coreIoExec_jalr4 cid (b + 136) .x1 cP2 imP2 hdec.2.2.2.2.2.2.2.2.2.2.2
    hldP2 hntP2 hnpP2 hpcP2
  have hFull := ((hexInit.trans hexP1).trans hexMid).trans (hexP2.trans hRet)
  have hagMid : imemAgreeOutside imP1 imMA (x10.toNat / 4) (x10.toNat / 4 + 8) := by
    intro w hw
    rw [himMA, readWord_writeWord_ite, beq_false_of_ne]
    · rfl
    · intro heq
      have ht := congrArg BitVec.toNat heq
      rw [bv32_idx_add_k x10 7 (by omega) hOAl] at ht
      omega
  have hDeEq : sgUpdateDeBv u v d e =
      sgDeAdd rawM
        (q * 19#32 :: bv32Mulh q 19#32 :: List.replicate 6 ((bv32Mulh q 19#32).sshiftRight 31))
        0#32 := by
    unfold sgUpdateDeBv
    rw [hp1eq]
    dsimp only
    rw [hrawMEq]
    exact congrArg (fun ys => sgDeAdd [w0, w1, w2, w3, w4, w5, w6, w7'] ys 0#32) rfl
  have hTrEq : ([(BitVec.ofNat 32 b, .pure), (BitVec.ofNat 32 (b + 2), .pure)] ++
      purePcs ((List.replicate 8 [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48,
        50, 52, 54, 56, 58]).flatten.map fun o => BitVec.ofNat 32 (b + o)) ++
      purePcs ([62, 64, 66, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90,
        92, 94, 98, 102, 104, 106].map fun o => BitVec.ofNat 32 (b + o))) ++
      (purePcs ((List.replicate 8 [108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132,
        134]).flatten.map fun o =>
          BitVec.ofNat 32 (b + o)) ++ [(BitVec.ofNat 32 (b + 136), .pure)]) =
      sgDeTr b := by
    dsimp only [sgDeTr, purePcs]
    generalize (List.replicate 8 [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48,
      50, 52, 54, 56, 58]).flatten = r1
    generalize (List.replicate 8 [108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132,
      134]).flatten = r2
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Nat.add_zero]
  have hagP1' : imemAgreeOutside im0 imP1 (x10.toNat / 4) (x10.toNat / 4 + 8) := by
    simpa using hagP1
  have hagP2' : imemAgreeOutside imMA imP2 (x10.toNat / 4) (x10.toNat / 4 + 8) := by
    simpa using hagP2
  refine ⟨{ cP2 with pc := cP2.regs.X1 &&& ~~~1#32 }, imP2, hTrEq ▸ hFull, ?_,
    hagP1'.trans (hagMid.trans hagP2'),
    hldP2, hntP2, hnpP2, by rw [hp2x1, hmbx1, hp1x1], hp2x1.trans (hmbx1.trans hp1x1),
    hp2x2.trans (hmbx2.trans hp1x2), hp2x10,
    hp2gm.trans (hmbgm.trans hp1gm), hp2em.trans (hmbem.trans hp1em)⟩
  rw [hDeEq]
  simpa only [show 8 - 8 = 0 from rfl, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
    show (8 = 1) = False from by decide, ↓reduceIte, show 8 - 2 = 6 from rfl] using hreadP2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
