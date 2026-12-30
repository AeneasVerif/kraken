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

/-! ## 2. Core 2 `fe_add` (`0x012c` → `.Lcsub_p_reg` at `0x01e4`) -/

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
  · have hlt0 : bi.ult 0#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]
    simp only [show (0#32 : W32).toNat = 0 from rfl, BitVec.add_zero, hlt0,
      Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    cases hb : (ai + bi).ult bi <;> simp [hb] at h2 ⊢ <;> omega
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 h2 ⊢
    cases hb1 : (bi + 1#32).ult 1#32 <;> cases hb2 : (ai + (bi + 1#32)).ult (bi + 1#32) <;>
      simp [hb1, hb2] at h1 h2 ⊢
    · omega
    · omega
    · omega
    · have hai := ai.isLt; have hbi := bi.isLt; omega

private theorem addLimb_exec (pc : Nat) (off : Int64) (dstReg : Reg)
    (hcert : decodeMegaBlock 2 pc 7 = some (addLimbOps pc off dstReg))
    (c0 : CSt) (im0 : Imem) (aPtr bPtr ai bi cin : W32)
    (hdst : isWritableSReg dstReg = true)
    (hne : dstReg ≠ .x5 ∧ dstReg ≠ .x11 ∧ dstReg ≠ .x12 ∧ dstReg ≠ .x14 ∧ dstReg ≠ .x15)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (h11 : getSReg c0 .x11 = aPtr) (h12 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = cin)
    (haLoc : isLocalWordAddr (aPtr + off.toBitVec.setWidth 32))
    (hbLoc : isLocalWordAddr (bPtr + off.toBitVec.setWidth 32))
    (haVal : im0.readWord ((aPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = ai)
    (hbVal : im0.readWord ((bPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = bi) :
    let t := bi + cin
    let c1 : W32 := if t.ult cin then 1#32 else 0#32
    let s := ai + t
    let c2 : W32 := if s.ult t then 1#32 else 0#32
    ∃ tr c1s,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1s ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1s.pc = w32 (pc + 24) ∧ c1s.trapped = false ∧ c1s.pendingWb = none ∧
      getSReg c1s dstReg = s ∧ getSReg c1s .x5 = c2 + c1 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 → reg ≠ dstReg →
        getSReg c1s reg = getSReg c0 reg := by
  have hpc24 : w32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = w32 (pc + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre 2 (addLimbOps pc off dstReg) c0 im0 [] := by
    simp [addLimbOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h11, h12, haLoc, hbLoc]
  let r := evalMegaBlock (addLimbOps pc off dstReg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 7 pc (addLimbOps pc off dstReg) hcert
    c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  refine ⟨r.2.2.2, r.1, rfl, hblk, by
      rw [evalMegaBlock_pc, hpc]
      apply BitVec.eq_of_toNat_eq
      simp [blockBytes, addLimbOps, BitVec.toNat_add],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_⟩
  · simp only [r, addLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1, ↓reduceIte,
      h11, h12, h5, haVal, hbVal]
  · simp only [r, addLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hdst, reduceCtorEq,
      hne.2.2.2.1.symm, hne.2.2.2.2.symm, ↓reduceIte, h11, h12, h5, haVal, hbVal]
  · intro reg h13 h14 h15 hr5 hd
    simp only [r, addLimbOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ h14, hget _ _ _ _ h15, hget _ _ _ _ hr5, hget _ _ _ _ hd]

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
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  rcases hbEq : bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hbEq] at hbLen)
  subst haEq; subst hbEq
  have haC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 aPtr 8 k hk haHi]; simp only [haRead]
  have hbC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((bPtr + w32 (4 * k)).extractLsb' 2 10) =
        [b0, b1, b2, b3, b4, b5, b6, b7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 bPtr 8 k hk hbHi]; simp only [hbRead]
  have ha0v : im0.readWord ((aPtr + 0#32).extractLsb' 2 10) = a0 := haC 0 (by decide)
  have ha1v : im0.readWord ((aPtr + 4#32).extractLsb' 2 10) = a1 := haC 1 (by decide)
  have ha2v : im0.readWord ((aPtr + 8#32).extractLsb' 2 10) = a2 := haC 2 (by decide)
  have ha3v : im0.readWord ((aPtr + 12#32).extractLsb' 2 10) = a3 := haC 3 (by decide)
  have ha4v : im0.readWord ((aPtr + 16#32).extractLsb' 2 10) = a4 := haC 4 (by decide)
  have ha5v : im0.readWord ((aPtr + 20#32).extractLsb' 2 10) = a5 := haC 5 (by decide)
  have ha6v : im0.readWord ((aPtr + 24#32).extractLsb' 2 10) = a6 := haC 6 (by decide)
  have ha7v : im0.readWord ((aPtr + 28#32).extractLsb' 2 10) = a7 := haC 7 (by decide)
  have hb0v : im0.readWord ((bPtr + 0#32).extractLsb' 2 10) = b0 := hbC 0 (by decide)
  have hb1v : im0.readWord ((bPtr + 4#32).extractLsb' 2 10) = b1 := hbC 1 (by decide)
  have hb2v : im0.readWord ((bPtr + 8#32).extractLsb' 2 10) = b2 := hbC 2 (by decide)
  have hb3v : im0.readWord ((bPtr + 12#32).extractLsb' 2 10) = b3 := hbC 3 (by decide)
  have hb4v : im0.readWord ((bPtr + 16#32).extractLsb' 2 10) = b4 := hbC 4 (by decide)
  have hb5v : im0.readWord ((bPtr + 20#32).extractLsb' 2 10) = b5 := hbC 5 (by decide)
  have hb6v : im0.readWord ((bPtr + 24#32).extractLsb' 2 10) = b6 := hbC 6 (by decide)
  have hb7v : im0.readWord ((bPtr + 28#32).extractLsb' 2 10) = b7 := hbC 7 (by decide)
  have hlocA : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (aPtr + w32 o) := fun o h4 hlt =>
    addr_off_local aPtr o (by omega) ha4 h4
  have hlocB : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (bPtr + w32 o) := fun o h4 hlt =>
    addr_off_local bPtr o (by omega) hb4 h4
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  -- Step 0 (4 ops)
  have hp0 : MegaBlockPre 2 c2Add0Ops c0 im0 [] := by
    simp only [c2Add0Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32]
    exact ⟨hlocA 0 (by decide) (by decide), hlocB 0 (by decide) (by decide), trivial, trivial,
      trivial⟩
  let r0 := evalMegaBlock c2Add0Ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 2 4 0x12c c2Add0Ops cert_c2Add0 c0 im0 [] hpc hnt hnp hld
    hp0
  dsimp only at hblk0
  have hpc0 : r0.1.pc = w32 0x138 := by rw [evalMegaBlock_pc, hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨u0, hu0⟩ : ∃ v : W32, a0 + b0 = v := ⟨_, rfl⟩
  obtain ⟨c0a, hc0a⟩ : ∃ v : W32, (if (a0 + b0).ult b0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have h0v : getSReg r0.1 .x8 = u0 ∧ getSReg r0.1 .x5 = c0a ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x5 → reg ≠ .x8 → getSReg r0.1 reg = getSReg c0 reg :=
        by
    refine ⟨?_, ?_, fun reg h13 h14 h5 h8 => by
      simp only [r0, c2Add0Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
        hget _ _ _ _ h14, hget _ _ _ _ h5, hget _ _ _ _ h8]⟩
    · simp only [r0, c2Add0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32,
        ha0v, hb0v, hu0]
    · simp only [r0, c2Add0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32,
        ha0v, hb0v, hc0a]
  -- Steps 1..5 via addLimb_exec
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, hs1v, hc1v, hfr1⟩ :=
    addLimb_exec 0x138 4 .x9 (cert_c2AddLimb 0) r0.1 im0 aPtr bPtr a1 b1 c0a
      (by decide) (by decide) hpc0 htr0 hnp0 hld
      ((h0v.2.2 .x11 (by decide) (by decide) (by decide) (by decide)).trans ha1)
      ((h0v.2.2 .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2) h0v.2.1
      (by simpa [i64w (4 : Int64) 4#32] using hlocA 4 (by decide) (by decide))
      (by simpa [i64w (4 : Int64) 4#32] using hlocB 4 (by decide) (by decide))
      (by simpa [i64w (4 : Int64) 4#32] using ha1v)
      (by simpa [i64w (4 : Int64) 4#32] using hb1v)
  obtain ⟨u1, hu1⟩ : ∃ v : W32, a1 + (b1 + c0a) = v := ⟨_, rfl⟩
  obtain ⟨c1a, hc1a⟩ : ∃ v : W32,
      (if (a1 + (b1 + c0a)).ult (b1 + c0a) then 1#32 else 0#32) +
      (if (b1 + c0a).ult c0a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  rw [hu1] at hs1v; rw [hc1a] at hc1v
  have s1_11 := (hfr1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((h0v.2.2 .x11 (by decide) (by decide) (by decide) (by decide)).trans ha1)
  have s1_12 := (hfr1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((h0v.2.2 .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2)
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, hs2v, hc2v, hfr2⟩ :=
    addLimb_exec 0x150 8 .x3 (cert_c2AddLimb 1) s1 im0 aPtr bPtr a2 b2 c1a
      (by decide) (by decide) hpc1 hnt1 hnp1 hld s1_11 s1_12 hc1v
      (by simpa [i64w (8 : Int64) 8#32] using hlocA 8 (by decide) (by decide))
      (by simpa [i64w (8 : Int64) 8#32] using hlocB 8 (by decide) (by decide))
      (by simpa [i64w (8 : Int64) 8#32] using ha2v)
      (by simpa [i64w (8 : Int64) 8#32] using hb2v)
  obtain ⟨u2, hu2⟩ : ∃ v : W32, a2 + (b2 + c1a) = v := ⟨_, rfl⟩
  obtain ⟨c2a, hc2a⟩ : ∃ v : W32,
      (if (a2 + (b2 + c1a)).ult (b2 + c1a) then 1#32 else 0#32) +
      (if (b2 + c1a).ult c1a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  rw [hu2] at hs2v; rw [hc2a] at hc2v
  have s2_11 := (hfr2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s1_11
  have s2_12 := (hfr2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s1_12
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, hs3v, hc3v, hfr3⟩ :=
    addLimb_exec 0x168 12 .x4 (cert_c2AddLimb 2) s2 im0 aPtr bPtr a3 b3 c2a
      (by decide) (by decide) hpc2 hnt2 hnp2 hld s2_11 s2_12 hc2v
      (by simpa [i64w (12 : Int64) 12#32] using hlocA 12 (by decide) (by decide))
      (by simpa [i64w (12 : Int64) 12#32] using hlocB 12 (by decide) (by decide))
      (by simpa [i64w (12 : Int64) 12#32] using ha3v)
      (by simpa [i64w (12 : Int64) 12#32] using hb3v)
  obtain ⟨u3, hu3⟩ : ∃ v : W32, a3 + (b3 + c2a) = v := ⟨_, rfl⟩
  obtain ⟨c3a, hc3a⟩ : ∃ v : W32,
      (if (a3 + (b3 + c2a)).ult (b3 + c2a) then 1#32 else 0#32) +
      (if (b3 + c2a).ult c2a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  rw [hu3] at hs3v; rw [hc3a] at hc3v
  have s3_11 := (hfr3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s2_11
  have s3_12 := (hfr3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s2_12
  obtain ⟨tr4, s4, hcm4, hex4, hpc4, hnt4, hnp4, hs4v, hc4v, hfr4⟩ :=
    addLimb_exec 0x180 16 .x26 (cert_c2AddLimb 3) s3 im0 aPtr bPtr a4 b4 c3a
      (by decide) (by decide) hpc3 hnt3 hnp3 hld s3_11 s3_12 hc3v
      (by simpa [i64w (16 : Int64) 16#32] using hlocA 16 (by decide) (by decide))
      (by simpa [i64w (16 : Int64) 16#32] using hlocB 16 (by decide) (by decide))
      (by simpa [i64w (16 : Int64) 16#32] using ha4v)
      (by simpa [i64w (16 : Int64) 16#32] using hb4v)
  obtain ⟨u4, hu4⟩ : ∃ v : W32, a4 + (b4 + c3a) = v := ⟨_, rfl⟩
  obtain ⟨c4a, hc4a⟩ : ∃ v : W32,
      (if (a4 + (b4 + c3a)).ult (b4 + c3a) then 1#32 else 0#32) +
      (if (b4 + c3a).ult c3a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  rw [hu4] at hs4v; rw [hc4a] at hc4v
  have s4_11 := (hfr4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s3_11
  have s4_12 := (hfr4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s3_12
  obtain ⟨tr5, s5, hcm5, hex5, hpc5, hnt5, hnp5, hs5v, hc5v, hfr5⟩ :=
    addLimb_exec 0x198 20 .x27 (cert_c2AddLimb 4) s4 im0 aPtr bPtr a5 b5 c4a
      (by decide) (by decide) hpc4 hnt4 hnp4 hld s4_11 s4_12 hc4v
      (by simpa [i64w (20 : Int64) 20#32] using hlocA 20 (by decide) (by decide))
      (by simpa [i64w (20 : Int64) 20#32] using hlocB 20 (by decide) (by decide))
      (by simpa [i64w (20 : Int64) 20#32] using ha5v)
      (by simpa [i64w (20 : Int64) 20#32] using hb5v)
  obtain ⟨u5, hu5⟩ : ∃ v : W32, a5 + (b5 + c4a) = v := ⟨_, rfl⟩
  obtain ⟨c5a, hc5a⟩ : ∃ v : W32,
      (if (a5 + (b5 + c4a)).ult (b5 + c4a) then 1#32 else 0#32) +
      (if (b5 + c4a).ult c4a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  rw [hu5] at hs5v; rw [hc5a] at hc5v
  have s5_11 := (hfr5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s4_11
  have s5_12 := (hfr5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s4_12
  -- Step 6 (7 ops) & Step 7 (8 ops)
  have hp6 : MegaBlockPre 2 c2Add6Ops s5 im0 [] := by
    simp only [c2Add6Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, s5_11, s5_12, i64w (24 : Int64) 24#32]
    exact ⟨hlocA 24 (by decide) (by decide), hlocB 24 (by decide) (by decide),
      trivial, trivial, trivial, trivial, trivial, trivial⟩
  let r6 := evalMegaBlock c2Add6Ops s5 im0 []
  have hblk6 := coreIoExec_of_megaBlock 2 7 0x1b0 c2Add6Ops cert_c2Add6 s5 im0 [] hpc5 hnt5 hnp5 hld
    hp6
  dsimp only at hblk6
  have hpc6 : r6.1.pc = 0x1c8#32 := by rw [evalMegaBlock_pc, hpc5]; decide
  have htr6 : r6.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt5
  have hnp6 : r6.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp5
  obtain ⟨u6, hu6⟩ : ∃ v : W32, a6 + (b6 + c5a) = v := ⟨_, rfl⟩
  obtain ⟨c6a, hc6a⟩ : ∃ v : W32,
      (if (a6 + (b6 + c5a)).ult (b6 + c5a) then 1#32 else 0#32) +
      (if (b6 + c5a).ult c5a then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have hr6v : getSReg r6.1 .x15 = u6 ∧ getSReg r6.1 .x5 = c6a ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x6 → reg ≠ .x15 → reg ≠ .x5 →
        getSReg r6.1 reg = getSReg s5 reg := by
    refine ⟨?_, ?_, fun reg h13 h14 h6 h15 h5 => by
      simp only [r6, c2Add6Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
        hget _ _ _ _ h14, hget _ _ _ _ h6, hget _ _ _ _ h15, hget _ _ _ _ h5]⟩
    · simp only [r6, c2Add6Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        s5_11, s5_12, hc5v, i64w (24 : Int64) 24#32, ha6v, hb6v, hu6]
    · simp only [r6, c2Add6Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        s5_11, s5_12, hc5v, i64w (24 : Int64) 24#32, ha6v, hb6v, hc6a]
  have s6_11 := (hr6v.2.2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    s5_11
  have s6_12 := (hr6v.2.2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    s5_12
  have hp7 : MegaBlockPre 2 c2Add7Ops r6.1 im0 [] := by
    simp only [c2Add7Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, s6_11, s6_12, i64w (28 : Int64) 28#32]
    exact ⟨hlocA 28 (by decide) (by decide), hlocB 28 (by decide) (by decide),
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  let r7 := evalMegaBlock c2Add7Ops r6.1 im0 []
  have hblk7 := coreIoExec_of_megaBlock 2 8 0x1c8 c2Add7Ops cert_c2Add7 r6.1 im0 [] hpc6 htr6 hnp6
    hld hp7
  dsimp only at hblk7
  have hpc7 : r7.1.pc = 0x1e4#32 := by rw [evalMegaBlock_pc, hpc6]; decide
  have htr7 : r7.1.trapped = false := (evalMegaBlock_trapped ..).trans htr6
  have hnp7 : r7.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp6
  obtain ⟨u7, hu7⟩ : ∃ v : W32, a7 + (b7 + c6a) = v := ⟨_, rfl⟩
  obtain ⟨c7a, hc7a⟩ : ∃ v : W32,
      (if u7.ult a7 then 1#32 else 0#32) + (if (b7 + c6a).ult c6a then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  have hr7fr : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x6 → reg ≠ .x5 → reg ≠ .x14 →
      getSReg r7.1 reg = getSReg r6.1 reg := fun reg h11 h12 h6 h5 h14 => by
    simp only [r7, c2Add7Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h11,
      hget _ _ _ _ h12, hget _ _ _ _ h6, hget _ _ _ _ h5, hget _ _ _ _ h14]
  have hr7v : getSReg r7.1 .x11 = u6 ∧ getSReg r7.1 .x12 = u7 ∧ getSReg r7.1 .x14 = c7a := by
    simp only [r7, c2Add7Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14,
      reduceCtorEq, ↓reduceIte, s6_11, s6_12, hr6v.1, hr6v.2.1, i64w (0 : Int64) 0#32,
      i64w (28 : Int64) 28#32, BitVec.add_zero, ha7v, hb7v, hu7, hc7a, and_self]
  -- Telescoping exact addition equation
  have hcommUlt : ∀ x y : W32, (x + y).ult x = (x + y).ult y := fun x y => by
    have h1 := bv32_add_carry x y; have h2 := bv32_add_carry y x; rw [BitVec.add_comm y x] at h2
    cases ha : (x + y).ult x <;> cases hb : (x + y).ult y <;> simp [ha, hb] at h1 h2 ⊢ <;> omega
  have ha0e : (c0a = 0#32 ∨ c0a = 1#32) ∧ u0.toNat + c0a.toNat * 2 ^ 32 = a0.toNat + b0.toNat := by
    have h := bv32_add_carry a0 b0; rw [← hu0, ← hc0a]
    cases hb : (a0 + b0).ult b0 <;> simp [hb] at h ⊢ <;> omega
  have ha1e := addLimb_exact a1 b1 c0a ha0e.1; dsimp only at ha1e; rw [hc1a, hu1] at ha1e
  have ha2e := addLimb_exact a2 b2 c1a ha1e.1; dsimp only at ha2e; rw [hc2a, hu2] at ha2e
  have ha3e := addLimb_exact a3 b3 c2a ha2e.1; dsimp only at ha3e; rw [hc3a, hu3] at ha3e
  have ha4e := addLimb_exact a4 b4 c3a ha3e.1; dsimp only at ha4e; rw [hc4a, hu4] at ha4e
  have ha5e := addLimb_exact a5 b5 c4a ha4e.1; dsimp only at ha5e; rw [hc5a, hu5] at ha5e
  have ha6e := addLimb_exact a6 b6 c5a ha5e.1; dsimp only at ha6e; rw [hc6a, hu6] at ha6e
  have ha7e := addLimb_exact a7 b7 c6a ha6e.1; dsimp only at ha7e
  rw [← hcommUlt a7 (b7 + c6a), hu7, hc7a] at ha7e
  have htele : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + c7a.toNat * 2 ^ 256 =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] :=
        by
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 32 *
      (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by decide
    rw [h256]
    grind
  have hf := fun (r : Reg) (h13 : r ≠ .x13) (h14 : r ≠ .x14) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h6 : r ≠ .x6) (h8 : r ≠ .x8) (h9 : r ≠ .x9) (h3 : r ≠ .x3) (h4 : r ≠ .x4)
      (h26 : r ≠ .x26) (h27 : r ≠ .x27) (h11 : r ≠ .x11) (h12 : r ≠ .x12) =>
    (hr7fr r h11 h12 h6 h5 h14).trans ((hr6v.2.2 r h13 h14 h6 h15 h5).trans
      ((hfr5 r h13 h14 h15 h5 h27).trans ((hfr4 r h13 h14 h15 h5 h26).trans
        ((hfr3 r h13 h14 h15 h5 h4).trans ((hfr2 r h13 h14 h15 h5 h3).trans
          ((hfr1 r h13 h14 h15 h5 h9).trans (h0v.2.2 r h13 h14 h5 h8)))))))
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    csubPReg_exec false r7.1 im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 c7a ha7e.1 (by omega)
      hpc7 htr7 hnp7 hld
      ((hf .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0)
      ((hf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra) hraEven
      ((hr7fr .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  ((hfr1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    h0v.1)))))))
      ((hr7fr .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  hs1v))))))
      ((hr7fr .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                hs2v)))))
      ((hr7fr .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3v))))
      ((hr7fr .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4v)))
      ((hr7fr .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6v.2.2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5v))
      hr7v.1 hr7v.2.1 hr7v.2.2 hdLo hd4 hdHi
  rw [htele] at hrdC
  have h2eq : getSReg r7.1 .x2 = getSReg c0 .x2 :=
    hf .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun := (((((((hblk0.trans (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblk6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblk7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  exact ⟨_, c1, im1,
    by simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcmC]; rfl,
    hrun, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans h2eq⟩

/-! ## 3. Core 2 `fe_double` (`0x0280` → `c.j 0x01e4` → `.Lcsub_p_reg`) -/

private theorem dblLimb_exact (ai cin : W32) (hcin : cin = 0#32 ∨ cin = 1#32) :
    let lo := (ai <<< 1) ||| cin
    let hi := ai >>> 31
    (hi = 0#32 ∨ hi = 1#32) ∧ lo.toNat + hi.toNat * 2 ^ 32 = 2 * ai.toNat + cin.toNat := by
  have hhi : (ai >>> 31).toNat = ai.toNat / 2 ^ 31 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := ai.isLt
  have hhi01 : ai >>> 31 = 0#32 ∨ ai >>> 31 = 1#32 := by
    by_cases h : ai.toNat / 2 ^ 31 = 0
    · left; exact BitVec.eq_of_toNat_eq (by rw [hhi, h]; rfl)
    · right; exact BitVec.eq_of_toNat_eq (by rw [hhi]; simp [BitVec.toNat_ofNat]; omega)
  refine ⟨hhi01, ?_⟩
  have hshl : (ai <<< 1).toNat = (2 * ai.toNat) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mul_comm]
  rcases hcin with rfl | rfl
  · simp [BitVec.or_zero, hshl, hhi]; omega
  · have hor1 : ((ai <<< 1) ||| 1#32).toNat = (ai <<< 1).toNat + 1 := by
      rw [BitVec.toNat_or, show (1#32 : W32).toNat = 1 from rfl]
      have hev : (ai <<< 1).toNat = 2 * ((ai <<< 1).toNat / 2) := by omega
      have h2k : ∀ k : Nat, (2 * k) ||| 1 = 2 * k + 1 := fun k => by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          have h1z : (1 : Nat).testBit (m + 1) = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : 2 ^ (m + 1) ≥ 2 := by
              rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := m); omega
            rw [Nat.div_eq_of_lt (by omega)]
          rw [Nat.testBit_or, h1z, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
            show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
      have h := h2k ((ai <<< 1).toNat / 2)
      rw [← hev] at h
      exact h
    rw [hor1, hshl, hhi, show (1#32 : W32).toNat = 1 from rfl]; omega

private theorem dblLimb_exec (pc : Nat) (off : Int64) (dstReg : Reg)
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
      getSReg c1 dstReg = (ai <<< 1) ||| cin ∧ getSReg c1 .x5 = ai >>> 31 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ dstReg → getSReg c1 reg = getSReg c0 reg := by
  have hpc16 : w32 pc + 4#32 + 4#32 + 4#32 + 4#32 = w32 (pc + 16) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre 2 (dblLimbOps pc off dstReg) c0 im0 [] := by
    simp [dblLimbOps, MegaBlockPre, MegaMiniPre, h11, haLoc]
  let r := evalMegaBlock (dblLimbOps pc off dstReg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock 2 4 pc (dblLimbOps pc off dstReg) hcert
    c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  refine ⟨r.2.2.2, r.1, rfl, hblk, by
      rw [evalMegaBlock_pc, hpc]
      apply BitVec.eq_of_toNat_eq
      simp [blockBytes, dblLimbOps, BitVec.toNat_add],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_⟩
  · simp only [r, dblLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1, hne.1.symm, ↓reduceIte,
      h11, h5, haVal, show (1 : Int64).toBitVec.toNat = 1 from rfl]
  · simp only [r, dblLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1.symm, hne.2.2.symm, ↓reduceIte, h11, haVal,
      show (31 : Int64).toBitVec.toNat = 31 from rfl]
    rfl
  · intro reg h13 hr5 hd
    simp only [r, dblLimbOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ hr5, hget _ _ _ _ hd]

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
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  subst haEq
  have haC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 aPtr 8 k hk haHi]; simp only [haRead]
  have ha0v : im0.readWord ((aPtr + 0#32).extractLsb' 2 10) = a0 := haC 0 (by decide)
  have ha1v : im0.readWord ((aPtr + 4#32).extractLsb' 2 10) = a1 := haC 1 (by decide)
  have ha2v : im0.readWord ((aPtr + 8#32).extractLsb' 2 10) = a2 := haC 2 (by decide)
  have ha3v : im0.readWord ((aPtr + 12#32).extractLsb' 2 10) = a3 := haC 3 (by decide)
  have ha4v : im0.readWord ((aPtr + 16#32).extractLsb' 2 10) = a4 := haC 4 (by decide)
  have ha5v : im0.readWord ((aPtr + 20#32).extractLsb' 2 10) = a5 := haC 5 (by decide)
  have ha6v : im0.readWord ((aPtr + 24#32).extractLsb' 2 10) = a6 := haC 6 (by decide)
  have ha7v : im0.readWord ((aPtr + 28#32).extractLsb' 2 10) = a7 := haC 7 (by decide)
  have hlocA : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (aPtr + w32 o) := fun o h4 hlt =>
    addr_off_local aPtr o (by omega) ha4 h4
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hp0 : MegaBlockPre 2 c2Dbl0Ops c0 im0 [] := by
    simp only [c2Dbl0Ops, MegaBlockPre, MegaMiniPre, ha1, i64w (0 : Int64) 0#32]
    exact ⟨hlocA 0 (by decide) (by decide), trivial, trivial, trivial⟩
  let r0 := evalMegaBlock c2Dbl0Ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 2 3 0x280 c2Dbl0Ops cert_c2Dbl0 c0 im0 [] hpc hnt hnp hld
    hp0
  dsimp only at hblk0
  have hpc0 : r0.1.pc = w32 0x28c := by rw [evalMegaBlock_pc, hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h0v : getSReg r0.1 .x8 = a0 <<< 1 ∧ getSReg r0.1 .x5 = a0 >>> 31 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x8 → reg ≠ .x5 → getSReg r0.1 reg = getSReg c0 reg := by
    refine ⟨?_, ?_, fun reg h13 h8 h5 => by
      simp only [r0, c2Dbl0Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
        hget _ _ _ _ h8, hget _ _ _ _ h5]⟩
    · simp only [r0, c2Dbl0Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, ha1, i64w (0 : Int64) 0#32, ha0v,
        show (1 : Int64).toBitVec.toNat = 1 from rfl]
    · simp only [r0, c2Dbl0Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, ha1, i64w (0 : Int64) 0#32, ha0v,
        show (31 : Int64).toBitVec.toNat = 31 from rfl]
      rfl
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, hd1, hc1, hfr1⟩ :=
    dblLimb_exec 0x28c 4 .x9 (cert_c2DblLimb 0) r0.1 im0 aPtr a1 (a0 >>> 31)
      (by decide) (by decide) hpc0 htr0 hnp0 hld
      ((h0v.2.2 .x11 (by decide) (by decide) (by decide)).trans ha1) h0v.2.1
      (by simpa [i64w (4 : Int64) 4#32] using hlocA 4 (by decide) (by decide))
      (by simpa [i64w (4 : Int64) 4#32] using ha1v)
  have s1_11 := (hfr1 .x11 (by decide) (by decide) (by decide)).trans
    ((h0v.2.2 .x11 (by decide) (by decide) (by decide)).trans ha1)
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, hd2, hc2, hfr2⟩ :=
    dblLimb_exec 0x29c 8 .x3 (cert_c2DblLimb 1) s1 im0 aPtr a2 (a1 >>> 31)
      (by decide) (by decide) hpc1 hnt1 hnp1 hld s1_11 hc1
      (by simpa [i64w (8 : Int64) 8#32] using hlocA 8 (by decide) (by decide))
      (by simpa [i64w (8 : Int64) 8#32] using ha2v)
  have s2_11 := (hfr2 .x11 (by decide) (by decide) (by decide)).trans s1_11
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, hd3, hc3, hfr3⟩ :=
    dblLimb_exec 0x2ac 12 .x4 (cert_c2DblLimb 2) s2 im0 aPtr a3 (a2 >>> 31)
      (by decide) (by decide) hpc2 hnt2 hnp2 hld s2_11 hc2
      (by simpa [i64w (12 : Int64) 12#32] using hlocA 12 (by decide) (by decide))
      (by simpa [i64w (12 : Int64) 12#32] using ha3v)
  have s3_11 := (hfr3 .x11 (by decide) (by decide) (by decide)).trans s2_11
  obtain ⟨tr4, s4, hcm4, hex4, hpc4, hnt4, hnp4, hd4v, hc4, hfr4⟩ :=
    dblLimb_exec 0x2bc 16 .x26 (cert_c2DblLimb 3) s3 im0 aPtr a4 (a3 >>> 31)
      (by decide) (by decide) hpc3 hnt3 hnp3 hld s3_11 hc3
      (by simpa [i64w (16 : Int64) 16#32] using hlocA 16 (by decide) (by decide))
      (by simpa [i64w (16 : Int64) 16#32] using ha4v)
  have s4_11 := (hfr4 .x11 (by decide) (by decide) (by decide)).trans s3_11
  have hp56 : MegaBlockPre 2 c2Dbl56Ops s4 im0 [] := by
    simp only [c2Dbl56Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, s4_11,
      i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32]
    exact ⟨hlocA 20 (by decide) (by decide), trivial, trivial, trivial, trivial,
      hlocA 24 (by decide) (by decide), trivial, trivial, trivial, trivial⟩
  let r56 := evalMegaBlock c2Dbl56Ops s4 im0 []
  have hblk56 := coreIoExec_of_megaBlock 2 9 0x2cc c2Dbl56Ops cert_c2Dbl56 s4 im0 [] hpc4 hnt4 hnp4
    hld hp56
  dsimp only at hblk56
  have hpc56 : r56.1.pc = 0x2ec#32 := by rw [evalMegaBlock_pc, hpc4]; decide
  have htr56 : r56.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt4
  have hnp56 : r56.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp4
  have hr56v : getSReg r56.1 .x27 = (a5 <<< 1) ||| (a4 >>> 31) ∧
      getSReg r56.1 .x15 = (a6 <<< 1) ||| (a5 >>> 31) ∧ getSReg r56.1 .x5 = a6 >>> 31 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x27 → reg ≠ .x5 → reg ≠ .x15 →
        getSReg r56.1 reg = getSReg s4 reg := by
    refine ⟨?_, ?_, ?_, fun reg h13 h14 h27 h5 h15 => by
      simp only [r56, c2Dbl56Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
        hget _ _ _ _ h14, hget _ _ _ _ h27, hget _ _ _ _ h5, hget _ _ _ _ h15]⟩
    all_goals
      simp only [r56, c2Dbl56Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27,
        reduceCtorEq, ↓reduceIte, s4_11, hc4, show getSReg s4 .x0 = 0#32 from rfl,
        BitVec.zero_add, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
        ha5v, ha6v, show (1 : Int64).toBitVec.toNat = 1 from rfl,
        show (31 : Int64).toBitVec.toNat = 31 from rfl]
      try rfl
  obtain ⟨c56, tr56, hblk56', hpc56', htr56', hnp56', hcm56', h27_56, h15_56, h5_56, hfr56⟩ :
      ∃ c56 tr56,
        CoreIoExec 2 tr56 (fun c im => c = s4 ∧ im = im0)
          (fun c im => c = c56 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) ∧
        c56.pc = 0x2ec#32 ∧ c56.trapped = false ∧ c56.pendingWb = none ∧ commProj tr56 = [] ∧
        getSReg c56 .x27 = (a5 <<< 1) ||| (a4 >>> 31) ∧
        getSReg c56 .x15 = (a6 <<< 1) ||| (a5 >>> 31) ∧ getSReg c56 .x5 = a6 >>> 31 ∧
        ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x27 → reg ≠ .x5 → reg ≠ .x15 →
          getSReg c56 reg = getSReg s4 reg :=
    ⟨r56.1, r56.2.2.2, hblk56, hpc56, htr56, hnp56, rfl, hr56v.1, hr56v.2.1, hr56v.2.2.1,
      hr56v.2.2.2⟩
  have s56_11 := (hfr56 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    s4_11
  have hp7 : MegaBlockPre 2 c2Dbl7Ops c56 im0 [] := by
    simp only [c2Dbl7Ops, MegaBlockPre, MegaMiniPre, s56_11, i64w (28 : Int64) 28#32]
    exact ⟨hlocA 28 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial⟩
  let r7 := evalMegaBlock c2Dbl7Ops c56 im0 []
  have hblk7 := coreIoExec_of_megaBlock 2 5 0x2ec c2Dbl7Ops cert_c2Dbl7 c56 im0 [] hpc56' htr56'
    hnp56' hld hp7
  dsimp only at hblk7
  have hpc7 : r7.1.pc = 0x2fe#32 := by rw [evalMegaBlock_pc, hpc56']; decide
  have htr7 : r7.1.trapped = false := (evalMegaBlock_trapped ..).trans htr56'
  have hnp7 : r7.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp56'
  have hr7fr : ∀ reg, reg ≠ .x13 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x11 →
      getSReg r7.1 reg = getSReg c56 reg := fun reg h13 h12 h14 h11 => by
    simp only [r7, c2Dbl7Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ h12, hget _ _ _ _ h14, hget _ _ _ _ h11]
  have hr7v : getSReg r7.1 .x11 = (a6 <<< 1) ||| (a5 >>> 31) ∧
      getSReg r7.1 .x12 = (a7 <<< 1) ||| (a6 >>> 31) ∧ getSReg r7.1 .x14 = a7 >>> 31 := by
    simp only [r7, c2Dbl7Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      s56_11, h15_56, h5_56, show getSReg c56 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (28 : Int64) 28#32, ha7v, show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 from rfl]
    exact ⟨trivial, trivial, rfl⟩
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
    (by decide) (by decide) (by decide) r7.1 im0 hpc7 htr7 hnp7 hld
  let cJ := { setSReg r7.1 .x0 0x300#32 with pc := 0x1e4#32 }
  have hgetJ : ∀ r, getSReg cJ r = getSReg r7.1 r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  have hf := fun (r : Reg) (h13 : r ≠ .x13) (h14 : r ≠ .x14) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h8 : r ≠ .x8) (h9 : r ≠ .x9) (h3 : r ≠ .x3) (h4 : r ≠ .x4)
      (h26 : r ≠ .x26) (h27 : r ≠ .x27) (h11 : r ≠ .x11) (h12 : r ≠ .x12) =>
    (hgetJ r).trans ((hr7fr r h13 h12 h14 h11).trans
      ((hfr56 r h13 h14 h27 h5 h15).trans ((hfr4 r h13 h5 h26).trans
        ((hfr3 r h13 h5 h4).trans ((hfr2 r h13 h5 h3).trans
          ((hfr1 r h13 h5 h9).trans (h0v.2.2 r h13 h8 h5)))))))
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    csubPReg_exec false cJ im0 dstPtr ra _ _ _ _ _ _ _ _ (a7 >>> 31) hd7e.1 (by omega)
      rfl htr7 hnp7 hld
      ((hf .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0)
      ((hf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra) hraEven
      ((hgetJ .x8).trans ((hr7fr .x8 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr56 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr4 .x8 (by decide) (by decide) (by decide)).trans ((hfr3 .x8 (by decide) (by decide)
            (by decide)).trans
            ((hfr2 .x8 (by decide) (by decide) (by decide)).trans ((hfr1 .x8 (by decide) (by decide)
              (by decide)).trans h0v.1)))))))
      ((hgetJ .x9).trans ((hr7fr .x9 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr56 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr4 .x9 (by decide) (by decide) (by decide)).trans ((hfr3 .x9 (by decide) (by decide)
            (by decide)).trans
            ((hfr2 .x9 (by decide) (by decide) (by decide)).trans hd1))))))
      ((hgetJ .x3).trans ((hr7fr .x3 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr56 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr4 .x3 (by decide) (by decide) (by decide)).trans ((hfr3 .x3 (by decide) (by decide)
            (by decide)).trans hd2)))))
      ((hgetJ .x4).trans ((hr7fr .x4 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr56 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr4 .x4 (by decide) (by decide) (by decide)).trans hd3))))
      ((hgetJ .x26).trans ((hr7fr .x26 (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr56 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd4v)))
      ((hgetJ .x27).trans ((hr7fr .x27 (by decide) (by decide) (by decide) (by decide)).trans
        h27_56))
      ((hgetJ .x11).trans hr7v.1) ((hgetJ .x12).trans hr7v.2.1) ((hgetJ .x14).trans hr7v.2.2)
      hdLo hd4 hdHi
  rw [htele] at hrdC
  have h2eq : getSReg cJ .x2 = getSReg c0 .x2 :=
    hf .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun := (((((((hblk0.trans (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblk56'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblk7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  exact ⟨_, c1, im1,
    by simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm56', hcmC]; rfl,
    hrun, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans h2eq⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
