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

/-! ## 1. Reusable 8-Word Store Frame Lemma -/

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
    rw [w32_add_nat_eq dst o (by omega)]; omega
  have hneW : ∀ o1 o2 : Nat, o1 < 32 → o2 < 32 → o1 / 4 ≠ o2 / 4 →
      (dst + w32 o1).toNat / 4 ≠ (dst + w32 o2).toNat / 4 := fun o1 o2 h1 h2 hne => by
    rw [w32_add_nat_eq dst o1 (by omega), w32_add_nat_eq dst o2 (by omega)]; omega
  have hrdNe : ∀ (m : Imem) (o1 o2 : Nat) (v : W32), o1 < 32 → o2 < 32 → o1 / 4 ≠ o2 / 4 →
      (m.writeWord ((dst + w32 o1).extractLsb' 2 10) v).readWord ((dst + w32 o2).extractLsb' 2 10) =
        m.readWord ((dst + w32 o2).extractLsb' 2 10) := fun m o1 o2 v h1 h2 hne =>
    readWord_writeWord_of_ne_addr m _ _ v (hltW o1 h1) (hltW o2 h2) (hneW o1 o2 h1 h2 hne)
  have hstep : ∀ (m : Imem) (o : Nat) (v : W32), o < 32 →
      imemAgreeOutside im0 m (dst.toNat / 4) (dst.toNat / 4 + 8) →
      imemAgreeOutside im0 (m.writeWord ((dst + w32 o).extractLsb' 2 10) v)
        (dst.toNat / 4) (dst.toNat / 4 + 8) := fun m o v ho hm =>
    imemAgreeOutside_trans hm
      (imemAgreeOutside_writeWord_addr (hltW o ho)
        (by rw [w32_add_nat_eq dst o (by omega)]; omega)
        (by rw [w32_add_nat_eq dst o (by omega)]; omega))
  constructor
  · apply List.ext_getElem (by simp [readWords_length])
    intro k hk _
    have hk8 : k < 8 := by simpa [readWords_length] using hk
    rw [readWords_getElem _ dst 8 k hk8 hhi]
    match k, hk8 with
    | 0, _ =>
      repeat (first | rw [hrdNe _ _ 0 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 1, _ =>
      repeat (first | rw [hrdNe _ _ 4 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 2, _ =>
      repeat (first | rw [hrdNe _ _ 8 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 3, _ =>
      repeat (first | rw [hrdNe _ _ 12 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 4, _ =>
      repeat (first | rw [hrdNe _ _ 16 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 5, _ =>
      repeat (first | rw [hrdNe _ _ 20 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 6, _ =>
      repeat (first | rw [hrdNe _ _ 24 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
    | 7, _ =>
      repeat (first | rw [hrdNe _ _ 28 _ (by decide) (by decide) (by decide)]
                    | exact WordMem.readWord_writeWord_same _ _ _)
  · exact hstep _ 28 w7 (by decide) (hstep _ 24 w6 (by decide) (hstep _ 20 w5 (by decide)
      (hstep _ 16 w4 (by decide) (hstep _ 12 w3 (by decide) (hstep _ 8 w2 (by decide)
        (hstep _ 4 w1 (by decide) (hstep _ 0 w0 (by decide) (imemAgreeOutside_refl im0 _ _))))))))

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
    dsimp only; rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSub7 (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xa4 9 = some feSub7Ops := by rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPA (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xc4 11 = some feSubCaddPOpsA :=
      by rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPB (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0xec 9 = some feSubCaddPOpsB :=
      by rcases hcid with rfl | rfl | rfl <;> decide
private theorem cert_feSubCaddPC (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    decodeMegaBlock cid 0x10e 9 = some feSubCaddPOpsC :=
      by rcases hcid with rfl | rfl | rfl <;> decide
theorem cert_feSubRet (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2) :
    checkJalrAt cid 0x128 .x1 = true := by rcases hcid with rfl | rfl | rfl <;> decide

private theorem cert_csubPFA (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0) 8 = some (csubPFlagOpsA (csubBase isC0)) := by
  cases isC0 <;> decide
private theorem cert_csubPFB (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x20) 9 =
      some (csubPFlagOpsB (csubBase isC0)) := by
  cases isC0 <;> decide
private theorem cert_csubPSA (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x40) 10 =
      some (csubPSubOpsA (csubBase isC0)) := by
  cases isC0 <;> decide
private theorem cert_csubPSB (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x60) 9 = some (csubPSubOpsB (csubBase isC0)) :=
      by
  cases isC0 <;> decide
private theorem cert_csubPSC (isC0 : Bool) :
    decodeMegaBlock (csubCid isC0) (csubBase isC0 + 0x82) 7 = some (csubPSubOpsC (csubBase isC0)) :=
      by
  cases isC0 <;> decide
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
    addr_off_stack cid dstPtr o hdLo (by omega) hd4 h4
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  -- Abstract intermediates as opaque FVars to keep kernel whnf O(1)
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
  -- Chunk A (11 ops)
  have hpreA : MegaBlockPre cid feSubCaddPOpsA c0 im0 [] := by
    simp only [feSubCaddPOpsA, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, ha0,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32]
    exact ⟨trivial, trivial, hstk 0 (by decide) (by decide), trivial, trivial,
      hstk 4 (by decide) (by decide), trivial, trivial, trivial, trivial,
      hstk 8 (by decide) (by decide), trivial⟩
  let rA := evalMegaBlock feSubCaddPOpsA c0 im0 []
  have hblkA := coreIoExec_of_megaBlock cid 11 0xc4 feSubCaddPOpsA (cert_feSubCaddPA cid hcid)
    c0 im0 [] hpc hnt hnp hld hpreA
  dsimp only at hblkA
  have hpcA : rA.1.pc = 0xec#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregA : getSReg rA.1 .x10 = dstPtr ∧ getSReg rA.1 .x4 = u3 ∧ getSReg rA.1 .x26 = u4 ∧
      getSReg rA.1 .x27 = u5 ∧ getSReg rA.1 .x11 = u6 ∧ getSReg rA.1 .x12 = u7 ∧
      getSReg rA.1 .x5 = t0 ∧ getSReg rA.1 .x6 = a3 ∧ getSReg rA.1 .x1 = ra ∧
      getSReg rA.1 .x2 = getSReg c0 .x2 := by
    simp only [rA, feSubCaddPOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      ha0, hra, h8, h9, h3, h4, h26, h27, h11, h12, h5, show getSReg c0 .x0 = 0#32 from rfl,
      BitVec.zero_add, hk0, hk1, hk2, ha3, and_self]
  have himA : rA.2.1 =
      ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 - t0)).writeWord
        ((dstPtr + 4#32).extractLsb' 2 10) (u1 - k0)).writeWord
        ((dstPtr + 8#32).extractLsb' 2 10) (u2 - k1) := by
    simp only [rA, feSubCaddPOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      ha0, h8, h9, h3, h5, show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, hk0, hk1]
  have hldA : MegaImemLoaded cid rA.2.1 := by
    rw [himA]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hld (hstk 0 (by decide) (by decide)))
        (hstk 4 (by decide) (by decide)))
      (hstk 8 (by decide) (by decide))
  obtain ⟨cA, imA, trA, hblkA', hpcA', htrA', hnpA', hldA', hcmA', hregA', himA'⟩ :
      ∃ cA imA trA,
        CoreIoExec cid trA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cA ∧ im = imA ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded cid im) ∧
        cA.pc = 0xec#32 ∧ cA.trapped = false ∧ cA.pendingWb = none ∧ MegaImemLoaded cid imA ∧
        commProj trA = [] ∧
        (getSReg cA .x10 = dstPtr ∧ getSReg cA .x4 = u3 ∧ getSReg cA .x26 = u4 ∧
          getSReg cA .x27 = u5 ∧ getSReg cA .x11 = u6 ∧ getSReg cA .x12 = u7 ∧
          getSReg cA .x5 = t0 ∧ getSReg cA .x6 = a3 ∧ getSReg cA .x1 = ra ∧
          getSReg cA .x2 = getSReg c0 .x2) ∧
        imA = ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 - t0)).writeWord
          ((dstPtr + 4#32).extractLsb' 2 10) (u1 - k0)).writeWord
          ((dstPtr + 8#32).extractLsb' 2 10) (u2 - k1) :=
    ⟨rA.1, rA.2.1, rA.2.2.2, hblkA, hpcA, htrA, hnpA, hldA, rfl, hregA, himA⟩
  -- Chunk B (9 ops)
  have hpreB : MegaBlockPre cid feSubCaddPOpsB cA imA [] := by
    simp only [feSubCaddPOpsB, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregA'.1,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32]
    exact ⟨trivial, trivial, hstk 12 (by decide) (by decide), trivial, trivial,
      hstk 16 (by decide) (by decide), trivial, trivial, hstk 20 (by decide) (by decide), trivial⟩
  let rB := evalMegaBlock feSubCaddPOpsB cA imA []
  have hblkB := coreIoExec_of_megaBlock cid 9 0xec feSubCaddPOpsB (cert_feSubCaddPB cid hcid)
    cA imA [] hpcA' htrA' hnpA' hldA' hpreB
  dsimp only at hblkB
  have hpcB : rB.1.pc = 0x10e#32 := by rw [evalMegaBlock_pc, hpcA']; decide
  have htrB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrA'
  have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA'
  have hregB : getSReg rB.1 .x10 = dstPtr ∧ getSReg rB.1 .x11 = u6 ∧ getSReg rB.1 .x12 = u7 ∧
      getSReg rB.1 .x5 = t0 ∧ getSReg rB.1 .x6 = k5 ∧ getSReg rB.1 .x1 = ra ∧
      getSReg rB.1 .x2 = getSReg c0 .x2 := by
    simp only [rB, feSubCaddPOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hregA'.1, hregA'.2.1, hregA'.2.2.1, hregA'.2.2.2.1, hregA'.2.2.2.2.1, hregA'.2.2.2.2.2.1,
      hregA'.2.2.2.2.2.2.1, hregA'.2.2.2.2.2.2.2.1, hregA'.2.2.2.2.2.2.2.2.1,
        hregA'.2.2.2.2.2.2.2.2.2,
      hk3, hk4, hk5, and_self]
  have himB : rB.2.1 =
      ((imA.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 + a3)).writeWord
        ((dstPtr + 16#32).extractLsb' 2 10) (u4 + k3)).writeWord
        ((dstPtr + 20#32).extractLsb' 2 10) (u5 + k4) := by
    simp only [rB, feSubCaddPOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hregA'.1, hregA'.2.1, hregA'.2.2.1, hregA'.2.2.2.1, hregA'.2.2.2.2.2.2.2.1,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, hk3, hk4]
  have hldB : MegaImemLoaded cid rB.2.1 := by
    rw [himB]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldA' (hstk 12 (by decide) (by decide)))
        (hstk 16 (by decide) (by decide)))
      (hstk 20 (by decide) (by decide))
  obtain ⟨cB, imB, trB, hblkB', hpcB', htrB', hnpB', hldB', hcmB', hregB', himB'⟩ :
      ∃ cB imB trB,
        CoreIoExec cid trB (fun c im => c = cA ∧ im = imA)
          (fun c im => c = cB ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded cid im) ∧
        cB.pc = 0x10e#32 ∧ cB.trapped = false ∧ cB.pendingWb = none ∧ MegaImemLoaded cid imB ∧
        commProj trB = [] ∧
        (getSReg cB .x10 = dstPtr ∧ getSReg cB .x11 = u6 ∧ getSReg cB .x12 = u7 ∧
          getSReg cB .x5 = t0 ∧ getSReg cB .x6 = k5 ∧ getSReg cB .x1 = ra ∧
          getSReg cB .x2 = getSReg c0 .x2) ∧
        imB = ((imA.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 + a3)).writeWord
          ((dstPtr + 16#32).extractLsb' 2 10) (u4 + k3)).writeWord
          ((dstPtr + 20#32).extractLsb' 2 10) (u5 + k4) :=
    ⟨rB.1, rB.2.1, rB.2.2.2, hblkB, hpcB, htrB, hnpB, hldB, rfl, hregB, himB⟩
  -- Chunk C (9 ops) + ret
  have hpreC : MegaBlockPre cid feSubCaddPOpsC cB imB [] := by
    simp only [feSubCaddPOpsC, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregB'.1,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨trivial, trivial, trivial, hstk 24 (by decide) (by decide), trivial, trivial, trivial,
      trivial, hstk 28 (by decide) (by decide), trivial⟩
  let rC := evalMegaBlock feSubCaddPOpsC cB imB []
  have hblkC := coreIoExec_of_megaBlock cid 9 0x10e feSubCaddPOpsC (cert_feSubCaddPC cid hcid)
    cB imB [] hpcB' htrB' hnpB' hldB' hpreC
  dsimp only at hblkC
  have hpcC : rC.1.pc = 0x128#32 := by rw [evalMegaBlock_pc, hpcB']; decide
  have htrC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans htrB'
  have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB'
  have himC : rC.2.1 =
      (imB.writeWord ((dstPtr + 24#32).extractLsb' 2 10) r6).writeWord
        ((dstPtr + 28#32).extractLsb' 2 10) r7 := by
    simp only [rC, feSubCaddPOpsC, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregB'.1, hregB'.2.1, hregB'.2.2.1,
      hregB'.2.2.2.1, hregB'.2.2.2.2.1, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32,
      hs6a, hk6a, hr6, hk6b, hk6, hr7]
  have hregC : getSReg rC.1 .x1 = ra ∧ getSReg rC.1 .x2 = getSReg c0 .x2 := by
    simp only [rC, feSubCaddPOpsC, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregB'.2.2.2.2.2.1, hregB'.2.2.2.2.2.2,
      and_self]
  have hldC : MegaImemLoaded cid rC.2.1 := by
    rw [himC]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldB' (hstk 24 (by decide) (by decide)))
      (hstk 28 (by decide) (by decide))
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr (u0 - t0) (u1 - k0) (u2 - k1) (u3 + a3)
    (u4 + k3) (u5 + k4) r6 r7 hd4 hdHi
  have himEq : rC.2.1 =
      (((((((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 - t0)).writeWord
        ((dstPtr + 4#32).extractLsb' 2 10) (u1 - k0)).writeWord
        ((dstPtr + 8#32).extractLsb' 2 10) (u2 - k1)).writeWord
        ((dstPtr + 12#32).extractLsb' 2 10) (u3 + a3)).writeWord
        ((dstPtr + 16#32).extractLsb' 2 10) (u4 + k3)).writeWord
        ((dstPtr + 20#32).extractLsb' 2 10) (u5 + k4)).writeWord
        ((dstPtr + 24#32).extractLsb' 2 10) r6).writeWord
        ((dstPtr + 28#32).extractLsb' 2 10) r7 := by rw [himC, himB', himA']
  rw [← himEq] at hrd8 hag8
  have hmath := feSub_caddP_spec u0 u1 u2 u3 u4 u5 u6 u7 t0 a b ha hb ht0 heq
  dsimp only at hmath
  rw [hk0, hk1, hk2, ha3, hk3, hk4, hk5, hs6a, hk6a, hr6, hk6b, hk6, hr7] at hmath
  have hwsEq : [u0 - t0, u1 - k0, u2 - k1, u3 + a3, u4 + k3, u5 + k4, r6, r7] =
      natToWords32 8 (fpSub a b) := by
    apply words32Nat_inj (by simp [natToWords32_length])
    rw [words32Nat_natToWords32,
      Nat.mod_eq_of_lt (Nat.lt_trans (by rw [← hmath.1]; exact hmath.2) p256_lt_pow256)]
    exact hmath.1
  have hret := coreIoExec_jalr cid 0x128 .x1 (cert_feSubRet cid hcid) rC.1 rC.2.1
    hpcC htrC hnpC hldC (by rw [hregC.1]; exact hraEven)
  have hrun := ((hblkA'.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨((trA ++ trB) ++ rC.2.2.2) ++ [(0x128#32, .pure)],
    { rC.1 with pc := getSReg rC.1 .x1 }, rC.2.1,
    by rw [commProj_append, commProj_append, commProj_append, hcmA', hcmB']; rfl, hrun,
    hregC.1, htrC, hnpC, hldC, hag8, by rw [hrd8, hwsEq],
    by rw [getSReg_with_pc]; exact hregC.1, by rw [getSReg_with_pc]; exact hregC.2⟩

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
      unfold BitVec.ult; simp [BitVec.toNat_ofNat]
    simp only [show (0#32 : W32).toNat = 0 from rfl, BitVec.sub_zero, hlt0,
      Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h1 h2 ⊢
    cases hb : ai.ult bi <;> simp [hb] at h2 ⊢ <;> omega
  · simp only [show (1#32 : W32).toNat = 1 from rfl] at h1 h2 ⊢
    cases hb1 : ai.ult 1#32 <;> cases hb2 : (ai - 1#32).ult bi <;>
      simp [hb1, hb2] at h1 h2 ⊢
    · omega
    · omega
    · omega
    · have hai := ai.isLt; have hbi := bi.isLt; omega

private theorem subLimb_exec (cid : CoreId) (pc : Nat) (off : Int64) (dstReg : Reg)
    (hcert : decodeMegaBlock cid pc 7 = some (subLimbOps pc off dstReg))
    (c0 : CSt) (im0 : Imem) (aPtr bPtr ai bi bin : W32)
    (hdst : isWritableSReg dstReg = true)
    (hne : dstReg ≠ .x5 ∧ dstReg ≠ .x11 ∧ dstReg ≠ .x12 ∧ dstReg ≠ .x14 ∧ dstReg ≠ .x15)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (h11 : getSReg c0 .x11 = aPtr) (h12 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = bin)
    (haLoc : isLocalWordAddr (aPtr + off.toBitVec.setWidth 32))
    (hbLoc : isLocalWordAddr (bPtr + off.toBitVec.setWidth 32))
    (haVal : im0.readWord ((aPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = ai)
    (hbVal : im0.readWord ((bPtr + off.toBitVec.setWidth 32).extractLsb' 2 10) = bi) :
    let b1 : W32 := if ai.ult bin then 1#32 else 0#32
    let t := ai - bin
    let b2 : W32 := if t.ult bi then 1#32 else 0#32
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = w32 (pc + 24) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dstReg = t - bi ∧ getSReg c1 .x5 = b2 + b1 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 → reg ≠ dstReg →
        getSReg c1 reg = getSReg c0 reg := by
  have hpc24 : w32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = w32 (pc + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre cid (subLimbOps pc off dstReg) c0 im0 [] := by
    simp [subLimbOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h11, h12, haLoc, hbLoc]
  let r := evalMegaBlock (subLimbOps pc off dstReg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock cid 7 pc (subLimbOps pc off dstReg) hcert
    c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  refine ⟨r.2.2.2, r.1, rfl, hblk, by
      rw [evalMegaBlock_pc, hpc]
      apply BitVec.eq_of_toNat_eq
      simp [blockBytes, subLimbOps, BitVec.toNat_add],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_⟩
  · simp only [r, subLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1, ↓reduceIte,
      h11, h12, h5, haVal, hbVal]
  · simp only [r, subLimbOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1.symm,
      hne.2.2.2.2.symm, ↓reduceIte, h11, h12, h5, haVal, hbVal]
  · intro reg h13 h14 h15 hr5 hd
    simp only [r, subLimbOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ h14, hget _ _ _ _ h15, hget _ _ _ _ hr5, hget _ _ _ _ hd]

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
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  -- Step 0: limb 0 (4 ops)
  have hp0 : MegaBlockPre cid feSub0Ops c0 im0 [] := by
    simp only [feSub0Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32]
    exact ⟨hlocA 0 (by decide) (by decide), hlocB 0 (by decide) (by decide), trivial, trivial,
      trivial⟩
  let r0 := evalMegaBlock feSub0Ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock cid 4 0x08 feSub0Ops (cert_feSub0 cid hcid)
    c0 im0 [] hpc hnt hnp hld hp0
  dsimp only at hblk0
  have hpc0 : r0.1.pc = w32 0x14 := by rw [evalMegaBlock_pc, hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨u0, hu0⟩ : ∃ v : W32, a0 - b0 = v := ⟨_, rfl⟩
  obtain ⟨c0b, hc0b⟩ : ∃ v : W32, (if a0.ult b0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have h0v : getSReg r0.1 .x8 = u0 ∧ getSReg r0.1 .x5 = c0b ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x5 → reg ≠ .x8 → getSReg r0.1 reg = getSReg c0 reg :=
        by
    refine ⟨?_, ?_, fun reg h13 h14 h5 h8 => by
      simp only [r0, feSub0Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
        hget _ _ _ _ h14, hget _ _ _ _ h5, hget _ _ _ _ h8]⟩
    · simp only [r0, feSub0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32,
        ha0v, hb0v, hu0]
    · simp only [r0, feSub0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw13,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, ha1, ha2, i64w (0 : Int64) 0#32,
        ha0v, hb0v, hc0b]
  -- Steps 1..6 via subLimb_exec (each 7 ops, opaque FVar carries!)
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, hd1, hb1, hfr1⟩ :=
    subLimb_exec cid 0x14 4 .x9 (cert_feSubLimb cid hcid 0) r0.1 im0 aPtr bPtr a1 b1 c0b
      (by decide) (by decide) hpc0 htr0 hnp0 hld
      ((h0v.2.2 .x11 (by decide) (by decide) (by decide) (by decide)).trans ha1)
      ((h0v.2.2 .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2) h0v.2.1
      (by simpa [i64w (4 : Int64) 4#32] using hlocA 4 (by decide) (by decide))
      (by simpa [i64w (4 : Int64) 4#32] using hlocB 4 (by decide) (by decide))
      (by simpa [i64w (4 : Int64) 4#32] using ha1v)
      (by simpa [i64w (4 : Int64) 4#32] using hb1v)
  obtain ⟨u1, hu1⟩ : ∃ v : W32, (a1 - c0b) - b1 = v := ⟨_, rfl⟩
  obtain ⟨c1b, hc1b⟩ : ∃ v : W32,
      (if (a1 - c0b).ult b1 then 1#32 else 0#32) + (if a1.ult c0b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu1] at hd1; rw [hc1b] at hb1
  have s1_11 := (hfr1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((h0v.2.2 .x11 (by decide) (by decide) (by decide) (by decide)).trans ha1)
  have s1_12 := (hfr1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((h0v.2.2 .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2)
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, hd2, hb2, hfr2⟩ :=
    subLimb_exec cid 0x2c 8 .x3 (cert_feSubLimb cid hcid 1) s1 im0 aPtr bPtr a2 b2 c1b
      (by decide) (by decide) hpc1 hnt1 hnp1 hld s1_11 s1_12 hb1
      (by simpa [i64w (8 : Int64) 8#32] using hlocA 8 (by decide) (by decide))
      (by simpa [i64w (8 : Int64) 8#32] using hlocB 8 (by decide) (by decide))
      (by simpa [i64w (8 : Int64) 8#32] using ha2v)
      (by simpa [i64w (8 : Int64) 8#32] using hb2v)
  obtain ⟨u2, hu2⟩ : ∃ v : W32, (a2 - c1b) - b2 = v := ⟨_, rfl⟩
  obtain ⟨c2b, hc2b⟩ : ∃ v : W32,
      (if (a2 - c1b).ult b2 then 1#32 else 0#32) + (if a2.ult c1b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu2] at hd2; rw [hc2b] at hb2
  have s2_11 := (hfr2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s1_11
  have s2_12 := (hfr2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s1_12
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, hd3, hb3, hfr3⟩ :=
    subLimb_exec cid 0x44 12 .x4 (cert_feSubLimb cid hcid 2) s2 im0 aPtr bPtr a3 b3 c2b
      (by decide) (by decide) hpc2 hnt2 hnp2 hld s2_11 s2_12 hb2
      (by simpa [i64w (12 : Int64) 12#32] using hlocA 12 (by decide) (by decide))
      (by simpa [i64w (12 : Int64) 12#32] using hlocB 12 (by decide) (by decide))
      (by simpa [i64w (12 : Int64) 12#32] using ha3v)
      (by simpa [i64w (12 : Int64) 12#32] using hb3v)
  obtain ⟨u3, hu3⟩ : ∃ v : W32, (a3 - c2b) - b3 = v := ⟨_, rfl⟩
  obtain ⟨c3b, hc3b⟩ : ∃ v : W32,
      (if (a3 - c2b).ult b3 then 1#32 else 0#32) + (if a3.ult c2b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu3] at hd3; rw [hc3b] at hb3
  have s3_11 := (hfr3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s2_11
  have s3_12 := (hfr3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s2_12
  obtain ⟨tr4, s4, hcm4, hex4, hpc4, hnt4, hnp4, hd4v, hb4v, hfr4⟩ :=
    subLimb_exec cid 0x5c 16 .x26 (cert_feSubLimb cid hcid 3) s3 im0 aPtr bPtr a4 b4 c3b
      (by decide) (by decide) hpc3 hnt3 hnp3 hld s3_11 s3_12 hb3
      (by simpa [i64w (16 : Int64) 16#32] using hlocA 16 (by decide) (by decide))
      (by simpa [i64w (16 : Int64) 16#32] using hlocB 16 (by decide) (by decide))
      (by simpa [i64w (16 : Int64) 16#32] using ha4v)
      (by simpa [i64w (16 : Int64) 16#32] using hb4v)
  obtain ⟨u4, hu4⟩ : ∃ v : W32, (a4 - c3b) - b4 = v := ⟨_, rfl⟩
  obtain ⟨c4b, hc4b⟩ : ∃ v : W32,
      (if (a4 - c3b).ult b4 then 1#32 else 0#32) + (if a4.ult c3b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu4] at hd4v; rw [hc4b] at hb4v
  have s4_11 := (hfr4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s3_11
  have s4_12 := (hfr4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s3_12
  obtain ⟨tr5, s5, hcm5, hex5, hpc5, hnt5, hnp5, hd5, hb5, hfr5⟩ :=
    subLimb_exec cid 0x74 20 .x27 (cert_feSubLimb cid hcid 4) s4 im0 aPtr bPtr a5 b5 c4b
      (by decide) (by decide) hpc4 hnt4 hnp4 hld s4_11 s4_12 hb4v
      (by simpa [i64w (20 : Int64) 20#32] using hlocA 20 (by decide) (by decide))
      (by simpa [i64w (20 : Int64) 20#32] using hlocB 20 (by decide) (by decide))
      (by simpa [i64w (20 : Int64) 20#32] using ha5v)
      (by simpa [i64w (20 : Int64) 20#32] using hb5v)
  obtain ⟨u5, hu5⟩ : ∃ v : W32, (a5 - c4b) - b5 = v := ⟨_, rfl⟩
  obtain ⟨c5b, hc5b⟩ : ∃ v : W32,
      (if (a5 - c4b).ult b5 then 1#32 else 0#32) + (if a5.ult c4b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu5] at hd5; rw [hc5b] at hb5
  have s5_11 := (hfr5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s4_11
  have s5_12 := (hfr5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s4_12
  obtain ⟨tr6, s6, hcm6, hex6, hpc6, hnt6, hnp6, hd6, hb6, hfr6⟩ :=
    subLimb_exec cid 0x8c 24 .x13 (cert_feSubLimb cid hcid 5) s5 im0 aPtr bPtr a6 b6 c5b
      (by decide) (by decide) hpc5 hnt5 hnp5 hld s5_11 s5_12 hb5
      (by simpa [i64w (24 : Int64) 24#32] using hlocA 24 (by decide) (by decide))
      (by simpa [i64w (24 : Int64) 24#32] using hlocB 24 (by decide) (by decide))
      (by simpa [i64w (24 : Int64) 24#32] using ha6v)
      (by simpa [i64w (24 : Int64) 24#32] using hb6v)
  obtain ⟨u6, hu6⟩ : ∃ v : W32, (a6 - c5b) - b6 = v := ⟨_, rfl⟩
  obtain ⟨c6b, hc6b⟩ : ∃ v : W32,
      (if (a6 - c5b).ult b6 then 1#32 else 0#32) + (if a6.ult c5b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  rw [hu6] at hd6; rw [hc6b] at hb6
  have s6_11 := (hfr6 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s5_11
  have s6_12 := (hfr6 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s5_12
  -- Step 7: limb 7 (9 ops)
  have hp7 : MegaBlockPre cid feSub7Ops s6 im0 [] := by
    simp only [feSub7Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      s6_11, s6_12, i64w (28 : Int64) 28#32]
    exact ⟨trivial, hlocA 28 (by decide) (by decide), hlocB 28 (by decide) (by decide),
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  let r7 := evalMegaBlock feSub7Ops s6 im0 []
  have hblk7 := coreIoExec_of_megaBlock cid 9 0xa4 feSub7Ops (cert_feSub7 cid hcid)
    s6 im0 [] hpc6 hnt6 hnp6 hld hp7
  dsimp only at hblk7
  have hpc7 : r7.1.pc = 0xc4#32 := by rw [evalMegaBlock_pc, hpc6]; decide
  have htr7 : r7.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt6
  have hnp7 : r7.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp6
  obtain ⟨u7, hu7⟩ : ∃ v : W32, (a7 - c6b) - b7 = v := ⟨_, rfl⟩
  obtain ⟨c7b, hc7b⟩ : ∃ v : W32,
      (if (a7 - c6b).ult b7 then 1#32 else 0#32) + (if a7.ult c6b then 1#32 else 0#32) = v :=
        ⟨_, rfl⟩
  have hr7fr : ∀ reg, reg ≠ .x15 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x5 →
      getSReg r7.1 reg = getSReg s6 reg := fun reg h15 h11 h12 h14 h5 => by
    simp only [r7, feSub7Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h15,
      hget _ _ _ _ h11, hget _ _ _ _ h12, hget _ _ _ _ h14, hget _ _ _ _ h5]
  have hr7v : getSReg r7.1 .x11 = u6 ∧ getSReg r7.1 .x12 = u7 ∧ getSReg r7.1 .x5 = c7b := by
    simp only [r7, feSub7Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, s6_11, s6_12, hd6, hb6, i64w (0 : Int64) 0#32,
      i64w (28 : Int64) 28#32, BitVec.add_zero, ha7v, hb7v, hu7, hc7b, and_self]
  -- Telescoping exact borrow equation across all 8 limbs
  have hs0 : (c0b = 0#32 ∨ c0b = 1#32) ∧ u0.toNat + b0.toNat = a0.toNat + c0b.toNat * 2 ^ 32 := by
    have h := bv32_sub_borrow a0 b0
    rw [← hu0, ← hc0b]
    cases hb : a0.ult b0 <;> simp [hb] at h ⊢ <;> omega
  have hs1 := subLimb_exact a1 b1 c0b hs0.1; dsimp only at hs1; rw [hu1, hc1b] at hs1
  have hs2 := subLimb_exact a2 b2 c1b hs1.1; dsimp only at hs2; rw [hu2, hc2b] at hs2
  have hs3 := subLimb_exact a3 b3 c2b hs2.1; dsimp only at hs3; rw [hu3, hc3b] at hs3
  have hs4 := subLimb_exact a4 b4 c3b hs3.1; dsimp only at hs4; rw [hu4, hc4b] at hs4
  have hs5 := subLimb_exact a5 b5 c4b hs4.1; dsimp only at hs5; rw [hu5, hc5b] at hs5
  have hs6 := subLimb_exact a6 b6 c5b hs5.1; dsimp only at hs6; rw [hu6, hc6b] at hs6
  have hs7 := subLimb_exact a7 b7 c6b hs6.1; dsimp only at hs7; rw [hu7, hc7b] at hs7
  have htele : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] +
      words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] =
      words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] + c7b.toNat * 2 ^ 256 := by
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero]
    have h256 : (2 ^ 256 : Nat) = 2 ^ 32 *
      (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by decide
    rw [h256]
    grind
  have hf := fun (r : Reg) (h13 : r ≠ .x13) (h14 : r ≠ .x14) (h15 : r ≠ .x15)
      (h5 : r ≠ .x5) (h8 : r ≠ .x8) (h9 : r ≠ .x9) (h3 : r ≠ .x3) (h4 : r ≠ .x4)
      (h26 : r ≠ .x26) (h27 : r ≠ .x27) (h11 : r ≠ .x11) (h12 : r ≠ .x12) =>
    (hr7fr r h15 h11 h12 h14 h5).trans ((hfr6 r h13 h14 h15 h5 h13).trans
      ((hfr5 r h13 h14 h15 h5 h27).trans ((hfr4 r h13 h14 h15 h5 h26).trans
        ((hfr3 r h13 h14 h15 h5 h4).trans ((hfr2 r h13 h14 h15 h5 h3).trans
          ((hfr1 r h13 h14 h15 h5 h9).trans (h0v.2.2 r h13 h14 h5 h8)))))))
  have ⟨a', b', ha'Lt, hb'Lt, htele', hfpEq⟩ :
      ∃ a' b', a' < p256 ∧ b' < p256 ∧
        words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + b' = a' + c7b.toNat * 2 ^ 256 ∧
        fpSub a' b' = fpSub (words32Nat [a0, a1, a2, a3, a4, a5, a6, a7] % p256)
          (words32Nat [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    rcases haCond with hlt | ⟨heqP, hb1⟩
    · exact ⟨_, _, hlt, hbLt, htele, by rw [Nat.mod_eq_of_lt hlt]⟩
    · refine ⟨p256 - 1, words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1, by decide, by omega,
        by omega, ?_⟩
      rw [heqP, Nat.mod_self]
      unfold fpSub
      rw [Nat.mod_eq_of_lt (by decide : p256 - 1 < p256),
        Nat.mod_eq_of_lt (by omega : words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1 < p256),
        Nat.mod_eq_of_lt hbLt, Nat.zero_mod, Nat.zero_add]
      have heq1 : p256 - 1 + (p256 - (words32Nat [b0, b1, b2, b3, b4, b5, b6, b7] - 1)) =
          (p256 - words32Nat [b0, b1, b2, b3, b4, b5, b6, b7]) + p256 := by omega
      rw [heq1, Nat.add_mod_right]
  obtain ⟨trC, c1, im1, hcmC, hexC, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C⟩ :=
    feSubCaddP_exec cid hcid r7.1 im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 c7b
      a' b' ha'Lt hb'Lt hs7.1 htele' hpc7 htr7 hnp7 hld
      ((hf .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0)
      ((hf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra) hraEven
      ((hr7fr .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  ((hfr1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    h0v.1)))))))
      ((hr7fr .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  hd1))))))
      ((hr7fr .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd2)))))
      ((hr7fr .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hfr4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd3))))
      ((hr7fr .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr5 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd4v)))
      ((hr7fr .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr6 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd5))
      hr7v.1 hr7v.2.1 hr7v.2.2 hdLo hd4 hdHi
  have h2eq : getSReg r7.1 .x2 = getSReg c0 .x2 :=
    hf .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrun := (((((((hblk0.trans (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblk7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  rw [hfpEq] at hrdC
  exact ⟨_, c1, im1,
    by simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcmC]; rfl,
    hrun, hpcC, hntC, hnpC, hldC, hagC, hrdC, h1C, h2C.trans h2eq⟩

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
    fun o h4 hlt => addr_off_stack (csubCid isC0) dstPtr o hdLo (by omega) hd4 h4
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hlt1 : ∀ x : W32, x.ult 1#32 = (x == 0#32) := fun x => by
    unfold BitVec.ult
    by_cases hx : x = 0#32
    · subst hx; decide
    · have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
      rw [beq_false_of_ne hx, decide_eq_false (by simp [BitVec.toNat_ofNat]; omega)]
  have h0lt : ∀ x : W32, (0#32 : W32).ult x = (x != 0#32) := fun x => by
    unfold BitVec.ult
    by_cases hx : x = 0#32
    · subst hx; decide
    · have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
      simp [bne, beq_false_of_ne hx, BitVec.toNat_ofNat]; omega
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
  -- Chunk 1: csubPFlagOpsA (8 ops)
  have hpFA : MegaBlockPre (csubCid isC0) (csubPFlagOpsA (csubBase isC0)) c0 im0 [] := by
    simp [csubPFlagOpsA, MegaBlockPre, MegaMiniPre]
  let rFA := evalMegaBlock (csubPFlagOpsA (csubBase isC0)) c0 im0 []
  have hblkFA := coreIoExec_of_megaBlock (csubCid isC0) 8 (csubBase isC0)
    (csubPFlagOpsA (csubBase isC0)) (cert_csubPFA isC0) c0 im0 [] hpc hnt hnp hld hpFA
  dsimp only at hblkFA
  have hpcFA : rFA.1.pc = w32 (csubBase isC0 + 0x20) := by
    rw [evalMegaBlock_pc, hpc]; cases isC0 <;> decide
  have htrFA : rFA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpFA : rFA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregFA : getSReg rFA.1 .x5 = f0 ∧ getSReg rFA.1 .x10 = dstPtr ∧
      getSReg rFA.1 .x8 = u0 ∧ getSReg rFA.1 .x9 = u1 ∧ getSReg rFA.1 .x3 = u2 ∧
      getSReg rFA.1 .x4 = u3 ∧ getSReg rFA.1 .x26 = u4 ∧ getSReg rFA.1 .x27 = u5 ∧
      getSReg rFA.1 .x11 = u6 ∧ getSReg rFA.1 .x12 = u7 ∧ getSReg rFA.1 .x14 = carry ∧
      getSReg rFA.1 .x1 = ra ∧ getSReg rFA.1 .x2 = getSReg c0 .x2 := by
    simp only [rFA, csubPFlagOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, reduceCtorEq,
      ↓reduceIte, ha0, hra, h8, h9, h3, h4, h26, h27, h11, h12, h14,
      show getSReg c0 .x0 = 0#32 from rfl, i64w (1 : Int64) 1#32, hlt1, h0lt, hf0, and_self]
  obtain ⟨cFA, trFA, hblkFA', hpcFA', htrFA', hnpFA', hcmFA', hregFA'⟩ :
      ∃ cFA trFA,
        CoreIoExec (csubCid isC0) trFA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cFA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (csubCid isC0) im) ∧
        cFA.pc = w32 (csubBase isC0 + 0x20) ∧ cFA.trapped = false ∧ cFA.pendingWb = none ∧
        commProj trFA = [] ∧
        (getSReg cFA .x5 = f0 ∧ getSReg cFA .x10 = dstPtr ∧
          getSReg cFA .x8 = u0 ∧ getSReg cFA .x9 = u1 ∧ getSReg cFA .x3 = u2 ∧
          getSReg cFA .x4 = u3 ∧ getSReg cFA .x26 = u4 ∧ getSReg cFA .x27 = u5 ∧
          getSReg cFA .x11 = u6 ∧ getSReg cFA .x12 = u7 ∧ getSReg cFA .x14 = carry ∧
          getSReg cFA .x1 = ra ∧ getSReg cFA .x2 = getSReg c0 .x2) :=
    ⟨rFA.1, rFA.2.2.2, hblkFA, hpcFA, htrFA, hnpFA, rfl, hregFA⟩
  -- Chunk 2: csubPFlagOpsB (9 ops)
  have hpFB : MegaBlockPre (csubCid isC0) (csubPFlagOpsB (csubBase isC0)) cFA im0 [] := by
    simp [csubPFlagOpsB, MegaBlockPre, MegaMiniPre]
  let rFB := evalMegaBlock (csubPFlagOpsB (csubBase isC0)) cFA im0 []
  have hblkFB := coreIoExec_of_megaBlock (csubCid isC0) 9 (csubBase isC0 + 0x20)
    (csubPFlagOpsB (csubBase isC0)) (cert_csubPFB isC0) cFA im0 [] hpcFA' htrFA' hnpFA' hld hpFB
  dsimp only at hblkFB
  have hpcFB : rFB.1.pc = w32 (csubBase isC0 + 0x40) := by
    rw [evalMegaBlock_pc, hpcFA']; cases isC0 <;> decide
  have htrFB : rFB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrFA'
  have hnpFB : rFB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFA'
  have hregFB : getSReg rFB.1 .x5 = t0 ∧ getSReg rFB.1 .x10 = dstPtr ∧
      getSReg rFB.1 .x8 = u0 ∧ getSReg rFB.1 .x9 = u1 ∧ getSReg rFB.1 .x3 = u2 ∧
      getSReg rFB.1 .x4 = u3 ∧ getSReg rFB.1 .x26 = u4 ∧ getSReg rFB.1 .x27 = u5 ∧
      getSReg rFB.1 .x11 = u6 ∧ getSReg rFB.1 .x12 = u7 ∧
      getSReg rFB.1 .x1 = ra ∧ getSReg rFB.1 .x2 = getSReg c0 .x2 := by
    simp only [rFB, csubPFlagOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      hregFA'.1, hregFA'.2.1, hregFA'.2.2.1, hregFA'.2.2.2.1, hregFA'.2.2.2.2.1,
        hregFA'.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.2.1, hregFA'.2.2.2.2.2.2.2.2.2.2.2.1,
      hregFA'.2.2.2.2.2.2.2.2.2.2.2.2, show getSReg cFA .x0 = 0#32 from rfl, BitVec.zero_add,
      show (-2 : Int64).toBitVec.setWidth 32 = 0xfffffffe#32 from by decide]
    have ht0f : ((if (u7 + ((if (u6 + f0).ult f0 then 1#32 else 0#32) |||
        (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32))).ult
        ((if (u6 + f0).ult f0 then 1#32 else 0#32) |||
        (if (u6 + f0 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32))
        then 1#32 else 0#32) ||| carry) = t0 := by rw [← hf0]; exact ht0
    exact ⟨ht0f, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  obtain ⟨cFB, trFB, hblkFB', hpcFB', htrFB', hnpFB', hcmFB', hregFB'⟩ :
      ∃ cFB trFB,
        CoreIoExec (csubCid isC0) trFB (fun c im => c = cFA ∧ im = im0)
          (fun c im => c = cFB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (csubCid isC0) im) ∧
        cFB.pc = w32 (csubBase isC0 + 0x40) ∧ cFB.trapped = false ∧ cFB.pendingWb = none ∧
        commProj trFB = [] ∧
        (getSReg cFB .x5 = t0 ∧ getSReg cFB .x10 = dstPtr ∧
          getSReg cFB .x8 = u0 ∧ getSReg cFB .x9 = u1 ∧ getSReg cFB .x3 = u2 ∧
          getSReg cFB .x4 = u3 ∧ getSReg cFB .x26 = u4 ∧ getSReg cFB .x27 = u5 ∧
          getSReg cFB .x11 = u6 ∧ getSReg cFB .x12 = u7 ∧
          getSReg cFB .x1 = ra ∧ getSReg cFB .x2 = getSReg c0 .x2) :=
    ⟨rFB.1, rFB.2.2.2, hblkFB, hpcFB, htrFB, hnpFB, rfl, hregFB⟩
  -- Chunk 3: csubPSubOpsA (10 ops)
  have hpSA : MegaBlockPre (csubCid isC0) (csubPSubOpsA (csubBase isC0)) cFB im0 [] := by
    simp only [csubPSubOpsA, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hregFB'.2.1,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32]
    exact ⟨trivial, trivial, hstk 0 (by decide) (by decide), trivial, trivial,
      hstk 4 (by decide) (by decide), trivial, trivial, trivial,
      hstk 8 (by decide) (by decide), trivial⟩
  let rSA := evalMegaBlock (csubPSubOpsA (csubBase isC0)) cFB im0 []
  have hblkSA := coreIoExec_of_megaBlock (csubCid isC0) 10 (csubBase isC0 + 0x40)
    (csubPSubOpsA (csubBase isC0)) (cert_csubPSA isC0) cFB im0 [] hpcFB' htrFB' hnpFB' hld hpSA
  dsimp only at hblkSA
  have hpcSA : rSA.1.pc = w32 (csubBase isC0 + 0x60) := by
    rw [evalMegaBlock_pc, hpcFB']; cases isC0 <;> decide
  have htrSA : rSA.1.trapped = false := (evalMegaBlock_trapped ..).trans htrFB'
  have hnpSA : rSA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFB'
  have hregSA : getSReg rSA.1 .x5 = t0 ∧ getSReg rSA.1 .x6 = b3 ∧ getSReg rSA.1 .x10 = dstPtr ∧
      getSReg rSA.1 .x4 = u3 ∧ getSReg rSA.1 .x26 = u4 ∧ getSReg rSA.1 .x27 = u5 ∧
      getSReg rSA.1 .x11 = u6 ∧ getSReg rSA.1 .x12 = u7 ∧
      getSReg rSA.1 .x1 = ra ∧ getSReg rSA.1 .x2 = getSReg c0 .x2 := by
    simp only [rSA, csubPSubOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte,
      hregFB'.1, hregFB'.2.1, hregFB'.2.2.1, hregFB'.2.2.2.1, hregFB'.2.2.2.2.1,
        hregFB'.2.2.2.2.2.1,
      hregFB'.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.2.1,
      hregFB'.2.2.2.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.2.2.2.1, hregFB'.2.2.2.2.2.2.2.2.2.2.2,
      hk0, hk1, hk2, hb3, and_self]
  have himSA : rSA.2.1 =
      ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 + t0)).writeWord
        ((dstPtr + 4#32).extractLsb' 2 10) (u1 + k0)).writeWord
        ((dstPtr + 8#32).extractLsb' 2 10) (u2 + k1) := by
    simp only [rSA, csubPSubOpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte,
      hregFB'.1, hregFB'.2.1, hregFB'.2.2.1, hregFB'.2.2.2.1, hregFB'.2.2.2.2.1,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, hk0, hk1]
  have hldSA : MegaImemLoaded (csubCid isC0) rSA.2.1 := by
    rw [himSA]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hld (hstk 0 (by decide) (by decide)))
        (hstk 4 (by decide) (by decide)))
      (hstk 8 (by decide) (by decide))
  obtain ⟨cSA, imSA, trSA, hblkSA', hpcSA', htrSA', hnpSA', hldSA', hcmSA', hregSA', himSA'⟩ :
      ∃ cSA imSA trSA,
        CoreIoExec (csubCid isC0) trSA (fun c im => c = cFB ∧ im = im0)
          (fun c im => c = cSA ∧ im = imSA ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (csubCid isC0) im) ∧
        cSA.pc = w32 (csubBase isC0 + 0x60) ∧ cSA.trapped = false ∧ cSA.pendingWb = none ∧
        MegaImemLoaded (csubCid isC0) imSA ∧ commProj trSA = [] ∧
        (getSReg cSA .x5 = t0 ∧ getSReg cSA .x6 = b3 ∧ getSReg cSA .x10 = dstPtr ∧
          getSReg cSA .x4 = u3 ∧ getSReg cSA .x26 = u4 ∧ getSReg cSA .x27 = u5 ∧
          getSReg cSA .x11 = u6 ∧ getSReg cSA .x12 = u7 ∧
          getSReg cSA .x1 = ra ∧ getSReg cSA .x2 = getSReg c0 .x2) ∧
        imSA = ((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 + t0)).writeWord
          ((dstPtr + 4#32).extractLsb' 2 10) (u1 + k0)).writeWord
          ((dstPtr + 8#32).extractLsb' 2 10) (u2 + k1) :=
    ⟨rSA.1, rSA.2.1, rSA.2.2.2, hblkSA, hpcSA, htrSA, hnpSA, hldSA, rfl, hregSA, himSA⟩
  -- Chunk 4: csubPSubOpsB (9 ops)
  have hpSB : MegaBlockPre (csubCid isC0) (csubPSubOpsB (csubBase isC0)) cSA imSA [] := by
    simp only [csubPSubOpsB, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        hregSA'.2.2.1,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32]
    exact ⟨trivial, trivial, hstk 12 (by decide) (by decide), trivial, trivial,
      hstk 16 (by decide) (by decide), trivial, trivial, hstk 20 (by decide) (by decide), trivial⟩
  let rSB := evalMegaBlock (csubPSubOpsB (csubBase isC0)) cSA imSA []
  have hblkSB := coreIoExec_of_megaBlock (csubCid isC0) 9 (csubBase isC0 + 0x60)
    (csubPSubOpsB (csubBase isC0)) (cert_csubPSB isC0) cSA imSA [] hpcSA' htrSA' hnpSA' hldSA' hpSB
  dsimp only at hblkSB
  have hpcSB : rSB.1.pc = w32 (csubBase isC0 + 0x82) := by
    rw [evalMegaBlock_pc, hpcSA']; cases isC0 <;> decide
  have htrSB : rSB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrSA'
  have hnpSB : rSB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSA'
  have hregSB : getSReg rSB.1 .x5 = t0 ∧ getSReg rSB.1 .x6 = k5 ∧ getSReg rSB.1 .x10 = dstPtr ∧
      getSReg rSB.1 .x11 = u6 ∧ getSReg rSB.1 .x12 = u7 ∧
      getSReg rSB.1 .x1 = ra ∧ getSReg rSB.1 .x2 = getSReg c0 .x2 := by
    simp only [rSB, csubPSubOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hregSA'.1, hregSA'.2.1, hregSA'.2.2.1, hregSA'.2.2.2.1, hregSA'.2.2.2.2.1,
        hregSA'.2.2.2.2.2.1,
      hregSA'.2.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.2.1, hregSA'.2.2.2.2.2.2.2.2.1,
      hregSA'.2.2.2.2.2.2.2.2.2, hk3, hk4, hk5, and_self]
  have himSB : rSB.2.1 =
      ((imSA.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 - b3)).writeWord
        ((dstPtr + 16#32).extractLsb' 2 10) (u4 - k3)).writeWord
        ((dstPtr + 20#32).extractLsb' 2 10) (u5 - k4) := by
    simp only [rSB, csubPSubOpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hregSA'.2.1, hregSA'.2.2.1, hregSA'.2.2.2.1, hregSA'.2.2.2.2.1, hregSA'.2.2.2.2.2.1,
      i64w (12 : Int64) 12#32, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, hk3, hk4]
  have hldSB : MegaImemLoaded (csubCid isC0) rSB.2.1 := by
    rw [himSB]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldSA' (hstk 12 (by decide) (by decide)))
        (hstk 16 (by decide) (by decide)))
      (hstk 20 (by decide) (by decide))
  obtain ⟨cSB, imSB, trSB, hblkSB', hpcSB', htrSB', hnpSB', hldSB', hcmSB', hregSB', himSB'⟩ :
      ∃ cSB imSB trSB,
        CoreIoExec (csubCid isC0) trSB (fun c im => c = cSA ∧ im = imSA)
          (fun c im => c = cSB ∧ im = imSB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (csubCid isC0) im) ∧
        cSB.pc = w32 (csubBase isC0 + 0x82) ∧ cSB.trapped = false ∧ cSB.pendingWb = none ∧
        MegaImemLoaded (csubCid isC0) imSB ∧ commProj trSB = [] ∧
        (getSReg cSB .x5 = t0 ∧ getSReg cSB .x6 = k5 ∧ getSReg cSB .x10 = dstPtr ∧
          getSReg cSB .x11 = u6 ∧ getSReg cSB .x12 = u7 ∧
          getSReg cSB .x1 = ra ∧ getSReg cSB .x2 = getSReg c0 .x2) ∧
        imSB = ((imSA.writeWord ((dstPtr + 12#32).extractLsb' 2 10) (u3 - b3)).writeWord
          ((dstPtr + 16#32).extractLsb' 2 10) (u4 - k3)).writeWord
          ((dstPtr + 20#32).extractLsb' 2 10) (u5 - k4) :=
    ⟨rSB.1, rSB.2.1, rSB.2.2.2, hblkSB, hpcSB, htrSB, hnpSB, hldSB, rfl, hregSB, himSB⟩
  -- Chunk 5: csubPSubOpsC (7 ops) + ret
  have hpSC : MegaBlockPre (csubCid isC0) (csubPSubOpsC (csubBase isC0)) cSB imSB [] := by
    simp only [csubPSubOpsC, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregSB'.2.2.1,
      i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32]
    exact ⟨trivial, trivial, trivial, hstk 24 (by decide) (by decide), trivial, trivial,
      hstk 28 (by decide) (by decide), trivial⟩
  let rSC := evalMegaBlock (csubPSubOpsC (csubBase isC0)) cSB imSB []
  have hblkSC := coreIoExec_of_megaBlock (csubCid isC0) 7 (csubBase isC0 + 0x82)
    (csubPSubOpsC (csubBase isC0)) (cert_csubPSC isC0) cSB imSB [] hpcSB' htrSB' hnpSB' hldSB' hpSC
  dsimp only at hblkSC
  have hpcSC : rSC.1.pc = w32 (csubBase isC0 + 0x98) := by
    rw [evalMegaBlock_pc, hpcSB']; cases isC0 <;> decide
  have htrSC : rSC.1.trapped = false := (evalMegaBlock_trapped ..).trans htrSB'
  have hnpSC : rSC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSB'
  have hb6c : k5 + t0 = b6 := (BitVec.add_comm k5 t0).trans hb6
  have himSC : rSC.2.1 =
      (imSB.writeWord ((dstPtr + 24#32).extractLsb' 2 10) (u6 - b6)).writeWord
        ((dstPtr + 28#32).extractLsb' 2 10) (u7 + a7) := by
    simp only [rSC, csubPSubOpsC, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregSB'.1, hregSB'.2.1, hregSB'.2.2.1,
      hregSB'.2.2.2.1, hregSB'.2.2.2.2.1, i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32,
      hb6c, hk6, ha7]
  have hregSC : getSReg rSC.1 .x1 = ra ∧ getSReg rSC.1 .x2 = getSReg c0 .x2 := by
    simp only [rSC, csubPSubOpsC, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregSB'.2.2.2.2.2.1,
        hregSB'.2.2.2.2.2.2,
      and_self]
  have hldSC : MegaImemLoaded (csubCid isC0) rSC.2.1 := by
    rw [himSC]
    exact megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldSB' (hstk 24 (by decide) (by decide)))
      (hstk 28 (by decide) (by decide))
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr (u0 + t0) (u1 + k0) (u2 + k1) (u3 - b3)
    (u4 - k3) (u5 - k4) (u6 - b6) (u7 + a7) hd4 hdHi
  have himEq : rSC.2.1 =
      (((((((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) (u0 + t0)).writeWord
        ((dstPtr + 4#32).extractLsb' 2 10) (u1 + k0)).writeWord
        ((dstPtr + 8#32).extractLsb' 2 10) (u2 + k1)).writeWord
        ((dstPtr + 12#32).extractLsb' 2 10) (u3 - b3)).writeWord
        ((dstPtr + 16#32).extractLsb' 2 10) (u4 - k3)).writeWord
        ((dstPtr + 20#32).extractLsb' 2 10) (u5 - k4)).writeWord
        ((dstPtr + 24#32).extractLsb' 2 10) (u6 - b6)).writeWord
        ((dstPtr + 28#32).extractLsb' 2 10) (u7 + a7) := by rw [himSC, himSB', himSA']
  rw [← himEq] at hrd8 hag8
  -- Apply csubPFlag_spec + csubP_sub_spec
  have hflag := csubPFlag_spec u0 u1 u2 u3 u4 u5 u6 u7 carry hc
  dsimp only at hflag
  rw [ht0] at hflag
  have hsub : words32Nat [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 := by
    have ht001 : t0 = 0#32 ∨ t0 = 1#32 := by
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; exact Or.inr rfl
      · rw [ite_eq_right hge]; exact Or.inl rfl
    have hlo : t0.toNat * p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6,
      u7] + carry.toNat * 2 ^ 256 := by
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; simp [BitVec.toNat_ofNat]; omega
      · rw [ite_eq_right hge]; simp [BitVec.toNat_ofNat]
    have hhi : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 <
        2 ^ 256 + t0.toNat * p256 := by
      have hpLt := p256_lt_pow256
      rw [hflag]
      by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
      · rw [ite_eq_left hge]; simp [BitVec.toNat_ofNat]; omega
      · rw [ite_eq_right hge]; simp [BitVec.toNat_ofNat]; omega
    have hsp := csubP_sub_spec u0 u1 u2 u3 u4 u5 u6 u7 carry.toNat t0 ht001 hlo hhi
    dsimp only at hsp
    rw [hk0, hk1, hk2, hb3, hk3, hk4, hk5, hb6, hk6, ha7] at hsp
    rw [hsp, hflag]
    by_cases hge : p256 ≤ words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256
    · rw [ite_eq_left hge, show (1#32 : W32).toNat = 1 from rfl, Nat.one_mul]
      have hsubEq : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 =
          (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256) + p256 :=
            by omega
      have hmod : ((words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256) +
          p256) % p256 =
          words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 - p256 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← hsubEq] at hmod
      exact hmod.symm
    · rw [ite_eq_right hge, show (0#32 : W32).toNat = 0 from rfl, Nat.zero_mul, Nat.sub_zero,
        Nat.mod_eq_of_lt (by omega)]
  have hwsEq : [u0 + t0, u1 + k0, u2 + k1, u3 - b3, u4 - k3, u5 - k4, u6 - b6, u7 + a7] =
      natToWords32 8 ((words32Nat [u0, u1, u2, u3, u4, u5, u6,
        u7] + carry.toNat * 2 ^ 256) % p256) := by
    apply words32Nat_inj (by simp [natToWords32_length])
    rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide))
      p256_lt_pow256)]
    exact hsub
  have hret := coreIoExec_jalr (csubCid isC0) (csubBase isC0 + 0x98) .x1 (cert_csubPRet isC0)
    rSC.1 rSC.2.1 hpcSC htrSC hnpSC hldSC (by rw [hregSC.1]; exact hraEven)
  have hrun := ((((hblkFA'.trans (hblkFB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
    h))).trans
      (hblkSA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rSC.1 with pc := getSReg rSC.1 .x1 }, rSC.2.1,
    by simp only [commProj_append, hcmFA', hcmFB', hcmSA', hcmSB']; rfl, hrun, hregSC.1, htrSC,
      hnpSC, hldSC, hag8,
    by rw [hrd8, hwsEq], by rw [getSReg_with_pc]; exact hregSC.1,
    by rw [getSReg_with_pc]; exact hregSC.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
