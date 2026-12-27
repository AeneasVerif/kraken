/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.LadderPrologue
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldBasic
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldFreeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldET2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Montgomery Ladder & Final Swap/Freeze/Stash for 1-BIO X25519 (`X25519_1Bio.Ladder`)

Verifies the 255-iteration Montgomery ladder (`0x0704..0x07a8`) and final `fe_cswap_xz`,
`fe_freeze`, and `.Lstash_x2` (`0x07a8..0x07ca`) of `x25519_tput_1core_sg`.
Re-exports `LadderPrologue` (`start_prologue_part1_spec`, `maskUWords`, `kWordFor`, `kFifo1For`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519

/-! ## 1. Modular Arithmetic & Memory Preservation Helpers -/

local macro "lad_ev " ops:term "," hpc:term "," hsp:term : tactic =>
  `(tactic| (
    dsimp [$ops:term, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [$hpc:term, $hsp:term]
    (repeat' apply And.intro) <;> first | rfl | decide))

private theorem mod_add_fe {a b a' b' : Nat} (ha : a % p25519 = a') (hb : b % p25519 = b') :
    (a + b) % p25519 = feAdd a' b' := by
  rw [feAdd, Nat.add_mod, ha, hb]

private theorem mod_mul_fe {a b a' b' : Nat} (ha : a % p25519 = a') (hb : b % p25519 = b') :
    (a * b) % p25519 = feMul a' b' := by
  rw [feMul, Nat.mul_mod, ha, hb]

private theorem feSub_mod_int {a b : Nat} (hb : b < p25519) :
    (feSub a b : Int) % p25519 = ((a : Int) - (b : Int)) % p25519 := by
  unfold feSub
  by_cases hle : b ≤ a
  · simp only [hle, ↓reduceIte]
    rw [show ((a - b : Nat) : Int) = (a : Int) - (b : Int) by omega]
  · simp only [hle, ↓reduceIte]
    rw [show ((a + p25519 - b : Nat) : Int) = ((a : Int) - (b : Int)) + 1 * (p25519 : Int) by omega,
      Int.add_mul_emod_self_right]

private theorem mod_sub_fe {d a b a' b' : Nat}
    (hd : ((d : Int) - ((a : Int) - (b : Int))) % p25519 = 0)
    (ha : a % p25519 = a') (hb : b % p25519 = b') :
    d % p25519 = feSub a' b' := by
  have hp : 0 < p25519 := by
    unfold p25519
    omega
  have haLt : a' < p25519 := ha ▸ Nat.mod_lt a hp
  have hbLt : b' < p25519 := hb ▸ Nat.mod_lt b hp
  have hfeLt : feSub a' b' < p25519 := by
    unfold feSub
    split <;> omega
  have h1 : (d : Int) % p25519 = ((a' : Int) - (b' : Int)) % p25519 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hd, Int.sub_emod, Int.sub_emod (a' : Int),
      ← Int.natCast_emod, ← Int.natCast_emod, ← Int.natCast_emod, ← Int.natCast_emod, ha, hb,
      Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt]
  exact Int.natCast_inj.mp (by
    rw [Int.natCast_emod, h1, ← feSub_mod_int hbLt, ← Int.natCast_emod, Nat.mod_eq_of_lt hfeLt])

private theorem mod_sub_sq_fe {s2 cb da cb' da' : Nat}
    (hs2 : ((s2 : Int) - ((cb : Int) - (da : Int))) % p25519 = 0)
    (hcb : cb % p25519 = cb') (hda : da % p25519 = da') :
    (s2 * s2) % p25519 = feSqr (feSub da' cb') := by
  have hp : 0 < p25519 := by
    unfold p25519
    omega
  have h1 : (s2 : Int) % p25519 = ((cb' : Int) - (da' : Int)) % p25519 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hs2, Int.sub_emod, Int.sub_emod (cb' : Int),
      ← Int.natCast_emod, ← Int.natCast_emod, ← Int.natCast_emod, ← Int.natCast_emod, hcb, hda,
      Nat.mod_eq_of_lt (hcb ▸ Nat.mod_lt cb hp), Nat.mod_eq_of_lt (hda ▸ Nat.mod_lt da hp)]
  have hsq : ((s2 : Int) * (s2 : Int)) % p25519 =
      ((feSub da' cb' : Int) * (feSub da' cb' : Int)) % p25519 := by
    rw [Int.mul_emod, h1, ← Int.mul_emod, Int.mul_emod (feSub _ _ : Int),
      feSub_mod_int (hcb ▸ Nat.mod_lt cb hp), ← Int.mul_emod]
    congr 1
    grind
  exact Int.natCast_inj.mp (by
    rw [Int.natCast_emod, Int.natCast_mul, hsq]
    simp [feSqr, Int.natCast_emod])

private theorem lad_rwPresMul {im0 im1 : Imem} {out base : BitVec 32}
    (hag : ∀ idx : BitVec 10, (idx.toNat < (0x0f40 - 48) / 4 ∨ 0x0f40 / 4 ≤ idx.toNat) →
      (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hlo : 0x0f40 ≤ base.toNat := by decide) (hhi : base.toNat + 32 ≤ 0x1000 := by decide)
    (hal : base.toNat % 4 = 0 := by decide)
    (hdisj : base.toNat + 32 ≤ out.toNat ∨ out.toNat + 32 ≤ base.toNat := by decide) :
    readWords im1 base 8 = readWords im0 base 8 :=
  List.ext_getElem (by simp [readWords_length]) fun i h1 _ => by
    rw [readWords_length] at h1
    rw [readWords_getElem _ _ _ _ h1 hhi, readWords_getElem _ _ _ _ h1 hhi]
    have hbi := addr_add_toNat (a := base) (k := 4 * i) (by omega)
    have hidx : ((base + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10).toNat = base.toNat / 4 + i := by
      rw [addr_wordIdx_toNat (by omega), hbi]
      omega
    exact hag _ (Or.inr (by omega)) (by rcases hdisj with h | h <;> omega)

/-! ## 2. Decoded Straight-Line Blocks -/

private noncomputable def ladInit2Ops : List (Nat × MiniOp × Nat) :=
  [(0x0704, .fifoPush 1 .x10, 2), (0x0706, .imm .addi .x10 .x0 1, 2),
   (0x0708, .sw .x10 .x2 0, 2), (0x070a, .sw .x10 .x2 96, 2),
   (0x070c, .imm .addi .x15 .x0 255, 4)]
private noncomputable def ladHeadOps : List (Nat × MiniOp × Nat) :=
  [(0x0710, .fifoPop .x14 0, 2), (0x0712, .fifoPop .x11 0, 2),
   (0x0714, .imm .srli .x13 .x14 31, 4), (0x0718, .imm .slli .x14 .x14 1, 2),
   (0x071a, .bin .xor .x12 .x11 .x13, 4), (0x071e, .imm .addi .x15 .x15 (-1), 2),
   (0x0720, .imm .andi .x11 .x15 31, 4)]
private noncomputable def ladPopKOps : List (Nat × MiniOp × Nat) := [(0x0728, .fifoPop .x14 1, 2)]
private noncomputable def ladC0Ops : List (Nat × MiniOp × Nat) :=
  [(0x072a, .fifoPush 0 .x15, 2), (0x072c, .fifoPush 0 .x14, 2), (0x072e, .fifoPush 0 .x13, 2),
   (0x0730, .bin .add .x10 .x0 .x2, 2), (0x0732, .imm .addi .x11 .x2 64, 2)]
private noncomputable def ladC1Ops : List (Nat × MiniOp × Nat) :=
  [(0x0736, .imm .addi .x10 .x2 128, 2), (0x0738, .bin .add .x11 .x0 .x2, 2)]
private noncomputable def ladC2Ops : List (Nat × MiniOp × Nat) :=
  [(0x073c, .imm .addi .x10 .x2 64, 2), (0x073e, .bin .add .x11 .x0 .x10, 2)]
private noncomputable def ladC3Ops : List (Nat × MiniOp × Nat) :=
  [(0x0742, .imm .addi .x10 .x2 64, 2), (0x0744, .bin .add .x11 .x0 .x10, 2),
   (0x0746, .imm .addi .x12 .x2 160, 2)]
private noncomputable def ladC4Ops : List (Nat × MiniOp × Nat) :=
  [(0x074a, .imm .addi .x10 .x2 96, 2), (0x074c, .imm .addi .x11 .x2 128, 2),
   (0x074e, .bin .add .x12 .x0 .x10, 2)]
private noncomputable def ladC5Ops : List (Nat × MiniOp × Nat) :=
  [(0x0752, .bin .add .x10 .x0 .x2, 2), (0x0754, .imm .addi .x11 .x2 128, 2)]
private noncomputable def ladC6Ops : List (Nat × MiniOp × Nat) :=
  [(0x0758, .imm .addi .x10 .x2 32, 2), (0x075a, .imm .addi .x11 .x2 160, 2)]
private noncomputable def ladC7Ops : List (Nat × MiniOp × Nat) :=
  [(0x075e, .imm .addi .x10 .x2 128, 2), (0x0760, .imm .addi .x11 .x2 64, 2)]
private noncomputable def ladC8Ops : List (Nat × MiniOp × Nat) :=
  [(0x0764, .imm .addi .x10 .x2 64, 2), (0x0766, .imm .addi .x11 .x2 128, 2)]
private noncomputable def ladC9Ops : List (Nat × MiniOp × Nat) :=
  [(0x076a, .imm .addi .x10 .x2 160, 2), (0x076c, .bin .add .x11 .x0 .x10, 2)]
private noncomputable def ladRotInitOps : List (Nat × MiniOp × Nat) :=
  [(0x0770, .imm .addi .x11 .x2 128, 2), (0x0772, .imm .addi .x12 .x0 4, 2)]
private noncomputable def ladRotOps : List (Nat × MiniOp × Nat) :=
  [(0x0774, .fifoPop .x13 3, 2), (0x0776, .sw .x13 .x11 0, 2), (0x0778, .fifoPush 3 .x13, 2),
   (0x077a, .fifoPop .x13 3, 2), (0x077c, .sw .x13 .x11 4, 2), (0x077e, .fifoPush 3 .x13, 2),
   (0x0780, .imm .addi .x11 .x11 8, 2), (0x0782, .imm .addi .x12 .x12 (-1), 2)]
private noncomputable def ladC10Ops : List (Nat × MiniOp × Nat) :=
  [(0x0786, .imm .addi .x10 .x2 96, 2), (0x0788, .imm .addi .x11 .x2 128, 2),
   (0x078a, .imm .addi .x12 .x2 160, 2)]
private noncomputable def ladC11Ops : List (Nat × MiniOp × Nat) :=
  [(0x078e, .imm .addi .x10 .x2 128, 2), (0x0790, .bin .add .x11 .x0 .x2, 2)]
private noncomputable def ladC12Ops : List (Nat × MiniOp × Nat) :=
  [(0x0794, .bin .add .x10 .x0 .x2, 2), (0x0796, .imm .addi .x11 .x2 32, 2),
   (0x0798, .bin .add .x12 .x0 .x10, 2)]
private noncomputable def ladC13Ops : List (Nat × MiniOp × Nat) :=
  [(0x079c, .imm .addi .x10 .x2 32, 2), (0x079e, .imm .addi .x11 .x2 160, 2),
   (0x07a0, .imm .addi .x12 .x2 128, 2)]
private noncomputable def ladEndOps : List (Nat × MiniOp × Nat) := [(0x07a4, .fifoPop .x15 0, 2)]
private noncomputable def ladFin0Ops : List (Nat × MiniOp × Nat) :=
  [(0x07a8, .fifoPop .x13 0, 2), (0x07aa, .fifoPop .x12 0, 2), (0x07ac, .fifoPop .x10 1, 2),
   (0x07ae, .fifoPush 0 .x10, 2), (0x07b0, .bin .add .x10 .x0 .x2, 2),
   (0x07b2, .imm .addi .x11 .x2 64, 2)]
private noncomputable def ladFin1Ops : List (Nat × MiniOp × Nat) :=
  [(0x07b6, .imm .addi .x10 .x2 32, 2)]
private noncomputable def ladFin2Ops : List (Nat × MiniOp × Nat) :=
  [(0x07ba, .bin .add .x10 .x0 .x2, 2), (0x07bc, .imm .addi .x12 .x0 8, 2)]
private noncomputable def ladStashOps : List (Nat × MiniOp × Nat) :=
  [(0x07be, .lw .x13 .x10 0, 2), (0x07c0, .fifoPush 1 .x13, 2), (0x07c2, .fifoPop .x13 3, 2),
   (0x07c4, .imm .addi .x10 .x10 4, 2), (0x07c6, .imm .addi .x12 .x12 (-1), 2)]

private theorem ladInit2_dec : decodeSLBlock 0x0704 5 = some ladInit2Ops := by decide
private theorem ladHead_dec : decodeSLBlock 0x0710 7 = some ladHeadOps := by decide
private theorem ladPopK_dec : decodeSLBlock 0x0728 1 = some ladPopKOps := by decide
private theorem ladC0_dec : decodeSLBlock 0x072a 5 = some ladC0Ops := by decide
private theorem ladC1_dec : decodeSLBlock 0x0736 2 = some ladC1Ops := by decide
private theorem ladC2_dec : decodeSLBlock 0x073c 2 = some ladC2Ops := by decide
private theorem ladC3_dec : decodeSLBlock 0x0742 3 = some ladC3Ops := by decide
private theorem ladC4_dec : decodeSLBlock 0x074a 3 = some ladC4Ops := by decide
private theorem ladC5_dec : decodeSLBlock 0x0752 2 = some ladC5Ops := by decide
private theorem ladC6_dec : decodeSLBlock 0x0758 2 = some ladC6Ops := by decide
private theorem ladC7_dec : decodeSLBlock 0x075e 2 = some ladC7Ops := by decide
private theorem ladC8_dec : decodeSLBlock 0x0764 2 = some ladC8Ops := by decide
private theorem ladC9_dec : decodeSLBlock 0x076a 2 = some ladC9Ops := by decide
private theorem ladRotInit_dec : decodeSLBlock 0x0770 2 = some ladRotInitOps := by decide
private theorem ladRot_dec : decodeSLBlock 0x0774 8 = some ladRotOps := by decide
private theorem ladC10_dec : decodeSLBlock 0x0786 3 = some ladC10Ops := by decide
private theorem ladC11_dec : decodeSLBlock 0x078e 2 = some ladC11Ops := by decide
private theorem ladC12_dec : decodeSLBlock 0x0794 3 = some ladC12Ops := by decide
private theorem ladC13_dec : decodeSLBlock 0x079c 3 = some ladC13Ops := by decide
private theorem ladEnd_dec : decodeSLBlock 0x07a4 1 = some ladEndOps := by decide
private theorem ladFin0_dec : decodeSLBlock 0x07a8 6 = some ladFin0Ops := by decide
private theorem ladFin1_dec : decodeSLBlock 0x07b6 1 = some ladFin1Ops := by decide
private theorem ladFin2_dec : decodeSLBlock 0x07ba 2 = some ladFin2Ops := by decide
private theorem ladStash_dec : decodeSLBlock 0x07be 5 = some ladStashOps := by decide

/-! ## 3. Rotation & Stash Loops (`.Lrot_x1` and `.Lstash_x2`) -/

private theorem rot_x1_loop_spec :
    ∀ (k : Nat) (dst : BitVec 32) (ws tail : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      0 < k → ws.length = 2 * k → tail.length + 2 * k ≤ bioFifoDepth →
      x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x0774#32 → c.regs.X11 = dst → c.regs.X12 = BitVec.ofNat 32 k →
      0x0F10 ≤ dst.toNat → dst.toNat + 8 * k ≤ 0x1000 → dst.toNat % 4 = 0 →
      (sh.fifos.get 3).entries = ws ++ tail →
      ∃ c' sh',
        BioExecPCs (rotX1LoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
        (sh'.fifos.get 3).entries = tail ++ ws ∧
        (∀ fid : FifoId, fid ≠ 3 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0786#32 ∧ c'.regs.X2 = c.regs.X2 ∧
        imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + 2 *
          k) ∧
        readWords (sh'.imems.get 0) dst (2 * k) = ws := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hk
    omega
  | succ m ih =>
    intro dst ws tail c sh _ hlen hcap hld hnt hnp hpc ha1 ha2 hlo hhi hal hf3
    rcases ws with _ | ⟨w0, _ | ⟨w1, wt⟩⟩
    · cases hlen
    · cases hlen
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha1 ha2
    subst tr pw pc0 x11 x12
    have hf3' : (sh.fifos.get 3).entries = w0 :: w1 :: (wt ++ tail) := by simpa using hf3
    have hwtLen : wt.length = 2 * m := by
      simp at hlen
      omega
    have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
      rw [BitVec.toNat_add]
      simp
      omega
    have hd8 : (dst + 8#32).toNat = dst.toNat + 8 := by
      rw [BitVec.toNat_add]
      simp
      omega
    have hcap' : wt.length + tail.length + 2 ≤ 9 := by
      rw [hwtLen]
      unfold bioFifoDepth at hcap
      omega
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 8 0x0774 ladRotOps
      ⟨0x0774#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, dst, BitVec.ofNat 32 (m + 1),
        x13, x14, x15⟩, gm, em, false, none⟩ sh ladRot_dec hld rfl rfl rfl (by
        sl_dsimp [ladRotOps]
        rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl]
        exact ⟨by simp [BioFifo.readable, hf3'], ⟨hlo, by omega, hal⟩,
          by simp [BioFifo.pop, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf3']
             omega,
          by simp [BioFifo.pop, BioFifo.push, BioFifo.writable, BioFifo.readable, bioFifoDepth,
            Vec4.get_set_same, hf3', show wt.length + tail.length + 1 < 9 by omega,
              List.cons_append],
          ⟨by omega, by omega, by omega⟩,
          by simp [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same,
            hf3', show wt.length + tail.length + 1 < 9 by omega, List.cons_append]; omega,
          trivial, trivial, trivial⟩)
    sl_dsimp [ladRotOps] at hex1 hld1 hfr1
    simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf3',
      show (w1 :: (wt ++ tail)).length < 9 by
        simp
        omega,
      show (wt ++ tail ++ [w0]).length < 9 by
        simp
        omega,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl,
      show (Int64.toBitVec 8).setWidth 32 = 8#32 from rfl,
      BitVec.add_zero, decide_true, ↓reduceIte, List.cons_append, bv32_dec] at hex1 hld1 hfr1
    rw [show ((0x0774#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
      0x0784#32 from rfl] at hex1
    let im1 := ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w0).writeWord
      ((dst + 4#32).extractLsb' 2 10) w1
    let sh1 : BioSharedState :=
      { sh with
        imems := sh.imems.set 0 im1,
        fifos := sh.fifos.set 3 ⟨wt ++ tail ++ [w0, w1], w1⟩ }
    have hsh1Eq : ({ sh with
        imems := (sh.imems.set 0 ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w0)).set 0 im1,
        fifos := (((sh.fifos.set 3 ⟨w1 :: (wt ++ tail), w0⟩).set 3
          ⟨w1 :: (wt ++ tail ++ [w0]), w0⟩).set 3 ⟨wt ++ tail ++ [w0], w1⟩).set 3
          ⟨wt ++ tail ++ [w0] ++ [w1], w1⟩ } : BioSharedState) = sh1 := by
      dsimp only [sh1]
      cases sh with
      | mk fs gp ev fe ims emem flt irq =>
        cases fs
        cases ims
        simp [Vec4.set, List.append_assoc]
    rw [hsh1Eq] at hex1 hld1 hfr1
    have hbr := bioExecPCs_br
      (c := ⟨0x0784#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, dst + 8#32,
        BitVec.ofNat 32 m, w1, x14, x15⟩, gm, em, false, none⟩)
      (sh := sh1) 0x0784 1 .x12 .x0 (-16) 2 0x0774#32 0x0786#32 hld1 rfl rfl rfl
    dsimp only [getSReg, BioRegs.get] at hbr
    have hexStep := hex1.trans hbr
    have hidx0 : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hidx1 : ((dst + 4#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 1 := by
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4]
      omega
    have hne01 : dst.extractLsb' 2 10 ≠ (dst + 4#32).extractLsb' 2 10 := by
      intro h
      have := congrArg BitVec.toNat h
      omega
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (dst.toNat / 4) (dst.toNat / 4 + 2 * (m + 1)) := by
      dsimp only [sh1, im1]
      rw [Vec4.get_set_same]
      exact (imemAgree_wr w0).trans
        (imemAgree_wr w1)
    cases m with
    | zero =>
      cases wt with
      | cons _ _ => cases hwtLen
      | nil =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld1, hfr1, by dsimp only [sh1]; rw [Vec4.get_set_same]; simp,
        fun fid hne => by
          dsimp only [sh1]
          rw [Vec4.get_set_of_ne _ (Ne.symm hne)],
        rfl, rfl, rfl, rfl, hag1,
        by dsimp only [sh1, im1, readWords]
           simp [Vec4.get_set_same,
          WordMem.readWord_writeWord_same, WordMem.readWord_writeWord_ne _ hne01.symm]⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true, ↓reduceIte] at hexStep
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hf32, hfo2, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 8#32) wt (tail ++ [w0, w1])
          ⟨0x0774#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, dst + 8#32,
            BitVec.ofNat 32 (m' + 1), w1, x14, x15⟩, gm, em, false, none⟩
          sh1 (by omega) hwtLen (by simp; omega)
          hld1 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
          (by dsimp only [sh1]; rw [Vec4.get_set_same]; simp [List.append_assoc])
      have hw0' : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w0 := by
        rw [hag2 _ (Or.inl (by omega))]
        dsimp only [sh1, im1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_ne _ hne01.symm,
          WordMem.readWord_writeWord_same]
      have hw1' : (sh2.imems.get 0).readWord ((dst + 4#32).extractLsb' 2 10) = w1 := by
        rw [hag2 _ (Or.inl (by omega))]
        dsimp only [sh1, im1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
      exact ⟨c2, sh2, hexStep.trans hex2, hld2, hfr1.trans hfr2,
        by rw [hf32]
           simp [List.append_assoc],
        fun fid hne =>
          (hfo2 fid hne).trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (Ne.symm hne)]),
        hnt2, hnp2, hpc2, hsp2, hag1.trans hag2.widen,
        by rw [show 2 * (m' + 1 + 1) = 2 * (m' + 1) + 2 by omega]
           simp only [readWords, hw0', hw1', show dst + 4#32 + 4#32 = dst + 8#32 by grind, hrw2]⟩

private theorem stash_x2_loop_spec :
    ∀ (k : Nat) (src : BitVec 32) (f1pre f3ws : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      0 < k → f1pre.length + k ≤ bioFifoDepth → f3ws.length = k →
      x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x07be#32 → c.regs.X10 = src → c.regs.X12 = BitVec.ofNat 32 k →
      src.toNat + 4 * k ≤ 0x1000 → src.toNat % 4 = 0 →
      (sh.fifos.get 1).entries = f1pre → (sh.fifos.get 3).entries = f3ws →
      ∃ c' sh',
        BioExecPCs (stashX2LoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧ sh'.imems = sh.imems ∧
        sh'.fifos.get 0 = sh.fifos.get 0 ∧
        (sh'.fifos.get 1).entries = f1pre ++ readWords (sh.imems.get 0) src k ∧
        sh'.fifos.get 2 = sh.fifos.get 2 ∧ (sh'.fifos.get 3).entries = [] ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x07ca#32 ∧ c'.regs.X2 = c.regs.X2 := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hk
    omega
  | succ m ih =>
    intro src f1pre f3ws c sh _ hf1Cap hf3Len hld hnt hnp hpc ha0 ha2 hhi hal hf1 hf3
    rcases f3ws with _ | ⟨w3, r3⟩
    · cases hf3Len
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha0 ha2
    subst tr pw pc0 x10 x12
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 5 0x07be ladStashOps
      ⟨0x07be#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, src, x11, BitVec.ofNat 32 (m + 1),
        x13, x14, x15⟩, gm, em, false, none⟩ sh ladStash_dec hld rfl rfl rfl (by
        sl_dsimp [ladStashOps]
        rw [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨⟨by omega, hal⟩, by simp [BioFifo.writable, hf1]; omega,
          by rw [Vec4.get_set_of_ne _ (by decide)]
             simp [BioFifo.readable, hf3],
          trivial, trivial, trivial⟩)
    sl_dsimp [ladStashOps] at hex1 hld1 hfr1
    simp only [show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl, BitVec.add_zero,
      BioFifo.push, BioFifo.writable, hf1, show f1pre.length < bioFifoDepth by omega,
      decide_true, ↓reduceIte, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 3),
      hf3, bv32_dec] at hex1 hld1 hfr1
    rw [show ((0x07be#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
      0x07c8#32 from rfl] at hex1
    let w := (sh.imems.get 0).readWord (src.extractLsb' 2 10)
    let sh1 : BioSharedState :=
      { sh with fifos := (sh.fifos.set 1 ⟨f1pre ++ [w], (sh.fifos.get 1).lastRead⟩).set 3 ⟨r3, w3⟩ }
    have hbr := bioExecPCs_br
      (c := ⟨0x07c8#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, src + 4#32, x11,
        BitVec.ofNat 32 m, w3, x14, x15⟩, gm, em, false, none⟩)
      (sh := sh1) 0x07c8 1 .x12 .x0 (-10) 2 0x07be#32 0x07ca#32 hld1 rfl rfl rfl
    dsimp only [getSReg, BioRegs.get] at hbr
    have hexStep := hex1.trans hbr
    cases m with
    | zero =>
      cases r3 with
      | cons _ _ => cases hf3Len
      | nil =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld1, hfr1, rfl,
        by dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        by dsimp only [sh1, w]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
           rfl,
        by dsimp only [sh1]
           rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)],
        by dsimp only [sh1]
           rw [Vec4.get_set_same], rfl, rfl, rfl, rfl⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true, ↓reduceIte] at hexStep
      have hs4 : (src + 4#32).toNat = src.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      obtain ⟨c2, sh2, hex2, hld2, hfr2, him2, hf02, hf12, hf22, hf32, hnt2, hnp2, hpc2, hsp2⟩ :=
        ih (src + 4#32) (f1pre ++ [w]) r3
          ⟨0x07be#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, src + 4#32, x11,
            BitVec.ofNat 32 (m' + 1), w3, x14, x15⟩, gm, em, false, none⟩
          sh1 (by omega) (by simp; omega)
          (by simp at hf3Len; omega) hld1 rfl rfl rfl rfl rfl (by omega) (by omega)
          (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same])
          (by dsimp only [sh1]; rw [Vec4.get_set_same])
      exact ⟨c2, sh2, hexStep.trans hex2, hld2, hfr1.trans hfr2, him2,
        hf02.trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide),
          Vec4.get_set_of_ne _ (by decide)]),
        by rw [hf12]
           simp [sh1, readWords, w, List.append_assoc],
        hf22.trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (by decide),
          Vec4.get_set_of_ne _ (by decide)]),
        hf32, hnt2, hnp2, hpc2, hsp2⟩

/-! ## 4. Compact Field-Call Wrappers & Montgomery Ladder Body (`0x0736..0x07a4`) -/

private theorem lad_call_addsub {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {link out inp : BitVec 32}
    (hdec : decodeSLBlock pc 2 = some ops)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hev : let r := evalSLBlock ops c sh
      r.1.pc = BitVec.ofNat 32 (pc + 4) ∧ r.1.regs.X2 = 0x0f40#32 ∧
      r.1.regs.X10 = out ∧ r.1.regs.X11 = inp ∧ r.2 = sh)
    (hchk : checkJalAt (pc + 4) .x1 (Int64.ofInt ((0x00e4 : Int) - ((pc + 4 : Nat) : Int))) 2 =
      true := by decide)
    (hlink : BitVec.ofNat 32 (pc + 4) + 2#32 = link := by rfl)
    (htgt : (BitVec.ofNat 32 (pc + 4) +
      (Int64.ofInt ((0x00e4 : Int) - ((pc + 4 : Nat) : Int))).toBitVec.setWidth 32) &&& ~~~1#32 =
        0x00e4#32 := by rfl)
    (hoLo : 0x0F10 ≤ out.toNat := by decide) (hoHi : out.toNat + 64 ≤ 0x1000 := by decide)
    (hoAl : out.toNat % 4 = 0 := by decide)
    (hiHi : inp.toNat + 64 ≤ 0x1000 := by decide) (hiAl : inp.toNat % 4 = 0 := by decide)
    (hrel : out = inp ∨ out.toNat + 64 ≤ inp.toNat ∨ inp.toNat + 64 ≤ out.toNat := by decide)
    (hpre : SLBlockPre ops c sh := by exact ⟨trivial, trivial, trivial⟩)
    (hend : slBlockEndPc pc ops = pc + 4 := by decide) :
    ∃ c' sh',
      BioExecPCs ((ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 (pc + 4)]) ++
        feAddsubPCs)
        c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = link &&& ~~~1#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 16) ∧
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 =
        (limbs32Val (readWords (sh.imems.get 0) inp 8) +
         limbs32Val (readWords (sh.imems.get 0) (inp + 32#32) 8)) % p25519 ∧
      ((limbs32Val (readWords (sh'.imems.get 0) (out + 32#32) 8) : Int) -
        ((limbs32Val (readWords (sh.imems.get 0) inp 8) : Int) -
         (limbs32Val (readWords (sh.imems.get 0) (inp + 32#32) 8) : Int))) % p25519 = 0 := by
  obtain ⟨ca, sha, hexj, hlda, _, hnta, hnpa, hpca, hraa, hca, hsha⟩ :=
    bioExecPCs_sl_call 2 pc (pc + 4) ops (Int64.ofInt ((0x00e4 : Int) - ((pc + 4 : Nat) : Int))) 2
      link 0x00e4#32 hdec hload hnt hnp hpc hpre hchk hlink htgt hend
  rw [hev.2.2.2.2] at hsha
  subst sha
  obtain ⟨c', sh', hex, hld', hfr', hnt', hnp', hpc', _, hsp', _, _, hag', hS, hD⟩ :=
    fe_addsub_spec (out := out) (inp := inp) hlda hnta hnpa hpca
      (by rw [hca]; exact hev.2.2.1) (by rw [hca]; exact hev.2.2.2.1) hoLo hoHi hoAl hiHi hiAl hrel
  exact ⟨c', sh', hexj.trans hex, hld', hfr', hnt', hnp', by rw [hpc', hraa],
    by rw [hsp', hca]
       exact hev.2.1, hag', hS, hD⟩

private theorem lad_call_mul {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {link out pa pb : BitVec 32}
    (hdec : decodeSLBlock pc 3 = some ops)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hev : let r := evalSLBlock ops c sh
      r.1.pc = BitVec.ofNat 32 (pc + 6) ∧ r.1.regs.X2 = 0x0f40#32 ∧
      r.1.regs.X10 = out ∧ r.1.regs.X11 = pa ∧ r.1.regs.X12 = pb ∧ r.2 = sh)
    (hchk : checkJalAt (pc + 6) .x1 (Int64.ofInt ((0x0928 : Int) - ((pc + 6 : Nat) : Int))) 2 =
      true := by decide)
    (hlink : BitVec.ofNat 32 (pc + 6) + 2#32 = link := by rfl)
    (htgt : (BitVec.ofNat 32 (pc + 6) +
      (Int64.ofInt ((0x0928 : Int) - ((pc + 6 : Nat) : Int))).toBitVec.setWidth 32) &&& ~~~1#32 =
        0x0928#32 := by rfl)
    (hoLo : 0x0f40 ≤ out.toNat := by decide) (hoHi : out.toNat + 32 ≤ 0x1000 := by decide)
    (hoAl : out.toNat % 4 = 0 := by decide)
    (haLo : 0x0f40 ≤ pa.toNat := by decide) (haHi : pa.toNat + 32 ≤ 0x1000 := by decide)
    (haAl : pa.toNat % 4 = 0 := by decide)
    (hbLo : 0x0f40 ≤ pb.toNat := by decide) (hbHi : pb.toNat + 32 ≤ 0x1000 := by decide)
    (hbAl : pb.toNat % 4 = 0 := by decide)
    (hpre : SLBlockPre ops c sh := by exact ⟨trivial, trivial, trivial, trivial⟩)
    (hend : slBlockEndPc pc ops = pc + 6 := by decide) :
    ∃ c' sh',
      BioExecPCs ((ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 (pc + 6)]) ++
        feMulPCs)
        c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ sh'.fifos.get 1 = sh.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = link &&& ~~~1#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      (∀ idx : BitVec 10, (idx.toNat < (0x0f40 - 48) / 4 ∨ 0x0f40 / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        (sh'.imems.get 0).readWord idx = (sh.imems.get 0).readWord idx) ∧
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 =
        (limbs32Val (readWords (sh.imems.get 0) pa 8) *
         limbs32Val (readWords (sh.imems.get 0) pb 8)) % p25519 := by
  obtain ⟨ca, sha, hexj, hlda, _, hnta, hnpa, hpca, hraa, hca, hsha⟩ :=
    bioExecPCs_sl_call 3 pc (pc + 6) ops (Int64.ofInt ((0x0928 : Int) - ((pc + 6 : Nat) : Int))) 2
      link 0x0928#32 hdec hload hnt hnp hpc hpre hchk hlink htgt hend
  rw [hev.2.2.2.2.2] at hsha
  subst sha
  obtain ⟨c', sh', hex, hld', hfr', hf0', hf1', hf2', hf3', hnt', hnp', hpc', _, hsp', hag', hm⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := out) (pa := pa) (pb := pb) hlda hnta hnpa hpca
      (by rw [hca]; exact hev.2.1) (by rw [hca]; exact hev.2.2.1)
      (by rw [hca]; exact hev.2.2.2.1) (by rw [hca]; exact hev.2.2.2.2.1) hf2
      (by decide) (by decide) (by decide) hoLo hoHi hoAl haLo haHi haAl hbLo hbHi hbAl
  exact ⟨c', sh', hexj.trans hex, hld', hfr', hf0', hf1', hf2', hf3', hnt', hnp',
    by rw [hpc', hraa], hsp', hag', hm⟩

private theorem lad_call_sqr {c : BioCoreState} {sh : BioSharedState}
    {pc : Nat} {ops : List (Nat × MiniOp × Nat)} {link out pa : BitVec 32}
    (hdec : decodeSLBlock pc 2 = some ops)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hev : let r := evalSLBlock ops c sh
      r.1.pc = BitVec.ofNat 32 (pc + 4) ∧ r.1.regs.X2 = 0x0f40#32 ∧
      r.1.regs.X10 = out ∧ r.1.regs.X11 = pa ∧ r.2 = sh)
    (hchk : checkJalAt (pc + 4) .x1 (Int64.ofInt ((0x019c : Int) - ((pc + 4 : Nat) : Int))) 2 =
      true := by decide)
    (hlink : BitVec.ofNat 32 (pc + 4) + 2#32 = link := by rfl)
    (htgt : (BitVec.ofNat 32 (pc + 4) +
      (Int64.ofInt ((0x019c : Int) - ((pc + 4 : Nat) : Int))).toBitVec.setWidth 32) &&& ~~~1#32 =
        0x019c#32 := by rfl)
    (hoLo : 0x0f40 ≤ out.toNat := by decide) (hoHi : out.toNat + 32 ≤ 0x1000 := by decide)
    (hoAl : out.toNat % 4 = 0 := by decide)
    (haLo : 0x0f40 ≤ pa.toNat := by decide) (haHi : pa.toNat + 32 ≤ 0x1000 := by decide)
    (haAl : pa.toNat % 4 = 0 := by decide)
    (hpre : SLBlockPre ops c sh := by exact ⟨trivial, trivial, trivial⟩)
    (hend : slBlockEndPc pc ops = pc + 4 := by decide) :
    ∃ c' sh',
      BioExecPCs ((ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 (pc + 4)]) ++
        feSqrPCs)
        c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ sh'.fifos.get 1 = sh.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = link &&& ~~~1#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      (∀ idx : BitVec 10, (idx.toNat < (0x0f40 - 48) / 4 ∨ 0x0f40 / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        (sh'.imems.get 0).readWord idx = (sh.imems.get 0).readWord idx) ∧
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 =
        (limbs32Val (readWords (sh.imems.get 0) pa 8) *
         limbs32Val (readWords (sh.imems.get 0) pa 8)) % p25519 := by
  obtain ⟨ca, sha, hexj, hlda, _, hnta, hnpa, hpca, hraa, hca, hsha⟩ :=
    bioExecPCs_sl_call 2 pc (pc + 4) ops (Int64.ofInt ((0x019c : Int) - ((pc + 4 : Nat) : Int))) 2
      link 0x019c#32 hdec hload hnt hnp hpc hpre hchk hlink htgt hend
  rw [hev.2.2.2.2] at hsha
  subst sha
  obtain ⟨c', sh', hex, hld', hfr', hf0', hf1', hf2', hf3', hnt', hnp', hpc', _, hsp', hag', hs⟩ :=
    fe_sqr_spec (sp := 0x0f40#32) (out := out) (pa := pa) hlda hnta hnpa hpca
      (by rw [hca]; exact hev.2.1) (by rw [hca]; exact hev.2.2.1) (by rw [hca]; exact hev.2.2.2.1)
        hf2
      (by decide) (by decide) (by decide) hoLo hoHi hoAl haLo haHi haAl
  exact ⟨c', sh', hexj.trans hex, hld', hfr', hf0', hf1', hf2', hf3', hnt', hnp',
    by rw [hpc', hraa], hsp', hag', hs⟩

private def ladBodyPCs : List (BitVec 32) :=
  [0x0736#32, 0x0738#32, 0x073a#32] ++ feAddsubPCs ++
  [0x073c#32, 0x073e#32, 0x0740#32] ++ feAddsubPCs ++
  [0x0742#32, 0x0744#32, 0x0746#32, 0x0748#32] ++ feMulPCs ++
  [0x074a#32, 0x074c#32, 0x074e#32, 0x0750#32] ++ feMulPCs ++
  [0x0752#32, 0x0754#32, 0x0756#32] ++ feSqrPCs ++
  [0x0758#32, 0x075a#32, 0x075c#32] ++ feSqrPCs ++
  [0x075e#32, 0x0760#32, 0x0762#32] ++ feAddsubPCs ++
  [0x0764#32, 0x0766#32, 0x0768#32] ++ feSqrPCs ++
  [0x076a#32, 0x076c#32, 0x076e#32] ++ feSqrPCs ++
  [0x0770#32, 0x0772#32] ++ rotX1LoopPCs 4 ++
  [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32] ++ feMulPCs ++
  [0x078e#32, 0x0790#32, 0x0792#32] ++ feET2PCs ++
  [0x0794#32, 0x0796#32, 0x0798#32, 0x079a#32] ++ feMulPCs ++
  [0x079c#32, 0x079e#32, 0x07a0#32, 0x07a2#32] ++ feMulPCs

private theorem ladder_body_spec {x1 x2 z2 x3 z3 : Nat} {x1Words : List (BitVec 32)}
    {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0736#32) (hsp : c.regs.X2 = 0x0f40#32)
    (hf2 : (sh.fifos.get 2).entries = []) (hf3 : (sh.fifos.get 3).entries = x1Words)
    (hx1Len : x1Words.length = 8) (hx1Val : limbs32Val x1Words % p25519 = x1 % p25519)
    (hx2 : limbs32Val (readWords (sh.imems.get 0) 0x0f40#32 8) % p25519 = x2 % p25519)
    (hz2 : limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8) % p25519 = z2 % p25519)
    (hx3 : limbs32Val (readWords (sh.imems.get 0) 0x0f80#32 8) % p25519 = x3 % p25519)
    (hz3 : limbs32Val (readWords (sh.imems.get 0) 0x0fa0#32 8) % p25519 = z3 % p25519) :
    let (x2', z2', x3', z3') := ladderArith (x1 % p25519) (x2 % p25519) (z2 % p25519)
      (x3 % p25519) (z3 % p25519)
    ∃ c' sh',
      BioExecPCs ladBodyPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ sh'.fifos.get 1 = sh.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = x1Words ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x07a4#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f40#32 8) % p25519 = x2' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) % p25519 = z2' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f80#32 8) % p25519 = x3' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fa0#32 8) % p25519 = z3' % p25519 := by
  dsimp only [ladderArith]
  let rw0 (s : BioSharedState) (a : BitVec 32) := readWords (s.imems.get 0) a 8
  let lv (s : BioSharedState) (a : BitVec 32) := limbs32Val (rw0 s a) % p25519
  have presA {sa sb : BioSharedState} {lo hi : Nat} {a : BitVec 32} {v : Nat}
      (hag : imemAgreeOutside (sa.imems.get 0) (sb.imems.get 0) lo hi) (h : lv sa a = v)
      (h1 : a.toNat + 32 ≤ 0x1000 := by decide) (h2 : a.toNat % 4 = 0 := by decide)
      (h3 : a.toNat / 4 + 8 ≤ lo ∨ hi ≤ a.toNat / 4 := by decide) : lv sb a = v := by
    dsimp only [lv, rw0]
    rw [readWords_agree hag h1 h2 h3]
    exact h
  have presM {sa sb : BioSharedState} {out a : BitVec 32} {v : Nat}
      (hag : ∀ idx : BitVec 10, (idx.toNat < (0x0f40 - 48) / 4 ∨ 0x0f40 / 4 ≤ idx.toNat) →
        (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
        (sb.imems.get 0).readWord idx = (sa.imems.get 0).readWord idx) (h : lv sa a = v)
      (h1 : 0x0f40 ≤ a.toNat := by decide) (h2 : a.toNat + 32 ≤ 0x1000 := by decide)
      (h3 : a.toNat % 4 = 0 := by decide)
      (h4 : a.toNat + 32 ≤ out.toNat ∨ out.toNat + 32 ≤ a.toNat := by decide) : lv sb a = v := by
    dsimp only [lv, rw0]
    rw [lad_rwPresMul hag h1 h2 h3 h4]
    exact h
  let A := feAdd (x2 % p25519) (z2 % p25519)
  let B := feSub (x2 % p25519) (z2 % p25519)
  let C := feAdd (x3 % p25519) (z3 % p25519)
  let D := feSub (x3 % p25519) (z3 % p25519)
  let CB := feMul C B
  let DA := feMul D A
  let AA := feSqr A
  let BB := feSqr B
  let E := feSub AA BB
  let T2 := feAdd AA (feMulA24 E)
  -- 1. A = x2+z2 (0x0fc0), B = x2-z2 (0x0fe0)
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hsp1, hag1, hA1, hB1⟩ :=
    lad_call_addsub (out := 0x0fc0#32) (inp := 0x0f40#32) (link := 0x073c#32)
      ladC1_dec hload hnt hnp hpc (by lad_ev ladC1Ops, hpc, hsp)
  have hA1' : lv sh1 0x0fc0#32 = A := hA1.trans (mod_add_fe hx2 hz2)
  have hB1' : lv sh1 0x0fe0#32 = B := mod_sub_fe hB1 hx2 hz2
  -- 2. C = x3+z3 (0x0f80), D = x3-z3 (0x0fa0)
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, hsp2, hag2, hC2, hD2⟩ :=
    lad_call_addsub (out := 0x0f80#32) (inp := 0x0f80#32) (link := 0x0742#32)
      ladC2_dec hld1 hnt1 hnp1 hpc1 (by lad_ev ladC2Ops, hpc1, hsp1)
  have hx3_1 := presA hag1 hx3
  have hz3_1 := presA hag1 hz3
  have hC2' : lv sh2 0x0f80#32 = C := hC2.trans (mod_add_fe hx3_1 hz3_1)
  have hD2' : lv sh2 0x0fa0#32 = D := mod_sub_fe hD2 hx3_1 hz3_1
  have hA2 := presA hag2 hA1'
  have hB2 := presA hag2 hB1'
  -- 3. CB = C * B -> 0x0f80
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3f1, h3f2, h3f3, hnt3, hnp3, hpc3, hsp3, hag3, hCB3⟩ :=
    lad_call_mul (out := 0x0f80#32) (pa := 0x0f80#32) (pb := 0x0fe0#32) (link := 0x074a#32)
      ladC3_dec hld2 hnt2 hnp2 hpc2 (by rw [hfr2.1, hfr1.1, hf2]) (by lad_ev ladC3Ops, hpc2, hsp2)
  have hCB3' : lv sh3 0x0f80#32 = CB := hCB3.trans (mod_mul_fe hC2' hB2)
  have hD3 := presM hag3 hD2'
  have hA3 := presM hag3 hA2
  have hB3 := presM hag3 hB2
  -- 4. DA = A * D -> 0x0fa0
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, hsp4, hag4, hDA4⟩ :=
    lad_call_mul (out := 0x0fa0#32) (pa := 0x0fc0#32) (pb := 0x0fa0#32) (link := 0x0752#32)
      ladC4_dec hld3 hnt3 hnp3 hpc3 h3f2 (by lad_ev ladC4Ops, hpc3, hsp3)
  have hDA4' : lv sh4 0x0fa0#32 = DA := by
    dsimp only [lv, rw0]
    rw [hDA4, Nat.mul_comm]
    exact mod_mul_fe hD3 hA3
  have hCB4 := presM hag4 hCB3'
  have hA4 := presM hag4 hA3
  have hB4 := presM hag4 hB3
  -- 5. AA = A^2 -> 0x0f40
  obtain ⟨c5, sh5, hex5, hld5, hfr5, h5f0, h5f1, h5f2, h5f3, hnt5, hnp5, hpc5, hsp5, hag5, hAA5⟩ :=
    lad_call_sqr (out := 0x0f40#32) (pa := 0x0fc0#32) (link := 0x0758#32)
      ladC5_dec hld4 hnt4 hnp4 hpc4 h4f2 (by lad_ev ladC5Ops, hpc4, hsp4)
  have hAA5' : lv sh5 0x0f40#32 = AA := hAA5.trans (mod_mul_fe hA4 hA4)
  have hCB5 := presM hag5 hCB4
  have hDA5 := presM hag5 hDA4'
  have hB5 := presM hag5 hB4
  -- 6. BB = B^2 -> 0x0f60
  obtain ⟨c6, sh6, hex6, hld6, hfr6, h6f0, h6f1, h6f2, h6f3, hnt6, hnp6, hpc6, hsp6, hag6, hBB6⟩ :=
    lad_call_sqr (out := 0x0f60#32) (pa := 0x0fe0#32) (link := 0x075e#32)
      ladC6_dec hld5 hnt5 hnp5 hpc5 h5f2 (by lad_ev ladC6Ops, hpc5, hsp5)
  have hBB6' : lv sh6 0x0f60#32 = BB := hBB6.trans (mod_mul_fe hB5 hB5)
  have hAA6 := presM hag6 hAA5'
  have hCB6 := presM hag6 hCB5
  have hDA6 := presM hag6 hDA5
  -- 7. S1 = CB+DA -> 0x0fc0, S2 = CB-DA -> 0x0fe0
  obtain ⟨c7, sh7, hex7, hld7, hfr7, hnt7, hnp7, hpc7, hsp7, hag7, hS1_7, hS2_7⟩ :=
    lad_call_addsub (out := 0x0fc0#32) (inp := 0x0f80#32) (link := 0x0764#32)
      ladC7_dec hld6 hnt6 hnp6 hpc6 (by lad_ev ladC7Ops, hpc6, hsp6)
  have hS1_7' : lv sh7 0x0fc0#32 = feAdd DA CB := by
    dsimp only [lv, rw0]
    rw [hS1_7, Nat.add_comm]
    exact mod_add_fe hDA6 hCB6
  have hAA7 := presA hag7 hAA6
  have hBB7 := presA hag7 hBB6'
  -- 8. x3' = S1^2 -> 0x0f80
  obtain ⟨c8, sh8, hex8, hld8, hfr8, h8f0, h8f1, h8f2, h8f3, hnt8, hnp8, hpc8, hsp8, hag8, hx3_8⟩ :=
    lad_call_sqr (out := 0x0f80#32) (pa := 0x0fc0#32) (link := 0x076a#32)
      ladC8_dec hld7 hnt7 hnp7 hpc7 (by rw [hfr7.1, h6f2]) (by lad_ev ladC8Ops, hpc7, hsp7)
  have hx3_8' : lv sh8 0x0f80#32 = feSqr (feAdd DA CB) := hx3_8.trans (mod_mul_fe hS1_7' hS1_7')
  have hAA8 := presM hag8 hAA7
  have hBB8 := presM hag8 hBB7
  have hS2_8 : rw0 sh8 0x0fe0#32 = rw0 sh7 0x0fe0#32 := lad_rwPresMul hag8
  -- 9. S2^2 -> 0x0fe0
  obtain ⟨c9, sh9, hex9, hld9, hfr9, h9f0, h9f1, h9f2, h9f3, hnt9, hnp9, hpc9, hsp9, hag9,
    hS2sq9⟩ :=
    lad_call_sqr (out := 0x0fe0#32) (pa := 0x0fe0#32) (link := 0x0770#32)
      ladC9_dec hld8 hnt8 hnp8 hpc8 h8f2 (by lad_ev ladC9Ops, hpc8, hsp8)
  have hS2sq9' : lv sh9 0x0fe0#32 = feSqr (feSub DA CB) := by
    dsimp only [lv, rw0] at hS2_8 ⊢
    rw [hS2sq9, hS2_8]
    exact mod_sub_sq_fe hS2_7 hCB6 hDA6
  have hAA9 := presM hag9 hAA8
  have hBB9 := presM hag9 hBB8
  have hx3_9 := presM hag9 hx3_8'
  -- 10. Rotate x1 from FIFO3 into 0x0fc0 and back into FIFO3
  obtain ⟨hexRI, hld9b, _, hnt9b, hnp9b⟩ := bioExecPCs_of_slBlock 2 0x0770 ladRotInitOps c9 sh9
    ladRotInit_dec hld9 hnt9 hnp9 hpc9 ⟨trivial, trivial, trivial⟩
  obtain ⟨cR, shR, hexR, hldR, hfrR, hf3R, hfoR, hntR, hnpR, hpcR, hspR, hagR, hx1R⟩ :=
    rot_x1_loop_spec 4 0x0fc0#32 x1Words [] (evalSLBlock ladRotInitOps c9 sh9).1 sh9
      (by decide) (by omega) (by decide) hld9b hnt9b hnp9b
      (by sl_dsimp [ladRotInitOps]; rw [hpc9]; decide)
      (by sl_dsimp [ladRotInitOps]; rw [hsp9]; decide)
      (by sl_dsimp [ladRotInitOps]; decide)
      (by decide) (by decide) (by decide)
      (by rw [h9f3, h8f3, hfr7.1, h6f3, h5f3, h4f3, h3f3, hfr2.1, hfr1.1, hf3]; simp)
  have hspR' : cR.regs.X2 = 0x0f40#32 := by
    rw [hspR]
    simpa [ladRotInitOps, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp9
  have hAA_R := presA hagR hAA9
  have hBB_R := presA hagR hBB9
  have hx3_R := presA hagR hx3_9
  have hS2sq_R := presA hagR hS2sq9'
  -- 11. z3' = x1 * S2^2 -> 0x0fa0
  obtain ⟨c10, sh10, hex10, hld10, hfr10, h10f0, h10f1, h10f2, h10f3, hnt10, hnp10, hpc10, hsp10,
    hag10, hz3_10⟩ :=
    lad_call_mul (out := 0x0fa0#32) (pa := 0x0fc0#32) (pb := 0x0fe0#32) (link := 0x078e#32)
      ladC10_dec hldR hntR hnpR hpcR (by rw [hfoR 2 (by decide), h9f2])
      (by lad_ev ladC10Ops, hpcR, hspR')
  have hz3_10' : lv sh10 0x0fa0#32 = feMul (x1 % p25519) (feSqr (feSub DA CB)) := by
    dsimp only [lv, rw0]
    rw [hz3_10, hx1R]
    exact mod_mul_fe hx1Val hS2sq_R
  have hAA_10 := presM hag10 hAA_R
  have hBB_10 := presM hag10 hBB_R
  have hx3_10 := presM hag10 hx3_R
  -- 12. t2 = AA + 121665*E -> 0x0fc0, E = AA - BB -> 0x0fe0
  obtain ⟨c11a, sh11a, hex11j, hld11a, _, hnt11a, hnp11a, hpc11a, hra11a, hc11a, hsh11a⟩ :=
    bioExecPCs_sl_call 2 0x078e 0x0792 ladC11Ops (-1878) 2 0x0794#32 0x003c#32 ladC11_dec
      hld10 hnt10 hnp10 hpc10 ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock ladC11Ops c10 sh10).2 = sh10 from rfl] at hsh11a
  subst sh11a
  obtain ⟨c11, sh11, hex11, hld11, hfr11, hnt11, hnp11, hpc11, _, hsp11, _, _, hag11, hE11,
    hT2_11⟩ :=
    fe_e_t2_spec (out := 0x0fc0#32) (inp := 0x0f40#32) hld11a hnt11a hnp11a hpc11a
      (by rw [hc11a]; sl_dsimp [ladC11Ops]; rw [hsp10]; decide)
      (by rw [hc11a]; sl_dsimp [ladC11Ops]; rw [hsp10]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  have hpc11' : c11.pc = 0x0794#32 := by
    rw [hpc11, hra11a]
    decide
  have hsp11' : c11.regs.X2 = 0x0f40#32 := by
    rw [hsp11, hc11a]
    simpa [ladC11Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp10
  have hE11' : lv sh11 0x0fe0#32 = E := mod_sub_fe hE11 hAA_10 hBB_10
  have hT2_11' : lv sh11 0x0fc0#32 = T2 := by
    dsimp only [lv, rw0]
    rw [hT2_11]
    refine mod_add_fe hAA_10 ?_
    rw [Nat.mul_comm]
    exact mod_mul_fe hE11' (Nat.mod_eq_of_lt (by unfold p25519; omega))
  have hAA_11 := presA hag11 hAA_10
  have hBB_11 := presA hag11 hBB_10
  have hx3_11 := presA hag11 hx3_10
  have hz3_11 := presA hag11 hz3_10'
  -- 13. x2' = BB * AA -> 0x0f40
  obtain ⟨c12, sh12, hex12, hld12, hfr12, h12f0, h12f1, h12f2, h12f3, hnt12, hnp12, hpc12, hsp12,
    hag12, hx2_12⟩ :=
    lad_call_mul (out := 0x0f40#32) (pa := 0x0f60#32) (pb := 0x0f40#32) (link := 0x079c#32)
      ladC12_dec hld11 hnt11 hnp11 hpc11' (by rw [hfr11.1, h10f2])
      (by lad_ev ladC12Ops, hpc11', hsp11')
  have hx2_12' : lv sh12 0x0f40#32 = feMul AA BB := by
    dsimp only [lv, rw0]
    rw [hx2_12, Nat.mul_comm]
    exact mod_mul_fe hAA_11 hBB_11
  have hx3_12 := presM hag12 hx3_11
  have hz3_12 := presM hag12 hz3_11
  have hT2_12 := presM hag12 hT2_11'
  have hE12 := presM hag12 hE11'
  -- 14. z2' = E * t2 -> 0x0f60
  obtain ⟨c13, sh13, hex13, hld13, hfr13, h13f0, h13f1, h13f2, h13f3, hnt13, hnp13, hpc13, hsp13,
    hag13, hz2_13⟩ :=
    lad_call_mul (out := 0x0f60#32) (pa := 0x0fe0#32) (pb := 0x0fc0#32) (link := 0x07a4#32)
      ladC13_dec hld12 hnt12 hnp12 hpc12 h12f2 (by lad_ev ladC13Ops, hpc12, hsp12)
  have hexAll : BioExecPCs ladBodyPCs c sh c13 sh13 := by
    simpa only [ladBodyPCs, ladC1Ops, ladC2Ops, ladC3Ops, ladC4Ops, ladC5Ops, ladC6Ops, ladC7Ops,
      ladC8Ops, ladC9Ops, ladRotInitOps, ladC10Ops, ladC11Ops, ladC12Ops, ladC13Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc] using
      hex1.trans hex2 |>.trans hex3 |>.trans hex4 |>.trans hex5 |>.trans hex6
        |>.trans hex7 |>.trans hex8 |>.trans hex9 |>.trans hexRI |>.trans hexR |>.trans hex10
        |>.trans hex11j |>.trans hex11 |>.trans hex12 |>.trans hex13
  refine ⟨c13, sh13, hexAll, hld13,
    hfr1.2.trans (hfr2.2.trans (hfr3.trans (hfr4.trans (hfr5.trans (hfr6.trans (hfr7.2.trans
      (hfr8.trans
        (hfr9.trans (hfrR.trans (hfr10.trans (hfr11.2.trans (hfr12.trans hfr13)))))))))))),
    by rw [h13f0, h12f0, hfr11.1, h10f0, hfoR 0 (by decide), h9f0, h8f0, hfr7.1, h6f0, h5f0, h4f0,
      h3f0, hfr2.1, hfr1.1],
    by rw [h13f1, h12f1, hfr11.1, h10f1, hfoR 1 (by decide), h9f1, h8f1, hfr7.1, h6f1, h5f1, h4f1,
      h3f1, hfr2.1, hfr1.1],
    h13f2,
    by rw [h13f3, h12f3, hfr11.1, h10f3, hf3R]
       simp,
    hnt13, hnp13, hpc13, hsp13,
    (presM hag13 hx2_12').trans (Nat.mod_mod _ _).symm,
    (hz2_13.trans (mod_mul_fe hE12 hT2_12)).trans (Nat.mod_mod _ _).symm,
    (presM hag13 hx3_12).trans (Nat.mod_mod _ _).symm,
    (presM hag13 hz3_12).trans (Nat.mod_mod _ _).symm⟩

/-! ## 5. Ladder Invariant, Step, 255-Iteration Loop & Final Swap/Freeze/Stash -/

private def LadInv (kNat : Nat) (x1Words : List (BitVec 32)) (startCyc : BitVec 32)
    (cnt : Nat) (st : LadderState) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  x25519Loaded sh ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.regs.X2 = 0x0f40#32 ∧ c.regs.X15 = BitVec.ofNat 32 cnt ∧
  (st.swap = 0 ∨ st.swap = 1) ∧
  st.x2 < p25519 ∧ st.z2 < p25519 ∧ st.x3 < p25519 ∧ st.z3 < p25519 ∧
  (∃ kw, (sh.fifos.get 0).entries = [kw, BitVec.ofNat 32 st.swap] ∧
    (0 < cnt → kw = kWordFor kNat cnt)) ∧
  (sh.fifos.get 1).entries = kFifo1For kNat cnt startCyc ∧
  (sh.fifos.get 2).entries = [] ∧ (sh.fifos.get 3).entries = x1Words ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0f40#32 8) % p25519 = st.x2 ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8) % p25519 = st.z2 ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0f80#32 8) % p25519 = st.x3 ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0fa0#32 8) % p25519 = st.z3

private theorem cswap_mod_quad {im0 im1 : Imem} {sw x2 z2 x3 z3 : Nat}
    (hsw01 : sw = 0 ∨ sw = 1)
    (hx2Lt : x2 < p25519) (hz2Lt : z2 < p25519) (hx3Lt : x3 < p25519) (hz3Lt : z3 < p25519)
    (hx2 : limbs32Val (readWords im0 0x0f40#32 8) % p25519 = x2)
    (hz2 : limbs32Val (readWords im0 0x0f60#32 8) % p25519 = z2)
    (hx3 : limbs32Val (readWords im0 0x0f80#32 8) % p25519 = x3)
    (hz3 : limbs32Val (readWords im0 0x0fa0#32 8) % p25519 = z3)
    (hp : readWords im1 0x0f40#32 16 =
      if BitVec.ofNat 32 sw = 0#32 then readWords im0 0x0f40#32 16 else readWords im0 0x0f80#32 16)
    (hq : readWords im1 0x0f80#32 16 =
      if BitVec.ofNat 32 sw =
        0#32 then readWords im0 0x0f80#32 16 else readWords im0 0x0f40#32 16) :
    limbs32Val (readWords im1 0x0f40#32 8) % p25519 = (cswapNat sw x2 x3).1 % p25519 ∧
    limbs32Val (readWords im1 0x0f60#32 8) % p25519 = (cswapNat sw z2 z3).1 % p25519 ∧
    limbs32Val (readWords im1 0x0f80#32 8) % p25519 = (cswapNat sw x2 x3).2 % p25519 ∧
    limbs32Val (readWords im1 0x0fa0#32 8) % p25519 = (cswapNat sw z2 z3).2 % p25519 ∧
    (cswapNat sw x2 x3).1 < p25519 ∧ (cswapNat sw z2 z3).1 < p25519 ∧
    (cswapNat sw x2 x3).2 < p25519 ∧ (cswapNat sw z2 z3).2 < p25519 := by
  have hs : ∀ (im : Imem) (b b' : BitVec 32), b' = b + 32#32 → b.toNat + 64 ≤ 0x1000 →
      (readWords im b 16).take 8 = readWords im b 8 ∧
      (readWords im b 16).drop 8 = readWords im b' 8 := fun im b b' hb hhi => by
    rw [readWords_append im b 8 8 hhi, ← hb]
    exact ⟨by rw [List.take_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        List.take_of_length_le (Nat.le_of_eq (readWords_length _ _ _))],
      by rw [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq (readWords_length _ _ _)), List.nil_append]⟩
  have h1 := hs im1 0x0f40#32 0x0f60#32 rfl (by decide)
  have h2 := hs im1 0x0f80#32 0x0fa0#32 rfl (by decide)
  have h3 := hs im0 0x0f40#32 0x0f60#32 rfl (by decide)
  have h4 := hs im0 0x0f80#32 0x0fa0#32 rfl (by decide)
  rcases hsw01 with rfl | rfl
  · simp only [↓reduceIte] at hp hq
    rw [← h1.1, ← h1.2, ← h2.1, ← h2.2, hp, hq, h3.1, h3.2, h4.1, h4.2]
    simp [cswapNat, hx2, hz2, hx3, hz3, Nat.mod_eq_of_lt hx2Lt, Nat.mod_eq_of_lt hz2Lt,
      Nat.mod_eq_of_lt hx3Lt, Nat.mod_eq_of_lt hz3Lt, hx2Lt, hz2Lt, hx3Lt, hz3Lt]
  · simp only [show BitVec.ofNat 32 1 = 0#32 ↔ False by decide, ↓reduceIte] at hp hq
    rw [← h1.1, ← h1.2, ← h2.1, ← h2.2, hp, hq, h3.1, h3.2, h4.1, h4.2]
    simp [cswapNat, hx2, hz2, hx3, hz3, Nat.mod_eq_of_lt hx2Lt, Nat.mod_eq_of_lt hz2Lt,
      Nat.mod_eq_of_lt hx3Lt, Nat.mod_eq_of_lt hz3Lt, hx2Lt, hz2Lt, hx3Lt, hz3Lt]

private theorem ladder_step_spec {kNat x1 cnt : Nat} {x1Words : List (BitVec 32)}
    {startCyc : BitVec 32} {st : LadderState} {c : BioCoreState} {sh : BioSharedState}
    (hc0 : 0 < cnt) (hc255 : cnt ≤ 255) (hx1Lt : x1 < p25519) (hx1Len : x1Words.length = 8)
    (hx1Val : limbs32Val x1Words % p25519 = x1)
    (hinv : LadInv kNat x1Words startCyc cnt st c sh) (hpc : c.pc = 0x0710#32) :
    let kt := (kNat / 2 ^ (cnt - 1)) % 2
    ∃ c' sh',
      BioExecPCs (ladderIterPCs cnt) c sh c' sh' ∧
      LadInv kNat x1Words startCyc (cnt - 1) (ladderBitStep x1 kt st) c' sh' ∧
      BioNonFifoFrame sh sh' ∧ c'.pc = (if cnt = 1 then 0x07a8#32 else 0x0710#32) := by
  intro kt
  rcases hinv with ⟨hld, hnt, hnp, hsp, ha5, hswB, hx2Lt, hz2Lt, hx3Lt, hz3Lt,
    ⟨kw, hf0, hkwEq⟩, hf1, hf2, hf3, hx2, hz2, hx3, hz3⟩
  have hkw := hkwEq hc0
  subst hkw
  have hktB : kt = 0 ∨ kt = 1 := by omega
  let sw : Nat := if st.swap = kt then 0 else 1
  have hsw01 : sw = 0 ∨ sw = 1 := by
    dsimp [sw]
    split <;> simp
  have hswXor : BitVec.ofNat 32 st.swap ^^^ BitVec.ofNat 32 kt = BitVec.ofNat 32 sw := by
    dsimp only [sw]
    rcases hswB with h | h <;> rcases hktB with k | k <;> rw [h, k] <;> decide
  have hcntDec : BitVec.ofNat 32 cnt + (Int64.toBitVec (-1)).setWidth 32 =
      BitVec.ofNat 32 (cnt - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((Int64.toBitVec (-1)).setWidth 32).toNat = 2 ^ 32 - 1 from rfl]
    omega
  have hand31 : BitVec.ofNat 32 (cnt - 1) &&& (Int64.toBitVec 31).setWidth 32 =
      BitVec.ofNat 32 ((cnt - 1) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((Int64.toBitVec 31).setWidth 32).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod _ 5]
    omega
  -- 1. Execute 0x0710..0x0720 + pop branch (0x0724/0x0726/0x0728) -> 0x072a
  have hHead : let r := evalSLBlock ladHeadOps c sh
      r.1.pc = 0x0724#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧
      r.1.regs.X11 = BitVec.ofNat 32 ((cnt - 1) % 32) ∧ r.1.regs.X12 = BitVec.ofNat 32 sw ∧
      r.1.regs.X13 = BitVec.ofNat 32 kt ∧ r.1.regs.X14 = kWordFor kNat cnt <<< 1 ∧
      r.1.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧ r.2.imems = sh.imems ∧
      (r.2.fifos.get 0).entries = [] ∧ (∀ fid : FifoId,
        fid ≠ 0 → r.2.fifos.get fid = sh.fifos.get fid) := by
    rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc hsp ha5
    subst hpc hsp ha5
    sl_dsimp [ladHeadOps]
    simp only [BioFifo.pop, Vec4.get_set_same, hf0, show (Int64.toBitVec 31).toNat = 31 from rfl,
      show (Int64.toBitVec 1).toNat = 1 from rfl, kWordFor_bit, hcntDec, hand31]
    exact ⟨by decide, trivial, trivial, hswXor, rfl, trivial, trivial, trivial, trivial,
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨hHpc, hHsp, hHa1, hHa2, hHa3, hHa4, hHa5, hHim, hHf0, hHfo⟩ := hHead
  have hpreH : SLBlockPre ladHeadOps c sh := by
    sl_dsimp [ladHeadOps]
    simp only [BioFifo.readable, BioFifo.pop, Vec4.get_set_same, hf0]
    exact ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hpopStep : ∃ cP shP kwNext,
      BioExecPCs ([0x0710#32, 0x0712#32, 0x0714#32, 0x0718#32, 0x071a#32, 0x071e#32, 0x0720#32] ++
        (if (cnt - 1) % 32 != 0 then [0x0724#32]
         else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
         else [0x0724#32, 0x0726#32, 0x0728#32])) c sh cP shP ∧
      x25519Loaded shP ∧ BioNonFifoFrame sh shP ∧ shP.imems = sh.imems ∧
      (shP.fifos.get 0).entries = [] ∧
      (shP.fifos.get 1).entries = kFifo1For kNat (cnt - 1) startCyc ∧
      (shP.fifos.get 2).entries = [] ∧ (shP.fifos.get 3).entries = x1Words ∧
      cP.trapped = false ∧ cP.pendingWb = none ∧ cP.pc = 0x072a#32 ∧ cP.regs.X2 = 0x0f40#32 ∧
      cP.regs.X12 = BitVec.ofNat 32 sw ∧ cP.regs.X13 = BitVec.ofNat 32 kt ∧
      cP.regs.X14 = kwNext ∧ cP.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
      (0 < cnt - 1 → kwNext = kWordFor kNat (cnt - 1)) := by
    by_cases hmod : (cnt - 1) % 32 = 0
    · obtain ⟨cP0, shP0, hexP0, hldP0, hfrP0, hntP0, hnpP0, hpcP0, hcP0, hshP0⟩ :=
        bioExecPCs_sl_branch 7 0x0710 0x0724 1 ladHeadOps .x11 .x0 6 2 0x072a#32 0x0726#32 false
          ladHead_dec hld hnt hnp hpc hpreH (by
            dsimp only [brCond]
            change ((evalSLBlock ladHeadOps c sh).1.regs.X11 != 0#32) = false
            rw [hHa1, hmod]; decide)
      by_cases hc1 : cnt = 1
      · subst hc1
        have hB2 := bioExecPCs_br (c := cP0) (sh := shP0) 0x0726 0 .x15 .x0 4 2
          0x072a#32 0x0728#32 hldP0 hntP0 hnpP0 hpcP0
        simp only [show (getSReg cP0 .x15 == getSReg cP0 .x0) = true by
          simp [getSReg, BioRegs.get, hcP0, hHa5], ↓reduceIte] at hB2
        exact ⟨{ cP0 with pc := 0x072a#32 }, shP0, kWordFor kNat 1 <<< 1,
          by simpa [ladHeadOps, List.append_assoc] using hexP0.trans hB2,
          hldP0, hfrP0, hshP0 ▸ hHim, hshP0 ▸ hHf0,
          by rw [hshP0, hHfo 1 (by decide), hf1]; rfl,
          by rw [hshP0, hHfo 2 (by decide), hf2],
          by rw [hshP0, hHfo 3 (by decide), hf3],
          hntP0, hnpP0, rfl, hcP0 ▸ hHsp, hcP0 ▸ hHa2, hcP0 ▸ hHa3, hcP0 ▸ hHa4, hcP0 ▸ hHa5,
          fun h => by omega⟩
      · have hB2 := bioExecPCs_br (c := cP0) (sh := shP0) 0x0726 0 .x15 .x0 4 2
          0x072a#32 0x0728#32 hldP0 hntP0 hnpP0 hpcP0
        simp only [show (getSReg cP0 .x15 == getSReg cP0 .x0) = false by
          dsimp only [getSReg, BioRegs.get]
          rw [hcP0]
          dsimp only [BioRegs.get]
          rw [hHa5, beq_eq_false_iff_ne]
          exact bv32_ne_zero (by omega) (by omega), Bool.false_eq_true, ↓reduceIte] at hB2
        have hf1_0 : (shP0.fifos.get 1).entries =
            kWordFor kNat (cnt - 1) :: kFifo1For kNat (cnt - 1) startCyc := by
          rw [hshP0, hHfo 1 (by decide), hf1]
          exact kFifo1_pop_step startCyc (by omega) hmod
        obtain ⟨hexPop, hldP, hfrP, hntP, hnpP⟩ := bioExecPCs_of_slBlock 1 0x0728 ladPopKOps
          { cP0 with pc := 0x0728#32 } shP0 ladPopK_dec hldP0 hntP0 hnpP0 rfl (by
            sl_dsimp [ladPopKOps]
            simp only [BioFifo.readable, hf1_0]
            exact ⟨rfl, trivial⟩)
        refine ⟨_, _, kWordFor kNat (cnt - 1), ?_, hldP, hfrP0.trans hfrP, hshP0 ▸ hHim,
          by dsimp [ladPopKOps, evalSLBlock, execMini]
             rw [Vec4.get_set_of_ne _ (by decide), hshP0]
             exact hHf0,
          by dsimp [ladPopKOps, evalSLBlock, execMini]
             simp [Vec4.get_set_same, hf1_0],
          by dsimp [ladPopKOps, evalSLBlock, execMini]
             rw [Vec4.get_set_of_ne _ (by decide), hshP0, hHfo 2 (by decide), hf2],
          by dsimp [ladPopKOps, evalSLBlock, execMini]
             rw [Vec4.get_set_of_ne _ (by decide), hshP0, hHfo 3 (by decide), hf3],
          hntP, hnpP, rfl,
          by sl_dsimp [ladPopKOps]; exact hcP0 ▸ hHsp,
          by sl_dsimp [ladPopKOps]; exact hcP0 ▸ hHa2,
          by sl_dsimp [ladPopKOps]; exact hcP0 ▸ hHa3,
          by sl_dsimp [ladPopKOps]; simp [hf1_0],
          by sl_dsimp [ladPopKOps]; exact hcP0 ▸ hHa5, fun _ => rfl⟩
        rw [show (if (cnt - 1) % 32 != 0 then [0x0724#32] else if cnt - 1 == 0 then
            [0x0724#32, 0x0726#32] else [0x0724#32, 0x0726#32, 0x0728#32]) =
            [0x0724#32, 0x0726#32, 0x0728#32] by simp [hmod, show cnt - 1 ≠ 0 by omega]]
        simpa [ladHeadOps, ladPopKOps, List.append_assoc] using (hexP0.trans hB2).trans hexPop
    · obtain ⟨cP, shP, hexP, hldP, hfrP, hntP, hnpP, hpcP, hcP, hshP⟩ :=
        bioExecPCs_sl_branch 7 0x0710 0x0724 1 ladHeadOps .x11 .x0 6 2 0x072a#32 0x0726#32 true
          ladHead_dec hld hnt hnp hpc hpreH (by
            dsimp only [brCond]
            change ((evalSLBlock ladHeadOps c sh).1.regs.X11 != 0#32) = true
            rw [hHa1, bne_iff_ne]
            exact bv32_ne_zero (by omega) (by omega))
      refine ⟨cP, shP, kWordFor kNat (cnt - 1), ?_, hldP, hfrP, hshP ▸ hHim, hshP ▸ hHf0,
        by rw [hshP, hHfo 1 (by decide), hf1]
           exact kFifo1_keep_step startCyc (by omega) hmod,
        by rw [hshP, hHfo 2 (by decide), hf2], by rw [hshP, hHfo 3 (by decide), hf3],
        hntP, hnpP, hpcP, hcP ▸ hHsp, hcP ▸ hHa2, hcP ▸ hHa3,
        by rw [hcP, hHa4]
           exact kWordFor_shift (by omega) hmod,
        hcP ▸ hHa5, fun _ => rfl⟩
      rw [show (if (cnt - 1) % 32 != 0 then [0x0724#32] else if cnt - 1 == 0 then
          [0x0724#32, 0x0726#32] else [0x0724#32, 0x0726#32,
            0x0728#32]) = [0x0724#32] by simp [hmod]]
      simpa [ladHeadOps, List.append_assoc] using hexP
  obtain ⟨cP, shP, kwNext, hexP, hldP, hfrP, himP, hf0P, hf1P, hf2P, hf3P, hntP, hnpP, hpcP,
      hspP, ha2P, ha3P, ha4P, ha5P, hkwNext⟩ := hpopStep
  -- 2. 0x072a..0x0734 + fe_cswap_xz(0x0f40, 0x0f80, sw)
  have hC0 : let r := evalSLBlock ladC0Ops cP shP
      r.1.pc = 0x0734#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f40#32 ∧
      r.1.regs.X11 = 0x0f80#32 ∧ r.1.regs.X12 = BitVec.ofNat 32 sw ∧ r.2.imems = shP.imems ∧
      (r.2.fifos.get 0).entries = [BitVec.ofNat 32 (cnt - 1), kwNext, BitVec.ofNat 32 kt] ∧
      (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = shP.fifos.get fid) := by
    rcases cP with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcP hspP ha2P ha3P ha4P ha5P
    subst hpcP hspP ha2P ha3P ha4P ha5P
    sl_dsimp [ladC0Ops]
    exact ⟨by decide, rfl, by decide, by decide, rfl, rfl,
      by simp [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf0P],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
        Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨e0pc, e0sp, e0a0, e0a1, e0a2, e0im, e0f0, e0fo⟩ := hC0
  obtain ⟨c0a, sh0a, hex0j, hld0a, hfr0a, hnt0a, hnp0a, hpc0a, hra0a, hc0a, hsh0a⟩ :=
    bioExecPCs_sl_call 5 0x072a 0x0734 ladC0Ops (-1838) 2 0x0736#32 0x0006#32 ladC0_dec
      hldP hntP hnpP hpcP (by
        sl_dsimp [ladC0Ops]
        simp only [BioFifo.writable, BioFifo.push, bioFifoDepth, Vec4.get_set_same, hf0P]
        exact ⟨by decide, by simp, by simp, trivial, trivial, trivial⟩)
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, _, hp1, hq1⟩ :=
    fe_cswap_xz_spec (p := 0x0f40#32) (q := 0x0f80#32) (swap := BitVec.ofNat 32 sw)
      hld0a hnt0a hnp0a hpc0a (by rw [hc0a]; exact e0a0) (by rw [hc0a]; exact e0a1)
      (by rw [hc0a]; exact e0a2) (by rcases hsw01 with h | h <;> simp [h])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have him0a : sh0a.imems = sh.imems := by rw [hsh0a, e0im, himP]
  rw [him0a] at hp1 hq1
  obtain ⟨hx2_1, hz2_1, hx3_1, hz3_1, hswx2Lt, hswz2Lt, hswx3Lt, hswz3Lt⟩ :=
    cswap_mod_quad hsw01 hx2Lt hz2Lt hx3Lt hz3Lt hx2 hz2 hx3 hz3 hp1 hq1
  -- 3. Execute ladder body (0x0736..0x07a4) + 0x07a4..0x07a6 loop branch
  obtain ⟨c2, sh2, hex2, hld2, hfr2, h2f0, h2f1, h2f2, h2f3, hnt2, hnp2, hpc2, hsp2,
      hx2_2, hz2_2, hx3_2, hz3_2⟩ :=
    ladder_body_spec (x1 := x1) hld1 hnt1 hnp1 (by rw [hpc1, hra0a]; decide)
      (by rw [hsp1, hc0a]; exact e0sp)
      (by rw [hfr1.1, hsh0a, e0fo 2 (by decide), hf2P])
      (by rw [hfr1.1, hsh0a, e0fo 3 (by decide), hf3P])
      hx1Len (by rw [hx1Val, Nat.mod_eq_of_lt hx1Lt]) hx2_1 hz2_1 hx3_1 hz3_1
  have hf0_2 : (sh2.fifos.get 0).entries = [BitVec.ofNat 32 (cnt - 1), kwNext,
    BitVec.ofNat 32 kt] := by
    rw [h2f0, hfr1.1, hsh0a]
    exact e0f0
  have hE : let r := evalSLBlock ladEndOps c2 sh2
      r.1.pc = 0x07a6#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
      r.2.imems = sh2.imems ∧ (r.2.fifos.get 0).entries = [kwNext, BitVec.ofNat 32 kt] ∧
      (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = sh2.fifos.get fid) := by
    rcases c2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc2 hsp2
    subst hpc2 hsp2
    sl_dsimp [ladEndOps]
    exact ⟨by decide, rfl, by simp [BioFifo.pop, hf0_2], rfl,
      by simp [BioFifo.pop, Vec4.get_set_same, hf0_2],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨eEpc, eEsp, eEa5, eEim, eEf0, eEfo⟩ := hE
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hc3, hsh3⟩ :=
    bioExecPCs_sl_branch 1 0x07a4 0x07a6 1 ladEndOps .x15 .x0 (-150) 2 0x0710#32 0x07a8#32
      (!(cnt == 1)) ladEnd_dec hld2 hnt2 hnp2 hpc2 (by
        sl_dsimp [ladEndOps]
        simp only [BioFifo.readable, hf0_2]; exact ⟨rfl, trivial⟩) (by
        dsimp only [brCond]
        change ((evalSLBlock ladEndOps c2 sh2).1.regs.X15 != 0#32) = !(cnt == 1)
        rw [eEa5]
        by_cases hc1 : cnt = 1
        · subst hc1
          decide
        · rw [beq_eq_false_iff_ne.mpr hc1, Bool.not_false, bne_iff_ne]
          exact bv32_ne_zero (by omega) (by omega))
  have hexAll : BioExecPCs (ladderIterPCs cnt) c sh c3 sh3 := by
    have h0 := (((hexP.trans hex0j).trans hex1).trans hex2).trans hex3
    have hpcEq :
        (((([0x0710#32, 0x0712#32, 0x0714#32, 0x0718#32, 0x071a#32, 0x071e#32, 0x0720#32] ++
          (if (cnt - 1) % 32 != 0 then [0x0724#32]
           else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
           else [0x0724#32, 0x0726#32, 0x0728#32])) ++
          (ladC0Ops.map (fun t => BitVec.ofNat 32 t.1) ++ [0x0734#32])) ++ feCswapPCs) ++
          ladBodyPCs) ++ (ladEndOps.map (fun t => BitVec.ofNat 32 t.1) ++ [0x07a6#32]) =
        ladderIterPCs cnt := by
      dsimp only [ladderIterPCs, ladBodyPCs, ladC0Ops, ladEndOps, List.map]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact hpcEq ▸ h0
  have hpPos : 0 < p25519 := by
    unfold p25519
    omega
  rw [Nat.mod_eq_of_lt hswx2Lt, Nat.mod_eq_of_lt hswz2Lt] at hx2_2 hz2_2
  rw [Nat.mod_eq_of_lt hswx2Lt, Nat.mod_eq_of_lt hswz2Lt,
    Nat.mod_eq_of_lt hswx3Lt, Nat.mod_eq_of_lt hswz3Lt] at hx3_2 hz3_2
  rw [Nat.mod_eq_of_lt hx1Lt] at hz3_2
  refine ⟨c3, sh3, hexAll,
    ⟨hld3, hnt3, hnp3, by rw [hc3]; exact eEsp, by rw [hc3]; exact eEa5, hktB,
      Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos,
      ⟨kwNext, by rw [hsh3]; exact eEf0, hkwNext⟩,
      by rw [hsh3, eEfo 1 (by decide), h2f1, hfr1.1, hsh0a, e0fo 1 (by decide), hf1P],
      by rw [hsh3, eEfo 2 (by decide), h2f2], by rw [hsh3, eEfo 3 (by decide), h2f3],
      by rw [hsh3, eEim]
         simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hx2_2,
      by rw [hsh3, eEim]
         simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hz2_2,
      by rw [hsh3, eEim]
         simpa [ladderBitStep, ladderArith, sw, feSqr, Nat.mod_mod] using hx3_2,
      by rw [hsh3, eEim]
         simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hz3_2⟩,
    hfrP.trans (hfr0a.trans (hfr1.2.trans (hfr2.trans hfr3))),
    by rw [hpc3]
       by_cases hc1 : cnt = 1 <;> simp [hc1]⟩

private theorem ladder_loop_spec {kNat x1 : Nat} {x1Words : List (BitVec 32)} {startCyc : BitVec 32}
    (hx1Lt : x1 < p25519) (hx1Len : x1Words.length = 8) (hx1Val : limbs32Val x1Words % p25519 =
      x1) :
    ∀ (cnt : Nat) (st : LadderState) (c : BioCoreState) (sh : BioSharedState),
      cnt ≤ 255 → LadInv kNat x1Words startCyc cnt st c sh →
      c.pc = (if cnt = 0 then 0x07a8#32 else 0x0710#32) →
      ∃ c' sh',
        BioExecPCs (ladderLoopPCs cnt) c sh c' sh' ∧
        LadInv kNat x1Words startCyc 0 (ladderLoop kNat x1 cnt st) c' sh' ∧
        BioNonFifoFrame sh sh' ∧ c'.pc = 0x07a8#32 := by
  intro cnt
  induction cnt with
  | zero =>
    intro st c sh _ hinv hpc
    exact ⟨c, sh, .nil _ _, hinv, .refl _, by simpa using hpc⟩
  | succ m ih =>
    intro st c sh hle hinv hpc
    obtain ⟨c1, sh1, hex1, hi1, hfr1, hpc1⟩ :=
      ladder_step_spec (Nat.succ_pos m) hle hx1Lt hx1Len hx1Val hinv (by simpa using hpc)
    obtain ⟨c2, sh2, hex2, hi2, hfr2, hpc2⟩ := ih _ c1 sh1 (by omega) hi1
      (by rw [hpc1]; by_cases hm : m = 0 <;> simp [hm])
    exact ⟨c2, sh2, hex1.trans hex2, hi2, hfr1.trans hfr2, hpc2⟩

private theorem ladder_finish_spec {kNat : Nat} {x1Words : List (BitVec 32)}
    {startCyc : BitVec 32} {stF : LadderState} {cL : BioCoreState} {shL : BioSharedState}
    (hx1Len : x1Words.length = 8) (hiL : LadInv kNat x1Words startCyc 0 stF cL shL)
    (hpcL : cL.pc = 0x07a8#32) :
    ∃ c' sh' x2Words,
      BioExecPCs ladderFinishPCs cL shL c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame shL sh' ∧
      (sh'.fifos.get 0).entries = [startCyc] ∧
      (sh'.fifos.get 1).entries = x2Words ∧ x2Words.length = 8 ∧
      (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = [] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x07ca#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val x2Words % p25519 = (cswapNat stF.swap stF.x2 stF.x3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) =
        (cswapNat stF.swap stF.z2 stF.z3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) < p25519 := by
  have hpPos : 0 < p25519 := by
    unfold p25519
    omega
  rcases hiL with ⟨hldL, hntL, hnpL, hspL, _, hswBL, hFx2Lt, hFz2Lt, hFx3Lt, hFz3Lt,
    ⟨kwF, hf0L, _⟩, hf1L, hf2L, hf3L, hFx2, hFz2, hFx3, hFz3⟩
  have hf1L' : (shL.fifos.get 1).entries = [startCyc] := hf1L
  have hF0 : let r := evalSLBlock ladFin0Ops cL shL
      r.1.pc = 0x07b4#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f40#32 ∧
      r.1.regs.X11 = 0x0f80#32 ∧ r.1.regs.X12 = BitVec.ofNat 32 stF.swap ∧ r.2.imems = shL.imems ∧
      (r.2.fifos.get 0).entries = [startCyc] ∧ (r.2.fifos.get 1).entries = [] ∧
      (r.2.fifos.get 2).entries = [] ∧ (r.2.fifos.get 3).entries = x1Words := by
    rcases cL with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcL hspL
    subst hpcL hspL
    sl_dsimp [ladFin0Ops]
    exact ⟨by decide, rfl, by decide, by decide, by simp [BioFifo.pop, Vec4.get_set_same, hf0L],
      rfl,
      by simp [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same,
        Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf0L, hf1L'],
      by simp [BioFifo.pop, Vec4.get_set_same,
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf1L'],
      by rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hf2L],
      by rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hf3L]⟩
  obtain ⟨eF0pc, eF0sp, eF0a0, eF0a1, eF0a2, eF0im, eF0f0, eF0f1, eF0f2, eF0f3⟩ := hF0
  obtain ⟨cF0, shF0, hexF0j, hldF0, hfrF0, hntF0, hnpF0, hpcF0, hraF0, hcF0, hshF0⟩ :=
    bioExecPCs_sl_call 6 0x07a8 0x07b4 ladFin0Ops (-1966) 2 0x07b6#32 0x0006#32 ladFin0_dec
      hldL hntL hnpL hpcL (by
        sl_dsimp [ladFin0Ops]
        simp only [BioFifo.readable, BioFifo.writable, BioFifo.pop, bioFifoDepth,
          Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0),
          Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf0L, hf1L']
        exact ⟨rfl, rfl, rfl, by decide, trivial, trivial, trivial⟩)
  obtain ⟨cF1, shF1, hexF1, hldF1, hfrF1, hntF1, hnpF1, hpcF1, _, hspF1, _, _, _, hpF1, hqF1⟩ :=
    fe_cswap_xz_spec (p := 0x0f40#32) (q := 0x0f80#32) (swap := BitVec.ofNat 32 stF.swap)
      hldF0 hntF0 hnpF0 hpcF0
      (by rw [hcF0]; dsimp only [setSReg, BioRegs.set]; exact eF0a0)
      (by rw [hcF0]; dsimp only [setSReg, BioRegs.set]; exact eF0a1)
      (by rw [hcF0]; dsimp only [setSReg, BioRegs.set]; exact eF0a2)
      (by rcases hswBL with h | h <;> simp [h])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hshF0, eF0im] at hpF1 hqF1
  obtain ⟨hFx2_1, hFz2_1, _, _, _, _, _, _⟩ :=
    cswap_mod_quad hswBL hFx2Lt hFz2Lt hFx3Lt hFz3Lt hFx2 hFz2 hFx3 hFz3 hpF1 hqF1
  have hpcF1' : cF1.pc = 0x07b6#32 := by
    rw [hpcF1, hraF0]
    decide
  have hspF1' : cF1.regs.X2 = 0x0f40#32 := by
    rw [hspF1, hcF0]
    dsimp only [setSReg, BioRegs.set]
    exact eF0sp
  obtain ⟨cF2a, shF2a, hexF1j, hldF2a, _, hntF2a, hnpF2a, hpcF2a, hraF2a, hcF2a, hshF2a⟩ :=
    bioExecPCs_sl_call 1 0x07b6 0x07b8 ladFin1Ops 264 2 0x07ba#32 0x08c0#32 ladFin1_dec
      hldF1 hntF1 hnpF1 hpcF1' ⟨trivial, trivial⟩
  rw [show (evalSLBlock ladFin1Ops cF1 shF1).2 = shF1 from rfl] at hshF2a
  subst shF2a
  obtain ⟨cF2, shF2, hexF2, hldF2, hfrF2, hfoF2, hf2F2, hntF2, hnpF2, hpcF2, _, hspF2, _, _, hagF2,
    hfrzF2⟩ := fe_freeze_spec (dst := 0x0f60#32) hldF2a hntF2a hnpF2a hpcF2a
      (by rw [hcF2a]; sl_dsimp [ladFin1Ops]; rw [hspF1']; decide)
      (by decide) (by decide) (by decide) (by rw [hfrF1.1, hshF0]; exact eF0f2)
  have hpcF2' : cF2.pc = 0x07ba#32 := by
    rw [hpcF2, hraF2a]
    decide
  have hspF2' : cF2.regs.X2 = 0x0f40#32 := by
    rw [hspF2, hcF2a]
    simpa [ladFin1Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hspF1'
  obtain ⟨hexF2p, hldF3a, _, hntF3a, hnpF3a⟩ := bioExecPCs_of_slBlock 2 0x07ba ladFin2Ops cF2 shF2
    ladFin2_dec hldF2 hntF2 hnpF2 hpcF2' ⟨trivial, trivial, trivial⟩
  obtain ⟨cF3, shF3, hexF3, hldF3, hfrF3, himF3, hf0F3, hf1F3, hf2F3, hf3F3, hntF3, hnpF3, hpcF3,
    hspF3⟩ := stash_x2_loop_spec 8 0x0f40#32 [] x1Words (evalSLBlock ladFin2Ops cF2 shF2).1 shF2
      (by decide) (by decide) hx1Len hldF3a hntF3a hnpF3a
      (by sl_dsimp [ladFin2Ops]; rw [hpcF2']; decide)
      (by sl_dsimp [ladFin2Ops]; rw [hspF2']; decide)
      (by sl_dsimp [ladFin2Ops]; decide)
      (by decide) (by decide) (by rw [hfoF2 1 (by decide), hfrF1.1, hshF0]; exact eF0f1)
      (by rw [hfoF2 3 (by decide), hfrF1.1, hshF0]; exact eF0f3)
  have hexAll : BioExecPCs ladderFinishPCs cL shL cF3 shF3 := by
    simpa only [ladderFinishPCs, ladFin0Ops, ladFin1Ops, ladFin2Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc] using
      hexF0j.trans hexF1 |>.trans hexF1j |>.trans hexF2 |>.trans hexF2p |>.trans hexF3
  exact ⟨cF3, shF3, readWords (shF2.imems.get 0) 0x0f40#32 8, hexAll, hldF3,
    hfrF0.trans (hfrF1.2.trans (hfrF2.trans hfrF3)),
    by rw [hf0F3, hfoF2 0 (by decide), hfrF1.1, hshF0]
       exact eF0f0,
    by rw [hf1F3, List.nil_append], readWords_length _ _ _, by rw [hf2F3, hf2F2], hf3F3,
    hntF3, hnpF3, hpcF3,
    by rw [hspF3]
       simpa [ladFin2Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hspF2',
    by rw [readWords_agree hagF2]
       exact hFx2_1,
    by rw [himF3, hfrzF2, hFz2_1],
    by
      rw [himF3, hfrzF2]
      exact Nat.mod_lt _ hpPos⟩

private theorem ladder_part2_spec_aux {kWords uWords : List (BitVec 32)} {startCyc : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} (n : Nat) (hn : n = 255)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0704#32) (hsp : c.regs.X2 = 0x0f40#32) (ha0 : c.regs.X10 = startCyc)
    (huLen : uWords.length = 8)
    (hf0 : (sh.fifos.get 0).entries = [kWordFor (clampScalarNat (limbs32Val kWords)) 255, 0#32])
    (hf1 : (sh.fifos.get 1).entries =
      ((List.range 7).reverse.map fun j =>
        BitVec.ofNat 32 ((clampScalarNat (limbs32Val kWords) / 2 ^ (32 * j)) % 2 ^ 32)))
    (hf2 : (sh.fifos.get 2).entries = []) (hf3 : (sh.fifos.get 3).entries = maskUWords uWords)
    (hx2_0 : readWords (sh.imems.get 0) 0x0f40#32 8 = List.replicate 8 0#32)
    (hz2_0 : readWords (sh.imems.get 0) 0x0f60#32 8 = List.replicate 8 0#32)
    (hx3_0 : readWords (sh.imems.get 0) 0x0f80#32 8 = maskUWords uWords)
    (hz3_0 : readWords (sh.imems.get 0) 0x0fa0#32 8 = List.replicate 8 0#32) :
    let kNat := clampScalarNat (limbs32Val kWords)
    let x1 := decodeUNat (limbs32Val uWords)
    let stF := ladderLoop kNat x1 n ⟨1, 0, x1, 1, 0⟩
    ∃ c' sh' x2Words,
      BioExecPCs (ladderPart2PCsN n) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (sh'.fifos.get 0).entries = [startCyc] ∧
      (sh'.fifos.get 1).entries = x2Words ∧ x2Words.length = 8 ∧
      (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = [] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x07ca#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val x2Words % p25519 = (cswapNat stF.swap stF.x2 stF.x3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) =
        (cswapNat stF.swap stF.z2 stF.z3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) < p25519 := by
  intro kNat x1 stF
  have hpPos : 0 < p25519 := by
    unfold p25519
    omega
  have h1lt : 1 < p25519 := by
    unfold p25519
    omega
  have hx1Lt : x1 < p25519 := Nat.mod_lt _ hpPos
  have hx1Len : (maskUWords uWords).length = 8 := maskUWords_length huLen
  have hx1Val : limbs32Val (maskUWords uWords) % p25519 = x1 := by
    rw [limbs32Val_maskUWords huLen]
    rfl
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ := bioExecPCs_of_slBlock 5 0x0704 ladInit2Ops c sh
    ladInit2_dec hload hnt hnp hpc (by
      sl_dsimp [ladInit2Ops]
      rw [hsp]
      exact ⟨by simp [BioFifo.writable, bioFifoDepth, hf1], trivial,
        ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial, trivial⟩)
  let c0 := (evalSLBlock ladInit2Ops c sh).1
  let sh0 := (evalSLBlock ladInit2Ops c sh).2
  have evalI : c0.pc = 0x0710#32 ∧ c0.regs.X2 = 0x0f40#32 ∧ c0.regs.X15 = 255#32 ∧
      sh0.fifos.get 0 = sh.fifos.get 0 ∧ (sh0.fifos.get 1).entries = kFifo1For kNat 255 startCyc ∧
      sh0.fifos.get 2 = sh.fifos.get 2 ∧ sh0.fifos.get 3 = sh.fifos.get 3 ∧
      sh0.imems.get 0 = ((sh.imems.get 0).writeWord 976#10 1#32).writeWord 1000#10 1#32 := by
    rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc hsp ha0
    subst hpc hsp ha0
    sl_dsimp [c0, sh0, ladInit2Ops]
    exact ⟨by decide, rfl, by decide, by rw [Vec4.get_set_of_ne _ (by decide)],
      by simp [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf1]
         rfl,
      by rw [Vec4.get_set_of_ne _ (by decide)], by rw [Vec4.get_set_of_ne _ (by decide)],
      by simp [Vec4.get_set_same]⟩
  obtain ⟨h0pc, h0sp, h0a5, h0f0, h0f1, h0f2, h0f3, h0im⟩ := evalI
  have hag0a : imemAgreeOutside (sh.imems.get 0) ((sh.imems.get 0).writeWord 976#10 1#32) 976 977 :=
    imemAgreeOutside_writeWord (by decide) (by decide) 1#32
  have hag0b : imemAgreeOutside ((sh.imems.get 0).writeWord 976#10 1#32) (sh0.imems.get 0) 1000
    1001 := by
    rw [h0im]
    exact imemAgreeOutside_writeWord (by decide) (by decide) 1#32
  have h1val : ∀ (base : BitVec 32) (idx : BitVec 10) (im : Imem),
      base.extractLsb' 2 10 = idx → base.toNat + 32 ≤ 0x1000 → base.toNat % 4 = 0 →
      readWords im base 8 = List.replicate 8 0#32 →
      limbs32Val (readWords (im.writeWord idx 1#32) base 8) = 1 :=
        fun base idx im hbi hhi hal hrz => by
    have hidx : idx.toNat = base.toNat / 4 := by
      rw [← hbi]
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hb4 : (base + 4#32).toNat = base.toNat + 4 := by
      rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl]
      omega
    have htl : readWords (im.writeWord idx 1#32) (base + 4#32) 7 = List.replicate 7 0#32 := by
      rw [readWords_eq_of_agreeOutside
        (imemAgreeOutside_writeWord (lo := idx.toNat) (hi :=
          idx.toNat + 1) (by omega) (by omega) 1#32)
        (by omega) (by omega) (Or.inr (by omega))]
      simpa [readWords] using congrArg List.tail hrz
    rw [readWords.eq_def]
    dsimp only
    rw [hbi, WordMem.readWord_writeWord_same, htl]
    rfl
  have hinv0 : LadInv kNat (maskUWords uWords) startCyc 255 ⟨1, 0, x1, 1, 0⟩ c0 sh0 :=
    ⟨hld0, hnt0, hnp0, h0sp, h0a5, Or.inl rfl, h1lt, hpPos, hx1Lt, h1lt,
      ⟨kWordFor kNat 255, by rw [h0f0, hf0], fun _ => rfl⟩,
      h0f1, by rw [h0f2, hf2], by rw [h0f3, hf3],
      by rw [readWords_agree hag0b,
        h1val 0x0f40#32 976#10 _ rfl (by decide) (by decide) hx2_0]; exact Nat.mod_eq_of_lt h1lt,
      by rw [readWords_agree hag0b,
        readWords_agree hag0a, hz2_0]; rfl,
      by rw [readWords_agree hag0b,
        readWords_agree hag0a, hx3_0]; exact hx1Val,
      by rw [h0im, h1val 0x0fa0#32 1000#10 _ rfl (by decide) (by decide)
        (by rw [readWords_agree hag0a, hz3_0])]
         exact Nat.mod_eq_of_lt h1lt⟩
  obtain ⟨cL, shL, hexL, hiL, hfrL, hpcL⟩ :=
    ladder_loop_spec hx1Lt hx1Len hx1Val n ⟨1, 0, x1, 1, 0⟩ c0 sh0 (by omega)
      (hn ▸ hinv0) (by rw [hn]; simpa using h0pc)
  obtain ⟨cF, shF, x2Words, hexF, hldF, hfrF, hf0F, hf1F, hx2Len, hf2F, hf3F, hntF, hnpF,
      hpcF, hspF, hx2V, hz2V, hz2Lt⟩ := ladder_finish_spec hx1Len hiL hpcL
  have hexAll : BioExecPCs (ladderPart2PCsN n) c sh cF shF := by
    simpa [ladderPart2PCsN, ladderInitPart2PCs, ladInit2Ops] using (hex0.trans hexL).trans hexF
  exact ⟨cF, shF, x2Words, hexAll,
    hldF, hfr0.trans (hfrL.trans hfrF), hf0F, hf1F, hx2Len, hf2F, hf3F, hntF, hnpF, hpcF, hspF,
    hx2V, hz2V, hz2Lt⟩

@[expose] public section

/-- **`main` Prologue Part 2 + 255-Step Montgomery Ladder + Final Swap/Freeze/Stash
(`0x0704..0x07ca`):**
Pure `BioExecPCs` specification over `BioIsa.stepCore` (zero Kraken types). -/
theorem ladder_part2_spec {kWords uWords : List (BitVec 32)} {startCyc : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0704#32) (hsp : c.regs.X2 = 0x0f40#32) (ha0 : c.regs.X10 = startCyc)
    (huLen : uWords.length = 8)
    (hf0 : (sh.fifos.get 0).entries = [kWordFor (clampScalarNat (limbs32Val kWords)) 255, 0#32])
    (hf1 : (sh.fifos.get 1).entries =
      ((List.range 7).reverse.map fun j =>
        BitVec.ofNat 32 ((clampScalarNat (limbs32Val kWords) / 2 ^ (32 * j)) % 2 ^ 32)))
    (hf2 : (sh.fifos.get 2).entries = []) (hf3 : (sh.fifos.get 3).entries = maskUWords uWords)
    (hx2_0 : readWords (sh.imems.get 0) 0x0f40#32 8 = List.replicate 8 0#32)
    (hz2_0 : readWords (sh.imems.get 0) 0x0f60#32 8 = List.replicate 8 0#32)
    (hx3_0 : readWords (sh.imems.get 0) 0x0f80#32 8 = maskUWords uWords)
    (hz3_0 : readWords (sh.imems.get 0) 0x0fa0#32 8 = List.replicate 8 0#32) :
    let kNat := clampScalarNat (limbs32Val kWords)
    let x1 := decodeUNat (limbs32Val uWords)
    let stF := ladderLoop kNat x1 255 ⟨1, 0, x1, 1, 0⟩
    ∃ c' sh' x2Words,
      BioExecPCs ladderPart2PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (sh'.fifos.get 0).entries = [startCyc] ∧
      (sh'.fifos.get 1).entries = x2Words ∧ x2Words.length = 8 ∧
      (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = [] ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x07ca#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val x2Words % p25519 = (cswapNat stF.swap stF.x2 stF.x3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) =
        (cswapNat stF.swap stF.z2 stF.z3).1 % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) < p25519 :=
  ladder_part2_spec_aux 255 rfl hload hnt hnp hpc hsp ha0 huLen hf0 hf1 hf2 hf3
    hx2_0 hz2_0 hx3_0 hz3_0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
