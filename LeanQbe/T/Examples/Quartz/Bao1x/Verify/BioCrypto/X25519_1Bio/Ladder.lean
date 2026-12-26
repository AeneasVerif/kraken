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

@[expose] public section

private def ladBrCond (kind : Nat) (a b : BitVec 32) : Bool :=
  match kind with
  | 0 => a == b
  | 1 => a != b
  | _ => a.slt b

private theorem setSReg_x1_regs (c : BioCoreState) (v : BitVec 32) :
    (setSReg c .x1 v).regs.X2 = c.regs.X2 ∧ (setSReg c .x1 v).regs.X10 = c.regs.X10 ∧
    (setSReg c .x1 v).regs.X11 = c.regs.X11 ∧ (setSReg c .x1 v).regs.X12 = c.regs.X12 := by
  rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lad_sl_call {c : BioCoreState} {sh : BioSharedState}
    (n pc pcJ : Nat) (ops : List (Nat × MiniOp × Nat))
    (ofs : Int64) (sz : Nat) (link tgt : BitVec 32)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkJalAt pcJ .x1 ofs sz = true)
    (hlink : BitVec.ofNat 32 pcJ + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pcJ + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcJ : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcJ) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcJ]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧ c2.pc = tgt ∧ c2.regs.X1 = link ∧
      c2 = { setSReg (evalSLBlock ops c sh).1 .x1 link with pc := tgt } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcJ
  have hexJ := bioExecPCs_jal_tgt pcJ .x1 ofs sz link tgt hchk hlink htgt hld0 hnt0 hnp0 hpcJ
  refine ⟨_, sh1, hex0.trans hexJ, hld0, hfr0, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simpa [setSReg] using hnt0
  · simpa [setSReg] using hnp0

private theorem lad_sl_branch {c : BioCoreState} {sh : BioSharedState}
    (n pc pcB kind : Nat) (ops : List (Nat × MiniOp × Nat)) (rs1 rs2 : Kraken.RISCV.Reg)
    (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32) (taken : Bool)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkBranchAt pcB kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pcB + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pcB + BitVec.ofNat 32 sz = fall)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcB : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcB)
    (htk : ladBrCond kind (getSReg (evalSLBlock ops c sh).1 rs1)
        (getSReg (evalSLBlock ops c sh).1 rs2) = taken) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcB]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.pc = (if taken then tgt else fall) ∧
      c2 = { (evalSLBlock ops c sh).1 with pc := if taken then tgt else fall } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcB htk
  rcases kind with _ | _ | k
  · have hexB := bioExecPCs_branch_tgt pcB 0 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB 1 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB (k + 2) rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [ladBrCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩

private theorem lad_sl {c : BioCoreState} {sh : BioSharedState}
    (n pc : Nat) (ops : List (Nat × MiniOp × Nat))
    (hdec : decodeSLBlock pc n = some ops)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh) :
    ∃ c1 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1)) c sh c1 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1 = (evalSLBlock ops c sh).1 ∧ sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex, hld, hfr, hnt', hnp'⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  exact ⟨_, _, hex, hld, hfr, hnt', hnp', rfl, rfl⟩


/-! ## 4. Montgomery Ladder Step, 255-Iteration Loop & Final Swap/Freeze/Stash -/

private theorem feSub_lt {a b : Nat} (ha : a < p25519) (hb : b < p25519) : feSub a b < p25519 := by
  unfold feSub
  split <;> omega

private theorem feSqr_lt (a : Nat) : feSqr a < p25519 :=
  Nat.mod_lt _ (by unfold p25519; omega)

private theorem feMul_lt (a b : Nat) : feMul a b < p25519 :=
  Nat.mod_lt _ (by unfold p25519; omega)

private theorem mod_add_eq {a b a' b' : Nat} (ha : a % p25519 = a' % p25519)
    (hb : b % p25519 = b' % p25519) : (a + b) % p25519 = (a' + b') % p25519 := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_mul_eq {a b a' b' : Nat} (ha : a % p25519 = a' % p25519)
    (hb : b % p25519 = b' % p25519) : (a * b) % p25519 = (a' * b') % p25519 := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem mod_sub_eq_feSub {d a b a' b' : Nat}
    (hd : ((d : Int) - ((a : Int) - (b : Int))) % p25519 = 0)
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) :
    d % p25519 = feSub (a' % p25519) (b' % p25519) := by
  have hp : 0 < p25519 := by
    unfold p25519
    omega
  have h1 : (d : Int) % p25519 = ((a : Int) - (b : Int)) % p25519 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hd
  have hha : (a : Int) % p25519 = ((a' % p25519 : Nat) : Int) % p25519 := by
    rw [← Int.natCast_emod, ha, Int.natCast_emod, Int.emod_emod]
  have hhb : (b : Int) % p25519 = ((b' % p25519 : Nat) : Int) % p25519 := by
    rw [← Int.natCast_emod, hb, Int.natCast_emod, Int.emod_emod]
  have h2 : ((a : Int) - (b : Int)) % p25519 =
      (((a' % p25519 : Nat) : Int) - ((b' % p25519 : Nat) : Int)) % p25519 := by
    rw [Int.sub_emod, hha, hhb, ← Int.sub_emod]
  have halt : a' % p25519 < p25519 := Nat.mod_lt a' hp
  have hblt : b' % p25519 < p25519 := Nat.mod_lt b' hp
  unfold feSub
  by_cases hle : b' % p25519 ≤ a' % p25519
  · simp only [hle, ↓reduceIte]
    have hcast : ((a' % p25519 - b' % p25519 : Nat) : Int) =
        ((a' % p25519 : Nat) : Int) - ((b' % p25519 : Nat) : Int) := by omega
    exact Int.natCast_inj.mp (by
      rw [Int.natCast_emod, h1, h2, ← hcast, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega)])
  · simp only [hle, ↓reduceIte]
    have hcast : ((a' % p25519 + p25519 - b' % p25519 : Nat) : Int) =
        (((a' % p25519 : Nat) : Int) - ((b' % p25519 : Nat) : Int)) + 1 * (p25519 : Int) := by omega
    have h3 : (((a' % p25519 : Nat) : Int) - ((b' % p25519 : Nat) : Int)) % p25519 =
        ((a' % p25519 + p25519 - b' % p25519 : Nat) : Int) % p25519 := by
      rw [hcast, Int.add_mul_emod_self_right]
    exact Int.natCast_inj.mp (by
      rw [Int.natCast_emod, h1, h2, h3, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega)])

private theorem mod_sub_sq_comm {s2 cb da cb' da' : Nat}
    (hs2 : ((s2 : Int) - ((cb : Int) - (da : Int))) % p25519 = 0)
    (hcb : cb % p25519 = cb' % p25519) (hda : da % p25519 = da' % p25519) :
    (s2 * s2) % p25519 = feSqr (feSub (da' % p25519) (cb' % p25519)) := by
  have hp : 0 < p25519 := by
    unfold p25519
    omega
  have h1 : (s2 : Int) % p25519 = ((cb : Int) - (da : Int)) % p25519 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hs2
  have hcb' : (cb : Int) % p25519 = ((cb' % p25519 : Nat) : Int) % p25519 := by
    rw [← Int.natCast_emod, hcb, Int.natCast_emod, Int.emod_emod]
  have hda' : (da : Int) % p25519 = ((da' % p25519 : Nat) : Int) % p25519 := by
    rw [← Int.natCast_emod, hda, Int.natCast_emod, Int.emod_emod]
  have hfe : (feSub (da' % p25519) (cb' % p25519) : Int) % p25519 =
      (((da' % p25519 : Nat) : Int) - ((cb' % p25519 : Nat) : Int)) % p25519 := by
    have hcblt : cb' % p25519 < p25519 := Nat.mod_lt cb' hp
    unfold feSub
    by_cases hle : cb' % p25519 ≤ da' % p25519
    · simp only [hle, ↓reduceIte]
      rw [show ((da' % p25519 - cb' % p25519 : Nat) : Int) =
        ((da' % p25519 : Nat) : Int) - ((cb' % p25519 : Nat) : Int) by omega]
    · simp only [hle, ↓reduceIte]
      rw [show ((da' % p25519 + p25519 - cb' % p25519 : Nat) : Int) =
        (((da' % p25519 : Nat) : Int) - ((cb' % p25519 : Nat) : Int)) + 1 * (p25519 : Int) by omega,
        Int.add_mul_emod_self_right]
  have hsq : ((s2 : Int) * (s2 : Int)) % p25519 =
      ((feSub (da' % p25519) (cb' % p25519) : Int) * (feSub (da' % p25519) (cb' % p25519) : Int)) %
        p25519 := by
    rw [Int.mul_emod, h1, Int.sub_emod, hcb', hda', ← Int.sub_emod, ← Int.mul_emod,
      Int.mul_emod (feSub _ _ : Int), hfe, ← Int.mul_emod]
    have hneg : (((cb' % p25519 : Nat) : Int) - ((da' % p25519 : Nat) : Int)) *
        (((cb' % p25519 : Nat) : Int) - ((da' % p25519 : Nat) : Int)) =
        (((da' % p25519 : Nat) : Int) - ((cb' % p25519 : Nat) : Int)) *
        (((da' % p25519 : Nat) : Int) - ((cb' % p25519 : Nat) : Int)) := by grind
    rw [hneg]
  exact Int.natCast_inj.mp (by rw [Int.natCast_emod, Int.natCast_mul, hsq]; simp [feSqr,
    Int.natCast_emod])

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
private noncomputable def ladFin1Ops : List (Nat × MiniOp × Nat) := [(0x07b6,
  .imm .addi .x10 .x2 32, 2)]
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

private theorem evalSL_ladRot (c : BioCoreState) (sh : BioSharedState) {w0 w1 : BitVec 32}
    {rest : List (BitVec 32)} (hf3 : (sh.fifos.get 3).entries = w0 :: w1 :: rest)
    (hcap : rest.length + 2 ≤ bioFifoDepth) :
    let r := evalSLBlock ladRotOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 ∧
    r.1.regs.X2 = c.regs.X2 ∧ r.1.regs.X11 = c.regs.X11 + 8#32 ∧
    r.1.regs.X12 = c.regs.X12 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems.get 0 =
      ((sh.imems.get 0).writeWord (c.regs.X11.extractLsb' 2 10) w0).writeWord
        ((c.regs.X11 + 4#32).extractLsb' 2 10) w1 ∧
    (r.2.fifos.get 3).entries = rest ++ [w0, w1] ∧
    (∀ fid : FifoId, fid ≠ 3 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [ladRotOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  have hw0 : (w1 :: rest).length < bioFifoDepth := by
    simp
    omega
  have hw1 : (rest ++ [w0]).length < bioFifoDepth := by
    simp
    omega
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec 8).setWidth 32 = 8#32 from rfl], rfl, ?_, ?_, ?_⟩
  · simp only [BioFifo.pop, BioFifo.push, BioFifo.writable, Vec4.get_set_same, hf3,
      hw0, decide_true, ↓reduceIte, List.cons_append,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl]
  · simp only [BioFifo.pop, BioFifo.push, BioFifo.writable, Vec4.get_set_same, hf3,
      hw0, hw1, decide_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
      Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]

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
    have hf3' : (sh.fifos.get 3).entries = w0 :: w1 :: (wt ++ tail) := by simpa using hf3
    have hwtLen : wt.length = 2 * m := by
      simp at hlen
      omega
    obtain ⟨hrPc, hrSp, hrA1, hrA2, hrIm, hrF3, hrFo⟩ :=
      evalSL_ladRot c sh hf3' (by simp [hwtLen]; omega)
    have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
      rw [BitVec.toNat_add]
      simp
      omega
    have hd8 : (dst + 8#32).toNat = dst.toNat + 8 := by
      rw [BitVec.toNat_add]
      simp
      omega
    have hpre : SLBlockPre ladRotOps c sh := by
      dsimp only [ladRotOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set,
        BioRegs.get]
      rw [ha1, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl]
      have hcap' : wt.length + tail.length + 2 ≤ 9 := by
        rw [hwtLen]
        unfold bioFifoDepth at hcap
        omega
      refine ⟨by simp [BioFifo.readable, hf3'], ⟨hlo, by omega, hal⟩,
        (by
          simp [BioFifo.pop, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf3']
          omega),
        by simp [BioFifo.pop, BioFifo.push, BioFifo.writable, BioFifo.readable, bioFifoDepth,
          Vec4.get_set_same, hf3', show wt.length + tail.length + 1 < 9 by omega, List.cons_append],
        ⟨by omega, by omega, by omega⟩,
        (by
          simp [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same,
            hf3', show wt.length + tail.length + 1 < 9 by omega, List.cons_append]
          omega),
        trivial, trivial, trivial⟩
    have hm_dec : (evalSLBlock ladRotOps c sh).1.regs.X12 = BitVec.ofNat 32 m := by
      rw [hrA2, ha2]
      exact bv32_dec m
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
    by_cases hm0 : m = 0
    · subst hm0
      cases wt with
      | cons _ _ => cases hwtLen
      | nil =>
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 8 0x0774 0x0784 1 ladRotOps .x12 .x0 (-16) 2 0x0774#32 0x0786#32 false
          ladRot_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hrPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock ladRotOps c sh).1.regs.X12 != 0#32) =
            false
              rw [hm_dec]
              decide)
      have him1 : sh1.imems.get 0 =
          ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w0).writeWord
            ((dst + 4#32).extractLsb' 2 10) w1 := by rw [hsh1, hrIm, ha1]
      have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + 2) := by
        rw [him1]
        exact (imemAgreeOutside_writeWord (by omega) (by omega) w0).trans
          (imemAgreeOutside_writeWord (by omega) (by omega) w1)
      have hrw1 : readWords (sh1.imems.get 0) dst 2 = [w0, w1] := by
        simp only [readWords, him1, WordMem.readWord_writeWord_same,
          WordMem.readWord_writeWord_ne _ hne01.symm]
      exact ⟨c1, sh1, by simpa [rotX1LoopPCs, ladRotOps] using hex1, hld1, hfr1,
        (by
          rw [hsh1, hrF3]
          simp),
        fun fid hne => (by
          rw [hsh1]
          exact hrFo fid hne),
        hnt1, hnp1, hpc1, (by
          rw [hc1]
          exact hrSp),
        hag1, hrw1⟩
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 8 0x0774 0x0784 1 ladRotOps .x12 .x0 (-16) 2 0x0774#32 0x0786#32 true
          ladRot_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hrPc, hpc]; decide)
          (by
            dsimp only [ladBrCond]
            change ((evalSLBlock ladRotOps c sh).1.regs.X12 != 0#32) = true
            rw [hm_dec, bne_iff_ne]
            exact bv32_ne_zero hmPos hmLt)
      have him1 : sh1.imems.get 0 =
          ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w0).writeWord
            ((dst + 4#32).extractLsb' 2 10) w1 := by rw [hsh1, hrIm, ha1]
      have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + 2 * (m + 1)) := by
        rw [him1]
        exact (imemAgreeOutside_writeWord (by omega) (by omega) w0).trans
          (imemAgreeOutside_writeWord (by omega) (by omega) w1)
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hf32, hfo2, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 8#32) wt (tail ++ [w0, w1]) c1 sh1 hmPos hwtLen (by simp; omega)
          hld1 hnt1 hnp1 hpc1 (by rw [hc1, hrA1, ha1]) (by rw [hc1, hm_dec])
          (by omega) (by omega) (by omega) (by rw [hsh1, hrF3]; simp [List.append_assoc])
      have hw0' : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w0 := by
        rw [hag2 _ (Or.inl (by omega)), him1, WordMem.readWord_writeWord_ne _ hne01.symm,
          WordMem.readWord_writeWord_same]
      have hw1' : (sh2.imems.get 0).readWord ((dst + 4#32).extractLsb' 2 10) = w1 := by
        rw [hag2 _ (Or.inl (by omega)), him1, WordMem.readWord_writeWord_same]
      have hrwAll : readWords (sh2.imems.get 0) dst (2 * (m + 1)) = w0 :: w1 :: wt := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        simp only [readWords, hw0', hw1', show dst + 4#32 + 4#32 = dst + 8#32 by bv_omega, hrw2]
      exact ⟨c2, sh2, by simpa [rotX1LoopPCs, ladRotOps, List.append_assoc] using hex1.trans hex2,
        hld2, hfr1.trans hfr2, (by
          rw [hf32]
          simp [List.append_assoc]),
        fun fid hne => (hfo2 fid hne).trans (by rw [hsh1]; exact hrFo fid hne),
        hnt2, hnp2, hpc2, hsp2.trans (by rw [hc1]; exact hrSp),
        hag1.trans (hag2.mono (by omega) (by omega)), hrwAll⟩

private theorem evalSL_ladStash (c : BioCoreState) (sh : BioSharedState) {w3 : BitVec 32}
    {r3 : List (BitVec 32)} (hf1 : (sh.fifos.get 1).entries.length < bioFifoDepth)
    (hf3 : (sh.fifos.get 3).entries = w3 :: r3) :
    let r := evalSLBlock ladStashOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X10 = c.regs.X10 + 4#32 ∧
    r.1.regs.X12 = c.regs.X12 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems = sh.imems ∧
    (r.2.fifos.get 1).entries =
      (sh.fifos.get 1).entries ++ [(sh.imems.get 0).readWord (c.regs.X10.extractLsb' 2 10)] ∧
    (r.2.fifos.get 3).entries = r3 ∧
    r.2.fifos.get 0 = sh.fifos.get 0 ∧ r.2.fifos.get 2 = sh.fifos.get 2 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [ladStashOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl], rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
    simp only [BioFifo.push, BioFifo.writable, hf1, decide_true, ↓reduceIte,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  · rw [Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide)]
    simp only [BioFifo.pop, hf3]
  · rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
  · rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]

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
    obtain ⟨hsPc, hsSp, hsA0, hsA2, hsIm, hsF1, hsF3, hsF0, hsF2⟩ :=
      evalSL_ladStash c sh (by rw [hf1]; omega) hf3
    have hpre : SLBlockPre ladStashOps c sh := by
      dsimp only [ladStashOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set,
        BioRegs.get]
      rw [ha0, show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      refine ⟨⟨by omega, hal⟩, by simp [BioFifo.writable, hf1]; omega,
        (by
          rw [Vec4.get_set_of_ne _ (by decide)]
          simp [BioFifo.readable, hf3]),
        trivial, trivial, trivial⟩
    have hm_dec : (evalSLBlock ladStashOps c sh).1.regs.X12 = BitVec.ofNat 32 m := by
      rw [hsA2, ha2]
      exact bv32_dec m
    by_cases hm0 : m = 0
    · subst hm0
      cases r3 with
      | cons _ _ => cases hf3Len
      | nil =>
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 5 0x07be 0x07c8 1 ladStashOps .x12 .x0 (-10) 2 0x07be#32 0x07ca#32 false
          ladStash_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hsPc, hpc]; decide)
          (by dsimp only [ladBrCond]; change ((evalSLBlock ladStashOps c sh).1.regs.X12 != 0#32) =
            false
              rw [hm_dec]
              decide)
      exact ⟨c1, sh1, by simpa [stashX2LoopPCs, ladStashOps] using hex1, hld1, hfr1,
        (by
          rw [hsh1]
          exact hsIm),
        (by
          rw [hsh1]
          exact hsF0),
        (by
          rw [hsh1, hsF1, hf1, ha0]
          rfl),
        (by
          rw [hsh1]
          exact hsF2),
        (by
          rw [hsh1]
          exact hsF3),
        hnt1, hnp1, hpc1, (by
          rw [hc1]
          exact hsSp)⟩
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        lad_sl_branch 5 0x07be 0x07c8 1 ladStashOps .x12 .x0 (-10) 2 0x07be#32 0x07ca#32 true
          ladStash_dec (by decide) rfl rfl hld hnt hnp hpc hpre (by rw [hsPc, hpc]; decide)
          (by
            dsimp only [ladBrCond]
            change ((evalSLBlock ladStashOps c sh).1.regs.X12 != 0#32) = true
            rw [hm_dec, bne_iff_ne]
            exact bv32_ne_zero hmPos hmLt)
      have hs4 : (src + 4#32).toNat = src.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have him1 : sh1.imems = sh.imems := by
        rw [hsh1]
        exact hsIm
      obtain ⟨c2, sh2, hex2, hld2, hfr2, him2, hf02, hf12, hf22, hf32, hnt2, hnp2, hpc2, hsp2⟩ :=
        ih (src + 4#32) (f1pre ++ [(sh.imems.get 0).readWord (src.extractLsb' 2 10)]) r3 c1 sh1
          hmPos (by simp; omega) (by simp at hf3Len; omega) hld1 hnt1 hnp1 hpc1
          (by rw [hc1, hsA0, ha0]) (by rw [hc1, hm_dec]) (by omega) (by omega)
          (by rw [hsh1, hsF1, hf1, ha0]) (by rw [hsh1]; exact hsF3)
      exact ⟨c2, sh2,
        by simpa [stashX2LoopPCs, ladStashOps, List.append_assoc] using hex1.trans hex2,
        hld2, hfr1.trans hfr2, him2.trans him1,
        hf02.trans (by rw [hsh1]; exact hsF0),
        (by
          rw [hf12, him1]
          simp [readWords, List.append_assoc]),
        hf22.trans (by rw [hsh1]; exact hsF2), hf32, hnt2, hnp2, hpc2,
        hsp2.trans (by rw [hc1]; exact hsSp)⟩

private def ladBodyPart1PCs : List (BitVec 32) :=
  [0x0736#32, 0x0738#32, 0x073a#32] ++ feAddsubPCs ++
  [0x073c#32, 0x073e#32, 0x0740#32] ++ feAddsubPCs ++
  [0x0742#32, 0x0744#32, 0x0746#32, 0x0748#32] ++ feMulPCs ++
  [0x074a#32, 0x074c#32, 0x074e#32, 0x0750#32] ++ feMulPCs ++
  [0x0752#32, 0x0754#32, 0x0756#32] ++ feSqrPCs ++
  [0x0758#32, 0x075a#32, 0x075c#32] ++ feSqrPCs

private def ladBodyPart2PCs : List (BitVec 32) :=
  [0x075e#32, 0x0760#32, 0x0762#32] ++ feAddsubPCs ++
  [0x0764#32, 0x0766#32, 0x0768#32] ++ feSqrPCs ++
  [0x076a#32, 0x076c#32, 0x076e#32] ++ feSqrPCs ++
  [0x0770#32, 0x0772#32] ++ rotX1LoopPCs 4 ++
  [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32] ++ feMulPCs ++
  [0x078e#32, 0x0790#32, 0x0792#32] ++ feET2PCs ++
  [0x0794#32, 0x0796#32, 0x0798#32, 0x079a#32] ++ feMulPCs ++
  [0x079c#32, 0x079e#32, 0x07a0#32, 0x07a2#32] ++ feMulPCs

private def ladBodyPCs : List (BitVec 32) := ladBodyPart1PCs ++ ladBodyPart2PCs

private theorem lad_evalC (ck : BioCoreState) (shk : BioSharedState)
    (hs : ck.regs.X2 = 0x0f40#32) :
    ((evalSLBlock ladC1Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC1Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC1Ops ck shk).1.regs.X10 = 0x0fc0#32 ∧
      (evalSLBlock ladC1Ops ck shk).1.regs.X11 = 0x0f40#32 ∧
      (evalSLBlock ladC1Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC2Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC2Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC2Ops ck shk).1.regs.X10 = 0x0f80#32 ∧
      (evalSLBlock ladC2Ops ck shk).1.regs.X11 = 0x0f80#32 ∧
      (evalSLBlock ladC2Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC3Ops ck shk).1.pc = ck.pc + 6#32 ∧
      (evalSLBlock ladC3Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC3Ops ck shk).1.regs.X10 = 0x0f80#32 ∧
      (evalSLBlock ladC3Ops ck shk).1.regs.X11 = 0x0f80#32 ∧
      (evalSLBlock ladC3Ops ck shk).1.regs.X12 = 0x0fe0#32 ∧
      (evalSLBlock ladC3Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC4Ops ck shk).1.pc = ck.pc + 6#32 ∧
      (evalSLBlock ladC4Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC4Ops ck shk).1.regs.X10 = 0x0fa0#32 ∧
      (evalSLBlock ladC4Ops ck shk).1.regs.X11 = 0x0fc0#32 ∧
      (evalSLBlock ladC4Ops ck shk).1.regs.X12 = 0x0fa0#32 ∧
      (evalSLBlock ladC4Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC5Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC5Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC5Ops ck shk).1.regs.X10 = 0x0f40#32 ∧
      (evalSLBlock ladC5Ops ck shk).1.regs.X11 = 0x0fc0#32 ∧
      (evalSLBlock ladC5Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC6Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC6Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC6Ops ck shk).1.regs.X10 = 0x0f60#32 ∧
      (evalSLBlock ladC6Ops ck shk).1.regs.X11 = 0x0fe0#32 ∧
      (evalSLBlock ladC6Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC7Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC7Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC7Ops ck shk).1.regs.X10 = 0x0fc0#32 ∧
      (evalSLBlock ladC7Ops ck shk).1.regs.X11 = 0x0f80#32 ∧
      (evalSLBlock ladC7Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC8Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC8Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC8Ops ck shk).1.regs.X10 = 0x0f80#32 ∧
      (evalSLBlock ladC8Ops ck shk).1.regs.X11 = 0x0fc0#32 ∧
      (evalSLBlock ladC8Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC9Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC9Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC9Ops ck shk).1.regs.X10 = 0x0fe0#32 ∧
      (evalSLBlock ladC9Ops ck shk).1.regs.X11 = 0x0fe0#32 ∧
      (evalSLBlock ladC9Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladRotInitOps ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladRotInitOps ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladRotInitOps ck shk).1.regs.X11 = 0x0fc0#32 ∧
      (evalSLBlock ladRotInitOps ck shk).1.regs.X12 = 4#32 ∧
      (evalSLBlock ladRotInitOps ck shk).2 = shk) ∧
    ((evalSLBlock ladC10Ops ck shk).1.pc = ck.pc + 6#32 ∧
      (evalSLBlock ladC10Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC10Ops ck shk).1.regs.X10 = 0x0fa0#32 ∧
      (evalSLBlock ladC10Ops ck shk).1.regs.X11 = 0x0fc0#32 ∧
      (evalSLBlock ladC10Ops ck shk).1.regs.X12 = 0x0fe0#32 ∧
      (evalSLBlock ladC10Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC11Ops ck shk).1.pc = ck.pc + 4#32 ∧
      (evalSLBlock ladC11Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC11Ops ck shk).1.regs.X10 = 0x0fc0#32 ∧
      (evalSLBlock ladC11Ops ck shk).1.regs.X11 = 0x0f40#32 ∧
      (evalSLBlock ladC11Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC12Ops ck shk).1.pc = ck.pc + 6#32 ∧
      (evalSLBlock ladC12Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC12Ops ck shk).1.regs.X10 = 0x0f40#32 ∧
      (evalSLBlock ladC12Ops ck shk).1.regs.X11 = 0x0f60#32 ∧
      (evalSLBlock ladC12Ops ck shk).1.regs.X12 = 0x0f40#32 ∧
      (evalSLBlock ladC12Ops ck shk).2 = shk) ∧
    ((evalSLBlock ladC13Ops ck shk).1.pc = ck.pc + 6#32 ∧
      (evalSLBlock ladC13Ops ck shk).1.regs.X2 = 0x0f40#32 ∧
      (evalSLBlock ladC13Ops ck shk).1.regs.X10 = 0x0f60#32 ∧
      (evalSLBlock ladC13Ops ck shk).1.regs.X11 = 0x0fe0#32 ∧
      (evalSLBlock ladC13Ops ck shk).1.regs.X12 = 0x0fc0#32 ∧
      (evalSLBlock ladC13Ops ck shk).2 = shk) := by
  rcases ck with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at hs
  subst hs
  have h4 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := by bv_omega
  have h6 : pc0 + 2#32 + 2#32 + 2#32 = pc0 + 6#32 := by bv_omega
  dsimp only [ladC1Ops, ladC2Ops, ladC3Ops, ladC4Ops, ladC5Ops, ladC6Ops, ladC7Ops, ladC8Ops,
    ladC9Ops, ladRotInitOps, ladC10Ops, ladC11Ops, ladC12Ops, ladC13Ops, evalSLBlock, execMini,
    setSReg, getSReg, evalBinOp, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨⟨h4, rfl, by decide, by decide, rfl⟩, ⟨h4, rfl, by decide, by decide, rfl⟩,
    ⟨h6, rfl, by decide, by decide, by decide, rfl⟩,
    ⟨h6, rfl, by decide, by decide, by decide, rfl⟩,
    ⟨h4, rfl, by decide, by decide, rfl⟩, ⟨h4, rfl, by decide, by decide, rfl⟩,
    ⟨h4, rfl, by decide, by decide, rfl⟩, ⟨h4, rfl, by decide, by decide, rfl⟩,
    ⟨h4, rfl, by decide, by decide, rfl⟩, ⟨h4, rfl, by decide, by decide, rfl⟩,
    ⟨h6, rfl, by decide, by decide, by decide, rfl⟩, ⟨h4, rfl, by decide, by decide, rfl⟩,
    ⟨h6, rfl, by decide, by decide, by decide, rfl⟩,
    ⟨h6, rfl, by decide, by decide, by decide, rfl⟩⟩

private theorem lad_rwPresMul {im0 im1 : Imem} {out base : BitVec 32}
    (hag : ∀ idx : BitVec 10, (idx.toNat < (0x0f40 - 48) / 4 ∨ 0x0f40 / 4 ≤ idx.toNat) →
      (idx.toNat < out.toNat / 4 ∨ out.toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    (hlo : 0x0f40 ≤ base.toNat) (hhi : base.toNat + 32 ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hdisj : base.toNat + 32 ≤ out.toNat ∨ out.toNat + 32 ≤ base.toNat) :
    readWords im1 base 8 = readWords im0 base 8 := by
  have hgo : ∀ (n : Nat) (b : BitVec 32), 0x0f40 ≤ b.toNat → b.toNat + 4 * n ≤ 0x1000 →
      b.toNat % 4 = 0 → (b.toNat + 4 * n ≤ out.toNat ∨ out.toNat + 32 ≤ b.toNat) →
      readWords im1 b n = readWords im0 b n := by
    intro n
    induction n with
    | zero =>
      intros
      rfl
    | succ k ih =>
      intro b h1 h2 h3 h4
      have hidx : (b.extractLsb' 2 10).toNat = b.toNat / 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega
      have hw : im1.readWord (b.extractLsb' 2 10) = im0.readWord (b.extractLsb' 2 10) := by
        apply hag _ (Or.inr (by omega))
        rcases h4 with h | h
        · left
          omega
        · right
          omega
      have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      simp only [readWords, hw, ih (b + 4#32) (by omega) (by omega) (by omega) (by omega)]
  exact hgo 8 base hlo hhi hal hdisj

private theorem ladder_body_part1 {x2 z2 x3 z3 : Nat} {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0736#32) (hsp : c.regs.X2 = 0x0f40#32)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hx2 : limbs32Val (readWords (sh.imems.get 0) 0x0f40#32 8) % p25519 = x2 % p25519)
    (hz2 : limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8) % p25519 = z2 % p25519)
    (hx3 : limbs32Val (readWords (sh.imems.get 0) 0x0f80#32 8) % p25519 = x3 % p25519)
    (hz3 : limbs32Val (readWords (sh.imems.get 0) 0x0fa0#32 8) % p25519 = z3 % p25519) :
    ∃ c' sh',
      BioExecPCs ladBodyPart1PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ sh'.fifos.get 1 = sh.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x075e#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f40#32 8) % p25519 =
        feSqr (feAdd (x2 % p25519) (z2 % p25519)) % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) % p25519 =
        feSqr (feSub (x2 % p25519) (z2 % p25519)) % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f80#32 8) % p25519 =
        feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519)) % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fa0#32 8) % p25519 =
        feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)) % p25519 := by
  have evalC := lad_evalC
  have rwPresMul := @lad_rwPresMul
  -- 1. A = x2+z2 (0x0fc0), B = x2-z2 (0x0fe0)
  obtain ⟨e1pc, e1sp, e1a0, e1a1, e1sh⟩ := (evalC c sh hsp).1
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    lad_sl_call 2 0x0736 0x073a ladC1Ops (-1622) 2 0x073c#32 0x00e4#32 ladC1_dec
      (by decide) rfl rfl hload hnt hnp hpc ⟨trivial, trivial, trivial⟩ (by rw [e1pc, hpc]; decide)
  rw [e1sh] at hsh1a
  subst sh1a
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, hag1, hA1, hB1⟩ :=
    fe_addsub_spec (out := 0x0fc0#32) (inp := 0x0f40#32) hld1a hnt1a hnp1a hpc1a
      (by rw [hc1a]; exact e1a0) (by rw [hc1a]; exact e1a1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  have hpc1' : c1.pc = 0x073c#32 := by
    rw [hpc1, hra1a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f40#32 := by
    rw [hsp1, hc1a]
    exact e1sp
  have hA1' : limbs32Val (readWords (sh1.imems.get 0) 0x0fc0#32 8) % p25519 =
      feAdd (x2 % p25519) (z2 % p25519) % p25519 := by
    rw [hA1, show (0x0f40#32 : BitVec 32) + 32#32 = 0x0f60#32 from rfl,
      mod_add_eq hx2 hz2]
    simp [feAdd]
  have hB1' : limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) % p25519 =
      feSub (x2 % p25519) (z2 % p25519) % p25519 := by
    rw [show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl,
      show (0x0f40#32 : BitVec 32) + 32#32 = 0x0f60#32 from rfl] at hB1
    rw [mod_sub_eq_feSub hB1 hx2 hz2,
      Nat.mod_eq_of_lt (feSub_lt (Nat.mod_lt _ (by unfold p25519; omega))
        (Nat.mod_lt _ (by unfold p25519; omega)))]
  -- 2. C = x3+z3 (0x0f80), D = x3-z3 (0x0fa0)
  obtain ⟨e2pc, e2sp, e2a0, e2a1, e2sh⟩ := (evalC c1 sh1 hsp1').2.1
  obtain ⟨c2a, sh2a, hex2j, hld2a, _, hnt2a, hnp2a, hpc2a, hra2a, hc2a, hsh2a⟩ :=
    lad_sl_call 2 0x073c 0x0740 ladC2Ops (-1628) 2 0x0742#32 0x00e4#32 ladC2_dec
      (by decide) rfl rfl hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial,
        trivial⟩ (by rw [e2pc, hpc1']; decide)
  rw [e2sh] at hsh2a
  subst sh2a
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, _, hsp2, _, _, hag2, hC2, hD2⟩ :=
    fe_addsub_spec (out := 0x0f80#32) (inp := 0x0f80#32) hld2a hnt2a hnp2a hpc2a
      (by rw [hc2a]; exact e2a0) (by rw [hc2a]; exact e2a1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hpc2' : c2.pc = 0x0742#32 := by
    rw [hpc2, hra2a]
    decide
  have hsp2' : c2.regs.X2 = 0x0f40#32 := by
    rw [hsp2, hc2a]
    exact e2sp
  have hx3_1 : readWords (sh1.imems.get 0) 0x0f80#32 8 = readWords (sh.imems.get 0) 0x0f80#32 8 :=
    readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (by decide)
  have hz3_1 : readWords (sh1.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (by decide)
  have hC2' : limbs32Val (readWords (sh2.imems.get 0) 0x0f80#32 8) % p25519 =
      feAdd (x3 % p25519) (z3 % p25519) % p25519 := by
    rw [hC2, show (0x0f80#32 : BitVec 32) + 32#32 = 0x0fa0#32 from rfl, hx3_1, hz3_1,
      mod_add_eq hx3 hz3]
    simp [feAdd]
  have hD2' : limbs32Val (readWords (sh2.imems.get 0) 0x0fa0#32 8) % p25519 =
      feSub (x3 % p25519) (z3 % p25519) % p25519 := by
    rw [show (0x0f80#32 : BitVec 32) + 32#32 = 0x0fa0#32 from rfl, hx3_1, hz3_1] at hD2
    rw [mod_sub_eq_feSub hD2 hx3 hz3,
      Nat.mod_eq_of_lt (feSub_lt (Nat.mod_lt _ (by unfold p25519; omega))
        (Nat.mod_lt _ (by unfold p25519; omega)))]
  have hA2 : readWords (sh2.imems.get 0) 0x0fc0#32 8 = readWords (sh1.imems.get 0) 0x0fc0#32 8 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hB2 : readWords (sh2.imems.get 0) 0x0fe0#32 8 = readWords (sh1.imems.get 0) 0x0fe0#32 8 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  -- 3. CB = C * B -> 0x0f80
  obtain ⟨e3pc, e3sp, e3a0, e3a1, e3a2, e3sh⟩ := (evalC c2 sh2 hsp2').2.2.1
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    lad_sl_call 3 0x0742 0x0748 ladC3Ops 480 2 0x074a#32 0x0928#32 ladC3_dec
      (by decide) rfl rfl hld2 hnt2 hnp2 hpc2' ⟨trivial, trivial, trivial,
        trivial⟩ (by rw [e3pc, hpc2']; decide)
  rw [e3sh] at hsh3a
  subst sh3a
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3f1, h3f2, h3f3, hnt3, hnp3, hpc3, _, hsp3, hag3,
    hCB3⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := 0x0f80#32) (pa := 0x0f80#32) (pb := 0x0fe0#32)
      hld3a hnt3a hnp3a hpc3a (by rw [hc3a]; exact e3sp) (by rw [hc3a]; exact e3a0)
      (by rw [hc3a]; exact e3a1) (by rw [hc3a]; exact e3a2) (by rw [hfr2.1, hfr1.1, hf2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc3' : c3.pc = 0x074a#32 := by
    rw [hpc3, hra3a]
    decide
  have hCB3' : limbs32Val (readWords (sh3.imems.get 0) 0x0f80#32 8) % p25519 =
      feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519)) % p25519 := by
    rw [hCB3, hB2, mod_mul_eq hC2' hB1']
    simp [feMul]
  have hD3 : readWords (sh3.imems.get 0) 0x0fa0#32 8 = readWords (sh2.imems.get 0) 0x0fa0#32 8 :=
    rwPresMul hag3 (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hA3 : readWords (sh3.imems.get 0) 0x0fc0#32 8 = readWords (sh1.imems.get 0) 0x0fc0#32 8 := by
    rw [rwPresMul hag3 (by decide) (by decide) (by decide) (Or.inr (by decide)), hA2]
  have hB3 : readWords (sh3.imems.get 0) 0x0fe0#32 8 = readWords (sh1.imems.get 0) 0x0fe0#32 8 := by
    rw [rwPresMul hag3 (by decide) (by decide) (by decide) (Or.inr (by decide)), hB2]
  -- 4. DA = A * D -> 0x0fa0
  obtain ⟨e4pc, e4sp, e4a0, e4a1, e4a2, e4sh⟩ := (evalC c3 sh3 hsp3).2.2.2.1
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    lad_sl_call 3 0x074a 0x0750 ladC4Ops 472 2 0x0752#32 0x0928#32 ladC4_dec
      (by decide) rfl rfl hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial, trivial,
        trivial⟩ (by rw [e4pc, hpc3']; decide)
  rw [e4sh] at hsh4a
  subst sh4a
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, _, hsp4, hag4,
    hDA4⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := 0x0fa0#32) (pa := 0x0fc0#32) (pb := 0x0fa0#32)
      hld4a hnt4a hnp4a hpc4a (by rw [hc4a]; exact e4sp) (by rw [hc4a]; exact e4a0)
      (by rw [hc4a]; exact e4a1) (by rw [hc4a]; exact e4a2) h3f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc4' : c4.pc = 0x0752#32 := by
    rw [hpc4, hra4a]
    decide
  have hDA4' : limbs32Val (readWords (sh4.imems.get 0) 0x0fa0#32 8) % p25519 =
      feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)) % p25519 := by
    rw [hDA4, hA3, hD3, mod_mul_eq hA1' hD2', Nat.mul_comm]
    simp [feMul]
  have hCB4 : readWords (sh4.imems.get 0) 0x0f80#32 8 = readWords (sh3.imems.get 0) 0x0f80#32 8 :=
    rwPresMul hag4 (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hA4 : readWords (sh4.imems.get 0) 0x0fc0#32 8 = readWords (sh1.imems.get 0) 0x0fc0#32 8 := by
    rw [rwPresMul hag4 (by decide) (by decide) (by decide) (Or.inr (by decide)), hA3]
  have hB4 : readWords (sh4.imems.get 0) 0x0fe0#32 8 = readWords (sh1.imems.get 0) 0x0fe0#32 8 := by
    rw [rwPresMul hag4 (by decide) (by decide) (by decide) (Or.inr (by decide)), hB3]
  -- 5. AA = A^2 -> 0x0f40
  obtain ⟨e5pc, e5sp, e5a0, e5a1, e5sh⟩ := (evalC c4 sh4 hsp4).2.2.2.2.1
  obtain ⟨c5a, sh5a, hex5j, hld5a, _, hnt5a, hnp5a, hpc5a, hra5a, hc5a, hsh5a⟩ :=
    lad_sl_call 2 0x0752 0x0756 ladC5Ops (-1466) 2 0x0758#32 0x019c#32 ladC5_dec
      (by decide) rfl rfl hld4 hnt4 hnp4 hpc4' ⟨trivial, trivial,
        trivial⟩ (by rw [e5pc, hpc4']; decide)
  rw [e5sh] at hsh5a
  subst sh5a
  obtain ⟨c5, sh5, hex5, hld5, hfr5, h5f0, h5f1, h5f2, h5f3, hnt5, hnp5, hpc5, _, hsp5, hag5,
    hAA5⟩ :=
    fe_sqr_spec (sp := 0x0f40#32) (out := 0x0f40#32) (pa := 0x0fc0#32)
      hld5a hnt5a hnp5a hpc5a (by rw [hc5a]; exact e5sp) (by rw [hc5a]; exact e5a0)
      (by rw [hc5a]; exact e5a1) h4f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hpc5' : c5.pc = 0x0758#32 := by
    rw [hpc5, hra5a]
    decide
  have hAA5' : limbs32Val (readWords (sh5.imems.get 0) 0x0f40#32 8) % p25519 =
      feSqr (feAdd (x2 % p25519) (z2 % p25519)) % p25519 := by
    rw [hAA5, hA4, mod_mul_eq hA1' hA1']
    simp [feSqr]
  have hCB5 : readWords (sh5.imems.get 0) 0x0f80#32 8 = readWords (sh3.imems.get 0) 0x0f80#32 8 :=
    by
    rw [rwPresMul hag5 (by decide) (by decide) (by decide) (Or.inr (by decide)), hCB4]
  have hDA5 : readWords (sh5.imems.get 0) 0x0fa0#32 8 = readWords (sh4.imems.get 0) 0x0fa0#32 8 :=
    rwPresMul hag5 (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hB5 : readWords (sh5.imems.get 0) 0x0fe0#32 8 = readWords (sh1.imems.get 0) 0x0fe0#32 8 := by
    rw [rwPresMul hag5 (by decide) (by decide) (by decide) (Or.inr (by decide)), hB4]
  -- 6. BB = B^2 -> 0x0f60
  obtain ⟨e6pc, e6sp, e6a0, e6a1, e6sh⟩ := (evalC c5 sh5 hsp5).2.2.2.2.2.1
  obtain ⟨c6a, sh6a, hex6j, hld6a, _, hnt6a, hnp6a, hpc6a, hra6a, hc6a, hsh6a⟩ :=
    lad_sl_call 2 0x0758 0x075c ladC6Ops (-1472) 2 0x075e#32 0x019c#32 ladC6_dec
      (by decide) rfl rfl hld5 hnt5 hnp5 hpc5' ⟨trivial, trivial,
        trivial⟩ (by rw [e6pc, hpc5']; decide)
  rw [e6sh] at hsh6a
  subst sh6a
  obtain ⟨c6, sh6, hex6, hld6, hfr6, h6f0, h6f1, h6f2, h6f3, hnt6, hnp6, hpc6, _, hsp6, hag6,
    hBB6⟩ :=
    fe_sqr_spec (sp := 0x0f40#32) (out := 0x0f60#32) (pa := 0x0fe0#32)
      hld6a hnt6a hnp6a hpc6a (by rw [hc6a]; exact e6sp) (by rw [hc6a]; exact e6a0)
      (by rw [hc6a]; exact e6a1) h5f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hpc6' : c6.pc = 0x075e#32 := by
    rw [hpc6, hra6a]
    decide
  have hBB6' : limbs32Val (readWords (sh6.imems.get 0) 0x0f60#32 8) % p25519 =
      feSqr (feSub (x2 % p25519) (z2 % p25519)) % p25519 := by
    rw [hBB6, hB5, mod_mul_eq hB1' hB1']
    simp [feSqr]
  have hAA6 : readWords (sh6.imems.get 0) 0x0f40#32 8 = readWords (sh5.imems.get 0) 0x0f40#32 8 :=
    rwPresMul hag6 (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hCB6 : readWords (sh6.imems.get 0) 0x0f80#32 8 = readWords (sh3.imems.get 0) 0x0f80#32 8 :=
    by
    rw [rwPresMul hag6 (by decide) (by decide) (by decide) (Or.inr (by decide)), hCB5]
  have hDA6 : readWords (sh6.imems.get 0) 0x0fa0#32 8 = readWords (sh4.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [rwPresMul hag6 (by decide) (by decide) (by decide) (Or.inr (by decide)), hDA5]
  have hexP1 :=
    hex1j.trans hex1 |>.trans hex2j |>.trans hex2 |>.trans hex3j |>.trans hex3 |>.trans
      hex4j |>.trans hex4 |>.trans hex5j |>.trans hex5 |>.trans hex6j |>.trans hex6
  have hpcP1 : ((List.map (fun t => BitVec.ofNat 32 t.1) ladC1Ops ++ [0x073a#32]) ++ feAddsubPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC2Ops ++ [0x0740#32]) ++ feAddsubPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC3Ops ++ [0x0748#32]) ++ feMulPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC4Ops ++ [0x0750#32]) ++ feMulPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC5Ops ++ [0x0756#32]) ++ feSqrPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC6Ops ++ [0x075c#32]) ++ feSqrPCs) =
      ladBodyPart1PCs := by
    simp only [ladBodyPart1PCs, ladC1Ops, ladC2Ops, ladC3Ops, ladC4Ops, ladC5Ops, ladC6Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcP1] at hexP1
  refine ⟨c6, sh6, hexP1, hld6,
    hfr1.2.trans (hfr2.2.trans (hfr3.trans (hfr4.trans (hfr5.trans hfr6)))),
    by rw [h6f0, h5f0, h4f0, h3f0, hfr2.1, hfr1.1],
    by rw [h6f1, h5f1, h4f1, h3f1, hfr2.1, hfr1.1],
    h6f2,
    by rw [h6f3, h5f3, h4f3, h3f3, hfr2.1, hfr1.1],
    hnt6, hnp6, hpc6', hsp6,
    (by
      rw [hAA6]
      exact hAA5'),
    hBB6',
    (by
      rw [hCB6]
      exact hCB3'),
    (by
      rw [hDA6]
      exact hDA4')⟩

private theorem ladder_body_part2 {x1 x2 z2 x3 z3 : Nat} {x1Words : List (BitVec 32)}
    {c6 : BioCoreState} {sh6 : BioSharedState}
    (hld6 : x25519Loaded sh6) (hnt6 : c6.trapped = false) (hnp6 : c6.pendingWb = none)
    (hpc6' : c6.pc = 0x075e#32) (hsp6 : c6.regs.X2 = 0x0f40#32)
    (h6f2 : (sh6.fifos.get 2).entries = []) (h6f3 : (sh6.fifos.get 3).entries = x1Words)
    (hx1Len : x1Words.length = 8) (hx1Val : limbs32Val x1Words % p25519 = x1 % p25519)
    (hAA5' : limbs32Val (readWords (sh6.imems.get 0) 0x0f40#32 8) % p25519 =
      feSqr (feAdd (x2 % p25519) (z2 % p25519)) % p25519)
    (hBB6' : limbs32Val (readWords (sh6.imems.get 0) 0x0f60#32 8) % p25519 =
      feSqr (feSub (x2 % p25519) (z2 % p25519)) % p25519)
    (hCB3' : limbs32Val (readWords (sh6.imems.get 0) 0x0f80#32 8) % p25519 =
      feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519)) % p25519)
    (hDA4' : limbs32Val (readWords (sh6.imems.get 0) 0x0fa0#32 8) % p25519 =
      feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)) % p25519) :
    let (x2', z2', x3', z3') := ladderArith (x1 % p25519) (x2 % p25519) (z2 % p25519)
      (x3 % p25519) (z3 % p25519)
    ∃ c' sh',
      BioExecPCs ladBodyPart2PCs c6 sh6 c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh6 sh' ∧
      sh'.fifos.get 0 = sh6.fifos.get 0 ∧ sh'.fifos.get 1 = sh6.fifos.get 1 ∧
      (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = x1Words ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x07a4#32 ∧ c'.regs.X2 = 0x0f40#32 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f40#32 8) % p25519 = x2' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f60#32 8) % p25519 = z2' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0f80#32 8) % p25519 = x3' % p25519 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fa0#32 8) % p25519 = z3' % p25519 := by
  dsimp only [ladderArith]
  have evalC := lad_evalC
  have rwPresMul := @lad_rwPresMul
  have hAA6 : readWords (sh6.imems.get 0) 0x0f40#32 8 = readWords (sh6.imems.get 0) 0x0f40#32 8 :=
    rfl
  have hCB6 : readWords (sh6.imems.get 0) 0x0f80#32 8 = readWords (sh6.imems.get 0) 0x0f80#32 8 :=
    rfl
  have hDA6 : readWords (sh6.imems.get 0) 0x0fa0#32 8 = readWords (sh6.imems.get 0) 0x0fa0#32 8 :=
    rfl
  -- 7. S1 = CB+DA -> 0x0fc0, S2 = CB-DA -> 0x0fe0
  obtain ⟨e7pc, e7sp, e7a0, e7a1, e7sh⟩ := (evalC c6 sh6 hsp6).2.2.2.2.2.2.1
  obtain ⟨c7a, sh7a, hex7j, hld7a, _, hnt7a, hnp7a, hpc7a, hra7a, hc7a, hsh7a⟩ :=
    lad_sl_call 2 0x075e 0x0762 ladC7Ops (-1662) 2 0x0764#32 0x00e4#32 ladC7_dec
      (by decide) rfl rfl hld6 hnt6 hnp6 hpc6' ⟨trivial, trivial,
        trivial⟩ (by rw [e7pc, hpc6']; decide)
  rw [e7sh] at hsh7a
  subst sh7a
  obtain ⟨c7, sh7, hex7, hld7, hfr7, hnt7, hnp7, hpc7, _, hsp7, _, _, hag7, hS1_7, hS2_7⟩ :=
    fe_addsub_spec (out := 0x0fc0#32) (inp := 0x0f80#32) hld7a hnt7a hnp7a hpc7a
      (by rw [hc7a]; exact e7a0) (by rw [hc7a]; exact e7a1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  have hpc7' : c7.pc = 0x0764#32 := by
    rw [hpc7, hra7a]
    decide
  have hsp7' : c7.regs.X2 = 0x0f40#32 := by
    rw [hsp7, hc7a]
    exact e7sp
  have hS1_7' : limbs32Val (readWords (sh7.imems.get 0) 0x0fc0#32 8) % p25519 =
      feAdd (feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)))
        (feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519))) % p25519 :=
          by
    rw [hS1_7, show (0x0f80#32 : BitVec 32) + 32#32 = 0x0fa0#32 from rfl, hCB6, hDA6,
      mod_add_eq hCB3' hDA4', Nat.add_comm]
    simp [feAdd]
  have hAA7 : readWords (sh7.imems.get 0) 0x0f40#32 8 = readWords (sh6.imems.get 0) 0x0f40#32 8 :=
    readWords_eq_of_agreeOutside hag7 (by decide) (by decide) (by decide)
  have hBB7 : readWords (sh7.imems.get 0) 0x0f60#32 8 = readWords (sh6.imems.get 0) 0x0f60#32 8 :=
    readWords_eq_of_agreeOutside hag7 (by decide) (by decide) (by decide)
  -- 8. x3' = S1^2 -> 0x0f80
  obtain ⟨e8pc, e8sp, e8a0, e8a1, e8sh⟩ := (evalC c7 sh7 hsp7').2.2.2.2.2.2.2.1
  obtain ⟨c8a, sh8a, hex8j, hld8a, _, hnt8a, hnp8a, hpc8a, hra8a, hc8a, hsh8a⟩ :=
    lad_sl_call 2 0x0764 0x0768 ladC8Ops (-1484) 2 0x076a#32 0x019c#32 ladC8_dec
      (by decide) rfl rfl hld7 hnt7 hnp7 hpc7' ⟨trivial, trivial,
        trivial⟩ (by rw [e8pc, hpc7']; decide)
  rw [e8sh] at hsh8a
  subst sh8a
  obtain ⟨c8, sh8, hex8, hld8, hfr8, h8f0, h8f1, h8f2, h8f3, hnt8, hnp8, hpc8, _, hsp8, hag8,
    hx3_8⟩ :=
    fe_sqr_spec (sp := 0x0f40#32) (out := 0x0f80#32) (pa := 0x0fc0#32)
      hld8a hnt8a hnp8a hpc8a (by rw [hc8a]; exact e8sp) (by rw [hc8a]; exact e8a0)
      (by rw [hc8a]; exact e8a1) (by rw [hfr7.1, h6f2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hpc8' : c8.pc = 0x076a#32 := by
    rw [hpc8, hra8a]
    decide
  have hx3_8' : limbs32Val (readWords (sh8.imems.get 0) 0x0f80#32 8) % p25519 =
      feSqr (feAdd (feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)))
        (feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519)))) % p25519 :=
          by
    rw [hx3_8, mod_mul_eq hS1_7' hS1_7']
    simp [feSqr]
  have hAA8 : readWords (sh8.imems.get 0) 0x0f40#32 8 = readWords (sh6.imems.get 0) 0x0f40#32 8 :=
    by
    rw [rwPresMul hag8 (by decide) (by decide) (by decide) (Or.inl (by decide)), hAA7]
  have hBB8 : readWords (sh8.imems.get 0) 0x0f60#32 8 = readWords (sh6.imems.get 0) 0x0f60#32 8 :=
    by
    rw [rwPresMul hag8 (by decide) (by decide) (by decide) (Or.inl (by decide)), hBB7]
  have hS2_8 : readWords (sh8.imems.get 0) 0x0fe0#32 8 = readWords (sh7.imems.get 0) 0x0fe0#32 8 :=
    rwPresMul hag8 (by decide) (by decide) (by decide) (Or.inr (by decide))
  -- 9. S2^2 -> 0x0fe0
  obtain ⟨e9pc, e9sp, e9a0, e9a1, e9sh⟩ := (evalC c8 sh8 hsp8).2.2.2.2.2.2.2.2.1
  obtain ⟨c9a, sh9a, hex9j, hld9a, _, hnt9a, hnp9a, hpc9a, hra9a, hc9a, hsh9a⟩ :=
    lad_sl_call 2 0x076a 0x076e ladC9Ops (-1490) 2 0x0770#32 0x019c#32 ladC9_dec
      (by decide) rfl rfl hld8 hnt8 hnp8 hpc8' ⟨trivial, trivial,
        trivial⟩ (by rw [e9pc, hpc8']; decide)
  rw [e9sh] at hsh9a
  subst sh9a
  obtain ⟨c9, sh9, hex9, hld9, hfr9, h9f0, h9f1, h9f2, h9f3, hnt9, hnp9, hpc9, _, hsp9, hag9,
    hS2sq9⟩ :=
    fe_sqr_spec (sp := 0x0f40#32) (out := 0x0fe0#32) (pa := 0x0fe0#32)
      hld9a hnt9a hnp9a hpc9a (by rw [hc9a]; exact e9sp) (by rw [hc9a]; exact e9a0)
      (by rw [hc9a]; exact e9a1) h8f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hpc9' : c9.pc = 0x0770#32 := by
    rw [hpc9, hra9a]
    decide
  have hS2sq9' : limbs32Val (readWords (sh9.imems.get 0) 0x0fe0#32 8) % p25519 =
      feSqr (feSub (feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)))
        (feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519)))) % p25519 :=
          by
    rw [show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl,
      show (0x0f80#32 : BitVec 32) + 32#32 = 0x0fa0#32 from rfl, hCB6, hDA6] at hS2_7
    rw [hS2sq9, hS2_8, mod_sub_sq_comm hS2_7 hCB3' hDA4',
      Nat.mod_eq_of_lt (feMul_lt _ _), Nat.mod_eq_of_lt (feMul_lt _ _),
      Nat.mod_eq_of_lt (feSqr_lt _)]
  have hAA9 : readWords (sh9.imems.get 0) 0x0f40#32 8 = readWords (sh6.imems.get 0) 0x0f40#32 8 :=
    by
    rw [rwPresMul hag9 (by decide) (by decide) (by decide) (Or.inl (by decide)), hAA8]
  have hBB9 : readWords (sh9.imems.get 0) 0x0f60#32 8 = readWords (sh6.imems.get 0) 0x0f60#32 8 :=
    by
    rw [rwPresMul hag9 (by decide) (by decide) (by decide) (Or.inl (by decide)), hBB8]
  have hx3_9 : readWords (sh9.imems.get 0) 0x0f80#32 8 = readWords (sh8.imems.get 0) 0x0f80#32 8 :=
    rwPresMul hag9 (by decide) (by decide) (by decide) (Or.inl (by decide))
  -- 10. Rotate x1 from FIFO3 into 0x0fc0 and back into FIFO3
  obtain ⟨eRIpc, eRIsp, eRIa1, eRIa2, eRIsh⟩ := (evalC c9 sh9 hsp9).2.2.2.2.2.2.2.2.2.1
  obtain ⟨c9b, sh9b, hexRI, hld9b, _, hnt9b, hnp9b, hc9b, hsh9b⟩ :=
    lad_sl 2 0x0770 ladRotInitOps ladRotInit_dec hld9 hnt9 hnp9 hpc9' ⟨trivial, trivial, trivial⟩
  rw [eRIsh] at hsh9b
  subst sh9b
  have hf3_9 : (sh9.fifos.get 3).entries = x1Words ++ [] := by
    rw [h9f3, h8f3, hfr7.1, h6f3]
    simp
  obtain ⟨cR, shR, hexR, hldR, hfrR, hf3R, hfoR, hntR, hnpR, hpcR, hspR, hagR, hx1R⟩ :=
    rot_x1_loop_spec 4 0x0fc0#32 x1Words [] c9b sh9 (by decide) (by omega) (by decide)
      hld9b hnt9b hnp9b (by rw [hc9b, eRIpc, hpc9']; decide) (by rw [hc9b]; exact eRIa1)
      (by rw [hc9b]; exact eRIa2) (by decide) (by decide) (by decide) hf3_9
  rw [hc9b, eRIsp] at hspR
  have hAA_R : readWords (shR.imems.get 0) 0x0f40#32 8 = readWords (sh6.imems.get 0) 0x0f40#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hagR (by decide) (by decide) (by decide), hAA9]
  have hBB_R : readWords (shR.imems.get 0) 0x0f60#32 8 = readWords (sh6.imems.get 0) 0x0f60#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hagR (by decide) (by decide) (by decide), hBB9]
  have hx3_R : readWords (shR.imems.get 0) 0x0f80#32 8 = readWords (sh8.imems.get 0) 0x0f80#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hagR (by decide) (by decide) (by decide), hx3_9]
  have hS2sq_R : readWords (shR.imems.get 0) 0x0fe0#32 8 =
    readWords (sh9.imems.get 0) 0x0fe0#32 8 :=
    readWords_eq_of_agreeOutside hagR (by decide) (by decide) (by decide)
  -- 11. z3' = x1 * S2^2 -> 0x0fa0
  obtain ⟨e10pc, e10sp, e10a0, e10a1, e10a2, e10sh⟩ := (evalC cR shR hspR).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c10a, sh10a, hex10j, hld10a, _, hnt10a, hnp10a, hpc10a, hra10a, hc10a, hsh10a⟩ :=
    lad_sl_call 3 0x0786 0x078c ladC10Ops 412 2 0x078e#32 0x0928#32 ladC10_dec
      (by decide) rfl rfl hldR hntR hnpR hpcR ⟨trivial, trivial, trivial,
        trivial⟩ (by rw [e10pc, hpcR]; decide)
  rw [e10sh] at hsh10a
  subst sh10a
  obtain ⟨c10, sh10, hex10, hld10, hfr10, h10f0, h10f1, h10f2, h10f3, hnt10, hnp10, hpc10, _, hsp10,
    hag10, hz3_10⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := 0x0fa0#32) (pa := 0x0fc0#32) (pb := 0x0fe0#32)
      hld10a hnt10a hnp10a hpc10a (by rw [hc10a]; exact e10sp) (by rw [hc10a]; exact e10a0)
      (by rw [hc10a]; exact e10a1) (by rw [hc10a]; exact e10a2) (by rw [hfoR 2 (by decide), h9f2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc10' : c10.pc = 0x078e#32 := by
    rw [hpc10, hra10a]
    decide
  have hz3_10' : limbs32Val (readWords (sh10.imems.get 0) 0x0fa0#32 8) % p25519 =
      feMul (x1 % p25519) (feSqr (feSub
        (feMul (feSub (x3 % p25519) (z3 % p25519)) (feAdd (x2 % p25519) (z2 % p25519)))
        (feMul (feAdd (x3 % p25519) (z3 % p25519)) (feSub (x2 % p25519) (z2 % p25519))))) %
          p25519 := by
    rw [hz3_10, hx1R, hS2sq_R, mod_mul_eq hx1Val hS2sq9']
    simp [feMul]
  have hAA_10 : readWords (sh10.imems.get 0) 0x0f40#32 8 =
    readWords (sh6.imems.get 0) 0x0f40#32 8 := by
    rw [rwPresMul hag10 (by decide) (by decide) (by decide) (Or.inl (by decide)), hAA_R]
  have hBB_10 : readWords (sh10.imems.get 0) 0x0f60#32 8 =
    readWords (sh6.imems.get 0) 0x0f60#32 8 := by
    rw [rwPresMul hag10 (by decide) (by decide) (by decide) (Or.inl (by decide)), hBB_R]
  have hx3_10 : readWords (sh10.imems.get 0) 0x0f80#32 8 =
    readWords (sh8.imems.get 0) 0x0f80#32 8 := by
    rw [rwPresMul hag10 (by decide) (by decide) (by decide) (Or.inl (by decide)), hx3_R]
  -- 12. t2 = AA + 121665*E -> 0x0fc0, E = AA - BB -> 0x0fe0
  obtain ⟨e11pc, e11sp, e11a0, e11a1, e11sh⟩ := (evalC c10 sh10 hsp10).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c11a, sh11a, hex11j, hld11a, _, hnt11a, hnp11a, hpc11a, hra11a, hc11a, hsh11a⟩ :=
    lad_sl_call 2 0x078e 0x0792 ladC11Ops (-1878) 2 0x0794#32 0x003c#32 ladC11_dec
      (by decide) rfl rfl hld10 hnt10 hnp10 hpc10' ⟨trivial, trivial,
        trivial⟩ (by rw [e11pc, hpc10']; decide)
  rw [e11sh] at hsh11a
  subst sh11a
  obtain ⟨c11, sh11, hex11, hld11, hfr11, hnt11, hnp11, hpc11, _, hsp11, _, _, hag11, hE11,
    hT2_11⟩ :=
    fe_e_t2_spec (out := 0x0fc0#32) (inp := 0x0f40#32) hld11a hnt11a hnp11a hpc11a
      (by rw [hc11a]; exact e11a0) (by rw [hc11a]; exact e11a1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  have hpc11' : c11.pc = 0x0794#32 := by
    rw [hpc11, hra11a]
    decide
  have hsp11' : c11.regs.X2 = 0x0f40#32 := by
    rw [hsp11, hc11a]
    exact e11sp
  have hE11' : limbs32Val (readWords (sh11.imems.get 0) 0x0fe0#32 8) % p25519 =
      feSub (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
        (feSqr (feSub (x2 % p25519) (z2 % p25519))) % p25519 := by
    rw [show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl,
      show (0x0f40#32 : BitVec 32) + 32#32 = 0x0f60#32 from rfl, hAA_10, hBB_10] at hE11
    rw [mod_sub_eq_feSub hE11 hAA5' hBB6',
      Nat.mod_eq_of_lt (feSqr_lt _), Nat.mod_eq_of_lt (feSqr_lt _),
      Nat.mod_eq_of_lt (feSub_lt (feSqr_lt _) (feSqr_lt _))]
  have hT2_11' : limbs32Val (readWords (sh11.imems.get 0) 0x0fc0#32 8) % p25519 =
      feAdd (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
        (feMulA24 (feSub (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
          (feSqr (feSub (x2 % p25519) (z2 % p25519))))) % p25519 := by
    rw [show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl, hAA_10] at hT2_11
    rw [hT2_11, mod_add_eq hAA5' (mod_mul_eq (a := 121665) (a' := 121665) rfl hE11'),
      Nat.mul_comm 121665]
    simp [feAdd, feMulA24, a24]
  have hAA_11 : readWords (sh11.imems.get 0) 0x0f40#32 8 =
    readWords (sh6.imems.get 0) 0x0f40#32 8 := by
    rw [readWords_eq_of_agreeOutside hag11 (by decide) (by decide) (by decide), hAA_10]
  have hBB_11 : readWords (sh11.imems.get 0) 0x0f60#32 8 =
    readWords (sh6.imems.get 0) 0x0f60#32 8 := by
    rw [readWords_eq_of_agreeOutside hag11 (by decide) (by decide) (by decide), hBB_10]
  have hx3_11 : readWords (sh11.imems.get 0) 0x0f80#32 8 =
    readWords (sh8.imems.get 0) 0x0f80#32 8 := by
    rw [readWords_eq_of_agreeOutside hag11 (by decide) (by decide) (by decide), hx3_10]
  have hz3_11 : readWords (sh11.imems.get 0) 0x0fa0#32 8 =
    readWords (sh10.imems.get 0) 0x0fa0#32 8 :=
    readWords_eq_of_agreeOutside hag11 (by decide) (by decide) (by decide)
  -- 13. x2' = BB * AA -> 0x0f40
  obtain ⟨e12pc, e12sp, e12a0, e12a1, e12a2,
    e12sh⟩ := (evalC c11 sh11 hsp11').2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c12a, sh12a, hex12j, hld12a, _, hnt12a, hnp12a, hpc12a, hra12a, hc12a, hsh12a⟩ :=
    lad_sl_call 3 0x0794 0x079a ladC12Ops 398 2 0x079c#32 0x0928#32 ladC12_dec
      (by decide) rfl rfl hld11 hnt11 hnp11 hpc11' ⟨trivial, trivial, trivial,
        trivial⟩ (by rw [e12pc, hpc11']; decide)
  rw [e12sh] at hsh12a
  subst sh12a
  obtain ⟨c12, sh12, hex12, hld12, hfr12, h12f0, h12f1, h12f2, h12f3, hnt12, hnp12, hpc12, _, hsp12,
    hag12, hx2_12⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := 0x0f40#32) (pa := 0x0f60#32) (pb := 0x0f40#32)
      hld12a hnt12a hnp12a hpc12a (by rw [hc12a]; exact e12sp) (by rw [hc12a]; exact e12a0)
      (by rw [hc12a]; exact e12a1) (by rw [hc12a]; exact e12a2) (by rw [hfr11.1, h10f2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc12' : c12.pc = 0x079c#32 := by
    rw [hpc12, hra12a]
    decide
  have hx2_12' : limbs32Val (readWords (sh12.imems.get 0) 0x0f40#32 8) % p25519 =
      feMul (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
        (feSqr (feSub (x2 % p25519) (z2 % p25519))) % p25519 := by
    rw [hx2_12, hBB_11, hAA_11, mod_mul_eq hBB6' hAA5', Nat.mul_comm]
    simp [feMul]
  have hx3_12 : readWords (sh12.imems.get 0) 0x0f80#32 8 =
    readWords (sh8.imems.get 0) 0x0f80#32 8 := by
    rw [rwPresMul hag12 (by decide) (by decide) (by decide) (Or.inr (by decide)), hx3_11]
  have hz3_12 : readWords (sh12.imems.get 0) 0x0fa0#32 8 =
    readWords (sh10.imems.get 0) 0x0fa0#32 8 := by
    rw [rwPresMul hag12 (by decide) (by decide) (by decide) (Or.inr (by decide)), hz3_11]
  have hT2_12 : readWords (sh12.imems.get 0) 0x0fc0#32 8 =
    readWords (sh11.imems.get 0) 0x0fc0#32 8 :=
    rwPresMul hag12 (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hE12 : readWords (sh12.imems.get 0) 0x0fe0#32 8 = readWords (sh11.imems.get 0) 0x0fe0#32 8 :=
    rwPresMul hag12 (by decide) (by decide) (by decide) (Or.inr (by decide))
  -- 14. z2' = E * t2 -> 0x0f60
  obtain ⟨e13pc, e13sp, e13a0, e13a1, e13a2,
    e13sh⟩ := (evalC c12 sh12 hsp12).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨c13a, sh13a, hex13j, hld13a, _, hnt13a, hnp13a, hpc13a, hra13a, hc13a, hsh13a⟩ :=
    lad_sl_call 3 0x079c 0x07a2 ladC13Ops 390 2 0x07a4#32 0x0928#32 ladC13_dec
      (by decide) rfl rfl hld12 hnt12 hnp12 hpc12' ⟨trivial, trivial, trivial,
        trivial⟩ (by rw [e13pc, hpc12']; decide)
  rw [e13sh] at hsh13a
  subst sh13a
  obtain ⟨c13, sh13, hex13, hld13, hfr13, h13f0, h13f1, h13f2, h13f3, hnt13, hnp13, hpc13, _, hsp13,
    hag13, hz2_13⟩ :=
    fe_mul_spec (sp := 0x0f40#32) (out := 0x0f60#32) (pa := 0x0fe0#32) (pb := 0x0fc0#32)
      hld13a hnt13a hnp13a hpc13a (by rw [hc13a]; exact e13sp) (by rw [hc13a]; exact e13a0)
      (by rw [hc13a]; exact e13a1) (by rw [hc13a]; exact e13a2) h12f2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc13' : c13.pc = 0x07a4#32 := by
    rw [hpc13, hra13a]
    decide
  have hz2_13' : limbs32Val (readWords (sh13.imems.get 0) 0x0f60#32 8) % p25519 =
      feMul (feSub (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
        (feSqr (feSub (x2 % p25519) (z2 % p25519))))
        (feAdd (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
          (feMulA24 (feSub (feSqr (feAdd (x2 % p25519) (z2 % p25519)))
            (feSqr (feSub (x2 % p25519) (z2 % p25519)))))) % p25519 := by
    rw [hz2_13, hE12, hT2_12, mod_mul_eq hE11' hT2_11']
    simp [feMul]
  have hexAll :=
    hex7j.trans hex7 |>.trans hex8j |>.trans hex8 |>.trans hex9j |>.trans hex9 |>.trans
      hexRI |>.trans hexR |>.trans hex10j |>.trans hex10 |>.trans hex11j |>.trans hex11 |>.trans
      hex12j |>.trans hex12 |>.trans hex13j |>.trans hex13
  have hpcList : ((List.map (fun t => BitVec.ofNat 32 t.1) ladC7Ops ++ [0x0762#32]) ++
    feAddsubPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC8Ops ++ [0x0768#32]) ++ feSqrPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC9Ops ++ [0x076e#32]) ++ feSqrPCs ++
      List.map (fun t => BitVec.ofNat 32 t.1) ladRotInitOps ++ rotX1LoopPCs 4 ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC10Ops ++ [0x078c#32]) ++ feMulPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC11Ops ++ [0x0792#32]) ++ feET2PCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC12Ops ++ [0x079a#32]) ++ feMulPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC13Ops ++ [0x07a2#32]) ++ feMulPCs) =
      ladBodyPart2PCs := by
    simp only [ladBodyPart2PCs, ladC7Ops, ladC8Ops, ladC9Ops, ladRotInitOps, ladC10Ops, ladC11Ops,
      ladC12Ops, ladC13Ops, List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  refine ⟨c13, sh13, hexAll, hld13,
    hfr7.2.trans (hfr8.trans (hfr9.trans (hfrR.trans (hfr10.trans (hfr11.2.trans
      (hfr12.trans hfr13)))))),
    by rw [h13f0, h12f0, hfr11.1, h10f0, hfoR 0 (by decide), h9f0, h8f0, hfr7.1],
    by rw [h13f1, h12f1, hfr11.1, h10f1, hfoR 1 (by decide), h9f1, h8f1, hfr7.1],
    h13f2,
    (by
      rw [h13f3, h12f3, hfr11.1, h10f3, hf3R]
      simp),
    hnt13, hnp13, hpc13', hsp13,
    (by
      rw [rwPresMul hag13 (by decide) (by decide) (by decide) (Or.inl (by decide))]
      exact hx2_12'),
    hz2_13',
    (by
      rw [rwPresMul hag13 (by decide) (by decide) (by decide) (Or.inr (by decide)), hx3_12]
      exact hx3_8'),
    (by
      rw [rwPresMul hag13 (by decide) (by decide) (by decide) (Or.inr (by decide)), hz3_12]
      exact hz3_10')⟩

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
  obtain ⟨c1, sh1, hex1, hld1, hfr1, h1f0, h1f1, h1f2, h1f3, hnt1, hnp1, hpc1, hsp1,
      hAA, hBB, hCB, hDA⟩ :=
    ladder_body_part1 hload hnt hnp hpc hsp hf2 hx2 hz2 hx3 hz3
  obtain ⟨c2, sh2, hex2, hld2, hfr2, h2f0, h2f1, h2f2, h2f3, hnt2, hnp2, hpc2, hsp2,
      hx2', hz2', hx3', hz3'⟩ :=
    ladder_body_part2 hld1 hnt1 hnp1 hpc1 hsp1 h1f2 (by rw [h1f3, hf3]) hx1Len hx1Val
      hAA hBB hCB hDA
  exact ⟨c2, sh2, hex1.trans hex2, hld2, hfr1.trans hfr2, h2f0.trans h1f0, h2f1.trans h1f1,
    h2f2, h2f3, hnt2, hnp2, hpc2, hsp2, hx2', hz2', hx3', hz3'⟩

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

private theorem cswap_readWords_split {im0 im1 : Imem} {sw : BitVec 32}
    (hp : readWords im1 0x0f40#32 16 =
      if sw = 0#32 then readWords im0 0x0f40#32 16 else readWords im0 0x0f80#32 16)
    (hq : readWords im1 0x0f80#32 16 =
      if sw = 0#32 then readWords im0 0x0f80#32 16 else readWords im0 0x0f40#32 16) :
    readWords im1 0x0f40#32 8 =
      (if sw = 0#32 then readWords im0 0x0f40#32 8 else readWords im0 0x0f80#32 8) ∧
    readWords im1 0x0f60#32 8 =
      (if sw = 0#32 then readWords im0 0x0f60#32 8 else readWords im0 0x0fa0#32 8) ∧
    readWords im1 0x0f80#32 8 =
      (if sw = 0#32 then readWords im0 0x0f80#32 8 else readWords im0 0x0f40#32 8) ∧
    readWords im1 0x0fa0#32 8 =
      (if sw = 0#32 then readWords im0 0x0fa0#32 8 else readWords im0 0x0f60#32 8) := by
  have hs : ∀ (im : Imem) (b b' : BitVec 32), b' = b + 32#32 → b.toNat + 64 ≤ 0x1000 →
      (readWords im b 16).take 8 = readWords im b 8 ∧
        (readWords im b 16).drop 8 = readWords im b' 8 := by
    intro im b b' hb hhi
    have happ := readWords_append im b 8 8 hhi
    rw [happ, ← hb]
    exact ⟨by rw [List.take_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        List.take_of_length_le (Nat.le_of_eq (readWords_length _ _ _))],
      by rw [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq (readWords_length _ _ _)), List.nil_append]⟩
  have h1 := hs im1 0x0f40#32 0x0f60#32 rfl (by decide)
  have h2 := hs im1 0x0f80#32 0x0fa0#32 rfl (by decide)
  have h3 := hs im0 0x0f40#32 0x0f60#32 rfl (by decide)
  have h4 := hs im0 0x0f80#32 0x0fa0#32 rfl (by decide)
  by_cases hsw : sw = 0#32 <;> simp only [hsw, ↓reduceIte] at hp hq ⊢
  · exact ⟨by rw [← h1.1, hp, h3.1], by rw [← h1.2, hp, h3.2],
           by rw [← h2.1, hq, h4.1], by rw [← h2.2, hq, h4.2]⟩
  · exact ⟨by rw [← h1.1, hp, h4.1], by rw [← h1.2, hp, h4.2],
           by rw [← h2.1, hq, h3.1], by rw [← h2.2, hq, h3.2]⟩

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
  have hkw : kw = kWordFor kNat cnt := hkwEq hc0
  subst hkw
  have hktBit : (kWordFor kNat cnt).ushiftRight 31 = BitVec.ofNat 32 kt := kWordFor_bit
  have hktB : kt = 0 ∨ kt = 1 := by omega
  have hswXor : BitVec.ofNat 32 st.swap ^^^ BitVec.ofNat 32 kt =
      BitVec.ofNat 32 (if st.swap = kt then 0 else 1) := by
    rcases hswB with h | h <;> rcases hktB with k | k <;> rw [h, k] <;> decide
  have hcntDec : BitVec.ofNat 32 cnt + (Int64.toBitVec (-1)).setWidth 32 =
    BitVec.ofNat 32 (cnt - 1) := by
    have h : cnt = (cnt - 1) + 1 := by omega
    rw [show BitVec.ofNat 32 cnt = BitVec.ofNat 32 ((cnt - 1) + 1) by rw [← h]]
    exact bv32_dec (cnt - 1)
  have hand31 : BitVec.ofNat 32 (cnt - 1) &&& (Int64.toBitVec 31).setWidth 32 =
      BitVec.ofNat 32 ((cnt - 1) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((Int64.toBitVec 31).setWidth 32).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod _ 5]
    omega
  -- 1. Execute 0x0710..0x0720 (7 insns)
  have evalHead : ∀ (ck : BioCoreState) (shk : BioSharedState),
      ck.pc = 0x0710#32 → ck.regs.X2 = 0x0f40#32 → ck.regs.X15 = BitVec.ofNat 32 cnt →
      (shk.fifos.get 0).entries = [kWordFor kNat cnt, BitVec.ofNat 32 st.swap] →
      let r := evalSLBlock ladHeadOps ck shk
      r.1.pc = 0x0724#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧
      r.1.regs.X11 = BitVec.ofNat 32 ((cnt - 1) % 32) ∧
      r.1.regs.X12 = BitVec.ofNat 32 (if st.swap = kt then 0 else 1) ∧
      r.1.regs.X13 = BitVec.ofNat 32 kt ∧
      r.1.regs.X14 = kWordFor kNat cnt <<< 1 ∧
      r.1.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
      r.2.imems = shk.imems ∧ (r.2.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = shk.fifos.get fid) := by
    intro ck shk h1 h2 h3 h4
    rcases ck with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    dsimp only [ladHeadOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    simp only [BioFifo.pop, Vec4.get_set_same, h4, show (Int64.toBitVec 31).toNat = 31 from rfl,
      show (Int64.toBitVec 1).toNat = 1 from rfl, hktBit, hswXor, hcntDec, hand31]
    refine ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun fid hne => ?_⟩
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]
  have hpreH : SLBlockPre ladHeadOps c sh := by
    dsimp only [ladHeadOps, SLBlockPre, MiniPre, execMini]
    simp only [BioFifo.readable, BioFifo.pop, Vec4.get_set_same, hf0]
    exact ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hHpc, hHsp, hHa1, hHa2, hHa3, hHa4, hHa5, hHim, hHf0,
    hHfo⟩ := evalHead c sh hpc hsp ha5 hf0
  -- 2. Branch at 0x0724/0x0726/0x0728 to select next k_word into x14 (reach 0x072a)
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
      cP.regs.X12 = BitVec.ofNat 32 (if st.swap = kt then 0 else 1) ∧
      cP.regs.X13 = BitVec.ofNat 32 kt ∧ cP.regs.X14 = kwNext ∧
      cP.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
      (0 < cnt - 1 → kwNext = kWordFor kNat (cnt - 1)) := by
    by_cases hmod : (cnt - 1) % 32 = 0
    · by_cases hc1 : cnt = 1
      · subst hc1
        obtain ⟨cP, shP, hexP, hldP, hfrP, hntP, hnpP, hpcP, hcP, hshP⟩ :=
          lad_sl_branch 7 0x0710 0x0724 1 ladHeadOps .x11 .x0 6 2 0x072a#32 0x0726#32 false
            ladHead_dec (by decide) rfl rfl hld hnt hnp hpc hpreH hHpc
            (by dsimp only [ladBrCond]; change ((evalSLBlock ladHeadOps c sh).1.regs.X11 != 0#32) =
              false
                rw [hHa1]
                decide)
        have hB2 := bioExecPCs_branch_tgt (c := cP) (sh :=
          shP) 0x0726 0 .x15 .x0 4 2 0x072a#32 0x0728#32
          (by decide) rfl rfl hldP hntP hnpP hpcP
        have htk2 : (getSReg cP .x15 == getSReg cP .x0) = true := by
          simp only [getSReg, BioRegs.get, hcP, hHa5]
          decide
        simp only [htk2, ↓reduceIte] at hB2
        exact ⟨{ cP with pc := 0x072a#32 }, shP, kWordFor kNat 1 <<< 1,
          by simpa [ladHeadOps, List.append_assoc] using hexP.trans hB2,
          hldP, hfrP, (by
            rw [hshP]
            exact hHim),
          (by
            rw [hshP]
            exact hHf0),
          (by
            rw [hshP, hHfo 1 (by decide), hf1]
            rfl),
          by rw [hshP, hHfo 2 (by decide), hf2], by rw [hshP, hHfo 3 (by decide), hf3],
          hntP, hnpP, rfl, (by
            rw [hcP]
            exact hHsp),
          (by
            rw [hcP]
            exact hHa2),
          (by
            rw [hcP]
            exact hHa3),
          (by
            rw [hcP]
            exact hHa4),
          (by
            rw [hcP]
            exact hHa5),
          fun h => by omega⟩
      · have hgt1 : 1 < cnt := by omega
        obtain ⟨cP0, shP0, hexP0, hldP0, hfrP0, hntP0, hnpP0, hpcP0, hcP0, hshP0⟩ :=
          lad_sl_branch 7 0x0710 0x0724 1 ladHeadOps .x11 .x0 6 2 0x072a#32 0x0726#32 false
            ladHead_dec (by decide) rfl rfl hld hnt hnp hpc hpreH hHpc
            (by dsimp only [ladBrCond]; change ((evalSLBlock ladHeadOps c sh).1.regs.X11 != 0#32) =
              false
                rw [hHa1, hmod]
                decide)
        have hB2 := bioExecPCs_branch_tgt (c := cP0) (sh :=
          shP0) 0x0726 0 .x15 .x0 4 2 0x072a#32 0x0728#32
          (by decide) rfl rfl hldP0 hntP0 hnpP0 hpcP0
        have htk2 : (getSReg cP0 .x15 == getSReg cP0 .x0) = false := by
          simp only [getSReg, BioRegs.get, hcP0, hHa5, beq_eq_false_iff_ne]
          exact bv32_ne_zero (by omega) (by omega)
        simp only [htk2, Bool.false_eq_true, ↓reduceIte] at hB2
        let cP1 : BioCoreState := { cP0 with pc := 0x0728#32 }
        have hf1_0 : (shP0.fifos.get 1).entries =
            kWordFor kNat (cnt - 1) :: kFifo1For kNat (cnt - 1) startCyc := by
          rw [hshP0, hHfo 1 (by decide), hf1]
          exact kFifo1_pop_step startCyc hgt1 hmod
        have hprePop : SLBlockPre ladPopKOps cP1 shP0 := by
          dsimp only [ladPopKOps, SLBlockPre, MiniPre, execMini]
          simp only [BioFifo.readable, hf1_0]
          exact ⟨rfl, trivial⟩
        obtain ⟨cP, shP, hexPop, hldP, hfrP, hntP, hnpP, hcP, hshP⟩ :=
          lad_sl (c := cP1) 1 0x0728 ladPopKOps ladPopK_dec hldP0 hntP0 hnpP0 rfl hprePop
        have hbr : (if (cnt - 1) % 32 != 0 then [0x0724#32]
            else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
            else [0x0724#32, 0x0726#32, 0x0728#32]) = [0x0724#32, 0x0726#32, 0x0728#32] := by
          simp [hmod, show cnt - 1 ≠ 0 by omega]
        refine ⟨cP, shP, kWordFor kNat (cnt - 1), ?_, hldP, hfrP0.trans hfrP,
          (by
            rw [hshP]
            dsimp only [ladPopKOps, evalSLBlock, execMini]
            rw [hshP0]
            exact hHim),
          (by
            rw [hshP]
            dsimp only [ladPopKOps, evalSLBlock, execMini]
            rw [Vec4.get_set_of_ne _ (by decide), hshP0]
            exact hHf0),
          (by
            rw [hshP]
            dsimp only [ladPopKOps, evalSLBlock, execMini]
            simp only [BioFifo.pop, Vec4.get_set_same, hf1_0]),
          (by
            rw [hshP]
            dsimp only [ladPopKOps, evalSLBlock, execMini]
            rw [Vec4.get_set_of_ne _ (by decide), hshP0, hHfo 2 (by decide), hf2]),
          (by
            rw [hshP]
            dsimp only [ladPopKOps, evalSLBlock, execMini]
            rw [Vec4.get_set_of_ne _ (by decide), hshP0, hHfo 3 (by decide), hf3]),
          hntP, hnpP,
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg]
            decide),
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg, BioRegs.set]
            rw [hcP0]
            exact hHsp),
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg, BioRegs.set]
            rw [hcP0]
            exact hHa2),
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg, BioRegs.set]
            rw [hcP0]
            exact hHa3),
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg, BioRegs.set]
            simp only [BioFifo.pop, hf1_0]),
          (by
            rw [hcP]
            dsimp only [cP1, ladPopKOps, evalSLBlock, execMini, setSReg, BioRegs.set]
            rw [hcP0]
            exact hHa5),
          fun _ => rfl⟩
        rw [hbr]
        simpa [ladHeadOps, ladPopKOps, List.append_assoc] using (hexP0.trans hB2).trans hexPop
    · have hgt1 : 1 < cnt := by omega
      obtain ⟨cP, shP, hexP, hldP, hfrP, hntP, hnpP, hpcP, hcP, hshP⟩ :=
        lad_sl_branch 7 0x0710 0x0724 1 ladHeadOps .x11 .x0 6 2 0x072a#32 0x0726#32 true
          ladHead_dec (by decide) rfl rfl hld hnt hnp hpc hpreH hHpc
          (by
            dsimp only [ladBrCond]
            change ((evalSLBlock ladHeadOps c sh).1.regs.X11 != 0#32) = true
            rw [hHa1, bne_iff_ne]
            exact bv32_ne_zero (by omega) (by omega))
      have hbr : (if (cnt - 1) % 32 != 0 then [0x0724#32]
          else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
          else [0x0724#32, 0x0726#32, 0x0728#32]) = [0x0724#32] := by simp [hmod]
      refine ⟨cP, shP, kWordFor kNat (cnt - 1), ?_, hldP, hfrP,
        (by
          rw [hshP]
          exact hHim),
        (by
          rw [hshP]
          exact hHf0),
        (by
          rw [hshP, hHfo 1 (by decide), hf1]
          exact kFifo1_keep_step startCyc hgt1 hmod),
        by rw [hshP, hHfo 2 (by decide), hf2], by rw [hshP, hHfo 3 (by decide), hf3],
        hntP, hnpP, hpcP, (by
          rw [hcP]
          exact hHsp),
        (by
          rw [hcP]
          exact hHa2),
        (by
          rw [hcP]
          exact hHa3),
        (by
          rw [hcP, hHa4]
          exact kWordFor_shift hgt1 hmod),
        (by
          rw [hcP]
          exact hHa5),
        fun _ => rfl⟩
      rw [hbr]
      simpa [ladHeadOps, List.append_assoc] using hexP
  obtain ⟨cP, shP, kwNext, hexP, hldP, hfrP, himP, hf0P, hf1P, hf2P, hf3P, hntP, hnpP, hpcP,
      hspP, ha2P, ha3P, ha4P, ha5P, hkwNext⟩ := hpopStep
  -- 3. 0x072a..0x0734: push [cnt-1, kwNext, kt] -> FIFO0; fe_cswap_xz(0x0f40, 0x0f80, swap^kt)
  have hpreC0 : SLBlockPre ladC0Ops cP shP := by
    dsimp only [ladC0Ops, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
    simp only [BioFifo.writable, BioFifo.push, bioFifoDepth, Vec4.get_set_same, hf0P]
    exact ⟨by decide, by simp, by simp, trivial, trivial, trivial⟩
  have evalC0 : let r := evalSLBlock ladC0Ops cP shP
      r.1.pc = 0x0734#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f40#32 ∧
      r.1.regs.X11 = 0x0f80#32 ∧ r.1.regs.X12 = cP.regs.X12 ∧ r.2.imems = shP.imems ∧
      (r.2.fifos.get 0).entries = [BitVec.ofNat 32 (cnt - 1), kwNext, BitVec.ofNat 32 kt] ∧
      (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = shP.fifos.get fid) := by
    rcases cP with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcP hspP ha3P ha4P ha5P
    subst hpcP hspP ha3P ha4P ha5P
    dsimp only [ladC0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    refine ⟨by decide, rfl, by decide, by decide, rfl, rfl, ?_, ?_⟩
    · simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf0P]
      simp
    · intro fid hne
      rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne),
        Vec4.get_set_of_ne _ (Ne.symm hne)]
  obtain ⟨e0pc, e0sp, e0a0, e0a1, e0a2, e0im, e0f0, e0fo⟩ := evalC0
  obtain ⟨c0a, sh0a, hex0j, hld0a, hfr0a, hnt0a, hnp0a, hpc0a, hra0a, hc0a, hsh0a⟩ :=
    lad_sl_call 5 0x072a 0x0734 ladC0Ops (-1838) 2 0x0736#32 0x0006#32 ladC0_dec
      (by decide) rfl rfl hldP hntP hnpP hpcP hpreC0 e0pc
  let sw : Nat := if st.swap = kt then 0 else 1
  have hswV : c0a.regs.X12 = BitVec.ofNat 32 sw := by
    rw [hc0a]
    exact (setSReg_x1_regs _ _).2.2.2.trans (e0a2.trans ha2P)
  have hsw01 : BitVec.ofNat 32 sw = 0#32 ∨ BitVec.ofNat 32 sw = 1#32 := by
    dsimp only [sw]
    split
    · left
      rfl
    · right
      rfl
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, _, hp1, hq1⟩ :=
    fe_cswap_xz_spec (p := 0x0f40#32) (q := 0x0f80#32) (swap := BitVec.ofNat 32 sw)
      hld0a hnt0a hnp0a hpc0a
      (by rw [hc0a]; exact (setSReg_x1_regs _ _).2.1.trans e0a0)
      (by rw [hc0a]; exact (setSReg_x1_regs _ _).2.2.1.trans e0a1) hswV hsw01
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc1' : c1.pc = 0x0736#32 := by
    rw [hpc1, hra0a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f40#32 := by
    rw [hsp1, hc0a]
    exact (setSReg_x1_regs _ _).1.trans e0sp
  have hcs := cswap_readWords_split hp1 hq1
  have him0a : sh0a.imems = sh.imems := by rw [hsh0a, e0im, himP]
  have hswEq : (BitVec.ofNat 32 sw = 0#32) ↔ ¬ (sw % 2 = 1) := by
    dsimp only [sw]
    split <;> decide
  have hswx2Lt : (cswapNat sw st.x2 st.x3).1 < p25519 := by
    unfold cswapNat
    split <;> assumption
  have hswz2Lt : (cswapNat sw st.z2 st.z3).1 < p25519 := by
    unfold cswapNat
    split <;> assumption
  have hswx3Lt : (cswapNat sw st.x2 st.x3).2 < p25519 := by
    unfold cswapNat
    split <;> assumption
  have hswz3Lt : (cswapNat sw st.z2 st.z3).2 < p25519 := by
    unfold cswapNat
    split <;> assumption
  have hx2_1 : limbs32Val (readWords (sh1.imems.get 0) 0x0f40#32 8) % p25519 =
      (cswapNat sw st.x2 st.x3).1 % p25519 := by
    rw [hcs.1, him0a, Nat.mod_eq_of_lt hswx2Lt]
    unfold cswapNat
    by_cases h : sw % 2 = 1
    · simp only [h, ↓reduceIte, show ¬(BitVec.ofNat 32 sw = 0#32) from fun h0 => hswEq.mp h0 h]
      exact hx3
    · simp only [h, ↓reduceIte, hswEq.mpr h]
      exact hx2
  have hz2_1 : limbs32Val (readWords (sh1.imems.get 0) 0x0f60#32 8) % p25519 =
      (cswapNat sw st.z2 st.z3).1 % p25519 := by
    rw [hcs.2.1, him0a, Nat.mod_eq_of_lt hswz2Lt]
    unfold cswapNat
    by_cases h : sw % 2 = 1
    · simp only [h, ↓reduceIte, show ¬(BitVec.ofNat 32 sw = 0#32) from fun h0 => hswEq.mp h0 h]
      exact hz3
    · simp only [h, ↓reduceIte, hswEq.mpr h]
      exact hz2
  have hx3_1 : limbs32Val (readWords (sh1.imems.get 0) 0x0f80#32 8) % p25519 =
      (cswapNat sw st.x2 st.x3).2 % p25519 := by
    rw [hcs.2.2.1, him0a, Nat.mod_eq_of_lt hswx3Lt]
    unfold cswapNat
    by_cases h : sw % 2 = 1
    · simp only [h, ↓reduceIte, show ¬(BitVec.ofNat 32 sw = 0#32) from fun h0 => hswEq.mp h0 h]
      exact hx2
    · simp only [h, ↓reduceIte, hswEq.mpr h]
      exact hx3
  have hz3_1 : limbs32Val (readWords (sh1.imems.get 0) 0x0fa0#32 8) % p25519 =
      (cswapNat sw st.z2 st.z3).2 % p25519 := by
    rw [hcs.2.2.2, him0a, Nat.mod_eq_of_lt hswz3Lt]
    unfold cswapNat
    by_cases h : sw % 2 = 1
    · simp only [h, ↓reduceIte, show ¬(BitVec.ofNat 32 sw = 0#32) from fun h0 => hswEq.mp h0 h]
      exact hz2
    · simp only [h, ↓reduceIte, hswEq.mpr h]
      exact hz3
  -- 4. Execute ladder body (0x0736..0x07a4)
  obtain ⟨c2, sh2, hex2, hld2, hfr2, h2f0, h2f1, h2f2, h2f3, hnt2, hnp2, hpc2, hsp2,
      hx2_2, hz2_2, hx3_2, hz3_2⟩ :=
    ladder_body_spec (x1 := x1) hld1 hnt1 hnp1 hpc1' hsp1'
      (by rw [hfr1.1, hsh0a, e0fo 2 (by decide), hf2P])
      (by rw [hfr1.1, hsh0a, e0fo 3 (by decide), hf3P])
      hx1Len (by rw [hx1Val, Nat.mod_eq_of_lt hx1Lt]) hx2_1 hz2_1 hx3_1 hz3_1
  -- 5. 0x07a4..0x07a6: pop cnt' from FIFO0; bnez a5, 0x0710
  have hf0_2 : (sh2.fifos.get 0).entries = [BitVec.ofNat 32 (cnt - 1), kwNext,
    BitVec.ofNat 32 kt] := by
    rw [h2f0, hfr1.1, hsh0a]
    exact e0f0
  have hpreE : SLBlockPre ladEndOps c2 sh2 := by
    dsimp only [ladEndOps, SLBlockPre, MiniPre, execMini]
    simp only [BioFifo.readable, hf0_2]
    exact ⟨rfl, trivial⟩
  have evalE : let r := evalSLBlock ladEndOps c2 sh2
      r.1.pc = 0x07a6#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
      r.2.imems = sh2.imems ∧ (r.2.fifos.get 0).entries = [kwNext, BitVec.ofNat 32 kt] ∧
      (∀ fid : FifoId, fid ≠ 0 → r.2.fifos.get fid = sh2.fifos.get fid) := by
    rcases c2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc2 hsp2
    subst hpc2 hsp2
    dsimp only [ladEndOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact ⟨by decide, rfl, by simp only [BioFifo.pop, hf0_2], rfl,
      by simp only [BioFifo.pop, Vec4.get_set_same, hf0_2],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨eEpc, eEsp, eEa5, eEim, eEf0, eEfo⟩ := evalE
  have htkE : ladBrCond 1 (getSReg (evalSLBlock ladEndOps c2 sh2).1 .x15)
      (getSReg (evalSLBlock ladEndOps c2 sh2).1 .x0) = !(cnt == 1) := by
    dsimp only [ladBrCond]
    change ((evalSLBlock ladEndOps c2 sh2).1.regs.X15 != 0#32) = !(cnt == 1)
    rw [eEa5]
    by_cases hc1 : cnt = 1
    · subst hc1
      decide
    · rw [beq_eq_false_iff_ne.mpr hc1, Bool.not_false, bne_iff_ne]
      exact bv32_ne_zero (by omega) (by omega)
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hc3, hsh3⟩ :=
    lad_sl_branch 1 0x07a4 0x07a6 1 ladEndOps .x15 .x0 (-150) 2 0x0710#32 0x07a8#32 (!(cnt == 1))
      ladEnd_dec (by decide) rfl rfl hld2 hnt2 hnp2 hpc2 hpreE eEpc htkE
  have hexAll := (((hexP.trans hex0j).trans hex1).trans hex2).trans hex3
  have hpcList : ([0x0710#32, 0x0712#32, 0x0714#32, 0x0718#32, 0x071a#32, 0x071e#32, 0x0720#32] ++
      (if (cnt - 1) % 32 != 0 then [0x0724#32]
       else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
       else [0x0724#32, 0x0726#32, 0x0728#32]) ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladC0Ops ++ [0x0734#32]) ++ feCswapPCs ++
      ladBodyPCs ++ (List.map (fun t => BitVec.ofNat 32 t.1) ladEndOps ++ [0x07a6#32])) =
      ladderIterPCs cnt := by
    unfold ladderIterPCs ladBodyPCs ladBodyPart1PCs ladBodyPart2PCs
    simp only [ladC0Ops, ladEndOps, List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  have hpc3' : c3.pc = if cnt = 1 then 0x07a8#32 else 0x0710#32 := by
    rw [hpc3]
    by_cases hc1 : cnt = 1 <;> simp [hc1]
  have hpPos : 0 < p25519 := by
    unfold p25519
    omega
  rw [Nat.mod_eq_of_lt hswx2Lt, Nat.mod_eq_of_lt hswz2Lt] at hx2_2 hz2_2
  rw [Nat.mod_eq_of_lt hswx2Lt, Nat.mod_eq_of_lt hswz2Lt,
    Nat.mod_eq_of_lt hswx3Lt, Nat.mod_eq_of_lt hswz3Lt] at hx3_2 hz3_2
  rw [Nat.mod_eq_of_lt hx1Lt] at hz3_2
  refine ⟨c3, sh3, hexAll, ?_, hfrP.trans (hfr0a.trans (hfr1.2.trans (hfr2.trans hfr3))), hpc3'⟩
  refine ⟨hld3, hnt3, hnp3, by rw [hc3]; exact eEsp, by rw [hc3]; exact eEa5, hktB,
    Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos,
    ⟨kwNext, by rw [hsh3]; exact eEf0, hkwNext⟩,
    by rw [hsh3, eEfo 1 (by decide), h2f1, hfr1.1, hsh0a, e0fo 1 (by decide), hf1P],
    by rw [hsh3, eEfo 2 (by decide), h2f2],
    by rw [hsh3, eEfo 3 (by decide), h2f3], ?_, ?_, ?_, ?_⟩
  · rw [hsh3, eEim]
    simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hx2_2
  · rw [hsh3, eEim]
    simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hz2_2
  · rw [hsh3, eEim]
    simpa [ladderBitStep, ladderArith, sw, feSqr, Nat.mod_mod] using hx3_2
  · rw [hsh3, eEim]
    simpa [ladderBitStep, ladderArith, sw, feMul, Nat.mod_mod] using hz3_2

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
    have hpc' : c.pc = 0x0710#32 := by simpa using hpc
    obtain ⟨c1, sh1, hex1, hi1, hfr1, hpc1⟩ :=
      ladder_step_spec (Nat.succ_pos m) hle hx1Lt hx1Len hx1Val hinv hpc'
    have hpc1' : c1.pc = if m = 0 then 0x07a8#32 else 0x0710#32 := by
      rw [hpc1]
      by_cases hm : m = 0 <;> simp [hm]
    obtain ⟨c2, sh2, hex2, hi2, hfr2, hpc2⟩ := ih _ c1 sh1 (by omega) hi1 hpc1'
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
  have hpreF0 : SLBlockPre ladFin0Ops cL shL := by
    dsimp only [ladFin0Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set,
      BioRegs.get]
    simp only [BioFifo.readable, BioFifo.writable, BioFifo.pop, bioFifoDepth,
      Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0),
      Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf0L, hf1L']
    exact ⟨rfl, rfl, rfl, by decide, trivial, trivial, trivial⟩
  have evalF0 : let r := evalSLBlock ladFin0Ops cL shL
      r.1.pc = 0x07b4#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f40#32 ∧
      r.1.regs.X11 = 0x0f80#32 ∧ r.1.regs.X12 = BitVec.ofNat 32 stF.swap ∧
      r.2.imems = shL.imems ∧ (r.2.fifos.get 0).entries = [startCyc] ∧
      (r.2.fifos.get 1).entries = [] ∧ (r.2.fifos.get 2).entries = [] ∧
      (r.2.fifos.get 3).entries = x1Words := by
    rcases cL with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcL hspL
    subst hpcL hspL
    dsimp only [ladFin0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    refine ⟨by decide, rfl, by decide, by decide,
      by simp only [BioFifo.pop, Vec4.get_set_same, hf0L],
      rfl, ?_, ?_, ?_, ?_⟩
    · simp only [BioFifo.pop, BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same,
        Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf0L, hf1L',
        List.length_nil, show 0 < 9 from by decide, decide_true, ↓reduceIte, List.nil_append]
    · simp only [BioFifo.pop, Vec4.get_set_same,
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hf1L']
    · rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hf2L]
    · rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide),
        Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hf3L]
  obtain ⟨eF0pc, eF0sp, eF0a0, eF0a1, eF0a2, eF0im, eF0f0, eF0f1, eF0f2, eF0f3⟩ := evalF0
  obtain ⟨cF0, shF0, hexF0j, hldF0, hfrF0, hntF0, hnpF0, hpcF0, hraF0, hcF0, hshF0⟩ :=
    lad_sl_call 6 0x07a8 0x07b4 ladFin0Ops (-1966) 2 0x07b6#32 0x0006#32 ladFin0_dec
      (by decide) rfl rfl hldL hntL hnpL hpcL hpreF0 eF0pc
  have hswF01 : BitVec.ofNat 32 stF.swap = 0#32 ∨ BitVec.ofNat 32 stF.swap = 1#32 := by
    rcases hswBL with h | h
    · left
      rw [h]
    · right
      rw [h]
  obtain ⟨cF1, shF1, hexF1, hldF1, hfrF1, hntF1, hnpF1, hpcF1, _, hspF1, _, _, _, hpF1, hqF1⟩ :=
    fe_cswap_xz_spec (p := 0x0f40#32) (q := 0x0f80#32) (swap := BitVec.ofNat 32 stF.swap)
      hldF0 hntF0 hnpF0 hpcF0
      (by rw [hcF0]; exact (setSReg_x1_regs _ _).2.1.trans eF0a0)
      (by rw [hcF0]; exact (setSReg_x1_regs _ _).2.2.1.trans eF0a1)
      (by rw [hcF0]; exact (setSReg_x1_regs _ _).2.2.2.trans eF0a2) hswF01
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpcF1' : cF1.pc = 0x07b6#32 := by
    rw [hpcF1, hraF0]
    decide
  have hspF1' : cF1.regs.X2 = 0x0f40#32 := by
    rw [hspF1, hcF0]
    exact (setSReg_x1_regs _ _).1.trans eF0sp
  have hcsF := cswap_readWords_split hpF1 hqF1
  have hswFEq : (BitVec.ofNat 32 stF.swap = 0#32) ↔ ¬ (stF.swap % 2 = 1) := by
    rcases hswBL with h | h <;> rw [h] <;> decide
  have hFx2_1 : limbs32Val (readWords (shF1.imems.get 0) 0x0f40#32 8) % p25519 =
      (cswapNat stF.swap stF.x2 stF.x3).1 % p25519 := by
    rw [hcsF.1, hshF0, eF0im]
    unfold cswapNat
    by_cases h : stF.swap % 2 = 1
    · simp only [h, ↓reduceIte,
        show ¬(BitVec.ofNat 32 stF.swap = 0#32) from fun h0 => hswFEq.mp h0 h]
      rw [hFx3, Nat.mod_eq_of_lt hFx3Lt]
    · simp only [h, ↓reduceIte, hswFEq.mpr h]
      rw [hFx2, Nat.mod_eq_of_lt hFx2Lt]
  have hFz2_1 : limbs32Val (readWords (shF1.imems.get 0) 0x0f60#32 8) % p25519 =
      (cswapNat stF.swap stF.z2 stF.z3).1 % p25519 := by
    rw [hcsF.2.1, hshF0, eF0im]
    unfold cswapNat
    by_cases h : stF.swap % 2 = 1
    · simp only [h, ↓reduceIte,
        show ¬(BitVec.ofNat 32 stF.swap = 0#32) from fun h0 => hswFEq.mp h0 h]
      rw [hFz3, Nat.mod_eq_of_lt hFz3Lt]
    · simp only [h, ↓reduceIte, hswFEq.mpr h]
      rw [hFz2, Nat.mod_eq_of_lt hFz2Lt]
  have evalF1 : let r := evalSLBlock ladFin1Ops cF1 shF1
      r.1.pc = 0x07b8#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f60#32 ∧ r.2 = shF1 := by
    rcases cF1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcF1' hspF1'
    subst hpcF1' hspF1'
    dsimp only [ladFin1Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
      BioRegs.get]
    exact ⟨by decide, rfl, by decide, rfl⟩
  obtain ⟨eF1pc, eF1sp, eF1a0, eF1sh⟩ := evalF1
  obtain ⟨cF2a, shF2a, hexF1j, hldF2a, _, hntF2a, hnpF2a, hpcF2a, hraF2a, hcF2a, hshF2a⟩ :=
    lad_sl_call 1 0x07b6 0x07b8 ladFin1Ops 264 2 0x07ba#32 0x08c0#32 ladFin1_dec
      (by decide) rfl rfl hldF1 hntF1 hnpF1 hpcF1' ⟨trivial, trivial⟩ eF1pc
  rw [eF1sh] at hshF2a
  subst shF2a
  obtain ⟨cF2, shF2, hexF2, hldF2, hfrF2, hfoF2, hf2F2, hntF2, hnpF2, hpcF2, _, hspF2, _, _, hagF2,
    hfrzF2⟩ :=
    fe_freeze_spec (dst := 0x0f60#32) hldF2a hntF2a hnpF2a hpcF2a (by rw [hcF2a]; exact eF1a0)
      (by decide) (by decide) (by decide) (by rw [hfrF1.1, hshF0]; exact eF0f2)
  have hpcF2' : cF2.pc = 0x07ba#32 := by
    rw [hpcF2, hraF2a]
    decide
  have hspF2' : cF2.regs.X2 = 0x0f40#32 := by
    rw [hspF2, hcF2a]
    exact eF1sp
  have evalF2 : let r := evalSLBlock ladFin2Ops cF2 shF2
      r.1.pc = 0x07be#32 ∧ r.1.regs.X2 = 0x0f40#32 ∧ r.1.regs.X10 = 0x0f40#32 ∧
      r.1.regs.X12 = 8#32 ∧ r.2 = shF2 := by
    rcases cF2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpcF2' hspF2'
    subst hpcF2' hspF2'
    dsimp only [ladFin2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    exact ⟨by decide, rfl, by decide, by decide, rfl⟩
  obtain ⟨eF2pc, eF2sp, eF2a0, eF2a2, eF2sh⟩ := evalF2
  obtain ⟨cF3a, shF3a, hexF2p, hldF3a, _, hntF3a, hnpF3a, hcF3a, hshF3a⟩ :=
    lad_sl 2 0x07ba ladFin2Ops ladFin2_dec hldF2 hntF2 hnpF2 hpcF2' ⟨trivial, trivial, trivial⟩
  rw [eF2sh] at hshF3a
  subst shF3a
  obtain ⟨cF3, shF3, hexF3, hldF3, hfrF3, himF3, hf0F3, hf1F3, hf2F3, hf3F3, hntF3, hnpF3, hpcF3,
    hspF3⟩ :=
    stash_x2_loop_spec 8 0x0f40#32 [] x1Words cF3a shF2 (by decide) (by decide) hx1Len
      hldF3a hntF3a hnpF3a (by rw [hcF3a]; exact eF2pc) (by rw [hcF3a]; exact eF2a0)
      (by rw [hcF3a]; exact eF2a2) (by decide) (by decide)
      (by rw [hfoF2 1 (by decide), hfrF1.1, hshF0]; exact eF0f1)
      (by rw [hfoF2 3 (by decide), hfrF1.1, hshF0]; exact eF0f3)
  rw [hcF3a, eF2sp] at hspF3
  have hexAll := hexF0j.trans hexF1 |>.trans hexF1j |>.trans hexF2 |>.trans hexF2p |>.trans hexF3
  have hpcList : ((List.map (fun t => BitVec.ofNat 32 t.1) ladFin0Ops ++ [0x07b4#32]) ++
    feCswapPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) ladFin1Ops ++ [0x07b8#32]) ++ feFreezePCs ++
      List.map (fun t => BitVec.ofNat 32 t.1) ladFin2Ops ++ stashX2LoopPCs 8) =
      ladderFinishPCs := by
    simp only [ladderFinishPCs, ladFin0Ops, ladFin1Ops, ladFin2Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  have hx2Eq : readWords (shF2.imems.get 0) 0x0f40#32 8 =
    readWords (shF1.imems.get 0) 0x0f40#32 8 :=
    readWords_eq_of_agreeOutside hagF2 (by decide) (by decide) (by decide)
  exact ⟨cF3, shF3, readWords (shF2.imems.get 0) 0x0f40#32 8, hexAll, hldF3,
    hfrF0.trans (hfrF1.2.trans (hfrF2.trans hfrF3)),
    (by
      rw [hf0F3, hfoF2 0 (by decide), hfrF1.1, hshF0]
      exact eF0f0),
    by rw [hf1F3, List.nil_append], readWords_length _ _ _,
    by rw [hf2F3, hf2F2], hf3F3, hntF3, hnpF3, hpcF3, hspF3,
    (by
      rw [hx2Eq]
      exact hFx2_1),
    by rw [himF3, hfrzF2, hFz2_1],
    (by
      rw [himF3, hfrzF2]
      exact Nat.mod_lt _ hpPos)⟩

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
  have hpreI : SLBlockPre ladInit2Ops c sh := by
    dsimp only [ladInit2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp]
    refine ⟨by simp [BioFifo.writable, bioFifoDepth, hf1], trivial,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial, trivial⟩
  obtain ⟨c0, sh0, hex0, hld0, hfr0, hnt0, hnp0, hc0, hsh0⟩ :=
    lad_sl 5 0x0704 ladInit2Ops ladInit2_dec hload hnt hnp hpc hpreI
  have evalI : c0.pc = 0x0710#32 ∧ c0.regs.X2 = 0x0f40#32 ∧ c0.regs.X15 = 255#32 ∧
      sh0.fifos.get 0 = sh.fifos.get 0 ∧
      (sh0.fifos.get 1).entries = kFifo1For kNat 255 startCyc ∧
      sh0.fifos.get 2 = sh.fifos.get 2 ∧ sh0.fifos.get 3 = sh.fifos.get 3 ∧
      sh0.imems.get 0 = ((sh.imems.get 0).writeWord 976#10 1#32).writeWord 1000#10 1#32 := by
    rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc hsp ha0
    subst hpc hsp ha0
    rw [hc0, hsh0]
    dsimp only [ladInit2Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
      BioRegs.get]
    refine ⟨by decide, rfl, by decide, by rw [Vec4.get_set_of_ne _ (by decide)], ?_,
      by rw [Vec4.get_set_of_ne _ (by decide)], by rw [Vec4.get_set_of_ne _ (by decide)], ?_⟩
    · simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf1]
      rfl
    · simp only [Vec4.get_set_same,
        show ((0x0f40#32 + (Int64.toBitVec 0).setWidth 32).extractLsb' 2 10) =
          976#10 from by decide,
        show ((0x0f40#32 + (Int64.toBitVec 96).setWidth 32).extractLsb' 2 10) =
          1000#10 from by decide,
        show (0#32 + (Int64.toBitVec 1).setWidth 32) = 1#32 from by decide]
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
      limbs32Val (readWords (im.writeWord idx 1#32) base 8) = 1 := by
    intro base idx im hbi hhi hal hrz
    have hidx : idx.toNat = base.toNat / 4 := by
      rw [← hbi]
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hag : imemAgreeOutside im (im.writeWord idx 1#32) (base.toNat / 4) (base.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) 1#32
    have htl : readWords (im.writeWord idx 1#32) (base + 4#32) 7 = List.replicate 7 0#32 := by
      have hb4 : (base + 4#32).toNat = base.toNat + 4 := by
        rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl]
        omega
      rw [readWords_eq_of_agreeOutside hag (by omega) (by omega) (Or.inr (by omega))]
      have htail := congrArg List.tail hrz
      simpa [readWords] using htail
    rw [readWords.eq_def]
    dsimp only
    rw [hbi, WordMem.readWord_writeWord_same, htl]
    rfl
  have hinv0 : LadInv kNat (maskUWords uWords) startCyc 255 ⟨1, 0, x1, 1, 0⟩ c0 sh0 := by
    refine ⟨hld0, hnt0, hnp0, h0sp, h0a5, Or.inl rfl, h1lt, hpPos, hx1Lt, h1lt,
      ⟨kWordFor kNat 255, by rw [h0f0, hf0], fun _ => rfl⟩,
      h0f1, by rw [h0f2, hf2], by rw [h0f3, hf3], ?_, ?_, ?_, ?_⟩
    · rw [readWords_eq_of_agreeOutside hag0b (by decide) (by decide) (by decide),
        h1val 0x0f40#32 976#10 _ rfl (by decide) (by decide) hx2_0]
      exact Nat.mod_eq_of_lt h1lt
    · rw [readWords_eq_of_agreeOutside hag0b (by decide) (by decide) (by decide),
        readWords_eq_of_agreeOutside hag0a (by decide) (by decide) (by decide), hz2_0]
      rfl
    · rw [readWords_eq_of_agreeOutside hag0b (by decide) (by decide) (by decide),
        readWords_eq_of_agreeOutside hag0a (by decide) (by decide) (by decide), hx3_0]
      exact hx1Val
    · have hza : readWords ((sh.imems.get 0).writeWord 976#10 1#32) 0x0fa0#32 8 =
          List.replicate 8 0#32 := by
        rw [readWords_eq_of_agreeOutside hag0a (by decide) (by decide) (by decide), hz3_0]
      rw [h0im, h1val 0x0fa0#32 1000#10 _ rfl (by decide) (by decide) hza]
      exact Nat.mod_eq_of_lt h1lt
  obtain ⟨cL, shL, hexL, hiL, hfrL, hpcL⟩ :=
    ladder_loop_spec hx1Lt hx1Len hx1Val n ⟨1, 0, x1, 1, 0⟩ c0 sh0 (by omega)
      (hn ▸ hinv0) (by rw [hn]; simpa using h0pc)
  obtain ⟨cF, shF, x2Words, hexF, hldF, hfrF, hf0F, hf1F, hx2Len, hf2F, hf3F, hntF, hnpF,
      hpcF, hspF, hx2V, hz2V, hz2Lt⟩ := ladder_finish_spec hx1Len hiL hpcL
  have hexAll := (hex0.trans hexL).trans hexF
  have hpcList : (List.map (fun t => BitVec.ofNat 32 t.1) ladInit2Ops ++ ladderLoopPCs n ++
      ladderFinishPCs) = ladderPart2PCsN n := by
    simp only [ladderPart2PCsN, ladderInitPart2PCs, ladInit2Ops, List.map, List.cons_append,
      List.nil_append]
  rw [hpcList] at hexAll
  exact ⟨cF, shF, x2Words, hexAll, hldF, hfr0.trans (hfrL.trans hfrF), hf0F, hf1F, hx2Len,
    hf2F, hf3F, hntF, hnpF, hpcF, hspF, hx2V, hz2V, hz2Lt⟩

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
