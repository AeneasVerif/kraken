/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0SafeGcdMath
import Kraken.RISCV.Regs

/-!
# Core 0 SafeGCD mod-P Helpers & Fold Pass (`P256.Ecdsa3Bio.Core0SafeGcdStep`)

Machine-code `C0Reach` proofs (`CTByteSem` `CtProfile.bao1x`) for the `p256_3core_c0` SafeGCD
mod-`p256` inner helpers and signed Solinas fold pass:
- Single-pass O(1) sub-block slicer (`c0_checkPureSubblock`) over one `decide +kernel` cert
- `.Lsg_add_term` (`0x5c8..0x5e6`): 1-limb signed carry + term addition
- `.Lsg_prop2` (`0x5e8..0x60e`): 2-limb signed carry propagation
- Signed Solinas fold pass (`0x586..0x5c0`): `sgFoldPass_reach`
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. O(1) Pure Sub-Block Slicer & Single-Pass SafeGCD Instruction Certificate -/

private theorem blockOff_cons_succ (hd : Nat × Instr) (tl : List (Nat × Instr)) (k : Nat) :
    blockOff (hd :: tl) (k + 1) = hd.1 + blockOff tl k := by
  unfold blockOff
  simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
  suffices ∀ (l : List (Nat × Instr)) (acc : Nat),
      l.foldl (fun a p => a + p.1) acc = acc + l.foldl (fun a p => a + p.1) 0 by
    exact this (tl.take k) hd.1
  intro l
  induction l with
  | nil =>
    intro acc
    simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x.1), ih x.1, Nat.add_assoc]

theorem checkPureBlockHws_take (hws : List (BitVec 16)) (bs : List (Nat × Instr)) (n : Nat)
    (h : checkPureBlockHws hws bs = true) : checkPureBlockHws hws (bs.take n) = true := by
  induction bs generalizing hws n with
  | nil => simp [checkPureBlockHws]
  | cons hd tl ih =>
    cases n with
    | zero => simp [checkPureBlockHws]
    | succ n' =>
      rcases hd with ⟨sz, ins⟩
      rcases hws with _ | ⟨lo, rest⟩
      · simp [checkPureBlockHws] at h
      · match sz with
        | 2 =>
          simp only [List.take_succ_cons, checkPureBlockHws, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih rest n' h.2⟩
        | 4 =>
          rcases rest with _ | ⟨hi, rest'⟩
          · simp [checkPureBlockHws] at h
          · simp only [List.take_succ_cons, checkPureBlockHws, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, ih rest' n' h.2⟩
        | 0 | 1 | 3 | _ + 5 => simp [checkPureBlockHws] at h

theorem checkPureBlockHws_drop (hws : List (BitVec 16)) (bs : List (Nat × Instr)) (k : Nat)
    (h : checkPureBlockHws hws bs = true) :
    checkPureBlockHws (hws.drop (blockOff bs k / 2)) (bs.drop k) = true := by
  induction bs generalizing hws k with
  | nil => simp [checkPureBlockHws]
  | cons hd tl ih =>
    cases k with
    | zero => simpa [blockOff] using h
    | succ k' =>
      rcases hd with ⟨sz, ins⟩
      rcases hws with _ | ⟨lo, rest⟩
      · simp [checkPureBlockHws] at h
      · match sz with
        | 2 =>
          simp only [checkPureBlockHws, Bool.and_eq_true] at h
          rw [blockOff_cons_succ, List.drop_succ_cons]
          have hdiv : (2 + blockOff tl k') / 2 = blockOff tl k' / 2 + 1 := by omega
          rw [hdiv, List.drop_succ_cons]
          exact ih rest k' h.2
        | 4 =>
          rcases rest with _ | ⟨hi, rest'⟩
          · simp [checkPureBlockHws] at h
          · simp only [checkPureBlockHws, Bool.and_eq_true] at h
            rw [blockOff_cons_succ, List.drop_succ_cons]
            have hdiv : (4 + blockOff tl k') / 2 = blockOff tl k' / 2 + 2 := by omega
            rw [hdiv, List.drop_succ_cons, List.drop_succ_cons]
            exact ih rest' k' h.2
        | 0 | 1 | 3 | _ + 5 => simp [checkPureBlockHws] at h

/-- Extract any contiguous sub-block certificate from an existing `checkPureBlockHws` proof
in O(1) without re-evaluating `c0TextHws` in the kernel. -/
theorem c0_checkPureSubblock {i : Nat} {block sub : List (Nat × Instr)}
    (h : checkPureBlockHws (c0TextHws.drop i) block = true)
    (k len j : Nat) (hj : j = i + blockOff block k / 2)
    (hsub : (block.drop k).take len = sub) :
    checkPureBlockHws (c0TextHws.drop j) sub = true := by
  subst hj
  subst hsub
  have h1 := checkPureBlockHws_take _ _ len (checkPureBlockHws_drop _ _ k h)
  rw [List.drop_drop] at h1
  exact h1

def sgMacFoldBlock : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)
  , (4, ⟨.ADDI .x7 .x10 (.int64 0)⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.MUL .x15 .x8 .x13⟩), (4, ⟨.MULHSU .x3 .x8 .x13⟩)
  , (4, ⟨.MUL .x13 .x9 .x14⟩), (4, ⟨.MULHSU .x4 .x9 .x14⟩)
  , (2, ⟨.ADD .x15 .x15 .x13⟩), (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (4, ⟨.SLTU .x13 .x15 .x13⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩), (4, ⟨.SLTU .x14 .x15 .x5⟩)
  , (4, ⟨.SRAI .x5 .x5 31⟩), (2, ⟨.ADD .x3 .x3 .x4⟩)
  , (2, ⟨.ADD .x5 .x5 .x3⟩), (2, ⟨.ADD .x5 .x5 .x13⟩), (2, ⟨.ADD .x5 .x5 .x14⟩)
  , (4, ⟨.SW .x15 { base := .x7, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x7 .x7 (.int64 4)⟩), (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
  , (4, ⟨.BNE .x6 .x0 (.int64 (-56))⟩), (2, ⟨.ADDI .x27 .x0 (.int64 2)⟩)
  , (4, ⟨.SRAI .x3 .x5 31⟩), (4, ⟨.SUB .x15 .x0 .x5⟩), (4, ⟨.SRAI .x4 .x15 31⟩)
  , (2, ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.ADD .x13 .x13 .x5⟩), (4, ⟨.SLTU .x14 .x13 .x5⟩)
  , (4, ⟨.ADD .x6 .x3 .x14⟩), (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (4, ⟨.ADDI .x11 .x10 (.int64 4)⟩)
  , (4, ⟨.JAL .x26 (.int64 68)⟩), (4, ⟨.JAL .x26 (.int64 32)⟩)
  , (4, ⟨.JAL .x26 (.int64 60)⟩), (4, ⟨.JAL .x26 (.int64 24)⟩)
  , (2, ⟨.ADD .x15 .x0 .x5⟩), (2, ⟨.ADD .x4 .x0 .x3⟩), (4, ⟨.JAL .x26 (.int64 16)⟩)
  , (2, ⟨.ADD .x5 .x0 .x6⟩), (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩)
  , (4, ⟨.BNE .x27 .x0 (.int64 (-58))⟩), (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) ]

noncomputable def sgHelpersBlock : List (Nat × Instr) :=
  [ (4, ⟨.SRAI .x7 .x6 31⟩), (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.ADD .x13 .x13 .x6⟩), (4, ⟨.SLTU .x14 .x13 .x6⟩)
  , (4, ⟨.ADD .x6 .x7 .x14⟩), (2, ⟨.ADD .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x14 .x13 .x15⟩), (2, ⟨.ADD .x6 .x6 .x4⟩)
  , (2, ⟨.ADD .x6 .x6 .x14⟩), (2, ⟨.SW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩), (2, ⟨.JALR .x0 .x26 (.int64 0)⟩)
  , (4, ⟨.SRAI .x7 .x6 31⟩), (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.ADD .x13 .x13 .x6⟩), (4, ⟨.SLTU .x14 .x13 .x6⟩)
  , (4, ⟨.ADD .x6 .x7 .x14⟩), (2, ⟨.SW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (4, ⟨.SRAI .x7 .x6 31⟩), (2, ⟨.LW .x13 { base := .x11, offset := .int64 4 }⟩)
  , (2, ⟨.ADD .x13 .x13 .x6⟩), (4, ⟨.SLTU .x14 .x13 .x6⟩)
  , (4, ⟨.ADD .x6 .x7 .x14⟩), (2, ⟨.SW .x13 { base := .x11, offset := .int64 4 }⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 8)⟩), (2, ⟨.JALR .x0 .x26 (.int64 0)⟩) ]

noncomputable def c0SgStepBlock : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (4, ⟨.ADD .x11 .x10 .x15⟩)
  , (4, ⟨.ADDI .x12 .x11 (.int64 32)⟩), (2, ⟨.ADD .x10 .x10 .x14⟩)
  , (2, ⟨.SLLI .x13 .x13 5⟩), (2, ⟨.ADD .x10 .x10 .x13⟩)
  , (2, ⟨.JAL .x0 (.int64 (-668))⟩) ]

/-- Single kernel reduction verifying all 3 SafeGCD instruction blocks in `p256_3core_c0`. -/
theorem sgAllBlocks_ok :
    checkPureBlockHws (c0TextHws.drop (0x540 / 2)) sgMacFoldBlock = true ∧
    checkPureBlockHws (c0TextHws.drop (0x5c8 / 2)) sgHelpersBlock = true ∧
    checkPureBlockHws (c0TextHws.drop (0x7cc / 2)) c0SgStepBlock = true := by
  have h : (let hws := c0TextHws
    checkPureBlockHws (hws.drop (0x540 / 2)) sgMacFoldBlock &&
    checkPureBlockHws (hws.drop (0x5c8 / 2)) sgHelpersBlock &&
    checkPureBlockHws (hws.drop (0x7cc / 2)) c0SgStepBlock) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def sgPropAluOps : List (Nat × Operation) :=
  [(2, .ADD .x13 .x13 .x6), (4, .SLTU .x14 .x13 .x6), (4, .ADD .x6 .x7 .x14)]

private def sgAddTermAlu2Ops : List (Nat × Operation) :=
  [ (2, .ADD .x13 .x13 .x15), (4, .SLTU .x14 .x13 .x15)
  , (2, .ADD .x6 .x6 .x4), (2, .ADD .x6 .x6 .x14) ]

private def sgFoldPreOps : List (Nat × Operation) :=
  [(4, .SRAI .x3 .x5 31), (4, .SUB .x15 .x0 .x5), (4, .SRAI .x4 .x15 31)]

private def sgFoldLimb0Ops : List (Nat × Operation) :=
  [(2, .ADD .x13 .x13 .x5), (4, .SLTU .x14 .x13 .x5), (4, .ADD .x6 .x3 .x14)]

private theorem sgAddTermAlu1_ok :
    checkPureBlockHws (c0TextHws.drop (0x5ce / 2))
      (sgPropAluOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.1 2 3 (0x5ce / 2) (by decide) (by decide)

private theorem sgAddTermAlu2_ok :
    checkPureBlockHws (c0TextHws.drop (0x5d8 / 2))
      (sgAddTermAlu2Ops.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.1 5 4 (0x5d8 / 2) (by decide) (by decide)

private theorem sgProp2Alu1_ok :
    checkPureBlockHws (c0TextHws.drop (0x5ee / 2))
      (sgPropAluOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.1 14 3 (0x5ee / 2) (by decide) (by decide)

private theorem sgProp2Alu2_ok :
    checkPureBlockHws (c0TextHws.drop (0x600 / 2))
      (sgPropAluOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.2.1 20 3 (0x600 / 2) (by decide) (by decide)

private theorem sgFoldPre_ok :
    checkPureBlockHws (c0TextHws.drop (0x586 / 2))
      (sgFoldPreOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 25 3 (0x586 / 2) (by decide) (by decide)

private theorem sgFoldLimb0_ok :
    checkPureBlockHws (c0TextHws.drop (0x594 / 2))
      (sgFoldLimb0Ops.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 29 3 (0x594 / 2) (by decide) (by decide)

theorem sgFoldTail1_ok :
    checkPureBlockHws (c0TextHws.drop (0x5b4 / 2))
      ([(2, .ADD .x15 .x0 .x5), (2, .ADD .x4 .x0 .x3)].map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 38 2 (0x5b4 / 2) (by decide) (by decide)

theorem sgFoldTail2_ok :
    checkPureBlockHws (c0TextHws.drop (0x5bc / 2))
      ([(2, .ADD .x5 .x0 .x6), (2, .ADDI .x27 .x27 (.int64 (-1)))].map fun p =>
        (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock sgAllBlocks_ok.1 41 2 (0x5bc / 2) (by decide) (by decide)

local macro:65 a:term:66 " ▸₀ " b:term:65 : term =>
  `(($a).trans_eq (c0_nextPc_eq_state (by decide)) ($b))

private theorem sgh_fd (k pc : Nat)
    (hk : k < sgHelpersBlock.length := by decide)
    (hpc : 2 * (0x5c8 / 2) + blockOff sgHelpersBlock k = pc := by decide)
    (hfit : pc < 2 ^ 32 := by decide) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (sgHelpersBlock[k]'hk) :=
  c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.2.1 hk hpc hfit

private theorem sgm_fd (k pc : Nat)
    (hk : k < sgMacFoldBlock.length := by decide)
    (hpc : 2 * (0x540 / 2) + blockOff sgMacFoldBlock k = pc := by decide)
    (hfit : pc < 2 ^ 32 := by decide) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (sgMacFoldBlock[k]'hk) :=
  c0_fetch_nth (by rw [c0TextHws_length]; decide) sgAllBlocks_ok.1 hk hpc hfit

private theorem bv32_add_step (out : BitVec 32) (k d : Nat) (_hk : 4 * (k + d) < 2 ^ 32) :
    out + BitVec.ofNat 32 (4 * k) + BitVec.ofNat 32 (4 * d) =
      out + BitVec.ofNat 32 (4 * (k + d)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## 2. `.Lsg_add_term` (`0x5c8..0x5e6`) & `.Lsg_prop2` (`0x5e8..0x60e`) -/

/-- Exact `CtProfile.bao1x` leakage of `.Lsg_add_term` (`0x5c8..0x5e6`). -/
noncomputable def sgAddTermLeak (ptr retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x5c8#32 4, .fetch 0x5cc#32 2, .load ptr .W32
  , .fetch 0x5ce#32 2, .fetch 0x5d0#32 4, .fetch 0x5d4#32 4, .fetch 0x5d8#32 2
  , .fetch 0x5da#32 4, .fetch 0x5de#32 2, .fetch 0x5e0#32 2
  , .fetch 0x5e2#32 2, .store ptr .W32, .fetch 0x5e4#32 2, .fetch 0x5e6#32 2, .jalr retPc ]

/-- Exact `CtProfile.bao1x` leakage of `.Lsg_prop2` (`0x5e8..0x60e`). -/
noncomputable def sgProp2Leak (ptr retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x5e8#32 4, .fetch 0x5ec#32 2, .load ptr .W32
  , .fetch 0x5ee#32 2, .fetch 0x5f0#32 4, .fetch 0x5f4#32 4
  , .fetch 0x5f8#32 2, .store ptr .W32
  , .fetch 0x5fa#32 4, .fetch 0x5fe#32 2, .load (ptr + 4#32) .W32
  , .fetch 0x600#32 2, .fetch 0x602#32 4, .fetch 0x606#32 4
  , .fetch 0x60a#32 2, .store (ptr + 4#32) .W32
  , .fetch 0x60c#32 2, .fetch 0x60e#32 2, .jalr retPc ]

theorem sgAddTerm_reach {d : MachineData 32} {out c term termSgn retPc : BitVec 32}
    {ws : List (BitVec 32)} {k : Nat} {R : Mem 32 → Prop}
    (hk : k < ws.length) (hlen : ws.length = 8) (hal : out.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (ha1 : d.regs.get .x11 = out + BitVec.ofNat 32 (4 * k))
    (ht1 : d.regs.get .x6 = c) (ha5 : d.regs.get .x15 = term)
    (htp : d.regs.get .x4 = termSgn) (hx26 : d.regs.get .x26 = retPc)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At out) ⋆ R) :
    let p := sgAddTermStep (ws[k]'hk) c term termSgn
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes (ws.set k p.1)).At out) ⋆ R) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r'.get r = d.regs.get r) ∧
      r'.get .x11 = out + BitVec.ofNat 32 (4 * (k + 1)) ∧ r'.get .x6 = p.2 ∧
      C0Reach ⟨d, Int64.ofNat 0x5c8⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (sgAddTermLeak (out + BitVec.ofNat 32 (4 * k)) retPc) := by
  let wk := ws[k]'hk
  let s1 := wk + c
  let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let c1 := c.sshiftRight 31 + k1
  let s2 := s1 + term
  let k2 : BitVec 32 := if s2.ult term then 1#32 else 0#32
  let c2 := c1 + termSgn + k2
  have hw : HasWord32 d.dmem (out + BitVec.ofNat 32 (4 * k)) wk :=
    hasWords32_of_sep hmem (by omega) k hk
  have halK : (out + BitVec.ofNat 32 (4 * k)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hadd4 : out + BitVec.ofNat 32 (4 * k) + 4#32 = out + BitVec.ofNat 32 (4 * (k + 1)) :=
    bv32_add_step out k 1 (by omega)
  let r0 := d.regs.set .x7 (c.sshiftRight 31)
  have s0 := C0Reach.step_alu (d := d) (regs' := r0) (sgh_fd 0 0x5c8)
    (by simp [c0EvalAluOp, r0, ht1])
  have s1s := C0Reach.step_lw (d := { d with regs := r0 }) (sgh_fd 1 0x5cc)
    (by simp [r0, ha1]) hw halK
  let r1 := r0.set .x13 wk
  let r2 := ((r1.set .x13 s1).set .x14 k1).set .x6 c1
  have s2s := C0Reach.step_aluList (d := { d with regs := r1 }) (i := 0x5ce / 2) (regs' := r2)
    (ops := sgPropAluOps) (by rw [c0TextHws_length]; decide) sgAddTermAlu1_ok
    (by simp [sgPropAluOps, c0EvalAluList, c0EvalAluOp, r2, r1, r0, ht1, s1, k1, c1])
  let r3 := (((r2.set .x13 s2).set .x14 k2).set .x6 (c1 + termSgn)).set .x6 c2
  have s3s := C0Reach.step_aluList (d := { d with regs := r2 }) (i := 0x5d8 / 2) (regs' := r3)
    (ops := sgAddTermAlu2Ops) (by rw [c0TextHws_length]; decide) sgAddTermAlu2_ok
    (by simp [sgAddTermAlu2Ops, c0EvalAluList, c0EvalAluOp, r3, r2, r1, r0, ha5, htp, s2, k2, c2])
  have hr3_13 : r3.get .x13 = s2 := by simp [r3]
  have ⟨hm', s4s⟩ := C0Reach.step_sw_words (d := { d with regs := r3 }) (ws := ws) (R := R)
    (sgh_fd 9 0x5e2) hmem (k := k) hk (by omega) hal (by simp [r3, r2, r1, r0, ha1])
  let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * k)) 4 s2.toInt
  let r4 := r3.set .x11 (out + BitVec.ofNat 32 (4 * (k + 1)))
  have s5s := C0Reach.step_alu (d := { d with regs := r3, dmem := dm' }) (regs' := r4)
    (sgh_fd 10 0x5e4) (by simp [c0EvalAluOp, r4, r3, r2, r1, r0, ha1, hadd4])
  have s6s := C0Reach.step_jalr (d := { d with regs := r4, dmem := dm' }) (sgh_fd 11 0x5e6)
  have hx26' : r4.get .x26 = retPc := by simp [r4, r3, r2, r1, r0, hx26]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨dm', r4,
    by change dm' =⋆ Eq ((words32ToBytes (ws.set k s2)).At out) ⋆ R; simpa only [hr3_13] using hm',
    fun r h6 h7 h11 h13 h14 => by
      simp [r4, r3, r2, r1, r0, RegFile.get_set_of_ne, h6.symm, h7.symm, h11.symm, h13.symm,
        h14.symm],
    by simp [r4], by simp [r4, r3]; rfl, ?_⟩
  rw [hr3_13] at s4s
  have hall := s0 ▸₀ (s1s ▸₀ (s2s.trans (s3s.trans (s4s ▸₀ s5s ▸₀ s6s))))
  refine hall.cast (by simp only [hx26', hretEq, RegFile.set_x0]) ?_
  simp only [sgAddTermLeak, sgPropAluOps, sgAddTermAlu2Ops, c0AluListLeak, hx26', hretEq,
    List.cons_append, List.nil_append]
  rfl

theorem sgProp2_reach {d : MachineData 32} {out c retPc : BitVec 32}
    {ws : List (BitVec 32)} {k : Nat} {R : Mem 32 → Prop}
    (hk1 : k + 1 < ws.length) (hlen : ws.length = 8) (hal : out.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (ha1 : d.regs.get .x11 = out + BitVec.ofNat 32 (4 * k))
    (ht1 : d.regs.get .x6 = c) (hx26 : d.regs.get .x26 = retPc)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At out) ⋆ R) :
    let p0 := sgPropStep (ws[k]'(by omega)) c
    let p1 := sgPropStep (ws[k + 1]'hk1) p0.2
    ∃ dm2 r',
      (dm2 =⋆ Eq ((words32ToBytes ((ws.set k p0.1).set (k + 1) p1.1)).At out) ⋆ R) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r'.get r = d.regs.get r) ∧
      r'.get .x11 = out + BitVec.ofNat 32 (4 * (k + 2)) ∧ r'.get .x6 = p1.2 ∧
      C0Reach ⟨d, Int64.ofNat 0x5e8⟩
        ⟨{ d with regs := r', dmem := dm2 }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (sgProp2Leak (out + BitVec.ofNat 32 (4 * k)) retPc) := by
  let w0 := ws[k]'(by omega)
  let w1 := ws[k + 1]'hk1
  let p0 := sgPropStep w0 c
  let p1 := sgPropStep w1 p0.2
  have hw0 : HasWord32 d.dmem (out + BitVec.ofNat 32 (4 * k)) w0 :=
    hasWords32_of_sep hmem (by omega) k (by omega)
  have hal0 : (out + BitVec.ofNat 32 (4 * k)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hal1 : (out + BitVec.ofNat 32 (4 * (k + 1))).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hadd4 : out + BitVec.ofNat 32 (4 * k) + 4#32 = out + BitVec.ofNat 32 (4 * (k + 1)) :=
    bv32_add_step out k 1 (by omega)
  have hadd8 : out + BitVec.ofNat 32 (4 * k) + 8#32 = out + BitVec.ofNat 32 (4 * (k + 2)) :=
    bv32_add_step out k 2 (by omega)
  let r0 := d.regs.set .x7 (c.sshiftRight 31)
  have s0 := C0Reach.step_alu (d := d) (regs' := r0) (sgh_fd 12 0x5e8)
    (by simp [c0EvalAluOp, r0, ht1])
  have s1 := C0Reach.step_lw (d := { d with regs := r0 }) (sgh_fd 13 0x5ec)
    (by simp [r0, ha1]) hw0 hal0
  let r1 := r0.set .x13 w0
  let k0 : BitVec 32 := if p0.1.ult c then 1#32 else 0#32
  let r2 := ((r1.set .x13 p0.1).set .x14 k0).set .x6 p0.2
  have s2 := C0Reach.step_aluList (d := { d with regs := r1 }) (i := 0x5ee / 2) (regs' := r2)
    (ops := sgPropAluOps) (by rw [c0TextHws_length]; decide) sgProp2Alu1_ok
    (by simp [sgPropAluOps, c0EvalAluList, c0EvalAluOp, r2, r1, r0, ht1, p0, sgPropStep, k0])
  have hr2_13 : r2.get .x13 = p0.1 := by simp [r2]
  have ⟨hm1, s3⟩ := C0Reach.step_sw_words (d := { d with regs := r2 }) (ws := ws) (R := R)
    (sgh_fd 17 0x5f8) hmem (k := k) (by omega) (by omega) hal (by simp [r2, r1, r0, ha1])
  let dm1 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * k)) 4 p0.1.toInt
  have hm1' : dm1 =⋆ Eq ((words32ToBytes (ws.set k p0.1)).At out) ⋆ R := by
    simpa only [hr2_13] using hm1
  have hw1 : HasWord32 dm1 (out + BitVec.ofNat 32 (4 * (k + 1))) w1 := by
    have h := hasWords32_of_sep hm1' (by simp [hlen]) (k + 1) (by simp; omega)
    simpa [w1, List.getElem_set_ne (by omega : k ≠ k + 1)] using h
  let r3 := r2.set .x7 (p0.2.sshiftRight 31)
  have s4 := C0Reach.step_alu (d := { d with regs := r2, dmem := dm1 }) (regs' := r3)
    (sgh_fd 18 0x5fa) (by simp [c0EvalAluOp, r3, r2])
  have s5 := C0Reach.step_lw (d := { d with regs := r3, dmem := dm1 }) (sgh_fd 19 0x5fe)
    (by simp [r3, r2, r1, r0, ha1, hadd4]) hw1 hal1
  let r4 := r3.set .x13 w1
  let k1 : BitVec 32 := if p1.1.ult p0.2 then 1#32 else 0#32
  let r5 := ((r4.set .x13 p1.1).set .x14 k1).set .x6 p1.2
  have s6 := C0Reach.step_aluList (d := { d with regs := r4, dmem := dm1 }) (i := 0x600 / 2)
    (regs' := r5) (ops := sgPropAluOps) (by rw [c0TextHws_length]; decide) sgProp2Alu2_ok
    (by simp [sgPropAluOps, c0EvalAluList, c0EvalAluOp, r5, r4, r3, r2, p1, sgPropStep, k1])
  have hr5_13 : r5.get .x13 = p1.1 := by simp [r5]
  have ⟨hm2, s7⟩ := C0Reach.step_sw_words (d := { d with regs := r5, dmem := dm1 })
    (ws := ws.set k p0.1) (R := R) (sgh_fd 23 0x60a) hm1' (k := k + 1) (by simp; omega)
    (by simp [hlen]) hal (by simp [r5, r4, r3, r2, r1, r0, ha1, hadd4])
  let dm2 := Mem.storeInt dm1 (out + BitVec.ofNat 32 (4 * (k + 1))) 4 p1.1.toInt
  let r6 := r5.set .x11 (out + BitVec.ofNat 32 (4 * (k + 2)))
  have s8 := C0Reach.step_alu (d := { d with regs := r5, dmem := dm2 }) (regs' := r6)
    (sgh_fd 24 0x60c) (by simp [c0EvalAluOp, r6, r5, r4, r3, r2, r1, r0, ha1, hadd8])
  have s9 := C0Reach.step_jalr (d := { d with regs := r6, dmem := dm2 }) (sgh_fd 25 0x60e)
  have hx26' : r6.get .x26 = retPc := by simp [r6, r5, r4, r3, r2, r1, r0, hx26]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨dm2, r6, by simpa only [hr5_13] using hm2,
    fun r h6 h7 h11 h13 h14 => by
      simp [r6, r5, r4, r3, r2, r1, r0, RegFile.get_set_of_ne, h6.symm, h7.symm, h11.symm, h13.symm,
        h14.symm],
    by simp [r6], by simp [r6, r5]; rfl, ?_⟩
  rw [hr2_13] at s3
  rw [hr5_13] at s7
  have hall := s0 ▸₀ s1 ▸₀ (s2.trans (s3 ▸₀ s4 ▸₀ s5 ▸₀ (s6.trans (s7 ▸₀ s8 ▸₀ s9))))
  refine hall.cast (by simp only [hx26', hretEq, RegFile.set_x0]) ?_
  simp only [sgProp2Leak, sgPropAluOps, c0AluListLeak, hx26', hretEq, hadd4,
    List.cons_append, List.nil_append]
  rfl

/-! ## 3. One Signed Solinas Fold Pass (`0x586..0x5c0`) -/

/-- Exact `CtProfile.bao1x` leakage of one signed fold pass (`0x586..0x5c0`). -/
noncomputable def sgFoldPassLeak (out : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [ .fetch 0x586#32 4, .fetch 0x58a#32 4, .fetch 0x58e#32 4
  , .fetch 0x592#32 2, .load out .W32, .fetch 0x594#32 2, .fetch 0x596#32 4
  , .fetch 0x59a#32 4, .fetch 0x59e#32 2, .store out .W32
  , .fetch 0x5a0#32 4, .fetch 0x5a4#32 4, .jump ] ++
  sgProp2Leak (out + 4#32) 0x5a8#32 ++
  [.fetch 0x5a8#32 4, .jump] ++
  sgAddTermLeak (out + 12#32) 0x5ac#32 ++
  [.fetch 0x5ac#32 4, .jump] ++
  sgProp2Leak (out + 16#32) 0x5b0#32 ++
  [.fetch 0x5b0#32 4, .jump] ++
  sgAddTermLeak (out + 24#32) 0x5b4#32 ++
  [.fetch 0x5b4#32 2, .fetch 0x5b6#32 2, .fetch 0x5b8#32 4, .jump] ++
  sgAddTermLeak (out + 28#32) 0x5bc#32 ++
  [.fetch 0x5bc#32 2, .fetch 0x5be#32 2, .fetch 0x5c0#32 4, .branch taken]

theorem sgFoldPass_prelude {d : MachineData 32} {out c w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32}
    {R : Mem 32 → Prop} (hal : out.toNat % 4 = 0)
    (ha0 : d.regs.get .x10 = out) (ht0 : d.regs.get .x5 = c)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes [w0, w1, w2, w3, w4, w5, w6, w7]).At out) ⋆ R) :
    let p0 := sgPropStep w0 c
    let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 p0.1.toInt
    ∃ r',
      (dm0 =⋆ Eq ((words32ToBytes [p0.1, w1, w2, w3, w4, w5, w6, w7]).At out) ⋆ R) ∧
      (∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r'.get r = d.regs.get r) ∧
      r'.get .x3 = c.sshiftRight 31 ∧ r'.get .x15 = 0#32 - c ∧
      r'.get .x4 = (0#32 - c).sshiftRight 31 ∧ r'.get .x6 = p0.2 ∧ r'.get .x11 = out + 4#32 ∧
      C0Reach ⟨d, Int64.ofNat 0x586⟩ ⟨{ d with regs := r', dmem := dm0 }, Int64.ofNat 0x5a4⟩
        [ .fetch 0x586#32 4, .fetch 0x58a#32 4, .fetch 0x58e#32 4
        , .fetch 0x592#32 2, .load out .W32, .fetch 0x594#32 2, .fetch 0x596#32 4
        , .fetch 0x59a#32 4, .fetch 0x59e#32 2, .store out .W32, .fetch 0x5a0#32 4 ] := by
  let cSgn := c.sshiftRight 31
  let negC := 0#32 - c
  let negCSgn := negC.sshiftRight 31
  let p0 := sgPropStep w0 c
  let k0 : BitVec 32 := if p0.1.ult c then 1#32 else 0#32
  obtain ⟨r0, hr0⟩ : ∃ r, ((d.regs.set .x3 cSgn).set .x15 negC).set .x4 negCSgn = r := ⟨_, rfl⟩
  have s0 := C0Reach.step_aluList (d := d) (i := 0x586 / 2) (regs' := r0) (ops := sgFoldPreOps)
    (by rw [c0TextHws_length]; decide) sgFoldPre_ok
    (by simp [sgFoldPreOps, c0EvalAluList, c0EvalAluOp, ← hr0, ht0, cSgn, negC, negCSgn])
  have hr0_keep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x15 → r0.get r = d.regs.get r :=
    fun r h3 h4 h15 => by
      rw [← hr0]
      simp [RegFile.get_set_of_ne, h3.symm, h4.symm, h15.symm]
  have hw0 : HasWord32 d.dmem out w0 := by
    simpa using hasWords32_of_sep hmem (by simp) 0 (by simp)
  have s1 := C0Reach.step_lw (d := { d with regs := r0 }) (sgm_fd 28 0x592)
    (by rw [hr0_keep .x10 (by decide) (by decide) (by decide), ha0]; simp) hw0 hal
  obtain ⟨r1, hr1⟩ : ∃ r, r0.set .x13 w0 = r := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, ((r1.set .x13 p0.1).set .x14 k0).set .x6 p0.2 = r := ⟨_, rfl⟩
  have s2 := C0Reach.step_aluList (d := { d with regs := r1 }) (i := 0x594 / 2) (regs' := r2)
    (ops := sgFoldLimb0Ops) (by rw [c0TextHws_length]; decide) sgFoldLimb0_ok
    (by
      have h3 : r1.get .x3 = cSgn := by
        rw [← hr1, ← hr0]
        simp
      have h5 : r1.get .x5 = c := by
        rw [← hr1, RegFile.get_set_of_ne _ (by decide),
          hr0_keep .x5 (by decide) (by decide) (by decide), ht0]
      have h13 : r1.get .x13 = w0 := by
        rw [← hr1]
        simp
      simp [sgFoldLimb0Ops, c0EvalAluList, c0EvalAluOp, ← hr2, h3, h5, h13, p0, sgPropStep, k0,
        cSgn])
  have hr2_keep : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r2.get r = d.regs.get r := fun r h3 h4 h6 h13 h14 h15 => by
    rw [← hr2, ← hr1]
    simp [RegFile.get_set_of_ne, h6.symm, h13.symm, h14.symm, hr0_keep r h3 h4 h15]
  have hr2_13 : r2.get .x13 = p0.1 := by
    rw [← hr2]
    simp
  have ⟨hm0, s3⟩ := C0Reach.step_sw_words (d := { d with regs := r2 })
    (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) (R := R) (sgm_fd 32 0x59e) hmem (k := 0) (by simp)
    (by simp) hal
    (by rw [hr2_keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ha0]
        simp)
  let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 p0.1.toInt
  obtain ⟨r3, hr3⟩ : ∃ r, r2.set .x11 (out + 4#32) = r := ⟨_, rfl⟩
  have s4 := C0Reach.step_alu (d := { d with regs := r2, dmem := dm0 }) (regs' := r3)
    (sgm_fd 33 0x5a0)
    (by rw [← hr3]
        simp [c0EvalAluOp, hr2_keep .x10 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), ha0])
  refine ⟨r3, by simpa only [hr2_13, List.set_cons_zero] using hm0,
    fun r h3 h4 h6 h11 h13 h14 h15 => by
      rw [← hr3, RegFile.get_set_of_ne _ h11.symm, hr2_keep r h3 h4 h6 h13 h14 h15],
    by rw [← hr3, ← hr2, ← hr1, ← hr0]; simp [cSgn],
    by rw [← hr3, ← hr2, ← hr1, ← hr0]; simp [negC],
    by rw [← hr3, ← hr2, ← hr1, ← hr0]; simp [negCSgn, negC],
    by rw [← hr3, ← hr2]; simp; rfl,
    by rw [← hr3]; simp, ?_⟩
  rw [hr2_13] at s3
  have hp0 : c0AluListEndPc (Int64.ofNat (2 * (0x586 / 2))) sgFoldPreOps =
      Int64.ofNat 0x592 := by
    simp only [sgFoldPreOps]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hp2 : c0AluListEndPc (Int64.ofNat (2 * (0x594 / 2))) sgFoldLimb0Ops =
      Int64.ofNat 0x59e := by
    simp only [sgFoldLimb0Ops]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL0 : c0AluListLeak (Int64.ofNat (2 * (0x586 / 2))) sgFoldPreOps =
      [.fetch 0x586#32 4, .fetch 0x58a#32 4, .fetch 0x58e#32 4] := by
    simp only [sgFoldPreOps]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL2 : c0AluListLeak (Int64.ofNat (2 * (0x594 / 2))) sgFoldLimb0Ops =
      [.fetch 0x594#32 2, .fetch 0x596#32 4, .fetch 0x59a#32 4] := by
    simp only [sgFoldLimb0Ops]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hst1 : (⟨{ d with regs := r0.set .x13 w0 }, Int64.ofNat 0x594⟩ : MachineState 32) =
      ⟨{ d with regs := r1 }, Int64.ofNat (2 * (0x594 / 2))⟩ := by
    rw [hr1]
  have hall :=
    s0.trans_eq (by rw [hp0])
    (s1.trans_eq ((c0_nextPc_eq_state (by decide)).trans hst1)
    (s2.trans_eq (by rw [hp2])
    (s3.trans_eq (c0_nextPc_eq_state (by decide))
    (s4.cast (c0_nextPc_eq_state (by decide)) rfl))))
  refine hall.cast rfl ?_
  rw [hL0, hL2]
  simp only [List.cons_append, List.nil_append, show out + BitVec.ofNat 32 (4 * 0) = out by simp,
    show (Int64.ofNat 0x592).toBitVec.setWidth 32 = 0x592#32 from rfl,
    show (Int64.ofNat 0x59e).toBitVec.setWidth 32 = 0x59e#32 from rfl,
    show (Int64.ofNat 0x5a0).toBitVec.setWidth 32 = 0x5a0#32 from rfl]

theorem jal_state_eq (md : MachineData 32) (pc sz : Nat) (imm : Int64)
    (ret32 : BitVec 32) (tgt : Nat)
    (h1 : (Int64.ofNat pc).toBitVec.setWidth 32 + BitVec.ofNat 32 sz = ret32)
    (h2 : Int64.ofBitVec (((Int64.ofNat pc + imm).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat tgt) :
    let nextPc32 := (Int64.ofNat pc).toBitVec.setWidth 32 + BitVec.ofNat 32 sz
    let tgtPc := Int64.ofBitVec (((Int64.ofNat pc + imm).toBitVec.setWidth 32).zeroExtend 64)
    (⟨{ md with regs := md.regs.set .x26 nextPc32 }, tgtPc⟩ : MachineState 32) =
    ⟨{ md with regs := md.regs.set .x26 ret32 }, Int64.ofNat tgt⟩ := by
  dsimp only
  rw [h1, h2]

theorem ret_state_eq (md : MachineData 32) (ret32 : BitVec 32) (n : Nat)
    (h : Int64.ofBitVec (ret32.zeroExtend 64) = Int64.ofNat n) :
    (⟨md, Int64.ofBitVec (ret32.zeroExtend 64)⟩ : MachineState 32) = ⟨md, Int64.ofNat n⟩ := by
  rw [h]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
