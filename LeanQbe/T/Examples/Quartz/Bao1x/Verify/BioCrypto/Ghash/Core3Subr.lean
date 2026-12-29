/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Decode
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 Shoup-22 Lookup & Block-Loop Subroutines (`BioCrypto.Ghash.Core3Subr`)

Symbolic `Kraken.RISCV.CT` (`CtReach`) correctness and constant-time proofs for `step12_xor`
(`0x1f8`), `step22_xor` (`0x198`), and `block_loop_hot` (`0x11c` → `0x190`, arbitrary `N ≥ 1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `extBusLeak`, `GhashPureLeak`, O(1) Opcode Steppers & SRAM Predicates -/

/-- External (non-private-SRAM, `addr ≥ 0x1000`) projection of a `LeakTrace`. -/
noncomputable def extBusLeak (L : LeakTrace 32) : LeakTrace 32 :=
  L.filter fun
    | .load a _ => 0x1000 ≤ a.toNat
    | .store a _ => 0x1000 ≤ a.toNat
    | _ => true

@[simp] theorem extBusLeak_nil : extBusLeak [] = [] := rfl

@[simp] theorem extBusLeak_append (a b : LeakTrace 32) :
    extBusLeak (a ++ b) = extBusLeak a ++ extBusLeak b :=
  List.filter_append ..

theorem extBusLeak_cons_fetch (pc : BitVec 32) (sz : Nat) (t : LeakTrace 32) :
    extBusLeak (.fetch pc sz :: t) = .fetch pc sz :: extBusLeak t := rfl

theorem extBusLeak_cons_localLoad (a : BitVec 32) (mw : MemWidth) (t : LeakTrace 32)
    (h : a.toNat < 0x1000) : extBusLeak (.load a mw :: t) = extBusLeak t := by
  simp [extBusLeak, show ¬ (0x1000 ≤ a.toNat) by omega]

theorem extBusLeak_cons_localStore (a : BitVec 32) (mw : MemWidth) (t : LeakTrace 32)
    (h : a.toNat < 0x1000) : extBusLeak (.store a mw :: t) = extBusLeak t := by
  simp [extBusLeak, show ¬ (0x1000 ≤ a.toNat) by omega]

theorem extBusLeak_cons_extLoad (a : BitVec 32) (mw : MemWidth) (t : LeakTrace 32)
    (h : 0x1000 ≤ a.toNat) : extBusLeak (.load a mw :: t) = .load a mw :: extBusLeak t := by
  simp [extBusLeak, h]

theorem extBusLeak_cons_extStore (a : BitVec 32) (mw : MemWidth) (t : LeakTrace 32)
    (h : 0x1000 ≤ a.toNat) : extBusLeak (.store a mw :: t) = .store a mw :: extBusLeak t := by
  simp [extBusLeak, h]

theorem extBusLeak_cons_localSram_load {i : Nat} (hi : i < 844) (t : LeakTrace 32) :
    extBusLeak (.load (0x02D0#32 + BitVec.ofNat 32 (4 * i)) .W32 :: t) = extBusLeak t :=
  extBusLeak_cons_localLoad _ _ _ (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)

theorem extBusLeak_cons_localSram_store {i : Nat} (hi : i < 844) (t : LeakTrace 32) :
    extBusLeak (.store (0x02D0#32 + BitVec.ofNat 32 (4 * i)) .W32 :: t) = extBusLeak t :=
  extBusLeak_cons_localStore _ _ _ (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)

theorem extBusLeak_cons_jump (t : LeakTrace 32) :
    extBusLeak (.jump :: t) = .jump :: extBusLeak t := rfl

theorem extBusLeak_cons_jalr (ra : BitVec 32) (t : LeakTrace 32) :
    extBusLeak (.jalr ra :: t) = .jalr ra :: extBusLeak t := rfl

theorem extBusLeak_cons_branch (c : Bool) (t : LeakTrace 32) :
    extBusLeak (.branch c :: t) = .branch c :: extBusLeak t := rfl

private theorem ghashPureLeak_pair {pc sz : Nat} {ev : LeakEvent 32}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) (hev : GhashPureLeak [ev]) :
    GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, ev] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h2
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨hv, hn⟩
  · exact hev e h2

theorem ghashPureLeak_fetch {pc sz : Nat}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) : GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz] := by
  intro e he
  rcases List.mem_singleton.mp he with rfl
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨hv, hn⟩

theorem ghashPureLeak_fetch_jump {pc sz : Nat}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) : GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, .jump] :=
  ghashPureLeak_pair hv hn hlt (by simp [GhashPureLeak])

theorem ghashPureLeak_fetch_jalr {pc sz : Nat} {ra : BitVec 32}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) : GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, .jalr ra] :=
  ghashPureLeak_pair hv hn hlt (by simp [GhashPureLeak])

theorem ghashPureLeak_fetch_branch {pc sz : Nat} {c : Bool}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) : GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, .branch c] :=
  ghashPureLeak_pair hv hn hlt (by simp [GhashPureLeak])

theorem ghashPureLeak_fetch_load {pc sz : Nat} {a : BitVec 32} {mw : MemWidth}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) : GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, .load a mw] :=
  ghashPureLeak_pair hv hn hlt (by simp [GhashPureLeak])

theorem ghashPureLeak_fetch_store {pc sz : Nat} {a : BitVec 32} {mw : MemWidth}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) (ha : 0x02D0 ≤ a.toNat) :
    GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, .store a mw] :=
  ghashPureLeak_pair hv hn hlt (by simpa [GhashPureLeak] using ha)

theorem ghashPureLeak_fetch_sramStore {pc sz : Nat} {idx : Fin 844}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) :
    GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz,
      .store (0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ghashPureLeak_fetch_store hv hn hlt
    (by
        have := idx.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)

theorem ghashPureLeak_fetch_ctrl {pc sz : Nat} {ev : LeakEvent 32}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hlt : pc < 2 ^ 32) (hev : ∀ a mw, ev ≠ .store a mw ∧ ∀ p s, ev ≠ .fetch p s) :
    GhashPureLeak [.fetch (BitVec.ofNat 32 pc) sz, ev] :=
  ghashPureLeak_pair hv hn hlt fun e he => by
    rcases List.mem_singleton.mp he with rfl
    cases e with
    | fetch p s => exact absurd rfl ((hev 0#32 .W32).2 p s)
    | store a mw => exact absurd rfl (hev a mw).1
    | _ => trivial

/-- Flat-value ALU / immediate steppers (taking `hfd` before `hfit` so `pc, sz` unify first). -/
theorem ct_add_v {d : MachineData 32} {pc sz : Nat} {rd r1 r2 : Reg} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.ADD rd r1 r2⟩))
    (hv : v = d.regs.get r1 + d.regs.get r2) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_alu3 hfit hfd (Or.inl ⟨r1, r2, rfl, hv⟩)

theorem ct_sub_v {d : MachineData 32} {pc sz : Nat} {rd r1 r2 : Reg} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.SUB rd r1 r2⟩))
    (hv : v = d.regs.get r1 - d.regs.get r2) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_alu3 hfit hfd (Or.inr (Or.inl ⟨r1, r2, rfl, hv⟩))

theorem ct_xor_v {d : MachineData 32} {pc sz : Nat} {rd r1 r2 : Reg} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.XOR rd r1 r2⟩))
    (hv : v = d.regs.get r1 ^^^ d.regs.get r2) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_alu3 hfit hfd (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, hv⟩)))

theorem ct_or_v {d : MachineData 32} {pc sz : Nat} {rd r1 r2 : Reg} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.OR rd r1 r2⟩))
    (hv : v = d.regs.get r1 ||| d.regs.get r2) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_alu3 hfit hfd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, hv⟩))))

theorem ct_and_v {d : MachineData 32} {pc sz : Nat} {rd r1 r2 : Reg} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.AND rd r1 r2⟩))
    (hv : v = d.regs.get r1 &&& d.regs.get r2) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_alu3 hfit hfd (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl, hv⟩))))

theorem ct_addi_v {d : MachineData 32} {pc sz : Nat} {rd r1 : Reg} {imm : Int64} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.ADDI rd r1 (.int64 imm)⟩))
    (hv : v = d.regs.get r1 + imm.toBitVec.setWidth 32) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inl ⟨r1, imm, rfl, hv⟩)

theorem ct_lui_v {d : MachineData 32} {pc sz : Nat} {rd : Reg} {imm : Int64} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LUI rd (.int64 imm)⟩))
    (hv : v = imm.toBitVec.setWidth 32 <<< 12) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inr (Or.inl ⟨imm, rfl, hv⟩))

theorem ct_andi_v {d : MachineData 32} {pc sz : Nat} {rd r1 : Reg} {imm : Int64} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.ANDI rd r1 (.int64 imm)⟩))
    (hv : v = d.regs.get r1 &&& imm.toBitVec.setWidth 32) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl, hv⟩)))

theorem ct_ori_v {d : MachineData 32} {pc sz : Nat} {rd r1 : Reg} {imm : Int64} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.ORI rd r1 (.int64 imm)⟩))
    (hv : v = d.regs.get r1 ||| imm.toBitVec.setWidth 32) (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl, hv⟩))))

theorem ct_slli_v {d : MachineData 32} {pc sz : Nat} {rd r1 : Reg} {sh : Nat} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.SLLI rd r1 sh⟩))
    (hv : v = d.regs.get r1 <<< sh)
    (hfit : pc + sz < 2 ^ 32 := by decide) (hsh : sh < 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, sh, rfl, hsh, hv⟩)))))

theorem ct_srli_v {d : MachineData 32} {pc sz : Nat} {rd r1 : Reg} {sh : Nat} {v : BitVec 32}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨.SRLI rd r1 sh⟩))
    (hv : v = d.regs.get r1 >>> sh)
    (hfit : pc + sz < 2 ^ 32 := by decide) (hsh : sh < 32 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set rd v }, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz] :=
  ct_imm hfit hfd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1, sh, rfl, hsh, hv⟩)))))

theorem ct_lw_sram_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 844}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx.val))
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (m.sram idx), mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_lw_sram hcfg hdma hfit hfd haddr

theorem ct_sw_sram_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 844}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx.val))
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with sram := wordArrSet m.sram idx (regs.get rs2) }, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store (0x02D0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_sw_sram hcfg hdma hfit hfd haddr

theorem ct_lw_dma_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz i : Nat} {rd base : Reg} {off : Int64} (hi : i < m.dmaWords.length)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = m.dmaBase + BitVec.ofNat 32 (4 * i))
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd m.dmaWords[i], mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load (m.dmaBase + BitVec.ofNat 32 (4 * i)) .W32] :=
  ct_lw_dma hcfg hdma hi hfit hfd haddr

theorem ct_lw_mbCmd_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x50000004#32)
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd m.mbCmd, mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .load 0x50000004#32 .W32] :=
  ct_lw_mbCmd hcfg hdma hfit hfd haddr

theorem ct_lw_mbBody_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rd base : Reg} {off : Int64} {idx : Fin 16}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.LW rd { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 =
      0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val))
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs.set rd (m.mbBody idx), mkGhashMem m, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz,
       .load (0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_lw_mbBody hcfg hdma hfit hfd haddr

theorem ct_sw_mbBody_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {idx : Fin 16}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 =
      0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val))
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with mbBody := wordArrSet m.mbBody idx (regs.get rs2) }, csrs⟩,
        Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz,
       .store (0x5000000C#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
  ct_sw_mbBody hcfg hdma hfit hfd haddr

theorem ct_sw_mbAck_f {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc sz : Nat} {rs2 base : Reg} {off : Int64} {old : BitVec 32}
    (hack : m.mbAck? = some old)
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.SW rs2 { base := base, offset := .int64 off }⟩))
    (haddr : regs.get base + off.toBitVec.setWidth 32 = 0x50000008#32)
    (hfit : pc + sz < 2 ^ 32 := by decide) :
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem { m with mbAck? := some (regs.get rs2) }, csrs⟩, Int64.ofNat (pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .store 0x50000008#32 .W32] :=
  ct_sw_mbAck hcfg hdma hack hfit hfd haddr

/-- Read a 4-word `BioWords4` block from Core 3 SRAM starting at word index `wIdx`. -/
noncomputable def sramWords4 (sram : Fin 844 → BitVec 32) (wIdx : Nat)
    (h : wIdx + 3 < 844) : BioWords4 :=
  (sram ⟨wIdx, by omega⟩, sram ⟨wIdx + 1, by omega⟩,
   sram ⟨wIdx + 2, by omega⟩, sram ⟨wIdx + 3, by omega⟩)

/-- Write a 4-word `BioWords4` block into Core 3 SRAM starting at `wIdx`. -/
noncomputable def sramSet4 (sram : Fin 844 → BitVec 32) (wIdx : Nat) (h : wIdx + 3 < 844)
    (w : BioWords4) : Fin 844 → BitVec 32 :=
  wordArrSet (wordArrSet (wordArrSet (wordArrSet sram ⟨wIdx, by omega⟩ w.1)
    ⟨wIdx + 1, by omega⟩ w.2.1) ⟨wIdx + 2, by omega⟩ w.2.2.1) ⟨wIdx + 3, by omega⟩ w.2.2.2

theorem sramWords4_sramSet4_same (sram : Fin 844 → BitVec 32) (wIdx : Nat)
    (h : wIdx + 3 < 844) (w : BioWords4) :
    sramWords4 (sramSet4 sram wIdx h w) wIdx h = w := by
  rcases w with ⟨w0, w1, w2, w3⟩
  simp [sramWords4, sramSet4, wordArrSet]

theorem sramSet4_apply_outside (sram : Fin 844 → BitVec 32) (wIdx : Nat)
    (h : wIdx + 3 < 844) (w : BioWords4) (i : Fin 844)
    (hout : i.val < wIdx ∨ wIdx + 4 ≤ i.val) :
    sramSet4 sram wIdx h w i = sram i := by
  dsimp only [sramSet4]
  repeat rw [wordArrSet_ne _ (fun heq => by
      have := congrArg Fin.val heq
      dsimp only at this
      omega)]

/-- Core 3 SRAM holds the full `2^w`-entry Shoup table for field element `v` at `baseWordIdx`. -/
def SramHasTable (sram : Fin 844 → BitVec 32) (baseWordIdx w : Nat) (v : BitVec 128) : Prop :=
  ∀ (idx : Nat) (_hidx : idx < 2 ^ w) (hfit : baseWordIdx + 4 * idx + 3 < 844),
    sramWords4 sram (baseWordIdx + 4 * idx) hfit = shoupTableEntry v w idx

/-- Core 3 SRAM holds all four Shoup-22 tables for key `h : BitVec 128`. -/
def SramHasShoupTables (sram : Fin 844 → BitVec 32) (h : BitVec 128) : Prop :=
  SramHasTable sram 12 4 (mulXIter 18 h) ∧
  SramHasTable sram 76 6 h ∧
  SramHasTable sram 332 6 (mulXIter 6 h) ∧
  SramHasTable sram 588 6 (mulXIter 12 h)

theorem sramHasTable_congr {s1 s2 : Fin 844 → BitVec 32} {base w : Nat} {v : BitVec 128}
    (ht : SramHasTable s1 base w v)
    (hEq : ∀ i : Fin 844, base ≤ i.val → i.val < base + 4 * 2 ^ w → s2 i = s1 i) :
    SramHasTable s2 base w v := fun idx hidx hfit => by
  dsimp only [sramWords4]
  rw [hEq ⟨base + 4 * idx, by omega⟩ (by
      dsimp only
      omega) (by
        dsimp only
        omega),
    hEq ⟨base + 4 * idx + 1, by omega⟩ (by
        dsimp only
        omega) (by
          dsimp only
          omega),
    hEq ⟨base + 4 * idx + 2, by omega⟩ (by
        dsimp only
        omega) (by
          dsimp only
          omega),
    hEq ⟨base + 4 * idx + 3, by omega⟩ (by
        dsimp only
        omega) (by
          dsimp only
          omega)]
  exact ht idx hidx hfit

theorem sramHasShoupTables_of_ge12 {s1 s2 : Fin 844 → BitVec 32} {h : BitVec 128}
    (ht : SramHasShoupTables s1 h)
    (hEq : ∀ i : Fin 844, 12 ≤ i.val → s2 i = s1 i) :
    SramHasShoupTables s2 h :=
  ⟨sramHasTable_congr ht.1 (fun i hi _ => hEq i (by omega)),
   sramHasTable_congr ht.2.1 (fun i hi _ => hEq i (by omega)),
   sramHasTable_congr ht.2.2.1 (fun i hi _ => hEq i (by omega)),
   sramHasTable_congr ht.2.2.2 (fun i hi _ => hEq i (by omega))⟩

/-- Extract `N` 4-word 128-bit blocks from a DMA word list starting at block index `blkIdx`. -/
def dmaBlocksFrom (ws : List (BitVec 32)) : Nat → Nat → List BioWords4
  | _, 0 => []
  | idx, n + 1 =>
    (ws.getD (4 * idx) 0#32, ws.getD (4 * idx + 1) 0#32,
     ws.getD (4 * idx + 2) 0#32, ws.getD (4 * idx + 3) 0#32) ::
    dmaBlocksFrom ws (idx + 1) n

/-- Flatten a list of 128-bit `BioWords4` blocks into a 32-bit DMA word list. -/
def blocksToDmaWords : List BioWords4 → List (BitVec 32)
  | [] => []
  | (w0, w1, w2, w3) :: rest => w0 :: w1 :: w2 :: w3 :: blocksToDmaWords rest

theorem blocksToDmaWords_length (bs : List BioWords4) :
    (blocksToDmaWords bs).length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨w0, w1, w2, w3⟩
    simp [blocksToDmaWords, ih]
    omega

theorem dmaBlocksFrom_blocksToDmaWords (bs : List BioWords4) :
    dmaBlocksFrom (blocksToDmaWords bs) 0 bs.length = bs := by
  suffices h : ∀ pre rest : List BioWords4,
      dmaBlocksFrom (blocksToDmaWords (pre ++ rest)) pre.length rest.length = rest by
    simpa using h [] bs
  intro pre rest
  induction rest generalizing pre with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨w0, w1, w2, w3⟩
    have hpre := blocksToDmaWords_length pre
    have hcat : blocksToDmaWords (pre ++ (w0, w1, w2, w3) :: rest) =
        blocksToDmaWords pre ++ w0 :: w1 :: w2 :: w3 :: blocksToDmaWords rest := by
      clear ih hpre
      induction pre with
      | nil => rfl
      | cons p ps ihp =>
        rcases p with ⟨a, b, c, d⟩
        simp [blocksToDmaWords, ihp]
    have hget (k : Nat) (hk : k < 4) :
        (blocksToDmaWords (pre ++ (w0, w1, w2, w3) :: rest)).getD (4 * pre.length + k) 0#32 =
          [w0, w1, w2, w3].getD k 0#32 := by
      rw [hcat]
      have h1 : (blocksToDmaWords pre ++ w0 :: w1 :: w2 :: w3 :: blocksToDmaWords rest)[
          4 * pre.length + k]? = some ([w0, w1, w2, w3][k]'(by simpa using hk)) := by
        rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
        match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      simp [List.getD_eq_getElem?_getD, h1, hk]
    simp only [List.length_cons, dmaBlocksFrom]
    have h0 := hget 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
    have hstep := ih (pre ++ [(w0, w1, w2, w3)])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at hstep
    exact congrArg ((w0, w1, w2, w3) :: ·) hstep

/-! ## 2. Shared `LOOKUP_XOR`, `step12_xor` (`0x1f8`), and `step22_xor` (`0x198`) -/

private theorem ct_lookup_xor {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc wIdx : Nat} (hpc : pc + 16 < 2 ^ 32) (hfit : wIdx + 3 < 844)
    (ha2 : regs.get .x12 = 0x02D0#32 + BitVec.ofNat 32 (4 * wIdx))
    (hfd0 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (2, ⟨.LW .x13 { base := .x12, offset := .int64 0 }⟩))
    (hfd1 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.XOR .x8 .x8 .x13⟩))
    (hfd2 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 4)) =
      some (2, ⟨.LW .x13 { base := .x12, offset := .int64 4 }⟩))
    (hfd3 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 6)) =
      some (2, ⟨.XOR .x9 .x9 .x13⟩))
    (hfd4 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 8)) =
      some (2, ⟨.LW .x13 { base := .x12, offset := .int64 8 }⟩))
    (hfd5 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 10)) =
      some (2, ⟨.XOR .x10 .x10 .x13⟩))
    (hfd6 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 12)) =
      some (2, ⟨.LW .x13 { base := .x12, offset := .int64 12 }⟩))
    (hfd7 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 14)) =
      some (2, ⟨.XOR .x11 .x11 .x13⟩))
    (hv : ∀ k < 8, pc + 2 * k ∈ ghashValidPcs ∧
      isGhashClkPc (BitVec.ofNat 32 (pc + 2 * k)) = false) :
    ∃ Δ : LeakTrace 32,
      let t := sramWords4 m.sram wIdx hfit
      let regs' :=
        ((((regs.set .x8 (regs.get .x8 ^^^ t.1)).set .x9 (regs.get .x9 ^^^ t.2.1)).set
          .x10 (regs.get .x10 ^^^ t.2.2.1)).set .x11 (regs.get .x11 ^^^ t.2.2.2)).set
          .x13 t.2.2.2
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofNat (pc + 16)⟩ Δ ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ =
        [ BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 2), BitVec.ofNat 32 (pc + 4),
          BitVec.ofNat 32 (pc + 6), BitVec.ofNat 32 (pc + 8), BitVec.ofNat 32 (pc + 10),
          BitVec.ofNat 32 (pc + 12), BitVec.ofNat 32 (pc + 14) ] ∧
      extBusLeak Δ =
        [ .fetch (BitVec.ofNat 32 pc) 2, .fetch (BitVec.ofNat 32 (pc + 2)) 2,
          .fetch (BitVec.ofNat 32 (pc + 4)) 2, .fetch (BitVec.ofNat 32 (pc + 6)) 2,
          .fetch (BitVec.ofNat 32 (pc + 8)) 2, .fetch (BitVec.ofNat 32 (pc + 10)) 2,
          .fetch (BitVec.ofNat 32 (pc + 12)) 2, .fetch (BitVec.ofNat 32 (pc + 14)) 2 ] := by
  let t0 := m.sram ⟨wIdx, by omega⟩
  let t1 := m.sram ⟨wIdx + 1, by omega⟩
  let t2 := m.sram ⟨wIdx + 2, by omega⟩
  let t3 := m.sram ⟨wIdx + 3, by omega⟩
  let x8' := regs.get .x8 ^^^ t0
  let x9' := regs.get .x9 ^^^ t1
  let x10' := regs.get .x10 ^^^ t2
  let x11' := regs.get .x11 ^^^ t3
  have haddr (k : Nat) (hk : k < 4) : regs.get .x12 + BitVec.ofNat 32 (4 * k) =
      0x02D0#32 + BitVec.ofNat 32 (4 * (wIdx + k)) := by
    rw [ha2, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega)
  let r1 := regs.set .x13 t0
  let r2 := r1.set .x8 x8'
  let r3 := r2.set .x13 t1
  let r4 := r3.set .x9 x9'
  let r5 := r4.set .x13 t2
  let r6 := r5.set .x10 x10'
  let r7 := r6.set .x13 t3
  let r8 := r7.set .x11 x11'
  have s0 := ct_lw_sram (idx := ⟨wIdx, by omega⟩) (regs := regs) (csrs := csrs) hcfg hdma
    (by omega) hfd0 (by simpa using haddr 0 (by omega))
  have s1 := ct_xor_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := x8') hfd1 (by simp [r1, x8']) (by omega)
  have s2 := ct_lw_sram (idx := ⟨wIdx + 1, by omega⟩) (regs := r2) (csrs := csrs) hcfg hdma
    (by omega) hfd2 (by
        simp [r2, r1]
        simpa using haddr 1 (by omega))
  have s3 := ct_xor_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := x9') hfd3
    (by simp [r3, r2, r1, x9']) (by omega)
  have s4 := ct_lw_sram (idx := ⟨wIdx + 2, by omega⟩) (regs := r4) (csrs := csrs) hcfg hdma
    (by omega) hfd4 (by
        simp [r4, r3, r2, r1]
        simpa using haddr 2 (by omega))
  have s5 := ct_xor_v (d := ⟨r5, mkGhashMem m, csrs⟩) (v := x10') hfd5
    (by simp [r5, r4, r3, r2, r1, x10']) (by omega)
  have s6 := ct_lw_sram (idx := ⟨wIdx + 3, by omega⟩) (regs := r6) (csrs := csrs) hcfg hdma
    (by omega) hfd6 (by
        simp [r6, r5, r4, r3, r2, r1]
        simpa using haddr 3 (by omega))
  have s7 := ct_xor_v (d := ⟨r7, mkGhashMem m, csrs⟩) (v := x11') hfd7
    (by simp [r7, r6, r5, r4, r3, r2, r1, x11']) (by omega)
  have hall := s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))))
  have hrEq : r8 =
      ((((regs.set .x8 x8').set .x9 x9').set .x10 x10').set .x11 x11').set .x13 t3 := by
    ext r
    simp only [r8, r7, r6, r5, r4, r3, r2, r1, RegFile.get_set]
    cases r <;> rfl
  change CtReach _ ⟨⟨r8, _, _⟩, _⟩ _ at hall
  rw [hrEq] at hall
  refine ⟨_, hall, ?_, by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append], ?_⟩
  · repeat' apply ghashPureLeak_append
    · exact ghashPureLeak_fetch_load (hv 0 (by omega)).1 (hv 0 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch (hv 1 (by omega)).1 (hv 1 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch_load (hv 2 (by omega)).1 (hv 2 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch (hv 3 (by omega)).1 (hv 3 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch_load (hv 4 (by omega)).1 (hv 4 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch (hv 5 (by omega)).1 (hv 5 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch_load (hv 6 (by omega)).1 (hv 6 (by omega)).2 (by omega)
    · exact ghashPureLeak_fetch (hv 7 (by omega)).1 (hv 7 (by omega)).2 (by omega)
  · simp only [extBusLeak_cons_fetch,
      extBusLeak_cons_localSram_load (show wIdx < 844 by omega),
      extBusLeak_cons_localSram_load (show wIdx + 1 < 844 by omega),
      extBusLeak_cons_localSram_load (show wIdx + 2 < 844 by omega),
      extBusLeak_cons_localSram_load (show wIdx + 3 < 844 by omega),
      extBusLeak_nil, List.cons_append, List.nil_append]

/-- Exact 22-instruction PC trace of `step12_xor` (`0x1f8..0x228`). -/
def step12Pcs : List (BitVec 32) :=
  [ 0x1f8#32, 0x1fc#32, 0x1fe#32,
    0x200#32, 0x202#32, 0x204#32, 0x206#32, 0x208#32, 0x20a#32, 0x20c#32, 0x20e#32,
    0x210#32, 0x214#32,
    0x218#32, 0x21a#32, 0x21c#32, 0x21e#32, 0x220#32, 0x222#32, 0x224#32, 0x226#32,
    0x228#32 ]

noncomputable def step12ExtLeak (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x1f8#32 4, .fetch 0x1fc#32 2, .fetch 0x1fe#32 2,
    .fetch 0x200#32 2, .fetch 0x202#32 2, .fetch 0x204#32 2, .fetch 0x206#32 2,
    .fetch 0x208#32 2, .fetch 0x20a#32 2, .fetch 0x20c#32 2, .fetch 0x20e#32 2,
    .fetch 0x210#32 4, .fetch 0x214#32 4,
    .fetch 0x218#32 2, .fetch 0x21a#32 2, .fetch 0x21c#32 2, .fetch 0x21e#32 2,
    .fetch 0x220#32 2, .fetch 0x222#32 2, .fetch 0x224#32 2, .fetch 0x226#32 2,
    .fetch 0x228#32 2, .jalr ra ]

private theorem tableAddr_t2 (a4 : BitVec 32) :
    (a4 &&& (1008 : Int64).toBitVec.setWidth 32) + 0x0800#32 =
      0x02D0#32 + BitVec.ofNat 32 (4 * (332 + 4 * ((a4 >>> 4).toNat % 64))) := by
  change (a4 &&& 0x3F0#32) + 0x0800#32 = _
  rw [show a4 &&& 0x3F0#32 = ((a4 >>> 4) &&& 0x3F#32) <<< 4 by wnf_bv]
  have h1 : (((a4 >>> 4) &&& 0x3F#32) <<< 4).toNat = 16 * ((a4 >>> 4).toNat % 64) := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

private theorem tableAddr_t3 (a4 : BitVec 32) :
    ((a4 >>> 6) &&& (1008 : Int64).toBitVec.setWidth 32) ||| (1024 : Int64).toBitVec.setWidth 32 =
      0x02D0#32 + BitVec.ofNat 32 (4 * (76 + 4 * ((a4 >>> 10).toNat % 64))) := by
  have h1 :
      ((a4 >>> 6) &&& 0x3F0#32) ||| 0x400#32 = ((a4 >>> 6) &&& 0x3F0#32) + 0x400#32 := by wnf_bv
  have ha : (a4 >>> 6) &&& 0x3F0#32 = ((a4 >>> 10) &&& 0x3F#32) <<< 4 := by wnf_bv
  have h2 : (((a4 >>> 10) &&& 0x3F#32) <<< 4).toNat = 16 * ((a4 >>> 10).toNat % 64) := by wnf_omega
  change (((a4 >>> 6) &&& 0x3F0#32) ||| 0x400#32) = _
  rw [h1, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
  omega

private theorem tableAddr_t0 (a4 : BitVec 32) :
    (a4 &&& (240 : Int64).toBitVec.setWidth 32) ||| (768 : Int64).toBitVec.setWidth 32 =
      0x02D0#32 + BitVec.ofNat 32 (4 * (12 + 4 * ((a4 >>> 4).toNat % 16))) := by
  have h1 : (a4 &&& 0xF0#32) ||| 0x300#32 = (a4 &&& 0xF0#32) + 0x300#32 := by wnf_bv
  have ha : a4 &&& 0xF0#32 = ((a4 >>> 4) &&& 0xF#32) <<< 4 := by wnf_bv
  have h2 : (((a4 >>> 4) &&& 0xF#32) <<< 4).toNat = 16 * ((a4 >>> 4).toNat % 16) := by wnf_omega
  change ((a4 &&& 0xF0#32) ||| 0x300#32) = _
  rw [h1, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
  omega

private theorem tableAddr_t1 (a4 : BitVec 32) :
    ((a4 >>> 4) &&& (1008 : Int64).toBitVec.setWidth 32) + 0x0C00#32 =
      0x02D0#32 + BitVec.ofNat 32 (4 * (588 + 4 * ((a4 >>> 8).toNat % 64))) := by
  change ((a4 >>> 4) &&& 0x3F0#32) + 0x0C00#32 = _
  rw [show (a4 >>> 4) &&& 0x3F0#32 = ((a4 >>> 8) &&& 0x3F#32) <<< 4 by wnf_bv]
  have h1 : (((a4 >>> 8) &&& 0x3F#32) <<< 4).toNat = 16 * ((a4 >>> 8).toNat % 64) := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

private theorem tableAddr_t1_win0 (w0 : BitVec 32) :
    ((w0 <<< 4) &&& (1008 : Int64).toBitVec.setWidth 32) + 0x0C00#32 =
      0x02D0#32 + BitVec.ofNat 32 (4 * (588 + 4 * (w0.toNat % 64))) := by
  change ((w0 <<< 4) &&& 0x3F0#32) + 0x0C00#32 = _
  rw [show (w0 <<< 4) &&& 0x3F0#32 = (w0 &&& 0x3F#32) <<< 4 by wnf_bv]
  have h1 : ((w0 &&& 0x3F#32) <<< 4).toNat = 16 * (w0.toNat % 64) := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

/-- **`step12_xor` (`0x1f8` → `ra`, 22 instructions):**
XORs `T2[a4[9:4]]` and `T3[a4[15:10]]` into `(x8, x9, x10, x11)` (`step12Words4`). -/
theorem step12_xor_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {h : BitVec 128} {ra : BitVec 32}
    (hraEven : ra.toNat % 2 = 0)
    (ht0 : regs.get .x5 = 0x0800#32) (hra : regs.get .x1 = ra)
    (hT2 : SramHasTable m.sram 332 6 (mulXIter 6 h))
    (hT3 : SramHasTable m.sram 76 6 h) :
    ∃ (regs' : RegFile 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x1f8⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩ Δ ∧
      let z' := step12Words4 h (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
        (regs.get .x14)
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) = z' ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        regs'.get r = regs.get r) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = step12Pcs ∧
      extBusLeak Δ = step12ExtLeak ra := by
  let a4 := regs.get .x14
  let idx2 := (a4 >>> 4).toNat % 64
  let idx3 := (a4 >>> 10).toNat % 64
  let v0 := a4 &&& (1008 : Int64).toBitVec.setWidth 32
  let v1 := v0 + 0x0800#32
  let a4' := a4 >>> 6
  let r1 := regs.set .x12 v0
  let r2 := r1.set .x12 v1
  let r3 := r2.set .x14 a4'
  have s0 := ct_andi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := v0) dec_0x1f8.1 rfl
  have s1 := ct_add_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := v1) dec_0x1fc.1 (by simp [r1, v1, ht0])
  have s2 := ct_srli_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := a4') dec_0x1fe.1
    (by simp [r2, r1, a4', a4])
  obtain ⟨Δ2, hL2, hP2, hPc2, hExt2⟩ := ct_lookup_xor hcfg hdma (regs := r3) (pc := 0x200)
    (wIdx := 332 + 4 * idx2) (by omega) (by omega)
    (by
      simp only [r3, r2, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]
      exact tableAddr_t2 a4)
    dec_0x200.1 dec_0x202.1 dec_0x204.1 dec_0x206.1
    dec_0x208.1 dec_0x20a.1 dec_0x20c.1 dec_0x20e.1
    (fun k hk => match k, hk with
      | 0, _ => ⟨dec_0x200.2, by decide⟩ | 1, _ => ⟨dec_0x202.2, by decide⟩
      | 2, _ => ⟨dec_0x204.2, by decide⟩ | 3, _ => ⟨dec_0x206.2, by decide⟩
      | 4, _ => ⟨dec_0x208.2, by decide⟩ | 5, _ => ⟨dec_0x20a.2, by decide⟩
      | 6, _ => ⟨dec_0x20c.2, by decide⟩ | 7, _ => ⟨dec_0x20e.2, by decide⟩)
  let t2 := sramWords4 m.sram (332 + 4 * idx2) (by omega)
  let r4 := ((((r3.set .x8 (r3.get .x8 ^^^ t2.1)).set .x9 (r3.get .x9 ^^^ t2.2.1)).set
    .x10 (r3.get .x10 ^^^ t2.2.2.1)).set .x11 (r3.get .x11 ^^^ t2.2.2.2)).set .x13 t2.2.2.2
  let v3 := a4' &&& (1008 : Int64).toBitVec.setWidth 32
  let v4 := v3 ||| (1024 : Int64).toBitVec.setWidth 32
  let r5 := r4.set .x12 v3
  let r6 := r5.set .x12 v4
  have s3 := ct_andi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := v3) dec_0x210.1 (by simp [r4, r3, v3])
  have s4 := ct_ori_v (d := ⟨r5, mkGhashMem m, csrs⟩) (v := v4) dec_0x214.1 (by simp [r5, v4])
  obtain ⟨Δ3, hL3, hP3, hPc3, hExt3⟩ := ct_lookup_xor hcfg hdma (regs := r6) (pc := 0x218)
    (wIdx := 76 + 4 * idx3) (by omega) (by omega)
    (by
      simp only [r6, RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
      exact tableAddr_t3 a4)
    dec_0x218.1 dec_0x21a.1 dec_0x21c.1 dec_0x21e.1
    dec_0x220.1 dec_0x222.1 dec_0x224.1 dec_0x226.1
    (fun k hk => match k, hk with
      | 0, _ => ⟨dec_0x218.2, by decide⟩ | 1, _ => ⟨dec_0x21a.2, by decide⟩
      | 2, _ => ⟨dec_0x21c.2, by decide⟩ | 3, _ => ⟨dec_0x21e.2, by decide⟩
      | 4, _ => ⟨dec_0x220.2, by decide⟩ | 5, _ => ⟨dec_0x222.2, by decide⟩
      | 6, _ => ⟨dec_0x224.2, by decide⟩ | 7, _ => ⟨dec_0x226.2, by decide⟩)
  let t3 := sramWords4 m.sram (76 + 4 * idx3) (by omega)
  let rFin := ((((r6.set .x8 (r6.get .x8 ^^^ t3.1)).set .x9 (r6.get .x9 ^^^ t3.2.1)).set
    .x10 (r6.get .x10 ^^^ t3.2.2.1)).set .x11 (r6.get .x11 ^^^ t3.2.2.2)).set .x13 t3.2.2.2
  have sRet := ct_ret (d := ⟨rFin, mkGhashMem m, csrs⟩) (pc := 0x228) (sz := 2) (ra := ra)
    (by omega) hraEven dec_0x228.1 (by simp [rFin, r6, r5, r4, r3, r2, r1, hra])
  have hall := s0.trans (s1.trans (s2.trans (hL2.trans (s3.trans (s4.trans (hL3.trans sRet))))))
  refine ⟨rFin, _, hall, ?_, ?_, ?_, ?_, ?_⟩
  · have h2eq : t2 = shoupT2 h idx2 := hT2 idx2 (by omega) (by omega)
    have h3eq : t3 = shoupT3 h idx3 := hT3 idx3 (by omega) (by omega)
    simp only [rFin, r6, r5, r4, r3, r2, r1, RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, h2eq, h3eq]
    rfl
  · intro r h8 h9 h10 h11 h12 h13 h14
    simp only [rFin, r6, r5, r4, r3, r2, r1, RegFile.get_set_of_ne _ (Ne.symm h8),
      RegFile.get_set_of_ne _ (Ne.symm h9), RegFile.get_set_of_ne _ (Ne.symm h10),
      RegFile.get_set_of_ne _ (Ne.symm h11), RegFile.get_set_of_ne _ (Ne.symm h12),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14)]
  · repeat' apply ghashPureLeak_append
    · exact ghashPureLeak_fetch dec_0x1f8.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1fc.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1fe.2 (by decide) (by omega)
    · exact hP2
    · exact ghashPureLeak_fetch dec_0x210.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x214.2 (by decide) (by omega)
    · exact hP3
    · exact ghashPureLeak_fetch_jalr dec_0x228.2 (by decide) (by omega)
  · simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, hPc2, hPc3, step12Pcs,
      List.cons_append, List.nil_append]
  · simp only [extBusLeak_append, extBusLeak_cons_fetch, extBusLeak_cons_jalr, extBusLeak_nil,
      hExt2, hExt3, step12ExtLeak, List.cons_append, List.nil_append]

/-- Exact 18-instruction PC trace of `REDUCE_22` (`0x198..0x1c2`). -/
def reduce22Pcs : List (BitVec 32) :=
  [ 0x198#32, 0x19c#32, 0x1a0#32, 0x1a2#32, 0x1a4#32, 0x1a8#32, 0x1aa#32, 0x1ac#32, 0x1b0#32,
    0x1b2#32, 0x1b4#32, 0x1b6#32, 0x1b8#32, 0x1ba#32, 0x1bc#32, 0x1be#32, 0x1c0#32, 0x1c2#32 ]

noncomputable def reduce22ExtLeak : LeakTrace 32 :=
  [ .fetch 0x198#32 4, .fetch 0x19c#32 4, .fetch 0x1a0#32 2, .fetch 0x1a2#32 2,
    .fetch 0x1a4#32 4, .fetch 0x1a8#32 2, .fetch 0x1aa#32 2, .fetch 0x1ac#32 4,
    .fetch 0x1b0#32 2, .fetch 0x1b2#32 2, .fetch 0x1b4#32 2, .fetch 0x1b6#32 2,
    .fetch 0x1b8#32 2, .fetch 0x1ba#32 2, .fetch 0x1bc#32 2, .fetch 0x1be#32 2,
    .fetch 0x1c0#32 2, .fetch 0x1c2#32 2 ]

/-- Exact 62-instruction PC trace of `step22_xor` (`0x198..0x228`). -/
def step22Pcs : List (BitVec 32) :=
  reduce22Pcs ++
  [ 0x1c4#32, 0x1c8#32, 0x1cc#32,
    0x1d0#32, 0x1d2#32, 0x1d4#32, 0x1d6#32, 0x1d8#32, 0x1da#32, 0x1dc#32, 0x1de#32,
    0x1e0#32, 0x1e4#32, 0x1e6#32,
    0x1e8#32, 0x1ea#32, 0x1ec#32, 0x1ee#32, 0x1f0#32, 0x1f2#32, 0x1f4#32, 0x1f6#32 ] ++
  step12Pcs

noncomputable def step22ExtLeak (ra : BitVec 32) : LeakTrace 32 :=
  reduce22ExtLeak ++
  [ .fetch 0x1c4#32 4, .fetch 0x1c8#32 4, .fetch 0x1cc#32 4,
    .fetch 0x1d0#32 2, .fetch 0x1d2#32 2, .fetch 0x1d4#32 2, .fetch 0x1d6#32 2,
    .fetch 0x1d8#32 2, .fetch 0x1da#32 2, .fetch 0x1dc#32 2, .fetch 0x1de#32 2,
    .fetch 0x1e0#32 4, .fetch 0x1e4#32 2, .fetch 0x1e6#32 2,
    .fetch 0x1e8#32 2, .fetch 0x1ea#32 2, .fetch 0x1ec#32 2, .fetch 0x1ee#32 2,
    .fetch 0x1f0#32 2, .fetch 0x1f2#32 2, .fetch 0x1f4#32 2, .fetch 0x1f6#32 2 ] ++
  step12ExtLeak ra

private theorem reduce22_spec {regs : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} :
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, dm, csrs⟩, Int64.ofNat 0x198⟩
        ⟨⟨regs', dm, csrs⟩, Int64.ofNat 0x1c4⟩ reduce22ExtLeak ∧
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
        reduce22Words4 (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → r ≠ .x15 →
        regs'.get r = regs.get r) ∧
      GhashPureLeak reduce22ExtLeak ∧
      fetchPcsOfLeak reduce22ExtLeak = reduce22Pcs ∧
      extBusLeak reduce22ExtLeak = reduce22ExtLeak := by
  let s0 := regs.get .x8
  let s1 := regs.get .x9
  let a0 := regs.get .x10
  let a1 := regs.get .x11
  let a5_0 := s0 <<< 10
  let a3_0 := s1 <<< 10
  let s0_1 := s0 >>> 22
  let s0' := s0_1 ||| a3_0
  let a3_1 := a0 <<< 10
  let s1_1 := s1 >>> 22
  let s1' := s1_1 ||| a3_1
  let a3_2 := a1 <<< 10
  let a0_1 := a0 >>> 22
  let a0' := a0_1 ||| a3_2
  let a1_0 := a1 >>> 22
  let a1_1 := a1_0 ^^^ a5_0
  let a5_1 := a5_0 >>> 1
  let a1_2 := a1_1 ^^^ a5_1
  let a5_2 := a5_1 >>> 1
  let a1_3 := a1_2 ^^^ a5_2
  let a5_3 := a5_2 >>> 5
  let a1' := a1_3 ^^^ a5_3
  let r1 := regs.set .x15 a5_0
  let r2 := r1.set .x13 a3_0
  let r3 := r2.set .x8 s0_1
  let r4 := r3.set .x8 s0'
  let r5 := r4.set .x13 a3_1
  let r6 := r5.set .x9 s1_1
  let r7 := r6.set .x9 s1'
  let r8 := r7.set .x13 a3_2
  let r9 := r8.set .x10 a0_1
  let r10 := r9.set .x10 a0'
  let r11 := r10.set .x11 a1_0
  let r12 := r11.set .x11 a1_1
  let r13 := r12.set .x15 a5_1
  let r14 := r13.set .x11 a1_2
  let r15 := r14.set .x15 a5_2
  let r16 := r15.set .x11 a1_3
  let r17 := r16.set .x15 a5_3
  let r18 := r17.set .x11 a1'
  have i0 := ct_slli_v (d := ⟨regs, dm, csrs⟩) (v := a5_0) dec_0x198.1 rfl
  have i1 := ct_slli_v (d := ⟨r1, dm, csrs⟩) (v := a3_0) dec_0x19c.1 (by simp [r1, a3_0, s1])
  have i2 := ct_srli_v (d := ⟨r2, dm, csrs⟩) (v := s0_1) dec_0x1a0.1 (by simp [r2, r1, s0_1, s0])
  have i3 := ct_or_v (d := ⟨r3, dm, csrs⟩) (v := s0') dec_0x1a2.1 (by simp [r3, r2, s0'])
  have i4 := ct_slli_v (d := ⟨r4, dm, csrs⟩) (v := a3_1) dec_0x1a4.1
    (by simp [r4, r3, r2, r1, a3_1, a0])
  have i5 := ct_srli_v (d := ⟨r5, dm, csrs⟩) (v := s1_1) dec_0x1a8.1
    (by simp [r5, r4, r3, r2, r1, s1_1, s1])
  have i6 := ct_or_v (d := ⟨r6, dm, csrs⟩) (v := s1') dec_0x1aa.1 (by simp [r6, r5, s1'])
  have i7 := ct_slli_v (d := ⟨r7, dm, csrs⟩) (v := a3_2) dec_0x1ac.1
    (by simp [r7, r6, r5, r4, r3, r2, r1, a3_2, a1])
  have i8 := ct_srli_v (d := ⟨r8, dm, csrs⟩) (v := a0_1) dec_0x1b0.1
    (by simp [r8, r7, r6, r5, r4, r3, r2, r1, a0_1, a0])
  have i9 := ct_or_v (d := ⟨r9, dm, csrs⟩) (v := a0') dec_0x1b2.1 (by simp [r9, r8, a0'])
  have i10 := ct_srli_v (d := ⟨r10, dm, csrs⟩) (v := a1_0) dec_0x1b4.1
    (by simp [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, a1_0, a1])
  have i11 := ct_xor_v (d := ⟨r11, dm, csrs⟩) (v := a1_1) dec_0x1b6.1
    (by simp [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, a1_1])
  have i12 := ct_srli_v (d := ⟨r12, dm, csrs⟩) (v := a5_1) dec_0x1b8.1
    (by simp [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, a5_1])
  have i13 := ct_xor_v (d := ⟨r13, dm, csrs⟩) (v := a1_2) dec_0x1ba.1 (by simp [r13, r12, a1_2])
  have i14 := ct_srli_v (d := ⟨r14, dm, csrs⟩) (v := a5_2) dec_0x1bc.1 (by simp [r14, r13, a5_2])
  have i15 := ct_xor_v (d := ⟨r15, dm, csrs⟩) (v := a1_3) dec_0x1be.1 (by simp [r15, r14, a1_3])
  have i16 := ct_srli_v (d := ⟨r16, dm, csrs⟩) (v := a5_3) dec_0x1c0.1 (by simp [r16, r15, a5_3])
  have i17 := ct_xor_v (d := ⟨r17, dm, csrs⟩) (v := a1') dec_0x1c2.1 (by simp [r17, r16, a1'])
  have hall :=
    i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans (i7.trans
    (i8.trans (i9.trans (i10.trans (i11.trans (i12.trans (i13.trans (i14.trans
    (i15.trans (i16.trans i17))))))))))))))))
  refine ⟨r18, hall, ?_, ?_, ?_, by decide, by simp [extBusLeak, reduce22ExtLeak]⟩
  · simp only [r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4,
      RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rfl
  · intro r h8 h9 h10 h11 h13 h15
    simp only [r18, r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1,
      RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h9),
      RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h11),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h15)]
  · simp only [GhashPureLeak, reduce22ExtLeak, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨⟨dec_0x198.2, by decide⟩, ⟨dec_0x19c.2, by decide⟩, ⟨dec_0x1a0.2, by decide⟩,
      ⟨dec_0x1a2.2, by decide⟩, ⟨dec_0x1a4.2, by decide⟩, ⟨dec_0x1a8.2, by decide⟩,
      ⟨dec_0x1aa.2, by decide⟩, ⟨dec_0x1ac.2, by decide⟩, ⟨dec_0x1b0.2, by decide⟩,
      ⟨dec_0x1b2.2, by decide⟩, ⟨dec_0x1b4.2, by decide⟩, ⟨dec_0x1b6.2, by decide⟩,
      ⟨dec_0x1b8.2, by decide⟩, ⟨dec_0x1ba.2, by decide⟩, ⟨dec_0x1bc.2, by decide⟩,
      ⟨dec_0x1be.2, by decide⟩, ⟨dec_0x1c0.2, by decide⟩, ⟨dec_0x1c2.2, by decide⟩⟩

/-- **`step22_xor` (`0x198` → `ra`, 62 instructions):**
Runs `REDUCE_22` + `T0..T3` lookup-XOR (`step22Words4`). -/
theorem step22_xor_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {h : BitVec 128} {ra : BitVec 32}
    (hraEven : ra.toNat % 2 = 0)
    (htp : regs.get .x4 = 0x0C00#32) (ht0 : regs.get .x5 = 0x0800#32) (hra : regs.get .x1 = ra)
    (hTabs : SramHasShoupTables m.sram h) :
    ∃ (regs' : RegFile 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x198⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩ Δ ∧
      let z' := step22Words4 h (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
        (regs.get .x14)
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) = z' ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → regs'.get r = regs.get r) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = step22Pcs ∧
      extBusLeak Δ = step22ExtLeak ra := by
  let a4 := regs.get .x14
  let idx0 := (a4 >>> 4).toNat % 16
  let idx1 := (a4 >>> 8).toNat % 64
  obtain ⟨r0, hRed, hRedZ, hRedFr, hRedPure, hRedPc, hRedExt⟩ :=
    reduce22_spec (regs := regs) (dm := mkGhashMem m) (csrs := csrs)
  have hr0_14 : r0.get .x14 = a4 :=
    hRedFr .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr0_4 : r0.get .x4 = 0x0C00#32 := by
    rw [hRedFr .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htp]
  have hr0_5 : r0.get .x5 = 0x0800#32 := by
    rw [hRedFr .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht0]
  have hr0_1 : r0.get .x1 = ra := by
    rw [hRedFr .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra]
  let u0 := a4 &&& (240 : Int64).toBitVec.setWidth 32
  let u1 := u0 ||| (768 : Int64).toBitVec.setWidth 32
  let a4_1 := a4 >>> 4
  let r0a := r0.set .x12 u0
  let r0b := r0a.set .x12 u1
  let r0c := r0b.set .x14 a4_1
  have s0 := ct_andi_v (d := ⟨r0, mkGhashMem m, csrs⟩) (v := u0) dec_0x1c4.1 (by rw [hr0_14])
  have s1 := ct_ori_v (d := ⟨r0a, mkGhashMem m, csrs⟩) (v := u1) dec_0x1c8.1 (by simp [r0a, u1])
  have s2 := ct_srli_v (d := ⟨r0b, mkGhashMem m, csrs⟩) (v := a4_1) dec_0x1cc.1
    (by simp [r0b, r0a, hr0_14, a4_1])
  obtain ⟨Δ0, hL0, hP0, hPc0, hExt0⟩ := ct_lookup_xor hcfg hdma (regs := r0c) (pc := 0x1d0)
    (wIdx := 12 + 4 * idx0) (by omega) (by omega)
    (by
      simp only [r0c, r0b, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]
      exact tableAddr_t0 a4)
    dec_0x1d0.1 dec_0x1d2.1 dec_0x1d4.1 dec_0x1d6.1
    dec_0x1d8.1 dec_0x1da.1 dec_0x1dc.1 dec_0x1de.1
    (fun k hk => match k, hk with
      | 0, _ => ⟨dec_0x1d0.2, by decide⟩ | 1, _ => ⟨dec_0x1d2.2, by decide⟩
      | 2, _ => ⟨dec_0x1d4.2, by decide⟩ | 3, _ => ⟨dec_0x1d6.2, by decide⟩
      | 4, _ => ⟨dec_0x1d8.2, by decide⟩ | 5, _ => ⟨dec_0x1da.2, by decide⟩
      | 6, _ => ⟨dec_0x1dc.2, by decide⟩ | 7, _ => ⟨dec_0x1de.2, by decide⟩)
  let t0w := sramWords4 m.sram (12 + 4 * idx0) (by omega)
  let r1 := ((((r0c.set .x8 (r0c.get .x8 ^^^ t0w.1)).set .x9 (r0c.get .x9 ^^^ t0w.2.1)).set
    .x10 (r0c.get .x10 ^^^ t0w.2.2.1)).set .x11 (r0c.get .x11 ^^^ t0w.2.2.2)).set .x13 t0w.2.2.2
  let v0 := a4_1 &&& (1008 : Int64).toBitVec.setWidth 32
  let v1 := v0 + 0x0C00#32
  let a4_2 := a4_1 >>> 6
  let r1a := r1.set .x12 v0
  let r1b := r1a.set .x12 v1
  let r1c := r1b.set .x14 a4_2
  have s3 := ct_andi_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := v0) dec_0x1e0.1 (by simp [r1, r0c, v0])
  have s4 := ct_add_v (d := ⟨r1a, mkGhashMem m, csrs⟩) (v := v1) dec_0x1e4.1
    (by simp [r1a, r1, r0c, r0b, r0a, v1, hr0_4])
  have s5 := ct_srli_v (d := ⟨r1b, mkGhashMem m, csrs⟩) (v := a4_2) dec_0x1e6.1
    (by simp [r1b, r1a, r1, r0c, a4_2])
  obtain ⟨Δ1, hL1, hP1, hPc1, hExt1⟩ := ct_lookup_xor hcfg hdma (regs := r1c) (pc := 0x1e8)
    (wIdx := 588 + 4 * idx1) (by omega) (by omega)
    (by
      simp only [r1c, r1b, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true]
      exact tableAddr_t1 a4)
    dec_0x1e8.1 dec_0x1ea.1 dec_0x1ec.1 dec_0x1ee.1
    dec_0x1f0.1 dec_0x1f2.1 dec_0x1f4.1 dec_0x1f6.1
    (fun k hk => match k, hk with
      | 0, _ => ⟨dec_0x1e8.2, by decide⟩ | 1, _ => ⟨dec_0x1ea.2, by decide⟩
      | 2, _ => ⟨dec_0x1ec.2, by decide⟩ | 3, _ => ⟨dec_0x1ee.2, by decide⟩
      | 4, _ => ⟨dec_0x1f0.2, by decide⟩ | 5, _ => ⟨dec_0x1f2.2, by decide⟩
      | 6, _ => ⟨dec_0x1f4.2, by decide⟩ | 7, _ => ⟨dec_0x1f6.2, by decide⟩)
  let t1w := sramWords4 m.sram (588 + 4 * idx1) (by omega)
  let r2 := ((((r1c.set .x8 (r1c.get .x8 ^^^ t1w.1)).set .x9 (r1c.get .x9 ^^^ t1w.2.1)).set
    .x10 (r1c.get .x10 ^^^ t1w.2.2.1)).set .x11 (r1c.get .x11 ^^^ t1w.2.2.2)).set .x13 t1w.2.2.2
  obtain ⟨rFin, Δ12, h12, h12Z, h12Fr, h12Pure, h12Pc, h12Ext⟩ :=
    step12_xor_spec hcfg hdma hraEven (regs := r2)
      (by simp [r2, r1c, r1b, r1a, r1, r0c, r0b, r0a, hr0_5])
      (by simp [r2, r1c, r1b, r1a, r1, r0c, r0b, r0a, hr0_1]) hTabs.2.2.1 hTabs.2.1
  have hall :=
    hRed.trans (s0.trans (s1.trans (s2.trans (hL0.trans (s3.trans (s4.trans (s5.trans
      (hL1.trans h12))))))))
  refine ⟨rFin, _, hall, ?_, ?_, ?_, ?_, ?_⟩
  · have hsh10 : a4_2 = a4 >>> 10 := by
      dsimp only [a4_2, a4_1]
      wnf_bv
    have ht0Eq : t0w = shoupT0 h idx0 := hTabs.1 idx0 (by omega) (by omega)
    have ht1Eq : t1w = shoupT1 h idx1 := hTabs.2.2.2 idx1 (by omega) (by omega)
    have hr2_14 : r2.get .x14 = a4_2 := by simp [r2, r1c]
    have hz2 : (r2.get .x8, r2.get .x9, r2.get .x10, r2.get .x11) =
        BioWords4.xor
          (BioWords4.xor (reduce22Words4 (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11))
            (shoupT0 h idx0))
          (shoupT1 h idx1) := by
      simp only [r2, r1c, r1b, r1a, r1, r0c, r0b, r0a,
        RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [← hRedZ, ← ht0Eq, ← ht1Eq]
      rfl
    rw [h12Z, hz2, hr2_14, hsh10]
    rfl
  · intro r h8 h9 h10 h11 h12 h13 h14 h15
    rw [h12Fr r h8 h9 h10 h11 h12 h13 h14]
    have hr2 : r2.get r = r0.get r := by
      simp only [r2, r1c, r1b, r1a, r1, r0c, r0b, r0a,
        RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h9),
        RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h11),
        RegFile.get_set_of_ne _ (Ne.symm h12), RegFile.get_set_of_ne _ (Ne.symm h13),
        RegFile.get_set_of_ne _ (Ne.symm h14)]
    rw [hr2, hRedFr r h8 h9 h10 h11 h13 h15]
  · repeat' apply ghashPureLeak_append
    · exact hRedPure
    · exact ghashPureLeak_fetch dec_0x1c4.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1c8.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1cc.2 (by decide) (by omega)
    · exact hP0
    · exact ghashPureLeak_fetch dec_0x1e0.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1e4.2 (by decide) (by omega)
    · exact ghashPureLeak_fetch dec_0x1e6.2 (by decide) (by omega)
    · exact hP1
    · exact h12Pure
  · simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, hRedPc, hPc0, hPc1, h12Pc, step22Pcs,
      reduce22Pcs, step12Pcs, List.cons_append, List.nil_append]
  · simp only [extBusLeak_append, hRedExt, hExt0, hExt1, h12Ext, extBusLeak_cons_fetch,
      step22ExtLeak, List.cons_append, List.nil_append, List.append_assoc]

/-! ## 3. Hot Block Loop `block_loop_hot` (`0x11c` → `0x190`, Arbitrary `N ≥ 1` Blocks) -/

/-- Exact 378-instruction PC trace of one iteration of `block_loop_hot` (`0x11c..0x18c`). -/
def blockIterPcs : List (BitVec 32) :=
  [ 0x11c#32, 0x11e#32, 0x120#32, 0x122#32, 0x124#32, 0x126#32, 0x128#32, 0x12a#32, 0x12c#32,
    0x12e#32, 0x130#32, 0x134#32, 0x138#32, 0x13c#32, 0x140#32, 0x144#32, 0x148#32, 0x14c#32,
    0x14e#32, 0x150#32, 0x154#32, 0x158#32, 0x15a#32, 0x15c#32, 0x160#32, 0x164#32, 0x166#32,
    0x168#32, 0x16a#32, 0x16c#32, 0x16e#32, 0x170#32 ] ++
  step12Pcs ++
  [ 0x172#32, 0x174#32 ] ++ step22Pcs ++
  [ 0x176#32, 0x178#32 ] ++ step22Pcs ++
  [ 0x17a#32, 0x17c#32 ] ++ step22Pcs ++
  [ 0x17e#32, 0x180#32 ] ++ step22Pcs ++
  [ 0x182#32, 0x184#32 ] ++ step22Pcs ++
  [ 0x186#32, 0x188#32, 0x18a#32, 0x18c#32 ]

theorem blockIterPcs_length : blockIterPcs.length = 378 := by decide +kernel

noncomputable def blockIterExtLeak (ptr : BitVec 32) (cont : Bool) : LeakTrace 32 :=
  [ .fetch 0x11c#32 2,
    .fetch 0x11e#32 2, .load ptr .W32,
    .fetch 0x120#32 2, .load (ptr + 4#32) .W32,
    .fetch 0x122#32 2, .load (ptr + 8#32) .W32,
    .fetch 0x124#32 2, .fetch 0x126#32 2, .fetch 0x128#32 2,
    .fetch 0x12a#32 2, .load (ptr + 12#32) .W32,
    .fetch 0x12c#32 2, .fetch 0x12e#32 2, .fetch 0x130#32 4,
    .fetch 0x134#32 4, .fetch 0x138#32 4, .fetch 0x13c#32 4,
    .fetch 0x140#32 4, .fetch 0x144#32 4, .fetch 0x148#32 4,
    .fetch 0x14c#32 2, .fetch 0x14e#32 2, .fetch 0x150#32 4,
    .fetch 0x154#32 4, .fetch 0x158#32 2, .fetch 0x15a#32 2,
    .fetch 0x15c#32 4, .fetch 0x160#32 4, .fetch 0x164#32 2, .fetch 0x166#32 2,
    .fetch 0x168#32 2, .fetch 0x16a#32 2, .fetch 0x16c#32 2, .fetch 0x16e#32 2,
    .fetch 0x170#32 2, .jump ] ++
  step12ExtLeak 0x172#32 ++
  [ .fetch 0x172#32 2, .fetch 0x174#32 2, .jump ] ++ step22ExtLeak 0x176#32 ++
  [ .fetch 0x176#32 2, .fetch 0x178#32 2, .jump ] ++ step22ExtLeak 0x17a#32 ++
  [ .fetch 0x17a#32 2, .fetch 0x17c#32 2, .jump ] ++ step22ExtLeak 0x17e#32 ++
  [ .fetch 0x17e#32 2, .fetch 0x180#32 2, .jump ] ++ step22ExtLeak 0x182#32 ++
  [ .fetch 0x182#32 2, .fetch 0x184#32 2, .jump ] ++ step22ExtLeak 0x186#32 ++
  [ .fetch 0x186#32 2, .fetch 0x188#32 2, .fetch 0x18a#32 2, .fetch 0x18c#32 4, .branch cont ]

noncomputable def blockLoopExtLeak : BitVec 32 → Nat → LeakTrace 32
  | _, 0 => []
  | ptr, 1 => blockIterExtLeak ptr false
  | ptr, n + 2 => blockIterExtLeak ptr true ++ blockLoopExtLeak (ptr + 16#32) (n + 1)

def blockLoopPcs : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => blockIterPcs ++ blockLoopPcs n

theorem blockLoopPcs_length (n : Nat) : (blockLoopPcs n).length = 378 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [blockLoopPcs, blockIterPcs_length, ih]
    omega

private theorem step12_fr_ok {rA rB : RegFile 32}
    (hFr : ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
      rB.get r = rA.get r)
    {r : Reg} (hr : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x15, .x26, .x27] : List Reg)) :
    rB.get r = rA.get r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hFr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem step22_fr_ok {rA rB : RegFile 32}
    (hFr : ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
      r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → rB.get r = rA.get r)
    {r : Reg} (hr : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg)) :
    rB.get r = rA.get r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hFr _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

private theorem step22_call_reg {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {h : BitVec 128}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc : Nat} {src : Reg} {imm : Int64} {winVal : BitVec 32}
    (hpc : pc + 4 < 2 ^ 32) (heven : (pc + 4) % 2 = 0)
    (hfdMv : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (2, ⟨.ADD .x14 .x0 src⟩))
    (hfdJal : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.JAL .x1 (.int64 imm)⟩))
    (hJtgt : (Int64.ofNat (pc + 2) + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x198)
    (hvMv : pc ∈ ghashValidPcs ∧ isGhashClkPc (BitVec.ofNat 32 pc) = false)
    (hvJal : pc + 2 ∈ ghashValidPcs ∧ isGhashClkPc (BitVec.ofNat 32 (pc + 2)) = false)
    (hsrc : regs.get src = winVal) (htp : regs.get .x4 = 0x0C00#32) (ht0 : regs.get .x5 = 0x0800#32)
    (hTabs : SramHasShoupTables m.sram h) :
    ∃ (regs' : RegFile 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofNat (pc + 4)⟩ Δ ∧
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
        step22Words4 h (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) winVal ∧
      (∀ r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg), regs'.get r = regs.get r) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 2)] ++ step22Pcs ∧
      extBusLeak Δ =
        [.fetch (BitVec.ofNat 32 pc) 2, .fetch (BitVec.ofNat 32 (pc + 2)) 2, .jump] ++
          step22ExtLeak (BitVec.ofNat 32 (pc + 4)) := by
  let ra := BitVec.ofNat 32 (pc + 4)
  let r1 := regs.set .x14 winVal
  let r2 := r1.set .x1 ra
  have s0 := ct_add_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := winVal) hfdMv
    (by rw [RegFile.get_x0, BitVec.zero_add, hsrc]) (by omega)
  have s1 := ct_jal (d := ⟨r1, mkGhashMem m, csrs⟩) (pc := pc + 2) (sz := 2) (tgt := 0x198)
    (by omega) (by omega) (by decide) hfdJal hJtgt
  obtain ⟨rOut, Δ22, h22, hZ, hFr, hP, hPc, hExt⟩ :=
    step22_xor_spec hcfg hdma (regs := r2) (m := m) (csrs := csrs) (ra := ra)
      (by
          simp only [ra, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc]
          exact heven)
      (by simp [r2, r1, htp]) (by simp [r2, r1, ht0]) (by simp [r2]) hTabs
  rw [int64_ofNat_zx (pc + 4) hpc] at h22
  refine ⟨rOut, _, s0.trans (s1.trans h22), by simpa [r2, r1] using hZ, fun r hr => ?_,
    ghashPureLeak_append (ghashPureLeak_fetch hvMv.1 hvMv.2 (by omega))
      (ghashPureLeak_append (ghashPureLeak_fetch_jump hvJal.1 hvJal.2 (by omega)) hP),
    by simp [fetchPcsOfLeak, hPc],
    by simp [extBusLeak_cons_fetch, extBusLeak_cons_jump, hExt, ra]⟩
  rw [step22_fr_ok hFr hr]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r2, r1]

private theorem block_iter_prep_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {h : BitVec 128} {idx : Nat}
    (hidxFit : 4 * (idx + 1) ≤ m.dmaWords.length)
    (hsp : regs.get .x2 = 0x02D0#32)
    (htp : regs.get .x4 = 0x0C00#32) (ht0 : regs.get .x5 = 0x0800#32)
    (hPtr : m.sram ⟨1, by omega⟩ = m.dmaBase + BitVec.ofNat 32 (16 * idx))
    (hTabs : SramHasShoupTables m.sram h) :
    let w0 := m.dmaWords[4 * idx]'(by omega) ^^^ regs.get .x8
    let w1 := m.dmaWords[4 * idx + 1]'(by omega) ^^^ regs.get .x9
    let w2 := m.dmaWords[4 * idx + 2]'(by omega) ^^^ regs.get .x10
    let w3 := m.dmaWords[4 * idx + 3]'(by omega) ^^^ regs.get .x11
    let ptr := m.dmaBase + BitVec.ofNat 32 (16 * idx)
    let m2 := { m with
      sram := wordArrSet
        (wordArrSet m.sram ⟨1, by omega⟩ (m.dmaBase + BitVec.ofNat 32 (16 * (idx + 1))))
        ⟨6, by omega⟩ (w1 >>> 4) }
    ∃ (r12 : RegFile 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x11c⟩
        ⟨⟨r12, mkGhashMem m2, csrs⟩, Int64.ofNat 0x172⟩ Δ ∧
      (r12.get .x8, r12.get .x9, r12.get .x10, r12.get .x11) =
        step12Words4 h (shoupT1 h (w0.toNat % 64)) (w0 >>> 2) ∧
      (∀ r ∈ ([.x2, .x4, .x5, .x26, .x27] : List Reg), r12.get r = regs.get r) ∧
      r12.get .x15 = ((w0 >>> 14) ||| (w1 <<< 18)) ∧
      r12.get .x3 = ((w2 <<< 6) ||| (w1 >>> 26)) ∧
      r12.get .x6 = ((w2 >>> 16) ||| (w3 <<< 16)) ∧
      r12.get .x7 = (w3 >>> 6) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ =
        [ 0x11c#32, 0x11e#32, 0x120#32, 0x122#32, 0x124#32, 0x126#32, 0x128#32, 0x12a#32,
          0x12c#32, 0x12e#32, 0x130#32, 0x134#32, 0x138#32, 0x13c#32, 0x140#32, 0x144#32,
          0x148#32, 0x14c#32, 0x14e#32, 0x150#32, 0x154#32, 0x158#32, 0x15a#32, 0x15c#32,
          0x160#32, 0x164#32, 0x166#32, 0x168#32, 0x16a#32, 0x16c#32, 0x16e#32, 0x170#32 ] ++
        step12Pcs ∧
      extBusLeak Δ =
        [ .fetch 0x11c#32 2,
          .fetch 0x11e#32 2, .load ptr .W32, .fetch 0x120#32 2, .load (ptr + 4#32) .W32,
          .fetch 0x122#32 2, .load (ptr + 8#32) .W32,
          .fetch 0x124#32 2, .fetch 0x126#32 2, .fetch 0x128#32 2,
          .fetch 0x12a#32 2, .load (ptr + 12#32) .W32,
          .fetch 0x12c#32 2, .fetch 0x12e#32 2, .fetch 0x130#32 4, .fetch 0x134#32 4,
          .fetch 0x138#32 4, .fetch 0x13c#32 4, .fetch 0x140#32 4, .fetch 0x144#32 4,
          .fetch 0x148#32 4, .fetch 0x14c#32 2, .fetch 0x14e#32 2, .fetch 0x150#32 4,
          .fetch 0x154#32 4, .fetch 0x158#32 2, .fetch 0x15a#32 2, .fetch 0x15c#32 4,
          .fetch 0x160#32 4, .fetch 0x164#32 2, .fetch 0x166#32 2, .fetch 0x168#32 2,
          .fetch 0x16a#32 2, .fetch 0x16c#32 2, .fetch 0x16e#32 2, .fetch 0x170#32 2, .jump ] ++
        step12ExtLeak 0x172#32 := by
  let ptr := m.dmaBase + BitVec.ofNat 32 (16 * idx)
  have hdmaAddr (k : Nat) (hk : k < 4) : ptr + BitVec.ofNat 32 (4 * k) =
      m.dmaBase + BitVec.ofNat 32 (4 * (4 * idx + k)) := by
    dsimp only [ptr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (m.dmaBase + BitVec.ofNat 32 ·) (by omega)
  have hdmaGe (k : Nat) (hk : k < 4) :
      0x1000 ≤ (m.dmaBase + BitVec.ofNat 32 (4 * (4 * idx + k))).toNat := by
    have : ifram0Window0End cfg ≤ 0x5001F000 := by
      unfold ifram0Window0End
      have := hcfg.2.2.2.1
      omega
    have := hdma.2.1
    have := hdma.2.2
    simp
    omega
  let x0 := m.dmaWords[4 * idx]'(by omega)
  let x1 := m.dmaWords[4 * idx + 1]'(by omega)
  let x2 := m.dmaWords[4 * idx + 2]'(by omega)
  let x3 := m.dmaWords[4 * idx + 3]'(by omega)
  let w0 := x0 ^^^ regs.get .x8
  let w1 := x1 ^^^ regs.get .x9
  let w2 := x2 ^^^ regs.get .x10
  let w3 := x3 ^^^ regs.get .x11
  let ptrNext := m.dmaBase + BitVec.ofNat 32 (16 * (idx + 1))
  have hPtrNext : ptr + (16 : Int64).toBitVec.setWidth 32 = ptrNext := by
    dsimp only [ptrNext, ptr]
    rw [BitVec.add_assoc, show (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 16 from rfl,
      ← BitVec.ofNat_add]
    exact congrArg (m.dmaBase + BitVec.ofNat 32 ·) (by omega)
  let w2s6 := w2 <<< 6
  let w1r26 := w1 >>> 26
  let win3 := w2s6 ||| w1r26
  let w3s16 := w3 <<< 16
  let win5 := w3 >>> 6
  let w1s18 := w1 <<< 18
  let w2r16 := w2 >>> 16
  let win2 := w1 >>> 4
  let win4 := w2r16 ||| w3s16
  let w0r14 := w0 >>> 14
  let win1 := w0r14 ||| w1s18
  let w0s4 := w0 <<< 4
  let w0m := w0s4 &&& (1008 : Int64).toBitVec.setWidth 32
  let t1Ptr := w0m + 0x0C00#32
  let w0r2 := w0 >>> 2
  let t1Idx := w0.toNat % 64
  let r0 := regs.set .x12 ptr
  let r1 := r0.set .x14 x0
  let r2 := r1.set .x13 x1
  let r3 := r2.set .x15 x2
  let r4 := r3.set .x14 w0
  let r5 := r4.set .x13 w1
  let r6 := r5.set .x15 w2
  let r7 := r6.set .x8 x3
  let r8 := r7.set .x8 w3
  let r9 := r8.set .x12 ptrNext
  let m1 := { m with sram := wordArrSet m.sram ⟨1, by omega⟩ ptrNext }
  let r10 := r9.set .x12 w2s6
  let r11 := r10.set .x11 w1r26
  let r12a := r11.set .x3 win3
  let r13 := r12a.set .x11 w3s16
  let r14 := r13.set .x7 win5
  let r15 := r14.set .x12 w1s18
  let r16 := r15.set .x15 w2r16
  let r17 := r16.set .x13 win2
  let r18 := r17.set .x6 win4
  let r19 := r18.set .x15 w0r14
  let r20 := r19.set .x15 win1
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨6, by omega⟩ win2 }
  let r21 := r20.set .x12 w0s4
  let r22 := r21.set .x12 w0m
  let r23 := r22.set .x12 t1Ptr
  let r24 := r23.set .x14 w0r2
  let t1_0 := m2.sram ⟨588 + 4 * t1Idx, by omega⟩
  let t1_1 := m2.sram ⟨588 + 4 * t1Idx + 1, by omega⟩
  let t1_2 := m2.sram ⟨588 + 4 * t1Idx + 2, by omega⟩
  let t1_3 := m2.sram ⟨588 + 4 * t1Idx + 3, by omega⟩
  let r25 := r24.set .x8 t1_0
  let r26 := r25.set .x9 t1_1
  let r27 := r26.set .x10 t1_2
  let r28 := r27.set .x11 t1_3
  let r29 := r28.set .x1 0x172#32
  have s0 := ct_lw_sram_f (idx := ⟨1, by omega⟩) (regs := regs) (csrs := csrs) hcfg hdma
    dec_0x11c.1 (by
        dsimp only
        rw [hsp]
        decide)
  rw [hPtr] at s0
  have s1 := ct_lw_dma_f (regs := r0) (csrs := csrs) (i := 4 * idx) hcfg hdma (by omega)
    dec_0x11e.1 (by simpa [r0] using hdmaAddr 0 (by omega))
  have s2 := ct_lw_dma_f (regs := r1) (csrs := csrs) (i := 4 * idx + 1) hcfg hdma (by omega)
    dec_0x120.1 (by simpa [r1, r0] using hdmaAddr 1 (by omega))
  have s3 := ct_lw_dma_f (regs := r2) (csrs := csrs) (i := 4 * idx + 2) hcfg hdma (by omega)
    dec_0x122.1 (by simpa [r2, r1, r0] using hdmaAddr 2 (by omega))
  have s4 := ct_xor_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := w0) dec_0x124.1
    (by simp [r3, r2, r1, r0, w0])
  have s5 := ct_xor_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := w1) dec_0x126.1
    (by simp [r4, r3, r2, r1, r0, w1])
  have s6 := ct_xor_v (d := ⟨r5, mkGhashMem m, csrs⟩) (v := w2) dec_0x128.1
    (by simp [r5, r4, r3, r2, r1, r0, w2])
  have s7 := ct_lw_dma_f (regs := r6) (csrs := csrs) (i := 4 * idx + 3) hcfg hdma (by omega)
    dec_0x12a.1 (by simpa [r6, r5, r4, r3, r2, r1, r0] using hdmaAddr 3 (by omega))
  have s8 := ct_xor_v (d := ⟨r7, mkGhashMem m, csrs⟩) (v := w3) dec_0x12c.1
    (by simp [r7, r6, r5, r4, r3, r2, r1, r0, w3])
  have s9 := ct_addi_v (d := ⟨r8, mkGhashMem m, csrs⟩) (v := ptrNext) dec_0x12e.1
    (by
      simp only [r8, r7, r6, r5, r4, r3, r2, r1, r0, RegFile.get_set_same, RegFile.get_set_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
      exact hPtrNext.symm)
  have s10 := ct_sw_sram_f (idx := ⟨1, by omega⟩) (regs := r9) (csrs := csrs) hcfg hdma
    dec_0x130.1 (by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, hsp])
  have s11 := ct_slli_v (d := ⟨r9, mkGhashMem m1, csrs⟩) (v := w2s6) dec_0x134.1
    (by simp [r9, r8, r7, r6, w2s6])
  have s12 := ct_srli_v (d := ⟨r10, mkGhashMem m1, csrs⟩) (v := w1r26) dec_0x138.1
    (by simp [r10, r9, r8, r7, r6, r5, w1r26])
  have s13 := ct_or_v (d := ⟨r11, mkGhashMem m1, csrs⟩) (v := win3) dec_0x13c.1
    (by simp [r11, r10, win3])
  have s14 := ct_slli_v (d := ⟨r12a, mkGhashMem m1, csrs⟩) (v := w3s16) dec_0x140.1
    (by simp [r12a, r11, r10, r9, r8, w3s16])
  have s15 := ct_srli_v (d := ⟨r13, mkGhashMem m1, csrs⟩) (v := win5) dec_0x144.1
    (by simp [r13, r12a, r11, r10, r9, r8, win5])
  have s16 := ct_slli_v (d := ⟨r14, mkGhashMem m1, csrs⟩) (v := w1s18) dec_0x148.1
    (by simp [r14, r13, r12a, r11, r10, r9, r8, r7, r6, r5, w1s18])
  have s17 := ct_srli_v (d := ⟨r15, mkGhashMem m1, csrs⟩) (v := w2r16) dec_0x14c.1
    (by simp [r15, r14, r13, r12a, r11, r10, r9, r8, r7, r6, w2r16])
  have s18 := ct_srli_v (d := ⟨r16, mkGhashMem m1, csrs⟩) (v := win2) dec_0x14e.1
    (by simp [r16, r15, r14, r13, r12a, r11, r10, r9, r8, r7, r6, r5, win2])
  have s19 := ct_or_v (d := ⟨r17, mkGhashMem m1, csrs⟩) (v := win4) dec_0x150.1
    (by simp [r17, r16, r15, r14, r13, win4])
  have s20 := ct_srli_v (d := ⟨r18, mkGhashMem m1, csrs⟩) (v := w0r14) dec_0x154.1
    (by simp [r18, r17, r16, r15, r14, r13, r12a, r11, r10, r9, r8, r7, r6, r5, r4, w0r14])
  have s21 := ct_or_v (d := ⟨r19, mkGhashMem m1, csrs⟩) (v := win1) dec_0x158.1
    (by simp [r19, r18, r17, r16, r15, win1])
  have s22 := ct_sw_sram_f (idx := ⟨6, by omega⟩) (regs := r20) (m := m1) (csrs := csrs) hcfg hdma
    dec_0x15a.1 (by simp [r20, r19, r18, r17, r16, r15, r14, r13, r12a, r11, r10,
      r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, hsp])
  have s23 := ct_slli_v (d := ⟨r20, mkGhashMem m2, csrs⟩) (v := w0s4) dec_0x15c.1
    (by simp [r20, r19, r18, r17, r16, r15, r14, r13, r12a, r11, r10, r9, r8, r7, r6, r5, r4, w0s4])
  have s24 := ct_andi_v (d := ⟨r21, mkGhashMem m2, csrs⟩) (v := w0m) dec_0x160.1
    (by simp [r21, w0m])
  have s25 := ct_add_v (d := ⟨r22, mkGhashMem m2, csrs⟩) (v := t1Ptr) dec_0x164.1
    (by simp [r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12a, r11, r10,
      r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, t1Ptr, htp])
  have s26 := ct_srli_v (d := ⟨r23, mkGhashMem m2, csrs⟩) (v := w0r2) dec_0x166.1
    (by simp [r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12a, r11, r10,
      r9, r8, r7, r6, r5, r4, w0r2])
  have hT1Addr (k : Nat) (hk : k < 4) : t1Ptr + BitVec.ofNat 32 (4 * k) =
      0x02D0#32 + BitVec.ofNat 32 (4 * (588 + 4 * t1Idx + k)) := by
    dsimp only [t1Ptr, w0m, w0s4]
    rw [tableAddr_t1_win0 w0, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega)
  have s27 := ct_lw_sram_f (idx := ⟨588 + 4 * t1Idx, by omega⟩) (regs := r24) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x168.1 (by simpa [r24, r23] using hT1Addr 0 (by omega))
  have s28 := ct_lw_sram_f (idx := ⟨588 + 4 * t1Idx + 1, by omega⟩) (regs := r25) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x16a.1 (by simpa [r25, r24, r23] using hT1Addr 1 (by omega))
  have s29 := ct_lw_sram_f (idx := ⟨588 + 4 * t1Idx + 2, by omega⟩) (regs := r26) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x16c.1 (by simpa [r26, r25, r24, r23] using hT1Addr 2 (by omega))
  have s30 := ct_lw_sram_f (idx := ⟨588 + 4 * t1Idx + 3, by omega⟩) (regs := r27) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x16e.1
    (by simpa [r27, r26, r25, r24, r23] using hT1Addr 3 (by omega))
  have s31 := ct_jal (d := ⟨r28, mkGhashMem m2, csrs⟩) (pc := 0x170) (sz := 2) (tgt := 0x1f8)
    (by omega) (by omega) (by omega) dec_0x170.1 (by decide)
  have hTabs2 : SramHasShoupTables m2.sram h :=
    sramHasShoupTables_of_ge12 hTabs fun i hi => by
      dsimp only [m2, m1]
      repeat rw [wordArrSet_ne _ (fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega)]
  have hr29Keep (r : Reg) (hr : r ∈ ([.x2, .x4, .x5, .x26, .x27] : List Reg)) :
      r29.get r = regs.get r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13,
        r12a, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0]
  obtain ⟨r12, Δ12, h12, h12Z, h12Fr, h12Pure, h12Pc, h12Ext⟩ :=
    step12_xor_spec hcfg hdma (regs := r29) (m := m2) (csrs := csrs) (ra := 0x172#32) (by decide)
      (by rw [hr29Keep .x5 (by simp), ht0]) (by simp [r29]) hTabs2.2.2.1 hTabs2.2.1
  have hall :=
    s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
    (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans
    (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans (s20.trans (s21.trans
    (s22.trans (s23.trans (s24.trans (s25.trans (s26.trans (s27.trans (s28.trans
    (s29.trans (s30.trans (s31.trans h12)))))))))))))))))))))))))))))))
  have hWin0T1 : (t1_0, t1_1, t1_2, t1_3) = shoupT1 h t1Idx :=
    hTabs2.2.2.2 t1Idx (by omega) (by omega)
  refine ⟨r12, _, hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12Z, ← hWin0T1]
    simp only [r29, r28, r27, r26, r25, r24, RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]
    rfl
  · intro r hr
    have hr' : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x15, .x26, .x27] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      grind
    rw [step12_fr_ok h12Fr hr', hr29Keep r hr]
  · rw [step12_fr_ok h12Fr (by simp)]
    simp [r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, win1, w0r14, w1s18, w0, w1, x0, x1]
  · rw [step12_fr_ok h12Fr (by simp)]
    simp [r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12a,
      win3, w2s6, w1r26, w2, w1, x2, x1]
  · rw [step12_fr_ok h12Fr (by simp)]
    simp [r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, win4, w2r16, w3s16, w2, w3,
      x2, x3]
  · rw [step12_fr_ok h12Fr (by simp)]
    simp [r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, win5,
      w3, x3]
  · repeat' apply ghashPureLeak_append
    · exact ghashPureLeak_fetch_load dec_0x11c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x11e.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x120.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x122.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x124.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x126.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x128.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x12a.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x12c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x12e.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_sramStore dec_0x130.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x134.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x138.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x13c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x140.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x144.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x148.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x14c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x14e.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x150.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x154.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x158.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_sramStore dec_0x15a.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x15c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x160.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x164.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x166.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x168.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x16a.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x16c.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_load dec_0x16e.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_jump dec_0x170.2 (by decide) (by decide)
    · exact h12Pure
  · simp only [fetchPcsOfLeak, h12Pc, List.cons_append, List.nil_append]
  · simp only [extBusLeak_append, h12Ext]
    simp only [extBusLeak_cons_fetch, extBusLeak_cons_jump, extBusLeak_nil,
      extBusLeak_cons_localSram_load (show 1 < 844 by decide),
      extBusLeak_cons_localSram_store (show 1 < 844 by decide),
      extBusLeak_cons_localSram_store (show 6 < 844 by decide),
      extBusLeak_cons_localSram_load (show 588 + 4 * t1Idx < 844 by omega),
      extBusLeak_cons_localSram_load (show 588 + 4 * t1Idx + 1 < 844 by omega),
      extBusLeak_cons_localSram_load (show 588 + 4 * t1Idx + 2 < 844 by omega),
      extBusLeak_cons_localSram_load (show 588 + 4 * t1Idx + 3 < 844 by omega),
      extBusLeak_cons_extLoad _ _ _ (by simpa only [Nat.add_zero] using hdmaGe 0 (by omega)),
      extBusLeak_cons_extLoad _ _ _ (hdmaGe 1 (by omega)),
      extBusLeak_cons_extLoad _ _ _ (hdmaGe 2 (by omega)),
      extBusLeak_cons_extLoad _ _ _ (hdmaGe 3 (by omega))]
    simp only [← hdmaAddr 1 (by omega), ← hdmaAddr 2 (by omega), ← hdmaAddr 3 (by omega),
      show m.dmaBase + BitVec.ofNat 32 (4 * (4 * idx)) = ptr from by
        dsimp only [ptr]
        exact congrArg (m.dmaBase + BitVec.ofNat 32 ·) (by omega),
      List.cons_append, List.nil_append]
    rfl

private theorem block_loop_iter_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {h : BitVec 128} {idx rem : Nat}
    (hremPos : 1 ≤ rem) (hremLt : rem < 8192)
    (hidxFit : 4 * (idx + 1) ≤ m.dmaWords.length)
    (hsp : regs.get .x2 = 0x02D0#32)
    (htp : regs.get .x4 = 0x0C00#32) (ht0 : regs.get .x5 = 0x0800#32)
    (hNum : m.sram ⟨0, by omega⟩ = BitVec.ofNat 32 rem)
    (hPtr : m.sram ⟨1, by omega⟩ = m.dmaBase + BitVec.ofNat 32 (16 * idx))
    (hTabs : SramHasShoupTables m.sram h) :
    let acc : BioWords4 := (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
    let blk : BioWords4 :=
      (m.dmaWords[4 * idx]'(by omega), m.dmaWords[4 * idx + 1]'(by omega),
       m.dmaWords[4 * idx + 2]'(by omega), m.dmaWords[4 * idx + 3]'(by omega))
    let cont : Bool := decide (1 < rem)
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32) (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x11c⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩,
          Int64.ofNat (if cont then 0x11c else 0x190)⟩ Δ ∧
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
        shoup22MulWords4 h (BioWords4.xor acc blk) ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x4 = 0x0C00#32 ∧ regs'.get .x5 = 0x0800#32 ∧
      regs'.get .x26 = regs.get .x26 ∧ regs'.get .x27 = regs.get .x27 ∧
      sram' ⟨0, by omega⟩ = BitVec.ofNat 32 (rem - 1) ∧
      sram' ⟨1, by omega⟩ = m.dmaBase + BitVec.ofNat 32 (16 * (idx + 1)) ∧
      (∀ i : Fin 844, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ 6 → sram' i = m.sram i) ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = blockIterPcs ∧
      extBusLeak Δ = blockIterExtLeak (m.dmaBase + BitVec.ofNat 32 (16 * idx)) cont := by
  let x0 := m.dmaWords[4 * idx]'(by omega)
  let x1 := m.dmaWords[4 * idx + 1]'(by omega)
  let x2 := m.dmaWords[4 * idx + 2]'(by omega)
  let x3 := m.dmaWords[4 * idx + 3]'(by omega)
  let w0 := x0 ^^^ regs.get .x8
  let w1 := x1 ^^^ regs.get .x9
  let w2 := x2 ^^^ regs.get .x10
  let w3 := x3 ^^^ regs.get .x11
  let m2 := { m with
    sram := wordArrSet
      (wordArrSet m.sram ⟨1, by omega⟩ (m.dmaBase + BitVec.ofNat 32 (16 * (idx + 1))))
      ⟨6, by omega⟩ (w1 >>> 4) }
  have hTabs2 : SramHasShoupTables m2.sram h :=
    sramHasShoupTables_of_ge12 hTabs fun i hi => by
      dsimp only [m2]
      repeat rw [wordArrSet_ne _ (fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega)]
  obtain ⟨r12, Δ0, hPrep, hZ0, hr12Keep, hr12_15, hr12_gp, hr12_t1, hr12_t2, hP0, hPc0, hExt0⟩ :=
    block_iter_prep_spec hcfg hdma hidxFit hsp htp ht0 hPtr hTabs
  have hr12_tp : r12.get .x4 = 0x0C00#32 := by rw [hr12Keep .x4 (by simp), htp]
  have hr12_t0 : r12.get .x5 = 0x0800#32 := by rw [hr12Keep .x5 (by simp), ht0]
  have hr12_sp : r12.get .x2 = 0x02D0#32 := by rw [hr12Keep .x2 (by simp), hsp]
  obtain ⟨rW1, ΔW1, hW1, hW1Z, hw1Keep, hW1Pure, hW1Pc, hW1Ext⟩ :=
    step22_call_reg hcfg hdma (regs := r12) (m := m2) (csrs := csrs) (pc := 0x172) (src := .x15)
      (by decide) (by decide) dec_0x172.1 dec_0x174.1 (by decide)
      ⟨dec_0x172.2, by decide⟩ ⟨dec_0x174.2, by decide⟩ hr12_15 hr12_tp hr12_t0 hTabs2
  let rW2a := rW1.set .x14 (w1 >>> 4)
  let rW2b := rW2a.set .x1 0x17a#32
  have w2a := ct_lw_sram_f (idx := ⟨6, by omega⟩) (regs := rW1) (m := m2) (csrs := csrs) hcfg hdma
    dec_0x176.1 (by
        dsimp only
        rw [hw1Keep .x2 (by simp), hr12_sp]
        decide)
  simp only [m2, wordArrSet_same] at w2a
  have w2b := ct_jal (d := ⟨rW2a, mkGhashMem m2, csrs⟩) (pc := 0x178) (sz := 2) (tgt := 0x198)
    (by omega) (by omega) (by omega) dec_0x178.1 (by decide)
  obtain ⟨rW2, ΔW2, hW2, hW2Z, hW2Fr, hW2Pure, hW2Pc, hW2Ext⟩ :=
    step22_xor_spec hcfg hdma (regs := rW2b) (m := m2) (csrs := csrs) (ra := 0x17a#32) (by decide)
      (by simp [rW2b, rW2a, hw1Keep .x4 (by simp), hr12_tp])
      (by simp [rW2b, rW2a, hw1Keep .x5 (by simp), hr12_t0]) (by simp [rW2b]) hTabs2
  have hw2Keep (r : Reg) (hr : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg)) :
      rW2.get r = r12.get r := by
    rw [step22_fr_ok hW2Fr hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [rW2b, rW2a, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
       exact hw1Keep _ (by simp))
  obtain ⟨rW3, ΔW3, hW3, hW3Z, hw3Fr, hW3Pure, hW3Pc, hW3Ext⟩ :=
    step22_call_reg hcfg hdma (regs := rW2) (m := m2) (csrs := csrs) (pc := 0x17a) (src := .x3)
      (by decide) (by decide) dec_0x17a.1 dec_0x17c.1 (by decide)
      ⟨dec_0x17a.2, by decide⟩ ⟨dec_0x17c.2, by decide⟩
      (by rw [hw2Keep .x3 (by simp), hr12_gp])
      (by rw [hw2Keep .x4 (by simp), hr12_tp]) (by rw [hw2Keep .x5 (by simp), hr12_t0]) hTabs2
  have hw3Keep (r : Reg) (hr : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg)) :
      rW3.get r = r12.get r := (hw3Fr r hr).trans (hw2Keep r hr)
  obtain ⟨rW4, ΔW4, hW4, hW4Z, hw4Fr, hW4Pure, hW4Pc, hW4Ext⟩ :=
    step22_call_reg hcfg hdma (regs := rW3) (m := m2) (csrs := csrs) (pc := 0x17e) (src := .x6)
      (by decide) (by decide) dec_0x17e.1 dec_0x180.1 (by decide)
      ⟨dec_0x17e.2, by decide⟩ ⟨dec_0x180.2, by decide⟩
      (by rw [hw3Keep .x6 (by simp), hr12_t1])
      (by rw [hw3Keep .x4 (by simp), hr12_tp]) (by rw [hw3Keep .x5 (by simp), hr12_t0]) hTabs2
  have hw4Keep (r : Reg) (hr : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg)) :
      rW4.get r = r12.get r := (hw4Fr r hr).trans (hw3Keep r hr)
  obtain ⟨rW5, ΔW5, hW5, hW5Z, hw5Fr, hW5Pure, hW5Pc, hW5Ext⟩ :=
    step22_call_reg hcfg hdma (regs := rW4) (m := m2) (csrs := csrs) (pc := 0x182) (src := .x7)
      (by decide) (by decide) dec_0x182.1 dec_0x184.1 (by decide)
      ⟨dec_0x182.2, by decide⟩ ⟨dec_0x184.2, by decide⟩
      (by rw [hw4Keep .x7 (by simp), hr12_t2])
      (by rw [hw4Keep .x4 (by simp), hr12_tp]) (by rw [hw4Keep .x5 (by simp), hr12_t0]) hTabs2
  have hw5Keep (r : Reg) (hr : r ∈ ([.x2, .x4, .x5, .x26, .x27] : List Reg)) :
      rW5.get r = regs.get r := by
    have hr' : r ∈ ([.x2, .x3, .x4, .x5, .x6, .x7, .x26, .x27] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      grind
    rw [hw5Fr r hr', hw4Keep r hr', hr12Keep r hr]
  have hw5_sp : rW5.get .x2 = 0x02D0#32 := by rw [hw5Keep .x2 (by simp), hsp]
  have hNum2 : m2.sram ⟨0, by omega⟩ = BitVec.ofNat 32 rem := by
    dsimp only [m2]
    rw [wordArrSet_ne _ (fun h => by cases h), wordArrSet_ne _ (fun h => by cases h)]
    exact hNum
  have hRemDec : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (rem - 1) := by wnf_omega
  let rT0 := rW5.set .x12 (BitVec.ofNat 32 rem)
  let rT1 := rT0.set .x12 (BitVec.ofNat 32 (rem - 1))
  have t0 := ct_lw_sram_f (idx := ⟨0, by omega⟩) (regs := rW5) (m := m2) (csrs := csrs) hcfg hdma
    dec_0x186.1 (by
        dsimp only
        rw [hw5_sp]
        decide)
  rw [hNum2] at t0
  have t1 := ct_addi_v (d := ⟨rT0, mkGhashMem m2, csrs⟩) (v := BitVec.ofNat 32 (rem - 1))
    dec_0x188.1 (by
      simp only [rT0, RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
      exact hRemDec.symm)
  have t2 := ct_sw_sram_f (idx := ⟨0, by omega⟩) (regs := rT1) (m := m2) (csrs := csrs) hcfg hdma
    dec_0x18a.1 (by
        dsimp only
        simp [rT1, rT0, hw5_sp])
  have hCont : (BitVec.ofNat 32 (rem - 1) != 0#32) = decide (1 < rem) := by
    by_cases h1 : 1 < rem
    · simp only [decide_eq_true h1, bne_iff_ne, ne_eq]
      intro heq
      have := congrArg BitVec.toNat heq
      simp at this
      omega
    · rw [show rem - 1 = 0 by omega, decide_eq_false h1]
      rfl
  let m3 := { m2 with sram := wordArrSet m2.sram ⟨0, by omega⟩ (BitVec.ofNat 32 (rem - 1)) }
  have t3 := ct_branch (d := ⟨rT1, mkGhashMem m3, csrs⟩) (pc := 0x18c) (sz := 4) (tgt := 0x11c)
    (taken := decide (1 < rem)) (by omega) (by omega) (by omega) dec_0x18c.1
    (Or.inr (Or.inl ⟨.x12, .x0, -112, rfl, by simp [rT1, hCont], by decide⟩))
  have hall := hPrep.trans (hW1.trans (w2a.trans (w2b.trans (hW2.trans
    (hW3.trans (hW4.trans (hW5.trans (t0.trans (t1.trans (t2.trans t3))))))))))
  have hResZ : (rT1.get .x8, rT1.get .x9, rT1.get .x10, rT1.get .x11) =
      shoup22MulWords4 h (BioWords4.xor (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
        (x0, x1, x2, x3)) := by
    have hZ2 : (rW2.get .x8, rW2.get .x9, rW2.get .x10, rW2.get .x11) =
        step22Words4 h (rW1.get .x8, rW1.get .x9, rW1.get .x10, rW1.get .x11) (w1 >>> 4) := by
      rw [hW2Z]
      simp [rW2b, rW2a]
    simp only [rT1, rT0, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hW5Z, hW4Z, hW3Z, hZ2, hW1Z, hZ0]
    rw [show BioWords4.xor (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
      (x0, x1, x2, x3) = (w0, w1, w2, w3) by simp [BioWords4.xor, w0, w1, w2, w3, BitVec.xor_comm]]
    rfl
  refine ⟨rT1, m3.sram, _, hall, hResZ,
    by simp [rT1, rT0, hw5_sp],
    by simp [rT1, rT0, hw5Keep .x4 (by simp), htp],
    by simp [rT1, rT0, hw5Keep .x5 (by simp), ht0],
    by simp [rT1, rT0, hw5Keep .x26 (by simp)],
    by simp [rT1, rT0, hw5Keep .x27 (by simp)],
    by simp [m3],
    by
      dsimp only [m3, m2]
      simp [wordArrSet],
    fun i hi0 hi1 hi6 => by
      dsimp only [m3, m2]
      rw [wordArrSet_ne _ (fun heq => hi0 (congrArg Fin.val heq)),
        wordArrSet_ne _ (fun heq => hi6 (congrArg Fin.val heq)),
        wordArrSet_ne _ (fun heq => hi1 (congrArg Fin.val heq))],
    ?_, ?_, ?_⟩
  · repeat' apply ghashPureLeak_append
    · exact hP0
    · exact hW1Pure
    · exact ghashPureLeak_fetch_load dec_0x176.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_jump dec_0x178.2 (by decide) (by decide)
    · exact hW2Pure
    · exact hW3Pure
    · exact hW4Pure
    · exact hW5Pure
    · exact ghashPureLeak_fetch_load dec_0x186.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch dec_0x188.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_sramStore dec_0x18a.2 (by decide) (by decide)
    · exact ghashPureLeak_fetch_branch dec_0x18c.2 (by decide) (by decide)
  · simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, hPc0, hW1Pc, hW2Pc, hW3Pc, hW4Pc, hW5Pc,
      blockIterPcs, List.cons_append, List.nil_append, List.append_assoc]
  · simp only [extBusLeak_append, hExt0, hW1Ext, hW2Ext, hW3Ext, hW4Ext, hW5Ext,
      extBusLeak_cons_fetch, extBusLeak_cons_jump, extBusLeak_cons_branch, extBusLeak_nil,
      extBusLeak_cons_localSram_load (show 0 < 844 by decide),
      extBusLeak_cons_localSram_load (show 6 < 844 by decide),
      extBusLeak_cons_localSram_store (show 0 < 844 by decide),
      blockIterExtLeak, List.cons_append, List.nil_append, List.append_assoc]

/-- **`block_loop_hot` Multi-Block Specification (`block_loop_spec`, Arbitrary `N ≥ 1` Blocks).** -/
theorem block_loop_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {h : BitVec 128} :
    ∀ (n idx : Nat) (_hnPos : 1 ≤ n) (_hnLt : n < 8192)
      (regs : RegFile 32) (m : GhashMemState) (csrs : CsrFile 32),
      GhashDmaValid cfg m.dmaBase m.dmaWords →
      4 * (idx + n) ≤ m.dmaWords.length →
      regs.get .x2 = 0x02D0#32 →
      regs.get .x4 = 0x0C00#32 →
      regs.get .x5 = 0x0800#32 →
      m.sram ⟨0, by omega⟩ = BitVec.ofNat 32 n →
      m.sram ⟨1, by omega⟩ = m.dmaBase + BitVec.ofNat 32 (16 * idx) →
      SramHasShoupTables m.sram h →
      ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32) (Δ : LeakTrace 32),
        CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x11c⟩
          ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0x190⟩ Δ ∧
        (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
          ghashBioWordsAcc (bv128ToWords4 h)
            (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
            (dmaBlocksFrom m.dmaWords idx n) ∧
        regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x26 = regs.get .x26 ∧
        regs'.get .x27 = regs.get .x27 ∧
        (∀ i : Fin 844, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ 6 → sram' i = m.sram i) ∧
        GhashPureLeak Δ ∧
        fetchPcsOfLeak Δ = blockLoopPcs n ∧
        extBusLeak Δ = blockLoopExtLeak (m.dmaBase + BitVec.ofNat 32 (16 * idx)) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    omega
  | succ k ih =>
    intro idx _ hnLt regs m csrs hdma hfit hsp htp ht0 hNum hPtr hTabs
    obtain ⟨r1, sram1, Δ1, h1, hZ1, hsp1, htp1, ht01, hx26_1, hx27_1, hNum1, hPtr1,
      hFr1, hP1, hPc1, hExt1⟩ :=
      block_loop_iter_spec hcfg hdma (by omega) hnLt (by omega) hsp htp ht0 hNum hPtr hTabs
    have hBlk : (m.dmaWords.getD (4 * idx) 0#32, m.dmaWords.getD (4 * idx + 1) 0#32,
        m.dmaWords.getD (4 * idx + 2) 0#32, m.dmaWords.getD (4 * idx + 3) 0#32) =
        (m.dmaWords[4 * idx]'(by omega), m.dmaWords[4 * idx + 1]'(by omega),
         m.dmaWords[4 * idx + 2]'(by omega), m.dmaWords[4 * idx + 3]'(by omega)) := by
      simp [List.getD_eq_getElem?_getD,
        show 4 * idx < m.dmaWords.length by omega, show 4 * idx + 1 < m.dmaWords.length by omega,
        show 4 * idx + 2 < m.dmaWords.length by omega,
        show 4 * idx + 3 < m.dmaWords.length by omega]
    cases k with
    | zero =>
      simp only [show decide (1 < 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h1 hExt1
      refine ⟨r1, sram1, Δ1, h1, ?_, hsp1, hx26_1, hx27_1, hFr1, hP1,
        by simpa [blockLoopPcs] using hPc1, by simpa [blockLoopExtLeak] using hExt1⟩
      simp only [dmaBlocksFrom, ghashBioWordsAcc, words4ToBv128_bv128ToWords4, hBlk]
      exact hZ1
    | succ k' =>
      simp only [decide_eq_true (show 1 < k' + 2 by omega), ↓reduceIte] at h1 hExt1
      have hTabs1 : SramHasShoupTables sram1 h :=
        sramHasShoupTables_of_ge12 hTabs (fun i hi => hFr1 i (by omega) (by omega) (by omega))
      obtain ⟨r2, sram2, Δ2, h2, hZ2, hsp2, hx26_2, hx27_2, hFr2, hP2, hPc2, hExt2⟩ :=
        ih (idx + 1) (by omega) (by omega) r1 { m with sram := sram1 } csrs hdma
          (by
              dsimp only
              omega) hsp1 htp1 ht01 (by simpa using hNum1) hPtr1 hTabs1
      have hPtrStep : m.dmaBase + BitVec.ofNat 32 (16 * idx) + 16#32 =
          m.dmaBase + BitVec.ofNat 32 (16 * (idx + 1)) := by
        rw [BitVec.add_assoc, show (16#32 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
          ← BitVec.ofNat_add]
        exact congrArg (m.dmaBase + BitVec.ofNat 32 ·) (by omega)
      refine ⟨r2, sram2, Δ1 ++ Δ2, h1.trans h2, ?_, hsp2, hx26_2.trans hx26_1,
        hx27_2.trans hx27_1, fun i hi0 hi1 hi6 => (hFr2 i hi0 hi1 hi6).trans (hFr1 i hi0 hi1 hi6),
        ghashPureLeak_append hP1 hP2,
        by simp [fetchPcsOfLeak_append, hPc1, hPc2, blockLoopPcs],
        by simp [extBusLeak_append, hExt1, hExt2, blockLoopExtLeak, hPtrStep]⟩
      rw [dmaBlocksFrom, ghashBioWordsAcc, words4ToBv128_bv128ToWords4, hBlk, hZ2, hZ1]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
