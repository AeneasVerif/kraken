/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedSubrs
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Lazy Field Subroutines Verified Once Across All 4 Cores (`Ecdsa4Bio.SharedField`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken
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

local macro "rg" : tactic =>
  `(tactic| simp only [↓RegFile.get_set_same, ↓RegFile.get_set_of_ne, ↓RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-! ## 1. 1-Line `execStraightLineCT` ALU Rules & Lazy-Fold Algebraic Lemmas -/

theorem sl_add {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 + rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ADD rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sub {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 - rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SUB rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_sltu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : (if (rf.get rs1).ult (rf.get rs2) then 1#32 else 0#32) = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLTU rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_xor {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 rs2 : Reg}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 ^^^ rf.get rs2 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.XOR rd rs1 rs2⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_addi {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 + imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ADDI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_andi {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hv : rf.get rs1 &&& imm.toBitVec.setWidth 32 = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.ANDI rd rs1 (.int64 imm)⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_slli {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd rs1 : Reg} {sh : Nat}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop} {v : BitVec 32}
    (hsh : sh < 32) (hv : rf.get rs1 <<< sh = v)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SLLI rd rs1 sh⟩) :: rest) Q :=
  execStraightLineCT_regStep (by
    kstep_clean_norm
    simp only [decide_eq_true hsh, Kraken.Effects.All]
    rw [hv, pcAt_setWidth32, pcAt_add]
    exact ⟨rfl, rfl, rfl⟩) hk

theorem sl_lw {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rd baseReg : Reg} {imm : Int64}
    {a v : BitVec 32} {R : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (ha : rf.get baseReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hcont : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .load a .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.LW rd ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_lwStep (v := v) (R := R) (ha ▸ hmem) (ha ▸ hal) fun rf' hrf' => ?_
  rw [ha]
  exact hcont rf' hrf'

theorem sl_sw {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off sz : Nat} {tr : LeakTrace 32} {rs2 baseReg : Reg} {imm : Int64}
    {a val old : BitVec 32} {R : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (ha : rf.get baseReg + imm.toBitVec.setWidth 32 = a)
    (hv : rf.get rs2 = val)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hcont : ∀ dm' : Mem 32, (dm' =⋆ Eq ((UInt32.ofBitVec val).At a) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .store a .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((sz, ⟨.SW rs2 ⟨baseReg, .int64 imm⟩⟩) :: rest) Q := by
  refine execStraightLineCT_swStep (old := UInt32.ofBitVec old) (R := R) (ha ▸ hmem) (ha ▸ hal)
    fun dm' hdm' => ?_
  rw [ha, hv] at hdm'
  rw [ha]
  exact hcont dm' hdm'

theorem byteStepCT_jal_step {img : ByteArray} {base : BitVec 32} {off sz : Nat} {rd : Reg}
    {imm : Int64} {tgtOff : Nat} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgt : (base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32) =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf.set rd (base + BitVec.ofNat 32 (off + sz)), dm, csrs⟩, pcAt base tgtOff⟩,
        tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff := by
    rw [← htgt]
    unfold pcAt
    generalize base + BitVec.ofNat 32 off = a
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32, pcAt_add, hbranch, heven, Kraken.Effects.All]
  exact hcont

def lazyFoldAddWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let o0 := u0 + k
  let c0 : BitVec 32 := if o0.ult k then 1#32 else 0#32
  let o1 := u1 + c0
  let c1 : BitVec 32 := if o1.ult c0 then 1#32 else 0#32
  let o2 := u2 + c1
  let c2 : BitVec 32 := if o2.ult c1 then 1#32 else 0#32
  let b2 := k - c2
  let o3 := u3 - b2
  let b3 : BitVec 32 := if u3.ult b2 then 1#32 else 0#32
  let o4 := u4 - b3
  let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
  let o5 := u5 - b4
  let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
  let b5k := k + b5
  let o6 := u6 - b5k
  let b6 : BitVec 32 := if u6.ult b5k then 1#32 else 0#32
  let d7 := k - b6
  let o7 := u7 + d7
  [o0, o1, o2, o3, o4, o5, o6, o7]

private theorem add_sub_mod32_exists (u a b : BitVec 32) :
    ∃ q : Int, ((u + (a - b)).toNat : Int) = (u.toNat : Int) + a.toNat - b.toNat + q * 2 ^ 32 := by
  have hu := u.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hmod : ((u + (a - b)).toNat : Int) % (2 ^ 32 : Int) =
      ((u.toNat : Int) + a.toNat - b.toNat) % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, Nat.add_mod_mod, Int.natCast_emod,
      show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl,
      show ((u.toNat + (2 ^ 32 - b.toNat + a.toNat) : Nat) : Int) =
        ((u.toNat : Int) + a.toNat - b.toNat) + 1 * (2 ^ 32 : Int) by omega,
      Int.add_mul_emod_self_right, Int.emod_emod]
  have hdvd : (2 ^ 32 : Int) ∣ (((u + (a - b)).toNat : Int) - ((u.toNat : Int) + a.toNat -
    b.toNat)) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  exact ⟨q, by omega⟩

private theorem add_carry_r (u c : BitVec 32) :
    let cy : BitVec 32 := if (u + c).ult c then 1#32 else 0#32
    (u + c).toNat + 2 ^ 32 * cy.toNat = u.toNat + c.toNat ∧ cy.toNat ≤ 1 := by
  have h := u32_add_carry_spec c u
  rw [BitVec.add_comm] at h
  exact ⟨by dsimp; omega, h.2⟩

theorem evalWords32_lazyFoldAddWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32)
    (hk : k.toNat ≤ 4) :
    evalWords32 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 k) =
      (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta) % 2 ^ 256 := by
  dsimp only [lazyFoldAddWords]
  let c0 : BitVec 32 := if (u0 + k).ult k then 1#32 else 0#32
  let c1 : BitVec 32 := if (u1 + c0).ult c0 then 1#32 else 0#32
  let c2 : BitVec 32 := if (u2 + c1).ult c1 then 1#32 else 0#32
  have ⟨h0, _⟩ := add_carry_r u0 k
  have ⟨h1, _⟩ := add_carry_r u1 c0
  have ⟨h2, hc2⟩ := add_carry_r u2 c1
  change c2.toNat ≤ 1 at hc2
  have hc2_le_k : c2.toNat ≤ k.toNat := by
    by_cases hkz : k = 0#32
    · subst hkz
      have h0z : c0 = 0#32 := by simp [c0, BitVec.ult]
      have h1z : c1 = 0#32 := by simp [c1, h0z, BitVec.ult]
      have h2z : c2 = 0#32 := by simp [c2, h1z, BitVec.ult]
      simp [h2z]
    · cases h : k.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h) hkz
      | succ _ => omega
  have hb2Nat : (k - c2).toNat = k.toNat - c2.toNat := by
    rw [BitVec.toNat_sub]
    have := k.isLt
    omega
  let b3 : BitVec 32 := if u3.ult (k - c2) then 1#32 else 0#32
  have ⟨h3, hb3⟩ := u32_sub_borrow_spec u3 (k - c2)
  let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
  have ⟨h4, hb4⟩ := u32_sub_borrow_spec u4 b3
  let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
  have ⟨h5, hb5⟩ := u32_sub_borrow_spec u5 b4
  change b5.toNat ≤ 1 at hb5
  have hb5kNat : (k + b5).toNat = k.toNat + b5.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  let b6 : BitVec 32 := if u6.ult (k + b5) then 1#32 else 0#32
  have ⟨h6, hb6⟩ := u32_sub_borrow_spec u6 (k + b5)
  have hModInt :
      ((evalWords32 [u0 + k, u1 + c0, u2 + c1, u3 - (k - c2), u4 - b3, u5 - b4, u6 - (k + b5),
        u7 + (k - b6)] : Nat) : Int) % (2 ^ 256 : Int) =
      ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta : Nat) : Int) %
        (2 ^ 256 : Int) := by
    simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    rw [show (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 by decide]
    obtain ⟨q7, hq7⟩ := add_sub_mod32_exists u7 k b6
    rw [hq7]
    have e0 : ((u0 + k).toNat : Int) + 2 ^ 32 * c0.toNat = u0.toNat + k.toNat := by
      exact_mod_cast h0
    have e1 : ((u1 + c0).toNat : Int) + 2 ^ 32 * c1.toNat = u1.toNat + c0.toNat := by
      exact_mod_cast h1
    have e2 : ((u2 + c1).toNat : Int) + 2 ^ 32 * c2.toNat = u2.toNat + c1.toNat := by
      exact_mod_cast h2
    have e3 :
      ((u3 - (k - c2)).toNat : Int) + (k.toNat - c2.toNat) = u3.toNat + 2 ^ 32 * b3.toNat := by
      rw [hb2Nat] at h3
      have h3i : ((u3 - (k - c2)).toNat : Int) + ((k.toNat - c2.toNat : Nat) : Int) =
        u3.toNat + 2 ^ 32 * b3.toNat := by exact_mod_cast h3
      rwa [Int.ofNat_sub hc2_le_k] at h3i
    have e4 : ((u4 - b3).toNat : Int) + b3.toNat = u4.toNat + 2 ^ 32 * b4.toNat := by
      exact_mod_cast h4
    have e5 : ((u5 - b4).toNat : Int) + b4.toNat = u5.toNat + 2 ^ 32 * b5.toNat := by
      exact_mod_cast h5
    have e6 :
      ((u6 - (k + b5)).toNat : Int) + (k.toNat + b5.toNat) = u6.toNat + 2 ^ 32 * b6.toNat := by
      rw [hb5kNat] at h6; exact_mod_cast h6
    have hdiff :
        (((u0 + k).toNat : Int) + 2 ^ 32 * (((u1 + c0).toNat : Int) + 2 ^ 32 *
          (((u2 + c1).toNat : Int) + 2 ^ 32 * (((u3 - (k - c2)).toNat : Int) + 2 ^ 32 *
          (((u4 - b3).toNat : Int) + 2 ^ 32 * (((u5 - b4).toNat : Int) + 2 ^ 32 *
          (((u6 - (k + b5)).toNat : Int) + 2 ^ 32 *
          ((u7.toNat : Int) + k.toNat - b6.toNat + q7 * 2 ^ 32)))))))) =
        ((u0.toNat : Int) + 2 ^ 32 * ((u1.toNat : Int) + 2 ^ 32 *
          ((u2.toNat : Int) + 2 ^ 32 * ((u3.toNat : Int) + 2 ^ 32 *
          ((u4.toNat : Int) + 2 ^ 32 * ((u5.toNat : Int) + 2 ^ 32 *
          ((u6.toNat : Int) + 2 ^ 32 * u7.toNat)))))) +
          (k.toNat : Int) * (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1)) + q7 * (2 ^ 256 : Int) := by
      rw [show (2 ^ 256 : Int) = (2 ^ 32 : Int) ^ 8 by rw [← Int.pow_mul],
        show (2 ^ 224 : Int) = (2 ^ 32 : Int) ^ 7 by rw [← Int.pow_mul],
        show (2 ^ 192 : Int) = (2 ^ 32 : Int) ^ 6 by rw [← Int.pow_mul],
        show (2 ^ 96 : Int) = (2 ^ 32 : Int) ^ 3 by rw [← Int.pow_mul]]
      generalize (2 ^ 32 : Int) = B at e0 e1 e2 e3 e4 e5 e6 ⊢; grobner
    rw [hdiff, Int.add_mul_emod_self_right]
  have hModNat : evalWords32
      [u0 + k, u1 + c0, u2 + c1, u3 - (k - c2), u4 - b3, u5 - b4, u6 - (k + b5), u7 + (k - b6)] %
      2 ^ 256 = (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta) % 2 ^ 256 := by
    exact_mod_cast hModInt
  rw [← hModNat, Nat.mod_eq_of_lt (evalWords32_8_lt rfl)]

def lazyFoldSubWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32
  let o0 := u0 - k
  let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32
  let o1 := u1 - b0
  let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32
  let o2 := u2 - b1
  let c2 := k - b2
  let o3 := u3 + c2
  let c3 : BitVec 32 := if o3.ult c2 then 1#32 else 0#32
  let o4 := u4 + c3
  let c4 : BitVec 32 := if o4.ult c3 then 1#32 else 0#32
  let o5 := u5 + c4
  let c5 : BitVec 32 := if o5.ult c4 then 1#32 else 0#32
  let c5k := c5 + k
  let o6 := u6 + c5k
  let c6 : BitVec 32 := if o6.ult c5k then 1#32 else 0#32
  let d7 := c6 - k
  let o7 := u7 + d7
  [o0, o1, o2, o3, o4, o5, o6, o7]

theorem evalWords32_lazyFoldSubWords (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32)
    (hk : k.toNat ≤ 4) :
    (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 k) + k.toNat * p256Delta) % 2 ^ 256 =
      evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
  dsimp only [lazyFoldSubWords]
  let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32
  have ⟨h0, _⟩ := u32_sub_borrow_spec u0 k
  let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32
  have ⟨h1, _⟩ := u32_sub_borrow_spec u1 b0
  let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32
  have ⟨h2, hb2⟩ := u32_sub_borrow_spec u2 b1
  change b2.toNat ≤ 1 at hb2
  have hb2_le_k : b2.toNat ≤ k.toNat := by
    by_cases hkz : k = 0#32
    · subst hkz
      have h0z : b0 = 0#32 := by simp [b0, BitVec.ult]
      have h1z : b1 = 0#32 := by simp [b1, h0z, BitVec.ult]
      have h2z : b2 = 0#32 := by simp [b2, h1z, BitVec.ult]
      simp [h2z]
    · cases h : k.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h) hkz
      | succ _ => omega
  have hc2Nat : (k - b2).toNat = k.toNat - b2.toNat := by
    rw [BitVec.toNat_sub]
    have := k.isLt
    omega
  let c3 : BitVec 32 := if (u3 + (k - b2)).ult (k - b2) then 1#32 else 0#32
  have ⟨h3, hc3⟩ := add_carry_r u3 (k - b2)
  let c4 : BitVec 32 := if (u4 + c3).ult c3 then 1#32 else 0#32
  have ⟨h4, hc4⟩ := add_carry_r u4 c3
  let c5 : BitVec 32 := if (u5 + c4).ult c4 then 1#32 else 0#32
  have ⟨h5, hc5⟩ := add_carry_r u5 c4
  change c5.toNat ≤ 1 at hc5
  have hc5kNat : (c5 + k).toNat = c5.toNat + k.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  let c6 : BitVec 32 := if (u6 + (c5 + k)).ult (c5 + k) then 1#32 else 0#32
  have ⟨h6, hc6⟩ := add_carry_r u6 (c5 + k)
  have hModInt :
      ((evalWords32 [u0 - k, u1 - b0, u2 - b1, u3 + (k - b2), u4 + c3, u5 + c4, u6 + (c5 + k),
        u7 + (c6 - k)] + k.toNat * p256Delta : Nat) : Int) % (2 ^ 256 : Int) =
      ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] : Nat) : Int) % (2 ^ 256 : Int) := by
    simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    rw [show (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 by decide]
    obtain ⟨q7, hq7⟩ := add_sub_mod32_exists u7 c6 k
    rw [hq7]
    have e0 : ((u0 - k).toNat : Int) + k.toNat = u0.toNat + 2 ^ 32 * b0.toNat := by
      exact_mod_cast h0
    have e1 : ((u1 - b0).toNat : Int) + b0.toNat = u1.toNat + 2 ^ 32 * b1.toNat := by
      exact_mod_cast h1
    have e2 : ((u2 - b1).toNat : Int) + b1.toNat = u2.toNat + 2 ^ 32 * b2.toNat := by
      exact_mod_cast h2
    have e3 :
      ((u3 + (k - b2)).toNat : Int) + 2 ^ 32 * c3.toNat = u3.toNat + (k.toNat - b2.toNat) := by
      rw [hc2Nat] at h3
      have h3i : ((u3 + (k - b2)).toNat : Int) + 2 ^ 32 * c3.toNat =
        u3.toNat + ((k.toNat - b2.toNat : Nat) : Int) := by exact_mod_cast h3
      rwa [Int.ofNat_sub hb2_le_k] at h3i
    have e4 : ((u4 + c3).toNat : Int) + 2 ^ 32 * c4.toNat = u4.toNat + c3.toNat := by
      exact_mod_cast h4
    have e5 : ((u5 + c4).toNat : Int) + 2 ^ 32 * c5.toNat = u5.toNat + c4.toNat := by
      exact_mod_cast h5
    have e6 :
      ((u6 + (c5 + k)).toNat : Int) + 2 ^ 32 * c6.toNat = u6.toNat + (c5.toNat + k.toNat) := by
      rw [hc5kNat] at h6; exact_mod_cast h6
    have hdiff :
        (((u0 - k).toNat : Int) + 2 ^ 32 * (((u1 - b0).toNat : Int) + 2 ^ 32 *
          (((u2 - b1).toNat : Int) + 2 ^ 32 * (((u3 + (k - b2)).toNat : Int) + 2 ^ 32 *
          (((u4 + c3).toNat : Int) + 2 ^ 32 * (((u5 + c4).toNat : Int) + 2 ^ 32 *
          (((u6 + (c5 + k)).toNat : Int) + 2 ^ 32 *
          ((u7.toNat : Int) + c6.toNat - k.toNat + q7 * 2 ^ 32)))))))) +
          (k.toNat : Int) * (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1) =
        ((u0.toNat : Int) + 2 ^ 32 * ((u1.toNat : Int) + 2 ^ 32 *
          ((u2.toNat : Int) + 2 ^ 32 * ((u3.toNat : Int) + 2 ^ 32 *
          ((u4.toNat : Int) + 2 ^ 32 * ((u5.toNat : Int) + 2 ^ 32 *
          ((u6.toNat : Int) + 2 ^ 32 * u7.toNat))))))) + q7 * (2 ^ 256 : Int) := by
      rw [show (2 ^ 256 : Int) = (2 ^ 32 : Int) ^ 8 by rw [← Int.pow_mul],
        show (2 ^ 224 : Int) = (2 ^ 32 : Int) ^ 7 by rw [← Int.pow_mul],
        show (2 ^ 192 : Int) = (2 ^ 32 : Int) ^ 6 by rw [← Int.pow_mul],
        show (2 ^ 96 : Int) = (2 ^ 32 : Int) ^ 3 by rw [← Int.pow_mul]]
      generalize (2 ^ 32 : Int) = B at e0 e1 e2 e3 e4 e5 e6 ⊢; grobner
    rw [hdiff, Int.add_mul_emod_self_right]
  have hModNat : (evalWords32
      [u0 - k, u1 - b0, u2 - b1, u3 + (k - b2), u4 + c3, u5 + c4, u6 + (c5 + k), u7 + (c6 - k)] +
      k.toNat * p256Delta) % 2 ^ 256 = evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] % 2 ^ 256 := by
    exact_mod_cast hModInt
  rw [hModNat, Nat.mod_eq_of_lt (evalWords32_8_lt rfl)]

/-! ## 2. `.Llazy_load8` (`0x005a`), `.Llazy_fold_add_reg` (`0x0164`), `.Llazy_fold_sub_reg`
(`0x0008`) -/

def lazyLoad8Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .s1 ⟨.a0, .int64 4⟩⟩)
  , (4, ⟨.LW .gp ⟨.a0, .int64 8⟩⟩), (4, ⟨.LW .tp ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a0, .int64 20⟩⟩), (2, ⟨.ADD .x27 .x0 .a3⟩)
  , (4, ⟨.LW .x26 ⟨.a0, .int64 16⟩⟩), (2, ⟨.LW .a1 ⟨.a0, .int64 24⟩⟩)
  , (2, ⟨.LW .a2 ⟨.a0, .int64 28⟩⟩) ]

theorem lazyLoad8_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 41)
      (lazyLoad8Body ++ [(2, ⟨.JALR .x0 .t2 (.int64 0)⟩)]) = true := by
  decide +kernel

noncomputable def lazyFoldAddBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .s0 .s0 .a5⟩), (2, ⟨.SW .s0 ⟨.a0, .int64 0⟩⟩), (4, ⟨.SLTU .a4 .s0 .a5⟩)
  , (2, ⟨.ADD .s1 .s1 .a4⟩), (2, ⟨.SW .s1 ⟨.a0, .int64 4⟩⟩), (4, ⟨.SLTU .a4 .s1 .a4⟩)
  , (4, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .a4 .gp .a4⟩), (4, ⟨.SUB .a4 .a5 .a4⟩)
  , (4, ⟨.SW .gp ⟨.a0, .int64 8⟩⟩), (4, ⟨.SUB .a3 .tp .a4⟩), (4, ⟨.SLTU .a4 .tp .a4⟩)
  , (4, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩), (4, ⟨.SUB .a3 .x26 .a4⟩), (4, ⟨.SLTU .a4 .x26 .a4⟩)
  , (4, ⟨.SW .a3 ⟨.a0, .int64 16⟩⟩), (4, ⟨.SUB .a3 .x27 .a4⟩), (4, ⟨.SLTU .a4 .x27 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩), (2, ⟨.ADD .a4 .a4 .a5⟩), (4, ⟨.SUB .a3 .a1 .a4⟩)
  , (4, ⟨.SLTU .a4 .a1 .a4⟩), (4, ⟨.SW .a3 ⟨.a0, .int64 24⟩⟩), (4, ⟨.SUB .a5 .a5 .a4⟩)
  , (2, ⟨.ADD .a2 .a2 .a5⟩), (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩) ]

theorem lazyFoldAdd_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 174)
      (lazyFoldAddBody ++ [(4, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by
  decide +kernel

noncomputable def lazyFoldSubBody : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .a4 .s0 .a5⟩), (2, ⟨.SUB .s0 .s0 .a5⟩), (2, ⟨.SW .s0 ⟨.a0, .int64 0⟩⟩)
  , (4, ⟨.SLTU .a3 .s1 .a4⟩), (2, ⟨.SUB .s1 .s1 .a4⟩), (2, ⟨.SW .s1 ⟨.a0, .int64 4⟩⟩)
  , (4, ⟨.SLTU .a4 .gp .a3⟩), (4, ⟨.SUB .gp .gp .a3⟩), (4, ⟨.SUB .a4 .a5 .a4⟩)
  , (4, ⟨.SW .gp ⟨.a0, .int64 8⟩⟩), (4, ⟨.ADD .a3 .tp .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩), (4, ⟨.ADD .a3 .x26 .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 16⟩⟩), (4, ⟨.ADD .a3 .x27 .a4⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩), (2, ⟨.ADD .a4 .a4 .a5⟩), (4, ⟨.ADD .a3 .a1 .a4⟩)
  , (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 24⟩⟩), (2, ⟨.SUB .a4 .a4 .a5⟩)
  , (2, ⟨.ADD .a2 .a2 .a4⟩), (2, ⟨.SW .a2 ⟨.a0, .int64 28⟩⟩) ]

theorem lazyFoldSub_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 0)
      (lazyFoldSubBody ++ [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by
  decide +kernel

private theorem sharedField_fit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤
    2 ^ 32 := by
      rw [sharedFieldWords_length]
      decide

def lazyLoad8Leak (a0 t2Val : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x005a#32 2, .load a0 .W32, .fetch 0x005c#32 2, .load (a0 + 4#32) .W32
  , .fetch 0x005e#32 4, .load (a0 + 8#32) .W32, .fetch 0x0062#32 4, .load (a0 + 12#32) .W32
  , .fetch 0x0066#32 2, .load (a0 + 20#32) .W32, .fetch 0x0068#32 2
  , .fetch 0x006a#32 4, .load (a0 + 16#32) .W32, .fetch 0x006e#32 2, .load (a0 + 24#32) .W32
  , .fetch 0x0070#32 2, .load (a0 + 28#32) .W32, .fetch 0x0072#32 2, .jalr t2Val ]

theorem lazy_load8_ct {a0 t2Val : BitVec 32} {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {R : Mem 32 → Prop} {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32}
    {tr0 : LeakTrace 32}
    (ha0 : rf0.get .a0 = a0) (ht2 : rf0.get .t2 = t2Val)
    (hal : isAligned .W32 a0 = true) (ht2Even : t2Val.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 [u0, u1, u2, u3, u4, u5, u6, u7] ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (t2Val.zeroExtend 64) ∧
        st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
        st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
        st.ms.data.regs.get .x26 = u4 ∧ st.ms.data.regs.get .x27 = u5 ∧
        st.ms.data.regs.get .a1 = u6 ∧ st.ms.data.regs.get .a2 = u7 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .tp → r ≠ .a3 →
          r ≠ .x26 → r ≠ .x27 → r ≠ .a1 → r ≠ .a2 → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ lazyLoad8Leak a0 t2Val)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 82⟩, tr0⟩ := by
  have hchk := checkStraightLineBlock_of_halfStream (h0 := 41) sharedField_fit (by decide)
    (by decide +kernel : checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 41)
      lazyLoad8Body = true)
  have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 106) =
      some (2, ⟨.JALR .x0 .t2 (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 53) sharedField_fit (by decide) (by decide +kernel)
  have hW := words8In_of_wordsAt rfl hmem
  obtain ⟨R0, h0⟩ := hW.2 0 (by decide)
  obtain ⟨R1, h1⟩ := hW.2 1 (by decide)
  obtain ⟨R2, h2⟩ := hW.2 2 (by decide)
  obtain ⟨R3, h3⟩ := hW.2 3 (by decide)
  obtain ⟨R4, h4⟩ := hW.2 4 (by decide)
  obtain ⟨R5, h5⟩ := hW.2 5 (by decide)
  obtain ⟨R6, h6⟩ := hW.2 6 (by decide)
  obtain ⟨R7, h7⟩ := hW.2 7 (by decide)
  have al4 : ∀ k : Nat, k % 4 = 0 → isAligned .W32 (a0 + BitVec.ofNat 32 k) = true :=
    fun k hk => isAligned_w32_add hal k hk
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hchk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 106 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
      st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
      st.ms.data.regs.get .x26 = u4 ∧ st.ms.data.regs.get .x27 = u5 ∧
      st.ms.data.regs.get .a1 = u6 ∧ st.ms.data.regs.get .a2 = u7 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .tp → r ≠ .a3 →
        r ≠ .x26 → r ≠ .x27 → r ≠ .a1 → r ≠ .a2 → st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ (lazyLoad8Leak a0 t2Val).take 17) ?_) ?_
  · unfold lazyLoad8Body
    refine sl_lw (a := a0) (v := u0) (R := R0)
      (by rw [ha0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
      (by simpa using h0) hal ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 4#32) (v := u1) (R := R1) (by rg; rw [ha0]; rfl) h1 (al4 4 (by decide))
      ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 8#32) (v := u2) (R := R2) (by rg; rw [ha0]; rfl) h2 (al4 8 (by decide))
      ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 12#32) (v := u3) (R := R3) (by rg; rw [ha0]; rfl) h3
      (al4 12 (by decide)) ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 20#32) (v := u5) (R := R5) (by rg; rw [ha0]; rfl) h5
      (al4 20 (by decide)) ?_
    rintro _ rfl
    refine sl_add (v := u5) (by rg) ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 16#32) (v := u4) (R := R4) (by rg; rw [ha0]; rfl) h4
      (al4 16 (by decide)) ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 24#32) (v := u6) (R := R6) (by rg; rw [ha0]; rfl) h6
      (al4 24 (by decide)) ?_
    rintro _ rfl
    refine sl_lw (a := a0 + 28#32) (v := u7) (R := R7) (by rg; rw [ha0]; rfl) h7
      (al4 28 (by decide)) ?_
    rintro _ rfl
    exact execStraightLineCT_nil ⟨rfl, rfl, by rg, by rg, by rg, by rg, by rg, by rg, by rg, by rg,
      fun r hs0 hs1 hgp htp ha3 h26 h27 ha1 ha2 => by
        simp only [RegFile.get_set_of_ne, hs0.symm, hs1.symm, hgp.symm, htp.symm, ha3.symm,
          h26.symm, h27.symm, ha1.symm, ha2.symm, ne_eq, not_false_eq_true],
      by simp only [lazyLoad8Leak, List.take, List.append_assoc, List.cons_append,
        List.nil_append]; rfl⟩
  · rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdmem, hs0, hs1, hgp, htp, h26, h27, ha1, ha2, hoth, htr1⟩
    exact byteStepCT_jr_done hretFd
      ((hoth .t2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans ht2) ht2Even
      ⟨rfl, hdmem, hs0, hs1, hgp, htp, h26, h27, ha1, ha2, hoth, by
        dsimp only at htr1 ⊢
        rw [htr1]
        simp only [lazyLoad8Leak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]; rfl⟩

def lazyFoldAddLeak (a0 ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0164#32 2, .fetch 0x0166#32 2, .store a0 .W32, .fetch 0x0168#32 4
  , .fetch 0x016c#32 2, .fetch 0x016e#32 2, .store (a0 + 4#32) .W32, .fetch 0x0170#32 4
  , .fetch 0x0174#32 4, .fetch 0x0178#32 4, .fetch 0x017c#32 4
  , .fetch 0x0180#32 4, .store (a0 + 8#32) .W32, .fetch 0x0184#32 4, .fetch 0x0188#32 4
  , .fetch 0x018c#32 4, .store (a0 + 12#32) .W32, .fetch 0x0190#32 4, .fetch 0x0194#32 4
  , .fetch 0x0198#32 4, .store (a0 + 16#32) .W32, .fetch 0x019c#32 4, .fetch 0x01a0#32 4
  , .fetch 0x01a4#32 2, .store (a0 + 20#32) .W32, .fetch 0x01a6#32 2
  , .fetch 0x01a8#32 4, .fetch 0x01ac#32 4, .fetch 0x01b0#32 4, .store (a0 + 24#32) .W32
  , .fetch 0x01b4#32 4, .fetch 0x01b8#32 2, .fetch 0x01ba#32 2, .store (a0 + 28#32) .W32
  , .fetch 0x01bc#32 4, .jalr ra ]

private theorem wordsAt8_eq_sep (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    WordsAt a [w0, w1, w2, w3, w4, w5, w6, w7] =
      Eq ((UInt32.ofBitVec w0).At a) ⋆
      (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
      (Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      (Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆
      (Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      (Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆
      (Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      (Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ Eq (([] : List UInt8).At (a + 32#32))))))))) := by
  simp only [WordsAt, BitVec.add_assoc]
  rfl

theorem lazy_fold_add_reg_ct {a0 ra k : BitVec 32} {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (holdLen : old.length = 8)
    (ha0 : rf0.get .a0 = a0) (hra : rf0.get .ra = ra) (hk : rf0.get .a5 = k)
    (hs0 : rf0.get .s0 = u0) (hs1 : rf0.get .s1 = u1) (hgp : rf0.get .gp = u2)
    (htp : rf0.get .tp = u3) (h26 : rf0.get .x26 = u4) (h27 : rf0.get .x27 = u5)
    (ha1 : rf0.get .a1 = u6) (ha2 : rf0.get .a2 = u7)
    (hal : isAligned .W32 a0 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 k) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .a2 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ lazyFoldAddLeak a0 ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 348⟩, tr0⟩ := by
  match old, holdLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_eq_sep] at hmem
    have hchk := checkStraightLineBlock_of_halfStream (h0 := 174) sharedField_fit (by decide)
      (by decide +kernel : checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 174)
        lazyFoldAddBody = true)
    have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 436) =
        some (4, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 218) sharedField_fit (by decide) (by decide +kernel)
    have al4 : ∀ n : Nat, n % 4 = 0 → isAligned .W32 (a0 + BitVec.ofNat 32 n) = true :=
      fun n hn => isAligned_w32_add hal n hn
    let o0 := u0 + k
    let c0 : BitVec 32 := if o0.ult k then 1#32 else 0#32
    let o1 := u1 + c0
    let c1 : BitVec 32 := if o1.ult c0 then 1#32 else 0#32
    let o2 := u2 + c1
    let c2 : BitVec 32 := if o2.ult c1 then 1#32 else 0#32
    let b2 := k - c2
    let o3 := u3 - b2
    let b3 : BitVec 32 := if u3.ult b2 then 1#32 else 0#32
    let o4 := u4 - b3
    let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
    let o5 := u5 - b4
    let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
    let b5k := k + b5
    let o6 := u6 - b5k
    let b6 : BitVec 32 := if u6.ult b5k then 1#32 else 0#32
    let d7 := k - b6
    let o7 := u7 + d7
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hchk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 436 ∧
        (st.ms.data.dmem =⋆ WordsAt a0 [o0, o1, o2, o3, o4, o5, o6, o7] ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .a2 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ (lazyFoldAddLeak a0 ra).take 34) ?_) ?_
    · unfold lazyFoldAddBody
      refine sl_add (v := o0) (by rw [hs0, hk]) ?_
      rintro _ rfl
      refine sl_sw (a := a0) (val := o0) (old := w0)
        (by rg; rw [ha0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
        (by rg) (by ecancel) hal fun _ hdm1 => ?_; clear hmem
      refine sl_sltu (v := c0) (by rg; rw [hk]) ?_
      rintro _ rfl
      refine sl_add (v := o1) (by rg; rw [hs1]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 4#32) (val := o1) (old := w1) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 4 (by decide)) fun _ hdm2 => ?_; clear hdm1
      refine sl_sltu (v := c1) (by rg; rfl) ?_
      rintro _ rfl
      refine sl_add (v := o2) (by rg; rw [hgp]) ?_
      rintro _ rfl
      refine sl_sltu (v := c2) (by rg; rfl) ?_
      rintro _ rfl
      refine sl_sub (v := b2) (by rg; rw [hk]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 8#32) (val := o2) (old := w2) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 8 (by decide)) fun _ hdm3 => ?_; clear hdm2
      refine sl_sub (v := o3) (by rg; rw [htp]) ?_
      rintro _ rfl
      refine sl_sltu (v := b3) (by rg; rw [htp]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 12#32) (val := o3) (old := w3) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 12 (by decide)) fun _ hdm4 => ?_; clear hdm3
      refine sl_sub (v := o4) (by rg; rw [h26]) ?_
      rintro _ rfl
      refine sl_sltu (v := b4) (by rg; rw [h26]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 16#32) (val := o4) (old := w4) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 16 (by decide)) fun _ hdm5 => ?_; clear hdm4
      refine sl_sub (v := o5) (by rg; rw [h27]) ?_
      rintro _ rfl
      refine sl_sltu (v := b5) (by rg; rw [h27]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 20#32) (val := o5) (old := w5) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 20 (by decide)) fun _ hdm6 => ?_; clear hdm5
      refine sl_add (v := b5k) (by rg; rw [hk, BitVec.add_comm]) ?_
      rintro _ rfl
      refine sl_sub (v := o6) (by rg; rw [ha1]) ?_
      rintro _ rfl
      refine sl_sltu (v := b6) (by rg; rw [ha1]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 24#32) (val := o6) (old := w6) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 24 (by decide)) fun _ hdm7 => ?_; clear hdm6
      refine sl_sub (v := d7) (by rg; rw [hk]) ?_
      rintro _ rfl
      refine sl_add (v := o7) (by rg; rw [ha2]) ?_
      rintro _ rfl
      refine sl_sw (a := a0 + 28#32) (val := o7) (old := w7) (by rg; rw [ha0]; rfl) (by rg)
        (by ecancel) (al4 28 (by decide)) fun _ hdm8 => ?_; clear hdm7
      exact execStraightLineCT_nil ⟨rfl, by rw [wordsAt8_eq_sep]; ecancel, by rg; exact ha0,
        fun r h0 h1 hg h3 h4 h5 h2 => by
          simp only [RegFile.get_set_of_ne, h0.symm, h1.symm, hg.symm, h3.symm, h4.symm,
            h5.symm, h2.symm, ne_eq, not_false_eq_true],
        by simp only [lazyFoldAddLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append]; rfl⟩
    · rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdm, ha0', hoth, htr1⟩
      exact byteStepCT_jr_done hretFd
        ((hoth .ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hra) hraEven
        ⟨rfl, hdm, ha0', hoth, by
          dsimp only at htr1 ⊢
          rw [htr1]
          simp only [lazyFoldAddLeak, List.take, List.append_assoc, List.cons_append,
            List.nil_append]; rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
