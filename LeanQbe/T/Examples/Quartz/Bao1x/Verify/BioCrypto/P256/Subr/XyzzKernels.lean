/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MemUtilKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge

/-!
# Shared Relocatable P-256 XYZZ Bytecode Engine & Curve Kernels
(`P256.Subr.XyzzKernels`)

Verifies the shared, relocatable pure-RV32IMC P-256 XYZZ curve-arithmetic bytecode engine
(`run_bc`, 82 B) ONCE over `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem`
+ `P256CurveMath` (`<= std3`, zero `sorry`, zero `simp` bombs), and certifies all 4 `.rodata`
XYZZ point-arithmetic bytecode tables across all **7** multi-core ECDSA binaries:

1. **Shared XYZZ Bytecode Interpreter (`run_bc`, all 7 multi-core ECDSA binaries):**
   `runBc_spec` + 7 1-line `by decide` `RunBcLayout` certificates (`4core_c0..3`, `3core_c0..2`).
2. **Certified `.rodata` XYZZ Point Tables (`P256CurveMath`):**
   - `bc_dbl` (38 B, **7/7** binaries) `⇒` `xyzzDblMont` (`xyzzDblBc_spec`),
   - `bc_mmadd` (28 B, **7/7** binaries) `⇒` `xyzzMmadd` (`xyzzMmaddBc_spec`),
   - `bc_dbl_xzz` (26 B, **2** binaries) `⇒` `xyzzDblXzz` (`xyzzDblXzzBc_spec`),
   - `bc_xyzz_add` (44 B, **3** binaries) `⇒` `xyzzAddMont` (`xyzzAddBc_spec`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

/-! ## Private Relocatable Stepping & BitVec Helpers -/

private theorem isAligned16_add_const {a : BitVec 32} (hal : isAligned .W16 a = true)
    (off : Nat) (hoff : off % 2 = 0) :
    isAligned .W16 (a + BitVec.ofNat 32 off) = true := by
  rw [isAligned_iff_mod] at hal ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at hal ⊢
  omega

private theorem isAligned32_sub_const {a : BitVec 32} (hal : isAligned .W32 a = true)
    (k : Nat) (hk : k % 4 = 0) (hkLt : k < 2 ^ 32) :
    isAligned .W32 (a - BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at hal ⊢
  simp only [MemWidth.bytes, BitVec.toNat_sub, BitVec.toNat_ofNat] at hal ⊢
  have := a.isLt
  rw [Nat.mod_eq_of_lt hkLt]
  omega

private theorem setWidth32_ofBitVec_zeroExtend (v : BitVec 32) :
    BitVec.setWidth 32 (Int64.ofBitVec (v.zeroExtend 64)).toBitVec = v := by
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec]
  change ((v.setWidth 64).setWidth 32).toNat = v.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt v.isLt]

private theorem reloc_lh_off {subr : ByteArray} {subrBase : BitVec 32} {pcOff sz off : Nat}
    {rd rs1 : Reg} {v : BitVec 16} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hpc : pcOff < subr.size)
    (hdec : decodeAt subr pcOff = some (sz, ⟨.LH rd ⟨rs1, .int64 (Int64.ofNat off)⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt16.ofBitVec v).At (d.regs.get rs1 + BitVec.ofNat 32 off)) ⋆ R)
    (hmal : isAligned .W16 (d.regs.get rs1 + BitVec.ofNat 32 off) = true)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (v.signExtend 32) }, pcAt subrBase (pcOff + sz)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 pcOff) sz,
          .load (d.regs.get rs1 + BitVec.ofNat 32 off) .W16]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase pcOff⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hpc hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
  rw [pcAt_setWidth32, pcAt_add_off, i64_setWidth32_ofNat, load_all_u16_sep hmem hmal]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  exact hcont

private theorem reloc_blt_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BLT rs1 rs2 (.int64 delta)⟩))
    (hlo : (d.regs.get rs1).slt (d.regs.get rs2) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (d.regs.get rs1).slt (d.regs.get rs2) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      have hi : Int64.ofInt delta.toInt = delta := by
        apply Int64.toBitVec_inj.mp
        rw [Int64.toBitVec_ofInt, Int64.toInt, BitVec.ofInt_toInt]
      conv =>
        lhs
        rw [← hi]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hsumEv : (subrBase + BitVec.ofNat 32 ((off : Int) + delta.toInt).toNat).toNat % 2 = 0 := by
      have hfit' := hhi ht
      have hpar' := hpar ht
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hbt]
    unfold pcAt at hcont ⊢
    change Kraken.Effects.All _ (if (BitVec.setWidth 32
        (Int64.ofBitVec ((subrBase + BitVec.ofNat 32
          ((off : Int) + delta.toInt).toNat).zeroExtend 64)).toBitVec).toNat % 2 = 0
      then _ else _)
    rw [setWidth32_ofBitVec_zeroExtend]
    simp only [hsumEv, ↓reduceIte, Kraken.Effects.All]
    exact hcont

private theorem reloc_jal_any {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rd : Reg} {delta : Int64} {target : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.JAL rd (.int64 delta)⟩))
    (htgt : pcAt subrBase off + delta = Int64.ofBitVec (target.zeroExtend 64))
    (htev : target.toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subrBase + BitVec.ofNat 32 (off + sz)) },
        Int64.ofBitVec (target.zeroExtend 64)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, MachineData.setReg,
    Kraken.Effects.All]
  rw [pcAt_nextPc]
  simp only [pcAt_setWidth32, htgt, Config.rv32imc, Config.bits, Config.ialign,
    setWidth32_ofBitVec_zeroExtend, htev, ↓reduceIte, Kraken.Effects.All]
  exact hcont

private theorem readU16LE_of_subImageAt {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {rel : Nat} (hsub : SubImageAt img subr baseAddr subrBase) (hfit : rel + 2 ≤ subr.size) :
    readU16LE img ((subrBase.toNat - baseAddr.toNat) + rel) = readU16LE subr rel := by
  unfold readU16LE
  have h0 := hsub.2.2.2 rel (by omega)
  have h1 := hsub.2.2.2 (rel + 1) (by omega)
  rw [show (subrBase.toNat - baseAddr.toNat) + rel + 1 =
    (subrBase.toNat - baseAddr.toNat) + (rel + 1) by omega, h0, h1]

private theorem readU32LE_of_subImageAt {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {rel : Nat} (hsub : SubImageAt img subr baseAddr subrBase) (hfit : rel + 4 ≤ subr.size) :
    readU32LE img ((subrBase.toNat - baseAddr.toNat) + rel) = readU32LE subr rel := by
  unfold readU32LE
  have h0 := hsub.2.2.2 rel (by omega)
  have h1 := hsub.2.2.2 (rel + 1) (by omega)
  have h2 := hsub.2.2.2 (rel + 2) (by omega)
  have h3 := hsub.2.2.2 (rel + 3) (by omega)
  rw [show (subrBase.toNat - baseAddr.toNat) + rel + 1 =
      (subrBase.toNat - baseAddr.toNat) + (rel + 1) by omega,
    show (subrBase.toNat - baseAddr.toNat) + rel + 2 =
      (subrBase.toNat - baseAddr.toNat) + (rel + 2) by omega,
    show (subrBase.toNat - baseAddr.toNat) + rel + 3 =
      (subrBase.toNat - baseAddr.toNat) + (rel + 3) by omega, h0, h1, h2, h3]

private theorem decodeAt_of_subImageAt {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {rel sz : Nat} {ins : Instr}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hevBase : (subrBase.toNat - baseAddr.toNat) % 2 = 0)
    (hdec : decodeAt subr rel = some (sz, ins)) :
    decodeAt img ((subrBase.toNat - baseAddr.toNat) + rel) = some (sz, ins) := by
  have hle := hsub.2.1
  have hImgSz := hsub.2.2.1
  unfold decodeAt at hdec ⊢
  split at hdec
  · rename_i hrel2
    have hsum2 : ((subrBase.toNat - baseAddr.toNat) + rel) % 2 = 0 := by omega
    simp only [hsum2, ↓reduceIte]
    split at hdec
    · rename_i h2
      have h2' : (subrBase.toNat - baseAddr.toNat) + rel + 2 ≤ img.size := by omega
      simp only [h2', ↓reduceIte, readU16LE_of_subImageAt hsub h2]
      dsimp only at hdec ⊢
      split at hdec
      · rename_i h32
        simp only [h32, ↓reduceIte]
        split at hdec
        · rename_i h4
          have h4' : (subrBase.toNat - baseAddr.toNat) + rel + 4 ≤ img.size := by omega
          simp only [h4', ↓reduceIte, readU32LE_of_subImageAt hsub h4]
          exact hdec
        · cases hdec
      · rename_i h16
        simp only [h16]
        exact hdec
    · cases hdec
  · cases hdec

private theorem decodeAluBlock_of_subImageAt {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hevBase : (subrBase.toNat - baseAddr.toNat) % 2 = 0) :
    ∀ (n rel : Nat) (ops : List (Nat × Operation)),
      decodeAluBlock subr rel n = some ops →
      decodeAluBlock img ((subrBase.toNat - baseAddr.toNat) + rel) n = some ops
  | 0, _, _, h => by simpa [decodeAluBlock] using h
  | n + 1, rel, ops, h => by
    unfold decodeAluBlock at h ⊢
    cases hd : decodeAt subr rel with
    | none =>
      rw [hd] at h
      cases h
    | some p =>
      rcases p with ⟨sz, ins⟩
      rw [hd] at h
      rw [decodeAt_of_subImageAt hsub hevBase hd]
      dsimp only at h ⊢
      split at h
      · rename_i halu
        simp only [halu, ↓reduceIte]
        cases hrest : decodeAluBlock subr (rel + sz) n with
        | none =>
          rw [hrest] at h
          cases h
        | some rest =>
          rw [hrest] at h
          have ih := decodeAluBlock_of_subImageAt hsub hevBase n (rel + sz) rest hrest
          rw [show (subrBase.toNat - baseAddr.toNat) + rel + sz =
            (subrBase.toNat - baseAddr.toNat) + (rel + sz) by omega, ih]
          exact h
      · cases h

private theorem bv32_shr3_and480 (x : BitVec 32) :
    (x >>> 3) &&& 480#32 = ((x >>> 8) &&& 15#32) <<< 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
  | 5, _ | 6, _ | 7, _ | 8, _ => simp
  | k + 9, hk =>
    have h480 : (480#32 : BitVec 32).getLsbD (k + 9) = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : Nat.testBit 480 (k + 9) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 480 < 2 ^ 9)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ k + 9)))
      simp [ht]
    have h15 : (15#32 : BitVec 32).getLsbD (k + 4) = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : Nat.testBit 15 (k + 4) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k + 4)))
      simp [ht]
    have hsub : k + 9 - 5 = k + 4 := by omega
    simp [h480, hsub, h15]

private theorem bv32_shl1_and480 (x : BitVec 32) :
    (x <<< 1) &&& 480#32 = ((x >>> 4) &&& 15#32) <<< 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
  | 5, _ | 6, _ | 7, _ | 8, _ => simp
  | k + 9, hk =>
    have h480 : (480#32 : BitVec 32).getLsbD (k + 9) = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : Nat.testBit 480 (k + 9) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 480 < 2 ^ 9)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ k + 9)))
      simp [ht]
    have h15 : (15#32 : BitVec 32).getLsbD (k + 4) = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : Nat.testBit 15 (k + 4) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k + 4)))
      simp [ht]
    have hsub : k + 9 - 5 = k + 4 := by omega
    simp [h480, hsub, h15]

private theorem bv32_even_and_not1 {v : BitVec 32} (hev : v.toNat % 2 = 0) :
    (v &&& ~~~1#32) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases k with
  | zero =>
    have hv0 : v.getLsbD 0 = false := by
      simp [BitVec.getLsbD, Nat.testBit_zero, hev]
    simp only [hv0, Bool.false_and]
  | succ j =>
    have h1 : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : Nat.testBit 1 (j + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j + 1)))
      simp [ht]
    simp only [hk, h1, decide_true, Bool.not_false, Bool.and_true]

@[expose] public section

/-! ## 1. Shared Relocatable XYZZ Bytecode Engine (`run_bc`, all 7 multi-core ECDSA binaries) -/

/-- Decoded `run_bc` instruction operating on 8 stack-allocated `Fe8` slots `0..7`. -/
inductive BcOp where
  | mul (dst a b : Fin 8)
  | add (dst a b : Fin 8)
  | sub (dst a b : Fin 8)
  deriving DecidableEq, Repr

/-- Exact 16-bit halfword encoding of a `BcOp` (`BC_MUL` / `BC_ADD` / `BC_SUB`). -/
def BcOp.encode : BcOp → BitVec 16
  | .mul d a b => BitVec.ofNat 16 (d.val * 256 + a.val * 16 + b.val)
  | .add d a b => BitVec.ofNat 16 (0x1000 + d.val * 256 + a.val * 16 + b.val)
  | .sub d a b => BitVec.ofNat 16 (0x2000 + d.val * 256 + a.val * 16 + b.val)

/-- Pure mod-`p256` Montgomery-domain semantics of a single `BcOp` on 8 field slots. -/
def evalBcOpMod (op : BcOp) (S : Fin 8 → Nat) : Fin 8 → Nat :=
  match op with
  | .mul d a b => fun i => if i = d then montMul (S a) (S b) else S i
  | .add d a b => fun i => if i = d then fpAdd (S a) (S b) else S i
  | .sub d a b => fun i => if i = d then fpSub (S a) (S b) else S i

/-- Pure mod-`p256` Montgomery-domain semantics of a bytecode program. -/
def evalBcProgMod : List BcOp → (Fin 8 → Nat) → (Fin 8 → Nat)
  | [], S => S
  | op :: ops, S => evalBcProgMod ops (evalBcOpMod op S)

/-- 8-slot `Fe8` stack frame `S 0 .. S 7` at `base + 0 .. base + 224`. -/
noncomputable def slots8At (base : BitVec 32) (S : Fin 8 → Fe8) : Mem 32 → Prop :=
  fe8At base (S 0) ⋆ fe8At (base + 32#32) (S 1) ⋆
  fe8At (base + 64#32) (S 2) ⋆ fe8At (base + 96#32) (S 3) ⋆
  fe8At (base + 128#32) (S 4) ⋆ fe8At (base + 160#32) (S 5) ⋆
  fe8At (base + 192#32) (S 6) ⋆ fe8At (base + 224#32) (S 7)

/-- Little-endian 16-bit halfword array stored in data memory starting at `addr`. -/
noncomputable def hwsAt (addr : BitVec 32) : List (BitVec 16) → Mem 32 → Prop
  | [] => Eq ∅
  | h :: hs => Eq ((UInt16.ofBitVec h).At addr) ⋆ hwsAt (addr + 2#32) hs

private theorem hwsAt_cons (a : BitVec 32) (h : BitVec 16) (hs : List (BitVec 16)) :
    hwsAt a (h :: hs) = (Eq ((UInt16.ofBitVec h).At a) ⋆ hwsAt (a + 2#32) hs) := rfl

/-- Abstract constant-time field-operation oracle contract for `run_bc`'s 3 `jal` targets
(`fe_mul`, `fe_add`, `fe_sub`) over an 8-slot `Fe8` stack frame. -/
structure FieldOpsOracle (img : ByteArray) (baseAddr mulPc addPc subPc : BitVec 32) where
  mulLeak : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32
  addLeak : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32
  subLeak : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32
  mul_spec : ∀ (sp0 : BitVec 32) (S : Fin 8 → Fe8) (dst a b : Fin 8)
      (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      isAligned .W32 sp0 = true →
      d.regs.get .sp = sp0 - 8#32 →
      d.regs.get .a0 = sp0 + BitVec.ofNat 32 (dst.val * 32) →
      d.regs.get .a1 = sp0 + BitVec.ofNat 32 (a.val * 32) →
      d.regs.get .a2 = sp0 + BitVec.ofNat 32 (b.val * 32) →
      (d.dmem =⋆ slots8At sp0 S ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = sp0 - 8#32 ∧
          (∃ out : Fe8,
            out.val % p256 = montMul (S a).val (S b).val ∧
            st.ms.data.dmem =⋆ slots8At sp0 (fun i => if i = dst then out else S i) ⋆ R) ∧
          st.leak = tr ++ mulLeak (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
            (d.regs.get .ra))
        ⟨⟨d, Int64.ofBitVec (mulPc.zeroExtend 64)⟩, tr⟩
  add_spec : ∀ (sp0 : BitVec 32) (S : Fin 8 → Fe8) (dst a b : Fin 8)
      (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      isAligned .W32 sp0 = true →
      d.regs.get .sp = sp0 - 8#32 →
      d.regs.get .a0 = sp0 + BitVec.ofNat 32 (dst.val * 32) →
      d.regs.get .a1 = sp0 + BitVec.ofNat 32 (a.val * 32) →
      d.regs.get .a2 = sp0 + BitVec.ofNat 32 (b.val * 32) →
      (d.dmem =⋆ slots8At sp0 S ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = sp0 - 8#32 ∧
          (∃ out : Fe8,
            out.val % p256 = fpAdd (S a).val (S b).val ∧
            st.ms.data.dmem =⋆ slots8At sp0 (fun i => if i = dst then out else S i) ⋆ R) ∧
          st.leak = tr ++ addLeak (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
            (d.regs.get .ra))
        ⟨⟨d, Int64.ofBitVec (addPc.zeroExtend 64)⟩, tr⟩
  sub_spec : ∀ (sp0 : BitVec 32) (S : Fin 8 → Fe8) (dst a b : Fin 8)
      (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      isAligned .W32 sp0 = true →
      d.regs.get .sp = sp0 - 8#32 →
      d.regs.get .a0 = sp0 + BitVec.ofNat 32 (dst.val * 32) →
      d.regs.get .a1 = sp0 + BitVec.ofNat 32 (a.val * 32) →
      d.regs.get .a2 = sp0 + BitVec.ofNat 32 (b.val * 32) →
      (d.dmem =⋆ slots8At sp0 S ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = sp0 - 8#32 ∧
          (∃ out : Fe8,
            out.val % p256 = fpSub (S a).val (S b).val ∧
            st.ms.data.dmem =⋆ slots8At sp0 (fun i => if i = dst then out else S i) ⋆ R) ∧
          st.leak = tr ++ subLeak (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
            (d.regs.get .ra))
        ⟨⟨d, Int64.ofBitVec (subPc.zeroExtend 64)⟩, tr⟩

/-- Fixed 11-instruction bytecode bit-extraction ALU block (`+26..+56`, 32B) inside `run_bc`. -/
noncomputable def runBcDecOps : List (Nat × Operation) :=
  [(2, .ADDI .a5 .sp (.int64 8)),
   (4, .SRLI .a0 .a3 3), (4, .ANDI .a0 .a0 (.int64 480)), (2, .ADD .a0 .a0 .a5),
   (4, .SLLI .a1 .a3 1), (4, .ANDI .a1 .a1 (.int64 480)), (2, .ADD .a1 .a1 .a5),
   (4, .ANDI .a2 .a3 (.int64 15)), (2, .SLLI .a2 .a2 5), (2, .ADD .a2 .a2 .a5),
   (2, .SRLI .a3 .a3 12)]

/-- Decode bundle for the 82-byte `run_bc` routine at `runBcOff` inside an image `img`
(shared across all 7 multi-core ECDSA binaries, differing only in `mulDelta`, `subDelta`,
`addDelta`). -/
structure RunBcLayout (img : ByteArray) (runBcOff : Nat)
    (mulDelta subDelta addDelta : Int64) : Prop where
  hfit : runBcOff + 82 ≤ img.size
  hpro : decodeAluBlock img runBcOff 3 =
    some [(2, .LUI .a5 (.int64 1)), (2, .ADD .a0 .a0 .a5), (2, .ADDI .sp .sp (.int64 (-8)))]
  hsw0 : decodeAt img (runBcOff + 6) = some (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)
  hsw4 : decodeAt img (runBcOff + 8) = some (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩)
  hnop : decodeAluBlock img (runBcOff + 10) 1 = some [(2, .ADDI .x0 .x0 (.int64 0))]
  hlwPc : decodeAt img (runBcOff + 12) = some (2, ⟨.LW .a5 ⟨.sp, .int64 4⟩⟩)
  hlh : decodeAt img (runBcOff + 14) = some (4, ⟨.LH .a3 ⟨.a5, .int64 0⟩⟩)
  hblt : decodeAt img (runBcOff + 18) = some (4, ⟨.BLT .a3 .x0 (.int64 58)⟩)
  hinc : decodeAluBlock img (runBcOff + 22) 1 = some [(2, .ADDI .a5 .a5 (.int64 2))]
  hswPc : decodeAt img (runBcOff + 24) = some (2, ⟨.SW .a5 ⟨.sp, .int64 4⟩⟩)
  hdec : decodeAluBlock img (runBcOff + 26) runBcDecOps.length = some runBcDecOps
  hbne0 : decodeAt img (runBcOff + 58) = some (2, ⟨.BNE .a3 .x0 (.int64 6)⟩)
  hjalMul : decodeAt img (runBcOff + 60) = some (2, ⟨.JAL .ra (.int64 mulDelta)⟩)
  hjMul : decodeAt img (runBcOff + 62) = some (2, ⟨.JAL .x0 (.int64 (-50))⟩)
  hdec1 : decodeAluBlock img (runBcOff + 64) 1 = some [(2, .ADDI .a3 .a3 (.int64 (-1)))]
  hbeq1 : decodeAt img (runBcOff + 66) = some (2, ⟨.BEQ .a3 .x0 (.int64 6)⟩)
  hjalSub : decodeAt img (runBcOff + 68) = some (2, ⟨.JAL .ra (.int64 subDelta)⟩)
  hjSub : decodeAt img (runBcOff + 70) = some (2, ⟨.JAL .x0 (.int64 (-58))⟩)
  hjalAdd : decodeAt img (runBcOff + 72) = some (2, ⟨.JAL .ra (.int64 addDelta)⟩)
  hjAdd : decodeAt img (runBcOff + 74) = some (2, ⟨.JAL .x0 (.int64 (-62))⟩)
  hlwRa : decodeAt img (runBcOff + 76) = some (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩)
  haddSp : decodeAluBlock img (runBcOff + 78) 1 = some [(2, .ADDI .sp .sp (.int64 8))]
  hret : decodeAt img (runBcOff + 80) = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩)

/-- Boolean layout checker for fast 1-line `by decide` `RunBcLayout` certificates. -/
noncomputable def runBcCheck (img : BioCryptoImage) (runBcOff : Nat)
    (mulDelta subDelta addDelta : Int64) : Bool :=
  let hws := bioSliceHws img runBcOff (runBcOff + 82)
  decide (hws.length = 41) &&
  decide (decodeHwsAluBlock hws 0 3 =
    some [(2, .LUI .a5 (.int64 1)), (2, .ADD .a0 .a0 .a5), (2, .ADDI .sp .sp (.int64 (-8)))]) &&
  decide (decodeHwsAt hws 3 = some (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)) &&
  decide (decodeHwsAt hws 4 = some (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩)) &&
  decide (decodeHwsAluBlock hws 5 1 = some [(2, .ADDI .x0 .x0 (.int64 0))]) &&
  decide (decodeHwsAt hws 6 = some (2, ⟨.LW .a5 ⟨.sp, .int64 4⟩⟩)) &&
  decide (decodeHwsAt hws 7 = some (4, ⟨.LH .a3 ⟨.a5, .int64 0⟩⟩)) &&
  decide (decodeHwsAt hws 9 = some (4, ⟨.BLT .a3 .x0 (.int64 58)⟩)) &&
  decide (decodeHwsAluBlock hws 11 1 = some [(2, .ADDI .a5 .a5 (.int64 2))]) &&
  decide (decodeHwsAt hws 12 = some (2, ⟨.SW .a5 ⟨.sp, .int64 4⟩⟩)) &&
  decide (decodeHwsAluBlock hws 13 runBcDecOps.length = some runBcDecOps) &&
  decide (decodeHwsAt hws 29 = some (2, ⟨.BNE .a3 .x0 (.int64 6)⟩)) &&
  decide (decodeHwsAt hws 30 = some (2, ⟨.JAL .ra (.int64 mulDelta)⟩)) &&
  decide (decodeHwsAt hws 31 = some (2, ⟨.JAL .x0 (.int64 (-50))⟩)) &&
  decide (decodeHwsAluBlock hws 32 1 = some [(2, .ADDI .a3 .a3 (.int64 (-1)))]) &&
  decide (decodeHwsAt hws 33 = some (2, ⟨.BEQ .a3 .x0 (.int64 6)⟩)) &&
  decide (decodeHwsAt hws 34 = some (2, ⟨.JAL .ra (.int64 subDelta)⟩)) &&
  decide (decodeHwsAt hws 35 = some (2, ⟨.JAL .x0 (.int64 (-58))⟩)) &&
  decide (decodeHwsAt hws 36 = some (2, ⟨.JAL .ra (.int64 addDelta)⟩)) &&
  decide (decodeHwsAt hws 37 = some (2, ⟨.JAL .x0 (.int64 (-62))⟩)) &&
  decide (decodeHwsAt hws 38 = some (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩)) &&
  decide (decodeHwsAluBlock hws 39 1 = some [(2, .ADDI .sp .sp (.int64 8))]) &&
  decide (decodeHwsAt hws 40 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))

private theorem runBcLayout_of_check {img : BioCryptoImage} {runBcOff : Nat}
    {mulDelta subDelta addDelta : Int64}
    (hev : runBcOff % 2 = 0)
    (hfitImg : bioRegionsHwLen img.textRegions * 2 < 2 ^ 32)
    (hlen : runBcOff + 82 ≤ bioRegionsHwLen img.textRegions * 2)
    (hchk : runBcCheck img runBcOff mulDelta subDelta addDelta = true) :
    RunBcLayout (bioImageBytes img) runBcOff mulDelta subDelta addDelta := by
  dsimp only [runBcCheck] at hchk
  generalize hhws : bioSliceHws img runBcOff (runBcOff + 82) = hws at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLen41, h0⟩, h6⟩, h8⟩, h10⟩, h12⟩, h14⟩, h18⟩,
    h22⟩, h24⟩, h26⟩, h58⟩, h60⟩, h62⟩, h64⟩, h66⟩, h68⟩, h70⟩, h72⟩, h74⟩, h76⟩, h78⟩, h80⟩
  have h41 : (runBcOff + 82 - runBcOff) / 2 = 41 := by omega
  have hsub : SubImageAt (bioImageBytes img) (bioHalfwordsToBytes hws)
      0#32 (BitVec.ofNat 32 runBcOff) :=
    subImageAt_bioImage_of_hwSlice hev hfitImg (by
        rw [hLen41]
        omega)
      (by
          rw [hLen41, ← hhws]
          unfold bioSliceHws
          rw [h41])
  have hbase : (BitVec.ofNat 32 runBcOff).toNat - (0#32 : BitVec 32).toNat = runBcOff := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hszImg : runBcOff + 82 ≤ (bioImageBytes img).size := by
    have h1 := hsub.2.2.1
    rw [size_bioHalfwordsToBytes, hLen41] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    rw [Nat.mod_eq_of_lt (by omega : runBcOff < 2 ^ 32)] at h1
    omega
  have liftAt : ∀ (rel sz : Nat) (ins : Instr), rel % 2 = 0 →
      decodeHwsAt hws (rel / 2) = some (sz, ins) →
      decodeAt (bioImageBytes img) (runBcOff + rel) = some (sz, ins) := by
    intro rel sz ins hrel hd
    have h1 := decodeAt_of_subImageAt hsub (by omega) (decodeAt_of_hws (hws := hws) hrel hd)
    rwa [hbase] at h1
  have liftBlk : ∀ (rel : Nat) (ops : List (Nat × Operation)), rel % 2 = 0 →
      decodeHwsAluBlock hws (rel / 2) ops.length = some ops →
      decodeAluBlock (bioImageBytes img) (runBcOff + rel) ops.length = some ops := by
    intro rel ops hrel hd
    have h1 := decodeAluBlock_of_subImageAt hsub (by omega) ops.length rel ops
      (decodeAluBlock_of_hws (hws := hws) hrel hd)
    rwa [hbase] at h1
  exact ⟨hszImg,
    by simpa using liftBlk 0 [(2, .LUI .a5 (.int64 1)), (2, .ADD .a0 .a0 .a5),
      (2, .ADDI .sp .sp (.int64 (-8)))] (by decide) h0,
    liftAt 6 2 _ (by decide) h6, liftAt 8 2 _ (by decide) h8,
    liftBlk 10 [(2, .ADDI .x0 .x0 (.int64 0))] (by decide) h10, liftAt 12 2 _ (by decide) h12,
    liftAt 14 4 _ (by decide) h14, liftAt 18 4 _ (by decide) h18,
    liftBlk 22 [(2, .ADDI .a5 .a5 (.int64 2))] (by decide) h22, liftAt 24 2 _ (by decide) h24,
    liftBlk 26 runBcDecOps (by decide) h26,
    liftAt 58 2 _ (by decide) h58, liftAt 60 2 _ (by decide) h60,
    liftAt 62 2 _ (by decide) h62,
    liftBlk 64 [(2, .ADDI .a3 .a3 (.int64 (-1)))] (by decide) h64,
    liftAt 66 2 _ (by decide) h66, liftAt 68 2 _ (by decide) h68,
    liftAt 70 2 _ (by decide) h70, liftAt 72 2 _ (by decide) h72,
    liftAt 74 2 _ (by decide) h74, liftAt 76 2 _ (by decide) h76,
    liftBlk 78 [(2, .ADDI .sp .sp (.int64 8))] (by decide) h78, liftAt 80 2 _ (by decide) h80⟩

private theorem bcOp_encode_decode (op : BcOp) :
    let x : BitVec 32 := op.encode.signExtend 32
    x.slt 0#32 = false ∧
    match op with
    | .mul d a b =>
      ((x >>> 3) &&& 480#32) = BitVec.ofNat 32 (d.val * 32) ∧
      ((x <<< 1) &&& 480#32) = BitVec.ofNat 32 (a.val * 32) ∧
      ((x &&& 15#32) <<< 5) = BitVec.ofNat 32 (b.val * 32) ∧
      (x >>> 12) = 0#32
    | .add d a b =>
      ((x >>> 3) &&& 480#32) = BitVec.ofNat 32 (d.val * 32) ∧
      ((x <<< 1) &&& 480#32) = BitVec.ofNat 32 (a.val * 32) ∧
      ((x &&& 15#32) <<< 5) = BitVec.ofNat 32 (b.val * 32) ∧
      (x >>> 12) = 1#32
    | .sub d a b =>
      ((x >>> 3) &&& 480#32) = BitVec.ofNat 32 (d.val * 32) ∧
      ((x <<< 1) &&& 480#32) = BitVec.ofNat 32 (a.val * 32) ∧
      ((x &&& 15#32) <<< 5) = BitVec.ofNat 32 (b.val * 32) ∧
      (x >>> 12) = 2#32 := by
  have haux : ∀ (tag d a b : Nat), tag ≤ 2 → d < 8 → a < 8 → b < 8 →
      let x : BitVec 32 := (BitVec.ofNat 16 (tag * 4096 + d * 256 + a * 16 + b)).signExtend 32
      x.slt 0#32 = false ∧
      ((x >>> 3) &&& 480#32) = BitVec.ofNat 32 (d * 32) ∧
      ((x <<< 1) &&& 480#32) = BitVec.ofNat 32 (a * 32) ∧
      ((x &&& 15#32) <<< 5) = BitVec.ofNat 32 (b * 32) ∧
      (x >>> 12) = BitVec.ofNat 32 tag := by
    intro tag d a b htag hd ha hb
    let n := tag * 4096 + d * 256 + a * 16 + b
    have hlt15 : n < 2 ^ 15 := by omega
    have hse : (BitVec.ofNat 16 n).signExtend 32 = BitVec.ofNat 32 n := by
      have hmsb : (BitVec.ofNat 16 n).msb = false := by
        rw [BitVec.msb_eq_decide]
        simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hmsb, Bool.false_eq_true,
        ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.add_zero]
    dsimp only
    change let x := (BitVec.ofNat 16 n).signExtend 32
    _
    dsimp only
    rw [hse, bv32_shr3_and480, bv32_shl1_and480]
    have h15 : (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 := by decide
    have htoInt : (BitVec.ofNat 32 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
      simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [BitVec.slt, htoInt, show (0#32 : BitVec 32).toInt = 0 from rfl,
        decide_eq_false_iff_not]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, h15,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, h15,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, h15, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
      omega
  cases op with
  | mul d a b => simpa [BcOp.encode] using haux 0 d.val a.val b.val (by decide) d.isLt a.isLt b.isLt
  | add d a b => simpa [BcOp.encode] using haux 1 d.val a.val b.val (by decide) d.isLt a.isLt b.isLt
  | sub d a b => simpa [BcOp.encode] using haux 2 d.val a.val b.val (by decide) d.isLt a.isLt b.isLt

private theorem evalAluOps_runBcDec (rf : RegFile 32) :
    let rf' := evalAluOps rf runBcDecOps
    let sp0 := rf.get .sp + 8#32
    let x := rf.get .a3
    rf'.get .sp = rf.get .sp ∧
    rf'.get .a0 = ((x >>> 3) &&& 480#32) + sp0 ∧
    rf'.get .a1 = ((x <<< 1) &&& 480#32) + sp0 ∧
    rf'.get .a2 = ((x &&& 15#32) <<< 5) + sp0 ∧
    rf'.get .a3 = x >>> 12 := by
  cases rf
  dsimp only [runBcDecOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
  have h480 : (480 : Int64).toBitVec.setWidth 32 = 480#32 := rfl
  have h15 : (15 : Int64).toBitVec.setWidth 32 = 15#32 := rfl
  rw [h8, h480, h15]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Public `CtProfile.bao1x` leakage trace of `run_bc` loop over bytecode program `ops`. -/
noncomputable def runBcLoopLeak {img : ByteArray} {baseAddr mulPc addPc subPc : BitVec 32}
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (sp0 : BitVec 32) (runBcOff : Nat) : BitVec 32 → List BcOp → LeakTrace 32
  | bcPtr, [] =>
    [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 12)) 2, .load (sp0 - 4#32) .W32,
     .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 14)) 4, .load bcPtr .W16,
     .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 18)) 4, .branch true]
  | bcPtr, op :: ops =>
    let pre :=
      [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 12)) 2, .load (sp0 - 4#32) .W32,
       .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 14)) 4, .load bcPtr .W16,
       .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 18)) 4, .branch false,
       .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 22)) 2,
       .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 24)) 2, .store (sp0 - 4#32) .W32] ++
      aluBlockLeak baseAddr (runBcOff + 26) runBcDecOps
    let mid := match op with
      | .mul d a b =>
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 58)) 2, .branch false,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 60)) 2, .jump] ++
        oracle.mulLeak (sp0 + BitVec.ofNat 32 (d.val * 32))
          (sp0 + BitVec.ofNat 32 (a.val * 32)) (sp0 + BitVec.ofNat 32 (b.val * 32))
          (baseAddr + BitVec.ofNat 32 (runBcOff + 62)) ++
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 62)) 2, .jump]
      | .add d a b =>
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 58)) 2, .branch true,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 64)) 2,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 66)) 2, .branch true,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 72)) 2, .jump] ++
        oracle.addLeak (sp0 + BitVec.ofNat 32 (d.val * 32))
          (sp0 + BitVec.ofNat 32 (a.val * 32)) (sp0 + BitVec.ofNat 32 (b.val * 32))
          (baseAddr + BitVec.ofNat 32 (runBcOff + 74)) ++
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 74)) 2, .jump]
      | .sub d a b =>
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 58)) 2, .branch true,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 64)) 2,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 66)) 2, .branch false,
         .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 68)) 2, .jump] ++
        oracle.subLeak (sp0 + BitVec.ofNat 32 (d.val * 32))
          (sp0 + BitVec.ofNat 32 (a.val * 32)) (sp0 + BitVec.ofNat 32 (b.val * 32))
          (baseAddr + BitVec.ofNat 32 (runBcOff + 70)) ++
        [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 70)) 2, .jump]
    pre ++ mid ++ runBcLoopLeak oracle sp0 runBcOff (bcPtr + 2#32) ops

private theorem montMul_mod_lr (a b : Nat) :
    montMul (a % p256) (b % p256) = montMul a b := by
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  rw [Nat.mul_mod (a % p256 * (b % p256)) p256RInv, ← Nat.mul_mod a b p256,
    ← Nat.mul_mod (a * b) p256RInv]

private theorem runBc_loop_spec {img : ByteArray} {baseAddr mulPc addPc subPc : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc) :
    ∀ (ops : List BcOp) (sp0 savedRa bcPtr : BitVec 32) (S : Fin 8 → Fe8)
      (d : MachineData 32) (R : Mem 32 → Prop) (tr : LeakTrace 32),
      isAligned .W32 sp0 = true → isAligned .W16 bcPtr = true →
      d.regs.get .sp = sp0 - 8#32 →
      (d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
        Eq ((UInt32.ofBitVec bcPtr).At (sp0 - 4#32)) ⋆
        hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
        (fun st =>
          st.ms.pc = pcAt baseAddr (runBcOff + 76) ∧
          st.ms.data.regs.get .sp = sp0 - 8#32 ∧
          (∃ S' : Fin 8 → Fe8,
            (∀ i, (S' i).val % p256 = evalBcProgMod ops (fun j => (S j).val % p256) i) ∧
            (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
              Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
              Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 (ops.length * 2))).At (sp0 - 4#32)) ⋆
              hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R)) ∧
          st.leak = tr ++ runBcLoopLeak oracle sp0 runBcOff bcPtr ops)
        ⟨⟨d, pcAt baseAddr (runBcOff + 12)⟩, tr⟩ := by
  have hsz := hlay.hfit
  have h58i : (58 : Int64).toInt = 58 := by decide
  have h6i : (6 : Int64).toInt = 6 := by decide
  have hm50 : (-50 : Int64).toInt = -50 := by decide
  have hm58 : (-58 : Int64).toInt = -58 := by decide
  have hm62 : (-62 : Int64).toInt = -62 := by decide
  have h6lo : ∀ o : Nat, 0 ≤ (o : Int) + (6 : Int64).toInt := fun o => by
    rw [h6i]
    omega
  have h6hi : ∀ o : Nat, o + 6 < img.size →
      baseAddr.toNat + ((o : Int) + (6 : Int64).toInt).toNat ≤ 2 ^ 32 := fun o ho => by
    rw [h6i]
    omega
  have h6ev : ∀ o : Nat, o % 2 = 0 → ((o : Int) + (6 : Int64).toInt).toNat % 2 = 0 := fun o ho => by
    rw [h6i]
    omega
  have hff : (0xffff#16 : BitVec 16).signExtend 32 = 0xffffffff#32 := by decide
  have hffSlt : (0xffffffff#32 : BitVec 32).slt 0#32 = true := by decide
  have hsp4 : ∀ sp0 : BitVec 32, (sp0 - 8#32) + 4#32 = sp0 - 4#32 := fun sp0 => by
    apply BitVec.eq_of_toNat_eq
    have := sp0.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsp8 : ∀ sp0 : BitVec 32, (sp0 - 8#32) + 8#32 = sp0 := fun sp0 => by
    apply BitVec.eq_of_toNat_eq
    have := sp0.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hretMask : ∀ off, (runBcOff + off) % 2 = 0 →
      ((baseAddr + BitVec.ofNat 32 (runBcOff + off)) &&& ~~~1#32) =
      baseAddr + BitVec.ofNat 32 (runBcOff + off) := fun off hev' =>
    bv32_even_and_not1 (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
  intro ops
  induction ops with
  | nil =>
    intro sp0 savedRa bcPtr S d R tr hspAl hbcAl hsp hmem
    refine reloc_lw_off (sz := 2) (off := 4) (rd := .a5) (rs1 := .sp) (v := bcPtr) hal hfit
      (by omega) hlay.hlwPc (by
          rw [hsp, hsp4]
          ecancel)
      (by
          rw [hsp, hsp4]
          exact isAligned32_sub_const hspAl 4 (by decide) (by decide)) ?_
    rw [show runBcOff + 12 + 2 = runBcOff + 14 by omega]
    refine reloc_lh_off (sz := 4) (off := 0) (rd := .a3) (rs1 := .a5) (v := 0xffff#16) hal hfit
      (by omega) hlay.hlh
      (by rw [RegFile.get_set_same _ (by decide), BitVec.add_zero]
          rw [List.map_nil, List.nil_append, hwsAt_cons] at hmem
          ecancel)
      (by
          rw [RegFile.get_set_same _ (by decide), BitVec.add_zero]
          exact hbcAl) ?_
    rw [show runBcOff + 14 + 4 = runBcOff + 18 by omega]
    refine reloc_blt_step (sz := 4) (rs1 := .a3) (rs2 := .x0) (delta := 58) hal hfit (by omega)
      hlay.hblt (fun _ => by
          rw [h58i]
          omega) (fun _ => by
              rw [h58i]
              omega)
      (fun _ => by
          rw [h58i]
          omega) ?_
    dsimp only
    rw [RegFile.get_set_same _ (by decide), show (d.regs.set .a5 bcPtr |>.set .a3 _).get .x0 = 0#32
      from rfl, hff, hffSlt]
    simp only [↓reduceIte]
    rw [show (((runBcOff + 18 : Nat) : Int) + (58 : Int64).toInt).toNat = runBcOff + 76 by
      rw [h58i]
      omega]
    refine .done _ ⟨rfl, ?_, ⟨S, fun _ => rfl, ?_⟩, ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp]
    · simp only [List.length_nil, Nat.zero_mul, BitVec.add_zero]
      ecancel
    · rw [RegFile.get_set_same _ (by decide), hsp, hsp4, BitVec.add_zero]
      simp only [runBcLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
  | cons op rest ih =>
    intro sp0 savedRa bcPtr S d R tr hspAl hbcAl hsp hmem
    have hdecOp := bcOp_encode_decode op
    dsimp only at hdecOp
    rw [List.map_cons, List.cons_append, hwsAt_cons] at hmem
    refine reloc_lw_off (sz := 2) (off := 4) (rd := .a5) (rs1 := .sp) (v := bcPtr) hal hfit
      (by omega) hlay.hlwPc (by
          rw [hsp, hsp4]
          ecancel)
      (by
          rw [hsp, hsp4]
          exact isAligned32_sub_const hspAl 4 (by decide) (by decide)) ?_
    rw [show runBcOff + 12 + 2 = runBcOff + 14 by omega]
    refine reloc_lh_off (sz := 4) (off := 0) (rd := .a3) (rs1 := .a5) (v := op.encode) hal hfit
      (by omega) hlay.hlh
      (by
          rw [RegFile.get_set_same _ (by decide), BitVec.add_zero]
          ecancel)
      (by
          rw [RegFile.get_set_same _ (by decide), BitVec.add_zero]
          exact hbcAl) ?_
    rw [show runBcOff + 14 + 4 = runBcOff + 18 by omega]
    refine reloc_blt_step (sz := 4) (rs1 := .a3) (rs2 := .x0) (delta := 58) hal hfit (by omega)
      hlay.hblt (fun _ => by
          rw [h58i]
          omega) (fun _ => by
              rw [h58i]
              omega)
      (fun _ => by
          rw [h58i]
          omega) ?_
    dsimp only
    rw [RegFile.get_set_same _ (by decide), show (d.regs.set .a5 bcPtr |>.set .a3 _).get .x0 = 0#32
      from rfl, hdecOp.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show runBcOff + 18 + 4 = runBcOff + 22 by omega]
    refine reloc_aluBlock_step [(2, .ADDI .a5 .a5 (.int64 2))] hal hfit hlay.hinc ?_
    rw [show runBcOff + 22 + blockByteSize [(2, .ADDI .a5 .a5 (.int64 2))] = runBcOff + 24 by
      rfl]
    dsimp only [evalAluOps, evalAluOp32, aluBlockLeak]
    let rfPre := (d.regs.set .a5 bcPtr |>.set .a3 (op.encode.signExtend 32) |>.set .a5
      ((d.regs.set .a5 bcPtr |>.set .a3 (op.encode.signExtend 32)).get .a5 +
        (2 : Int64).toBitVec.setWidth 32))
    have ha5Inc : rfPre.get .a5 = bcPtr + 2#32 := by
      dsimp only [rfPre]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
      rfl
    have hspInc : rfPre.get .sp = sp0 - 8#32 := by
      dsimp only [rfPre]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hsp]
    have ha3Pre : rfPre.get .a3 = op.encode.signExtend 32 := by
      dsimp only [rfPre]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .a5) (rs1 := .sp) (old := bcPtr) hal hfit
      (by omega) hlay.hswPc
      (by change d.dmem =⋆ Eq ((UInt32.ofBitVec bcPtr).At (rfPre.get .sp + 4#32)) ⋆ _
          rw [hspInc, hsp4]
          ecancel)
      (by change isAligned .W32 (rfPre.get .sp + 4#32) = true
          rw [hspInc, hsp4]
          exact isAligned32_sub_const hspAl 4 (by decide) (by decide))
      fun dm1 hdm1 => ?_
    rw [show runBcOff + 24 + 2 = runBcOff + 26 by omega]
    refine reloc_aluBlock_step runBcDecOps hal hfit hlay.hdec ?_
    rw [show runBcOff + 26 + blockByteSize runBcDecOps = runBcOff + 58 by rfl]
    let rf1 := evalAluOps rfPre runBcDecOps
    have hDec := evalAluOps_runBcDec rfPre
    dsimp only at hDec
    rw [hspInc, ha3Pre, hsp8] at hDec
    have hdm1' : dm1 =⋆ slots8At sp0 S ⋆
        (Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
         Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp0 - 4#32)) ⋆
         Eq ((UInt16.ofBitVec op.encode).At bcPtr) ⋆
         hwsAt (bcPtr + 2#32) (rest.map BcOp.encode ++ [0xffff#16]) ⋆ R) := by
      change dm1 =⋆ Eq ((UInt32.ofBitVec (rfPre.get .a5)).At (rfPre.get .sp + 4#32)) ⋆ _ at hdm1
      rw [ha5Inc, hspInc, hsp4] at hdm1
      ecancel
    have ha5Load : (d.regs.set .a5 bcPtr).get .a5 = bcPtr :=
      RegFile.get_set_same d.regs (by decide) bcPtr
    have hbcPtrEq : bcPtr + 2#32 + BitVec.ofNat 32 (rest.length * 2) =
        bcPtr + BitVec.ofNat 32 ((op :: rest).length * 2) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hfinish : ∀ (retOff : Nat) (backDelta : Int64) (dIdx : Fin 8) (out : Fe8)
        (d2 : MachineData 32) (mid : LeakTrace 32),
        retOff + 2 ≤ 82 →
        decodeAt img (runBcOff + retOff) = some (2, ⟨.JAL .x0 (.int64 backDelta)⟩) →
        ((runBcOff + retOff : Nat) : Int) + backDelta.toInt = ((runBcOff + 12 : Nat) : Int) →
        d2.regs.get .sp = sp0 - 8#32 →
        (∀ j, (if j = dIdx then out else S j).val % p256 =
          evalBcOpMod op (fun k => (S k).val % p256) j) →
        (d2.dmem =⋆ slots8At sp0 (fun i => if i = dIdx then out else S i) ⋆
          (Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
           Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp0 - 4#32)) ⋆
           Eq ((UInt16.ofBitVec op.encode).At bcPtr) ⋆
           hwsAt (bcPtr + 2#32) (rest.map BcOp.encode ++ [0xffff#16]) ⋆ R)) →
        (mid ++ [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + retOff)) 2, .jump] ++
          runBcLoopLeak oracle sp0 runBcOff (bcPtr + 2#32) rest =
          tr ++ runBcLoopLeak oracle sp0 runBcOff bcPtr (op :: rest)) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
          (fun st =>
            st.ms.pc = pcAt baseAddr (runBcOff + 76) ∧
            st.ms.data.regs.get .sp = sp0 - 8#32 ∧
            (∃ S' : Fin 8 → Fe8,
              (∀ i, (S' i).val % p256 = evalBcProgMod (op :: rest) (fun j => (S j).val % p256) i) ∧
              (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
                Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
                Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 ((op :: rest).length * 2))).At
                  (sp0 - 4#32)) ⋆
                hwsAt bcPtr ((op :: rest).map BcOp.encode ++ [0xffff#16]) ⋆ R)) ∧
            st.leak = tr ++ runBcLoopLeak oracle sp0 runBcOff bcPtr (op :: rest))
          ⟨⟨d2, pcAt baseAddr (runBcOff + retOff)⟩, mid⟩ := by
      intro retOff backDelta dIdx out d2 mid hretFit hjDec hjBack hsp2 hModEq hdm2 hlkEq
      refine reloc_jal_step (off := runBcOff + retOff) (sz := 2) (rd := .x0) (delta := backDelta)
        hal hfit (by omega) hjDec (by omega) (by omega) (by omega) ?_
      rw [show (((runBcOff + retOff : Nat) : Int) + backDelta.toInt).toNat = runBcOff + 12 by omega,
        show d2.regs.set .x0 _ = d2.regs by simp [RegFile.set]]
      refine eventually_trans _ _ _ _ (ih sp0 savedRa (bcPtr + 2#32)
        (fun i => if i = dIdx then out else S i) d2
        (Eq ((UInt16.ofBitVec op.encode).At bcPtr) ⋆ R) _
        hspAl (isAligned16_add_const hbcAl 2 (by decide)) hsp2 (by ecancel)) ?_
      rintro st ⟨hpcF, hspF, ⟨S', hS', hdmF⟩, hlkF⟩
      refine .done _ ⟨hpcF, hspF, ⟨S', fun i => ?_, ?_⟩, ?_⟩
      · rw [hS' i, show (fun j => (if j = dIdx then out else S j).val % p256) =
          evalBcOpMod op (fun j => (S j).val % p256) from funext hModEq]
        rfl
      · rw [hbcPtrEq] at hdmF
        rw [List.map_cons, List.cons_append, hwsAt_cons]
        ecancel
      · rw [hlkF, ← hlkEq]
    have hcall : ∀ (callOff retOff : Nat) (callDelta backDelta : Int64) (tgtPc : BitVec 32)
        (dIdx aIdx bIdx : Fin 8) (rfCur : RegFile 32) (trCur : LeakTrace 32)
        (opLeak : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32)
        (opFn : Nat → Nat → Nat),
        callOff + 2 = retOff → retOff + 2 ≤ 82 → (runBcOff + retOff) % 2 = 0 →
        decodeAt img (runBcOff + callOff) = some (2, ⟨.JAL .ra (.int64 callDelta)⟩) →
        pcAt baseAddr (runBcOff + callOff) + callDelta = Int64.ofBitVec (tgtPc.zeroExtend 64) →
        tgtPc.toNat % 2 = 0 →
        decodeAt img (runBcOff + retOff) = some (2, ⟨.JAL .x0 (.int64 backDelta)⟩) →
        ((runBcOff + retOff : Nat) : Int) + backDelta.toInt = ((runBcOff + 12 : Nat) : Int) →
        rfCur.get .sp = sp0 - 8#32 →
        rfCur.get .a0 = sp0 + BitVec.ofNat 32 (dIdx.val * 32) →
        rfCur.get .a1 = sp0 + BitVec.ofNat 32 (aIdx.val * 32) →
        rfCur.get .a2 = sp0 + BitVec.ofNat 32 (bIdx.val * 32) →
        (∀ (d1 : MachineData 32) (tr1 : LeakTrace 32),
          d1.regs.get .sp = sp0 - 8#32 →
          d1.regs.get .a0 = sp0 + BitVec.ofNat 32 (dIdx.val * 32) →
          d1.regs.get .a1 = sp0 + BitVec.ofNat 32 (aIdx.val * 32) →
          d1.regs.get .a2 = sp0 + BitVec.ofNat 32 (bIdx.val * 32) →
          (d1.dmem =⋆ slots8At sp0 S ⋆
            (Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
             Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp0 - 4#32)) ⋆
             Eq ((UInt16.ofBitVec op.encode).At bcPtr) ⋆
             hwsAt (bcPtr + 2#32) (rest.map BcOp.encode ++ [0xffff#16]) ⋆ R)) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
            (fun st =>
              st.ms.pc = Int64.ofBitVec (((d1.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
              st.ms.data.regs.get .sp = sp0 - 8#32 ∧
              (∃ out : Fe8, out.val % p256 = opFn (S aIdx).val (S bIdx).val ∧
                st.ms.data.dmem =⋆ slots8At sp0 (fun i => if i = dIdx then out else S i) ⋆
                  (Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
                   Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp0 - 4#32)) ⋆
                   Eq ((UInt16.ofBitVec op.encode).At bcPtr) ⋆
                   hwsAt (bcPtr + 2#32) (rest.map BcOp.encode ++ [0xffff#16]) ⋆ R)) ∧
              st.leak = tr1 ++ opLeak (d1.regs.get .a0) (d1.regs.get .a1) (d1.regs.get .a2)
                (d1.regs.get .ra))
            ⟨⟨d1, Int64.ofBitVec (tgtPc.zeroExtend 64)⟩, tr1⟩) →
        (∀ out : Fe8, out.val % p256 = opFn (S aIdx).val (S bIdx).val →
          ∀ j, (if j = dIdx then out else S j).val % p256 =
            evalBcOpMod op (fun k => (S k).val % p256) j) →
        (trCur ++ [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + callOff)) 2, .jump] ++
          opLeak (sp0 + BitVec.ofNat 32 (dIdx.val * 32)) (sp0 + BitVec.ofNat 32 (aIdx.val * 32))
            (sp0 + BitVec.ofNat 32 (bIdx.val * 32))
            (baseAddr + BitVec.ofNat 32 (runBcOff + retOff)) ++
          [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + retOff)) 2, .jump] ++
          runBcLoopLeak oracle sp0 runBcOff (bcPtr + 2#32) rest =
          tr ++ runBcLoopLeak oracle sp0 runBcOff bcPtr (op :: rest)) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
          (fun st =>
            st.ms.pc = pcAt baseAddr (runBcOff + 76) ∧
            st.ms.data.regs.get .sp = sp0 - 8#32 ∧
            (∃ S' : Fin 8 → Fe8,
              (∀ i, (S' i).val % p256 = evalBcProgMod (op :: rest) (fun j => (S j).val % p256) i) ∧
              (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
                Eq ((UInt32.ofBitVec savedRa).At (sp0 - 8#32)) ⋆
                Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 ((op :: rest).length * 2))).At
                  (sp0 - 4#32)) ⋆
                hwsAt bcPtr ((op :: rest).map BcOp.encode ++ [0xffff#16]) ⋆ R)) ∧
            st.leak = tr ++ runBcLoopLeak oracle sp0 runBcOff bcPtr (op :: rest))
          ⟨⟨⟨rfCur, dm1, d.csrs⟩, pcAt baseAddr (runBcOff + callOff)⟩, trCur⟩ := by
      intro callOff retOff callDelta backDelta tgtPc dIdx aIdx bIdx rfCur trCur opLeak opFn
        hretEq hretFit hretEv hjalDec hcallTgt htgtEv hbackDec hbackEq hspC ha0C ha1C ha2C
        hSpec hMod hLk
      refine reloc_jal_any (sz := 2) (rd := .ra) (delta := callDelta) (target := tgtPc)
        hal hfit (by omega) hjalDec hcallTgt htgtEv ?_
      refine eventually_trans _ _ _ _ (hSpec _ _
        (by rw [RegFile.get_set_of_ne _ (by decide), hspC])
        (by rw [RegFile.get_set_of_ne _ (by decide), ha0C])
        (by rw [RegFile.get_set_of_ne _ (by decide), ha1C])
        (by rw [RegFile.get_set_of_ne _ (by decide), ha2C]) hdm1') ?_
      rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ⟨out, houtMod, hdm2⟩, hlk2⟩
      dsimp only at hpc2 hsp2 hdm2 hlk2
      rw [RegFile.get_set_same _ (by decide),
        show runBcOff + callOff + 2 = runBcOff + retOff by omega,
        hretMask retOff hretEv] at hpc2
      subst hpc2 hlk2
      refine hfinish retOff backDelta dIdx out d2 _ hretFit hbackDec hbackEq hsp2
        (hMod out houtMod) hdm2 ?_
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        ha0C, ha1C, ha2C, show runBcOff + callOff + 2 = runBcOff + retOff by omega]
      exact hLk
    cases op with
    | mul dIdx aIdx bIdx =>
      rcases hdecOp.2 with ⟨hd0, ha1, hb2, hop0⟩
      rw [hd0, ha1, hb2, hop0, BitVec.add_comm _ sp0, BitVec.add_comm _ sp0,
        BitVec.add_comm _ sp0] at hDec
      refine reloc_bne_step (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 6) hal hfit (by omega)
        hlay.hbne0 (fun _ => h6lo _) (fun _ => h6hi _ (by omega)) (fun _ => h6ev _ (by omega)) ?_
      dsimp only
      rw [show (evalAluOps rfPre runBcDecOps).get .a3 = 0#32 from hDec.2.2.2.2,
        show (evalAluOps rfPre runBcDecOps).get .x0 = 0#32 from rfl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [show runBcOff + 58 + 2 = runBcOff + 60 by omega]
      refine hcall 60 62 mulDelta (-50) mulPc dIdx aIdx bIdx rf1 _ oracle.mulLeak montMul
        rfl (by omega) (by omega) hlay.hjalMul hmulTgt hmulEv hlay.hjMul
        (by
          rw [hm50]
          omega)
        hDec.1 hDec.2.1 hDec.2.2.1 hDec.2.2.2.1
        (fun d1 tr1 => oracle.mul_spec sp0 S dIdx aIdx bIdx d1 _ tr1 hspAl)
        (fun out houtMod j => by
          dsimp only [evalBcOpMod]
          by_cases hj : j = dIdx
          · simp only [hj, ↓reduceIte, houtMod, montMul_mod_lr]
          · simp [hj]) ?_
      rw [ha5Load, show rfPre.get .sp = sp0 - 8#32 from hspInc, hsp, hsp4, BitVec.add_zero]
      simp only [runBcLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
    | add dIdx aIdx bIdx =>
      rcases hdecOp.2 with ⟨hd0, ha1, hb2, hop1⟩
      rw [hd0, ha1, hb2, hop1, BitVec.add_comm _ sp0, BitVec.add_comm _ sp0,
        BitVec.add_comm _ sp0] at hDec
      refine reloc_bne_step (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 6) hal hfit (by omega)
        hlay.hbne0 (fun _ => h6lo _) (fun _ => h6hi _ (by omega)) (fun _ => h6ev _ (by omega)) ?_
      dsimp only
      rw [show (evalAluOps rfPre runBcDecOps).get .a3 = 1#32 from hDec.2.2.2.2,
        show (evalAluOps rfPre runBcDecOps).get .x0 = 0#32 from rfl,
        show ((1#32 : BitVec 32) != 0#32) = true from rfl]
      simp only [↓reduceIte]
      rw [show (((runBcOff + 58 : Nat) : Int) + (6 : Int64).toInt).toNat = runBcOff + 64 by
        rw [h6i]
        omega]
      refine reloc_aluBlock_step [(2, .ADDI .a3 .a3 (.int64 (-1)))] hal hfit hlay.hdec1 ?_
      rw [show runBcOff + 64 + blockByteSize [(2, .ADDI .a3 .a3 (.int64 (-1)))] =
        runBcOff + 66 by rfl]
      dsimp only [evalAluOps, evalAluOp32, aluBlockLeak]
      let rf1' := rf1.set .a3 (rf1.get .a3 + (-1 : Int64).toBitVec.setWidth 32)
      refine reloc_beq_step (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 6) hal hfit (by omega)
        hlay.hbeq1 (fun _ => h6lo _) (fun _ => h6hi _ (by omega)) (fun _ => h6ev _ (by omega)) ?_
      dsimp only
      have ha3Zero : rf1'.get .a3 = 0#32 := by
        dsimp only [rf1']
        rw [RegFile.get_set_same _ (by decide), hDec.2.2.2.2]
        decide
      rw [show (rf1.set .a3 _).get .a3 = 0#32 from ha3Zero,
        show (rf1.set .a3 _).get .x0 = 0#32 from rfl]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [show (((runBcOff + 66 : Nat) : Int) + (6 : Int64).toInt).toNat = runBcOff + 72 by
        rw [h6i]
        omega]
      have hne1' {r : Reg} (h : .a3 ≠ r) : rf1'.get r = rf1.get r := RegFile.get_set_of_ne _ h _
      refine hcall 72 74 addDelta (-62) addPc dIdx aIdx bIdx rf1' _ oracle.addLeak fpAdd
        rfl (by omega) (by omega) hlay.hjalAdd haddTgt haddEv hlay.hjAdd
        (by
          rw [hm62]
          omega)
        (hne1' (by decide) |>.trans hDec.1) (hne1' (by decide) |>.trans hDec.2.1)
        (hne1' (by decide) |>.trans hDec.2.2.1) (hne1' (by decide) |>.trans hDec.2.2.2.1)
        (fun d1 tr1 => oracle.add_spec sp0 S dIdx aIdx bIdx d1 _ tr1 hspAl)
        (fun out houtMod j => by
          dsimp only [evalBcOpMod]
          by_cases hj : j = dIdx
          · simp only [hj, ↓reduceIte, houtMod, fpAdd, Nat.add_mod, Nat.mod_mod]
          · simp [hj]) ?_
      rw [ha5Load, show rfPre.get .sp = sp0 - 8#32 from hspInc, hsp, hsp4, BitVec.add_zero]
      simp only [runBcLoopLeak, List.append_assoc, List.cons_append, List.nil_append]
    | sub dIdx aIdx bIdx =>
      rcases hdecOp.2 with ⟨hd0, ha1, hb2, hop2⟩
      rw [hd0, ha1, hb2, hop2, BitVec.add_comm _ sp0, BitVec.add_comm _ sp0,
        BitVec.add_comm _ sp0] at hDec
      refine reloc_bne_step (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 6) hal hfit (by omega)
        hlay.hbne0 (fun _ => h6lo _) (fun _ => h6hi _ (by omega)) (fun _ => h6ev _ (by omega)) ?_
      dsimp only
      rw [show (evalAluOps rfPre runBcDecOps).get .a3 = 2#32 from hDec.2.2.2.2,
        show (evalAluOps rfPre runBcDecOps).get .x0 = 0#32 from rfl,
        show ((2#32 : BitVec 32) != 0#32) = true from rfl]
      simp only [↓reduceIte]
      rw [show (((runBcOff + 58 : Nat) : Int) + (6 : Int64).toInt).toNat = runBcOff + 64 by
        rw [h6i]
        omega]
      refine reloc_aluBlock_step [(2, .ADDI .a3 .a3 (.int64 (-1)))] hal hfit hlay.hdec1 ?_
      rw [show runBcOff + 64 + blockByteSize [(2, .ADDI .a3 .a3 (.int64 (-1)))] =
        runBcOff + 66 by rfl]
      dsimp only [evalAluOps, evalAluOp32, aluBlockLeak]
      let rf1' := rf1.set .a3 (rf1.get .a3 + (-1 : Int64).toBitVec.setWidth 32)
      refine reloc_beq_step (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 6) hal hfit (by omega)
        hlay.hbeq1 (fun _ => h6lo _) (fun _ => h6hi _ (by omega)) (fun _ => h6ev _ (by omega)) ?_
      dsimp only
      have ha3One : rf1'.get .a3 = 1#32 := by
        dsimp only [rf1']
        rw [RegFile.get_set_same _ (by decide), hDec.2.2.2.2]
        decide
      rw [show (rf1.set .a3 _).get .a3 = 1#32 from ha3One,
        show (rf1.set .a3 _).get .x0 = 0#32 from rfl,
        show ((1#32 : BitVec 32) == 0#32) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show runBcOff + 66 + 2 = runBcOff + 68 by omega]
      have hne1' {r : Reg} (h : .a3 ≠ r) : rf1'.get r = rf1.get r := RegFile.get_set_of_ne _ h _
      refine hcall 68 70 subDelta (-58) subPc dIdx aIdx bIdx rf1' _ oracle.subLeak fpSub
        rfl (by omega) (by omega) hlay.hjalSub hsubTgt hsubEv hlay.hjSub
        (by
          rw [hm58]
          omega)
        (hne1' (by decide) |>.trans hDec.1) (hne1' (by decide) |>.trans hDec.2.1)
        (hne1' (by decide) |>.trans hDec.2.2.1) (hne1' (by decide) |>.trans hDec.2.2.2.1)
        (fun d1 tr1 => oracle.sub_spec sp0 S dIdx aIdx bIdx d1 _ tr1 hspAl)
        (fun out houtMod j => by
          dsimp only [evalBcOpMod]
          by_cases hj : j = dIdx
          · simp only [hj, ↓reduceIte, houtMod, fpSub, Nat.mod_mod]
          · simp [hj]) ?_
      rw [ha5Load, show rfPre.get .sp = sp0 - 8#32 from hspInc, hsp, hsp4, BitVec.add_zero]
      simp only [runBcLoopLeak, List.append_assoc, List.cons_append, List.nil_append]

/-- **Relocatable CT Correctness of `run_bc` (`runBc_spec`, all 7 multi-core ECDSA binaries):**
interprets ANY `BcOp` bytecode program terminated by `0xFFFF` over the 8-slot `Fe8` stack frame
`slots8At sp0`, matching `evalBcProgMod` mod `p256`, preserving `sp`/`ra`, with secret-independent
`CtProfile.bao1x` leakage. -/
theorem runBc_spec {img : ByteArray} {baseAddr mulPc addPc subPc sp0 bcPtr old0 old4 : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64} {ops : List BcOp} {S : Fin 8 → Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (hspAl : isAligned .W32 sp0 = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 + 0x1000#32 = bcPtr)
    (hmem : d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec old0).At (sp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ S' : Fin 8 → Fe8,
          (∀ i, (S' i).val % p256 = evalBcProgMod ops (fun j => (S j).val % p256) i) ∧
          (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 8#32)) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 (ops.length * 2))).At (sp0 - 4#32)) ⋆
            hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R)) ∧
        st.leak = tr ++
          [.fetch (baseAddr + BitVec.ofNat 32 runBcOff) 2,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 2)) 2,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 4)) 2,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 6)) 2, .store (sp0 - 8#32) .W32,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 8)) 2, .store (sp0 - 4#32) .W32,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 10)) 2] ++
          runBcLoopLeak oracle sp0 runBcOff bcPtr ops ++
          [.fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 76)) 2, .load (sp0 - 8#32) .W32,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 78)) 2,
           .fetch (baseAddr + BitVec.ofNat 32 (runBcOff + 80)) 2,
           .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt baseAddr runBcOff⟩, tr⟩ := by
  have hsz := hlay.hfit
  have halSp8 := isAligned32_sub_const hspAl 8 (by decide) (by decide)
  have halSp4 := isAligned32_sub_const hspAl 4 (by decide) (by decide)
  have hsp4 : (sp0 - 8#32) + 4#32 = sp0 - 4#32 := by
    apply BitVec.eq_of_toNat_eq
    have := sp0.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsp8 : (sp0 - 8#32) + 8#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    have := sp0.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  let ra0 := d.regs.get .ra
  have hra0 : d.regs.get .ra = ra0 := rfl
  rcases d with ⟨rf, dm, csrs⟩
  cases rf
  dsimp only [RegFile.get] at hsp ha0 hra0
  rw [hsp, hra0]
  refine reloc_aluBlock_step [(2, .LUI .a5 (.int64 1)), (2, .ADD .a0 .a0 .a5),
    (2, .ADDI .sp .sp (.int64 (-8)))] hal hfit hlay.hpro ?_
  dsimp only [evalAluOps, evalAluOp32, RegFile.get, RegFile.set, blockByteSize, aluBlockLeak]
  have h1000 : ((1 : Int64).toBitVec.setWidth 32) <<< 12 = 0x1000#32 := by decide
  have hm8 : sp0 + (-8 : Int64).toBitVec.setWidth 32 = sp0 - 8#32 := by
    apply BitVec.eq_of_toNat_eq
    have := sp0.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub,
      show ((-8 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 8 from rfl,
      show (8#32 : BitVec 32).toNat = 8 from rfl]
    omega
  rw [h1000, ha0, hm8, show runBcOff + (2 + (2 + (2 + 0))) = runBcOff + 6 by omega]
  refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .ra) (rs1 := .sp) (old := old0) hal hfit
    (by omega) hlay.hsw0 (by
        dsimp only [RegFile.get, RegFile.set]
        rw [BitVec.add_zero]
        ecancel)
    (by
        dsimp only [RegFile.get, RegFile.set]
        rw [BitVec.add_zero]
        exact halSp8)
    fun dm0 hdm0 => ?_
  rw [show runBcOff + 6 + 2 = runBcOff + 8 by omega]
  refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .a0) (rs1 := .sp) (old := old4) hal hfit
    (by omega) hlay.hsw4 (by
      dsimp only [RegFile.get, RegFile.set] at hdm0 ⊢
      rw [BitVec.add_zero] at hdm0
      rw [hsp4]
      ecancel)
    (by
        dsimp only [RegFile.get, RegFile.set]
        rw [hsp4]
        exact halSp4) fun dm1 hdm1 => ?_
  rw [show runBcOff + 8 + 2 = runBcOff + 10 by omega]
  refine reloc_aluBlock_step [(2, .ADDI .x0 .x0 (.int64 0))] hal hfit hlay.hnop ?_
  dsimp only [evalAluOps, evalAluOp32, blockByteSize, aluBlockLeak]
  rw [show runBcOff + 10 + (2 + 0) = runBcOff + 12 by omega]
  refine eventually_trans _ _ _ _ (runBc_loop_spec hal hfit hevOff hlay hmulTgt hsubTgt haddTgt
    hmulEv hsubEv haddEv oracle ops sp0 ra0 bcPtr S _ R _ hspAl hbcAl
    (by dsimp only [RegFile.get, RegFile.set])
    (by
        dsimp only [RegFile.get, RegFile.set] at hdm1
        rw [hsp4] at hdm1
        ecancel)) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ⟨S', hS', hdm2⟩, hlk2⟩
  dsimp only at hpc2 hsp2 hdm2 hlk2
  subst hpc2 hlk2
  have hdm2' : d2.dmem =⋆ Eq ((UInt32.ofBitVec ra0).At (sp0 - 8#32)) ⋆
      (slots8At sp0 S' ⋆
        Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 (ops.length * 2))).At (sp0 - 4#32)) ⋆
        hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R) := by
    have h1 : (slots8At sp0 S' ⋆
        (Eq ((UInt32.ofBitVec ra0).At (sp0 - 8#32)) ⋆
          (Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 (ops.length * 2))).At (sp0 - 4#32)) ⋆
            (hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R)))) d2.dmem := by
      simpa only [Std.ExtHashMap.sep_assoc] using hdm2
    rw [Std.ExtHashMap.sep_comm_l] at h1
    simpa only [Std.ExtHashMap.sep_assoc] using h1
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .ra) (rs1 := .sp) (v := ra0)
    (R := slots8At sp0 S' ⋆
      Eq ((UInt32.ofBitVec (bcPtr + BitVec.ofNat 32 (ops.length * 2))).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (ops.map BcOp.encode ++ [0xffff#16]) ⋆ R) hal hfit (by omega)
    hlay.hlwRa (by
        rw [hsp2, BitVec.add_zero]
        exact hdm2')
    (by
        rw [hsp2, BitVec.add_zero]
        exact halSp8) ?_
  rw [show runBcOff + 76 + 2 = runBcOff + 78 by omega]
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 8))] hal hfit hlay.haddSp ?_
  dsimp only [evalAluOps, evalAluOp32, blockByteSize, aluBlockLeak]
  rw [show runBcOff + 78 + (2 + 0) = runBcOff + 80 by omega]
  refine reloc_ret_step (off := runBcOff + 80) (sz := 2) hal hfit (by omega) hlay.hret ?_
  have hraF : ((d2.regs.set .ra ra0).set .sp ((d2.regs.set .ra ra0).get .sp +
      (8 : Int64).toBitVec.setWidth 32)).get .ra = ra0 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hspF : ((d2.regs.set .ra ra0).set .sp ((d2.regs.set .ra ra0).get .sp +
      (8 : Int64).toBitVec.setWidth 32)).get .sp = sp0 := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2,
      show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, hsp8]
  refine .done _ ⟨by rw [hraF], hspF, hraF, ⟨S', hS', hdm2⟩, ?_⟩
  rw [hraF, hsp2]
  dsimp only [RegFile.get]
  rw [hsp4, BitVec.add_zero]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    show runBcOff + 2 + 2 = runBcOff + 4 by omega]

end

local macro "runbc_layout " nm:ident img:ident off:num d1:term:max d2:term:max d3:term:max :
    command =>
  `(theorem $nm : RunBcLayout (bioImageBytes $img) $off $d1 $d2 $d3 :=
      runBcLayout_of_check (by decide) (by decide) (by decide) (by decide))

@[expose] public section

runbc_layout runBc_layout_4core_c0 p256_4core_c0 0x69c (-1304) (-1568) (-1648)
runbc_layout runBc_layout_4core_c1 p256_4core_c1 0x674 (-1264) (-1528) (-1608)
runbc_layout runBc_layout_4core_c2 p256_4core_c2 0x590 (-1036) (-1300) (-1380)
runbc_layout runBc_layout_4core_c3 p256_4core_c3 0x590 (-1036) (-1300) (-1380)
runbc_layout runBc_layout_3core_c0 p256_3core_c0 0x688 (-1304) (-1568) (-1628)
runbc_layout runBc_layout_3core_c1 p256_3core_c1 0x690 (-1312) (-1576) (-1636)
runbc_layout runBc_layout_3core_c2 p256_3core_c2 0x44c (-732) (-996) (-1056)

/-! ## 2. Certified `.rodata` XYZZ Bytecode Tables & `P256CurveMath` Equivalence -/

/-- Structurally recursive O(count) `.rodata` halfword extractor (avoids mapping unused words). -/
noncomputable def rodataChunksSliceHws : List (List (BitVec 32)) → Nat → Nat → List (BitVec 16)
  | [], _, _ => []
  | _, _, 0 => []
  | c :: rest, skip, n =>
    let hwLen := c.length * 2
    if skip < hwLen then
      let wSlice := (c.drop (skip / 2)).take ((n + 3) / 2)
      let hws := (wSlice.map word32ToHalfwords).flatten
      let taken := (hws.drop (skip % 2)).take n
      let rem := n - taken.length
      if rem = 0 then taken else taken ++ rodataChunksSliceHws rest 0 rem
    else
      rodataChunksSliceHws rest (skip - hwLen) n

/-- Chunk-aware O(chunks) `.rodata` halfword extractor for fast `by decide` certificates. -/
noncomputable def bioRodataSliceHws (img : BioCryptoImage) (byteOff count : Nat) :
    List (BitVec 16) :=
  rodataChunksSliceHws img.rodataChunks (byteOff / 2) count

/-- Exact 18-op `bc_dbl` program (38 B with `0xFFFF`, shared across all 7 multi-core ECDSA). -/
def bcDblProg : List BcOp :=
  [.add 4 1 1, .mul 5 4 4, .mul 4 4 5, .mul 1 4 1, .mul 3 4 3, .mul 6 0 5,
   .add 7 0 2, .sub 0 0 2, .mul 2 5 2, .add 4 0 0, .add 4 4 0, .mul 7 7 4,
   .mul 0 7 7, .sub 0 0 6, .sub 0 0 6, .sub 4 6 0, .mul 4 7 4, .sub 1 4 1]

/-- Exact 13-op `bc_mmadd` program (28 B with `0xFFFF`, shared across all 7 multi-core ECDSA). -/
def bcMmaddProg : List BcOp :=
  [.sub 6 4 0, .sub 7 5 1, .mul 2 6 6, .mul 3 6 2, .mul 6 0 2, .mul 0 7 7,
   .sub 0 0 3, .sub 0 0 6, .sub 0 0 6, .sub 4 6 0, .mul 4 7 4, .mul 6 1 3, .sub 1 4 6]

/-- Exact 12-op `bc_dbl_xzz` program (26 B with `0xFFFF`, `4core_c2` & `3core_c0`). -/
def bcDblXzzProg : List BcOp :=
  [.add 4 1 1, .mul 5 4 4, .mul 6 0 5, .sub 4 0 2, .add 1 0 2, .mul 4 4 1,
   .add 1 4 4, .add 4 4 1, .mul 0 4 4, .sub 0 0 6, .sub 0 0 6, .mul 1 5 2]

/-- Exact 21-op `bc_xyzz_add` program (44 B with `0xFFFF`, `4core_c0`, `4core_c2`, `3core_c0`). -/
def bcXyzzAddProg : List BcOp :=
  [.mul 0 0 6, .mul 4 4 2, .mul 1 1 7, .mul 5 5 3, .mul 2 2 6, .mul 3 3 7,
   .sub 4 4 0, .sub 5 5 1, .mul 6 4 4, .mul 7 4 6, .mul 2 2 6, .mul 3 3 7,
   .mul 6 0 6, .mul 0 5 5, .sub 0 0 7, .sub 0 0 6, .sub 0 0 6, .sub 4 6 0,
   .mul 4 5 4, .mul 1 1 7, .sub 1 4 1]

theorem bcDbl_rodata_all7 :
    (∀ img ∈ allP256MultiEcdsaImages,
      bioRodataSliceHws img 0 19 = bcDblProg.map BcOp.encode ++ [0xffff#16]) := by
  decide

theorem bcMmadd_rodata_all7 :
    (∀ img ∈ allP256MultiEcdsaImages,
      bioRodataSliceHws img 0x26 14 = bcMmaddProg.map BcOp.encode ++ [0xffff#16]) := by
  decide

end

local macro "bc_rodata_cert " nm:ident img:ident off:num cnt:num prog:ident : command =>
  `(theorem $nm : bioRodataSliceHws $img $off $cnt = ($prog).map BcOp.encode ++ [0xffff#16] := by
      decide)

@[expose] public section

bc_rodata_cert bcDblXzz_rodata_4core_c2 p256_4core_c2 0x4a 13 bcDblXzzProg
bc_rodata_cert bcDblXzz_rodata_3core_c0 p256_3core_c0 0x42 13 bcDblXzzProg
bc_rodata_cert bcXyzzAdd_rodata_4core_c0 p256_4core_c0 0x58 22 bcXyzzAddProg
bc_rodata_cert bcXyzzAdd_rodata_4core_c2 p256_4core_c2 0x64 22 bcXyzzAddProg
bc_rodata_cert bcXyzzAdd_rodata_3core_c0 p256_3core_c0 0x5c 22 bcXyzzAddProg

private theorem fpSub_fpSub_eq_fpSub_fpAdd (a b c : Nat) :
    fpSub (fpSub a b) c = fpSub a (fpAdd b c) := by
  unfold fpSub fpAdd
  have ha := Nat.mod_lt a p256_pos
  have hb := Nat.mod_lt b p256_pos
  have hc := Nat.mod_lt c p256_pos
  rw [Nat.mod_mod, Nat.mod_mod]
  have hMod : ∀ x y : Nat, x < 2 * p256 → y < p256 →
      (x % p256 + (p256 - y)) % p256 = (x + (p256 - y)) % p256 := by
    intro x y hx hy
    by_cases hxp : x < p256
    · rw [Nat.mod_eq_of_lt hxp]
    · have hsub : x % p256 = x - p256 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show x - p256 + (p256 - y) = x - y by omega,
        show x + (p256 - y) = (x - y) + p256 by omega, Nat.add_mod_right]
  rw [hMod _ _ (by omega) hc, Nat.add_mod b c p256]
  by_cases hlt : b % p256 + c % p256 < p256
  · rw [Nat.mod_eq_of_lt hlt,
      show a % p256 + (p256 - b % p256) + (p256 - c % p256) =
        (a % p256 + (p256 - (b % p256 + c % p256))) + p256 by omega, Nat.add_mod_right]
  · have hsub : (b % p256 + c % p256) % p256 = b % p256 + c % p256 - p256 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show a % p256 + (p256 - b % p256) + (p256 - c % p256) =
      a % p256 + (p256 - (b % p256 + c % p256 - p256)) by omega]

private theorem montMul_comm (a b : Nat) : montMul a b = montMul b a := by
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  rw [Nat.mul_comm a b]

private theorem montMul_fpAdd_right (a b c : Nat) :
    montMul a (fpAdd b c) = fpAdd (montMul a b) (montMul a c) := by
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul fpAdd
  rw [Nat.mul_mod (a * ((b + c) % p256)) p256RInv p256, Nat.mul_mod_mod a (b + c) p256,
    ← Nat.mul_mod (a * (b + c)) p256RInv p256, Nat.mul_add, Nat.add_mul, Nat.add_mod]

private theorem fpAdd_comm (a b : Nat) : fpAdd a b = fpAdd b a := by
  unfold fpAdd
  rw [Nat.add_comm]

private structure BcSlots8 where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat

private noncomputable def BcSlots8.get (v : BcSlots8) : Fin 8 → Nat
  | ⟨0, _⟩ => v.s0 | ⟨1, _⟩ => v.s1 | ⟨2, _⟩ => v.s2 | ⟨3, _⟩ => v.s3
  | ⟨4, _⟩ => v.s4 | ⟨5, _⟩ => v.s5 | ⟨6, _⟩ => v.s6 | ⟨7, _⟩ => v.s7

private noncomputable def BcSlots8.set (v : BcSlots8) (i : Fin 8) (x : Nat) : BcSlots8 :=
  match i with
  | ⟨0, _⟩ => { v with s0 := x } | ⟨1, _⟩ => { v with s1 := x }
  | ⟨2, _⟩ => { v with s2 := x } | ⟨3, _⟩ => { v with s3 := x }
  | ⟨4, _⟩ => { v with s4 := x } | ⟨5, _⟩ => { v with s5 := x }
  | ⟨6, _⟩ => { v with s6 := x } | ⟨7, _⟩ => { v with s7 := x }

private noncomputable def evalBcOpA (fMul fAdd fSub : Nat → Nat → Nat)
    (op : BcOp) (v : BcSlots8) : BcSlots8 :=
  match op with
  | .mul d a b => v.set d (fMul (v.get a) (v.get b))
  | .add d a b => v.set d (fAdd (v.get a) (v.get b))
  | .sub d a b => v.set d (fSub (v.get a) (v.get b))

private noncomputable def evalBcProgA (fMul fAdd fSub : Nat → Nat → Nat) :
    List BcOp → BcSlots8 → BcSlots8
  | [], v => v
  | op :: ops, v => evalBcProgA fMul fAdd fSub ops (evalBcOpA fMul fAdd fSub op v)

private theorem BcSlots8.get_set (v : BcSlots8) (d i : Fin 8) (x : Nat) :
    (v.set d x).get i = if i = d then x else v.get i := by
  rcases d with ⟨d, hd⟩
  rcases i with ⟨i, hi⟩
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem evalBcProgMod_eq_slots (ops : List BcOp) (v : BcSlots8) :
    evalBcProgMod ops v.get = (evalBcProgA montMul fpAdd fpSub ops v).get := by
  induction ops generalizing v with
  | nil => rfl
  | cons op rest ih =>
    have hstep : evalBcOpMod op v.get = (evalBcOpA montMul fpAdd fpSub op v).get := by
      funext i
      cases op <;> simp [evalBcOpMod, evalBcOpA, BcSlots8.get_set]
    simp only [evalBcProgMod, evalBcProgA, hstep, ih]

private theorem fn_eq_bcSlots8_get (S : Fin 8 → Nat) :
    S = (BcSlots8.mk (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7)).get := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem evalBcProgA_bcDbl (fMul fAdd fSub : Nat → Nat → Nat)
    (x0 y0 zz0 zzz0 s4 s5 s6 s7 : Nat) :
    let u := fAdd y0 y0
    let v := fMul u u
    let w := fMul u v
    let wy := fMul w y0
    let zzz3 := fMul w zzz0
    let sp := fMul x0 v
    let xpz := fAdd x0 zz0
    let xmz := fSub x0 zz0
    let zz3 := fMul v zz0
    let m := fMul xpz (fAdd (fAdd xmz xmz) xmz)
    let x3 := fSub (fSub (fMul m m) sp) sp
    let msmx := fMul m (fSub sp x3)
    let y3 := fSub msmx wy
    evalBcProgA fMul fAdd fSub bcDblProg ⟨x0, y0, zz0, zzz0, s4, s5, s6, s7⟩ =
      ⟨x3, y3, zz3, zzz3, msmx, v, sp, m⟩ := rfl

private theorem evalBcProgA_bcMmadd (fMul fAdd fSub : Nat → Nat → Nat)
    (x1 y1 s2 s3 x2 y2 s6 s7 : Nat) :
    let p := fSub x2 x1
    let r := fSub y2 y1
    let pp := fMul p p
    let ppp := fMul p pp
    let q := fMul x1 pp
    let x3 := fSub (fSub (fSub (fMul r r) ppp) q) q
    let rq := fMul r (fSub q x3)
    let y1p := fMul y1 ppp
    let y3 := fSub rq y1p
    evalBcProgA fMul fAdd fSub bcMmaddProg ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩ =
      ⟨x3, y3, pp, ppp, rq, y2, y1p, r⟩ := rfl

private theorem evalBcProgA_bcDblXzz (fMul fAdd fSub : Nat → Nat → Nat)
    (x0 y0 zz0 s3 s4 s5 s6 s7 : Nat) :
    let u := fAdd y0 y0
    let v := fMul u u
    let sp := fMul x0 v
    let t := fMul (fSub x0 zz0) (fAdd x0 zz0)
    let m := fAdd t (fAdd t t)
    let x3 := fSub (fSub (fMul m m) sp) sp
    let zz3 := fMul v zz0
    evalBcProgA fMul fAdd fSub bcDblXzzProg ⟨x0, y0, zz0, s3, s4, s5, s6, s7⟩ =
      ⟨x3, zz3, zz0, s3, m, v, sp, s7⟩ := rfl

private theorem evalBcProgA_bcXyzzAdd (fMul fAdd fSub : Nat → Nat → Nat)
    (x1 y1 zz1 zzz1 x2 y2 zz2 zzz2 : Nat) :
    let u1 := fMul x1 zz2
    let u2 := fMul x2 zz1
    let s1 := fMul y1 zzz2
    let s2 := fMul y2 zzz1
    let zz12 := fMul zz1 zz2
    let zzz12 := fMul zzz1 zzz2
    let p := fSub u2 u1
    let r := fSub s2 s1
    let pp := fMul p p
    let ppp := fMul p pp
    let zz3 := fMul zz12 pp
    let zzz3 := fMul zzz12 ppp
    let q := fMul u1 pp
    let x3 := fSub (fSub (fSub (fMul r r) ppp) q) q
    let rq := fMul r (fSub q x3)
    let y3 := fSub rq (fMul s1 ppp)
    evalBcProgA fMul fAdd fSub bcXyzzAddProg ⟨x1, y1, zz1, zzz1, x2, y2, zz2, zzz2⟩ =
      ⟨x3, y3, zz3, zzz3, rq, r, q, ppp⟩ := rfl

private theorem evalBcProgA_bcDbl_alg (fMul fAdd fSub : Nat → Nat → Nat)
    (hMulAdd : ∀ a b c, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c))
    (hSubSub : ∀ a b c, fSub (fSub a b) c = fSub a (fAdd b c))
    (x0 y0 zz0 zzz0 s4 s5 s6 s7 : Nat) :
    let vOut := evalBcProgA fMul fAdd fSub bcDblProg ⟨x0, y0, zz0, zzz0, s4, s5, s6, s7⟩
    let u := fAdd y0 y0
    let v := fMul u u
    let w := fMul u v
    let zz3 := fMul v zz0
    let zzz3 := fMul w zzz0
    let s := fMul x0 v
    let m1 := fMul (fAdd x0 zz0) (fSub x0 zz0)
    let m := fAdd (fAdd m1 m1) m1
    let x3 := fSub (fMul m m) (fAdd s s)
    let y3 := fSub (fMul m (fSub s x3)) (fMul w y0)
    vOut.get 0 = x3 ∧ vOut.get 1 = y3 ∧ vOut.get 2 = zz3 ∧ vOut.get 3 = zzz3 := by
  dsimp only
  rw [evalBcProgA_bcDbl]
  have hm : fMul (fAdd x0 zz0) (fAdd (fAdd (fSub x0 zz0) (fSub x0 zz0)) (fSub x0 zz0)) =
      fAdd (fAdd (fMul (fAdd x0 zz0) (fSub x0 zz0)) (fMul (fAdd x0 zz0) (fSub x0 zz0)))
        (fMul (fAdd x0 zz0) (fSub x0 zz0)) := by
    rw [hMulAdd, hMulAdd]
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp only [BcSlots8.get]
    rw [hm, hSubSub]
  · dsimp only [BcSlots8.get]
    rw [hm, hSubSub]

private theorem evalBcProgA_bcMmadd_alg (fMul fAdd fSub : Nat → Nat → Nat)
    (hSubSub : ∀ a b c, fSub (fSub a b) c = fSub a (fAdd b c))
    (x1 y1 s2 s3 x2 y2 s6 s7 : Nat) :
    let vOut := evalBcProgA fMul fAdd fSub bcMmaddProg ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩
    let h := fSub x2 x1
    let r := fSub y2 y1
    let hh := fMul h h
    let hhh := fMul h hh
    let q := fMul x1 hh
    let x3 := fSub (fSub (fMul r r) hhh) (fAdd q q)
    let y3 := fSub (fMul r (fSub q x3)) (fMul y1 hhh)
    vOut.get 0 = x3 ∧ vOut.get 1 = y3 ∧ vOut.get 2 = hh ∧ vOut.get 3 = hhh := by
  dsimp only
  rw [evalBcProgA_bcMmadd]
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp only [BcSlots8.get]
    rw [hSubSub]
  · dsimp only [BcSlots8.get]
    rw [hSubSub]

private theorem evalBcProgA_bcDblXzz_alg (fMul fAdd fSub : Nat → Nat → Nat)
    (hMulComm : ∀ a b, fMul a b = fMul b a)
    (hAddComm : ∀ a b, fAdd a b = fAdd b a)
    (hSubSub : ∀ a b c, fSub (fSub a b) c = fSub a (fAdd b c))
    (x0 y0 zz0 s3 s4 s5 s6 s7 : Nat) :
    let vOut := evalBcProgA fMul fAdd fSub bcDblXzzProg ⟨x0, y0, zz0, s3, s4, s5, s6, s7⟩
    let u := fAdd y0 y0
    let v := fMul u u
    let zz3 := fMul v zz0
    let s := fMul x0 v
    let m1 := fMul (fAdd x0 zz0) (fSub x0 zz0)
    let m := fAdd (fAdd m1 m1) m1
    let x3 := fSub (fMul m m) (fAdd s s)
    vOut.get 0 = x3 ∧ vOut.get 1 = zz3 ∧ vOut.get 3 = s3 ∧ vOut.get 7 = s7 := by
  dsimp only
  rw [evalBcProgA_bcDblXzz]
  have hmc : fMul (fSub x0 zz0) (fAdd x0 zz0) = fMul (fAdd x0 zz0) (fSub x0 zz0) := hMulComm ..
  refine ⟨?_, rfl, rfl, rfl⟩
  dsimp only [BcSlots8.get]
  rw [hmc, hAddComm (fMul (fAdd x0 zz0) (fSub x0 zz0)), hSubSub]

private theorem evalBcProgA_bcXyzzAdd_alg (fMul fAdd fSub : Nat → Nat → Nat)
    (hSubSub : ∀ a b c, fSub (fSub a b) c = fSub a (fAdd b c))
    (x1 y1 zz1 zzz1 x2 y2 zz2 zzz2 : Nat) :
    let vOut := evalBcProgA fMul fAdd fSub bcXyzzAddProg ⟨x1, y1, zz1, zzz1, x2, y2, zz2, zzz2⟩
    let u1 := fMul x1 zz2
    let u2 := fMul x2 zz1
    let s1 := fMul y1 zzz2
    let s2 := fMul y2 zzz1
    let h := fSub u2 u1
    let r := fSub s2 s1
    let hh := fMul h h
    let hhh := fMul h hh
    let q := fMul u1 hh
    let zz3 := fMul (fMul zz1 zz2) hh
    let zzz3 := fMul (fMul zzz1 zzz2) hhh
    let x3 := fSub (fSub (fMul r r) hhh) (fAdd q q)
    let y3 := fSub (fMul r (fSub q x3)) (fMul s1 hhh)
    vOut.get 0 = x3 ∧ vOut.get 1 = y3 ∧ vOut.get 2 = zz3 ∧ vOut.get 3 = zzz3 := by
  dsimp only
  rw [evalBcProgA_bcXyzzAdd]
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp only [BcSlots8.get]
    rw [hSubSub]
  · dsimp only [BcSlots8.get]
    rw [hSubSub]

private theorem mont_fpAdd_eq (a b : Nat) : fpAdd (toMont a) (toMont b) = toMont (fpAdd a b) := by
  have h1 := toMont_fromMont (fpAdd (toMont a) (toMont b))
  have hlt : fpAdd (toMont a) (toMont b) < p256 := Nat.mod_lt _ p256_pos
  rw [Nat.mod_eq_of_lt hlt, fromMont_fpAdd, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpAdd (a % p256) (b % p256) = fpAdd a b := by simp [fpAdd]
  rw [h2] at h1
  exact h1.symm

private theorem mont_fpSub_eq (a b : Nat) : fpSub (toMont a) (toMont b) = toMont (fpSub a b) := by
  have h1 := toMont_fromMont (fpSub (toMont a) (toMont b))
  have hlt : fpSub (toMont a) (toMont b) < p256 := Nat.mod_lt _ p256_pos
  rw [Nat.mod_eq_of_lt hlt, fromMont_fpSub, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpSub (a % p256) (b % p256) = fpSub a b := by simp [fpSub]
  rw [h2] at h1
  exact h1.symm

private theorem mont_fpMul_eq (a b : Nat) : montMul (toMont a) (toMont b) = toMont (fpMul a b) := by
  have h1 := toMont_fromMont (montMul (toMont a) (toMont b))
  have hlt : montMul (toMont a) (toMont b) < p256 := Nat.mod_lt _ p256_pos
  rw [Nat.mod_eq_of_lt hlt, fromMont_montMul, fromMont_toMont, fromMont_toMont] at h1
  have h2 : fpMul (a % p256) (b % p256) = fpMul a b := by simp [fpMul]
  rw [h2] at h1
  exact h1.symm

private theorem evalBcProgA_bcMmadd_toMont (x1 y1 s2 s3 x2 y2 s6 s7 : Nat) :
    let vOut := evalBcProgA montMul fpAdd fpSub bcMmaddProg
      ⟨toMont x1, toMont y1, s2, s3, toMont x2, toMont y2, s6, s7⟩
    let R := xyzzToMont (xyzzMmadd x1 y1 x2 y2)
    vOut.get 0 = R.X ∧ vOut.get 1 = R.Y ∧ vOut.get 2 = R.ZZ ∧ vOut.get 3 = R.ZZZ := by
  have h := evalBcProgA_bcMmadd_alg montMul fpAdd fpSub fpSub_fpSub_eq_fpSub_fpAdd
    (toMont x1) (toMont y1) s2 s3 (toMont x2) (toMont y2) s6 s7
  dsimp only [xyzzToMont, xyzzMmadd, fpSqr] at h ⊢
  simp only [mont_fpMul_eq, mont_fpAdd_eq, mont_fpSub_eq] at h
  exact h

private theorem evalBcProgA_bcDblXzz_toMont (P : XyzzPt) (s3 s4 s5 s6 s7 : Nat) :
    let vOut := evalBcProgA montMul fpAdd fpSub bcDblXzzProg
      ⟨toMont P.X, toMont P.Y, toMont P.ZZ, s3, s4, s5, s6, s7⟩
    let R := xyzzDblXzz P
    vOut.get 0 = toMont R.1 ∧ vOut.get 1 = toMont R.2 ∧ vOut.get 3 = s3 ∧ vOut.get 7 = s7 := by
  have h := evalBcProgA_bcDblXzz_alg montMul fpAdd fpSub montMul_comm fpAdd_comm
    fpSub_fpSub_eq_fpSub_fpAdd (toMont P.X) (toMont P.Y) (toMont P.ZZ) s3 s4 s5 s6 s7
  dsimp only [xyzzDblXzz, fpSqr] at h ⊢
  simp only [mont_fpMul_eq, mont_fpAdd_eq, mont_fpSub_eq] at h
  exact h

/-- **Algebraic Correctness of `bc_dbl` (`evalBcProgMod_bcDbl`, 7/7 binaries):**
computes exact `P256CurveMath.xyzzDblMont` on slots `0..3`. -/
theorem evalBcProgMod_bcDbl (S : Fin 8 → Nat) :
    let S' := evalBcProgMod bcDblProg S
    let R := xyzzDblMont ⟨S 0, S 1, S 2, S 3⟩
    S' 0 = R.X ∧ S' 1 = R.Y ∧ S' 2 = R.ZZ ∧ S' 3 = R.ZZZ := by
  dsimp only
  rw [fn_eq_bcSlots8_get S, evalBcProgMod_eq_slots]
  exact evalBcProgA_bcDbl_alg montMul fpAdd fpSub montMul_fpAdd_right fpSub_fpSub_eq_fpSub_fpAdd
    (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7)

/-- **Algebraic Correctness of `bc_mmadd` (`evalBcProgMod_bcMmadd`, 7/7 binaries):**
computes exact Montgomery-domain `P256CurveMath.xyzzMmadd` on `(S 0, S 1) + (S 4, S 5)`. -/
theorem evalBcProgMod_bcMmadd (x1 y1 x2 y2 : Nat) (S : Fin 8 → Nat)
    (h0 : S 0 = toMont x1) (h1 : S 1 = toMont y1)
    (h4 : S 4 = toMont x2) (h5 : S 5 = toMont y2) :
    let S' := evalBcProgMod bcMmaddProg S
    let R := xyzzToMont (xyzzMmadd x1 y1 x2 y2)
    S' 0 = R.X ∧ S' 1 = R.Y ∧ S' 2 = R.ZZ ∧ S' 3 = R.ZZZ := by
  dsimp only
  rw [fn_eq_bcSlots8_get S, evalBcProgMod_eq_slots, h0, h1, h4, h5]
  exact evalBcProgA_bcMmadd_toMont x1 y1 (S 2) (S 3) x2 y2 (S 6) (S 7)

/-- **Algebraic Correctness of `bc_dbl_xzz` (`evalBcProgMod_bcDblXzz`, 2 binaries):**
computes exact Montgomery-domain `P256CurveMath.xyzzDblXzz` in `(S' 0, S' 1)` while preserving
`S 3` & `S 7`. -/
theorem evalBcProgMod_bcDblXzz (P : XyzzPt) (S : Fin 8 → Nat)
    (h0 : S 0 = toMont P.X) (h1 : S 1 = toMont P.Y) (h2 : S 2 = toMont P.ZZ) :
    let S' := evalBcProgMod bcDblXzzProg S
    let R := xyzzDblXzz P
    S' 0 = toMont R.1 ∧ S' 1 = toMont R.2 ∧ S' 3 = S 3 ∧ S' 7 = S 7 := by
  dsimp only
  rw [fn_eq_bcSlots8_get S, evalBcProgMod_eq_slots, h0, h1, h2]
  exact evalBcProgA_bcDblXzz_toMont P (S 3) (S 4) (S 5) (S 6) (S 7)

/-- **Algebraic Correctness of `bc_xyzz_add` (`evalBcProgMod_bcXyzzAdd`, 3 binaries):**
computes exact `P256CurveMath.xyzzAddMont` on slots `0..3` + `4..7`. -/
theorem evalBcProgMod_bcXyzzAdd (S : Fin 8 → Nat) :
    let S' := evalBcProgMod bcXyzzAddProg S
    let R := xyzzAddMont ⟨S 0, S 1, S 2, S 3⟩ ⟨S 4, S 5, S 6, S 7⟩
    S' 0 = R.X ∧ S' 1 = R.Y ∧ S' 2 = R.ZZ ∧ S' 3 = R.ZZZ := by
  dsimp only
  rw [fn_eq_bcSlots8_get S, evalBcProgMod_eq_slots]
  exact evalBcProgA_bcXyzzAdd_alg montMul fpAdd fpSub fpSub_fpSub_eq_fpSub_fpAdd
    (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7)

/-! ## 3. End-to-End Relocatable Machine-Code XYZZ Curve Theorems -/

/-- **End-to-End Machine-Code Correctness of XYZZ Doubling (`run_bc` on `bc_dbl`):**
executes `run_bc` over `byteStepCT` (`CtProfile.bao1x`) on `bc_dbl` and yields slots `0..3`
matching `P256CurveMath.xyzzDblMont` modulo `p256`. -/
theorem xyzzDblBc_spec {img : ByteArray}
    {baseAddr mulPc addPc subPc sp0 bcPtr old0 old4 : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64} {S : Fin 8 → Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (hspAl : isAligned .W32 sp0 = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 + 0x1000#32 = bcPtr)
    (hmem : d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec old0).At (sp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (bcDblProg.map BcOp.encode ++ [0xffff#16]) ⋆ R) :
    let outPt := xyzzDblMont ⟨(S 0).val % p256, (S 1).val % p256, (S 2).val % p256,
      (S 3).val % p256⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ S' : Fin 8 → Fe8,
          (S' 0).val % p256 = outPt.X ∧ (S' 1).val % p256 = outPt.Y ∧
          (S' 2).val % p256 = outPt.ZZ ∧ (S' 3).val % p256 = outPt.ZZZ ∧
          (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 8#32)) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 36#32)).At (sp0 - 4#32)) ⋆
            hwsAt bcPtr (bcDblProg.map BcOp.encode ++ [0xffff#16]) ⋆ R)))
      ⟨⟨d, pcAt baseAddr runBcOff⟩, tr⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (runBc_spec hal hfit hevOff hlay hmulTgt hsubTgt haddTgt
    hmulEv hsubEv haddEv oracle hspAl hbcAl hsp ha0 hmem)
  rintro st ⟨hpc, hsp', hra', ⟨S', hS', hdm'⟩, _⟩
  have hAlg := evalBcProgMod_bcDbl (fun j => (S j).val % p256)
  dsimp only at hAlg
  exact ⟨hpc, hsp', hra', ⟨S', (hS' 0).trans hAlg.1, (hS' 1).trans hAlg.2.1,
    (hS' 2).trans hAlg.2.2.1, (hS' 3).trans hAlg.2.2.2, hdm'⟩⟩

/-- **End-to-End Machine-Code Correctness of Affine+Affine XYZZ Addition (`run_bc` on
`bc_mmadd`):** yields slots `0..3` matching `xyzzToMont (xyzzMmadd x1 y1 x2 y2)`. -/
theorem xyzzMmaddBc_spec {img : ByteArray}
    {baseAddr mulPc addPc subPc sp0 bcPtr old0 old4 : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64} {S : Fin 8 → Fe8}
    {x1 y1 x2 y2 : Nat} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (hspAl : isAligned .W32 sp0 = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 + 0x1000#32 = bcPtr)
    (h0 : (S 0).val % p256 = toMont x1) (h1 : (S 1).val % p256 = toMont y1)
    (h4 : (S 4).val % p256 = toMont x2) (h5 : (S 5).val % p256 = toMont y2)
    (hmem : d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec old0).At (sp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (bcMmaddProg.map BcOp.encode ++ [0xffff#16]) ⋆ R) :
    let outPt := xyzzToMont (xyzzMmadd x1 y1 x2 y2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ S' : Fin 8 → Fe8,
          (S' 0).val % p256 = outPt.X ∧ (S' 1).val % p256 = outPt.Y ∧
          (S' 2).val % p256 = outPt.ZZ ∧ (S' 3).val % p256 = outPt.ZZZ ∧
          (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 8#32)) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 26#32)).At (sp0 - 4#32)) ⋆
            hwsAt bcPtr (bcMmaddProg.map BcOp.encode ++ [0xffff#16]) ⋆ R)))
      ⟨⟨d, pcAt baseAddr runBcOff⟩, tr⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (runBc_spec hal hfit hevOff hlay hmulTgt hsubTgt haddTgt
    hmulEv hsubEv haddEv oracle hspAl hbcAl hsp ha0 hmem)
  rintro st ⟨hpc, hsp', hra', ⟨S', hS', hdm'⟩, _⟩
  have hAlg := evalBcProgMod_bcMmadd x1 y1 x2 y2 (fun j => (S j).val % p256) h0 h1 h4 h5
  dsimp only at hAlg
  exact ⟨hpc, hsp', hra', ⟨S', (hS' 0).trans hAlg.1, (hS' 1).trans hAlg.2.1,
    (hS' 2).trans hAlg.2.2.1, (hS' 3).trans hAlg.2.2.2, hdm'⟩⟩

/-- **End-to-End Machine-Code Correctness of `(X, ZZ)`-only Doubling (`run_bc` on
`bc_dbl_xzz`):** yields `(S' 0, S' 1)` matching `xyzzDblXzz P` in Montgomery form while preserving
slots `3` & `7`. -/
theorem xyzzDblXzzBc_spec {img : ByteArray}
    {baseAddr mulPc addPc subPc sp0 bcPtr old0 old4 : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64} {S : Fin 8 → Fe8}
    {P : XyzzPt} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (hspAl : isAligned .W32 sp0 = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 + 0x1000#32 = bcPtr)
    (h0 : (S 0).val % p256 = toMont P.X) (h1 : (S 1).val % p256 = toMont P.Y)
    (h2 : (S 2).val % p256 = toMont P.ZZ)
    (hmem : d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec old0).At (sp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (bcDblXzzProg.map BcOp.encode ++ [0xffff#16]) ⋆ R) :
    let outXzz := xyzzDblXzz P
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ S' : Fin 8 → Fe8,
          (S' 0).val % p256 = toMont outXzz.1 ∧ (S' 1).val % p256 = toMont outXzz.2 ∧
          (S' 3).val % p256 = (S 3).val % p256 ∧ (S' 7).val % p256 = (S 7).val % p256 ∧
          (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 8#32)) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 24#32)).At (sp0 - 4#32)) ⋆
            hwsAt bcPtr (bcDblXzzProg.map BcOp.encode ++ [0xffff#16]) ⋆ R)))
      ⟨⟨d, pcAt baseAddr runBcOff⟩, tr⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (runBc_spec hal hfit hevOff hlay hmulTgt hsubTgt haddTgt
    hmulEv hsubEv haddEv oracle hspAl hbcAl hsp ha0 hmem)
  rintro st ⟨hpc, hsp', hra', ⟨S', hS', hdm'⟩, _⟩
  have hAlg := evalBcProgMod_bcDblXzz P (fun j => (S j).val % p256) h0 h1 h2
  dsimp only at hAlg
  exact ⟨hpc, hsp', hra', ⟨S', (hS' 0).trans hAlg.1, (hS' 1).trans hAlg.2.1,
    (hS' 3).trans hAlg.2.2.1, (hS' 7).trans hAlg.2.2.2, hdm'⟩⟩

/-- **End-to-End Machine-Code Correctness of Full XYZZ Addition (`run_bc` on `bc_xyzz_add`):**
executes `run_bc` over `byteStepCT` (`CtProfile.bao1x`) on `bc_xyzz_add` and yields slots `0..3`
matching `P256CurveMath.xyzzAddMont` modulo `p256`. -/
theorem xyzzAddBc_spec {img : ByteArray}
    {baseAddr mulPc addPc subPc sp0 bcPtr old0 old4 : BitVec 32}
    {runBcOff : Nat} {mulDelta subDelta addDelta : Int64} {S : Fin 8 → Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hevOff : runBcOff % 2 = 0)
    (hlay : RunBcLayout img runBcOff mulDelta subDelta addDelta)
    (hmulTgt : pcAt baseAddr (runBcOff + 60) + mulDelta = Int64.ofBitVec (mulPc.zeroExtend 64))
    (hsubTgt : pcAt baseAddr (runBcOff + 68) + subDelta = Int64.ofBitVec (subPc.zeroExtend 64))
    (haddTgt : pcAt baseAddr (runBcOff + 72) + addDelta = Int64.ofBitVec (addPc.zeroExtend 64))
    (hmulEv : mulPc.toNat % 2 = 0) (hsubEv : subPc.toNat % 2 = 0) (haddEv : addPc.toNat % 2 = 0)
    (oracle : FieldOpsOracle img baseAddr mulPc addPc subPc)
    (hspAl : isAligned .W32 sp0 = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 + 0x1000#32 = bcPtr)
    (hmem : d.dmem =⋆ slots8At sp0 S ⋆ Eq ((UInt32.ofBitVec old0).At (sp0 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec old4).At (sp0 - 4#32)) ⋆
      hwsAt bcPtr (bcXyzzAddProg.map BcOp.encode ++ [0xffff#16]) ⋆ R) :
    let outPt := xyzzAddMont
      ⟨(S 0).val % p256, (S 1).val % p256, (S 2).val % p256, (S 3).val % p256⟩
      ⟨(S 4).val % p256, (S 5).val % p256, (S 6).val % p256, (S 7).val % p256⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ S' : Fin 8 → Fe8,
          (S' 0).val % p256 = outPt.X ∧ (S' 1).val % p256 = outPt.Y ∧
          (S' 2).val % p256 = outPt.ZZ ∧ (S' 3).val % p256 = outPt.ZZZ ∧
          (st.ms.data.dmem =⋆ slots8At sp0 S' ⋆
            Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 8#32)) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 42#32)).At (sp0 - 4#32)) ⋆
            hwsAt bcPtr (bcXyzzAddProg.map BcOp.encode ++ [0xffff#16]) ⋆ R)))
      ⟨⟨d, pcAt baseAddr runBcOff⟩, tr⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (runBc_spec hal hfit hevOff hlay hmulTgt hsubTgt haddTgt
    hmulEv hsubEv haddEv oracle hspAl hbcAl hsp ha0 hmem)
  rintro st ⟨hpc, hsp', hra', ⟨S', hS', hdm'⟩, _⟩
  have hAlg := evalBcProgMod_bcXyzzAdd (fun j => (S j).val % p256)
  dsimp only at hAlg
  exact ⟨hpc, hsp', hra', ⟨S', (hS' 0).trans hAlg.1, (hS' 1).trans hAlg.2.1,
    (hS' 2).trans hAlg.2.2.1, (hS' 3).trans hAlg.2.2.2, hdm'⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
