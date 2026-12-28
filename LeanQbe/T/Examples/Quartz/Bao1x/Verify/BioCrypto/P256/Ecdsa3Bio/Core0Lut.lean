/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Utils
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0SafeGcdStep
import Kraken.RISCV.Regs

/-!
# Core 0 `lut8_cneg` Machine-Code Proof (`P256.Ecdsa3Bio.Core0Lut`)

Machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`) proof for `p256_3core_c0`'s
`lut8_cneg` (`0x664..0x688` → `fe_cneg_p`):
- Copies 8-word affine `X` from `tbl + 64 * idx` into `dst` (2 × 4-word unrolled loop).
- Tail-calls `fe_cneg_p` (`Core0Utils.feCnegP_reach`) to write `neg ? (p256 - Y) : Y` into
  `dst + 32`.
- Constant step count & PC trace 100% independent of `idx` and `negMask` (zero secret branches).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-- Exact `CtProfile.bao1x` leakage of one 4-word copy iteration in `lut8_cneg` (`0x66a..0x682`). -/
noncomputable def c0Lut8CopyLeak (dst src : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [ .fetch 0x66a#32 2, .load src .W32, .fetch 0x66c#32 2, .store dst .W32
  , .fetch 0x66e#32 2, .load (src + 4#32) .W32, .fetch 0x670#32 2, .store (dst + 4#32) .W32
  , .fetch 0x672#32 2, .load (src + 8#32) .W32, .fetch 0x674#32 2, .store (dst + 8#32) .W32
  , .fetch 0x676#32 2, .load (src + 12#32) .W32, .fetch 0x678#32 2, .store (dst + 12#32) .W32
  , .fetch 0x67a#32 2, .fetch 0x67c#32 2, .fetch 0x67e#32 2
  , .fetch 0x680#32 2, .branch taken ]

/-- Exact `CtProfile.bao1x` leakage trace of `lut8_cneg` (`0x664..0x688` → `fe_cneg_p`).
Constant step count & PC trace 100% independent of `idx` and `negMask`. -/
noncomputable def c0Lut8CnegLeak (dst tbl : BitVec 32) (idx : Nat) (retPc : BitVec 32) :
    LeakTrace 32 :=
  let src := tbl + BitVec.ofNat 32 (64 * idx)
  [ .fetch 0x664#32 2, .fetch 0x666#32 2, .fetch 0x668#32 2 ] ++
  c0Lut8CopyLeak dst src true ++
  c0Lut8CopyLeak (dst + 16#32) (src + 16#32) false ++
  [ .fetch 0x682#32 4, .fetch 0x686#32 2, .jump ] ++
  feCnegPLeak (dst + 32#32) (src + 32#32) retPc

private noncomputable def c0Lut8CnegBlock : List (Nat × Instr) :=
  [ (2, ⟨.SLLI .x12 .x12 6⟩), (2, ⟨.ADD .x11 .x11 .x12⟩), (2, ⟨.ADDI .x14 .x0 (.int64 2)⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 4 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 4 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 8 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 8 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 12 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 16)⟩), (2, ⟨.ADDI .x11 .x11 (.int64 16)⟩)
  , (2, ⟨.ADDI .x14 .x14 (.int64 (-1))⟩), (2, ⟨.BNE .x14 .x0 (.int64 (-22))⟩)
  , (4, ⟨.ANDI .x12 .x7 (.int64 1)⟩), (2, ⟨.JAL .x0 (.int64 (-118))⟩) ]

private noncomputable def c0Lut8ProOps : List (Nat × Operation) :=
  [(2, .SLLI .x12 .x12 6), (2, .ADD .x11 .x11 .x12), (2, .ADDI .x14 .x0 (.int64 2))]

private noncomputable def c0Lut8TailOps : List (Nat × Operation) :=
  [ (2, .ADDI .x10 .x10 (.int64 16)), (2, .ADDI .x11 .x11 (.int64 16))
  , (2, .ADDI .x14 .x14 (.int64 (-1))) ]

private theorem c0Lut8CnegBlock_ok :
    checkPureBlockHws (c0TextHws.drop (0x664 / 2)) c0Lut8CnegBlock = true := by
  decide +kernel

private theorem c0Lut8ProOps_ok :
    checkPureBlockHws (c0TextHws.drop (0x664 / 2))
      (c0Lut8ProOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0Lut8CnegBlock_ok 0 3 (0x664 / 2) rfl rfl

private theorem c0Lut8TailOps_ok :
    checkPureBlockHws (c0TextHws.drop (0x67a / 2))
      (c0Lut8TailOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0Lut8CnegBlock_ok 11 3 (0x67a / 2) rfl rfl

private theorem c0LutEvalAluList_cons {sz : Nat} {op : Operation} {rest : List (Nat × Operation)}
    {r r1 r2 : RegFile 32} (h1 : c0EvalAluOp op r = some r1)
    (h2 : c0EvalAluList rest r1 = some r2) :
    c0EvalAluList ((sz, op) :: rest) r = some r2 := by
  simp only [c0EvalAluList, h1, h2]

private theorem c0Lut8Copy4_step {d : MachineData 32} {dst src : BitVec 32}
    {w0 w1 w2 w3 o0 o1 o2 o3 : BitVec 32} {k : Nat} {R : Mem 32 → Prop}
    (halD : dst.toNat % 4 = 0) (halS : src.toNat % 4 = 0)
    (hdisj : dst.toNat + 16 ≤ src.toNat ∨ src.toNat + 16 ≤ dst.toNat)
    (hdFit : dst.toNat + 16 ≤ 2 ^ 32) (hsFit : src.toNat + 16 ≤ 2 ^ 32)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (ha4 : d.regs.get .x14 = BitVec.ofNat 32 (k + 1)) (hk : k < 2)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes [o0, o1, o2, o3]).At dst) ⋆ R)
    (hS0 : HasWord32 d.dmem src w0) (hS1 : HasWord32 d.dmem (src + 4#32) w1)
    (hS2 : HasWord32 d.dmem (src + 8#32) w2) (hS3 : HasWord32 d.dmem (src + 12#32) w3) :
    let nextPc := if k = 0 then 0x682 else 0x66a
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes [w0, w1, w2, w3]).At dst) ⋆ R) ∧
      (∀ (a w : BitVec 32), a.toNat % 4 = 0 →
        (dst.toNat + 16 ≤ a.toNat ∨ a.toNat + 4 ≤ dst.toNat) →
        HasWord32 d.dmem a w → HasWord32 dm' a w) ∧
      r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧
      r'.get .x7 = d.regs.get .x7 ∧
      r'.get .x10 = dst + 16#32 ∧ r'.get .x11 = src + 16#32 ∧
      r'.get .x14 = BitVec.ofNat 32 k ∧
      C0Reach ⟨d, Int64.ofNat 0x66a⟩ ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat nextPc⟩
        (c0Lut8CopyLeak dst src (decide (k ≠ 0))) := by
  have halK : ∀ (a : BitVec 32) (n : Nat), a.toNat % 4 = 0 → n % 4 = 0 →
      (a + BitVec.ofNat 32 n).toNat % 4 = 0 := fun a n ha hn => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hneDS : ∀ (i j : Nat), i < 4 → j < 4 →
      dst + BitVec.ofNat 32 (4 * i) ≠ src + BitVec.ofNat 32 (4 * j) := fun i j hi hj h => by
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    omega
  have hpres : ∀ (dm : Mem 32) (i : Nat) (v a w : BitVec 32), i < 4 → a.toNat % 4 = 0 →
      (dst.toNat + 16 ≤ a.toNat ∨ a.toNat + 4 ≤ dst.toNat) →
      HasWord32 dm a w →
      HasWord32 (Mem.storeInt dm (dst + BitVec.ofNat 32 (4 * i)) 4 v.toInt) a w :=
    fun dm i v a w hi ha hsep hw =>
      hasWord32_storeInt_of_ne_aligned hw ha (halK dst (4 * i) halD (by omega)) (fun h => by
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
        omega)
  have h0b : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4b : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8b : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12b : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have s0 := C0Reach.step_lw (d := d)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 3) (pc := 0x66a)
      (by decide) (by decide) (by decide)) (by rw [ha1, h0b, BitVec.add_zero]) hS0 halS
  generalize hr0 : d.regs.set .x13 w0 = r0
  have hr0_13 : r0.get .x13 = w0 := by
    rw [← hr0]
    exact RegFile.get_set_same _ (by decide) _
  have hr0_keep : ∀ r, r ≠ .x13 → r0.get r = d.regs.get r := fun r hr => by
    rw [← hr0, RegFile.get_set_of_ne _ hr.symm]
  have ⟨hmem1, s1⟩ := C0Reach.step_sw_words (d := { d with regs := r0 }) (k := 0)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 4) (pc := 0x66c)
      (by decide) (by decide) (by decide))
    hmem (by simp) (by simp) halD
    (by rw [hr0_keep .x10 (by decide), ha0, h0b])
  have hmem1' : Mem.storeInt d.dmem (dst + BitVec.ofNat 32 0) 4 w0.toInt =⋆
      Eq ((words32ToBytes [w0, o1, o2, o3]).At dst) ⋆ R := by
    simpa only [hr0_13, List.set_cons_zero] using hmem1
  generalize hdm1 : Mem.storeInt d.dmem (dst + BitVec.ofNat 32 0) 4 w0.toInt = dm1
  rw [hdm1] at hmem1'
  have hS1_1 : HasWord32 dm1 (src + 4#32) w1 := by
    rw [← hdm1]
    exact hasWord32_storeInt_of_ne_aligned hS1 (halK src 4 halS (by decide))
      (halK dst 0 halD (by decide)) (hneDS 0 1 (by decide) (by decide)).symm
  have s2 := C0Reach.step_lw (d := { d with regs := r0, dmem := dm1 })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 5) (pc := 0x66e)
      (by decide) (by decide) (by decide))
    (by rw [hr0_keep .x11 (by decide), ha1, h4b])
    hS1_1 (halK src 4 halS (by decide))
  generalize hr1 : r0.set .x13 w1 = r1
  have hr1_13 : r1.get .x13 = w1 := by
    rw [← hr1]
    exact RegFile.get_set_same _ (by decide) _
  have hr1_keep : ∀ r, r ≠ .x13 → r1.get r = d.regs.get r := fun r hr => by
    rw [← hr1, RegFile.get_set_of_ne _ hr.symm, hr0_keep r hr]
  have ⟨hmem2, s3⟩ := C0Reach.step_sw_words (d := { d with regs := r1, dmem := dm1 }) (k := 1)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 6) (pc := 0x670)
      (by decide) (by decide) (by decide))
    hmem1' (by simp) (by simp) halD
    (by rw [hr1_keep .x10 (by decide), ha0, h4b])
  have hmem2' : Mem.storeInt dm1 (dst + BitVec.ofNat 32 4) 4 w1.toInt =⋆
      Eq ((words32ToBytes [w0, w1, o2, o3]).At dst) ⋆ R := by
    simpa only [hr1_13, List.set_cons_succ, List.set_cons_zero] using hmem2
  generalize hdm2 : Mem.storeInt dm1 (dst + BitVec.ofNat 32 4) 4 w1.toInt = dm2
  rw [hdm2] at hmem2'
  have hS2_2 : HasWord32 dm2 (src + 8#32) w2 := by
    rw [← hdm2, ← hdm1]
    exact hasWord32_storeInt_of_ne_aligned
      (hasWord32_storeInt_of_ne_aligned hS2 (halK src 8 halS (by decide))
        (halK dst 0 halD (by decide)) (hneDS 0 2 (by decide) (by decide)).symm)
      (halK src 8 halS (by decide)) (halK dst 4 halD (by decide))
      (hneDS 1 2 (by decide) (by decide)).symm
  have s4 := C0Reach.step_lw (d := { d with regs := r1, dmem := dm2 })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 7) (pc := 0x672)
      (by decide) (by decide) (by decide))
    (by rw [hr1_keep .x11 (by decide), ha1, h8b])
    hS2_2 (halK src 8 halS (by decide))
  generalize hr2 : r1.set .x13 w2 = r2
  have hr2_13 : r2.get .x13 = w2 := by
    rw [← hr2]
    exact RegFile.get_set_same _ (by decide) _
  have hr2_keep : ∀ r, r ≠ .x13 → r2.get r = d.regs.get r := fun r hr => by
    rw [← hr2, RegFile.get_set_of_ne _ hr.symm, hr1_keep r hr]
  have ⟨hmem3, s5⟩ := C0Reach.step_sw_words (d := { d with regs := r2, dmem := dm2 }) (k := 2)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 8) (pc := 0x674)
      (by decide) (by decide) (by decide))
    hmem2' (by simp) (by simp) halD
    (by rw [hr2_keep .x10 (by decide), ha0, h8b])
  have hmem3' : Mem.storeInt dm2 (dst + BitVec.ofNat 32 8) 4 w2.toInt =⋆
      Eq ((words32ToBytes [w0, w1, w2, o3]).At dst) ⋆ R := by
    simpa only [hr2_13, List.set_cons_succ, List.set_cons_zero] using hmem3
  generalize hdm3 : Mem.storeInt dm2 (dst + BitVec.ofNat 32 8) 4 w2.toInt = dm3
  rw [hdm3] at hmem3'
  have hS3_3 : HasWord32 dm3 (src + 12#32) w3 := by
    rw [← hdm3, ← hdm2, ← hdm1]
    exact hasWord32_storeInt_of_ne_aligned
      (hasWord32_storeInt_of_ne_aligned
        (hasWord32_storeInt_of_ne_aligned hS3 (halK src 12 halS (by decide))
          (halK dst 0 halD (by decide)) (hneDS 0 3 (by decide) (by decide)).symm)
        (halK src 12 halS (by decide)) (halK dst 4 halD (by decide))
        (hneDS 1 3 (by decide) (by decide)).symm)
      (halK src 12 halS (by decide)) (halK dst 8 halD (by decide))
      (hneDS 2 3 (by decide) (by decide)).symm
  have s6 := C0Reach.step_lw (d := { d with regs := r2, dmem := dm3 })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 9) (pc := 0x676)
      (by decide) (by decide) (by decide))
    (by rw [hr2_keep .x11 (by decide), ha1, h12b])
    hS3_3 (halK src 12 halS (by decide))
  generalize hr3 : r2.set .x13 w3 = r3
  have hr3_13 : r3.get .x13 = w3 := by
    rw [← hr3]
    exact RegFile.get_set_same _ (by decide) _
  have hr3_keep : ∀ r, r ≠ .x13 → r3.get r = d.regs.get r := fun r hr => by
    rw [← hr3, RegFile.get_set_of_ne _ hr.symm, hr2_keep r hr]
  have ⟨hmem4, s7⟩ := C0Reach.step_sw_words (d := { d with regs := r3, dmem := dm3 }) (k := 3)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 10) (pc := 0x678)
      (by decide) (by decide) (by decide))
    hmem3' (by simp) (by simp) halD
    (by rw [hr3_keep .x10 (by decide), ha0, h12b])
  have hmem4' : Mem.storeInt dm3 (dst + BitVec.ofNat 32 12) 4 w3.toInt =⋆
      Eq ((words32ToBytes [w0, w1, w2, w3]).At dst) ⋆ R := by
    simpa only [hr3_13, List.set_cons_succ, List.set_cons_zero] using hmem4
  generalize hdm4 : Mem.storeInt dm3 (dst + BitVec.ofNat 32 12) 4 w3.toInt = dm4
  rw [hdm4] at hmem4'
  have hksub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have htail : ∃ rT, c0EvalAluList c0Lut8TailOps r3 = some rT ∧
      rT.get .x10 = dst + 16#32 ∧ rT.get .x11 = src + 16#32 ∧ rT.get .x14 = BitVec.ofNat 32 k ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → rT.get r = r3.get r) := by
    have hr3_10 : r3.get .x10 = dst := by rw [hr3_keep .x10 (by decide), ha0]
    have hr3_11 : r3.get .x11 = src := by rw [hr3_keep .x11 (by decide), ha1]
    have hr3_14 : r3.get .x14 = BitVec.ofNat 32 (k + 1) := by rw [hr3_keep .x14 (by decide), ha4]
    generalize ht1 : r3.set .x10 (dst + 16#32) = t1
    generalize ht2 : t1.set .x11 (src + 16#32) = t2
    generalize ht3 : t2.set .x14 (BitVec.ofNat 32 k) = t3
    have ht1_11 : t1.get .x11 = src := by rw [← ht1, RegFile.get_set_of_ne _ (by decide), hr3_11]
    have ht2_14 : t2.get .x14 = BitVec.ofNat 32 (k + 1) := by
      rw [← ht2, RegFile.get_set_of_ne _ (by decide), ← ht1, RegFile.get_set_of_ne _ (by decide),
        hr3_14]
    refine ⟨t3, ?_,
      by
        rw [← ht3, RegFile.get_set_of_ne _ (by decide), ← ht2, RegFile.get_set_of_ne _ (by decide),
          ← ht1]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← ht3, RegFile.get_set_of_ne _ (by decide), ← ht2]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← ht3]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h10 h11 h14 => by
        rw [← ht3, RegFile.get_set_of_ne _ h14.symm, ← ht2, RegFile.get_set_of_ne _ h11.symm,
          ← ht1, RegFile.get_set_of_ne _ h10.symm]⟩
    have h16b : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
    refine c0LutEvalAluList_cons (r1 := t1)
      (by simp only [c0EvalAluOp, hr3_10, h16b, ht1])
      (c0LutEvalAluList_cons (r1 := t2)
        (by simp only [c0EvalAluOp, ht1_11, h16b, ht2])
        (c0LutEvalAluList_cons (r1 := t3)
          (by simp only [c0EvalAluOp, ht2_14, hksub, ht3]) rfl))
  obtain ⟨rT, hevT, hrT10, hrT11, hrT14, hrTKeep⟩ := htail
  have sTail := C0Reach.step_aluList (d := { d with regs := r3, dmem := dm4 }) (i := 0x67a / 2)
    (by
        rw [c0TextHws_length]
        decide) c0Lut8TailOps_ok hevT
  have sBne := C0Reach.step_bne (d := { d with regs := rT, dmem := dm4 })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 14) (pc := 0x680)
      (by decide) (by decide) (by decide)) (by decide)
  have hrT0 : rT.get .x0 = 0#32 := by
    rw [hrTKeep .x0 (by decide) (by decide) (by decide), hr3_keep .x0 (by decide), RegFile.get_x0]
  have htaken : (rT.get .x14 != rT.get .x0) = decide (k ≠ 0) := by
    rw [hrT14, hrT0]
    cases k with
    | zero => decide
    | succ k' =>
      simp only [Nat.succ_ne_zero, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
      intro h
      have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hn
      omega
  have hnpc : (if (rT.get .x14 != rT.get .x0) = true then
      Int64.ofBitVec (((Int64.ofNat 0x680 + -22).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((Int64.ofNat 0x680).toBitVec.setWidth 32 +
        BitVec.ofNat 32 2).zeroExtend 64)) = Int64.ofNat (if k = 0 then 0x682 else 0x66a) := by
    rw [htaken]
    by_cases hk0 : k = 0
    · subst hk0
      decide
    · have hdt : decide (k ≠ 0) = true := decide_eq_true hk0
      simp only [hdt, hk0, ↓reduceIte]
      decide
  have hkeep : ∀ r, r ≠ .x13 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 →
      rT.get r = d.regs.get r := fun r h13 h10 h11 h14 => by
    rw [hrTKeep r h10 h11 h14, hr3_keep r h13]
  refine ⟨dm4, rT, hmem4', fun a w ha hsep hw => ?_,
    hkeep .x1 (by decide) (by decide) (by decide) (by decide),
    hkeep .x2 (by decide) (by decide) (by decide) (by decide),
    hkeep .x5 (by decide) (by decide) (by decide) (by decide),
    hkeep .x6 (by decide) (by decide) (by decide) (by decide),
    hkeep .x7 (by decide) (by decide) (by decide) (by decide),
    hrT10, hrT11, hrT14, ?_⟩
  · rw [← hdm4, ← hdm3, ← hdm2, ← hdm1]
    exact hpres _ 3 w3 a w (by decide) ha hsep
      (hpres _ 2 w2 a w (by decide) ha hsep
        (hpres _ 1 w1 a w (by decide) ha hsep
          (hpres d.dmem 0 w0 a w (by decide) ha hsep hw)))
  · have hpTail : c0AluListEndPc (Int64.ofNat (2 * (0x67a / 2))) c0Lut8TailOps =
        Int64.ofNat 0x680 := by
      unfold c0Lut8TailOps
      repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
      rfl
    have hLTail : c0AluListLeak (Int64.ofNat (2 * (0x67a / 2))) c0Lut8TailOps =
        [.fetch 0x67a#32 2, .fetch 0x67c#32 2, .fetch 0x67e#32 2] := by
      unfold c0Lut8TailOps
      repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
      rfl
    rw [hr0_13] at s1
    rw [hr1_13] at s3
    rw [hr2_13] at s5
    rw [hr3_13] at s7
    have hchain :=
      s0.trans_eq (by
        rw [hr0]
        exact c0_nextPc_eq_state (by decide))
      (s1.trans_eq (by
        rw [hdm1]
        exact c0_nextPc_eq_state (by decide))
      (s2.trans_eq (by
        rw [hr1]
        exact c0_nextPc_eq_state (by decide))
      (s3.trans_eq (by
        rw [hdm2]
        exact c0_nextPc_eq_state (by decide))
      (s4.trans_eq (by
        rw [hr2]
        exact c0_nextPc_eq_state (by decide))
      (s5.trans_eq (by
        rw [hdm3]
        exact c0_nextPc_eq_state (by decide))
      (s6.trans_eq (by
        rw [hr3]
        exact c0_nextPc_eq_state (by decide))
      (s7.trans_eq (by
        rw [hdm4]
        exact c0_nextPc_eq_state (by decide))
      (sTail.trans_eq (congrArg (fun p => ({ data := { d with regs := rT, dmem := dm4 }, pc := p } :
          MachineState 32)) hpTail) sBne))))))))
    exact hchain.cast (congrArg (fun p => ({ data := { d with regs := rT, dmem := dm4 }, pc := p } :
        MachineState 32)) hnpc) (by
      rw [hLTail]
      simp only [c0Lut8CopyLeak, htaken, List.cons_append, List.nil_append,
        show (Int64.ofNat 0x66a).toBitVec.setWidth 32 = 0x66a#32 from rfl,
        show (Int64.ofNat 0x66c).toBitVec.setWidth 32 = 0x66c#32 from rfl,
        show (Int64.ofNat 0x66e).toBitVec.setWidth 32 = 0x66e#32 from rfl,
        show (Int64.ofNat 0x670).toBitVec.setWidth 32 = 0x670#32 from rfl,
        show (Int64.ofNat 0x672).toBitVec.setWidth 32 = 0x672#32 from rfl,
        show (Int64.ofNat 0x674).toBitVec.setWidth 32 = 0x674#32 from rfl,
        show (Int64.ofNat 0x676).toBitVec.setWidth 32 = 0x676#32 from rfl,
        show (Int64.ofNat 0x678).toBitVec.setWidth 32 = 0x678#32 from rfl,
        show (Int64.ofNat 0x680).toBitVec.setWidth 32 = 0x680#32 from rfl,
        show BitVec.ofNat 32 0 = 0#32 from rfl,
        show BitVec.ofNat 32 4 = 4#32 from rfl,
        BitVec.add_zero])

/-- **Verified `lut8_cneg` (`0x664..0x688` → `fe_cneg_p`):** copies 8-word `X` from
`tbl + 64 * idx` to `dst` and branchlessly computes `neg ? (p256 - Y) : Y` into `dst + 32`. -/
theorem c0Lut8Cneg_reach {d : MachineData 32} {dst tbl negMask retPc : BitVec 32}
    {idx : Nat} {px py oldX oldY : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = tbl)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 idx) (ht2 : d.regs.get .x7 = negMask)
    (hra : d.regs.get .x1 = retPc)
    (hidx : idx < 8) (halD : dst.toNat % 4 = 0) (halT : tbl.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (hdFit : dst.toNat + 64 ≤ 2 ^ 32) (htFit : tbl.toNat + 512 ≤ 2 ^ 32)
    (hdisj : dst.toNat + 64 ≤ tbl.toNat + 64 * idx ∨ tbl.toNat + 64 * idx + 64 ≤ dst.toNat)
    (hpx : px.length = 8) (hpy : py.length = 8) (hoX : oldX.length = 8) (hoY : oldY.length = 8)
    (hltY : eval8 py < p256)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes oldX).At dst) ⋆
      Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R)
    (hX : HasWords32 d.dmem (tbl + BitVec.ofNat 32 (64 * idx)) px)
    (hY : HasWords32 d.dmem (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) py) :
    ∃ zsY dm' r',
      zsY.length = 8 ∧
      eval8 zsY = feCnegP (eval8 py) ((negMask &&& 1#32) == 1#32) ∧
      (dm' =⋆ Eq ((words32ToBytes px).At dst) ⋆
        Eq ((words32ToBytes zsY).At (dst + 32#32)) ⋆ R) ∧
      r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧
      r'.get .x7 = negMask ∧
      C0Reach ⟨d, Int64.ofNat 0x664⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (c0Lut8CnegLeak dst tbl idx retPc) := by
  rcases px with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
    _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hpx
  rcases oldX with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3,
    _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hoX
  let src := tbl + BitVec.ofNat 32 (64 * idx)
  have hsh6 : (BitVec.ofNat 32 idx) <<< 6 = BitVec.ofNat 32 (64 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have halS : src.toNat % 4 = 0 := by
    simp only [src, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsrcToNat : src.toNat = tbl.toNat + 64 * idx := by
    simp only [src, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmemSplit : d.dmem =⋆ Eq ((words32ToBytes [o0, o1, o2, o3]).At dst) ⋆
      (Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + 16#32)) ⋆
       Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R) := by
    have ha := words32At_append [o0, o1, o2, o3] [o4, o5, o6, o7] dst (by simp)
    have h16 : BitVec.ofNat 32 (4 * [o0, o1, o2, o3].length) = 16#32 := by simp
    rw [h16] at ha
    change d.dmem =⋆ Eq ((words32ToBytes ([o0, o1, o2, o3] ++ [o4, o5, o6, o7])).At dst) ⋆
      Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R at hmem
    rw [ha, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hmem
    rw [← Std.ExtHashMap.sep_assoc
      (Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + 16#32)))] at hmem
    exact hmem
  have hpro : ∃ rPro, c0EvalAluList c0Lut8ProOps d.regs = some rPro ∧
      rPro.get .x11 = src ∧ rPro.get .x14 = 2#32 ∧
      (∀ r, r ≠ .x12 → r ≠ .x11 → r ≠ .x14 → rPro.get r = d.regs.get r) := by
    generalize hp1 : d.regs.set .x12 (BitVec.ofNat 32 (64 * idx)) = p1
    generalize hp2 : p1.set .x11 src = p2
    generalize hp3 : p2.set .x14 2#32 = p3
    have hp1_11 : p1.get .x11 = tbl := by rw [← hp1, RegFile.get_set_of_ne _ (by decide), ha1]
    have hp1_12 : p1.get .x12 = BitVec.ofNat 32 (64 * idx) := by
      rw [← hp1]
      exact RegFile.get_set_same _ (by decide) _
    refine ⟨p3, ?_,
      by
        rw [← hp3, RegFile.get_set_of_ne _ (by decide), ← hp2]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hp3]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h12 h11 h14 => by
        rw [← hp3, RegFile.get_set_of_ne _ h14.symm, ← hp2, RegFile.get_set_of_ne _ h11.symm,
          ← hp1, RegFile.get_set_of_ne _ h12.symm]⟩
    have h6lt : 6 < 32 := by decide
    have h2b : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
    refine c0LutEvalAluList_cons (r1 := p1)
      (by simp only [c0EvalAluOp, ha2, hsh6, h6lt, ↓reduceIte, hp1])
      (c0LutEvalAluList_cons (r1 := p2)
        (by simp only [c0EvalAluOp, hp1_11, hp1_12, src, hp2])
        (c0LutEvalAluList_cons (r1 := p3)
          (by simp only [c0EvalAluOp, RegFile.get_x0, h2b, BitVec.zero_add, hp3]) rfl))
  obtain ⟨rPro, hevPro, hrPro11, hrPro14, hrProKeep⟩ := hpro
  have sPro := C0Reach.step_aluList (d := d) (i := 0x664 / 2)
    (by
        rw [c0TextHws_length]
        decide) c0Lut8ProOps_ok hevPro
  obtain ⟨dm1, r3, hm1, hpr1, hr3_1, hr3_2, hr3_5, hr3_6, hr3_7, hr3_10, hr3_11, hr3_14, c1⟩ :=
    c0Lut8Copy4_step (d := { d with regs := rPro }) (dst := dst) (src := src) (k := 1)
      halD halS (by omega) (by omega) (by omega)
      (by rw [hrProKeep .x10 (by decide) (by decide) (by decide), ha0]) hrPro11 hrPro14 (by decide)
      hmemSplit
      (by simpa only [src, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using
        hX.at_idx (by decide : 0 < 8))
      (hX.at_idx (by decide : 1 < 8))
      (hX.at_idx (by decide : 2 < 8))
      (hX.at_idx (by decide : 3 < 8))
  have hm1' : dm1 =⋆ Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + 16#32)) ⋆
      (Eq ((words32ToBytes [x0, x1, x2, x3]).At dst) ⋆
       Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R) := by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm1
    rw [Std.ExtHashMap.sep_assoc,
      ← Std.ExtHashMap.sep_assoc (Eq ((words32ToBytes [x0, x1, x2, x3]).At dst)),
      Std.ExtHashMap.sep_comm (Eq ((words32ToBytes [x0, x1, x2, x3]).At dst)),
      Std.ExtHashMap.sep_assoc,
      ← Std.ExtHashMap.sep_assoc (Eq ((words32ToBytes [x0, x1, x2, x3]).At dst))] at hm1
    exact hm1
  have halD16 : (dst + 16#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have halS16 : (src + 16#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hdst16 : (dst + 16#32).toNat = dst.toNat + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsrc16 : (src + 16#32).toNat = tbl.toNat + 64 * idx + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
    omega
  have hS_i : ∀ (i : Nat), 4 ≤ i → (hi : i < 8) →
      HasWord32 dm1 (src + 16#32 + BitVec.ofNat 32 (4 * (i - 4)))
        (([x0, x1, x2, x3, x4, x5, x6, x7])[i]'(by
          simp only [List.length_cons, List.length_nil]
          omega)) := fun i h4 hi => by
    have heq : src + 16#32 + BitVec.ofNat 32 (4 * (i - 4)) = src + BitVec.ofNat 32 (4 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega
    rw [heq]
    exact hpr1 _ _ (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
          omega)
      (hX.at_idx hi)
  obtain ⟨dm2, r4, hm2, hpr2, hr4_1, hr4_2, hr4_5, hr4_6, hr4_7, hr4_10, hr4_11, _, c2⟩ :=
    c0Lut8Copy4_step (d := { d with regs := r3, dmem := dm1 }) (dst := dst + 16#32)
      (src := src + 16#32) (k := 0)
      halD16 halS16 (by omega) (by omega) (by omega)
      hr3_10 hr3_11 hr3_14 (by decide) hm1'
      (by simpa only [show BitVec.ofNat 32 (4 * (4 - 4)) = 0#32 from rfl, BitVec.add_zero] using
        hS_i 4 (by decide) (by decide))
      (hS_i 5 (by decide) (by decide))
      (hS_i 6 (by decide) (by decide))
      (hS_i 7 (by decide) (by decide))
  have hm2_join : dm2 =⋆ Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆
      (Eq ((words32ToBytes [x0, x1, x2, x3, x4, x5, x6, x7]).At dst) ⋆ R) := by
    have ha := words32At_append [x0, x1, x2, x3] [x4, x5, x6, x7] dst (by simp)
    have h16 : BitVec.ofNat 32 (4 * [x0, x1, x2, x3].length) = 16#32 := by simp
    rw [h16] at ha
    change dm2 =⋆ Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆
      (Eq ((words32ToBytes ([x0, x1, x2, x3] ++ [x4, x5, x6, x7])).At dst) ⋆ R)
    rw [ha]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm2
    rw [Std.ExtHashMap.sep_assoc,
      ← Std.ExtHashMap.sep_assoc (Eq ((words32ToBytes [x4, x5, x6, x7]).At (dst + 16#32))),
      Std.ExtHashMap.sep_comm (Eq ((words32ToBytes [x4, x5, x6, x7]).At (dst + 16#32))),
      ← Std.ExtHashMap.sep_assoc,
      Std.ExtHashMap.sep_comm _ (Eq ((words32ToBytes oldY).At (dst + 32#32))),
      Std.ExtHashMap.sep_assoc] at hm2
    exact hm2
  have hY2 : HasWords32 dm2 (src + 32#32) py := fun i hi => by
    have hha : (src + 32#32 + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega
    have hat : (src + 32#32 + BitVec.ofNat 32 (4 * i)).toNat =
        tbl.toNat + 64 * idx + 32 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega
    exact hpr2 _ _ hha (by omega)
      (hpr1 _ _ hha (by omega) (hY i hi))
  have ht2_r4 : r4.get .x7 = negMask := by
    rw [hr4_7, hr3_7, hrProKeep .x7 (by decide) (by decide) (by decide), ht2]
  let neg := negMask &&& 1#32
  have hneg : neg = 0#32 ∨ neg = 1#32 := by
    have hlt : neg.toNat < 2 := by
      change (negMask &&& 1#32).toNat < 2
      rw [BitVec.toNat_and]
      have := Nat.and_le_right (n := negMask.toNat) (m := (1#32 : BitVec 32).toNat)
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      omega
    have h01 : neg.toNat = 0 ∨ neg.toNat = 1 := by omega
    rcases h01 with h0 | h1
    · left
      exact BitVec.eq_of_toNat_eq h0
    · right
      exact BitVec.eq_of_toNat_eq h1
  generalize hr5 : r4.set .x12 neg = r5
  have p3 := C0Reach.step_alu (d := { d with regs := r4, dmem := dm2 }) (regs' := r5)
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 15) (pc := 0x682)
      (by decide) (by decide) (by decide))
    (by
      simp only [c0EvalAluOp, ht2_r4, neg, hr5,
        show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide])
  have p4 := C0Reach.step_jal (d := { d with regs := r5, dmem := dm2 })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0Lut8CnegBlock_ok (k := 16) (pc := 0x686)
      (by decide) (by decide) (by decide)) (by decide)
  have hd32 : dst + 16#32 + 16#32 = dst + 32#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs32 : src + 16#32 + 16#32 = src + 32#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcompat : SlotCompat (dst + 32#32) (src + 32#32) :=
    slotCompat_of_disjoint (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
          omega)
      (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
          omega)
  obtain ⟨zsY, dm3, r6, hzsY, hevY, hm3, _, hr6_1, hr6_2, hr6_5, hr6_6, hr6_7, fc⟩ :=
    feCnegP_reach (d := { d with regs := r5, dmem := dm2 }) (out := dst + 32#32)
      (src := src + 32#32) (neg := neg) (retPc := retPc)
      (by rw [← hr5, RegFile.get_set_of_ne _ (by decide), hr4_10, hd32])
      (by rw [← hr5, RegFile.get_set_of_ne _ (by decide), hr4_11, hs32])
      (by
        dsimp only
        rw [← hr5]
        exact RegFile.get_set_same r4 (by decide) neg)
      (by
        rw [← hr5, RegFile.get_set_of_ne _ (by decide), hr4_1, hr3_1,
          hrProKeep .x1 (by decide) (by decide) (by decide), hra])
      (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
      (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
          omega)
      hret hcompat hneg hpy hoY hltY hm2_join hY2
  have hpc610 : Int64.ofBitVec (((Int64.ofNat 0x686 + -118).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x610 := by decide
  have hpPro : c0AluListEndPc (Int64.ofNat (2 * (0x664 / 2))) c0Lut8ProOps =
      Int64.ofNat 0x66a := by
    unfold c0Lut8ProOps
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLPro : c0AluListLeak (Int64.ofNat (2 * (0x664 / 2))) c0Lut8ProOps =
      [.fetch 0x664#32 2, .fetch 0x666#32 2, .fetch 0x668#32 2] := by
    unfold c0Lut8ProOps
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  refine ⟨zsY, dm3, r6, hzsY, hevY, ?_, hr6_1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Std.ExtHashMap.sep_assoc,
      Std.ExtHashMap.sep_comm (Eq ((words32ToBytes zsY).At (dst + 32#32)))] at hm3
    exact hm3
  · rw [hr6_2, ← hr5, RegFile.get_set_of_ne _ (by decide), hr4_2, hr3_2,
      hrProKeep .x2 (by decide) (by decide) (by decide)]
  · rw [hr6_5, ← hr5, RegFile.get_set_of_ne _ (by decide), hr4_5, hr3_5,
      hrProKeep .x5 (by decide) (by decide) (by decide)]
  · rw [hr6_6, ← hr5, RegFile.get_set_of_ne _ (by decide), hr4_6, hr3_6,
      hrProKeep .x6 (by decide) (by decide) (by decide)]
  · rw [hr6_7, ← hr5, RegFile.get_set_of_ne _ (by decide), ht2_r4]
  · have hall :=
      sPro.trans_eq (congrArg (fun p => ({ data := { d with regs := rPro }, pc := p } :
          MachineState 32)) hpPro)
      (c1.trans_eq rfl
      (c2.trans_eq rfl
      (p3.trans_eq (c0_nextPc_eq_state (by decide))
      (p4.trans_eq (by simp only [RegFile.set_x0, hpc610]) fc))))
    exact hall.cast rfl (by
      rw [hLPro]
      simp only [c0Lut8CnegLeak, src, List.append_assoc, List.cons_append, List.nil_append,
        show decide (1 ≠ 0) = true from rfl, show decide (0 ≠ 0) = false from rfl,
        show (Int64.ofNat 0x682).toBitVec.setWidth 32 = 0x682#32 from rfl,
        show (Int64.ofNat 0x686).toBitVec.setWidth 32 = 0x686#32 from rfl])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
