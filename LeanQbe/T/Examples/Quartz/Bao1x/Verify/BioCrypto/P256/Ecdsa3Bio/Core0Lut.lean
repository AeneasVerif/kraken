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

local macro:65 a:term:66 " ▸₀ " b:term:65 : term =>
  `(($a).trans_eq (c0_nextPc_eq_state (by decide)) ($b))

private theorem lut_fd (k pc : Nat)
    (hk : k < c0Lut8CnegBlock.length := by decide)
    (hpc : 2 * (0x664 / 2) + blockOff c0Lut8CnegBlock k = pc := by decide)
    (hfit : pc < 2 ^ 32 := by decide) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (c0Lut8CnegBlock[k]'hk) :=
  c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Lut8CnegBlock_ok hk hpc hfit

private theorem c0Lut_copy1 {d : MachineData 32} {dst src : BitVec 32} (w : BitVec 32)
    {ws : List (BitVec 32)} {k i pc : Nat} {R : Mem 32 → Prop}
    (halD : dst.toNat % 4 = 0) (halS : src.toNat % 4 = 0)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At dst) ⋆ R)
    (hS : HasWord32 d.dmem (src + BitVec.ofNat 32 (4 * i)) w)
    (hws : ws.length = 4) (hi : i < 4 := by decide)
    (hk1 : k < c0Lut8CnegBlock.length := by decide)
    (hk2 : k + 1 < c0Lut8CnegBlock.length := by decide)
    (hpc1 : 2 * (0x664 / 2) + blockOff c0Lut8CnegBlock k = pc := by decide)
    (hpc2 : 2 * (0x664 / 2) + blockOff c0Lut8CnegBlock (k + 1) = pc + 2 := by decide)
    (hfit1 : pc < 2 ^ 32 := by decide) (hfit2 : pc + 4 < 2 ^ 32 := by decide)
    (hop1 : c0Lut8CnegBlock[k]'hk1 = (2, ⟨.LW .x13 ⟨.x11, .int64 (Int64.ofNat (4 * i))⟩⟩) :=
      by decide)
    (hop2 : c0Lut8CnegBlock[k + 1]'hk2 = (2, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩) :=
      by decide) :
    let dm' := Mem.storeInt d.dmem (dst + BitVec.ofNat 32 (4 * i)) 4 w.toInt
    (dm' =⋆ Eq ((words32ToBytes (ws.set i w)).At dst) ⋆ R) ∧
    C0Reach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := d.regs.set .x13 w, dmem :=
      dm' }, Int64.ofNat (pc + 4)⟩
      [.fetch (BitVec.ofNat 32 pc) 2, .load (src + BitVec.ofNat 32 (4 * i)) .W32,
       .fetch (BitVec.ofNat 32 (pc + 2)) 2, .store (dst + BitVec.ofNat 32 (4 * i)) .W32] := by
  have hio : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (4 * i)).toNat % 2 ^ 32 = (4 * i) % 2 ^ 32
    simp only [BitVec.toNat_ofNat]
    omega
  have hfd1 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) =
      some (2, ⟨.LW .x13 ⟨.x11, .int64 (Int64.ofNat (4 * i))⟩⟩) :=
    hop1 ▸ lut_fd k pc hk1 hpc1 hfit1
  have hfd2 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.SW .x13 ⟨.x10, .int64 (Int64.ofNat (4 * i))⟩⟩) :=
    hop2 ▸ lut_fd (k + 1) (pc + 2) hk2 hpc2 (by omega)
  have sLw := C0Reach.step_lw (d := d) hfd1 (by rw [ha1, hio]) hS
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have ⟨hmem', sSw⟩ := C0Reach.step_sw_words (d := { d with regs := d.regs.set .x13 w })
    (ws := ws) (R := R) (k := i) hfd2 hmem (by omega) (by omega) halD
    (by rw [RegFile.get_set_of_ne _ (by decide), ha0, hio])
  have hw13 : (d.regs.set .x13 w).get .x13 = w := RegFile.get_set_same _ (by decide) _
  refine ⟨by simpa only [hw13] using hmem', ?_⟩
  rw [hw13] at sSw
  have hp1 : (Int64.ofNat pc).toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 pc).toNat % 2 ^ 32 = pc % 2 ^ 32
    simp only [BitVec.toNat_ofNat]
    omega
  have hp2 : (Int64.ofNat (pc + 2)).toBitVec.setWidth 32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (pc + 2)).toNat % 2 ^ 32 = (pc + 2) % 2 ^ 32
    simp only [BitVec.toNat_ofNat]
    omega
  have hch := sLw.trans_eq (by rw [int64_nextPc_eq pc 2 (by omega)]) sSw
  refine hch.cast (by rw [int64_nextPc_eq (pc + 2) 2 (by omega), show pc + 2 + 2 =
    pc + 4 by omega]) ?_
  simp only [hp1, hp2, List.cons_append, List.nil_append]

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
  have hpres : ∀ (dm : Mem 32) (i : Nat) (v a w : BitVec 32), i < 4 → a.toNat % 4 = 0 →
      (dst.toNat + 16 ≤ a.toNat ∨ a.toNat + 4 ≤ dst.toNat) →
      HasWord32 dm a w →
      HasWord32 (Mem.storeInt dm (dst + BitVec.ofNat 32 (4 * i)) 4 v.toInt) a w :=
    fun dm i v a w hi ha hsep hw =>
      hasWord32_storeInt_of_ne_aligned hw ha (halK dst (4 * i) halD (by omega)) (fun h => by
        have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_add,
          BitVec.toNat_ofNat] at ht; omega)
  have hpresS : ∀ (dm : Mem 32) (i j : Nat) (v w : BitVec 32), i < 4 → j < 4 →
      HasWord32 dm (src + BitVec.ofNat 32 (4 * j)) w →
      HasWord32 (Mem.storeInt dm (dst + BitVec.ofNat 32 (4 * i)) 4 v.toInt)
        (src + BitVec.ofNat 32 (4 * j)) w := fun dm i j v w hi hj hw =>
    hpres dm i v _ w hi (halK src (4 * j) halS (by omega))
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hw
  have ⟨hm1, c0⟩ := c0Lut_copy1 (d := d) w0 (k := 3) (i := 0) (pc := 0x66a) halD halS ha0 ha1 hmem
    (by simpa using hS0) rfl
  let r0 := d.regs.set .x13 w0
  let dm1 := Mem.storeInt d.dmem (dst + BitVec.ofNat 32 (4 * 0)) 4 w0.toInt
  have ⟨hm2, c1⟩ := c0Lut_copy1 (d := { d with regs := r0, dmem := dm1 }) w1 (k := 5) (i := 1)
    (pc := 0x66e) halD halS (by simp [r0, ha0]) (by simp [r0, ha1]) hm1
    (hpresS d.dmem 0 1 w0 w1 (by decide) (by decide) hS1) rfl
  let r1 := r0.set .x13 w1
  let dm2 := Mem.storeInt dm1 (dst + BitVec.ofNat 32 (4 * 1)) 4 w1.toInt
  have ⟨hm3, c2⟩ := c0Lut_copy1 (d := { d with regs := r1, dmem := dm2 }) w2 (k := 7) (i := 2)
    (pc := 0x672) halD halS (by simp [r1, r0, ha0]) (by simp [r1, r0, ha1]) hm2
    (hpresS dm1 1 2 w1 w2 (by decide) (by decide) (hpresS d.dmem 0 2 w0 w2 (by decide)
      (by decide) hS2))
    rfl
  let r2 := r1.set .x13 w2
  let dm3 := Mem.storeInt dm2 (dst + BitVec.ofNat 32 (4 * 2)) 4 w2.toInt
  have ⟨hm4, c3⟩ := c0Lut_copy1 (d := { d with regs := r2, dmem := dm3 }) w3 (k := 9) (i := 3)
    (pc := 0x676) halD halS (by simp [r2, r1, r0, ha0]) (by simp [r2, r1, r0, ha1]) hm3
    (hpresS dm2 2 3 w2 w3 (by decide) (by decide) (hpresS dm1 1 3 w1 w3 (by decide) (by decide)
      (hpresS d.dmem 0 3 w0 w3 (by decide) (by decide) hS3))) rfl
  let r3 := r2.set .x13 w3
  let dm4 := Mem.storeInt dm3 (dst + BitVec.ofNat 32 (4 * 3)) 4 w3.toInt
  have hksub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  let rT := ((r3.set .x10 (dst + 16#32)).set .x11 (src + 16#32)).set .x14 (BitVec.ofNat 32 k)
  have hpTail : c0AluListEndPc (Int64.ofNat (2 * (0x67a / 2))) c0Lut8TailOps =
      Int64.ofNat 0x680 := by
    unfold c0Lut8TailOps; repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]; rfl
  have sTail := (C0Reach.step_aluList (d := { d with regs := r3, dmem := dm4 }) (i := 0x67a / 2)
    (regs' := rT) (by rw [c0TextHws_length]; decide) c0Lut8TailOps_ok
    (by dsimp only [c0Lut8TailOps, c0EvalAluList, c0EvalAluOp, rT]
        have h10 : r3.get .x10 = dst := by simp [r3, r2, r1, r0, ha0]
        have h11 : r3.get .x11 = src := by simp [r3, r2, r1, r0, ha1]
        have h14 : r3.get .x14 = BitVec.ofNat 32 (k + 1) := by simp [r3, r2, r1, r0, ha4]
        simp only [h10, h11, h14, hksub, show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide,
          RegFile.get_set_of_ne _ (by decide : Reg.x10 ≠ .x11),
          RegFile.get_set_of_ne _ (by decide : Reg.x10 ≠ .x14),
          RegFile.get_set_of_ne _ (by decide : Reg.x11 ≠ .x14)])).cast (by rw [hpTail]) rfl
  have sBne := C0Reach.step_bne (d := { d with regs := rT, dmem := dm4 }) (lut_fd 14 0x680)
    (by decide)
  have hrT14 : rT.get .x14 = BitVec.ofNat 32 k := by simp [rT]
  have htaken : (rT.get .x14 != rT.get .x0) = decide (k ≠ 0) := by
    rw [hrT14, RegFile.get_x0]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
  have hnpc : (if (rT.get .x14 != rT.get .x0) = true then
      Int64.ofBitVec (((Int64.ofNat 0x680 + -22).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((Int64.ofNat 0x680).toBitVec.setWidth 32 +
        BitVec.ofNat 32 2).zeroExtend 64)) = Int64.ofNat (if k = 0 then 0x682 else 0x66a) := by
    rw [htaken]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
  refine ⟨dm4, rT, hm4, fun a w ha hsep hw =>
      hpres _ 3 w3 a w (by decide) ha hsep (hpres _ 2 w2 a w (by decide) ha hsep
        (hpres _ 1 w1 a w (by decide) ha hsep (hpres d.dmem 0 w0 a w (by decide) ha hsep hw))),
    by simp [rT, r3, r2, r1, r0], by simp [rT, r3, r2, r1, r0],
    by simp [rT, r3, r2, r1, r0], by simp [rT, r3, r2, r1, r0],
    by simp [rT, r3, r2, r1, r0], by simp [rT], by simp [rT], hrT14, ?_⟩
  have hLTail : c0AluListLeak (Int64.ofNat (2 * (0x67a / 2))) c0Lut8TailOps =
      [.fetch 0x67a#32 2, .fetch 0x67c#32 2, .fetch 0x67e#32 2] := by
    unfold c0Lut8TailOps; repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]; rfl
  have hchain := (((c0.trans c1).trans c2).trans c3).trans (sTail.trans sBne)
  refine hchain.cast (by simp only [hnpc]) ?_
  rw [hLTail]
  simp only [c0Lut8CopyLeak, htaken, List.cons_append, List.nil_append,
    show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
    show (Int64.ofNat 0x680).toBitVec.setWidth 32 = 0x680#32 from rfl]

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
  have halS : src.toNat % 4 = 0 := by simp only [src, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsrcToNat : src.toNat = tbl.toNat + 64 * idx := by
    simp only [src, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmemSplit : d.dmem =⋆ Eq ((words32ToBytes [o0, o1, o2, o3]).At dst) ⋆
      (Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + 16#32)) ⋆
       Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R) := by
    have ha := words32At_append [o0, o1, o2, o3] [o4, o5, o6, o7] dst (by simp)
    change d.dmem =⋆ Eq ((words32ToBytes ([o0, o1, o2, o3] ++ [o4, o5, o6, o7])).At dst) ⋆
      Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R at hmem
    rw [ha] at hmem; simpa only [List.length_cons, List.length_nil] using (by ecancel :
      d.dmem =⋆ Eq ((words32ToBytes [o0, o1, o2, o3]).At dst) ⋆
        (Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + BitVec.ofNat 32 (4 * [o0, o1, o2,
          o3].length))) ⋆
         Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R))
  let rPro := ((d.regs.set .x12 (BitVec.ofNat 32 (64 * idx))).set .x11 src).set .x14 2#32
  have sPro := C0Reach.step_aluList (d := d) (i := 0x664 / 2) (regs' := rPro)
    (by rw [c0TextHws_length]; decide) c0Lut8ProOps_ok
    (by simp [c0Lut8ProOps, c0EvalAluList, c0EvalAluOp, rPro, ha1, ha2, hsh6, src])
  obtain ⟨dm1, r3, hm1, hpr1, hr3_1, hr3_2, hr3_5, hr3_6, hr3_7, hr3_10, hr3_11, hr3_14, c1⟩ :=
    c0Lut8Copy4_step (d := { d with regs := rPro }) (dst := dst) (src := src) (k := 1)
      halD halS (by omega) (by omega) (by omega) (by simp [rPro, ha0]) (by simp [rPro])
      (by simp [rPro]) (by decide) hmemSplit
      (by simpa only [src, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using
        hX.at_idx (by decide : 0 < 8))
      (hX.at_idx (by decide : 1 < 8)) (hX.at_idx (by decide : 2 < 8))
      (hX.at_idx (by decide : 3 < 8))
  have hm1' : dm1 =⋆ Eq ((words32ToBytes [o4, o5, o6, o7]).At (dst + 16#32)) ⋆
      (Eq ((words32ToBytes [x0, x1, x2, x3]).At dst) ⋆
       Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆ R) := by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm1
    ecancel
  have hdst16 : (dst + 16#32).toNat = dst.toNat + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsrc16 : (src + 16#32).toNat = tbl.toNat + 64 * idx + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
    omega
  have hS_i : ∀ (i : Nat), 4 ≤ i → (hi : i < 8) →
      HasWord32 dm1 (src + 16#32 + BitVec.ofNat 32 (4 * (i - 4)))
        (([x0, x1, x2, x3, x4, x5, x6, x7])[i]'(by simp; omega)) := fun i h4 hi => by
    rw [show src + 16#32 + BitVec.ofNat 32 (4 * (i - 4)) = src + BitVec.ofNat 32 (4 * i) by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega]
    exact hpr1 _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]; omega) (hX.at_idx hi)
  obtain ⟨dm2, r4, hm2, hpr2, hr4_1, hr4_2, hr4_5, hr4_6, hr4_7, hr4_10, hr4_11, _, c2⟩ :=
    c0Lut8Copy4_step (d := { d with regs := r3, dmem := dm1 }) (dst := dst + 16#32)
      (src := src + 16#32) (k := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      hr3_10 hr3_11 hr3_14 (by decide) hm1'
      (by simpa only [show BitVec.ofNat 32 (4 * (4 - 4)) = 0#32 from rfl, BitVec.add_zero] using
        hS_i 4 (by decide) (by decide))
      (hS_i 5 (by decide) (by decide)) (hS_i 6 (by decide) (by decide))
      (hS_i 7 (by decide) (by decide))
  have hm2_join : dm2 =⋆ Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆
      (Eq ((words32ToBytes [x0, x1, x2, x3, x4, x5, x6, x7]).At dst) ⋆ R) := by
    have ha := words32At_append [x0, x1, x2, x3] [x4, x5, x6, x7] dst (by simp)
    rw [show BitVec.ofNat 32 (4 * [x0, x1, x2, x3].length) = 16#32 by simp] at ha
    change dm2 =⋆ Eq ((words32ToBytes oldY).At (dst + 32#32)) ⋆
      (Eq ((words32ToBytes ([x0, x1, x2, x3] ++ [x4, x5, x6, x7])).At dst) ⋆ R)
    rw [ha]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm2
    ecancel
  have hY2 : HasWords32 dm2 (src + 32#32) py := fun i hi => by
    have hha : (src + 32#32 + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega
    have hat : (src + 32#32 + BitVec.ofNat 32 (4 * i)).toNat = tbl.toNat + 64 * idx + 32 + 4 * i :=
      by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]
      omega
    exact hpr2 _ _ hha (by omega) (hpr1 _ _ hha (by omega) (hY i hi))
  have ht2_r4 : r4.get .x7 = negMask := by rw [hr4_7, hr3_7]; simp [rPro, ht2]
  let neg := negMask &&& 1#32
  have hneg : neg = 0#32 ∨ neg = 1#32 := by
    have hlt : neg.toNat < 2 := by
      change (negMask &&& 1#32).toNat < 2
      rw [BitVec.toNat_and]
      have := Nat.and_le_right (n := negMask.toNat) (m := (1#32 : BitVec 32).toNat)
      have : (1#32 : BitVec 32).toNat = 1 := rfl; omega
    rcases (by omega : neg.toNat = 0 ∨ neg.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  let r5 := r4.set .x12 neg
  have p3 := C0Reach.step_alu (d := { d with regs := r4, dmem := dm2 }) (regs' := r5)
    (lut_fd 15 0x682) (by simp [c0EvalAluOp, r5, ht2_r4, neg])
  have p4 := C0Reach.step_jal (d := { d with regs := r5, dmem :=
    dm2 }) (lut_fd 16 0x686) (by decide)
  have hd32 : dst + 16#32 + 16#32 = dst + 32#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs32 : src + 16#32 + 16#32 = src + 32#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcompat : SlotCompat (dst + 32#32) (src + 32#32) :=
    slotCompat_of_disjoint (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]; omega)
  obtain ⟨zsY, dm3, r6, hzsY, hevY, hm3, _, hr6_1, hr6_2, hr6_5, hr6_6, hr6_7, fc⟩ :=
    feCnegP_reach (d := { d with regs := r5, dmem := dm2 }) (out := dst + 32#32)
      (src := src + 32#32) (neg := neg) (retPc := retPc)
      (by simp [r5, hr4_10, hd32]) (by simp [r5, hr4_11, hs32]) (by simp [r5])
      (by simp [r5, hr4_1, hr3_1, rPro, hra])
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsrcToNat]; omega)
      hret hcompat hneg hpy hoY hltY hm2_join hY2
  have hm3' : dm3 =⋆ Eq ((words32ToBytes [x0, x1, x2, x3, x4, x5, x6, x7]).At dst) ⋆
      Eq ((words32ToBytes zsY).At (dst + 32#32)) ⋆ R := by
    rw [← Std.ExtHashMap.sep_assoc,
      Std.ExtHashMap.sep_comm (Eq ((words32ToBytes zsY).At (dst + 32#32)))] at hm3
    exact hm3
  refine ⟨zsY, dm3, r6, hzsY, hevY, hm3', hr6_1,
    by simp [hr6_2, r5, hr4_2, hr3_2, rPro], by simp [hr6_5, r5, hr4_5, hr3_5, rPro],
    by simp [hr6_6, r5, hr4_6, hr3_6, rPro], by simp [hr6_7, r5, ht2_r4], ?_⟩
  have hall := sPro.trans (c1.trans (c2.trans (p3 ▸₀ (p4.trans_eq
    (by simp only [RegFile.set_x0]; rfl) fc))))
  refine hall.cast rfl ?_
  simp only [c0Lut8CnegLeak, c0Lut8ProOps, c0AluListLeak, src, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
