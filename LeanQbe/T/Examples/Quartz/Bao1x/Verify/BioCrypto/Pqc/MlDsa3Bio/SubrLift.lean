/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.SuiteSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.All
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 3-BIO ML-DSA Subroutine CT Lift & `CoreIoExec` Step Engine (`Pqc.MlDsa3Bio.SubrLift`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Direct Instantiation of Landed `Pqc.Subr.MlDsa` Theorems (`lane3_v5` & `w5_ovl3`) -/

/-- Canonical `residentNttEntries` tuple for `lane3_v5_c{0,1,2}`. -/
def lane3NttEntry (c : Lane3) : BioCryptoImage × Nat × Nat × Nat :=
  (lane3Img c, (lane3Layout c).r4Ct3Pc.toNat, (lane3Layout c).r4Gs3Pc.toNat,
    (lane3Layout c).montRedOnePc.toNat)

theorem lane3NttEntry_mem (c : Lane3) : lane3NttEntry c ∈ residentNttEntries := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;> decide

/-- Direct reuse of landed `mlDsa_overlay_all9_templates` for all 4 `w5_ovl3` binaries. -/
theorem w5_ovl3_templates :
    SubImageAt (bioImageTextBytes w5_ovl3_c0) ovlC0LoaderSubr 0#32 0x0fc0#32 ∧
    SubImageAt (bioImageTextBytes w5_ovl3_c1) w5Ovl3C1LoaderSubr 0#32 0x0fc0#32 ∧
    CodeMatchesTemplate (bioImageTextBytes w5_ovl3_c2) 0#32 0x0fc0#32 ovlTailLoaderTmpl false ∧
    SubImageAt (bioImageTextBytes w5_ovl3_probe) w5Ovl3ProbeSubr 0#32 0x0000#32 :=
  mlDsa_overlay_all9_templates.2.2.2.2.2

/-! ## 2. `w5_dz3_{4487,65}_c{0,1,2}` Branchless Infinity-Norm Check CT Proofs (ALL 6) -/

/-- Exact 72-byte 6-lane branchless infinity-norm core inside `.Leval_batch_6_chk` (`chkTailPc +
8`). -/
def w5Dz3Batch6ChkCoreSubr : ByteArray := ByteArray.mk #[
  0xb3, 0x8d, 0x14, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x0d, 0x15, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x8d, 0x15, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x0d, 0x16, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x8d, 0x16, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x0d, 0x17, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01 ]

/-- Exact 60-byte 5-lane branchless infinity-norm core inside `.Leval_batch_5_chk` (`chkTailPc +
8`). -/
def w5Dz3Batch5ChkCoreSubr : ByteArray := ByteArray.mk #[
  0xb3, 0x8d, 0x14, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x0d, 0x15, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x8d, 0x15, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x0d, 0x16, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01,
  0xb3, 0x8d, 0x16, 0x00, 0xb3, 0xbd, 0xad, 0x01, 0xb3, 0xf7, 0xb7, 0x01 ]

theorem w5_dz3_chkCore_subimages (v : Dz3Variant) (c : Lane3) :
    SubImageAt (bioImageTextBytes (dz3Img v c))
      (match v with | .v4487 => w5Dz3Batch6ChkCoreSubr | .v65 => w5Dz3Batch5ChkCoreSubr)
      0#32 ((dz3Layout v c).chkTailPc + 8#32) := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
    exact subImageAt_of_checkBio (by decide +kernel)

private def dz3ChkStepBlock (rx : Reg) : List (Nat × Instr) :=
  [(4, ⟨.ADD .x27 rx .ra⟩), (4, ⟨.SLTU .x27 .x27 .x26⟩), (4, ⟨.AND .x15 .x15 .x27⟩)]

private theorem bv_and_bool32 (a b : Bool) :
    (if a then 1#32 else 0#32) &&& (if b then 1#32 else 0#32) =
      if a && b then 1#32 else 0#32 := by cases a <;> cases b <;> decide

private theorem sltu_range_eq (v : BitVec 32) (bound : Nat)
    (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v.toInt) (hv2 : v.toInt < 2 ^ 30) :
    (if (v + BitVec.ofNat 32 (bound - 1)).ult (BitVec.ofNat 32 (2 * bound - 1)) = true
      then (1#32 : BitVec 32) else 0#32) =
    if decide (-(bound : Int) < v.toInt ∧ v.toInt < (bound : Int)) then 1#32 else 0#32 := by
  have hiff := rv32_rangeCheck_iff v bound hb1 hb2 hv1 hv2
  by_cases h : -(bound : Int) < v.toInt ∧ v.toInt < (bound : Int)
  · simp [h, hiff.mpr h]
  · simp [h, show (v + BitVec.ofNat 32 (bound - 1)).ult (BitVec.ofNat 32 (2 * bound - 1)) ≠ true
      from fun ht => h (hiff.mp ht)]

private theorem int64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (Int64.ofNat n).toBitVec.toNat = n := by
  simp [Int64.ofNat, Int64.toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem pcStep_reloc {off k : Nat} (hoff : off < 4096) (hk : k ≤ 128) :
    (Int64.ofNat (off + k)).toBitVec.setWidth 32 = BitVec.ofNat 32 off + BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    int64_ofNat_toNat (by omega : off + k < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem pcAdd_reloc {off a b : Nat} (hoff : off < 4096) (hab : a + b ≤ 128) :
    Int64.ofBitVec (((Int64.ofNat (off + a)).toBitVec.setWidth 32 +
      BitVec.ofNat 32 b).zeroExtend 64) = Int64.ofNat (off + (a + b)) := by
  apply Int64.toBitVec.inj
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, int64_ofNat_toNat (by omega : off + (a + b) < 2 ^ 64)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    int64_ofNat_toNat (by omega : off + a < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

private def fetchSeq4 (base : BitVec 32) (n : Nat) : LeakTrace 32 :=
  (List.range n).map fun i => .fetch (base + BitVec.ofNat 32 (4 * i)) 4

private theorem dz3_chk_step_ct {subr : ByteArray} {base : BitVec 32} {off : Nat}
    {rx : Reg} {v bm1 tbm1 acc : BitVec 32} {s : MachineData 32} {tr : LeakTrace 32}
    (hbase : base.toNat < 4096) (hoff : off + 12 ≤ 128)
    (hchk : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + off))
      (dz3ChkStepBlock rx) = true)
    (hra : s.regs.get .ra = bm1) (hx26 : s.regs.get .x26 = tbm1)
    (hx15 : s.regs.get .x15 = acc) (hrx : s.regs.get rx = v) :
    let bit : BitVec 32 := if (v + bm1).ult tbm1 = true then 1#32 else 0#32
    let r' := (s.regs.set .x27 bit).set .x15 (acc &&& bit)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base)
      (· = ⟨⟨{ s with regs := r' }, Int64.ofNat (base.toNat + (off + 12))⟩,
        tr ++ [.fetch (base + BitVec.ofNat 32 off) 4,
               .fetch (base + BitVec.ofNat 32 (off + 4)) 4,
               .fetch (base + BitVec.ofNat 32 (off + 8)) 4]⟩)
      ⟨⟨s, Int64.ofNat (base.toNat + off)⟩, tr⟩ := by
  have hbit : ∀ b : BitVec 32, (s.regs.set .x27 b).get .x27 = b := fun _ => by
    cases s.regs
    rfl
  have hx26' : ∀ b : BitVec 32, (s.regs.set .x27 b).get .x26 = tbm1 := fun _ => by
    rw [← hx26]
    cases s.regs
    rfl
  have hx15' : ∀ b : BitVec 32, (s.regs.set .x27 b).get .x15 = acc := fun _ => by
    rw [← hx15]
    cases s.regs
    rfl
  have hset27 : ∀ a b : BitVec 32, (s.regs.set .x27 a).set .x27 b = s.regs.set .x27 b :=
    fun _ _ => by
      cases s.regs
      rfl
  refine straightLineBlock_sound (block := dz3ChkStepBlock rx) hchk ?_
  dsimp only [dz3ChkStepBlock, execStraightLineCT, execDecodedCT, execDecoded,
    Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
    Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [hrx, hra, hbit, hx26', hset27, hx15', hbit,
      pcAdd_reloc hbase (by omega : off + 4 ≤ 128),
      pcAdd_reloc hbase (by omega : (off + 4) + 4 ≤ 128),
      pcAdd_reloc hbase (by omega : (off + 4 + 4) + 4 ≤ 128),
      pcStep_reloc hbase (by omega : off ≤ 128),
      pcStep_reloc hbase (by omega : off + 4 ≤ 128),
      pcStep_reloc hbase (by omega : off + 4 + 4 ≤ 128),
      BitVec.ofNat_toNat]
  simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append,
    BitVec.setWidth_eq]

private theorem dz3_chk5_aux {subr : ByteArray} {base : BitVec 32} (bound : Nat)
    (hb : base.toNat < 4096) (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (v0 v1 v2 v3 v4 v5 : BitVec 32)
    (hv0 : -(2 ^ 30 : Int) ≤ v0.toInt ∧ v0.toInt < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v1.toInt ∧ v1.toInt < 2 ^ 30)
    (hv2 : -(2 ^ 30 : Int) ≤ v2.toInt ∧ v2.toInt < 2 ^ 30)
    (hv3 : -(2 ^ 30 : Int) ≤ v3.toInt ∧ v3.toInt < 2 ^ 30)
    (hv4 : -(2 ^ 30 : Int) ≤ v4.toInt ∧ v4.toInt < 2 ^ 30)
    (passIn : Bool) (s : MachineData 32)
    (hc0 : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + 0))
      (dz3ChkStepBlock .x9) = true)
    (hc1 : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + 12))
      (dz3ChkStepBlock .x10) = true)
    (hc2 : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + 24))
      (dz3ChkStepBlock .x11) = true)
    (hc3 : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + 36))
      (dz3ChkStepBlock .x12) = true)
    (hc4 : checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + 48))
      (dz3ChkStepBlock .x13) = true) :
    let pass5 : Bool := passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound)
    let r0 : RegFile 32 :=
      ⟨BitVec.ofNat 32 (bound - 1), s.regs.X2, s.regs.X3, s.regs.X4, s.regs.X5, s.regs.X6,
       s.regs.X7, s.regs.X8, v0, v1, v2, v3, v4, v5, (if passIn then 1#32 else 0#32),
       s.regs.X16, s.regs.X17, s.regs.X18, s.regs.X19, s.regs.X20, s.regs.X21, s.regs.X22,
       s.regs.X23, s.regs.X24, s.regs.X25, BitVec.ofNat 32 (2 * bound - 1), s.regs.X27,
       s.regs.X28, s.regs.X29, s.regs.X30, s.regs.X31⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base)
      (fun st => st.ms.pc = Int64.ofNat (base.toNat + 60) ∧
        st.ms.data.regs.X1 = BitVec.ofNat 32 (bound - 1) ∧
        st.ms.data.regs.X26 = BitVec.ofNat 32 (2 * bound - 1) ∧
        st.ms.data.regs.X14 = v5 ∧
        st.ms.data.regs.X15 = (if pass5 then 1#32 else 0#32) ∧
        st.ms.data.dmem = s.dmem ∧ st.leak = fetchSeq4 base 15)
      ⟨⟨{ s with regs := r0 }, Int64.ofNat base.toNat⟩, []⟩ := by
  let bm1 : BitVec 32 := BitVec.ofNat 32 (bound - 1)
  let tbm1 : BitVec 32 := BitVec.ofNat 32 (2 * bound - 1)
  refine eventually_bind (dz3_chk_step_ct hb (by decide) hc0 (bm1 := bm1) (tbm1 := tbm1)
    (acc := if passIn then 1#32 else 0#32) (v := v0) (tr := []) rfl rfl rfl rfl) fun _ h => ?_
  rw [h]
  refine eventually_bind (dz3_chk_step_ct hb (by decide) hc1 (bm1 := bm1) (tbm1 := tbm1)
    (v := v1) rfl rfl rfl rfl) fun _ h => ?_
  rw [h]
  refine eventually_bind (dz3_chk_step_ct hb (by decide) hc2 (bm1 := bm1) (tbm1 := tbm1)
    (v := v2) rfl rfl rfl rfl) fun _ h => ?_
  rw [h]
  refine eventually_bind (dz3_chk_step_ct hb (by decide) hc3 (bm1 := bm1) (tbm1 := tbm1)
    (v := v3) rfl rfl rfl rfl) fun _ h => ?_
  rw [h]
  refine eventually_mono (dz3_chk_step_ct hb (by decide) hc4 (bm1 := bm1) (tbm1 := tbm1)
    (v := v4) rfl rfl rfl rfl) fun _ h => ?_
  rw [h]
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, by simp [fetchSeq4, List.range_succ]⟩
  dsimp only [RegFile.set, RegFile.get, bm1, tbm1]
  rw [sltu_range_eq v0 bound hb1 hb2 hv0.1 hv0.2, bv_and_bool32,
      sltu_range_eq v1 bound hb1 hb2 hv1.1 hv1.2, bv_and_bool32,
      sltu_range_eq v2 bound hb1 hb2 hv2.1 hv2.2, bv_and_bool32,
      sltu_range_eq v3 bound hb1 hb2 hv3.1 hv3.2, bv_and_bool32,
      sltu_range_eq v4 bound hb1 hb2 hv4.1 hv4.2, bv_and_bool32]

/-- **`w5_dz3_4487_c{0,1,2}` 6-Lane Branchless Infinity-Norm Check CT Theorem:** -/
theorem w5_dz3_4487_chk6_ct (c : Lane3) (bound : Nat) (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (v0 v1 v2 v3 v4 v5 : BitVec 32)
    (hv0 : -(2 ^ 30 : Int) ≤ v0.toInt ∧ v0.toInt < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v1.toInt ∧ v1.toInt < 2 ^ 30)
    (hv2 : -(2 ^ 30 : Int) ≤ v2.toInt ∧ v2.toInt < 2 ^ 30)
    (hv3 : -(2 ^ 30 : Int) ≤ v3.toInt ∧ v3.toInt < 2 ^ 30)
    (hv4 : -(2 ^ 30 : Int) ≤ v4.toInt ∧ v4.toInt < 2 ^ 30)
    (hv5 : -(2 ^ 30 : Int) ≤ v5.toInt ∧ v5.toInt < 2 ^ 30)
    (passIn : Bool) (s : MachineData 32) :
    let base := (dz3Layout .v4487 c).chkTailPc + 8#32
    let passOut : Bool := passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound) &&
      decide (-(bound : Int) < v5.toInt ∧ v5.toInt < bound)
    let r0 : RegFile 32 :=
      ⟨BitVec.ofNat 32 (bound - 1), s.regs.X2, s.regs.X3, s.regs.X4, s.regs.X5, s.regs.X6,
       s.regs.X7, s.regs.X8, v0, v1, v2, v3, v4, v5, (if passIn then 1#32 else 0#32),
       s.regs.X16, s.regs.X17, s.regs.X18, s.regs.X19, s.regs.X20, s.regs.X21, s.regs.X22,
       s.regs.X23, s.regs.X24, s.regs.X25, BitVec.ofNat 32 (2 * bound - 1), s.regs.X27,
       s.regs.X28, s.regs.X29, s.regs.X30, s.regs.X31⟩
    ∃ L : LeakTrace 32, L.length = 18 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
          (bioImageTextBytes (dz3Img .v4487 c)) 0#32)
        (fun st => st.ms.pc = Int64.ofNat (base.toNat + 72) ∧
          st.ms.data.regs.X15 = (if passOut then 1#32 else 0#32) ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat base.toNat⟩, []⟩ := by
  let base := (dz3Layout .v4487 c).chkTailPc + 8#32
  have hb : base.toNat < 4096 ∧ base.toNat % 2 = 0 := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hfit : base.toNat + w5Dz3Batch6ChkCoreSubr.size < 2 ^ 32 := by
    rw [show w5Dz3Batch6ChkCoreSubr.size = 72 by decide]
    omega
  refine ⟨fetchSeq4 base 18, by simp [fetchSeq4],
    eventually_byteStepCT_subimage (w5_dz3_chkCore_subimages .v4487 c) ?_⟩
  refine eventually_bind (dz3_chk5_aux (subr := w5Dz3Batch6ChkCoreSubr) (base := base) bound hb.1
      hb1 hb2 v0 v1 v2 v3 v4 v5 hv0 hv1 hv2 hv3 hv4 passIn s
      (checkStraightLineBlock_reloc hfit hb.2 0 (dz3ChkStepBlock .x9) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 12 (dz3ChkStepBlock .x10) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 24 (dz3ChkStepBlock .x11) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 36 (dz3ChkStepBlock .x12) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 48 (dz3ChkStepBlock .x13) (by decide) (by decide)))
      ?_
  rintro ⟨⟨d5, _⟩, tr5⟩ ⟨rfl, hx1, hx26, hx14, hx15, hdm, rfl⟩
  dsimp only at hx1 hx26 hx14 hx15 hdm
  refine eventually_mono (dz3_chk_step_ct hb.1 (by decide)
    (checkStraightLineBlock_reloc hfit hb.2 60 (dz3ChkStepBlock .x14) (by decide) (by decide))
    hx1 hx26 hx15 hx14) fun _ h => ?_
  rw [h]
  refine ⟨rfl, ?_, hdm, by simp [fetchSeq4, List.range_succ, base]⟩
  dsimp only [RegFile.set, RegFile.get]
  rw [sltu_range_eq v5 bound hb1 hb2 hv5.1 hv5.2, bv_and_bool32]

/-- **`w5_dz3_65_c{0,1,2}` 5-Lane Branchless Infinity-Norm Check CT Theorem:** -/
theorem w5_dz3_65_chk5_ct (c : Lane3) (bound : Nat) (hb1 : 0 < bound) (hb2 : bound < 2 ^ 30)
    (v0 v1 v2 v3 v4 : BitVec 32)
    (hv0 : -(2 ^ 30 : Int) ≤ v0.toInt ∧ v0.toInt < 2 ^ 30)
    (hv1 : -(2 ^ 30 : Int) ≤ v1.toInt ∧ v1.toInt < 2 ^ 30)
    (hv2 : -(2 ^ 30 : Int) ≤ v2.toInt ∧ v2.toInt < 2 ^ 30)
    (hv3 : -(2 ^ 30 : Int) ≤ v3.toInt ∧ v3.toInt < 2 ^ 30)
    (hv4 : -(2 ^ 30 : Int) ≤ v4.toInt ∧ v4.toInt < 2 ^ 30)
    (passIn : Bool) (s : MachineData 32) :
    let base := (dz3Layout .v65 c).chkTailPc + 8#32
    let passOut : Bool := passIn &&
      decide (-(bound : Int) < v0.toInt ∧ v0.toInt < bound) &&
      decide (-(bound : Int) < v1.toInt ∧ v1.toInt < bound) &&
      decide (-(bound : Int) < v2.toInt ∧ v2.toInt < bound) &&
      decide (-(bound : Int) < v3.toInt ∧ v3.toInt < bound) &&
      decide (-(bound : Int) < v4.toInt ∧ v4.toInt < bound)
    let r0 : RegFile 32 :=
      ⟨BitVec.ofNat 32 (bound - 1), s.regs.X2, s.regs.X3, s.regs.X4, s.regs.X5, s.regs.X6,
       s.regs.X7, s.regs.X8, v0, v1, v2, v3, v4, s.regs.X14, (if passIn then 1#32 else 0#32),
       s.regs.X16, s.regs.X17, s.regs.X18, s.regs.X19, s.regs.X20, s.regs.X21, s.regs.X22,
       s.regs.X23, s.regs.X24, s.regs.X25, BitVec.ofNat 32 (2 * bound - 1), s.regs.X27,
       s.regs.X28, s.regs.X29, s.regs.X30, s.regs.X31⟩
    ∃ L : LeakTrace 32, L.length = 15 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
          (bioImageTextBytes (dz3Img .v65 c)) 0#32)
        (fun st => st.ms.pc = Int64.ofNat (base.toNat + 60) ∧
          st.ms.data.regs.X15 = (if passOut then 1#32 else 0#32) ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat base.toNat⟩, []⟩ := by
  let base := (dz3Layout .v65 c).chkTailPc + 8#32
  have hb : base.toNat < 4096 ∧ base.toNat % 2 = 0 := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hfit : base.toNat + w5Dz3Batch5ChkCoreSubr.size < 2 ^ 32 := by
    rw [show w5Dz3Batch5ChkCoreSubr.size = 60 by decide]
    omega
  refine ⟨fetchSeq4 base 15, by simp [fetchSeq4],
    eventually_byteStepCT_subimage (w5_dz3_chkCore_subimages .v65 c) ?_⟩
  exact eventually_mono (dz3_chk5_aux (subr := w5Dz3Batch5ChkCoreSubr) (base := base) bound hb.1
      hb1 hb2 v0 v1 v2 v3 v4 s.regs.X14 hv0 hv1 hv2 hv3 hv4 passIn s
      (checkStraightLineBlock_reloc hfit hb.2 0 (dz3ChkStepBlock .x9) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 12 (dz3ChkStepBlock .x10) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 24 (dz3ChkStepBlock .x11) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 36 (dz3ChkStepBlock .x12) (by decide) (by decide))
      (checkStraightLineBlock_reloc hfit hb.2 48 (dz3ChkStepBlock .x13) (by decide) (by decide)))
    fun _ ⟨h1, _, _, _, h5, h6, h7⟩ => ⟨h1, h5, h6, h7⟩

/-! ## 3. `w5_{fnt257,ntt769}_fused` Shared Kronecker GS-L6 Unsigned-Plantard CT Kernel -/

/-- Exact 42-byte shared GS L6 butterfly + unsigned Plantard tail (`0x00b8..0x00e2`). -/
def w5FusedGsL6Subr : ByteArray := ByteArray.mk #[
  0x33, 0x05, 0x76, 0x00, 0xb3, 0x83, 0xc3, 0x40, 0xb3, 0x83, 0xa3, 0x01, 0xb3, 0x83, 0xe3, 0x02,
  0x33, 0xb6, 0xb3, 0x03, 0xb3, 0x85, 0x66, 0x00, 0x33, 0x03, 0xd3, 0x40, 0x33, 0x03, 0xa3, 0x01,
  0x33, 0x03, 0xe3, 0x02, 0xb3, 0x36, 0xb3, 0x03, 0x82, 0x80 ]

theorem w5_fused_gsL6_subimage (v : FusedKronVariant) :
    SubImageAt (bioImageTextBytes (fusedKronImg v)) w5FusedGsL6Subr 0#32 0x00b8#32 := by
  cases v <;> exact subImageAt_of_checkBio (by decide +kernel)

private def w5FusedGsL6Block : List (Nat × Instr) :=
  [ (4, ⟨.ADD .a0 .a2 .t2⟩), (4, ⟨.SUB .t2 .t2 .a2⟩), (4, ⟨.ADD .t2 .t2 .x26⟩),
    (4, ⟨.MUL .t2 .t2 .a4⟩), (4, ⟨.MULHU .a2 .t2 .x27⟩),
    (4, ⟨.ADD .a1 .a3 .t1⟩), (4, ⟨.SUB .t1 .t1 .a3⟩), (4, ⟨.ADD .t1 .t1 .x26⟩),
    (4, ⟨.MUL .t1 .t1 .a4⟩), (4, ⟨.MULHU .a3 .t1 .x27⟩) ]

/-- **`w5_{fnt257,ntt769}_fused` Shared Kronecker GS L6 Butterfly CT Theorem (`CtProfile.bao1x`):**
-/
theorem w5_fused_gsL6_ct_correct (v : FusedKronVariant)
    (a2 a3 t1 t2 zu bias q ra : BitVec 32) (s : MachineData 32) :
    let r0 : RegFile 32 :=
      ⟨ra, s.regs.X2, s.regs.X3, s.regs.X4, s.regs.X5, t1, t2, s.regs.X8, s.regs.X9,
       s.regs.X10, s.regs.X11, a2, a3, zu, s.regs.X15, s.regs.X16, s.regs.X17, s.regs.X18,
       s.regs.X19, s.regs.X20, s.regs.X21, s.regs.X22, s.regs.X23, s.regs.X24, s.regs.X25,
       bias, q, s.regs.X28, s.regs.X29, s.regs.X30, s.regs.X31⟩
    let d0 := t2 - a2 + bias
    let d1 := t1 - a3 + bias
    ∃ L : LeakTrace 32, L.length = 12 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
          (bioImageTextBytes (fusedKronImg v)) 0#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X10 = a2 + t2 ∧
          st.ms.data.regs.X11 = a3 + t1 ∧
          st.ms.data.regs.X12 = rvMulhu (d0 * zu) q ∧
          st.ms.data.regs.X13 = rvMulhu (d1 * zu) q ∧
          st.ms.data.regs.X12.toNat = plantardU q.toNat d0.toNat zu.toNat ∧
          st.ms.data.regs.X13.toNat = plantardU q.toNat d1.toNat zu.toNat ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat 0x00b8⟩, []⟩ := by
  let trMid : LeakTrace 32 := fetchSeq4 0x00b8#32 10
  let L : LeakTrace 32 := trMid ++ [.fetch 0x00e0#32 2, .jalr (ra &&& ~~~1#32)]
  refine ⟨L, by simp [L, trMid, fetchSeq4],
    eventually_byteStepCT_subimage (w5_fused_gsL6_subimage v) ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let d0 := t2 - a2 + bias
  let d1 := t1 - a3 + bias
  let rMid : RegFile 32 :=
    ⟨ra, x2, x3, x4, x5, d1 * zu, d0 * zu, x8, x9, a2 + t2, a3 + t1,
     rvMulhu (d0 * zu) q, rvMulhu (d1 * zu) q, zu, x15, x16, x17, x18, x19, x20, x21, x22,
     x23, x24, x25, bias, q, x28, x29, x30, x31⟩
  let rInit : RegFile 32 :=
    ⟨ra, x2, x3, x4, x5, t1, t2, x8, x9, x10, x11, a2, a3, zu, x15, x16, x17,
     x18, x19, x20, x21, x22, x23, x24, x25, bias, q, x28, x29, x30, x31⟩
  have hblk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w5FusedGsL6Subr 0x00b8#32)
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat 0x00e0⟩, trMid⟩)
      ⟨⟨{ regs := rInit, dmem := dm, csrs := csrs }, Int64.ofNat 0x00b8⟩, []⟩ := by
    refine straightLineBlock_sound (block := w5FusedGsL6Block)
      (by decide : checkStraightLineBlock Config.rv32imc w5FusedGsL6Subr 0x00b8#32
        (Int64.ofNat 0x00b8) w5FusedGsL6Block = true) ?_
    dsimp only [w5FusedGsL6Block, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
      List.cons_append, List.nil_append, rInit, rMid, trMid, fetchSeq4, d0, d1, rvMulhu]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine eventually_bind hblk ?_
  rintro _ rfl
  refine step_jalr_ret_ct (by decide : fetchDecode Config.rv32imc w5FusedGsL6Subr 0x00b8#32
      (Int64.ofNat 0x00e0) = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    ⟨rfl, rfl, rfl, rfl, rfl, rv32_plantardU_eq_math d0 zu q, rv32_plantardU_eq_math d1 zu q, rfl,
      rfl⟩

/-! ## 4. Reusable `BioIsa.Clean` `CoreIoExec` Step Engine -/

/-- Decoded `NoGpioAccess` checker for 3-BIO ML-DSA instructions. -/
def decodedNoGpio3Bio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

theorem noGpioAccess_of_decoded3Bio {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decodedNoGpio3Bio d = true) : NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold decodedNoGpio3Bio at hng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
  refine ⟨Or.inl ⟨hng.1.1, hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    have h2 := hng.2
    rw [hrd] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

private theorem reg_beq_false3 {r₁ r₂ : Reg} (h : r₁ ≠ r₂) : (r₁ == r₂) = false := by
  cases r₁ <;> cases r₂ <;> first | rfl | exact absurd rfl h

private theorem reg_lt16_props (c : BioCoreState) (sh : BioSharedState) (e : BioCoreEnv)
    (r : Reg) (hr : r.toNat < 16) :
    fifoMaskOfReg r = 0#4 ∧ (r == .x30) = false ∧ checkWriteBlock sh e r = none ∧
    (r ≠ .x0 → ∀ v, applyDeviceWrite c sh r v = ({ c with regs := c.regs.set r v }, sh)) := by
  cases r with
  | x0 => exact ⟨rfl, rfl, rfl, fun h => absurd rfl h⟩
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | _ => exact absurd hr (by decide)

private theorem checkArchReadBlock_none3 {c : BioCoreState} {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) (hev : archEventRd op = false) :
    checkArchReadBlock c sh op = none := by
      unfold checkArchReadBlock
      rw [hfm, hev]
      rfl

private theorem popMaskedFifos_zero3 {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) : popMaskedFifos sh (archFifoRdMask op) = sh := by
  rw [hfm]
  cases sh
  rfl

private theorem mem_loadInt_empty3 (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEff_reqR3 (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh (Kraken.require_access .require_read_access a b ok) =
      evalBioEffects cid sh (ok ()) := by
        dsimp only [Kraken.require_access]
        split <;> rfl

private theorem evalBioEff_reqW3 (cid : CoreId) (sh : BioSharedState)
    (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid sh (Kraken.require_access .require_write_access a b ok) =
      evalBioEffects cid sh (ok ()) := by
        dsimp only [Kraken.require_access]
        split <;> rfl

private theorem pc_next_back3 (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega

/-- Construct a 1-step `CoreIoExec` from any `.stepped` `stepCore` transition. -/
theorem coreIoExec_of_stepped {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {d : DecodedBioInstr} {ops : List BioIoOp} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decodedNoGpio3Bio d = true)
    (hstep : stepCore cid c sh { quantum := false, clkCount := clk } = (c', sh', .stepped))
    (hcomm : SharedCommStateEq sh' (applyBioIoOps sh ops))
    (hgp : sh'.gpio = sh.gpio)
    (hoim : ∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh.imems.get o) :
    CoreIoExec cid c sh [clk] c' sh' ops [c.pc] :=
  CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decoded3Bio hnt hnp hdec hng))
    hcomm hgp hoim

/-- Generic 1-step `CoreIoExec` for any pure local RV32IMC instruction (no mem/FIFO/ev/GPIO). -/
theorem coreIoExec_pure_noMem {cid : CoreId} {c c' : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hstep : ∀ e : BioCoreEnv, stepCoreCleanOp cid c sh e d.instr.op d.size = (c', sh, .stepped)) :
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] :=
  coreIoExec_of_stepped clk hnt hnp hdec hng
    (by rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep _])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Generic 1-step `CoreIoExec` for local IMEM `LW rd, imm(rs1)` (`a < 0x1000`, aligned). -/
theorem coreIoExec_lw_local {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .LW rd ⟨rs1, imm⟩)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4))
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro a v nextPc
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ⟨ha1, ha2⟩ := haddr
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact ha1
  have hroute : routeAddr sh.filter a = .localRam (BitVec.ofNat 10 (a.toNat / 4)) := by
    unfold routeAddr
    dsimp only
    rw [show ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 by wnf_omega,
      show ((a &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (a.toNat / 4) by wnf_omega]
    rfl
  have hp1 := reg_lt16_props c sh e rs1 hrs1
  have hpd := reg_lt16_props c sh e rd hrd16
  have hfm : archFifoRdMask (.LW rd ⟨rs1, imm⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hp1.1]
    rfl
  have hev : archEventRd (.LW rd ⟨rs1, imm⟩) = false := by
    unfold archEventRd opSrcRegs
    simp [hp1.2.1]
  have hr1 : (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
    simp [archEvalRegs, opSrcRegs, show ¬rs1.toNat ≥ 16 by omega, BioRegs.toRegFile_get_lt16 _ hrs1]
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : MemExpr.eval ⟨rs1, imm⟩ (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩))
      ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
       Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
    unfold MemExpr.eval
    rw [hr1]
    rfl
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none3 hfm hev, popMaskedFifos_zero3 hfm]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load, Config.bits,
    Xlen.bits, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
  rw [hme, haAl, reg_beq_false3 hrd0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEff_reqR3, mem_loadInt_empty3,
    evalBioEffects, show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    ofBytes_toBytes_32, bioReadWord32, hroute, MachineData.setReg, RegFile.get_set_same _ hrd0,
    Option.map, hpd.2.2.1, hpd.2.2.2 hrd0, pc_next_back3, BitVec.setWidth_eq, BitVec.signExtend_eq]
  rfl

/-- Generic 1-step `CoreIoExec` for local IMEM `SW rs2, imm(rs1)` (`a < 0x1000`, aligned). -/
theorem coreIoExec_sw_local {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 rs2 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .SW rs2 ⟨rs1, imm⟩)
    (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let widx := BitVec.ofNat 10 (a.toNat / 4)
    let im' := (sh.imems.get cid).writeWord widx (c.regs.get rs2)
    let sh' := { sh with imems := sh.imems.set cid im' }
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [] [c.pc] := by
  intro a widx im' sh' nextPc
  have ⟨ha1, ha2⟩ := haddr
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact ha1
  have hroute : routeAddr sh.filter a = .localRam widx := by
    unfold routeAddr
    dsimp only
    rw [show ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 by wnf_omega,
      show ((a &&& ~~~3#32).extractLsb' 2 10) = widx by dsimp only [widx]; wnf_omega]
    rfl
  have hwm : bioWriteMasked cid sh a (c.regs.get rs2) 0b1111#4 = sh' := by
    have hmerge : ∀ old v : BitVec 32, mergeWordMask old v 0b1111#4 = v := fun _ _ => by
      unfold mergeWordMask
      simp only [show (0b1111#4 : BitVec 4).getLsbD 0 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 1 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 2 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
      wnf_bv
    unfold bioWriteMasked
    rw [hroute]
    dsimp only [sh', im']
    unfold WordMem.writeMasked
    rw [hmerge]
    rfl
  have hp1 := reg_lt16_props c sh { quantum := false, clkCount := clk } rs1 hrs1
  have hp2 := reg_lt16_props c sh { quantum := false, clkCount := clk } rs2 hrs2
  have hfm : archFifoRdMask (.SW rs2 ⟨rs1, imm⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [hp1.1, hp2.1]
    rfl
  have hev : archEventRd (.SW rs2 ⟨rs1, imm⟩) = false := by
    unfold archEventRd opSrcRegs
    simp [hp1.2.1, hp2.2.1]
  have hsc : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := nextPc }, sh', .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hr1 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.SW rs2 ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
      simp [archEvalRegs, opSrcRegs, show ¬rs1.toNat ≥ 16 by omega,
        show ¬rs2.toNat ≥ 16 by omega, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.SW rs2 ⟨rs1, imm⟩)).get rs2 = c.regs.get rs2 := by
      simp [archEvalRegs, opSrcRegs, show ¬rs1.toNat ≥ 16 by omega,
        show ¬rs2.toNat ≥ 16 by omega, BioRegs.toRegFile_get_lt16 _ hrs2]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hme : MemExpr.eval ⟨rs1, imm⟩
        (archEvalRegs cid c sh { quantum := false, clkCount := clk } (.SW rs2 ⟨rs1, imm⟩))
        ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
         Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
      unfold MemExpr.eval
      rw [hr1]
      rfl
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none3 hfm hev, popMaskedFifos_zero3 hfm]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.store, Config.bits,
      Xlen.bits, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hme, hr2, haAl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEff_reqW3, mem_loadInt_empty3,
      evalBioEffects, Int.toBytes_length, show (4 == 1) = false from rfl,
      show (4 == 2) = false from rfl, ofBytes_toBytes_32, bioWriteWord32, BitVec.setWidth_eq,
      hwm, pc_next_back3]
    rfl
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hsc
    (sharedCommStateEq_refl _) rfl (fun o ho => Vec4.get_set_of_ne _ ho.symm _)

/-- Generic 1-step `CoreIoExec` for illegal-instruction trap (`.word 0` or `.hword 0; .hword 1`). -/
theorem coreIoExec_trap {cid : CoreId} {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none) :
    CoreIoExec cid c sh [clk] { c with trapped := true } sh [] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with trapped := true }, sh, .trapped) := by
    unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by
      have hdec' : bioDecode (bioFetchHalf cid { sh with gpio := g } (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid { sh with gpio := g } (c.pc &&& ~~~1#32)) = none := hdec
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hdec'])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

private theorem stepCore_evWrite_aux {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg} (e : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 rs ∨ d.instr.op = .ADDI rd rs (.int64 0))
    (hrd0 : rd ≠ .x0) (hcw : checkWriteBlock sh e rd = none) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let (c', sh') := applyDeviceWrite c sh rd (c.regs.get rs)
    stepCore cid c sh e = ({ c' with pc := nextPc }, sh', .stepped) := by
  have hge : ¬ rs.toNat ≥ 16 := by omega
  have hps := reg_lt16_props c sh e rs hrs
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf]
  rcases hop with hop | hop <;>
  · have hfm : archFifoRdMask d.instr.op = 0#4 := by
      rw [hop]
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [hps.1]
      rfl
    have hev : archEventRd d.instr.op = false := by
      rw [hop]
      unfold archEventRd opSrcRegs
      simp [hps.2.1, show (Reg.x0 == Reg.x30) = false from rfl]
    have hrsV : (archEvalRegs cid c sh e d.instr.op).get rs = c.regs.get rs := by
      rw [hop]
      simp [archEvalRegs, opSrcRegs, hge, BioRegs.toRegFile_get_lt16 _ hrs]
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none3 hfm hev, popMaskedFifos_zero3 hfm]
    rw [hop] at hrsV ⊢
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp, MachineData.setReg]
    rw [hrsV, reg_beq_false3 hrd0]
    simp only [RegFile.get_x0, show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide,
      BitVec.zero_add, BitVec.add_zero, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ hrd0, Option.map, hcw, pc_next_back3]

/-- Generic 1-step `CoreIoExec` for event mask write `c.mv x27, rs` / `addi x27, rs, 0`. -/
theorem coreIoExec_evMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs ∨ d.instr.op = .ADDI .x27 rs (.int64 0))
    (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs } sh [] [c.pc] :=
  coreIoExec_of_stepped clk hnt hnp hdec hng
    (stepCore_evWrite_aux _ hnt hnp hdec hwf hop (by decide) rfl hrs)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Generic 1-step `CoreIoExec` for event set `c.mv x28, rs` / `addi x28, rs, 0`. -/
theorem coreIoExec_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs ∨ d.instr.op = .ADDI .x28 rs (.int64 0))
    (hrs : rs.toNat < 16) :
    let m24 := (c.regs.get rs).extractLsb' 0 24
    let sh' := { sh with eventBits := sh.eventBits ||| m24 }
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [.evSet m24] [c.pc] :=
  coreIoExec_of_stepped clk hnt hnp hdec hng
    (stepCore_evWrite_aux _ hnt hnp hdec hwf hop (by decide) rfl hrs)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Generic 1-step `CoreIoExec` for event clear `c.mv x29, rs` (`rs < 16`). -/
theorem coreIoExec_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD .x29 .x0 rs) (hrs : rs.toNat < 16) :
    let m24 := (c.regs.get rs).extractLsb' 0 24
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~m24 }
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [.evClr m24] [c.pc] :=
  coreIoExec_of_stepped clk hnt hnp hdec hng
    (stepCore_evWrite_aux _ hnt hnp hdec hwf (.inl hop) (by decide) rfl hrs)
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Generic 1-step `CoreIoExec` for event wait `c.mv rd, x30`. -/
theorem coreIoExec_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio3Bio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hfire : (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  intro nextPc
  have hpd := reg_lt16_props c sh { quantum := false, clkCount := clk } rd hrd16
  have hsc : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show archEventRd (.ADD rd .x0 .x30) = true from rfl]
      simp [firstEmptyFifo, beq_false_of_ne hfire]
    unfold stepCoreCleanOp
    rw [hrb, popMaskedFifos_zero3 (by rfl)]
    dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
      opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    have hr2 : (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
      simp [archEvalRegs, opSrcRegs, readBioReg, Reg.toNat, RegFile.get_set_same]
    rw [show (archEvalRegs cid c sh _ _).get .x0 = 0#32 from rfl, hr2, reg_beq_false3 hrd0]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, RegFile.get_set_same _ hrd0,
      Option.map, hpd.2.2.1, hpd.2.2.2 hrd0, pc_next_back3]
    rfl
  exact coreIoExec_of_stepped clk hnt hnp hdec hng hsc
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Writing a stack word `widx ≥ (imemWordsOfImage img).length` preserves `ImemMatchesImage`. -/
theorem imemMatchesImage_writeWord_ge {img : BioCryptoImage} {im : Imem}
    (h : ImemMatchesImage im img) {widx : Nat}
    (hlo : (imemWordsOfImage img).length ≤ widx) (hhi : widx < 1024) (v : BitVec 32) :
    ImemMatchesImage (im.writeWord (BitVec.ofNat 10 widx) v) img := fun i hi => by
  rw [WordMem.readWord_writeWord_ne _ (fun heq => by
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hn
    omega) v]
  exact h i hi

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
