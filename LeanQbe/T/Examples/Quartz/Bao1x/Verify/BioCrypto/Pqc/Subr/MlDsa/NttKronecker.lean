/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.PqcMath
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA `q = 8380417` NTT/INTT & Kronecker `FNT-257`/`NTT-769` Subroutines
(`BioCrypto.Pqc.Subr.MlDsa.NttKronecker`)

Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) and functional correctness proofs
(`<= std3`, `0` sorry) for the shared ML-DSA arithmetic kernels across 61 Baochip-1x BIO ML-DSA
binaries (`51` `q = 8380417` NTT/INTT binaries + `10` Kronecker `FNT-257`/`NTT-769` binaries):
1. Exact RV32IM+Zmmul arithmetic bridges (`rvMulhu_toNat`, `rvMulh_toInt`, `rv32_montMul_eq_math`,
   `rv32_plantardU_eq_math`) to `MlDsaFieldNttMath` and `MlKemPlantardMath`.
2. Resident/3-bio ML-DSA radix-4 CT/GS & Montgomery reduction (`residentMontRedOneSubr`,
   `residentR4Ct3Subr`, `residentR4Gs3Subr`) transferred into all 7 `resident_1bio_v6_c{0..3}` +
   `lane3_v5_c{0..2}` binaries via `SubImageAt`.
3. Shared 44-binary ML-DSA `q = 8380417` radix-4 CT & GS butterflies (`mldsaR4CtSubr`,
   `mldsaR4GsSubr`) transferred across all 44 `w7_{ver,rm,u}` binaries via `SubImageAt`.
4. Kronecker `FNT-257` (`sh = 18`) & `NTT-769` (`sh = 21`) SWAR Unsigned Plantard
   (`swarUplantSubr`) and fused basecase+L6 kernels (`fnt257KmulL6Subr`, `ntt769KmulL6Subr`)
   connected to `kronecker_fnt257_basecase_exact` and `kronecker_ntt769_basecase_exact`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Exact RV32IM+Zmmul Bridges to `MlDsaFieldNttMath` & `MlKemPlantardMath` -/

/-- Exact unsigned high-word product semantics of RV32IM `MULHU`. -/
theorem rvMulhu_toNat (a b : BitVec 32) :
    (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have hm := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    omega
  unfold rvMulhu
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hprod,
    Nat.mod_eq_of_lt (by omega : (a.toNat * b.toNat) / 2 ^ 32 < 2 ^ 32)]

/-- Exact signed high-word product semantics of RV32IM `MULH`:
`(rvMulh a b).toInt = (a.toInt * b.toInt) / 2^32` (Euclidean floor division). -/
theorem rvMulh_toInt (a b : BitVec 32) :
    (rvMulh a b).toInt = (a.toInt * b.toInt) / 2 ^ 32 := by
  have ha : -(2 ^ 31 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 31 :=
    ⟨BitVec.le_toInt a, BitVec.toInt_lt⟩
  have hb : -(2 ^ 31 : Int) ≤ b.toInt ∧ b.toInt < 2 ^ 31 :=
    ⟨BitVec.le_toInt b, BitVec.toInt_lt⟩
  have hprod : -(2 ^ 62 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 62 := by
    have hax : a.toInt.natAbs ≤ 2 ^ 31 := by omega
    have hbx : b.toInt.natAbs ≤ 2 ^ 31 := by omega
    have hm := Nat.mul_le_mul hax hbx
    rw [← Int.natAbs_mul] at hm
    omega
  let p64 : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hp64_int : p64.toInt = a.toInt * b.toInt := by
    dsimp only [p64]
    have ha64 : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend, Nat.min_eq_right (by decide : 32 ≤ 64)]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hb64 : (b.signExtend 64).toInt = b.toInt := by
      rw [BitVec.toInt_signExtend, Nat.min_eq_right (by decide : 32 ≤ 64)]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_mul, ha64, hb64]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp64_nat : (p64.toNat : Int) =
      if 0 ≤ a.toInt * b.toInt then a.toInt * b.toInt else a.toInt * b.toInt + 2 ^ 64 := by
    rw [← hp64_int, BitVec.toInt_eq_toNat_cond]
    have hlt := p64.isLt
    split <;> omega
  have hhi_nat : (rvMulh a b).toNat = p64.toNat / 2 ^ 32 := by
    unfold rvMulh
    change (p64.extractLsb' 32 32).toNat = p64.toNat / 2 ^ 32
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hlt := p64.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_cond, hhi_nat]
  have hq : ((p64.toNat / 2 ^ 32 : Nat) : Int) = (p64.toNat : Int) / 2 ^ 32 := by
    rw [Int.natCast_ediv]; rfl
  rw [hq, hp64_nat]
  split <;> split <;> omega

/-- Exact RV32IM 4-instruction signed Dilithium Montgomery product (`mulh; mul; mulh; sub`):
matches `MlDsaFieldNttMath.montMul` bit-for-bit on ALL valid ML-DSA butterfly inputs! -/
def rv32MontMul (a z : BitVec 32) : BitVec 32 :=
  rvMulh a z - rvMulh (a * (z * 58728449#32)) 8380417#32

theorem rv32MontMul_eq_math (a z : BitVec 32)
    (hlo : -(2 ^ 31 * (mldsaQ : Int)) < a.toInt * z.toInt)
    (hhi : a.toInt * z.toInt < 2 ^ 31 * (mldsaQ : Int)) :
    (rv32MontMul a z).toInt = montMul a.toInt z.toInt ∧
    (rv32MontMul a z).toInt % mldsaQ = (a.toInt * z.toInt * mldsaInvPow32) % mldsaQ ∧
    -(mldsaQ : Int) < (rv32MontMul a z).toInt ∧ (rv32MontMul a z).toInt < mldsaQ := by
  let t : BitVec 32 := a * (z * 58728449#32)
  have ht_eq : t.toInt = s32 (a.toInt * z.toInt * mldsaQInv32) := by
    have ht_bnd : -(2 ^ 31 : Int) ≤ t.toInt ∧ t.toInt < 2 ^ 31 :=
      ⟨BitVec.le_toInt t, BitVec.toInt_lt⟩
    have hbmod_mod : ∀ x : Int, x.bmod (2 ^ 32) % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by
      intro x
      rw [Int.bmod_def, show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) by decide]
      split
      · exact Int.emod_emod _ _
      · rw [Int.sub_eq_add_neg, show -(2 ^ 32 : Int) = (2 ^ 32 : Int) * (-1) by decide,
          Int.add_mul_emod_self_left, Int.emod_emod]
    have ht_mod : t.toInt % 2 ^ 32 = (a.toInt * z.toInt * mldsaQInv32) % 2 ^ 32 := by
      dsimp only [t, mldsaQInv32]
      rw [BitVec.toInt_mul, BitVec.toInt_mul, hbmod_mod, Int.mul_emod, hbmod_mod,
        show (58728449#32 : BitVec 32).toInt = (58728449 : Nat) by decide, ← Int.mul_emod,
        Int.mul_assoc]
    have hs_bnd := s32_bounds (a.toInt * z.toInt * mldsaQInv32)
    have hs_mod := s32_emod (a.toInt * z.toInt * mldsaQInv32)
    have hdiff : (t.toInt - s32 (a.toInt * z.toInt * mldsaQInv32)) % 2 ^ 32 = 0 := by
      rw [Int.sub_emod, ht_mod, hs_mod, Int.sub_self, Int.zero_emod]
    omega
  have h1 := rvMulh_toInt a z
  have h2 := rvMulh_toInt t 8380417#32
  have hq32 : (8380417#32 : BitVec 32).toInt = mldsaQ := by decide
  rw [hq32, ht_eq] at h2
  have hdiv := montReduce_exact_div (a.toInt * z.toInt)
  have hsub_eq : (rvMulh a z).toInt - (rvMulh t 8380417#32).toInt = montMul a.toInt z.toInt := by
    unfold montMul
    rw [h1, h2]
    have hdm1 := Int.mul_ediv_add_emod (a.toInt * z.toInt) (2 ^ 32)
    have hdm2 := Int.mul_ediv_add_emod
      (s32 (a.toInt * z.toInt * mldsaQInv32) * (mldsaQ : Int)) (2 ^ 32)
    have hr1 : 0 ≤ (a.toInt * z.toInt) % 2 ^ 32 ∧ (a.toInt * z.toInt) % 2 ^ 32 < 2 ^ 32 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr2 : 0 ≤ (s32 (a.toInt * z.toInt * mldsaQInv32) * (mldsaQ : Int)) % 2 ^ 32 ∧
        (s32 (a.toInt * z.toInt * mldsaQInv32) * (mldsaQ : Int)) % 2 ^ 32 < 2 ^ 32 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    omega
  have hbnd := montReduce_abs_lt (a.toInt * z.toInt) hlo hhi
  have hcongr := (montReduce_congr (a.toInt * z.toInt)).2
  have hres : (rv32MontMul a z).toInt = montMul a.toInt z.toInt := by
    unfold rv32MontMul
    rw [BitVec.toInt_sub, show (rvMulh a z).toInt - (rvMulh t 8380417#32).toInt =
      montMul a.toInt z.toInt from hsub_eq]
    unfold montMul at hbnd ⊢
    dsimp only [mldsaQ] at hbnd
    exact Int.bmod_eq_of_le (by omega) (by omega)
  exact ⟨hres, hres ▸ hcongr, hres ▸ hbnd.1, hres ▸ hbnd.2⟩

/-- Exact RV32IM Unsigned Plantard bridge (`mul; mulhu` = `MlKemPlantardMath.plantardU`):
used by BOTH Kronecker `FNT-257` (`q = 257`) and `NTT-769` (`q = 769`)! -/
theorem rv32_plantardU_eq_math (a zu q : BitVec 32) :
    (rvMulhu (a * zu) q).toNat = plantardU q.toNat a.toNat zu.toNat := by
  rw [rvMulhu_toNat, BitVec.toNat_mul]
  rfl

/-- Position-independent relocation for `fetchDecode`: any instruction fetched at offset `off`
with `base = 0#32` fetches identically at `base + off` for ANY even `base` fitting in 32 bits! -/
theorem fetchDecode_reloc {subr : ByteArray} {base : BitVec 32} {off sz : Nat} {ins : Instr}
    (hfit : base.toNat + subr.size ≤ 2 ^ 32) (heven : base.toNat % 2 = 0)
    (hoff64 : off < 2 ^ 32)
    (h0 : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = some (sz, ins)) :
    fetchDecode Config.rv32imc subr base (Int64.ofNat (base.toNat + off)) = some (sz, ins) := by
  have hpc0 : (Int64.ofNat off).toUInt64.toNat = off := by
    have : off < 2 ^ 64 := by omega
    simp [Int64.ofNat, UInt64.toNat, Nat.mod_eq_of_lt this]
  unfold fetchDecode at h0 ⊢
  by_cases hin0 : pcInImage 0#32 subr.size (Int64.ofNat off)
  · simp only [hin0, ↓reduceIte] at h0
    have hoffLt : off < subr.size := by
      have := hin0.2.2; rw [hpc0] at this; simpa using this
    have hpcB : (Int64.ofNat (base.toNat + off)).toUInt64.toNat = base.toNat + off := by
      have : base.toNat + off < 2 ^ 64 := by omega
      simp [Int64.ofNat, UInt64.toNat, Nat.mod_eq_of_lt this]
    have hinB : pcInImage base subr.size (Int64.ofNat (base.toNat + off)) :=
      ⟨hfit, by omega, by omega⟩
    simp only [hinB, ↓reduceIte]
    have hsub : (Int64.ofNat (base.toNat + off)).toUInt64.toNat - base.toNat =
        (Int64.ofNat off).toUInt64.toNat - (0#32).toNat := by
      rw [hpcB, hpc0]; simp
    have hal : (Int64.ofNat (base.toNat + off)).toUInt64.toNat % Config.rv32imc.ialign = 0 ↔
        (Int64.ofNat off).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
      rw [hpcB, hpc0]; simp [Config.ialign]; omega
    simp only [hal, hsub]
    exact h0
  · simp only [hin0, ↓reduceIte] at h0
    cases h0

private theorem fetchDecode_sz_bound {subr : ByteArray} {off sz : Nat} {ins : Instr}
    (hoff : off < 2 ^ 32)
    (h0 : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = some (sz, ins)) :
    off + sz ≤ subr.size := by
  have hpc0 : (Int64.ofNat off).toUInt64.toNat = off := by
    have : off < 2 ^ 64 := by omega
    simp [Int64.ofNat, UInt64.toNat, Nat.mod_eq_of_lt this]
  unfold fetchDecode at h0
  by_cases hin : pcInImage 0#32 subr.size (Int64.ofNat off)
  · simp only [hin, ↓reduceIte, hpc0, BitVec.toNat_zero, Nat.sub_zero] at h0
    split at h0
    · split at h0
      · split at h0
        · split at h0
          · rename_i h4
            simp only [Config.rv32imc, Config.hasExt32] at h0
            cases hdec : decode32 .RV32 (readU32LE subr off) with
            | none => rw [hdec] at h0; cases h0
            | some _ => rw [hdec] at h0; cases h0; exact h4
          · cases h0
        · rename_i h2 _
          cases hdec : decode16 .RV32 (readU16LE subr off) with
          | none => rw [hdec] at h0; cases h0
          | some _ => rw [hdec] at h0; cases h0; exact h2
      · cases h0
    · cases h0
  · simp only [hin, ↓reduceIte] at h0; cases h0

private theorem int64_ofNat_toBitVec_toNat (n : Nat) (hn : n < 2 ^ 64) :
    (Int64.ofNat n).toBitVec.toNat = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Reusable 1-step `JALR x0, x1, 0` (`ret` / `c.jr x1`) CT stepping rule for ANY `subr`,
ANY `base`, ANY `ra`, eliminating all `ite`-alignment boilerplate! -/
theorem step_jalr_ret_ct {prof : CtProfile} {subr : ByteArray} {base : BitVec 32} {pc : Int64}
    {sz : Nat} {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc subr base pc = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hpost : Q ⟨⟨d, Int64.ofBitVec ((d.regs.X1 &&& ~~~1#32).zeroExtend 64)⟩,
      tr ++ [.fetch (pc.toBitVec.setWidth 32) sz, .jalr (d.regs.X1 &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc prof subr base) Q ⟨⟨d, pc⟩, tr⟩ := by
  refine byteStepCT_fetch_step hfd ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp]
  simp only [MachineData.setReg, RegFile.get, RegFile.set, ConstExpr.interp!, Operation.leakEvents,
    Operation.ctClass, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits,
    Kraken.Effects.All, ↓reduceIte]
  have hra0 : (d.regs.X1 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) =
      d.regs.X1 &&& ~~~1#32 := by
    rw [show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide, BitVec.add_zero]
  have hpcEq :
      BitVec.setWidth 32 (Int64.ofBitVec ((d.regs.X1 &&& ~~~1#32).zeroExtend 64)).toBitVec =
      d.regs.X1 &&& ~~~1#32 := by wnf_omega
  have hal : (d.regs.X1 &&& ~~~1#32).toNat % 2 = 0 := by wnf_omega
  simp only [hra0, hpcEq, hal, ↓reduceIte, Kraken.Effects.All]
  exact .done _ hpost

/-- Monadic bind for `Kraken.Eventually` (composes consecutive blocks cleanly). -/
theorem eventually_bind {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h1 : Eventually step P s) (h2 : ∀ s', P s' → Eventually step Q s') :
    Eventually step Q s := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s m hstep _ ih => exact .step s m hstep ih

/-- Functorial monotonicity for `Kraken.Eventually`. -/
theorem eventually_mono {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h : Eventually step P s) (hf : ∀ s', P s' → Q s') : Eventually step Q s :=
  eventually_bind h fun s' hp => .done s' (hf s' hp)

private theorem regFile_get_set_ne (rf : RegFile 32) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (v : BitVec 32) : (rf.set r1 v).get r2 = rf.get r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

/-- Position-independent relocation for `checkStraightLineBlock`: check a straight-line block
ONCE at `base = 0#32` (`by decide`) and transfer to ANY even `base` with ZERO case-splitting! -/
theorem checkStraightLineBlock_reloc {subr : ByteArray} {base : BitVec 32}
    (hfit : base.toNat + subr.size < 2 ^ 32) (heven : base.toNat % 2 = 0) :
    ∀ (off : Nat) (block : List (Nat × Instr)),
      off < 2 ^ 32 →
      checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat off) block = true →
      checkStraightLineBlock Config.rv32imc subr base (Int64.ofNat (base.toNat + off)) block = true
  | _, [], _, _ => rfl
  | off, (sz, ins) :: rest, hoff32, hchk => by
    unfold checkStraightLineBlock at hchk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    have hfd := fetchDecode_reloc (Nat.le_of_lt hfit) heven hoff32 hchk.1
    have hszLt : off + sz ≤ subr.size := fetchDecode_sz_bound hoff32 hchk.1
    have hnxt : ∀ (a : Nat), a + sz < 2 ^ 32 →
        Int64.ofBitVec (((Int64.ofNat a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
          Int64.ofNat (a + sz) := fun a ha => by
      apply Int64.toBitVec.inj
      apply BitVec.eq_of_toNat_eq
      rw [Int64.toBitVec_ofBitVec, int64_ofNat_toBitVec_toNat (a + sz) (by omega)]
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        int64_ofNat_toBitVec_toNat a (by omega)]
      rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32),
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a + sz < 2 ^ 64)]
    have h0' : checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat (off + sz)) rest =
        true := by
      have h2 := hchk.2
      dsimp only [Config.rv32imc, Config.bits, Xlen.bits] at h2
      rwa [hnxt off (by omega)] at h2
    refine ⟨hfd, ?_⟩
    dsimp only [Config.rv32imc, Config.bits, Xlen.bits]
    rw [hnxt (base.toNat + off) (by omega), Nat.add_assoc]
    exact checkStraightLineBlock_reloc hfit heven (off + sz) rest (by omega) h0'

/-! ## 2. Resident/3-Bio ML-DSA `q = 8380417` Butterflies (7 Binaries via `SubImageAt`) -/

private def residentMontRedOneBlock : List (Nat × Instr) :=
  [ (4, ⟨.MUL .a4 .a4 .x27⟩)
  , (4, ⟨.MULH .a4 .a4 .x26⟩)
  , (2, ⟨.SUB .a5 .a5 .a4⟩) ]

/-- **`residentMontRedOneSubr` (`12 B`) Relocatable CT & Montgomery Correctness:**
Verified ONCE at `base = 0#32` via `straightLineBlock_sound` + `checkStraightLineBlock_reloc`
(`CtProfile.bao1x`) and transferred via `SubImageAt` into ALL 7 `resident_1bio_v6_c{0..3}` +
`lane3_v5_c{0..2}` binaries with ZERO per-binary case splits! -/
theorem resident_montRedOne_ct_correct (e : BioCryptoImage × Nat × Nat × Nat)
    (he : e ∈ residentNttEntries)
    (hi lo : BitVec 32) (ra : BitVec 32) (s : MachineData 32) :
    let off := e.2.2.2
    let base : BitVec 32 := BitVec.ofNat 32 off
    let r0 := (((s.regs.set .x26 8380417#32).set .x27 58728449#32).set .a4 lo).set .a5 hi
      |>.set .ra ra
    let out := hi - rvMulh (lo * 58728449#32) 8380417#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.X15 = out ∧ st.ms.data.dmem = s.dmem ∧
        st.leak = [ .fetch base 4, .fetch (base + 4#32) 4, .fetch (base + 8#32) 2,
          .fetch (base + 10#32) 2, .jalr (ra &&& ~~~1#32) ])
      ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := (mldsa_ntt_butterflies_subimages.2.2 e he).2.2
  have hoffProps : e.2.2.2 < 4096 ∧ e.2.2.2 % 2 = 0 := by
    simp only [residentNttEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbaseNat : (BitVec.ofNat 32 e.2.2.2).toNat = e.2.2.2 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2.2.2 < 2 ^ 32)]
  have hfit : (BitVec.ofNat 32 e.2.2.2).toNat + residentMontRedOneSubr.size < 2 ^ 32 := by
    rw [hbaseNat, show residentMontRedOneSubr.size = 12 by decide]; omega
  have heven : (BitVec.ofNat 32 e.2.2.2).toNat % 2 = 0 := by rw [hbaseNat]; exact hoffProps.2
  have hchk0 : checkStraightLineBlock Config.rv32imc residentMontRedOneSubr 0#32 (Int64.ofNat 0)
      residentMontRedOneBlock = true := by decide
  have hchk := checkStraightLineBlock_reloc hfit heven 0 residentMontRedOneBlock (by decide) hchk0
  have hret0 : fetchDecode Config.rv32imc residentMontRedOneSubr 0#32 (Int64.ofNat 10) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hret := fetchDecode_reloc (Nat.le_of_lt hfit) heven (by decide) hret0
  rw [hbaseNat, Nat.add_zero] at hchk
  rw [hbaseNat] at hret
  refine eventually_byteStepCT_subimage hsub ?_
  have hpcStep : ∀ (k : Nat), k ≤ 10 →
      (Int64.ofNat (e.2.2.2 + k)).toBitVec.setWidth 32 =
        BitVec.ofNat 32 e.2.2.2 + BitVec.ofNat 32 k := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      int64_ofNat_toBitVec_toNat (e.2.2.2 + k) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : e.2.2.2 + k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : e.2.2.2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : e.2.2.2 + k < 2 ^ 32)]
  have hpcAdd : ∀ (a b : Nat), a + b ≤ 12 →
      Int64.ofBitVec (((Int64.ofNat (e.2.2.2 + a)).toBitVec.setWidth 32 +
        BitVec.ofNat 32 b).zeroExtend 64) = Int64.ofNat (e.2.2.2 + (a + b)) := by
    intro a b hab
    apply Int64.toBitVec.inj
    apply BitVec.eq_of_toNat_eq
    rw [Int64.toBitVec_ofBitVec, int64_ofNat_toBitVec_toNat (e.2.2.2 + (a + b)) (by omega)]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      int64_ofNat_toBitVec_toNat (e.2.2.2 + a) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : e.2.2.2 + a < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : e.2.2.2 + a + b < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : e.2.2.2 + a + b < 2 ^ 64), Nat.add_assoc]
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let rMid : RegFile 32 :=
    ⟨ra, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, rvMulh (lo * 58728449#32) 8380417#32,
     hi - rvMulh (lo * 58728449#32) 8380417#32, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
     8380417#32, 58728449#32, x28, x29, x30, x31⟩
  let trMid : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 e.2.2.2) 4, .fetch (BitVec.ofNat 32 e.2.2.2 + 4#32) 4,
      .fetch (BitVec.ofNat 32 e.2.2.2 + 8#32) 2 ]
  have hblk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x residentMontRedOneSubr
      (BitVec.ofNat 32 e.2.2.2))
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (e.2.2.2 + 10)⟩, trMid⟩)
      ⟨⟨{ regs := ((((⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
          x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩ :
          RegFile 32).set
          .x26 8380417#32).set .x27 58728449#32).set .a4 lo).set .a5 hi |>.set .ra ra,
          dmem := dm, csrs := csrs }, Int64.ofNat e.2.2.2⟩, []⟩ := by
    refine straightLineBlock_sound (block := residentMontRedOneBlock) hchk ?_
    dsimp only [residentMontRedOneBlock, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
      List.cons_append, List.nil_append, rMid, trMid]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have h0eq : Int64.ofNat e.2.2.2 = Int64.ofNat (e.2.2.2 + 0) := rfl
    rw [h0eq, hpcAdd 0 4 (by decide), hpcAdd 4 4 (by decide), hpcAdd 8 2 (by decide),
      hpcStep 0 (by decide), hpcStep 4 (by decide), hpcStep 8 (by decide), BitVec.add_zero]
    rfl
  refine eventually_bind hblk ?_
  rintro _ rfl
  refine step_jalr_ret_ct hret ?_
  dsimp only [rMid, trMid]
  rw [hpcStep 10 (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Shared Relocatable PC/Offset Helpers for Straight-Line Butterflies -/

private theorem reloc_pcStep {off k : Nat} (hoff : off < 4096) (hk : k ≤ 256) :
    (Int64.ofNat (off + k)).toBitVec.setWidth 32 = BitVec.ofNat 32 off + BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    int64_ofNat_toBitVec_toNat (off + k) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 32)]

private theorem reloc_pcAdd {off a b : Nat} (hoff : off < 4096) (hab : a + b ≤ 256) :
    Int64.ofBitVec (((Int64.ofNat (off + a)).toBitVec.setWidth 32 +
      BitVec.ofNat 32 b).zeroExtend 64) = Int64.ofNat (off + (a + b)) := by
  apply Int64.toBitVec.inj
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, int64_ofNat_toBitVec_toNat (off + (a + b)) (by omega)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    int64_ofNat_toBitVec_toNat (off + a) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega : off + a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + a + b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : off + a + b < 2 ^ 64), Nat.add_assoc]

/-- Pure specification of one 2-layer ML-DSA radix-4 Cooley-Tukey butterfly on 4 32-bit
coefficients `(a0, a1, a2, a3)` with twiddles `(z0, z1, z2)` using `rv32MontMul`. -/
def mldsaR4CtSpec (a0 a1 a2 a3 z0 z1 z2 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t0 := rv32MontMul a2 z0
  let u0 := a0 + t0
  let u2 := a0 - t0
  let t1 := rv32MontMul a3 z0
  let u1 := a1 + t1
  let u3 := a1 - t1
  let t2 := rv32MontMul u1 z1
  let y0 := u0 + t2
  let y1 := u0 - t2
  let t3 := rv32MontMul u3 z2
  let y2 := u2 + t3
  let y3 := u2 - t3
  (y0, y1, y2, y3)

/-- Pure specification of one 2-layer ML-DSA radix-4 Gentleman-Sande butterfly on 4 32-bit
coefficients `(a0, a1, a2, a3)` with twiddles `(z0, z1, z2)` using `rv32MontMul`. -/
def mldsaR4GsSpec (a0 a1 a2 a3 z0 z1 z2 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let u0 := a0 + a1
  let u1 := rv32MontMul (a1 - a0) z2
  let u2 := a2 + a3
  let u3 := rv32MontMul (a3 - a2) z1
  let y0 := u0 + u2
  let y2 := rv32MontMul (u2 - u0) z0
  let y1 := u1 + u3
  let y3 := rv32MontMul (u3 - u1) z0
  (y0, y1, y2, y3)

/-- Modular algebraic correctness of `mldsaR4CtSpec` in `ℤ / 8380417ℤ`:
every output equals the exact 2-layer Cooley-Tukey NTT transform scaled by `2⁻³² mod q`! -/
theorem mldsaR4CtSpec_mod_eq (a0 a1 a2 a3 z0 z1 z2 : BitVec 32)
    (h0 : -(2 ^ 31 * (mldsaQ : Int)) < a2.toInt * z0.toInt ∧
          a2.toInt * z0.toInt < 2 ^ 31 * (mldsaQ : Int))
    (h1 : -(2 ^ 31 * (mldsaQ : Int)) < a3.toInt * z0.toInt ∧
          a3.toInt * z0.toInt < 2 ^ 31 * (mldsaQ : Int))
    (h2 : -(2 ^ 31 * (mldsaQ : Int)) < (a1 + rv32MontMul a3 z0).toInt * z1.toInt ∧
          (a1 + rv32MontMul a3 z0).toInt * z1.toInt < 2 ^ 31 * (mldsaQ : Int))
    (h3 : -(2 ^ 31 * (mldsaQ : Int)) < (a1 - rv32MontMul a3 z0).toInt * z2.toInt ∧
          (a1 - rv32MontMul a3 z0).toInt * z2.toInt < 2 ^ 31 * (mldsaQ : Int))
    (hadd : ∀ x y : BitVec 32,
      (x.toInt + y.toInt).natAbs < 2 ^ 31 → (x + y).toInt = x.toInt + y.toInt)
    (hsub : ∀ x y : BitVec 32,
      (x.toInt - y.toInt).natAbs < 2 ^ 31 → (x - y).toInt = x.toInt - y.toInt)
    (hb : a0.toInt.natAbs < 2 ^ 29 ∧ a1.toInt.natAbs < 2 ^ 29) :
    let (y0, y1, y2, y3) := mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2
    let w0 := a2.toInt * z0.toInt * mldsaInvPow32
    let w1 := a3.toInt * z0.toInt * mldsaInvPow32
    let w2 := (a1.toInt + w1) * z1.toInt * mldsaInvPow32
    let w3 := (a1.toInt - w1) * z2.toInt * mldsaInvPow32
    y0.toInt % mldsaQ = (a0.toInt + w0 + w2) % mldsaQ ∧
    y1.toInt % mldsaQ = (a0.toInt + w0 - w2) % mldsaQ ∧
    y2.toInt % mldsaQ = (a0.toInt - w0 + w3) % mldsaQ ∧
    y3.toInt % mldsaQ = (a0.toInt - w0 - w3) % mldsaQ := by
  have ⟨_, hm0m, h0lo, h0hi⟩ := rv32MontMul_eq_math a2 z0 h0.1 h0.2
  have ⟨_, hm1m, h1lo, h1hi⟩ := rv32MontMul_eq_math a3 z0 h1.1 h1.2
  have ⟨_, hm2m, h2lo, h2hi⟩ := rv32MontMul_eq_math (a1 + rv32MontMul a3 z0) z1 h2.1 h2.2
  have ⟨_, hm3m, h3lo, h3hi⟩ := rv32MontMul_eq_math (a1 - rv32MontMul a3 z0) z2 h3.1 h3.2
  dsimp only [mldsaR4CtSpec]
  dsimp only [mldsaQ] at h0lo h0hi h1lo h1hi h2lo h2hi h3lo h3hi
  have hbndAdd : ∀ (x y : Int), x.natAbs < 2 ^ 29 → -8380417 < y → y < 8380417 →
      (x + y).natAbs < 2 ^ 31 ∧ (x - y).natAbs < 2 ^ 31 := fun x y hx hy1 hy2 => by omega
  have hbndAdd2 : ∀ (x y z : Int), x.natAbs < 2 ^ 29 → -8380417 < y → y < 8380417 →
      -8380417 < z → z < 8380417 →
      ((x + y) + z).natAbs < 2 ^ 31 ∧ ((x + y) - z).natAbs < 2 ^ 31 ∧
      ((x - y) + z).natAbs < 2 ^ 31 ∧ ((x - y) - z).natAbs < 2 ^ 31 :=
    fun x y z hx hy1 hy2 hz1 hz2 => by omega
  have hu0 := hadd a0 (rv32MontMul a2 z0) (hbndAdd a0.toInt _ hb.1 h0lo h0hi).1
  have hu2 := hsub a0 (rv32MontMul a2 z0) (hbndAdd a0.toInt _ hb.1 h0lo h0hi).2
  have hu1 := hadd a1 (rv32MontMul a3 z0) (hbndAdd a1.toInt _ hb.2 h1lo h1hi).1
  have hu3 := hsub a1 (rv32MontMul a3 z0) (hbndAdd a1.toInt _ hb.2 h1lo h1hi).2
  have hy0 := hadd (a0 + rv32MontMul a2 z0) (rv32MontMul (a1 + rv32MontMul a3 z0) z1)
    (by rw [hu0]; exact (hbndAdd2 a0.toInt _ _ hb.1 h0lo h0hi h2lo h2hi).1)
  have hy1 := hsub (a0 + rv32MontMul a2 z0) (rv32MontMul (a1 + rv32MontMul a3 z0) z1)
    (by rw [hu0]; exact (hbndAdd2 a0.toInt _ _ hb.1 h0lo h0hi h2lo h2hi).2.1)
  have hy2 := hadd (a0 - rv32MontMul a2 z0) (rv32MontMul (a1 - rv32MontMul a3 z0) z2)
    (by rw [hu2]; exact (hbndAdd2 a0.toInt _ _ hb.1 h0lo h0hi h3lo h3hi).2.2.1)
  have hy3 := hsub (a0 - rv32MontMul a2 z0) (rv32MontMul (a1 - rv32MontMul a3 z0) z2)
    (by rw [hu2]; exact (hbndAdd2 a0.toInt _ _ hb.1 h0lo h0hi h3lo h3hi).2.2.2)
  rw [hy0, hy1, hy2, hy3, hu0, hu2]
  have hmod2 : (rv32MontMul (a1 + rv32MontMul a3 z0) z1).toInt % mldsaQ =
      ((a1.toInt + a3.toInt * z0.toInt * mldsaInvPow32) * z1.toInt * mldsaInvPow32) % mldsaQ := by
    rw [hm2m, hu1]
    have hmul : ∀ (x y z w : Int), x % mldsaQ = y % mldsaQ →
        x * z * w % mldsaQ = y * z * w % mldsaQ := fun x y z w h => by
      rw [Int.mul_emod (x * z), Int.mul_emod x z, h, ← Int.mul_emod y z, ← Int.mul_emod]
    exact hmul _ _ _ _ (by rw [Int.add_emod, hm1m, ← Int.add_emod])
  have hmod3 : (rv32MontMul (a1 - rv32MontMul a3 z0) z2).toInt % mldsaQ =
      ((a1.toInt - a3.toInt * z0.toInt * mldsaInvPow32) * z2.toInt * mldsaInvPow32) % mldsaQ := by
    rw [hm3m, hu3]
    have hmul : ∀ (x y z w : Int), x % mldsaQ = y % mldsaQ →
        x * z * w % mldsaQ = y * z * w % mldsaQ := fun x y z w h => by
      rw [Int.mul_emod (x * z), Int.mul_emod x z, h, ← Int.mul_emod y z, ← Int.mul_emod]
    exact hmul _ _ _ _ (by rw [Int.sub_emod, hm1m, ← Int.sub_emod])
  have haddMod : ∀ (x y x' y' : Int), x % mldsaQ = x' % mldsaQ → y % mldsaQ = y' % mldsaQ →
      (x + y) % mldsaQ = (x' + y') % mldsaQ ∧ (x - y) % mldsaQ = (x' - y') % mldsaQ :=
    fun x y x' y' hx hy =>
      ⟨by rw [Int.add_emod, hx, hy, ← Int.add_emod],
       by rw [Int.sub_emod, hx, hy, ← Int.sub_emod]⟩
  have h0p := haddMod a0.toInt (rv32MontMul a2 z0).toInt a0.toInt
    (a2.toInt * z0.toInt * mldsaInvPow32) rfl hm0m
  exact ⟨(haddMod _ _ _ _ h0p.1 hmod2).1, (haddMod _ _ _ _ h0p.1 hmod2).2,
    (haddMod _ _ _ _ h0p.2 hmod3).1, (haddMod _ _ _ _ h0p.2 hmod3).2⟩

/-- Reusable 6-instruction straight-line relocatable CT butterfly step
(`base = BitVec.ofNat 32 off`) for any 6-instruction block at offset `k` inside `subr`
(0.05s per chunk, zero exponential blowup!). -/
private theorem step_reloc_block6 {subr : ByteArray} {off k : Nat}
    {block : List (Nat × Instr)} {st₀ : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (hoff : off < 4096) (heven : off % 2 = 0) (hk : k + subr.size < 2 ^ 32)
    (hfit : off + subr.size < 2 ^ 32)
    (hchk0 : checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat k) block = true)
    (hpc : st₀.ms.pc = Int64.ofNat (off + k))
    (hexec : execStraightLineCT Config.rv32imc CtProfile.bao1x st₀ block Q) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr (BitVec.ofNat 32 off)) Q st₀ := by
  have hbaseNat : (BitVec.ofNat 32 off).toNat = off := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  have hchk := checkStraightLineBlock_reloc (base := BitVec.ofNat 32 off)
    (by rw [hbaseNat]; exact hfit) (by rw [hbaseNat]; exact heven) k block (by omega) hchk0
  rw [hbaseNat, ← hpc] at hchk
  exact straightLineBlock_sound hchk hexec

/-- Generic 1-butterfly CT step for `residentR4Ct3Subr`:
executes `mulh a4, rb, rz; mul rb, rb, rzqi; mulh rb, rb, x26; sub a4, a4, rb; sub rb, ra', a4;
add ra', ra', a4` (6 instructions, 24 bytes or 22 bytes if final `c.add`), updating `(ra', rb)` to
`(ra' + rv32MontMul rb z, ra' - rv32MontMul rb z)` with zero exponential term blowup! -/
private theorem step_r4ct_bfly {subr : ByteArray} {off k sz6 : Nat}
    {rtmp ra' rb rz rzqi : Reg}
    (hoff : off < 4096) (heven : off % 2 = 0) (hk256 : k + 24 ≤ 256) (hsz : subr.size ≤ 256)
    (hchk0 : checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat k)
      [ (4, ⟨.MULH rtmp rb rz⟩), (4, ⟨.MUL rb rb rzqi⟩), (4, ⟨.MULH rb rb .x26⟩),
        (4, ⟨.SUB rtmp rtmp rb⟩), (4, ⟨.SUB rb ra' rtmp⟩), (sz6, ⟨.ADD ra' ra' rtmp⟩) ] = true)
    (hsz6 : sz6 = 4 ∨ sz6 = 2)
    (hra0 : ra' ≠ .x0) (hrb0 : rb ≠ .x0) (hrt0 : rtmp ≠ .x0)
    (hd1 : ra' ≠ rb) (hd2 : ra' ≠ rtmp) (hd3 : rb ≠ rtmp)
    (hd5 : rzqi ≠ rtmp) (hd8 : rb ≠ .x26) (hd9 : rtmp ≠ .x26)
    (d : MachineData 32) (tr : LeakTrace 32)
    (hq : d.regs.get .x26 = 8380417#32)
    (hzqi : d.regs.get rzqi = d.regs.get rz * 58728449#32) :
    let a := d.regs.get ra'
    let b := d.regs.get rb
    let z := d.regs.get rz
    let t := rv32MontMul b z
    let r' := ((d.regs.set rtmp t).set rb (a - t)).set ra' (a + t)
    let base : BitVec 32 := BitVec.ofNat 32 off
    let L := tr ++
      [ .fetch (base + BitVec.ofNat 32 k) 4, .fetch (base + BitVec.ofNat 32 (k + 4)) 4,
        .fetch (base + BitVec.ofNat 32 (k + 8)) 4, .fetch (base + BitVec.ofNat 32 (k + 12)) 4,
        .fetch (base + BitVec.ofNat 32 (k + 16)) 4, .fetch (base + BitVec.ofNat 32 (k + 20)) sz6 ]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base)
      (· = ⟨⟨{ d with regs := r' }, Int64.ofNat (off + (k + 20 + sz6))⟩, L⟩)
      ⟨⟨d, Int64.ofNat (off + k)⟩, tr⟩ := by
  refine step_reloc_block6 hoff heven (by omega) (by omega) hchk0 rfl ?_
  dsimp only [execStraightLineCT, execDecodedCT, execDecoded, Instr.interp, Directive.interp,
    Operation.interp, MachineData.setReg, Operation.leakEvents, Operation.ctClass,
    CtProfile.bao1x, Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h1 : (d.regs.set rtmp (rvMulh (d.regs.get rb) (d.regs.get rz))).get rb = d.regs.get rb :=
    regFile_get_set_ne _ (Ne.symm hd3) _
  have h2 : (d.regs.set rtmp (rvMulh (d.regs.get rb) (d.regs.get rz))).get rzqi =
      d.regs.get rz * 58728449#32 := by rw [regFile_get_set_ne _ (Ne.symm hd5), hzqi]
  have h3 : (((d.regs.set rtmp (rvMulh (d.regs.get rb) (d.regs.get rz))).set rb
      (d.regs.get rb * (d.regs.get rz * 58728449#32))).get rb) =
      d.regs.get rb * (d.regs.get rz * 58728449#32) := RegFile.get_set_same _ hrb0 _
  have h4 : (((d.regs.set rtmp (rvMulh (d.regs.get rb) (d.regs.get rz))).set rb
      (d.regs.get rb * (d.regs.get rz * 58728449#32))).get .x26) = 8380417#32 := by
    rw [regFile_get_set_ne _ hd8, regFile_get_set_ne _ hd9, hq]
  have h5 : ∀ v1 v2 : BitVec 32,
      (((d.regs.set rtmp v1).set rb v2).set rb (rvMulh v2 8380417#32)).get rtmp = v1 :=
    fun v1 v2 => by
    rw [regFile_get_set_ne _ hd3, regFile_get_set_ne _ hd3, RegFile.get_set_same _ hrt0]
  have h6 : ∀ v1 v2 : BitVec 32,
      (((d.regs.set rtmp v1).set rb v2).set rb (rvMulh v2 8380417#32)).get rb =
        rvMulh v2 8380417#32 := fun v1 v2 => RegFile.get_set_same _ hrb0 _
  have h7 : ∀ v1 v2 v3 : BitVec 32,
      ((((d.regs.set rtmp v1).set rb v2).set rb v3).set rtmp (v1 - v3)).get ra' = d.regs.get ra' :=
    fun v1 v2 v3 => by
      rw [regFile_get_set_ne _ (Ne.symm hd2), regFile_get_set_ne _ (Ne.symm hd1),
        regFile_get_set_ne _ (Ne.symm hd1), regFile_get_set_ne _ (Ne.symm hd2)]
  have h8 : ∀ v1 v2 v3 : BitVec 32,
      ((((d.regs.set rtmp v1).set rb v2).set rb v3).set rtmp (v1 - v3)).get rtmp = v1 - v3 :=
    fun v1 v2 v3 => RegFile.get_set_same _ hrt0 _
  have h9 : ∀ v1 v2 v3 v4 : BitVec 32,
      (((((d.regs.set rtmp v1).set rb v2).set rb v3).set rtmp v4).set rb (d.regs.get ra' - v4)).get
        ra' = d.regs.get ra' := fun v1 v2 v3 v4 => by
    rw [regFile_get_set_ne _ (Ne.symm hd1), regFile_get_set_ne _ (Ne.symm hd2),
      regFile_get_set_ne _ (Ne.symm hd1), regFile_get_set_ne _ (Ne.symm hd1),
      regFile_get_set_ne _ (Ne.symm hd2)]
  have h10 : ∀ v1 v2 v3 v4 : BitVec 32,
      (((((d.regs.set rtmp v1).set rb v2).set rb v3).set rtmp v4).set rb (d.regs.get ra' - v4)).get
        rtmp = v4 := fun v1 v2 v3 v4 => by
    rw [regFile_get_set_ne _ hd3, RegFile.get_set_same _ hrt0]
  have hrf : ∀ v1 v2 v3 : BitVec 32,
      ((((((d.regs.set rtmp v1).set rb v2).set rb v3).set rtmp (v1 - v3)).set rb
        (d.regs.get ra' - (v1 - v3))).set ra' (d.regs.get ra' + (v1 - v3))) =
      ((d.regs.set rtmp (v1 - v3)).set rb (d.regs.get ra' - (v1 - v3))).set ra'
        (d.regs.get ra' + (v1 - v3)) := by
    intro v1 v2 v3
    apply RegFile.ext
    intro r
    by_cases hr1 : r = ra'
    · subst hr1; simp [RegFile.get_set_same _ hra0]
    · by_cases hr2 : r = rb
      · subst hr2
        simp [regFile_get_set_ne _ (Ne.symm hr1), RegFile.get_set_same _ hrb0]
      · by_cases hr3 : r = rtmp
        · subst hr3
          simp [regFile_get_set_ne _ (Ne.symm hr1), regFile_get_set_ne _ (Ne.symm hr2),
            RegFile.get_set_same _ hrt0]
        · simp [regFile_get_set_ne _ (Ne.symm hr1), regFile_get_set_ne _ (Ne.symm hr2),
            regFile_get_set_ne _ (Ne.symm hr3)]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hrf]
  have hpc1 := reloc_pcAdd hoff (a := k) (b := 4) (by omega)
  have hpc2 := reloc_pcAdd hoff (a := k + 4) (b := 4) (by omega)
  have hpc3 := reloc_pcAdd hoff (a := k + 8) (b := 4) (by omega)
  have hpc4 := reloc_pcAdd hoff (a := k + 12) (b := 4) (by omega)
  have hpc5 := reloc_pcAdd hoff (a := k + 16) (b := 4) (by omega)
  have hpc6 := reloc_pcAdd hoff (a := k + 20) (b := sz6) (by omega)
  rw [hpc1, hpc2, hpc3, hpc4, hpc5, hpc6,
    reloc_pcStep hoff (k := k) (by omega),
    reloc_pcStep hoff (k := k + 4) (by omega),
    reloc_pcStep hoff (k := k + 8) (by omega),
    reloc_pcStep hoff (k := k + 12) (by omega),
    reloc_pcStep hoff (k := k + 16) (by omega),
    reloc_pcStep hoff (k := k + 20) (by omega)]
  simp only [rv32MontMul, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc,
    ↓reduceIte]

/-- **`residentR4Ct3Subr` (`96 B`, 25 instrs) Relocatable CT & Functional Correctness:**
Composes 4 `step_r4ct3_bfly` chunks + `step_jalr_ret_ct` (`CtProfile.bao1x`), computing exact
`mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2` with secret-independent 26-event trace, transferred via
`SubImageAt` into ALL 7 `resident_1bio_v6_c{0..3}` + `lane3_v5_c{0..2}` binaries! -/
theorem resident_r4_ct3_ct_correct (e : BioCryptoImage × Nat × Nat × Nat)
    (he : e ∈ residentNttEntries)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32) (s : MachineData 32) :
    let off := e.2.1
    let r0 := (((((((((s.regs.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
      .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
      .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra
    let (y0, y1, y2, y3) := mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2
    ∃ L : LeakTrace 32, L.length = 26 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
        (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X10 = y0 ∧ st.ms.data.regs.X11 = y1 ∧
          st.ms.data.regs.X12 = y2 ∧ st.ms.data.regs.X13 = y3 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := (mldsa_ntt_butterflies_subimages.2.2 e he).1
  have hoffProps : e.2.1 < 4096 ∧ e.2.1 % 2 = 0 := by
    simp only [residentNttEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbaseNat : (BitVec.ofNat 32 e.2.1).toNat = e.2.1 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2.1 < 2 ^ 32)]
  have hsz96 : residentR4Ct3Subr.size = 96 := by decide
  have hret0 : fetchDecode Config.rv32imc residentR4Ct3Subr 0#32 (Int64.ofNat 94) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hret := fetchDecode_reloc (base := BitVec.ofNat 32 e.2.1)
    (by rw [hbaseNat, hsz96]; omega) (by rw [hbaseNat]; exact hoffProps.2) (by decide) hret0
  rw [hbaseNat] at hret
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let base : BitVec 32 := BitVec.ofNat 32 e.2.1
  let d0 : MachineData 32 :=
    { regs := ⟨ra, x2, z0 * 58728449#32, z1 * 58728449#32, z0, z1, z2, x8, z2 * 58728449#32,
        a0, a1, a2, a3, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
        8380417#32, x27, x28, x29, x30, x31⟩,
      dmem := dm, csrs := csrs }
  have hb1 := step_r4ct_bfly (subr := residentR4Ct3Subr) (off := e.2.1) (k := 0) (sz6 := 4)
    (rtmp := .a4) (ra' := .a0) (rb := .a2) (rz := .t0) (rzqi := .gp) hoffProps.1 hoffProps.2
    (by decide) (by omega) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) d0 [] rfl rfl
  dsimp only at hb1
  generalize hd1 : ({ d0 with regs := _ } : MachineData 32) = d1 at hb1
  generalize hL1 : ([] ++ _ : LeakTrace 32) = L1 at hb1
  have hr1 : d1.regs.get .a0 = a0 + rv32MontMul a2 z0 ∧
      d1.regs.get .a2 = a0 - rv32MontMul a2 z0 ∧ d1.regs.get .a1 = a1 ∧
      d1.regs.get .a3 = a3 ∧ d1.regs.get .t0 = z0 ∧ d1.regs.get .gp = z0 * 58728449#32 ∧
      d1.regs.get .t1 = z1 ∧ d1.regs.get .tp = z1 * 58728449#32 ∧
      d1.regs.get .t2 = z2 ∧ d1.regs.get .s1 = z2 * 58728449#32 ∧
      d1.regs.get .x26 = 8380417#32 ∧ d1.regs.get .ra = ra := by
    rw [← hd1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb2 := step_r4ct_bfly (subr := residentR4Ct3Subr) (off := e.2.1) (k := 24) (sz6 := 4)
    (rtmp := .a4) (ra' := .a1) (rb := .a3) (rz := .t0) (rzqi := .gp) hoffProps.1 hoffProps.2
    (by decide) (by omega) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) d1 L1 hr1.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hr1.2.2.2.2.1, hr1.2.2.2.2.2.1])
  dsimp only at hb2
  generalize hd2 : ({ d1 with regs := _ } : MachineData 32) = d2 at hb2
  generalize hL2 : (L1 ++ _ : LeakTrace 32) = L2 at hb2
  have hr2 : d2.regs.get .a0 = a0 + rv32MontMul a2 z0 ∧
      d2.regs.get .a2 = a0 - rv32MontMul a2 z0 ∧
      d2.regs.get .a1 = a1 + rv32MontMul a3 z0 ∧
      d2.regs.get .a3 = a1 - rv32MontMul a3 z0 ∧
      d2.regs.get .t1 = z1 ∧ d2.regs.get .tp = z1 * 58728449#32 ∧
      d2.regs.get .t2 = z2 ∧ d2.regs.get .s1 = z2 * 58728449#32 ∧
      d2.regs.get .x26 = 8380417#32 ∧ d2.regs.get .ra = ra := by
    rw [← hd2]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.1,
      by rw [RegFile.get_set_same _ (by decide), hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2⟩
  have hb3 := step_r4ct_bfly (subr := residentR4Ct3Subr) (off := e.2.1) (k := 48) (sz6 := 4)
    (rtmp := .a4) (ra' := .a0) (rb := .a1) (rz := .t1) (rzqi := .tp) hoffProps.1 hoffProps.2
    (by decide) (by omega) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) d2 L2 hr2.2.2.2.2.2.2.2.2.1
    (by rw [hr2.2.2.2.2.1, hr2.2.2.2.2.2.1])
  dsimp only at hb3
  generalize hd3 : ({ d2 with regs := _ } : MachineData 32) = d3 at hb3
  generalize hL3 : (L2 ++ _ : LeakTrace 32) = L3 at hb3
  have hr3 : d3.regs.get .a0 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
      d3.regs.get .a1 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.1 ∧
      d3.regs.get .a2 = a0 - rv32MontMul a2 z0 ∧
      d3.regs.get .a3 = a1 - rv32MontMul a3 z0 ∧
      d3.regs.get .t2 = z2 ∧ d3.regs.get .s1 = z2 * 58728449#32 ∧
      d3.regs.get .x26 = 8380417#32 ∧ d3.regs.get .ra = ra := by
    rw [← hd3]; dsimp only [mldsaR4CtSpec]
    exact ⟨by rw [RegFile.get_set_same _ (by decide), hr2.1, hr2.2.2.1, hr2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr2.1, hr2.2.2.1, hr2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.2.2⟩
  have hb4 := step_r4ct_bfly (subr := residentR4Ct3Subr) (off := e.2.1) (k := 72) (sz6 := 2)
    (rtmp := .a4) (ra' := .a2) (rb := .a3) (rz := .t2) (rzqi := .s1) hoffProps.1 hoffProps.2
    (by decide) (by omega) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) d3 L3 hr3.2.2.2.2.2.2.1
    (by rw [hr3.2.2.2.2.1, hr3.2.2.2.2.2.1])
  dsimp only at hb4
  generalize hd4 : ({ d3 with regs := _ } : MachineData 32) = d4 at hb4
  generalize hL4 : (L3 ++ _ : LeakTrace 32) = L4 at hb4
  let Lall : LeakTrace 32 := L4 ++ [.fetch (base + 94#32) 2, .jalr (ra &&& ~~~1#32)]
  have hlen : Lall.length = 26 := by
    simp only [Lall, ← hL4, ← hL3, ← hL2, ← hL1, List.length_append, List.length_cons,
      List.length_nil]
  refine ⟨Lall, hlen, eventually_byteStepCT_subimage hsub ?_⟩
  change Eventually _ _ (⟨⟨d0, Int64.ofNat (e.2.1 + 0)⟩, []⟩ : MachineStateCT 32)
  refine eventually_bind hb1 ?_; rintro _ rfl
  refine eventually_bind hb2 ?_; rintro _ rfl
  refine eventually_bind hb3 ?_; rintro _ rfl
  refine eventually_bind hb4 ?_; rintro _ rfl
  refine step_jalr_ret_ct hret ?_
  have hraEq : d4.regs.X1 = ra := by
    rw [← hd4]
    change (((d3.regs.set _ _).set _ _).set _ _).get .ra = ra
    rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
      regFile_get_set_ne _ (by decide)]
    exact hr3.2.2.2.2.2.2.2
  have hdmem : d4.dmem = dm := by rw [← hd4, ← hd3, ← hd2, ← hd1]
  have hregs : d4.regs.X10 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
      d4.regs.X11 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.1 ∧
      d4.regs.X12 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.2.1 ∧
      d4.regs.X13 = (mldsaR4CtSpec a0 a1 a2 a3 z0 z1 z2).2.2.2 := by
    rw [← hd4]; dsimp only [mldsaR4CtSpec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a0 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr3.1
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a1 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr3.2.1
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a2 = _
      rw [RegFile.get_set_same _ (by decide), hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1]
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a3 = _
      rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1]
  rw [hraEq, reloc_pcStep hoffProps.1 (by decide)]
  exact ⟨rfl, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2, hdmem, rfl⟩

/-- Generic 1-butterfly CT step for `residentR4Gs3Subr` (Gentleman-Sande):
`sub rtmp, rb, ra'; add ra', ra', rb; mulh rb, rtmp, rz; mul rtmp, rtmp, rzqi;
mulh rtmp, rtmp, x26; sub rb, rb, rtmp` (6 instructions, 24B or 22B if final `c.sub`),
updating `(ra', rb)` to `(ra' + rb, rv32MontMul (rb - ra') z)`! -/
private theorem step_r4gs_bfly {subr : ByteArray} {off k sz6 : Nat}
    {rtmp ra' rb rz rzqi : Reg}
    (hoff : off < 4096) (heven : off % 2 = 0) (hsz : subr.size ≤ 256) (hk256 : k + 24 ≤ 256)
    (hchk0 : checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat k)
      [ (4, ⟨.SUB rtmp rb ra'⟩), (4, ⟨.ADD ra' ra' rb⟩),
        (4, ⟨.MULH rb rtmp rz⟩), (4, ⟨.MUL rtmp rtmp rzqi⟩),
        (4, ⟨.MULH rtmp rtmp .x26⟩), (sz6, ⟨.SUB rb rb rtmp⟩) ] = true)
    (hsz6 : sz6 = 4 ∨ sz6 = 2)
    (hra0 : ra' ≠ .x0) (hrb0 : rb ≠ .x0) (hrt0 : rtmp ≠ .x0)
    (hd1 : ra' ≠ rb) (hd2 : ra' ≠ rtmp) (hd3 : rb ≠ rtmp)
    (hd4 : rz ≠ rtmp) (hd5 : rz ≠ ra') (hd6 : rz ≠ rb)
    (hd7 : rzqi ≠ rtmp) (hd8 : rzqi ≠ ra') (hd9 : rzqi ≠ rb)
    (hd10 : rtmp ≠ .x26) (hd11 : ra' ≠ .x26) (hd12 : rb ≠ .x26)
    (d : MachineData 32) (tr : LeakTrace 32)
    (hq : d.regs.get .x26 = 8380417#32)
    (hzqi : d.regs.get rzqi = d.regs.get rz * 58728449#32) :
    let a := d.regs.get ra'
    let b := d.regs.get rb
    let z := d.regs.get rz
    let t := rv32MontMul (b - a) z
    let r' := ((d.regs.set rtmp (rvMulh ((b - a) * (z * 58728449#32)) 8380417#32)).set
      ra' (a + b)).set rb t
    let base : BitVec 32 := BitVec.ofNat 32 off
    let L := tr ++
      [ .fetch (base + BitVec.ofNat 32 k) 4, .fetch (base + BitVec.ofNat 32 (k + 4)) 4,
        .fetch (base + BitVec.ofNat 32 (k + 8)) 4, .fetch (base + BitVec.ofNat 32 (k + 12)) 4,
        .fetch (base + BitVec.ofNat 32 (k + 16)) 4, .fetch (base + BitVec.ofNat 32 (k + 20)) sz6 ]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr base)
      (· = ⟨⟨{ d with regs := r' }, Int64.ofNat (off + (k + 20 + sz6))⟩, L⟩)
      ⟨⟨d, Int64.ofNat (off + k)⟩, tr⟩ := by
  refine step_reloc_block6 hoff heven (by omega) (by omega) hchk0 rfl ?_
  dsimp only [execStraightLineCT, execDecodedCT, execDecoded, Instr.interp, Directive.interp,
    Operation.interp, MachineData.setReg, Operation.leakEvents, Operation.ctClass,
    CtProfile.bao1x, Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hrf : ∀ v0 v1 v2 v3 v4 : BitVec 32,
      ((((((d.regs.set rtmp v0).set ra' v1).set rb v2).set rtmp v3).set rtmp v4).set rb (v2 - v4)) =
      ((d.regs.set rtmp v4).set ra' v1).set rb (v2 - v4) := by
    intro v0 v1 v2 v3 v4
    apply RegFile.ext
    intro r
    by_cases hr1 : r = rb
    · subst hr1; simp [RegFile.get_set_same _ hrb0]
    · by_cases hr2 : r = ra'
      · subst hr2; simp [regFile_get_set_ne _ (Ne.symm hr1), regFile_get_set_ne _ (Ne.symm hd2),
          RegFile.get_set_same _ hra0]
      · by_cases hr3 : r = rtmp
        · subst hr3; simp [regFile_get_set_ne _ (Ne.symm hr1), regFile_get_set_ne _ (Ne.symm hr2),
            RegFile.get_set_same _ hrt0]
        · simp [regFile_get_set_ne _ (Ne.symm hr1), regFile_get_set_ne _ (Ne.symm hr2),
            regFile_get_set_ne _ (Ne.symm hr3)]
  have g1 : (d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).get ra' = d.regs.get ra' :=
    regFile_get_set_ne _ (Ne.symm hd2) _
  have g2 : (d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).get rb = d.regs.get rb :=
    regFile_get_set_ne _ (Ne.symm hd3) _
  have g3 : ((d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).set ra'
      (d.regs.get ra' + d.regs.get rb)).get rtmp = d.regs.get rb - d.regs.get ra' := by
    rw [regFile_get_set_ne _ hd2, RegFile.get_set_same _ hrt0]
  have g4 : ((d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).set ra'
      (d.regs.get ra' + d.regs.get rb)).get rz = d.regs.get rz := by
    rw [regFile_get_set_ne _ (Ne.symm hd5), regFile_get_set_ne _ (Ne.symm hd4)]
  have g5 : (((d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).set ra'
      (d.regs.get ra' + d.regs.get rb)).set rb
      (rvMulh (d.regs.get rb - d.regs.get ra') (d.regs.get rz))).get rtmp =
      d.regs.get rb - d.regs.get ra' := by
    rw [regFile_get_set_ne _ hd3, regFile_get_set_ne _ hd2,
      RegFile.get_set_same _ hrt0]
  have g6 : (((d.regs.set rtmp (d.regs.get rb - d.regs.get ra')).set ra'
      (d.regs.get ra' + d.regs.get rb)).set rb
      (rvMulh (d.regs.get rb - d.regs.get ra') (d.regs.get rz))).get rzqi =
      d.regs.get rz * 58728449#32 := by
    rw [regFile_get_set_ne _ (Ne.symm hd9), regFile_get_set_ne _ (Ne.symm hd8),
      regFile_get_set_ne _ (Ne.symm hd7), hzqi]
  have g7 : ∀ v1 v2 v3 : BitVec 32,
      ((((d.regs.set rtmp v1).set ra' v2).set rb v3).set rtmp
        ((d.regs.get rb - d.regs.get ra') * (d.regs.get rz * 58728449#32))).get rtmp =
      (d.regs.get rb - d.regs.get ra') * (d.regs.get rz * 58728449#32) := fun _ _ _ =>
    RegFile.get_set_same _ hrt0 _
  have g8 : ∀ v1 v2 v3 v4 : BitVec 32,
      ((((d.regs.set rtmp v1).set ra' v2).set rb v3).set rtmp v4).get .x26 = 8380417#32 :=
    fun _ _ _ _ => by
      rw [regFile_get_set_ne _ hd10, regFile_get_set_ne _ hd12,
        regFile_get_set_ne _ hd11, regFile_get_set_ne _ hd10, hq]
  have g9 : ∀ v1 v2 v3 v4 v5 : BitVec 32,
      (((((d.regs.set rtmp v1).set ra' v2).set rb v3).set rtmp v4).set rtmp v5).get rb = v3 :=
    fun _ _ _ _ _ => by
      rw [regFile_get_set_ne _ (Ne.symm hd3), regFile_get_set_ne _ (Ne.symm hd3),
        RegFile.get_set_same _ hrb0]
  have g10 : ∀ v1 v2 v3 v4 v5 : BitVec 32,
      (((((d.regs.set rtmp v1).set ra' v2).set rb v3).set rtmp v4).set rtmp v5).get rtmp = v5 :=
    fun _ _ _ _ _ => RegFile.get_set_same _ hrt0 _
  rw [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hrf]
  have hpc1 := reloc_pcAdd hoff (a := k) (b := 4) (by omega)
  have hpc2 := reloc_pcAdd hoff (a := k + 4) (b := 4) (by omega)
  have hpc3 := reloc_pcAdd hoff (a := k + 8) (b := 4) (by omega)
  have hpc4 := reloc_pcAdd hoff (a := k + 12) (b := 4) (by omega)
  have hpc5 := reloc_pcAdd hoff (a := k + 16) (b := 4) (by omega)
  have hpc6 := reloc_pcAdd hoff (a := k + 20) (b := sz6) (by omega)
  rw [hpc1, hpc2, hpc3, hpc4, hpc5, hpc6,
    reloc_pcStep hoff (k := k) (by omega),
    reloc_pcStep hoff (k := k + 4) (by omega),
    reloc_pcStep hoff (k := k + 8) (by omega),
    reloc_pcStep hoff (k := k + 12) (by omega),
    reloc_pcStep hoff (k := k + 16) (by omega),
    reloc_pcStep hoff (k := k + 20) (by omega)]
  simp only [rv32MontMul, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc,
    ↓reduceIte]

/-- **`residentR4Gs3Subr` (`96 B`, 25 instrs) Relocatable CT & Functional Correctness:**
Composes 4 `step_r4gs_bfly` chunks + `step_jalr_ret_ct` (`CtProfile.bao1x`), computing exact
`mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2` with secret-independent 26-event trace, transferred via
`SubImageAt` into ALL 7 `resident_1bio_v6_c{0..3}` + `lane3_v5_c{0..2}` binaries! -/
theorem resident_r4_gs3_ct_correct (e : BioCryptoImage × Nat × Nat × Nat)
    (he : e ∈ residentNttEntries)
    (a0 a1 a2 a3 z0 z1 z2 ra : BitVec 32) (s : MachineData 32) :
    let off := e.2.2.1
    let r0 := (((((((((s.regs.set .x26 8380417#32).set .t0 z0).set .t1 z1).set .t2 z2).set
      .gp (z0 * 58728449#32)).set .tp (z1 * 58728449#32)).set .s1 (z2 * 58728449#32)).set
      .a0 a0).set .a1 a1).set .a2 a2 |>.set .a3 a3 |>.set .ra ra
    let (y0, y1, y2, y3) := mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2
    ∃ L : LeakTrace 32, L.length = 26 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes e.1) 0#32)
        (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X10 = y0 ∧ st.ms.data.regs.X11 = y1 ∧
          st.ms.data.regs.X12 = y2 ∧ st.ms.data.regs.X13 = y3 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hsub := (mldsa_ntt_butterflies_subimages.2.2 e he).2.1
  have hoffProps : e.2.2.1 < 4096 ∧ e.2.2.1 % 2 = 0 := by
    simp only [residentNttEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbaseNat : (BitVec.ofNat 32 e.2.2.1).toNat = e.2.2.1 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.2.2.1 < 2 ^ 32)]
  have hsz96 : residentR4Gs3Subr.size = 96 := by decide
  have hret0 : fetchDecode Config.rv32imc residentR4Gs3Subr 0#32 (Int64.ofNat 94) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hret := fetchDecode_reloc (base := BitVec.ofNat 32 e.2.2.1)
    (by rw [hbaseNat, hsz96]; omega) (by rw [hbaseNat]; exact hoffProps.2) (by decide) hret0
  rw [hbaseNat] at hret
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let base : BitVec 32 := BitVec.ofNat 32 e.2.2.1
  let d0 : MachineData 32 :=
    { regs := ⟨ra, x2, z0 * 58728449#32, z1 * 58728449#32, z0, z1, z2, x8, z2 * 58728449#32,
        a0, a1, a2, a3, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25,
        8380417#32, x27, x28, x29, x30, x31⟩,
      dmem := dm, csrs := csrs }
  have hb1 := step_r4gs_bfly (subr := residentR4Gs3Subr) (off := e.2.2.1) (k := 0) (sz6 := 4)
    (rtmp := .a4) (ra' := .a0) (rb := .a1) (rz := .t2) (rzqi := .s1) hoffProps.1 hoffProps.2
    (by omega) (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d0 [] rfl rfl
  dsimp only at hb1
  generalize hd1 : ({ d0 with regs := _ } : MachineData 32) = d1 at hb1
  generalize hL1 : ([] ++ _ : LeakTrace 32) = L1 at hb1
  have hr1 : d1.regs.get .a0 = a0 + a1 ∧ d1.regs.get .a1 = rv32MontMul (a1 - a0) z2 ∧
      d1.regs.get .a2 = a2 ∧ d1.regs.get .a3 = a3 ∧
      d1.regs.get .t0 = z0 ∧ d1.regs.get .gp = z0 * 58728449#32 ∧
      d1.regs.get .t1 = z1 ∧ d1.regs.get .tp = z1 * 58728449#32 ∧
      d1.regs.get .x26 = 8380417#32 ∧ d1.regs.get .ra = ra := by
    rw [← hd1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb2 := step_r4gs_bfly (subr := residentR4Gs3Subr) (off := e.2.2.1) (k := 24) (sz6 := 4)
    (rtmp := .a4) (ra' := .a2) (rb := .a3) (rz := .t1) (rzqi := .tp) hoffProps.1 hoffProps.2
    (by omega) (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d1 L1 hr1.2.2.2.2.2.2.2.2.1 (by rw [hr1.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.1])
  dsimp only at hb2
  generalize hd2 : ({ d1 with regs := _ } : MachineData 32) = d2 at hb2
  generalize hL2 : (L1 ++ _ : LeakTrace 32) = L2 at hb2
  have hr2 : d2.regs.get .a0 = a0 + a1 ∧ d2.regs.get .a1 = rv32MontMul (a1 - a0) z2 ∧
      d2.regs.get .a2 = a2 + a3 ∧ d2.regs.get .a3 = rv32MontMul (a3 - a2) z1 ∧
      d2.regs.get .t0 = z0 ∧ d2.regs.get .gp = z0 * 58728449#32 ∧
      d2.regs.get .x26 = 8380417#32 ∧ d2.regs.get .ra = ra := by
    rw [← hd2]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.1,
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr1.2.2.1, hr1.2.2.2.1],
      by rw [RegFile.get_set_same _ (by decide), hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2⟩
  have hb3 := step_r4gs_bfly (subr := residentR4Gs3Subr) (off := e.2.2.1) (k := 48) (sz6 := 4)
    (rtmp := .a4) (ra' := .a0) (rb := .a2) (rz := .t0) (rzqi := .gp) hoffProps.1 hoffProps.2
    (by omega) (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d2 L2 hr2.2.2.2.2.2.2.1 (by rw [hr2.2.2.2.2.1, hr2.2.2.2.2.2.1])
  dsimp only at hb3
  generalize hd3 : ({ d2 with regs := _ } : MachineData 32) = d3 at hb3
  generalize hL3 : (L2 ++ _ : LeakTrace 32) = L3 at hb3
  have hr3 : d3.regs.get .a0 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
      d3.regs.get .a2 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.2.1 ∧
      d3.regs.get .a1 = rv32MontMul (a1 - a0) z2 ∧
      d3.regs.get .a3 = rv32MontMul (a3 - a2) z1 ∧
      d3.regs.get .t0 = z0 ∧ d3.regs.get .gp = z0 * 58728449#32 ∧
      d3.regs.get .x26 = 8380417#32 ∧ d3.regs.get .ra = ra := by
    rw [← hd3]; dsimp only [mldsaR4GsSpec]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr2.1, hr2.2.2.1],
      by rw [RegFile.get_set_same _ (by decide), hr2.1, hr2.2.2.1, hr2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2⟩
  have hb4 := step_r4gs_bfly (subr := residentR4Gs3Subr) (off := e.2.2.1) (k := 72) (sz6 := 2)
    (rtmp := .a4) (ra' := .a1) (rb := .a3) (rz := .t0) (rzqi := .gp) hoffProps.1 hoffProps.2
    (by omega) (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d3 L3 hr3.2.2.2.2.2.2.1 (by rw [hr3.2.2.2.2.1, hr3.2.2.2.2.2.1])
  dsimp only at hb4
  generalize hd4 : ({ d3 with regs := _ } : MachineData 32) = d4 at hb4
  generalize hL4 : (L3 ++ _ : LeakTrace 32) = L4 at hb4
  let Lall : LeakTrace 32 := L4 ++ [.fetch (base + 94#32) 2, .jalr (ra &&& ~~~1#32)]
  have hlen : Lall.length = 26 := by
    simp only [Lall, ← hL4, ← hL3, ← hL2, ← hL1, List.length_append, List.length_cons,
      List.length_nil]
  refine ⟨Lall, hlen, eventually_byteStepCT_subimage hsub ?_⟩
  change Eventually _ _ (⟨⟨d0, Int64.ofNat (e.2.2.1 + 0)⟩, []⟩ : MachineStateCT 32)
  refine eventually_bind hb1 ?_; rintro _ rfl
  refine eventually_bind hb2 ?_; rintro _ rfl
  refine eventually_bind hb3 ?_; rintro _ rfl
  refine eventually_bind hb4 ?_; rintro _ rfl
  refine step_jalr_ret_ct hret ?_
  have hraEq : d4.regs.X1 = ra := by
    rw [← hd4]
    change (((d3.regs.set _ _).set _ _).set _ _).get .ra = ra
    rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
      regFile_get_set_ne _ (by decide)]
    exact hr3.2.2.2.2.2.2.2
  have hdmem : d4.dmem = dm := by rw [← hd4, ← hd3, ← hd2, ← hd1]
  have hregs : d4.regs.X10 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).1 ∧
      d4.regs.X11 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.1 ∧
      d4.regs.X12 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.2.1 ∧
      d4.regs.X13 = (mldsaR4GsSpec a0 a1 a2 a3 z0 z1 z2).2.2.2 := by
    rw [← hd4]; dsimp only [mldsaR4GsSpec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a0 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr3.1
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a1 = _
      rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr3.2.2.1, hr3.2.2.2.1]
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a2 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr3.2.1
    · change (((d3.regs.set _ _).set _ _).set _ _).get .a3 = _
      rw [RegFile.get_set_same _ (by decide), hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1]
  rw [hraEq, reloc_pcStep hoffProps.1 (by decide)]
  exact ⟨rfl, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2, hdmem, rfl⟩

/-! ## 3. Kronecker `FNT-257` & `NTT-769` SWAR Unsigned Plantard (`swarUplantSubr`, 32 B) -/

private def swarUplantBlock : List (Nat × Instr) :=
  [ (4, ⟨.SRLI .s0 .s1 16⟩), (4, ⟨.AND .s1 .s1 .a1⟩),
    (4, ⟨.MUL .s0 .s0 .x27⟩), (4, ⟨.MUL .s1 .s1 .x27⟩),
    (4, ⟨.MULHU .s0 .s0 .gp⟩), (4, ⟨.MULHU .s1 .s1 .gp⟩),
    (4, ⟨.SLLI .s0 .s0 16⟩), (2, ⟨.OR .s0 .s0 .s1⟩) ]

/-- **`swarUplantSubr` (`32 B`, 9 instrs) Relocatable CT & Exact 2-Lane Plantard Correctness:**
Verified ONCE (`CtProfile.bao1x`), computes TWO simultaneous unsigned Plantard reductions
`(plantardU q lo zu, plantardU q hi zu)` packed into 32-bit `x8` (for BOTH `q = 257` in
`w7_fnt257_fused @ 0x00c0` and `q = 769` in `w7_ntt769_fused @ 0x00c8`!), directly linking
to `MlKemPlantardMath.plantardU_eq_mul_mod`, `fnt257_plantardU_exact`, and
`ntt769_plantardU_exact`! -/
theorem swar_uplant_ct_correct (img : BioCryptoImage) (off : Nat)
    (hsub : SubImageAt (bioImageTextBytes img) swarUplantSubr 0#32 (BitVec.ofNat 32 off))
    (hoff : off < 4096) (heven : off % 2 = 0)
    (packed zu q ra : BitVec 32) (hq : q.toNat < 2 ^ 16) (s : MachineData 32) :
    let lo : Nat := packed.toNat % 2 ^ 16
    let hi : Nat := packed.toNat / 2 ^ 16
    let r0 := ((((s.regs.set .s1 packed).set .a1 0x0000ffff#32).set .x27 zu).set .gp q).set .ra ra
    ∃ L : LeakTrace 32, L.length = 10 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes img) 0#32)
        (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X8.toNat % 2 ^ 16 = plantardU q.toNat lo zu.toNat ∧
          st.ms.data.regs.X8.toNat / 2 ^ 16 = plantardU q.toNat hi zu.toNat ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hbaseNat : (BitVec.ofNat 32 off).toNat = off := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  have hsz32 : swarUplantSubr.size = 32 := by decide
  have hchk0 : checkStraightLineBlock Config.rv32imc swarUplantSubr 0#32 (Int64.ofNat 0)
      swarUplantBlock = true := by decide
  have hchk := checkStraightLineBlock_reloc (base := BitVec.ofNat 32 off)
    (by rw [hbaseNat, hsz32]; omega) (by rw [hbaseNat]; exact heven) 0 swarUplantBlock
    (by decide) hchk0
  have hret0 : fetchDecode Config.rv32imc swarUplantSubr 0#32 (Int64.ofNat 30) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hret := fetchDecode_reloc (base := BitVec.ofNat 32 off)
    (by rw [hbaseNat, hsz32]; omega) (by rw [hbaseNat]; exact heven) (by decide) hret0
  rw [hbaseNat, Nat.add_zero] at hchk
  rw [hbaseNat] at hret
  let base : BitVec 32 := BitVec.ofNat 32 off
  let Lblk : LeakTrace 32 :=
    [ .fetch base 4, .fetch (base + 4#32) 4, .fetch (base + 8#32) 4, .fetch (base + 12#32) 4,
      .fetch (base + 16#32) 4, .fetch (base + 20#32) 4, .fetch (base + 24#32) 4,
      .fetch (base + 28#32) 2 ]
  let Lall : LeakTrace 32 := Lblk ++ [.fetch (base + 30#32) 2, .jalr (ra &&& ~~~1#32)]
  refine ⟨Lall, by simp [Lall, Lblk], eventually_byteStepCT_subimage hsub ?_⟩
  let hiV : BitVec 32 := packed >>> (16 % 32)
  let loV : BitVec 32 := packed &&& 0x0000ffff#32
  let pHi : BitVec 32 := rvMulhu (hiV * zu) q
  let pLo : BitVec 32 := rvMulhu (loV * zu) q
  let out : BitVec 32 := (pHi <<< (16 % 32)) ||| pLo
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  let rMid : RegFile 32 :=
    ⟨ra, x2, q, x4, x5, x6, x7, out, pLo, x10, 0x0000ffff#32, x12, x13, x14, x15, x16,
     x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, zu, x28, x29, x30, x31⟩
  have hblk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x swarUplantSubr
      (BitVec.ofNat 32 off))
      (· = ⟨⟨{ regs := rMid, dmem := dm, csrs := csrs }, Int64.ofNat (off + 30)⟩, Lblk⟩)
      ⟨⟨{ regs := (((((⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
          x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩ :
          RegFile 32).set .s1 packed).set .a1 0x0000ffff#32).set .x27 zu).set .gp q).set .ra ra,
          dmem := dm, csrs := csrs }, Int64.ofNat off⟩, []⟩ := by
    refine straightLineBlock_sound (block := swarUplantBlock) hchk ?_
    dsimp only [swarUplantBlock, execStraightLineCT, execDecodedCT, execDecoded,
      Instr.interp, Directive.interp, Operation.interp, MachineData.setReg, RegFile.get,
      RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
      List.cons_append, List.nil_append, rMid, Lblk, base, out, pHi, pLo, hiV, loV]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have h0 : Int64.ofNat off = Int64.ofNat (off + 0) := rfl
    rw [h0, reloc_pcAdd hoff (a := 0) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 4) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 8) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 12) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 16) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 20) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 24) (b := 4) (by decide),
      reloc_pcAdd hoff (a := 28) (b := 2) (by decide),
      reloc_pcStep hoff (k := 0) (by decide), reloc_pcStep hoff (k := 4) (by decide),
      reloc_pcStep hoff (k := 8) (by decide), reloc_pcStep hoff (k := 12) (by decide),
      reloc_pcStep hoff (k := 16) (by decide), reloc_pcStep hoff (k := 20) (by decide),
      reloc_pcStep hoff (k := 24) (by decide), reloc_pcStep hoff (k := 28) (by decide),
      BitVec.add_zero]
    rfl
  refine eventually_bind hblk ?_
  rintro _ rfl
  refine step_jalr_ret_ct hret ?_
  have hloV : loV.toNat = packed.toNat % 2 ^ 16 := by
    dsimp only [loV]; wnf_omega
  have hhiV : hiV.toNat = packed.toNat / 2 ^ 16 := by
    dsimp only [hiV]; wnf_omega
  have hpLo : pLo.toNat = plantardU q.toNat (packed.toNat % 2 ^ 16) zu.toNat := by
    dsimp only [pLo]; rw [rv32_plantardU_eq_math, hloV]
  have hpHi : pHi.toNat = plantardU q.toNat (packed.toNat / 2 ^ 16) zu.toNat := by
    dsimp only [pHi]; rw [rv32_plantardU_eq_math, hhiV]
  have hpLoLt : pLo.toNat < 2 ^ 16 := by
    rw [hpLo]
    by_cases hq0 : q.toNat = 0
    · simp [plantardU, hq0]
    · exact Nat.lt_trans (plantardU_lt q.toNat _ _ (by omega)) hq
  have hpHiLt : pHi.toNat < 2 ^ 16 := by
    rw [hpHi]
    by_cases hq0 : q.toNat = 0
    · simp [plantardU, hq0]
    · exact Nat.lt_trans (plantardU_lt q.toNat _ _ (by omega)) hq
  have houtNat : out.toNat = pHi.toNat * 2 ^ 16 + pLo.toNat := by
    dsimp only [out]
    have hloB : pLo.toNat < 65536 := hpLoLt
    have hhiB : pHi.toNat < 65536 := hpHiLt
    wnf_omega
  dsimp only [rMid, Lall]
  rw [reloc_pcStep hoff (k := 30) (by decide), houtNat]
  exact ⟨rfl, by rw [← hpLo]; omega, by rw [← hpHi]; omega, rfl, rfl⟩

/-- Concrete instantiation of `swar_uplant_ct_correct` for BOTH `w7_fnt257_fused` (`q = 257`)
and `w7_ntt769_fused` (`q = 769`), connecting straight to `MlKemPlantardMath`! -/
theorem w7_kronecker_swar_uplant_both_ct (packed z ra : BitVec 32) (s : MachineData 32) :
    let lo := packed.toNat % 2 ^ 16
    let hi := packed.toNat / 2 ^ 16
    (lo ≤ 512 → hi ≤ 512 →
      let zu257 := BitVec.ofNat 32 (makePlantardZu fnt257Q fnt257QInv32 z.toNat)
      let r0 := ((((s.regs.set .s1 packed).set .a1 0x0000ffff#32).set .x27 zu257).set
        .gp 257#32).set .ra ra
      ∃ L : LeakTrace 32, L.length = 10 ∧
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes w7_fnt257_fused)
          0#32)
          (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
            st.ms.data.regs.X8.toNat % 2 ^ 16 = (lo * z.toNat) % fnt257Q ∧
            st.ms.data.regs.X8.toNat / 2 ^ 16 = (hi * z.toNat) % fnt257Q ∧
            st.ms.data.dmem = s.dmem ∧ st.leak = L)
          ⟨⟨{ s with regs := r0 }, Int64.ofNat 0x00c0⟩, []⟩) ∧
    (lo ≤ 1538 → hi ≤ 1538 →
      let zu769 := BitVec.ofNat 32 (makePlantardZu ntt769Q ntt769QInv32 z.toNat)
      let r0 := ((((s.regs.set .s1 packed).set .a1 0x0000ffff#32).set .x27 zu769).set
        .gp 769#32).set .ra ra
      ∃ L : LeakTrace 32, L.length = 10 ∧
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes w7_ntt769_fused)
          0#32)
          (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
            st.ms.data.regs.X8.toNat % 2 ^ 16 = (lo * z.toNat) % ntt769Q ∧
            st.ms.data.regs.X8.toNat / 2 ^ 16 = (hi * z.toNat) % ntt769Q ∧
            st.ms.data.dmem = s.dmem ∧ st.leak = L)
          ⟨⟨{ s with regs := r0 }, Int64.ofNat 0x00c8⟩, []⟩) := by
  refine ⟨fun hlo hhi => ?_, fun hlo hhi => ?_⟩
  · have hzuLt : makePlantardZu fnt257Q fnt257QInv32 z.toNat < 2 ^ 32 :=
      Nat.mod_lt _ (by decide)
    obtain ⟨L, hL, hev⟩ := swar_uplant_ct_correct w7_fnt257_fused 0x00c0
      mldsa_kronecker_subimages.2.1 (by decide) (by decide) packed
      (BitVec.ofNat 32 (makePlantardZu fnt257Q fnt257QInv32 z.toNat)) 257#32 ra (by decide) s
    refine ⟨L, hL, eventually_mono hev fun st ⟨hpc, h1, h2, hdm, hlk⟩ => ?_⟩
    have hzn : (BitVec.ofNat 32 (makePlantardZu fnt257Q fnt257QInv32 z.toNat)).toNat =
        makePlantardZu fnt257Q fnt257QInv32 z.toNat := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzuLt]
    rw [hzn, show (257#32 : BitVec 32).toNat = fnt257Q from rfl] at h1 h2
    exact ⟨hpc, h1.trans (fnt257_plantardU_exact _ z.toNat (by omega)).1,
      h2.trans (fnt257_plantardU_exact _ z.toNat (by omega)).1, hdm, hlk⟩
  · have hzuLt : makePlantardZu ntt769Q ntt769QInv32 z.toNat < 2 ^ 32 :=
      Nat.mod_lt _ (by decide)
    obtain ⟨L, hL, hev⟩ := swar_uplant_ct_correct w7_ntt769_fused 0x00c8
      mldsa_kronecker_subimages.2.2.2.1 (by decide) (by decide) packed
      (BitVec.ofNat 32 (makePlantardZu ntt769Q ntt769QInv32 z.toNat)) 769#32 ra (by decide) s
    refine ⟨L, hL, eventually_mono hev fun st ⟨hpc, h1, h2, hdm, hlk⟩ => ?_⟩
    have hzn : (BitVec.ofNat 32 (makePlantardZu ntt769Q ntt769QInv32 z.toNat)).toNat =
        makePlantardZu ntt769Q ntt769QInv32 z.toNat := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzuLt]
    rw [hzn, show (769#32 : BitVec 32).toNat = ntt769Q from rfl] at h1 h2
    exact ⟨hpc, h1.trans (ntt769_plantardU_exact _ z.toNat (by omega)).1,
      h2.trans (ntt769_plantardU_exact _ z.toNat (by omega)).1, hdm, hlk⟩

/-! ## 4. Shared 44-Binary ML-DSA `q = 8380417` Radix-4 CT Butterfly (`mldsaR4CtSubr`, 112 B) -/

/-- Helper: 2-instruction twiddle load + Montgomery `z * QINV` step
(`lw/c.lw x14, disp(x12); mul x15, x14, x13`) inside `mldsaR4CtSubr`. -/
private theorem step_load_tw_qinv {off k szLw disp : Nat} {ptw : BitVec 32} {z : UInt32}
    {R : Mem 32 → Prop} (hoff : off < 4096) (heven : off % 2 = 0) (hk : k + 8 ≤ 112)
    (hszLw : szLw = 4 ∨ szLw = 2)
    (hfd1 : fetchDecode Config.rv32imc mldsaR4CtSubr 0#32 (Int64.ofNat k) =
      some (szLw, ⟨.LW .a4 ⟨.a2, .int64 (Int64.ofNat disp)⟩⟩))
    (hfd2 : fetchDecode Config.rv32imc mldsaR4CtSubr 0#32 (Int64.ofNat (k + szLw)) =
      some (4, ⟨.MUL .a5 .a4 .a3⟩))
    (d : MachineData 32) (tr : LeakTrace 32)
    (hp : d.regs.get .a2 = ptw) (hqi : d.regs.get .a3 = 58728449#32)
    (hdisp : disp = 0 ∨ disp = 4 ∨ disp = 8)
    (hmem : d.dmem =⋆ Eq (z.At (ptw + BitVec.ofNat 32 disp)) ⋆ R)
    (hal : isAligned .W32 (ptw + BitVec.ofNat 32 disp) = true) :
    let base : BitVec 32 := BitVec.ofNat 32 off
    let r' := (d.regs.set .a4 z.toBitVec).set .a5 (z.toBitVec * 58728449#32)
    let L := tr ++ [ .fetch (base + BitVec.ofNat 32 k) szLw,
      .load (ptw + BitVec.ofNat 32 disp) .W32,
      .fetch (base + BitVec.ofNat 32 (k + szLw)) 4 ]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x mldsaR4CtSubr base)
      (· = ⟨⟨{ d with regs := r' }, Int64.ofNat (off + (k + szLw + 4))⟩, L⟩)
      ⟨⟨d, Int64.ofNat (off + k)⟩, tr⟩ := by
  have hbaseNat : (BitVec.ofNat 32 off).toNat = off := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  have hsz112 : mldsaR4CtSubr.size = 112 := by decide
  have hfd1' := fetchDecode_reloc (base := BitVec.ofNat 32 off) (by rw [hbaseNat, hsz112]; omega)
    (by rw [hbaseNat]; exact heven) (by omega) hfd1
  have hfd2' := fetchDecode_reloc (base := BitVec.ofNat 32 off) (by rw [hbaseNat, hsz112]; omega)
    (by rw [hbaseNat]; exact heven) (by omega) hfd2
  rw [hbaseNat] at hfd1' hfd2'
  have hdispEq : BitVec.setWidth 32 (Int64.toBitVec (Int64.ofNat disp)) = BitVec.ofNat 32 disp := by
    rcases hdisp with rfl | rfl | rfl <;> decide
  refine byteStepCT_fetch_step hfd1' ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, MachineData.setReg, Operation.leakEvents, Operation.ctClass,
    CtProfile.bao1x, Config.rv32imc, Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits,
    Kraken.Effects.All, List.cons_append, List.nil_append]
  rw [hp, show BitVec.setWidth 32 (Int64.toBitVec (Int64.ofNat disp)) = BitVec.ofNat 32 disp from
    hdispEq, load_all_u32_sep (v := z) hmem hal]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  rw [BitVec.signExtend_eq, reloc_pcAdd hoff (a := k) (b := szLw) (by omega),
    reloc_pcStep hoff (k := k) (by omega)]
  refine byteStepCT_fetch_step hfd2' ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MachineData.setReg, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
    Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  have g1 : (d.regs.set .a4 z.toBitVec).get .a4 = z.toBitVec := RegFile.get_set_same _ (by decide) _
  have g2 : (d.regs.set .a4 z.toBitVec).get .a3 = 58728449#32 := by
    rw [regFile_get_set_ne _ (by decide), hqi]
  rw [g1, g2, reloc_pcAdd hoff (a := k + szLw) (b := 4) (by omega),
    reloc_pcStep hoff (k := k + szLw) (by omega)]
  exact .done _ (by simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc])

/-- **`mldsaR4CtSubr` (`112 B`) Relocatable CT & Functional Correctness across ALL 44 W7 ML-DSA
Binaries (`w7_ver{44,65,87}`, `w7_rm{44,65,87}_{i32,ovl}`, `w7_u{44,65}_sign`):**
Loads twiddles `(z0, z1, z2)` from `0/4/8(x12)`, computes exact `mldsaR4CtSpec x7 x8 x9 x10
z0 z1 z2` in `(x7, x8, x9, x10)` with constant 35-event secret-independent trace (`CtProfile.bao1x`)
and exact modular congruence mod `8380417` via `mldsaR4CtSpec_mod_eq`! -/
theorem mldsa_r4_ct_ct_correct (img : BioCryptoImage) (off : Nat)
    (hsub : SubImageAt (bioImageTextBytes img) mldsaR4CtSubr 0#32 (BitVec.ofNat 32 off))
    (hoff : off < 4096) (heven : off % 2 = 0)
    (a0 a1 a2 a3 ptw ra : BitVec 32) (z0 z1 z2 : UInt32) (R : Mem 32 → Prop)
    (s : MachineData 32) (hal : isAligned .W32 ptw = true)
    (hmem : s.dmem =⋆ Eq (z0.At ptw) ⋆ Eq (z1.At (ptw + 4#32)) ⋆ Eq (z2.At (ptw + 8#32)) ⋆ R) :
    let r0 := (((((((s.regs.set .x26 8380417#32).set .a3 58728449#32).set .a2 ptw).set
      .t2 a0).set .s0 a1).set .s1 a2).set .a0 a3).set .ra ra
    let (y0, y1, y2, y3) := mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec
    ∃ L : LeakTrace 32, L.length = 35 ∧
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (bioImageTextBytes img) 0#32)
        (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.X7 = y0 ∧ st.ms.data.regs.X8 = y1 ∧
          st.ms.data.regs.X9 = y2 ∧ st.ms.data.regs.X10 = y3 ∧
          st.ms.data.dmem = s.dmem ∧ st.leak = L)
        ⟨⟨{ s with regs := r0 }, Int64.ofNat off⟩, []⟩ := by
  have hbaseNat : (BitVec.ofNat 32 off).toNat = off := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  have hsz112 : mldsaR4CtSubr.size = 112 := by decide
  have hret0 : fetchDecode Config.rv32imc mldsaR4CtSubr 0#32 (Int64.ofNat 110) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hret := fetchDecode_reloc (base := BitVec.ofNat 32 off)
    (by rw [hbaseNat, hsz112]; omega) (by rw [hbaseNat]; exact heven) (by decide) hret0
  rw [hbaseNat] at hret
  have hal4 : isAligned .W32 (ptw + 4#32) = true := by
    rw [isAligned_iff_mod] at hal ⊢
    dsimp only [MemWidth.bytes] at hal ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := ptw.isLt; omega
  have hal8 : isAligned .W32 (ptw + 8#32) = true := by
    rw [isAligned_iff_mod] at hal ⊢
    dsimp only [MemWidth.bytes] at hal ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := ptw.isLt; omega
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only at hmem
  let base : BitVec 32 := BitVec.ofNat 32 off
  let d0 : MachineData 32 :=
    { regs := ⟨ra, x2, x3, x4, x5, x6, a0, a1, a2, a3, x11, ptw, 58728449#32, x14, x15, x16,
        x17, x18, x19, x20, x21, x22, x23, x24, x25, 8380417#32, x27, x28, x29, x30, x31⟩,
      dmem := dm, csrs := csrs }
  have hmem0 : dm =⋆ Eq (z0.At (ptw + BitVec.ofNat 32 0)) ⋆
      (Eq (z1.At (ptw + 4#32)) ⋆ Eq (z2.At (ptw + 8#32)) ⋆ R) := by
    rw [BitVec.add_zero]; ecancel
  have hmem4 : dm =⋆ Eq (z1.At (ptw + BitVec.ofNat 32 4)) ⋆
      (Eq (z0.At ptw) ⋆ Eq (z2.At (ptw + 8#32)) ⋆ R) := by ecancel
  have hmem8 : dm =⋆ Eq (z2.At (ptw + BitVec.ofNat 32 8)) ⋆
      (Eq (z0.At ptw) ⋆ Eq (z1.At (ptw + 4#32)) ⋆ R) := by ecancel
  have hl0 := step_load_tw_qinv (off := off) (k := 0) (szLw := 4) (disp := 0) hoff heven
    (by decide) (Or.inl rfl) (by decide) (by decide) d0 [] rfl rfl (Or.inl rfl) hmem0
    (by rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]; exact hal)
  dsimp only at hl0
  generalize hd1 : ({ d0 with regs := _ } : MachineData 32) = d1 at hl0
  generalize hL1 : ([] ++ _ : LeakTrace 32) = L1 at hl0
  have hb1 := step_r4ct_bfly (subr := mldsaR4CtSubr) (off := off) (k := 8) (sz6 := 4)
    (rtmp := .x27) (ra' := .t2) (rb := .s1) (rz := .a4) (rzqi := .a5) hoff heven
    (by decide) (by omega) (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d1 L1
    (by rw [← hd1]; rfl) (by rw [← hd1]; rfl)
  dsimp only at hb1
  generalize hd2 : ({ d1 with regs := _ } : MachineData 32) = d2 at hb1
  generalize hL2 : (L1 ++ _ : LeakTrace 32) = L2 at hb1
  have hr2 : d2.regs.get .t2 = a0 + rv32MontMul a2 z0.toBitVec ∧
      d2.regs.get .s1 = a0 - rv32MontMul a2 z0.toBitVec ∧ d2.regs.get .s0 = a1 ∧
      d2.regs.get .a0 = a3 ∧ d2.regs.get .a4 = z0.toBitVec ∧
      d2.regs.get .a5 = z0.toBitVec * 58728449#32 ∧ d2.regs.get .a2 = ptw ∧
      d2.regs.get .a3 = 58728449#32 ∧ d2.regs.get .x26 = 8380417#32 ∧ d2.regs.get .ra = ra ∧
      d2.dmem = dm := by
    rw [← hd2, ← hd1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb2 := step_r4ct_bfly (subr := mldsaR4CtSubr) (off := off) (k := 32) (sz6 := 2)
    (rtmp := .x27) (ra' := .s0) (rb := .a0) (rz := .a4) (rzqi := .a5) hoff heven
    (by decide) (by omega) (by decide) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d2 L2
    hr2.2.2.2.2.2.2.2.2.1 (by rw [hr2.2.2.2.2.1, hr2.2.2.2.2.2.1])
  dsimp only at hb2
  generalize hd3 : ({ d2 with regs := _ } : MachineData 32) = d3 at hb2
  generalize hL3 : (L2 ++ _ : LeakTrace 32) = L3 at hb2
  have hr3 : d3.regs.get .t2 = a0 + rv32MontMul a2 z0.toBitVec ∧
      d3.regs.get .s1 = a0 - rv32MontMul a2 z0.toBitVec ∧
      d3.regs.get .s0 = a1 + rv32MontMul a3 z0.toBitVec ∧
      d3.regs.get .a0 = a1 - rv32MontMul a3 z0.toBitVec ∧
      d3.regs.get .a2 = ptw ∧ d3.regs.get .a3 = 58728449#32 ∧
      d3.regs.get .x26 = 8380417#32 ∧ d3.regs.get .ra = ra ∧ d3.dmem = dm := by
    rw [← hd3]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.1,
      by rw [RegFile.get_set_same _ (by decide), hr2.2.2.1, hr2.2.2.2.1, hr2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr2.2.2.1, hr2.2.2.2.1, hr2.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr2.2.2.2.2.2.2.2.2.2.1,
      hr2.2.2.2.2.2.2.2.2.2.2⟩
  have hl4 := step_load_tw_qinv (off := off) (k := 54) (szLw := 2) (disp := 4) hoff heven
    (by decide) (Or.inr rfl) (by decide) (by decide) d3 L3
    hr3.2.2.2.2.1 hr3.2.2.2.2.2.1 (Or.inr (Or.inl rfl)) (hr3.2.2.2.2.2.2.2.2 ▸ hmem4) hal4
  dsimp only at hl4
  generalize hd4 : ({ d3 with regs := _ } : MachineData 32) = d4 at hl4
  generalize hL4 : (L3 ++ _ : LeakTrace 32) = L4 at hl4
  have hr4 : d4.regs.get .t2 = a0 + rv32MontMul a2 z0.toBitVec ∧
      d4.regs.get .s1 = a0 - rv32MontMul a2 z0.toBitVec ∧
      d4.regs.get .s0 = a1 + rv32MontMul a3 z0.toBitVec ∧
      d4.regs.get .a0 = a1 - rv32MontMul a3 z0.toBitVec ∧
      d4.regs.get .a4 = z1.toBitVec ∧ d4.regs.get .a5 = z1.toBitVec * 58728449#32 ∧
      d4.regs.get .a2 = ptw ∧ d4.regs.get .a3 = 58728449#32 ∧
      d4.regs.get .x26 = 8380417#32 ∧ d4.regs.get .ra = ra ∧ d4.dmem = dm := by
    rw [← hd4]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr3.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr3.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr3.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr3.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      RegFile.get_set_same _ (r := .a5) (by decide) _,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr3.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr3.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr3.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr3.2.2.2.2.2.2.2.1,
      hr3.2.2.2.2.2.2.2.2⟩
  have hb3 := step_r4ct_bfly (subr := mldsaR4CtSubr) (off := off) (k := 60) (sz6 := 2)
    (rtmp := .x27) (ra' := .t2) (rb := .s0) (rz := .a4) (rzqi := .a5) hoff heven
    (by decide) (by omega) (by decide) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d4 L4
    hr4.2.2.2.2.2.2.2.2.1 (by rw [hr4.2.2.2.2.1, hr4.2.2.2.2.2.1])
  dsimp only at hb3
  generalize hd5 : ({ d4 with regs := _ } : MachineData 32) = d5 at hb3
  generalize hL5 : (L4 ++ _ : LeakTrace 32) = L5 at hb3
  have hr5 : d5.regs.get .t2 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).1 ∧
      d5.regs.get .s0 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).2.1 ∧
      d5.regs.get .s1 = a0 - rv32MontMul a2 z0.toBitVec ∧
      d5.regs.get .a0 = a1 - rv32MontMul a3 z0.toBitVec ∧
      d5.regs.get .a2 = ptw ∧ d5.regs.get .a3 = 58728449#32 ∧
      d5.regs.get .x26 = 8380417#32 ∧ d5.regs.get .ra = ra ∧ d5.dmem = dm := by
    rw [← hd5]; dsimp only [mldsaR4CtSpec]
    exact ⟨by rw [RegFile.get_set_same _ (by decide), hr4.1, hr4.2.2.1, hr4.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr4.1, hr4.2.2.1, hr4.2.2.2.2.1],
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.2.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr4.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2⟩
  have hl8 := step_load_tw_qinv (off := off) (k := 82) (szLw := 2) (disp := 8) hoff heven
    (by decide) (Or.inr rfl) (by decide) (by decide) d5 L5
    hr5.2.2.2.2.1 hr5.2.2.2.2.2.1 (Or.inr (Or.inr rfl)) (hr5.2.2.2.2.2.2.2.2 ▸ hmem8) hal8
  dsimp only at hl8
  generalize hd6 : ({ d5 with regs := _ } : MachineData 32) = d6 at hl8
  generalize hL6 : (L5 ++ _ : LeakTrace 32) = L6 at hl8
  have hr6 : d6.regs.get .t2 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).1 ∧
      d6.regs.get .s0 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).2.1 ∧
      d6.regs.get .s1 = a0 - rv32MontMul a2 z0.toBitVec ∧
      d6.regs.get .a0 = a1 - rv32MontMul a3 z0.toBitVec ∧
      d6.regs.get .a4 = z2.toBitVec ∧ d6.regs.get .a5 = z2.toBitVec * 58728449#32 ∧
      d6.regs.get .x26 = 8380417#32 ∧ d6.regs.get .ra = ra ∧ d6.dmem = dm := by
    rw [← hd6]
    exact ⟨by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr5.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr5.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr5.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]; exact hr5.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      RegFile.get_set_same _ (r := .a5) (by decide) _,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr5.2.2.2.2.2.2.1,
      by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
         exact hr5.2.2.2.2.2.2.2.1,
      hr5.2.2.2.2.2.2.2.2⟩
  have hb4 := step_r4ct_bfly (subr := mldsaR4CtSubr) (off := off) (k := 88) (sz6 := 2)
    (rtmp := .x27) (ra' := .s1) (rb := .a0) (rz := .a4) (rzqi := .a5) hoff heven
    (by decide) (by omega) (by decide) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d6 L6
    hr6.2.2.2.2.2.2.1 (by rw [hr6.2.2.2.2.1, hr6.2.2.2.2.2.1])
  dsimp only at hb4
  generalize hd7 : ({ d6 with regs := _ } : MachineData 32) = d7 at hb4
  generalize hL7 : (L6 ++ _ : LeakTrace 32) = L7 at hb4
  let Lall : LeakTrace 32 := L7 ++ [.fetch (base + 110#32) 2, .jalr (ra &&& ~~~1#32)]
  have hlen : Lall.length = 35 := by
    simp only [Lall, ← hL7, ← hL6, ← hL5, ← hL4, ← hL3, ← hL2, ← hL1, List.length_append,
      List.length_cons, List.length_nil]
  refine ⟨Lall, hlen, eventually_byteStepCT_subimage hsub ?_⟩
  change Eventually _ _ (⟨⟨d0, Int64.ofNat (off + 0)⟩, []⟩ : MachineStateCT 32)
  refine eventually_bind hl0 ?_; rintro _ rfl
  refine eventually_bind hb1 ?_; rintro _ rfl
  refine eventually_bind hb2 ?_; rintro _ rfl
  refine eventually_bind hl4 ?_; rintro _ rfl
  refine eventually_bind hb3 ?_; rintro _ rfl
  refine eventually_bind hl8 ?_; rintro _ rfl
  refine eventually_bind hb4 ?_; rintro _ rfl
  refine step_jalr_ret_ct hret ?_
  have hraEq : d7.regs.X1 = ra := by
    rw [← hd7]
    change (((d6.regs.set _ _).set _ _).set _ _).get .ra = ra
    rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
      regFile_get_set_ne _ (by decide)]
    exact hr6.2.2.2.2.2.2.2.1
  have hdmem : d7.dmem = dm := by rw [← hd7]; exact hr6.2.2.2.2.2.2.2.2
  have hregs : d7.regs.X7 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).1 ∧
      d7.regs.X8 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).2.1 ∧
      d7.regs.X9 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).2.2.1 ∧
      d7.regs.X10 = (mldsaR4CtSpec a0 a1 a2 a3 z0.toBitVec z1.toBitVec z2.toBitVec).2.2.2 := by
    rw [← hd7]; dsimp only [mldsaR4CtSpec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (((d6.regs.set _ _).set _ _).set _ _).get .t2 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr6.1
    · change (((d6.regs.set _ _).set _ _).set _ _).get .s0 = _
      rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide),
        regFile_get_set_ne _ (by decide)]; exact hr6.2.1
    · change (((d6.regs.set _ _).set _ _).set _ _).get .s1 = _
      rw [RegFile.get_set_same _ (by decide), hr6.2.2.1, hr6.2.2.2.1, hr6.2.2.2.2.1]
    · change (((d6.regs.set _ _).set _ _).set _ _).get .a0 = _
      rw [regFile_get_set_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr6.2.2.1, hr6.2.2.2.1, hr6.2.2.2.2.1]
  rw [hraEq, reloc_pcStep hoff (by decide)]
  exact ⟨rfl, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2, hdmem, rfl⟩

/-- Every single one of the 44 W7 ML-DSA binaries (`40` radix-8 + `4` `w7_ver87_c{0..3}`)
contains `mldsaR4CtSubr` as a certified `SubImageAt` at its exact offset `e.2`! -/
theorem mldsaR4CtSubr_in_all44 :
    (∀ e ∈ mldsaR8AllEntries,
      SubImageAt (bioImageTextBytes e.1) mldsaR4CtSubr 0#32 (BitVec.ofNat 32 e.2)) ∧
    (∀ e ∈ mldsaVer87R4Entries,
      SubImageAt (bioImageTextBytes e.1) mldsaR4CtSubr 0#32 (BitVec.ofNat 32 e.2)) := by
  have h1 : SubImageAt mldsaR8AllSubr mldsaR4CtSubr 0#32 0#32 :=
    subImageAt_of_check (by decide +kernel)
  have h2 : SubImageAt mldsaVer87R4Subr mldsaR4CtSubr 0#32 0#32 :=
    subImageAt_of_check (by decide +kernel)
  have hshift : ∀ (img sub : ByteArray) (off : Nat),
      SubImageAt img sub 0#32 (BitVec.ofNat 32 off) →
      SubImageAt sub mldsaR4CtSubr 0#32 0#32 →
      SubImageAt img mldsaR4CtSubr 0#32 (BitVec.ofNat 32 off) := fun img sub off hA hB => by
    rcases hA with ⟨hf, hle, hhi, hbA⟩
    rcases hB with ⟨_, _, hsz, hbB⟩
    refine ⟨hf, hle, by omega, fun i hi => ?_⟩
    rw [hbA i (by omega)]
    simpa using hbB i hi
  exact ⟨fun e he => hshift _ _ _ (mldsa_ntt_butterflies_subimages.1 e he) h1,
    fun e he => hshift _ _ _ (mldsa_ntt_butterflies_subimages.2.1 e he) h2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
