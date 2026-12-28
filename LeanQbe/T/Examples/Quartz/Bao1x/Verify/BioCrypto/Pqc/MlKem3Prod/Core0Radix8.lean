/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0InttMath
import Kraken.RISCV.Regs

/-!
# Core 0 Radix-8 SWAR NTT Machine-Code Proof (`MlKem3Prod.Core0Ntt`)

Verified directly on `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`), `KrakenKit.ByteCtStep`,
`Kraken.SeparationMem`, and `Kraken.tailrec_loop` over the exact assembled slice
`c0NttFullBytes := c0Subr 0x1f0 0x44c` (`.L_swar_pl` + `.L_radix8_ct` + `.L_ntt_poly_a`):

1. **`radix8_ct_spec` (`0x210..0x2fc`)**: exact 8-point SWAR Radix-8 CT butterfly
   (`swarRadix8`) with fixed `CtProfile.bao1x` trace `radix8Leak`.
2. **`ntt_poly_a_ct_spec` (`0x2fc..0x44c`)**: full 7-layer SWAR Radix-8 NTT
   (pre-bias `+7q` on lower half, Pass 1 L0..L2, Pass 2 L3..L5, Pass 3 L6) producing
   `fwNttWords polyA`, preserving `Core0RegInv`, `st[0..5]`, `.rodata`, and frame `R`,
   with fixed secret-independent `CtProfile.bao1x` trace `nttPolyALeak ra`.
3. **`ntt_poly_a_matches_ref`**: connects `ntt_poly_a_ct_spec` via `fwNttWords_eq_ntt`
   to `BoringSsl.Ref.MlKem768.ntt` with every output lane in `[7, 49931]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Contiguous NTT Subimage, Address Helpers, & `.L_swar_pl` Bridge -/

abbrev c0NttFullBytes : ByteArray := c0Subr 0x1f0 0x44c

theorem c0NttFullBytes_sub : SubImageAt c0TextBytes c0NttFullBytes 0#32 0x1f0#32 :=
  c0Subr_subImageAt 0x1f0 0x44c (by decide) (by decide)

private theorem c0SwarPl_in_nttFull : SubImageAt c0NttFullBytes c0SwarPlBytes 0x1f0#32 0x1f0#32 :=
  by
  have h1 : c0SwarPlBytes.size = 0x20 := c0Subr_size 0x1f0 0x210
  have h2 : c0NttFullBytes.size = 0x25c := c0Subr_size 0x1f0 0x44c
  refine ⟨by rw [h2]; decide, by decide, by rw [h1, h2]; decide, fun i hi => ?_⟩
  have hi' : i < 0x20 := by omega
  have ha := (c0Subr_subImageAt 0x1f0 0x44c (by decide) (by decide)).2.2.2 i (by rw [h2]; omega)
  have hb := (c0Subr_subImageAt 0x1f0 0x210 (by decide) (by decide)).2.2.2 i hi
  simp only [show (0x1f0#32).toNat - (0x1f0#32).toNat = 0 by decide, Nat.zero_add]
  exact ha.symm.trans hb

/-- Lift `swar_pl_ct_spec` into `c0NttFullBytes`. -/
private theorem swar_pl_in_ntt (d : MachineData 32) (ra w zu : BitVec 32) (k₀ : LeakTrace 32)
    (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx3 : d.regs.get .x3 = c0Q)
    (hx9 : d.regs.get .x9 = w) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx27 : d.regs.get .x27 = zu) :
    let loOut := BitVec.ofNat 32 (plantardU mlkemQ (swarLo16 w.toNat) zu.toNat)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs = (d.regs.set .x9 loOut).set .x8 (swarPlantard32 w zu) ∧
        st.leak = k₀ ++ swarPlLeak ra)
      ⟨⟨d, Int64.ofNat 0x1f0⟩, k₀⟩ :=
  eventually_byteStepCT_subimage c0SwarPl_in_nttFull
    (swar_pl_ct_spec d ra w zu k₀ heven hx1 hx3 hx9 hx11 hx27)

/-- Zeta pointer in `.rodata`: `ZETAS_UP[k]` lives at `c0RodataBase + 48 + 2 * k`. -/
def c0ZetaPtr (k : Nat) : BitVec 32 :=
  c0RodataBase + BitVec.ofNat 32 (48 + 2 * k)

theorem int64_ofNat_toBitVec (n : Nat) : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  simp [Int64.ofNat, Int64.toBitVec, BitVec.ofNat]

theorem c0ZetaPtr_eq_rodata (k : Nat) :
    c0ZetaPtr k = c0RodataBase + BitVec.ofNat 32 (2 * (24 + k)) := by
  unfold c0ZetaPtr; congr 2; omega

theorem c0ZetaPtr_off_bv (k n : Nat) :
    c0ZetaPtr k + BitVec.ofNat 32 (2 * n) =
      c0RodataBase + BitVec.ofNat 32 (2 * (24 + (k + n))) := by
  unfold c0ZetaPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem c0ZetaPtr_off_aligned_bv (k n : Nat) (hkn : k + n < 128) :
    isAligned .W16 (c0ZetaPtr k + BitVec.ofNat 32 (2 * n)) = true := by
  rw [c0ZetaPtr_off_bv k n]
  apply isAligned_W16_of_mod2
  unfold c0RodataBase
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * (24 + (k + n)) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0xa04 + 2 * (24 + (k + n)) < 2 ^ 32)]
  omega

theorem c0ZetaPtr_aligned (k : Nat) (hk : k < 128) :
    isAligned .W16 (c0ZetaPtr k) = true := by
  apply isAligned_W16_of_mod2
  unfold c0ZetaPtr c0RodataBase
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 48 + 2 * k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0xa04 + (48 + 2 * k) < 2 ^ 32)]
  omega

theorem c0PolyA_step_bv (j dW : Nat) :
    (c0PolyABase + BitVec.ofNat 32 (4 * j)) + BitVec.ofNat 32 (4 * dW) =
      c0PolyABase + BitVec.ofNat 32 (4 * (j + dW)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

theorem c0PolyA_aligned (idx : Nat) (h : idx < 128) :
    isAligned .W32 (c0PolyABase + BitVec.ofNat 32 (4 * idx)) = true := by
  apply isAligned_W32_of_mod4
  unfold c0PolyABase
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0xc00 + 4 * idx < 2 ^ 32)]
  omega

theorem c0Zeta_mul_eq (k : Nat) (hk : k < 128) :
    (words32GetHalf c0RodataWords (24 + k) (by rw [c0RodataWords_length]; omega)).zeroExtend 32 *
      c0QInv = zZu k :=
  c0ZetasUp_mul_qinv ⟨k, hk⟩

theorem ofBitVec_ofNat32_eq (n : Nat) (hn : n < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 n).zeroExtend 64) = Int64.ofNat n := by
  apply Int64.toBitVec_inj.mp
  rw [int64_ofNat_toBitVec]
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem bne_polyA_eq (a b : Nat) (ha : a ≤ 128) (hb : b ≤ 128) :
    (c0PolyABase + BitVec.ofNat 32 (4 * a) != c0PolyABase + BitVec.ofNat 32 (4 * b)) = (a != b) :=
      by
  have h : (c0PolyABase + BitVec.ofNat 32 (4 * a) = c0PolyABase + BitVec.ofNat 32 (4 * b)) ↔ a =
    b := by
    constructor
    · intro heq
      have h1 := congrArg BitVec.toNat heq
      simp only [c0PolyABase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * b < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0xc00 + 4 * a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 0xc00 + 4 * b < 2 ^ 32)] at h1
      omega
    · intro h; subst h; rfl
  by_cases hab : a = b
  · subst hab; simp
  · have hne : c0PolyABase + BitVec.ofNat 32 (4 * a) ≠ c0PolyABase + BitVec.ofNat 32 (4 * b) :=
      fun heq => hab (h.mp heq)
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hab]

/-! ## 2. `.L_radix8_ct` (`0x210..0x2fc`): 3-Stage SWAR Radix-8 CT Butterfly -/

def radix8S0Leak (zp0 : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x210#32 2, .store (c0StackBase + 28#32) .W32
  , .fetch 0x212#32 2, .load (c0StackBase + 32#32) .W32
  , .fetch 0x214#32 4, .load zp0 .W16
  , .fetch 0x218#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x21c#32 4, .fetch 0x220#32 2, .fetch 0x222#32 2, .jump ] ++ swarPlLeak 0x224#32 ++
  [ .fetch 0x224#32 4, .fetch 0x228#32 4, .fetch 0x22c#32 2, .fetch 0x22e#32 2, .jump ] ++
    swarPlLeak 0x230#32 ++
  [ .fetch 0x230#32 4, .fetch 0x234#32 4, .fetch 0x238#32 2, .fetch 0x23a#32 2, .jump ] ++
    swarPlLeak 0x23c#32 ++
  [ .fetch 0x23c#32 4, .fetch 0x240#32 4, .fetch 0x244#32 2, .fetch 0x246#32 2, .jump ] ++
    swarPlLeak 0x248#32 ++
  [ .fetch 0x248#32 4, .fetch 0x24c#32 2, .load (c0StackBase + 36#32) .W32, .fetch 0x24e#32 2 ]

def radix8S1Leak (zp1 : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x250#32 4, .load zp1 .W16
  , .fetch 0x254#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x258#32 4, .fetch 0x25c#32 2, .fetch 0x25e#32 2, .jump ] ++ swarPlLeak 0x260#32 ++
  [ .fetch 0x260#32 4, .fetch 0x264#32 4, .fetch 0x268#32 2, .fetch 0x26a#32 2, .jump ] ++
    swarPlLeak 0x26c#32 ++
  [ .fetch 0x26c#32 4, .fetch 0x270#32 4
  , .fetch 0x274#32 4, .load (zp1 + 2#32) .W16
  , .fetch 0x278#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x27c#32 4, .fetch 0x280#32 2, .fetch 0x282#32 2, .jump ] ++ swarPlLeak 0x284#32 ++
  [ .fetch 0x284#32 4, .fetch 0x288#32 4, .fetch 0x28c#32 2, .fetch 0x28e#32 2, .jump ] ++
    swarPlLeak 0x290#32 ++
  [ .fetch 0x290#32 4, .fetch 0x294#32 2, .load (c0StackBase + 40#32) .W32, .fetch 0x296#32 2 ]

def radix8S2Leak (ra zp2 : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x298#32 4, .load zp2 .W16
  , .fetch 0x29c#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x2a0#32 4, .fetch 0x2a4#32 2, .fetch 0x2a6#32 2, .jump ] ++ swarPlLeak 0x2a8#32 ++
  [ .fetch 0x2a8#32 4, .fetch 0x2ac#32 4
  , .fetch 0x2b0#32 4, .load (zp2 + 2#32) .W16
  , .fetch 0x2b4#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x2b8#32 4, .fetch 0x2bc#32 2, .fetch 0x2be#32 2, .jump ] ++ swarPlLeak 0x2c0#32 ++
  [ .fetch 0x2c0#32 4, .fetch 0x2c4#32 4
  , .fetch 0x2c8#32 4, .load (zp2 + 4#32) .W16
  , .fetch 0x2cc#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x2d0#32 4, .fetch 0x2d4#32 2, .fetch 0x2d6#32 2, .jump ] ++ swarPlLeak 0x2d8#32 ++
  [ .fetch 0x2d8#32 4, .fetch 0x2dc#32 4
  , .fetch 0x2e0#32 4, .load (zp2 + 6#32) .W16
  , .fetch 0x2e4#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x2e8#32 4, .fetch 0x2ec#32 2, .fetch 0x2ee#32 2, .jump ] ++ swarPlLeak 0x2f0#32 ++
  [ .fetch 0x2f0#32 4, .fetch 0x2f4#32 4
  , .fetch 0x2f8#32 2, .load (c0StackBase + 28#32) .W32
  , .fetch 0x2fa#32 2, .jalr ra ]

def radix8Leak (ra zp0 zp1 zp2 : BitVec 32) : LeakTrace 32 :=
  radix8S0Leak zp0 ++ radix8S1Leak zp1 ++ radix8S2Leak ra zp2

/-- Stage 0 of `.L_radix8_ct` (`0x210..0x250`): 4 butterflies with `zZu k0`. -/
private theorem radix8_s0_ct (d : MachineData 32) (st : List (BitVec 32))
    (k0 k1 : Nat) (ra v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hk0 : k0 < 128)
    (hst8 : st[8]'(by omega) = c0ZetaPtr k0) (hst9 : st[9]'(by omega) = c0ZetaPtr k1)
    (hst12 : st[12]'(by omega) = c0QInv)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = v0) (hx13 : d.regs.get .x13 = v1)
    (hx14 : d.regs.get .x14 = v2) (hx15 : d.regs.get .x15 = v3)
    (hx5 : d.regs.get .x5 = v4) (hx6 : d.regs.get .x6 = v5)
    (hx7 : d.regs.get .x7 = v6) (hx26 : d.regs.get .x26 = v7)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x250 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (st.set 7 ra)).At c0StackBase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0ZetaPtr k1 ∧
        st'.ms.data.regs.get .x10 = d.regs.get .x10 ∧ st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.ms.data.regs.get .x12 = (swarCtBfly v0 v4 (zZu k0)).1 ∧
        st'.ms.data.regs.get .x13 = (swarCtBfly v1 v5 (zZu k0)).1 ∧
        st'.ms.data.regs.get .x14 = (swarCtBfly v2 v6 (zZu k0)).1 ∧
        st'.ms.data.regs.get .x15 = (swarCtBfly v3 v7 (zZu k0)).1 ∧
        st'.ms.data.regs.get .x5 = (swarCtBfly v0 v4 (zZu k0)).2 ∧
        st'.ms.data.regs.get .x6 = (swarCtBfly v1 v5 (zZu k0)).2 ∧
        st'.ms.data.regs.get .x7 = (swarCtBfly v2 v6 (zZu k0)).2 ∧
        st'.ms.data.regs.get .x26 = (swarCtBfly v3 v7 (zZu k0)).2 ∧
        st'.leak = k₀ ++ radix8S0Leak (c0ZetaPtr k0))
      ⟨⟨d, Int64.ofNat 0x210⟩, k₀⟩ := by
  dsimp only [swarCtBfly]
  let st1 := st.set 7 ra
  have hst1Len : st1.length = 16 := by simp [st1, hstLen]
  have hst1_8 : st1[8]'(by omega) = c0ZetaPtr k0 := by simp [st1, hst8]
  have hst1_9 : st1[9]'(by omega) = c0ZetaPtr k1 := by simp [st1, hst9]
  have hst1_12 : st1[12]'(by omega) = c0QInv := by simp [st1, hst12]
  bct_step ⟨.SW .x1 ⟨.x2, .int64 28⟩⟩
  rw [hx2, hx1]
  refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 7)
    (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
  have hdm1' : dm1 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (st.set 7 ra)).At c0StackBase) ⋆ R := by ecancel
  change dm1 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st1).At c0StackBase) ⋆ R at hdm1'
  bct_step ⟨.LW .x4 ⟨.x2, .int64 32⟩⟩
  rw [hx2, words32_load32_sep (ws := st1) (base := c0StackBase) (i := 8)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst1_8]
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 0⟩⟩
  rw [words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + k0)
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_eq_rodata k0)
    (c0ZetaPtr_aligned k0 hk0) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st1) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst1_12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq k0 hk0]
  bct_step ⟨.ADD .x9 .x0 .x5⟩
  rw [hx5, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-50))⟩
  bct_jmp 0x222 0x224 (-50) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x224#32 v4 (zZu k0) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r1, m1, cs1⟩, _⟩, _⟩ ⟨hpc1, hdmEq1, hr1, htr1⟩
  dsimp only at hpc1 hdmEq1 hr1 htr1
  rw [ofBitVec_ofNat32_eq 0x224 (by decide)] at hpc1
  subst hpc1; rw [hdmEq1, hr1, htr1]
  bct_step ⟨.SUB .x5 .x12 .x8⟩
  bct_step ⟨.ADD .x12 .x12 .x8⟩
  bct_step ⟨.ADD .x9 .x0 .x6⟩
  rw [hx6, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-62))⟩
  bct_jmp 0x22e 0x230 (-62) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x230#32 v5 (zZu k0) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r2, m2, cs2⟩, _⟩, _⟩ ⟨hpc2, hdmEq2, hr2, htr2⟩
  dsimp only at hpc2 hdmEq2 hr2 htr2
  rw [ofBitVec_ofNat32_eq 0x230 (by decide)] at hpc2
  subst hpc2; rw [hdmEq2, hr2, htr2]
  bct_step ⟨.SUB .x6 .x13 .x8⟩
  bct_step ⟨.ADDI .x9 .x7 (.int64 0)⟩
  rw [hx7]
  bct_step ⟨.ADD .x13 .x13 .x8⟩
  bct_step ⟨.JAL .x1 (.int64 (-74))⟩
  bct_jmp 0x23a 0x23c (-74) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x23c#32 v6 (zZu k0) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r3, m3, cs3⟩, _⟩, _⟩ ⟨hpc3, hdmEq3, hr3, htr3⟩
  dsimp only at hpc3 hdmEq3 hr3 htr3
  rw [ofBitVec_ofNat32_eq 0x23c (by decide)] at hpc3
  subst hpc3; rw [hdmEq3, hr3, htr3]
  bct_step ⟨.SUB .x7 .x14 .x8⟩
  bct_step ⟨.ADDI .x9 .x26 (.int64 0)⟩
  rw [hx26]
  bct_step ⟨.ADD .x14 .x14 .x8⟩
  bct_step ⟨.JAL .x1 (.int64 (-86))⟩
  bct_jmp 0x246 0x248 (-86) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x248#32 v7 (zZu k0) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r4, m4, cs4⟩, _⟩, _⟩ ⟨hpc4, hdmEq4, hr4, htr4⟩
  dsimp only at hpc4 hdmEq4 hr4 htr4
  rw [ofBitVec_ofNat32_eq 0x248 (by decide)] at hpc4
  subst hpc4; rw [hdmEq4, hr4, htr4]
  bct_step ⟨.SUB .x26 .x15 .x8⟩
  bct_step ⟨.LW .x4 ⟨.x2, .int64 36⟩⟩
  rw [hx2, words32_load32_sep (ws := st1) (base := c0StackBase) (i := 9)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst1_9]
  bct_step ⟨.ADD .x15 .x15 .x8⟩
  refine .done _ ⟨rfl, hdm1',
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx13],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx14],
    by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, hx15],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx13],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx14],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx15],
    ?_⟩
  simp only [radix8S0Leak, List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.setWidth 32 (Int64.toBitVec 28) = 28#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 36) = 36#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide]

/-- Stage 1 of `.L_radix8_ct` (`0x250..0x298`): 4 butterflies with `zZu k1, zZu (k1 + 1)`. -/
private theorem radix8_s1_ct (d : MachineData 32) (st : List (BitVec 32))
    (k1 k2 : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hk1 : k1 + 1 < 128)
    (hst10 : st[10]'(by omega) = c0ZetaPtr k2) (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx4 : d.regs.get .x4 = c0ZetaPtr k1) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = a0) (hx13 : d.regs.get .x13 = a1)
    (hx14 : d.regs.get .x14 = a2) (hx15 : d.regs.get .x15 = a3)
    (hx5 : d.regs.get .x5 = a4) (hx6 : d.regs.get .x6 = a5)
    (hx7 : d.regs.get .x7 = a6) (hx26 : d.regs.get .x26 = a7)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x298 ∧
        st'.ms.data.dmem = d.dmem ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0ZetaPtr k2 ∧
        st'.ms.data.regs.get .x10 = d.regs.get .x10 ∧ st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.ms.data.regs.get .x12 = (swarCtBfly a0 a2 (zZu k1)).1 ∧
        st'.ms.data.regs.get .x13 = (swarCtBfly a1 a3 (zZu k1)).1 ∧
        st'.ms.data.regs.get .x14 = (swarCtBfly a0 a2 (zZu k1)).2 ∧
        st'.ms.data.regs.get .x15 = (swarCtBfly a1 a3 (zZu k1)).2 ∧
        st'.ms.data.regs.get .x5 = (swarCtBfly a4 a6 (zZu (k1 + 1))).1 ∧
        st'.ms.data.regs.get .x6 = (swarCtBfly a5 a7 (zZu (k1 + 1))).1 ∧
        st'.ms.data.regs.get .x7 = (swarCtBfly a4 a6 (zZu (k1 + 1))).2 ∧
        st'.ms.data.regs.get .x26 = (swarCtBfly a5 a7 (zZu (k1 + 1))).2 ∧
        st'.leak = k₀ ++ radix8S1Leak (c0ZetaPtr k1))
      ⟨⟨d, Int64.ofNat 0x250⟩, k₀⟩ := by
  dsimp only [swarCtBfly]
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 0⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + k1)
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_eq_rodata k1)
    (c0ZetaPtr_aligned k1 (by omega)) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq k1 (by omega)]
  bct_step ⟨.ADD .x9 .x0 .x14⟩
  rw [hx14, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-110))⟩
  bct_jmp 0x25e 0x260 (-110) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x260#32 a2 (zZu k1) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r1, m1, cs1⟩, _⟩, _⟩ ⟨hpc1, hdmEq1, hr1, htr1⟩
  dsimp only at hpc1 hdmEq1 hr1 htr1
  rw [ofBitVec_ofNat32_eq 0x260 (by decide)] at hpc1
  subst hpc1; rw [hdmEq1, hr1, htr1]
  bct_step ⟨.SUB .x14 .x12 .x8⟩
  bct_step ⟨.ADD .x12 .x12 .x8⟩
  bct_step ⟨.ADD .x9 .x0 .x15⟩
  rw [hx15, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-122))⟩
  bct_jmp 0x26a 0x26c (-122) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x26c#32 a3 (zZu k1) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r2, m2, cs2⟩, _⟩, _⟩ ⟨hpc2, hdmEq2, hr2, htr2⟩
  dsimp only at hpc2 hdmEq2 hr2 htr2
  rw [ofBitVec_ofNat32_eq 0x26c (by decide)] at hpc2
  subst hpc2; rw [hdmEq2, hr2, htr2]
  bct_step ⟨.SUB .x15 .x13 .x8⟩
  bct_step ⟨.ADD .x13 .x13 .x8⟩
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 2⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + (k1 + 1))
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_off_bv k1 1)
    (c0ZetaPtr_off_aligned_bv k1 1 hk1) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq (k1 + 1) hk1]
  bct_step ⟨.ADD .x9 .x0 .x7⟩
  rw [hx7, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-146))⟩
  bct_jmp 0x282 0x284 (-146) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x284#32 a6 (zZu (k1 + 1)) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r3, m3, cs3⟩, _⟩, _⟩ ⟨hpc3, hdmEq3, hr3, htr3⟩
  dsimp only at hpc3 hdmEq3 hr3 htr3
  rw [ofBitVec_ofNat32_eq 0x284 (by decide)] at hpc3
  subst hpc3; rw [hdmEq3, hr3, htr3]
  bct_step ⟨.SUB .x7 .x5 .x8⟩
  bct_step ⟨.ADD .x5 .x5 .x8⟩
  bct_step ⟨.ADD .x9 .x0 .x26⟩
  rw [hx26, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-158))⟩
  bct_jmp 0x28e 0x290 (-158) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x290#32 a7 (zZu (k1 + 1)) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r4, m4, cs4⟩, _⟩, _⟩ ⟨hpc4, hdmEq4, hr4, htr4⟩
  dsimp only at hpc4 hdmEq4 hr4 htr4
  rw [ofBitVec_ofNat32_eq 0x290 (by decide)] at hpc4
  subst hpc4; rw [hdmEq4, hr4, htr4]
  bct_step ⟨.SUB .x26 .x6 .x8⟩
  bct_step ⟨.LW .x4 ⟨.x2, .int64 40⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 10)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst10]
  bct_step ⟨.ADD .x6 .x6 .x8⟩
  refine .done _ ⟨rfl, rfl,
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx13],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx13],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx5],
    by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, hx6],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx5],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx6],
    ?_⟩
  simp only [radix8S1Leak, List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.setWidth 32 (Int64.toBitVec 40) = 40#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide]

/-- Stage 2 of `.L_radix8_ct` (`0x298..0x2fc`): 4 butterflies with `zZu (k2..k2+3)` + return. -/
private theorem radix8_s2_ct (d : MachineData 32) (st : List (BitVec 32))
    (k2 : Nat) (ra b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hk2 : k2 + 3 < 128) (heven : ra.getLsbD 0 = false)
    (hst7 : st[7]'(by omega) = ra) (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx4 : d.regs.get .x4 = c0ZetaPtr k2) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = b0) (hx13 : d.regs.get .x13 = b1)
    (hx14 : d.regs.get .x14 = b2) (hx15 : d.regs.get .x15 = b3)
    (hx5 : d.regs.get .x5 = b4) (hx6 : d.regs.get .x6 = b5)
    (hx7 : d.regs.get .x7 = b6) (hx26 : d.regs.get .x26 = b7)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        st'.ms.data.dmem = d.dmem ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x10 = d.regs.get .x10 ∧ st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.ms.data.regs.get .x12 = (swarCtBfly b0 b1 (zZu k2)).1 ∧
        st'.ms.data.regs.get .x13 = (swarCtBfly b0 b1 (zZu k2)).2 ∧
        st'.ms.data.regs.get .x14 = (swarCtBfly b2 b3 (zZu (k2 + 1))).1 ∧
        st'.ms.data.regs.get .x15 = (swarCtBfly b2 b3 (zZu (k2 + 1))).2 ∧
        st'.ms.data.regs.get .x5 = (swarCtBfly b4 b5 (zZu (k2 + 2))).1 ∧
        st'.ms.data.regs.get .x6 = (swarCtBfly b4 b5 (zZu (k2 + 2))).2 ∧
        st'.ms.data.regs.get .x7 = (swarCtBfly b6 b7 (zZu (k2 + 3))).1 ∧
        st'.ms.data.regs.get .x26 = (swarCtBfly b6 b7 (zZu (k2 + 3))).2 ∧
        st'.leak = k₀ ++ radix8S2Leak ra (c0ZetaPtr k2))
      ⟨⟨d, Int64.ofNat 0x298⟩, k₀⟩ := by
  dsimp only [swarCtBfly]
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 0⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + k2)
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_eq_rodata k2)
    (c0ZetaPtr_aligned k2 (by omega)) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq k2 (by omega)]
  bct_step ⟨.ADD .x9 .x0 .x13⟩
  rw [hx13, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-182))⟩
  bct_jmp 0x2a6 0x2a8 (-182) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x2a8#32 b1 (zZu k2) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r1, m1, cs1⟩, _⟩, _⟩ ⟨hpc1, hdmEq1, hr1, htr1⟩
  dsimp only at hpc1 hdmEq1 hr1 htr1
  rw [ofBitVec_ofNat32_eq 0x2a8 (by decide)] at hpc1
  subst hpc1; rw [hdmEq1, hr1, htr1]
  bct_step ⟨.SUB .x13 .x12 .x8⟩
  bct_step ⟨.ADD .x12 .x12 .x8⟩
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 2⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + (k2 + 1))
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_off_bv k2 1)
    (c0ZetaPtr_off_aligned_bv k2 1 (by omega)) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq (k2 + 1) (by omega)]
  bct_step ⟨.ADD .x9 .x0 .x15⟩
  rw [hx15, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-206))⟩
  bct_jmp 0x2be 0x2c0 (-206) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x2c0#32 b3 (zZu (k2 + 1)) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r2, m2, cs2⟩, _⟩, _⟩ ⟨hpc2, hdmEq2, hr2, htr2⟩
  dsimp only at hpc2 hdmEq2 hr2 htr2
  rw [ofBitVec_ofNat32_eq 0x2c0 (by decide)] at hpc2
  subst hpc2; rw [hdmEq2, hr2, htr2]
  bct_step ⟨.SUB .x15 .x14 .x8⟩
  bct_step ⟨.ADD .x14 .x14 .x8⟩
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 4⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + (k2 + 2))
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_off_bv k2 2)
    (c0ZetaPtr_off_aligned_bv k2 2 (by omega)) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq (k2 + 2) (by omega)]
  bct_step ⟨.ADD .x9 .x0 .x6⟩
  rw [hx6, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-230))⟩
  bct_jmp 0x2d6 0x2d8 (-230) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x2d8#32 b5 (zZu (k2 + 2)) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r3, m3, cs3⟩, _⟩, _⟩ ⟨hpc3, hdmEq3, hr3, htr3⟩
  dsimp only at hpc3 hdmEq3 hr3 htr3
  rw [ofBitVec_ofNat32_eq 0x2d8 (by decide)] at hpc3
  subst hpc3; rw [hdmEq3, hr3, htr3]
  bct_step ⟨.SUB .x6 .x5 .x8⟩
  bct_step ⟨.ADD .x5 .x5 .x8⟩
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 6⟩⟩
  rw [hx4, show (Int64.toBitVec 6).setWidth 32 = 6#32 by decide,
    words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + (k2 + 3))
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_off_bv k2 3)
    (c0ZetaPtr_off_aligned_bv k2 3 hk2) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 12)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq (k2 + 3) hk2]
  bct_step ⟨.ADD .x9 .x0 .x26⟩
  rw [hx26, BitVec.zero_add]
  bct_step ⟨.JAL .x1 (.int64 (-254))⟩
  bct_jmp 0x2ee 0x2f0 (-254) 0x1f0
  refine eventually_trans _ _ _ _ (swar_pl_in_ntt _ 0x2f0#32 b7 (zZu (k2 + 3)) _ (by decide)
    (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]; decide)
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])
    (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
    (by simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true])) ?_
  rintro ⟨⟨⟨r4, m4, cs4⟩, _⟩, _⟩ ⟨hpc4, hdmEq4, hr4, htr4⟩
  dsimp only at hpc4 hdmEq4 hr4 htr4
  rw [ofBitVec_ofNat32_eq 0x2f0 (by decide)] at hpc4
  subst hpc4; rw [hdmEq4, hr4, htr4]
  bct_step ⟨.SUB .x26 .x7 .x8⟩
  bct_step ⟨.ADD .x7 .x7 .x8⟩
  bct_step ⟨.LW .x1 ⟨.x2, .int64 28⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 7)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst7]
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
  simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
  refine .done _ ⟨rfl, rfl,
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx12],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx14],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx14],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx5],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx5],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx7],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hx7],
    ?_⟩
  simp only [radix8S2Leak, List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.setWidth 32 (Int64.toBitVec 28) = 28#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide]

/-- **`.L_radix8_ct` (`0x210..0x2fc`) Full CT Spec (`CtProfile.bao1x`):**
transforms 8 SWAR words in `(x12, x13, x14, x15, x5, x6, x7, x26)` into `swarRadix8`
with fixed secret-independent trace `radix8Leak ra (c0ZetaPtr k0) (c0ZetaPtr k1) (c0ZetaPtr k2)`. -/
theorem radix8_ct_spec (d : MachineData 32) (st : List (BitVec 32))
    (k0 k1 k2 : Nat) (ra v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (R : Mem 32 →
      Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hk0 : k0 < 128) (hk1 : k1 + 1 < 128) (hk2 : k2 + 3 < 128)
    (heven : ra.getLsbD 0 = false)
    (hst8 : st[8]'(by omega) = c0ZetaPtr k0) (hst9 : st[9]'(by omega) = c0ZetaPtr k1)
    (hst10 : st[10]'(by omega) = c0ZetaPtr k2) (hst12 : st[12]'(by omega) = c0QInv)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx11 : d.regs.get .x11 = c0Mask16)
    (hx12 : d.regs.get .x12 = v0) (hx13 : d.regs.get .x13 = v1)
    (hx14 : d.regs.get .x14 = v2) (hx15 : d.regs.get .x15 = v3)
    (hx5 : d.regs.get .x5 = v4) (hx6 : d.regs.get .x6 = v5)
    (hx7 : d.regs.get .x7 = v6) (hx26 : d.regs.get .x26 = v7)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆ R) :
    let out := swarRadix8 v0 v1 v2 v3 v4 v5 v6 v7
      (zZu k0) (zZu k1) (zZu (k1 + 1)) (zZu k2) (zZu (k2 + 1)) (zZu (k2 + 2)) (zZu (k2 + 3))
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (st.set 7 ra)).At c0StackBase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x10 = d.regs.get .x10 ∧ st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.ms.data.regs.get .x12 = out ⟨0, by decide⟩ ∧
        st'.ms.data.regs.get .x13 = out ⟨1, by decide⟩ ∧
        st'.ms.data.regs.get .x14 = out ⟨2, by decide⟩ ∧
        st'.ms.data.regs.get .x15 = out ⟨3, by decide⟩ ∧
        st'.ms.data.regs.get .x5 = out ⟨4, by decide⟩ ∧
        st'.ms.data.regs.get .x6 = out ⟨5, by decide⟩ ∧
        st'.ms.data.regs.get .x7 = out ⟨6, by decide⟩ ∧
        st'.ms.data.regs.get .x26 = out ⟨7, by decide⟩ ∧
        st'.leak = k₀ ++ radix8Leak ra (c0ZetaPtr k0) (c0ZetaPtr k1) (c0ZetaPtr k2))
      ⟨⟨d, Int64.ofNat 0x210⟩, k₀⟩ := by
  refine eventually_trans _ _ _ _
    (radix8_s0_ct d st k0 k1 ra v0 v1 v2 v3 v4 v5 v6 v7 R k₀ hstLen hk0 hst8 hst9 hst12
      hx1 hx2 hx3 hx11 hx12 hx13 hx14 hx15 hx5 hx6 hx7 hx26 hmem) ?_
  rintro ⟨⟨d1, _⟩, k1'⟩ ⟨rfl, hdm1, h1x2, h1x3, h1x4, h1x10, h1x11, h1x12, h1x13, h1x14, h1x15,
    h1x5, h1x6, h1x7, h1x26, htr1⟩
  dsimp only at htr1
  refine eventually_trans _ _ _ _
    (radix8_s1_ct d1 (st.set 7 ra) k1 k2 _ _ _ _ _ _ _ _ R k1' (by simp [hstLen]) hk1
      (by simp [hst10]) (by simp [hst12]) h1x2 h1x3 h1x4 h1x11 h1x12 h1x13 h1x14 h1x15
      h1x5 h1x6 h1x7 h1x26 hdm1) ?_
  rintro ⟨⟨d2, _⟩, k2'⟩ ⟨rfl, hdmEq2, h2x2, h2x3, h2x4, h2x10, h2x11, h2x12, h2x13, h2x14, h2x15,
    h2x5, h2x6, h2x7, h2x26, htr2⟩
  dsimp only at hdmEq2 htr2
  refine eventually_weaken _ _ _ _ ?_
    (radix8_s2_ct d2 (st.set 7 ra) k2 ra _ _ _ _ _ _ _ _ R k2' (by simp [hstLen]) hk2 heven
      (by simp) (by simp [hst12]) h2x2 h2x3 h2x4 h2x11 h2x12 h2x13 h2x14 h2x15
      h2x5 h2x6 h2x7 h2x26 (by rwa [hdmEq2]))
  rintro st3 ⟨hpc3, hdmEq3, h3x2, h3x3, h3x10, h3x11, h3x12, h3x13, h3x14, h3x15,
    h3x5, h3x6, h3x7, h3x26, htr3⟩
  refine ⟨hpc3, by rw [hdmEq3, hdmEq2]; exact hdm1, h3x2, h3x3,
    h3x10.trans (h2x10.trans h1x10), h3x11, h3x12, h3x13, h3x14, h3x15,
    h3x5, h3x6, h3x7, h3x26, ?_⟩
  rw [htr3, htr2, htr1]; unfold radix8Leak; simp only [List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
