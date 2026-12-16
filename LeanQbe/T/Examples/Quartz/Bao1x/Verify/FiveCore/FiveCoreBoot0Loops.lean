/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Exec
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# O(1) Loop-Induction, CSR, & Frame-Forget Combinators Over `FiveCoreBoot0Exec`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Loops`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`):
1. `rx_loop_iter`: generic O(1) induction combinator preserving `Boot0StepsAvoids`,
   `NonSramEq`, `Boot0NoBioMmio`, and `IrqCsrsEq`.
2. `rxSramSetRange` & `rxRegsForgetCallerSaved`: unified LSB-first `Tree4` range setter
   (handles both range-forgetting `val := none` and `clk_2fa0` zeroing `val := some 0#32`).
3. `rx_sram_zero_loop_sound`: `_start`'s `1,572,864`-step 2 MiB SRAM zero loop
   (`0x6000_040c..0x6000_0416`).
4. `rx_clk_2fa0_loop_sound`: `clock_350mhz_init`'s `5,120`-word `.bss` zero loop
   (`0x6000_2fa0..0x6000_2faa`).
5. `rx_delay3_jFirst_loop` & `rx_delay3_decFirst_loop`: O(1) collapsing of ALL ~35
   register-countdown delay loops (`delay36`, `delay2_2ca0`, `clk_30d2`, `clk_314c`).
6. `rx_erase_check_loop_sound`: O(1) collapsing of `erase_secrets` unmapped-M2 byte-check
   loops (`0x6000_9b16` & `0x6000_9be4`, collapsing all `292,608` steps).
7. `rx_memcpy_rom_to_mmio_sound`: O(1) collapsing of `0x6001_3eb4` ROM → MMIO word copies
   (collapsing `sc1`'s `24,000`-iter `COMBOHASH` streaming loop).
8. Exact 1-step CSR bridges (`rx_csrrw_mtvec`, `rx_csr_irq_write`, `rx_csrrs_read_mim`) for
   all 7 CSR instructions in `early_init`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open LeanQbe.T
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open Kraken.RISCV

/-! ## 1. Pure LSB-First `Tree4` Range Setter & Register Forget (`@[expose] public`) -/

@[expose] public section

def divCeil4Sub (a r : Nat) : Nat :=
  if a ≤ r then 0 else (a - r + 3) / 4

/-- LSB-first `Tree4` range setter: sets every slot `idx ∈ [lo, hi)` (with `idx < 4 ^ d`) to `val`
and leaves all slots outside `[lo, hi)` unchanged. Short-circuits in O(1) when `.leaf v == val`
or when `[lo, hi)` is empty, above `4 ^ d`, or covers `[0, 4 ^ d)`. -/
def rxSramSetRange (d lo hi : Nat) (val : Option (BitVec 32)) (t : RxSram) : RxSram :=
  if hi ≤ lo || 4 ^ d ≤ lo then t
  else if lo == 0 && 4 ^ d ≤ hi then .leaf val
  else
    match d with
    | 0 => t
    | d' + 1 =>
      match t with
      | .leaf v =>
        if v == val then .leaf v
        else
          .node (rxSramSetRange d' (divCeil4Sub lo 0) (divCeil4Sub hi 0) val (.leaf v))
                (rxSramSetRange d' (divCeil4Sub lo 1) (divCeil4Sub hi 1) val (.leaf v))
                (rxSramSetRange d' (divCeil4Sub lo 2) (divCeil4Sub hi 2) val (.leaf v))
                (rxSramSetRange d' (divCeil4Sub lo 3) (divCeil4Sub hi 3) val (.leaf v))
      | .node c0 c1 c2 c3 =>
        .node (rxSramSetRange d' (divCeil4Sub lo 0) (divCeil4Sub hi 0) val c0)
              (rxSramSetRange d' (divCeil4Sub lo 1) (divCeil4Sub hi 1) val c1)
              (rxSramSetRange d' (divCeil4Sub lo 2) (divCeil4Sub hi 2) val c2)
              (rxSramSetRange d' (divCeil4Sub lo 3) (divCeil4Sub hi 3) val c3)

/-- Keep `sp` and all 12 callee-saved registers `s0..s11`, set `a0 := a0Val`, and clear all
other caller-saved registers to `none`. -/
def rxRegsForgetCallerSaved (r : RxRegs) (a0Val : Option (BitVec 32)) : RxRegs :=
  (((((((((((((RxRegs.empty.set .sp (r.get .sp)).set .s0 (r.get .s0)).set .s1 (r.get .s1)).set
    .s2 (r.get .s2)).set .s3 (r.get .s3)).set .s4 (r.get .s4)).set .s5 (r.get .s5)).set
    .s6 (r.get .s6)).set .s7 (r.get .s7)).set .s8 (r.get .s8)).set .s9 (r.get .s9)).set
    .s10 (r.get .s10)).set .s11 (r.get .s11)).set .a0 a0Val

end -- @[expose] public section

/-! ## 2. Private Arithmetic, `RxRegs`, & Single-Step Helpers -/

private theorem bv32_add_ofNat_toNat_l {a : BitVec 32} {n : Nat} (h : a.toNat + n < 2 ^ 32) :
    (a + BitVec.ofNat 32 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem boot0StepsAvoids_single {env : MmioEnv 32} (P : BitVec 32 → Prop)
    {st st' : MmioState 32} (hSt : Boot0Step env st st') (hP : P (pc32 st)) :
    Boot0StepsAvoids env P 1 st st' := by
  refine ⟨.step hSt (.refl (cfg := bao1xCfg) st'), fun j hj sj hsj => ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) st)
  subst hEq; exact hP

private theorem boot0StepsAvoids_cast {env : MmioEnv 32} {P : BitVec 32 → Prop}
    {n1 n2 : Nat} {s1 s2 : MmioState 32} (hEq : n1 = n2)
    (h : Boot0StepsAvoids env P n1 s1 s2) : Boot0StepsAvoids env P n2 s1 s2 :=
  hEq ▸ h

private def regOfFinL : Nat → Reg
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3  | 4  => .x4  | 5  => .x5  | 6  => .x6
  | 7  => .x7  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13
  | 14 => .x14 | 15 => .x15 | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20
  | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27
  | 28 => .x28 | 29 => .x29 | 30 => .x30 | _  => .x31

private theorem regOfFinL_toFin (r : Reg) : regOfFinL r.toFin.val = r := by cases r <;> rfl

private theorem reg_toFin_inj {r1 r2 : Reg} (h : r1.toFin.val = r2.toFin.val) : r1 = r2 := by
  have := congrArg regOfFinL h; rwa [regOfFinL_toFin, regOfFinL_toFin] at this

private theorem rxRegsAgrees_congr {f1 f2 : RxRegs} {rf : RegFile 32}
    (hEq : ∀ r : Reg, f1.get r = f2.get r) (hA : RxRegsAgrees f1 rf) : RxRegsAgrees f2 rf :=
  fun r v hv => hA r v ((hEq r).trans hv)

private theorem rxRegs_get_set_same (fr : RxRegs) (r : Reg) (v : Option (BitVec 32))
    (hr : r ≠ .x0) : (fr.set r v).get r = v := by
  unfold RxRegs.get RxRegs.set
  have h0 : (r.toFin.val == 0) = false := by cases r <;> first | exact absurd rfl hr | rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same]

private theorem rxRegs_get_set_ne (fr : RxRegs) (r r' : Reg) (v : Option (BitVec 32))
    (hne : r ≠ r') : (fr.set r v).get r' = fr.get r' := by
  unfold RxRegs.get RxRegs.set
  by_cases h0' : r' = .x0
  · subst h0'; rfl
  · have hb' : (r'.toFin.val == 0) = false := by cases r' <;> first | exact absurd rfl h0' | rfl
    by_cases h0 : r = .x0
    · subst h0; simp only [hb', Bool.false_eq_true, ↓reduceIte]; rfl
    · have hb : (r.toFin.val == 0) = false := by cases r <;> first | exact absurd rfl h0 | rfl
      have hfn : r.toFin.val ≠ r'.toFin.val := fun he => hne (reg_toFin_inj he)
      have hLt1 : r.toFin.val < 4 ^ 3 := Nat.lt_trans r.toFin.isLt (by decide)
      have hLt2 : r'.toFin.val < 4 ^ 3 := Nat.lt_trans r'.toFin.isLt (by decide)
      simp only [hb, hb', Bool.false_eq_true, ↓reduceIte]
      exact Tree4.get_set_ne 3 fr r.toFin.val r'.toFin.val v hLt1 hLt2 hfn

private theorem divCeil4Sub_le_iff (a r j : Nat) :
    divCeil4Sub a r ≤ j ↔ a ≤ 4 * j + r := by
  unfold divCeil4Sub; split <;> omega

private theorem lt_divCeil4Sub_iff (a r j : Nat) :
    j < divCeil4Sub a r ↔ 4 * j + r < a := by
  have h := divCeil4Sub_le_iff a r j; omega

private theorem bv32_and_ff_of_lt {v : BitVec 32} (h : v.toNat < 256) :
    v &&& 0xFF#32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hMask : ∀ m < 32, (0xFF#32 : BitVec 32).getLsbD m = decide (m < 8) := fun m hm => by
    revert m hm; decide
  simp only [BitVec.getLsbD_and, hMask i hi]
  by_cases hi8 : i < 8
  · simp [hi8]
  · have hPowLe : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hTb : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show v.toNat < 2 ^ 8 from h) hPowLe)
    have hv0 : v.getLsbD i = false := hTb
    simp [hi8, hv0]

private theorem bv32_add_neg1 (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  have h1 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := rfl
  rw [h1, BitVec.ofNat_add, BitVec.add_assoc]; simp

/-! ## 3. Generic Loop-Induction & Range-Set / Forget Theorems (`public`) -/

public section

/-- **Generic O(1) Loop-Induction Combinator (`rx_loop_iter`):**
Collapses `n` iterations of any `m`-step loop preserving `Boot0StepsAvoids`, `NonSramEq`,
`Boot0NoBioMmio`, and `IrqCsrsEq`. -/
theorem rx_loop_iter (env : MmioEnv 32) (avoidP : BitVec 32 → Prop)
    (I : Nat → MmioState 32 → Prop) (m : Nat)
    (hStep : ∀ k st, I (k + 1) st →
      ∃ st', Boot0StepsAvoids env avoidP m st st' ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        I k st') :
    ∀ n st, I n st →
      ∃ st', Boot0StepsAvoids env avoidP (n * m) st st' ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        I 0 st' := by
  intro n; induction n with
  | zero =>
    intro st hI
    refine ⟨st, ?_, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hI⟩
    rw [Nat.zero_mul]; exact ⟨.refl (cfg := bao1xCfg) st, fun j hj => by omega⟩
  | succ k ih =>
    intro st hI
    obtain ⟨st1, hB1, hNs1, hNb1, hIrq1, hI1⟩ := hStep k st hI
    obtain ⟨st2, hB2, hNs2, hNb2, hIrq2, hI2⟩ := ih st1 hI1
    have hSum : m + k * m = (k + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
    have hAll := boot0StepsAvoids_cast hSum (boot0StepsAvoids_trans hB1 hB2)
    exact ⟨st2, hAll, nonSramEq_trans hNs1 hNs2,
      boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hI2⟩

/-- Exact lookup semantics of `rxSramSetRange` for every `idx < 4 ^ d`. -/
theorem rxSramSetRange_get (d lo hi idx : Nat) (val : Option (BitVec 32)) (t : RxSram)
    (hIdx : idx < 4 ^ d) :
    (rxSramSetRange d lo hi val t).get d idx =
      if lo ≤ idx ∧ idx < hi then val else t.get d idx := by
  induction d generalizing lo hi idx t with
  | zero =>
    have h0 : idx = 0 := by simp at hIdx; omega
    subst h0; unfold rxSramSetRange
    by_cases hOut : (hi ≤ lo || 4 ^ 0 ≤ lo) = true
    · simp only [hOut, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.pow_zero] at hOut
      have hN : ¬(lo ≤ 0 ∧ 0 < hi) := by omega
      simp only [hN, ↓reduceIte]
    · simp only [hOut, Bool.false_eq_true, ↓reduceIte]
      have hNotOut : ¬(hi ≤ lo) ∧ ¬(1 ≤ lo) := by
        cases h1 : decide (hi ≤ lo) <;> cases h2 : decide (4 ^ 0 ≤ lo)
        · simp only [decide_eq_false_iff_not, Nat.pow_zero] at h1 h2; exact ⟨h1, h2⟩
        · rw [h1, h2] at hOut; simp at hOut
        · rw [h1, h2] at hOut; simp at hOut
        · rw [h1, h2] at hOut; simp at hOut
      have hCov : (lo == 0 && 4 ^ 0 ≤ hi) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.pow_zero]; omega
      have hIn : lo ≤ 0 ∧ 0 < hi := by omega
      simp only [hCov, hIn, and_self, ↓reduceIte, Tree4.get]
  | succ d' ih =>
    unfold rxSramSetRange
    by_cases hOut : (hi ≤ lo || 4 ^ (d' + 1) ≤ lo) = true
    · simp only [hOut, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hOut
      have hN : ¬(lo ≤ idx ∧ idx < hi) := by omega
      simp only [hN, ↓reduceIte]
    · simp only [hOut, Bool.false_eq_true, ↓reduceIte]
      by_cases hCov : (lo == 0 && 4 ^ (d' + 1) ≤ hi) = true
      · simp only [hCov, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCov
        have hIn : lo ≤ idx ∧ idx < hi := by omega
        simp only [hIn, and_self, ↓reduceIte, Tree4.get]
      · simp only [hCov, Bool.false_eq_true, ↓reduceIte]
        have hPow : 4 ^ (d' + 1) = 4 * 4 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
        have hDiv : idx / 4 < 4 ^ d' := by omega
        have hEq4 : 4 * (idx / 4) + idx % 4 = idx := Nat.div_add_mod idx 4
        have hMod : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
        have hIff : ∀ r, idx % 4 = r →
            ((divCeil4Sub lo r ≤ idx / 4 ∧ idx / 4 < divCeil4Sub hi r) ↔
             (lo ≤ idx ∧ idx < hi)) := fun r hmr => by
          rw [divCeil4Sub_le_iff lo r (idx / 4), lt_divCeil4Sub_iff hi r (idx / 4), ← hmr, hEq4]
        cases t with
        | leaf v =>
          by_cases hv : (v == val) = true
          · simp only [hv, ↓reduceIte, Tree4.get]
            have hveq : v = val := beq_iff_eq.mp hv
            subst hveq; split <;> rfl
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            unfold Tree4.get; dsimp only
            rcases hMod with hm | hm | hm | hm
            · rw [hm]; simp only [beq_self_eq_true, ↓reduceIte]
              rw [ih _ _ (idx / 4) (.leaf v) hDiv]; simp only [hIff 0 hm, Tree4.get]
            · rw [hm]; simp only [show (1 == 0) = false from rfl, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              rw [ih _ _ (idx / 4) (.leaf v) hDiv]; simp only [hIff 1 hm, Tree4.get]
            · rw [hm]; simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              rw [ih _ _ (idx / 4) (.leaf v) hDiv]; simp only [hIff 2 hm, Tree4.get]
            · rw [hm]; simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              rw [ih _ _ (idx / 4) (.leaf v) hDiv]; simp only [hIff 3 hm, Tree4.get]
        | node c0 c1 c2 c3 =>
          unfold Tree4.get; dsimp only
          rcases hMod with hm | hm | hm | hm
          · rw [hm]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [ih _ _ (idx / 4) c0 hDiv]; simp only [hIff 0 hm]
          · rw [hm]; simp only [show (1 == 0) = false from rfl, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
            rw [ih _ _ (idx / 4) c1 hDiv]; simp only [hIff 1 hm]
          · rw [hm]; simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            rw [ih _ _ (idx / 4) c2 hDiv]; simp only [hIff 2 hm]
          · rw [hm]; simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
              show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            rw [ih _ _ (idx / 4) c3 hDiv]; simp only [hIff 3 hm]

/-- Transfer `RxSramAgrees` across a memory update affecting only words `[lo, hi)` (setting them
to `none` in `RxSram`). -/
theorem rxSramForget_agrees {d lo hi : Nat} {sramBase : BitVec 32} {t : RxSram}
    {d1 d2 : Mem 32} (hAgr : RxSramAgrees d sramBase t d1)
    (hPres : ∀ wIdx, wIdx < 4 ^ d → ¬(lo ≤ wIdx ∧ wIdx < hi) →
      Mem.loadInt d2 (sramBase + BitVec.ofNat 32 (4 * wIdx)) 4 =
        Mem.loadInt d1 (sramBase + BitVec.ofNat 32 (4 * wIdx)) 4) :
    RxSramAgrees d sramBase (rxSramSetRange d lo hi none t) d2 := by
  intro wIdx w hw hGet
  rw [rxSramSetRange_get d lo hi wIdx none t hw] at hGet
  by_cases hIn : lo ≤ wIdx ∧ wIdx < hi
  · simp only [hIn] at hGet; cases hGet
  · simp only [hIn] at hGet
    rw [hPres wIdx hw hIn]; exact hAgr wIdx w hw hGet

/-- Transfer `RxRegsAgrees` across a verified callee preserving `sp` and all `rvCalleeSaved`. -/
theorem rxRegsForgetCallerSaved_agrees {fr : RxRegs} {rf rf' : RegFile 32}
    {a0Val : Option (BitVec 32)}
    (hA : RxRegsAgrees fr rf)
    (hSp : rf'.get .sp = rf.get .sp)
    (hCal : ∀ r ∈ rvCalleeSaved, rf'.get r = rf.get r)
    (hA0 : ∀ v, a0Val = some v → rf'.get .a0 = v) :
    RxRegsAgrees (rxRegsForgetCallerSaved fr a0Val) rf' := by
  unfold rxRegsForgetCallerSaved
  have h1 : ∀ (acc : RxRegs) (r : Reg), RxRegsAgrees acc rf' → rf'.get r = rf.get r →
      RxRegsAgrees (acc.set r (fr.get r)) rf' := by
    intro acc r hAcc hEq
    cases hg : fr.get r with
    | none =>
      have h := rxRegs_set_agrees hAcc r (rf'.get r) none (fun _ hc => by cases hc)
      intro r' v hv; have := h r' v hv
      by_cases he : r' = r
      · subst he; by_cases h0 : r' = .x0
        · subst h0; exact this.trans (by rfl)
        · rw [regFile_get_set_same rf' h0] at this; exact this
      · rw [regFile_get_set_of_ne rf' (Ne.symm he)] at this; exact this
    | some v => exact rxRegs_set_agrees_same r v hAcc (hEq.trans (hA r v hg))
  have h0 : RxRegsAgrees RxRegs.empty rf' := rxRegs_empty_agrees rf'
  have hS := h1 _ .sp h0 hSp
  have hS0 := h1 _ .s0 hS (hCal .s0 (by simp [rvCalleeSaved]))
  have hS1 := h1 _ .s1 hS0 (hCal .s1 (by simp [rvCalleeSaved]))
  have hS2 := h1 _ .s2 hS1 (hCal .s2 (by simp [rvCalleeSaved]))
  have hS3 := h1 _ .s3 hS2 (hCal .s3 (by simp [rvCalleeSaved]))
  have hS4 := h1 _ .s4 hS3 (hCal .s4 (by simp [rvCalleeSaved]))
  have hS5 := h1 _ .s5 hS4 (hCal .s5 (by simp [rvCalleeSaved]))
  have hS6 := h1 _ .s6 hS5 (hCal .s6 (by simp [rvCalleeSaved]))
  have hS7 := h1 _ .s7 hS6 (hCal .s7 (by simp [rvCalleeSaved]))
  have hS8 := h1 _ .s8 hS7 (hCal .s8 (by simp [rvCalleeSaved]))
  have hS9 := h1 _ .s9 hS8 (hCal .s9 (by simp [rvCalleeSaved]))
  have hS10 := h1 _ .s10 hS9 (hCal .s10 (by simp [rvCalleeSaved]))
  have hS11 := h1 _ .s11 hS10 (hCal .s11 (by simp [rvCalleeSaved]))
  cases ha : a0Val with
  | none =>
    have h := rxRegs_set_agrees hS11 .a0 (rf'.get .a0) none (fun _ hc => by cases hc)
    intro r' v hv; have := h r' v hv
    by_cases he : r' = .a0
    · subst he; rw [regFile_get_set_same rf' (by decide)] at this; exact this
    · rw [regFile_get_set_of_ne rf' (Ne.symm he)] at this; exact this
  | some v => exact rxRegs_set_agrees_same .a0 v hS11 (hA0 v ha)

/-! ## 4. `_start` 2 MiB SRAM Zero Loop (`0x6000_040c..0x6000_0416`) -/

/-- Execute `_start`'s `1,572,864`-step 2 MiB SRAM zero loop (`0x6000_040c..0x6000_0416`) from
already-zeroed SRAM, preserving zeroed SRAM (`rxSram_zero_agrees`), `FiveCoreRealMemInv`,
`NonSramEq`, `Boot0NoBioMmio`, `IrqCsrsEq`, and `Boot0StepsAvoids`. -/
theorem rx_sram_zero_loop_sound (env : MmioEnv 32) {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (hAv0 : avoidP 0x6000_040c#32) (hAv1 : avoidP 0x6000_0410#32) (hAv2 : avoidP 0x6000_0412#32) :
    ∀ (k : Nat) (st : MmioState 32),
      k ≤ 0x80000 → 0 < k →
      st.mach.pc = pc64 0x6000_040c#32 →
      FiveCoreRealMemInv x st.mach.data.dmem →
      (∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
        st.mach.data.dmem.get? a = some 0) →
      st.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * k) →
      st.mach.data.regs.get .t2 = 0x6120_0000#32 →
      st.mach.data.regs.get .a0 = 0x6120_0000#32 →
      ∃ st', Boot0StepsAvoids env avoidP (3 * k) st st' ∧
        st'.mach.pc = pc64 0x6000_0416#32 ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        st'.tick = st.tick + 3 * k ∧
        st'.mach.data.regs.get .a0 = 0x6120_0000#32 ∧
        st'.mach.data.regs.get .t0 = 0x6120_0000#32 ∧
        st'.mach.data.regs.get .t2 = 0x6120_0000#32 ∧
        (∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
          st'.mach.data.dmem.get? a = some 0) := by
  have hDec0 : boot0FetchDecode 0x6000_040c#32 =
      some (4, ⟨.SW .x0 { base := .t0, offset := .int64 0 }⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec1 : boot0FetchDecode 0x6000_0410#32 =
      some (2, ⟨.ADDI .t0 .t0 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6000_0412#32 =
      some (4, ⟨.BLTU .t0 .t2 (.int64 (-6))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hZ4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = [0, 0, 0, 0] := by decide
  intro k; induction k with
  | zero => intro _ _ hPos; omega
  | succ m ih =>
    intro st hLe _ hPc hInv hZero hT0 hT2 hA0
    let addr : BitVec 32 := BitVec.ofNat 32 (0x6120_0000 - 4 * (m + 1))
    have hAddrN : addr.toNat = 0x6120_0000 - 4 * (m + 1) := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hSpan : InSramSpan addr 4 := by
      have hB : SRAM_BASE.toNat = 0x6100_0000 := rfl
      have hT : SRAM_TOP.toNat = 0x6120_0000 := rfl
      exact ⟨by omega, by omega⟩
    have hAl : isAligned .W32 addr = true := by
      unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, hAddrN]; change (0x6120_0000 - 4 * (m + 1)) % 4 = 0; omega
    obtain ⟨st1, hS0, hPc1, hD1, hR1, hC1, hL1, hTk1⟩ :=
      boot0Step_sram_sw_ex (env := env) hInv.2.1 hPc hDec0 (addr := addr) (val := 0#32)
        (by rw [hT0]; simp [addr]) rfl hAl hSpan
    obtain ⟨st2, hS1, hPc2, hD2, hR2, hC2, hL2, hTk2⟩ :=
      boot0Step_addi_ex (env := env) (by rw [hPc1]; rfl) hDec1
    have hNextT0 : st2.mach.data.regs.get .t0 = BitVec.ofNat 32 (0x6120_0000 - 4 * m) := by
      rw [hR2, regFile_get_set_eq _ .t0 (by decide), hR1, hT0]
      have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      rw [h4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hT2_2 : st2.mach.data.regs.get .t2 = 0x6120_0000#32 := by
      rw [hR2, regFile_get_set_ne _ .t0 .t2 (by decide), hR1]; exact hT2
    have hA0_2 : st2.mach.data.regs.get .a0 = 0x6120_0000#32 := by
      rw [hR2, regFile_get_set_ne _ .t0 .a0 (by decide), hR1]; exact hA0
    have hNs1 : NonSramEq st.mach.data.dmem st1.mach.data.dmem :=
      hD1.symm ▸ nonSramEq_storeInt_sram hSpan _
    have hInv1 : FiveCoreRealMemInv x st1.mach.data.dmem :=
      nonSramEq_preserves_realMemInv hNs1 (hD1.symm ▸ sram_storeInt_preserves_layout hInv.1 hSpan _)
        (hD1.symm ▸ sram_storeInt_preserves_sramMapped hInv.2.1 addr 4 (by decide) _) hInv
    have hZero1 : ∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
        st1.mach.data.dmem.get? a = some 0 := by
      intro a ha1 ha2; rw [hD1, LeanQbe.T.mem_storeInt_def, hZ4]
      by_cases hIn : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + 4
      · have hEqA : addr + BitVec.ofNat 32 (a.toNat - addr.toNat) = a := by
          apply BitVec.eq_of_toNat_eq; rw [bv32_add_ofNat_toNat_l (by omega)]; omega
        have hStIn := storeBytes_get?_inside (m := st.mach.data.dmem) (a := addr)
          (bs := [0, 0, 0, 0]) (by simp) (i := a.toNat - addr.toNat) (by simp; omega)
        rw [hEqA] at hStIn; rw [hStIn]
        have hD : a.toNat - addr.toNat = 0 ∨ a.toNat - addr.toNat = 1 ∨
            a.toNat - addr.toNat = 2 ∨ a.toNat - addr.toNat = 3 := by omega
        rcases hD with h | h | h | h <;> simp [h]
      · rw [storeBytes_get?_outside (by simp) (fun j hj heq => by
          have hj4 : j < 4 := by simpa using hj
          have hN :=
            congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat_l (by omega)] at hN; omega)]
        exact hZero a ha1 ha2
    have hB01 := boot0StepsAvoids_trans
      (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPc, pc32_pc64]; exact hAv0))
      (boot0StepsAvoids_single avoidP hS1 (by unfold pc32; rw [hPc1, pc32_pc64]; simpa using hAv1))
    have hIrq1 : IrqCsrsEq st.mach.data.csrs st1.mach.data.csrs := by
      rw [hC1]; exact IrqCsrsEq.refl _
    have hIrq2 : IrqCsrsEq st1.mach.data.csrs st2.mach.data.csrs := by
      rw [hC2]; exact IrqCsrsEq.refl _
    have hIrq02 : IrqCsrsEq st.mach.data.csrs st2.mach.data.csrs := hIrq1.trans hIrq2
    cases m with
    | zero =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = false := by
        rw [hNextT0, hT2_2]; decide
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
          (cond := false) (tgt := 0x6000_040c#32) ⟨hCond.symm, by decide⟩ (fun h => by cases h)
      have hB03 := boot0StepsAvoids_cast (show 1 + 1 + 1 = 3 * 1 from rfl)
        (boot0StepsAvoids_trans hB01
          (boot0StepsAvoids_single avoidP hS2 (by unfold pc32; rw [hPc2, pc32_pc64]; exact hAv2)))
      exact ⟨st3, hB03, by rw [hPc3]; rfl,
        hD3.symm ▸ hD2.symm ▸ hInv1, hD3.symm ▸ hD2.symm ▸ hNs1,
        boot0NoBioMmio_of_log_eq ((hL3.trans hL2).trans hL1),
        hIrq02.trans (by rw [hC3]; exact IrqCsrsEq.refl _),
        by omega, by rw [hR3]; exact hA0_2, by rw [hR3]; exact hNextT0,
        by rw [hR3]; exact hT2_2, hD3.symm ▸ hD2.symm ▸ hZero1⟩
    | succ m' =>
      have hCond : (st2.mach.data.regs.get .t0).ult (st2.mach.data.regs.get .t2) = true := by
        rw [hNextT0, hT2_2]; unfold BitVec.ult; rw [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), show (0x6120_0000#32).toNat = 0x6120_0000 from rfl]
        exact decide_eq_true (by omega)
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
          (cond := true) (tgt := 0x6000_040c#32) ⟨hCond.symm, by decide⟩ (fun _ => by decide)
      have hB03 := boot0StepsAvoids_trans hB01
        (boot0StepsAvoids_single avoidP hS2 (by
          unfold pc32; rw [hPc2,
          pc32_pc64]; simpa using hAv2))
      obtain ⟨stEnd, hBR, hPcE, hInvE, hNsE, hNbE, hIrqE, hTkE, hA0E, hT0E, hT2E, hZE⟩ :=
        ih st3 (by omega) (Nat.succ_pos m') (by rw [hPc3]; rfl)
          (hD3.symm ▸ hD2.symm ▸ hInv1) (hD3.symm ▸ hD2.symm ▸ hZero1)
          (by rw [hR3]; exact hNextT0) (by rw [hR3]; exact hT2_2) (by rw [hR3]; exact hA0_2)
      have hAll := boot0StepsAvoids_cast (by omega : 1 + 1 + 1 + 3 * (m' + 1) = 3 * (m' + 1 + 1))
        (boot0StepsAvoids_trans hB03 hBR)
      exact ⟨stEnd, hAll, hPcE, hInvE, nonSramEq_trans (hD3.symm ▸ hD2.symm ▸ hNs1) hNsE,
        boot0NoBioMmio_trans_steps hB03.1 hBR.1
          (boot0NoBioMmio_of_log_eq ((hL3.trans hL2).trans hL1)) hNbE,
        (hIrq02.trans (by rw [hC3]; exact IrqCsrsEq.refl _)).trans hIrqE,
        by omega, hA0E, hT0E, hT2E, hZE⟩

/-! ## 5. `clk_2fa0` 20 KiB `.bss` Zero Loop (`0x6000_2fa0..0x6000_2faa`) -/

/-- Execute `clock_350mhz_init`'s `5,120`-word `.bss` zero loop (`0x6000_2fa0..0x6000_2faa`)
in O(1), updating `sramLo` via `rxSramSetRange 7 0 5120 (some 0#32)`. -/
theorem rx_clk_2fa0_loop_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {s : RxState} {st : MmioState 32}
    (hAv0 : avoidP 0x6000_2fa0#32) (hAv1 : avoidP 0x6000_2fa4#32) (hAv2 : avoidP 0x6000_2fa6#32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hPcS : s.pc = 0x6000_2fa0#32)
    (hA4 : s.regs.get .a4 = some 0x6100_0000#32)
    (hA5 : s.regs.get .a5 = some 0x6100_5000#32) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * 5120) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { pc := 0x6000_2faa#32, dt := s.dt + 3 * 5120,
          regs := s.regs.set .a4 (some 0x6100_5000#32),
          sramLo := rxSramSetRange 7 0 5120 (some 0#32) s.sramLo, sramHi := s.sramHi } st' := by
  have hDec0 : boot0FetchDecode 0x6000_2fa0#32 =
      some (4, ⟨.SW .x0 { base := .a4, offset := .int64 0 }⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec1 : boot0FetchDecode 0x6000_2fa4#32 =
      some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6000_2fa6#32 =
      some (4, ⟨.BNE .a4 .a5 (.int64 (-6))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hRun : ∀ (k : Nat) (stC : MmioState 32),
      k ≤ 5120 → 0 < k →
      stC.mach.pc = pc64 0x6000_2fa0#32 →
      FiveCoreRealMemInv x stC.mach.data.dmem →
      stC.mach.data.regs.get .a4 = BitVec.ofNat 32 (0x6100_5000 - 4 * k) →
      stC.mach.data.regs.get .a5 = 0x6100_5000#32 →
      ∃ st', Boot0StepsAvoids env avoidP (3 * k) stC st' ∧
        st'.mach.pc = pc64 0x6000_2faa#32 ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq stC.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio stC st' ∧
        IrqCsrsEq stC.mach.data.csrs st'.mach.data.csrs ∧
        st'.tick = stC.tick + 3 * k ∧
        st'.mach.data.regs = stC.mach.data.regs.set .a4 0x6100_5000#32 ∧
        (∀ wIdx, 5120 - k ≤ wIdx → wIdx < 5120 →
          Mem.loadInt st'.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx)) 4 =
            some 0) ∧
        (∀ a : BitVec 32,
          (a.toNat < 0x6100_5000 - 4 * k ∨ 0x6100_5000 ≤ a.toNat) →
          st'.mach.data.dmem.get? a = stC.mach.data.dmem.get? a) := by
    intro k; induction k with
    | zero => intro _ _ hPos; omega
    | succ m ih =>
      intro stC hLe _ hPc hInvC hA4C hA5C
      let addr : BitVec 32 := BitVec.ofNat 32 (0x6100_5000 - 4 * (m + 1))
      have hAddrN : addr.toNat = 0x6100_5000 - 4 * (m + 1) := by
        dsimp only [addr]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hSpan : InSramSpan addr 4 := by
        have hB : SRAM_BASE.toNat = 0x6100_0000 := rfl
        have hT : SRAM_TOP.toNat = 0x6120_0000 := rfl
        exact ⟨by omega, by omega⟩
      have hAl : isAligned .W32 addr = true := by
        unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, hAddrN]; change (0x6100_5000 - 4 * (m + 1)) % 4 = 0; omega
      obtain ⟨s1, hS0, hPc1, hD1, hR1, hC1, hL1, hTk1⟩ :=
        boot0Step_sram_sw_ex (env := env) hInvC.2.1 hPc hDec0 (addr := addr) (val := 0#32)
          (by rw [hA4C]; simp [addr]) rfl hAl hSpan
      obtain ⟨s2, hS1, hPc2, hD2, hR2, hC2, hL2, hTk2⟩ :=
        boot0Step_addi_ex (env := env) (by rw [hPc1]; rfl) hDec1
      have hNextA4 : s2.mach.data.regs.get .a4 = BitVec.ofNat 32 (0x6100_5000 - 4 * m) := by
        rw [hR2, regFile_get_set_eq _ .a4 (by decide), hR1, hA4C]
        have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
        rw [h4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega
      have hA5_2 : s2.mach.data.regs.get .a5 = 0x6100_5000#32 := by
        rw [hR2, regFile_get_set_ne _ .a4 .a5 (by decide), hR1]; exact hA5C
      have hNs1 : NonSramEq stC.mach.data.dmem s1.mach.data.dmem :=
        hD1.symm ▸ nonSramEq_storeInt_sram hSpan _
      have hInv1 : FiveCoreRealMemInv x s1.mach.data.dmem :=
        nonSramEq_preserves_realMemInv hNs1
          (hD1.symm ▸ sram_storeInt_preserves_layout hInvC.1 hSpan _)
          (hD1.symm ▸ sram_storeInt_preserves_sramMapped hInvC.2.1 addr 4 (by decide) _) hInvC
      have hLoadSelf : Mem.loadInt s1.mach.data.dmem addr 4 = some 0 := by
        rw [hD1, mem_loadInt_storeInt_self (by decide), ofBytes_toBytes]; rfl
      have hOut1 : ∀ a : BitVec 32, (a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) →
          s1.mach.data.dmem.get? a = stC.mach.data.dmem.get? a := by
        intro a ha; rw [hD1, LeanQbe.T.mem_storeInt_def]
        exact storeBytes_get?_outside (by rw [Int.toBytes_length]; decide) (fun j hj heq => by
          rw [Int.toBytes_length] at hj
          have hN := congrArg BitVec.toNat heq; rw [bv32_add_ofNat_toNat_l (by omega)] at hN; omega)
      have hB01 := boot0StepsAvoids_trans
        (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPc, pc32_pc64]; exact hAv0))
        (boot0StepsAvoids_single avoidP hS1 (by
          unfold pc32; rw [hPc1,
          pc32_pc64]; simpa using hAv1))
      have hIrq1 : IrqCsrsEq stC.mach.data.csrs s1.mach.data.csrs := by
        rw [hC1]; exact IrqCsrsEq.refl _
      have hIrq2 : IrqCsrsEq s1.mach.data.csrs s2.mach.data.csrs := by
        rw [hC2]; exact IrqCsrsEq.refl _
      have hIrq02 : IrqCsrsEq stC.mach.data.csrs s2.mach.data.csrs := hIrq1.trans hIrq2
      have hReg2 : s2.mach.data.regs =
        stC.mach.data.regs.set .a4 (BitVec.ofNat 32 (0x6100_5000 - 4 * m)) := by
        rw [hR2, hR1]
        have hEqV : stC.mach.data.regs.get .a4 + (4 : Int64).toBitVec.setWidth 32 =
            BitVec.ofNat 32 (0x6100_5000 - 4 * m) := by
          rw [hA4C, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hEqV]
      cases m with
      | zero =>
        have hCond : (s2.mach.data.regs.get .a4 != s2.mach.data.regs.get .a5) = false := by
          rw [hNextA4, hA5_2]; decide
        obtain ⟨s3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
          boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
            (cond := false) (tgt := 0x6000_2fa0#32) ⟨hCond.symm, by decide⟩ (fun h => by cases h)
        have hB03 := boot0StepsAvoids_cast (show 1 + 1 + 1 = 3 * 1 from rfl)
          (boot0StepsAvoids_trans hB01
            (boot0StepsAvoids_single avoidP hS2 (by unfold pc32; rw [hPc2, pc32_pc64]; exact hAv2)))
        refine ⟨s3, hB03, by rw [hPc3]; rfl, hD3.symm ▸ hD2.symm ▸ hInv1,
          hD3.symm ▸ hD2.symm ▸ hNs1,
          boot0NoBioMmio_of_log_eq ((hL3.trans hL2).trans hL1),
          hIrq02.trans (by rw [hC3]; exact IrqCsrsEq.refl _), by omega,
          by rw [hR3, hReg2], ?_, ?_⟩
        · intro wIdx h1 h2
          have hw : wIdx = 5119 := by omega
          subst hw; rw [hD3, hD2]
          have hAE : RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * 5119) = addr := by decide
          rw [hAE]; exact hLoadSelf
        · intro a ha; rw [hD3, hD2]; exact hOut1 a (by omega)
      | succ m' =>
        have hCond : (s2.mach.data.regs.get .a4 != s2.mach.data.regs.get .a5) = true := by
          rw [hNextA4, hA5_2]; apply bne_iff_ne.mpr; intro he
          have hN := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
          change 0x6100_5000 - 4 * (m' + 1) = 0x6100_5000 at hN; omega
        obtain ⟨s3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
          boot0Step_branch_ex (env := env) (by rw [hPc2]; rfl) hDec2
            (cond := true) (tgt := 0x6000_2fa0#32) ⟨hCond.symm, by decide⟩ (fun _ => by decide)
        have hB03 := boot0StepsAvoids_trans hB01
          (boot0StepsAvoids_single avoidP hS2 (by
            unfold pc32; rw [hPc2,
            pc32_pc64]; simpa using hAv2))
        obtain ⟨stEnd, hBR, hPcE, hInvE, hNsE, hNbE, hIrqE, hTkE, hRegE, hZEnd, hOutE⟩ :=
          ih s3 (by omega) (Nat.succ_pos m') (by rw [hPc3]; rfl)
            (hD3.symm ▸ hD2.symm ▸ hInv1) (by rw [hR3]; exact hNextA4) (by rw [hR3]; exact hA5_2)
        have hAll := boot0StepsAvoids_cast (by omega : 1 + 1 + 1 + 3 * (m' + 1) = 3 * (m' + 1 + 1))
          (boot0StepsAvoids_trans hB03 hBR)
        refine ⟨stEnd, hAll, hPcE, hInvE, nonSramEq_trans (hD3.symm ▸ hD2.symm ▸ hNs1) hNsE,
          boot0NoBioMmio_trans_steps hB03.1 hBR.1
            (boot0NoBioMmio_of_log_eq ((hL3.trans hL2).trans hL1)) hNbE,
          (hIrq02.trans (by rw [hC3]; exact IrqCsrsEq.refl _)).trans hIrqE, by omega, ?_, ?_, ?_⟩
        · rw [hRegE, hR3, hReg2, RegFile.set_set_same]
        · intro wIdx h1 h2
          by_cases hEqW : wIdx = 5120 - (m' + 2)
          · subst hEqW
            have hAE : RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * (5120 - (m' + 2))) = addr := by
              apply BitVec.eq_of_toNat_eq
              have hLB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := rfl
              rw [bv32_add_ofNat_toNat_l (by omega), hAddrN]; omega
            rw [hAE]
            have hSame : Mem.loadInt stEnd.mach.data.dmem addr 4 =
              Mem.loadInt s1.mach.data.dmem addr 4 := by
              rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
              rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
              apply List.map_congr_left; intro i hi
              have hi4 : i < 4 := List.mem_range.mp hi
              have hEq3 := hOutE (addr + BitVec.ofNat 32 i)
                (Or.inl (by rw [bv32_add_ofNat_toNat_l (by omega)]; omega))
              rw [hEq3, hD3, hD2]
            rw [hSame]; exact hLoadSelf
          · exact hZEnd wIdx (by omega) h2
        · intro a ha
          have h1 := hOutE a (ha.elim (fun h => Or.inl (by omega)) Or.inr)
          rw [h1, hD3, hD2]; exact hOut1 a (by omega)
  obtain ⟨st', hB, hPc', hInv', hNs', hNb', hIrq', hTk', hReg', hZ', hOut'⟩ :=
    hRun 5120 st (Nat.le_refl _) (by decide) (by rw [hM.1, hPcS]) hInv
      (hM.2.2.1 .a4 _ hA4) (hM.2.2.1 .a5 _ hA5)
  refine ⟨st', hB, hInv', hNs', hNb', hIrq', hPc', by dsimp only; rw [hTk', hM.2.1]; omega,
    hReg'.symm ▸ rxRegs_set_agrees hM.2.2.1 .a4 _ _ (fun _ h => (Option.some.inj h).symm), ?_, ?_⟩
  · intro wIdx w hw hGet
    rw [rxSramSetRange_get 7 0 5120 wIdx (some 0#32) s.sramLo hw] at hGet
    by_cases hlt : wIdx < 5120
    · have hIn : 0 ≤ wIdx ∧ wIdx < 5120 := ⟨Nat.zero_le _, hlt⟩
      simp only [hIn, and_self, ↓reduceIte, Option.some.injEq] at hGet
      rw [← hGet]; exact hZ' wIdx (by omega) hlt
    · have hNot : ¬(0 ≤ wIdx ∧ wIdx < 5120) := by omega
      simp only [hNot, ↓reduceIte] at hGet
      have hSame : Mem.loadInt st'.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx)) 4 =
          Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx)) 4 := by
        rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
        rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
        apply List.map_congr_left; intro i hi
        have hi4 : i < 4 := List.mem_range.mp hi
        have hLB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := rfl
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hOut' _ (Or.inr (by rw [bv32_add_ofNat_toNat_l (by omega)]; omega))
      rw [hSame]; exact hM.2.2.2.1 wIdx w hw hGet
  · intro wIdx w hw hGet
    have hSame : Mem.loadInt st'.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx)) 4 =
        Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx)) 4 := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
      rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
      apply List.map_congr_left; intro i hi
      have hi4 : i < 4 := List.mem_range.mp hi
      have hHB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := rfl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hOut' _ (Or.inr (by rw [bv32_add_ofNat_toNat_l (by omega)]; omega))
    rw [hSame]; exact hM.2.2.2.2 wIdx w hw hGet

/-! ## 6. Generic O(1) 3-Instruction Register Countdown Loops (`delay36`, `delay2`, `clk_30d2/314c`)
-/

/-- Collapses ANY 3-instruction countdown loop where the first instruction jumps (`JAL .x0 off1`)
or no-ops (`ADDI .x0 .x0 0`), the second decrements `r` (`ADDI r r (-1)`), and the third branches
back (`BNE r .x0 backOff`) — covers ALL ~30 `span = 36B` hardened delay loops and `0x6000_2ca0`! -/
theorem rx_delay3_jFirst_loop (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 pc1 pc2 pcExit : BitVec 32) (sz0 sz1 sz2 : Nat)
    (op0 : Operation) (r : Reg) (offBack : Int64) (n : Nat)
    {s : RxState} {st : MmioState 32}
    (hrNz : r ≠ .x0) (hnPos : 0 < n) (hnLt : n < 2 ^ 32)
    (hOp0 : (∃ off1 : Int64, op0 = .JAL .x0 (.int64 off1) ∧
              pc0 + off1.toBitVec.setWidth 32 = pc1 ∧ pc1.toNat % 2 = 0) ∨
            (op0 = .ADDI .x0 .x0 (.int64 0) ∧ pc0 + BitVec.ofNat 32 sz0 = pc1))
    (hPc2 : pc1 + BitVec.ofNat 32 sz1 = pc2)
    (hBack : pc2 + offBack.toBitVec.setWidth 32 = pc0)
    (hPc0Ev : pc0.toNat % 2 = 0) (hExit : pc2 + BitVec.ofNat 32 sz2 = pcExit)
    (hDec0 : boot0FetchDecode pc0 = some (sz0, ⟨op0⟩))
    (hDec1 : boot0FetchDecode pc1 = some (sz1, ⟨.ADDI r r (.int64 (-1))⟩))
    (hDec2 : boot0FetchDecode pc2 = some (sz2, ⟨.BNE r .x0 (.int64 offBack)⟩))
    (hAv0 : avoidP pc0) (hAv1 : avoidP pc1) (hAv2 : avoidP pc2)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hPcS : s.pc = pc0)
    (hReg : s.regs.get r = some (BitVec.ofNat 32 n)) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * n) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { s with pc := pcExit, dt := s.dt + 3 * n, regs := s.regs.set r (some 0#32) } st' := by
  have hStep0 : ∀ stc : MmioState 32, stc.mach.pc = pc64 pc0 →
      ∃ st1, Boot0Step env stc st1 ∧ st1.mach.pc = pc64 pc1 ∧
        st1.mach.data.dmem = stc.mach.data.dmem ∧ st1.mach.data.regs = stc.mach.data.regs ∧
        IrqCsrsEq stc.mach.data.csrs st1.mach.data.csrs ∧
        st1.mmioLog = stc.mmioLog ∧ st1.tick = stc.tick + 1 := by
    intro stc hPcC
    rcases hOp0 with ⟨off1, rfl, hTgt, hEv1⟩ | ⟨rfl, hNext⟩
    · exact ⟨_, boot0Step_jal (env := env) (st := stc) hPcC hDec0 hTgt hEv1, rfl, rfl,
        regFile_set_x0 stc.mach.data.regs (pc0 + BitVec.ofNat 32 sz0), IrqCsrsEq.refl _, rfl, rfl⟩
    · obtain ⟨st1, hS, hPc1, hD1, hR1, hC1, hL1, hTk1⟩ :=
        boot0Step_addi_ex (env := env) (st := stc) hPcC hDec0
      exact ⟨st1, hS, by rw [hPc1, hNext], hD1, by rw [hR1, regFile_set_x0],
        by rw [hC1]; exact IrqCsrsEq.refl _, hL1, hTk1⟩
  have hRun : ∀ (m : Nat) (stc : MmioState 32),
      m + 1 < 2 ^ 32 →
      stc.mach.pc = pc64 pc0 → stc.mach.data.regs.get r = BitVec.ofNat 32 (m + 1) →
      ∃ st', Boot0StepsAvoids env avoidP (3 * (m + 1)) stc st' ∧
        st'.mach.pc = pc64 pcExit ∧
        st'.mach.data.dmem = stc.mach.data.dmem ∧
        st'.mach.data.regs = stc.mach.data.regs.set r 0#32 ∧
        IrqCsrsEq stc.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = stc.mmioLog ∧ st'.tick = stc.tick + 3 * (m + 1) := by
    intro m; induction m with
    | zero =>
      intro stc _ hPcC hRC
      obtain ⟨st1, hS0, hPc1, hD1, hR1, hIrq1, hL1, hTk1⟩ := hStep0 stc hPcC
      obtain ⟨st2, hS1, hPc2', hD2, hR2, hC2, hL2, hTk2⟩ :=
        boot0Step_addi_ex (env := env) hPc1 hDec1
      have hDec0V : BitVec.ofNat 32 1 + (-1 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hReg2 : st2.mach.data.regs = stc.mach.data.regs.set r 0#32 := by
        rw [hR2, hR1, hRC, hDec0V]
      have hR2r : st2.mach.data.regs.get r = 0#32 := by
        rw [hReg2, regFile_get_set_same _ hrNz]
      have hPc2Eq : st2.mach.pc = pc64 pc2 := by rw [hPc2', hPc2]
      have hCond : (st2.mach.data.regs.get r != st2.mach.data.regs.get .x0) = false := by
        rw [hR2r, regFile_get_x0]; rfl
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) hPc2Eq hDec2 (cond := false) (tgt := pc0)
          ⟨hCond.symm, hBack.symm⟩ (fun h => by cases h)
      have hB03 := boot0StepsAvoids_cast (show 1 + 1 + 1 = 3 * 1 from rfl)
        (boot0StepsAvoids_trans
          (boot0StepsAvoids_trans
            (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPcC, pc32_pc64]; exact hAv0))
            (boot0StepsAvoids_single avoidP hS1 (by unfold pc32; rw [hPc1, pc32_pc64]; exact hAv1)))
          (boot0StepsAvoids_single avoidP hS2 (by unfold pc32; rw [hPc2Eq, pc32_pc64]; exact hAv2)))
      have hIrq2 : IrqCsrsEq st1.mach.data.csrs st2.mach.data.csrs := by
        rw [hC2]; exact IrqCsrsEq.refl _
      have hIrq3 : IrqCsrsEq st2.mach.data.csrs st3.mach.data.csrs := by
        rw [hC3]; exact IrqCsrsEq.refl _
      exact ⟨st3, hB03, by rw [hPc3]; simp only [Bool.false_eq_true, ↓reduceIte, hExit],
        (hD3.trans hD2).trans hD1, by rw [hR3, hReg2],
        (hIrq1.trans hIrq2).trans hIrq3, (hL3.trans hL2).trans hL1, by omega⟩
    | succ m' ih =>
      intro stc hLt hPcC hRC
      obtain ⟨st1, hS0, hPc1, hD1, hR1, hIrq1, hL1, hTk1⟩ := hStep0 stc hPcC
      obtain ⟨st2, hS1, hPc2', hD2, hR2, hC2, hL2, hTk2⟩ :=
        boot0Step_addi_ex (env := env) hPc1 hDec1
      have hDecVal : BitVec.ofNat 32 (m' + 1 + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (m' + 1) := bv32_add_neg1 (m' + 1)
      have hReg2 : st2.mach.data.regs = stc.mach.data.regs.set r (BitVec.ofNat 32 (m' + 1)) := by
        rw [hR2, hR1, hRC, hDecVal]
      have hR2r : st2.mach.data.regs.get r = BitVec.ofNat 32 (m' + 1) := by
        rw [hReg2, regFile_get_set_same _ hrNz]
      have hPc2Eq : st2.mach.pc = pc64 pc2 := by rw [hPc2', hPc2]
      have hCond : (st2.mach.data.regs.get r != st2.mach.data.regs.get .x0) = true := by
        rw [hR2r, regFile_get_x0]; apply bne_iff_ne.mpr; intro he
        have hN := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        change m' + 1 = 0 at hN; omega
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) hPc2Eq hDec2 (cond := true) (tgt := pc0)
          ⟨hCond.symm, hBack.symm⟩ (fun _ => hPc0Ev)
      have hB03 := boot0StepsAvoids_trans
        (boot0StepsAvoids_trans
          (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPcC, pc32_pc64]; exact hAv0))
          (boot0StepsAvoids_single avoidP hS1 (by unfold pc32; rw [hPc1, pc32_pc64]; exact hAv1)))
        (boot0StepsAvoids_single avoidP hS2 (by unfold pc32; rw [hPc2Eq, pc32_pc64]; exact hAv2))
      obtain ⟨stEnd, hBR, hPcE, hDE, hRE, hIrqE, hLE, hTkE⟩ :=
        ih st3 (by omega) (by rw [hPc3]; simp only [↓reduceIte]) (by rw [hR3]; exact hR2r)
      have hAll := boot0StepsAvoids_cast (by omega : 1 + 1 + 1 + 3 * (m' + 1) = 3 * (m' + 1 + 1))
        (boot0StepsAvoids_trans hB03 hBR)
      have hIrq2 : IrqCsrsEq st1.mach.data.csrs st2.mach.data.csrs := by
        rw [hC2]; exact IrqCsrsEq.refl _
      have hIrq3 : IrqCsrsEq st2.mach.data.csrs st3.mach.data.csrs := by
        rw [hC3]; exact IrqCsrsEq.refl _
      exact ⟨stEnd, hAll, hPcE, hDE.trans ((hD3.trans hD2).trans hD1),
        by rw [hRE, hR3, hReg2, RegFile.set_set_same],
        ((hIrq1.trans hIrq2).trans hIrq3).trans hIrqE,
        hLE.trans ((hL3.trans hL2).trans hL1), by omega⟩
  obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨st', hB, hPc', hD', hR', hIrq', hL', hTk'⟩ :=
    hRun m0 st hnLt (by rw [hM.1, hPcS]) (hM.2.2.1 r _ hReg)
  exact ⟨st', hB, hD'.symm ▸ hInv, hD'.symm ▸ nonSramEq_refl _, boot0NoBioMmio_of_log_eq hL',
    hIrq', hPc', by dsimp only; rw [hTk', hM.2.1]; omega,
    hR'.symm ▸ rxRegs_set_agrees hM.2.2.1 r _ _ (fun _ h => (Option.some.inj h).symm),
    hD'.symm ▸ hM.2.2.2.1, hD'.symm ▸ hM.2.2.2.2⟩

/-- Collapses `clk_30d2` / `clk_314c` countdown loops (`ADDI r r (-1); JAL .x0 off1; BNE r .x0
backOff`). -/
theorem rx_delay3_decFirst_loop (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 pc1 pc2 pcExit : BitVec 32) (off1 offBack : Int64) (r : Reg) (n : Nat)
    {s : RxState} {st : MmioState 32}
    (hrNz : r ≠ .x0) (hnPos : 0 < n) (hnLt : n < 2 ^ 32)
    (hPc1 : pc0 + 2#32 = pc1)
    (hPc2 : pc1 + off1.toBitVec.setWidth 32 = pc2) (hPc2Ev : pc2.toNat % 2 = 0)
    (hBack : pc2 + offBack.toBitVec.setWidth 32 = pc0) (hPc0Ev : pc0.toNat % 2 = 0)
    (hExit : pc2 + 2#32 = pcExit)
    (hDec0 : boot0FetchDecode pc0 = some (2, ⟨.ADDI r r (.int64 (-1))⟩))
    (hDec1 : boot0FetchDecode pc1 = some (2, ⟨.JAL .x0 (.int64 off1)⟩))
    (hDec2 : boot0FetchDecode pc2 = some (2, ⟨.BNE r .x0 (.int64 offBack)⟩))
    (hAv0 : avoidP pc0) (hAv1 : avoidP pc1) (hAv2 : avoidP pc2)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hPcS : s.pc = pc0)
    (hReg : s.regs.get r = some (BitVec.ofNat 32 n)) :
    ∃ st', Boot0StepsAvoids env avoidP (3 * n) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { s with pc := pcExit, dt := s.dt + 3 * n, regs := s.regs.set r (some 0#32) } st' := by
  have hRun : ∀ (m : Nat) (stc : MmioState 32),
      m + 1 < 2 ^ 32 →
      stc.mach.pc = pc64 pc0 → stc.mach.data.regs.get r = BitVec.ofNat 32 (m + 1) →
      ∃ st', Boot0StepsAvoids env avoidP (3 * (m + 1)) stc st' ∧
        st'.mach.pc = pc64 pcExit ∧
        st'.mach.data.dmem = stc.mach.data.dmem ∧
        st'.mach.data.regs = stc.mach.data.regs.set r 0#32 ∧
        IrqCsrsEq stc.mach.data.csrs st'.mach.data.csrs ∧
        st'.mmioLog = stc.mmioLog ∧ st'.tick = stc.tick + 3 * (m + 1) := by
    intro m; induction m with
    | zero =>
      intro stc _ hPcC hRC
      obtain ⟨st1, hS0, hPc1', hD1, hR1, hC1, hL1, hTk1⟩ :=
        boot0Step_addi_ex (env := env) hPcC hDec0
      have hPc1Eq : st1.mach.pc = pc64 pc1 := by rw [hPc1', hPc1]
      have hS1 := boot0Step_jal (env := env) hPc1Eq hDec1 hPc2 hPc2Ev
      let st2 : MmioState 32 :=
        { mach := ⟨{ st1.mach.data with
                     regs := st1.mach.data.regs.set .x0 (pc1 + BitVec.ofNat 32 2)
                     csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
                   pc64 pc2⟩
          mmioLog := st1.mmioLog
          tick := st1.tick + 1 }
      have hDec0V : BitVec.ofNat 32 1 + (-1 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hReg2 : st2.mach.data.regs = stc.mach.data.regs.set r 0#32 := by
        dsimp only [st2]; rw [regFile_set_x0, hR1, hRC, hDec0V]
      have hR2r : st2.mach.data.regs.get r = 0#32 := by
        rw [hReg2, regFile_get_set_same _ hrNz]
      have hCond : (st2.mach.data.regs.get r != st2.mach.data.regs.get .x0) = false := by
        rw [hR2r, regFile_get_x0]; rfl
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) rfl hDec2 (cond := false) (tgt := pc0)
          ⟨hCond.symm, hBack.symm⟩ (fun h => by cases h)
      have hB03 := boot0StepsAvoids_cast (show 1 + 1 + 1 = 3 * 1 from rfl)
        (boot0StepsAvoids_trans
          (boot0StepsAvoids_trans
            (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPcC, pc32_pc64]; exact hAv0))
            (boot0StepsAvoids_single avoidP hS1 (by
              unfold pc32; rw [hPc1Eq,
              pc32_pc64]; exact hAv1)))
          (boot0StepsAvoids_single avoidP hS2
            (by unfold pc32; dsimp only [st2]; rw [pc32_pc64]; exact hAv2)))
      have hIrq1 : IrqCsrsEq stc.mach.data.csrs st1.mach.data.csrs := by
        rw [hC1]; exact IrqCsrsEq.refl _
      have hIrq3 : IrqCsrsEq st2.mach.data.csrs st3.mach.data.csrs := by
        rw [hC3]; exact IrqCsrsEq.refl _
      exact ⟨st3, hB03, by rw [hPc3]; simp only [Bool.false_eq_true, ↓reduceIte, hExit],
        hD3.trans hD1, by rw [hR3, hReg2],
        (hIrq1.trans (IrqCsrsEq.refl _)).trans hIrq3, hL3.trans hL1,
          by dsimp only [st2] at hTk3; omega⟩
    | succ m' ih =>
      intro stc hLt hPcC hRC
      obtain ⟨st1, hS0, hPc1', hD1, hR1, hC1, hL1, hTk1⟩ :=
        boot0Step_addi_ex (env := env) hPcC hDec0
      have hPc1Eq : st1.mach.pc = pc64 pc1 := by rw [hPc1', hPc1]
      have hS1 := boot0Step_jal (env := env) hPc1Eq hDec1 hPc2 hPc2Ev
      let st2 : MmioState 32 :=
        { mach := ⟨{ st1.mach.data with
                     regs := st1.mach.data.regs.set .x0 (pc1 + BitVec.ofNat 32 2)
                     csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
                   pc64 pc2⟩
          mmioLog := st1.mmioLog
          tick := st1.tick + 1 }
      have hDecVal : BitVec.ofNat 32 (m' + 1 + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (m' + 1) := bv32_add_neg1 (m' + 1)
      have hReg2 : st2.mach.data.regs = stc.mach.data.regs.set r (BitVec.ofNat 32 (m' + 1)) := by
        dsimp only [st2]; rw [regFile_set_x0, hR1, hRC, hDecVal]
      have hR2r : st2.mach.data.regs.get r = BitVec.ofNat 32 (m' + 1) := by
        rw [hReg2, regFile_get_set_same _ hrNz]
      have hCond : (st2.mach.data.regs.get r != st2.mach.data.regs.get .x0) = true := by
        rw [hR2r, regFile_get_x0]; apply bne_iff_ne.mpr; intro he
        have hN := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        change m' + 1 = 0 at hN; omega
      obtain ⟨st3, hS2, hPc3, hD3, hR3, hC3, hL3, hTk3⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) rfl hDec2 (cond := true) (tgt := pc0)
          ⟨hCond.symm, hBack.symm⟩ (fun _ => hPc0Ev)
      have hB03 := boot0StepsAvoids_trans
        (boot0StepsAvoids_trans
          (boot0StepsAvoids_single avoidP hS0 (by unfold pc32; rw [hPcC, pc32_pc64]; exact hAv0))
          (boot0StepsAvoids_single avoidP hS1 (by unfold pc32; rw [hPc1Eq, pc32_pc64]; exact hAv1)))
        (boot0StepsAvoids_single avoidP hS2
          (by unfold pc32; dsimp only [st2]; rw [pc32_pc64]; exact hAv2))
      obtain ⟨stEnd, hBR, hPcE, hDE, hRE, hIrqE, hLE, hTkE⟩ :=
        ih st3 (by omega) (by rw [hPc3]; simp only [↓reduceIte]) (by rw [hR3]; exact hR2r)
      have hAll := boot0StepsAvoids_cast (by omega : 1 + 1 + 1 + 3 * (m' + 1) = 3 * (m' + 1 + 1))
        (boot0StepsAvoids_trans hB03 hBR)
      have hIrq1 : IrqCsrsEq stc.mach.data.csrs st1.mach.data.csrs := by
        rw [hC1]; exact IrqCsrsEq.refl _
      have hIrq3 : IrqCsrsEq st2.mach.data.csrs st3.mach.data.csrs := by
        rw [hC3]; exact IrqCsrsEq.refl _
      exact ⟨stEnd, hAll, hPcE, hDE.trans (hD3.trans hD1),
        by rw [hRE, hR3, hReg2, RegFile.set_set_same],
        ((hIrq1.trans (IrqCsrsEq.refl _)).trans hIrq3).trans hIrqE,
        hLE.trans (hL3.trans hL1), by dsimp only [st2] at hTk3; omega⟩
  obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨st', hB, hPc', hD', hR', hIrq', hL', hTk'⟩ :=
    hRun m0 st hnLt (by rw [hM.1, hPcS]) (hM.2.2.1 r _ hReg)
  exact ⟨st', hB, hD'.symm ▸ hInv, hD'.symm ▸ nonSramEq_refl _, boot0NoBioMmio_of_log_eq hL',
    hIrq', hPc', by dsimp only; rw [hTk', hM.2.1]; omega,
    hR'.symm ▸ rxRegs_set_agrees hM.2.2.1 r _ _ (fun _ h => (Option.some.inj h).symm),
    hD'.symm ▸ hM.2.2.2.1, hD'.symm ▸ hM.2.2.2.2⟩

/-! ## 7. `erase_secrets` Unmapped-M2 Constant-Byte Check Loops (`0x6000_9b16`, `0x6000_9be4`) -/

/-- Collapses `0x6000_9b16` and `0x6000_9be4` (`c.beqz a1, exit; lbu a2, 0(a0); c.addi a0, 1;
c.addi a1, -1; beq a2, s2, -10`) in O(1), collapsing all `292,608` steps across `erase1/2/3`! -/
theorem rx_erase_check_loop_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 : BitVec 32) (exitOff : Int64) (base expected : BitVec 32) (n : Nat)
    {s : RxState} {st : MmioState 32}
    (hExpLt : expected.toNat < 256) (hNoWrap : base.toNat + n < 2 ^ 32)
    (hPc0Ev : pc0.toNat % 2 = 0)
    (hExitEv : (pc0 + exitOff.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec0 : boot0FetchDecode pc0 = some (2, ⟨.BEQ .a1 .x0 (.int64 exitOff)⟩))
    (hDec1 : boot0FetchDecode (pc0 + 2#32) = some (4, ⟨.LBU .a2
      { base := .a0,
        offset := .int64 0 }⟩))
    (hDec2 : boot0FetchDecode (pc0 + 6#32) = some (2, ⟨.ADDI .a0 .a0 (.int64 1)⟩))
    (hDec3 : boot0FetchDecode (pc0 + 8#32) = some (2, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩))
    (hDec4 : boot0FetchDecode (pc0 + 10#32) = some (4, ⟨.BEQ .a2 .s2 (.int64 (-10))⟩))
    (hAv0 : avoidP pc0) (hAv1 : avoidP (pc0 + 2#32)) (hAv2 : avoidP (pc0 + 6#32))
    (hAv3 : avoidP (pc0 + 8#32)) (hAv4 : avoidP (pc0 + 10#32))
    (hUnm : ∀ i < n, realUnmappedAddrB (base + BitVec.ofNat 32 i) = true ∧
      isBioM0AddrB (base + BitVec.ofNat 32 i) = false)
    (hRead : ∀ i < n, ∀ t, env.mmioRead t (base + BitVec.ofNat 32 i) 8 = expected.setWidth 8)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hPcS : s.pc = pc0)
    (hA0 : s.regs.get .a0 = some base)
    (hA1 : s.regs.get .a1 = some (BitVec.ofNat 32 n))
    (hS2 : s.regs.get .s2 = some expected) :
    ∃ st', Boot0StepsAvoids env avoidP (5 * n + 1) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { s with
          pc := pc0 + exitOff.toBitVec.setWidth 32
          dt := s.dt + (5 * n + 1)
          regs := if n = 0 then s.regs
            else ((s.regs.set .a0 (some (base + BitVec.ofNat 32 n))).set .a1 (some 0#32)).set
              .a2 (some expected) } st' := by
  let mmioExp : Nat → BitVec 32 → Nat → Option (BitVec 32) :=
    fun _ a w => if w == 8 && (base.toNat ≤ a.toNat && a.toNat < base.toNat + n)
      then some expected else none
  have hEnvE : RxEnvAgrees t0 env mmioExp := by
    intro dt a w v hv; dsimp only [mmioExp] at hv
    split at hv
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, hLo, hHi⟩; injection hv with hEq; subst hEq
      have hAE : base + BitVec.ofNat 32 (a.toNat - base.toNat) = a := by
        apply BitVec.eq_of_toNat_eq; rw [bv32_add_ofNat_toNat_l (by omega)]; omega
      have hr := hRead (a.toNat - base.toNat) (by omega) (t0 + dt)
      rwa [hAE] at hr
    · cases hv
  have hMaskExp : expected &&& 0xFF#32 = expected := bv32_and_ff_of_lt hExpLt
  have hBackEq : (pc0 + 10#32) + (-10 : Int64).toBitVec.setWidth 32 = pc0 := by
    rw [BitVec.add_assoc]; simp
  have hPos1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
  have hRun : ∀ (k : Nat) (sc : RxState) (stc : MmioState 32),
      k ≤ n → sc.pc = pc0 →
      sc.regs.get .a0 = some (base + BitVec.ofNat 32 (n - k)) →
      sc.regs.get .a1 = some (BitVec.ofNat 32 k) →
      sc.regs.get .s2 = some expected →
      FiveCoreRealMemInv x stc.mach.data.dmem →
      RxStateMatches t0 sc stc →
      ∃ st', Boot0StepsAvoids env avoidP (5 * k + 1) stc st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq stc.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio stc st' ∧
        IrqCsrsEq stc.mach.data.csrs st'.mach.data.csrs ∧
        RxStateMatches t0
          { sc with
            pc := pc0 + exitOff.toBitVec.setWidth 32
            dt := sc.dt + (5 * k + 1)
            regs := if k = 0 then sc.regs
              else ((sc.regs.set .a0 (some (base + BitVec.ofNat 32 n))).set .a1 (some 0#32)).set
                .a2 (some expected) } st' := by
    intro k; induction k with
    | zero =>
      intro sc stc _ hPcC _ hA1C _ hInvC hMC
      have hEx0 : rxExecOp x mmioExp 2 (.BEQ .a1 .x0 (.int64 exitOff)) sc =
          some { sc with pc := pc0 + exitOff.toBitVec.setWidth 32, dt := sc.dt + 1 } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
        rw [hPcC, hA1C, show sc.regs.get .x0 = some 0#32 from rfl]
        simp only [show (BitVec.ofNat 32 0 == 0#32) = true from rfl, ↓reduceIte,
          ite_eq_left hExitEv]
      obtain ⟨st1, hS0, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        rxExecOp_sound env hEnvE hInvC hMC (by rw [hPcC]; exact hDec0) hEx0
      exact ⟨st1,
        boot0StepsAvoids_single avoidP hS0 (by
        unfold pc32; rw [hMC.1, hPcC,
        pc32_pc64]; exact hAv0),
        hInv1, hNs1, hNb1, hIrq1, by simp only [↓reduceIte]; exact hM1⟩
    | succ m ih =>
      intro sc stc hLe hPcC hA0C hA1C hS2C hInvC hMC
      have hNe0 : (BitVec.ofNat 32 (m + 1) == 0#32) = false := by
        apply beq_false_of_ne; intro he
        have hN := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        change m + 1 = 0 at hN; omega
      have hPc2Ev : (pc0 + 2#32).toNat % 2 = 0 := by
        rw [BitVec.toNat_add]; change (pc0.toNat + 2) % 2 ^ 32 % 2 = 0; omega
      have hEx0 : rxExecOp x mmioExp 2 (.BEQ .a1 .x0 (.int64 exitOff)) sc =
          some { sc with pc := pc0 + 2#32, dt := sc.dt + 1 } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
        rw [hPcC, hA1C, show sc.regs.get .x0 = some 0#32 from rfl]
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte, ite_eq_left hPc2Ev]
      obtain ⟨st1, hS0, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        rxExecOp_sound env hEnvE hInvC hMC (by rw [hPcC]; exact hDec0) hEx0
      let s1 : RxState := { sc with pc := pc0 + 2#32, dt := sc.dt + 1 }
      let idx := n - (m + 1)
      let curAddr := base + BitVec.ofNat 32 idx
      have hCurN : curAddr.toNat = base.toNat + idx := bv32_add_ofNat_toNat_l (by omega)
      have hUnmI := hUnm idx (by omega)
      have hPc6 : (pc0 + 2#32) + BitVec.ofNat 32 4 = pc0 + 6#32 := by rw [BitVec.add_assoc]; rfl
      have hEx1 : rxExecOp x mmioExp 4 (.LBU .a2 { base := .a0, offset := .int64 0 }) s1 =
          some
            { sc with
              pc := pc0 + 6#32, dt := sc.dt + 2,
              regs := sc.regs.set .a2 (some expected) } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s1]
        rw [hA0C]; simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        have hAl8 : isAligned .W8 curAddr = true := rfl
        have hCondE : (8 == 8 &&
          (base.toNat ≤ curAddr.toNat && curAddr.toNat < base.toNat + n)) = true := by
          rw [hCurN]; dsimp only [idx]
          simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega
        dsimp only [curAddr, idx] at hAl8 hUnmI hCondE
        simp only [hAl8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnmI.1, hUnmI.2,
          Bool.not_false, mmioExp, hCondE, Option.map_some, rxSextVal,
          show (MemWidth.W8 == MemWidth.W8) = true from rfl, hMaskExp, hPc6]
      obtain ⟨st2, hS1, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        rxExecOp_sound env hEnvE hInv1 hM1 hDec1 hEx1
      let s2 : RxState :=
        { sc with pc := pc0 + 6#32, dt := sc.dt + 2, regs := sc.regs.set .a2 (some expected) }
      have hA0_2 : s2.regs.get .a0 = some curAddr := by
        dsimp only [s2]; rw [rxRegs_get_set_ne _ .a2 .a0 _ (by decide)]; exact hA0C
      have hAdd1 : curAddr + (1 : Int64).toBitVec.setWidth 32 = base + BitVec.ofNat 32 (n - m) := by
        dsimp only [curAddr, idx]; rw [hPos1, BitVec.add_assoc,
          show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have hPc8 : (pc0 + 6#32) + BitVec.ofNat 32 2 = pc0 + 8#32 := by rw [BitVec.add_assoc]; rfl
      have hEx2 : rxExecOp x mmioExp 2 (.ADDI .a0 .a0 (.int64 1)) s2 =
          some
            { s2 with
              pc := pc0 + 8#32
              dt := sc.dt + 3
              regs := s2.regs.set .a0 (some (base + BitVec.ofNat 32 (n - m))) } := by
        unfold rxExecOp rxExecAluI; dsimp only [s2]
        rw [hA0_2, Option.map_some, hAdd1, hPc8]
      obtain ⟨st3, hS2, hInv3, hNs3, hNb3, hIrq3, hM3⟩ :=
        rxExecOp_sound env hEnvE hInv2 hM2 hDec2 hEx2
      let s3 : RxState :=
        { s2 with
          pc := pc0 + 8#32
          dt := sc.dt + 3
          regs := s2.regs.set .a0 (some (base + BitVec.ofNat 32 (n - m))) }
      have hA1_3 : s3.regs.get .a1 = some (BitVec.ofNat 32 (m + 1)) := by
        dsimp only [s3, s2]
        rw [rxRegs_get_set_ne _ .a0 .a1 _ (by decide), rxRegs_get_set_ne _ .a2 .a1 _ (by decide)]
        exact hA1C
      have hSub1 : BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 m :=
        bv32_add_neg1 m
      have hPc10 : (pc0 + 8#32) + BitVec.ofNat 32 2 = pc0 + 10#32 := by rw [BitVec.add_assoc]; rfl
      have hEx3 : rxExecOp x mmioExp 2 (.ADDI .a1 .a1 (.int64 (-1))) s3 =
          some
            { s3 with
              pc := pc0 + 10#32, dt := sc.dt + 4,
              regs := s3.regs.set .a1 (some (BitVec.ofNat 32 m)) } := by
        unfold rxExecOp rxExecAluI; dsimp only [s3]
        rw [hA1_3, Option.map_some, hSub1, hPc10]
      obtain ⟨st4, hS3, hInv4, hNs4, hNb4, hIrq4, hM4⟩ :=
        rxExecOp_sound env hEnvE hInv3 hM3 hDec3 hEx3
      let s4 : RxState :=
        { s3 with
          pc := pc0 + 10#32
          dt := sc.dt + 4
          regs := s3.regs.set .a1 (some (BitVec.ofNat 32 m)) }
      have hA2_4 : s4.regs.get .a2 = some expected := by
        dsimp only [s4, s3, s2]
        rw [rxRegs_get_set_ne _ .a1 .a2 _ (by decide), rxRegs_get_set_ne _ .a0 .a2 _ (by decide),
            rxRegs_get_set_same _ .a2 _ (by decide)]
      have hS2_4 : s4.regs.get .s2 = some expected := by
        dsimp only [s4, s3, s2]
        rw [rxRegs_get_set_ne _ .a1 .s2 _ (by decide), rxRegs_get_set_ne _ .a0 .s2 _ (by decide),
            rxRegs_get_set_ne _ .a2 .s2 _ (by decide)]
        exact hS2C
      have hEx4 : rxExecOp x mmioExp 4 (.BEQ .a2 .s2 (.int64 (-10))) s4 =
          some { s4 with pc := pc0, dt := sc.dt + 5 } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only [s4]
        rw [hA2_4, hS2_4]; simp only [beq_self_eq_true, ↓reduceIte, hBackEq, ite_eq_left hPc0Ev]
      obtain ⟨st5, hS4, hInv5, hNs5, hNb5, hIrq5, hM5⟩ :=
        rxExecOp_sound env hEnvE hInv4 hM4 hDec4 hEx4
      let s5 : RxState := { s4 with pc := pc0, dt := sc.dt + 5 }
      have hA0_5 : s5.regs.get .a0 = some (base + BitVec.ofNat 32 (n - m)) := by
        dsimp only [s5, s4, s3, s2]
        rw [rxRegs_get_set_ne _ .a1 .a0 _ (by decide), rxRegs_get_set_same _ .a0 _ (by decide)]
      have hA1_5 : s5.regs.get .a1 = some (BitVec.ofNat 32 m) :=
        rxRegs_get_set_same _ .a1 _ (by decide)
      have hB5 : Boot0StepsAvoids env avoidP 5 stc st5 :=
        boot0StepsAvoids_trans
          (boot0StepsAvoids_trans
            (boot0StepsAvoids_trans
              (boot0StepsAvoids_trans
                (boot0StepsAvoids_single avoidP hS0 (by
                  unfold pc32; rw [hMC.1, hPcC,
                  pc32_pc64]; exact hAv0))
                (boot0StepsAvoids_single avoidP hS1 (by
                  unfold pc32; rw [hM1.1,
                  pc32_pc64]; exact hAv1)))
              (boot0StepsAvoids_single avoidP hS2 (by
                unfold pc32; rw [hM2.1,
                pc32_pc64]; exact hAv2)))
            (boot0StepsAvoids_single avoidP hS3 (by
              unfold pc32; rw [hM3.1,
              pc32_pc64]; exact hAv3)))
          (boot0StepsAvoids_single avoidP hS4 (by unfold pc32; rw [hM4.1, pc32_pc64]; exact hAv4))
      have hNb05 : Boot0NoBioMmio stc st5 :=
        boot0NoBioMmio_trans_steps
          (.step hS0 (.step hS1 (.step hS2 (.step hS3 (.refl _))))) (.step hS4 (.refl _))
          (boot0NoBioMmio_trans_steps
            (.step hS0 (.step hS1 (.step hS2 (.refl _)))) (.step hS3 (.refl _))
            (boot0NoBioMmio_trans_steps
              (.step hS0 (.step hS1 (.refl _))) (.step hS2 (.refl _))
              (boot0NoBioMmio_trans_steps (.step hS0 (.refl _)) (.step hS1 (.refl _)) hNb1 hNb2)
              hNb3) hNb4) hNb5
      obtain ⟨stEnd, hBR, hInvE, hNsE, hNbE, hIrqE, hME⟩ :=
        ih s5 st5 (by omega) rfl hA0_5 hA1_5 hS2_4 hInv5 hM5
      have hAll := boot0StepsAvoids_cast (by omega : 5 + (5 * m + 1) = 5 * (m + 1) + 1)
        (boot0StepsAvoids_trans hB5 hBR)
      have hME' : RxStateMatches t0
          { sc with
            pc := pc0 + exitOff.toBitVec.setWidth 32
            dt := sc.dt + (5 * (m + 1) + 1)
            regs := ((sc.regs.set .a0 (some (base + BitVec.ofNat 32 n))).set .a1 (some 0#32)).set
              .a2 (some expected) } stEnd := by
        have hDt : s5.dt + (5 * m + 1) = sc.dt + (5 * (m + 1) + 1) := by
          dsimp only [s5, s4, s3, s2]; omega
        refine ⟨hME.1, by rw [hME.2.1, hDt], rxRegsAgrees_congr (fun r' => ?_) hME.2.2.1,
          hME.2.2.2.1, hME.2.2.2.2⟩
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte, s5, s4, s3, s2, Nat.sub_zero]
          by_cases h2 : r' = .a2
          · subst h2; rw [rxRegs_get_set_ne _ .a1 .a2 _ (by decide),
              rxRegs_get_set_ne _ .a0 .a2 _ (by decide),
              rxRegs_get_set_same _ .a2 _ (by decide), rxRegs_get_set_same _ .a2 _ (by decide)]
          · by_cases h1 : r' = .a1
            · subst h1; rw [rxRegs_get_set_same _ .a1 _ (by decide),
                rxRegs_get_set_ne _ .a2 .a1 _ (by decide),
                rxRegs_get_set_same _ .a1 _ (by decide)]
            · by_cases h0 : r' = .a0
              · subst h0; rw [rxRegs_get_set_ne _ .a1 .a0 _ (by decide),
                  rxRegs_get_set_same _ .a0 _ (by decide),
                  rxRegs_get_set_ne _ .a2 .a0 _ (by decide),
                    rxRegs_get_set_ne _ .a1 .a0 _ (by decide),
                  rxRegs_get_set_same _ .a0 _ (by decide)]
              · rw [rxRegs_get_set_ne _ .a1 r' _ (Ne.symm h1),
                  rxRegs_get_set_ne _ .a0 r' _ (Ne.symm h0),
                    rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                      rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                    rxRegs_get_set_ne _ .a1 r' _ (Ne.symm h1),
                      rxRegs_get_set_ne _ .a0 r' _ (Ne.symm h0)]
        · simp only [hm0, ↓reduceIte, s5, s4, s3, s2]
          by_cases h2 : r' = .a2
          · subst h2; rw [rxRegs_get_set_same _ .a2 _ (by decide),
              rxRegs_get_set_same _ .a2 _ (by decide)]
          · by_cases h1 : r' = .a1
            · subst h1; rw [rxRegs_get_set_ne _ .a2 .a1 _ (by decide),
                rxRegs_get_set_same _ .a1 _ (by decide),
                rxRegs_get_set_ne _ .a2 .a1 _ (by decide), rxRegs_get_set_same _ .a1 _ (by decide)]
            · by_cases h0 : r' = .a0
              · subst h0; rw [rxRegs_get_set_ne _ .a2 .a0 _ (by decide),
                  rxRegs_get_set_ne _ .a1 .a0 _ (by decide),
                  rxRegs_get_set_same _ .a0 _ (by decide),
                    rxRegs_get_set_ne _ .a2 .a0 _ (by decide),
                  rxRegs_get_set_ne _ .a1 .a0 _ (by decide),
                    rxRegs_get_set_same _ .a0 _ (by decide)]
              · rw [rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                  rxRegs_get_set_ne _ .a1 r' _ (Ne.symm h1),
                    rxRegs_get_set_ne _ .a0 r' _ (Ne.symm h0),
                      rxRegs_get_set_ne _ .a1 r' _ (Ne.symm h1),
                    rxRegs_get_set_ne _ .a0 r' _ (Ne.symm h0),
                      rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                    rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                      rxRegs_get_set_ne _ .a1 r' _ (Ne.symm h1),
                    rxRegs_get_set_ne _ .a0 r' _ (Ne.symm h0)]
      exact ⟨stEnd, hAll, hInvE,
        nonSramEq_trans (nonSramEq_trans (nonSramEq_trans (nonSramEq_trans
          (nonSramEq_trans hNs1 hNs2) hNs3) hNs4) hNs5) hNsE,
        boot0NoBioMmio_trans_steps hB5.1 hBR.1 hNb05 hNbE,
        ((((hIrq1.trans hIrq2).trans hIrq3).trans hIrq4).trans hIrq5).trans hIrqE,
        by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hME'⟩
  have hZ0 : base + BitVec.ofNat 32 (n - n) = base := by simp
  exact hRun n s st (Nat.le_refl _) hPcS (by rw [hZ0]; exact hA0) hA1 hS2 hInv hM

/-! ## 8. `memcpy` ROM → Unmapped Non-BIO MMIO Word Loop (`0x6001_3eb4`) -/

/-- Collapses `0x6001_3eb4` (`c.lw a5, 0(a2); sw a5, 0(t6); c.addi t6, 4; c.addi a2, 4;
bltu t6, a3, -10`) when copying `n` aligned words from `boot0` ROM to unmapped non-BIO MMIO
(`COMBOHASH` LKEY `0x4002_0400..0x4002_0600`), collapsing `sc1`'s 24,000-iter stream in O(1)! -/
theorem rx_memcpy_rom_to_mmio_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (src dst : BitVec 32) (n : Nat)
    {s : RxState} {st : MmioState 32}
    (hnPos : 0 < n)
    (hSrcAl : src.toNat % 4 = 0)
    (hSrcRom : 0x6000_0000 ≤ src.toNat ∧ src.toNat + 4 * n ≤ 0x6000_0000 + 93296)
    (hDstAl : dst.toNat % 4 = 0)
    (hDstNW : dst.toNat + 4 * n < 2 ^ 32)
    (hDstUnm : ∀ i < n, realUnmappedAddrB (dst + BitVec.ofNat 32 (4 * i)) = true ∧
      isBioM0AddrB (dst + BitVec.ofNat 32 (4 * i)) = false)
    (hAv0 : avoidP 0x6001_3eb4#32) (hAv1 : avoidP 0x6001_3eb6#32)
    (hAv2 : avoidP 0x6001_3eba#32) (hAv3 : avoidP 0x6001_3ebc#32)
    (hAv4 : avoidP 0x6001_3ebe#32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hPcS : s.pc = 0x6001_3eb4#32)
    (hA2 : s.regs.get .a2 = some src)
    (hT6 : s.regs.get .t6 = some dst)
    (hA3 : s.regs.get .a3 = some (dst + BitVec.ofNat 32 (4 * n))) :
    ∃ st', Boot0StepsAvoids env avoidP (5 * n) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { s with
          pc := 0x6001_3ec2#32
          dt := s.dt + 5 * n
          regs := ((s.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * n)))).set
            .t6 (some (dst + BitVec.ofNat 32 (4 * n)))).set .a5 none } st' := by
  have hDec0 : boot0FetchDecode 0x6001_3eb4#32 =
      some (2, ⟨.LW .a5 { base := .a2, offset := .int64 0 }⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec1 : boot0FetchDecode 0x6001_3eb6#32 =
      some (4, ⟨.SW .a5 { base := .t6, offset := .int64 0 }⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6001_3eba#32 =
      some (2, ⟨.ADDI .t6 .t6 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec3 : boot0FetchDecode 0x6001_3ebc#32 =
      some (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec4 : boot0FetchDecode 0x6001_3ebe#32 =
      some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  let mmioNone : Nat → BitVec 32 → Nat → Option (BitVec 32) := fun _ _ _ => none
  have hEnvN : RxEnvAgrees t0 env mmioNone := fun _ _ _ _ h => by cases h
  have hPos4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hRun : ∀ (k : Nat) (sc : RxState) (stc : MmioState 32),
      0 < k → k ≤ n → sc.pc = 0x6001_3eb4#32 →
      sc.regs.get .a2 = some (src + BitVec.ofNat 32 (4 * (n - k))) →
      sc.regs.get .t6 = some (dst + BitVec.ofNat 32 (4 * (n - k))) →
      sc.regs.get .a3 = some (dst + BitVec.ofNat 32 (4 * n)) →
      FiveCoreRealMemInv x stc.mach.data.dmem →
      RxStateMatches t0 sc stc →
      ∃ st', Boot0StepsAvoids env avoidP (5 * k) stc st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq stc.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio stc st' ∧
        IrqCsrsEq stc.mach.data.csrs st'.mach.data.csrs ∧
        RxStateMatches t0
          { sc with
            pc := 0x6001_3ec2#32
            dt := sc.dt + 5 * k
            regs := ((sc.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * n)))).set
              .t6 (some (dst + BitVec.ofNat 32 (4 * n)))).set .a5 none } st' := by
    intro k; induction k with
    | zero => intro _ _ hPos; omega
    | succ m ih =>
      intro sc stc _ hLe hPcC hA2C hT6C hA3C hInvC hMC
      let idx := n - (m + 1)
      let curS := src + BitVec.ofNat 32 (4 * idx)
      let curD := dst + BitVec.ofNat 32 (4 * idx)
      have hCurSN : curS.toNat = src.toNat + 4 * idx := bv32_add_ofNat_toNat_l (by omega)
      have hCurDN : curD.toNat = dst.toNat + 4 * idx := bv32_add_ofNat_toNat_l (by omega)
      have hAlS : isAligned .W32 curS = true := by
        unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, hCurSN]; change (src.toNat + 4 * idx) % 4 = 0; omega
      have hAlD : isAligned .W32 curD = true := by
        unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, hCurDN]; change (dst.toNat + 4 * idx) % 4 = 0; omega
      have hNotUnmS : realUnmappedAddrB curS = false := by
        unfold realUnmappedAddrB; rw [hCurSN]
        have hIn : (0x6000_0000 ≤ src.toNat + 4 * idx &&
            src.toNat + 4 * idx < 0x6000_0000 + 93296) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hIn, Bool.not_true, Bool.false_and]
      have hRoB : ∀ j < 4, rxReadRoByte x (curS + BitVec.ofNat 32 j) =
          some (boot0ByteAt (curS.toNat + j - 0x6000_0000)) := by
        intro j hj; unfold rxReadRoByte rxReadRoByteGen; dsimp only
        have hN : (curS + BitVec.ofNat 32 j).toNat = curS.toNat + j :=
          bv32_add_ofNat_toNat_l (by omega)
        rw [hN]
        have hc : (0x6000_0000 ≤ curS.toNat + j && curS.toNat + j < 0x6000_0000 + 93296) = true :=
          by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hc, ↓reduceIte]
      let b0 := boot0ByteAt (curS.toNat - 0x6000_0000)
      let b1 := boot0ByteAt (curS.toNat + 1 - 0x6000_0000)
      let b2 := boot0ByteAt (curS.toNat + 2 - 0x6000_0000)
      let b3 := boot0ByteAt (curS.toNat + 3 - 0x6000_0000)
      let w0 := rxPackU32 b0 b1 b2 b3
      have hRo32 : rxReadRo x curS .W32 = some w0 := by
        unfold rxReadRo
        have h0 := hRoB 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at h0
        have h1 := hRoB 1 (by decide)
        have h2 := hRoB 2 (by decide)
        have h3 := hRoB 3 (by decide)
        rw [h0, h1, h2, h3]
      have hEx0 : rxExecOp x mmioNone 2 (.LW .a5 { base := .a2, offset := .int64 0 }) sc =
          some
            { sc with
              pc := 0x6001_3eb6#32, dt := sc.dt + 1,
              regs := sc.regs.set .a5 (some w0) } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
        rw [hPcC, hA2C]; simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        dsimp only [curS, idx] at hAlS hNotUnmS hRo32
        simp only [hAlS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotUnmS, hRo32,
          rxSextVal]; rfl
      obtain ⟨st1, hS0, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        rxExecOp_sound env hEnvN hInvC hMC (by rw [hPcC]; exact hDec0) hEx0
      let s1 : RxState :=
        { sc with pc := 0x6001_3eb6#32, dt := sc.dt + 1, regs := sc.regs.set .a5 (some w0) }
      have hT6_1 : s1.regs.get .t6 = some curD := by
        dsimp only [s1]; rw [rxRegs_get_set_ne _ .a5 .t6 _ (by decide)]; exact hT6C
      have hUnmD : realUnmappedAddrB curD = true ∧ isBioM0AddrB curD = false :=
        hDstUnm idx (by omega)
      have hEx1 : rxExecOp x mmioNone 4 (.SW .a5 { base := .t6, offset := .int64 0 }) s1 =
          some { s1 with pc := 0x6001_3eba#32, dt := sc.dt + 2 } := by
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s1]
        rw [hT6_1]; simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        simp only [hAlD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnmD.1, hUnmD.2,
          Bool.not_false]; rfl
      obtain ⟨st2, hS1, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        rxExecOp_sound env hEnvN hInv1 hM1 hDec1 hEx1
      let s2 : RxState := { s1 with pc := 0x6001_3eba#32, dt := sc.dt + 2 }
      have hAddD : curD + (4 : Int64).toBitVec.setWidth 32 = dst + BitVec.ofNat 32 (4 * (n - m)) :=
        by
        dsimp only [curD, idx]; rw [hPos4, BitVec.add_assoc,
          show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have hEx2 : rxExecOp x mmioNone 2 (.ADDI .t6 .t6 (.int64 4)) s2 =
          some
            { s2 with
              pc := 0x6001_3ebc#32
              dt := sc.dt + 3
              regs := s2.regs.set .t6 (some (dst + BitVec.ofNat 32 (4 * (n - m)))) } := by
        unfold rxExecOp rxExecAluI; dsimp only [s2]
        rw [hT6_1, Option.map_some, hAddD]; rfl
      obtain ⟨st3, hS2, hInv3, hNs3, hNb3, hIrq3, hM3⟩ :=
        rxExecOp_sound env hEnvN hInv2 hM2 hDec2 hEx2
      let s3 : RxState :=
        { s2 with
          pc := 0x6001_3ebc#32
          dt := sc.dt + 3
          regs := s2.regs.set .t6 (some (dst + BitVec.ofNat 32 (4 * (n - m)))) }
      have hA2_3 : s3.regs.get .a2 = some curS := by
        dsimp only [s3, s2, s1]
        rw [rxRegs_get_set_ne _ .t6 .a2 _ (by decide), rxRegs_get_set_ne _ .a5 .a2 _ (by decide)]
        exact hA2C
      have hAddS : curS + (4 : Int64).toBitVec.setWidth 32 = src + BitVec.ofNat 32 (4 * (n - m)) :=
        by
        dsimp only [curS, idx]; rw [hPos4, BitVec.add_assoc,
          show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have hEx3 : rxExecOp x mmioNone 2 (.ADDI .a2 .a2 (.int64 4)) s3 =
          some
            { s3 with
              pc := 0x6001_3ebe#32
              dt := sc.dt + 4
              regs := s3.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * (n - m)))) } := by
        unfold rxExecOp rxExecAluI; dsimp only [s3]
        rw [hA2_3, Option.map_some, hAddS]; rfl
      obtain ⟨st4, hS3, hInv4, hNs4, hNb4, hIrq4, hM4⟩ :=
        rxExecOp_sound env hEnvN hInv3 hM3 hDec3 hEx3
      let s4 : RxState :=
        { s3 with
          pc := 0x6001_3ebe#32
          dt := sc.dt + 4
          regs := s3.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * (n - m)))) }
      have hT6_4 : s4.regs.get .t6 = some (dst + BitVec.ofNat 32 (4 * (n - m))) := by
        dsimp only [s4, s3, s2, s1]
        rw [rxRegs_get_set_ne _ .a2 .t6 _ (by decide), rxRegs_get_set_same _ .t6 _ (by decide)]
      have hA3_4 : s4.regs.get .a3 = some (dst + BitVec.ofNat 32 (4 * n)) := by
        dsimp only [s4, s3, s2, s1]
        rw [rxRegs_get_set_ne _ .a2 .a3 _ (by decide), rxRegs_get_set_ne _ .t6 .a3 _ (by decide),
            rxRegs_get_set_ne _ .a5 .a3 _ (by decide)]; exact hA3C
      have hA2_4 : s4.regs.get .a2 = some (src + BitVec.ofNat 32 (4 * (n - m))) :=
        rxRegs_get_set_same _ .a2 _ (by decide)
      cases m with
      | zero =>
        have hUltF : ((dst + BitVec.ofNat 32 (4 * (n - 0))).ult (dst + BitVec.ofNat 32 (4 * n))) =
          false := by
          simp only [Nat.sub_zero]; unfold BitVec.ult; simp
        have hEx4 : rxExecOp x mmioNone 4 (.BLTU .t6 .a3 (.int64 (-10))) s4 =
            some { s4 with pc := 0x6001_3ec2#32, dt := sc.dt + 5 } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
          rw [hT6_4, hA3_4]; dsimp only; rw [hUltF]; dsimp only [s4]; simp only [Bool.false_eq_true,
            ↓reduceIte]; rfl
        obtain ⟨st5, hS4, hInv5, hNs5, hNb5, hIrq5, hM5⟩ :=
          rxExecOp_sound env hEnvN hInv4 hM4 hDec4 hEx4
        have hB5 :=
          boot0StepsAvoids_trans
            (boot0StepsAvoids_trans
              (boot0StepsAvoids_trans
                (boot0StepsAvoids_trans
                  (boot0StepsAvoids_single avoidP hS0 (by
                    unfold pc32; rw [hMC.1, hPcC,
                    pc32_pc64]; exact hAv0))
                  (boot0StepsAvoids_single avoidP hS1 (by
                    unfold pc32; rw [hM1.1,
                    pc32_pc64]; exact hAv1)))
                (boot0StepsAvoids_single avoidP hS2 (by
                  unfold pc32; rw [hM2.1,
                  pc32_pc64]; exact hAv2)))
              (boot0StepsAvoids_single avoidP hS3 (by
                unfold pc32; rw [hM3.1,
                pc32_pc64]; exact hAv3)))
            (boot0StepsAvoids_single avoidP hS4 (by unfold pc32; rw [hM4.1, pc32_pc64]; exact hAv4))
        have hNb05 : Boot0NoBioMmio stc st5 :=
          boot0NoBioMmio_trans_steps
            (.step hS0 (.step hS1 (.step hS2 (.step hS3 (.refl _))))) (.step hS4 (.refl _))
            (boot0NoBioMmio_trans_steps
              (.step hS0 (.step hS1 (.step hS2 (.refl _)))) (.step hS3 (.refl _))
              (boot0NoBioMmio_trans_steps
                (.step hS0 (.step hS1 (.refl _))) (.step hS2 (.refl _))
                (boot0NoBioMmio_trans_steps (.step hS0 (.refl _)) (.step hS1 (.refl _)) hNb1 hNb2)
                hNb3) hNb4) hNb5
        have hRegs5 : RxRegsAgrees
            (((sc.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * n)))).set
              .t6 (some (dst + BitVec.ofNat 32 (4 * n)))).set .a5 none) st5.mach.data.regs := by
          intro r' y hy
          by_cases h5 : r' = .a5
          · subst h5; rw [rxRegs_get_set_same _ .a5 _ (by decide)] at hy; cases hy
          · apply hM5.2.2.1 r' y
            dsimp only [s4, s3, s2, s1]
            rw [Nat.sub_zero]
            by_cases h2 : r' = .a2
            · subst h2; rw [rxRegs_get_set_same _ .a2 _ (by decide)]
              rw [rxRegs_get_set_ne _ .a5 .a2 _ (by decide),
                rxRegs_get_set_ne _ .t6 .a2 _ (by decide),
                  rxRegs_get_set_same _ .a2 _ (by decide)] at hy; exact hy
            · by_cases ht : r' = .t6
              · subst ht; rw [rxRegs_get_set_ne _ .a2 .t6 _ (by decide),
                  rxRegs_get_set_same _ .t6 _ (by decide)]
                rw [rxRegs_get_set_ne _ .a5 .t6 _ (by decide),
                  rxRegs_get_set_same _ .t6 _ (by decide)] at hy; exact hy
              · rw [rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                  rxRegs_get_set_ne _ .t6 r' _ (Ne.symm ht),
                    rxRegs_get_set_ne _ .a5 r' _ (Ne.symm h5)]
                rw [rxRegs_get_set_ne _ .a5 r' _ (Ne.symm h5),
                  rxRegs_get_set_ne _ .t6 r' _ (Ne.symm ht),
                    rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2)] at hy; exact hy
        exact ⟨st5, boot0StepsAvoids_cast (show 1 + 1 + 1 + 1 + 1 = 5 * 1 from rfl) hB5, hInv5,
          nonSramEq_trans
            (nonSramEq_trans (nonSramEq_trans (nonSramEq_trans hNs1 hNs2) hNs3) hNs4) hNs5,
          hNb05, (((hIrq1.trans hIrq2).trans hIrq3).trans hIrq4).trans hIrq5,
          ⟨hM5.1, hM5.2.1, hRegs5, hM5.2.2.2.1, hM5.2.2.2.2⟩⟩
      | succ m' =>
        have hUltT : ((dst + BitVec.ofNat 32 (4 * (n - (m' + 1)))).ult
            (dst + BitVec.ofNat 32 (4 * n))) = true := by
          unfold BitVec.ult
          rw [bv32_add_ofNat_toNat_l (by omega), bv32_add_ofNat_toNat_l (by omega)]
          exact decide_eq_true (by omega)
        have hEx4 : rxExecOp x mmioNone 4 (.BLTU .t6 .a3 (.int64 (-10))) s4 =
            some { s4 with pc := 0x6001_3eb4#32, dt := sc.dt + 5 } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only
          rw [hT6_4, hA3_4]; dsimp only; rw [hUltT]; dsimp only [s4]; simp only [↓reduceIte]; rfl
        obtain ⟨st5, hS4, hInv5, hNs5, hNb5, hIrq5, hM5⟩ :=
          rxExecOp_sound env hEnvN hInv4 hM4 hDec4 hEx4
        let s5 : RxState := { s4 with pc := 0x6001_3eb4#32, dt := sc.dt + 5 }
        have hB5 : Boot0StepsAvoids env avoidP 5 stc st5 :=
          boot0StepsAvoids_trans
            (boot0StepsAvoids_trans
              (boot0StepsAvoids_trans
                (boot0StepsAvoids_trans
                  (boot0StepsAvoids_single avoidP hS0 (by
                    unfold pc32; rw [hMC.1, hPcC,
                    pc32_pc64]; exact hAv0))
                  (boot0StepsAvoids_single avoidP hS1 (by
                    unfold pc32; rw [hM1.1,
                    pc32_pc64]; exact hAv1)))
                (boot0StepsAvoids_single avoidP hS2 (by
                  unfold pc32; rw [hM2.1,
                  pc32_pc64]; exact hAv2)))
              (boot0StepsAvoids_single avoidP hS3 (by
                unfold pc32; rw [hM3.1,
                pc32_pc64]; exact hAv3)))
            (boot0StepsAvoids_single avoidP hS4 (by unfold pc32; rw [hM4.1, pc32_pc64]; exact hAv4))
        have hNb05 : Boot0NoBioMmio stc st5 :=
          boot0NoBioMmio_trans_steps
            (.step hS0 (.step hS1 (.step hS2 (.step hS3 (.refl _))))) (.step hS4 (.refl _))
            (boot0NoBioMmio_trans_steps
              (.step hS0 (.step hS1 (.step hS2 (.refl _)))) (.step hS3 (.refl _))
              (boot0NoBioMmio_trans_steps
                (.step hS0 (.step hS1 (.refl _))) (.step hS2 (.refl _))
                (boot0NoBioMmio_trans_steps (.step hS0 (.refl _)) (.step hS1 (.refl _)) hNb1 hNb2)
                hNb3) hNb4) hNb5
        obtain ⟨stEnd, hBR, hInvE, hNsE, hNbE, hIrqE, hME⟩ :=
          ih s5 st5 (Nat.succ_pos m') (by omega) rfl hA2_4 hT6_4 hA3_4 hInv5 hM5
        have hAll := boot0StepsAvoids_cast (by omega : 5 + 5 * (m' + 1) = 5 * (m' + 1 + 1))
          (boot0StepsAvoids_trans hB5 hBR)
        have hME' : RxStateMatches t0
            { sc with
              pc := 0x6001_3ec2#32
              dt := sc.dt + 5 * (m' + 1 + 1)
              regs := ((sc.regs.set .a2 (some (src + BitVec.ofNat 32 (4 * n)))).set
                .t6 (some (dst + BitVec.ofNat 32 (4 * n)))).set .a5 none } stEnd := by
          have hDt : s5.dt + 5 * (m' + 1) = sc.dt + 5 * (m' + 1 + 1) := by
            dsimp only [s5, s4, s3, s2, s1]; omega
          refine ⟨hME.1, by rw [hME.2.1, hDt], rxRegsAgrees_congr (fun r' => ?_) hME.2.2.1,
            hME.2.2.2.1, hME.2.2.2.2⟩
          dsimp only [s5, s4, s3, s2, s1]
          by_cases h5 : r' = .a5
          · subst h5; rw [rxRegs_get_set_same _ .a5 _ (by decide),
              rxRegs_get_set_same _ .a5 _ (by decide)]
          · by_cases ht : r' = .t6
            · subst ht; rw [rxRegs_get_set_ne _ .a5 .t6 _ (by decide),
                rxRegs_get_set_same _ .t6 _ (by decide),
                rxRegs_get_set_ne _ .a5 .t6 _ (by decide), rxRegs_get_set_same _ .t6 _ (by decide)]
            · by_cases h2 : r' = .a2
              · subst h2; rw [rxRegs_get_set_ne _ .a5 .a2 _ (by decide),
                  rxRegs_get_set_ne _ .t6 .a2 _ (by decide),
                  rxRegs_get_set_same _ .a2 _ (by decide),
                    rxRegs_get_set_ne _ .a5 .a2 _ (by decide),
                  rxRegs_get_set_ne _ .t6 .a2 _ (by decide),
                    rxRegs_get_set_same _ .a2 _ (by decide)]
              · rw [rxRegs_get_set_ne _ .a5 r' _ (Ne.symm h5),
                  rxRegs_get_set_ne _ .t6 r' _ (Ne.symm ht),
                    rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                      rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2),
                    rxRegs_get_set_ne _ .t6 r' _ (Ne.symm ht),
                      rxRegs_get_set_ne _ .a5 r' _ (Ne.symm h5),
                    rxRegs_get_set_ne _ .a5 r' _ (Ne.symm h5),
                      rxRegs_get_set_ne _ .t6 r' _ (Ne.symm ht),
                    rxRegs_get_set_ne _ .a2 r' _ (Ne.symm h2)]
        exact ⟨stEnd, hAll, hInvE,
          nonSramEq_trans (nonSramEq_trans (nonSramEq_trans (nonSramEq_trans
            (nonSramEq_trans hNs1 hNs2) hNs3) hNs4) hNs5) hNsE,
          boot0NoBioMmio_trans_steps hB5.1 hBR.1 hNb05 hNbE,
          ((((hIrq1.trans hIrq2).trans hIrq3).trans hIrq4).trans hIrq5).trans hIrqE, hME'⟩
  have hZ0 : src + BitVec.ofNat 32 (4 * (n - n)) = src := by simp
  have hZ1 : dst + BitVec.ofNat 32 (4 * (n - n)) = dst := by simp
  exact hRun n s st hnPos (Nat.le_refl _) hPcS (by rw [hZ0]; exact hA2)
    (by rw [hZ1]; exact hT6) hA3 hInv hM

/-! ## 9. Exact 1-Step CSR Bridges for the 7 Early-Init CSR Instructions -/

/-- Execute `CSRRW .x0 rs1 0x305` (`mtvec` write at `0x6000_0450` / `0x6000_3684`), preserving
`IrqCsrsEq`, `FiveCoreRealMemInv`, `NonSramEq`, `Boot0NoBioMmio`, and `RxStateMatches`. -/
theorem rx_csrrw_mtvec (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {s : RxState} {st : MmioState 32}
    {rs1 : Reg}
    (hDec : boot0FetchDecode s.pc = some (4, ⟨.CSRRW .x0 rs1 0x305#12⟩))
    (hAv : avoidP s.pc)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 { s with pc := s.pc + 4#32, dt := s.dt + 1 } st' := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
                 csrs := { st.mach.data.csrs with
                   mip := env.extMip st.tick
                   mtvec := st.mach.data.regs.get rs1 } },
               pc64 (s.pc + 4#32)⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  refine ⟨st',
    boot0StepsAvoids_single avoidP (boot0Step_of_eval hM.1 hDec (fun uCause => by
      unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.hasZicsr, Config.rv32imacM,
        Config.priv, Xlen.bits, bao1xCfg, CsrFile.read, CsrFile.write, MachineData.setReg]
      rw [regFile_set_x0, pc64_add_nat]; rfl)) (by unfold pc32; rw [hM.1, pc32_pc64]; exact hAv),
    hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
    rfl, by dsimp only [st']; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩

/-- Execute `CSRRW .x0 rs1 0xbc0` (`mim` write at `0x6001_3dc8`), `CSRRS .x0 rs1 0x300` (`mstatus`),
or `CSRRS .x0 rs1 0x304` (`mie`) in `blk_irq1`/`blk_irq2`. -/
theorem rx_csr_irq_write (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {s : RxState} {st : MmioState 32}
    {op : Operation}
    (hOp : (∃ rs1, op = .CSRRW .x0 rs1 0xbc0#12) ∨
           (∃ rs1, op = .CSRRS .x0 rs1 0x300#12) ∨
           (∃ rs1, op = .CSRRS .x0 rs1 0x304#12))
    (hDec : boot0FetchDecode s.pc = some (4, ⟨op⟩))
    (hAv : avoidP s.pc)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      (∀ rs1, op = .CSRRW .x0 rs1 0xbc0#12 →
        st'.mach.data.csrs.mim = st.mach.data.regs.get rs1) ∧
      (∀ rs1, op = .CSRRS .x0 rs1 0x300#12 → st'.mach.data.csrs.mim = st.mach.data.csrs.mim) ∧
      (∀ rs1, op = .CSRRS .x0 rs1 0x304#12 → st'.mach.data.csrs.mim = st.mach.data.csrs.mim) ∧
      RxStateMatches t0 { s with pc := s.pc + 4#32, dt := s.dt + 1 } st' := by
  rcases hOp with ⟨rs1, rfl⟩ | ⟨rs1, rfl⟩ | ⟨rs1, rfl⟩
  · let st' : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                   csrs := { st.mach.data.csrs with
                     mip := env.extMip st.tick
                     mim := st.mach.data.regs.get rs1 } },
                 pc64 (s.pc + 4#32)⟩
        mmioLog := st.mmioLog
        tick := st.tick + 1 }
    refine ⟨st',
      boot0StepsAvoids_single avoidP (boot0Step_of_eval hM.1 hDec (fun uCause => by
        unfold execDecoded Instr.interp Operation.interp
        dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.hasZicsr, Config.rv32imacM,
          Config.priv, Xlen.bits, bao1xCfg, CsrFile.read, CsrFile.write, MachineData.setReg]
        rw [regFile_set_x0, pc64_add_nat]; rfl)) (by unfold pc32; rw [hM.1, pc32_pc64]; exact hAv),
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _,
      (fun _ h => by injection h with _ hr _; subst hr; rfl),
      (fun _ h => by cases h), (fun _ h => by cases h),
      rfl, by dsimp only [st']; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  · let st' : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                   csrs := { st.mach.data.csrs with
                     mip := env.extMip st.tick
                     mstatus := st.mach.data.csrs.mstatus ||| st.mach.data.regs.get rs1 } },
                 pc64 (s.pc + 4#32)⟩
        mmioLog := st.mmioLog
        tick := st.tick + 1 }
    refine ⟨st',
      boot0StepsAvoids_single avoidP (boot0Step_of_eval hM.1 hDec (fun uCause => by
        unfold execDecoded Instr.interp Operation.interp
        dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.hasZicsr, Config.rv32imacM,
          Config.priv, Xlen.bits, bao1xCfg, CsrFile.read, CsrFile.write, MachineData.setReg]
        rw [regFile_set_x0, pc64_add_nat]
        by_cases h0 : rs1 = .x0
        · subst h0
          have hB : (Reg.x0 == Reg.x0) = true := rfl
          have hNe : (Reg.x0 != Reg.x0) = false := rfl
          simp only [hB, hNe, ↓reduceIte, regFile_get_x0, BitVec.or_zero]; rfl
        · have hB : (rs1 == Reg.x0) = false := by cases rs1 <;> first | exact absurd rfl h0 | rfl
          have hNe : (rs1 != Reg.x0) = true := by cases rs1 <;> first | exact absurd rfl h0 | rfl
          simp only [hB, hNe, Bool.false_eq_true,
            ↓reduceIte]; rfl)) (by unfold pc32; rw [hM.1, pc32_pc64]; exact hAv),
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _,
      (fun _ h => by cases h), (fun _ _ => rfl), (fun _ h => by cases h),
      rfl, by dsimp only [st']; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  · let st' : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
                   csrs := { st.mach.data.csrs with
                     mip := env.extMip st.tick
                     mie := st.mach.data.csrs.mie ||| st.mach.data.regs.get rs1 } },
                 pc64 (s.pc + 4#32)⟩
        mmioLog := st.mmioLog
        tick := st.tick + 1 }
    refine ⟨st',
      boot0StepsAvoids_single avoidP (boot0Step_of_eval hM.1 hDec (fun uCause => by
        unfold execDecoded Instr.interp Operation.interp
        dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.hasZicsr, Config.rv32imacM,
          Config.priv, Xlen.bits, bao1xCfg, CsrFile.read, CsrFile.write, MachineData.setReg]
        rw [regFile_set_x0, pc64_add_nat]
        by_cases h0 : rs1 = .x0
        · subst h0
          have hB : (Reg.x0 == Reg.x0) = true := rfl
          have hNe : (Reg.x0 != Reg.x0) = false := rfl
          simp only [hB, hNe, ↓reduceIte, regFile_get_x0, BitVec.or_zero]; rfl
        · have hB : (rs1 == Reg.x0) = false := by cases rs1 <;> first | exact absurd rfl h0 | rfl
          have hNe : (rs1 != Reg.x0) = true := by cases rs1 <;> first | exact absurd rfl h0 | rfl
          simp only [hB, hNe, Bool.false_eq_true,
            ↓reduceIte]; rfl)) (by unfold pc32; rw [hM.1, pc32_pc64]; exact hAv),
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ => rfl),
      rfl, by dsimp only [st']; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩

/-- Execute `CSRRS .a0 .x0 0xbc0` (read `mim` at `0x6001_3dc2` in `blk_irq2`). -/
theorem rx_csrrs_read_mim (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} {s : RxState} {st : MmioState 32}
    {vMim : BitVec 32}
    (hDec : boot0FetchDecode s.pc = some (4, ⟨.CSRRS .a0 .x0 0xbc0#12⟩))
    (hMim : st.mach.data.csrs.mim = vMim)
    (hAv : avoidP s.pc)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0
        { s with pc := s.pc + 4#32, dt := s.dt + 1, regs := s.regs.set .a0 (some vMim) } st' := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
                 regs := st.mach.data.regs.set .a0 vMim
                 csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
               pc64 (s.pc + 4#32)⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  refine ⟨st',
    boot0StepsAvoids_single avoidP (boot0Step_of_eval hM.1 hDec (fun uCause => by
      unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.hasZicsr, Config.rv32imacM,
        Config.priv, Xlen.bits, bao1xCfg, CsrFile.read, CsrFile.write, MachineData.setReg]
      rw [hMim, pc64_add_nat]; rfl)) (by unfold pc32; rw [hM.1, pc32_pc64]; exact hAv),
    hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
    rfl, by dsimp only [st']; rw [hM.2.1]; omega,
    rxRegs_set_agrees hM.2.2.1 .a0 vMim (some vMim) (fun _ h => (Option.some.inj h).symm),
    hM.2.2.2.1, hM.2.2.2.2⟩

end -- public section

/-! ## 10. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rx_sram_zero_loop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rx_sram_zero_loop_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rx_delay3_jFirst_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rx_delay3_jFirst_loop

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rx_erase_check_loop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rx_erase_check_loop_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rx_memcpy_rom_to_mmio_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rx_memcpy_rom_to_mmio_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
