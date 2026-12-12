/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio v3` Constant-Time Iterative 32-Cycle `RV32M` Multiplier (`MulUnit`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable Quartz `QFns` implementation of a sign-magnitude radix-2 shift-and-add `RV32M`
multiplier (`MUL`, `MULH`, `MULHSU`, `MULHU`):
- **State (`106` FFs, zero padding, zero constant-folded FFs):** `busy` (1), `cnt` (6), `f3` (2),
  `negOut` (1), `aMag` (32), `accHi` (32), `accLo` (32).
- **Exact Fixed 32-Cycle Execution (T6 Constant-Time):** every multiply executes exactly 32
  shift-and-add cycles (`cnt = 32 → 0`) regardless of operand values or signs.
- **Machine-Checked Guarantees (`<= std3`, `#assert_std3`):**
  - `mulUnit_sizes`: `MulIn` (`68b`), `MulState` (`106` FFs), `MulOut` (`34b`), zero padding.
  - `qMulUnit_wf`: PHOAS parametric well-formedness (`QFns.Wf`).
  - `qMulUnit_reset_clears`: `rstN = 0#1` unconditionally clears state and deasserts `busy`/`done`.
  - `qMulUnit_32cyc_exact`: after `start` + 32 cycles with `rstN = 1#1`, `done = 1#1` and `result`
    equals exact `MUL`/`MULH`/`MULHSU`/`MULHU` across all `opA, opB : BitVec 32` (including
    `INT_MIN = 0x80000000` corner cases).
  - `qMulUnit_step_constant_time` & `qMulUnit_constant_time`: `busy`, `done`, and `cnt` depend
    strictly on `(rstN, start, busy, cnt)` and NEVER on `opA`, `opB`, or `f3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Locked Hardware Struct Schemas (`quartz_struct!`) -/

-- Input bundle (`68` bits, zero padding).
-- `f3`: `0=MUL`, `1=MULH`, `2=MULHSU`, `3=MULHU`.
quartz_struct! MulIn where
  rstN  : BitVec 1
  start : BitVec 1
  f3    : BitVec 2
  opA   : BitVec 32
  opB   : BitVec 32

-- Sequential flip-flop state (`106` FFs, zero padding, zero constant-folded FFs).
quartz_struct! MulState where
  busy   : BitVec 1
  cnt    : BitVec 6
  f3     : BitVec 2
  negOut : BitVec 1
  aMag   : BitVec 32
  accHi  : BitVec 32
  accLo  : BitVec 32

-- Output bundle (`34` bits, zero padding).
quartz_struct! MulOut where
  busy   : BitVec 1
  done   : BitVec 1
  result : BitVec 32

end

@[expose] public section

/-! ## 2. Pure RV32M Reference Specification & Reset State -/

/-- Exact RV32M `MUL` (low 32 bits of product). -/
def rvMul32 (a b : BitVec 32) : BitVec 32 := a * b

/-- Exact RV32M `MULH` (high 32 bits of signed × signed 64-bit product). -/
def rvMulh32 (a b : BitVec 32) : BitVec 32 :=
  (BitVec.ofInt 64 (a.toInt * b.toInt)).extractLsb' 32 32

/-- Exact RV32M `MULHSU` (high 32 bits of signed × unsigned 64-bit product). -/
def rvMulhsu32 (a b : BitVec 32) : BitVec 32 :=
  (BitVec.ofInt 64 (a.toInt * (b.toNat : Int))).extractLsb' 32 32

/-- Exact RV32M `MULHU` (high 32 bits of unsigned × unsigned 64-bit product). -/
def rvMulhu32 (a b : BitVec 32) : BitVec 32 :=
  (BitVec.ofNat 64 (a.toNat * b.toNat)).extractLsb' 32 32

/-- Unified RV32M multiplier spec selected by 2-bit `f3` (`0..3`). -/
def rvMulEval (f3 : BitVec 2) (a b : BitVec 32) : BitVec 32 :=
  if f3 == 0#2 then rvMul32 a b
  else if f3 == 1#2 then rvMulh32 a b
  else if f3 == 2#2 then rvMulhsu32 a b
  else rvMulhu32 a b

/-- Clean all-zero synchronous reset state for `MulState`. -/
def mulStateReset : MulState where
  busy   := 0#1
  cnt    := 0#6
  f3     := 0#2
  negOut := 0#1
  aMag   := 0#32
  accHi  := 0#32
  accLo  := 0#32

theorem mulUnit_sizes :
    MulIn.qtype.size = 68 ∧ MulIn.qtype.hasNoPadding = true ∧
    MulState.qtype.size = 106 ∧ MulState.qtype.hasNoPadding = true ∧
    MulOut.qtype.size = 34 ∧ MulOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Synthesizable 32-Cycle Constant-Time Quartz `qMulUnit` -/

/-- Synthesizable constant-time 32-cycle sign-magnitude radix-2 `RV32M` multiplier (`QFns`). -/
def qMulUnit {var fn} :
    QFns var fn (.pair MulState.qtype MulIn.qtype)
      (.pair MulState.qtype MulOut.qtype) :=
  (quartz|
    fn mul_unit_step (arg) :=
      let (st, inp) := arg
      -- Start sign-magnitude conversion (unsigned magnitude handles INT_MIN = 2^31 exactly)
      let aNeg := ((inp.f3 == 1#2) || (inp.f3 == 2#2)) && inp.opA[31]
      let bNeg := (inp.f3 == 1#2) && inp.opB[31]
      let aAbs := if aNeg then (0#32 - inp.opA) else inp.opA
      let bAbs := if bNeg then (0#32 - inp.opB) else inp.opB
      let negStart := aNeg ^^^ bNeg
      -- One radix-2 shift-and-add iteration (33-bit carry-free sum)
      let addTerm := if st.accLo[0] then (0#1 ++ st.aMag) else 0#33
      let sum33 := (0#1 ++ st.accHi) + addTerm
      let accHiStep := sum33[32:1]
      let accLoStep := sum33[0] ++ st.accLo[31:1]
      let cntStep := st.cnt - 1#6
      let cntZero := st.cnt == 0#6
      -- Next-state transition (fixed 32 iterations: cnt = 32 -> 0)
      let stNext : MulState.qtype :=
        if !inp.rstN then const(mulStateReset.toQ)
        else if st.busy then
          if cntZero then
            { st with busy := 0#1 }
          else
            { st with cnt := cntStep, accHi := accHiStep, accLo := accLoStep }
        else if inp.start then
          { busy := 1#1, cnt := 32#6, f3 := inp.f3, negOut := negStart
          , aMag := aAbs, accHi := 0#32, accLo := bAbs : MulState.qtype }
        else
          st
      -- Output sign restoration & word selection
      let prod64 := st.accHi ++ st.accLo
      let signedProd64 := if st.negOut then (0#64 - prod64) else prod64
      let resWord :=
        if st.f3 == 0#2 then signedProd64[31:0] else signedProd64[63:32]
      let outDone := inp.rstN && st.busy && cntZero
      let outBusy := inp.rstN && st.busy
      let out : MulOut.qtype :=
        { busy := outBusy, done := outDone, result := resWord }
      (stNext, out))

/-- Denotational single-cycle step wrapper for `qMulUnit`. -/
def mulStep (st : MulState) (inp : MulIn) : MulState × MulOut :=
  let res := (qMulUnit (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (MulState.ofQ res.1, MulOut.ofQ res.2)

/-- Multi-step execution of `qMulUnit` driven by an input stream `inps : Nat → MulIn`. -/
def mulRun (inps : Nat → MulIn) : Nat → MulState → MulState
  | 0, st => st
  | n + 1, st => mulRun (fun k => inps (k + 1)) n (mulStep st (inps 0)).1

/-! ## 4. PHOAS Well-Formedness & Reset Proofs (`<= std3`) -/

theorem qMulUnit_wf : QFns.Wf (fun var fn => qMulUnit (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip (fun var fn => qMulUnit (var := var) (fn := fn)) (fun _ _ => rfl)

/-- Active-low reset clears `MulState` to `mulStateReset` and deasserts `busy`/`done`. -/
theorem qMulUnit_reset_clears (st : MulState) (inp : MulIn) (hRst : inp.rstN = 0#1) :
    let (st', out) := mulStep st inp
    st' = mulStateReset ∧ out.busy = 0#1 ∧ out.done = 0#1 := by
  rcases st with ⟨busy, cnt, f3, negOut, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, if3, opA, opB⟩
  dsimp only at hRst ⊢
  subst hRst
  have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  dsimp only [mulStep, qMulUnit, QFns.interp, MulState.toQ, MulState.ofQ, MulIn.toQ,
    MulOut.ofQ, MulState.qtype, MulOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [h0a]
  exact ⟨rfl, trivial, trivial⟩

/-! ## 5. Exact 32-Cycle Arithmetic Proof (`qMulUnit_32cyc_exact`, `<= std3`) -/

private theorem bv32_bit0_bne0 (x : BitVec 32) :
    (x.extractLsb' 0 1 != 0#1) = decide (x.toNat % 2 = 1) := by
  have h1 : (x.extractLsb' 0 1).toNat = x.toNat % 2 := by
    simp [BitVec.extractLsb']
  have hlt : x.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hm : x.toNat % 2 with
  | zero =>
    have he : x.extractLsb' 0 1 = 0#1 := BitVec.eq_of_toNat_eq (by rw [h1, hm]; rfl)
    rw [he]; rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    have he : x.extractLsb' 0 1 = 1#1 := BitVec.eq_of_toNat_eq (by rw [h1, hm]; rfl)
    rw [he]; rfl

private theorem bv32_bit31_eq_msb (x : BitVec 32) :
    x.extractLsb' 31 1 = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [BitVec.msb_eq_getLsbD_last]

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv64_append_toNat (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hlt : lo.toNat < 2 ^ 32 := lo.isLt
  have hbit : ∀ j, (hi.toNat * 2 ^ 32 + lo.toNat).testBit j =
      ((hi.toNat * 2 ^ 32) ||| lo.toNat).testBit j := by
    intro j
    have h1 : (hi.toNat * 2 ^ 32 + lo.toNat) / 2 ^ j =
        if j < 32 then hi.toNat * 2 ^ (32 - j) + lo.toNat / 2 ^ j
        else hi.toNat / 2 ^ (j - 32) := by
      by_cases hj : j < 32
      · simp only [hj, ↓reduceIte]
        have hp : 2 ^ 32 = 2 ^ (32 - j) * 2 ^ j := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j)]
      · simp only [hj, ↓reduceIte]
        have hp : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat (2 ^ 32),
            Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [Nat.testBit, Nat.testBit_or, Nat.shiftRight_eq_div_pow, h1]
    by_cases hj : j < 32
    · simp only [hj, ↓reduceIte]
      have heven : 2 ∣ 2 ^ (32 - j) := by
        obtain ⟨m, hm⟩ : ∃ m, 32 - j = m + 1 := ⟨32 - j - 1, by omega⟩
        rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hmod : (hi.toNat * 2 ^ (32 - j) + lo.toNat / 2 ^ j) % 2 =
          (lo.toNat / 2 ^ j) % 2 := by
        obtain ⟨q, hq⟩ := heven
        rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add_mod]
      have hsh : (hi.toNat * 2 ^ 32).testBit j = false := by
        rw [← Nat.shiftLeft_eq]; simp [Nat.testBit_shiftLeft, show ¬(32 ≤ j) by omega]
      rw [hsh, Bool.false_or, Nat.testBit]
      simp [Nat.shiftRight_eq_div_pow, hmod]
    · simp only [hj, ↓reduceIte]
      have hlo0 : lo.toNat.testBit j = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hlo0, Bool.or_false, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show 32 ≤ j by omega, Nat.testBit, Nat.shiftRight_eq_div_pow]
  exact (Nat.eq_of_testBit_eq hbit).symm

private theorem bv33_zext_toNat (x : BitVec 32) :
    (0#1 ++ x : BitVec 33).toNat = x.toNat := by
  simp [BitVec.toNat_append]

private theorem bv32_step_toNat (hi lo aMag : BitVec 32) :
    let addTerm : BitVec 33 := if lo.extractLsb' 0 1 != 0#1 then (0#1 ++ aMag) else 0#33
    let sum33 : BitVec 33 := (0#1 ++ hi) + addTerm
    let hi' : BitVec 32 := sum33.extractLsb' 1 32
    let lo' : BitVec 32 := (sum33.extractLsb' 0 1) ++ (lo.extractLsb' 1 31)
    hi'.toNat * 2 ^ 32 + lo'.toNat =
      (hi.toNat * 2 ^ 32 + lo.toNat + (lo.toNat % 2) * aMag.toNat * 2 ^ 32) / 2 := by
  dsimp only
  have hsumLt : hi.toNat + (lo.toNat % 2) * aMag.toNat < 2 ^ 33 := by
    have hhi := hi.isLt; have ha := aMag.isLt; have hm := Nat.mod_lt lo.toNat (by decide : 0 < 2)
    have hle : (lo.toNat % 2) * aMag.toNat ≤ aMag.toNat := by
      rcases Nat.mod_two_eq_zero_or_one lo.toNat with h | h <;> simp [h]
    omega
  have hsum : ((0#1 ++ hi : BitVec 33) +
      (if (lo.extractLsb' 0 1 != 0#1) = true then 0#1 ++ aMag else 0#33)).toNat =
      hi.toNat + (lo.toNat % 2) * aMag.toNat := by
    rw [bv32_bit0_bne0]
    rcases Nat.mod_two_eq_zero_or_one lo.toNat with hm | hm
    · simp only [hm, show (0 = 1) = false from by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte, BitVec.toNat_add, bv33_zext_toNat, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.add_zero, Nat.zero_mul]
      exact Nat.mod_eq_of_lt (by have := hi.isLt; omega)
    · simp only [hm, decide_true, ↓reduceIte, BitVec.toNat_add, bv33_zext_toNat, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by simpa [hm] using hsumLt)
  generalize hsumDef :
    ((0#1 ++ hi : BitVec 33) +
      (if (lo.extractLsb' 0 1 != 0#1) = true then 0#1 ++ aMag else 0#33)) = sum33 at hsum ⊢
  have hhi' : (sum33.extractLsb' 1 32).toNat = sum33.toNat / 2 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have := sum33.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hlo0 : (sum33.extractLsb' 0 1).toNat = sum33.toNat % 2 := by
    simp [BitVec.extractLsb']
  have hlo1 : (lo.extractLsb' 1 31).toNat = lo.toNat / 2 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have := lo.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hlo' : ((sum33.extractLsb' 0 1) ++ (lo.extractLsb' 1 31) : BitVec 32).toNat =
      (sum33.toNat % 2) * 2 ^ 31 + lo.toNat / 2 := by
    rw [BitVec.toNat_append, hlo0, hlo1, Nat.shiftLeft_eq]
    have hlt : lo.toNat / 2 < 2 ^ 31 := by have := lo.isLt; omega
    rcases Nat.mod_two_eq_zero_or_one sum33.toNat with hs | hs
    · simp [hs]
    · rw [hs, Nat.one_mul]
      have hbit : ∀ j, (2 ^ 31 + lo.toNat / 2).testBit j =
          (2 ^ 31 ||| lo.toNat / 2).testBit j := by
        intro j
        by_cases hj : j < 31
        · have h231 : (2 ^ 31 : Nat).testBit j = false := by
            have : (2 ^ 31 : Nat) = 1 <<< 31 := by decide
            rw [this, Nat.testBit_shiftLeft]; simp [show ¬(31 ≤ j) by omega]
          rw [Nat.testBit_or, h231, Bool.false_or]
          have hp : 2 ^ 31 = 2 ^ (31 - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
          have hev : 2 ∣ 2 ^ (31 - j) := by
            obtain ⟨m, hm⟩ : ∃ m, 31 - j = m + 1 := ⟨31 - j - 1, by omega⟩
            rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
          obtain ⟨q, hq⟩ := hev
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          rw [hp, Nat.mul_comm (2 ^ (31 - j)) (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j),
              hq]
          simp
        · have hloZ : (lo.toNat / 2).testBit j = false :=
            Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [Nat.testBit_or, hloZ, Bool.or_false]
          have hp : 2 ^ j = 2 ^ 31 * 2 ^ (j - 31) := by rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have h1 : (2 ^ 31 + lo.toNat / 2) / 2 ^ 31 = 1 := by omega
          have h2 : 2 ^ 31 / 2 ^ 31 = 1 := by decide
          rw [h1, h2]
      exact (Nat.eq_of_testBit_eq hbit).symm
  rw [hhi', hlo', hsum]
  have hdiv : (hi.toNat * 2 ^ 32 + lo.toNat + (lo.toNat % 2) * aMag.toNat * 2 ^ 32) =
      (hi.toNat + (lo.toNat % 2) * aMag.toNat) * 2 ^ 32 + lo.toNat := by
    rw [Nat.add_right_comm, ← Nat.add_mul]
  rw [hdiv]
  have hstep : ∀ s loN : Nat,
      (s / 2) * 2 ^ 32 + (s % 2) * 2 ^ 31 + loN / 2 = (s * 2 ^ 32 + loN) / 2 := by
    intro s loN
    have h232 : (2 ^ 32 : Nat) = 2 * 2 ^ 31 := by decide
    have hlhs : (s / 2) * 2 ^ 32 + (s % 2) * 2 ^ 31 = s * 2 ^ 31 := by
      have hdm := Nat.div_add_mod s 2
      rw [h232, ← Nat.mul_assoc, Nat.mul_comm (s / 2) 2, ← Nat.add_mul, hdm]
    have hrhs : (s * 2 ^ 32 + loN) / 2 = s * 2 ^ 31 + loN / 2 := by
      rw [h232, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc,
          Nat.mul_add_div (by decide : 0 < 2)]
    rw [hlhs, hrhs]
  rw [← Nat.add_assoc]
  exact hstep (hi.toNat + (lo.toNat % 2) * aMag.toNat) lo.toNat

/-- Single shift-and-add busy cycle preserves all control fields, decrements `cnt`, and advances
the 64-bit product invariant from step `k` to `k + 1`. -/
private theorem mulStep_busy_advance (st : MulState) (inp : MulIn)
    (hRst : inp.rstN = 1#1) (hBusy : st.busy = 1#1)
    (k : Nat) (hk : k < 32) (hCnt : st.cnt = BitVec.ofNat 6 (32 - k))
    (B : BitVec 32)
    (hInv : st.accHi.toNat * 2 ^ 32 + st.accLo.toNat =
            st.aMag.toNat * (B.toNat % 2 ^ k) * 2 ^ (32 - k) + B.toNat / 2 ^ k) :
    let (st', out) := mulStep st inp
    st'.busy = 1#1 ∧
    st'.cnt = BitVec.ofNat 6 (32 - (k + 1)) ∧
    st'.f3 = st.f3 ∧ st'.negOut = st.negOut ∧ st'.aMag = st.aMag ∧
    out.busy = 1#1 ∧ out.done = 0#1 ∧
    st'.accHi.toNat * 2 ^ 32 + st'.accLo.toNat =
      st.aMag.toNat * (B.toNat % 2 ^ (k + 1)) * 2 ^ (32 - (k + 1)) + B.toNat / 2 ^ (k + 1) := by
  rcases st with ⟨busy, cnt, f3, negOut, aMag, accHi, accLo⟩
  rcases inp with ⟨rstN, start, if3, opA, opB⟩
  dsimp only at hRst hBusy hCnt hInv ⊢
  subst hRst; subst hBusy; subst hCnt
  have hne0 : (BitVec.ofNat 6 (32 - k) == 0#6) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have hnat := congrArg BitVec.toNat (beq_iff_eq.mp heq)
    simp only [BitVec.toNat_ofNat] at hnat
    omega
  have hsub : BitVec.ofNat 6 (32 - k) - 1#6 = BitVec.ofNat 6 (32 - (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  dsimp only [mulStep, qMulUnit, QFns.interp, MulState.toQ, MulState.ofQ, MulIn.toQ,
    MulOut.ofQ, MulState.qtype, MulOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [hne0, hsub, bv_cast_eq, show (1#1 == 0#1) = false from rfl,
    show (1#1 != 0#1) = true from rfl, show (BitVec.ofBool false != 0#1) = false from rfl,
    show (1#1 &&& 1#1) = 1#1 from rfl, show (1#1 &&& BitVec.ofBool false) = 0#1 from rfl,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, ?_⟩
  refine Eq.trans (bv32_step_toNat accHi accLo aMag) ?_
  rw [hInv]
  have hpow32k : 2 ^ (32 - k) = 2 * 2 ^ (31 - k) := by
    have : 32 - k = (31 - k) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow32 : (2 ^ 32 : Nat) = 2 * (2 ^ k * 2 ^ (31 - k)) := by
    rw [← Nat.pow_add, show k + (31 - k) = 31 by omega]
  have hloMod : accLo.toNat % 2 = (B.toNat / 2 ^ k) % 2 := by
    have hVmod : (accHi.toNat * 2 ^ 32 + accLo.toNat) % 2 = accLo.toNat % 2 := by
      have : (2 ^ 32 : Nat) = 2 * 2 ^ 31 := by decide
      rw [this, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add_mod]
    rw [← hVmod, hInv, hpow32k, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add_mod]
  rw [hloMod]
  have hmodSucc : B.toNat % 2 ^ (k + 1) = B.toNat % 2 ^ k + (B.toNat / 2 ^ k % 2) * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ k)]
  have hdivSucc : B.toNat / 2 ^ (k + 1) = (B.toNat / 2 ^ k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have h32k1 : 32 - (k + 1) = 31 - k := by omega
  rw [h32k1, hmodSucc, hdivSucc]
  let r := aMag.toNat * (B.toNat % 2 ^ k)
  let d := B.toNat / 2 ^ k
  have hcomb :
      r * 2 ^ (32 - k) + d + (d % 2) * aMag.toNat * 2 ^ 32 =
      2 * (aMag.toNat * (B.toNat % 2 ^ k + (d % 2) * 2 ^ k) * 2 ^ (31 - k)) + d := by
    rw [hpow32k, hpow32, Nat.mul_add, Nat.add_mul]
    have h1 : r * (2 * 2 ^ (31 - k)) = 2 * (r * 2 ^ (31 - k)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
    have h2 : (d % 2) * aMag.toNat * (2 * (2 ^ k * 2 ^ (31 - k))) =
        2 * (aMag.toNat * ((d % 2) * 2 ^ k) * 2 ^ (31 - k)) := by
      have hcomm1 : (d % 2) * aMag.toNat = aMag.toNat * (d % 2) := Nat.mul_comm _ _
      rw [hcomm1]
      have hpull : ∀ x y z : Nat, x * (2 * (y * z)) = 2 * (x * y * z) := by
        intro x y z
        rw [← Nat.mul_assoc, Nat.mul_comm x 2, Nat.mul_assoc, Nat.mul_assoc]
      rw [hpull, Nat.mul_assoc aMag.toNat (d % 2) (2 ^ k)]
    rw [h1, h2]
    dsimp only [r, d]
    omega
  rw [hcomb, Nat.mul_add_div (by decide : 0 < 2)]

/-- Inductive `m`-cycle execution from step `k` (`k + m ≤ 32`). -/
private theorem mulRun_busy_ind (m : Nat) :
    ∀ (k : Nat), k + m ≤ 32 → ∀ (st : MulState) (inps : Nat → MulIn) (B : BitVec 32),
      (∀ i, i < m → (inps i).rstN = 1#1) →
      st.busy = 1#1 →
      st.cnt = BitVec.ofNat 6 (32 - k) →
      st.accHi.toNat * 2 ^ 32 + st.accLo.toNat =
        st.aMag.toNat * (B.toNat % 2 ^ k) * 2 ^ (32 - k) + B.toNat / 2 ^ k →
      let st' := mulRun inps m st
      st'.busy = 1#1 ∧
      st'.cnt = BitVec.ofNat 6 (32 - (k + m)) ∧
      st'.f3 = st.f3 ∧ st'.negOut = st.negOut ∧ st'.aMag = st.aMag ∧
      st'.accHi.toNat * 2 ^ 32 + st'.accLo.toNat =
        st.aMag.toNat * (B.toNat % 2 ^ (k + m)) * 2 ^ (32 - (k + m)) + B.toNat / 2 ^ (k + m) := by
  induction m with
  | zero =>
    intro k _ st inps B _ hBusy hCnt hInv
    dsimp only [mulRun]
    exact ⟨hBusy, hCnt, rfl, rfl, rfl, hInv⟩
  | succ m ih =>
    intro k hkm st inps B hRst hBusy hCnt hInv
    have hStep := mulStep_busy_advance st (inps 0) (hRst 0 (Nat.zero_lt_succ m))
      hBusy k (by omega) hCnt B hInv
    dsimp only [mulRun] at hStep ⊢
    have hNext := ih (k + 1) (by omega) (mulStep st (inps 0)).1 (fun i => inps (i + 1)) B
      (fun i hi => hRst (i + 1) (by omega))
      hStep.1 hStep.2.1 (by rw [hStep.2.2.2.2.1]; exact hStep.2.2.2.2.2.2.2)
    have hEq : k + 1 + m = k + (m + 1) := by omega
    rw [hEq, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1] at hNext
    exact hNext

private theorem bv32_abs_toInt (x : BitVec 32) :
    let neg := x.msb
    let mag : BitVec 32 := if neg then 0#32 - x else x
    x.toInt = if neg then -(mag.toNat : Int) else (mag.toNat : Int) := by
  dsimp only
  cases hm : x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : 2 * x.toNat < 2 ^ 32 := by
      have hms := BitVec.msb_eq_decide (x := x)
      rw [hm] at hms
      have hge : ¬(2 ^ 31 ≤ x.toNat) := by
        intro h
        have : decide (2 ^ 31 ≤ x.toNat) = true := decide_eq_true h
        rw [this] at hms; cases hms
      omega
    simp [hlt]
  · simp only [↓reduceIte]
    have hge : 2 ^ 31 ≤ x.toNat := by
      have hms := BitVec.msb_eq_decide (x := x)
      rw [hm] at hms
      exact of_decide_eq_true hms.symm
    have hlt := x.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    have hnot : ¬(2 * x.toNat < 2 ^ 32) := by omega
    simp only [hnot, ↓reduceIte]
    have hsubNat : (0#32 - x).toNat = 2 ^ 32 - x.toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    rw [hsubNat]
    omega

private theorem bv64_sign_restore (aMag bMag : BitVec 32) (neg : Bool)
    (prod64 : BitVec 64) (hProd : prod64.toNat = aMag.toNat * bMag.toNat) :
    (if neg then (0#64 - prod64) else prod64) =
      BitVec.ofInt 64 (if neg then -((aMag.toNat * bMag.toNat : Nat) : Int)
                       else ((aMag.toNat * bMag.toNat : Nat) : Int)) := by
  have hlt : aMag.toNat * bMag.toNat < 2 ^ 64 := by
    have ha := aMag.isLt; have hb := bMag.isLt
    calc aMag.toNat * bMag.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 64 := by decide
  have hpEq : prod64 = BitVec.ofNat 64 (aMag.toNat * bMag.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [hProd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, hpEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hlt]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    exact (Int.toNat_natCast _).symm
  · simp only [↓reduceIte, hpEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt,
      Nat.add_zero, BitVec.toNat_ofInt]
    by_cases hz : aMag.toNat * bMag.toNat = 0
    · simp [hz]
    · have hpos : 0 < aMag.toNat * bMag.toNat := Nat.pos_of_ne_zero hz
      have hmod : (-((aMag.toNat * bMag.toNat : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat =
          2 ^ 64 - aMag.toNat * bMag.toNat := by omega
      have hsub : (2 ^ 64 - aMag.toNat * bMag.toNat) % 2 ^ 64 =
          2 ^ 64 - aMag.toNat * bMag.toNat := by omega
      rw [hsub, hmod]

private theorem signed_prod_eq_of_sign_mag (x y : BitVec 32) :
    let aNeg := x.msb
    let bNeg := y.msb
    let aMag : BitVec 32 := if aNeg then 0#32 - x else x
    let bMag : BitVec 32 := if bNeg then 0#32 - y else y
    x.toInt * y.toInt =
      if (aNeg ^^ bNeg) then -((aMag.toNat * bMag.toNat : Nat) : Int)
      else ((aMag.toNat * bMag.toNat : Nat) : Int) := by
  have hx := bv32_abs_toInt x
  have hy := bv32_abs_toInt y
  dsimp only at hx hy ⊢
  rw [hx, hy]
  cases x.msb <;> cases y.msb <;> simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem signed_unsigned_prod_eq_of_sign_mag (x y : BitVec 32) :
    let aNeg := x.msb
    let aMag : BitVec 32 := if aNeg then 0#32 - x else x
    x.toInt * (y.toNat : Int) =
      if aNeg then -((aMag.toNat * y.toNat : Nat) : Int)
      else ((aMag.toNat * y.toNat : Nat) : Int) := by
  have hx := bv32_abs_toInt x
  dsimp only at hx ⊢
  rw [hx]
  cases x.msb <;> simp [Int.neg_mul]

private theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_xor (a b : Bool) :
    (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_bne0 (a : Bool) :
    (BitVec.ofBool a != 0#1) = a := by
  cases a <;> rfl

private theorem bv64_extract_lo32_mul (a b : BitVec 32) (p : BitVec 64)
    (hp : p.toNat = a.toNat * b.toNat) :
    p.extractLsb' 0 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', hp, BitVec.toNat_mul]

private theorem bv64_extract_hi32_ofNat (n : Nat) (p : BitVec 64)
    (hn : n < 2 ^ 64) (hp : p.toNat = n) :
    p.extractLsb' 32 32 = (BitVec.ofNat 64 n).extractLsb' 32 32 := by
  have heq : p = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  rw [heq]

/-- **Master Multiplier Theorem (`qMulUnit_32cyc_exact`, `<= std3`):**
Starting from ANY idle state (`st₀.busy = 0#1`), issuing `start = 1#1` with `(f3, opA, opB)`
and stepping 32 cycles with `rstN = 1#1` reaches a done state where:
1. `out.done = 1#1` and `out.busy = 1#1`,
2. `out.result = rvMulEval f3 opA opB` (EXACT `MUL`/`MULH`/`MULHSU`/`MULHU` for ALL `opA, opB`),
3. the next state clears `busy = 0#1` (ready for the next multiply). -/
theorem qMulUnit_32cyc_exact (st₀ : MulState) (f3 : BitVec 2) (opA opB : BitVec 32)
    (inps : Nat → MulIn) (inpDone : MulIn)
    (hIdle : st₀.busy = 0#1)
    (hRstRun : ∀ i, i < 32 → (inps i).rstN = 1#1)
    (hRstDone : inpDone.rstN = 1#1) :
    let inpStart : MulIn :=
      { rstN := 1#1, start := 1#1, f3 := f3, opA := opA, opB := opB }
    let st1 := (mulStep st₀ inpStart).1
    let st33 := mulRun inps 32 st1
    let (st34, outDone) := mulStep st33 inpDone
    outDone.busy = 1#1 ∧
    outDone.done = 1#1 ∧
    outDone.result = rvMulEval f3 opA opB ∧
    st34.busy = 0#1 := by
  rcases st₀ with ⟨busy₀, cnt₀, f3₀, neg₀, aMag₀, accHi₀, accLo₀⟩
  rcases inpDone with ⟨rstD, startD, f3D, opAD, opBD⟩
  dsimp only at hIdle hRstDone ⊢
  subst hIdle; subst hRstDone
  let aNeg : Bool := ((f3 == 1#2) || (f3 == 2#2)) && opA.msb
  let bNeg : Bool := (f3 == 1#2) && opB.msb
  let aAbs : BitVec 32 := if aNeg then 0#32 - opA else opA
  let bAbs : BitVec 32 := if bNeg then 0#32 - opB else opB
  have hStart :
      (mulStep ⟨0#1, cnt₀, f3₀, neg₀, aMag₀, accHi₀, accLo₀⟩
        ⟨1#1, 1#1, f3, opA, opB⟩).1 =
      ⟨1#1, 32#6, f3, BitVec.ofBool (aNeg ^^ bNeg), aAbs, 0#32, bAbs⟩ := by
    dsimp only [mulStep, qMulUnit, QFns.interp, MulState.toQ, MulState.ofQ, MulIn.toQ,
      MulState.qtype, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv32_bit31_eq_msb, bv1_ofBool_or, bv1_ofBool_and, bv1_ofBool_xor,
      bv1_ofBool_bne0, show (1#1 == 0#1) = false from rfl,
      show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hStart]
  have hInv0 : (0#32 : BitVec 32).toNat * 2 ^ 32 + bAbs.toNat =
      aAbs.toNat * (bAbs.toNat % 2 ^ 0) * 2 ^ (32 - 0) + bAbs.toNat / 2 ^ 0 := by
    simp [Nat.mod_one]
  have h32 := mulRun_busy_ind 32 0 (by decide)
    ⟨1#1, 32#6, f3, BitVec.ofBool (aNeg ^^ bNeg), aAbs, 0#32, bAbs⟩ inps bAbs
    hRstRun rfl rfl hInv0
  generalize hSt33 :
    mulRun inps 32 ⟨1#1, 32#6, f3, BitVec.ofBool (aNeg ^^ bNeg), aAbs, 0#32, bAbs⟩ = st33 at h32 ⊢
  rcases st33 with ⟨b33, c33, f33, n33, a33, hi33, lo33⟩
  dsimp only at h32 ⊢
  obtain ⟨hb33, hc33, hf33, hn33, ha33, hProd33⟩ := h32
  subst hb33; subst hc33; subst hf33; subst hn33; subst ha33
  have hProdNat : (hi33 ++ lo33 : BitVec 64).toNat = aAbs.toNat * bAbs.toNat := by
    rw [bv64_append_toNat, hProd33]
    have hlt := bAbs.isLt
    simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  dsimp only [mulStep, qMulUnit, QFns.interp, MulState.toQ, MulState.ofQ, MulIn.toQ,
    MulOut.ofQ, MulState.qtype, MulOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    show (0#6 == 0#6) = true from rfl, show (1#1 &&& 1#1) = 1#1 from rfl,
    bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, rfl, ?_, trivial⟩
  rw [bv64_sign_restore aAbs bAbs (aNeg ^^ bNeg) (hi33 ++ lo33) hProdNat]
  have hf3Cases := (show ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 by decide) f33
  rcases hf3Cases with rfl | rfl | rfl | rfl
  · -- f3 = 0#2: MUL
    dsimp only [rvMulEval, rvMul32, aAbs, bAbs, aNeg, bNeg]
    simp only [show (0#2 == 0#2) = true from rfl, show (0#2 == 1#2) = false from rfl,
      show (0#2 == 2#2) = false from rfl, Bool.or_self, Bool.false_and, Bool.xor_self,
      Bool.false_eq_true, ↓reduceIte]
    have hlt : opA.toNat * opB.toNat < 2 ^ 64 := by
      have hA := opA.isLt; have hB := opB.isLt
      calc opA.toNat * opB.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hA hB
        _ = 2 ^ 64 := by decide
    apply bv64_extract_lo32_mul opA opB
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  · -- f3 = 1#2: MULH
    dsimp only [rvMulEval, rvMulh32, aAbs, bAbs, aNeg, bNeg]
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (1#2 == 2#2) = false from rfl, Bool.true_or, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [← signed_prod_eq_of_sign_mag opA opB]
  · -- f3 = 2#2: MULHSU
    dsimp only [rvMulEval, rvMulhsu32, aAbs, bAbs, aNeg, bNeg]
    simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
      show (2#2 == 2#2) = true from rfl, Bool.false_or, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    rw [← signed_unsigned_prod_eq_of_sign_mag opA opB]
  · -- f3 = 3#2: MULHU
    dsimp only [rvMulEval, rvMulhu32, aAbs, bAbs, aNeg, bNeg]
    simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
      show (3#2 == 2#2) = false from rfl, Bool.or_self, Bool.false_and, Bool.xor_self,
      Bool.false_eq_true, ↓reduceIte]
    have hlt : opA.toNat * opB.toNat < 2 ^ 64 := by
      have hA := opA.isLt; have hB := opB.isLt
      calc opA.toNat * opB.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hA hB
        _ = 2 ^ 64 := by decide
    exact bv64_extract_hi32_ofNat (opA.toNat * opB.toNat) _ hlt (by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega),
          Int.toNat_natCast])

/-! ## 6. T6 Constant-Time Noninterference (`qMulUnit_constant_time`, `<= std3`) -/

/-- Single-cycle T6 constant-time noninterference: `busy`, `cnt`, and `done` depend ONLY on
`(rstN, start, st.busy, st.cnt)` and NEVER on `opA`, `opB`, `f3`, or accumulator data. -/
theorem qMulUnit_step_constant_time (st1 st2 : MulState) (inp1 inp2 : MulIn)
    (hBusy : st1.busy = st2.busy) (hCnt : st1.cnt = st2.cnt)
    (hRst : inp1.rstN = inp2.rstN) (hStart : inp1.start = inp2.start) :
    let (st1', out1) := mulStep st1 inp1
    let (st2', out2) := mulStep st2 inp2
    st1'.busy = st2'.busy ∧ st1'.cnt = st2'.cnt ∧
    out1.busy = out2.busy ∧ out1.done = out2.done := by
  rcases st1 with ⟨b1, c1, f1, n1, a1, hi1, lo1⟩
  rcases st2 with ⟨b2, c2, f2, n2, a2, hi2, lo2⟩
  rcases inp1 with ⟨r1, s1, if1, oa1, ob1⟩
  rcases inp2 with ⟨r2, s2, if2, oa2, ob2⟩
  dsimp only at hBusy hCnt hRst hStart ⊢
  subst hBusy; subst hCnt; subst hRst; subst hStart
  dsimp only [mulStep, qMulUnit, QFns.interp, MulState.toQ, MulState.ofQ, MulIn.toQ,
    MulOut.ofQ, MulState.qtype, MulOut.qtype, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  rcases (show r1 = 0#1 ∨ r1 = 1#1 by revert r1; decide) with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases (show b1 = 0#1 ∨ b1 = 1#1 by revert b1; decide) with rfl | rfl
    · rcases (show s1 = 0#1 ∨ s1 = 1#1 by revert s1; decide) with rfl | rfl <;>
        exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hc : (c1 == 0#6) <;>
        simp only [show (1#1 == 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
          bv1_ofBool_bne0, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨trivial, trivial, trivial, trivial⟩

/-- Multi-cycle T6 constant-time noninterference: across ANY trace of length `n`, two executions
with identical `(rstN, start)` schedules and arbitrary secret `(opA, opB, f3)` have bit-identical
`busy`, `cnt`, and `done` at every cycle. -/
theorem qMulUnit_constant_time (n : Nat) :
    ∀ (st1 st2 : MulState) (inps1 inps2 : Nat → MulIn),
      st1.busy = st2.busy → st1.cnt = st2.cnt →
      (∀ k, k ≤ n → (inps1 k).rstN = (inps2 k).rstN ∧ (inps1 k).start = (inps2 k).start) →
      let s1 := mulRun inps1 n st1
      let s2 := mulRun inps2 n st2
      let o1 := (mulStep s1 (inps1 n)).2
      let o2 := (mulStep s2 (inps2 n)).2
      s1.busy = s2.busy ∧ s1.cnt = s2.cnt ∧ o1.busy = o2.busy ∧ o1.done = o2.done := by
  induction n with
  | zero =>
    intro st1 st2 inps1 inps2 hb hc hInps
    have ⟨hr, hs⟩ := hInps 0 (Nat.le_refl 0)
    have hStep := qMulUnit_step_constant_time st1 st2 (inps1 0) (inps2 0) hb hc hr hs
    exact ⟨hb, hc, hStep.2.2.1, hStep.2.2.2⟩
  | succ n ih =>
    intro st1 st2 inps1 inps2 hb hc hInps
    have ⟨hr0, hs0⟩ := hInps 0 (Nat.zero_le _)
    have h0 := qMulUnit_step_constant_time st1 st2 (inps1 0) (inps2 0) hb hc hr0 hs0
    exact ih (mulStep st1 (inps1 0)).1 (mulStep st2 (inps2 0)).1
      (fun k => inps1 (k + 1)) (fun k => inps2 (k + 1))
      h0.1 h0.2.1 (fun k hk => hInps (k + 1) (Nat.succ_le_succ hk))

#assert_std3 mulUnit_sizes
#assert_std3 qMulUnit_wf
#assert_std3 qMulUnit_reset_clears
#assert_std3 qMulUnit_32cyc_exact
#assert_std3 qMulUnit_step_constant_time
#assert_std3 qMulUnit_constant_time

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
