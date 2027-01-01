/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Dsl
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Agate Compiler & DSL End-to-End Verification Suite (`Agate.Test`)

Exercises every Agate compiler and DSL feature (`<= std3`, zero sorry):
1. Demand-driven modular ring lowering (`(a.toNat + b.toNat + c.toNat).toBv(32)`).
2. Branch-sensitive interval refinement on saturating counters and guarded `Nat.sub` decrements.
3. Zero-`zext` 32-bit `Nat` popcount (`cpopHigh`) with 1-arg `fitU(...)`.
4. Zero-gate Euclidean signed power-of-two division (`(-7) / 2 = -4`).
5. `Nat`-indexed array read/update (`arr[rn - 1]`) and `Nat`-amount shifts (`v <<< rn`).
6. Compile-time `ct_when`, bidirectional `if`/`default` inference, `agate_lower`, and static
   range rejection on unbounded `fitU`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.Agate.Test
open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Agate

public section
quartz_struct! TestCntState where (cnt : BitVec 8) (en : BitVec 1)
end

@[expose] public section

/-- 1. Demand-driven modular 3-term 32-bit sum (lowers to two 32-bit adders, 0 carry bloat!). -/
def modSumHigh : AFns (.pair (.bits 32) (.pair (.bits 32) (.bits 32))) (.bits 32) :=
  (agate|
    fn mod_sum (arg) :=
      let (a, b, c) := arg
      (a.toNat + b.toNat + c.toNat).toBv(32))

/-- 2. Branch-refined saturating 8-bit counter (`fitU` succeeds via `c != 255` narrowing!). -/
def satCntHigh : AFns (.bits 8) (.bits 8) :=
  (agate|
    fn sat_cnt (x) :=
      let c := x.toNat
      fitU(if c == 255 then 255 else c + 1))

/-- 3. Branch-refined guarded decrement (0 underflow mux via `c != 0` narrowing!). -/
def decGuardHigh : AFns (.bits 6) (.bits 6) :=
  (agate|
    fn dec_guard (x) :=
      let c := x.toNat
      fitU(if c != 0 then c - 1 else 0))

/-- 4. Zero-`zext` 32-bit popcount in pure `Nat` arithmetic. -/
def aPop4 (y : AExpr (.base (.bits 4))) : AExpr .nat :=
  (agate| ($y[0].toNat + $y[1].toNat) + ($y[2].toNat + $y[3].toNat))

def cpopHigh : AFns (.bits 32) (.bits 32) :=
  (agate|
    fn cpop32 (v) :=
      let q0 := $aPop4(v[3:0])   + $aPop4(v[7:4])
      let q1 := $aPop4(v[11:8])  + $aPop4(v[15:12])
      let q2 := $aPop4(v[19:16]) + $aPop4(v[23:20])
      let q3 := $aPop4(v[27:24]) + $aPop4(v[31:28])
      fitU((q0 + q1) + (q2 + q3)))

/-- 5. Signed Euclidean division by 2 (0-gate bit slice, `(-7) / 2 = -4`). -/
def sdiv2High : AFns (.bits 8) (.bits 8) :=
  (agate|
    fn sdiv2 (x) :=
      fitS(x.toInt / 2))

/-- 6. Branch-refined 1-based register file indexing + `Nat` shift! -/
def regShiftHigh : AFns (.pair (.array (.bits 32) 15) (.bits 5)) (.bits 32) :=
  (agate|
    fn reg_shift (arg) :=
      let (regs, r) := arg
      let rn := r.toNat
      let v := if rn == 0 then 0 else if rn < 16 then regs[rn - 1] else 0
      v <<< rn)

/-- 7. Bidirectional `default`/struct inference + `ct_when` + 1-arg `clampU`. -/
def gatedCntHigh (allowFast : Bool) : AFns (.pair TestCntState.qtype .bool) TestCntState.qtype :=
  (agate|
    fn gated_cnt (arg) :=
      let (st, rstN) := arg
      let step := ct_when(allowFast, st.en)
      let nxt := if !rstN then default
                 else { st with cnt := if step then clampU(st.cnt.toNat + 1) else st.cnt }
      nxt)

/-- 8. Unbounded `fitU` must be statically rejected by `compileAgate`. -/
def badFitHigh : AFns (.bits 8) (.bits 8) :=
  (agate|
    fn bad_fit (x) := fitU(8, x.toNat + 1))

end

agate_lower qModSum   := modSumHigh
agate_lower qSatCnt   := satCntHigh
agate_lower qDecGuard := decGuardHigh
agate_lower qCpop     := cpopHigh
agate_lower qSdiv2    := sdiv2High
agate_lower qRegShift := regShiftHigh
agate_lower_fast qGatedCnt := gatedCntHigh

public section

theorem sdiv2_neg7 :
    ((qSdiv2 (var := QType.interp) (fn := QType.interpFn)).interp (BitVec.ofInt 8 (-7))).toInt =
    -4 := by
  decide

theorem badFit_rejected :
    compileAgate defaultMaxWidth badFitHigh = .error (.fitOutOfBounds "fitU" 8 1 256) := rfl

#assert_std3 sdiv2_neg7
#assert_std3 badFit_rejected

end

end LeanQbe.T.Examples.Quartz.Agate.Test
