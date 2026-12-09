/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.NatGcdKernel
public import LeanQbe.T.FastInterp.Pack64NatGcd
public import LeanQbe.T.FastInterp.Pack64Float64RB64

/-!
# Relocation-Invariant Pure-Integer IEEE-754 `Float64` Kernel (`LeanQbe.T.FastInterp.Pack64Float64`)

M1-clean (0 proof imports, 0 `unsafe`, 0 `@[extern]`, 0 `partial`) pure-integer IEEE-754 binary64
`f64u_add` & `f64u_mul` fast path (`subop = 8`) mirroring `Pack64NatGcd.lean`:
* Bit-exact pure-`UInt64` executors (`f64uMsb64`, `f64uRoundPack`, `f64uAddSlow`, `f64uAdd`,
  `f64uMul`) with zero hardware floating-point rounding discrepancies.
* Whole-function `CallBank` step (`float64BankStep`).
* Relocation-invariant canonical closure validators (`checkF64uAddCanon`, `checkF64uMulCanon`,
  `checkFloat64Canon`) matching `f64u_add` (`4`-fn closure) and `f64u_mul` (`3`-fn closure) at
  arbitrary function indices and entry PCs.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

@[expose] public section

/-! ## 1. Pure-Integer Bit-Exact IEEE-754 `f64u_add` & `f64u_mul` -/

/-- Supported pure-integer IEEE-754 `Float64` whole-function stdlib kernel operations (`subop = 8`).
-/
inductive Float64Op where
  | add
  | mul
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Pure-integer MSB index of `x` (`0..63`), matching `f64u_msb64` bit-for-bit. -/
@[inline] def f64uMsb64 (x : UInt64) : UInt64 :=
  let c0 := decide (4294967296 ≤ x)
  let x := if c0 then x >>> 32 else x
  let r : UInt64 := if c0 then 32 else 0
  let c1 := decide (65536 ≤ x)
  let x := if c1 then x >>> 16 else x
  let r := if c1 then r + 16 else r
  let c2 := decide (256 ≤ x)
  let x := if c2 then x >>> 8 else x
  let r := if c2 then r + 8 else r
  let c3 := decide (16 ≤ x)
  let x := if c3 then x >>> 4 else x
  let r := if c3 then r + 4 else r
  let c4 := decide (4 ≤ x)
  let x := if c4 then x >>> 2 else x
  let r := if c4 then r + 2 else r
  if 2 ≤ x then r + 1 else r

/-- Pure-integer IEEE-754 round-to-nearest-even packer matching `f64u_round_pack` bit-for-bit. -/
def f64uRoundPack (exp sig55 : UInt64) : UInt64 :=
  if sig55 == 0 then 0
  else
    let (exp, sig55) :=
      if 72057594037927936 ≤ sig55 then
        let sh := f64uMsb64 sig55 - 55
        let lost := sig55 &&& ((1 <<< sh) - 1)
        let sticky : UInt64 := if lost != 0 then 1 else 0
        (exp + sh, (sig55 >>> sh) ||| sticky)
      else if sig55 < 36028797018963968 && 2 ≤ exp then
        let need := 55 - f64uMsb64 sig55
        let e1 := exp - 1
        let sh := if need < e1 then need else e1
        (exp - sh, sig55 <<< sh)
      else
        (exp, sig55)
    if exp == 1 && sig55 < 36028797018963968 then
      let rem := sig55 &&& 7
      let m := sig55 >>> 3
      if 5 ≤ rem || (rem == 4 && (m &&& 1) != 0) then
        let m1 := m + 1
        if m1 == 4503599627370496 then 4503599627370496 else m1
      else m
    else if 2047 ≤ exp then
      9218868437227405312
    else
      let rem := sig55 &&& 7
      let m := sig55 >>> 3
      if 5 ≤ rem || (rem == 4 && (m &&& 1) != 0) then
        let m1 := m + 1
        if 9007199254740992 ≤ m1 then
          let m2 := m1 >>> 1
          let exp2 := exp + 1
          if 2047 ≤ exp2 then 9218868437227405312
          else (exp2 <<< 52) ||| (m2 &&& 4503599627370495)
        else (exp <<< 52) ||| (m1 &&& 4503599627370495)
      else
        (exp <<< 52) ||| (m &&& 4503599627370495)

/-- Pure-integer slow path matching `f64u_add_slow` bit-for-bit. -/
def f64uAddSlow (a b : UInt64) : UInt64 :=
  if a == 0 then b
  else if b == 0 then a
  else
    let (aa, bb) := if a < b then (b, a) else (a, b)
    let ea := aa >>> 52
    if 2047 ≤ ea then aa
    else
      let ma :=
        if ea == 0 then (aa &&& 4503599627370495) <<< 3
        else ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3
      let mb := (bb &&& 4503599627370495) <<< 3
      let dea : UInt64 := if ea == 0 then 1 else ea
      let sh := dea - 1
      if 57 ≤ sh then aa
      else
        let sb :=
          if sh == 0 then mb
          else
            let lost := mb &&& ((1 <<< sh) - 1)
            let sticky : UInt64 := if lost != 0 then 1 else 0
            (mb >>> sh) ||| sticky
        let sum := ma + sb
        if ea == 0 then
          if 36028797018963968 ≤ sum then f64uRoundPack 1 sum
          else sum >>> 3
        else f64uRoundPack dea sum

/-- Pure-integer IEEE-754 binary64 unsigned addition matching `f64u_add` bit-for-bit. -/
def f64uAdd (a b : UInt64) : UInt64 :=
  let (aa, bb) := if b ≤ a then (a, b) else (b, a)
  let ea := aa >>> 52
  let eb := bb >>> 52
  if eb == 0 then f64uAddSlow aa bb
  else if 2047 ≤ ea then f64uAddSlow aa bb
  else
    let sh := ea - eb
    if 57 ≤ sh then aa
    else
      let ma := ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3
      let mb := ((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3
      let lost := mb &&& ((1 <<< sh) - 1)
      let sticky : UInt64 := if lost != 0 then 1 else 0
      let sum := ma + ((mb >>> sh) ||| sticky)
      let (sum, exp) :=
        if 72057594037927936 ≤ sum then ((sum >>> 1) ||| (sum &&& 1), ea + 1)
        else (sum, ea)
      let m := sum >>> 3
      let inc : UInt64 := if 5 ≤ (sum &&& 7) + (m &&& 1) then 1 else 0
      let m := m + inc
      let ov : UInt64 := if 9007199254740992 ≤ m then 1 else 0
      let m := m >>> ov
      let exp := exp + ov
      if 2047 ≤ exp then 9218868437227405312
      else (exp <<< 52) ||| (m &&& 4503599627370495)

/-- Pure-integer IEEE-754 binary64 unsigned multiplication matching `f64u_mul` bit-for-bit. -/
def f64uMul (a b : UInt64) : UInt64 :=
  if a == 0 then 0
  else if b == 0 then 0
  else
    let ea := a >>> 52
    let eb := b >>> 52
    if 2047 ≤ ea then 9218868437227405312
    else if 2047 ≤ eb then 9218868437227405312
    else
      let ma0 := if ea == 0 then a &&& 4503599627370495
        else (a &&& 4503599627370495) ||| 4503599627370496
      let mb0 := if eb == 0 then b &&& 4503599627370495
        else (b &&& 4503599627370495) ||| 4503599627370496
      let eb0 : UInt64 := (if ea == 0 then 1 else ea) + (if eb == 0 then 1 else eb)
      let r1 : Option (UInt64 × UInt64) :=
        if ea == 0 then
          let sh := 52 - f64uMsb64 ma0
          if eb0 ≤ sh then none else some (ma0 <<< sh, eb0 - sh)
        else some (ma0, eb0)
      match r1 with
      | none => 0
      | some (ma, eb1) =>
        let r2 : Option (UInt64 × UInt64) :=
          if eb == 0 then
            let sh := 52 - f64uMsb64 mb0
            if eb1 ≤ sh then none else some (mb0 <<< sh, eb1 - sh)
          else some (mb0, eb1)
        match r2 with
        | none => 0
        | some (mb, expBias) =>
          let aHi := ma >>> 26
          let aLo := ma &&& 67108863
          let bHi := mb >>> 26
          let bLo := mb &&& 67108863
          let p00 := aLo * bLo
          let p01 := aLo * bHi
          let p10 := aHi * bLo
          let p11 := aHi * bHi
          let mid := (p01 + p10) + (p00 >>> 26)
          let loSticky : UInt64 := if (p00 &&& 67108863) != 0 then 1 else 0
          let top := (p11 <<< 3) + (mid >>> 23)
          let loSticky := if (mid &&& 8388607) != 0 then 1 else loSticky
          let sig55 := top ||| loSticky
          let (expBias, sig55) :=
            if 72057594037927936 ≤ sig55 then (expBias + 1, (sig55 >>> 1) ||| (sig55 &&& 1))
            else (expBias, sig55)
          if expBias < 1024 then
            let sh := 1024 - expBias
            if 57 ≤ sh then 0
            else
              let lost := sig55 &&& ((1 <<< sh) - 1)
              let sticky : UInt64 := if lost != 0 then 1 else 0
              f64uRoundPack 1 ((sig55 >>> sh) ||| sticky)
          else
            let exp := expBias - 1023
            if 2047 ≤ exp then 9218868437227405312
            else
              let m := sig55 >>> 3
              let inc : UInt64 := if 5 ≤ (sig55 &&& 7) + (m &&& 1) then 1 else 0
              let m := m + inc
              let ov : UInt64 := if 9007199254740992 ≤ m then 1 else 0
              let m := m >>> ov
              let exp := exp + ov
              if 2047 ≤ exp then 9218868437227405312
              else (exp <<< 52) ||| (m &&& 4503599627370495)

/-- Evaluate a `Float64Op` on two 64-bit IEEE-754 bit patterns. -/
@[inline] def Float64Op.eval : Float64Op → UInt64 → UInt64 → UInt64
  | .add, a, b => f64uAdd a b
  | .mul, a, b => f64uMul a b

end

public theorem float64_slot_lt2_ok {hi : ByteArray} (h16 : 16 ≤ hi.size) (i : UInt16)
    (hi2 : i.toNat < 2) : Frame.SlotOk hi i := by
  unfold Frame.SlotOk; omega

public theorem float64_usize16_le_iff {hi : ByteArray} (hhi : hi.size < USize.size) :
    (16 : USize) ≤ hi.usize ↔ 16 ≤ hi.size := by
  have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have h16 : (16 : USize).toNat = 16 := by
    change (USize.ofNat 16).toNat = 16
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  rw [USize.le_iff_toNat_le, h16, hhiU]

@[expose] public section

/-! ## 2. Whole-Function `CallBank` Fast Step (`float64BankStep` & `float64BankStepCPS`) -/

/-- Whole-function guarded `Float64` fast step over `CallBank` (`BankCfg` / `BankOut`).
Reads `(a, b)` from slots `0..1`, checks `bank.retCount = 1`, computes `op.eval a b`, writes it
to slot `0`, and executes `CallBank.execRet`. Returns `none` on guard failure. -/
def float64BankStep (op : Float64Op) (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    Option BankOut :=
  if h16 : 16 ≤ hi.size then
    if hrc : bank.retCount = 1 then
      let a := Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhi
      let b := Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhi
      let res := op.eval a b
      let hi1 := Frame.set hi 0 res (float64_slot_lt2_ok h16 0 (by decide)) hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi 0 res _ hhi
      have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
      have hres : Frame.SliceOk hi1 0 bank.retCount := by
        rw [hrc]
        refine ⟨by decide, fun i hilt => ?_⟩
        have hi0 : i = 0 := by change i < 1 at hilt; omega
        subst hi0
        rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega
      some (CallBank.execRet hi1 mem bank 0 hhi1 hbank hres hstk)
    else none
  else none

/-- Zero-allocation CPS `Float64` fast step over `CallBank` (`0` `Option`/`BankOut` boxes,
pure `USize` frame-size check, direct `CallBank.execRetCPS` tail continuation). -/
@[inline] def float64BankStepCPS {α : Type} (op : Float64Op) (hi mem : ByteArray) (bank : CallBank)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hstk : 16 ≤ hi.size → bank.retCount = 1 →
      match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      (h16 : 16 ≤ hi.size) → (hrc : bank.retCount = 1) →
      float64BankStep op hi mem bank hhi hbank (hstk h16 hrc) = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (h16 : 16 ≤ hi.size) → (hrc : bank.retCount = 1) →
      float64BankStep op hi mem bank hhi hbank (hstk h16 hrc) =
        some (.next pc' hi' mem' bank') → α) : α :=
  if h16U : (16 : USize) ≤ hi.usize then
    if hrc : bank.retCount = 1 then
      have h16 : 16 ≤ hi.size := (float64_usize16_le_iff hhi).mp h16U
      let a := Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhi
      let b := Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhi
      let res := op.eval a b
      let hi1 := Frame.set hi 0 res (float64_slot_lt2_ok h16 0 (by decide)) hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi 0 res _ hhi
      have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
      have hres : Frame.SliceOk hi1 0 bank.retCount := by
        rw [hrc]
        refine ⟨by decide, fun i hilt => ?_⟩
        have hi0 : i = 0 := by change i < 1 at hilt; omega
        subst hi0
        rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega
      CallBank.execRetCPS hi1 mem bank 0 hhi1 hbank hres (hstk h16 hrc)
        (fun rs mem' hret =>
          kDone rs mem' h16 hrc (by
            unfold float64BankStep; simp only [h16, hrc, ↓reduceDIte]; exact congrArg some hret))
        (fun pc' hi' mem' bank' hret =>
          kNext pc' hi' mem' bank' h16 hrc (by
            unfold float64BankStep; simp only [h16, hrc, ↓reduceDIte]; exact congrArg some hret))
    else kFail ()
  else kFail ()

end

public theorem float64BankStepCPS_eq {α : Type} (op : Float64Op) (hi mem : ByteArray)
    (bank : CallBank) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hstk : 16 ≤ hi.size → bank.retCount = 1 →
      match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      (h16 : 16 ≤ hi.size) → (hrc : bank.retCount = 1) →
      float64BankStep op hi mem bank hhi hbank (hstk h16 hrc) = some (.done rs mem') → α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (h16 : 16 ≤ hi.size) → (hrc : bank.retCount = 1) →
      float64BankStep op hi mem bank hhi hbank (hstk h16 hrc) =
        some (.next pc' hi' mem' bank') → α) :
    float64BankStepCPS op hi mem bank hhi hbank hstk kFail kDone kNext =
      if h16 : 16 ≤ hi.size then
        if hrc : bank.retCount = 1 then
          optBankOutDispatch (float64BankStep op hi mem bank hhi hbank (hstk h16 hrc))
            kFail (fun rs m h => kDone rs m h16 hrc h)
            (fun p h' m b h => kNext p h' m b h16 hrc h)
        else kFail ()
      else kFail () := by
  unfold float64BankStepCPS
  by_cases h16 : 16 ≤ hi.size
  · have h16U : (16 : USize) ≤ hi.usize := (float64_usize16_le_iff hhi).mpr h16
    simp only [h16U, h16, ↓reduceDIte]
    by_cases hrc : bank.retCount = 1
    · simp only [hrc, ↓reduceDIte]
      rw [CallBank.execRetCPS_eq]
      exact bankOut_cases_opt
        (by unfold float64BankStep; simp only [h16, hrc, ↓reduceDIte])
        kFail (fun rs m h => kDone rs m h16 hrc h)
        (fun p h' m b h => kNext p h' m b h16 hrc h)
        _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    · simp only [hrc, ↓reduceDIte]
  · have h16U : ¬ (16 : USize) ≤ hi.usize := fun h => h16 ((float64_usize16_le_iff hhi).mp h)
    simp only [h16U, h16, ↓reduceDIte]

@[expose] public section

/-! ## 3. Canonical 0-Based Call Closures for `f64u_add` & `f64u_mul` -/

/-- Canonical 0-based `f64u_msb64` (`30` ops, `5` slots). -/
def f64uMsb64Canon : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .lshrI 2 0 32, .cmpI 5 1 0 4294967296 0, .select 0 1 2 0, .movI 3 0, .movI 2 32,
    .select 1 1 2 3, .lshrI 4 0 16, .addI 3 1 16 m64, .cmpI 5 2 0 65536 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 8, .addI 3 1 8 m64, .cmpI 5 2 0 256 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 4, .addI 3 1 4 m64, .cmpI 5 2 0 16 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 2, .addI 3 1 2 m64, .cmpI 5 2 0 4 0, .select 4 2 4 0,
    .select 0 2 3 1, .cmpI 5 1 4 2 0, .addI 2 0 1 m64, .select 0 1 2 0, .ret 0
  ]

/-- Parameterized canonical `f64u_round_pack` calling `msbSlot` (`66` ops, `6` slots). -/
def f64uRoundPackCanon (msbSlot : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 1 0 64, .cmpI 5 2 1 72057594037927936 0, .jnz 2 16, .cmpI 2 2 1 36028797018963968 0,
    .jeqI 2 0 27, .cmpI 5 2 0 2 0, .jeqI 2 0 27, .call msbSlot 1 2, .movI 3 55, .subM 2 3 2 m64,
    .subI 3 0 1 m64, .cmp 2 4 2 3 0, .select 2 4 2 3, .shlM 1 1 2 64 m64, .subM 0 0 2 m64,
    .jmp 27, .call msbSlot 1 2, .subI 2 2 55 m64, .movI 3 1, .shlM 3 3 2 64 m64,
    .subI 3 3 1 m64, .and 3 1 3, .lshr 1 1 2 64, .cmpI 1 3 3 0 0, .trunc 3 3 m64, .or 1 1 3,
    .addM 0 0 2 m64, .jneI 0 1 41, .cmpI 2 2 1 36028797018963968 0, .jeqI 2 0 41, .andI 2 1 7,
    .lshrI 0 1 3, .cmpI 5 1 2 5 0, .jnz 1 37, .jneI 2 4 36, .jtst 0 1 37, .ret 0,
    .addI 0 0 1 m64, .jneI 0 4503599627370496 36, .movI 0 4503599627370496, .ret 0,
    .cmpI 5 2 0 2047 0, .jnz 2 62, .andI 2 1 7, .lshrI 1 1 3, .cmpI 5 3 2 5 0, .jnz 3 53,
    .jneI 2 4 49, .jtst 1 1 53, .shlI 0 0 52 m64, .andI 1 1 4503599627370495, .or 0 0 1, .ret 0,
    .addI 1 1 1 m64, .cmpI 5 2 1 9007199254740992 0, .jeqI 2 0 49, .lshrI 1 1 1, .addI 0 0 1 m64,
    .cmpI 5 2 0 2047 0, .jeqI 2 0 49, .movI 5 9218868437227405312, .ret 5,
    .movI 5 9218868437227405312, .ret 5, .movI 0 0, .ret 0
  ]

/-- Canonical 0-based `f64u_add_slow` (`44` ops, `8` slots, calls `round_pack` at slot `2`). -/
def f64uAddSlowCanon : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 43, .jeqI 1 0 42, .cmp 2 3 0 1 0, .select 2 3 1 0, .select 3 3 0 1, .lshrI 1 2 52,
    .cmpI 5 0 1 2047 0, .jnz 0 41, .andI 0 2 4503599627370495, .shlI 5 0 3 m64,
    .orI 0 0 4503599627370496, .shlI 0 0 3 m64, .cmpI 0 4 1 0 0, .select 5 4 5 0,
    .andI 0 3 4503599627370495, .shlI 0 0 3 m64, .movI 7 1, .select 1 4 7 1, .subI 3 1 1 m64,
    .cmpI 5 6 3 57 0, .jnz 6 40, .jeqI 3 0 29, .shlM 2 7 3 64 m64, .subI 2 2 1 m64, .and 2 0 2,
    .lshr 0 0 3 64, .cmpI 1 2 2 0 0, .trunc 2 2 m64, .or 0 0 2, .addM 2 5 0 m64, .jnz 4 33,
    .call 2 1 0, .ret 0, .cmpI 5 0 2 36028797018963968 0, .jnz 0 37, .lshrI 0 2 3, .ret 0,
    .movI 1 1, .call 2 1 0, .ret 0, .ret 2, .ret 2, .ret 0, .ret 1
  ]

/-- Canonical 0-based `f64u_add` (`56` ops, `5` slots, calls `add_slow` at slot `1`). -/
def f64uAddCanon0 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .cmp 5 3 0 1 0, .select 2 3 0 1, .select 3 3 1 0, .lshrI 0 2 52, .lshrI 1 3 52, .jeqI 1 0 54,
    .cmpI 5 4 0 2047 0, .jnz 4 52, .subM 1 0 1 m64, .cmpI 5 4 1 57 0, .jnz 4 51,
    .andI 2 2 4503599627370495, .orI 2 2 4503599627370496, .shlI 4 2 3 m64,
    .andI 2 3 4503599627370495, .orI 2 2 4503599627370496, .shlI 2 2 3 m64, .movI 3 1,
    .shlM 3 3 1 64 m64, .subI 3 3 1 m64, .and 3 2 3, .lshr 1 2 1 64, .cmpI 1 2 3 0 0,
    .trunc 2 2 m64, .or 1 1 2, .addM 1 4 1 m64, .lshrI 2 1 1, .andI 3 1 1, .or 4 2 3,
    .addI 3 0 1 m64, .cmpI 5 2 1 72057594037927936 0, .select 1 2 4 1, .select 2 2 3 0,
    .lshrI 0 1 3, .andI 1 1 7, .andI 3 0 1, .addM 1 1 3 m64, .cmpI 5 1 1 5 0, .trunc 1 1 m64,
    .addM 0 0 1 m64, .cmpI 5 1 0 9007199254740992 0, .trunc 1 1 m64, .lshr 3 0 1 64,
    .addM 0 2 1 m64, .shlI 1 0 52 m64, .andI 2 3 4503599627370495, .or 1 1 2, .cmpI 5 0 0 2047 0,
    .movI 2 9218868437227405312, .select 0 0 2 1, .ret 0, .ret 2, .call 1 2 0, .ret 0,
    .call 1 2 0, .ret 0
  ]

/-- Canonical 0-based `f64u_mul` (`115` ops, `11` slots, calls `msb64` at `1`, `round_pack` at `2`).
-/
def f64uMulCanon0 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 113, .jeqI 1 0 111, .lshrI 6 0 52, .lshrI 3 1 52, .cmpI 5 2 6 2047 0, .jnz 2 109,
    .cmpI 5 2 3 2047 0, .jnz 2 107, .andI 0 0 4503599627370495, .orI 2 0 4503599627370496,
    .cmpI 0 5 6 0 0, .select 2 5 0 2, .andI 0 1 4503599627370495, .orI 1 0 4503599627370496,
    .cmpI 0 4 3 0 0, .select 1 4 0 1, .movI 7 1, .select 0 5 7 6, .select 3 4 7 3,
    .addM 0 0 3 m64, .jeqI 5 0 27, .call 1 2 3, .movI 8 52, .subM 3 8 3 m64, .shlM 2 2 3 64 m64,
    .juge 3 0 85, .subM 0 0 3 m64, .jeqI 4 0 34, .call 1 1 3, .movI 8 52, .subM 3 8 3 m64,
    .shlM 1 1 3 64 m64, .juge 3 0 87, .subM 0 0 3 m64, .lshrI 3 2 26, .andI 4 2 67108863,
    .lshrI 2 1 26, .andI 5 1 67108863, .mulM 1 4 5 m64, .mulM 4 4 2 m64, .mulM 5 3 5 m64,
    .mulM 3 3 2 m64, .addM 2 4 5 m64, .lshrI 4 1 26, .addM 2 2 4 m64, .andI 1 1 67108863,
    .cmpI 1 1 1 0 0, .trunc 1 1 m64, .shlI 3 3 3 m64, .lshrI 4 2 23, .addM 3 3 4 m64,
    .andI 2 2 8388607, .cmpI 1 2 2 0 0, .select 1 2 7 1, .or 1 3 1, .lshrI 2 1 1, .andI 3 1 1,
    .or 4 2 3, .addI 2 0 1 m64, .cmpI 5 3 1 72057594037927936 0, .select 2 3 2 0,
    .select 0 3 4 1, .cmpI 2 1 2 1024 0, .jnz 1 91, .subI 1 2 1023 m64, .cmpI 5 2 1 2047 0,
    .jnz 2 89, .lshrI 2 0 3, .andI 0 0 7, .andI 3 2 1, .addM 0 0 3 m64, .cmpI 5 0 0 5 0,
    .trunc 0 0 m64, .addM 0 2 0 m64, .cmpI 5 2 0 9007199254740992 0, .trunc 2 2 m64,
    .lshr 3 0 2 64, .addM 0 1 2 m64, .shlI 1 0 52 m64, .andI 2 3 4503599627370495, .or 1 1 2,
    .cmpI 5 0 0 2047 0, .movI 9 9218868437227405312, .select 0 0 9 1, .ret 0, .movI 10 0,
    .ret 10, .movI 10 0, .ret 10, .movI 9 9218868437227405312, .ret 9, .movI 1 1024,
    .subM 1 1 2 m64, .cmpI 5 2 1 57 0, .jnz 2 105, .shlM 2 7 1 64 m64, .subI 2 2 1 m64,
    .and 2 0 2, .lshr 0 0 1 64, .cmpI 1 1 2 0 0, .trunc 1 1 m64, .or 1 0 1, .movI 0 1,
    .call 2 0 0, .ret 0, .movI 10 0, .ret 10, .movI 9 9218868437227405312, .ret 9,
    .movI 9 9218868437227405312, .ret 9, .movI 10 0, .ret 10, .movI 10 0, .ret 10
  ]

/-- Full 4-function canonical call closure for `f64u_add`. -/
def f64uAddCanonFns : Array CanonClosureFn := #[
  ⟨2, 1, 5, f64uAddCanon0⟩,
  ⟨2, 1, 8, f64uAddSlowCanon⟩,
  ⟨2, 1, 6, f64uRoundPackCanon 3⟩,
  ⟨1, 1, 5, f64uMsb64Canon⟩
]

/-- Full 3-function canonical call closure for `f64u_mul`. -/
def f64uMulCanonFns : Array CanonClosureFn := #[
  ⟨2, 1, 11, f64uMulCanon0⟩,
  ⟨1, 1, 5, f64uMsb64Canon⟩,
  ⟨2, 1, 6, f64uRoundPackCanon 1⟩
]

/-! ## 4. Relocation-Invariant Structural Validators -/

/-- Decidable check that `fnMap[k]` matches canonical closure array `canonFns[k]`. -/
def checkCanonClosureSlot (canonFns : Array CanonClosureFn) (P : Prog) (fnMap : Array UInt32)
    (k : Nat) : Bool :=
  match fnMap[k]?, canonFns[k]? with
  | some fIdx, some cf =>
    match P.fns[fIdx.toNat]? with
    | none => false
    | some info =>
      info.arity == cf.arity &&
      info.retCount == cf.retCount &&
      info.numSlots == cf.numSlots &&
      info.codeLen.toNat == cf.code.size &&
      checkCodeSegRelocCall P.code info.entry fnMap cf.code
  | _, _ => false

/-- Check `0 ≤ k < 4` closure match for `f64u_add` plus root entry liveness and uniqueness. -/
def checkF64uAddCanonWith (P : Prog) (fnMap : Array UInt32) : Bool :=
  fnMap.size == 4 &&
  checkCanonClosureSlot f64uAddCanonFns P fnMap 0 &&
  checkCanonClosureSlot f64uAddCanonFns P fnMap 1 &&
  checkCanonClosureSlot f64uAddCanonFns P fnMap 2 &&
  checkCanonClosureSlot f64uAddCanonFns P fnMap 3 &&
  match fnMap[0]? with
  | none => false
  | some rootIdx =>
    match P.fns[rootIdx.toNat]? with
    | none => false
    | some info =>
      checkEntryArgsLive P rootIdx.toNat 2 &&
      checkFnEntryUnique P rootIdx.toNat info.entry.toNat

/-- Check `0 ≤ k < 3` closure match for `f64u_mul` plus root entry liveness and uniqueness. -/
def checkF64uMulCanonWith (P : Prog) (fnMap : Array UInt32) : Bool :=
  fnMap.size == 3 &&
  checkCanonClosureSlot f64uMulCanonFns P fnMap 0 &&
  checkCanonClosureSlot f64uMulCanonFns P fnMap 1 &&
  checkCanonClosureSlot f64uMulCanonFns P fnMap 2 &&
  match fnMap[0]? with
  | none => false
  | some rootIdx =>
    match P.fns[rootIdx.toNat]? with
    | none => false
    | some info =>
      checkEntryArgsLive P rootIdx.toNat 2 &&
      checkFnEntryUnique P rootIdx.toNat info.entry.toNat

/-- Decidable relocation-invariant legacy validator for `f64u_add` at arbitrary `fnIdx`. -/
def checkF64uAddCanonLegacy (P : Prog) (fnIdx : Nat) : Bool :=
  decide (fnIdx < 65536) &&
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    if info.arity == 2 && info.retCount == 1 &&
        info.numSlots == 5 && info.codeLen == 56 then
      let fnMap := (collectCallClosure P fnIdx).map UInt32.ofNat
      (fnMap[0]? == some (UInt32.ofNat fnIdx)) &&
      checkF64uAddCanonWith P fnMap
    else false

/-- Decidable relocation-invariant legacy validator for `f64u_mul` at arbitrary `fnIdx`. -/
def checkF64uMulCanonLegacy (P : Prog) (fnIdx : Nat) : Bool :=
  decide (fnIdx < 65536) &&
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    if info.arity == 2 && info.retCount == 1 &&
        info.numSlots == 11 && info.codeLen == 115 then
      let fnMap := (collectCallClosure P fnIdx).map UInt32.ofNat
      (fnMap[0]? == some (UInt32.ofNat fnIdx)) &&
      checkF64uMulCanonWith P fnMap
    else false

/-- Decidable relocation-invariant validator for `f64u_add` at arbitrary `fnIdx`
(matches both legacy FI and RB64 canonical closures). -/
def checkF64uAddCanon (P : Prog) (fnIdx : Nat) : Bool :=
  checkF64uAddCanonLegacy P fnIdx || checkF64uAddCanonRB64 P fnIdx

/-- Decidable relocation-invariant validator for `f64u_mul` at arbitrary `fnIdx`
(matches both legacy FI and RB64 canonical closures). -/
def checkF64uMulCanon (P : Prog) (fnIdx : Nat) : Bool :=
  checkF64uMulCanonLegacy P fnIdx || checkF64uMulCanonRB64 P fnIdx

/-- Unified validator for legacy `Float64Op` at `fnIdx`. -/
@[inline] def checkFloat64CanonLegacy (P : Prog) (fnIdx : Nat) : Float64Op → Bool
  | .add => checkF64uAddCanonLegacy P fnIdx
  | .mul => checkF64uMulCanonLegacy P fnIdx

/-- Unified validator for RB64 `Float64Op` at `fnIdx`. -/
@[inline] def checkFloat64CanonRB64 (P : Prog) (fnIdx : Nat) : Float64Op → Bool
  | .add => checkF64uAddCanonRB64 P fnIdx
  | .mul => checkF64uMulCanonRB64 P fnIdx

/-- Unified validator for `Float64Op` at `fnIdx`. -/
@[inline] def checkFloat64Canon (P : Prog) (fnIdx : Nat) : Float64Op → Bool
  | .add => checkF64uAddCanon P fnIdx
  | .mul => checkF64uMulCanon P fnIdx

/-- Recognize whether function `fnIdx` of `P` is a canonical `f64u_add` or `f64u_mul` closure. -/
@[inline] def recognizeFloat64Fn (P : Prog) (fnIdx : Nat) : Option Float64Op :=
  if checkF64uAddCanon P fnIdx then some .add
  else if checkF64uMulCanon P fnIdx then some .mul
  else none

end

public theorem f64uAddCanonFns_size : f64uAddCanonFns.size = 4 := rfl
public theorem f64uMulCanonFns_size : f64uMulCanonFns.size = 3 := rfl

public theorem checkF64uAddCanonWith_slot {P : Prog} {fnMap : Array UInt32}
    (h : checkF64uAddCanonWith P fnMap = true) {k : Nat} (hk : k < 4) :
    ∃ (hfMap : k < fnMap.size) (hfn : (fnMap[k]'hfMap).toNat < P.fns.size),
      let cf := f64uAddCanonFns[k]'(by rw [f64uAddCanonFns_size]; exact hk)
      let info := P.fns[(fnMap[k]'hfMap).toNat]'hfn
      info.arity = cf.arity ∧ info.retCount = cf.retCount ∧ info.numSlots = cf.numSlots ∧
      info.codeLen.toNat = cf.code.size ∧
      checkCodeSegRelocCall P.code info.entry fnMap cf.code = true := by
  unfold checkF64uAddCanonWith at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : fnMap.size = 4 := h.1.1.1.1.1
  have hslot : checkCanonClosureSlot f64uAddCanonFns P fnMap k = true := by
    match k with
    | 0 => exact h.1.1.1.1.2
    | 1 => exact h.1.1.1.2
    | 2 => exact h.1.1.2
    | 3 => exact h.1.2
    | n + 4 => omega
  have hfMap : k < fnMap.size := by omega
  have hcfLt : k < f64uAddCanonFns.size := by rw [f64uAddCanonFns_size]; exact hk
  unfold checkCanonClosureSlot at hslot
  rw [Array.getElem?_eq_getElem hfMap, Array.getElem?_eq_getElem hcfLt] at hslot
  dsimp only at hslot
  cases hget : P.fns[(fnMap[k]'hfMap).toNat]? with
  | none => rw [hget] at hslot; cases hslot
  | some info =>
    rw [hget] at hslot
    simp only [Bool.and_eq_true, beq_iff_eq] at hslot
    have hfn := (Array.getElem?_eq_some_iff.mp hget).1
    have hinfoEq := (Array.getElem?_eq_some_iff.mp hget).2
    refine ⟨hfMap, hfn, ?_⟩
    dsimp only; rw [hinfoEq]
    exact ⟨hslot.1.1.1.1, hslot.1.1.1.2, hslot.1.1.2, hslot.1.2, hslot.2⟩

public theorem checkF64uMulCanonWith_slot {P : Prog} {fnMap : Array UInt32}
    (h : checkF64uMulCanonWith P fnMap = true) {k : Nat} (hk : k < 3) :
    ∃ (hfMap : k < fnMap.size) (hfn : (fnMap[k]'hfMap).toNat < P.fns.size),
      let cf := f64uMulCanonFns[k]'(by rw [f64uMulCanonFns_size]; exact hk)
      let info := P.fns[(fnMap[k]'hfMap).toNat]'hfn
      info.arity = cf.arity ∧ info.retCount = cf.retCount ∧ info.numSlots = cf.numSlots ∧
      info.codeLen.toNat = cf.code.size ∧
      checkCodeSegRelocCall P.code info.entry fnMap cf.code = true := by
  unfold checkF64uMulCanonWith at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : fnMap.size = 3 := h.1.1.1.1
  have hslot : checkCanonClosureSlot f64uMulCanonFns P fnMap k = true := by
    match k with
    | 0 => exact h.1.1.1.2
    | 1 => exact h.1.1.2
    | 2 => exact h.1.2
    | n + 3 => omega
  have hfMap : k < fnMap.size := by omega
  have hcfLt : k < f64uMulCanonFns.size := by rw [f64uMulCanonFns_size]; exact hk
  unfold checkCanonClosureSlot at hslot
  rw [Array.getElem?_eq_getElem hfMap, Array.getElem?_eq_getElem hcfLt] at hslot
  dsimp only at hslot
  cases hget : P.fns[(fnMap[k]'hfMap).toNat]? with
  | none => rw [hget] at hslot; cases hslot
  | some info =>
    rw [hget] at hslot
    simp only [Bool.and_eq_true, beq_iff_eq] at hslot
    have hfn := (Array.getElem?_eq_some_iff.mp hget).1
    have hinfoEq := (Array.getElem?_eq_some_iff.mp hget).2
    refine ⟨hfMap, hfn, ?_⟩
    dsimp only; rw [hinfoEq]
    exact ⟨hslot.1.1.1.1, hslot.1.1.1.2, hslot.1.1.2, hslot.1.2, hslot.2⟩

public theorem checkF64uAddCanonLegacy_sound {P : Prog} {fnIdx : Nat}
    (h : checkF64uAddCanonLegacy P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size) (fnMap : Array UInt32),
      fnIdx < 65536 ∧ fnMap.size = 4 ∧ fnMap[0]? = some (UInt32.ofNat fnIdx) ∧
      checkF64uAddCanonWith P fnMap = true ∧
      checkEntryArgsLive P fnIdx 2 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  unfold checkF64uAddCanonLegacy at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h65, hrest⟩ := h
  cases hf : P.fns[fnIdx]? with
  | none => rw [hf] at hrest; cases hrest
  | some info =>
    rw [hf] at hrest; dsimp only at hrest
    split at hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨h0, hwith⟩ := hrest
      have hfn : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hf).1
      have hinfoEq : P.fns[fnIdx]'hfn = info := (Array.getElem?_eq_some_iff.mp hf).2
      have htoNat : (UInt32.ofNat fnIdx).toNat = fnIdx := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hw2 := hwith
      unfold checkF64uAddCanonWith at hw2
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      have hsz : ((collectCallClosure P fnIdx).map UInt32.ofNat).size = 4 := hw2.1.1.1.1.1
      have htail := hw2.2
      rw [h0] at htail; dsimp only at htail; rw [htoNat, hf] at htail; dsimp only at htail
      simp only [Bool.and_eq_true] at htail
      exact ⟨hfn, _, h65, hsz, h0, hwith, htail.1, hinfoEq.symm ▸ htail.2⟩
    · cases hrest

public theorem checkF64uMulCanonLegacy_sound {P : Prog} {fnIdx : Nat}
    (h : checkF64uMulCanonLegacy P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size) (fnMap : Array UInt32),
      fnIdx < 65536 ∧ fnMap.size = 3 ∧ fnMap[0]? = some (UInt32.ofNat fnIdx) ∧
      checkF64uMulCanonWith P fnMap = true ∧
      checkEntryArgsLive P fnIdx 2 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  unfold checkF64uMulCanonLegacy at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h65, hrest⟩ := h
  cases hf : P.fns[fnIdx]? with
  | none => rw [hf] at hrest; cases hrest
  | some info =>
    rw [hf] at hrest; dsimp only at hrest
    split at hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨h0, hwith⟩ := hrest
      have hfn : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hf).1
      have hinfoEq : P.fns[fnIdx]'hfn = info := (Array.getElem?_eq_some_iff.mp hf).2
      have htoNat : (UInt32.ofNat fnIdx).toNat = fnIdx := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hw2 := hwith
      unfold checkF64uMulCanonWith at hw2
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      have hsz : ((collectCallClosure P fnIdx).map UInt32.ofNat).size = 3 := hw2.1.1.1.1
      have htail := hw2.2
      rw [h0] at htail; dsimp only at htail; rw [htoNat, hf] at htail; dsimp only at htail
      simp only [Bool.and_eq_true] at htail
      exact ⟨hfn, _, h65, hsz, h0, hwith, htail.1, hinfoEq.symm ▸ htail.2⟩
    · cases hrest

public theorem checkFloat64Canon_cases {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (h : checkFloat64Canon P fnIdx op = true) :
    checkFloat64CanonLegacy P fnIdx op = true ∨ checkFloat64CanonRB64 P fnIdx op = true := by
  cases op <;> exact Bool.or_eq_true _ _ |>.mp h

public theorem checkFloat64Canon_meta {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (h : checkFloat64Canon P fnIdx op = true) :
    ∃ (hfn : fnIdx < P.fns.size),
      fnIdx < 65536 ∧
      (P.fns[fnIdx]'hfn).arity = 2 ∧
      (P.fns[fnIdx]'hfn).retCount = 1 ∧
      0 < (P.fns[fnIdx]'hfn).codeLen.toNat ∧
      2 ≤ (P.fns[fnIdx]'hfn).numSlots.toNat ∧
      (P.fns[fnIdx]'hfn).numSlots.toNat ≤ 11 ∧
      checkEntryArgsLive P fnIdx 2 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  have toNat0 : ∀ (fnMap : Array UInt32) (hm0 : 0 < fnMap.size) (h65 : fnIdx < 65536),
      fnMap[0]? = some (UInt32.ofNat fnIdx) → (fnMap[0]'hm0).toNat = fnIdx := by
    intro fnMap hm0 h65 h0
    rw [Array.getElem?_eq_getElem hm0] at h0
    have e := Option.some.inj h0
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  cases op with
  | add =>
    rcases Bool.or_eq_true _ _ |>.mp h with hL | hR
    · obtain ⟨hfn, fnMap, h65, _, h0, hwith, hlive, huniq⟩ := checkF64uAddCanonLegacy_sound hL
      obtain ⟨hm0, hf0, hAr, hRc, hNs, hLen, _⟩ :=
        checkF64uAddCanonWith_slot hwith (k := 0) (by decide)
      have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by
        simp only [toNat0 fnMap hm0 h65 h0]
      rw [hEq] at hAr hRc hNs hLen
      exact ⟨hfn, h65, hAr, hRc, by rw [hLen]; decide, by rw [hNs]; decide,
        by rw [hNs]; decide, hlive, huniq⟩
    · obtain ⟨hfn, fnMap, h65, _, h0, hwith, hlive, huniq⟩ := checkF64uAddCanonRB64_sound hR
      obtain ⟨hm0, hf0, hAr, hRc, hNs, hLen, _⟩ :=
        checkF64uAddCanonWithRB64_slot hwith (k := 0) (by decide)
      have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by
        simp only [toNat0 fnMap hm0 h65 h0]
      rw [hEq] at hAr hRc hNs hLen
      exact ⟨hfn, h65, hAr, hRc, by rw [hLen]; decide, by rw [hNs]; decide,
        by rw [hNs]; decide, hlive, huniq⟩
  | mul =>
    rcases Bool.or_eq_true _ _ |>.mp h with hL | hR
    · obtain ⟨hfn, fnMap, h65, _, h0, hwith, hlive, huniq⟩ := checkF64uMulCanonLegacy_sound hL
      obtain ⟨hm0, hf0, hAr, hRc, hNs, hLen, _⟩ :=
        checkF64uMulCanonWith_slot hwith (k := 0) (by decide)
      have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by
        simp only [toNat0 fnMap hm0 h65 h0]
      rw [hEq] at hAr hRc hNs hLen
      exact ⟨hfn, h65, hAr, hRc, by rw [hLen]; decide, by rw [hNs]; decide,
        by rw [hNs]; decide, hlive, huniq⟩
    · obtain ⟨hfn, fnMap, h65, _, h0, hwith, hlive, huniq⟩ := checkF64uMulCanonRB64_sound hR
      obtain ⟨hm0, hf0, hAr, hRc, hNs, hLen, _⟩ :=
        checkF64uMulCanonWithRB64_slot hwith (k := 0) (by decide)
      have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by
        simp only [toNat0 fnMap hm0 h65 h0]
      rw [hEq] at hAr hRc hNs hLen
      exact ⟨hfn, h65, hAr, hRc, by rw [hLen]; decide, by rw [hNs]; decide,
        by rw [hNs]; decide, hlive, huniq⟩

end LeanQbe.T.FastInterp
