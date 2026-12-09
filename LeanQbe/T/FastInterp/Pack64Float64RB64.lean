/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.NatGcdKernel
public import LeanQbe.T.FastInterp.Pack64NatGcd

/-!
# RB64 Canonical Closure Recognizer for `Pack64Float64` (`LeanQbe.T.FastInterp.Pack64Float64RB64`)

M1-clean (0 proof imports, 0 `unsafe`, 0 `@[extern]`, 0 `partial`) relocation-invariant canonical
call-closure templates and validators for the production `QbeToRB64.compileModule ≫ RB64.lower ≫
slotAlloc ≫ fuse` output of pure-integer IEEE-754 `f64u_add` (`4`-fn closure) and `f64u_mul`
(`3`-fn closure).

Compared to legacy `FastInterp.compile`, the RB64 pipeline eliminates redundant post-comparison
`.trunc d d m64` instructions (`f64u_add`: `56 → 53` ops, `f64u_add_slow`: `44 → 43` ops,
`f64u_round_pack`: `66 → 65` ops, `f64u_mul`: `115 → 111` ops, `f64u_msb64`: `30` ops unchanged).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

@[expose] public section

/-! ## 1. Canonical 0-Based RB64 Call Closures for `f64u_add` & `f64u_mul` -/

/-- Canonical 0-based RB64 `f64u_msb64` (`30` ops, `5` slots; identical to legacy). -/
def f64uMsb64CanonRB64 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .lshrI 2 0 32, .cmpI 5 1 0 4294967296 0, .select 0 1 2 0, .movI 3 0, .movI 2 32,
    .select 1 1 2 3, .lshrI 4 0 16, .addI 3 1 16 m64, .cmpI 5 2 0 65536 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 8, .addI 3 1 8 m64, .cmpI 5 2 0 256 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 4, .addI 3 1 4 m64, .cmpI 5 2 0 16 0, .select 0 2 4 0,
    .select 1 2 3 1, .lshrI 4 0 2, .addI 3 1 2 m64, .cmpI 5 2 0 4 0, .select 4 2 4 0,
    .select 0 2 3 1, .cmpI 5 1 4 2 0, .addI 2 0 1 m64, .select 0 1 2 0, .ret 0
  ]

/-- Parameterized canonical RB64 `f64u_round_pack` calling `msbSlot` (`65` ops, `6` slots). -/
def f64uRoundPackCanonRB64 (msbSlot : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 1 0 63, .cmpI 5 2 1 72057594037927936 0, .jnz 2 16, .cmpI 2 2 1 36028797018963968 0,
    .jeqI 2 0 26, .cmpI 5 2 0 2 0, .jeqI 2 0 26, .call msbSlot 1 2, .movI 3 55, .subM 2 3 2 m64,
    .subI 3 0 1 m64, .cmp 2 4 2 3 0, .select 2 4 2 3, .shlM 1 1 2 64 m64, .subM 0 0 2 m64,
    .jmp 26, .call msbSlot 1 2, .subI 2 2 55 m64, .movI 3 1, .shlM 3 3 2 64 m64,
    .subI 3 3 1 m64, .and 3 1 3, .lshr 4 1 2 64, .cmpI 1 1 3 0 0, .or 1 4 1,
    .addM 0 0 2 m64, .jneI 0 1 40, .cmpI 2 2 1 36028797018963968 0, .jeqI 2 0 40, .andI 2 1 7,
    .lshrI 0 1 3, .cmpI 5 1 2 5 0, .jnz 1 36, .jneI 2 4 35, .jtst 0 1 36, .ret 0,
    .addI 0 0 1 m64, .jneI 0 4503599627370496 35, .movI 0 4503599627370496, .ret 0,
    .cmpI 5 2 0 2047 0, .jnz 2 61, .andI 2 1 7, .lshrI 1 1 3, .cmpI 5 3 2 5 0, .jnz 3 52,
    .jneI 2 4 48, .jtst 1 1 52, .shlI 0 0 52 m64, .andI 1 1 4503599627370495, .or 0 0 1, .ret 0,
    .addI 1 1 1 m64, .cmpI 5 2 1 9007199254740992 0, .jeqI 2 0 48, .lshrI 1 1 1, .addI 0 0 1 m64,
    .cmpI 5 2 0 2047 0, .jeqI 2 0 48, .movI 5 9218868437227405312, .ret 5,
    .movI 5 9218868437227405312, .ret 5, .movI 0 0, .ret 0
  ]

/-- Canonical 0-based RB64 `f64u_add_slow` (`43` ops, `8` slots, calls `round_pack` at `2`). -/
def f64uAddSlowCanonRB64 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 42, .jeqI 1 0 41, .cmp 2 3 0 1 0, .select 2 3 1 0, .select 3 3 0 1, .lshrI 1 2 52,
    .cmpI 5 0 1 2047 0, .jnz 0 40, .andI 0 2 4503599627370495, .shlI 5 0 3 m64,
    .orI 0 0 4503599627370496, .shlI 0 0 3 m64, .cmpI 0 4 1 0 0, .select 5 4 5 0,
    .andI 0 3 4503599627370495, .shlI 0 0 3 m64, .movI 7 1, .select 1 4 7 1, .subI 3 1 1 m64,
    .cmpI 5 6 3 57 0, .jnz 6 39, .jeqI 3 0 28, .shlM 2 7 3 64 m64, .subI 2 2 1 m64, .and 2 0 2,
    .lshr 3 0 3 64, .cmpI 1 0 2 0 0, .or 0 3 0, .addM 2 5 0 m64, .jnz 4 32,
    .call 2 1 0, .ret 0, .cmpI 5 0 2 36028797018963968 0, .jnz 0 36, .lshrI 0 2 3, .ret 0,
    .movI 1 1, .call 2 1 0, .ret 0, .ret 2, .ret 2, .ret 0, .ret 1
  ]

/-- Canonical 0-based RB64 `f64u_add` (`53` ops, `5` slots, calls `add_slow` at `1`). -/
def f64uAddCanon0RB64 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .cmp 5 3 0 1 0, .select 2 3 0 1, .select 3 3 1 0, .lshrI 0 2 52, .lshrI 1 3 52, .jeqI 1 0 51,
    .cmpI 5 4 0 2047 0, .jnz 4 49, .subM 1 0 1 m64, .cmpI 5 4 1 57 0, .jnz 4 48,
    .andI 2 2 4503599627370495, .orI 2 2 4503599627370496, .shlI 4 2 3 m64,
    .andI 2 3 4503599627370495, .orI 2 2 4503599627370496, .shlI 2 2 3 m64, .movI 3 1,
    .shlM 3 3 1 64 m64, .subI 3 3 1 m64, .and 3 2 3, .lshr 2 2 1 64, .cmpI 1 1 3 0 0,
    .or 1 2 1, .addM 1 4 1 m64, .lshrI 2 1 1, .andI 3 1 1, .or 3 2 3,
    .addI 4 0 1 m64, .cmpI 5 2 1 72057594037927936 0, .select 3 2 3 1, .select 2 2 4 0,
    .lshrI 1 3 3, .andI 0 3 7, .andI 3 1 1, .addM 0 0 3 m64, .cmpI 5 0 0 5 0,
    .addM 1 1 0 m64, .cmpI 5 0 1 9007199254740992 0, .lshr 1 1 0 64,
    .addM 0 2 0 m64, .shlI 2 0 52 m64, .andI 1 1 4503599627370495, .or 1 2 1, .cmpI 5 0 0 2047 0,
    .movI 2 9218868437227405312, .select 0 0 2 1, .ret 0, .ret 2, .call 1 2 0, .ret 0,
    .call 1 2 0, .ret 0
  ]

/-- Canonical 0-based RB64 `f64u_mul` (`111` ops, `11` slots, calls `msb64` at `1`,
`round_pack` at `2`). -/
def f64uMulCanon0RB64 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 109, .jeqI 1 0 107, .lshrI 6 0 52, .lshrI 3 1 52, .cmpI 5 2 6 2047 0, .jnz 2 105,
    .cmpI 5 2 3 2047 0, .jnz 2 103, .andI 0 0 4503599627370495, .orI 2 0 4503599627370496,
    .cmpI 0 5 6 0 0, .select 2 5 0 2, .andI 0 1 4503599627370495, .orI 1 0 4503599627370496,
    .cmpI 0 4 3 0 0, .select 1 4 0 1, .movI 7 1, .select 0 5 7 6, .select 3 4 7 3,
    .addM 0 0 3 m64, .jeqI 5 0 27, .call 1 2 3, .movI 8 52, .subM 3 8 3 m64, .shlM 2 2 3 64 m64,
    .juge 3 0 82, .subM 0 0 3 m64, .jeqI 4 0 34, .call 1 1 3, .movI 8 52, .subM 3 8 3 m64,
    .shlM 1 1 3 64 m64, .juge 3 0 84, .subM 0 0 3 m64, .lshrI 3 2 26, .andI 4 2 67108863,
    .lshrI 2 1 26, .andI 5 1 67108863, .mulM 1 4 5 m64, .mulM 4 4 2 m64, .mulM 5 3 5 m64,
    .mulM 3 3 2 m64, .addM 2 4 5 m64, .lshrI 4 1 26, .addM 2 2 4 m64, .andI 1 1 67108863,
    .cmpI 1 1 1 0 0, .shlI 3 3 3 m64, .lshrI 4 2 23, .addM 3 3 4 m64,
    .andI 2 2 8388607, .cmpI 1 2 2 0 0, .select 1 2 7 1, .or 1 3 1, .lshrI 2 1 1, .andI 3 1 1,
    .or 4 2 3, .addI 2 0 1 m64, .cmpI 5 3 1 72057594037927936 0, .select 2 3 2 0,
    .select 0 3 4 1, .cmpI 2 1 2 1024 0, .jnz 1 88, .subI 1 2 1023 m64, .cmpI 5 2 1 2047 0,
    .jnz 2 86, .lshrI 2 0 3, .andI 0 0 7, .andI 3 2 1, .addM 0 0 3 m64, .cmpI 5 0 0 5 0,
    .addM 2 2 0 m64, .cmpI 5 0 2 9007199254740992 0, .lshr 2 2 0 64,
    .addM 0 1 0 m64, .shlI 1 0 52 m64, .andI 2 2 4503599627370495, .or 1 1 2,
    .cmpI 5 0 0 2047 0, .movI 9 9218868437227405312, .select 0 0 9 1, .ret 0, .movI 10 0,
    .ret 10, .movI 10 0, .ret 10, .movI 9 9218868437227405312, .ret 9, .movI 1 1024,
    .subM 1 1 2 m64, .cmpI 5 2 1 57 0, .jnz 2 101, .shlM 2 7 1 64 m64, .subI 2 2 1 m64,
    .and 2 0 2, .lshr 1 0 1 64, .cmpI 1 0 2 0 0, .or 1 1 0, .movI 0 1,
    .call 2 0 0, .ret 0, .movI 10 0, .ret 10, .movI 9 9218868437227405312, .ret 9,
    .movI 9 9218868437227405312, .ret 9, .movI 10 0, .ret 10, .movI 10 0, .ret 10
  ]

/-- Full 4-function canonical RB64 call closure for `f64u_add`. -/
def f64uAddCanonFnsRB64 : Array CanonClosureFn := #[
  ⟨2, 1, 5, f64uAddCanon0RB64⟩,
  ⟨2, 1, 8, f64uAddSlowCanonRB64⟩,
  ⟨2, 1, 6, f64uRoundPackCanonRB64 3⟩,
  ⟨1, 1, 5, f64uMsb64CanonRB64⟩
]

/-- Full 3-function canonical RB64 call closure for `f64u_mul`. -/
def f64uMulCanonFnsRB64 : Array CanonClosureFn := #[
  ⟨2, 1, 11, f64uMulCanon0RB64⟩,
  ⟨1, 1, 5, f64uMsb64CanonRB64⟩,
  ⟨2, 1, 6, f64uRoundPackCanonRB64 1⟩
]

/-! ## 2. Relocation-Invariant RB64 Structural Validators -/

/-- Decidable check that `fnMap[k]` matches canonical closure array `canonFns[k]`. -/
def checkCanonClosureSlotRB64 (canonFns : Array CanonClosureFn) (P : Prog) (fnMap : Array UInt32)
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

/-- Check `0 ≤ k < 4` RB64 closure match for `f64u_add` plus root entry liveness and uniqueness. -/
def checkF64uAddCanonWithRB64 (P : Prog) (fnMap : Array UInt32) : Bool :=
  fnMap.size == 4 &&
  checkCanonClosureSlotRB64 f64uAddCanonFnsRB64 P fnMap 0 &&
  checkCanonClosureSlotRB64 f64uAddCanonFnsRB64 P fnMap 1 &&
  checkCanonClosureSlotRB64 f64uAddCanonFnsRB64 P fnMap 2 &&
  checkCanonClosureSlotRB64 f64uAddCanonFnsRB64 P fnMap 3 &&
  match fnMap[0]? with
  | none => false
  | some rootIdx =>
    match P.fns[rootIdx.toNat]? with
    | none => false
    | some info =>
      checkEntryArgsLive P rootIdx.toNat 2 &&
      checkFnEntryUnique P rootIdx.toNat info.entry.toNat

/-- Check `0 ≤ k < 3` RB64 closure match for `f64u_mul` plus root entry liveness and uniqueness. -/
def checkF64uMulCanonWithRB64 (P : Prog) (fnMap : Array UInt32) : Bool :=
  fnMap.size == 3 &&
  checkCanonClosureSlotRB64 f64uMulCanonFnsRB64 P fnMap 0 &&
  checkCanonClosureSlotRB64 f64uMulCanonFnsRB64 P fnMap 1 &&
  checkCanonClosureSlotRB64 f64uMulCanonFnsRB64 P fnMap 2 &&
  match fnMap[0]? with
  | none => false
  | some rootIdx =>
    match P.fns[rootIdx.toNat]? with
    | none => false
    | some info =>
      checkEntryArgsLive P rootIdx.toNat 2 &&
      checkFnEntryUnique P rootIdx.toNat info.entry.toNat

/-- Decidable relocation-invariant RB64 validator for `f64u_add` at arbitrary `fnIdx`. -/
def checkF64uAddCanonRB64 (P : Prog) (fnIdx : Nat) : Bool :=
  decide (fnIdx < 65536) &&
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    if info.arity == 2 && info.retCount == 1 &&
        info.numSlots == 5 && info.codeLen == 53 then
      let fnMap := (collectCallClosure P fnIdx).map UInt32.ofNat
      (fnMap[0]? == some (UInt32.ofNat fnIdx)) &&
      checkF64uAddCanonWithRB64 P fnMap
    else false

/-- Decidable relocation-invariant RB64 validator for `f64u_mul` at arbitrary `fnIdx`. -/
def checkF64uMulCanonRB64 (P : Prog) (fnIdx : Nat) : Bool :=
  decide (fnIdx < 65536) &&
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    if info.arity == 2 && info.retCount == 1 &&
        info.numSlots == 11 && info.codeLen == 111 then
      let fnMap := (collectCallClosure P fnIdx).map UInt32.ofNat
      (fnMap[0]? == some (UInt32.ofNat fnIdx)) &&
      checkF64uMulCanonWithRB64 P fnMap
    else false

end

public theorem f64uAddCanonFnsRB64_size : f64uAddCanonFnsRB64.size = 4 := rfl
public theorem f64uMulCanonFnsRB64_size : f64uMulCanonFnsRB64.size = 3 := rfl

public theorem checkF64uAddCanonWithRB64_slot {P : Prog} {fnMap : Array UInt32}
    (h : checkF64uAddCanonWithRB64 P fnMap = true) {k : Nat} (hk : k < 4) :
    ∃ (hfMap : k < fnMap.size) (hfn : (fnMap[k]'hfMap).toNat < P.fns.size),
      let cf := f64uAddCanonFnsRB64[k]'(by rw [f64uAddCanonFnsRB64_size]; exact hk)
      let info := P.fns[(fnMap[k]'hfMap).toNat]'hfn
      info.arity = cf.arity ∧ info.retCount = cf.retCount ∧ info.numSlots = cf.numSlots ∧
      info.codeLen.toNat = cf.code.size ∧
      checkCodeSegRelocCall P.code info.entry fnMap cf.code = true := by
  unfold checkF64uAddCanonWithRB64 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : fnMap.size = 4 := h.1.1.1.1.1
  have hslot : checkCanonClosureSlotRB64 f64uAddCanonFnsRB64 P fnMap k = true := by
    match k with
    | 0 => exact h.1.1.1.1.2
    | 1 => exact h.1.1.1.2
    | 2 => exact h.1.1.2
    | 3 => exact h.1.2
    | n + 4 => omega
  have hfMap : k < fnMap.size := by omega
  have hcfLt : k < f64uAddCanonFnsRB64.size := by rw [f64uAddCanonFnsRB64_size]; exact hk
  unfold checkCanonClosureSlotRB64 at hslot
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

public theorem checkF64uMulCanonWithRB64_slot {P : Prog} {fnMap : Array UInt32}
    (h : checkF64uMulCanonWithRB64 P fnMap = true) {k : Nat} (hk : k < 3) :
    ∃ (hfMap : k < fnMap.size) (hfn : (fnMap[k]'hfMap).toNat < P.fns.size),
      let cf := f64uMulCanonFnsRB64[k]'(by rw [f64uMulCanonFnsRB64_size]; exact hk)
      let info := P.fns[(fnMap[k]'hfMap).toNat]'hfn
      info.arity = cf.arity ∧ info.retCount = cf.retCount ∧ info.numSlots = cf.numSlots ∧
      info.codeLen.toNat = cf.code.size ∧
      checkCodeSegRelocCall P.code info.entry fnMap cf.code = true := by
  unfold checkF64uMulCanonWithRB64 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : fnMap.size = 3 := h.1.1.1.1
  have hslot : checkCanonClosureSlotRB64 f64uMulCanonFnsRB64 P fnMap k = true := by
    match k with
    | 0 => exact h.1.1.1.2
    | 1 => exact h.1.1.2
    | 2 => exact h.1.2
    | n + 3 => omega
  have hfMap : k < fnMap.size := by omega
  have hcfLt : k < f64uMulCanonFnsRB64.size := by rw [f64uMulCanonFnsRB64_size]; exact hk
  unfold checkCanonClosureSlotRB64 at hslot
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

public theorem checkF64uAddCanonRB64_sound {P : Prog} {fnIdx : Nat}
    (h : checkF64uAddCanonRB64 P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size) (fnMap : Array UInt32),
      fnIdx < 65536 ∧ fnMap.size = 4 ∧ fnMap[0]? = some (UInt32.ofNat fnIdx) ∧
      checkF64uAddCanonWithRB64 P fnMap = true ∧
      checkEntryArgsLive P fnIdx 2 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  unfold checkF64uAddCanonRB64 at h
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
      unfold checkF64uAddCanonWithRB64 at hw2
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      have hsz : ((collectCallClosure P fnIdx).map UInt32.ofNat).size = 4 := hw2.1.1.1.1.1
      have htail := hw2.2
      rw [h0] at htail; dsimp only at htail; rw [htoNat, hf] at htail; dsimp only at htail
      simp only [Bool.and_eq_true] at htail
      exact ⟨hfn, _, h65, hsz, h0, hwith, htail.1, hinfoEq.symm ▸ htail.2⟩
    · cases hrest

public theorem checkF64uMulCanonRB64_sound {P : Prog} {fnIdx : Nat}
    (h : checkF64uMulCanonRB64 P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size) (fnMap : Array UInt32),
      fnIdx < 65536 ∧ fnMap.size = 3 ∧ fnMap[0]? = some (UInt32.ofNat fnIdx) ∧
      checkF64uMulCanonWithRB64 P fnMap = true ∧
      checkEntryArgsLive P fnIdx 2 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  unfold checkF64uMulCanonRB64 at h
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
      unfold checkF64uMulCanonWithRB64 at hw2
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      have hsz : ((collectCallClosure P fnIdx).map UInt32.ofNat).size = 3 := hw2.1.1.1.1
      have htail := hw2.2
      rw [h0] at htail; dsimp only at htail; rw [htoNat, hf] at htail; dsimp only at htail
      simp only [Bool.and_eq_true] at htail
      exact ⟨hfn, _, h65, hsz, h0, hwith, htail.1, hinfoEq.symm ▸ htail.2⟩
    · cases hrest

end LeanQbe.T.FastInterp
