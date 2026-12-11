/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileWf
public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemBridge
public import LeanQbe.T.Native.Portable

/-!
# Verified End-to-End AeneasBelt `MiniRust` Examples (`MiniRustSpec.Examples`)

Arch-free (`0` x86-64 / AArch64 imports, `<= std3`, `0` sorry, `0` axiom) end-to-end
examples written directly in the **verbatim AeneasBelt `MiniRust.Function` / `Program` AST**
(`Upstream.All`), verified against **unmodified `MiniRust.Machine.step` & `MiniRust.Machine.new`**
(`AeneasMachineCallWp`, `Specr.SafeStepsIO`, and `MiniRust.Machine.SafeProgram`), and compiled
via `compileFunc_sound_aeneas` and `compileFunc_sound_safeStepsIO_u64_bin`:

1. **`mrSpecGcdFn`**: minimal 4-local Euclidean `gcd(a, b: u64) -> u64` (`Switch` on `b : u64`).
2. **`aeneasGcdFn`**: **verbatim Charon-lowered 7-local `gcdFn`** from
   `minirust-lean/Proofs/LLBC/Tactics.lean:3464-3500` (`u64`, `bool`, `unitTy`, `u8` `Transmute`,
   `Switch`, `Intrinsic .Assume` writing `unitValue`, `Rem`, `Validate`, and live `ln4` torn down
   at `Return` by `teardownLocalsLang`), verified end-to-end through **both**
   `compileFunc_sound_aeneas` (`aeneasGcd_callWp`) and `compileFunc_sound_safeStepsIO_u64_bin`
   (`aeneasGcd_safeStepsIO`), and packaged as `aeneasGcdUnit` / `aeneasGcdProc` for `qbe_realize`
   on Kraken x86-64 and AArch64 `byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec.Examples

open Specr MiniRust
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Frontend.MiniRustSpec

@[expose] public section

/-! ## 1. Shared Local/Block Names & Types -/

def ln0 : LocalName := ⟨⟨0⟩⟩
def ln1 : LocalName := ⟨⟨1⟩⟩
def ln2 : LocalName := ⟨⟨2⟩⟩
def ln3 : LocalName := ⟨⟨3⟩⟩
def ln4 : LocalName := ⟨⟨4⟩⟩
def ln5 : LocalName := ⟨⟨5⟩⟩
def ln6 : LocalName := ⟨⟨6⟩⟩

def bb0 : BbName := ⟨⟨0⟩⟩
def bb1 : BbName := ⟨⟨1⟩⟩
def bb2 : BbName := ⟨⟨2⟩⟩
def bb3 : BbName := ⟨⟨3⟩⟩
def bb4 : BbName := ⟨⟨4⟩⟩

def u64Ty : MiniRust.Ty := .Int u64IntTy

/-! ## 2. Example A: `mrSpecGcdFn` (Direct Integer `Switch` Euclidean `gcd`) -/

/-- Minimal Euclidean `gcd(a, b: u64) -> u64` in upstream `MiniRust.Function` AST. -/
def mrSpecGcdFn : MiniRust.Function where
  locals := ⟨[(ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, u64Ty)]⟩
  args := [ln1, ln2]
  ret := ln0
  calling_convention := .Rust
  blocks := ⟨[
    (bb0, {
      statements := [.Validate (.Local ln1) true]
      terminator := .Switch (.Load (.Local ln2)) ⟨[(0, bb2)]⟩ bb1
      kind := .Regular
    }),
    (bb1, {
      statements := [
        .StorageLive ln3,
        .Assign (.Local ln3)
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
        .Assign (.Local ln1) (.Load (.Local ln2)),
        .Assign (.Local ln2) (.Load (.Local ln3)),
        .StorageDead ln3
      ]
      terminator := .Goto bb0
      kind := .Regular
    }),
    (bb2, {
      statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
      terminator := .Return
      kind := .Regular
    })
  ]⟩
  start := bb0
  implicit_writes := false

def mrSpecGcdParsed : ParsedFn where
  sym := "mr_spec_gcd"
  fn := mrSpecGcdFn
  localEntries := [(ln0, STy.u64), (ln1, STy.u64), (ln2, STy.u64), (ln3, STy.u64)]
  argIdxs := [(1, STy.u64), (2, STy.u64)]
  retIdx := 0
  retSTy := STy.u64
  bbEntries := mrSpecGcdFn.blocks.entries
  startBbIdx := 0

def mrSpecGcdQbeFn : Fn := compileParsedFn [] mrSpecGcdParsed
def mrSpecGcdMod : Module := { fns := [mrSpecGcdQbeFn] }

def mrSpecGcdEnv : Env
  | "mr_spec_gcd", [.bits 64, .bits 64], [.bits 64] => fun (a, b, ()) m Q _ =>
      Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m
  | _, _, _ => fun _ _ _ _ => False

/-! ## 3. Example B: `aeneasGcdFn` (Verbatim Charon `gcdFn` from `minirust-lean`) -/

/-- **Verbatim Charon-shaped `gcd(a: u64, b: u64) -> u64`** from
`minirust-lean/Proofs/LLBC/Tactics.lean:3464-3500`:
exercises 7 locals (`u64`, `bool`, `MiniRust.unitTy`), entry `Validate`, live temp `ln4` across
`Return`, `Transmute(bool -> u8)` inside `Switch`, symbolic `Intrinsic .Assume` writing
`unitValue` to `ln6`, `Rem`, and `StorageLive`/`StorageDead`. Blocks are inserted in the literal
`[bb0, bb1, bb2, bb4, bb3]` order of `Tactics.lean:3470-3499` into canonical sorted `SpecMap`. -/
def aeneasGcdFn : MiniRust.Function where
  locals := ⟨[
    (ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, u64Ty),
    (ln4, u64Ty), (ln5, .Bool), (ln6, MiniRust.unitTy)
  ]⟩
  args := [ln1, ln2]
  ret := ln0
  calling_convention := .Rust
  blocks := ([
    (bb0, {
      statements := [
        .Validate (.Local ln1) true,
        .Validate (.Local ln2) true,
        .StorageLive ln4,
        .Assign (.Local ln4) (.Constant (.Int 0) u64Ty)
      ]
      terminator := .Goto bb1
      kind := .Regular
    }),
    (bb1, {
      statements := []
      terminator := .Switch
        (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
        ⟨[(0, bb3), (1, bb2)]⟩ bb3
      kind := .Regular
    }),
    (bb2, {
      statements := [
        .StorageLive ln5,
        .Assign (.Local ln5)
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
        .StorageLive ln6
      ]
      terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4)
      kind := .Regular
    }),
    (bb4, {
      statements := [
        .StorageDead ln6,
        .StorageDead ln5,
        .StorageLive ln3,
        .Assign (.Local ln3)
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
        .Assign (.Local ln1) (.Load (.Local ln2)),
        .Assign (.Local ln2) (.Load (.Local ln3)),
        .StorageDead ln3
      ]
      terminator := .Goto bb1
      kind := .Regular
    }),
    (bb3, {
      statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
      terminator := .Return
      kind := .Regular
    })
  ] : List (BbName × BasicBlock)).foldl (fun m (k, v) => m.insertOnly k v) SpecMap.empty
  start := bb0
  implicit_writes := false

def aeneasGcdParsed : ParsedFn where
  sym := "aeneas_gcd"
  fn := aeneasGcdFn
  localEntries := [
    (ln0, STy.u64), (ln1, STy.u64), (ln2, STy.u64), (ln3, STy.u64),
    (ln4, STy.u64), (ln5, .bool), (ln6, .unit)
  ]
  argIdxs := [(1, STy.u64), (2, STy.u64)]
  retIdx := 0
  retSTy := STy.u64
  bbEntries := aeneasGcdFn.blocks.entries
  startBbIdx := 0

def aeneasGcdQbeFn : Fn := compileParsedFn [] aeneasGcdParsed
def aeneasGcdMod : Module := { fns := [aeneasGcdQbeFn] }

def aeneasGcdEnv : Env
  | "aeneas_gcd", [.bits 64, .bits 64], [.bits 64] => fun (a, b, ()) m Q _ =>
      Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 4. Shared Helpers & `mrSpecGcdFn` AeneasBelt + QBE Soundness Proofs -/

public section

private theorem u64_canRepresent_nat {n : Nat} (h : n < 2 ^ 64) :
    u64IntTy.canRepresent (Int.ofNat n) = true :=
  canRepresent_ofNat_unsigned u64IntTy rfl validSize8 h

private theorem hu64_beq_self : (u64Ty == u64Ty) = true := by
  show MiniRust.Ty.beq u64Ty u64Ty = true
  unfold u64Ty MiniRust.Ty.beq; rfl

private theorem hbool_beq_self : (MiniRust.Ty.Bool == MiniRust.Ty.Bool) = true := by
  show MiniRust.Ty.beq .Bool .Bool = true
  unfold MiniRust.Ty.beq; rfl

private theorem hunit_beq_self : (MiniRust.unitTy == MiniRust.unitTy) = true := by
  show MiniRust.Ty.beq MiniRust.unitTy MiniRust.unitTy = true
  unfold MiniRust.unitTy MiniRust.Ty.beq MiniRust.Ty.beqFields MiniRust.Ty.beqOpt; rfl

private theorem hu64_bne_self : (u64Ty != u64Ty) = false := by
  simpa [bne] using hu64_beq_self

private theorem hbool_bne_self : (MiniRust.Ty.Bool != MiniRust.Ty.Bool) = false := by
  simpa [bne] using hbool_beq_self

private theorem hu64_beq_unit : (u64Ty == MiniRust.unitTy) = false := by
  show MiniRust.Ty.beq u64Ty MiniRust.unitTy = false
  unfold u64Ty MiniRust.unitTy MiniRust.Ty.beq; rfl

private theorem hbool_beq_unit : (MiniRust.Ty.Bool == MiniRust.unitTy) = false := by
  show MiniRust.Ty.beq .Bool MiniRust.unitTy = false
  unfold MiniRust.unitTy MiniRust.Ty.beq; rfl

private theorem hinit_u64 : initLocalVal u64Ty = none := by
  unfold initLocalVal; rw [hu64_beq_unit]; rfl

private theorem hinit_bool : initLocalVal .Bool = none := by
  unfold initLocalVal; rw [hbool_beq_unit]; rfl

private theorem hinit_unit : initLocalVal MiniRust.unitTy = some MiniRust.unitValue := by
  unfold initLocalVal; rw [hunit_beq_self]; rfl

private theorem hassume_ln6_unit :
    (aeneasGcdFn.locals.get ln6 == some MiniRust.unitTy) = true := by
  have hget : aeneasGcdFn.locals.get ln6 = some MiniRust.unitTy := rfl
  rw [hget]
  change (MiniRust.unitTy == MiniRust.unitTy) = true
  exact hunit_beq_self

private theorem u32_compare_eq_imp {a b : UInt32} (h : (compare a b == .eq) = true) :
    b = a := by
  have heq : compare a b = .eq := beq_iff_eq.mp h
  simp only [compare, compareOfLessAndEq] at heq
  split at heq
  · cases heq
  · split at heq
    · rename_i he; exact he.symm
    · cases heq

private theorem bbName_compare_eq_imp {a b : BbName} (h : (compare a b == .eq) = true) :
    b = a := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  have hr : (compare r1 r2 == .eq) = true := h
  cases u32_compare_eq_imp hr; rfl

private theorem localName_compare_eq_imp {a b : LocalName} (h : (compare a b == .eq) = true) :
    b = a := by
  rcases a with ⟨⟨r1⟩⟩; rcases b with ⟨⟨r2⟩⟩
  have hr : (compare r1 r2 == .eq) = true := h
  cases u32_compare_eq_imp hr; rfl

private theorem pairwise_lnNat_of_decide :
    ∀ (xs : List LocalName),
      decide (List.Pairwise (fun a b => lnNat a < lnNat b) xs) = true →
      List.Pairwise (fun a b => lnNat a < lnNat b) xs :=
  fun _ h => of_decide_eq_true h

private theorem u64_rem_eval {a b : Nat} (ha : a < 2 ^ 64) (hb0 : b ≠ 0) :
    evalPureIntBinOp .Rem u64IntTy (Int.ofNat a) (Int.ofNat b) =
      some (Int.ofNat (a % b)) := by
  unfold evalPureIntBinOp
  have hbne : (Int.ofNat b == 0) = false :=
    Bool.eq_false_iff.mpr fun h => hb0 (Int.ofNat.inj (beq_iff_eq.mp h))
  have hdivRep : u64IntTy.canRepresent (SpecInt.tdiv (Int.ofNat a) (Int.ofNat b)) = true := by
    have htdiv : SpecInt.tdiv (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a / b) := rfl
    rw [htdiv]
    exact u64_canRepresent_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  have htmod : SpecInt.tmod (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a % b) := rfl
  have hremRep : u64IntTy.canRepresent (Int.ofNat (a % b)) = true :=
    u64_canRepresent_nat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)
  simp only [hbne, Bool.false_eq_true, ↓reduceIte, hdivRep, htmod]
  congr 1
  unfold IntType.canRepresent SpecInt.inBounds at hremRep
  unfold IntType.bringInBounds
  simp only [Bool.and_eq_true, beq_iff_eq] at hremRep
  exact hremRep.2.symm

private theorem u64_pair_valsRel (a b : BitVec 64) :
    ValsRel [STy.u64, STy.u64] [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)]
      (a, b, ()) := by
  refine ⟨⟨u64_canRepresent_nat a.isLt, ?_⟩, ⟨u64_canRepresent_nat b.isLt, ?_⟩, trivial⟩
  · rw [intToBitVec_ofNat_unsigned u64IntTy a.isLt]; simp [u64IntTy, Size.fromBytesConst]
  · rw [intToBitVec_ofNat_unsigned u64IntTy b.isLt]; simp [u64IntTy, Size.fromBytesConst]

theorem mrSpecGcd_parseFn :
    parseFn "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdParsed := rfl

theorem mrSpecGcd_compileFunc :
    compileFunc [] "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdQbeFn := rfl

theorem mrSpecGcd_loop_regSafe (mm : BasicMem X86_64) :
    ∀ (b a : Nat), a < 2 ^ 64 → b < 2 ^ 64 →
      RegSafeExec (FnSpecEnv.empty X86_64) mrSpecGcdFn
        (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
        (fun _ => False)
        ⟨bb0, 0,
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b)))]⟩,
          mm⟩ := by
  intro b
  refine Nat.strongRecOn (motive := fun b => ∀ a, a < 2 ^ 64 → b < 2 ^ 64 →
    RegSafeExec (FnSpecEnv.empty X86_64) mrSpecGcdFn
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
      (fun _ => False)
      ⟨bb0, 0,
        ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b)))]⟩,
        mm⟩) b fun b ih a ha hb => ?_
  have h0 : regStep mrSpecGcdFn
      ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
        (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ =
      .next ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
        (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ := rfl
  apply RegSafeExec.step_intro; rw [h0]; dsimp only
  by_cases hb0 : b = 0
  · subst hb0
    have h1 : regStep mrSpecGcdFn
        ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ =
        .next ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ := rfl
    have h2 : regStep mrSpecGcdFn
        ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ =
        .next ⟨bb2, 1, ⟨[(ln0, some (.Int (Int.ofNat a))),
          (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h3 : regStep mrSpecGcdFn
        ⟨bb2, 1, ⟨[(ln0, some (.Int (Int.ofNat a))),
          (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ =
        .returned (.Int (Int.ofNat a)) mm := rfl
    apply RegSafeExec.step_intro; rw [h1]; dsimp only
    apply RegSafeExec.step_intro; rw [h2]; dsimp only
    apply RegSafeExec.step_intro; rw [h3]; dsimp only
    exact ⟨by simp, rfl⟩
  · have hcmp0 : (compare (0 : Int) (Int.ofNat b) == .eq) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have heq : compare (0 : Int) (Int.ofNat b) = .eq := beq_iff_eq.mp h
      simp only [compare, compareOfLessAndEq] at heq
      split at heq
      · cases heq
      · split at heq
        · rename_i he; exact hb0 (Int.ofNat.inj he.symm)
        · cases heq
    have h1 : regStep mrSpecGcdFn
        ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ =
        .next ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ := by
      have htgt : ((SpecMap.mk [(0, bb2)]).get (Int.ofNat b)).getD bb1 = bb1 := by
        unfold SpecMap.get; simp only [List.find?, hcmp0]; rfl
      change (let target := ((SpecMap.mk [(0, bb2)]).get (Int.ofNat b)).getD bb1
        if (mrSpecGcdFn.blocks.get target).isSome then
          RegOutcome.next ⟨target, 0, _, mm⟩
        else .ub) = _
      dsimp only; rw [htgt]; rfl
    have h2 : regStep mrSpecGcdFn
        ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ =
        .next ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change RegOutcome.next ⟨bb1, 1,
        (_ : SpecMap _ _).insertOnly ln3 (initLocalVal u64Ty), mm⟩ = _
      rw [hinit_u64]; rfl
    have hremOk := u64_rem_eval ha hb0
    have h3 : regStep mrSpecGcdFn
        ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩, mm⟩ =
        .next ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := by
      have hEval : regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))) =
          some ⟨.Int (Int.ofNat (a % b)), u64Ty⟩ := by
        have htyEq : (u64IntTy == u64IntTy) = true := by decide
        unfold regEvalVal
        change (if u64IntTy == u64IntTy then
          do let res ← evalPureIntBinOp .Rem u64IntTy (Int.ofNat a) (Int.ofNat b)
             some (TypedValue.mk (.Int res) u64Ty)
          else none) = _
        rw [htyEq, hremOk]; rfl
      unfold regStep
      change (match (do
        let tv ← regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2)))
        if tv.ty != u64Ty then none
        else some (RegFrameState.mk bb1 2 ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, some tv.val)]⟩ mm)) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hEval]; dsimp only [Bind.bind, Option.bind]; rw [hu64_bne_self]; rfl
    have h4 : regStep mrSpecGcdFn
        ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h5 : regStep mrSpecGcdFn
        ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h6 : regStep mrSpecGcdFn
        ⟨bb1, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    have h7 : regStep mrSpecGcdFn
        ⟨bb1, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    apply RegSafeExec.step_intro; rw [h1]; dsimp only
    apply RegSafeExec.step_intro; rw [h2]; dsimp only
    apply RegSafeExec.step_intro; rw [h3]; dsimp only
    apply RegSafeExec.step_intro; rw [h4]; dsimp only
    apply RegSafeExec.step_intro; rw [h5]; dsimp only
    apply RegSafeExec.step_intro; rw [h6]; dsimp only
    apply RegSafeExec.step_intro; rw [h7]; dsimp only
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    have hgcdEq : Nat.gcd b (a % b) = Nat.gcd a b := by
      rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
    simpa only [hgcdEq] using ih (a % b) hlt b hb (Nat.lt_trans hlt hb)

theorem mrSpecGcd_regWp (a b : UInt64) (mm : BasicMem X86_64) :
    RegFuncWp (FnSpecEnv.empty X86_64) mrSpecGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)) ∧ m' = mm)
      (fun _ => False) := by
  unfold RegFuncWp
  have hInit : initRegFrame mrSpecGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm =
      ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ := by
    unfold initRegFrame
    change RegFrameState.mk bb0 0
      (((SpecMap.empty.insertOnly ln0 (initLocalVal u64Ty)).insertOnly ln1 _).insertOnly ln2 _)
      mm = _
    rw [hinit_u64]; rfl
  rw [hInit]
  exact mrSpecGcd_loop_regSafe mm b.toNat a.toNat a.toBitVec.isLt b.toBitVec.isLt

theorem mrSpecGcd_coreFnOk : CoreFnOk mrSpecGcdParsed := by
  refine ⟨?_, ?_, ?_⟩
  · intro nm ty hget
    dsimp only [mrSpecGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : mrSpecGcdFn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    unfold mrSpecGcdFn at hpm; dsimp only at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · cases localName_compare_eq_imp hps; exact ⟨0, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨1, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨2, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨3, _, rfl, rfl⟩
  · intro nm blk hget
    dsimp only [mrSpecGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : mrSpecGcdFn.blocks.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    unfold mrSpecGcdFn at hpm; dsimp only at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · cases bbName_compare_eq_imp hps; exact ⟨0, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨1, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨2, by decide, rfl⟩
  · intro p hp
    dsimp only [mrSpecGcdParsed] at hp ⊢
    unfold mrSpecGcdFn at hp; dsimp only at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · rfl
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      change (u64Ty == u64Ty) = true; exact hu64_beq_self

theorem mrSpecGcd_pureLocalScalar : PureLocalScalarFn mrSpecGcdParsed := by
  refine ⟨mrSpecGcd_coreFnOk, ?_, by decide, ?_, ?_, ?_⟩
  · unfold LocalKeysSorted
    exact pairwise_lnNat_of_decide _ (by decide)
  · exact List.Pairwise.cons
      (fun _ hx h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; cases h)
      (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil)
  · show ¬ ln0 ∈ ([ln1, ln2] : List LocalName)
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
  · intro nm ty hget
    dsimp only [mrSpecGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : mrSpecGcdFn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    unfold mrSpecGcdFn at hpm; dsimp only at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl <;> exact scalarRoundTrip_u64

/-- Direct AeneasBelt `MiniRust.Machine.step` function-call correctness for `mrSpecGcdFn`. -/
theorem mrSpecGcd_callWp (a b : UInt64) :
    AeneasMachineCallWp mrSpecGcdFn
      [(.Int (Int.ofNat a.toNat), u64Ty), (.Int (Int.ofNat b.toNat), u64Ty)]
      u64Ty
      (fun v => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)))
      False := by
  have hArgsRel : ValsRel mrSpecGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a.toBitVec, b.toBitVec, ()) :=
    u64_pair_valsRel a.toBitVec b.toBitVec
  exact (aeneasCallWp_iff_regFuncWp mrSpecGcd_parseFn mrSpecGcd_pureLocalScalar
    (retTy := u64Ty) (argTys := [u64Ty, u64Ty]) rfl rfl hArgsRel).mpr
    (RegSafeExec.mono (fun _ _ h => h.1) (fun _ h => h)
      (mrSpecGcd_regWp a b BasicMemory.new))

/-- QBE `Func.wp` for `mrSpecGcdQbeFn` proved directly via **`compileFunc_sound_aeneas`**! -/
theorem mrSpecGcd_qbe_wp (Γ : Env) (a b : BitVec 64) (km : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) km) :
    Func.wp Γ mrSpecGcdQbeFn.body (a, b, ()) km Q X := by
  have hArgsRel : ValsRel mrSpecGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a, b, ()) :=
    u64_pair_valsRel a b
  have hRes := compileFunc_sound_aeneas (Γ := Γ) (X := X)
    mrSpecGcd_parseFn mrSpecGcd_compileFunc mrSpecGcd_pureLocalScalar
    rfl rfl hArgsRel
    (mrSpecGcd_callWp (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    (fun mv qr hval hmv => by
      subst hmv
      rcases qr with ⟨qrv, ⟨⟩⟩
      rcases hval with ⟨_, hqrv⟩
      have hlt : Nat.gcd a.toNat b.toNat < 2 ^ 64 := by
        by_cases ha0 : a.toNat = 0
        · simp [ha0, b.isLt]
        · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b.toNat (Nat.pos_of_ne_zero ha0)) a.isLt
      have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        rw [hqrv]; simp only [UInt64.toNat_ofBitVec]
        exact intToBitVec_ofNat_unsigned u64IntTy hlt
      rw [hqrvEq]; exact hQ)
    (fun hf => False.elim hf)
  exact hRes.2

private theorem mrSpecGcdMod_acyclic : mrSpecGcdMod.checkAcyclic = true := by decide

theorem mrSpecGcdMod_ok : ModuleOk mrSpecGcdEnv mrSpecGcdMod :=
  Module.moduleOk_of_checkAcyclic mrSpecGcdMod_acyclic
    (fun _ h => by
      simp [mrSpecGcdMod] at h; subst h
      exact compileParsedFn_wf [] mrSpecGcdParsed)
    (fun _ h xs m Q X hc => by
      simp [mrSpecGcdMod] at h; subst h
      rcases xs with ⟨a, b, ⟨⟩⟩
      exact mrSpecGcd_qbe_wp _ a b m Q X hc)

@[expose] def mrSpecGcdUnit : QbeUnit :=
  ⟨mrSpecGcdMod, mrSpecGcdEnv, mrSpecGcdMod_ok⟩

@[expose] def mrSpecGcdAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

@[expose] def mrSpecGcdDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (mrSpecGcdAbi a b)

@[expose] def mrSpecGcdPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

theorem mrSpecGcd_callSpec (a b : UInt64) :
    QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
      (mrSpecGcdPost a b) := by
  refine ⟨mrSpecGcdQbeFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact mrSpecGcd_qbe_wp mrSpecGcdEnv a.toBitVec b.toBitVec m _ _
    ⟨#[], ArenaReadsOuts.empty, rfl⟩

@[expose] def mrSpecGcdProc (a b : UInt64) : NativeProc where
  unit := mrSpecGcdUnit
  fn := "mr_spec_gcd"
  abi := mrSpecGcdAbi a b
  dom := mrSpecGcdDom a b
  post := mrSpecGcdPost a b
  spec := mrSpecGcd_callSpec a b

theorem mrSpecGcdDom_empty (a b : UInt64) : mrSpecGcdDom a b #[] = true := rfl

/-! ## 5. Verbatim Charon `aeneasGcdFn` Full `Machine.step`, `SafeStepsIO` & QBE Proofs -/

theorem aeneasGcd_parseFn :
    parseFn "aeneas_gcd" aeneasGcdFn = some aeneasGcdParsed := by
  unfold parseFn
  have hunit : STy.ofTy MiniRust.unitTy = some .unit := by decide
  change (do
    let localEntries ←
      (do let s0 ← STy.ofTy u64Ty
          let s1 ← STy.ofTy u64Ty
          let s2 ← STy.ofTy u64Ty
          let s3 ← STy.ofTy u64Ty
          let s4 ← STy.ofTy u64Ty
          let s5 ← STy.ofTy .Bool
          let s6 ← STy.ofTy MiniRust.unitTy
          some [(ln0, s0), (ln1, s1), (ln2, s2), (ln3, s3), (ln4, s4), (ln5, s5), (ln6, s6)])
    let argIdxs ← aeneasGcdFn.args.mapM fun nm => findLocalIdx localEntries nm
    let (retIdx, retSTy) ← findLocalIdx localEntries aeneasGcdFn.ret
    let startBbIdx ← findBbIdx aeneasGcdFn.blocks.entries aeneasGcdFn.start
    some (ParsedFn.mk "aeneas_gcd" aeneasGcdFn localEntries argIdxs retIdx retSTy
      aeneasGcdFn.blocks.entries startBbIdx)) = _
  rw [hunit]; rfl

theorem aeneasGcd_compileFunc :
    compileFunc [] "aeneas_gcd" aeneasGcdFn = some aeneasGcdQbeFn := by
  unfold compileFunc; rw [aeneasGcd_parseFn]; rfl

theorem aeneasGcd_loop_regSafe (mm : BasicMem X86_64) :
    ∀ (b a : Nat), a < 2 ^ 64 → b < 2 ^ 64 →
      RegSafeExec (FnSpecEnv.empty X86_64) aeneasGcdFn
        (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
        (fun _ => False)
        ⟨bb1, 0,
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩,
          mm⟩ := by
  intro b
  refine Nat.strongRecOn (motive := fun b => ∀ a, a < 2 ^ 64 → b < 2 ^ 64 →
    RegSafeExec (FnSpecEnv.empty X86_64) aeneasGcdFn
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
      (fun _ => False)
      ⟨bb1, 0,
        ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩,
        mm⟩) b fun b ih a ha hb => ?_
  have hu64Eq : (u64IntTy == u64IntTy) = true := by decide
  by_cases hb0 : b = 0
  · subst hb0
    have hSw : regStep aeneasGcdFn
        ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb3, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      have hEval : regEvalVal aeneasGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty))) =
          some ⟨.Int 0, .Int u8IntTy⟩ := by
        unfold regEvalVal
        change (do
          let rv ← (if u64IntTy == u64IntTy then
            some (TypedValue.mk (.Bool false) .Bool) else none)
          match rv with
          | ⟨.Bool bv, .Bool⟩ =>
              if u8IntTy.size.raw == 1 then
                some (TypedValue.mk (.Int (if bv then 1 else 0)) (.Int u8IntTy))
              else none
          | _ => none) = _
        rw [hu64Eq]; rfl
      have hblk : aeneasGcdFn.blocks.get bb1 = some {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
          ⟨[(0, bb3), (1, bb2)]⟩ bb3
        kind := .Regular } := rfl
      unfold regStep; dsimp only; rw [hblk]; dsimp only [List.getElem?_nil, regStepTerm]
      rw [hEval]; rfl
    have hAs : regStep aeneasGcdFn
        ⟨bb3, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb3, 1, ⟨[(ln0, some (.Int (Int.ofNat a))),
          (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have hRet : regStep aeneasGcdFn
        ⟨bb3, 1, ⟨[(ln0, some (.Int (Int.ofNat a))),
          (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .returned (.Int (Int.ofNat a)) mm := rfl
    apply RegSafeExec.step_intro; rw [hSw]; dsimp only
    apply RegSafeExec.step_intro; rw [hAs]; dsimp only
    apply RegSafeExec.step_intro; rw [hRet]; dsimp only
    exact ⟨by simp, rfl⟩
  · have hbne : (Int.ofNat b != 0) = true := by
      have hf : (Int.ofNat b == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hb0 (Int.ofNat.inj (beq_iff_eq.mp h))
      simpa [bne] using hf
    have hSw : regStep aeneasGcdFn
        ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      have hEval : regEvalVal aeneasGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty))) =
          some ⟨.Int 1, .Int u8IntTy⟩ := by
        unfold regEvalVal
        change (do
          let rv ← (if u64IntTy == u64IntTy then
            some (TypedValue.mk (.Bool (Int.ofNat b != 0)) .Bool) else none)
          match rv with
          | ⟨.Bool bv, .Bool⟩ =>
              if u8IntTy.size.raw == 1 then
                some (TypedValue.mk (.Int (if bv then 1 else 0)) (.Int u8IntTy))
              else none
          | _ => none) = _
        rw [hu64Eq, hbne]; rfl
      have hblk : aeneasGcdFn.blocks.get bb1 = some {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
          ⟨[(0, bb3), (1, bb2)]⟩ bb3
        kind := .Regular } := rfl
      unfold regStep; dsimp only; rw [hblk]; dsimp only [List.getElem?_nil, regStepTerm]
      rw [hEval]; rfl
    have h2_0 : regStep aeneasGcdFn
        ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb2, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, none)]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change RegOutcome.next ⟨bb2, 1,
        (_ : SpecMap _ _).insertOnly ln5 (initLocalVal .Bool), mm⟩ = _
      rw [hinit_bool]; rfl
    have h2_1 : regStep aeneasGcdFn
        ⟨bb2, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, none)]⟩, mm⟩ =
        .next ⟨bb2, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true))]⟩, mm⟩ := by
      have hEval : regEvalVal aeneasGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)), (ln5, none)]⟩
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)) =
          some ⟨.Bool true, .Bool⟩ := by
        unfold regEvalVal
        change (if u64IntTy == u64IntTy then
          some (TypedValue.mk (.Bool (Int.ofNat b != 0)) .Bool) else none) = _
        rw [hu64Eq, hbne]; rfl
      have hblk : aeneasGcdFn.blocks.get bb2 = some {
        statements := [
          .StorageLive ln5,
          .Assign (.Local ln5)
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
          .StorageLive ln6
        ]
        terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4)
        kind := .Regular } := rfl
      unfold regStep; dsimp only; rw [hblk]
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, regStepStmt]
      rw [hEval]
      change (match (if MiniRust.Ty.Bool != MiniRust.Ty.Bool then none else some _) with
        | some s => RegOutcome.next s | none => RegOutcome.ub) = _
      rw [hbool_bne_self]; rfl
    have h2_2 : regStep aeneasGcdFn
        ⟨bb2, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true))]⟩, mm⟩ =
        .next ⟨bb2, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true)), (ln6, some MiniRust.unitValue)]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change RegOutcome.next ⟨bb2, 3,
        (_ : SpecMap _ _).insertOnly ln6 (initLocalVal MiniRust.unitTy), mm⟩ = _
      rw [hinit_unit]; rfl
    have h2_3 : regStep aeneasGcdFn
        ⟨bb2, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true)), (ln6, some MiniRust.unitValue)]⟩, mm⟩ =
        .next ⟨bb4, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true)), (ln6, some MiniRust.unitValue)]⟩, mm⟩ := by
      have hblk : aeneasGcdFn.blocks.get bb2 = some {
        statements := [
          .StorageLive ln5,
          .Assign (.Local ln5)
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
          .StorageLive ln6
        ]
        terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4)
        kind := .Regular } := rfl
      unfold regStep; dsimp only; rw [hblk]
      dsimp only [List.getElem?_cons_succ, List.getElem?_nil, regStepTerm]
      rw [hassume_ln6_unit]; rfl
    have h4_0 : regStep aeneasGcdFn
        ⟨bb4, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true)), (ln6, some MiniRust.unitValue)]⟩, mm⟩ =
        .next ⟨bb4, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true))]⟩, mm⟩ := rfl
    have h4_1 : regStep aeneasGcdFn
        ⟨bb4, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0)),
          (ln5, some (.Bool true))]⟩, mm⟩ =
        .next ⟨bb4, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩, mm⟩ := rfl
    have h4_2 : regStep aeneasGcdFn
        ⟨bb4, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb4, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none), (ln4, some (.Int 0))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change RegOutcome.next ⟨bb4, 3,
        (_ : SpecMap _ _).insertOnly ln3 (initLocalVal u64Ty), mm⟩ = _
      rw [hinit_u64]; rfl
    have hremOk := u64_rem_eval ha hb0
    have h4_3 : regStep aeneasGcdFn
        ⟨bb4, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb4, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      have hEval : regEvalVal aeneasGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln3, none), (ln4, some (.Int 0))]⟩
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))) =
          some ⟨.Int (Int.ofNat (a % b)), u64Ty⟩ := by
        unfold regEvalVal
        change (if u64IntTy == u64IntTy then
          do let res ← evalPureIntBinOp .Rem u64IntTy (Int.ofNat a) (Int.ofNat b)
             some (TypedValue.mk (.Int res) u64Ty)
          else none) = _
        rw [hu64Eq, hremOk]; rfl
      have hblk : aeneasGcdFn.blocks.get bb4 = some {
        statements := [
          .StorageDead ln6,
          .StorageDead ln5,
          .StorageLive ln3,
          .Assign (.Local ln3)
            (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
          .Assign (.Local ln1) (.Load (.Local ln2)),
          .Assign (.Local ln2) (.Load (.Local ln3)),
          .StorageDead ln3
        ]
        terminator := .Goto bb1
        kind := .Regular } := rfl
      unfold regStep; dsimp only; rw [hblk]
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, regStepStmt]
      rw [hEval]
      change (match (if u64Ty != u64Ty then none else some _) with
        | some s => RegOutcome.next s | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h4_4 : regStep aeneasGcdFn
        ⟨bb4, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb4, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h4_5 : regStep aeneasGcdFn
        ⟨bb4, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb4, 6, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ := by
      unfold regStep regStepStmt
      change (match (if u64Ty != u64Ty then none else some _) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hu64_bne_self]; rfl
    have h4_6 : regStep aeneasGcdFn
        ⟨bb4, 6, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))),
          (ln3, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb4, 7, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ := rfl
    have h4_7 : regStep aeneasGcdFn
        ⟨bb4, 7, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ =
        .next ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))), (ln4, some (.Int 0))]⟩, mm⟩ := rfl
    apply RegSafeExec.step_intro; rw [hSw]; dsimp only
    apply RegSafeExec.step_intro; rw [h2_0]; dsimp only
    apply RegSafeExec.step_intro; rw [h2_1]; dsimp only
    apply RegSafeExec.step_intro; rw [h2_2]; dsimp only
    apply RegSafeExec.step_intro; rw [h2_3]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_0]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_1]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_2]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_3]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_4]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_5]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_6]; dsimp only
    apply RegSafeExec.step_intro; rw [h4_7]; dsimp only
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    have hgcdEq : Nat.gcd b (a % b) = Nat.gcd a b := by
      rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
    simpa only [hgcdEq] using ih (a % b) hlt b hb (Nat.lt_trans hlt hb)

theorem aeneasGcd_regWp (a b : UInt64) (mm : BasicMem X86_64) :
    RegFuncWp (FnSpecEnv.empty X86_64) aeneasGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)) ∧ m' = mm)
      (fun _ => False) := by
  unfold RegFuncWp
  have hInit : initRegFrame aeneasGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm =
      ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ := by
    unfold initRegFrame
    change RegFrameState.mk bb0 0
      (((SpecMap.empty.insertOnly ln0 (initLocalVal u64Ty)).insertOnly ln1 _).insertOnly ln2 _)
      mm = _
    rw [hinit_u64]; rfl
  rw [hInit]
  have hs0 : regStep aeneasGcdFn
      ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ =
      .next ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ := rfl
  have hs1 : regStep aeneasGcdFn
      ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ =
      .next ⟨bb0, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ := rfl
  have hs2 : regStep aeneasGcdFn
      ⟨bb0, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat)))]⟩, mm⟩ =
      .next ⟨bb0, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat))), (ln4, none)]⟩, mm⟩ := by
    unfold regStep regStepStmt
    change RegOutcome.next ⟨bb0, 3,
      (_ : SpecMap _ _).insertOnly ln4 (initLocalVal u64Ty), mm⟩ = _
    rw [hinit_u64]; rfl
  have hs3 : regStep aeneasGcdFn
      ⟨bb0, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat))), (ln4, none)]⟩, mm⟩ =
      .next ⟨bb0, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat))), (ln4, some (.Int 0))]⟩, mm⟩ := by
    unfold regStep regStepStmt
    change (match (if u64Ty != u64Ty then none else some _) with
      | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
    rw [hu64_bne_self]; rfl
  have hs4 : regStep aeneasGcdFn
      ⟨bb0, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat))), (ln4, some (.Int 0))]⟩, mm⟩ =
      .next ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a.toNat))),
        (ln2, some (.Int (Int.ofNat b.toNat))), (ln4, some (.Int 0))]⟩, mm⟩ := rfl
  apply RegSafeExec.step_intro; rw [hs0]; dsimp only
  apply RegSafeExec.step_intro; rw [hs1]; dsimp only
  apply RegSafeExec.step_intro; rw [hs2]; dsimp only
  apply RegSafeExec.step_intro; rw [hs3]; dsimp only
  apply RegSafeExec.step_intro; rw [hs4]; dsimp only
  exact aeneasGcd_loop_regSafe mm b.toNat a.toNat a.toBitVec.isLt b.toBitVec.isLt

theorem aeneasGcd_coreFnOk : CoreFnOk aeneasGcdParsed := by
  refine ⟨?_, ?_, ?_⟩
  · intro nm ty hget
    dsimp only [aeneasGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : aeneasGcdFn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    unfold aeneasGcdFn at hpm; dsimp only at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases localName_compare_eq_imp hps; exact ⟨0, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨1, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨2, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨3, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨4, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨5, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨6, _, rfl, by decide⟩
  · intro nm blk hget
    have hblks : aeneasGcdFn.blocks.entries = [
      (bb0, {
        statements := [
          .Validate (.Local ln1) true,
          .Validate (.Local ln2) true,
          .StorageLive ln4,
          .Assign (.Local ln4) (.Constant (.Int 0) u64Ty)
        ]
        terminator := .Goto bb1, kind := .Regular }),
      (bb1, {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
          ⟨[(0, bb3), (1, bb2)]⟩ bb3
        kind := .Regular }),
      (bb2, {
        statements := [
          .StorageLive ln5,
          .Assign (.Local ln5)
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
          .StorageLive ln6
        ]
        terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4)
        kind := .Regular }),
      (bb3, {
        statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
        terminator := .Return, kind := .Regular }),
      (bb4, {
        statements := [
          .StorageDead ln6,
          .StorageDead ln5,
          .StorageLive ln3,
          .Assign (.Local ln3)
            (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
          .Assign (.Local ln1) (.Load (.Local ln2)),
          .Assign (.Local ln2) (.Load (.Local ln3)),
          .StorageDead ln3
        ]
        terminator := .Goto bb1, kind := .Regular })
    ] := rfl
    dsimp only [aeneasGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : aeneasGcdFn.blocks.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    rw [hblks] at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl
    · cases bbName_compare_eq_imp hps; exact ⟨0, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨1, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨2, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨3, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨4, by decide, rfl⟩
  · intro p hp
    have hblks : aeneasGcdParsed.bbEntries = [
      (bb0, {
        statements := [
          .Validate (.Local ln1) true,
          .Validate (.Local ln2) true,
          .StorageLive ln4,
          .Assign (.Local ln4) (.Constant (.Int 0) u64Ty)
        ]
        terminator := .Goto bb1, kind := .Regular }),
      (bb1, {
        statements := []
        terminator := .Switch
          (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
          ⟨[(0, bb3), (1, bb2)]⟩ bb3
        kind := .Regular }),
      (bb2, {
        statements := [
          .StorageLive ln5,
          .Assign (.Local ln5)
            (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
          .StorageLive ln6
        ]
        terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4)
        kind := .Regular }),
      (bb3, {
        statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
        terminator := .Return, kind := .Regular }),
      (bb4, {
        statements := [
          .StorageDead ln6,
          .StorageDead ln5,
          .StorageLive ln3,
          .Assign (.Local ln3)
            (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
          .Assign (.Local ln1) (.Load (.Local ln2)),
          .Assign (.Local ln2) (.Load (.Local ln3)),
          .StorageDead ln3
        ]
        terminator := .Goto bb1, kind := .Regular })
    ] := rfl
    rw [hblks] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
    · exact And.intro (fun _ hs => nomatch hs) rfl
    · refine ⟨fun s hs => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · rfl
        · change (MiniRust.Ty.Bool == MiniRust.Ty.Bool) = true; exact hbool_beq_self
        · rfl
      · change ((aeneasGcdFn.locals.get ln6 == some MiniRust.unitTy) && true &&
          (MiniRust.Ty.Bool == MiniRust.Ty.Bool)) = true
        rw [hassume_ln6_unit, hbool_beq_self]; rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      change (u64Ty == u64Ty) = true; exact hu64_beq_self
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · change (u64Ty == u64Ty) = true; exact hu64_beq_self
      · rfl

theorem aeneasGcd_pureLocalScalar : PureLocalScalarFn aeneasGcdParsed := by
  refine ⟨aeneasGcd_coreFnOk, ?_, by decide, ?_, ?_, ?_⟩
  · unfold LocalKeysSorted
    exact pairwise_lnNat_of_decide _ (by decide)
  · exact List.Pairwise.cons
      (fun _ hx h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; cases h)
      (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil)
  · show ¬ ln0 ∈ ([ln1, ln2] : List LocalName)
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
  · intro nm ty hget
    dsimp only [aeneasGcdParsed] at hget
    unfold SpecMap.get at hget
    cases h : aeneasGcdFn.locals.entries.find? (fun (ek, _) => compare ek nm == .eq) <;>
      rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    unfold aeneasGcdFn at hpm; dsimp only at hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact scalarRoundTrip_u64
    · exact scalarRoundTrip_u64
    · exact scalarRoundTrip_u64
    · exact scalarRoundTrip_u64
    · exact scalarRoundTrip_u64
    · exact scalarRoundTrip_bool
    · exact scalarRoundTrip_unit

/-- **Function-Level AeneasBelt `MiniRust.Machine.step` Proof for Charon `aeneasGcdFn`**
(derived via `aeneasCallWp_iff_regFuncWp` across arbitrary demonic `BasicMemory.allocate`
stack addresses, split-step `expandNonAtomic` yields, and `teardownLocalsLang`). -/
theorem aeneasGcd_callWp (a b : UInt64) :
    AeneasMachineCallWp aeneasGcdFn
      [(.Int (Int.ofNat a.toNat), u64Ty), (.Int (Int.ofNat b.toNat), u64Ty)]
      u64Ty
      (fun v => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)))
      False := by
  have hArgsRel : ValsRel aeneasGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a.toBitVec, b.toBitVec, ()) :=
    u64_pair_valsRel a.toBitVec b.toBitVec
  exact (aeneasCallWp_iff_regFuncWp aeneasGcd_parseFn aeneasGcd_pureLocalScalar
    (retTy := u64Ty) (argTys := [u64Ty, u64Ty]) rfl rfl hArgsRel).mpr
    (RegSafeExec.mono (fun _ _ h => h.1) (fun _ h => h)
      (aeneasGcd_regWp a b BasicMemory.new))

private theorem aeneasGcdFn_checkWf_any (prog : Program) :
    aeneasGcdFn.checkWf X86_64 prog = .ok () := by
  have htyU64 : u64Ty.checkWf X86_64 prog = .ok () := by
    unfold u64Ty; rw [MiniRust.Ty.checkWf.eq_def]; rfl
  have htyU8 : (MiniRust.Ty.Int u8IntTy).checkWf X86_64 prog = .ok () := by
    rw [MiniRust.Ty.checkWf.eq_def]; rfl
  have htyBool : MiniRust.Ty.Bool.checkWf X86_64 prog = .ok () := by
    rw [MiniRust.Ty.checkWf.eq_def]; rfl
  have htyUnit : MiniRust.unitTy.checkWf X86_64 prog = .ok () := by
    unfold MiniRust.unitTy; rw [MiniRust.Ty.checkWf.eq_def]; rfl
  have hlayU64 : u64Ty.layout? X86_64 = some (.Sized (Size.mk 8) (Align.mk 3)) := rfl
  have hlayBool : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.mk 1) Align.ONE) := rfl
  have hlayUnit : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  unfold Function.checkWf
  have hvals : aeneasGcdFn.locals.values =
      [u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, .Bool, MiniRust.unitTy] := rfl
  have hargs : aeneasGcdFn.args = [ln1, ln2] := rfl
  have hret : aeneasGcdFn.ret = ln0 := rfl
  have hbvals : aeneasGcdFn.blocks.values = [
    { statements := [
        .Validate (.Local ln1) true,
        .Validate (.Local ln2) true,
        .StorageLive ln4,
        .Assign (.Local ln4) (.Constant (.Int 0) u64Ty) ],
      terminator := .Goto bb1, kind := .Regular },
    { statements := [],
      terminator := .Switch
        (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
        ⟨[(0, bb3), (1, bb2)]⟩ bb3,
      kind := .Regular },
    { statements := [
        .StorageLive ln5,
        .Assign (.Local ln5)
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)),
        .StorageLive ln6 ],
      terminator := .Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4),
      kind := .Regular },
    { statements := [.Assign (.Local ln0) (.Load (.Local ln1))],
      terminator := .Return, kind := .Regular },
    { statements := [
        .StorageDead ln6,
        .StorageDead ln5,
        .StorageLive ln3,
        .Assign (.Local ln3)
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
        .Assign (.Local ln1) (.Load (.Local ln2)),
        .Assign (.Local ln2) (.Load (.Local ln3)),
        .StorageDead ln3 ],
      terminator := .Goto bb1, kind := .Regular }
  ] := rfl
  rw [hvals, hargs, hret, hbvals]
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    htyU64, htyBool, htyUnit, hlayU64, hlayBool, hlayUnit]
  have hc0 : Constant.checkWf X86_64 (.Int 0) u64Ty prog = .ok () := rfl
  have hconst0 : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Constant (.Int 0) u64Ty) =
      .ok u64Ty := by
    rw [ValueExpr.checkWf.eq_def]; simp only [Bind.bind, Except.bind, hc0, htyU64]; rfl
  have hload1 : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Load (.Local ln1)) =
      .ok u64Ty := by
    rw [ValueExpr.checkWf.eq_def]; dsimp only; rw [PlaceExpr.checkWf.eq_def]; rfl
  have hload2 : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Load (.Local ln2)) =
      .ok u64Ty := by
    rw [ValueExpr.checkWf.eq_def]; dsimp only; rw [PlaceExpr.checkWf.eq_def]; rfl
  have hload3 : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Load (.Local ln3)) =
      .ok u64Ty := by
    rw [ValueExpr.checkWf.eq_def]; dsimp only; rw [PlaceExpr.checkWf.eq_def]; rfl
  have hload5 : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Load (.Local ln5)) =
      .ok .Bool := by
    rw [ValueExpr.checkWf.eq_def]; dsimp only; rw [PlaceExpr.checkWf.eq_def]; rfl
  have hrelNe : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog
      (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)) = .ok .Bool := by
    rw [ValueExpr.checkWf.eq_def]
    simp only [Bind.bind, Except.bind, hload2, hconst0, ensureWfPure, hu64_beq_self]; rfl
  have hs_assign4 : Statement.checkWf X86_64
      (.Assign (.Local ln4) (.Constant (.Int 0) u64Ty)) aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln4) = .ok u64Ty := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, hconst0, ensureWfPure, hu64_beq_self]; rfl
  have hs_assign5 : Statement.checkWf X86_64
      (.Assign (.Local ln5)
        (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
      aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln5) = .ok .Bool := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, hrelNe, ensureWfPure, hbool_beq_self]; rfl
  have ht_sw1 : Terminator.checkWf X86_64
      (.Switch
        (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty)))
        ⟨[(0, bb3), (1, bb2)]⟩ bb3)
      .Regular aeneasGcdFn prog = .ok () := by
    unfold Terminator.checkWf
    have hve : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog
        (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
          (.BinOp (.Rel .Ne) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty))) =
        .ok (.Int u8IntTy) := by
      rw [ValueExpr.checkWf.eq_def]
      simp only [Bind.bind, Except.bind, hrelNe, htyU8]; rfl
    simp only [Bind.bind, Except.bind, hve, ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
      Pure.pure, Except.pure]; rfl
  have ht_ass2 : Terminator.checkWf X86_64
      (.Intrinsic .Assume [.Load (.Local ln5)] (.Local ln6) (some bb4))
      .Regular aeneasGcdFn prog = .ok () := by
    unfold Terminator.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln6) =
        .ok MiniRust.unitTy := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
      Pure.pure, Except.pure, hload5]; rfl
  have hs_assign0 : Statement.checkWf X86_64
      (.Assign (.Local ln0) (.Load (.Local ln1))) aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln0) = .ok u64Ty := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, hload1, ensureWfPure, hu64_beq_self]; rfl
  have hs_assign3 : Statement.checkWf X86_64
      (.Assign (.Local ln3)
        (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))))
      aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln3) = .ok u64Ty := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    have hve : ValueExpr.checkWf X86_64 aeneasGcdFn.locals prog
        (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))) = .ok u64Ty := by
      rw [ValueExpr.checkWf.eq_def]
      simp only [Bind.bind, Except.bind, hload1, hload2, ensureWfPure]; rfl
    simp only [Bind.bind, Except.bind, hpl, hve, ensureWfPure, hu64_beq_self]; rfl
  have hs_assign1 : Statement.checkWf X86_64
      (.Assign (.Local ln1) (.Load (.Local ln2))) aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln1) = .ok u64Ty := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, hload2, ensureWfPure, hu64_beq_self]; rfl
  have hs_assign2 : Statement.checkWf X86_64
      (.Assign (.Local ln2) (.Load (.Local ln3))) aeneasGcdFn prog = .ok () := by
    unfold Statement.checkWf
    have hpl : PlaceExpr.checkWf X86_64 aeneasGcdFn.locals prog (.Local ln2) = .ok u64Ty := by
      rw [PlaceExpr.checkWf.eq_def]; rfl
    simp only [Bind.bind, Except.bind, hpl, hload3, ensureWfPure, hu64_beq_self]; rfl
  simp only [hs_assign4, hs_assign5, ht_sw1, ht_ass2, hs_assign0, hs_assign3, hs_assign1,
    hs_assign2]
  rfl

/-- Static `Program.checkWf X86_64 = .ok ()` for `mkU64BinHarnessProg aeneasGcdFn a.toNat b.toNat`
for arbitrary `(a, b : UInt64)`. -/
theorem aeneasGcd_harness_checkWf (a b : UInt64) :
    (mkU64BinHarnessProg aeneasGcdFn a.toNat b.toNat).checkWf X86_64 = .ok () :=
  (checkWf_mkU64BinHarnessProg a.toBitVec.isLt b.toBitVec.isLt).mpr (aeneasGcdFn_checkWf_any _)

/-- **Whole-Program AeneasBelt Coinductive `Specr.SafeStepsIO` Proof for Charon `aeneasGcdFn`**
(the exact theorem type of `minirust-lean/Proofs/LLBC/Adequacy.lean:1443`):
running `MiniRust.Machine.new (MiniRust.BasicMem MiniRust.X86_64)` + `MiniRust.Machine.step`
on `mkU64BinHarnessProg aeneasGcdFn a.toNat b.toNat` prints `s!"{Nat.gcd a b}\n"` and halts
cleanly without UB, panic, or abort across all demonic address and thread-scheduler choices. -/
theorem aeneasGcd_safeStepsIO (a b : UInt64) :
    SafeStepsIO (fun s => (Machine.step s).run)
      (fun info out err =>
        (info = .MachineStop ∨ info = .MemoryLeak) ∧
        out = s!"{Int.ofNat (Nat.gcd a.toNat b.toNat)}\n" ∧ err = "")
      "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg aeneasGcdFn a.toNat b.toNat) () .Stdout .Stderr).run :=
  safeStepsIO_of_aeneasCallWp_u64_bin
    ⟨aeneasGcdParsed, rfl, aeneasGcd_pureLocalScalar⟩
    a.toBitVec.isLt b.toBitVec.isLt
    (aeneasGcd_harness_checkWf a b) rfl rfl (aeneasGcd_callWp a b)

/-- **Whole-Program Leak-Free `MiniRust.Machine.SafeProgram` Proof for Charon `aeneasGcdFn`**. -/
theorem aeneasGcd_safeProgram (a b : UInt64) :
    Machine.SafeProgram (BasicMem X86_64)
      (mkU64BinHarnessProg aeneasGcdFn a.toNat b.toNat) () :=
  safeProgram_of_aeneasCallWp_u64_bin
    ⟨aeneasGcdParsed, rfl, aeneasGcd_pureLocalScalar⟩
    a.toBitVec.isLt b.toBitVec.isLt
    (aeneasGcd_harness_checkWf a b) rfl rfl (aeneasGcd_callWp a b)

/-- QBE `Func.wp` for `aeneasGcdQbeFn` derived directly from the **whole-program AeneasBelt
`SafeStepsIO` theorem (`aeneasGcd_safeStepsIO`)** via `compileFunc_sound_safeStepsIO_u64_bin`! -/
theorem aeneasGcd_qbe_wp (Γ : Env) (a b : BitVec 64) (km : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) km) :
    Func.wp Γ aeneasGcdQbeFn.body (a, b, ()) km Q X := by
  have hlt : Nat.gcd a.toNat b.toNat < 2 ^ 64 := by
    by_cases ha0 : a.toNat = 0
    · simp [ha0, b.isLt]
    · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b.toNat (Nat.pos_of_ne_zero ha0)) a.isLt
  have hArgsRel : ValsRel aeneasGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a, b, ()) :=
    u64_pair_valsRel a b
  have hRes := compileFunc_sound_safeStepsIO_u64_bin (Γ := Γ) (X := X)
    aeneasGcd_parseFn aeneasGcd_compileFunc aeneasGcd_pureLocalScalar
    (aeneasGcd_harness_checkWf (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    rfl rfl rfl (a, b, ()) hArgsRel
    (aeneasGcd_safeStepsIO (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    ⟨_, aeneasGcd_callWp (UInt64.ofBitVec a) (UInt64.ofBitVec b)⟩
    (fun qr hval => by
      rcases qr with ⟨qrv, ⟨⟩⟩
      rcases hval with ⟨_, hqrv⟩
      have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        rw [hqrv]; exact intToBitVec_ofNat_unsigned u64IntTy hlt
      rw [hqrvEq]; exact hQ)
  exact hRes.2

private theorem aeneasGcdMod_acyclic : aeneasGcdMod.checkAcyclic = true := by decide

theorem aeneasGcdMod_ok : ModuleOk aeneasGcdEnv aeneasGcdMod :=
  Module.moduleOk_of_checkAcyclic aeneasGcdMod_acyclic
    (fun _ h => by
      simp [aeneasGcdMod] at h; subst h
      exact compileParsedFn_wf [] aeneasGcdParsed)
    (fun _ h xs m Q X hc => by
      simp [aeneasGcdMod] at h; subst h
      rcases xs with ⟨a, b, ⟨⟩⟩
      exact aeneasGcd_qbe_wp _ a b m Q X hc)

@[expose] def aeneasGcdUnit : QbeUnit :=
  ⟨aeneasGcdMod, aeneasGcdEnv, aeneasGcdMod_ok⟩

@[expose] def aeneasGcdAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

@[expose] def aeneasGcdDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (aeneasGcdAbi a b)

@[expose] def aeneasGcdPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

theorem aeneasGcd_callSpec (a b : UInt64) :
    QbeCallSpec aeneasGcdUnit "aeneas_gcd" (aeneasGcdAbi a b) (aeneasGcdDom a b)
      (aeneasGcdPost a b) := by
  refine ⟨aeneasGcdQbeFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact aeneasGcd_qbe_wp aeneasGcdEnv a.toBitVec b.toBitVec m _ _
    ⟨#[], ArenaReadsOuts.empty, rfl⟩

@[expose] def aeneasGcdProc (a b : UInt64) : NativeProc where
  unit := aeneasGcdUnit
  fn := "aeneas_gcd"
  abi := aeneasGcdAbi a b
  dom := aeneasGcdDom a b
  post := aeneasGcdPost a b
  spec := aeneasGcd_callSpec a b

theorem aeneasGcdDom_empty (a b : UInt64) : aeneasGcdDom a b #[] = true := rfl

end

end LeanQbe.T.Frontend.MiniRustSpec.Examples
