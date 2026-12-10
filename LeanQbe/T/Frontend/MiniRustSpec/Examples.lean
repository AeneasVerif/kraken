/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemBridge
public import LeanQbe.T.Native.Portable

/-!
# Verified End-to-End `MiniRustSpec` Examples (`MiniRustSpec.Examples`)

Arch-free (`0` x86-64 / AArch64 imports, `<= std3`, `0` sorry, `0` axiom) end-to-end
example compiled by `MiniRustSpec.compileFunc` and proved via `compileFunc_sound`:

- **`mrSpecGcdFn`**: Euclidean `gcd(a, b: u64) -> u64` in upstream-exact curated
  `MiniRustSpec` AST (mirroring `minirust-lean/Proofs/LLBC/Showcases/rust_gcd/gcd.rs`:
  `Validate`, `Switch` on `u64`, `StorageLive`/`StorageDead`, `Assign`, `Rem`, `Goto`, `Return`).
- **`mrSpecGcd_parseFn` & `mrSpecGcd_compileFunc`**: kernel `rfl` proofs that `parseFn`
  and `compileFunc` produce `mrSpecGcdParsed` and `mrSpecGcdQbeFn`.
- **`mrSpecGcd_funcWp` & `mrSpecGcd_safeSteps`**: trusted `Step.lean` `BasicMem X86_64`
  weakest-precondition and upstream coinductive `Specr.SafeRun` proofs for `mrSpecGcdFn`
  (sound across all demonic `BasicMemory.allocate` address choices).
- **`mrSpecGcd_qbe_wp` → `mrSpecGcdUnit` & `mrSpecGcdProc`**: verified end-to-end through
  **`compileFunc_sound_basicMem`** and ready for `qbe_realize` in
  `LeanQbe.T.Amd64.Examples.NativeMiniRustSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec.Examples

open Specr
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Frontend.MiniRustSpec

@[expose] public section

/-! ## 1. `mrSpecGcd`: Euclidean `gcd(a, b: u64) -> u64` in Upstream-Exact `MiniRustSpec` AST -/

def ln0 : LocalName := ⟨⟨0⟩⟩ -- ret : u64
def ln1 : LocalName := ⟨⟨1⟩⟩ -- a : u64
def ln2 : LocalName := ⟨⟨2⟩⟩ -- b : u64
def ln3 : LocalName := ⟨⟨3⟩⟩ -- rem : u64

def bb0 : BbName := ⟨⟨0⟩⟩ -- loop header: validate a; switch(b, 0 -> bb2, _ -> bb1)
def bb1 : BbName := ⟨⟨1⟩⟩ -- loop body: rem = a % b; a = b; b = rem; goto bb0
def bb2 : BbName := ⟨⟨2⟩⟩ -- exit: ret = a; return

def u64Ty : MiniRustSpec.Ty := .Int IntType.U64

/-- Euclidean `gcd(a, b: u64) -> u64` written in upstream-exact `MiniRustSpec.Function` AST
(integer `Switch` directly on `b : u64`, `Validate`, `StorageLive`/`StorageDead`, `Rem`). -/
def mrSpecGcdFn : MiniRustSpec.Function where
  locals := ⟨[(ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, u64Ty)]⟩
  args := [ln1, ln2]
  ret := ln0
  calling_convention := .Rust
  blocks := ⟨[
    (bb0, {
      statements := [.Validate (.Local ln1) true]
      terminator := .Switch (.Load (.Local ln2)) ⟨[(0, bb2)]⟩ bb1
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
    }),
    (bb2, {
      statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
      terminator := .Return
    })
  ]⟩
  start := bb0

/-- Parsed `mrSpecGcd` function (`parseFn "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdParsed`). -/
def mrSpecGcdParsed : ParsedFn where
  sym := "mr_spec_gcd"
  fn := mrSpecGcdFn
  localEntries := [(ln0, STy.u64), (ln1, STy.u64), (ln2, STy.u64), (ln3, STy.u64)]
  argIdxs := [(1, STy.u64), (2, STy.u64)]
  retIdx := 0
  retSTy := STy.u64
  bbEntries := mrSpecGcdFn.blocks.entries
  startBbIdx := 0

/-- Compiled QBE `Fn` for `mrSpecGcd`. -/
def mrSpecGcdQbeFn : Fn :=
  compileParsedFn [] mrSpecGcdParsed

/-- Compiled QBE `Module` for `mrSpecGcd`. -/
def mrSpecGcdMod : Module := ⟨[mrSpecGcdQbeFn], [], [], []⟩

/-- QBE environment contract for `"mr_spec_gcd"`: computes `Nat.gcd a.toNat b.toNat` without
modifying memory. -/
def mrSpecGcdEnv : Env
  | "mr_spec_gcd", [.bits 64, .bits 64], [.bits 64] => fun (a, b, ()) m Q _ =>
      Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Kernel `parseFn` / `compileFunc` Proofs & `RegFuncWp` Proof -/

public section

theorem mrSpecGcd_parseFn :
    parseFn "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdParsed := rfl

theorem mrSpecGcd_compileFunc :
    compileFunc [] "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdQbeFn := rfl

private theorem u64_canRepresent_nat {n : Nat} (h : n < 2 ^ 64) :
    IntType.U64.canRepresent (Int.ofNat n) = true :=
  canRepresent_ofNat_unsigned IntType.U64 rfl validSize8 h

/-- Loop-invariant proof in `RegSafeExec` that `mrSpecGcdFn` terminates with
`Value.Int (Nat.gcd a b)` on `BasicMem X86_64`. -/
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
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ := rfl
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
      apply Bool.eq_false_iff.mpr
      intro h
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
      change RegOutcome.next ⟨((SpecMap.mk [(0, bb2)]).get (Int.ofNat b)).getD bb1, 0, _, mm⟩ = _
      unfold SpecMap.get; simp only [List.find?, hcmp0]; rfl
    have h2 : regStep mrSpecGcdFn
        ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b)))]⟩, mm⟩ =
        .next ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩, mm⟩ := rfl
    have hbne : (Int.ofNat b == 0) = false :=
      Bool.eq_false_iff.mpr fun h => hb0 (Int.ofNat.inj (beq_iff_eq.mp h))
    have hremOk : evalIntBinOp .Rem IntType.U64 (Int.ofNat a) (Int.ofNat b) =
        some (Int.ofNat (a % b)) := by
      unfold evalIntBinOp
      have hdivRep :
          IntType.U64.canRepresent (SpecInt.tdiv (Int.ofNat a) (Int.ofNat b)) = true := by
        have htdiv : SpecInt.tdiv (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a / b) := rfl
        rw [htdiv]
        exact u64_canRepresent_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, hdivRep]
      rfl
    have h3 : regStep mrSpecGcdFn
        ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩, mm⟩ =
        .next ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := by
      have hEval : regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩ mm
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))) =
          some ⟨.Int (Int.ofNat (a % b)), u64Ty⟩ := by
        change (do let res ← evalIntBinOp .Rem IntType.U64 (Int.ofNat a) (Int.ofNat b)
                   some (TypedValue.mk (.Int res) u64Ty)) = _
        rw [hremOk]; rfl
      change (match (do
        let tv ← regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
            (ln2, some (.Int (Int.ofNat b))), (ln3, none)]⟩ mm
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2)))
        if STy.ofTy tv.ty != STy.ofTy u64Ty then none
        else some (RegFrameState.mk bb1 2 ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln3, some tv.val)]⟩ mm)) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hEval]; rfl
    have h4 : regStep mrSpecGcdFn
        ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    have h5 : regStep mrSpecGcdFn
        ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))),
          (ln2, some (.Int (Int.ofNat (a % b)))),
          (ln3, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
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

/-- Top-level `RegFuncWp` proof for `mrSpecGcdFn`. -/
theorem mrSpecGcd_regWp (a b : UInt64) (mm : BasicMem X86_64) :
    RegFuncWp (FnSpecEnv.empty X86_64) mrSpecGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)) ∧ m' = mm)
      (fun _ => False) :=
  mrSpecGcd_loop_regSafe mm b.toNat a.toNat a.toBitVec.isLt b.toBitVec.isLt

/-! ## 3. Verified `QbeUnit` & Arch-Free `NativeProc` via `compileFunc_sound` -/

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

private theorem mrSpecGcd_locals_entries :
    mrSpecGcdFn.locals.entries =
      [(ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, u64Ty)] := rfl

private theorem mrSpecGcd_blocks_entries :
    mrSpecGcdFn.blocks.entries =
      [(bb0, {
        statements := [.Validate (.Local ln1) true]
        terminator := .Switch (.Load (.Local ln2)) ⟨[(0, bb2)]⟩ bb1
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
      }),
      (bb2, {
        statements := [.Assign (.Local ln0) (.Load (.Local ln1))]
        terminator := .Return
      })] := rfl

private theorem mrSpecGcd_coreFnOk : CoreFnOk mrSpecGcdParsed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro nm ty hget
    unfold SpecMap.get at hget
    rw [show mrSpecGcdParsed.fn.locals.entries = _ from mrSpecGcd_locals_entries] at hget
    cases h : List.find? _ _ <;> rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · cases localName_compare_eq_imp hps; exact ⟨0, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨1, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨2, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨3, _, rfl, rfl⟩
  · intro nm blk hget
    unfold SpecMap.get at hget
    rw [show mrSpecGcdParsed.fn.blocks.entries = _ from mrSpecGcd_blocks_entries] at hget
    cases h : List.find? _ _ <;> rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · cases bbName_compare_eq_imp hps; exact ⟨0, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨1, by decide, rfl⟩
    · cases bbName_compare_eq_imp hps; exact ⟨2, by decide, rfl⟩
  · intro p hp
    rw [show mrSpecGcdParsed.bbEntries = _ from mrSpecGcd_blocks_entries] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; rfl
  · intro st blk s hblk hs
    unfold SpecMap.get at hblk
    rw [show mrSpecGcdParsed.fn.blocks.entries = _ from mrSpecGcd_blocks_entries] at hblk
    cases h : List.find? _ _ <;> rw [h] at hblk <;> try cases hblk
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      all_goals try trivial
      refine ⟨trivial, trivial, fun l it hl => ?_⟩
      dsimp only [regEvalVal] at hl
      cases h1 : st.locals.get ln1 <;> rw [h1] at hl <;> try cases hl
      rename_i o1; cases o1 <;> try cases hl
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl; trivial
  · intro st blk hblk
    unfold SpecMap.get at hblk
    rw [show mrSpecGcdParsed.fn.blocks.entries = _ from mrSpecGcd_blocks_entries] at hblk
    cases h : List.find? _ _ <;> rw [h] at hblk <;> try cases hblk
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · refine ⟨trivial, fun i it hval k tgt hk => ?_, fun b hval k tgt hk => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        dsimp only [regEvalVal] at hval
        cases h1 : st.locals.get ln2 <;> rw [h1] at hval <;> try cases hval
        rename_i o1; cases o1 <;> try cases hval
        decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        decide
    · trivial
    · trivial

theorem mrSpecGcd_pureLocalScalar : PureLocalScalarFn mrSpecGcdParsed := by
  refine ⟨mrSpecGcd_coreFnOk, by decide, ?_, ?_, ?_⟩
  · exact List.Pairwise.cons
      (fun _ hx h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; cases h)
      (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil)
  · show ¬ ln0 ∈ ([ln1, ln2] : List LocalName)
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
  · intro nm ty hget
    unfold SpecMap.get at hget
    rw [show mrSpecGcdParsed.fn.locals.entries = _ from mrSpecGcd_locals_entries] at hget
    cases h : List.find? _ _ <;> rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl <;> exact scalarRoundTrip_u64

/-- Trusted `Step.lean` `BasicMem X86_64` weakest-precondition proof for `mrSpecGcdFn`
(sound across arbitrary demonic `pickInt` stack addresses chosen by `BasicMemory.allocate`). -/
theorem mrSpecGcd_funcWp (a b : UInt64) :
    FuncWp X86_64 (FnSpecEnv.empty X86_64) mrSpecGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] BasicMemory.new
      (fun v _ => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)))
      (fun _ => False) := by
  have hArgsRel : ValsRel mrSpecGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a.toBitVec, b.toBitVec, ()) := by
    refine ⟨⟨u64_canRepresent_nat a.toBitVec.isLt, ?_⟩,
      ⟨u64_canRepresent_nat b.toBitVec.isLt, ?_⟩, trivial⟩
    · change a.toBitVec = intToBitVec IntType.U64 (Int.ofNat a.toBitVec.toNat)
      rw [intToBitVec_ofNat_unsigned IntType.U64 a.toBitVec.isLt]
      simp [IntType.U64, Size.fromBytesConst]
    · change b.toBitVec = intToBitVec IntType.U64 (Int.ofNat b.toBitVec.toNat)
      rw [intToBitVec_ofNat_unsigned IntType.U64 b.toBitVec.isLt]
      simp [IntType.U64, Size.fromBytesConst]
  exact funcWp_of_regFuncWp mrSpecGcd_parseFn mrSpecGcd_pureLocalScalar hArgsRel
    (RegSafeExec.mono (fun _ _ h => h.1) (fun _ h => h)
      (mrSpecGcd_regWp a b BasicMemory.new))

/-- Upstream coinductive `Specr.SafeRun` proof for `mrSpecGcdFn` over `BasicMem X86_64`
starting from `initFrame X86_64 mrSpecGcdFn`. -/
theorem mrSpecGcd_safeSteps (a b : UInt64) :
    NdResultM.wp
      (fun st0 => SafeRun (leafStepForSafeSteps mrSpecGcdFn)
        (fun res => match res with
          | some (v, _) => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat))
          | none => False) st0)
      False
      (initFrame X86_64 mrSpecGcdFn
        [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] BasicMemory.new) :=
  funcWp_toSafeSteps (mrSpecGcd_funcWp a b)

/-- QBE `Func.wp` for `mrSpecGcdQbeFn` proved directly via **`compileFunc_sound_basicMem`**
from trusted `Step.lean` `BasicMem X86_64` semantics (`mrSpecGcd_funcWp`)! -/
theorem mrSpecGcd_qbe_wp (Γ : Env) (a b : BitVec 64) (km : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) km) :
    Func.wp Γ mrSpecGcdQbeFn.body (a, b, ()) km Q X := by
  have hArgsRel : ValsRel mrSpecGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a, b, ()) := by
    refine ⟨⟨u64_canRepresent_nat a.isLt, ?_⟩, ⟨u64_canRepresent_nat b.isLt, ?_⟩, trivial⟩
    · rw [intToBitVec_ofNat_unsigned IntType.U64 a.isLt]; simp [IntType.U64, Size.fromBytesConst]
    · rw [intToBitVec_ofNat_unsigned IntType.U64 b.isLt]; simp [IntType.U64, Size.fromBytesConst]
  have hRes := compileFunc_sound_basicMem (Γ := Γ) (X := X)
    mrSpecGcd_parseFn mrSpecGcd_compileFunc mrSpecGcd_pureLocalScalar hArgsRel
    (mrSpecGcd_funcWp (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    (fun mv _ qr hval hmv => by
      subst hmv
      rcases qr with ⟨qrv, ⟨⟩⟩
      rcases hval with ⟨_, hqrv⟩
      have hlt : Nat.gcd a.toNat b.toNat < 2 ^ 64 := by
        by_cases ha0 : a.toNat = 0
        · simp [ha0, b.isLt]
        · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b.toNat (Nat.pos_of_ne_zero ha0)) a.isLt
      have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        rw [hqrv]; simp only [UInt64.toNat_ofBitVec]
        exact intToBitVec_ofNat_unsigned IntType.U64 hlt
      rw [hqrvEq]
      exact hQ)
    (fun _ hf => False.elim hf)
  exact hRes.2

private theorem mrSpecGcdMod_acyclic : mrSpecGcdMod.checkAcyclic = true := by decide

/-- Full `ModuleOk` for `mrSpecGcdMod` under `mrSpecGcdEnv`. -/
theorem mrSpecGcdMod_ok : ModuleOk mrSpecGcdEnv mrSpecGcdMod :=
  Module.moduleOk_of_checkAcyclic mrSpecGcdMod_acyclic
    (fun _ h => by
      simp [mrSpecGcdMod] at h; subst h
      exact compileParsedFn_wf [] mrSpecGcdParsed)
    (fun _ h xs m Q X hc => by
      simp [mrSpecGcdMod] at h; subst h
      rcases xs with ⟨a, b, ⟨⟩⟩
      exact mrSpecGcd_qbe_wp _ a b m Q X hc)

/-- Verified `QbeUnit` for `mrSpecGcd` (ready for `qbe_realize`). -/
@[expose] def mrSpecGcdUnit : QbeUnit :=
  ⟨mrSpecGcdMod, mrSpecGcdEnv, mrSpecGcdMod_ok⟩

/-- Native ABI for `mr_spec_gcd(a, b)`: two 64-bit immediates, zero buffers. -/
@[expose] def mrSpecGcdAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

/-- Default arena domain for `mrSpecGcdAbi`. -/
@[expose] def mrSpecGcdDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (mrSpecGcdAbi a b)

/-- Postcondition: return register equals `Nat.gcd a.toNat b.toNat`. -/
@[expose] def mrSpecGcdPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

/-- Arch-free `QbeCallSpec` for `mr_spec_gcd(a, b)`. -/
theorem mrSpecGcd_callSpec (a b : UInt64) :
    QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
      (mrSpecGcdPost a b) := by
  refine ⟨mrSpecGcdQbeFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact mrSpecGcd_qbe_wp mrSpecGcdEnv a.toBitVec b.toBitVec m _ _
    ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- Arch-free `NativeProc` for `mr_spec_gcd(a, b)`. -/
@[expose] def mrSpecGcdProc (a b : UInt64) : NativeProc where
  unit := mrSpecGcdUnit
  fn := "mr_spec_gcd"
  abi := mrSpecGcdAbi a b
  dom := mrSpecGcdDom a b
  post := mrSpecGcdPost a b
  spec := mrSpecGcd_callSpec a b

theorem mrSpecGcdDom_empty (a b : UInt64) : mrSpecGcdDom a b #[] = true := rfl

end

end LeanQbe.T.Frontend.MiniRustSpec.Examples
