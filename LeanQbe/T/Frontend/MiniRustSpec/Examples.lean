/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundThm
public import LeanQbe.T.Native.Portable

/-!
# Verified End-to-End `MiniRustSpec` Examples (`MiniRustSpec.Examples`)

Arch-free (`0` x86-64 / AArch64 imports, `<= std3`, `0` sorry, `0` axiom) end-to-end
examples compiled by `MiniRustSpec.Compile` and proved via `compileParsedBody_sound`:

- **`mrSpecGcdFn`**: Euclidean `gcd(a, b: u64) -> u64` in exact curated `MiniRustSpec` AST
  (mirroring `minirust-lean/Proofs/LLBC/Showcases/rust_gcd/gcd.rs`: `StorageLive`/`StorageDead`,
  `Validate` no-op, `Assign`, `Rem`, `RelOp.Eq`, `Switch`, `Goto`, `Return`).
- **`mrSpecGcdUnit : QbeUnit`**: compiled `LeanQbe.T.Module` + `ModuleOk` proved directly
  from `mrSpecGcd_regWp` via `compileParsedBody_sound` and `compileParsedFn_wf`.
- **`mrSpecGcdProc (a b : UInt64) : NativeProc`**: arch-free `QbeCallSpec` ready for
  `qbe_realize` in `LeanQbe.T.Amd64.Examples.NativeMiniRustSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec.Examples

open Specr
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Frontend.MiniRustSpec

@[expose] public section

/-! ## 1. `mrSpecGcd`: Euclidean `gcd(a, b: u64) -> u64` in Curated `MiniRustSpec` AST -/

def ln0 : LocalName := ⟨⟨0⟩⟩ -- ret : u64
def ln1 : LocalName := ⟨⟨1⟩⟩ -- a : u64
def ln2 : LocalName := ⟨⟨2⟩⟩ -- b : u64
def ln3 : LocalName := ⟨⟨3⟩⟩ -- cond : bool
def ln4 : LocalName := ⟨⟨4⟩⟩ -- rem : u64

def bb0 : BbName := ⟨⟨0⟩⟩ -- loop header: cond = (b == 0); switch(cond, 1 -> bb2, _ -> bb1)
def bb1 : BbName := ⟨⟨1⟩⟩ -- loop body: rem = a % b; a = b; b = rem; goto bb0
def bb2 : BbName := ⟨⟨2⟩⟩ -- exit: ret = a; return

def u64Ty : MiniRustSpec.Ty := .Int IntType.U64

/-- Euclidean `gcd(a, b: u64) -> u64` written in curated `MiniRustSpec.Function` AST. -/
def mrSpecGcdFn : MiniRustSpec.Function where
  locals := ⟨[
    (ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, .Bool), (ln4, u64Ty)
  ]⟩
  args := [ln1, ln2]
  ret := ln0
  calling_convention := .Rust
  blocks := ⟨[
    (bb0, {
      statements := [
        .Validate (.Local ln1) true,
        .StorageLive ln3,
        .Assign (.Local ln3)
          (.BinOp (.Rel .Eq) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty))
      ]
      terminator := .Switch (.Load (.Local ln3)) ⟨[(1, bb2)]⟩ bb1
    }),
    (bb1, {
      statements := [
        .StorageDead ln3,
        .StorageLive ln4,
        .Assign (.Local ln4)
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
        .Assign (.Local ln1) (.Load (.Local ln2)),
        .Assign (.Local ln2) (.Load (.Local ln4)),
        .StorageDead ln4
      ]
      terminator := .Goto bb0
    }),
    (bb2, {
      statements := [
        .StorageDead ln3,
        .Assign (.Local ln0) (.Load (.Local ln1))
      ]
      terminator := .Return
    })
  ]⟩
  start := bb0

/-- Parsed `mrSpecGcd` function (`parseFn "mr_spec_gcd" mrSpecGcdFn`). -/
def mrSpecGcdParsed : ParsedFn where
  sym := "mr_spec_gcd"
  fn := mrSpecGcdFn
  localEntries := [
    (ln0, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl)))),
    (ln1, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl)))),
    (ln2, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl)))),
    (ln3, .bool),
    (ln4, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl))))
  ]
  argIdxs := [
    (1, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl)))),
    (2, .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl))))
  ]
  retIdx := 0
  retSTy := .int IntType.U64 (Or.inr (Or.inr (Or.inr rfl)))
  bbEntries := mrSpecGcdFn.blocks.entries
  startBbIdx := 0

/-- Compiled QBE `Fn` for `mrSpecGcd`. -/
def mrSpecGcdQbeFn : Fn :=
  compileParsedFn [] mrSpecGcdParsed

/-- Compiled QBE `Module` for `mrSpecGcd`. -/
def mrSpecGcdMod : Module := ⟨[mrSpecGcdQbeFn], [], []⟩

/-- QBE environment contract for `"mr_spec_gcd"`: computes `Nat.gcd a.toNat b.toNat` without
modifying memory. -/
def mrSpecGcdEnv : Env
  | "mr_spec_gcd", [.bits 64, .bits 64], [.bits 64] => fun (a, b, ()) m Q _ =>
      Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. MiniRustSpec `RegFuncWp` Proof for `mrSpecGcdFn` -/

public section

private theorem u64_canRepresent_nat {n : Nat} (h : n < 2 ^ 64) :
    IntType.U64.canRepresent (Int.ofNat n) = true := by
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds IntType.U64
    Size.fromBytesConst Size.isZero
  have heq : (Int.ofNat n).emod (Int.ofNat (2 ^ (8 * 8))) = Int.ofNat n := by
    change (Int.ofNat n) % (Int.ofNat (2 ^ (8 * 8))) = Int.ofNat n
    exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (by simp only [Int.ofNat_eq_natCast]; omega)
  simp; exact heq.symm

/-- Loop-invariant proof in `MiniRustSpec.RegSafeExec` that `mrSpecGcdFn` terminates with
`Value.Int (Nat.gcd a b)` on `BasicMem X86_64`. -/
theorem mrSpecGcd_loop_regSafe (mm : BasicMem X86_64) :
    ∀ (b a : Nat), a < 2 ^ 64 → b < 2 ^ 64 →
      RegSafeExec (FnSpecEnv.empty X86_64) mrSpecGcdFn
        (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
        (fun _ => False)
        ⟨bb0, 0,
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b)))]⟩,
          mm⟩ := by
  intro b
  refine Nat.strongRecOn (motive := fun b => ∀ a, a < 2 ^ 64 → b < 2 ^ 64 →
    RegSafeExec (FnSpecEnv.empty X86_64) mrSpecGcdFn
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a b)) ∧ m' = mm)
      (fun _ => False)
      ⟨bb0, 0,
        ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b)))]⟩,
        mm⟩) b fun b ih a ha hb => ?_
  have h0 : regStep mrSpecGcdFn
      ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
        some (.Int (Int.ofNat b)))]⟩, mm⟩ =
      .next ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
        some (.Int (Int.ofNat b)))]⟩, mm⟩ := rfl
  have h1 : regStep mrSpecGcdFn
      ⟨bb0, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
        some (.Int (Int.ofNat b)))]⟩, mm⟩ =
      .next ⟨bb0, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
        some (.Int (Int.ofNat b))), (ln3, none)]⟩, mm⟩ := rfl
  have h2 : regStep mrSpecGcdFn
      ⟨bb0, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
        (ln3, none)]⟩, mm⟩ =
      .next ⟨bb0, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
        some (.Int (Int.ofNat b))),
        (ln3, some (.Bool (Int.ofNat b == 0)))]⟩, mm⟩ := rfl
  apply RegSafeExec.step_intro; rw [h0]; dsimp only
  apply RegSafeExec.step_intro; rw [h1]; dsimp only
  apply RegSafeExec.step_intro; rw [h2]; dsimp only
  by_cases hb0 : b = 0
  · subst hb0
    have h3 : regStep mrSpecGcdFn
        ⟨bb0, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat 0))),
          (ln3, some (.Bool (Int.ofNat 0 == 0)))]⟩, mm⟩ =
        .next ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat 0))),
          (ln3, some (.Bool true))]⟩, mm⟩ := rfl
    have h4 : regStep mrSpecGcdFn
        ⟨bb2, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat 0))),
          (ln3, some (.Bool true))]⟩, mm⟩ =
        .next ⟨bb2, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat 0)))]⟩, mm⟩ := rfl
    have h5 : regStep mrSpecGcdFn
        ⟨bb2, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat 0)))]⟩, mm⟩ =
        .next ⟨bb2, 2, ⟨[(ln0, some (.Int (Int.ofNat a))), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ := rfl
    have h6 : regStep mrSpecGcdFn
        ⟨bb2, 2, ⟨[(ln0, some (.Int (Int.ofNat a))), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat 0)))]⟩, mm⟩ =
        .returned (.Int (Int.ofNat a)) mm := rfl
    apply RegSafeExec.step_intro; rw [h3]; dsimp only
    apply RegSafeExec.step_intro; rw [h4]; dsimp only
    apply RegSafeExec.step_intro; rw [h5]; dsimp only
    apply RegSafeExec.step_intro; rw [h6]; dsimp only
    exact ⟨by simp, rfl⟩
  · have hbne : (Int.ofNat b == 0) = false :=
      Bool.eq_false_iff.mpr fun h => hb0 (Int.ofNat.inj (beq_iff_eq.mp h))
    rw [hbne]
    have h3 : regStep mrSpecGcdFn
        ⟨bb0, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Bool false))]⟩, mm⟩ =
        .next ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat b))),
          (ln3, some (.Bool false))]⟩, mm⟩ := rfl
    have h4 : regStep mrSpecGcdFn
        ⟨bb1, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
          (ln3, some (.Bool false))]⟩, mm⟩ =
        .next ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat b)))]⟩, mm⟩ := rfl
    have h5 : regStep mrSpecGcdFn
        ⟨bb1, 1, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat b)))]⟩, mm⟩ =
        .next ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat b))),
          (ln4, none)]⟩, mm⟩ := rfl
    have hremOk : evalIntBinOp .Rem IntType.U64 (Int.ofNat a) (Int.ofNat b) =
        some (Int.ofNat (a % b)) := by
      unfold evalIntBinOp
      have hdivRep : IntType.U64.canRepresent (SpecInt.tdiv (Int.ofNat a) (Int.ofNat b)) =
        true := by
        have htdiv : SpecInt.tdiv (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a / b) := rfl
        rw [htdiv]
        exact u64_canRepresent_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, hdivRep]
      rfl
    have h6 : regStep mrSpecGcdFn
        ⟨bb1, 2, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
          (ln4, none)]⟩, mm⟩ =
        .next ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2,
          some (.Int (Int.ofNat b))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := by
      have hEval : regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
            (ln4, none)]⟩ mm
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))) =
          some ⟨.Int (Int.ofNat (a % b)), u64Ty⟩ := by
        change (do let res ← evalIntBinOp .Rem IntType.U64 (Int.ofNat a) (Int.ofNat b)
                   some (TypedValue.mk (.Int res) u64Ty)) = _
        rw [hremOk]; rfl
      change (match (do
        let tv ← regEvalVal mrSpecGcdFn
          ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
            (ln4, none)]⟩ mm
          (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2)))
        if STy.ofTy tv.ty != STy.ofTy u64Ty then none
        else some (RegFrameState.mk bb1 3 ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))),
          (ln2, some (.Int (Int.ofNat b))), (ln4, some tv.val)]⟩ mm)) with
        | some st' => RegOutcome.next st' | none => RegOutcome.ub) = _
      rw [hEval]; rfl
    have h7 : regStep mrSpecGcdFn
        ⟨bb1, 3, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat a))), (ln2, some (.Int (Int.ofNat b))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat b))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    have h8 : regStep mrSpecGcdFn
        ⟨bb1, 4, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2, some (.Int (Int.ofNat b))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat (a % b)))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    have h9 : regStep mrSpecGcdFn
        ⟨bb1, 5, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat (a % b)))),
          (ln4, some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb1, 6, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    have h10 : regStep mrSpecGcdFn
        ⟨bb1, 6, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ =
        .next ⟨bb0, 0, ⟨[(ln0, none), (ln1, some (.Int (Int.ofNat b))), (ln2,
          some (.Int (Int.ofNat (a % b))))]⟩, mm⟩ := rfl
    apply RegSafeExec.step_intro; rw [h3]; dsimp only
    apply RegSafeExec.step_intro; rw [h4]; dsimp only
    apply RegSafeExec.step_intro; rw [h5]; dsimp only
    apply RegSafeExec.step_intro; rw [h6]; dsimp only
    apply RegSafeExec.step_intro; rw [h7]; dsimp only
    apply RegSafeExec.step_intro; rw [h8]; dsimp only
    apply RegSafeExec.step_intro; rw [h9]; dsimp only
    apply RegSafeExec.step_intro; rw [h10]; dsimp only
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

/-! ## 3. Verified `QbeUnit` & Arch-Free `NativeProc` via `compileParsedBody_sound` -/

private theorem mrSpecGcd_locals_entries :
    mrSpecGcdFn.locals.entries =
      [(ln0, u64Ty), (ln1, u64Ty), (ln2, u64Ty), (ln3, .Bool), (ln4, u64Ty)] := rfl

private theorem mrSpecGcd_blocks_entries :
    mrSpecGcdFn.blocks.entries =
      [(bb0, {
        statements := [
          .Validate (.Local ln1) true,
          .StorageLive ln3,
          .Assign (.Local ln3)
            (.BinOp (.Rel .Eq) (.Load (.Local ln2)) (.Constant (.Int 0) u64Ty))
        ]
        terminator := .Switch (.Load (.Local ln3)) ⟨[(1, bb2)]⟩ bb1
      }),
      (bb1, {
        statements := [
          .StorageDead ln3,
          .StorageLive ln4,
          .Assign (.Local ln4)
            (.BinOp (.Int .Rem) (.Load (.Local ln1)) (.Load (.Local ln2))),
          .Assign (.Local ln1) (.Load (.Local ln2)),
          .Assign (.Local ln2) (.Load (.Local ln4)),
          .StorageDead ln4
        ]
        terminator := .Goto bb0
      }),
      (bb2, {
        statements := [
          .StorageDead ln3,
          .Assign (.Local ln0) (.Load (.Local ln1))
        ]
        terminator := .Return
      })] := rfl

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

private theorem mrSpecGcd_coreFnOk : CoreFnOk mrSpecGcdParsed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro nm ty hget
    unfold SpecMap.get at hget
    rw [show mrSpecGcdParsed.fn.locals.entries = _ from mrSpecGcd_locals_entries] at hget
    cases h : List.find? _ _ <;> rw [h] at hget <;> try cases hget
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    have hps := List.find?_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl
    · cases localName_compare_eq_imp hps; exact ⟨0, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨1, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨2, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨3, _, rfl, rfl⟩
    · cases localName_compare_eq_imp hps; exact ⟨4, _, rfl, rfl⟩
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
      rcases hs with rfl | rfl | rfl <;> rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨fun s hs => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rfl
  · intro st blk s hblk hs
    unfold SpecMap.get at hblk
    rw [show mrSpecGcdParsed.fn.blocks.entries = _ from mrSpecGcd_blocks_entries] at hblk
    cases h : List.find? _ _ <;> rw [h] at hblk <;> try cases hblk
    rename_i p; have hpm := List.mem_of_find?_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try trivial
      refine ⟨trivial, trivial, fun l it hl => ?_⟩
      dsimp only [regEvalVal] at hl
      cases h1 : st.locals.get ln1 <;> rw [h1] at hl <;> try cases hl
      rename_i o1; cases o1 <;> try cases hl
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> trivial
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
        cases h1 : st.locals.get ln3 <;> rw [h1] at hval <;> try cases hval
        rename_i o1; cases o1 <;> cases hval
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        decide
    · trivial
    · trivial

/-- Empty `BasicMem X86_64` refines any `Kraken.Mem 64` (used for pure scalar functions). -/
theorem memRel_empty (km : Mem 64) : MemRel (BasicMemory.new (T := X86_64)) km := by
  unfold MemRel MemRelEx AllocsDisjoint HasFreeAddr BasicMemory.new SpecList.empty
  refine ⟨?_, ?_, ?_⟩
  · intro _ hi; cases hi
  · intro _ _ hi; cases hi
  · exact ⟨1, by omega, by omega, fun _ ha => nomatch ha⟩

/-- QBE `Func.wp` for `mrSpecGcdQbeFn` proved directly via `compileParsedBody_sound`! -/
theorem mrSpecGcd_qbe_wp (Γ : Env) (a b : BitVec 64) (km : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) km) :
    Func.wp Γ mrSpecGcdQbeFn.body (a, b, ()) km Q X := by
  have hArgsRel : ValsRel mrSpecGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a, b, ()) := by
    refine ⟨⟨u64_canRepresent_nat a.isLt, ?_⟩, ⟨u64_canRepresent_nat b.isLt, ?_⟩, trivial⟩
    · apply BitVec.eq_of_toNat_eq
      unfold intToBitVec
      simp only [BitVec.toNat_ofNat, IntType.U64, Size.fromBytesConst]
      have hmod : (Int.ofNat a.toNat).emod (Int.ofNat (2 ^ (8 * 8))) = Int.ofNat a.toNat := by
        change (Int.ofNat a.toNat) % (Int.ofNat (2 ^ (8 * 8))) = _
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
          have := a.isLt; simp only [Int.ofNat_eq_natCast]; omega)
      rw [hmod]; exact (Nat.mod_eq_of_lt a.isLt).symm
    · apply BitVec.eq_of_toNat_eq
      unfold intToBitVec
      simp only [BitVec.toNat_ofNat, IntType.U64, Size.fromBytesConst]
      have hmod : (Int.ofNat b.toNat).emod (Int.ofNat (2 ^ (8 * 8))) = Int.ofNat b.toNat := by
        change (Int.ofNat b.toNat) % (Int.ofNat (2 ^ (8 * 8))) = _
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
          have := b.isLt; simp only [Int.ofNat_eq_natCast]; omega)
      rw [hmod]; exact (Nat.mod_eq_of_lt b.isLt).symm
  refine compileParsedBody_sound mrSpecGcd_coreFnOk rfl ?_ rfl (by decide) hArgsRel (memRel_empty
    km)
    (mrSpecGcd_regWp (UInt64.ofBitVec a) (UInt64.ofBitVec b) BasicMemory.new) ?_
    (fun _ _ hf => False.elim hf)
  · intro i h1 h2
    have : i = 0 ∨ i = 1 := by simp [mrSpecGcdParsed, mrSpecGcdFn] at h1; omega
    rcases this with rfl | rfl <;> rfl
  · intro mv mm' qr hval _ ⟨hmv, _⟩
    subst hmv
    rcases qr with ⟨qrv, ⟨⟩⟩
    rcases hval with ⟨_, hqrv⟩
    have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
      rw [hqrv]
      apply BitVec.eq_of_toNat_eq
      unfold intToBitVec
      simp only [BitVec.toNat_ofNat, IntType.U64, Size.fromBytesConst, UInt64.toNat_ofBitVec]
      have hlt : Nat.gcd a.toNat b.toNat < 2 ^ 64 := by
        by_cases ha0 : a.toNat = 0
        · simp [ha0, b.isLt]
        · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b.toNat (Nat.pos_of_ne_zero ha0)) a.isLt
      have hmod : (Int.ofNat (Nat.gcd a.toNat b.toNat)).emod (Int.ofNat (2 ^ (8 * 8))) =
          Int.ofNat (Nat.gcd a.toNat b.toNat) := by
        change (Int.ofNat (Nat.gcd a.toNat b.toNat)) % (Int.ofNat (2 ^ (8 * 8))) = _
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by simp only [Int.ofNat_eq_natCast]; omega)
      rw [hmod]; rfl
    rw [hqrvEq]
    exact hQ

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
