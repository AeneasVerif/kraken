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

/-! ## 1. Shared Local/Block Names, Types & Binary `u64` Packaging Helpers -/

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

def gcdEnv (sym : Sym) : Env
  | s, [.bits 64, .bits 64], [.bits 64] =>
      if s == sym then
        fun (a, b, ()) m Q _ => Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m
      else fun _ _ _ _ => False
  | _, _, _ => fun _ _ _ _ => False

def u64BinAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

def u64BinDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (u64BinAbi a b)

def gcdPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat)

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
def mrSpecGcdEnv : Env := gcdEnv "mr_spec_gcd"
def mrSpecGcdAbi (a b : UInt64) : NativeAbi := u64BinAbi a b
def mrSpecGcdDom (a b : UInt64) : NativeDom := u64BinDom a b
def mrSpecGcdPost (a b : UInt64) : NativePost := gcdPost a b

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
def aeneasGcdEnv : Env := gcdEnv "aeneas_gcd"
def aeneasGcdAbi (a b : UInt64) : NativeAbi := u64BinAbi a b
def aeneasGcdDom (a b : UInt64) : NativeDom := u64BinDom a b
def aeneasGcdPost (a b : UInt64) : NativePost := gcdPost a b

end

/-! ## 4. Shared Private Proof Helpers -/

public section

private theorem u64_canRepresent_nat {n : Nat} (h : n < 2 ^ 64) :
    u64IntTy.canRepresent (Int.ofNat n) = true :=
  canRepresent_ofNat_unsigned u64IntTy rfl validSize8 h

private theorem gcd_lt_u64 (a b : BitVec 64) : Nat.gcd a.toNat b.toNat < 2 ^ 64 := by
  by_cases ha0 : a.toNat = 0
  · simp only [ha0, Nat.gcd_zero_left]; exact b.isLt
  · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left b.toNat (Nat.pos_of_ne_zero ha0)) a.isLt

private theorem gcd_step_eq {a b : Nat} : Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]

private theorem u64_pair_argsOk (a b : UInt64) :
    ∀ (i : Nat) (h1 : i < ([.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] :
        List (Value BasicProv)).length)
      (h2 : i < ([u64Ty, u64Ty] : List Ty).length),
      ScalarValOk (([u64Ty, u64Ty] : List Ty)[i]'h2)
        (([.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] :
          List (Value BasicProv))[i]'h1) := by
  intro i h1 h2
  match i with
  | 0 => exact u64_canRepresent_nat a.toBitVec.isLt
  | 1 => exact u64_canRepresent_nat b.toBitVec.isLt
  | _ + 2 => dsimp only [List.length] at h2; omega

private theorem u64_pair_valsRel (a b : BitVec 64) :
    ValsRel [STy.u64, STy.u64] [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)]
      (a, b, ()) := by
  refine ⟨⟨u64_canRepresent_nat a.isLt, ?_⟩, ⟨u64_canRepresent_nat b.isLt, ?_⟩, trivial⟩
  · rw [intToBitVec_ofNat_unsigned u64IntTy a.isLt]
    simp only [u64IntTy, Size.fromBytesConst, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [intToBitVec_ofNat_unsigned u64IntTy b.isLt]
    simp only [u64IntTy, Size.fromBytesConst, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem gcd_callSpec {u : QbeUnit} {sym : Sym} {body : Func [i64, i64] [i64]}
    (hmem : Fn.mk sym [i64, i64] [i64] body ∈ u.mod.fns)
    (hwp : ∀ (a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m →
      Func.wp u.env body (a, b, ()) m Q X)
    (a b : UInt64) :
    QbeCallSpec u sym (u64BinAbi a b) (u64BinDom a b) (gcdPost a b) := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact hwp a.toBitVec b.toBitVec m _ _ ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-! ## 5. `mrSpecGcdFn` AeneasBelt + QBE Soundness Proofs -/

private theorem mrSpecGcd_parseFn :
    parseFn "mr_spec_gcd" mrSpecGcdFn = some mrSpecGcdParsed := rfl

private theorem mrSpecGcd_loop_regSafe (mm : BasicMem X86_64) :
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
  refine regSafe_validate rfl rfl rfl rfl ?_
  by_cases hb0 : b = 0
  · subst hb0
    refine regSafe_switch rfl rfl rfl (regEvalVal_load rfl rfl) rfl rfl ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_return rfl rfl rfl rfl rfl ⟨?_, rfl⟩
    simp only [Nat.gcd_zero_right]
  · have hne0 : (0 : Int) ≠ Int.ofNat b := fun h => hb0 (Int.ofNat.inj h.symm)
    refine regSafe_switch rfl rfl rfl (regEvalVal_load rfl rfl)
      (specMap_int_getD_singleton_ne hne0) rfl ?_
    refine regSafe_storageLive rfl rfl rfl (initLocalVal_int u64IntTy) ?_
    refine regSafe_assign rfl rfl rfl rfl
      (regEvalBinOp_int (regEvalVal_load rfl rfl) (regEvalVal_load rfl rfl)
        (evalPureIntBinOp_rem_unsigned rfl validSize8 ha hb0)) ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_storageDead rfl rfl rfl ?_
    refine regSafe_goto rfl rfl rfl rfl ?_
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    rw [← gcd_step_eq]
    exact ih (a % b) hlt b hb (Nat.lt_trans hlt hb)

private theorem mrSpecGcd_regWp (a b : UInt64) (mm : BasicMem X86_64) :
    RegFuncWp (FnSpecEnv.empty X86_64) mrSpecGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)) ∧ m' = mm)
      (fun _ => False) :=
  regFuncWp_of_init rfl (initLocalVal_int u64IntTy)
    (mrSpecGcd_loop_regSafe mm b.toNat a.toNat a.toBitVec.isLt b.toBitVec.isLt)

private theorem mrSpecGcd_pureLocalScalar : PureLocalScalarFn mrSpecGcdParsed :=
  pureLocalScalarFn_of_check rfl

/-- Direct AeneasBelt `MiniRust.Machine.step` function-call correctness for `mrSpecGcdFn`. -/
theorem mrSpecGcd_callWp (a b : UInt64) :
    AeneasMachineCallWp mrSpecGcdFn
      [(.Int (Int.ofNat a.toNat), u64Ty), (.Int (Int.ofNat b.toNat), u64Ty)]
      u64Ty
      (fun v => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)))
      False :=
  (aeneasCallWp_iff_regFuncWp mrSpecGcd_pureLocalScalar
    (retTy := u64Ty) (argTys := [u64Ty, u64Ty]) rfl rfl rfl
    (u64_pair_argsOk a b)).mpr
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
    mrSpecGcd_parseFn mrSpecGcd_pureLocalScalar
    rfl rfl hArgsRel
    (mrSpecGcd_callWp (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    (fun mv qr hval hmv => by
      subst hmv
      rcases qr with ⟨qrv, ⟨⟩⟩
      rcases hval with ⟨_, hqrv⟩
      have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        rw [hqrv]; simp only [UInt64.toNat_ofBitVec]
        exact intToBitVec_ofNat_unsigned u64IntTy (gcd_lt_u64 a b)
      rw [hqrvEq]; exact hQ)
    (fun hf => False.elim hf)
  exact hRes.2

private theorem mrSpecGcdMod_acyclic : mrSpecGcdMod.checkAcyclic = true := rfl

theorem mrSpecGcdMod_ok : ModuleOk mrSpecGcdEnv mrSpecGcdMod :=
  Module.moduleOk_of_checkAcyclic mrSpecGcdMod_acyclic
    (fun _ h => by
      simp only [mrSpecGcdMod, List.mem_singleton] at h; subst h
      exact compileParsedFn_wf [] mrSpecGcdParsed)
    (fun _ h xs m Q X hc => by
      simp only [mrSpecGcdMod, List.mem_singleton] at h; subst h
      rcases xs with ⟨a, b, ⟨⟩⟩
      exact mrSpecGcd_qbe_wp _ a b m Q X hc)

@[expose] def mrSpecGcdUnit : QbeUnit :=
  ⟨mrSpecGcdMod, mrSpecGcdEnv, mrSpecGcdMod_ok⟩

theorem mrSpecGcd_callSpec (a b : UInt64) :
    QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
      (mrSpecGcdPost a b) :=
  gcd_callSpec List.mem_cons_self (mrSpecGcd_qbe_wp mrSpecGcdEnv) a b

@[expose] def mrSpecGcdProc (a b : UInt64) : NativeProc :=
  ⟨mrSpecGcdUnit, "mr_spec_gcd", mrSpecGcdAbi a b, mrSpecGcdDom a b, mrSpecGcdPost a b,
    mrSpecGcd_callSpec a b⟩

theorem mrSpecGcdDom_empty (a b : UInt64) : mrSpecGcdDom a b #[] = true := rfl

/-! ## 6. Verbatim Charon `aeneasGcdFn` Full `Machine.step`, `SafeStepsIO` & QBE Proofs -/

theorem aeneasGcd_parseFn :
    parseFn "aeneas_gcd" aeneasGcdFn = some aeneasGcdParsed := rfl

theorem aeneasGcd_compileFunc :
    compileFunc [] "aeneas_gcd" aeneasGcdFn = some aeneasGcdQbeFn := rfl

private theorem aeneasGcd_loop_regSafe (mm : BasicMem X86_64) :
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
  by_cases hb0 : b = 0
  · subst hb0
    refine regSafe_switch_bool rfl rfl rfl rfl
      (regEvalBinOp_rel_int (regEvalVal_load rfl rfl) (regEvalVal_const_int rfl)
        (evalPureRelOp_ne_of_eq rfl)) rfl rfl ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_return rfl rfl rfl rfl rfl ⟨?_, rfl⟩
    simp only [Nat.gcd_zero_right]
  · have hne0 : Int.ofNat b ≠ 0 := fun h => hb0 (Int.ofNat.inj h)
    refine regSafe_switch_bool rfl rfl rfl rfl
      (regEvalBinOp_rel_int (regEvalVal_load rfl rfl) (regEvalVal_const_int rfl)
        (evalPureRelOp_ne_of_ne hne0)) rfl rfl ?_
    refine regSafe_storageLive rfl rfl rfl initLocalVal_bool ?_
    refine regSafe_assign rfl rfl rfl rfl
      (regEvalBinOp_rel_int (regEvalVal_load rfl rfl) (regEvalVal_const_int rfl)
        (evalPureRelOp_ne_of_ne hne0)) ?_
    refine regSafe_storageLive rfl rfl rfl initLocalVal_unit ?_
    refine regSafe_assume rfl rfl rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_storageDead rfl rfl rfl ?_
    refine regSafe_storageDead rfl rfl rfl ?_
    refine regSafe_storageLive rfl rfl rfl (initLocalVal_int u64IntTy) ?_
    refine regSafe_assign rfl rfl rfl rfl
      (regEvalBinOp_int (regEvalVal_load rfl rfl) (regEvalVal_load rfl rfl)
        (evalPureIntBinOp_rem_unsigned rfl validSize8 ha hb0)) ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_assign rfl rfl rfl rfl (regEvalVal_load rfl rfl) ?_
    refine regSafe_storageDead rfl rfl rfl ?_
    refine regSafe_goto rfl rfl rfl rfl ?_
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    rw [← gcd_step_eq]
    exact ih (a % b) hlt b hb (Nat.lt_trans hlt hb)

private theorem aeneasGcd_regWp (a b : UInt64) (mm : BasicMem X86_64) :
    RegFuncWp (FnSpecEnv.empty X86_64) aeneasGcdFn
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] mm
      (fun v m' => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)) ∧ m' = mm)
      (fun _ => False) := by
  refine regFuncWp_of_init rfl (initLocalVal_int u64IntTy) ?_
  refine regSafe_validate rfl rfl rfl rfl ?_
  refine regSafe_validate rfl rfl rfl rfl ?_
  refine regSafe_storageLive rfl rfl rfl (initLocalVal_int u64IntTy) ?_
  refine regSafe_assign rfl rfl rfl rfl (regEvalVal_const_int rfl) ?_
  refine regSafe_goto rfl rfl rfl rfl ?_
  exact aeneasGcd_loop_regSafe mm b.toNat a.toNat a.toBitVec.isLt b.toBitVec.isLt

private theorem aeneasGcd_pureLocalScalar : PureLocalScalarFn aeneasGcdParsed :=
  pureLocalScalarFn_of_check rfl

/-- **Function-Level AeneasBelt `MiniRust.Machine.step` Proof for Charon `aeneasGcdFn`**
(derived via `aeneasCallWp_iff_regFuncWp` across arbitrary demonic `BasicMemory.allocate`
stack addresses, split-step `expandNonAtomic` yields, and `teardownLocalsLang`). -/
theorem aeneasGcd_callWp (a b : UInt64) :
    AeneasMachineCallWp aeneasGcdFn
      [(.Int (Int.ofNat a.toNat), u64Ty), (.Int (Int.ofNat b.toNat), u64Ty)]
      u64Ty
      (fun v => v = .Int (Int.ofNat (Nat.gcd a.toNat b.toNat)))
      False :=
  (aeneasCallWp_iff_regFuncWp aeneasGcd_pureLocalScalar
    (retTy := u64Ty) (argTys := [u64Ty, u64Ty]) rfl rfl rfl
    (u64_pair_argsOk a b)).mpr
    (RegSafeExec.mono (fun _ _ h => h.1) (fun _ h => h)
      (aeneasGcd_regWp a b BasicMemory.new))

private theorem aeneasGcdFn_checkWf_any (prog : Program) :
    aeneasGcdFn.checkWf X86_64 prog = .ok () :=
  pureLocalScalarFn_checkWf_ok aeneasGcd_pureLocalScalar rfl rfl prog

private theorem aeneasGcd_harness_checkWf (a b : UInt64) :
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
  have hArgsRel : ValsRel aeneasGcdParsed.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] (a, b, ()) :=
    u64_pair_valsRel a b
  have hRes := compileFunc_sound_safeStepsIO_u64_bin (Γ := Γ) (X := X)
    aeneasGcd_parseFn aeneasGcd_pureLocalScalar
    (aeneasGcd_harness_checkWf (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    rfl rfl rfl (a, b, ()) hArgsRel
    (aeneasGcd_safeStepsIO (UInt64.ofBitVec a) (UInt64.ofBitVec b))
    (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    ⟨_, aeneasGcd_callWp (UInt64.ofBitVec a) (UInt64.ofBitVec b)⟩
    (fun qr hval => by
      rcases qr with ⟨qrv, ⟨⟩⟩
      rcases hval with ⟨_, hqrv⟩
      have hqrvEq : qrv = BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) := by
        rw [hqrv]; exact intToBitVec_ofNat_unsigned u64IntTy (gcd_lt_u64 a b)
      rw [hqrvEq]; exact hQ)
  exact hRes.2

private theorem aeneasGcdMod_acyclic : aeneasGcdMod.checkAcyclic = true := rfl

theorem aeneasGcdMod_ok : ModuleOk aeneasGcdEnv aeneasGcdMod :=
  Module.moduleOk_of_checkAcyclic aeneasGcdMod_acyclic
    (fun _ h => by
      simp only [aeneasGcdMod, List.mem_singleton] at h; subst h
      exact compileParsedFn_wf [] aeneasGcdParsed)
    (fun _ h xs m Q X hc => by
      simp only [aeneasGcdMod, List.mem_singleton] at h; subst h
      rcases xs with ⟨a, b, ⟨⟩⟩
      exact aeneasGcd_qbe_wp _ a b m Q X hc)

@[expose] def aeneasGcdUnit : QbeUnit :=
  ⟨aeneasGcdMod, aeneasGcdEnv, aeneasGcdMod_ok⟩

theorem aeneasGcd_callSpec (a b : UInt64) :
    QbeCallSpec aeneasGcdUnit "aeneas_gcd" (aeneasGcdAbi a b) (aeneasGcdDom a b)
      (aeneasGcdPost a b) :=
  gcd_callSpec List.mem_cons_self (aeneasGcd_qbe_wp aeneasGcdEnv) a b

@[expose] def aeneasGcdProc (a b : UInt64) : NativeProc :=
  ⟨aeneasGcdUnit, "aeneas_gcd", aeneasGcdAbi a b, aeneasGcdDom a b, aeneasGcdPost a b,
    aeneasGcd_callSpec a b⟩

theorem aeneasGcdDom_empty (a b : UInt64) : aeneasGcdDom a b #[] = true := rfl

end

end LeanQbe.T.Frontend.MiniRustSpec.Examples
