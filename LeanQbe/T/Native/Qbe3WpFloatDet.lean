/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Native.Qbe3WpWrap
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Floating-Point Determinism & `Qbe3WpSingleton` Bridge (`LeanQbe.T.Native.Qbe3WpFloatDet`)

Pure, arch-free (`0` Amd64/Arm64 imports, `0` `Examples.*` imports, `0` `@[extern]`, `<= std3`)
determinism and `Qbe3WpSingleton` bridge lifting `evalQbe3Wp` to IEEE-754 floating-point modules
(including all `NumOpt` `bwen*` `f64`/`v4f64`/`v8f64` procedures) **without** requiring `opsDet =
true` and **without** modifying any locked `NumOpt` or `Qbe3Wp` files:

1. **Exact Per-Operand Determinism (`opCodeDetAt`, ALL 67 `OpCode`s):**
   - Strictly generalizes `NvKit.opCodeIsDet`: ALL 52 non-float opcodes plus the 5 unconditionally
     deterministic float opcodes (`fneg`, `fabs`, `fcmp`, `uitofp`, `sitofp`) are ALWAYS
     deterministic (`true`), while the 10 NaN/range-sensitive opcodes (`fadd`, `fsub`, `fmul`,
     `fdiv`, `ffma`, `fsqrt`, `fcvt`, `vfcvt`, `fptoui`, `fptosi`) are deterministic whenever
     `opCodeDetAt c args = true` (no NaN leaf / in-range truncation).
   - `opCode_wp_of_detAt`: `opCodeDetAt c args = true → c.eval? args = some res → post res →
     c.wp args post` for ALL 67 `OpCode`s!
2. **NaN-Free Deterministic-Trace Interpreter (`interpFlatDet`, `specInterpFlatDet`) &
   `moduleOk_orRunDet` (`0` `opsDet` required!):**
   - `moduleOk_orRunDet`: for ANY closed `ModuleOk Γ M` (including every `f64`/`v4f64`/`v8f64`
     `NumOpt` unit!), `ModuleOk (envOrRunDet Γ M) M` holds!
3. **Static Non-NaN WP (`opCodeWpDet`, `funcWpDet`, `ModuleDetOk`, `Qbe3WpDet`) & T1:**
   - O(1) `Prop`-level static non-NaN termination (`interpFnDet_terminates_of_wpDet`) upgrading
     directly to `Qbe3WpSingleton` with zero kernel interpreter execution.
4. **Four Complementary `Qbe3WpSingleton` + Zero-Axiom `NativeProc.Returns` Bridges:**
   - `qbe3WpSingleton_of_detRun` / `qbe3WpSingleton_of_in2Scr1_detRun` (NaN-free trace witness),
   - `qbe3WpSingleton_of_wpDet` / `qbe3WpSingleton_of_wpDet_any` (O(1) static non-NaN WP),
   - `qbe3WpSingleton_of_subsingleton_post` (works even if intermediate NaNs occur when `P` fixes
     the 4-tuple!),
   - `nativeProc_returns_of_floatDet_{noOut,out1,out1_zero}` (direct zero-axiom `NativeProc.Returns`
     for `in2Scr1` `f64` procs like `bwen*`).
5. **Sharpness Witnesses:**
   - Positive (`f64_add_qbe3WpSingleton`): concrete `f64` module (`opsDet = false`!) computing
     `1.5 + 2.5 = 4.0` satisfies `Qbe3WpSingleton` (proved via `qbe3WpSingleton_of_wpDet`) and
     exact `evalQbe3Wp` output.
   - Negative (`f64_nan_not_qbe3WpSingleton`): concrete `f64` module storing `fadd +Inf (-Inf)` to
     `b2` satisfies `ModuleOk` + `Qbe3Wp ... (fun _ => True)`, yet provably satisfies
     `¬ Qbe3WpSingleton` (Arm64 `0x7FF8...` vs x86-64 `0xFFF8...` NaN payloads!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

-- Strict architecture- and example-isolation guard: 0 ISA / 0 Examples imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples"
  if !bad.isEmpty then
    throwError "Qbe3WpFloatDet leaked forbidden imports: {bad.toList}"

/-! ## 1. Exact Per-Operand Determinism (`opCodeDetAt`) for ALL 67 `OpCode`s -/

/-- True iff unary float op `op` produces no NaN on any `.float` leaf of `t`. -/
@[expose] public def floatNoNaN1
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Bool
  | .float f, a => !(op f.format (unpackFloat f a)).isNaN
  | .pair s u, a => floatNoNaN1 op s a.1 && floatNoNaN1 op u a.2
  | .bool, _ => true
  | .bits _, _ => true

/-- True iff binary float op `op` produces no NaN on any `.float` leaf of `t`. -/
@[expose] public def floatNoNaN2
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → Bool
  | .float f, a, b => !(op f.format (unpackFloat f a) (unpackFloat f b)).isNaN
  | .pair s u, a, b => floatNoNaN2 op s a.1 b.1 && floatNoNaN2 op u a.2 b.2
  | .bool, _, _ => true
  | .bits _, _, _ => true

/-- True iff ternary float op `op` produces no NaN on any `.float` leaf of `t`. -/
@[expose] public def floatNoNaN3
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (t : Ty) → Val t → Val t → Val t → Bool
  | .float f, a, b, c =>
      !(op f.format (unpackFloat f a) (unpackFloat f b) (unpackFloat f c)).isNaN
  | .pair s u, a, b, c => floatNoNaN3 op s a.1 b.1 c.1 && floatNoNaN3 op u a.2 b.2 c.2
  | .bool, _, _, _ => true
  | .bits _, _, _, _ => true

/-- True iff `convertFloat src dst b` does not encounter a NaN input leaf. -/
@[expose] public def convertFloatNoNaN (src : Fmt) (b : BitVec src.width) : Bool :=
  match unpackFloat src b with
  | .notANumber => false
  | _ => true

/-- True iff `convertFloatTree s d a` encounters no NaN leaf on matched float leaves. -/
@[expose] public def convertFloatTreeNoNaN : (s d : Ty) → Val s → Bool
  | .float f, .float _, a => convertFloatNoNaN f a
  | .pair s1 s2, .pair d1 d2, (a1, a2) =>
      convertFloatTreeNoNaN s1 d1 a1 && convertFloatTreeNoNaN s2 d2 a2
  | _, _, _ => true

/-- True iff `fptoui f n a` is in-range and non-NaN/non-Inf (deterministic in `OpCode.wp`). -/
@[expose] public def fptouiInRange (f : Fmt) (n : Nat) (a : BitVec f.width) : Bool :=
  match truncToInt (unpackFloat f a) with
  | some z => decide (0 ≤ z ∧ z < (2 ^ n : Int))
  | none => false

/-- True iff `fptosi f n a` has `n ≠ 0` and is in-range and finite (deterministic in `OpCode.wp`).
-/
@[expose] public def fptosiInRange (f : Fmt) (n : Nat) (a : BitVec f.width) : Bool :=
  if n = 0 then false
  else match truncToInt (unpackFloat f a) with
  | some z => decide (-(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int))
  | none => false

/-- Exact per-operand determinism predicate across ALL 67 `OpCode`s. -/
@[expose] public def opCodeDetAt : {sig rs : List Ty} → OpCode sig rs → Tup Val sig → Bool
  | _, _, .fadd t, (a, b, ()) => floatNoNaN2 Float.Model.UnpackedFloat.add t a b
  | _, _, .fsub t, (a, b, ()) => floatNoNaN2 Float.Model.UnpackedFloat.sub t a b
  | _, _, .fmul t, (a, b, ()) => floatNoNaN2 Float.Model.UnpackedFloat.mul t a b
  | _, _, .fdiv t, (a, b, ()) => floatNoNaN2 Float.Model.UnpackedFloat.div t a b
  | _, _, .ffma t, (a, b, c, ()) => floatNoNaN3 Float.Model.UnpackedFloat.fma t a b c
  | _, _, .fsqrt t, (a, ()) => floatNoNaN1 Float.Model.UnpackedFloat.sqrt t a
  | _, _, .fcvt f _, (a, ()) => convertFloatNoNaN f a
  | _, _, .vfcvt s d, (a, ()) => convertFloatTreeNoNaN s d a
  | _, _, .fptoui f n, (a, ()) => fptouiInRange f n a
  | _, _, .fptosi f n, (a, ()) => fptosiInRange f n a
  | _, _, _, _ => true

/-- `opCodeDetAt` strictly generalizes `NvKit.opCodeIsDet`. -/
public theorem opCodeDetAt_of_opCodeIsDet {sig rs : List Ty} (c : OpCode sig rs)
    (args : Tup Val sig) (h : NvKit.opCodeIsDet c = true) :
    opCodeDetAt c args = true := by
  cases c <;> first | rfl | cases h

private theorem liftFloatRel1_of_noNaN
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) {r : Val t} (post : Val t → Prop),
      floatNoNaN1 op t a = true →
      evalFloat1 op t a = some r →
      post r →
      liftFloatRel1 op t a post
  | .float f, a, r, post, hno, hev, hp => by
    dsimp only [floatNoNaN1] at hno
    cases hnan : (op f.format (unpackFloat f a)).isNaN with
    | true => rw [hnan] at hno; cases hno
    | false =>
      dsimp only [evalFloat1, evalFloatLeaf1] at hev
      rw [ite_eq_right (by rw [hnan]; decide)] at hev
      cases hev
      dsimp only [liftFloatRel1, floatResultWp]
      rw [ite_eq_right (by rw [hnan]; decide)]
      exact hp
  | .pair s u, a, r, post, hno, hev, hp => by
    have hp2 : floatNoNaN1 op s a.1 = true ∧ floatNoNaN1 op u a.2 = true :=
      Bool.and_eq_true_iff.mp hno
    dsimp only [evalFloat1, Option.bind_eq_bind, Pure.pure] at hev
    cases h1 : evalFloat1 op s a.1 with
    | none => rw [h1] at hev; cases hev
    | some r1 =>
      cases h2 : evalFloat1 op u a.2 with
      | none => rw [h1, h2] at hev; cases hev
      | some r2 =>
        rw [h1, h2] at hev; cases hev
        exact liftFloatRel1_of_noNaN op s a.1 _ hp2.1 h1
          (liftFloatRel1_of_noNaN op u a.2 _ hp2.2 h2 hp)
  | .bool, _, _, _, _, hev, hp => by cases hev; exact hp
  | .bits _, _, _, _, _, hev, hp => by cases hev; exact hp

private theorem liftFloatRel2_of_noNaN
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) {r : Val t} (post : Val t → Prop),
      floatNoNaN2 op t a b = true →
      evalFloat2 op t a b = some r →
      post r →
      liftFloatRel2 op t a b post
  | .float f, a, b, r, post, hno, hev, hp => by
    dsimp only [floatNoNaN2] at hno
    cases hnan : (op f.format (unpackFloat f a) (unpackFloat f b)).isNaN with
    | true => rw [hnan] at hno; cases hno
    | false =>
      dsimp only [evalFloat2, evalFloatLeaf2] at hev
      rw [ite_eq_right (by rw [hnan]; decide)] at hev
      cases hev
      dsimp only [liftFloatRel2, floatResultWp]
      rw [ite_eq_right (by rw [hnan]; decide)]
      exact hp
  | .pair s u, a, b, r, post, hno, hev, hp => by
    have hp2 : floatNoNaN2 op s a.1 b.1 = true ∧ floatNoNaN2 op u a.2 b.2 = true :=
      Bool.and_eq_true_iff.mp hno
    dsimp only [evalFloat2, Option.bind_eq_bind, Pure.pure] at hev
    cases h1 : evalFloat2 op s a.1 b.1 with
    | none => rw [h1] at hev; cases hev
    | some r1 =>
      cases h2 : evalFloat2 op u a.2 b.2 with
      | none => rw [h1, h2] at hev; cases hev
      | some r2 =>
        rw [h1, h2] at hev; cases hev
        exact liftFloatRel2_of_noNaN op s a.1 b.1 _ hp2.1 h1
          (liftFloatRel2_of_noNaN op u a.2 b.2 _ hp2.2 h2 hp)
  | .bool, _, _, _, _, _, hev, hp => by cases hev; exact hp
  | .bits _, _, _, _, _, _, hev, hp => by cases hev; exact hp

private theorem liftFloatRel3_of_noNaN
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) {r : Val t} (post : Val t → Prop),
      floatNoNaN3 op t a b c = true →
      evalFloat3 op t a b c = some r →
      post r →
      liftFloatRel3 op t a b c post
  | .float f, a, b, c, r, post, hno, hev, hp => by
    dsimp only [floatNoNaN3] at hno
    cases hnan : (op f.format (unpackFloat f a) (unpackFloat f b) (unpackFloat f c)).isNaN with
    | true => rw [hnan] at hno; cases hno
    | false =>
      dsimp only [evalFloat3, evalFloatLeaf3] at hev
      rw [ite_eq_right (by rw [hnan]; decide)] at hev
      cases hev
      dsimp only [liftFloatRel3, floatResultWp]
      rw [ite_eq_right (by rw [hnan]; decide)]
      exact hp
  | .pair s u, a, b, c, r, post, hno, hev, hp => by
    have hp2 : floatNoNaN3 op s a.1 b.1 c.1 = true ∧ floatNoNaN3 op u a.2 b.2 c.2 = true :=
      Bool.and_eq_true_iff.mp hno
    dsimp only [evalFloat3, Option.bind_eq_bind, Pure.pure] at hev
    cases h1 : evalFloat3 op s a.1 b.1 c.1 with
    | none => rw [h1] at hev; cases hev
    | some r1 =>
      cases h2 : evalFloat3 op u a.2 b.2 c.2 with
      | none => rw [h1, h2] at hev; cases hev
      | some r2 =>
        rw [h1, h2] at hev; cases hev
        exact liftFloatRel3_of_noNaN op s a.1 b.1 c.1 _ hp2.1 h1
          (liftFloatRel3_of_noNaN op u a.2 b.2 c.2 _ hp2.2 h2 hp)
  | .bool, _, _, _, _, _, _, hev, hp => by cases hev; exact hp
  | .bits _, _, _, _, _, _, _, hev, hp => by cases hev; exact hp

private theorem convertFloat_of_noNaN (src dst : Fmt) (b : BitVec src.width)
    (post : BitVec dst.width → Prop)
    (hno : convertFloatNoNaN src b = true) (hp : post (evalConvertFloat src dst b)) :
    convertFloat src dst b post := by
  unfold convertFloatNoNaN at hno
  unfold convertFloat
  unfold evalConvertFloat at hp
  cases hu : unpackFloat src b with
  | notANumber => rw [hu] at hno; cases hno
  | zero s => rw [hu] at hp; exact hp
  | infinity s => rw [hu] at hp; exact hp
  | finite s m e h => rw [hu] at hp; exact hp

private theorem convertFloatTree_of_noNaN :
    ∀ (s d : Ty) (a : Val s) (post : Val d → Prop),
      convertFloatTreeNoNaN s d a = true →
      post (evalConvertFloatTree s d a) →
      convertFloatTree s d a post
  | .float f, .float g, a, post, hno, hp =>
      convertFloat_of_noNaN f g a post hno hp
  | .pair s1 s2, .pair d1 d2, (a1, a2), post, hno, hp => by
      have hp2 : convertFloatTreeNoNaN s1 d1 a1 = true ∧ convertFloatTreeNoNaN s2 d2 a2 = true :=
        Bool.and_eq_true_iff.mp hno
      exact convertFloatTree_of_noNaN s1 d1 a1 _ hp2.1
        (convertFloatTree_of_noNaN s2 d2 a2 _ hp2.2 hp)
  | .bool, .bool, _, _, _, hp | .bool, .bits _, _, _, _, hp
  | .bool, .float _, _, _, _, hp | .bool, .pair _ _, _, _, _, hp
  | .bits _, .bool, _, _, _, hp | .bits _, .bits _, _, _, _, hp
  | .bits _, .float _, _, _, _, hp | .bits _, .pair _ _, _, _, _, hp
  | .float _, .bool, _, _, _, hp | .float _, .bits _, _, _, _, hp
  | .float _, .pair _ _, _, _, _, hp
  | .pair _ _, .bool, _, _, _, hp | .pair _ _, .bits _, _, _, _, hp
  | .pair _ _, .float _, _, _, _, hp => hp

/-- **All-67-OpCode Completeness (`opCode_wp_of_detAt`):**
For EVERY `OpCode` (including ALL 15 float opcodes!), whenever `opCodeDetAt c args = true` and
`c.eval? args = some res`, `post res` implies `c.wp args post`! -/
public theorem opCode_wp_of_detAt :
    {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {res : Tup Val rs} → (post : Tup Val rs → Prop) →
    opCodeDetAt c args = true → c.eval? args = some res → post res → c.wp args post
  | _, _, .fadd t, (a, b, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat2 Float.Model.UnpackedFloat.add t a b with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel2_of_noNaN _ t a b (fun x => post (x, ())) hno hr hp
  | _, _, .fsub t, (a, b, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat2 Float.Model.UnpackedFloat.sub t a b with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel2_of_noNaN _ t a b (fun x => post (x, ())) hno hr hp
  | _, _, .fmul t, (a, b, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat2 Float.Model.UnpackedFloat.mul t a b with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel2_of_noNaN _ t a b (fun x => post (x, ())) hno hr hp
  | _, _, .fdiv t, (a, b, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat2 Float.Model.UnpackedFloat.div t a b with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel2_of_noNaN _ t a b (fun x => post (x, ())) hno hr hp
  | _, _, .ffma t, (a, b, c, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat3 Float.Model.UnpackedFloat.fma t a b c with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel3_of_noNaN _ t a b c (fun x => post (x, ())) hno hr hp
  | _, _, .fsqrt t, (a, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?, Option.map] at hev
    cases hr : evalFloat1 Float.Model.UnpackedFloat.sqrt t a with
    | none => rw [hr] at hev; cases hev
    | some r =>
      rw [hr] at hev; cases hev
      exact liftFloatRel1_of_noNaN _ t a (fun x => post (x, ())) hno hr hp
  | _, _, .fneg _, (_, ()), _, _, _, hev, hp
  | _, _, .fabs _, (_, ()), _, _, _, hev, hp
  | _, _, .uitofp _ _, (_, ()), _, _, _, hev, hp
  | _, _, .sitofp _ _, (_, ()), _, _, _, hev, hp => by
    dsimp only [OpCode.eval?] at hev; cases hev; exact hp
  | _, _, .fcmp _ _ _ rfl, (_, _, ()), _, _, _, hev, hp => by
    dsimp only [OpCode.eval?] at hev; simp only [cast_eq] at hev; cases hev; exact hp
  | _, _, .fcvt f g, (a, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?] at hev; cases hev
    exact convertFloat_of_noNaN f g a (fun x => post (x, ())) hno hp
  | _, _, .vfcvt s d, (a, ()), _, post, hno, hev, hp => by
    dsimp only [OpCode.eval?] at hev; cases hev
    exact convertFloatTree_of_noNaN s d a (fun x => post (x, ())) hno hp
  | _, _, .fptoui f n, (a, ()), _, post, hno, hev, hp => by
    dsimp only [opCodeDetAt, fptouiInRange] at hno
    dsimp only [OpCode.eval?] at hev
    dsimp only [OpCode.wp]
    cases ht : truncToInt (unpackFloat f a) with
    | none => rw [ht] at hno; cases hno
    | some z =>
      rw [ht] at hno hev
      have hrg : 0 ≤ z ∧ z < (2 ^ n : Int) := of_decide_eq_true hno
      simp only [hrg, and_self, ↓reduceIte, Option.some.injEq] at hev ⊢
      subst hev; exact hp
  | _, _, .fptosi f n, (a, ()), _, post, hno, hev, hp => by
    dsimp only [opCodeDetAt, fptosiInRange] at hno
    dsimp only [OpCode.eval?] at hev
    dsimp only [OpCode.wp]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte] at hno; cases hno
    · simp only [hn0, ↓reduceIte] at hno hev ⊢
      cases ht : truncToInt (unpackFloat f a) with
      | none => rw [ht] at hno; cases hno
      | some z =>
        rw [ht] at hno hev
        have hrg : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) := of_decide_eq_true hno
        simp only [hrg, and_self, ↓reduceIte, Option.some.injEq] at hev ⊢
        subst hev; exact hp
  | _, _, .copy _, args, _, post, _, hev, hp
  | _, _, .add _, args, _, post, _, hev, hp | _, _, .sub _, args, _, post, _, hev, hp
  | _, _, .mul _, args, _, post, _, hev, hp | _, _, .neg _, args, _, post, _, hev, hp
  | _, _, .and _, args, _, post, _, hev, hp | _, _, .or _, args, _, post, _, hev, hp
  | _, _, .xor _, args, _, post, _, hev, hp | _, _, .not _, args, _, post, _, hev, hp
  | _, _, .ternlog _ _, args, _, post, _, hev, hp
  | _, _, .shl _, args, _, post, _, hev, hp | _, _, .lshr _, args, _, post, _, hev, hp
  | _, _, .ashr _, args, _, post, _, hev, hp | _, _, .rotl _, args, _, post, _, hev, hp
  | _, _, .rotr _, args, _, post, _, hev, hp
  | _, _, .fshl _, args, _, post, _, hev, hp | _, _, .fshr _, args, _, post, _, hev, hp
  | _, _, .bswap _, args, _, post, _, hev, hp
  | _, _, .clz _, args, _, post, _, hev, hp | _, _, .cls _, args, _, post, _, hev, hp
  | _, _, .rbit _, args, _, post, _, hev, hp | _, _, .ctz _, args, _, post, _, hev, hp
  | _, _, .popcnt _, args, _, post, _, hev, hp
  | _, _, .cmp _ _ _ _, args, _, post, _, hev, hp
  | _, _, .select _, args, _, post, _, hev, hp
  | _, _, .blend _ _ _, args, _, post, _, hev, hp
  | _, _, .zext _ _, args, _, post, _, hev, hp | _, _, .sext _ _, args, _, post, _, hev, hp
  | _, _, .trunc _ _, args, _, post, _, hev, hp | _, _, .ofBool _, args, _, post, _, hev, hp
  | _, _, .addc _, args, _, post, _, hev, hp | _, _, .subb _, args, _, post, _, hev, hp
  | _, _, .umulw _, args, _, post, _, hev, hp | _, _, .smulw _, args, _, post, _, hev, hp
  | _, _, .udiv _, args, _, post, _, hev, hp | _, _, .sdiv _, args, _, post, _, hev, hp
  | _, _, .urem _, args, _, post, _, hev, hp | _, _, .srem _, args, _, post, _, hev, hp
  | _, _, .udiv0 _, args, _, post, _, hev, hp | _, _, .sdiv0 _, args, _, post, _, hev, hp
  | _, _, .urem0 _, args, _, post, _, hev, hp | _, _, .srem0 _, args, _, post, _, hev, hp
  | _, _, .mkpair _ _, args, _, post, _, hev, hp | _, _, .unpair _ _, args, _, post, _, hev, hp
  | _, _, .bitcast _ _ _, args, _, post, _, hev, hp
  | _, _, .shufd _ _, args, _, post, _, hev, hp | _, _, .shufb _, args, _, post, _, hev, hp
  | _, _, .alignr _ _, args, _, post, _, hev, hp | _, _, .blendw _ _, args, _, post, _, hev, hp
  | _, _, .sha256rnds2, args, _, post, _, hev, hp
  | _, _, .sha256msg1, args, _, post, _, hev, hp
  | _, _, .sha256msg2, args, _, post, _, hev, hp
  | _, _, .pcmpMask _ _, args, _, post, _, hev, hp
  | _, _, .vmovemask _, args, _, post, _, hev, hp
  | _, _, .splat _ _, args, _, post, _, hev, hp
  | _, _, .insertLane _ _ _, args, _, post, _, hev, hp
  | _, _, .extractLane _ _ _, args, _, post, _, hev, hp
  | _, _, .perm128 _ _, args, _, post, _, hev, hp
  | _, _, .permd _ _, args, _, post, _, hev, hp
  | _, _, .prefetch _, args, _, post, _, hev, hp
  | _, _, .declassify _, args, _, post, _, hev, hp =>
    NvKit.opCode_wp_of_det_eval? _ args post rfl hev hp

/-- Exact operational equivalence when `opCodeDetAt c args = true`. -/
public theorem opCode_wp_iff_of_detAt {sig rs : List Ty} (c : OpCode sig rs) (args : Tup Val sig)
    (post : Tup Val rs → Prop) (hdet : opCodeDetAt c args = true) :
    c.wp args post ↔ ∃ res, c.eval? args = some res ∧ post res :=
  ⟨fun h => OpCode.eval?_of_wp c args h,
   fun ⟨_, hev, hp⟩ => opCode_wp_of_detAt c args post hdet hev hp⟩

/-! ## 2. Unified NaN-Free Deterministic-Trace Interpreter & `moduleOk_orRunDet` (`0` `opsDet`) -/

/-- Evaluate `op` only when `opCodeDetAt op.code vargs = true`. -/
@[expose] public def evalOpDet (vs : List ((t : Ty) × Val t)) {rs : List Ty} (op : Op K rs) :
    Option (Tup Val rs) := do
  let vargs ← evalArgs vs op.args
  if opCodeDetAt op.code vargs then op.code.eval? vargs else none

/-- Unified NaN-free deterministic-trace interpreter parameterized over a callee lookup table. -/
@[expose] public def interpFlatDetWith
    (lookup : Sym → (as bs : List Ty) → Option (TFlat bs))
    (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) : InterpResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOpDet vs op with
      | some r => interpFlatDetWith lookup fuel ls (pushTup r vs) k m
      | none => .ub
    | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .hlt => .ub
    | .stackalloc _ _ _ _ _ => .outOfFuel
    | .load t a k =>
      match evalArg vs a with
      | some a_val =>
        match loadVal m t a_val with
        | some v => interpFlatDetWith lookup fuel ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match evalArg vs v, evalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => interpFlatDetWith lookup fuel ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgs vs args with
      | some vargs =>
        match lookup f as bs with
        | some calleeTf =>
          match interpFlatDetWith lookup fuel [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => interpFlatDetWith lookup fuel ls (pushTup rets vs) k m'
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs idx, evalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookup f as bs with
          | some calleeTf =>
            match interpFlatDetWith lookup fuel [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpFlatDetWith lookup fuel ls (pushTup rets vs) k m'
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .jnz c t e =>
      match evalArg vs c with
      | some true => interpFlatDetWith lookup fuel ls vs t m
      | some false => interpFlatDetWith lookup fuel ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgs vs args with
      | some vargs =>
        match lookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts ts' with
          | isTrue hts =>
              interpFlatDetWith lookup fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m
          | isFalse _ => .ub
        | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match evalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .group bodies k =>
      interpFlatDetWith lookup fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m

@[expose] public def modLookupTFlat (M : Module) (f : Sym) (as bs : List Ty) : Option (TFlat bs) :=
  (lookupFn M f as bs).map reifyFunc

public abbrev interpFlatDet (M : Module) :=
  interpFlatDetWith (modLookupTFlat M)

public abbrev specInterpFlatDet (fm : FlatModule) :=
  interpFlatDetWith (lookupFnLinear fm)

@[expose] public def interpFuncDet (M : Module) (fuel : Nat) {as rs : List Ty}
    (f : Func as rs) (args : Tup Val as) (m : Mem 64) : InterpResult rs :=
  interpFlatDet M fuel [] (pushTup args []) (reifyFunc f) m

@[expose] public def interpFnDet (M : Module) (fuel : Nat) (fn : Fn)
    (args : Tup Val fn.as) (m : Mem 64) : InterpResult fn.rs :=
  interpFuncDet M fuel fn.body args m

/-- Spec-level 3-`ByteArray` NaN-free deterministic call evaluator over `FlatModule`. -/
@[expose] public def interpQbe3CallDet (fm : FlatModule) (fn : Sym) (b0 b1 b2 : ByteArray)
    (fuel : Nat) : Option Qbe3Out :=
  match lookupFnLinear fm fn qbe3Sig [i64] with
  | some body =>
    match specInterpFlatDet fm fuel [] (pushTup (qbe3Args b0 b1 b2) []) body
        (qbe3InitMem b0 b1 b2) with
    | .ok rets m' => qbe3ReadOut b0 b1 b2 rets m'
    | _ => none
  | none => none

/-- Monotonicity of `interpFlatDetWith` in fuel. -/
public theorem interpFlatDetWith_mono {lookup : Sym → (as bs : List Ty) → Option (TFlat bs)} :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
        {tf : TFlat rs} {m : Mem 64},
        interpFlatDetWith lookup fuel₁ ls vs tf m ≠ .outOfFuel →
        interpFlatDetWith lookup fuel₂ ls vs tf m = interpFlatDetWith lookup fuel₁ ls vs tf m
  | 0, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, fuel₂, hle, _, ls, vs, tf, m, hne => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    have hf : fuel₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    cases tf with
    | let_ op k =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases hop : evalOpDet vs op with
      | none => rfl
      | some r => rw [hop] at hne; exact interpFlatDetWith_mono hf hne
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | hlt | ret _ | exit _ _ => rfl
    | stackalloc _ _ _ _ _ => exact False.elim (hne rfl)
    | load t a k =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases ha : evalArg vs a with
      | none => rfl
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : loadVal m t av with
        | none => rfl
        | some v => rw [hl] at hne; exact interpFlatDetWith_mono hf hne
    | store v a k =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases hv : evalArg vs v with
      | none => rfl
      | some vv =>
        cases ha : evalArg vs a with
        | none => rfl
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          cases hl : m.loadInt av _ with
          | none => rfl
          | some _ => rw [hl] at hne; exact interpFlatDetWith_mono hf hne
    | call f bs args k =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookup f _ bs with
        | none => rfl
        | some calleeTf =>
          rw [hl] at hne; dsimp only at hne ⊢
          cases hc : interpFlatDetWith lookup fuel₁ [] (pushTup vargs []) calleeTf m with
          | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
          | ub | exit _ _ _ =>
            rw [interpFlatDetWith_mono hf (by rw [hc]; intro x; cases x), hc]
          | ok rets m1 =>
            rw [hc] at hne
            rw [interpFlatDetWith_mono hf (by rw [hc]; intro x; cases x), hc]
            exact interpFlatDetWith_mono hf hne
    | callTable tbl bs idx args k =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases hi : evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            rw [htgt] at hne; dsimp only at hne ⊢
            cases hl : lookup f _ bs with
            | none => rfl
            | some calleeTf =>
              rw [hl] at hne; dsimp only at hne ⊢
              cases hc : interpFlatDetWith lookup fuel₁ [] (pushTup vargs []) calleeTf m with
              | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
              | ub | exit _ _ _ =>
                rw [interpFlatDetWith_mono hf (by rw [hc]; intro x; cases x), hc]
              | ok rets m1 =>
                rw [hc] at hne
                rw [interpFlatDetWith_mono hf (by rw [hc]; intro x; cases x), hc]
                exact interpFlatDetWith_mono hf hne
    | jnz c t e =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases hc : evalArg vs c with
      | none => rfl
      | some b => rw [hc] at hne; cases b <;> exact interpFlatDetWith_mono hf hne
    | jump j args =>
      dsimp only [interpFlatDetWith] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hd : listTyDecEq _ ts' with
          | isFalse => rfl
          | isTrue hts => rw [hd] at hne; exact interpFlatDetWith_mono hf hne
    | group _ _ => dsimp only [interpFlatDetWith] at hne ⊢; exact interpFlatDetWith_mono hf hne

/-- Lookup congruence for `interpFlatDetWith`. -/
private theorem interpFlatDetWith_congr {l1 l2 : Sym → (as bs : List Ty) → Option (TFlat bs)}
    (heq : ∀ f as bs, l1 f as bs = l2 f as bs) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      interpFlatDetWith l1 fuel ls vs tf m = interpFlatDetWith l2 fuel ls vs tf m := by
  have hfun : l1 = l2 := funext fun f => funext fun as => funext fun bs => heq f as bs
  subst hfun; intros; rfl

private theorem lookupFnLinearLoop_eq_find?_nodup_det (fns : List Fn) (i : Nat)
    (arr : Array FlatFn) (harr : arr.toList = fns.map FlatFn.ofFn) (hi : i ≤ fns.length)
    (hnd : ((fns.drop i).map Fn.name).Nodup) (f : Sym) (as bs : List Ty) :
    lookupFnLinearLoop arr i f as bs =
      Option.map reifyFunc
        (match (fns.drop i).find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
            Ty.listBeq fn.rs bs) with
         | some fn =>
           match listTyDecEq fn.as as, listTyDecEq fn.rs bs with
           | isTrue h1, isTrue h2 => some (h1 ▸ h2 ▸ fn.body)
           | _, _ => none
         | none => none) := by
  have hlen : arr.size = fns.length := by
    have h1 := congrArg List.length harr; simpa [Array.length_toList] using h1
  by_cases hlt : i < fns.length
  · have hlt_arr : i < arr.size := by omega
    have hget : arr[i] = FlatFn.ofFn fns[i] := by
      have h1 : arr.toList[i]'(by rw [Array.length_toList]; exact hlt_arr) =
          (fns.map FlatFn.ofFn)[i]'(by simp; exact hlt) := by congr 1
      simpa using h1
    have hdrop : fns.drop i = fns[i] :: fns.drop (i + 1) := List.drop_eq_getElem_cons hlt
    unfold lookupFnLinearLoop
    rw [dite_eq_left hlt_arr, hget]; dsimp only [FlatFn.ofFn]; rw [hdrop]
    by_cases hnm : (fns[i].name == f) = true
    · have hnm_eq : fns[i].name = f := beq_iff_eq.mp hnm
      have hnot_tail : f ∉ (fns.drop (i + 1)).map Fn.name := by
        rw [hdrop, List.map_cons, List.nodup_cons] at hnd; rw [← hnm_eq]; exact hnd.1
      have hnone_tail :
          (fns.drop (i + 1)).find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
            Ty.listBeq fn.rs bs) = none := by
        cases hf : (fns.drop (i + 1)).find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
            Ty.listBeq fn.rs bs) with
        | none => rfl
        | some fn =>
          have hp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact False.elim (hnot_tail (hp.1.1 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)))
      by_cases hsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
      · simp only [hnm, hsig, ↓reduceIte]
        rw [List.find?_cons_of_pos (by
          change (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          rw [Bool.and_assoc, hnm, Bool.true_and]; exact hsig)]
        have hda : listTyDecEq fns[i].as as =
            isTrue (Ty.listBeq_iff_eq.mp (Bool.and_eq_true_iff.mp hsig).1) := by
          cases listTyDecEq fns[i].as as with
          | isTrue _ => rfl
          | isFalse hn => exact absurd (Ty.listBeq_iff_eq.mp (Bool.and_eq_true_iff.mp hsig).1) hn
        have hdr : listTyDecEq fns[i].rs bs =
            isTrue (Ty.listBeq_iff_eq.mp (Bool.and_eq_true_iff.mp hsig).2) := by
          cases listTyDecEq fns[i].rs bs with
          | isTrue _ => rfl
          | isFalse hn => exact absurd (Ty.listBeq_iff_eq.mp (Bool.and_eq_true_iff.mp hsig).2) hn
        dsimp only
        rw [hda, hdr]
        cases h1 : listTyDecEq fns[i].as as with
        | isFalse _ => rw [hda] at h1; cases h1
        | isTrue ha =>
          cases h2 : listTyDecEq fns[i].rs bs with
          | isFalse _ => rw [hdr] at h2; cases h2
          | isTrue hr => cases ha; cases hr; rfl
      · have hfsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = false :=
          Bool.eq_false_iff.mpr hsig
        simp only [hnm, hsig, Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_cons_of_neg (by
          change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          rw [Bool.and_assoc, hfsig, Bool.and_false]; simp), hnone_tail]
        rfl
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte]
      rw [List.find?_cons_of_neg (by
        change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
        simp [hnm])]
      rw [hdrop, List.map_cons, List.nodup_cons] at hnd
      exact lookupFnLinearLoop_eq_find?_nodup_det fns (i + 1) arr harr (by omega) hnd.2 f as bs
  · have heq : i = fns.length := by omega
    subst heq; unfold lookupFnLinearLoop
    rw [dite_eq_right (by omega : ¬ fns.length < arr.size)]
    simp only [List.drop_length, List.find?, Option.map_none]
termination_by fns.length - i

private theorem lookupFnLinear_ofModule_eq_modLookupTFlat {M : Module} (hnd : M.namesNodup)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinear (FlatModule.ofModule M) f as bs = modLookupTFlat M f as bs := by
  have hnd_fns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have h := lookupFnLinearLoop_eq_find?_nodup_det M.fns 0 (FlatModule.ofModule M).fns
    (FlatModule.ofModule_refines M) (Nat.zero_le _) hnd_fns f as bs
  simp only [List.drop_zero] at h
  exact h

/-- Exact equivalence `specInterpFlatDet (FlatModule.ofModule M) = interpFlatDet M`. -/
public theorem specInterpFlatDet_ofModule_eq_interpFlatDet {M : Module} (hnd : M.namesNodup)
    (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) :
    specInterpFlatDet (FlatModule.ofModule M) fuel ls vs tf m =
      interpFlatDet M fuel ls vs tf m :=
  interpFlatDetWith_congr (lookupFnLinear_ofModule_eq_modLookupTFlat hnd) fuel ls vs tf m

/-- Memory-domain preservation of `interpFlatDetWith`. -/
private theorem mem_subset_storeMem_det {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (k : BitVec 64) (hk : k ∈ m) : k ∈ storeMem m t a v := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl hk

private theorem interpFlatDetWith_mem_subset
    {lookup : Sym → (as bs : List Ty) → Option (TFlat bs)} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (rets : Tup Val rs),
      interpFlatDetWith lookup fuel ls vs tf m = .ok rets m' →
      ∀ k ∈ m, k ∈ m'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, ls, vs, tf, m, m', rets, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlatDetWith] at h
      cases hop : evalOpDet vs op with
      | none => rw [hop] at h; cases h
      | some r =>
        rw [hop] at h
        exact interpFlatDetWith_mem_subset fuel ls (pushTup r vs) k m m' rets h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => cases h
    | exit _ args =>
      dsimp only [interpFlatDetWith] at h; cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | ret vs' =>
      dsimp only [interpFlatDetWith] at h
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at h; cases h
      | some _ => rw [ha] at h; cases h; intro addr haddr; exact haddr
    | load t a k =>
      dsimp only [interpFlatDetWith] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h
          exact interpFlatDetWith_mem_subset fuel ls (⟨t, v⟩ :: vs) k m m' rets h
    | store v a k =>
      dsimp only [interpFlatDetWith] at h
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h; intro addr haddr
            exact interpFlatDetWith_mem_subset fuel ls vs k (storeMem m _ av vv) m' rets h addr
              (mem_subset_storeMem_det addr haddr)
    | call f bs args k =>
      dsimp only [interpFlatDetWith] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookup f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeTf =>
          rw [hl] at h; dsimp only at h
          cases hc : interpFlatDetWith lookup fuel [] (pushTup vargs []) calleeTf m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rc m1 =>
            rw [hc] at h; intro addr haddr
            exact interpFlatDetWith_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
              (interpFlatDetWith_mem_subset fuel [] (pushTup vargs []) calleeTf m m1 rc hc
                addr haddr)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlatDetWith] at h
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h
          cases ht : tbl.targets[vidx.toNat]? with
          | none => rw [ht] at h; cases h
          | some f =>
            rw [ht] at h; dsimp only at h
            cases hl : lookup f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeTf =>
              rw [hl] at h; dsimp only at h
              cases hc : interpFlatDetWith lookup fuel [] (pushTup vargs []) calleeTf m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rc m1 =>
                rw [hc] at h; intro addr haddr
                exact interpFlatDetWith_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
                  (interpFlatDetWith_mem_subset fuel [] (pushTup vargs []) calleeTf m m1 rc hc
                    addr haddr)
    | jnz c t e =>
      dsimp only [interpFlatDetWith] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b
        · exact interpFlatDetWith_mem_subset fuel ls vs e m m' rets h
        · exact interpFlatDetWith_mem_subset fuel ls vs t m m' rets h
    | @jump ts j args =>
      dsimp only [interpFlatDetWith] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h
          cases hd : listTyDecEq ts ts' with
          | isFalse _ => rw [hd] at h; cases h
          | isTrue hts =>
            rw [hd] at h
            exact interpFlatDetWith_mem_subset fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b
              m m' rets h
    | group bodies k =>
      dsimp only [interpFlatDetWith] at h
      exact interpFlatDetWith_mem_subset fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k
        m m' rets h

/-! ### Completeness of `interpFlatDet` (`runDetEnv` & `moduleOk_orRunDet`, `0` `opsDet`!) -/

/-- Operational specification environment on `Mem 64` backed by NaN-free `interpFuncDet`. -/
@[expose] public def runDetEnv (M : Module) : Env :=
  fun f as bs xs m Q X =>
    ∃ (fnBody : Func as bs) (fuel : Nat) (res : InterpResult bs),
      lookupFn M f as bs = some fnBody ∧
      interpFuncDet M fuel fnBody xs m = res ∧
      res ≠ .outOfFuel ∧
      InterpOk Q X res

private def runDetEnvLt (M : Module) (bound : Nat) : Env :=
  fun f as bs xs m Q X =>
    ∃ (fnBody : Func as bs) (fuel : Nat) (res : InterpResult bs),
      fuel < bound ∧
      lookupFn M f as bs = some fnBody ∧
      interpFuncDet M fuel fnBody xs m = res ∧
      res ≠ .outOfFuel ∧
      InterpOk Q X res

private theorem denoteArg_of_evalArg_det {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {v : Val t} (h : evalArg vs a = some v) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | var _ => dsimp only [evalArg] at h; exact ⟨.var v, by dsimp only [denoteArg]; rw [h], rfl⟩
  | imm _ => cases h; exact ⟨.imm v, rfl, rfl⟩

private theorem denoteArgs_of_evalArgs_det {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {vargs : Tup Val ts} →
    evalArgs vs args = some vargs →
    ∃ dargs : Tup (Arg Val) ts, denoteArgs vs args = some dargs ∧ vals dargs = vargs
  | [], (), (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), _, h => by
    dsimp only [evalArgs, Option.bind_eq_bind] at h
    cases h1 : evalArg vs a with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : evalArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some vs' =>
        rw [h1, h2] at h; cases h
        obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg_det h1
        obtain ⟨das, hdas, hvas⟩ := denoteArgs_of_evalArgs_det h2
        exact ⟨(da, das), by dsimp only [denoteArgs]; rw [hda, hdas], Prod.ext hva hvas⟩

private inductive WpDetEntriesRel (M : Module) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (ls_tgt : List (GroupFrame rs))
    (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpDetEntriesRel M fuel Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      (∀ f < fuel, ∀ (xs : Tup Val _ts) m' (res : InterpResult rs),
        interpFlatDet M f ls_tgt (pushTup xs vs_saved) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res → J xs m') →
      WpDetEntriesRel M fuel Q X ls_tgt vs_saved entries seg →
      WpDetEntriesRel M fuel Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem wpDetEntriesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpDetEntriesRel M fuel' Q X ls_tgt vs_saved entries seg) :
    WpDetEntriesRel M fuel Q X ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem wpDetEntriesRel_append {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : WpDetEntriesRel M fuel Q X ls_tgt vs_saved e1 s1)
    (h2 : WpDetEntriesRel M fuel Q X ls_tgt vs_saved e2 s2) :
    WpDetEntriesRel M fuel Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem wpDetEntriesRel_length {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpDetEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with | nil => rfl | cons _ _ _ _ ih => simp [ih]

private theorem wpDetEntriesRel_listGet? {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : WpDetEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts',
          ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
            interpFlatDet M f ls_tgt (pushTup xs vs_saved) b m' = res →
            res ≠ .outOfFuel → InterpOk Q X res → (h ▸ J) xs m'
      | none, none => True
      | _, _ => False
  | 0 => by cases hrel with | nil => trivial | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by cases hrel with | nil => trivial | cons _ _ _ hrest =>
      exact wpDetEntriesRel_listGet? hrest idx

private theorem wpDetEntriesRel_of_closed {M : Module} {fuel : Nat} {rs : List Ty}
    {Γ : Env} {Q : Post rs} {X : XPost}
    {frame_ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {ls_d' : List ((_ts : List Ty) × Cont _ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') Js →
    (∀ {ts : List Ty} (b : TFlat rs) (f : Nat), f < fuel →
      ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
        interpFlatDet M f frame_ls (pushTup xs vs) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res →
        wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m') →
    WpDetEntriesRel M fuel Q X frame_ls vs (pushTBlocks bodies []) (pushTup Js [])
  | [], .nil, (), _, _ => .nil
  | ts :: _, .cons b bs, (J, Js), hcl, hIH => by
    change WpDetEntriesRel M fuel Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup Js [⟨ts, J⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩], pushTup_append Js [⟨ts, J⟩]]
    exact wpDetEntriesRel_append
      (wpDetEntriesRel_of_closed bs Js hcl.2 hIH)
      (.cons b J (fun f hf xs m' res hrun hne hok =>
        hcl.1 xs m' (hIH b f hf xs m' res hrun hne hok)) .nil)

private inductive WpDetFramesRel (M : Module) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpDetFramesRel M fuel Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      WpDetEntriesRel M fuel Q X (frame :: rest) frame.vs frame.entries seg →
      WpDetFramesRel M fuel Q X rest ls_d' →
      WpDetFramesRel M fuel Q X (frame :: rest) (seg ++ ls_d')

private theorem wpDetFramesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : WpDetFramesRel M fuel' Q X ls_i ls_d) :
    WpDetFramesRel M fuel Q X ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (wpDetEntriesRel_mono hle hE) ih

private theorem wpDetFramesRel_lookup {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : WpDetFramesRel M fuel Q X ls_i ls_d) :
    ∀ {ts : List Ty} {j : Nat} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
          interpFlatDet M f ls_tgt (pushTup xs vs_tgt) b m' = res →
          res ≠ .outOfFuel → InterpOk Q X res → J xs m' := by
  induction hrel with
  | nil => intro _ _ _ _ _ hlook; cases hlook
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hlook
    have hlen : frame.entries.length = seg.length := wpDetEntriesRel_length hEntries
    dsimp only [lookupLabel] at hlook
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte] at hlook
      have hget := wpDetEntriesRel_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none => rw [hg1] at hlook; cases hlook
      | some entry =>
        rcases entry with ⟨ts_e, b_e⟩
        rw [hg1] at hlook hget; cases hlook
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hget; exact hget.elim
        | some entry' =>
          rcases entry' with ⟨ts_s, J⟩; rw [hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          refine ⟨J, ?_, hJ⟩
          dsimp only [lookupL]; rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt), hg2]
          dsimp only [castListTy]
          cases listTyDecEq ts ts with
          | isFalse hne => exact absurd rfl hne
          | isTrue _ => rfl
    · simp only [hj_lt, ↓reduceIte] at hlook
      obtain ⟨J, hl, hJ⟩ := ih hlook
      refine ⟨J, ?_, hJ⟩
      dsimp only [lookupL] at hl ⊢
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt), ← hlen]
      exact hl

private theorem interpFlatDet_complete_bound {M : Module} {Γ : Env} :
    (fuel : Nat) →
    (∀ f as bs xs m P E, runDetEnvLt M fuel f as bs xs m P E → Γ f as bs xs m P E) →
    ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) (res : InterpResult rs),
      WpDetFramesRel M fuel Q X ls_i ls_d →
      interpFlatDet M fuel ls_i vs tf m = res →
      res ≠ .outOfFuel →
      InterpOk Q X res →
      wp Γ Q X (denote Val Cont tf vs ls_d) m := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro hΓ rs Q X ls_i ls_d vs tf m res hFrel hrun hne hok
    have ih' : ∀ f < fuel, ∀ {rs' : List Ty} (Q' : Post rs') (X' : XPost)
        (ls_i' : List (GroupFrame rs')) (ls_d' : List ((ts : List Ty) × Cont ts))
        (vs' : List ((t : Ty) × Val t)) (tf' : TFlat rs') (m' : Mem 64)
        (res' : InterpResult rs'),
        WpDetFramesRel M f Q' X' ls_i' ls_d' →
        interpFlatDet M f ls_i' vs' tf' m' = res' → res' ≠ .outOfFuel → InterpOk Q' X' res' →
        wp Γ Q' X' (denote Val Cont tf' vs' ls_d') m' := by
      intro f hf
      refine ih f hf (fun g as bs xs m' P E hlt => hΓ g as bs xs m' P E ?_)
      rcases hlt with ⟨fnBody, f', res', hf', hlook, hrun', hne', hok'⟩
      exact ⟨fnBody, f', res', Nat.lt_trans hf' hf, hlook, hrun', hne', hok'⟩
    cases fuel with
    | zero =>
      dsimp only [interpFlatDet, interpFlatDetWith] at hrun
      subst hrun; exact False.elim (hne rfl)
    | succ fuel =>
      have hle : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' := wpDetFramesRel_mono hle hFrel
      cases res with
      | outOfFuel => exact False.elim (hne rfl)
      | ub => exact False.elim hok
      | ok _ _ | exit _ _ _ =>
      cases tf with
      | let_ op k =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases hop : evalOpDet vs op with
        | none => rw [hop] at hrun; cases hrun
        | some r =>
          rw [hop] at hrun
          unfold evalOpDet at hop; simp only [Option.bind_eq_bind] at hop
          cases hargs : evalArgs vs op.args with
          | none => rw [hargs] at hop; cases hop
          | some vargs =>
            rw [hargs] at hop; simp only [Option.bind_some] at hop
            cases hdet : opCodeDetAt op.code vargs with
            | false =>
              rw [hdet] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop; cases hop
            | true =>
              simp only [hdet, ↓reduceIte] at hop
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det hargs
              dsimp only [denote]; rw [hdargs]; dsimp only [wp, Op.wp]; rw [hvals]
              exact opCode_wp_of_detAt op.code vargs _ hdet hop
                (ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m _ hFrel' hrun hne hok)
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | hlt | stackalloc _ _ _ _ _ =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun; cases hrun
      | load t a k =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases ha : evalArg vs a with
        | none => rw [ha] at hrun; cases hrun
        | some av =>
          rw [ha] at hrun; dsimp only at hrun
          cases hv : loadVal m t av with
          | none => rw [hv] at hrun; cases hrun
          | some v =>
            rw [hv] at hrun
            obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg_det ha
            dsimp only [denote]; rw [hda]; dsimp only [wp]; rw [hva]
            exact ⟨v, hv, ih' fuel hlt Q X ls_i ls_d (⟨t, v⟩ :: vs) k m _ hFrel' hrun hne hok⟩
      | store v a k =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases hv : evalArg vs v with
        | none => rw [hv] at hrun; cases hrun
        | some vv =>
          cases ha : evalArg vs a with
          | none => rw [hv, ha] at hrun; cases hrun
          | some av =>
            rw [hv, ha] at hrun; dsimp only at hrun
            cases hst : m.loadInt av _ with
            | none => rw [hst] at hrun; cases hrun
            | some i =>
              rw [hst] at hrun
              obtain ⟨dv, hdv, hvv⟩ := denoteArg_of_evalArg_det hv
              obtain ⟨da, hda, hav⟩ := denoteArg_of_evalArg_det ha
              dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]; rw [hvv, hav]
              exact ⟨⟨i, hst⟩, ih' fuel hlt Q X ls_i ls_d vs k (storeMem m _ av vv) _
                hFrel' hrun hne hok⟩
      | call f bs args k =>
        dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupFn M f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeBody =>
            rw [hl] at hrun; dsimp only [Option.map] at hrun
            obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det ha
            dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
            cases hc : interpFlatDetWith (modLookupTFlat M) fuel [] (pushTup vargs [])
                (reifyFunc calleeBody) m with
            | outOfFuel | ub => rw [hc] at hrun; cases hrun
            | exit sym eargs m' =>
              rw [hc] at hrun; cases hrun
              try exact ⟨fun _ _ => False, X, hΓ _ _ _ _ _ _ _
                ⟨calleeBody, fuel, .exit _ _ _, hlt, hl, by simpa [interpFuncDet, hvals] using hc,
                  (fun h => by cases h), hok⟩, fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
            | ok rets m1 =>
              rw [hc] at hrun; dsimp only at hrun
              refine ⟨fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
                ⟨calleeBody, fuel, .ok rets m1, hlt, hl, by simpa [interpFuncDet, hvals] using hc,
                  (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_,
                fun _ _ _ _ hx => hx⟩
              exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hFrel' hrun hne hok
      | callTable tbl bs idx args k =>
        dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat] at hrun
        cases hidx : evalArg vs idx with
        | none => rw [hidx] at hrun; cases hrun
        | some vidx =>
          cases ha : evalArgs vs args with
          | none => rw [hidx, ha] at hrun; cases hrun
          | some vargs =>
            rw [hidx, ha] at hrun; dsimp only at hrun
            cases htgt : tbl.targets[vidx.toNat]? with
            | none => rw [htgt] at hrun; cases hrun
            | some f =>
              rw [htgt] at hrun; dsimp only at hrun
              cases hl : lookupFn M f _ bs with
              | none => rw [hl] at hrun; cases hrun
              | some calleeBody =>
                rw [hl] at hrun; dsimp only [Option.map] at hrun
                obtain ⟨didx, hdidx, hvidx⟩ := denoteArg_of_evalArg_det hidx
                obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det ha
                dsimp only [denote]; rw [hdidx, hdargs]; dsimp only [wp]; rw [hvidx, hvals]
                cases hc : interpFlatDetWith (modLookupTFlat M) fuel [] (pushTup vargs [])
                    (reifyFunc calleeBody) m with
                | outOfFuel | ub => rw [hc] at hrun; cases hrun
                | exit sym eargs m' =>
                  rw [hc] at hrun; cases hrun
                  try exact ⟨f, htgt, fun _ _ => False, X, hΓ _ _ _ _ _ _ _
                    ⟨calleeBody, fuel, .exit _ _ _, hlt, hl,
                      by simpa [interpFuncDet, hvals] using hc,
                      (fun h => by cases h), hok⟩,
                    fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
                | ok rets m1 =>
                  rw [hc] at hrun; dsimp only at hrun
                  refine ⟨f, htgt, fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
                    ⟨calleeBody, fuel, .ok rets m1, hlt, hl,
                      by simpa [interpFuncDet, hvals] using hc,
                      (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_,
                    fun _ _ _ _ hx => hx⟩
                  exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hFrel' hrun hne hok
      | jnz c t e =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases hc : evalArg vs c with
        | none => rw [hc] at hrun; cases hrun
        | some b =>
          rw [hc] at hrun
          obtain ⟨dc, hdc, hvc⟩ := denoteArg_of_evalArg_det hc
          dsimp only [denote]; rw [hdc]; dsimp only [wp]; rw [hvc]
          cases b
          · exact ⟨(fun h => by cases h),
              fun _ => ih' fuel hlt Q X ls_i ls_d vs e m _ hFrel' hrun hne hok⟩
          · exact ⟨fun _ => ih' fuel hlt Q X ls_i ls_d vs t m _ hFrel' hrun hne hok,
              (fun h => by cases h)⟩
      | @jump ts j args =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupLabel ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some entry =>
            rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
            rw [hl] at hrun; dsimp only at hrun
            cases hdec : listTyDecEq ts ts' with
            | isFalse _ => rw [hdec] at hrun; cases hrun
            | isTrue heq =>
              cases heq; rw [hdec] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det ha
              obtain ⟨J, hJlook, hJ⟩ := wpDetFramesRel_lookup hFrel hl
              dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [wp]; rw [hvals]
              exact hJ fuel hlt vargs m _ hrun hne hok
      | ret vs' =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases ha : evalArgs vs vs' with
        | none => rw [ha] at hrun; cases hrun
        | some rets =>
          rw [ha] at hrun; cases hrun
          try (obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det ha
               dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]; exact hok)
      | exit f args =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some eargs =>
          rw [ha] at hrun; cases hrun
          try (obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs_det ha
               dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]; exact hok)
      | group bodies k =>
        dsimp only [interpFlatDet, interpFlatDetWith] at hrun; dsimp only [denote, wp]
        intro Js hclosed
        let frame := GroupFrame.ofTBlocks bodies vs
        have hrel_frame : ∀ f ≤ fuel,
            WpDetFramesRel M f Q X (frame :: ls_i) (pushTup Js ls_d) := by
          intro f hf
          induction f using Nat.strongRecOn with
          | ind f ihf =>
            have hE : WpDetEntriesRel M f Q X (frame :: ls_i) vs frame.entries (pushTup Js []) := by
              refine wpDetEntriesRel_of_closed bodies Js hclosed ?_
              intro _ b' f' hf' xs' m' res0 hrun0 hne0 hok0
              exact ih' f' (by omega) Q X (frame :: ls_i) (pushTup Js ls_d)
                (pushTup xs' vs) b' m' res0 (ihf f' hf' (by omega)) hrun0 hne0 hok0
            rw [pushTup_append Js ls_d]
            exact .cons frame ls_i (pushTup Js []) ls_d hE (wpDetFramesRel_mono (by omega) hFrel')
        exact ih' fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k m _
          (hrel_frame fuel (Nat.le_refl _)) hrun hne hok

/-- Every function of ANY module (`0` `opsDet` hypothesis!) implements any environment containing
`runDetEnv M`. -/
public theorem runDetEnv_wp_of_mem {M : Module} (hnd : M.namesNodup)
    {Γ : Env} (hΓ : ∀ f as bs xs m P E, runDetEnv M f as bs xs m P E → Γ f as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ M.fns) (hwf : fn.Wf) :
    ∀ xs m Q X, runDetEnv M fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  intro xs m Q X ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  have hlook_fn : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hnd hfn
  rw [hlook_fn] at hlook; cases hlook
  rw [← Func.renorm_eq_self hwf]
  exact interpFlatDet_complete_bound fuel
    (fun f as bs xs m P E ⟨b, fl, r, _, hl, hr, hn, ho⟩ =>
      hΓ f as bs xs m P E ⟨b, fl, r, hl, hr, hn, ho⟩)
    Q X [] [] (pushTup xs []) (reifyFunc fn.body) m res .nil hrun hne hok

/-- Disjunction of a verified environment `Γ` with NaN-free operational `runDetEnv M`. -/
@[expose] public def envOrRunDet (Γ : Env) (M : Module) : Env :=
  fun f as bs xs m Q X => Γ f as bs xs m Q X ∨ runDetEnv M f as bs xs m Q X

/-- **Zero-`opsDet` `moduleOk_orRunDet` (`<= std3`):**
Extending ANY verified `ModuleOk Γ M` — including ALL `f64`/`v4f64`/`v8f64` `NumOpt` (`bwen*`)
modules! — with `runDetEnv M` preserves `ModuleOk` with **ZERO `opsDet` hypothesis**! -/
public theorem moduleOk_orRunDet {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk (envOrRunDet Γ M) M := by
  refine ⟨hM.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X h => ?_⟩
  rcases h with hΓ | hRun
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hΓ)
  · have hmem : fn ∈ M.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    exact runDetEnv_wp_of_mem hM.nodup (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
      xs m Q X hRun

/-! ## 3. Static Non-NaN WP (`opCodeWpDet`, `funcWpDet`, `ModuleDetOk`, `Qbe3WpDet`) & T1 -/

/-- Strengthened deterministic `OpCode` WP requiring `opCodeDetAt c args = true`. -/
@[expose] public def opCodeWpDet {as rs : List Ty} (c : OpCode as rs) (args : Tup Val as)
    (post : Tup Val rs → Prop) : Prop :=
  opCodeDetAt c args = true ∧ c.wp args post

@[expose] public def opWpDet {rs : List Ty} (op : Op Val rs) (post : Tup Val rs → Prop) : Prop :=
  opCodeWpDet op.code (vals op.args) post

mutual
/-- Strengthened total-correctness non-NaN WP (`wpDet`). -/
@[expose] public def wpDet (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    Expr Val Cont rs → Mem 64 → Prop
  | .let_ op k, m => opWpDet op (fun r => wpDet Γ Q X (k r) m)
  | .roAddr _ _, _ | .fnAddr _ _, _ | .callInd _ _ _, _ | .hlt, _ => False
  | .load t a k, m => ∃ v, loadVal m t a.val = some v ∧ wpDet Γ Q X (k v) m
  | .store (t := t) v a k, m =>
      storeOk m t a.val ∧ wpDet Γ Q X k (storeMem m t a.val v.val)
  | .call f (as := as) (bs := bs) args k _, m =>
      ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
        (∀ r m', P r m' → wpDet Γ Q X (k r) m') ∧
        (∀ g cs xs m', E g cs xs m' → X g cs xs m')
  | .callTable tbl (as := as) (bs := bs) idx args k, m =>
      ∃ (f : Sym), tbl.targets[idx.val.toNat]? = some f ∧
        ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
          (∀ r m', P r m' → wpDet Γ Q X (k r) m') ∧
          (∀ g cs xs m', E g cs xs m' → X g cs xs m')
  | .stackalloc _ _ _ _, _ => False
  | .jnz c t e, m => (c.val = true → wpDet Γ Q X t m) ∧ (c.val = false → wpDet Γ Q X e m)
  | .jump j args, m => j (vals args) m
  | .ret vs, m => Q (vals vs) m
  | .exit f (as := as) args, m => X f as (vals args) m
  | .group bodies k, m => ∀ Js, ClosedDet Γ Q X (bodies Js) Js → wpDet Γ Q X (k Js) m

/-- Block-closure predicate for `wpDet`. -/
@[expose] public def ClosedDet (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → Blocks Val Cont rs sig → Tup Cont sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
      (∀ xs m, wpDet Γ Q X (b xs) m → Js.1 xs m) ∧ ClosedDet Γ Q X bs Js.2
end

@[expose] public def funcWpDet {as rs : List Ty} (Γ : Env) (f : Func as rs) : Spec as rs :=
  fun xs m Q X => wpDet Γ Q X (f Val Cont xs) m

/-- Whole-module static non-NaN soundness certificate (`ModuleDetOk Γ M`). -/
public structure ModuleDetOk (Γ : Env) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre f post, M.fns = pre ++ f :: post →
    f.Wf ∧ f.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
    ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
      funcWpDet (Env.restrict Γ (pre.map Fn.sig ++ M.externs.map Extern.sig)) f.body xs m Q X

mutual
public theorem wpDet_to_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (e : Expr Val Cont rs) (m : Mem 64), wpDet Γ Q X e m → wp Γ Q X e m
  | .let_ _ k, m, ⟨_, h⟩ => Op.wp_mono (fun r hr => wpDet_to_wp (k r) m hr) h
  | .roAddr _ _, _, h | .fnAddr _ _, _, h | .callInd _ _ _, _, h
  | .stackalloc _ _ _ _, _, h | .hlt, _, h => False.elim h
  | .load _ _ k, m, ⟨v, hv, hk⟩ => ⟨v, hv, wpDet_to_wp (k v) m hk⟩
  | .store _ _ k, _, ⟨hs, hk⟩ => ⟨hs, wpDet_to_wp k _ hk⟩
  | .call _ _ k _, _, ⟨P, E, hΓ, hP, hE⟩ =>
      ⟨P, E, hΓ, fun r m' hp => wpDet_to_wp (k r) m' (hP r m' hp), hE⟩
  | .callTable _ _ _ k, _, ⟨f, hf, P, E, hΓ, hP, hE⟩ =>
      ⟨f, hf, P, E, hΓ, fun r m' hp => wpDet_to_wp (k r) m' (hP r m' hp), hE⟩
  | .jnz _ t e, m, ⟨ht, he⟩ =>
      ⟨fun h => wpDet_to_wp t m (ht h), fun h => wpDet_to_wp e m (he h)⟩
  | .jump _ _, _, h | .ret _, _, h | .exit _ _, _, h => h
  | .group bodies k, m, h => fun Js hcl =>
      wpDet_to_wp (k Js) m (h Js (closed_to_closedDet (bodies Js) Js hcl))

private theorem closed_to_closedDet {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X bs Js → ClosedDet Γ Q X bs Js
  | [], .nil, (), _ => trivial
  | _ :: _, .cons b bs, (_, _), h =>
      ⟨fun xs m hw => h.1 xs m (wpDet_to_wp (b xs) m hw), closed_to_closedDet bs _ h.2⟩
end

mutual
public theorem wpDet_env_mono {Γ Γ' : Env} (hsub : ∀ f as bs xs m Q X,
    Γ f as bs xs m Q X → Γ' f as bs xs m Q X)
    {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (e : Expr Val Cont rs) (m : Mem 64), wpDet Γ Q X e m → wpDet Γ' Q X e m
  | .let_ _ k, m, ⟨hdet, h⟩ =>
      ⟨hdet, Op.wp_mono (fun r hr => wpDet_env_mono hsub (k r) m hr) h⟩
  | .roAddr _ _, _, h | .fnAddr _ _, _, h | .callInd _ _ _, _, h
  | .stackalloc _ _ _ _, _, h | .hlt, _, h => False.elim h
  | .load _ _ k, m, ⟨v, hv, hk⟩ => ⟨v, hv, wpDet_env_mono hsub (k v) m hk⟩
  | .store _ _ k, _, ⟨hs, hk⟩ => ⟨hs, wpDet_env_mono hsub k _ hk⟩
  | .call _ _ k _, _, ⟨P, E, hΓ, hP, hE⟩ =>
      ⟨P, E, hsub _ _ _ _ _ _ _ hΓ, fun r m' hp => wpDet_env_mono hsub (k r) m' (hP r m' hp), hE⟩
  | .callTable _ _ _ k, _, ⟨f, hf, P, E, hΓ, hP, hE⟩ =>
      ⟨f, hf, P, E, hsub _ _ _ _ _ _ _ hΓ,
       fun r m' hp => wpDet_env_mono hsub (k r) m' (hP r m' hp), hE⟩
  | .jnz _ t e, m, ⟨ht, he⟩ =>
      ⟨fun h => wpDet_env_mono hsub t m (ht h), fun h => wpDet_env_mono hsub e m (he h)⟩
  | .jump _ _, _, h | .ret _, _, h | .exit _ _, _, h => h
  | .group bodies k, m, h => fun Js hcl =>
      wpDet_env_mono hsub (k Js) m (h Js (closedDet_env_mono hsub (bodies Js) Js hcl))

private theorem closedDet_env_mono {Γ Γ' : Env} (hsub : ∀ f as bs xs m Q X,
    Γ f as bs xs m Q X → Γ' f as bs xs m Q X)
    {rs : List Ty} {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    ClosedDet Γ' Q X bs Js → ClosedDet Γ Q X bs Js
  | [], .nil, (), _ => trivial
  | _ :: _, .cons b bs, (_, _), h =>
      ⟨fun xs m hw => h.1 xs m (wpDet_env_mono hsub (b xs) m hw),
       closedDet_env_mono hsub bs _ h.2⟩
end

/-- Every `ModuleDetOk Γ M` automatically yields `ModuleOk Γ M`. -/
public theorem ModuleDetOk.toModuleOk {Γ : Env} {M : Module} (h : ModuleDetOk Γ M) :
    ModuleOk Γ M :=
  ⟨h.nodup, fun pre f post hsp =>
    let ⟨hwf, hcalls, hwp⟩ := h.fnsOk pre f post hsp
    ⟨hwf, hcalls, fun xs m Q X hG =>
      wpDet_to_wp _ m (wpDet_env_mono (fun _ _ _ _ _ _ _ hr => hr.2) _ m (hwp xs m Q X hG))⟩⟩

mutual
private theorem wpDet_env_agree_of_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Γ Γ' : Env} {Q : Post rs} {X : XPost} :
    {G : Ctx Val (fun _ => Unit)} → {D : Ctx Cont (fun _ => Unit)} →
    {e₁ : Expr Val Cont rs} → {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs} →
    Wf G D e₁ e₂ → e₂.callsOk allowed exits →
    (∀ f as bs, (f, as, bs) ∈ allowed → ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E) →
    ∀ m, wpDet Γ Q X e₁ m → wpDet Γ' Q X e₁ m
  | _, _, _, _, .let_ _ hk, hc, hA, m, ⟨hdet, h⟩ =>
      ⟨hdet, Op.wp_mono (fun r hr =>
        wpDet_env_agree_of_callsOk (hk r (Tup.units _)) hc hA m hr) h⟩
  | _, _, _, _, .roAddr _ _, _, _, _, h | _, _, _, _, .fnAddr _ _, _, _, _, h
  | _, _, _, _, .callInd _ _ _, _, _, _, h | _, _, _, _, .stackalloc _ _ _ _, _, _, _, h
  | _, _, _, _, .hlt, _, _, _, h => False.elim h
  | _, _, _, _, .load _ _ hk, hc, hA, m, ⟨v, hv, h⟩ =>
      ⟨v, hv, wpDet_env_agree_of_callsOk (hk v ()) hc hA m h⟩
  | _, _, _, _, .store _ _ hk, hc, hA, _, ⟨hs, h⟩ =>
      ⟨hs, wpDet_env_agree_of_callsOk hk hc hA _ h⟩
  | _, _, _, _, .call f _ hk, ⟨hf, hc⟩, hA, _, ⟨P, E, hΓ, hP, hE⟩ =>
      ⟨P, E, hA f _ _ hf _ _ _ _ hΓ,
       fun r m' hp => wpDet_env_agree_of_callsOk (hk r (Tup.units _)) hc hA m' (hP r m' hp), hE⟩
  | _, _, _, _, .callTable tbl _ _ hk, ⟨ht, hc⟩, hA, _, ⟨f, hf, P, E, hΓ, hP, hE⟩ =>
      ⟨f, hf, P, E, hA f _ _ (ht f (List.mem_of_getElem? hf)) _ _ _ _ hΓ,
       fun r m' hp => wpDet_env_agree_of_callsOk (hk r (Tup.units _)) hc hA m' (hP r m' hp), hE⟩
  | _, _, _, _, .jnz _ ht he, ⟨hct, hce⟩, hA, m, ⟨h1, h2⟩ =>
      ⟨fun h => wpDet_env_agree_of_callsOk ht hct hA m (h1 h),
       fun h => wpDet_env_agree_of_callsOk he hce hA m (h2 h)⟩
  | _, _, _, _, .jump _ _, _, _, _, h | _, _, _, _, .ret _, _, _, _, h
  | _, _, _, _, .exit _ _, _, _, _, h => h
  | _, _, _, _, .group hb hk, ⟨hcb, hck⟩, hA, m, h => fun Js hcl =>
      wpDet_env_agree_of_callsOk (hk Js (Tup.units _)) hck hA m
        (h Js (closedDet_env_agree_of_callsOk (hb Js (Tup.units _)) hcb hA hcl))

private theorem closedDet_env_agree_of_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Γ Γ' : Env} {Q : Post rs} {X : XPost} :
    {G : Ctx Val (fun _ => Unit)} → {D : Ctx Cont (fun _ => Unit)} →
    {sig : List (List Ty)} → {b₁ : Blocks Val Cont rs sig} →
    {b₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} → {Js : Tup Cont sig} →
    WfB G D b₁ b₂ → b₂.callsOk allowed exits →
    (∀ f as bs, (f, as, bs) ∈ allowed → ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E) →
    ClosedDet Γ' Q X b₁ Js → ClosedDet Γ Q X b₁ Js
  | _, _, [], _, _, (), .nil, _, _, _ => trivial
  | _, _, _ :: _, _, _, (_, _), .cons hb hbs, hc, hA, h =>
      ⟨fun xs m hw => h.1 xs m (wpDet_env_agree_of_callsOk (hb xs (Tup.units _)) hc.1 hA m hw),
       closedDet_env_agree_of_callsOk hbs hc.2 hA h.2⟩
end

private theorem func_renorm_wpDet {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : funcWpDet Γ f xs m Q X) :
    wpDet Γ Q X (denote Val Cont (reifyFunc f) (pushTup xs []) []) m := by
  have hEq : denote Val Cont (reifyFunc f) (pushTup xs []) [] = f Val Cont xs :=
    congrFun (congrFun (congrFun (Func.renorm_eq_self hwf) Val) Cont) xs
  rw [hEq]
  exact h

/-! ### T1 Termination of `interpFlatDet` from `ModuleDetOk` + `funcWpDet` -/

private def TerminatesDetOk (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : Prop :=
  ∃ fuel res, interpFlatDet M fuel ls vs tf m = res ∧ res ≠ .outOfFuel ∧ InterpOk Q X res

private def EnvTerminatesDet (M : Module) (Γ : Env) : Prop :=
  ∀ f as bs xs m P E, Γ f as bs xs m P E →
    ∃ body : Func as bs, lookupFn M f as bs = some body ∧
      TerminatesDetOk M P E [] (pushTup xs []) (reifyFunc body) m

private def termDetJs (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → TBlocks rs sig → List (GroupFrame rs) →
    List ((t : Ty) × Val t) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, ls_i, vs =>
      (fun xs m => TerminatesDetOk M Q X ls_i (pushTup xs vs) b m, termDetJs M Q X bs ls_i vs)

private inductive TermDetEntriesRel (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : TermDetEntriesRel M Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      (∀ xs m, J xs m → TerminatesDetOk M Q X ls_tgt (pushTup xs vs_saved) b m) →
      TermDetEntriesRel M Q X ls_tgt vs_saved entries seg →
      TermDetEntriesRel M Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem termDetEntriesRel_append {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : TermDetEntriesRel M Q X ls_tgt vs_saved e1 s1)
    (h2 : TermDetEntriesRel M Q X ls_tgt vs_saved e2 s2) :
    TermDetEntriesRel M Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ ih

private theorem termDetEntriesRel_length {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : TermDetEntriesRel M Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with | nil => rfl | cons _ _ _ _ ih => simp [ih]

private theorem termDetEntriesRel_listGet? {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : TermDetEntriesRel M Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ heq : ts' = ts,
          ∀ xs m, (heq ▸ J) xs m → TerminatesDetOk M Q X ls_tgt (pushTup xs vs_saved) b m
      | none, none => True
      | _, _ => False
  | 0 => by cases h with | nil => trivial | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
      cases h with
      | nil => trivial
      | cons _ _ _ hr => exact termDetEntriesRel_listGet? hr idx

private theorem termDetEntriesRel_ofTBlocks (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    TermDetEntriesRel M Q X ls_tgt vs_saved (pushTBlocks bodies [])
      (pushTup (termDetJs M Q X bodies ls_tgt vs_saved) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change TermDetEntriesRel M Q X ls_tgt vs_saved
      (pushTBlocks bs [⟨ts, b⟩])
      (pushTup (termDetJs M Q X bs ls_tgt vs_saved)
        [⟨ts, fun xs m => TerminatesDetOk M Q X ls_tgt (pushTup xs vs_saved) b m⟩])
    rw [pushTBlocks_append, pushTup_append]
    exact termDetEntriesRel_append (termDetEntriesRel_ofTBlocks M Q X ls_tgt vs_saved bs)
      (.cons b _ (fun _ _ h => h) .nil)

private inductive TermDetFramesRel (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : TermDetFramesRel M Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      TermDetEntriesRel M Q X (frame :: rest) frame.vs frame.entries seg →
      TermDetFramesRel M Q X rest ls_d' →
      TermDetFramesRel M Q X (frame :: rest) (seg ++ ls_d')

private theorem termDetFramesRel_lookup {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : TermDetFramesRel M Q X ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (J : Cont ts),
      lookupL ls_d ts j = some J →
      ∃ b vs_tgt ls_tgt,
        lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        ∀ xs m, J xs m → TerminatesDetOk M Q X ls_tgt (pushTup xs vs_tgt) b m := by
  induction hrel with
  | nil => intro _ _ _ h; simp [lookupL, listGet?] at h
  | cons frame rest seg ls_d' hE _ ih =>
    intro ts j J hlook
    have hlen : frame.entries.length = seg.length := termDetEntriesRel_length hE
    dsimp only [lookupL] at hlook
    by_cases hj : j < frame.entries.length
    · rw [listGet?_append_left seg ls_d' j (hlen ▸ hj)] at hlook
      have hg := termDetEntriesRel_listGet? hE j
      cases hg2 : listGet? seg j with
      | none => rw [hg2] at hlook; cases hlook
      | some entry' =>
        rcases entry' with ⟨ts_s, J'⟩
        rw [hg2] at hlook hg; dsimp only [castListTy] at hlook
        cases hdec : listTyDecEq ts_s ts with
        | isFalse _ => rw [hdec] at hlook; cases hlook
        | isTrue heq =>
          cases heq; rw [hdec] at hlook; cases hlook
          cases hg1 : listGet? frame.entries j with
          | none => rw [hg1] at hg; exact hg.elim
          | some entry =>
            rcases entry with ⟨ts_e, b_e⟩
            rw [hg1] at hg
            rcases hg with ⟨rfl, hcont⟩
            refine ⟨b_e, frame.vs, frame :: rest, ?_, hcont⟩
            dsimp only [lookupLabel]; rw [ite_eq_left hj, hg1]
    · rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj), ← hlen] at hlook
      obtain ⟨b, vs_tgt, ls_tgt, hlb, hcont⟩ := ih ts (j - frame.entries.length) J hlook
      exact ⟨b, vs_tgt, ls_tgt, by dsimp only [lookupLabel]; rw [ite_eq_right hj]; exact hlb, hcont⟩

private theorem evalArg_of_denoteArg_det {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {a' : Arg Val t} (h : denoteArg vs a = some a') :
    evalArg vs a = some a'.val := by
  cases a with
  | var _ => dsimp only [denoteArg] at h; cases hl : lookupV vs t _ with
    | none => rw [hl] at h; cases h
    | some v => rw [hl] at h; cases h; simpa [evalArg] using hl
  | imm _ => cases h; rfl

private theorem evalArgs_of_denoteArgs_det {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {dargs : Tup (Arg Val) ts} →
    denoteArgs vs args = some dargs → evalArgs vs args = some (vals dargs)
  | [], (), (), _ => rfl
  | _ :: _, (a, as), _, h => by
    dsimp only [denoteArgs, Option.bind_eq_bind] at h
    cases h1 : denoteArg vs a with
    | none => rw [h1] at h; cases h
    | some da =>
      cases h2 : denoteArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some das =>
        rw [h1, h2] at h; cases h
        dsimp only [evalArgs, Option.bind_eq_bind, vals]
        rw [evalArg_of_denoteArg_det h1, evalArgs_of_denoteArgs_det h2]; rfl

mutual
private theorem wpDet_terminates_flat {M : Module} {Γ : Env} (hEnv : EnvTerminatesDet M Γ)
    {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) →
    (ls_i : List (GroupFrame rs)) → (ls_d : List ((ts : List Ty) × Cont ts)) →
    (vs : List ((t : Ty) × Val t)) → (m : Mem 64) →
    TermDetFramesRel M Q X ls_i ls_d →
    wpDet Γ Q X (denote Val Cont tf vs ls_d) m →
    TerminatesDetOk M Q X ls_i vs tf m
  | .let_ op k, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs op.args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wpDet, opWpDet, opCodeWpDet] at hwp
      obtain ⟨hdet, hopWp⟩ := hwp
      obtain ⟨r, heval, hwp_k⟩ := OpCode.eval?_of_wp op.code (vals dargs) hopWp
      obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        wpDet_terminates_flat hEnv Q X k ls_i ls_d (pushTup r vs) m hrel hwp_k
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      have hevOp : evalOpDet vs op = some r := by
        unfold evalOpDet
        simp only [Option.bind_eq_bind, evalArgs_of_denoteArgs_det hargs, Option.bind_some, hdet,
          ↓reduceIte]
        exact heval
      dsimp only [interpFlatDet, interpFlatDetWith]
      rw [hevOp]
      exact hrun
  | .roAddr _ _, _, _, _, _, _, hwp | .fnAddr _ _, _, _, _, _, _, hwp
  | .stackalloc _ _ _ _ _, _, _, _, _, _, hwp | .hlt, _, _, _, _, _, hwp =>
      False.elim hwp
  | .callInd fn _ args _, _, _, vs, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hwp <;> exact hwp.elim
  | .load t a k, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases ha : denoteArg vs a with
    | none => rw [ha] at hwp; exact False.elim hwp
    | some da =>
      rw [ha] at hwp; dsimp only [wpDet] at hwp
      obtain ⟨v, hv, hk⟩ := hwp
      obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        wpDet_terminates_flat hEnv Q X k ls_i ls_d (⟨t, v⟩ :: vs) m hrel hk
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      dsimp only [interpFlatDet, interpFlatDetWith]
      rw [evalArg_of_denoteArg_det ha]; dsimp only; rw [hv]; exact hrun
  | .store (t := t) v a k, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hv : denoteArg vs v with
    | none => rw [hv] at hwp; exact False.elim hwp
    | some dv =>
      cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hwp; exact False.elim hwp
      | some da =>
        rw [hv, ha] at hwp; dsimp only [wpDet] at hwp
        obtain ⟨⟨i, hi⟩, hk⟩ := hwp
        obtain ⟨fuel, res, hrun, hne, hok⟩ :=
          wpDet_terminates_flat hEnv Q X k ls_i ls_d vs (storeMem m t da.val dv.val) hrel hk
        refine ⟨fuel + 1, res, ?_, hne, hok⟩
        dsimp only [interpFlatDet, interpFlatDetWith]
        rw [evalArg_of_denoteArg_det hv, evalArg_of_denoteArg_det ha]
        dsimp only; rw [hi]; exact hrun
  | .call f bs args k _, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wpDet] at hwp
      rcases hwp with ⟨P, E, hΓ, hP, hE⟩
      obtain ⟨calleeBody, hlook, f_c, res_c, hrun_c, hne_c, hok_c⟩ :=
        hEnv f _ bs (vals dargs) m P E hΓ
      cases res_c with
      | outOfFuel => exact False.elim (hne_c rfl)
      | ub => exact False.elim hok_c
      | exit sym eargs m' =>
        refine ⟨f_c + 1, .exit sym eargs m', ?_, (fun h => by cases h), hE sym _ eargs m' hok_c⟩
        dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat]
        rw [evalArgs_of_denoteArgs_det hargs]; dsimp only; rw [hlook]; dsimp only [Option.map]
        exact (congrArg (fun x => match x with
          | .ok rets m' => interpFlatDetWith (modLookupTFlat M) f_c ls_i (pushTup rets vs) k m'
          | .outOfFuel => .outOfFuel | .ub => .ub | .exit s a m' => .exit s a m') hrun_c)
      | ok rets m' =>
        obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
          wpDet_terminates_flat hEnv Q X k ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
        let fuel := Nat.max f_c f_k
        have hne_c' : interpFlatDetWith (modLookupTFlat M) f_c [] (pushTup (vals dargs) [])
            (reifyFunc calleeBody) m ≠ .outOfFuel := by
          change interpFlatDet M f_c [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m ≠ _
          rw [hrun_c]; exact hne_c
        have hne_k' : interpFlatDetWith (modLookupTFlat M) f_k ls_i (pushTup rets vs) k m' ≠
            .outOfFuel := by
          change interpFlatDet M f_k ls_i (pushTup rets vs) k m' ≠ _
          rw [hrun_k]; exact hne_k
        have hrun_c' : interpFlatDetWith (modLookupTFlat M) fuel [] (pushTup (vals dargs) [])
            (reifyFunc calleeBody) m = .ok rets m' :=
          (interpFlatDetWith_mono (Nat.le_max_left f_c f_k) hne_c').trans hrun_c
        have hrun_k' : interpFlatDetWith (modLookupTFlat M) fuel ls_i (pushTup rets vs) k m' =
            res_k :=
          (interpFlatDetWith_mono (Nat.le_max_right f_c f_k) hne_k').trans hrun_k
        refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
        dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat]
        rw [evalArgs_of_denoteArgs_det hargs]; dsimp only; rw [hlook]; dsimp only [Option.map]
        rw [hrun_c']; exact hrun_k'
  | .callTable tbl bs idx args k, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hidx : denoteArg vs idx with
    | none => rw [hidx] at hwp; exact False.elim hwp
    | some didx =>
      cases hargs : denoteArgs vs args with
      | none => rw [hidx, hargs] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hidx, hargs] at hwp; dsimp only [wpDet] at hwp
        rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
        obtain ⟨calleeBody, hlook, f_c, res_c, hrun_c, hne_c, hok_c⟩ :=
          hEnv f _ bs (vals dargs) m P E hΓ
        cases res_c with
        | outOfFuel => exact False.elim (hne_c rfl)
        | ub => exact False.elim hok_c
        | exit sym eargs m' =>
          refine ⟨f_c + 1, .exit sym eargs m', ?_, (fun h => by cases h), hE sym _ eargs m' hok_c⟩
          dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat]
          rw [evalArg_of_denoteArg_det hidx, evalArgs_of_denoteArgs_det hargs]
          dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only [Option.map]
          exact (congrArg (fun x => match x with
            | .ok rets m' => interpFlatDetWith (modLookupTFlat M) f_c ls_i (pushTup rets vs) k m'
            | .outOfFuel => .outOfFuel | .ub => .ub | .exit s a m' => .exit s a m') hrun_c)
        | ok rets m' =>
          obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
            wpDet_terminates_flat hEnv Q X k ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
          let fuel := Nat.max f_c f_k
          have hne_c' : interpFlatDetWith (modLookupTFlat M) f_c [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m ≠ .outOfFuel := by
            change interpFlatDet M f_c [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m ≠ _
            rw [hrun_c]; exact hne_c
          have hne_k' : interpFlatDetWith (modLookupTFlat M) f_k ls_i (pushTup rets vs) k m' ≠
              .outOfFuel := by
            change interpFlatDet M f_k ls_i (pushTup rets vs) k m' ≠ _
            rw [hrun_k]; exact hne_k
          have hrun_c' : interpFlatDetWith (modLookupTFlat M) fuel [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m = .ok rets m' :=
            (interpFlatDetWith_mono (Nat.le_max_left f_c f_k) hne_c').trans hrun_c
          have hrun_k' : interpFlatDetWith (modLookupTFlat M) fuel ls_i (pushTup rets vs) k m' =
              res_k :=
            (interpFlatDetWith_mono (Nat.le_max_right f_c f_k) hne_k').trans hrun_k
          refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
          dsimp only [interpFlatDet, interpFlatDetWith, modLookupTFlat]
          rw [evalArg_of_denoteArg_det hidx, evalArgs_of_denoteArgs_det hargs]
          dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only [Option.map]
          rw [hrun_c']; exact hrun_k'
  | .jnz c t e, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hc : denoteArg vs c with
    | none => rw [hc] at hwp; exact False.elim hwp
    | some dc =>
      rw [hc] at hwp; dsimp only [wpDet] at hwp
      cases hval : dc.val
      · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
          wpDet_terminates_flat hEnv Q X e ls_i ls_d vs m hrel (hwp.2 hval)
        refine ⟨fuel + 1, res, ?_, hne, hok⟩
        dsimp only [interpFlatDet, interpFlatDetWith]; rw [evalArg_of_denoteArg_det hc, hval]
        exact hrun
      · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
          wpDet_terminates_flat hEnv Q X t ls_i ls_d vs m hrel (hwp.1 hval)
        refine ⟨fuel + 1, res, ?_, hne, hok⟩
        dsimp only [interpFlatDet, interpFlatDetWith]; rw [evalArg_of_denoteArg_det hc, hval]
        exact hrun
  | .jump j args, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    cases hj : lookupL ls_d _ j with
    | none => rw [hj] at hwp; exact False.elim hwp
    | some j' =>
      cases hargs : denoteArgs vs args with
      | none => rw [hj, hargs] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hj, hargs] at hwp; dsimp only [wpDet] at hwp
        obtain ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩ := termDetFramesRel_lookup hrel _ j j' hj
        obtain ⟨fuel, res, hrun, hne, hok⟩ := hcont (vals dargs) m hwp
        refine ⟨fuel + 1, res, ?_, hne, hok⟩
        dsimp only [interpFlatDet, interpFlatDetWith]
        rw [evalArgs_of_denoteArgs_det hargs]; dsimp only; rw [hlook]; dsimp only
        cases listTyDecEq _ _ with
        | isFalse hne_ty => exact absurd rfl hne_ty
        | isTrue heq => cases heq; exact hrun
  | .ret vs', _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp
    cases hvs : denoteArgs vs vs' with
    | none => rw [hvs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hvs] at hwp; dsimp only [wpDet] at hwp
      exact ⟨1, .ok (vals dargs) m,
        by dsimp only [interpFlatDet, interpFlatDetWith]; rw [evalArgs_of_denoteArgs_det hvs],
        (fun h => by cases h), hwp⟩
  | .exit f args, _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wpDet] at hwp
      exact ⟨1, .exit f (vals dargs) m,
        by dsimp only [interpFlatDet, interpFlatDetWith]; rw [evalArgs_of_denoteArgs_det hargs],
        (fun h => by cases h), hwp⟩
  | .group bodies k, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote, wpDet] at hwp
    let frame := GroupFrame.ofTBlocks bodies vs
    let Js := termDetJs M Q X bodies (frame :: ls_i) vs
    have hrel_frame := termDetEntriesRel_ofTBlocks M Q X (frame :: ls_i) vs bodies
    have hrel' : TermDetFramesRel M Q X (frame :: ls_i) (pushTup Js ls_d) := by
      rw [pushTup_append Js ls_d]
      exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel
    have hclosed : ClosedDet Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js :=
      wpDet_terminates_closed hEnv Q X (frame :: ls_i) vs (pushTup Js ls_d) hrel' bodies
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      wpDet_terminates_flat hEnv Q X k (frame :: ls_i) (pushTup Js ls_d) vs m hrel'
        (hwp Js hclosed)
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlatDet, interpFlatDetWith]; exact hrun

private theorem wpDet_terminates_closed {M : Module} {Γ : Env} (hEnv : EnvTerminatesDet M Γ)
    {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d_new : List ((ts : List Ty) × Cont ts))
    (hrel : TermDetFramesRel M Q X frame_ls ls_d_new) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    ClosedDet Γ Q X (denoteB Val Cont bodies vs ls_d_new) (termDetJs M Q X bodies frame_ls vs)
  | _, .nil => trivial
  | _, .cons b bs =>
      ⟨fun xs m' hwp =>
        wpDet_terminates_flat hEnv Q X b frame_ls ls_d_new (pushTup xs vs) m' hrel hwp,
       wpDet_terminates_closed hEnv Q X frame_ls vs ls_d_new hrel bs⟩
end

private theorem envTerminatesDet_take {Γ : Env} {M : Module}
    (hM : ModuleDetOk Γ M) (hext : M.externs = []) :
    ∀ n : Nat, EnvTerminatesDet M (Env.restrict (Env.ofModule M Γ) ((M.fns.take n).map Fn.sig))
  | 0 => fun _ _ _ _ _ _ _ h => by simp [Env.restrict] at h
  | n + 1 => by
    by_cases hlt : n < M.fns.length
    · have ih := envTerminatesDet_take hM hext n
      intro f as bs xs m P E ⟨hmem, hΓ⟩
      have htake : M.fns.take (n + 1) = M.fns.take n ++ [M.fns[n]] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hp | hcur
      · exact ih f as bs xs m P E ⟨hp, hΓ⟩
      · let fn := M.fns[n]
        have hfn_mem : fn ∈ M.fns := List.getElem_mem hlt
        have hsplit : M.fns = M.fns.take n ++ fn :: M.fns.drop (n + 1) := by
          rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
        have hf_eq : f = fn.name := congrArg (·.1) hcur
        have ha_eq : as = fn.as := congrArg (·.2.1) hcur
        have hb_eq : bs = fn.rs := congrArg (·.2.2) hcur
        subst hf_eq ha_eq hb_eq
        have ⟨hwf, _, hfnWp⟩ := hM.fnsOk _ fn _ hsplit
        have hwp_r := hfnWp xs m P E hΓ.2
        rw [hext, List.map_nil, List.append_nil] at hwp_r
        have hwp_mono : funcWpDet (Env.restrict (Env.ofModule M Γ) ((M.fns.take n).map Fn.sig))
            fn.body xs m P E :=
          wpDet_env_mono (fun g cs ds ys m' Q' X' ⟨hg1, hg2⟩ => by
            obtain ⟨fn', hfn', hsig⟩ := List.mem_map.mp hg1
            refine ⟨hg1, List.mem_append_left _ (List.mem_map.mpr
              ⟨fn', List.mem_of_mem_take hfn', hsig⟩), hg2⟩) _ m hwp_r
        exact ⟨fn.body, lookupFn_of_mem hM.nodup hfn_mem,
          wpDet_terminates_flat ih P E (reifyFunc fn.body) [] [] (pushTup xs []) m .nil
            (func_renorm_wpDet hwf hwp_mono)⟩
    · have htake : M.fns.take (n + 1) = M.fns.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake]
      exact envTerminatesDet_take hM hext n

/-- **T1 Termination for `wpDet` (`interpFnDet_terminates_of_wpDet`):** -/
public theorem interpFnDet_terminates_of_wpDet {Γ : Env} {M : Module}
    (hM : ModuleDetOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs}
    (hwp : funcWpDet (Env.ofModule M Γ) fn.body xs m Q (fun _ _ _ _ => False)) :
    ∃ fuel res m', interpFnDet M fuel fn xs m = .ok res m' ∧ Q res m' := by
  have hEnv : EnvTerminatesDet M (Env.ofModule M Γ) := by
    have h := envTerminatesDet_take hM hext M.fns.length
    intro f as bs xs m P E hG
    refine h f as bs xs m P E ⟨?_, hG⟩
    rw [List.take_length]; simpa [Module.sigs, hext] using hG.1
  rcases List.mem_iff_append.mp hfn with ⟨pre, post, hsplit⟩
  have hwf := (hM.fnsOk pre fn post hsplit).1
  obtain ⟨fuel, res, hrun, hne, hok⟩ :=
    wpDet_terminates_flat hEnv Q (fun _ _ _ _ => False) (reifyFunc fn.body) [] []
      (pushTup xs []) m .nil (func_renorm_wpDet hwf hwp)
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨fuel, r, m', hrun, hok⟩

/-- Static non-NaN 3-`ByteArray` WP judgment (`Qbe3WpDet`). -/
@[expose] public def Qbe3WpDet (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (P : Qbe3Out → Prop) : Prop :=
  mod.externs = [] ∧
  mod.noStackAlloc = true ∧
  b0.size + b1.size + b2.size ≤ qbe3MaxBytes ∧
  ∃ (Γ : Env) (body : Func qbe3Sig [i64]),
    ModuleDetOk Γ mod ∧
    (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ mod.fns ∧
    funcWpDet Γ body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun rets m' => ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out ∧ P out)
      (fun _ _ _ _ => False)

/-! ## 4. Direct `Qbe3WpSingleton` & Zero-Axiom `NativeProc.Returns` Bridges for `f64` Procs -/

private theorem loadBytes_isSome_of_mem_det {m : Mem 64} {a : BitVec 64} {n : Nat}
    (hall : ∀ i < n, a + BitVec.ofNat 64 i ∈ m) :
    ∃ bs : List UInt8, m.loadBytes a n = some bs := by
  have haux : ∀ (xs : List Nat), (∀ i ∈ xs, a + BitVec.ofNat 64 i ∈ m) →
      ∃ bs : List UInt8, (xs.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id = some bs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x rest ih =>
      intro hx
      have hmem : a + BitVec.ofNat 64 x ∈ m := hx x List.mem_cons_self
      obtain ⟨b, hb⟩ : ∃ b, m.get? (a + BitVec.ofNat 64 x) = some b := by
        rw [ExtHashMap.mem_iff_isSome_getElem?] at hmem
        cases hg : m[a + BitVec.ofNat 64 x]? with
        | none => rw [hg] at hmem; cases hmem
        | some v => exact ⟨v, by rwa [ExtHashMap.get?_eq_getElem?]⟩
      obtain ⟨bs, hbs⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      refine ⟨b :: bs, ?_⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb]; rw [hbs]; rfl
  obtain ⟨bs, hbs⟩ := haux (List.range n) (fun i hi => hall i (List.mem_range.mp hi))
  exact ⟨bs, by rw [mem_loadBytes_def]; exact hbs⟩

private theorem qbe3ReadOut_isSome_of_mem_subset_det {b0 b1 b2 : ByteArray} {m' : Mem 64}
    (hsub : ∀ k ∈ qbe3InitMem b0 b1 b2, k ∈ m') (rets : Tup Val [i64]) :
    ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out := by
  have hmem0 : ∀ i < b0.size, qbe3P0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inl ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem1 : ∀ i < b1.size, qbe3P1 b0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem2 : ∀ i < b2.size, qbe3P2 b0 b1 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩)
  obtain ⟨r0, hr0⟩ := loadBytes_isSome_of_mem_det hmem0
  obtain ⟨r1, hr1⟩ := loadBytes_isSome_of_mem_det hmem1
  obtain ⟨r2, hr2⟩ := loadBytes_isSome_of_mem_det hmem2
  exact ⟨(UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩), by
    simp [qbe3ReadOut, hr0, hr1, hr2]⟩

/-- NaN-free terminating-run predicate for `(mod, fn, b0, b1, b2)` under `interpQbe3CallDet`. -/
@[expose] public def Qbe3DetRun (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray) : Prop :=
  ∃ (fuel : Nat) (out : Qbe3Out),
    interpQbe3CallDet (FlatModule.ofModule mod) fn b0 b1 b2 fuel = some out

/-- **Path 1A (`qbe3Wp_singleton_of_interpQbe3CallDet`):** -/
public theorem qbe3Wp_singleton_of_interpQbe3CallDet {Γ : Env} {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {fuel : Nat} {out : Qbe3Out}
    (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hno : mod.noStackAlloc = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    (hrun : interpQbe3CallDet (FlatModule.ofModule mod) fn b0 b1 b2 fuel = some out) :
    Qbe3Wp mod fn b0 b1 b2 (fun res => res = out) := by
  unfold interpQbe3CallDet at hrun
  rw [lookupFnLinear_ofModule_eq_modLookupTFlat hM.nodup] at hrun
  dsimp only [modLookupTFlat] at hrun
  cases hlook : lookupFn mod fn qbe3Sig [i64] with
  | none => rw [hlook] at hrun; cases hrun
  | some body =>
    rw [hlook] at hrun; dsimp only [Option.map] at hrun
    rw [specInterpFlatDet_ofModule_eq_interpFlatDet hM.nodup] at hrun
    cases hs : interpFlatDet mod fuel [] (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc body)
        (qbe3InitMem b0 b1 b2) with
    | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
    | ok rets m' =>
      rw [hs] at hrun
      obtain ⟨fnObj, hmemObj, hnm, has, hrs, hbodyEq⟩ := lookupFn_some hlook
      cases fnObj with
      | mk fnNm fnAs fnRs fnBody =>
        dsimp only at hnm has hrs hbodyEq
        subst hnm; subst has; subst hrs; subst hbodyEq
        have hwf : fnBody.Wf := hM.wf_mem hmemObj
        have hM' : ModuleOk (envOrRunDet Γ mod) mod := moduleOk_orRunDet hM
        have hrun_ok : runDetEnv mod fnNm qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
            (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
            (fun _ _ _ _ => False) :=
          ⟨fnBody, fuel, .ok rets m', hlook, hs, (fun hc => by cases hc), ⟨out, hrun, rfl⟩⟩
        have hwp_sing := runDetEnv_wp_of_mem hM.nodup
          (Γ := envOrRunDet Γ mod) (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmemObj hwf
          (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
          (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
          (fun _ _ _ _ => False) hrun_ok
        exact ⟨hext, hno, hfit, envOrRunDet Γ mod, fnBody, hM', hmemObj, hwp_sing⟩

/-- **Path 1B (`qbe3WpSingleton_of_detRun`):** -/
public theorem qbe3WpSingleton_of_detRun {Γ : Env} {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray}
    (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hno : mod.noStackAlloc = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    (hdet : Qbe3DetRun mod fn b0 b1 b2) :
    Qbe3WpSingleton mod fn b0 b1 b2 :=
  let ⟨_, out, hrun⟩ := hdet
  ⟨out, qbe3Wp_singleton_of_interpQbe3CallDet hM hext hno hfit hrun⟩

/-- Exact `evalQbe3Wp` output equality from a terminating `interpQbe3CallDet` run. -/
public theorem evalQbe3Wp_eq_of_interpQbe3CallDet {Γ : Env} {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {fuel : Nat} {out : Qbe3Out}
    (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hno : mod.noStackAlloc = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    (hrun : interpQbe3CallDet (FlatModule.ofModule mod) fn b0 b1 b2 fuel = some out)
    (hwp : Qbe3WpSingleton mod fn b0 b1 b2) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = out :=
  evalQbe3Wp_unique hwp (qbe3Wp_singleton_of_interpQbe3CallDet hM hext hno hfit hrun)

/-- **Path 1C (`qbe3WpSingleton_of_in2Scr1_detRun` — Direct `NumOpt` `bwen*` Bridge):** -/
public theorem qbe3WpSingleton_of_in2Scr1_detRun {P : NativeProc} {w : Nat}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (b0 b1 : ByteArray)
    (hfit : b0.size + b1.size + w ≤ qbe3MaxBytes)
    (hdet : Qbe3DetRun P.unit.mod P.fn b0 b1 (zeroByteArray w)) :
    Qbe3WpSingleton P.unit.mod P.fn b0 b1 (zeroByteArray w) :=
  qbe3WpSingleton_of_detRun P.unit.modOk hext hno (by rwa [zeroByteArray_size]) hdet

/-- **Path 2B (`qbe3WpSingleton_of_wpDet_any`):** -/
public theorem qbe3WpSingleton_of_wpDet_any {Γ : Env} {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {body : Func qbe3Sig [i64]} {Q : Post [i64]}
    (hM : ModuleDetOk Γ mod) (hext : mod.externs = []) (hno : mod.noStackAlloc = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    (hmem : (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ mod.fns)
    (hwp : funcWpDet Γ body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2) Q (fun _ _ _ _ => False)) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre ⟨fn, qbe3Sig, [i64], body⟩ post' hsplit
  have hwp_mod : funcWpDet (Env.ofModule mod Γ) body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      Q (fun _ _ _ _ => False) := by
    refine wpDet_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (qbe3Args b0 b1 b2) (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [hext] at he
  obtain ⟨fuel, rets, m', hrun, _⟩ := interpFnDet_terminates_of_wpDet hM hext hmem hwp_mod
  have hsub := interpFlatDetWith_mem_subset fuel [] (pushTup (qbe3Args b0 b1 b2) [])
    (reifyFunc body) (qbe3InitMem b0 b1 b2) m' rets hrun
  obtain ⟨out, hread⟩ := qbe3ReadOut_isSome_of_mem_subset_det hsub rets
  have hM' : ModuleOk (envOrRunDet Γ mod) mod := moduleOk_orRunDet hM.toModuleOk
  have hrun_ok : runDetEnv mod fn qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨body, fuel, .ok rets m', lookupFn_of_mem hM.nodup hmem, hrun,
      (fun hc => by cases hc), ⟨out, hread, rfl⟩⟩
  have hwp_sing := runDetEnv_wp_of_mem hM.nodup
    (Γ := envOrRunDet Γ mod) (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
    (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
    (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
    (fun _ _ _ _ => False) hrun_ok
  exact ⟨out, hext, hno, hfit, envOrRunDet Γ mod, body, hM', hmem, hwp_sing⟩

/-- **Path 2A (`qbe3WpSingleton_of_wpDet` — O(1) Kernel-Time Static Non-NaN WP Bridge):** -/
public theorem qbe3WpSingleton_of_wpDet {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3WpDet mod fn b0 b1 b2 P) :
    Qbe3WpSingleton mod fn b0 b1 b2 :=
  let ⟨hext, hno, hfit, _, _, hM, hmem, hwp⟩ := h
  qbe3WpSingleton_of_wpDet_any hM hext hno hfit hmem hwp

/-- **Path 3 (`qbe3WpSingleton_of_subsingleton_post`):**
Works **EVEN IF intermediate NaNs occur** when `P` uniquely fixes the 4-tuple! -/
public theorem qbe3WpSingleton_of_subsingleton_post {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {P : Qbe3Out → Prop}
    (hwp : Qbe3Wp mod fn b0 b1 b2 P) (hsub : ∀ x y, P x → P y → x = y) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  obtain ⟨_, out, _, hPout⟩ := interpQbe3Call_exists_pow2_of_wp hwp
  rcases hwp with ⟨hext, hno, hfit, Γ, body, hM, hmem, hbody⟩
  refine ⟨out, hext, hno, hfit, Γ, body, hM, hmem, ?_⟩
  exact wp_mono (fun rets m' ⟨o, hread, hPo⟩ => ⟨o, hread, hsub o out hPo hPout⟩)
    (fun _ _ _ _ hx => hx) _ _ hbody

/-- **Path 4A (`nativeProc_returns_of_floatDet_noOut`):** -/
public theorem nativeProc_returns_of_floatDet_noOut {P : NativeProc} {w : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hdet : Qbe3DetRun P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut hext habi hdom hfit
    (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
      (by simpa [sizedBytes_toByteArray_size] using hfit) hdet) hrc

/-- **Path 4B (`nativeProc_returns_of_floatDet_out1`):** -/
public theorem nativeProc_returns_of_floatDet_out1 {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hdet : Qbe3DetRun P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).1 = rc)
    (hb2 : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).2.2.2 =
      paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1 hext habi hdom hfit hle
    (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
      (by simpa [sizedBytes_toByteArray_size] using hfit) hdet) hrc hb2 hmod

/-- **Path 4C (`nativeProc_returns_of_floatDet_out1_zero`):** -/
public theorem nativeProc_returns_of_floatDet_out1_zero {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {outNat : Nat}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hdet : Qbe3DetRun P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).1 = rc)
    (hb2 : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w)
      (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
        (by simpa [sizedBytes_toByteArray_size] using hfit) hdet)).2.2.2 = zeroByteArray w)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero hext habi hdom hfit hle
    (qbe3WpSingleton_of_in2Scr1_detRun hext hno sb0.toByteArray sb1.toByteArray
      (by simpa [sizedBytes_toByteArray_size] using hfit) hdet) hrc hb2 hmod

/-! ## 5. Concrete `f64` Positive Witness & NaN Sharpness Counterexample -/

@[expose] public def f64BitsOneHalf  : BitVec 64 := 0x3FF8000000000000#64
@[expose] public def f64BitsTwoHalf  : BitVec 64 := 0x4004000000000000#64
@[expose] public def f64BitsFour     : BitVec 64 := 0x4010000000000000#64
@[expose] public def f64BitsPosInf   : BitVec 64 := 0x7FF0000000000000#64
@[expose] public def f64BitsNegInf   : BitVec 64 := 0xFFF0000000000000#64
@[expose] public def f64BitsArm64NaN : BitVec 64 := 0x7FF8000000000000#64
@[expose] public def f64BitsX64NaN   : BitVec 64 := 0xFFF8000000000000#64

/-- Concrete 1-function `f64` module computing `1.5 + 2.5 = 4.0` and storing the 8-byte result to
`b2` when `l2 ≥ 8` (`opsDet = false`!). -/
@[expose] public def f64AddBody : Func qbe3Sig [i64] :=
  fun _ _ ⟨_, _, _, _, p2, l2, ()⟩ =>
    .let_ (op2 (.cmp .uge i64) (.var l2) (.imm 8#64)) fun ⟨ok, ()⟩ =>
      .jnz (.var ok)
        (.let_ (op2 (.fadd f64) (.imm f64BitsOneHalf) (.imm f64BitsTwoHalf)) fun ⟨s, ()⟩ =>
          .let_ (op1 (.bitcast f64 i64 rfl) (.var s)) fun ⟨bits, ()⟩ =>
            .store (.var bits) (.var p2) (.ret (.imm 1#64, ())))
        (.ret (.imm 0#64, ()))

@[expose] public def f64AddFn : Fn := ⟨"f64_add_demo", qbe3Sig, [i64], f64AddBody⟩
@[expose] public def f64AddMod : Module := ⟨[f64AddFn], [], [], []⟩

private theorem f64AddBody_wf : f64AddBody.Wf := by
  intro V₁ V₂ L₁ L₂ ⟨p0₁, l0₁, p1₁, l1₁, p2₁, l2₁, ()⟩ ⟨p0₂, l0₂, p1₂, l1₂, p2₂, l2₂, ()⟩
  dsimp only [f64AddBody, qbe3Sig]
  refine .let_ (OpRel.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun ⟨ok₁, ()⟩ ⟨ok₂, ()⟩ =>
    .jnz (.var (by simp [Tup.zip]))
      (.let_ (OpRel.mk _ (.cons (.imm _) (.cons (.imm _) .nil))) fun ⟨s₁, ()⟩ ⟨s₂, ()⟩ =>
        .let_ (OpRel.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun ⟨b₁, ()⟩ ⟨b₂, ()⟩ =>
          .store (.var (by simp [Tup.zip]))
            (.var (by simp [Tup.zip]))
            (.ret (.cons (.imm _) .nil)))
      (.ret (.cons (.imm _) .nil))

public theorem f64AddMod_moduleDetOk : ModuleDetOk (fun _ _ _ _ _ _ _ => False) f64AddMod := by
  refine ⟨by simp [Module.namesNodup, Module.names, f64AddMod], fun pre fn post hsplit => ?_⟩
  cases pre with
  | nil =>
    cases hsplit
    refine ⟨f64AddBody_wf, ?_, fun _ _ _ _ h => False.elim h⟩
    dsimp [Fn.callsOk, f64AddFn, f64AddBody, Expr.callsOk]; trivial
  | cons _ rest => cases rest <;> cases hsplit

public theorem f64AddMod_moduleOk : ModuleOk (fun _ _ _ _ _ _ _ => False) f64AddMod :=
  f64AddMod_moduleDetOk.toModuleOk

public theorem f64AddMod_not_opsDet : f64AddMod.opsDet = false := by decide

private theorem qbe3InitMem_empty_empty_z8 :
    (cell64 (qbe3P2 ByteArray.empty ByteArray.empty) 0#64 ⋆ emp)
      (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 8)) := by
  have h1 : qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 8) =
      (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (qbe3P2 ByteArray.empty ByteArray.empty) := by
    have hbytes : (zeroByteArray 8).data.toList = Int.toBytes 8 (0#64 : BitVec 64).toInt := by
      decide
    have hnil0 : ([] : List UInt8).At qbe3P0 = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
      intro a ha; rcases (mem_At_iff [] qbe3P0 a).mp ha with ⟨_, hi, _⟩; cases hi
    have hnil1 : ([] : List UInt8).At (qbe3P1 ByteArray.empty) = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
      intro a ha; rcases (mem_At_iff [] (qbe3P1 ByteArray.empty) a).mp ha with ⟨_, hi, _⟩; cases hi
    unfold qbe3InitMem
    have hempty : ByteArray.empty.data.toList = [] := rfl
    rw [hempty, hbytes, hnil0, hnil1]
    apply ExtHashMap.ext_getElem?
    intro k
    simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  rw [sep_emp, h1]
  exact cell64_bytes _ _

private theorem qbe3_readOut_of_cell64 (rc r : BitVec 64) {m' : Mem 64}
    (hm' : (cell64 (qbe3P2 ByteArray.empty ByteArray.empty) r ⋆ emp) m') :
    qbe3ReadOut ByteArray.empty ByteArray.empty (zeroByteArray 8) (rc, ()) m' =
      some (UInt64.ofBitVec rc, ByteArray.empty, ByteArray.empty,
        ⟨(Int.toBytes 8 r.toInt).toArray⟩) := by
  have hl0 : m'.loadBytes qbe3P0 0 = some [] := by simp [mem_loadBytes_def]
  have hl1 : m'.loadBytes (qbe3P1 ByteArray.empty) 0 = some [] := by simp [mem_loadBytes_def]
  have hlen : (Int.toBytes 8 r.toInt).length = 8 := Int.toBytes_length 8 r.toInt
  have hl2 : m'.loadBytes (qbe3P2 ByteArray.empty ByteArray.empty) 8 =
      some (Int.toBytes 8 r.toInt) := by
    have hlb := loadBytes_sep_At (a := qbe3P2 ByteArray.empty ByteArray.empty)
      (bs := Int.toBytes 8 r.toInt) (R := emp) (by rw [hlen]; decide) hm'
    rwa [hlen] at hlb
  have hsz0 : ByteArray.empty.size = 0 := rfl
  have hsz2 : (zeroByteArray 8).size = 8 := rfl
  unfold qbe3ReadOut
  rw [hsz0, hsz2, hl0, hl1, hl2]
  rfl

private theorem f64_oneHalf_add_twoHalf_noNaN :
    (Float.Model.UnpackedFloat.add Fmt.d.format
      (unpackFloat .d f64BitsOneHalf) (unpackFloat .d f64BitsTwoHalf)).isNaN = false := by
  decide

private theorem f64_oneHalf_add_twoHalf_pack :
    packFloat .d (Float.Model.UnpackedFloat.add Fmt.d.format
      (unpackFloat .d f64BitsOneHalf) (unpackFloat .d f64BitsTwoHalf)) = f64BitsFour := by
  decide

/-- **Positive `f64` Witness (`f64_add_qbe3WpSingleton`):**
Even though `f64AddMod.opsDet = false`, `qbe3WpSingleton_of_wpDet` proves `Qbe3WpSingleton` in
O(1) kernel time and yields exact 4-tuple equality with `evalQbe3Wp` (`<= std3`)! -/
public theorem f64_add_qbe3WpSingleton :
    ∃ hwp : Qbe3WpSingleton f64AddMod "f64_add_demo"
        ByteArray.empty ByteArray.empty (zeroByteArray 8),
      evalQbe3Wp f64AddMod "f64_add_demo"
        ByteArray.empty ByteArray.empty (zeroByteArray 8) hwp =
      (1, ByteArray.empty, ByteArray.empty,
        ⟨(Int.toBytes 8 f64BitsFour.toInt).toArray⟩) := by
  let expected : Qbe3Out :=
    (1, ByteArray.empty, ByteArray.empty, ⟨(Int.toBytes 8 f64BitsFour.toInt).toArray⟩)
  have hwpDet : Qbe3WpDet f64AddMod "f64_add_demo"
      ByteArray.empty ByteArray.empty (zeroByteArray 8) (fun res => res = expected) := by
    refine ⟨rfl, by decide, by decide, (fun _ _ _ _ _ _ _ => False), f64AddBody,
      f64AddMod_moduleDetOk, List.mem_cons_self, ?_⟩
    dsimp only [funcWpDet, f64AddBody, wpDet, opWpDet, opCodeWpDet, OpCode.wp, vals, Arg.val,
      qbe3Args]
    refine ⟨rfl, ?_, fun h => by
      have h8 : (liftCmp CmpOp.uge.evalBits CmpOp.uge.evalBool i64
          (BitVec.ofNat 64 (zeroByteArray 8).size) 8#64) = true := by decide
      dsimp only [Arg.val] at h
      rw [h8] at h; cases h⟩
    intro _
    refine ⟨?_, ?_⟩
    · dsimp only [op2, vals, Arg.val, opCodeDetAt, floatNoNaN2]
      rw [f64_oneHalf_add_twoHalf_noNaN]; rfl
    dsimp only [op2, OpCode.wp, liftFloatRel2, floatResultWp, vals, Arg.val]
    rw [ite_eq_right (by rw [f64_oneHalf_add_twoHalf_noNaN]; decide), f64_oneHalf_add_twoHalf_pack]
    refine ⟨rfl, ?_⟩
    dsimp only [op1, OpCode.wp, wpDet, vals, Arg.val]
    have hbit : ofBits i64 ((toBits f64 f64BitsFour).cast rfl) = f64BitsFour := rfl
    rw [hbit]
    have hst := store_cell64 f64BitsFour qbe3InitMem_empty_empty_z8
    exact ⟨hst.1, expected, qbe3_readOut_of_cell64 1#64 f64BitsFour hst.2, rfl⟩
  have hwp : Qbe3WpSingleton f64AddMod "f64_add_demo"
      ByteArray.empty ByteArray.empty (zeroByteArray 8) :=
    qbe3WpSingleton_of_wpDet hwpDet
  have hq : Qbe3Wp f64AddMod "f64_add_demo"
      ByteArray.empty ByteArray.empty (zeroByteArray 8) (fun res => res = expected) := by
    rcases hwpDet with ⟨hext, hno, hfit, Γ, body, hM, hmem, hbody⟩
    exact ⟨hext, hno, hfit, Γ, body, hM.toModuleOk, hmem, wpDet_to_wp _ _ hbody⟩
  exact ⟨hwp, evalQbe3Wp_unique hwp hq⟩

/-- Concrete 1-function `f64` module computing `+Inf + (-Inf) = NaN` and storing the raw 64-bit
NaN payload to `b2`: safe & terminating (`Qbe3Wp ... (fun _ => True)`), yet **NON-DETERMINISTIC**
(`¬ Qbe3WpSingleton`)! -/
@[expose] public def f64NanStoreBody : Func qbe3Sig [i64] :=
  fun _ _ ⟨_, _, _, _, p2, l2, ()⟩ =>
    .let_ (op2 (.cmp .uge i64) (.var l2) (.imm 8#64)) fun ⟨ok, ()⟩ =>
      .jnz (.var ok)
        (.let_ (op2 (.fadd f64) (.imm f64BitsPosInf) (.imm f64BitsNegInf)) fun ⟨nanVal, ()⟩ =>
          .let_ (op1 (.bitcast f64 i64 rfl) (.var nanVal)) fun ⟨bits, ()⟩ =>
            .store (.var bits) (.var p2) (.ret (.imm 0#64, ())))
        (.ret (.imm 0#64, ()))

@[expose] public def f64NanStoreFn : Fn := ⟨"f64_nan_store", qbe3Sig, [i64], f64NanStoreBody⟩
@[expose] public def f64NanStoreMod : Module := ⟨[f64NanStoreFn], [], [], []⟩

private theorem f64NanStoreBody_wf : f64NanStoreBody.Wf := by
  intro V₁ V₂ L₁ L₂ ⟨p0₁, l0₁, p1₁, l1₁, p2₁, l2₁, ()⟩ ⟨p0₂, l0₂, p1₂, l1₂, p2₂, l2₂, ()⟩
  dsimp only [f64NanStoreBody, qbe3Sig]
  refine .let_ (OpRel.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun ⟨ok₁, ()⟩ ⟨ok₂, ()⟩ =>
    .jnz (.var (by simp [Tup.zip]))
      (.let_ (OpRel.mk _ (.cons (.imm _) (.cons (.imm _) .nil))) fun ⟨s₁, ()⟩ ⟨s₂, ()⟩ =>
        .let_ (OpRel.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun ⟨b₁, ()⟩ ⟨b₂, ()⟩ =>
          .store (.var (by simp [Tup.zip]))
            (.var (by simp [Tup.zip]))
            (.ret (.cons (.imm _) .nil)))
      (.ret (.cons (.imm _) .nil))

public theorem f64NanStoreMod_moduleOk : ModuleOk (fun _ _ _ _ _ _ _ => False) f64NanStoreMod := by
  refine ⟨by simp [Module.namesNodup, Module.names, f64NanStoreMod], fun pre fn post hsplit => ?_⟩
  cases pre with
  | nil =>
    cases hsplit
    refine ⟨f64NanStoreBody_wf, ?_, fun _ _ _ _ h => False.elim h⟩
    dsimp [Fn.callsOk, f64NanStoreFn, f64NanStoreBody, Expr.callsOk]; trivial
  | cons _ rest => cases rest <;> cases hsplit

private theorem f64_inf_add_isNaN :
    (Float.Model.UnpackedFloat.add Fmt.d.format
      (unpackFloat .d f64BitsPosInf) (unpackFloat .d f64BitsNegInf)).isNaN = true := by decide

private theorem f64_arm64NaN_isNaN : isFloatNaN .d f64BitsArm64NaN = true := by decide
private theorem f64_x64NaN_isNaN : isFloatNaN .d f64BitsX64NaN = true := by decide

/-- `f64NanStoreMod` IS memory-safe and terminating (`Qbe3Wp ... (fun _ => True)` holds!). -/
public theorem f64_nan_store_qbe3Wp_true :
    Qbe3Wp f64NanStoreMod "f64_nan_store"
      ByteArray.empty ByteArray.empty (zeroByteArray 8) (fun _ => True) := by
  refine ⟨rfl, by decide, by decide, (fun _ _ _ _ _ _ _ => False), f64NanStoreBody,
    f64NanStoreMod_moduleOk, List.mem_cons_self, ?_⟩
  dsimp only [Func.wp, f64NanStoreBody, wp, Op.wp, OpCode.wp, vals, Arg.val, qbe3Args]
  refine ⟨fun _ => ?_, fun h => by
    have h8 : liftCmp CmpOp.uge.evalBits CmpOp.uge.evalBool i64
        (BitVec.ofNat 64 (zeroByteArray 8).size) 8#64 = true := by decide
    dsimp only [Arg.val] at h
    rw [h8] at h; cases h⟩
  dsimp only [op2, liftFloatRel2, floatResultWp, vals, Arg.val]
  rw [ite_eq_left f64_inf_add_isNaN]
  intro r _
  dsimp only [op1, wp, Op.wp, OpCode.wp, vals, Arg.val]
  have hbit : ofBits i64 ((toBits f64 r).cast rfl) = r := rfl
  rw [hbit]
  have hst := store_cell64 r qbe3InitMem_empty_empty_z8
  exact ⟨hst.1, _, qbe3_readOut_of_cell64 0#64 r hst.2, trivial⟩

/-- **Negative Sharpness Counterexample (`f64_nan_not_qbe3WpSingleton`):**
Even though `f64NanStoreMod` satisfies `ModuleOk` and `Qbe3Wp ... (fun _ => True)`, it provably
does **NOT** satisfy `Qbe3WpSingleton` (because Arm64 qNaN `0x7FF8000000000000` and x86-64
indefinite qNaN `0xFFF8000000000000` yield distinct `b2'` byte arrays)! -/
public theorem f64_nan_not_qbe3WpSingleton :
    ¬ Qbe3WpSingleton f64NanStoreMod "f64_nan_store"
        ByteArray.empty ByteArray.empty (zeroByteArray 8) := by
  rintro ⟨out, _, _, _, Γ, body, _, hmem, hwp⟩
  simp only [f64NanStoreMod, f64NanStoreFn, List.mem_singleton] at hmem
  cases hmem
  dsimp only [Func.wp, f64NanStoreBody, wp, Op.wp, OpCode.wp, vals, Arg.val, qbe3Args] at hwp
  have h8 : liftCmp CmpOp.uge.evalBits CmpOp.uge.evalBool i64
      (BitVec.ofNat 64 (zeroByteArray 8).size) 8#64 = true := by decide
  have hbranch := hwp.1 h8
  dsimp only [op2, liftFloatRel2, floatResultWp, vals, Arg.val] at hbranch
  rw [ite_eq_left f64_inf_add_isNaN] at hbranch
  have hArm := hbranch f64BitsArm64NaN f64_arm64NaN_isNaN
  have hX64 := hbranch f64BitsX64NaN f64_x64NaN_isNaN
  dsimp only [op1, wp, Op.wp, OpCode.wp, vals, Arg.val] at hArm hX64
  rcases hArm with ⟨_, oA, hreadA, rfl⟩
  rcases hX64 with ⟨_, oX, hreadX, hEqAX⟩
  have hbitA : ofBits i64 ((toBits f64 f64BitsArm64NaN).cast rfl) = f64BitsArm64NaN := rfl
  have hbitX : ofBits i64 ((toBits f64 f64BitsX64NaN).cast rfl) = f64BitsX64NaN := rfl
  rw [hbitA] at hreadA; rw [hbitX] at hreadX
  have hstA := (store_cell64 f64BitsArm64NaN qbe3InitMem_empty_empty_z8).2
  have hstX := (store_cell64 f64BitsX64NaN qbe3InitMem_empty_empty_z8).2
  have hrA := qbe3_readOut_of_cell64 0#64 f64BitsArm64NaN hstA
  have hrX := qbe3_readOut_of_cell64 0#64 f64BitsX64NaN hstX
  rw [hrA] at hreadA; rw [hrX] at hreadX
  have hoA := Option.some.inj hreadA
  have hoX := Option.some.inj hreadX
  have hContra :
      (⟨(Int.toBytes 8 f64BitsX64NaN.toInt).toArray⟩ : ByteArray) =
      ⟨(Int.toBytes 8 f64BitsArm64NaN.toInt).toArray⟩ :=
    congrArg (fun x : Qbe3Out => x.2.2.2) (hoX.trans (hEqAX.trans hoA.symm))
  have hNe :
      (⟨(Int.toBytes 8 f64BitsX64NaN.toInt).toArray⟩ : ByteArray) ≠
      ⟨(Int.toBytes 8 f64BitsArm64NaN.toInt).toArray⟩ := by decide
  exact hNe hContra

/-! ## 6. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 opCodeDetAt
#assert_std3 opCodeDetAt_of_opCodeIsDet
#assert_std3 opCode_wp_of_detAt
#assert_std3 opCode_wp_iff_of_detAt
#assert_std3 interpFlatDetWith
#assert_std3 interpFlatDet
#assert_std3 specInterpFlatDet
#assert_std3 interpQbe3CallDet
#assert_std3 interpFlatDetWith_mono
#assert_std3 specInterpFlatDet_ofModule_eq_interpFlatDet
#assert_std3 runDetEnv_wp_of_mem
#assert_std3 moduleOk_orRunDet
#assert_std3 wpDet
#assert_std3 wpDet_to_wp
#assert_std3 ModuleDetOk.toModuleOk
#assert_std3 interpFnDet_terminates_of_wpDet
#assert_std3 Qbe3WpDet
#assert_std3 Qbe3DetRun
#assert_std3 qbe3Wp_singleton_of_interpQbe3CallDet
#assert_std3 qbe3WpSingleton_of_detRun
#assert_std3 evalQbe3Wp_eq_of_interpQbe3CallDet
#assert_std3 qbe3WpSingleton_of_in2Scr1_detRun
#assert_std3 qbe3WpSingleton_of_wpDet
#assert_std3 qbe3WpSingleton_of_wpDet_any
#assert_std3 qbe3WpSingleton_of_subsingleton_post
#assert_std3 nativeProc_returns_of_floatDet_noOut
#assert_std3 nativeProc_returns_of_floatDet_out1
#assert_std3 nativeProc_returns_of_floatDet_out1_zero
#assert_std3 f64AddMod_moduleDetOk
#assert_std3 f64AddMod_moduleOk
#assert_std3 f64AddMod_not_opsDet
#assert_std3 f64_add_qbe3WpSingleton
#assert_std3 f64NanStoreMod_moduleOk
#assert_std3 f64_nan_store_qbe3Wp_true
#assert_std3 f64_nan_not_qbe3WpSingleton

end LeanQbe.T.Native
