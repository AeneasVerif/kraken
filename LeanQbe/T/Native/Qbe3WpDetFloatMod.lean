/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Native.Qbe3WpWrap
public import LeanQbe.T.Native.Qbe3WpDetFloatRange
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Determinizing Floating-Point Transform (`LeanQbe.T.Native.Qbe3WpDetFloatMod`)

Pure, arch-free (`0` Amd64/Arm64 imports, `0` `Examples.*` imports, `0` `@[extern]`, `<= std3`)
PHOAS module transformation `detFloatMod : Module → Module` that unconditionally determinizes ALL
10 nondeterministic floating-point `OpCode`s (`fadd`, `fsub`, `fmul`, `fdiv`, `ffma`, `fsqrt`,
`fcvt`, `vfcvt`, `fptoui`, `fptosi`) across all IEEE formats (`.h`, `.s`, `.d`, `.q`) and arbitrary
vector/pair trees (`f64`, `v2f64`, `v4f64`, `v8f64`, `f32`, `v4f32`, ...):

1. **Zero overhead on deterministic opcodes:** All 61 non-float opcodes and the 5 deterministic
   float opcodes (`fneg`, `fabs`, `fcmp`, `uitofp`, `sitofp`) are left untouched.
2. **Canonical NaN post-pass (`canonFloatVal`):** Follows the 8 NaN-nondet float opcodes with
   branchless `.fcmp .ord` + `.select` (recursing via `.unpair`/`.mkpair` on `.pair` trees that
   contain floats), collapsing every NaN leaf to `canonNaN f` (`0x7FF8000000000000` for `f64`,
   `0x7FC00000` for `f32`).
3. **Exact `fptoui`/`fptosi` range guard (`detFptouiGuard`/`detFptosiGuard`):** Matches
   `Ops.lean`'s `truncToInt` semantics for ALL `(f : Fmt, n : Nat)` (including `-0.5`, `-1.0`,
   `-2^(n-1)`, `±Inf`, `NaN`, `n = 0`, and `n > exponentBias`), selecting `0#n` out of range.
4. **Soundness & Refinement (`detFloatMod_moduleOk`, `detFloatUnit_qbeCallSpec`):** Every contract
   and `QbeCallSpec` of `M` refines to `detFloatMod M`.
5. **Unconditional `O(1)` Determinism (`detFloatMod_qbe3WpSingleton`):** For ANY closed
   `noStackAlloc` `ModuleOk Γ M` and ANY `Qbe3Wp M fn b0 b1 b2 P` (even `P := fun _ => True`),
   `Qbe3WpSingleton (detFloatMod M) fn b0 b1 b2` holds with ZERO `opsDet`, ZERO per-module float
   proofs, and ZERO kernel interpreter execution — lifting directly to zero-axiom
   `NativeProc.Returns` for ALL `in2Scr1`, `in1Scr2`, `in3Scr0`, and `≤ 3`-buffer wrapped procs!
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open Float.Model (UnpackedFloat)

-- Strict architecture- and example-isolation guard: 0 ISA / 0 Examples imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples"
  if !bad.isEmpty then
    throwError "Qbe3WpDetFloatMod leaked forbidden imports: {bad.toList}"

/-! ## 2. Pure-PHOAS Determinizing Transform (`detFloatMod`) -/

/-- Four-bucket classifier for `OpCode` avoiding 76-way dependent splitters in proofs. -/
public inductive DetOpKind : List Ty → List Ty → Type
  | nanFloat (t : Ty) {sig : List Ty} (code : OpCode sig [t]) : DetOpKind sig [t]
  | fptoui (f : Fmt) (n : Nat) : DetOpKind [.float f] [.bits n]
  | fptosi (f : Fmt) (n : Nat) : DetOpKind [.float f] [.bits n]
  | det {sig rs : List Ty} (code : OpCode sig rs) : DetOpKind sig rs

/-- Classify every `OpCode` into one of 4 determinism buckets (leaving all 61 non-float opcodes
and the 5 deterministic float opcodes `fneg`/`fabs`/`fcmp`/`uitofp`/`sitofp` untouched). -/
@[expose] public def classifyDetOp {sig rs : List Ty} (code : OpCode sig rs) : DetOpKind sig rs :=
  match code with
  | .fadd t => .nanFloat t (.fadd t)
  | .fsub t => .nanFloat t (.fsub t)
  | .fmul t => .nanFloat t (.fmul t)
  | .fdiv t => .nanFloat t (.fdiv t)
  | .ffma t => .nanFloat t (.ffma t)
  | .fsqrt t => .nanFloat t (.fsqrt t)
  | .fcvt f g => .nanFloat (.float g) (.fcvt f g)
  | .vfcvt s d => .nanFloat d (.vfcvt s d)
  | .fptoui f n => .fptoui f n
  | .fptosi f n => .fptosi f n
  | c => .det c

/-- Branchless scalar float NaN canonicalizer: replaces any NaN with `canonNaN f` via
`.fcmp .ord` + `.select` (flag-fused `vucomisd` + `cmovnp` on x86-64 for `f64`). -/
@[expose] public def canonFloatLeaf {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (f : Fmt) (x : V (.float f)) (k : V (.float f) → Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.fcmp .ord (.float f)) (.var x) (.var x)) fun (ok, ()) =>
  .let_ (op3 (.select (.float f)) (.var ok) (.var x) (.imm (canonNaN f))) fun (r, ()) =>
    k r

/-- Recursive PHOAS float-tree NaN canonicalizer (`0` instructions on float-free subtrees;
uses `.unpair`/`.mkpair` on `.pair` trees containing floats, e.g. `v2f64`/`v4f64`/`v8f64`). -/
@[expose] public def canonFloatVal {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (t : Ty) → V t → (V t → Expr V L rs) → Expr V L rs
  | .float f, x, k => canonFloatLeaf f x k
  | .pair s u, x, k =>
    if s.hasFloat || u.hasFloat then
      .let_ (op1 (.unpair s u) (.var x)) fun (x1, x2, ()) =>
      canonFloatVal s x1 fun y1 =>
      canonFloatVal u x2 fun y2 =>
      .let_ (op2 (.mkpair s u) (.var y1) (.var y2)) fun (p, ()) => k p
    else k x
  | .bool, x, k => k x
  | .bits _, x, k => k x

/-- Exact deterministic range guard following `.fptoui f n`: selects `0#n` out of `[0, 2^n)`. -/
@[expose] public def detFptouiGuard {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (f : Fmt) (n : Nat) (a : Arg V (.float f)) (r : V (.bits n))
    (k : V (.bits n) → Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.fcmp .gt (.float f)) a (.imm (floatNegOne f))) fun (loOk, ()) =>
  .let_ (op2 (.fcmp .lt (.float f)) a (.imm (fptouiHiBound f n))) fun (hiOk, ()) =>
  .let_ (op2 (.and .bool) (.var loOk) (.var hiOk)) fun (inRange, ()) =>
  .let_ (op3 (.select (.bits n)) (.var inRange) (.var r) (.imm 0#n)) fun (res, ()) =>
    k res

/-- Exact deterministic range guard following `.fptosi f n`: selects `0#n` when `n = 0` or out of
`[-(2^(n-1)), 2^(n-1))`. -/
@[expose] public def detFptosiGuard {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (f : Fmt) (n : Nat) (a : Arg V (.float f)) (r : V (.bits n))
    (k : V (.bits n) → Expr V L rs) : Expr V L rs :=
  match n with
  | 0 =>
    .let_ (op3 (.select (.bits 0)) (.imm false) (.var r) (.imm 0#0)) fun (res, ()) => k res
  | k' + 1 =>
    .let_ (op2 (.fcmp (fptosiLoCmp f k') (.float f)) a (.imm (fptosiLoBound f k')))
      fun (loOk, ()) =>
    .let_ (op2 (.fcmp .lt (.float f)) a (.imm (fptouiHiBound f k'))) fun (hiOk, ()) =>
    .let_ (op2 (.and .bool) (.var loOk) (.var hiOk)) fun (inRange, ()) =>
    .let_ (op3 (.select (.bits (k' + 1))) (.var inRange) (.var r) (.imm 0#(k' + 1)))
      fun (res, ()) =>
      k res

/-- Determinizing wrapper for a single `let_` binding (0 overhead on deterministic opcodes). -/
@[expose] public def detFloatLet {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (op : Op V ts) (k : Tup V ts → Expr V L rs) : Expr V L rs :=
  match op with
  | ⟨code, args⟩ =>
    match classifyDetOp code with
    | .nanFloat t c =>
      .let_ ⟨c, args⟩ fun (r, ()) => canonFloatVal t r fun r' => k (r', ())
    | .fptoui f n =>
      .let_ ⟨.fptoui f n, args⟩ fun (r, ()) => detFptouiGuard f n args.1 r fun r' => k (r', ())
    | .fptosi f n =>
      .let_ ⟨.fptosi f n, args⟩ fun (r, ()) => detFptosiGuard f n args.1 r fun r' => k (r', ())
    | .det c => .let_ ⟨c, args⟩ k

mutual
/-- Pure-PHOAS determinizing transform on `Expr`. -/
@[expose] public def detFloatExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ op k => detFloatLet op (fun xs => detFloatExpr (k xs))
  | .roAddr sym k => .roAddr sym (fun p => detFloatExpr (k p))
  | .fnAddr sym k => .fnAddr sym (fun p => detFloatExpr (k p))
  | .load t a k => .load t a (fun v => detFloatExpr (k v))
  | .store v a k => .store v a (detFloatExpr k)
  | .call f args k hint => .call f args (fun xs => detFloatExpr (k xs)) hint
  | .callTable tbl idx args k => .callTable tbl idx args (fun xs => detFloatExpr (k xs))
  | .callInd fn args k => .callInd fn args (fun xs => detFloatExpr (k xs))
  | .stackalloc sz al body k =>
      .stackalloc sz al (fun p d => detFloatExpr (body p d)) (fun xs => detFloatExpr (k xs))
  | .jnz c t e => .jnz c (detFloatExpr t) (detFloatExpr e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun Js => detFloatBlocks (bodies Js)) (fun Js => detFloatExpr (k Js))

/-- Pure-PHOAS determinizing transform on `Blocks`. -/
@[expose] public def detFloatBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => detFloatExpr (b xs)) (detFloatBlocks bs)
end

/-- Pure-PHOAS determinizing transform on `Func`. -/
@[expose] public def detFloatFunc {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => detFloatExpr (f V L xs)

/-- Pure-PHOAS determinizing transform on `Fn` (preserving name and signature). -/
@[expose] public def detFloatFn (fn : Fn) : Fn :=
  { fn with body := detFloatFunc fn.body }

/-- Pure-PHOAS determinizing transform on `Module` (preserving externs, exits, rodata, names). -/
@[expose] public def detFloatMod (M : Module) : Module :=
  { M with fns := M.fns.map detFloatFn }

/-! ## 3. Structural Preservation (`Wf`, `callsOk`, `namesNodup`, `noStackAlloc`) -/

private theorem argRel_weaken {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ p ∈ G, p ∈ G') {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ :=
  match h with
  | .var hm => .var (hsub _ hm)
  | .imm c => .imm c

private theorem canonFloatLeaf_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (f : Fmt)
    {x₁ : V₁ (.float f)} {x₂ : V₂ (.float f)} (hx : ⟨.float f, x₁, x₂⟩ ∈ G)
    {k₁ : V₁ (.float f) → Expr V₁ L₁ rs} {k₂ : V₂ (.float f) → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂}, (∀ p ∈ G, p ∈ G') →
      ∀ r₁ r₂, ⟨.float f, r₁, r₂⟩ ∈ G' → Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (canonFloatLeaf f x₁ k₁) (canonFloatLeaf f x₂ k₂) := by
  dsimp only [canonFloatLeaf]
  refine .let_ (.mk _ (.cons (.var hx) (.cons (.var hx) .nil))) fun ⟨ok₁, ()⟩ ⟨ok₂, ()⟩ => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip]))
    (.cons (.var (by simp [Tup.zip, hx])) (.cons (.imm _) .nil)))) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ => ?_
  exact hk (fun p hp => by simp [Tup.zip, hp]) r₁ r₂ (by simp [Tup.zip])

private theorem canonFloatVal_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    (t : Ty) → {G : Ctx V₁ V₂} → {D : Ctx L₁ L₂} →
    {x₁ : V₁ t} → {x₂ : V₂ t} → ⟨t, x₁, x₂⟩ ∈ G →
    {k₁ : V₁ t → Expr V₁ L₁ rs} → {k₂ : V₂ t → Expr V₂ L₂ rs} →
    (∀ {G' : Ctx V₁ V₂}, (∀ p ∈ G, p ∈ G') →
      ∀ r₁ r₂, ⟨t, r₁, r₂⟩ ∈ G' → Wf G' D (k₁ r₁) (k₂ r₂)) →
    Wf G D (canonFloatVal t x₁ k₁) (canonFloatVal t x₂ k₂)
  | .float f, _, _, _, _, hx, _, _, hk => canonFloatLeaf_wf f hx hk
  | .bool, _, _, _, _, hx, _, _, hk => hk (fun _ h => h) _ _ hx
  | .bits _, _, _, _, _, hx, _, _, hk => hk (fun _ h => h) _ _ hx
  | .pair s u, _, _, _, _, hx, _, _, hk => by
    dsimp only [canonFloatVal]
    split
    · refine .let_ (.mk _ (.cons (.var hx) .nil)) fun ⟨a₁, b₁, ()⟩ ⟨a₂, b₂, ()⟩ => ?_
      refine canonFloatVal_wf s (by simp [Tup.zip]) fun hsub1 y₁ y₂ hy₁ => ?_
      refine canonFloatVal_wf u (hsub1 _ (by simp [Tup.zip])) fun hsub2 z₁ z₂ hz₁ => ?_
      refine .let_ (.mk _ (.cons (.var (hsub2 _ hy₁)) (.cons (.var hz₁) .nil)))
        fun ⟨p₁, ()⟩ ⟨p₂, ()⟩ => ?_
      exact hk (fun q hq => by
        simp only [Tup.zip, List.cons_append, List.nil_append, List.mem_cons]
        exact Or.inr (hsub2 _ (hsub1 _ (by simp [Tup.zip, hq])))) p₁ p₂ (by simp [Tup.zip])
    · exact hk (fun _ h => h) _ _ hx

private theorem detFptouiGuard_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (f : Fmt) (n : Nat)
    {a₁ : Arg V₁ (.float f)} {a₂ : Arg V₂ (.float f)} (ha : ArgRel G (.float f) a₁ a₂)
    {r₁ : V₁ (.bits n)} {r₂ : V₂ (.bits n)} (hr : ⟨.bits n, r₁, r₂⟩ ∈ G)
    {k₁ : V₁ (.bits n) → Expr V₁ L₁ rs} {k₂ : V₂ (.bits n) → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂}, (∀ p ∈ G, p ∈ G') →
      ∀ y₁ y₂, ⟨.bits n, y₁, y₂⟩ ∈ G' → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (detFptouiGuard f n a₁ r₁ k₁) (detFptouiGuard f n a₂ r₂ k₂) := by
  dsimp only [detFptouiGuard]
  refine .let_ (.mk _ (.cons ha (.cons (.imm _) .nil))) fun ⟨lo₁, ()⟩ ⟨lo₂, ()⟩ => ?_
  refine .let_ (.mk _ (.cons (argRel_weaken (fun p hp => by simp [Tup.zip, hp]) ha)
    (.cons (.imm _) .nil))) fun ⟨hi₁, ()⟩ ⟨hi₂, ()⟩ => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))
    fun ⟨in₁, ()⟩ ⟨in₂, ()⟩ => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip]))
    (.cons (.var (by simp [Tup.zip, hr])) (.cons (.imm _) .nil)))) fun ⟨y₁, ()⟩ ⟨y₂, ()⟩ => ?_
  exact hk (fun p hp => by simp [Tup.zip, hp]) y₁ y₂ (by simp [Tup.zip])

private theorem detFptosiGuard_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (f : Fmt) (n : Nat)
    {a₁ : Arg V₁ (.float f)} {a₂ : Arg V₂ (.float f)} (ha : ArgRel G (.float f) a₁ a₂)
    {r₁ : V₁ (.bits n)} {r₂ : V₂ (.bits n)} (hr : ⟨.bits n, r₁, r₂⟩ ∈ G)
    {k₁ : V₁ (.bits n) → Expr V₁ L₁ rs} {k₂ : V₂ (.bits n) → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂}, (∀ p ∈ G, p ∈ G') →
      ∀ y₁ y₂, ⟨.bits n, y₁, y₂⟩ ∈ G' → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (detFptosiGuard f n a₁ r₁ k₁) (detFptosiGuard f n a₂ r₂ k₂) := by
  cases n with
  | zero =>
    dsimp only [detFptosiGuard]
    refine .let_ (.mk _ (.cons (.imm _) (.cons (.var hr) (.cons (.imm _) .nil))))
      fun ⟨y₁, ()⟩ ⟨y₂, ()⟩ => ?_
    exact hk (fun p hp => by simp [Tup.zip, hp]) y₁ y₂ (by simp [Tup.zip])
  | succ k' =>
    dsimp only [detFptosiGuard]
    refine .let_ (.mk _ (.cons ha (.cons (.imm _) .nil))) fun ⟨lo₁, ()⟩ ⟨lo₂, ()⟩ => ?_
    refine .let_ (.mk _ (.cons (argRel_weaken (fun p hp => by simp [Tup.zip, hp]) ha)
      (.cons (.imm _) .nil))) fun ⟨hi₁, ()⟩ ⟨hi₂, ()⟩ => ?_
    refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))
      fun ⟨in₁, ()⟩ ⟨in₂, ()⟩ => ?_
    refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip]))
      (.cons (.var (by simp [Tup.zip, hr])) (.cons (.imm _) .nil)))) fun ⟨y₁, ()⟩ ⟨y₂, ()⟩ => ?_
    exact hk (fun p hp => by simp [Tup.zip, hp]) y₁ y₂ (by simp [Tup.zip])

private theorem detFloatLet_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs ts : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {op₁ : Op V₁ ts} {op₂ : Op V₂ ts}
    (hop : OpRel G op₁ op₂)
    {k₁ : Tup V₁ ts → Expr V₁ L₁ rs} {k₂ : Tup V₂ ts → Expr V₂ L₂ rs}
    (hk : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    Wf G D (detFloatLet op₁ k₁) (detFloatLet op₂ k₂) := by
  cases hop with
  | mk code hargs =>
    dsimp only [detFloatLet]
    cases classifyDetOp code with
    | nanFloat t c =>
      refine .let_ (.mk c hargs) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ => ?_
      refine canonFloatVal_wf t (by simp [Tup.zip]) fun hsub y₁ y₂ hy => ?_
      exact (hk (y₁, ()) (y₂, ())).weaken (fun p hp => by
        simp only [Tup.zip, List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hy
        · exact hsub _ (by simp [Tup.zip, hp'])) (fun _ h => h)
    | fptoui f n =>
      rcases hargs with ⟨⟩ | ⟨ha, hnil⟩
      refine .let_ (.mk (.fptoui f n) (.cons ha hnil)) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ => ?_
      refine detFptouiGuard_wf f n (argRel_weaken (fun p hp => by simp [Tup.zip, hp]) ha)
        (by simp [Tup.zip]) fun hsub y₁ y₂ hy => ?_
      exact (hk (y₁, ()) (y₂, ())).weaken (fun p hp => by
        simp only [Tup.zip, List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hy
        · exact hsub _ (by simp [Tup.zip, hp'])) (fun _ h => h)
    | fptosi f n =>
      rcases hargs with ⟨⟩ | ⟨ha, hnil⟩
      refine .let_ (.mk (.fptosi f n) (.cons ha hnil)) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ => ?_
      refine detFptosiGuard_wf f n (argRel_weaken (fun p hp => by simp [Tup.zip, hp]) ha)
        (by simp [Tup.zip]) fun hsub y₁ y₂ hy => ?_
      exact (hk (y₁, ()) (y₂, ())).weaken (fun p hp => by
        simp only [Tup.zip, List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hy
        · exact hsub _ (by simp [Tup.zip, hp'])) (fun _ h => h)
    | det c => exact .let_ (.mk c hargs) hk

mutual
private theorem detFloatExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    {G : Ctx V₁ V₂} → {D : Ctx L₁ L₂} → {e₁ : Expr V₁ L₁ rs} → {e₂ : Expr V₂ L₂ rs} →
    Wf G D e₁ e₂ → Wf G D (detFloatExpr e₁) (detFloatExpr e₂)
  | _, _, _, _, .let_ hop hk => detFloatLet_wf hop fun xs₁ xs₂ => detFloatExpr_wf (hk xs₁ xs₂)
  | _, _, _, _, .roAddr sym hk => .roAddr sym fun v₁ v₂ => detFloatExpr_wf (hk v₁ v₂)
  | _, _, _, _, .fnAddr sym hk => .fnAddr sym fun v₁ v₂ => detFloatExpr_wf (hk v₁ v₂)
  | _, _, _, _, .load t ha hk => .load t ha fun v₁ v₂ => detFloatExpr_wf (hk v₁ v₂)
  | _, _, _, _, .store hv ha hk => .store hv ha (detFloatExpr_wf hk)
  | _, _, _, _, .call f hargs hk => .call f hargs fun xs₁ xs₂ => detFloatExpr_wf (hk xs₁ xs₂)
  | _, _, _, _, .callTable tbl hidx hargs hk =>
      .callTable tbl hidx hargs fun xs₁ xs₂ => detFloatExpr_wf (hk xs₁ xs₂)
  | _, _, _, _, .callInd hfn hargs hk =>
      .callInd hfn hargs fun xs₁ xs₂ => detFloatExpr_wf (hk xs₁ xs₂)
  | _, _, _, _, .stackalloc sz al hbody hk =>
      .stackalloc sz al (fun p₁ p₂ d₁ d₂ => detFloatExpr_wf (hbody p₁ p₂ d₁ d₂))
        (fun xs₁ xs₂ => detFloatExpr_wf (hk xs₁ xs₂))
  | _, _, _, _, .jnz hc ht he => .jnz hc (detFloatExpr_wf ht) (detFloatExpr_wf he)
  | _, _, _, _, .jump hj hargs => .jump hj hargs
  | _, _, _, _, .ret hvs => .ret hvs
  | _, _, _, _, .exit f hargs => .exit f hargs
  | _, _, _, _, .hlt => .hlt
  | _, _, _, _, .group hb hk =>
      .group (fun Js₁ Js₂ => detFloatBlocks_wf (hb Js₁ Js₂))
        (fun Js₁ Js₂ => detFloatExpr_wf (hk Js₁ Js₂))

private theorem detFloatBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} :
    {G : Ctx V₁ V₂} → {D : Ctx L₁ L₂} → {sig : List (List Ty)} →
    {bs₁ : Blocks V₁ L₁ rs sig} → {bs₂ : Blocks V₂ L₂ rs sig} →
    WfB G D bs₁ bs₂ → WfB G D (detFloatBlocks bs₁) (detFloatBlocks bs₂)
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons hb hbs =>
      .cons (fun xs₁ xs₂ => detFloatExpr_wf (hb xs₁ xs₂)) (detFloatBlocks_wf hbs)
end

/-- `detFloatFunc` preserves PHOAS well-formedness (`Func.Wf`). -/
public theorem detFloatFunc_wf {as rs : List Ty} {f : Func as rs} (hwf : f.Wf) :
    (detFloatFunc f).Wf :=
  fun V₁ V₂ L₁ L₂ xs₁ xs₂ => detFloatExpr_wf (hwf V₁ V₂ L₁ L₂ xs₁ xs₂)

/-- `detFloatFn` preserves function well-formedness (`Fn.Wf`). -/
public theorem detFloatFn_wf {fn : Fn} (hwf : fn.Wf) : (detFloatFn fn).Wf :=
  detFloatFunc_wf hwf

private theorem canonFloatVal_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    (t : Ty) → (x : Unit) → (k : Unit → Expr (fun _ => Unit) (fun _ => Unit) rs) →
    (canonFloatVal t x k).callsOk allowed exits ↔ (k ()).callsOk allowed exits
  | .float _, _, _ | .bool, _, _ | .bits _, _, _ => Iff.rfl
  | .pair s u, _, _ => by
    dsimp only [canonFloatVal]; split
    · dsimp only [Expr.callsOk]
      rw [canonFloatVal_callsOk s () _, canonFloatVal_callsOk u () _]; rfl
    · rfl

private theorem detFloatLet_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    (op : Op (fun _ => Unit) ts)
    (k : Tup (fun _ => Unit) ts → Expr (fun _ => Unit) (fun _ => Unit) rs) :
    (detFloatLet op k).callsOk allowed exits ↔ (k (Tup.units ts)).callsOk allowed exits := by
  rcases op with ⟨code, args⟩
  dsimp only [detFloatLet]
  cases classifyDetOp code with
  | nanFloat t _ => dsimp only [Expr.callsOk, Tup.units]; exact canonFloatVal_callsOk t () _
  | fptoui _ _ => rfl
  | fptosi _ n => cases n <;> rfl
  | det _ => rfl

mutual
private theorem detFloatExpr_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    (detFloatExpr e).callsOk allowed exits ↔ e.callsOk allowed exits
  | .let_ op k => by
    dsimp only [detFloatExpr, Expr.callsOk]
    rw [detFloatLet_callsOk, detFloatExpr_callsOk (k (Tup.units _))]
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => detFloatExpr_callsOk (k ())
  | .store _ _ k => detFloatExpr_callsOk k
  | .call _ _ k _ => and_congr_right fun _ => detFloatExpr_callsOk (k (Tup.units _))
  | .callTable _ _ _ k => and_congr_right fun _ => detFloatExpr_callsOk (k (Tup.units _))
  | .callInd _ _ k => detFloatExpr_callsOk (k (Tup.units _))
  | .stackalloc _ _ body k =>
    and_congr (detFloatExpr_callsOk (body () ())) (detFloatExpr_callsOk (k (Tup.units _)))
  | .jnz _ t e => and_congr (detFloatExpr_callsOk t) (detFloatExpr_callsOk e)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => Iff.rfl
  | .group bodies k =>
    and_congr (detFloatBlocks_callsOk (bodies (Tup.units _)))
      (detFloatExpr_callsOk (k (Tup.units _)))

private theorem detFloatBlocks_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    (detFloatBlocks bs).callsOk allowed exits ↔ bs.callsOk allowed exits
  | _, .nil => Iff.rfl
  | _, .cons b bs => and_congr (detFloatExpr_callsOk (b (Tup.units _))) (detFloatBlocks_callsOk bs)
end

public theorem detFloatMod_externs (M : Module) : (detFloatMod M).externs = M.externs := rfl
public theorem detFloatMod_exits (M : Module) : (detFloatMod M).exits = M.exits := rfl
public theorem detFloatMod_rodata (M : Module) : (detFloatMod M).rodata = M.rodata := rfl

public theorem detFloatMod_names (M : Module) : (detFloatMod M).names = M.names := by
  dsimp only [Module.names, detFloatMod]; rw [List.map_map]; rfl

public theorem detFloatMod_sigs (M : Module) : (detFloatMod M).sigs = M.sigs := by
  dsimp only [Module.sigs, detFloatMod]; rw [List.map_map]; rfl

public theorem detFloatMod_namesNodup {M : Module} (hnd : M.namesNodup) :
    (detFloatMod M).namesNodup := by
  dsimp only [Module.namesNodup] at hnd ⊢; rwa [detFloatMod_names]

mutual
/-- Direct `Expr` check for absence of `.stackalloc` (analogous to `Expr.opsDet`). -/
@[expose] public def exprNoStackAlloc {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprNoStackAlloc (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => exprNoStackAlloc (k ())
  | .store _ _ k => exprNoStackAlloc k
  | .call _ _ k _ | .callTable _ _ _ k | .callInd _ _ k => exprNoStackAlloc (k (Tup.units _))
  | .stackalloc _ _ _ _ => false
  | .jnz _ t e => exprNoStackAlloc t && exprNoStackAlloc e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k =>
    blocksNoStackAlloc (bodies (Tup.units _)) && exprNoStackAlloc (k (Tup.units _))

/-- Direct `Blocks` check for absence of `.stackalloc` (analogous to `Blocks.opsDet`). -/
@[expose] public def blocksNoStackAlloc {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => exprNoStackAlloc (b (Tup.units _)) && blocksNoStackAlloc bs
end

mutual
private theorem toTFlat_noStackAlloc_eq_of_wf {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {e₁ : Expr K KL rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs} (hwf : Wf G D e₁ e₂) :
    ∀ nv nl, (toTFlat e₁ nv nl).noStackAlloc = exprNoStackAlloc e₂ := by
  cases hwf with
  | let_ hop hk =>
    intro nv nl; cases hop
    exact toTFlat_noStackAlloc_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | roAddr _ hk | fnAddr _ hk | load _ _ hk =>
    intro nv nl; exact toTFlat_noStackAlloc_eq_of_wf (hk nv ()) (nv + 1) nl
  | store _ _ hk => intro nv nl; exact toTFlat_noStackAlloc_eq_of_wf hk nv nl
  | call _ _ hk | callTable _ _ _ hk | callInd _ _ hk =>
    intro nv nl
    exact toTFlat_noStackAlloc_eq_of_wf (hk (Tup.levels _ nv) (Tup.units _)) (nv + _) nl
  | stackalloc _ _ _ _ | jump _ _ | ret _ | exit _ _ | hlt => intro _ _; rfl
  | jnz _ ht he =>
    intro nv nl; dsimp only [toTFlat, TFlat.noStackAlloc, exprNoStackAlloc]
    rw [toTFlat_noStackAlloc_eq_of_wf ht nv nl, toTFlat_noStackAlloc_eq_of_wf he nv nl]
  | @group _ _ sig _ _ _ _ hb hk =>
    intro nv nl; dsimp only [toTFlat, TFlat.noStackAlloc, exprNoStackAlloc]
    rw [toTBlocks_noStackAlloc_eq_of_wfB (hb (Tup.levels sig nl) (Tup.units sig)) nv
        (nl + sig.length),
      toTFlat_noStackAlloc_eq_of_wf (hk (Tup.levels sig nl) (Tup.units sig)) nv (nl + sig.length)]

private theorem toTBlocks_noStackAlloc_eq_of_wfB {rs : List Ty} {G : Ctx K (fun _ => Unit)}
    {D : Ctx KL (fun _ => Unit)} {sig : List (List Ty)} {bs₁ : Blocks K KL rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} (hwf : WfB G D bs₁ bs₂) :
    ∀ nv nl, (toTBlocks bs₁ nv nl).noStackAlloc = blocksNoStackAlloc bs₂ := by
  cases hwf with
  | nil => intro _ _; rfl
  | cons hb hbs =>
    intro nv nl; dsimp only [toTBlocks, TBlocks.noStackAlloc, blocksNoStackAlloc]
    rw [toTFlat_noStackAlloc_eq_of_wf (hb (Tup.levels _ nv) (Tup.units _)) (nv + _) nl,
      toTBlocks_noStackAlloc_eq_of_wfB hbs nv nl]
end

private theorem canonFloatVal_noStackAlloc {rs : List Ty} :
    (t : Ty) → (x : Unit) → (k : Unit → Expr (fun _ => Unit) (fun _ => Unit) rs) →
    exprNoStackAlloc (canonFloatVal t x k) = exprNoStackAlloc (k ())
  | .float _, _, _ | .bool, _, _ | .bits _, _, _ => rfl
  | .pair s u, _, _ => by
    dsimp only [canonFloatVal]; split
    · dsimp only [exprNoStackAlloc]
      rw [canonFloatVal_noStackAlloc s () _, canonFloatVal_noStackAlloc u () _]; rfl
    · rfl

private theorem detFloatLet_noStackAlloc {rs ts : List Ty} (op : Op (fun _ => Unit) ts)
    (k : Tup (fun _ => Unit) ts → Expr (fun _ => Unit) (fun _ => Unit) rs) :
    exprNoStackAlloc (detFloatLet op k) = exprNoStackAlloc (k (Tup.units ts)) := by
  rcases op with ⟨code, args⟩
  dsimp only [detFloatLet]
  cases classifyDetOp code with
  | nanFloat t _ =>
    dsimp only [exprNoStackAlloc, Tup.units]; exact canonFloatVal_noStackAlloc t () _
  | fptoui _ _ => rfl
  | fptosi _ n => cases n <;> rfl
  | det _ => rfl

mutual
private theorem detFloatExpr_noStackAlloc {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    exprNoStackAlloc (detFloatExpr e) = exprNoStackAlloc e
  | .let_ op k => by
    dsimp only [detFloatExpr, exprNoStackAlloc]
    rw [detFloatLet_noStackAlloc, detFloatExpr_noStackAlloc (k (Tup.units _))]
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => detFloatExpr_noStackAlloc (k ())
  | .store _ _ k => detFloatExpr_noStackAlloc k
  | .call _ _ k _ | .callTable _ _ _ k | .callInd _ _ k =>
    detFloatExpr_noStackAlloc (k (Tup.units _))
  | .stackalloc _ _ _ _ | .jump _ _ | .ret _ | .exit _ _ | .hlt => rfl
  | .jnz _ t e => by
    dsimp only [detFloatExpr, exprNoStackAlloc]
    rw [detFloatExpr_noStackAlloc t, detFloatExpr_noStackAlloc e]
  | .group bodies k => by
    dsimp only [detFloatExpr, exprNoStackAlloc]
    rw [detFloatBlocks_noStackAlloc (bodies (Tup.units _)),
      detFloatExpr_noStackAlloc (k (Tup.units _))]

private theorem detFloatBlocks_noStackAlloc {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    blocksNoStackAlloc (detFloatBlocks bs) = blocksNoStackAlloc bs
  | _, .nil => rfl
  | _, .cons b bs => by
    dsimp only [detFloatBlocks, blocksNoStackAlloc]
    rw [detFloatExpr_noStackAlloc (b (Tup.units _)), detFloatBlocks_noStackAlloc bs]
end

public theorem detFloatFn_noStackAlloc {fn : Fn} (hwf : fn.Wf) :
    (detFloatFn fn).noStackAlloc = fn.noStackAlloc := by
  dsimp only [Fn.noStackAlloc, detFloatFn, reifyFunc]
  rw [toTFlat_noStackAlloc_eq_of_wf
      ((detFloatFunc_wf hwf) K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels fn.as 0)
        (Tup.units fn.as)),
    toTFlat_noStackAlloc_eq_of_wf
      (hwf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels fn.as 0) (Tup.units fn.as))]
  exact detFloatExpr_noStackAlloc _

/-- Direct `Module` check for absence of `.stackalloc` avoiding `reifyFunc`/`toTFlat`. -/
@[expose] public def moduleExprNoStackAlloc (M : Module) : Bool :=
  M.fns.all fun fn => exprNoStackAlloc (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

/-- Prove `M.noStackAlloc = true` directly from `moduleExprNoStackAlloc M = true` (zero
`toTFlat`!). -/
public theorem module_noStackAlloc_of_exprNoStackAlloc {M : Module}
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (h : moduleExprNoStackAlloc M = true) :
    M.noStackAlloc = true := by
  rw [Module.noStackAlloc, List.all_eq_true]
  intro fn hfn
  dsimp only [Fn.noStackAlloc, reifyFunc]
  rw [toTFlat_noStackAlloc_eq_of_wf
    ((hwf fn hfn) K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels fn.as 0) (Tup.units fn.as))]
  exact List.all_eq_true.mp h fn hfn

/-- Prove `U.mod.noStackAlloc = true` directly from `moduleExprNoStackAlloc U.mod = true`. -/
public theorem qbeUnit_noStackAlloc_of_exprNoStackAlloc (U : QbeUnit)
    (h : moduleExprNoStackAlloc U.mod = true) : U.mod.noStackAlloc = true :=
  module_noStackAlloc_of_exprNoStackAlloc (fun fn hfn => by
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
    exact (U.bodyEnv_ok.fnsOk pre fn post hsplit).1) h

/-- `detFloatMod` preserves `noStackAlloc = true` for any well-formed module. -/
public theorem detFloatMod_noStackAlloc {M : Module} (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hno : M.noStackAlloc = true) : (detFloatMod M).noStackAlloc = true := by
  rw [Module.noStackAlloc, detFloatMod, List.all_map, List.all_eq_true]
  intro fn hfn
  dsimp only [Function.comp_def]
  rw [detFloatFn_noStackAlloc (hwf fn hfn)]
  exact List.all_eq_true.mp hno fn hfn

/-- `detFloatMod` preserves `noStackAlloc = true` for any `ModuleOk Γ M`. -/
public theorem detFloatMod_noStackAlloc_of_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (hno : M.noStackAlloc = true) : (detFloatMod M).noStackAlloc = true :=
  detFloatMod_noStackAlloc (fun _fn hfn => hM.wf_mem hfn) hno

/-! ## 4. Soundness / Refinement (`detFloatMod_moduleOk`, `detFloatUnit_qbeCallSpec`) -/

/-- Value-level canonicalizer matching `canonFloatVal`: replaces every NaN leaf with `canonNaN f`.
-/
@[expose] public def canonVal : (t : Ty) → Val t → Val t
  | .float f, x => if isFloatNaN f x then canonNaN f else x
  | .pair s u, (a, b) => (canonVal s a, canonVal u b)
  | .bool, x => x
  | .bits _, x => x

private theorem canonVal_of_noFloat :
    (t : Ty) → (x : Val t) → t.hasFloat = false → canonVal t x = x
  | .bool, _, _ | .bits _, _, _ => rfl
  | .float _, _, h => by simp [Ty.hasFloat] at h
  | .pair s u, (a, b), h => by
    simp only [Ty.hasFloat, Bool.or_eq_false_iff] at h
    exact Prod.ext (canonVal_of_noFloat s a h.1) (canonVal_of_noFloat u b h.2)

private theorem canonVal_default : (t : Ty) → canonVal t (Val.inhabited t).default =
    (Val.inhabited t).default
  | .bool | .bits _ => rfl
  | .float f => by
    have h0 : isFloatNaN f (0#f.width) = false := by cases f <;> decide
    change (if isFloatNaN f 0#f.width then canonNaN f else 0#f.width) = 0#f.width
    simp [h0]
  | .pair s u => Prod.ext (canonVal_default s) (canonVal_default u)

private theorem canonFloatVal_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    (t : Ty) → (x : Val t) → (k : Val t → Expr Val Cont rs) →
    wp Γ Q X (canonFloatVal t x k) m ↔ wp Γ Q X (k (canonVal t x)) m
  | .float f, x, k => by
    dsimp only [canonFloatVal, canonFloatLeaf, canonVal, wp, Op.wp, OpCode.wp, vals, Arg.val,
      op2, op3, liftFCmp]
    simp only [fcmpLeaf_ord_self f x]
    cases isFloatNaN f x <;> rfl
  | .bool, _, _ | .bits _, _, _ => Iff.rfl
  | .pair s u, (a, b), k => by
    dsimp only [canonFloatVal]
    by_cases hf : (s.hasFloat || u.hasFloat) = true
    · rw [ite_eq_left hf]
      dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, op1, op2]
      rw [canonFloatVal_wp s a _, canonFloatVal_wp u b _]; rfl
    · have hsf : s.hasFloat = false ∧ u.hasFloat = false := by
        simpa [Bool.or_eq_false_iff] using Bool.eq_false_iff.mpr hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte, canonVal,
        canonVal_of_noFloat s a hsf.1, canonVal_of_noFloat u b hsf.2]

private theorem detFptouiGuard_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (f : Fmt) (n : Nat) (a : Arg Val (.float f)) (r : BitVec n)
    (k : BitVec n → Expr Val Cont rs) :
    wp Γ Q X (detFptouiGuard f n a r k) m ↔
      wp Γ Q X (k (match truncToInt (unpackFloat f a.val) with
        | some z => if 0 ≤ z ∧ z < (2 ^ n : Int) then r else 0#n
        | none => 0#n)) m := by
  dsimp only [detFptouiGuard, wp, Op.wp, OpCode.wp, vals, op2, op3, liftFCmp, lift2]
  simp only [Arg.val_var, Arg.val_imm, fptoui_range_exact f n a.val]
  cases truncToInt (unpackFloat f a.val) with
  | none => rfl
  | some z => by_cases h : 0 ≤ z ∧ z < (2 ^ n : Int) <;> simp [h]

private theorem detFptosiGuard_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (f : Fmt) (n : Nat) (a : Arg Val (.float f)) (r : BitVec n)
    (k : BitVec n → Expr Val Cont rs) :
    wp Γ Q X (detFptosiGuard f n a r k) m ↔
      wp Γ Q X (k (if n = 0 then 0#n else
        match truncToInt (unpackFloat f a.val) with
        | some z => if -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) then r else 0#n
        | none => 0#n)) m := by
  cases n with
  | zero =>
    dsimp only [detFptosiGuard, wp, Op.wp, OpCode.wp, vals, op3]
    simp only [Arg.val_var, Arg.val_imm, ↓reduceIte]; rfl
  | succ k' =>
    dsimp only [detFptosiGuard, wp, Op.wp, OpCode.wp, vals, op2, op3, liftFCmp, lift2]
    simp only [Arg.val_var, Arg.val_imm, fptosi_range_exact f k' a.val, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    cases truncToInt (unpackFloat f a.val) with
    | none => simp
    | some z => by_cases h : -(2 ^ k' : Int) ≤ z ∧ z < (2 ^ k' : Int) <;> simp [h]

private theorem floatResultWp_canon_iff (f : Fmt) (res : UnpackedFloat)
    (P : BitVec f.width → Prop) :
    floatResultWp f res (fun r => P (if isFloatNaN f r then canonNaN f else r)) ↔
      P (if res.isNaN then canonNaN f else packFloat f res) := by
  dsimp only [floatResultWp]
  cases hnan : res.isNaN with
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun h => by simpa only [ite_self] using h (canonNaN f) (isFloatNaN_packedNaN f),
      fun hP r hr => by simp only [hr, ↓reduceIte]; exact hP⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnf : isFloatNaN f (packFloat f res) = false := by rw [isFloatNaN_packFloat, hnan]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]

private theorem evalFloat1_isSome (op : Float.Model.Format → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a : Val t), ∃ r, evalFloat1 op t a = some r
  | .bool, a => ⟨a, rfl⟩
  | .bits _, a => ⟨a, rfl⟩
  | .float f, a => ⟨evalFloatLeaf1 op f a, rfl⟩
  | .pair s u, (a1, a2) => by
    obtain ⟨r1, h1⟩ := evalFloat1_isSome op s a1
    obtain ⟨r2, h2⟩ := evalFloat1_isSome op u a2
    exact ⟨(r1, r2), by simp [evalFloat1, h1, h2]⟩

private theorem evalFloat2_isSome
    (op : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t), ∃ r, evalFloat2 op t a b = some r
  | .bool, a, _ => ⟨a, rfl⟩
  | .bits _, a, _ => ⟨a, rfl⟩
  | .float f, a, b => ⟨evalFloatLeaf2 op f a b, rfl⟩
  | .pair s u, (a1, a2), (b1, b2) => by
    obtain ⟨r1, h1⟩ := evalFloat2_isSome op s a1 b1
    obtain ⟨r2, h2⟩ := evalFloat2_isSome op u a2 b2
    exact ⟨(r1, r2), by simp [evalFloat2, h1, h2]⟩

private theorem evalFloat3_isSome
    (op : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t), ∃ r, evalFloat3 op t a b c = some r
  | .bool, a, _, _ => ⟨a, rfl⟩
  | .bits _, a, _, _ => ⟨a, rfl⟩
  | .float f, a, b, c => ⟨evalFloatLeaf3 op f a b c, rfl⟩
  | .pair s u, (a1, a2), (b1, b2), (c1, c2) => by
    obtain ⟨r1, h1⟩ := evalFloat3_isSome op s a1 b1 c1
    obtain ⟨r2, h2⟩ := evalFloat3_isSome op u a2 b2 c2
    exact ⟨(r1, r2), by simp [evalFloat3, h1, h2]⟩

private theorem liftFloatRel1_canon_iff
    (op : Float.Model.Format → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (P : Val t → Prop),
      liftFloatRel1 op t a (fun r => P (canonVal t r)) ↔
        ∀ r, evalFloat1 op t a = some r → P r
  | .bool, _, _ | .bits _, _, _ => by simp [liftFloatRel1, canonVal, evalFloat1]
  | .float f, a, P => by
    dsimp only [liftFloatRel1, canonVal, evalFloat1, evalFloatLeaf1]
    rw [floatResultWp_canon_iff]; simp
  | .pair s u, (a1, a2), P => by
    change liftFloatRel1 op s a1 (fun r1 =>
        liftFloatRel1 op u a2 (fun r2 => P (canonVal s r1, canonVal u r2))) ↔
      ∀ r, (do let r1 ← evalFloat1 op s a1; let r2 ← evalFloat1 op u a2; pure (r1, r2)) =
        some r → P r
    have h2 : ∀ r1, liftFloatRel1 op u a2 (fun r2 => P (canonVal s r1, canonVal u r2)) ↔
        ∀ r2, evalFloat1 op u a2 = some r2 → P (canonVal s r1, r2) :=
      fun r1 => liftFloatRel1_canon_iff op u a2 (fun r2 => P (canonVal s r1, r2))
    have hfun : (fun r1 => liftFloatRel1 op u a2 (fun r2 => P (canonVal s r1, canonVal u r2))) =
        (fun r1 => (fun x => ∀ r2, evalFloat1 op u a2 = some r2 → P (x, r2)) (canonVal s r1)) :=
      funext fun r1 => propext (h2 r1)
    rw [hfun, liftFloatRel1_canon_iff op s a1
      (fun x => ∀ r2, evalFloat1 op u a2 = some r2 → P (x, r2))]
    obtain ⟨r1, h1⟩ := evalFloat1_isSome op s a1
    obtain ⟨r2, hr2⟩ := evalFloat1_isSome op u a2
    simp [h1, hr2]

private theorem liftFloatRel2_canon_iff
    (op : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (P : Val t → Prop),
      liftFloatRel2 op t a b (fun r => P (canonVal t r)) ↔
        ∀ r, evalFloat2 op t a b = some r → P r
  | .bool, _, _, _ | .bits _, _, _, _ => by simp [liftFloatRel2, canonVal, evalFloat2]
  | .float f, a, b, P => by
    dsimp only [liftFloatRel2, canonVal, evalFloat2, evalFloatLeaf2]
    rw [floatResultWp_canon_iff]; simp
  | .pair s u, (a1, a2), (b1, b2), P => by
    change liftFloatRel2 op s a1 b1 (fun r1 =>
        liftFloatRel2 op u a2 b2 (fun r2 => P (canonVal s r1, canonVal u r2))) ↔
      ∀ r, (do let r1 ← evalFloat2 op s a1 b1; let r2 ← evalFloat2 op u a2 b2; pure (r1, r2)) =
        some r → P r
    have h2 : ∀ r1, liftFloatRel2 op u a2 b2 (fun r2 => P (canonVal s r1, canonVal u r2)) ↔
        ∀ r2, evalFloat2 op u a2 b2 = some r2 → P (canonVal s r1, r2) :=
      fun r1 => liftFloatRel2_canon_iff op u a2 b2 (fun r2 => P (canonVal s r1, r2))
    have hfun : (fun r1 => liftFloatRel2 op u a2 b2 (fun r2 => P (canonVal s r1, canonVal u r2))) =
        (fun r1 => (fun x => ∀ r2, evalFloat2 op u a2 b2 = some r2 → P (x, r2)) (canonVal s r1)) :=
      funext fun r1 => propext (h2 r1)
    rw [hfun, liftFloatRel2_canon_iff op s a1 b1
      (fun x => ∀ r2, evalFloat2 op u a2 b2 = some r2 → P (x, r2))]
    obtain ⟨r1, h1⟩ := evalFloat2_isSome op s a1 b1
    obtain ⟨r2, hr2⟩ := evalFloat2_isSome op u a2 b2
    simp [h1, hr2]

private theorem liftFloatRel3_canon_iff
    (op : Float.Model.Format → UnpackedFloat → UnpackedFloat → UnpackedFloat → UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (P : Val t → Prop),
      liftFloatRel3 op t a b c (fun r => P (canonVal t r)) ↔
        ∀ r, evalFloat3 op t a b c = some r → P r
  | .bool, _, _, _, _ | .bits _, _, _, _, _ => by simp [liftFloatRel3, canonVal, evalFloat3]
  | .float f, a, b, c, P => by
    dsimp only [liftFloatRel3, canonVal, evalFloat3, evalFloatLeaf3]
    rw [floatResultWp_canon_iff]; simp
  | .pair s u, (a1, a2), (b1, b2), (c1, c2), P => by
    change liftFloatRel3 op s a1 b1 c1 (fun r1 =>
        liftFloatRel3 op u a2 b2 c2 (fun r2 => P (canonVal s r1, canonVal u r2))) ↔
      ∀ r, ((evalFloat3 op s a1 b1 c1).bind fun r1 =>
        (evalFloat3 op u a2 b2 c2).bind fun r2 => some (r1, r2)) = some r → P r
    have h2 : ∀ r1, liftFloatRel3 op u a2 b2 c2 (fun r2 => P (canonVal s r1, canonVal u r2)) ↔
        ∀ r2, evalFloat3 op u a2 b2 c2 = some r2 → P (canonVal s r1, r2) :=
      fun r1 => liftFloatRel3_canon_iff op u a2 b2 c2 (fun r2 => P (canonVal s r1, r2))
    have hfun : (fun r1 => liftFloatRel3 op u a2 b2 c2
          (fun r2 => P (canonVal s r1, canonVal u r2))) =
        (fun r1 => (fun x => ∀ r2, evalFloat3 op u a2 b2 c2 = some r2 → P (x, r2))
          (canonVal s r1)) :=
      funext fun r1 => propext (h2 r1)
    rw [hfun, liftFloatRel3_canon_iff op s a1 b1 c1
      (fun x => ∀ r2, evalFloat3 op u a2 b2 c2 = some r2 → P (x, r2))]
    obtain ⟨r1, h1⟩ := evalFloat3_isSome op s a1 b1 c1
    obtain ⟨r2, hr2⟩ := evalFloat3_isSome op u a2 b2 c2
    simp [h1, hr2]

private theorem convertFloat_canon_iff (src dst : Fmt) (b : BitVec src.width)
    (P : BitVec dst.width → Prop) :
    convertFloat src dst b (fun r => P (if isFloatNaN dst r then canonNaN dst else r)) ↔
      P (evalConvertFloat src dst b) := by
  dsimp only [convertFloat, evalConvertFloat]
  cases hu : unpackFloat src b with
  | notANumber =>
    exact ⟨fun h => by simpa only [ite_self] using h (canonNaN dst) (isFloatNaN_packedNaN dst),
      fun hP r hr => by simp only [hr, ↓reduceIte]; exact hP⟩
  | infinity s =>
    have hnf : isFloatNaN dst (packFloat dst (.infinity s)) = false :=
      isFloatNaN_packFloat dst (.infinity s)
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  | zero s =>
    have hnf : isFloatNaN dst (packFloat dst (.zero s)) = false :=
      isFloatNaN_packFloat dst (.zero s)
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  | finite s m e hm =>
    have hnf : isFloatNaN dst (packFloat dst (UnpackedFloat.round dst.format s m e)) = false := by
      rw [isFloatNaN_packFloat, round_isNaN_false]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]

private theorem convertFloatTree_canon_iff :
    ∀ (s d : Ty) (a : Val s) (P : Val d → Prop),
      convertFloatTree s d a (fun r => P (canonVal d r)) ↔
        P (evalConvertFloatTree s d a)
  | .float f, .float g, a, P => convertFloat_canon_iff f g a P
  | .pair s1 s2, .pair d1 d2, (a1, a2), P => by
    change convertFloatTree s1 d1 a1 (fun r1 =>
        convertFloatTree s2 d2 a2 fun r2 => P (canonVal d1 r1, canonVal d2 r2)) ↔
      P (evalConvertFloatTree s1 d1 a1, evalConvertFloatTree s2 d2 a2)
    have h2 : ∀ r1, convertFloatTree s2 d2 a2 (fun r2 => P (canonVal d1 r1, canonVal d2 r2)) ↔
        P (canonVal d1 r1, evalConvertFloatTree s2 d2 a2) :=
      fun r1 => convertFloatTree_canon_iff s2 d2 a2 (fun r2 => P (canonVal d1 r1, r2))
    have h3 : (fun r1 => convertFloatTree s2 d2 a2 fun r2 => P (canonVal d1 r1, canonVal d2 r2)) =
        (fun r1 => (fun x => P (x, evalConvertFloatTree s2 d2 a2)) (canonVal d1 r1)) :=
      funext fun r1 => propext (h2 r1)
    rw [h3]
    exact convertFloatTree_canon_iff s1 d1 a1 (fun x => P (x, evalConvertFloatTree s2 d2 a2))
  | .bool, d, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default d]
  | .bits _, d, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default d]
  | .float _, .bool, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default .bool]
  | .float _, .bits n, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default (.bits n)]
  | .float _, .pair d1 d2, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default (.pair d1 d2)]
  | .pair _ _, .bool, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default .bool]
  | .pair _ _, .bits n, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default (.bits n)]
  | .pair _ _, .float g, _, P => by
    dsimp only [convertFloatTree, evalConvertFloatTree]; rw [canonVal_default (.float g)]

/-- Exact characterization of `detFloatLet` WP for ALL 76 `OpCode`s:
`wp Γ Q X (detFloatLet op k) m ↔ ∃ r, op.code.eval? (vals op.args) = some r ∧ wp Γ Q X (k r) m`. -/
private theorem detFloatLet_wp_iff {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (detFloatLet op k) m ↔
      ∃ r : Tup Val ts, op.code.eval? (vals op.args) = some r ∧ wp Γ Q X (k r) m := by
  rcases op with ⟨code, args⟩
  cases code with
  | fadd t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel2_canon_iff _ t _ _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat2_isSome UnpackedFloat.add t (vals args).1 (vals args).2.1
    simp [hr]
  | fsub t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel2_canon_iff _ t _ _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat2_isSome UnpackedFloat.sub t (vals args).1 (vals args).2.1
    simp [hr]
  | fmul t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel2_canon_iff _ t _ _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat2_isSome UnpackedFloat.mul t (vals args).1 (vals args).2.1
    simp [hr]
  | fdiv t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel2_canon_iff _ t _ _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat2_isSome UnpackedFloat.div t (vals args).1 (vals args).2.1
    simp [hr]
  | ffma t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel3_canon_iff _ t _ _ _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat3_isSome UnpackedFloat.fma t
      (vals args).1 (vals args).2.1 (vals args).2.2.1
    simp [hr]
  | fsqrt t =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [liftFloatRel1_canon_iff _ t _ (fun x => wp Γ Q X (k (x, ())) m)]
    obtain ⟨r, hr⟩ := evalFloat1_isSome UnpackedFloat.sqrt t (vals args).1
    simp [hr]
  | fcvt f g =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp, canonVal]
    rw [convertFloat_canon_iff f g (vals args).1 (fun r => wp Γ Q X (k (r, ())) m)]
    simp
  | vfcvt s d =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]
    simp only [canonFloatVal_wp]
    rw [convertFloatTree_canon_iff s d (vals args).1 (fun r => wp Γ Q X (k (r, ())) m)]
    simp
  | fptoui f n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?, vals]
    simp only [detFptouiGuard_wp]
    cases htr : truncToInt (unpackFloat f a.val) with
    | none => simp
    | some z =>
      dsimp only
      by_cases h : 0 ≤ z ∧ z < (2 ^ n : Int) <;> simp [h]
  | fptosi f n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?, vals]
    simp only [detFptosiGuard_wp]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      cases htr : truncToInt (unpackFloat f a.val) with
      | none => simp
      | some z =>
        dsimp only
        by_cases h : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int) <;> simp [h]
  | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]; simp
  | fcmp _ _ _ h =>
    subst h
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp, OpCode.wp, OpCode.eval?]; simp
  | _ =>
    dsimp only [detFloatLet, classifyDetOp, wp, Op.wp]
    exact ⟨fun hw => OpCode.eval?_of_wp _ (vals args) hw,
      fun ⟨_, hev, hk⟩ => NvKit.opCode_wp_of_det_eval? _ (vals args) _ rfl hev hk⟩

private theorem detFloatLet_wp_refine {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (op : Op Val ts) {k k' : Tup Val ts → Expr Val Cont rs}
    (hk : ∀ r, wp Γ Q X (k r) m → wp Γ Q X (k' r) m)
    (hwp : op.wp (fun r => wp Γ Q X (k r) m)) :
    wp Γ Q X (detFloatLet op k') m := by
  rw [detFloatLet_wp_iff]
  obtain ⟨r, hev, hkr⟩ := OpCode.eval?_of_wp op.code (vals op.args) hwp
  exact ⟨r, hev, hk r hkr⟩

mutual
/-- **Refinement (`detFloatExpr_wp_refine`):** every `wp` proof for `e` holds for `detFloatExpr e`.
-/
public theorem detFloatExpr_wp_refine {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (e : Expr Val Cont rs) (m : Mem 64), wp Γ Q X e m → wp Γ Q X (detFloatExpr e) m
  | .let_ op k, m, h =>
      detFloatLet_wp_refine op (fun r hr => detFloatExpr_wp_refine (k r) m hr) h
  | .roAddr _ _, _, h | .fnAddr _ _, _, h | .callInd _ _ _, _, h | .hlt, _, h => False.elim h
  | .load _ _ k, m, ⟨v, hv, hk⟩ => ⟨v, hv, detFloatExpr_wp_refine (k v) m hk⟩
  | .store _ _ k, _, ⟨hs, hk⟩ => ⟨hs, detFloatExpr_wp_refine k _ hk⟩
  | .call _ _ k _, _, ⟨P, E, hΓ, hP, hE⟩ =>
      ⟨P, E, hΓ, fun r m' hp => detFloatExpr_wp_refine (k r) m' (hP r m' hp), hE⟩
  | .callTable _ _ _ k, _, ⟨f, hf, P, E, hΓ, hP, hE⟩ =>
      ⟨f, hf, P, E, hΓ, fun r m' hp => detFloatExpr_wp_refine (k r) m' (hP r m' hp), hE⟩
  | .stackalloc _ _ body k, _, ⟨hok, hall⟩ =>
      ⟨hok, fun p bs hal hlen m_all hm done hdone =>
        detFloatExpr_wp_refine (body p done) m_all
          (hall p bs hal hlen m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
            hdone res m_out ⟨m', hm', detFloatExpr_wp_refine (k res) m' hk⟩)⟩
  | .jnz _ t e, m, ⟨ht, he⟩ =>
      ⟨fun h => detFloatExpr_wp_refine t m (ht h), fun h => detFloatExpr_wp_refine e m (he h)⟩
  | .jump _ _, _, h | .ret _, _, h | .exit _ _, _, h => h
  | .group bodies k, m, h => fun Js hcl =>
      detFloatExpr_wp_refine (k Js) m (h Js (detFloatBlocks_closed_inv (bodies Js) Js hcl))

private theorem detFloatBlocks_closed_inv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (detFloatBlocks bs) Js → Closed Γ Q X bs Js
  | [], .nil, (), _ => trivial
  | _ :: _, .cons b bs, (_, _), h =>
      ⟨fun xs m hw => h.1 xs m (detFloatExpr_wp_refine (b xs) m hw),
       detFloatBlocks_closed_inv bs _ h.2⟩
end

/-- Function-level refinement: `Func.wp Γ f → Func.wp Γ (detFloatFunc f)`. -/
public theorem detFloatFunc_wp_refine {Γ : Env} {as rs : List Ty} {f : Func as rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f args m Q X) : Func.wp Γ (detFloatFunc f) args m Q X :=
  detFloatExpr_wp_refine (f Val Cont args) m h

private theorem list_map_eq_append_cons {α β : Type _} (g : α → β) :
    ∀ {xs : List α} {pre : List β} {y : β} {post : List β},
      xs.map g = pre ++ y :: post →
      ∃ pre₀ x post₀, xs = pre₀ ++ x :: post₀ ∧ pre = pre₀.map g ∧ y = g x ∧ post = post₀.map g
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | a :: as, [], y, post, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[], a, as, rfl, rfl, h.1.symm, h.2.symm⟩
  | a :: as, b :: bs, y, post, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨pre₀, x, post₀, hxs, hpre, hy, hpost⟩ := list_map_eq_append_cons g h.2
    exact ⟨a :: pre₀, x, post₀, by rw [hxs]; rfl, by simp [h.1, hpre], hy, hpost⟩

/-- Whole-module refinement: `ModuleOk Γ M → ModuleOk Γ (detFloatMod M)`. -/
public theorem detFloatMod_moduleOk {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ (detFloatMod M) := by
  refine ⟨detFloatMod_namesNodup hM.nodup, fun pre' fn' post' hsplit => ?_⟩
  dsimp only [detFloatMod] at hsplit
  obtain ⟨pre, fn, post, hsp, rfl, rfl, rfl⟩ := list_map_eq_append_cons detFloatFn hsplit
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsp
  have hpre_sigs : (pre.map detFloatFn).map Fn.sig = pre.map Fn.sig := by rw [List.map_map]; rfl
  refine ⟨detFloatFn_wf hwf, ?_, fun xs m Q X hG => detFloatFunc_wp_refine (hwp xs m Q X hG)⟩
  dsimp only [Fn.callsOk, detFloatFn, detFloatFunc, detFloatMod]
  rw [hpre_sigs]
  exact (detFloatExpr_callsOk _).mpr hcalls

/-- Determinized `QbeUnit` sharing the exact same contract environment `U.env`. -/
@[expose] public def detFloatUnit (U : QbeUnit) : QbeUnit :=
  ⟨detFloatMod U.mod, U.env, detFloatMod_moduleOk U.modOk⟩

/-- `QbeCallSpec` refinement: EVERY `QbeCallSpec U` lifts to `QbeCallSpec (detFloatUnit U)`. -/
public theorem detFloatUnit_qbeCallSpec {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpec U fn abi dom post) :
    QbeCallSpec (detFloatUnit U) fn abi dom post := by
  rcases h with ⟨body, hmem, hsw, hdom_ok, hwp⟩
  refine ⟨detFloatFunc body, List.mem_map_of_mem hmem, hsw, hdom_ok,
    fun ins hdom inBufs scrBufs hin hscr hnwi hnws m hm =>
      detFloatFunc_wp_refine (hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm)⟩

/-- Determinized `NativeProc` preserving `fn`, `abi`, `dom`, and `post`. -/
@[expose] public def detFloatProc (P : NativeProc) : NativeProc :=
  ⟨detFloatUnit P.unit, P.fn, P.abi, P.dom, P.post, detFloatUnit_qbeCallSpec P.spec⟩

/-- `Qbe3Wp` refinement: `Qbe3Wp M fn b0 b1 b2 P → Qbe3Wp (detFloatMod M) fn b0 b1 b2 P`. -/
public theorem detFloatMod_qbe3Wp {M : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3Wp M fn b0 b1 b2 P) :
    Qbe3Wp (detFloatMod M) fn b0 b1 b2 P := by
  rcases h with ⟨hext, hno, hfit, Γ, body, hM, hmem, hwp⟩
  exact ⟨hext, detFloatMod_noStackAlloc_of_ok hM hno, hfit, Γ, detFloatFunc body,
    detFloatMod_moduleOk hM, List.mem_map_of_mem hmem, detFloatFunc_wp_refine hwp⟩

/-- `Qbe3WpAll` refinement: `Qbe3WpAll U fn b0 b1 b2 P → Qbe3WpAll (detFloatUnit U) fn b0 b1 b2 P`.
-/
public theorem detFloatMod_qbe3WpAll {U : QbeUnit} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3WpAll U fn b0 b1 b2 P) :
    Qbe3WpAll (detFloatUnit U) fn b0 b1 b2 P := by
  rcases h with ⟨hext, hno, hfit, body, hmem, hall⟩
  exact ⟨hext, detFloatMod_noStackAlloc_of_ok U.modOk hno, hfit, detFloatFunc body,
    List.mem_map_of_mem hmem,
    fun p0 p1 p2 m hnw hm => detFloatFunc_wp_refine (hall p0 p1 p2 m hnw hm)⟩

/-! ## 5. Unconditional Determinism (`detFloatMod_qbe3WpSingleton`) -/

private theorem denoteArg_of_evalArg' {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {v : Val t} (h : evalArg vs a = some v) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | var _ => dsimp only [evalArg] at h; exact ⟨.var v, by dsimp only [denoteArg]; rw [h], rfl⟩
  | imm _ => cases h; exact ⟨.imm v, rfl, rfl⟩

private theorem denoteArgs_of_evalArgs' {vs : List ((t : Ty) × Val t)} :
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
        obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg' h1
        obtain ⟨das, hdas, hvas⟩ := denoteArgs_of_evalArgs' h2
        exact ⟨(da, das), by dsimp only [denoteArgs]; rw [hda, hdas], Prod.ext hva hvas⟩

private inductive WpDfEntriesRel (M : Module) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (ls_tgt : List (GroupFrame rs))
    (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpDfEntriesRel M fuel Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      (∀ f < fuel, ∀ (xs : Tup Val _ts) m' (res : InterpResult rs),
        interpFlat M f ls_tgt (pushTup xs vs_saved) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res → J xs m') →
      WpDfEntriesRel M fuel Q X ls_tgt vs_saved entries seg →
      WpDfEntriesRel M fuel Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem wpDfEntriesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpDfEntriesRel M fuel' Q X ls_tgt vs_saved entries seg) :
    WpDfEntriesRel M fuel Q X ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem wpDfEntriesRel_append {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : WpDfEntriesRel M fuel Q X ls_tgt vs_saved e1 s1)
    (h2 : WpDfEntriesRel M fuel Q X ls_tgt vs_saved e2 s2) :
    WpDfEntriesRel M fuel Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem wpDfEntriesRel_length {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpDfEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with | nil => rfl | cons _ _ _ _ ih => simp [ih]

private theorem wpDfEntriesRel_listGet? {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : WpDfEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts',
          ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
            interpFlat M f ls_tgt (pushTup xs vs_saved) b m' = res →
            res ≠ .outOfFuel → InterpOk Q X res → (h ▸ J) xs m'
      | none, none => True
      | _, _ => False
  | 0 => by cases hrel with | nil => trivial | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by cases hrel with | nil => trivial | cons _ _ _ hrest =>
      exact wpDfEntriesRel_listGet? hrest idx

private theorem wpDfEntriesRel_of_closed {M : Module} {fuel : Nat} {rs : List Ty}
    {Γ : Env} {Q : Post rs} {X : XPost}
    {frame_ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {ls_d' : List ((_ts : List Ty) × Cont _ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (detFloatBlocks (denoteB Val Cont bodies vs ls_d')) Js →
    (∀ {ts : List Ty} (b : TFlat rs) (f : Nat), f < fuel →
      ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
        interpFlat M f frame_ls (pushTup xs vs) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res →
        wp Γ Q X (detFloatExpr (denote Val Cont b (pushTup xs vs) ls_d')) m') →
    WpDfEntriesRel M fuel Q X frame_ls vs (pushTBlocks bodies []) (pushTup Js [])
  | [], .nil, (), _, _ => .nil
  | ts :: _, .cons b bs, (J, Js), hcl, hIH => by
    change WpDfEntriesRel M fuel Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup Js [⟨ts, J⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩], pushTup_append Js [⟨ts, J⟩]]
    exact wpDfEntriesRel_append
      (wpDfEntriesRel_of_closed bs Js hcl.2 hIH)
      (.cons b J (fun f hf xs m' res hrun hne hok =>
        hcl.1 xs m' (hIH b f hf xs m' res hrun hne hok)) .nil)

private inductive WpDfFramesRel (M : Module) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpDfFramesRel M fuel Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      WpDfEntriesRel M fuel Q X (frame :: rest) frame.vs frame.entries seg →
      WpDfFramesRel M fuel Q X rest ls_d' →
      WpDfFramesRel M fuel Q X (frame :: rest) (seg ++ ls_d')

private theorem wpDfFramesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : WpDfFramesRel M fuel' Q X ls_i ls_d) :
    WpDfFramesRel M fuel Q X ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (wpDfEntriesRel_mono hle hE) ih

private theorem wpDfFramesRel_lookup {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : WpDfFramesRel M fuel Q X ls_i ls_d) :
    ∀ {ts : List Ty} {j : Nat} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
          interpFlat M f ls_tgt (pushTup xs vs_tgt) b m' = res →
          res ≠ .outOfFuel → InterpOk Q X res → J xs m' := by
  induction hrel with
  | nil => intro _ _ _ _ _ hlook; cases hlook
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hlook
    have hlen : frame.entries.length = seg.length := wpDfEntriesRel_length hEntries
    dsimp only [lookupLabel] at hlook
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte] at hlook
      have hget := wpDfEntriesRel_listGet? hEntries j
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
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt), ← hlen]; exact hl

private theorem interpFlat_complete_detFloat_bound {M : Module} {Γ : Env} :
    (fuel : Nat) →
    (∀ f as bs xs m P E, runEnvLt M fuel f as bs xs m P E → Γ f as bs xs m P E) →
    ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) (res : InterpResult rs),
      WpDfFramesRel M fuel Q X ls_i ls_d →
      interpFlat M fuel ls_i vs tf m = res →
      res ≠ .outOfFuel →
      InterpOk Q X res →
      wp Γ Q X (detFloatExpr (denote Val Cont tf vs ls_d)) m := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro hΓ rs Q X ls_i ls_d vs tf m res hFrel hrun hne hok
    have ih' : ∀ f < fuel, ∀ {rs' : List Ty} (Q' : Post rs') (X' : XPost)
        (ls_i' : List (GroupFrame rs')) (ls_d' : List ((ts : List Ty) × Cont ts))
        (vs' : List ((t : Ty) × Val t)) (tf' : TFlat rs') (m' : Mem 64)
        (res' : InterpResult rs'),
        WpDfFramesRel M f Q' X' ls_i' ls_d' →
        interpFlat M f ls_i' vs' tf' m' = res' → res' ≠ .outOfFuel → InterpOk Q' X' res' →
        wp Γ Q' X' (detFloatExpr (denote Val Cont tf' vs' ls_d')) m' := by
      intro f hf
      refine ih f hf (fun g as bs xs m' P E hlt => hΓ g as bs xs m' P E ?_)
      rcases hlt with ⟨fnBody, f', res', hf', hlook, hrun', hne', hok'⟩
      exact ⟨fnBody, f', res', Nat.lt_trans hf' hf, hlook, hrun', hne', hok'⟩
    cases fuel with
    | zero => dsimp only [interpFlat] at hrun; subst hrun; exact False.elim (hne rfl)
    | succ fuel =>
      have hle : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' := wpDfFramesRel_mono hle hFrel
      cases res with
      | outOfFuel => exact False.elim (hne rfl)
      | ub => exact False.elim hok
      | ok _ _ | exit _ _ _ =>
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at hrun
        cases hop : evalOp vs op with
        | none => rw [hop] at hrun; cases hrun
        | some r =>
          rw [hop] at hrun
          unfold evalOp at hop; simp only [Option.bind_eq_bind] at hop
          cases hargs : evalArgs vs op.args with
          | none => rw [hargs] at hop; cases hop
          | some vargs =>
            rw [hargs] at hop; simp only [Option.bind_some] at hop
            obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' hargs
            dsimp only [denote]; rw [hdargs]; dsimp only [detFloatExpr]
            rw [detFloatLet_wp_iff]
            exact ⟨r, by rwa [hvals],
              ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m _ hFrel' hrun hne hok⟩
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | hlt | stackalloc _ _ _ _ _ =>
        dsimp only [interpFlat] at hrun; cases hrun
      | load t a k =>
        dsimp only [interpFlat] at hrun
        cases ha : evalArg vs a with
        | none => rw [ha] at hrun; cases hrun
        | some av =>
          rw [ha] at hrun; dsimp only at hrun
          cases hv : loadVal m t av with
          | none => rw [hv] at hrun; cases hrun
          | some v =>
            rw [hv] at hrun
            obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg' ha
            dsimp only [denote]; rw [hda]; dsimp only [detFloatExpr, wp]; rw [hva]
            exact ⟨v, hv, ih' fuel hlt Q X ls_i ls_d (⟨t, v⟩ :: vs) k m _ hFrel' hrun hne hok⟩
      | store v a k =>
        dsimp only [interpFlat] at hrun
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
              obtain ⟨dv, hdv, hvv⟩ := denoteArg_of_evalArg' hv
              obtain ⟨da, hda, hav⟩ := denoteArg_of_evalArg' ha
              dsimp only [denote]; rw [hdv, hda]; dsimp only [detFloatExpr, wp]; rw [hvv, hav]
              exact ⟨⟨i, hst⟩, ih' fuel hlt Q X ls_i ls_d vs k (storeMem m _ av vv) _
                hFrel' hrun hne hok⟩
      | call f bs args k =>
        dsimp only [interpFlat] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupFn M f _ bs with
          | none => rw [hl] at hrun; cases hrun
          | some calleeBody =>
            rw [hl] at hrun; dsimp only at hrun
            obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' ha
            dsimp only [denote]; rw [hdargs]; dsimp only [detFloatExpr, wp]; rw [hvals]
            cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
            | outOfFuel | ub => rw [hc] at hrun; cases hrun
            | exit sym eargs m' =>
              rw [hc] at hrun; cases hrun
              try exact ⟨fun _ _ => False, X, hΓ _ _ _ _ _ _ _
                ⟨calleeBody, fuel, .exit _ _ _, hlt, hl, by simpa [interpFunc, hvals] using hc,
                  (fun h => by cases h), hok⟩, fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
            | ok rets m1 =>
              rw [hc] at hrun; dsimp only at hrun
              refine ⟨fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
                ⟨calleeBody, fuel, .ok rets m1, hlt, hl, by simpa [interpFunc, hvals] using hc,
                  (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_,
                fun _ _ _ _ hx => hx⟩
              exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hFrel' hrun hne hok
      | callTable tbl bs idx args k =>
        dsimp only [interpFlat] at hrun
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
                rw [hl] at hrun; dsimp only at hrun
                obtain ⟨didx, hdidx, hvidx⟩ := denoteArg_of_evalArg' hidx
                obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' ha
                dsimp only [denote]; rw [hdidx, hdargs]; dsimp only [detFloatExpr, wp]
                rw [hvidx, hvals]
                cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
                | outOfFuel | ub => rw [hc] at hrun; cases hrun
                | exit sym eargs m' =>
                  rw [hc] at hrun; cases hrun
                  try exact ⟨f, htgt, fun _ _ => False, X, hΓ _ _ _ _ _ _ _
                    ⟨calleeBody, fuel, .exit _ _ _, hlt, hl,
                      by simpa [interpFunc, hvals] using hc,
                      (fun h => by cases h), hok⟩,
                    fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
                | ok rets m1 =>
                  rw [hc] at hrun; dsimp only at hrun
                  refine ⟨f, htgt, fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
                    ⟨calleeBody, fuel, .ok rets m1, hlt, hl,
                      by simpa [interpFunc, hvals] using hc,
                      (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_,
                    fun _ _ _ _ hx => hx⟩
                  exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hFrel' hrun hne hok
      | jnz c t e =>
        dsimp only [interpFlat] at hrun
        cases hc : evalArg vs c with
        | none => rw [hc] at hrun; cases hrun
        | some b =>
          rw [hc] at hrun
          obtain ⟨dc, hdc, hvc⟩ := denoteArg_of_evalArg' hc
          dsimp only [denote]; rw [hdc]; dsimp only [detFloatExpr, wp]; rw [hvc]
          cases b
          · exact ⟨(fun h => by cases h),
              fun _ => ih' fuel hlt Q X ls_i ls_d vs e m _ hFrel' hrun hne hok⟩
          · exact ⟨fun _ => ih' fuel hlt Q X ls_i ls_d vs t m _ hFrel' hrun hne hok,
              (fun h => by cases h)⟩
      | @jump ts j args =>
        dsimp only [interpFlat] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupLabel ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some entry =>
            rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
            rw [hl] at hrun; dsimp only at hrun
            cases hdec : listTyDecEq ts' ts with
            | isFalse _ => rw [hdec] at hrun; cases hrun
            | isTrue heq =>
              cases heq; rw [hdec] at hrun; dsimp only at hrun
              obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' ha
              obtain ⟨J, hJlook, hJ⟩ := wpDfFramesRel_lookup hFrel hl
              dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [detFloatExpr, wp]; rw [hvals]
              exact hJ fuel hlt vargs m _ hrun hne hok
      | ret vs' =>
        dsimp only [interpFlat] at hrun
        cases ha : evalArgs vs vs' with
        | none => rw [ha] at hrun; cases hrun
        | some rets =>
          rw [ha] at hrun; cases hrun
          try (obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' ha
               dsimp only [denote]; rw [hdargs]; dsimp only [detFloatExpr, wp]; rw [hvals]
               exact hok)
      | exit f args =>
        dsimp only [interpFlat] at hrun
        cases ha : evalArgs vs args with
        | none => rw [ha] at hrun; cases hrun
        | some eargs =>
          rw [ha] at hrun; cases hrun
          try (obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs' ha
               dsimp only [denote]; rw [hdargs]; dsimp only [detFloatExpr, wp]; rw [hvals]
               exact hok)
      | group bodies k =>
        dsimp only [interpFlat] at hrun; dsimp only [denote, detFloatExpr, wp]
        intro Js hclosed
        let frame := GroupFrame.ofTBlocks bodies vs
        have hrel_frame : ∀ f ≤ fuel,
            WpDfFramesRel M f Q X (frame :: ls_i) (pushTup Js ls_d) := by
          intro f hf
          induction f using Nat.strongRecOn with
          | ind f ihf =>
            have hE : WpDfEntriesRel M f Q X (frame :: ls_i) vs frame.entries (pushTup Js []) := by
              refine wpDfEntriesRel_of_closed bodies Js hclosed ?_
              intro _ b' f' hf' xs' m' res0 hrun0 hne0 hok0
              exact ih' f' (by omega) Q X (frame :: ls_i) (pushTup Js ls_d)
                (pushTup xs' vs) b' m' res0 (ihf f' hf' (by omega)) hrun0 hne0 hok0
            rw [pushTup_append Js ls_d]
            exact .cons frame ls_i (pushTup Js []) ls_d hE (wpDfFramesRel_mono (by omega) hFrel')
        exact ih' fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k m _
          (hrel_frame fuel (Nat.le_refl _)) hrun hne hok

private theorem detFloatFunc_wp_of_runEnv {M : Module} (hnd : M.namesNodup)
    {Γ : Env} (hΓ : ∀ f as bs xs m P E, runEnv M f as bs xs m P E → Γ f as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ M.fns) (hwf : fn.Wf) :
    ∀ xs m Q X, runEnv M fn.name fn.as fn.rs xs m Q X →
      Func.wp Γ (detFloatFunc fn.body) xs m Q X := by
  intro xs m Q X ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  have hlook_fn : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hnd hfn
  rw [hlook_fn] at hlook; cases hlook
  have hEq : fn.body Val Cont xs = denote Val Cont (reifyFunc fn.body) (pushTup xs []) [] :=
    (congrFun (congrFun (congrFun (Func.renorm_eq_self hwf) Val) Cont) xs).symm
  dsimp only [Func.wp, detFloatFunc]; rw [hEq]
  exact interpFlat_complete_detFloat_bound fuel
    (fun f as bs xs m P E ⟨b, fl, r, _, hl, hr, hn, ho⟩ =>
      hΓ f as bs xs m P E ⟨b, fl, r, hl, hr, hn, ho⟩)
    Q X [] [] (pushTup xs []) (reifyFunc fn.body) m res .nil hrun hne hok

private theorem moduleOk_detFloatMod_orRun {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk (Γ.orRun M) (detFloatMod M) := by
  refine ⟨detFloatMod_namesNodup hM.nodup, fun pre' fn' post' hsplit => ?_⟩
  dsimp only [detFloatMod] at hsplit
  obtain ⟨pre, fn, post, hsp, rfl, rfl, rfl⟩ := list_map_eq_append_cons detFloatFn hsplit
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsp
  have hpre_sigs : (pre.map detFloatFn).map Fn.sig = pre.map Fn.sig := by rw [List.map_map]; rfl
  refine ⟨detFloatFn_wf hwf, ?_, fun xs m Q X h => ?_⟩
  · dsimp only [Fn.callsOk, detFloatFn, detFloatFunc, detFloatMod]
    rw [hpre_sigs]; exact (detFloatExpr_callsOk _).mpr hcalls
  · rcases h with hΓ | hRun
    · exact detFloatFunc_wp_refine
        (Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hΓ))
    · have hmem : fn ∈ M.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
      exact detFloatFunc_wp_of_runEnv hM.nodup (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
        xs m Q X hRun

private theorem mem_subset_storeMem_df {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (k : BitVec 64) (hk : k ∈ m) : k ∈ storeMem m t a v := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl hk

private theorem interpFlat_mem_subset_df {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (rets : Tup Val rs),
      interpFlat M fuel ls vs tf m = .ok rets m' → ∀ k ∈ m, k ∈ m'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, ls, vs, tf, m, m', rets, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some r => rw [hop] at h; exact interpFlat_mem_subset_df fuel ls (pushTup r vs) k m m' rets h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => cases h
    | exit _ args =>
      dsimp only [interpFlat] at h; cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | ret vs' =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at h; cases h
      | some _ => rw [ha] at h; cases h; intro addr haddr; exact haddr
    | load t a k =>
      dsimp only [interpFlat] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h; exact interpFlat_mem_subset_df fuel ls (⟨t, v⟩ :: vs) k m m' rets h
    | store v a k =>
      dsimp only [interpFlat] at h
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
            exact interpFlat_mem_subset_df fuel ls vs k (storeMem m _ av vv) m' rets h addr
              (mem_subset_storeMem_df addr haddr)
    | call f bs args k =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupFn M f _ bs with
        | none => rw [hl] at h; cases h
        | some cb =>
          rw [hl] at h; dsimp only at h
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc cb) m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rc m1 =>
            rw [hc] at h; intro addr haddr
            exact interpFlat_mem_subset_df fuel ls (pushTup rc vs) k m1 m' rets h addr
              (interpFlat_mem_subset_df fuel [] (pushTup vargs []) (reifyFunc cb)
                m m1 rc hc addr haddr)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h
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
            cases hl : lookupFn M f _ bs with
            | none => rw [hl] at h; cases h
            | some cb =>
              rw [hl] at h; dsimp only at h
              cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc cb) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rc m1 =>
                rw [hc] at h; intro addr haddr
                exact interpFlat_mem_subset_df fuel ls (pushTup rc vs) k m1 m' rets h addr
                  (interpFlat_mem_subset_df fuel [] (pushTup vargs []) (reifyFunc cb)
                    m m1 rc hc addr haddr)
    | jnz c t e =>
      dsimp only [interpFlat] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h; cases b
        · exact interpFlat_mem_subset_df fuel ls vs e m m' rets h
        · exact interpFlat_mem_subset_df fuel ls vs t m m' rets h
    | jump j args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h
          cases hd : listTyDecEq ts' _ with
          | isFalse _ => rw [hd] at h; cases h
          | isTrue hts =>
            rw [hd] at h
            exact interpFlat_mem_subset_df fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m m' rets h
    | group bodies k =>
      dsimp only [interpFlat] at h
      exact interpFlat_mem_subset_df fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' rets h

private theorem loadBytes_isSome_of_mem_df {m : Mem 64} {a : BitVec 64} {n : Nat}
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
      exact ⟨b :: bs, by simp only [List.map_cons, List.mapM_cons, id_eq, hb]; rw [hbs]; rfl⟩
  obtain ⟨bs, hbs⟩ := haux (List.range n) (fun i hi => hall i (List.mem_range.mp hi))
  exact ⟨bs, by rw [mem_loadBytes_def]; exact hbs⟩

private theorem qbe3ReadOut_isSome_of_mem_subset_df {b0 b1 b2 : ByteArray} {m' : Mem 64}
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
  obtain ⟨r0, hr0⟩ := loadBytes_isSome_of_mem_df hmem0
  obtain ⟨r1, hr1⟩ := loadBytes_isSome_of_mem_df hmem1
  obtain ⟨r2, hr2⟩ := loadBytes_isSome_of_mem_df hmem2
  exact ⟨(UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩), by
    simp [qbe3ReadOut, hr0, hr1, hr2]⟩

/-- Core `O(1)` unconditional `Qbe3WpSingleton` constructor for `detFloatMod M` directly from any
`Func.wp` proof at `(qbe3Args b0 b1 b2, qbe3InitMem b0 b1 b2)` (ZERO `opsDet`, ZERO float proofs!).
-/
public theorem qbe3WpSingleton_detFloatMod_of_wp_at_init {Γ : Env} {M : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {body : Func qbe3Sig [i64]} {Q : Post [i64]}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hno : M.noStackAlloc = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    (hmem : (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ M.fns)
    (hwp : Func.wp Γ body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2) Q (fun _ _ _ _ => False)) :
    Qbe3WpSingleton (detFloatMod M) fn b0 b1 b2 := by
  haveI : ModuleNoStackAlloc M := ⟨hno⟩
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre ⟨fn, qbe3Sig, [i64], body⟩ post' hsplit
  have hwp_mod : Func.wp (Env.ofModule M Γ) body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      Q (fun _ _ _ _ => False) := by
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (qbe3Args b0 b1 b2) (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [hext] at he
  obtain ⟨fuel, rets, m', hrun, _⟩ := interpFn_terminates_of_wp hM hext hmem hwp_mod
  have hsub := interpFlat_mem_subset_df fuel [] (pushTup (qbe3Args b0 b1 b2) [])
    (reifyFunc body) (qbe3InitMem b0 b1 b2) m' rets hrun
  obtain ⟨out, hread⟩ := qbe3ReadOut_isSome_of_mem_subset_df hsub rets
  have hM' : ModuleOk (Γ.orRun M) (detFloatMod M) := moduleOk_detFloatMod_orRun hM
  have hrun_ok : runEnv M fn qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨body, fuel, .ok rets m', lookupFn_of_mem hM.nodup hmem, hrun,
      (fun hc => by cases hc), ⟨out, hread, rfl⟩⟩
  have hwp_sing := detFloatFunc_wp_of_runEnv hM.nodup
    (Γ := Γ.orRun M) (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
    (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
    (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
    (fun _ _ _ _ => False) hrun_ok
  exact ⟨out, hext, detFloatMod_noStackAlloc_of_ok hM hno, hfit, Γ.orRun M,
    detFloatFunc body, hM', List.mem_map_of_mem hmem, hwp_sing⟩

/-- **Universal Unconditional Determinism (`detFloatMod_qbe3WpSingleton`):**
For ANY module `M` and ANY postcondition `P` (even `P := fun _ => True`!), `Qbe3Wp M fn b0 b1 b2 P`
immediately yields `Qbe3WpSingleton (detFloatMod M) fn b0 b1 b2` in `O(1)` kernel time with ZERO
`opsDet` and ZERO float proofs! -/
public theorem detFloatMod_qbe3WpSingleton {M : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3Wp M fn b0 b1 b2 P) :
    Qbe3WpSingleton (detFloatMod M) fn b0 b1 b2 := by
  rcases h with ⟨hext, hno, hfit, Γ, body, hM, hmem, hwp⟩
  exact qbe3WpSingleton_detFloatMod_of_wp_at_init hM hext hno hfit hmem hwp

private theorem specEvalArg_eq_df (vs : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) :
    specEvalArg vs a = evalArg vs a := by cases a <;> rfl

private theorem specEvalArgs_eq_df (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → (xs : Tup (Arg K) ts) → specEvalArgs vs xs = evalArgs vs xs
  | [], () => rfl
  | _ :: _, (a, as) => by
    simp only [specEvalArgs, evalArgs, specEvalArg_eq_df, specEvalArgs_eq_df]

private theorem lookupFnLinear_ofModule_eq_df {M : Module} (hnd : M.namesNodup)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinear (FlatModule.ofModule M) f as bs = (lookupFn M f as bs).map reifyFunc := by
  cases hlf : lookupFn M f as bs with
  | some b =>
    obtain ⟨fnObj, hmObj, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlf
    exact lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hnd hmObj
  | none =>
    cases hll : lookupFnLinear (FlatModule.ofModule M) f as bs with
    | none => rfl
    | some _ =>
      exfalso
      have haux : ∀ (i : Nat) (arr : Array FlatFn), arr.toList = M.fns.map FlatFn.ofFn →
          ∀ tb, lookupFnLinearLoop arr i f as bs = some tb →
          ∃ fn ∈ M.fns, fn.name = f ∧ fn.as = as ∧ fn.rs = bs := by
        intro i arr harr
        have hsz : arr.size = M.fns.length := by rw [← Array.length_toList, harr, List.length_map]
        induction hrem : arr.size - i generalizing i with
        | zero =>
          intro tb hlp; unfold lookupFnLinearLoop at hlp
          rw [dite_eq_right (by omega)] at hlp; cases hlp
        | succ r ihr =>
          intro tb hlp; unfold lookupFnLinearLoop at hlp
          have hilt : i < arr.size := by omega
          rw [dite_eq_left hilt] at hlp
          have hget : arr[i] = FlatFn.ofFn (M.fns[i]'(by omega)) := by
            have h1 := list_getElem_eq_of_eq harr i (by rw [Array.length_toList]; omega)
              (by rw [List.length_map]; omega)
            simpa [Array.getElem_toList] using h1
          rw [hget] at hlp; dsimp only [FlatFn.ofFn] at hlp
          split at hlp
          · rename_i hnm
            split at hlp
            · rename_i hsig
              simp only [beq_iff_eq] at hnm
              simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hsig
              exact ⟨M.fns[i]'(by omega), List.getElem_mem _, hnm, hsig.1, hsig.2⟩
            · cases hlp
          · exact ihr (i + 1) (by omega) tb hlp
      obtain ⟨fnObj, hmObj, rfl, rfl, rfl⟩ := haux 0 _ (FlatModule.ofModule_refines M) _ hll
      rw [lookupFn_of_mem hnd hmObj] at hlf; cases hlf

private theorem specPushTBlocks_eq_df {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (acc : List ((_ : List Ty) × TFlat rs)) →
    specPushTBlocks bs acc = pushTBlocks bs acc
  | [], .nil, _ => rfl
  | _ :: _, .cons _ bs, _ => specPushTBlocks_eq_df bs _

private theorem specInterpFlat_ofModule_eq_df {M : Module} (hnd : M.namesNodup) :
    ∀ (fl : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      specInterpFlat (FlatModule.ofModule M) fl ls vs tf m = interpFlat M fl ls vs tf m
  | 0, _, _, _, _, _ => rfl
  | fl + 1, rs, ls, vs, tf, m => by
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat, interpFlat, specEvalOp, evalOp, Option.bind_eq_bind]
      rw [specEvalArgs_eq_df]
      cases evalArgs vs op.args with
      | none => rfl
      | some vargs =>
        dsimp only [Option.bind_some]
        cases op.code.eval? vargs with
        | none => rfl
        | some r => exact specInterpFlat_ofModule_eq_df hnd fl ls (pushTup r vs) k m
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => rfl
    | ret vs' | exit _ vs' =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArgs_eq_df]
      cases evalArgs vs vs' <;> rfl
    | load t a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArg_eq_df]
      cases evalArg vs a with
      | none => rfl
      | some av =>
        dsimp only; cases loadVal m t av with
        | none => rfl
        | some v => exact specInterpFlat_ofModule_eq_df hnd fl ls (⟨t, v⟩ :: vs) k m
    | store v a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArg_eq_df, specEvalArg_eq_df]
      cases evalArg vs v with
      | none => rfl
      | some vv =>
        cases evalArg vs a with
        | none => rfl
        | some av =>
          dsimp only; cases m.loadInt av _ with
          | none => rfl
          | some _ => exact specInterpFlat_ofModule_eq_df hnd fl ls vs k (storeMem m _ av vv)
    | call f bs args k =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArgs_eq_df]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; rw [lookupFnLinear_ofModule_eq_df hnd]
        cases lookupFn M f _ bs with
        | none => rfl
        | some cb =>
          dsimp only [Option.map]; rw [specInterpFlat_ofModule_eq_df hnd]
          cases interpFlat M fl [] (pushTup vargs []) (reifyFunc cb) m with
          | ok rets m' => exact specInterpFlat_ofModule_eq_df hnd fl ls (pushTup rets vs) k m'
          | outOfFuel | ub | exit _ _ _ => rfl
    | callTable tbl bs idx args k =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArg_eq_df, specEvalArgs_eq_df]
      cases evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases evalArgs vs args with
        | none => rfl
        | some vargs =>
          dsimp only
          cases tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            dsimp only; rw [lookupFnLinear_ofModule_eq_df hnd]
            cases lookupFn M f _ bs with
            | none => rfl
            | some cb =>
              dsimp only [Option.map]; rw [specInterpFlat_ofModule_eq_df hnd]
              cases interpFlat M fl [] (pushTup vargs []) (reifyFunc cb) m with
              | ok rets m' => exact specInterpFlat_ofModule_eq_df hnd fl ls (pushTup rets vs) k m'
              | outOfFuel | ub | exit _ _ _ => rfl
    | jnz c t e =>
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArg_eq_df]
      cases evalArg vs c with
      | none => rfl
      | some b => cases b <;> exact specInterpFlat_ofModule_eq_df hnd fl ls vs _ m
    | jump j args =>
      have hl : ∀ (ls' : List (GroupFrame rs)) (k : Nat),
          specLookupLabel ls' k = lookupLabel ls' k := by
        intro ls'; induction ls' with
        | nil => intro _; rfl
        | cons fr rest ihr =>
          intro k; unfold specLookupLabel lookupLabel
          by_cases h : k < fr.entries.length
          · simp only [h, ↓reduceIte]; rfl
          · simp only [h, ↓reduceIte, ihr]
      dsimp only [specInterpFlat, interpFlat]; rw [specEvalArgs_eq_df, hl]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; cases lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          dsimp only; cases listTyDecEq ts' _ with
          | isFalse _ => rfl
          | isTrue hts =>
            exact specInterpFlat_ofModule_eq_df hnd fl ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m
    | group bodies k =>
      have hgf : specGroupFrame bodies vs = GroupFrame.ofTBlocks bodies vs := by
        unfold specGroupFrame GroupFrame.ofTBlocks; rw [specPushTBlocks_eq_df]
      dsimp only [specInterpFlat, interpFlat]; rw [hgf]
      exact specInterpFlat_ofModule_eq_df hnd fl (GroupFrame.ofTBlocks bodies vs :: ls) vs k m

/-- Exact value pinning: `evalQbe3Wp (detFloatMod M)` equals any terminating `interpQbe3Call` run
of the original module `M` (which uses canonical NaN and `0#n` on out-of-range `fptoui`/`fptosi`).
-/
public theorem evalQbe3Wp_detFloatMod_eq_of_interpQbe3Call {M : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {P : Qbe3Out → Prop} {fuel : Nat} {out : Qbe3Out}
    (hwp : Qbe3Wp M fn b0 b1 b2 P)
    (hrun : interpQbe3Call (FlatModule.ofModule M) fn b0 b1 b2 fuel = some out)
    (hsing : Qbe3WpSingleton (detFloatMod M) fn b0 b1 b2) :
    evalQbe3Wp (detFloatMod M) fn b0 b1 b2 hsing = out := by
  rcases hwp with ⟨hext, hno, hfit, Γ, body, hM, hmem, _⟩
  unfold interpQbe3Call at hrun
  rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hM.nodup hmem] at hrun
  dsimp only at hrun
  rw [specInterpFlat_ofModule_eq_df hM.nodup] at hrun
  cases hs : interpFlat M fuel [] (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc body)
      (qbe3InitMem b0 b1 b2) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
  | ok rets m' =>
    rw [hs] at hrun
    have hwf : body.Wf := hM.wf_mem hmem
    have hM' : ModuleOk (Γ.orRun M) (detFloatMod M) := moduleOk_detFloatMod_orRun hM
    have hrun_ok : runEnv M fn qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
        (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
        (fun _ _ _ _ => False) :=
      ⟨body, fuel, .ok rets m', lookupFn_of_mem hM.nodup hmem, hs,
        (fun hc => by cases hc), ⟨out, hrun, rfl⟩⟩
    have hwp_sing := detFloatFunc_wp_of_runEnv hM.nodup
      (Γ := Γ.orRun M) (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
      (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) hrun_ok
    exact evalQbe3Wp_unique hsing
      ⟨hext, detFloatMod_noStackAlloc_of_ok hM hno, hfit, Γ.orRun M, detFloatFunc body, hM',
        List.mem_map_of_mem hmem, hwp_sing⟩

/-! ## 6. Direct `O(1)` `NativeProc` `Qbe3WpSingleton` & Zero-Axiom `Returns` Bridges -/

private theorem qbe3_bufs_split_arenaMem_df {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (arenaMem [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ⋆
      arenaMem [(qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) ∧
    (arenaMem [(qbe3P0, b0.data.toList)] ⋆
      arenaMem [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)])
      (qbe3InitMem b0 b1 b2) ∧
    (arenaMem [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList),
      (qbe3P2 b0 b1, b2.data.toList)] ⋆ arenaMem []) (qbe3InitMem b0 b1 b2) := by
  have hm := qbe3InitMem_arenaMem hfit
  have h1 : arenaMem ([(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ++
      [(qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) := hm
  rw [arenaMem_append] at h1
  have h2 : arenaMem ([(qbe3P0, b0.data.toList)] ++
      [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) := hm
  rw [arenaMem_append] at h2
  have h3 : arenaMem (qbe3Bufs b0 b1 b2 ++ []) (qbe3InitMem b0 b1 b2) := by
    simpa [List.append_nil] using hm
  rw [arenaMem_append] at h3
  exact ⟨h1, h2, h3⟩

private theorem qbe3_noWrap_splits_df {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (ArenaNoWrap [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ∧
      ArenaNoWrap [(qbe3P2 b0 b1, b2.data.toList)]) ∧
    (ArenaNoWrap [(qbe3P0, b0.data.toList)] ∧
      ArenaNoWrap [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)]) ∧
    (ArenaNoWrap (qbe3Bufs b0 b1 b2) ∧ ArenaNoWrap []) := by
  have hnw := qbe3Bufs_noWrap hfit
  refine ⟨⟨fun p hp => hnw p ?_, fun p hp => hnw p ?_⟩,
          ⟨fun p hp => hnw p ?_, fun p hp => hnw p ?_⟩,
          ⟨hnw, fun _ hp => nomatch hp⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [qbe3Bufs]
  · simp only [List.mem_singleton] at hp; subst hp; simp [qbe3Bufs]
  · simp only [List.mem_singleton] at hp; subst hp; simp [qbe3Bufs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [qbe3Bufs]

/-- Direct `O(1)` `Qbe3WpSingleton` bridge for ANY `in2Scr1` `NativeProc` (incl. ALL `NumOpt`
`bwen*` units!) after `detFloatMod` — ZERO `opsDet`, ZERO float proofs! -/
public theorem qbe3WpSingleton_detFloatMod_in2Scr1 {P : NativeProc} {w : Nat}
    {outsSpec : Array (Nat × Nat)}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w outsSpec).abi)
    (b0 b1 : ByteArray)
    (hdom : P.dom #[b0.data.toList, b1.data.toList] = true)
    (hfit : b0.size + b1.size + w ≤ qbe3MaxBytes) :
    Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn b0 b1 (zeroByteArray w) := by
  have hfit' : b0.size + b1.size + (zeroByteArray w).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hspec : QbeCallSpec P.unit P.fn (Qbe3Layout.in2Scr1 w outsSpec).abi P.dom P.post :=
    habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)]
  let scrBufs := [(qbe3P2 b0 b1, (zeroByteArray w).data.toList)]
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList, b1.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | _ | k
      · rfl
      · rfl
      · simp at hi; omega⟩
  have hscr : ArenaMatchesScratch scrBufs #[w] :=
    ⟨rfl, fun j hj => by
      rcases j with _ | k
      · exact zeroByteArray_data_toList w
      · simp at hj⟩
  have hnw := (qbe3_noWrap_splits_df hfit').1
  have hm := (qbe3_bufs_split_arenaMem_df hfit').1
  have hwp0 := hwp #[b0.data.toList, b1.data.toList] hdom inBufs scrBufs hin hscr hnw.1 hnw.2
    (qbe3InitMem b0 b1 (zeroByteArray w)) hm
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in2Scr1 w outsSpec).abi.args.toList =
      qbe3Args b0 b1 (zeroByteArray w) := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : b1.data.toList.length = b1.size := Array.length_toList
    have hl2 : (zeroByteArray w).data.toList.length = (zeroByteArray w).size := Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
            qbe3P1 b0, BitVec.ofNat 64 b1.data.toList.length,
            qbe3P2 b0 b1, BitVec.ofNat 64 (zeroByteArray w).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  rw [hargs] at hwp0
  exact qbe3WpSingleton_detFloatMod_of_wp_at_init P.unit.modOk hext hno hfit' hmem hwp0

/-- Direct `O(1)` `Qbe3WpSingleton` bridge for ANY `in1Scr2` `NativeProc` after `detFloatMod`. -/
public theorem qbe3WpSingleton_detFloatMod_in1Scr2 {P : NativeProc} {w0 w1 : Nat}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (b0 : ByteArray)
    (hdom : P.dom #[b0.data.toList] = true)
    (hfit : b0.size + w0 + w1 ≤ qbe3MaxBytes) :
    Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn b0 (zeroByteArray w0) (zeroByteArray w1) := by
  have hfit' : b0.size + (zeroByteArray w0).size + (zeroByteArray w1).size ≤ qbe3MaxBytes := by
    simpa [zeroByteArray_size] using hfit
  have hspec : QbeCallSpec P.unit P.fn (Qbe3Layout.in1Scr2 w0 w1).abi P.dom P.post := habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := [(qbe3P0, b0.data.toList)]
  let scrBufs := [(qbe3P1 b0, (zeroByteArray w0).data.toList),
                  (qbe3P2 b0 (zeroByteArray w0), (zeroByteArray w1).data.toList)]
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | k
      · rfl
      · simp at hi⟩
  have hscr : ArenaMatchesScratch scrBufs #[w0, w1] :=
    ⟨rfl, fun j hj => by
      rcases j with _ | _ | k
      · exact zeroByteArray_data_toList w0
      · exact zeroByteArray_data_toList w1
      · simp at hj; omega⟩
  have hnw := (qbe3_noWrap_splits_df hfit').2.1
  have hm := (qbe3_bufs_split_arenaMem_df hfit').2.1
  have hwp0 := hwp #[b0.data.toList] hdom inBufs scrBufs hin hscr hnw.1 hnw.2
    (qbe3InitMem b0 (zeroByteArray w0) (zeroByteArray w1)) hm
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in1Scr2 w0 w1).abi.args.toList =
      qbe3Args b0 (zeroByteArray w0) (zeroByteArray w1) := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : (zeroByteArray w0).data.toList.length = (zeroByteArray w0).size :=
      Array.length_toList
    have hl2 : (zeroByteArray w1).data.toList.length = (zeroByteArray w1).size :=
      Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
            qbe3P1 b0, BitVec.ofNat 64 (zeroByteArray w0).data.toList.length,
            qbe3P2 b0 (zeroByteArray w0),
            BitVec.ofNat 64 (zeroByteArray w1).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  rw [hargs] at hwp0
  exact qbe3WpSingleton_detFloatMod_of_wp_at_init P.unit.modOk hext hno hfit' hmem hwp0

/-- Direct `O(1)` `Qbe3WpSingleton` bridge for ANY `in3Scr0` `NativeProc` after `detFloatMod`. -/
public theorem qbe3WpSingleton_detFloatMod_in3Scr0 {P : NativeProc}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (b0 b1 b2 : ByteArray)
    (hdom : P.dom #[b0.data.toList, b1.data.toList, b2.data.toList] = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn b0 b1 b2 := by
  have hspec : QbeCallSpec P.unit P.fn Qbe3Layout.in3Scr0.abi P.dom P.post := habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := qbe3Bufs b0 b1 b2
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList, b1.data.toList, b2.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · simp at hi; omega⟩
  have hscr : ArenaMatchesScratch [] #[] := ⟨rfl, fun _ hj => by simp at hj⟩
  have hnw := (qbe3_noWrap_splits_df hfit).2.2
  have hm := (qbe3_bufs_split_arenaMem_df hfit).2.2
  have hwp0 := hwp #[b0.data.toList, b1.data.toList, b2.data.toList] hdom inBufs [] hin hscr
    hnw.1 hnw.2 (qbe3InitMem b0 b1 b2) hm
  have hargs : nativeArgs inBufs [] Qbe3Layout.in3Scr0.abi.args.toList = qbe3Args b0 b1 b2 := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : b1.data.toList.length = b1.size := Array.length_toList
    have hl2 : b2.data.toList.length = b2.size := Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
            qbe3P1 b0, BitVec.ofNat 64 b1.data.toList.length,
            qbe3P2 b0 b1, BitVec.ofNat 64 b2.data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  rw [hargs] at hwp0
  exact qbe3WpSingleton_detFloatMod_of_wp_at_init P.unit.modOk hext hno hfit hmem hwp0

/-- **1-Line `NativeProc.Returns` Refinement:** any observation of `detFloatProc P` is a valid
observation of the original `NativeProc` `P`! -/
public theorem nativeProc_returns_of_detFloatProc (P : NativeProc) (ins : NativeInputs)
    (obs : NativeObs) (h : (detFloatProc P).Returns ins obs) :
    P.Returns ins obs :=
  ⟨h.1, fun post' hspec' => h.2 post' (detFloatUnit_qbeCallSpec hspec')⟩

/-- Zero-axiom `NativeProc.Returns` bridge for ANY `in2Scr1` `NativeProc` (`outs = #[]`, e.g.
`bwenCheckerProc`!) executed via `evalQbe3Wp (detFloatMod P.unit.mod)`. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_noOut {P : NativeProc} {w : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut (P := detFloatProc P)
      hext habi hdom hfit hwp hrc)

/-- Zero-axiom `NativeProc.Returns` bridge for ANY `in2Scr1` `NativeProc` (`outs = #[(0, outLen)]`,
e.g. `bwenCheckerOutProc`, `bwenVerifiedSolverProc`!) with `paddedByteArray` readback. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_out1 {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 =
      paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1 (P := detFloatProc P)
      hext habi hdom hfit hle hwp hrc hb2 hmod)

/-- Zero-axiom `NativeProc.Returns` bridge for ANY `in2Scr1` `NativeProc` (`outs = #[(0, outLen)]`)
with all-zero `zeroByteArray w` readback. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero {P : NativeProc}
    {w outLen : Nat} {sb0 sb1 : SizedBytes} {rc : UInt64} {outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 = zeroByteArray w)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero (P := detFloatProc P)
      hext habi hdom hfit hle hwp hrc hb2 hmod)

/-- Zero-axiom `NativeProc.Returns` bridge for ANY `in1Scr2` `NativeProc` via `detFloatMod`. -/
public theorem nativeProc_returns_of_detFloatMod_in1Scr2 {P : NativeProc} {w0 w1 : Nat}
    {sb0 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1))
    (hrc : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0]) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_in1Scr2 (P := detFloatProc P)
      hext habi hdom hfit hwp hrc)

/-- Zero-axiom `NativeProc.Returns` bridge for ANY `in3Scr0` `NativeProc` via `detFloatMod`. -/
public theorem nativeProc_returns_of_detFloatMod_in3Scr0 {P : NativeProc}
    {sb0 sb1 sb2 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray sb2.toByteArray)
    (hrc : (evalQbe3Wp (detFloatMod P.unit.mod) P.fn
      sb0.toByteArray sb1.toByteArray sb2.toByteArray hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1, sb2]) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_in3Scr0 (P := detFloatProc P)
      hext habi hdom hfit hwp hrc)

/-- Commutativity of `detFloatMod` and `qbe3WrapMod` (since `qbe3WrapFunc` is 1 `.call` + `.ret`).
-/
public theorem detFloatMod_qbe3WrapMod (M : Module) (wrapNm fn : Sym) (numIns : Nat)
    (args : List NativeArg) :
    detFloatMod (qbe3WrapMod M wrapNm fn numIns args) =
      qbe3WrapMod (detFloatMod M) wrapNm fn numIns args := by
  dsimp only [detFloatMod, qbe3WrapMod]
  rw [List.map_append, List.map_singleton]; rfl

/-- Direct `O(1)` `Qbe3WpSingleton` constructor for ANY `noStackAlloc`, `≤ 3`-buffer `NativeProc`
wrapped via `qbe3WrapMod (detFloatMod P.unit.mod)` — ZERO `opsDet`, ZERO float proofs! -/
public theorem qbe3WpSingleton_detFloatMod_wrapped {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes}
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes) :
    let p := qbe3PackBufs bs P.abi.scratch
    Qbe3WpSingleton (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
      wrapNm p.1 p.2.1 p.2.2 := by
  dsimp only
  obtain ⟨wProc, hmod, hfn, habi, hwDom⟩ := qbe3Wrap_in3Scr0_exists hext hfresh h3 hdom hfit
  have h := qbe3WpSingleton_detFloatMod_in3Scr0 (P := wProc)
    (hmod ▸ hext) (hmod ▸ qbe3WrapMod_noStackAlloc hno) habi _ _ _ hwDom hfit
  rw [hmod, hfn, detFloatMod_qbe3WrapMod] at h
  exact h

/-- Zero-axiom `NativeProc.Returns` bridge for ANY wrapped `≤ 3`-buffer `NativeProc` (`outs = #[]`)
executed via `qbe3WrapMod (detFloatMod P.unit.mod)`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_noOut {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[])
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_wrapped_noOut (P := detFloatProc P)
      hext (by
        simpa [detFloatProc, detFloatUnit, detFloatMod, detFloatFn, List.map_map] using hfresh)
      houts h3 hdom hfit hwp hrc)

/-- Zero-axiom `NativeProc.Returns` bridge for ANY wrapped `≤ 3`-buffer `NativeProc`
(`outs = #[(0, outLen)]`) executed via `qbe3WrapMod (detFloatMod P.unit.mod)`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_out1 {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {outLen w : Nat} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc)
    (hbuf : let p := qbe3PackBufs bs P.abi.scratch
            qbe3OutBuf (evalQbe3Wp
              (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
              wrapNm p.1 p.2.1 p.2.2 hwp) bs.size = paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_wrapped_out1 (P := detFloatProc P)
      hext (by
        simpa [detFloatProc, detFloatUnit, detFloatMod, detFloatFn, List.map_map] using hfresh)
      houts hscr0 h3 hdom hfit hle hwp hrc hbuf hmod)

/-- Zero-axiom all-zero `NativeProc.Returns` bridge for ANY wrapped `≤ 3`-buffer `NativeProc`
(`outs = #[(0, outLen)]`) executed via `qbe3WrapMod (detFloatMod P.unit.mod)`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_out1_zero {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {outLen w : Nat} {rc : UInt64} {outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp
             (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc)
    (hbuf : let p := qbe3PackBufs bs P.abi.scratch
            qbe3OutBuf (evalQbe3Wp
              (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
              wrapNm p.1 p.2.1 p.2.2 hwp) bs.size = zeroByteArray w)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_detFloatProc P _ _
    (nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero (P := detFloatProc P)
      hext (by
        simpa [detFloatProc, detFloatUnit, detFloatMod, detFloatFn, List.map_map] using hfresh)
      houts hscr0 h3 hdom hfit hle hwp hrc hbuf hmod)

/-! ## 7. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 floatNegOne
#assert_std3 floatPosInf
#assert_std3 floatNegInf
#assert_std3 floatPow2
#assert_std3 floatNegPow2
#assert_std3 floatNegPow2Plus1
#assert_std3 fptouiHiBound
#assert_std3 fptosiLoCmp
#assert_std3 fptosiLoBound
#assert_std3 isFloatNaN_packFloat
#assert_std3 fcmpLeaf_ord_self
#assert_std3 fptoui_range_exact
#assert_std3 fptosi_range_exact
#assert_std3 classifyDetOp
#assert_std3 canonFloatLeaf
#assert_std3 canonFloatVal
#assert_std3 detFptouiGuard
#assert_std3 detFptosiGuard
#assert_std3 detFloatLet
#assert_std3 detFloatExpr
#assert_std3 detFloatBlocks
#assert_std3 detFloatFunc
#assert_std3 detFloatFn
#assert_std3 detFloatMod
#assert_std3 detFloatFunc_wf
#assert_std3 detFloatFn_wf
#assert_std3 detFloatMod_externs
#assert_std3 detFloatMod_exits
#assert_std3 detFloatMod_rodata
#assert_std3 detFloatMod_names
#assert_std3 detFloatMod_sigs
#assert_std3 detFloatMod_namesNodup
#assert_std3 exprNoStackAlloc
#assert_std3 blocksNoStackAlloc
#assert_std3 moduleExprNoStackAlloc
#assert_std3 module_noStackAlloc_of_exprNoStackAlloc
#assert_std3 qbeUnit_noStackAlloc_of_exprNoStackAlloc
#assert_std3 detFloatFn_noStackAlloc
#assert_std3 detFloatMod_noStackAlloc
#assert_std3 detFloatMod_noStackAlloc_of_ok
#assert_std3 canonVal
#assert_std3 detFloatExpr_wp_refine
#assert_std3 detFloatFunc_wp_refine
#assert_std3 detFloatMod_moduleOk
#assert_std3 detFloatUnit
#assert_std3 detFloatUnit_qbeCallSpec
#assert_std3 detFloatProc
#assert_std3 detFloatMod_qbe3Wp
#assert_std3 detFloatMod_qbe3WpAll
#assert_std3 qbe3WpSingleton_detFloatMod_of_wp_at_init
#assert_std3 detFloatMod_qbe3WpSingleton
#assert_std3 evalQbe3Wp_detFloatMod_eq_of_interpQbe3Call
#assert_std3 qbe3WpSingleton_detFloatMod_in2Scr1
#assert_std3 qbe3WpSingleton_detFloatMod_in1Scr2
#assert_std3 qbe3WpSingleton_detFloatMod_in3Scr0
#assert_std3 nativeProc_returns_of_detFloatProc
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_noOut
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_out1
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero
#assert_std3 nativeProc_returns_of_detFloatMod_in1Scr2
#assert_std3 nativeProc_returns_of_detFloatMod_in3Scr0
#assert_std3 detFloatMod_qbe3WrapMod
#assert_std3 qbe3WpSingleton_detFloatMod_wrapped
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_noOut
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_out1
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_out1_zero

end LeanQbe.T.Native
