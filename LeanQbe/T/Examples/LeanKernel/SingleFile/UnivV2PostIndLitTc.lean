/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Literal (`natVal` & `strVal`) Zero-Hyp — Shard 1:
  Symbolic Literal-Aware Decidable Sound CIC Checker (`SingleFile/UnivV2PostIndLitTc`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Symbolic Literal AST (`V2LitExpr`, `V2LitExpr.toVExpr`, `V2LitExpr.liftN`, `V2LitExpr.inst`,
   `V2LitExpr.instL`, `v2LitExprEq`, `v2PiLitLkExprToV2LitExpr`):**
   - Keeps `.natLit n` and `.strLit bs` **symbolic/atomic** during all decidable checks (`liftN`,
     `inst`, `instL`, `v2LitExprEq`), so huge `Nat` literals (`kissatUnsatProgNat`,
     `kissatFuelNat`, `8192`) and `String` literals (`"bv_solve_bytes_buf"`) are checked in O(1) /
     O(len) without EVER unfolding `trNatLit` or `trStrLit` in the kernel!
   - `V2LitExpr.toVExpr` interprets `.natLit n` as `trNatLit n` and `.strLit bs` as `trStrLit bs`
     strictly at the proof level.
2. **Dual-Level (`okZero`) Symbol Table & Literal Prelude Predicates (`V2PiLitSymTab`,
   `v2PiLitSymTabInv`, `v2LitHasNatTab`, `v2LitHasStrTab`, `v2LitHasNativeBinWpDepsTab`,
   `v2LitHasStrTab_props`):**
   - Tracks `okZero : Bool` per entry so universe-polymorphic post-inductive definitions such as
     `List.{u}`, `List.nil.{u}`, and `List.cons.{u}` carry `budSub.okConst` / `budSub.okDefEq` at
     BOTH `List.replicate uv 1` AND `List.replicate uv 0` (`[0]`, required by `StdStringPreludeOk`
     and `String.ofList : List.{0} Char → String`!).
3. **Structurally-Recursive Sound CIC Checker (`v2PiLitStep`, `v2PiLitCheckDeclAt`,
   `v2PiLitCheckDecl`, `v2PiLitCheckDecl_sound`) & MR 222 Lifting Helpers
   (`v2LitExpr_liftN_ofVExpr`, `v2LitExpr_inst_ofVExpr`, `v2LitExpr_instL_ofVExpr`,
   `v2LitExprEq_ofVExpr`, `v2PiLitLkExpr_of_pi`; MR 222 inclusion is in `UnivV2PostIndLitDom`):**
   - Strictly generalizes `UnivV2PostIndTc.v2PiCheckDecl` with:
     - `.natLit _` inference (`Nat` via `v2Lit_trNatLit_hasTypeB`),
     - `.strLit _` inference (`String` via `v2Lit_trStrLit_hasTypeB` / `StdStringPreludeOk`),
     - semantic `.sort u` / `.sort w` definitional equality (`IsDefEqB.sortDF`, needed for
       `List.{u} α := α → α` and `List.nil.{u}`),
     - dual-level (`val1` / `val0`) lookup & checking!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLitTc leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivMetaCicCore (StdNatPreludeOk StdStringPreludeOk)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk)
open UnivV2All5ZeroHypDom (v2All5ZeroHypVNameEq)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypVNameEq_eq)
open UnivV2PostIndTc

/-! ## 1. Symbolic Literal AST (`V2LitExpr`) & Dual-Level Symbol Table (`V2PiLitSymTab`) -/

public section

/-- Symbolic `VExpr` AST keeping `.natLit n` and `.strLit bs` atomic so decidable typechecking
NEVER unfolds `trNatLit` or `trStrLit` on big literals. -/
inductive V2LitExpr where
  | bvar : Nat → V2LitExpr
  | sort : VLevel → V2LitExpr
  | const : VName → List VLevel → V2LitExpr
  | app : V2LitExpr → V2LitExpr → V2LitExpr
  | lam : V2LitExpr → V2LitExpr → V2LitExpr
  | forallE : V2LitExpr → V2LitExpr → V2LitExpr
  | natLit : Nat → V2LitExpr
  | strLit : List UInt8 → V2LitExpr

/-- Proof-level interpretation of `V2LitExpr` into `VExpr` (`trNatLit` / `trStrLit`). -/
@[expose] def V2LitExpr.toVExpr : V2LitExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app f.toVExpr a.toVExpr
  | .lam d b => .lam d.toVExpr b.toVExpr
  | .forallE d b => .forallE d.toVExpr b.toVExpr
  | .natLit n => trNatLit n
  | .strLit bs => trStrLit bs

/-- Embed a literal-free `VExpr` into `V2LitExpr`. -/
@[expose] def v2LitExprOfVExpr : VExpr → V2LitExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app (v2LitExprOfVExpr f) (v2LitExprOfVExpr a)
  | .lam d b => .lam (v2LitExprOfVExpr d) (v2LitExprOfVExpr b)
  | .forallE d b => .forallE (v2LitExprOfVExpr d) (v2LitExprOfVExpr b)

/-- O(1)-on-literals de Bruijn lift on `V2LitExpr`. -/
@[expose] def V2LitExpr.liftN : V2LitExpr → Nat → Nat → V2LitExpr
  | .bvar i, d, c => if c ≤ i then .bvar (i + d) else .bvar i
  | .sort u, _, _ => .sort u
  | .const nm ls, _, _ => .const nm ls
  | .app f a, d, c => .app (f.liftN d c) (a.liftN d c)
  | .lam ty b, d, c => .lam (ty.liftN d c) (b.liftN d (c + 1))
  | .forallE ty b, d, c => .forallE (ty.liftN d c) (b.liftN d (c + 1))
  | .natLit n, _, _ => .natLit n
  | .strLit bs, _, _ => .strLit bs

/-- O(1)-on-literals de Bruijn substitution on `V2LitExpr`. -/
@[expose] def V2LitExpr.inst : V2LitExpr → V2LitExpr → Nat → V2LitExpr
  | .bvar i, a, k =>
    if i < k then .bvar i
    else if i = k then a.liftN k 0
    else .bvar (i - 1)
  | .sort u, _, _ => .sort u
  | .const nm ls, _, _ => .const nm ls
  | .app f x, a, k => .app (f.inst a k) (x.inst a k)
  | .lam ty b, a, k => .lam (ty.inst a k) (b.inst a (k + 1))
  | .forallE ty b, a, k => .forallE (ty.inst a k) (b.inst a (k + 1))
  | .natLit n, _, _ => .natLit n
  | .strLit bs, _, _ => .strLit bs

/-- O(1)-on-literals universe-level instantiation on `V2LitExpr`. -/
@[expose] def V2LitExpr.instL : V2LitExpr → List VLevel → V2LitExpr
  | .bvar i, _ => .bvar i
  | .sort u, ls => .sort (u.inst ls)
  | .const nm us, ls => .const nm (us.map (VLevel.inst ls))
  | .app f a, ls => .app (f.instL ls) (a.instL ls)
  | .lam ty b, ls => .lam (ty.instL ls) (b.instL ls)
  | .forallE ty b, ls => .forallE (ty.instL ls) (b.instL ls)
  | .natLit n, _ => .natLit n
  | .strLit bs, _ => .strLit bs

/-- Exposed kernel-reducible `List UInt8` equality. -/
@[expose] def v2LitBytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.toNat b.toNat && v2LitBytesEq as bs
  | _, _ => false

/-- Exposed kernel-reducible `V2LitExpr` structural equality (O(1) on `natLit`, O(len) on
`strLit`). -/
@[expose] def v2LitExprEq : V2LitExpr → V2LitExpr → Bool
  | .bvar i, .bvar j => Nat.beq i j
  | .sort u, .sort v => v2PiVLevelEq u v
  | .const c1 ls1, .const c2 ls2 => v2All5ZeroHypVNameEq c1 c2 && v2PiVLevelsEq ls1 ls2
  | .app f1 a1, .app f2 a2 => v2LitExprEq f1 f2 && v2LitExprEq a1 a2
  | .lam d1 b1, .lam d2 b2 => v2LitExprEq d1 d2 && v2LitExprEq b1 b2
  | .forallE d1 b1, .forallE d2 b2 => v2LitExprEq d1 d2 && v2LitExprEq b1 b2
  | .natLit n1, .natLit n2 => Nat.beq n1 n2
  | .strLit s1, .strLit s2 => v2LitBytesEq s1 s2
  | _, _ => false

/-- Literal-aware symbol-table entry `(name, uvars, okZero, type, optional defn-value)`. -/
abbrev V2PiLitSymTab := List (VName × Nat × Bool × V2LitExpr × Option V2LitExpr)

/-- Embed a MR-222 `V2PiSymTab` into `V2PiLitSymTab` (`okZero = (uv == 0)`). -/
@[expose] def v2PiLitEmbedTab (tab : V2PiSymTab) : V2PiLitSymTab :=
  tab.map fun (nm, uv, ty, oval) =>
    (nm, uv, Nat.beq uv 0, v2LitExprOfVExpr ty, oval.map v2LitExprOfVExpr)

/-- All-zero universe valuation (`fun _ => 0`), used for `[0]` instantiation of `List.{u}` etc. -/
@[expose] def v2PiVal0 : Nat → Nat := fun _ => 0

/-- Soundness invariant connecting `tab : V2PiLitSymTab` to `(budSub, env)`: every entry in `tab`
is declared in `env` with `budSub.okConst` at `List.replicate uv 1` (AND at `List.replicate uv 0`
when `okZero = true`), and every definition entry also has its unfolding `VDefEq` in `env.defeqs`
with matching `budSub.okDefEq`. -/
@[expose] def v2PiLitSymTabInv (tab : V2PiLitSymTab) (budSub : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ e ∈ tab,
    let nm := e.1
    let uv := e.2.1
    let ok0 := e.2.2.1
    let ty := e.2.2.2.1.toVExpr
    let oval := e.2.2.2.2
    env.constants nm = some ⟨uv, ty⟩ ∧
    budSub.okConst nm (List.replicate uv 1) ∧
    (ok0 = true → budSub.okConst nm (List.replicate uv 0)) ∧
    (∀ val, oval = some val →
      let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val.toVExpr, ty⟩
      env.defeqs df ∧
      budSub.okDefEq df (List.replicate uv 1) ∧
      (ok0 = true → budSub.okDefEq df (List.replicate uv 0)))

/-- Pure `.letE`/`.proj`/`.mdata`/`.fvar`/`.mvar`-free translation `LkExpr → Option V2LitExpr`
supporting BOTH `.lit (.natVal n)` AND `.lit (.strVal bs)` symbolically! -/
@[expose] def v2PiLitLkExprToV2LitExpr (lps : List LkName) : LkExpr → Option V2LitExpr
  | .bvar i => some (.bvar i)
  | .sort l => (v2PiLkLevelToVLevel lps l).map .sort
  | .const nm ls => (v2PiLkLevelsToVLevels lps ls).map (.const (lkNameToVName nm))
  | .app f a =>
    match v2PiLitLkExprToV2LitExpr lps f, v2PiLitLkExprToV2LitExpr lps a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam _ d b _ =>
    match v2PiLitLkExprToV2LitExpr lps d, v2PiLitLkExprToV2LitExpr lps b with
    | some d', some b' => some (.lam d' b')
    | _, _ => none
  | .forallE _ d b _ =>
    match v2PiLitLkExprToV2LitExpr lps d, v2PiLitLkExprToV2LitExpr lps b with
    | some d', some b' => some (.forallE d' b')
    | _, _ => none
  | .lit (.natVal n) => some (.natLit n)
  | .lit (.strVal bs) => some (.strLit bs)
  | .fvar _ | .mvar _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => none

/-- Look up a constant in `tab : V2PiLitSymTab` using exposed `v2All5ZeroHypVNameEq`. -/
@[expose] def v2PiLitLookup (tab : V2PiLitSymTab) (nm : VName) :
    Option (Nat × Bool × V2LitExpr × Option V2LitExpr) :=
  (tab.find? fun e => v2All5ZeroHypVNameEq e.1 nm).map Prod.snd

/-- Check that `nm` is present in `tab` with exact `(uv, ty)` (and `okZero = true` when
`needZero = true`). -/
@[expose] def v2LitHasConstInTab (tab : V2PiLitSymTab) (nm : VName) (uv : Nat) (needZero : Bool)
    (ty : V2LitExpr) : Bool :=
  match v2PiLitLookup tab nm with
  | some (uv', ok0, ty', _) =>
    Nat.beq uv' uv && (!needZero || ok0) && v2LitExprEq ty' ty
  | none => false

/-- Check that `nm` is present in `tab` as a definition with exact `(uv, ty, val)`. -/
@[expose] def v2LitHasDefInTab (tab : V2PiLitSymTab) (nm : VName) (uv : Nat) (needZero : Bool)
    (ty val : V2LitExpr) : Bool :=
  match v2PiLitLookup tab nm with
  | some (uv', ok0, ty', some val') =>
    Nat.beq uv' uv && (!needZero || ok0) && v2LitExprEq ty' ty && v2LitExprEq val' val
  | _ => false

/-- Decidable check that `tab` has canonical `Nat`, `Nat.zero`, and `Nat.succ`. -/
@[expose] def v2LitHasNatTab (tab : V2PiLitSymTab) : Bool :=
  let eNat := V2LitExpr.const vNameNat []
  v2LitHasConstInTab tab vNameNat 0 false (.sort (.succ .zero)) &&
  v2LitHasConstInTab tab vNameNatZero 0 false eNat &&
  v2LitHasConstInTab tab vNameNatSucc 0 false (.forallE eNat eNat)

/-- Decidable check that `tab` satisfies the full Lean 4 `StdStringPreludeOk` discipline
(`Nat`, `Nat.zero`, `Nat.succ`, `String`, `Char`, `Char.ofNat`, `List.{u}` at `[0]`,
`List.nil.{u}` at `[0]`, `List.cons.{u}` at `[0]`, and `String.ofList`). -/
@[expose] def v2LitHasStrTab (tab : V2PiLitSymTab) : Bool :=
  let eNat := V2LitExpr.const vNameNat []
  let eStr := V2LitExpr.const vNameString []
  let eCh := V2LitExpr.const vNameChar []
  let eListU := V2LitExpr.const vNameList [.param 0]
  let eList0 := V2LitExpr.const vNameList [.zero]
  v2LitHasNatTab tab &&
  v2LitHasConstInTab tab vNameString 0 false (.sort (.succ .zero)) &&
  v2LitHasConstInTab tab vNameChar 0 false (.sort (.succ .zero)) &&
  v2LitHasConstInTab tab vNameCharOfNat 0 false (.forallE eNat eCh) &&
  v2LitHasConstInTab tab vNameList 1 true
    (.forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))) &&
  v2LitHasConstInTab tab vNameListNil 1 true
    (.forallE (.sort (.succ (.param 0))) (.app eListU (.bvar 0))) &&
  v2LitHasConstInTab tab vNameListCons 1 true
    (.forallE (.sort (.succ (.param 0)))
      (.forallE (.bvar 0)
        (.forallE (.app eListU (.bvar 1)) (.app eListU (.bvar 2))))) &&
  v2LitHasConstInTab tab vNameStringOfList 0 false (.forallE (.app eList0 eCh) eStr)

/-- Decidable check that `tab` has all dependencies of 4-index `NativeBinWp`
(`StdStringPreludeOk` + `ByteArray` + `ByteArray.mk : Nat → ByteArray` + `UInt64 := Nat`). -/
@[expose] def v2LitHasNativeBinWpDepsTab (tab : V2PiLitSymTab) : Bool :=
  let eNat := V2LitExpr.const vNameNat []
  let eBA := V2LitExpr.const vNameByteArray []
  v2LitHasStrTab tab &&
  v2LitHasConstInTab tab vNameByteArray 0 false (.sort (.succ .zero)) &&
  v2LitHasConstInTab tab vNameByteArrayMk 0 false (.forallE eNat eBA) &&
  v2LitHasDefInTab tab vNameUInt64W 0 false (.sort (.succ .zero)) eNat

/-- Simple sound normalizer for `VLevel` handling `imax a (succ b) = max a (succ b)`,
`imax a 0 = 0`, `max a a = a`, `max 0 b = b`, `max a 0 = a`. -/
@[expose] def v2LitLevelNorm : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (v2LitLevelNorm l)
  | .max a b =>
    let a' := v2LitLevelNorm a
    let b' := v2LitLevelNorm b
    if v2PiVLevelEq a' b' then a'
    else match a', b' with
      | .zero, _ => b'
      | _, .zero => a'
      | _, _ => .max a' b'
  | .imax a b =>
    let a' := v2LitLevelNorm a
    let b' := v2LitLevelNorm b
    match b' with
    | .zero => .zero
    | .succ _ => if v2PiVLevelEq a' b' then a' else .max a' b'
    | _ => .imax a' b'
  | .param i => .param i

/-- Decidable sound `VLevel.Equiv` check via `v2LitLevelNorm`. -/
@[expose] def v2LitVLevelEquivB (u w : VLevel) : Bool :=
  v2PiVLevelEq (v2LitLevelNorm u) (v2LitLevelNorm w)

/-- Check that `ls` matches arity `uvc`, is well-formed in `U`, and evaluates under `val` to
`List.replicate uvc 1` (or `List.replicate uvc 0` when `allowExt && ok0 = true`). -/
@[expose] def v2PiLitLevelsOkAt (allowExt : Bool) (U uvc : Nat) (ok0 : Bool) (val : Nat → Nat)
    (ls : List VLevel) : Bool :=
  let evs := ls.map (VLevel.eval val)
  Nat.beq ls.length uvc && ls.all (fun l => v2PiVLevelWfB U l) &&
    (v2PiNatListEq evs (List.replicate uvc 1) ||
      (allowExt && ok0 && v2PiNatListEq evs (List.replicate uvc 0)))

/-- Pure structural-recursion step combinator on `V2LitExpr` returning `(infer, whnf1, defEq)` at
valuation `val` and fuel `f` (100% structural on `Nat`, zero well-founded recursion, 100%
kernel-reducible, `<= std3`!). When `allowExt = false`, matches MR 222's `v2PiStep` verbatim on
literal-free `VExpr`s; when `allowExt = true`, additionally enables `sortDF` level-equivalence and
dual-level `okZero` lookups. -/
@[expose] def v2PiLitStep (tab : V2PiLitSymTab) (allowExt : Bool) (U : Nat) (val : Nat → Nat) :
    Nat →
      (List V2LitExpr → V2LitExpr → Option V2LitExpr) ×
      (List V2LitExpr → V2LitExpr → Option (V2LitExpr × V2LitExpr)) ×
      (List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
  | 0 => (fun _ _ => none, fun _ _ => none, fun _ _ _ => none)
  | f + 1 =>
    let (inf, whnf, defEq) := v2PiLitStep tab allowExt U val f
    let argChk (Γ : List V2LitExpr) (a A B : V2LitExpr) : Option V2LitExpr :=
      match inf Γ a with
      | some ta =>
        if v2LitExprEq ta A then some (B.inst a 0)
        else
          match defEq Γ ta A with
          | some (.sort ua) => if Nat.ble (ua.eval val) 8 then some (B.inst a 0) else none
          | _ => none
      | none => none
    let infNext (Γ : List V2LitExpr) : V2LitExpr → Option V2LitExpr
      | .bvar i => (Γ[i]?).map (·.liftN (i + 1) 0)
      | .sort l =>
        if v2PiVLevelWfB U l && Nat.ble (l.eval val + 1) 8 then some (.sort (.succ l))
        else none
      | .const c ls =>
        match v2PiLitLookup tab c with
        | some (uvc, ok0, tyc, _) =>
          if v2PiLitLevelsOkAt allowExt U uvc ok0 val ls then some (tyc.instL ls) else none
        | none => none
      | .natLit _ => if v2LitHasNatTab tab then some (.const vNameNat []) else none
      | .strLit _ => if v2LitHasStrTab tab then some (.const vNameString []) else none
      | .lam A b =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match inf (A :: Γ) b with
            | some B => some (.forallE A B)
            | none => none
          else none
        | _ => none
      | .forallE A B =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match inf (A :: Γ) B with
            | some (.sort w) =>
              if Nat.ble (w.eval val) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .app g a =>
        match inf Γ g with
        | some (.forallE A B) => argChk Γ a A B
        | some tg =>
          match whnf Γ tg with
          | some (.forallE A B, .sort u) =>
            if Nat.ble (u.eval val) 8 then argChk Γ a A B else none
          | _ => none
        | none => none
    let whnfNext (Γ : List V2LitExpr) : V2LitExpr → Option (V2LitExpr × V2LitExpr)
      | .const c ls =>
        match v2PiLitLookup tab c with
        | some (uvc, ok0, tyc, some valc) =>
          if v2PiLitLevelsOkAt allowExt U uvc ok0 val ls then some (valc.instL ls, tyc.instL ls)
          else none
        | _ => none
      | .app (.lam A b) a =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match inf (A :: Γ) b, inf Γ a with
            | some B, some ta =>
              if v2LitExprEq ta A then some (b.inst a 0, B.inst a 0)
              else
                match defEq Γ ta A with
                | some (.sort ua) =>
                  if Nat.ble (ua.eval val) 8 then some (b.inst a 0, B.inst a 0) else none
                | _ => none
            | _, _ => none
          else none
        | _ => none
      | .app g a =>
        match whnf Γ g with
        | some (g', .forallE A B) =>
          match inf Γ a with
          | some ta =>
            if v2LitExprEq ta A then some (.app g' a, B.inst a 0)
            else
              match defEq Γ ta A with
              | some (.sort ua) =>
                if Nat.ble (ua.eval val) 8 then some (.app g' a, B.inst a 0) else none
              | _ => none
          | none => none
        | _ => none
      | _ => none
    let defEqStruct (Γ : List V2LitExpr) : V2LitExpr → V2LitExpr → Option V2LitExpr
      | .sort u, .sort w =>
        if allowExt && v2PiVLevelWfB U u && v2PiVLevelWfB U w &&
           v2LitVLevelEquivB u w && Nat.ble (u.eval val + 1) 8 then
          some (.sort (.succ u))
        else none
      | .app f1 a1, .app f2 a2 =>
        match defEq Γ f1 f2 with
        | some (.forallE A B) =>
          match defEq Γ a1 a2 with
          | some ta =>
            if v2LitExprEq ta A then some (B.inst a1 0)
            else
              match defEq Γ ta A with
              | some (.sort ua) =>
                if Nat.ble (ua.eval val) 8 then some (B.inst a1 0) else none
              | _ => none
          | none => none
        | _ => none
      | .forallE A1 B1, .forallE A2 B2 =>
        match defEq Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match defEq (A1 :: Γ) B1 B2 with
            | some (.sort w) =>
              if Nat.ble (w.eval val) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .lam A1 b1, .lam A2 b2 =>
        match defEq Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match defEq (A1 :: Γ) b1 b2 with
            | some B => some (.forallE A1 B)
            | none => none
          else none
        | _ => none
      | _, _ => none
    let defEqStepL (Γ : List V2LitExpr) (e1 e2 : V2LitExpr) : Option V2LitExpr :=
      match whnf Γ e1 with
      | some (e1', T1) =>
        match defEq Γ e1' e2 with
        | some T2 =>
          if v2LitExprEq T1 T2 then some T2
          else
            match defEq Γ T1 T2 with
            | some (.sort u) => if Nat.ble (u.eval val) 8 then some T2 else none
            | _ => none
        | none => none
      | none => none
    let defEqNext (Γ : List V2LitExpr) (e1 e2 : V2LitExpr) : Option V2LitExpr :=
      if v2LitExprEq e1 e2 then inf Γ e1
      else
        match defEqStruct Γ e1 e2 with
        | some T => some T
        | none =>
          match defEqStepL Γ e1 e2 with
          | some T => some T
          | none =>
            match whnf Γ e2 with
            | some (e2', T2) =>
              match defEq Γ e1 e2' with
              | some T1 =>
                if v2LitExprEq T2 T1 then some T1
                else
                  match defEq Γ T2 T1 with
                  | some (.sort u) => if Nat.ble (u.eval val) 8 then some T1 else none
                  | _ => none
              | none => none
            | none => none
    (infNext, whnfNext, defEqNext)

/-- Extended fuel for `v2PiLitCheckDecl` (`24`: handles 5-binder `evalNativeBinRc`, 4-binder
`bvSolveRc`, 5-step beta `kissat_unsat_ok`, `List.nil` delta+beta, and deep chains). -/
@[expose] def v2PiLitDefaultFuel : Nat := 24

/-- Decidable check of a `.defnDecl` / `.thmDecl` at mode `allowExt`, valuation `val`, and fuel
`fuel`. -/
@[expose] def v2PiLitCheckDeclAt (tab : V2PiLitSymTab) (allowExt : Bool) (val : Nat → Nat)
    (fuel : Nat) : LkDecl → Bool
  | .defnDecl dv =>
    let lps := dv.toConstantVal.levelParams
    v2PiIsSafeDef dv.safety && v2PiNamesNodup lps &&
    match v2PiLitLkExprToV2LitExpr lps dv.toConstantVal.type,
          v2PiLitLkExprToV2LitExpr lps dv.value with
    | some ty', some val' =>
      let st := v2PiLitStep tab allowExt lps.length val fuel
      match st.1 [] ty', st.1 [] val' with
      | some (.sort u), some tyV =>
        Nat.ble (u.eval val) 8 &&
        if v2LitExprEq tyV ty' then true
        else
          match st.2.2 [] tyV ty' with
          | some (.sort uw) => Nat.ble (uw.eval val) 8
          | _ => false
      | _, _ => false
    | _, _ => false
  | .thmDecl tv =>
    let lps := tv.toConstantVal.levelParams
    v2PiNamesNodup lps &&
    match v2PiLitLkExprToV2LitExpr lps tv.toConstantVal.type,
          v2PiLitLkExprToV2LitExpr lps tv.value with
    | some ty', some val' =>
      let st := v2PiLitStep tab allowExt lps.length val fuel
      match st.1 [] ty', st.1 [] val' with
      | some (.sort u), some tyV =>
        Nat.ble (u.eval val) 8 &&
        if v2LitExprEq tyV ty' then true
        else
          match st.2.2 [] tyV ty' with
          | some (.sort uw) => Nat.ble (uw.eval val) 8
          | _ => false
      | _, _ => false
    | _, _ => false
  | _ => false

/-- Primary decidable post-inductive literal-aware `.defnDecl` / `.thmDecl` checker (tries
MR-222 exact mode at `v2PiDefaultFuel` first, then extended mode at `v2PiLitDefaultFuel`). -/
@[expose] def v2PiLitCheckDecl (tab : V2PiLitSymTab) (d : LkDecl) : Bool :=
  match d with
  | .defnDecl dv =>
    let val := v2PiVal dv.toConstantVal.levelParams.length
    v2PiLitCheckDeclAt tab false val v2PiDefaultFuel d ||
      v2PiLitCheckDeclAt tab true val v2PiLitDefaultFuel d
  | .thmDecl tv =>
    let val := v2PiVal tv.toConstantVal.levelParams.length
    v2PiLitCheckDeclAt tab false val v2PiDefaultFuel d ||
      v2PiLitCheckDeclAt tab true val v2PiLitDefaultFuel d
  | _ => false

/-- Extract decidable literal-aware symbol-table entries for a verified inductive declaration
(supports `.lit` in constructor types such as `NativeBinWp.mk_bv_unsat`!). -/
@[expose] def v2PiLitIndEntries : LkDecl → V2PiLitSymTab
  | .inductDecl lps _ [lkIt] false =>
    let ok0 := lps.isEmpty
    let indEnt : V2PiLitSymTab :=
      match v2PiLitLkExprToV2LitExpr lps lkIt.type with
      | some ty' => [(lkNameToVName lkIt.name, lps.length, ok0, ty', none)]
      | none => []
    let ctorEnts : V2PiLitSymTab :=
      lkIt.ctors.filterMap fun c =>
        (v2PiLitLkExprToV2LitExpr lps c.type).map fun cty' =>
          (lkNameToVName c.name, lps.length, ok0, cty', none)
    indEnt ++ ctorEnts
  | _ => []

/-- Extract decidable literal-aware symbol-table entry for a post-inductive `.defnDecl` or
`.thmDecl`, recording `okZero := lps.isEmpty || v2PiLitCheckDeclAt tab true v2PiVal0
v2PiLitDefaultFuel d` so `List.{u}`, `List.nil.{u}`, and `List.cons.{u}` automatically carry
`okConst` / `okDefEq` at `[0]` as well as `[1]`! -/
@[expose] def v2PiLitDeclEntries (tab : V2PiLitSymTab) : LkDecl → V2PiLitSymTab
  | d@(.defnDecl dv) =>
    let lps := dv.toConstantVal.levelParams
    let ok0 := lps.isEmpty || v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel d
    match v2PiLitLkExprToV2LitExpr lps dv.toConstantVal.type,
          v2PiLitLkExprToV2LitExpr lps dv.value with
    | some ty', some val' =>
      [(lkNameToVName dv.toConstantVal.name, lps.length, ok0, ty', some val')]
    | _, _ => []
  | d@(.thmDecl tv) =>
    let lps := tv.toConstantVal.levelParams
    let ok0 := lps.isEmpty || v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel d
    match v2PiLitLkExprToV2LitExpr lps tv.toConstantVal.type with
    | some ty' => [(lkNameToVName tv.toConstantVal.name, lps.length, ok0, ty', none)]
    | none => []
  | _ => []

end

/-! ## 2. Symbolic `trNatLit` / `trStrLit` & `V2LitExpr` Algebraic Properties -/

private theorem plt_trNatLit_liftN (n d c : Nat) : (trNatLit n).liftN d c = trNatLit n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]

private theorem plt_trNatLit_inst (n : Nat) (a : VExpr) (k : Nat) :
    (trNatLit n).inst a k = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]

private theorem plt_trNatLit_instL (n : Nat) (ls : List VLevel) :
    (trNatLit n).instL ls = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]

private theorem plt_trNatLit_wf (U k : Nat) (n : Nat) : (trNatLit n).WF U k :=
  trNatLit_wf U k n

private theorem plt_trNatLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false) :
    ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => hZ
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, plt_trNatLit_hasConst hZ hS n]

private theorem plt_trStrLit_liftN (bs : List UInt8) (d c : Nat) :
    (trStrLit bs).liftN d c = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.liftN]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.liftN, plt_trNatLit_liftN, ih]

private theorem plt_trStrLit_inst (bs : List UInt8) (a : VExpr) (k : Nat) :
    (trStrLit bs).inst a k = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.inst]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.inst, plt_trNatLit_inst, ih]

private theorem plt_trStrLit_instL (bs : List UInt8) (ls : List VLevel) :
    (trStrLit bs).instL ls = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.instL, List.map_nil]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.instL, VLevel.inst, plt_trNatLit_instL, ih]

private theorem plt_trStrLit_wf (U k : Nat) (bs : List UInt8) : (trStrLit bs).WF U k :=
  trStrLit_wf U k bs

private theorem plt_trStrLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false)
    (hCh : p vNameChar = false) (hOfN : p vNameCharOfNat = false)
    (hNil : p vNameListNil = false) (hCons : p vNameListCons = false)
    (hOfL : p vNameStringOfList = false) (bs : List UInt8) :
    (trStrLit bs).hasConst p = false := by
  unfold trStrLit; dsimp only; simp only [VExpr.hasConst, hOfL, Bool.false_or]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => simp [VExpr.hasConst, hNil, hCh]
  | cons cp rest ih => simp [VExpr.hasConst, hCons, hCh, hOfN, plt_trNatLit_hasConst hZ hS, ih]

public section

/-- Symbolic `HasTypeB` for `trNatLit n` (works for ANY `n : Nat` with ZERO unfolding!). -/
theorem v2Lit_trNatLit_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc []) :
    ∀ n : Nat, HasTypeB InBound bud env U v Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  | n + 1 => by
    have hS' : HasTypeB InBound bud env U v Γ vNatSucc
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    simpa [HasTypeB, trNatLit, VExpr.inst] using
      IsDefEqB.appDF hS' (v2Lit_trNatLit_hasTypeB hZ hS hokZ hokS n)

/-- Symbolic `HasTypeB` for `trStrLit bs` (works for ANY `bs : List UInt8`!). -/
theorem v2Lit_trStrLit_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hCh : env.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩)
    (hOfN : env.constants vNameCharOfNat =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameChar [])⟩)
    (hNil : env.constants vNameListNil =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.app (.const vNameList [.param 0]) (.bvar 0))⟩)
    (hCons : env.constants vNameListCons =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.param 0]) (.bvar 1))
            (.app (.const vNameList [.param 0]) (.bvar 2))))⟩)
    (hOfL : env.constants vNameStringOfList =
      some ⟨0, .forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
        (.const vNameString [])⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc [])
    (hokCh : bud.okConst vNameChar []) (hokOfN : bud.okConst vNameCharOfNat [])
    (hokNil : bud.okConst vNameListNil [0]) (hokCons : bud.okConst vNameListCons [0])
    (hokOfL : bud.okConst vNameStringOfList []) (bs : List UInt8) :
    HasTypeB InBound bud env U v Γ (trStrLit bs) (.const vNameString []) := by
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF U := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hChT : HasTypeB InBound bud env U v Γ (.const vNameChar []) (.sort (.succ .zero)) :=
    .constDF hCh rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCh
  have hOfNT : HasTypeB InBound bud env U v Γ (.const vNameCharOfNat [])
      (.forallE (.const vNameNat []) (.const vNameChar [])) :=
    .constDF hOfN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfN
  have hNilC : HasTypeB InBound bud env U v Γ
      (.app (.const vNameListNil [.zero]) (.const vNameChar []))
      (.app (.const vNameList [.zero]) (.const vNameChar [])) := by
    have h0 : HasTypeB InBound bud env U v Γ (.const vNameListNil [.zero])
        (.forallE (.sort (.succ .zero)) (.app (.const vNameList [.zero]) (.bvar 0))) := by
      simpa [HasTypeB, VExpr.instL, VLevel.inst] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (U := U) (v := v) (Γ := Γ)
          (ls1 := [.zero]) (ls2 := [.zero]) hNil rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _) hokNil
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h0 hChT
  have hConsC : HasTypeB InBound bud env U v Γ
      (.app (.const vNameListCons [.zero]) (.const vNameChar []))
      (.forallE (.const vNameChar [])
        (.forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
          (.app (.const vNameList [.zero]) (.const vNameChar [])))) := by
    have h0 : HasTypeB InBound bud env U v Γ (.const vNameListCons [.zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.zero]) (.bvar 1))
            (.app (.const vNameList [.zero]) (.bvar 2))))) := by
      simpa [HasTypeB, VExpr.instL, VLevel.inst] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (U := U) (v := v) (Γ := Γ)
          (ls1 := [.zero]) (ls2 := [.zero]) hCons rfl rfl hwf0 hwf0
          (VLevel.listEquiv_refl _) hokCons
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h0 hChT
  have hListT : ∀ cps : List Nat, HasTypeB InBound bud env U v Γ
      (cps.foldr (fun cp acc => .app (.app (.app (.const vNameListCons [.zero])
        (.const vNameChar [])) (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
        (.app (.const vNameListNil [.zero]) (.const vNameChar [])))
      (.app (.const vNameList [.zero]) (.const vNameChar [])) := fun cps => by
    induction cps with
    | nil => exact hNilC
    | cons cp rest ih =>
      have h1 := IsDefEqB.appDF hConsC
        (by simpa [HasTypeB, VExpr.inst] using
          IsDefEqB.appDF hOfNT (v2Lit_trNatLit_hasTypeB hZ hS hokZ hokS cp))
      simp only [VExpr.inst] at h1
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF h1 ih
  have hOfLT : HasTypeB InBound bud env U v Γ (.const vNameStringOfList [])
      (.forallE (.app (.const vNameList [.zero]) (.const vNameChar [])) (.const vNameString [])) :=
    .constDF hOfL rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfL
  unfold trStrLit
  simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hOfLT (hListT (lkUtf8CodePoints bs))

theorem v2LitExprOfVExpr_toVExpr : ∀ e : VExpr, (v2LitExprOfVExpr e).toVExpr = e
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by simp [v2LitExprOfVExpr, V2LitExpr.toVExpr, v2LitExprOfVExpr_toVExpr f,
      v2LitExprOfVExpr_toVExpr a]
  | .lam d b => by simp [v2LitExprOfVExpr, V2LitExpr.toVExpr, v2LitExprOfVExpr_toVExpr d,
      v2LitExprOfVExpr_toVExpr b]
  | .forallE d b => by simp [v2LitExprOfVExpr, V2LitExpr.toVExpr, v2LitExprOfVExpr_toVExpr d,
      v2LitExprOfVExpr_toVExpr b]

end

private theorem plt_liftN_toVExpr : ∀ (e : V2LitExpr) (d c : Nat),
    (e.liftN d c).toVExpr = e.toVExpr.liftN d c
  | .bvar i, d, c => by
    unfold V2LitExpr.liftN VExpr.liftN
    by_cases h : c ≤ i <;> simp [h, V2LitExpr.toVExpr]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, plt_liftN_toVExpr f, plt_liftN_toVExpr a]
  | .lam ty b, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, plt_liftN_toVExpr ty,
      plt_liftN_toVExpr b]
  | .forallE ty b, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, plt_liftN_toVExpr ty,
      plt_liftN_toVExpr b]
  | .natLit n, d, c => (plt_trNatLit_liftN n d c).symm
  | .strLit bs, d, c => (plt_trStrLit_liftN bs d c).symm

private theorem plt_inst_toVExpr : ∀ (e a : V2LitExpr) (k : Nat),
    (e.inst a k).toVExpr = e.toVExpr.inst a.toVExpr k
  | .bvar i, a, k => by
    unfold V2LitExpr.inst VExpr.inst
    by_cases h1 : i < k
    · simp [h1, V2LitExpr.toVExpr]
    · by_cases h2 : i = k
      · simp [h2, V2LitExpr.toVExpr, plt_liftN_toVExpr]
      · simp [h1, h2, V2LitExpr.toVExpr]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, plt_inst_toVExpr f, plt_inst_toVExpr x]
  | .lam ty b, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, plt_inst_toVExpr ty, plt_inst_toVExpr b]
  | .forallE ty b, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, plt_inst_toVExpr ty, plt_inst_toVExpr b]
  | .natLit n, a, k => (plt_trNatLit_inst n a.toVExpr k).symm
  | .strLit bs, a, k => (plt_trStrLit_inst bs a.toVExpr k).symm

private theorem plt_instL_toVExpr : ∀ (e : V2LitExpr) (ls : List VLevel),
    (e.instL ls).toVExpr = e.toVExpr.instL ls
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, plt_instL_toVExpr f,
      plt_instL_toVExpr a]
  | .lam ty b, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, plt_instL_toVExpr ty,
      plt_instL_toVExpr b]
  | .forallE ty b, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, plt_instL_toVExpr ty,
      plt_instL_toVExpr b]
  | .natLit n, ls => (plt_trNatLit_instL n ls).symm
  | .strLit bs, ls => (plt_trStrLit_instL bs ls).symm

private theorem plt_vLevelEq_eq : ∀ {a b : VLevel}, v2PiVLevelEq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg VLevel.succ (plt_vLevelEq_eq h)
  | .max a1 b1, .max a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h
    rw [plt_vLevelEq_eq h.1, plt_vLevelEq_eq h.2]
  | .imax a1 b1, .imax a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h
    rw [plt_vLevelEq_eq h.1, plt_vLevelEq_eq h.2]
  | .param i, .param j, h => congrArg VLevel.param (Nat.eq_of_beq_eq_true h)

private theorem plt_vLevelsEq_eq : ∀ {as bs : List VLevel}, v2PiVLevelsEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [v2PiVLevelsEq, Bool.and_eq_true] at h
    rw [plt_vLevelEq_eq h.1, plt_vLevelsEq_eq h.2]

private theorem plt_bytesEq_eq : ∀ {as bs : List UInt8}, v2LitBytesEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [v2LitBytesEq, Bool.and_eq_true] at h
    have hab : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h.1))
    rw [hab, plt_bytesEq_eq h.2]

private theorem plt_litExprEq_eq : ∀ {a b : V2LitExpr}, v2LitExprEq a b = true → a = b
  | .bvar i, .bvar j, h => congrArg V2LitExpr.bvar (Nat.eq_of_beq_eq_true h)
  | .sort u, .sort v, h => congrArg V2LitExpr.sort (plt_vLevelEq_eq h)
  | .const c1 ls1, .const c2 ls2, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypVNameEq_eq h.1, plt_vLevelsEq_eq h.2]
  | .app f1 a1, .app f2 a2, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h
    rw [plt_litExprEq_eq h.1, plt_litExprEq_eq h.2]
  | .lam d1 b1, .lam d2 b2, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h
    rw [plt_litExprEq_eq h.1, plt_litExprEq_eq h.2]
  | .forallE d1 b1, .forallE d2 b2, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h
    rw [plt_litExprEq_eq h.1, plt_litExprEq_eq h.2]
  | .natLit n1, .natLit n2, h => congrArg V2LitExpr.natLit (Nat.eq_of_beq_eq_true h)
  | .strLit s1, .strLit s2, h => congrArg V2LitExpr.strLit (plt_bytesEq_eq h)

private theorem plt_natListEq_eq : ∀ {as bs : List Nat}, v2PiNatListEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [v2PiNatListEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, plt_natListEq_eq h.2]

private theorem plt_vLevelWfB_iff (U : Nat) : ∀ (l : VLevel), v2PiVLevelWfB U l = true → l.WF U
  | .zero, _ => trivial
  | .succ l, h => plt_vLevelWfB_iff U l h
  | .max a b, h | .imax a b, h => by
    simp only [v2PiVLevelWfB, Bool.and_eq_true] at h
    exact ⟨plt_vLevelWfB_iff U a h.1, plt_vLevelWfB_iff U b h.2⟩
  | .param i, h => Nat.le_of_ble_eq_true h

private theorem plt_vLookup_getElem? : ∀ {Γ : List V2LitExpr} {i : Nat} {A : V2LitExpr},
    Γ[i]? = some A → VLookup (Γ.map V2LitExpr.toVExpr) i (A.liftN (i + 1) 0).toVExpr
  | [], _, _, h => by simp at h
  | a :: _, 0, A, h => by
    simp at h; subst h; rw [plt_liftN_toVExpr]; exact .zero
  | _ :: rest, i + 1, A, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := plt_vLookup_getElem? h
    rw [plt_liftN_toVExpr] at ih ⊢
    have hLift : (A.toVExpr.liftN (i + 1) 0).liftN 1 0 = A.toVExpr.liftN (i + 1 + 1) 0 :=
      VExpr.liftN_liftN_same A.toVExpr (i + 1) 1 0
    exact hLift ▸ .succ ih

private theorem plt_vExpr_instL_params (n : Nat) (ls : List VLevel) (hl : ls.length = n)
    (c : VName) : (VExpr.const c (VLevel.params n)).instL ls = .const c ls := by
  have hL : (VLevel.params n).map (VLevel.inst ls) = ls := by
    apply List.ext_getElem (by simp [VLevel.params, hl])
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  simp [VExpr.instL, hL]

private theorem plt_lookup_mem {tab : V2PiLitSymTab} {nm : VName} {uv : Nat} {ok0 : Bool}
    {ty : V2LitExpr} {oval : Option V2LitExpr}
    (h : v2PiLitLookup tab nm = some (uv, ok0, ty, oval)) :
    (nm, uv, ok0, ty, oval) ∈ tab := by
  unfold v2PiLitLookup at h
  cases hf : tab.find? (fun e => v2All5ZeroHypVNameEq e.1 nm) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hEqNm : e.1 = nm := v2All5ZeroHypVNameEq_eq (by simpa using List.find?_some hf)
    rcases e with ⟨enm, euv, eok0, ety, eov⟩
    dsimp only at hEqNm h; subst hEqNm
    injection h with h1 h2; injection h2 with h2a h2b; injection h2b with h3a h3b
    subst h1 h2a h3a h3b; exact hmem

private theorem plt_hasConstInTab_props {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {nm : VName} {uv : Nat} {needZero : Bool} {ty : V2LitExpr}
    (hTab : v2PiLitSymTabInv tab budSub env)
    (h : v2LitHasConstInTab tab nm uv needZero ty = true) :
    env.constants nm = some ⟨uv, ty.toVExpr⟩ ∧
    budSub.okConst nm (List.replicate uv 1) ∧
    (needZero = true → budSub.okConst nm (List.replicate uv 0)) := by
  unfold v2LitHasConstInTab at h
  cases hl : v2PiLitLookup tab nm with
  | none => rw [hl] at h; cases h
  | some entry =>
    rcases entry with ⟨uv', ok0, ty', oval⟩
    rw [hl] at h; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hUv : uv' = uv := Nat.eq_of_beq_eq_true h.1.1; subst hUv
    have hTy : ty' = ty := plt_litExprEq_eq h.2; subst hTy
    obtain ⟨hC, hOk1, hOk0, _⟩ := hTab _ (plt_lookup_mem hl)
    exact ⟨hC, hOk1, fun hnz => hOk0 (h.1.2.resolve_left (by rw [hnz]; decide))⟩

private theorem plt_hasDefInTab_props {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {nm : VName} {uv : Nat} {needZero : Bool} {ty val : V2LitExpr}
    (hTab : v2PiLitSymTabInv tab budSub env)
    (h : v2LitHasDefInTab tab nm uv needZero ty val = true) :
    env.constants nm = some ⟨uv, ty.toVExpr⟩ ∧
    budSub.okConst nm (List.replicate uv 1) ∧
    (needZero = true → budSub.okConst nm (List.replicate uv 0)) ∧
    let df : VDefEq := ⟨uv, .const nm (VLevel.params uv), val.toVExpr, ty.toVExpr⟩
    env.defeqs df ∧ budSub.okDefEq df (List.replicate uv 1) ∧
    (needZero = true → budSub.okDefEq df (List.replicate uv 0)) := by
  unfold v2LitHasDefInTab at h
  cases hl : v2PiLitLookup tab nm with
  | none => rw [hl] at h; cases h
  | some entry =>
    rcases entry with ⟨uv', ok0, ty', oval⟩
    rw [hl] at h; cases oval with
    | none => cases h
    | some val' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      have hUv : uv' = uv := Nat.eq_of_beq_eq_true h.1.1.1; subst hUv
      have hTy : ty' = ty := plt_litExprEq_eq h.1.2; subst hTy
      have hVal : val' = val := plt_litExprEq_eq h.2; subst hVal
      obtain ⟨hC, hOk1, hOk0, hDef⟩ := hTab _ (plt_lookup_mem hl)
      obtain ⟨hDf, hDOk1, hDOk0⟩ := hDef val' rfl
      have hNzOk : needZero = true → ok0 = true := fun hnz =>
        h.1.1.2.resolve_left (by rw [hnz]; decide)
      exact ⟨hC, hOk1, fun hnz => hOk0 (hNzOk hnz), hDf, hDOk1, fun hnz => hDOk0 (hNzOk hnz)⟩

public section

theorem v2LitHasNatTab_props {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    (hTab : v2PiLitSymTabInv tab budSub env) (h : v2LitHasNatTab tab = true) :
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧ budSub.okConst vNameNat [] ∧
    env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧ budSub.okConst vNameNatZero [] ∧
    env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    budSub.okConst vNameNatSucc [] := by
  unfold v2LitHasNatTab at h; simp only [Bool.and_eq_true] at h
  have h1 := plt_hasConstInTab_props hTab h.1.1
  have h2 := plt_hasConstInTab_props hTab h.1.2
  have h3 := plt_hasConstInTab_props hTab h.2
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1⟩

theorem v2LitHasStrTab_props {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    (hTab : v2PiLitSymTabInv tab budSub env) (h : v2LitHasStrTab tab = true) :
    StdNatPreludeOk budSub env ∧ StdStringPreludeOk budSub env ∧
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧ budSub.okConst vNameNat [] ∧
    env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧ budSub.okConst vNameNatZero [] ∧
    env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    budSub.okConst vNameNatSucc [] ∧
    env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧ budSub.okConst vNameString [] ∧
    env.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ ∧ budSub.okConst vNameChar [] ∧
    env.constants vNameCharOfNat =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameChar [])⟩ ∧
    budSub.okConst vNameCharOfNat [] ∧
    env.constants vNameList =
      some ⟨1, .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))⟩ ∧
    budSub.okConst vNameList [0] ∧
    env.constants vNameListNil =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.app (.const vNameList [.param 0]) (.bvar 0))⟩ ∧
    budSub.okConst vNameListNil [0] ∧
    env.constants vNameListCons =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.param 0]) (.bvar 1))
            (.app (.const vNameList [.param 0]) (.bvar 2))))⟩ ∧
    budSub.okConst vNameListCons [0] ∧
    env.constants vNameStringOfList =
      some ⟨0, .forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
        (.const vNameString [])⟩ ∧
    budSub.okConst vNameStringOfList [] := by
  unfold v2LitHasStrTab at h; simp only [Bool.and_eq_true] at h
  obtain ⟨hN, hNOk, hZ, hZOk, hS, hSOk⟩ := v2LitHasNatTab_props hTab h.1.1.1.1.1.1.1
  have hStr := plt_hasConstInTab_props hTab h.1.1.1.1.1.1.2
  have hCh := plt_hasConstInTab_props hTab h.1.1.1.1.1.2
  have hOfN := plt_hasConstInTab_props hTab h.1.1.1.1.2
  have hList := plt_hasConstInTab_props hTab h.1.1.1.2
  have hNil := plt_hasConstInTab_props hTab h.1.1.2
  have hCons := plt_hasConstInTab_props hTab h.1.2
  have hOfL := plt_hasConstInTab_props hTab h.2
  have hNatP : StdNatPreludeOk budSub env := fun _ => ⟨hN, hNOk, hZ, hZOk, hS, hSOk⟩
  have hStrP : StdStringPreludeOk budSub env := fun _ =>
    ⟨hNatP, by simp [hN], hStr.1, hStr.2.1, hCh.1, hCh.2.1, hOfN.1, hOfN.2.1,
     hList.1, hList.2.2 rfl, hNil.1, hNil.2.2 rfl, hCons.1, hCons.2.2 rfl, hOfL.1, hOfL.2.1⟩
  exact ⟨hNatP, hStrP, hN, hNOk, hZ, hZOk, hS, hSOk, hStr.1, hStr.2.1, hCh.1, hCh.2.1,
    hOfN.1, hOfN.2.1, hList.1, hList.2.2 rfl, hNil.1, hNil.2.2 rfl, hCons.1, hCons.2.2 rfl,
    hOfL.1, hOfL.2.1⟩

theorem v2LitHasNativeBinWpDepsTab_props {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    (hTab : v2PiLitSymTabInv tab budSub env) (h : v2LitHasNativeBinWpDepsTab tab = true) :
    v2LitHasStrTab tab = true ∧
    env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
    budSub.okConst vNameByteArray [] ∧
    env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
    budSub.okConst vNameByteArrayMk [] ∧
    env.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    budSub.okConst vNameUInt64W [] ∧
    let dfU64 : VDefEq := ⟨0, .const vNameUInt64W [], .const vNameNat [], .sort (.succ .zero)⟩
    env.defeqs dfU64 ∧ budSub.okDefEq dfU64 [] := by
  unfold v2LitHasNativeBinWpDepsTab at h; simp only [Bool.and_eq_true] at h
  have hBA := plt_hasConstInTab_props hTab h.1.1.2
  have hMk := plt_hasConstInTab_props hTab h.1.2
  have hU64 := plt_hasDefInTab_props hTab h.2
  exact ⟨h.1.1.1, hBA.1, hBA.2.1, hMk.1, hMk.2.1, hU64.1, hU64.2.1, hU64.2.2.2.1,
    hU64.2.2.2.2.1⟩

end

/-! ## 3. Soundness of `v2PiLitStep` & `v2PiLitCheckDecl` -/

private theorem plt_levelNorm_equiv : ∀ (l : VLevel), (v2LitLevelNorm l).Equiv l
  | .zero => fun _ => rfl
  | .succ l => fun v => congrArg Nat.succ (plt_levelNorm_equiv l v)
  | .param _ => fun _ => rfl
  | .max a b => fun v => by
    unfold v2LitLevelNorm; dsimp only
    have ha := plt_levelNorm_equiv a v; have hb := plt_levelNorm_equiv b v
    by_cases he : v2PiVLevelEq (v2LitLevelNorm a) (v2LitLevelNorm b) = true
    · rw [ite_eq_left he]
      have hEq := plt_vLevelEq_eq he
      simp only [VLevel.eval]; rw [← ha, ← hb, ← hEq]; unfold Nat.max; omega
    · rw [ite_eq_right he]
      cases hna : v2LitLevelNorm a <;> cases hnb : v2LitLevelNorm b <;>
        (rw [hna] at ha; rw [hnb] at hb; simp only [VLevel.eval] at ha hb ⊢;
          rw [← ha, ← hb]; try (simp only [Nat.max]; omega))
  | .imax a b => fun v => by
    unfold v2LitLevelNorm; dsimp only
    have ha := plt_levelNorm_equiv a v; have hb := plt_levelNorm_equiv b v
    cases hnb : v2LitLevelNorm b with
    | zero =>
      rw [hnb] at hb; simp [VLevel.eval, ← hb]
    | succ b0 =>
      rw [hnb] at hb; dsimp only
      have hne : b.eval v ≠ 0 := by rw [← hb]; exact Nat.succ_ne_zero _
      by_cases he : v2PiVLevelEq (v2LitLevelNorm a) (.succ b0) = true
      · rw [ite_eq_left he]
        have hEq := plt_vLevelEq_eq he
        simp only [VLevel.eval, ite_eq_right hne]; rw [← ha, ← hb, ← hEq]
        unfold Nat.max; omega
      · rw [ite_eq_right he]
        simp only [VLevel.eval, ite_eq_right hne]; rw [← ha, ← hb]; rfl
    | max _ _ | imax _ _ | param _ =>
      rw [hnb] at hb; simp only [VLevel.eval]; rw [← ha, ← hb]; rfl

private theorem plt_vLevelEquivB_equiv {u w : VLevel} (h : v2LitVLevelEquivB u w = true) :
    u.Equiv w := fun v => by
  have hEq := plt_vLevelEq_eq h
  exact (plt_levelNorm_equiv u v).symm.trans ((congrArg (VLevel.eval v) hEq).trans
    (plt_levelNorm_equiv w v))

private theorem plt_levelsOkAt_props {allowExt : Bool} {U uvc : Nat} {ok0 : Bool} {val : Nat → Nat}
    {ls : List VLevel} (h : v2PiLitLevelsOkAt allowExt U uvc ok0 val ls = true) :
    ls.length = uvc ∧ (∀ l ∈ ls, l.WF U) ∧
    (ls.map (VLevel.eval val) = List.replicate uvc 1 ∨
     (ok0 = true ∧ ls.map (VLevel.eval val) = List.replicate uvc 0)) := by
  simp only [v2PiLitLevelsOkAt, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1.1, fun l hl => plt_vLevelWfB_iff U l (h.1.2 l hl), ?_⟩
  rcases h.2 with h1 | ⟨⟨_, h0⟩, h2⟩
  · exact Or.inl (plt_natListEq_eq h1)
  · exact Or.inr ⟨h0, plt_natListEq_eq h2⟩

private theorem plt_step_sound {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    (hTab : v2PiLitSymTabInv tab budSub env) (allowExt : Bool) (U : Nat) (val : Nat → Nat) :
    ∀ fuel : Nat,
      (∀ Γ e T, (v2PiLitStep tab allowExt U val fuel).1 Γ e = some T →
        HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr) e.toVExpr T.toVExpr ∧
        e.toVExpr.WF U Γ.length ∧
        e.toVExpr.hasConst (fun n => (env.constants n).isNone) = false) ∧
      (∀ Γ e e' T, (v2PiLitStep tab allowExt U val fuel).2.1 Γ e = some (e', T) →
        IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          e.toVExpr e'.toVExpr T.toVExpr) ∧
      (∀ Γ e1 e2 T, (v2PiLitStep tab allowExt U val fuel).2.2 Γ e1 e2 = some T →
        IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          e1.toVExpr e2.toVExpr T.toVExpr)
  | 0 =>
    ⟨fun _ _ _ h => by simp [v2PiLitStep] at h,
     fun _ _ _ _ h => by simp [v2PiLitStep] at h,
     fun _ _ _ _ h => by simp [v2PiLitStep] at h⟩
  | f + 1 => by
    obtain ⟨ihInf, ihWhnf, ihDef⟩ := plt_step_sound hTab allowExt U val f
    have hArgCheck : ∀ {Γ : List V2LitExpr} {a A B T : V2LitExpr},
        (match (v2PiLitStep tab allowExt U val f).1 Γ a with
         | some ta =>
           if v2LitExprEq ta A then some (B.inst a 0)
           else
             match (v2PiLitStep tab allowExt U val f).2.2 Γ ta A with
             | some (.sort ua) =>
               if Nat.ble (ua.eval val) 8 then some (B.inst a 0) else none
             | _ => none
         | none => none) = some T →
        HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          a.toVExpr A.toVExpr ∧
        a.toVExpr.WF U Γ.length ∧
        a.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
        T = B.inst a 0 := by
      intro Γ a A B T h
      cases hta : (v2PiLitStep tab allowExt U val f).1 Γ a with
      | none => rw [hta] at h; cases h
      | some ta =>
        rw [hta] at h; dsimp only at h; obtain ⟨htA0, hwfA, hhcA⟩ := ihInf Γ a ta hta
        by_cases hEq : v2LitExprEq ta A = true
        · rw [ite_eq_left hEq] at h; injection h with hT
          exact ⟨(plt_litExprEq_eq hEq) ▸ htA0, hwfA, hhcA, hT.symm⟩
        · rw [ite_eq_right hEq] at h
          cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ ta A with
          | none => rw [hd] at h; cases h
          | some td =>
            rw [hd] at h; cases td with
            | sort ua =>
              dsimp only at h; split at h
              · rename_i hBua; injection h with hT
                exact ⟨.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) htA0,
                  hwfA, hhcA, hT.symm⟩
              · cases h
            | _ => cases h
    refine ⟨?_, ?_, ?_⟩
    -- 1. `infNext`
    · intro Γ e T h; unfold v2PiLitStep at h; dsimp only at h
      cases e with
      | bvar i =>
        dsimp only at h
        cases hg : Γ[i]? with
        | none => rw [hg] at h; cases h
        | some A =>
          rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact ⟨.bvar (plt_vLookup_getElem? hg), ⟨trivial, (List.getElem?_eq_some_iff.mp hg).1⟩,
            rfl⟩
      | sort l =>
        dsimp only at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc; injection h with hT; subst hT
          have hwf := plt_vLevelWfB_iff U l hc.1
          exact ⟨.sortDF hwf hwf (VLevel.equiv_refl l) (Nat.le_of_ble_eq_true hc.2),
            ⟨hwf, trivial⟩, rfl⟩
        · cases h
      | const c ls =>
        dsimp only at h
        cases hl : v2PiLitLookup tab c with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨uvc, ok0, tyc, oval⟩; rw [hl] at h; dsimp only at h
          split at h
          · rename_i hok; injection h with hT; subst hT
            obtain ⟨hLen, hWf, hMap⟩ := plt_levelsOkAt_props hok
            obtain ⟨hC, hOk1, hOk0, _⟩ := hTab _ (plt_lookup_mem hl)
            have hBudOk : budSub.okConst c (ls.map (VLevel.eval val)) :=
              hMap.elim (fun h1 => h1 ▸ hOk1) (fun ⟨h0, h2⟩ => h2 ▸ hOk0 h0)
            rw [plt_instL_toVExpr]
            exact ⟨.constDF hC hLen hLen hWf hWf (VLevel.listEquiv_refl ls) hBudOk,
              ⟨hWf, trivial⟩, by simp [V2LitExpr.toVExpr, VExpr.hasConst, hC]⟩
          · cases h
      | natLit n =>
        dsimp only at h; split at h
        · rename_i hNat; injection h with hT; subst hT
          obtain ⟨_, _, hZ, hZOk, hS, hSOk⟩ := v2LitHasNatTab_props hTab hNat
          exact ⟨v2Lit_trNatLit_hasTypeB hZ hS hZOk hSOk n, plt_trNatLit_wf U Γ.length n,
            plt_trNatLit_hasConst (by simp [hZ]) (by simp [hS]) n⟩
        · cases h
      | strLit bs =>
        dsimp only at h; split at h
        · rename_i hStr; injection h with hT; subst hT
          obtain ⟨_, _, _, _, hZ, hZOk, hS, hSOk, _, _, hCh, hChOk, hOfN, hOfNOk, _, _,
            hNil, hNilOk, hCons, hConsOk, hOfL, hOfLOk⟩ := v2LitHasStrTab_props hTab hStr
          exact ⟨v2Lit_trStrLit_hasTypeB hZ hS hCh hOfN hNil hCons hOfL
              hZOk hSOk hChOk hOfNOk hNilOk hConsOk hOfLOk bs,
            plt_trStrLit_wf U Γ.length bs,
            plt_trStrLit_hasConst (by simp [hZ]) (by simp [hS]) (by simp [hCh]) (by simp [hOfN])
              (by simp [hNil]) (by simp [hCons]) (by simp [hOfL]) bs⟩
        · cases h
      | lam A b =>
        dsimp only at h
        cases hsA : (v2PiLitStep tab allowExt U val f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu; have hBu' : u.eval val ≤ 8 := Nat.le_of_ble_eq_true hBu
              cases hB : (v2PiLitStep tab allowExt U val f).1 (A :: Γ) b with
              | none => rw [hB] at h; cases h
              | some B =>
                rw [hB] at h; injection h with hT; subst hT
                obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) b B hB
                exact ⟨.lamDF hBu' htA htB, ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                  by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcA, hhcB]⟩
            · cases h
          | _ => cases h
      | forallE A B =>
        dsimp only at h
        cases hsA : (v2PiLitStep tab allowExt U val f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu; have hBu' : u.eval val ≤ 8 := Nat.le_of_ble_eq_true hBu
              cases hsB : (v2PiLitStep tab allowExt U val f).1 (A :: Γ) B with
              | none => rw [hsB] at h; cases h
              | some sB =>
                rw [hsB] at h; cases sB with
                | sort w =>
                  dsimp only at h; split at h
                  · rename_i hBw; have hBw' : w.eval val ≤ 8 := Nat.le_of_ble_eq_true hBw
                    injection h with hT; subst hT
                    obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                    obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) B (.sort w) hsB
                    exact ⟨.forallEDF hBu' hBw' htA htB, ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                      by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcA, hhcB]⟩
                  · cases h
                | _ => cases h
            · cases h
          | _ => cases h
      | app g a =>
        dsimp only at h
        cases htg : (v2PiLitStep tab allowExt U val f).1 Γ g with
        | none => rw [htg] at h; cases h
        | some tg =>
          rw [htg] at h; obtain ⟨htG0, hwfG, hhcG⟩ := ihInf Γ g tg htg
          cases tg with
          | forallE A B =>
            dsimp only at h
            obtain ⟨htA, hwfA, hhcA, hTeq⟩ := hArgCheck h; subst hTeq
            rw [plt_inst_toVExpr]
            exact ⟨.appDF htG0 htA, ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
              by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcG, hhcA]⟩
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ | natLit _ | strLit _ =>
            dsimp only at h
            cases hw : (v2PiLitStep tab allowExt U val f).2.1 Γ _ with
            | none => rw [hw] at h; cases h
            | some p =>
              rcases p with ⟨e', te'⟩; rw [hw] at h; cases e' with
              | forallE A B =>
                cases te' with
                | sort u =>
                  dsimp only at h; split at h
                  · rename_i hBu
                    obtain ⟨htA, hwfA, hhcA, hTeq⟩ := hArgCheck h; subst hTeq
                    rw [plt_inst_toVExpr]
                    exact ⟨.appDF (.defeq (Nat.le_of_ble_eq_true hBu) (ihWhnf _ _ _ _ hw) htG0) htA,
                      ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
                      by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcG, hhcA]⟩
                  · cases h
                | _ => cases h
              | _ => cases h
    -- 2. `whnfNext`
    · intro Γ e e' T h; unfold v2PiLitStep at h; dsimp only at h
      cases e with
      | const c ls =>
        dsimp only at h
        cases hl : v2PiLitLookup tab c with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨uvc, ok0, tyc, oval⟩; rw [hl] at h; cases oval with
          | none => cases h
          | some valc =>
            dsimp only at h; split at h
            · rename_i hok; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hLen, hWf, hMap⟩ := plt_levelsOkAt_props hok
              obtain ⟨_, _, _, hDef⟩ := hTab _ (plt_lookup_mem hl)
              obtain ⟨hDf, hOk1, hOk0⟩ := hDef valc rfl
              have hBudOk : budSub.okDefEq
                  ⟨uvc, .const c (VLevel.params uvc), valc.toVExpr, tyc.toVExpr⟩
                  (ls.map (VLevel.eval val)) :=
                hMap.elim (fun h1 => h1 ▸ hOk1) (fun ⟨h0, h2⟩ => h2 ▸ hOk0 h0)
              have hEx := IsDefEqB.extra (InBound := fun k => k ≤ 8)
                (Γ := Γ.map V2LitExpr.toVExpr) (ls := ls) hDf hLen hWf hBudOk
              rw [plt_instL_toVExpr, plt_instL_toVExpr]
              rwa [plt_vExpr_instL_params uvc ls hLen c] at hEx
            · cases h
      | app g a =>
        cases g with
        | lam A b =>
          dsimp only at h
          cases hsA : (v2PiLitStep tab allowExt U val f).1 Γ A with
          | none => rw [hsA] at h; cases h
          | some sA =>
            rw [hsA] at h; cases sA with
            | sort u =>
              dsimp only at h; split at h
              · rename_i hBu; have hBu' : u.eval val ≤ 8 := Nat.le_of_ble_eq_true hBu
                cases hB : (v2PiLitStep tab allowExt U val f).1 (A :: Γ) b with
                | none => rw [hB] at h; cases h
                | some B =>
                  cases hta : (v2PiLitStep tab allowExt U val f).1 Γ a with
                  | none => rw [hB, hta] at h; cases h
                  | some ta =>
                    rw [hB, hta] at h; dsimp only at h
                    have htA := (ihInf Γ A (.sort u) hsA).1
                    have htb := (ihInf (A :: Γ) b B hB).1
                    have hta0 := (ihInf Γ a ta hta).1
                    by_cases hEq : v2LitExprEq ta A = true
                    · rw [ite_eq_left hEq] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                      rw [plt_inst_toVExpr, plt_inst_toVExpr]
                      exact .beta hBu' htA htb ((plt_litExprEq_eq hEq) ▸ hta0)
                    · rw [ite_eq_right hEq] at h
                      cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ ta A with
                      | none => rw [hd] at h; cases h
                      | some td =>
                        rw [hd] at h; cases td with
                        | sort ua =>
                          dsimp only at h; split at h
                          · rename_i hBua; simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            rw [plt_inst_toVExpr, plt_inst_toVExpr]
                            exact .beta hBu' htA htb
                              (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) hta0)
                          · cases h
                        | _ => cases h
              · cases h
            | _ => cases h
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ | natLit _ | strLit _ =>
          dsimp only at h
          cases hg : (v2PiLitStep tab allowExt U val f).2.1 Γ _ with
          | none => rw [hg] at h; cases h
          | some p =>
            rcases p with ⟨g', tg⟩; rw [hg] at h; cases tg with
            | forallE A B =>
              cases hta : (v2PiLitStep tab allowExt U val f).1 Γ a with
              | none => rw [hta] at h; cases h
              | some ta =>
                rw [hta] at h; dsimp only at h
                have hW := ihWhnf _ _ _ _ hg
                have hta0 := (ihInf Γ a ta hta).1
                by_cases hEq : v2LitExprEq ta A = true
                · rw [ite_eq_left hEq] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  rw [plt_inst_toVExpr]
                  exact .appDF hW ((plt_litExprEq_eq hEq) ▸ hta0)
                · rw [ite_eq_right hEq] at h
                  cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ ta A with
                  | none => rw [hd] at h; cases h
                  | some td =>
                    rw [hd] at h; cases td with
                    | sort ua =>
                      dsimp only at h; split at h
                      · rename_i hBua; simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        rw [plt_inst_toVExpr]
                        exact .appDF hW
                          (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) hta0)
                      · cases h
                    | _ => cases h
            | _ => cases h
      | bvar _ | sort _ | lam _ _ | forallE _ _ | natLit _ | strLit _ => cases h
    -- 3. `defEqNext`
    · intro Γ e1 e2 T h; unfold v2PiLitStep at h; dsimp only at h
      by_cases hEq : v2LitExprEq e1 e2 = true
      · rw [ite_eq_left hEq] at h; rw [plt_litExprEq_eq hEq] at h ⊢
        exact (ihInf Γ e2 T h).1
      · rw [ite_eq_right hEq] at h
        split at h
        · rename_i Ts hSt; injection h with hEqT; subst hEqT
          cases e1 <;> cases e2 <;> try (dsimp only at hSt; cases hSt)
          · rename_i u w; dsimp only at hSt; split at hSt
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              injection hSt with hT; subst hT
              exact .sortDF (plt_vLevelWfB_iff U u hc.1.1.1.2) (plt_vLevelWfB_iff U w hc.1.1.2)
                (plt_vLevelEquivB_equiv hc.1.2) (Nat.le_of_ble_eq_true hc.2)
            · cases hSt
          · rename_i f1 a1 f2 a2; dsimp only at hSt
            cases hf : (v2PiLitStep tab allowExt U val f).2.2 Γ f1 f2 with
            | none => rw [hf] at hSt; cases hSt
            | some tf =>
              rw [hf] at hSt; cases tf with
              | forallE A B =>
                cases ha : (v2PiLitStep tab allowExt U val f).2.2 Γ a1 a2 with
                | none => rw [ha] at hSt; cases hSt
                | some ta =>
                  rw [ha] at hSt; dsimp only at hSt
                  have hF := ihDef _ _ _ _ hf; have hA := ihDef _ _ _ _ ha
                  by_cases hEqA : v2LitExprEq ta A = true
                  · rw [ite_eq_left hEqA] at hSt; injection hSt with hT; subst hT
                    rw [plt_inst_toVExpr]
                    exact .appDF hF ((plt_litExprEq_eq hEqA) ▸ hA)
                  · rw [ite_eq_right hEqA] at hSt
                    cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ ta A with
                    | none => rw [hd] at hSt; cases hSt
                    | some td =>
                      rw [hd] at hSt; cases td with
                      | sort ua =>
                        dsimp only at hSt; split at hSt
                        · rename_i hBua; injection hSt with hT; subst hT
                          rw [plt_inst_toVExpr]
                          exact .appDF hF
                            (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) hA)
                        · cases hSt
                      | _ => cases hSt
              | _ => cases hSt
          · rename_i A1 b1 A2 b2; dsimp only at hSt
            cases hA : (v2PiLitStep tab allowExt U val f).2.2 Γ A1 A2 with
            | none => rw [hA] at hSt; cases hSt
            | some sA =>
              rw [hA] at hSt; cases sA with
              | sort u =>
                dsimp only at hSt; split at hSt
                · rename_i hBu
                  cases hB : (v2PiLitStep tab allowExt U val f).2.2 (A1 :: Γ) b1 b2 with
                  | none => rw [hB] at hSt; cases hSt
                  | some B =>
                    rw [hB] at hSt; injection hSt with hT; subst hT
                    exact .lamDF (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hB)
                · cases hSt
              | _ => cases hSt
          · rename_i A1 B1 A2 B2; dsimp only at hSt
            cases hA : (v2PiLitStep tab allowExt U val f).2.2 Γ A1 A2 with
            | none => rw [hA] at hSt; cases hSt
            | some sA =>
              rw [hA] at hSt; cases sA with
              | sort u =>
                dsimp only at hSt; split at hSt
                · rename_i hBu
                  cases hB : (v2PiLitStep tab allowExt U val f).2.2 (A1 :: Γ) B1 B2 with
                  | none => rw [hB] at hSt; cases hSt
                  | some sB =>
                    rw [hB] at hSt; cases sB with
                    | sort w =>
                      dsimp only at hSt; split at hSt
                      · rename_i hBw; injection hSt with hT; subst hT
                        exact .forallEDF (Nat.le_of_ble_eq_true hBu) (Nat.le_of_ble_eq_true hBw)
                          (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hB)
                      · cases hSt
                    | _ => cases hSt
                · cases hSt
              | _ => cases hSt
        · split at h
          · rename_i Tl hL; injection h with hEqT; subst hEqT
            cases hw : (v2PiLitStep tab allowExt U val f).2.1 Γ e1 with
            | none => rw [hw] at hL; cases hL
            | some p =>
              rcases p with ⟨e1', T1⟩; rw [hw] at hL; dsimp only at hL
              cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ e1' e2 with
              | none => rw [hd] at hL; cases hL
              | some T2 =>
                rw [hd] at hL; dsimp only at hL
                have hW := ihWhnf _ _ _ _ hw; have hD := ihDef _ _ _ _ hd
                by_cases hEqT : v2LitExprEq T1 T2 = true
                · rw [ite_eq_left hEqT] at hL; injection hL with hT; subst hT
                  exact .trans ((plt_litExprEq_eq hEqT) ▸ hW) hD
                · rw [ite_eq_right hEqT] at hL
                  cases hdt : (v2PiLitStep tab allowExt U val f).2.2 Γ T1 T2 with
                  | none => rw [hdt] at hL; cases hL
                  | some td =>
                    rw [hdt] at hL; cases td with
                    | sort u =>
                      dsimp only at hL; split at hL
                      · rename_i hBu; injection hL with hT; subst hT
                        exact .trans (.defeq (Nat.le_of_ble_eq_true hBu)
                          (ihDef _ _ _ _ hdt) hW) hD
                      · cases hL
                    | _ => cases hL
          · cases hw : (v2PiLitStep tab allowExt U val f).2.1 Γ e2 with
            | none => rw [hw] at h; cases h
            | some p =>
              rcases p with ⟨e2', T2⟩; rw [hw] at h; dsimp only at h
              cases hd : (v2PiLitStep tab allowExt U val f).2.2 Γ e1 e2' with
              | none => rw [hd] at h; cases h
              | some T1 =>
                rw [hd] at h; dsimp only at h
                have hW := ihWhnf _ _ _ _ hw; have hD := ihDef _ _ _ _ hd
                by_cases hEqT : v2LitExprEq T2 T1 = true
                · rw [ite_eq_left hEqT] at h; injection h with hT; subst hT
                  exact .trans hD (.symm ((plt_litExprEq_eq hEqT) ▸ hW))
                · rw [ite_eq_right hEqT] at h
                  cases hdt : (v2PiLitStep tab allowExt U val f).2.2 Γ T2 T1 with
                  | none => rw [hdt] at h; cases h
                  | some td =>
                    rw [hdt] at h; cases td with
                    | sort u =>
                      dsimp only at h; split at h
                      · rename_i hBu; injection h with hT; subst hT
                        exact .trans hD (.symm (.defeq (Nat.le_of_ble_eq_true hBu)
                          (ihDef _ _ _ _ hdt) hW))
                      · cases h
                    | _ => cases h

private theorem plt_lookupParamIdx_eq : ∀ (lps : List LkName) (nm : LkName),
    v2PiLookupParamIdx lps nm = lkLookupParamIdx lps nm
  | [], _ => rfl
  | a :: rest, nm => by
    unfold v2PiLookupParamIdx lkLookupParamIdx
    cases h : UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq a nm with
    | true =>
      have hEq := UnivV2All5ZeroHypIndSpec.v2All5ZeroHypNameEq_eq h; subst hEq; simp
    | false =>
      have hNe : a ≠ nm := fun hEq => by
        subst hEq
        have hRefl : ∀ n, UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq n n = true := by
          intro n; induction n with
          | anonymous => rfl
          | str _ _ ih => simp [UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq, ih]
          | num _ _ ih => simp [UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq, ih]
        rw [hRefl] at h; cases h
      simp [beq_eq_false_iff_ne.mpr hNe, plt_lookupParamIdx_eq rest nm]

private theorem plt_lkLevelToVLevel_eq (lps : List LkName) :
    ∀ l : LkLevel, v2PiLkLevelToVLevel lps l = lkLevelToVLevel lps l
  | .zero => rfl
  | .succ l => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, plt_lkLevelToVLevel_eq lps l]
  | .max a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, plt_lkLevelToVLevel_eq lps a,
      plt_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .imax a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, plt_lkLevelToVLevel_eq lps a,
      plt_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .param nm => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, plt_lookupParamIdx_eq lps nm]
  | .mvar _ => rfl

private theorem plt_lkLevelsToVLevels_eq (lps : List LkName) :
    ∀ ls : List LkLevel, v2PiLkLevelsToVLevels lps ls = lkLevelsToVLevels lps ls
  | [] => rfl
  | l :: rest => by
    simp only [v2PiLkLevelsToVLevels, lkLevelsToVLevels, plt_lkLevelToVLevel_eq lps l,
      plt_lkLevelsToVLevels_eq lps rest]
    cases lkLevelToVLevel lps l <;> cases lkLevelsToVLevels lps rest <;> rfl

private theorem plt_lookupBVar_pushLam {Δ : VLCtx} {ty' : VExpr}
    (h : ∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) :
    ∀ i < (Δ.pushLam none ty').entries.length, (Δ.pushLam none ty').lookupBVar i = some (.bvar i)
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, List.length_cons] at hi ⊢
    have hprev := h i (Nat.lt_of_succ_lt_succ hi)
    unfold VLCtx.lookupBVar at hprev; rw [hprev]; rfl

private theorem plt_lkExprToV2LitExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {e : LkExpr} {e' : V2LitExpr} {Δ : VLCtx},
      v2PiLitLkExprToV2LitExpr lps e = some e' →
      (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
      e'.toVExpr.ClosedN Δ.entries.length →
      TrExprS env lkenv lps Δ e e'.toVExpr
  | .bvar i, e', Δ, h, hbv, hcl => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h; subst h
    exact .bvar (hbv i hcl)
  | .sort l, e', Δ, h, _, _ => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h
    cases hl : v2PiLkLevelToVLevel lps l with
    | none => rw [hl] at h; cases h
    | some l' =>
      rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact .sort (plt_lkLevelToVLevel_eq lps l ▸ hl)
  | .const nm ls, e', Δ, h, _, _ => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h
    cases hls : v2PiLkLevelsToVLevels lps ls with
    | none => rw [hls] at h; cases h
    | some ls' =>
      rw [hls] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact .const (plt_lkLevelsToVLevels_eq lps ls ▸ hls)
  | .app f a, e', Δ, h, hbv, hcl => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h
    cases hf : v2PiLitLkExprToV2LitExpr lps f with
    | none => rw [hf] at h; cases h
    | some f' =>
      cases ha : v2PiLitLkExprToV2LitExpr lps a with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h; injection h with hEq; subst hEq
        exact .app (plt_lkExprToV2LitExpr_tr hf hbv hcl.1) (plt_lkExprToV2LitExpr_tr ha hbv hcl.2)
  | .lam _ d b _, e', Δ, h, hbv, hcl => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h
    cases hd : v2PiLitLkExprToV2LitExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLitLkExprToV2LitExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hEq; subst hEq
        exact .lam (plt_lkExprToV2LitExpr_tr hd hbv hcl.1)
          (plt_lkExprToV2LitExpr_tr hb (plt_lookupBVar_pushLam hbv) hcl.2)
  | .forallE _ d b _, e', Δ, h, hbv, hcl => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h
    cases hd : v2PiLitLkExprToV2LitExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLitLkExprToV2LitExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hEq; subst hEq
        exact .forallE (plt_lkExprToV2LitExpr_tr hd hbv hcl.1)
          (plt_lkExprToV2LitExpr_tr hb (plt_lookupBVar_pushLam hbv) hcl.2)
  | .lit (.natVal n), e', _, h, _, _ => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h; subst h; exact .lit
  | .lit (.strVal bs), e', _, h, _, _ => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h; subst h; exact .lit
  | .fvar _, _, _, h, _, _ | .mvar _, _, _, h, _, _ | .letE _ _ _ _ _, _, _, h, _, _
  | .mdata _ _, _, _, h, _, _ | .proj _ _ _, _, _, h, _, _ => by cases h

private theorem plt_namesNodup_nodup : ∀ {lps : List LkName}, v2PiNamesNodup lps = true → lps.Nodup
  | [], _ => .nil
  | a :: rest, h => by
    simp only [v2PiNamesNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, plt_namesNodup_nodup h.2⟩
    have hEq := h.1 a hm
    have hRefl : ∀ n, UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq n n = true := by
      intro n; induction n with
      | anonymous => rfl
      | str _ _ ih => simp [UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq, ih]
      | num _ _ ih => simp [UnivV2All5ZeroHypDom.v2All5ZeroHypNameEq, ih]
    rw [hRefl] at hEq; cases hEq

private theorem plt_isSafeDef_eq : ∀ {s : LkDefSafety}, v2PiIsSafeDef s = true → s = .safeDef
  | .safeDef, _ => rfl
  | .unsafeDef, h => by cases h
  | .partialDef, h => by cases h

public section

/-- Determinism of `v2PiLitLkExprToV2LitExpr` against `TrExprS` (including `.lit (.natVal n)` and
`.lit (.strVal bs)`!). -/
theorem v2PiLitLkExprToV2LitExpr_eq_trExprS {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {e : LkExpr} {e1 : V2LitExpr} {e2 : VExpr} {Δ : VLCtx},
      v2PiLitLkExprToV2LitExpr lps e = some e1 →
      TrExprS env lkenv lps Δ e e2 →
      (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
      (∀ i, Δ.entries.length ≤ i → Δ.lookupBVar i = none) →
      e1.toVExpr = e2
  | .bvar i, e1, e2, Δ, h1, h2, hbv, hNone => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h1; subst h1
    cases h2 with
    | bvar hl =>
      by_cases hi : i < Δ.entries.length
      · rw [hbv i hi] at hl; injection hl
      · rw [hNone i (Nat.le_of_not_lt hi)] at hl; cases hl
  | .sort l, e1, e2, Δ, h1, h2, _, _ => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h1
    cases hl : v2PiLkLevelToVLevel lps l with
    | none => rw [hl] at h1; cases h1
    | some l' =>
      rw [hl] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
      cases h2 with
      | sort hl2 =>
        rw [plt_lkLevelToVLevel_eq lps l] at hl; rw [hl] at hl2
        injection hl2 with hEq; simp [V2LitExpr.toVExpr, hEq]
  | .const nm ls, e1, e2, Δ, h1, h2, _, _ => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h1
    cases hls : v2PiLkLevelsToVLevels lps ls with
    | none => rw [hls] at h1; cases h1
    | some ls' =>
      rw [hls] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
      cases h2 with
      | const hls2 =>
        rw [plt_lkLevelsToVLevels_eq lps ls] at hls; rw [hls] at hls2
        injection hls2 with hEq; simp [V2LitExpr.toVExpr, hEq]
  | .app f a, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h1
    cases hf : v2PiLitLkExprToV2LitExpr lps f with
    | none => rw [hf] at h1; cases h1
    | some f' =>
      cases ha : v2PiLitLkExprToV2LitExpr lps a with
      | none => rw [hf, ha] at h1; cases h1
      | some a' =>
        rw [hf, ha] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | app hf2 ha2 =>
          simp only [V2LitExpr.toVExpr,
            v2PiLitLkExprToV2LitExpr_eq_trExprS hf hf2 hbv hNone,
            v2PiLitLkExprToV2LitExpr_eq_trExprS ha ha2 hbv hNone]
  | .lam _ d b _, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h1
    cases hd : v2PiLitLkExprToV2LitExpr lps d with
    | none => rw [hd] at h1; cases h1
    | some d' =>
      cases hb : v2PiLitLkExprToV2LitExpr lps b with
      | none => rw [hd, hb] at h1; cases h1
      | some b' =>
        rw [hd, hb] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | lam hd2 hb2 =>
          rename_i ty2 _
          have hNone' : ∀ i, (Δ.pushLam none ty2).entries.length ≤ i →
              (Δ.pushLam none ty2).lookupBVar i = none := by
            intro i hi; cases i with
            | zero => simp [VLCtx.pushLam] at hi
            | succ j =>
              simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, List.length_cons]
                at hi ⊢
              have hj := hNone j (Nat.le_of_succ_le_succ hi)
              unfold VLCtx.lookupBVar at hj; rw [hj]; rfl
          simp only [V2LitExpr.toVExpr,
            v2PiLitLkExprToV2LitExpr_eq_trExprS hd hd2 hbv hNone,
            v2PiLitLkExprToV2LitExpr_eq_trExprS hb hb2 (plt_lookupBVar_pushLam hbv) hNone']
  | .forallE _ d b _, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLitLkExprToV2LitExpr] at h1
    cases hd : v2PiLitLkExprToV2LitExpr lps d with
    | none => rw [hd] at h1; cases h1
    | some d' =>
      cases hb : v2PiLitLkExprToV2LitExpr lps b with
      | none => rw [hd, hb] at h1; cases h1
      | some b' =>
        rw [hd, hb] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | forallE hd2 hb2 =>
          rename_i ty2 _
          have hNone' : ∀ i, (Δ.pushLam none ty2).entries.length ≤ i →
              (Δ.pushLam none ty2).lookupBVar i = none := by
            intro i hi; cases i with
            | zero => simp [VLCtx.pushLam] at hi
            | succ j =>
              simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, List.length_cons]
                at hi ⊢
              have hj := hNone j (Nat.le_of_succ_le_succ hi)
              unfold VLCtx.lookupBVar at hj; rw [hj]; rfl
          simp only [V2LitExpr.toVExpr,
            v2PiLitLkExprToV2LitExpr_eq_trExprS hd hd2 hbv hNone,
            v2PiLitLkExprToV2LitExpr_eq_trExprS hb hb2 (plt_lookupBVar_pushLam hbv) hNone']
  | .lit (.natVal n), e1, e2, _, h1, h2, _, _ => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h1; subst h1
    cases h2; rfl
  | .lit (.strVal bs), e1, e2, _, h1, h2, _, _ => by
    simp only [v2PiLitLkExprToV2LitExpr, Option.some.injEq] at h1; subst h1
    cases h2; rfl
  | .fvar _, _, _, _, h1, _, _, _ | .mvar _, _, _, _, h1, _, _, _
  | .letE _ _ _ _ _, _, _, _, h1, _, _, _ | .mdata _ _, _, _, _, h1, _, _, _
  | .proj _ _ _, _, _, _, h1, _, _, _ => by cases h1

/-- Soundness of `v2PiLitCheckDeclAt` at ANY mode `allowExt`, valuation `val`, and fuel `fuel`. -/
theorem v2PiLitCheckDeclAt_sound {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {allowExt : Bool} {val : Nat → Nat} {fuel : Nat} {d : LkDecl}
    (hTab : v2PiLitSymTabInv tab budSub env)
    (hChk : v2PiLitCheckDeclAt tab allowExt val fuel d = true) :
    (∃ dv ty' val', d = .defnDecl dv ∧ dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams.Nodup ∧
      v2PiLitLkExprToV2LitExpr dv.toConstantVal.levelParams dv.toConstantVal.type = some ty' ∧
      v2PiLitLkExprToV2LitExpr dv.toConstantVal.levelParams dv.value = some val' ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.value val'.toVExpr ∧
      ty'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length val []
        val'.toVExpr ty'.toVExpr) ∨
    (∃ tv ty' val', d = .thmDecl tv ∧
      tv.toConstantVal.levelParams.Nodup ∧
      v2PiLitLkExprToV2LitExpr tv.toConstantVal.levelParams tv.toConstantVal.type = some ty' ∧
      v2PiLitLkExprToV2LitExpr tv.toConstantVal.levelParams tv.value = some val' ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.value val'.toVExpr ∧
      ty'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length val []
        val'.toVExpr ty'.toVExpr) := by
  have hEmpBv : ∀ i < VLCtx.empty.entries.length, VLCtx.empty.lookupBVar i = some (.bvar i) :=
    fun _ hi => nomatch hi
  have hClose : ∀ (lps : List LkName) (tyE valE : LkExpr),
      (match v2PiLitLkExprToV2LitExpr lps tyE, v2PiLitLkExprToV2LitExpr lps valE with
       | some ty', some val' =>
         let st := v2PiLitStep tab allowExt lps.length val fuel
         match st.1 [] ty', st.1 [] val' with
         | some (.sort u), some tyV =>
           Nat.ble (u.eval val) 8 &&
           if v2LitExprEq tyV ty' then true
           else
             match st.2.2 [] tyV ty' with
             | some (.sort uw) => Nat.ble (uw.eval val) 8
             | _ => false
         | _, _ => false
       | _, _ => false) = true →
      ∃ ty' val',
        v2PiLitLkExprToV2LitExpr lps tyE = some ty' ∧
        v2PiLitLkExprToV2LitExpr lps valE = some val' ∧
        TrExprS env lkenvC lps .empty tyE ty'.toVExpr ∧
        TrExprS env lkenvC lps .empty valE val'.toVExpr ∧
        ty'.toVExpr.WF lps.length 0 ∧ val'.toVExpr.WF lps.length 0 ∧
        ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
        HasTypeB (fun k => k ≤ 8) budSub env lps.length val [] val'.toVExpr ty'.toVExpr := by
    intro lps tyE valE h
    cases hTy : v2PiLitLkExprToV2LitExpr lps tyE with
    | none => rw [hTy] at h; cases h
    | some ty' =>
      cases hVal : v2PiLitLkExprToV2LitExpr lps valE with
      | none => rw [hTy, hVal] at h; cases h
      | some val' =>
        rw [hTy, hVal] at h; dsimp only at h
        cases hIT : (v2PiLitStep tab allowExt lps.length val fuel).1 [] ty' with
        | none => rw [hIT] at h; cases h
        | some sT =>
          cases sT with
          | sort u =>
            cases hIV : (v2PiLitStep tab allowExt lps.length val fuel).1 [] val' with
            | none => rw [hIT, hIV] at h; cases h
            | some tyV =>
              rw [hIT, hIV] at h; simp only [Bool.and_eq_true] at h
              obtain ⟨hInf, _, hDef⟩ := plt_step_sound hTab allowExt lps.length val fuel
              obtain ⟨_, hwfT, hhcT⟩ := hInf [] ty' (.sort u) hIT
              obtain ⟨htV, hwfV, hhcV⟩ := hInf [] val' tyV hIV
              have hHT : HasTypeB (fun k => k ≤ 8) budSub env lps.length val []
                  val'.toVExpr ty'.toVExpr := by
                by_cases he : v2LitExprEq tyV ty' = true
                · exact (plt_litExprEq_eq he) ▸ htV
                · rw [ite_eq_right he] at h
                  cases hD : (v2PiLitStep tab allowExt lps.length val fuel).2.2 [] tyV ty' with
                  | none => rw [hD] at h; cases h.2
                  | some sD =>
                    rw [hD] at h; cases sD with
                    | sort uw =>
                      exact .defeq (Nat.le_of_ble_eq_true h.2) (hDef [] tyV ty' (.sort uw) hD) htV
                    | _ => cases h.2
              exact ⟨ty', val', rfl, rfl, plt_lkExprToV2LitExpr_tr hTy hEmpBv hwfT.2,
                plt_lkExprToV2LitExpr_tr hVal hEmpBv hwfV.2, hwfT, hwfV, hhcT, hhcV, hHT⟩
          | _ => rw [hIT] at h; cases h
  cases d with
  | defnDecl dv =>
    unfold v2PiLitCheckDeclAt at hChk; dsimp only at hChk
    have ⟨hA, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    have ⟨hSf, hNdB⟩ := Bool.and_eq_true_iff.mp hA
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose dv.toConstantVal.levelParams dv.toConstantVal.type dv.value hBody
    exact Or.inl ⟨dv, ty', val', rfl, plt_isSafeDef_eq hSf, plt_namesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | thmDecl tv =>
    unfold v2PiLitCheckDeclAt at hChk; dsimp only at hChk
    have ⟨hNdB, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose tv.toConstantVal.levelParams tv.toConstantVal.type tv.value hBody
    exact Or.inr ⟨tv, ty', val', rfl, plt_namesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | _ => cases hChk

/-- Primary soundness of `v2PiLitCheckDecl`: delivers `HasTypeB` at `v2PiVal lps.length` AND (when
`lps.isEmpty || v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel d = true`) ALSO at
`v2PiVal0`! -/
theorem v2PiLitCheckDecl_sound {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {d : LkDecl}
    (hTab : v2PiLitSymTabInv tab budSub env) (hChk : v2PiLitCheckDecl tab d = true) :
    (∃ dv ty' val', d = .defnDecl dv ∧ dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams.Nodup ∧
      v2PiLitLkExprToV2LitExpr dv.toConstantVal.levelParams dv.toConstantVal.type = some ty' ∧
      v2PiLitLkExprToV2LitExpr dv.toConstantVal.levelParams dv.value = some val' ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.value val'.toVExpr ∧
      ty'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length
        (v2PiVal dv.toConstantVal.levelParams.length) [] val'.toVExpr ty'.toVExpr ∧
      ((dv.toConstantVal.levelParams.isEmpty ||
          v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel d) = true →
        HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length v2PiVal0 []
          val'.toVExpr ty'.toVExpr)) ∨
    (∃ tv ty' val', d = .thmDecl tv ∧
      tv.toConstantVal.levelParams.Nodup ∧
      v2PiLitLkExprToV2LitExpr tv.toConstantVal.levelParams tv.toConstantVal.type = some ty' ∧
      v2PiLitLkExprToV2LitExpr tv.toConstantVal.levelParams tv.value = some val' ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.value val'.toVExpr ∧
      ty'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length
        (v2PiVal tv.toConstantVal.levelParams.length) [] val'.toVExpr ty'.toVExpr ∧
      ((tv.toConstantVal.levelParams.isEmpty ||
          v2PiLitCheckDeclAt tab true v2PiVal0 v2PiLitDefaultFuel d) = true →
        HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length v2PiVal0 []
          val'.toVExpr ty'.toVExpr)) := by
  cases hd : d with
  | defnDecl dv =>
    rw [hd] at hChk; unfold v2PiLitCheckDecl at hChk; dsimp only at hChk
    have hAt : ∃ ae fl, v2PiLitCheckDeclAt tab ae (v2PiVal dv.toConstantVal.levelParams.length) fl
        (.defnDecl dv) = true := by
      rcases Bool.or_eq_true_iff.mp hChk with h1 | h2
      · exact ⟨false, v2PiDefaultFuel, h1⟩
      · exact ⟨true, v2PiLitDefaultFuel, h2⟩
    obtain ⟨ae, fl, hChkFl⟩ := hAt
    rcases v2PiLitCheckDeclAt_sound (lkenvC := lkenvC) hTab hChkFl with
      ⟨dv', ty', val', hEq, hSf, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1⟩ |
      ⟨_, _, _, hEq, _⟩
    · injection hEq with hEq; subst hEq
      refine Or.inl ⟨dv, ty', val', rfl, hSf, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT,
        hHcV, hHT1, fun h0 => ?_⟩
      rcases Bool.or_eq_true_iff.mp h0 with hEmp | hChk0
      · cases hlps : dv.toConstantVal.levelParams with
        | cons _ _ => rw [hlps] at hEmp; cases hEmp
        | nil =>
          have hValEq : v2PiVal 0 = v2PiVal0 := by funext i; rfl
          simpa only [hlps, List.length_nil, hValEq] using hHT1
      · rcases v2PiLitCheckDeclAt_sound (lkenvC := lkenvC) hTab hChk0 with
          ⟨dv2, ty2, val2, hEq2, _, _, hTyO2, hValO2, _, _, _, _, _, _, hHT0⟩ |
          ⟨_, _, _, hEq2, _⟩
        · injection hEq2 with hEq2; subst hEq2
          rw [hTyO] at hTyO2; injection hTyO2 with hTyEq; subst hTyEq
          rw [hValO] at hValO2; injection hValO2 with hValEq; subst hValEq
          exact hHT0
        · cases hEq2
    · cases hEq
  | thmDecl tv =>
    rw [hd] at hChk; unfold v2PiLitCheckDecl at hChk; dsimp only at hChk
    have hAt : ∃ ae fl, v2PiLitCheckDeclAt tab ae (v2PiVal tv.toConstantVal.levelParams.length) fl
        (.thmDecl tv) = true := by
      rcases Bool.or_eq_true_iff.mp hChk with h1 | h2
      · exact ⟨false, v2PiDefaultFuel, h1⟩
      · exact ⟨true, v2PiLitDefaultFuel, h2⟩
    obtain ⟨ae, fl, hChkFl⟩ := hAt
    rcases v2PiLitCheckDeclAt_sound (lkenvC := lkenvC) hTab hChkFl with
      ⟨_, _, _, hEq, _⟩ |
      ⟨tv', ty', val', hEq, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1⟩
    · cases hEq
    · injection hEq with hEq; subst hEq
      refine Or.inr ⟨tv, ty', val', rfl, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV,
        hHT1, fun h0 => ?_⟩
      rcases Bool.or_eq_true_iff.mp h0 with hEmp | hChk0
      · cases hlps : tv.toConstantVal.levelParams with
        | cons _ _ => rw [hlps] at hEmp; cases hEmp
        | nil =>
          have hValEq : v2PiVal 0 = v2PiVal0 := by funext i; rfl
          simpa only [hlps, List.length_nil, hValEq] using hHT1
      · rcases v2PiLitCheckDeclAt_sound (lkenvC := lkenvC) hTab hChk0 with
          ⟨_, _, _, hEq2, _⟩ |
          ⟨tv2, ty2, val2, hEq2, _, hTyO2, hValO2, _, _, _, _, _, _, hHT0⟩
        · cases hEq2
        · injection hEq2 with hEq2; subst hEq2
          rw [hTyO] at hTyO2; injection hTyO2 with hTyEq; subst hTyEq
          rw [hValO] at hValO2; injection hValO2 with hValEq; subst hValEq
          exact hHT0
  | axDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
    rw [hd] at hChk; cases hChk

end

/-! ## 4. Algebraic Helpers for MR 222 Embedding & `#assert_std3` -/

public section

theorem v2LitExpr_liftN_ofVExpr : ∀ (e : VExpr) (d c : Nat),
    (v2LitExprOfVExpr e).liftN d c = v2LitExprOfVExpr (e.liftN d c)
  | .bvar i, d, c => by
    unfold v2LitExprOfVExpr V2LitExpr.liftN VExpr.liftN
    by_cases h : c ≤ i <;> simp [h]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, d, c => by
    simp [v2LitExprOfVExpr, V2LitExpr.liftN, VExpr.liftN, v2LitExpr_liftN_ofVExpr f,
      v2LitExpr_liftN_ofVExpr a]
  | .lam ty b, d, c => by
    simp [v2LitExprOfVExpr, V2LitExpr.liftN, VExpr.liftN, v2LitExpr_liftN_ofVExpr ty,
      v2LitExpr_liftN_ofVExpr b]
  | .forallE ty b, d, c => by
    simp [v2LitExprOfVExpr, V2LitExpr.liftN, VExpr.liftN, v2LitExpr_liftN_ofVExpr ty,
      v2LitExpr_liftN_ofVExpr b]

theorem v2LitExpr_inst_ofVExpr : ∀ (e a : VExpr) (k : Nat),
    (v2LitExprOfVExpr e).inst (v2LitExprOfVExpr a) k = v2LitExprOfVExpr (e.inst a k)
  | .bvar i, a, k => by
    unfold V2LitExpr.inst VExpr.inst
    by_cases h1 : i < k
    · simp [h1, v2LitExprOfVExpr]
    · by_cases h2 : i = k
      · simp [h2, v2LitExprOfVExpr, v2LitExpr_liftN_ofVExpr]
      · simp [h1, h2, v2LitExprOfVExpr]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp [v2LitExprOfVExpr, V2LitExpr.inst, VExpr.inst, v2LitExpr_inst_ofVExpr f,
      v2LitExpr_inst_ofVExpr x]
  | .lam ty b, a, k => by
    simp [v2LitExprOfVExpr, V2LitExpr.inst, VExpr.inst, v2LitExpr_inst_ofVExpr ty,
      v2LitExpr_inst_ofVExpr b]
  | .forallE ty b, a, k => by
    simp [v2LitExprOfVExpr, V2LitExpr.inst, VExpr.inst, v2LitExpr_inst_ofVExpr ty,
      v2LitExpr_inst_ofVExpr b]

theorem v2LitExpr_instL_ofVExpr : ∀ (e : VExpr) (ls : List VLevel),
    (v2LitExprOfVExpr e).instL ls = v2LitExprOfVExpr (e.instL ls)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ls => by
    simp [v2LitExprOfVExpr, V2LitExpr.instL, VExpr.instL, v2LitExpr_instL_ofVExpr f,
      v2LitExpr_instL_ofVExpr a]
  | .lam ty b, ls => by
    simp [v2LitExprOfVExpr, V2LitExpr.instL, VExpr.instL, v2LitExpr_instL_ofVExpr ty,
      v2LitExpr_instL_ofVExpr b]
  | .forallE ty b, ls => by
    simp [v2LitExprOfVExpr, V2LitExpr.instL, VExpr.instL, v2LitExpr_instL_ofVExpr ty,
      v2LitExpr_instL_ofVExpr b]

theorem v2LitExprEq_ofVExpr : ∀ (a b : VExpr),
    v2LitExprEq (v2LitExprOfVExpr a) (v2LitExprOfVExpr b) = v2PiVExprEq a b
  | .bvar _, .bvar _ | .sort _, .sort _ | .const _ _, .const _ _ => rfl
  | .app f1 a1, .app f2 a2 => by
    simp [v2LitExprOfVExpr, v2LitExprEq, v2PiVExprEq, v2LitExprEq_ofVExpr f1 f2,
      v2LitExprEq_ofVExpr a1 a2]
  | .lam d1 b1, .lam d2 b2 => by
    simp [v2LitExprOfVExpr, v2LitExprEq, v2PiVExprEq, v2LitExprEq_ofVExpr d1 d2,
      v2LitExprEq_ofVExpr b1 b2]
  | .forallE d1 b1, .forallE d2 b2 => by
    simp [v2LitExprOfVExpr, v2LitExprEq, v2PiVExprEq, v2LitExprEq_ofVExpr d1 d2,
      v2LitExprEq_ofVExpr b1 b2]
  | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .app _ _ | .bvar _, .lam _ _
  | .bvar _, .forallE _ _ | .sort _, .bvar _ | .sort _, .const _ _ | .sort _, .app _ _
  | .sort _, .lam _ _ | .sort _, .forallE _ _ | .const _ _, .bvar _ | .const _ _, .sort _
  | .const _ _, .app _ _ | .const _ _, .lam _ _ | .const _ _, .forallE _ _
  | .app _ _, .bvar _ | .app _ _, .sort _ | .app _ _, .const _ _ | .app _ _, .lam _ _
  | .app _ _, .forallE _ _ | .lam _ _, .bvar _ | .lam _ _, .sort _ | .lam _ _, .const _ _
  | .lam _ _, .app _ _ | .lam _ _, .forallE _ _ | .forallE _ _, .bvar _ | .forallE _ _, .sort _
  | .forallE _ _, .const _ _ | .forallE _ _, .app _ _ | .forallE _ _, .lam _ _ => rfl

theorem v2PiLitLkExpr_of_pi (lps : List LkName) : ∀ {e : LkExpr} {e' : VExpr},
    v2PiLkExprToVExpr lps e = some e' →
    v2PiLitLkExprToV2LitExpr lps e = some (v2LitExprOfVExpr e')
  | .bvar _, _, h => by simp [v2PiLkExprToVExpr] at h; subst h; rfl
  | .sort l, _, h => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hl : v2PiLkLevelToVLevel lps l with
    | none => rw [hl] at h; cases h
    | some l' =>
      rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp [v2PiLitLkExprToV2LitExpr, hl, v2LitExprOfVExpr]
  | .const nm ls, _, h => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hls : v2PiLkLevelsToVLevels lps ls with
    | none => rw [hls] at h; cases h
    | some ls' =>
      rw [hls] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp [v2PiLitLkExprToV2LitExpr, hls, v2LitExprOfVExpr]
  | .app f a, _, h => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hf : v2PiLkExprToVExpr lps f with
    | none => rw [hf] at h; cases h
    | some f' =>
      cases ha : v2PiLkExprToVExpr lps a with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h; injection h with hEq; subst hEq
        simp [v2PiLitLkExprToV2LitExpr, v2PiLitLkExpr_of_pi lps hf, v2PiLitLkExpr_of_pi lps ha,
          v2LitExprOfVExpr]
  | .lam _ d b _, _, h => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hEq; subst hEq
        simp [v2PiLitLkExprToV2LitExpr, v2PiLitLkExpr_of_pi lps hd, v2PiLitLkExpr_of_pi lps hb,
          v2LitExprOfVExpr]
  | .forallE _ d b _, _, h => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hEq; subst hEq
        simp [v2PiLitLkExprToV2LitExpr, v2PiLitLkExpr_of_pi lps hd, v2PiLitLkExpr_of_pi lps hb,
          v2LitExprOfVExpr]
  | .fvar _, _, h | .mvar _, _, h | .letE _ _ _ _ _, _, h | .lit _, _, h
  | .mdata _ _, _, h | .proj _ _ _, _, h => by cases h

end

#assert_std3 V2LitExpr
#assert_std3 V2LitExpr.toVExpr
#assert_std3 v2LitExprOfVExpr
#assert_std3 V2LitExpr.liftN
#assert_std3 V2LitExpr.inst
#assert_std3 V2LitExpr.instL
#assert_std3 v2LitBytesEq
#assert_std3 v2LitExprEq
#assert_std3 V2PiLitSymTab
#assert_std3 v2PiLitEmbedTab
#assert_std3 v2PiVal0
#assert_std3 v2PiLitSymTabInv
#assert_std3 v2PiLitLkExprToV2LitExpr
#assert_std3 v2PiLitLookup
#assert_std3 v2LitHasConstInTab
#assert_std3 v2LitHasDefInTab
#assert_std3 v2LitHasNatTab
#assert_std3 v2LitHasStrTab
#assert_std3 v2LitHasNativeBinWpDepsTab
#assert_std3 v2LitLevelNorm
#assert_std3 v2LitVLevelEquivB
#assert_std3 v2PiLitLevelsOkAt
#assert_std3 v2PiLitStep
#assert_std3 v2PiLitDefaultFuel
#assert_std3 v2PiLitCheckDeclAt
#assert_std3 v2PiLitCheckDecl
#assert_std3 v2PiLitIndEntries
#assert_std3 v2PiLitDeclEntries
#assert_std3 v2Lit_trNatLit_hasTypeB
#assert_std3 v2Lit_trStrLit_hasTypeB
#assert_std3 v2LitExprOfVExpr_toVExpr
#assert_std3 v2LitHasNatTab_props
#assert_std3 v2LitHasStrTab_props
#assert_std3 v2LitHasNativeBinWpDepsTab_props
#assert_std3 v2PiLitLkExprToV2LitExpr_eq_trExprS
#assert_std3 v2PiLitCheckDeclAt_sound
#assert_std3 v2PiLitCheckDecl_sound
#assert_std3 v2LitExpr_liftN_ofVExpr
#assert_std3 v2LitExpr_inst_ofVExpr
#assert_std3 v2LitExpr_instL_ofVExpr
#assert_std3 v2LitExprEq_ofVExpr
#assert_std3 v2PiLitLkExpr_of_pi

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
