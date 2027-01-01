/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 1:
  Decidable Domain, Shadow-`LkEnv` Canonicalization, & Concrete `.lksf` Witnesses
  (`SingleFile/UnivV2MultiIndQuotDom`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Decidable Multi-Inductive + Accepted `Eq.{u}` / `.quotDecl` Domain
   (`v2MiqIsCanonEqDecl`, `v2MiqIsCanonNatDecl`, `v2MiqIsCanonStringDecl`,
   `v2MiqIsCanonByteArrayDecl`, `v2MiqExtraIndDecl`, `v2MiqIndDecl`, `v2MiqPhase2Stream`,
   `v2MiqStream`, `lkSfV2SingleFileStd3NoMDataMultiIndQuotDom`):**
   strictly generalizes `lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom` to cover:
   - 100% of malformed `.lksf` streams,
   - empty `[]`,
   - ALL bound-8 non-inductive streams (`ds.all tcBound8NonIndDecl = true`),
   - ALL mixed streams `nonIndPrefix ++ indQuotSuffix` where `nonIndPrefix` is ANY bound-8
     non-inductive stream and `indQuotSuffix` is ANY finite sequence of:
     - arbitrarily many verified inductives from `v2All5ZeroHypIndDecl` (the infinite zero-param
       `.sort u` family + `And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`),
     - canonical `Eq.{u}` (`v2MiqIsCanonEqDecl`, enabling genuine `rc = 0` `.quotDecl` acceptance!),
     - canonical `Nat`, `String`, and `ByteArray` (enabling the exact 5-inductive core
       `[False, Nat, String, ByteArray, Eq.{u}]` of `bs_kissat`, with `String`/`ByteArray` gated
       on prior canonical `Nat` via `hasNat`),
     - `.quotDecl` (BOTH genuine `rc = 0` acceptance after canonical `Eq.{u}`, idempotent repeat
       `.quotDecl`, AND safe `rc ≠ 0` rejection when canonical `Eq.{u}` is absent!),
     - safely rejected `.opaqueDecl` and `.mutualDefnDecl`.
2. **Shadow-`LkEnv` Equivalence & Multi-Step Canonicalization (`v2MiqLkEnvRel`, `v2MiqNatInv`,
   `v2Miq_indStep_canonicalize`, `v2Miq_quotStep_canonicalize`):**
   tracks the exact invariant relating the real in-memory `LkEnv` (`lkenv`, whose `.recInfo`
   entries have `.lksf` wire-decoded `largeElim = false` small-elim recursor types under Regime C)
   and the canonical large-elim `LkEnv` (`lkenvC`, satisfying `TrEnvCastB (fun k => k ≤ 8)` with
   arbitrary accumulated `oc`), preserving `WFStd3CastB`, `TrEnvCastB`, `v2MiqLkEnvRel`,
   `EnvFreshAligned`, `env.LE`, `LkEnvContainsDecl ∧ VEnvContainsDecl`, and `v2MiqNatInv` across
   ARBITRARILY MANY inductives AND accepted/idempotent `.quotDecl` steps!
3. **Concrete Multi-Inductive + Accepted `.quotDecl` `.lksf` Byte Streams & Decode/Domain Proofs:**
   7 concrete streams: `[Eq.{u}, .quotDecl]`, `[idProp, idPropThm, Eq.{u}, .quotDecl]`,
   `[False, MyNat, MyList.{u}, Eq.{u}, .quotDecl]`,
   `[False, Nat, String, ByteArray, Eq.{u}]`,
   `[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]`,
   `[idProp, idPropThm, MyNat, MyList.{u}]`, and `[.quotDecl]` (no `Eq`, safely rejected)!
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
    throwError "SingleFile.UnivV2MultiIndQuotDom leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom

open LeanQbe.T.Native
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkEnvAddQuotPure lkQuotCheckEqTypePure lkQuotVal lkQuotMkVal lkQuotLiftVal
  lkQuotIndVal)
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
  LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open KernelV2 ConcreteWitnesses
open UnivDecodeSpec
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB lkEnvAddQuotPure_sound_trEnvCastB)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage2CheckOk
  v2Stage3CheckOk v2Stage6DeclOk v2Ind_extract_sound_all_regimes)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvAddQuotPure_quotInit_true vEnvContainsDecl_quot_of_quotInit
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv)
open UnivV2TcTriadCloseWalk (tcBound8NonIndDecl)
open UnivV2IndObsPolyPropTop (v2PolyPropEqLkIt)
open UnivV2IndObsDriverWit (v2IndObsIdPropDecl v2IndObsIdPropThmDecl)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec

/-! ## 1. Decidable Multi-Inductive + Accepted `Eq.{u}` / `.quotDecl` Stream Domain -/

public section

/-- Canonical wire-decoded `Eq.{u}` (`bs_kissat` / `v2PolyPropEqLkIt` shape with `.lksf` flags
`false`, binder info `.default`). -/
@[expose] def v2MiqEqIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let nm := lkStrName1 "Eq"
  let eqC := LkExpr.const nm [lu]
  { name := nm
  , type := .forallE (lkStrName1 "α") (.sort lu)
      (.forallE (lkStrName1 "a") (.bvar 0)
        (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
  , ctors :=
      [{ name := lkStrName2 "Eq" "refl"
       , type := .forallE (lkStrName1 "α") (.sort lu)
           (.forallE (lkStrName1 "a") (.bvar 0)
             (.app (.app (.app eqC (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default }] }

@[expose] def v2MiqEqDecl : LkDecl := .inductDecl [lkStrName1 "u"] 2 [v2MiqEqIt] false

/-- Canonical wire-decoded `Nat : Type` (`Nat.zero`, `Nat.succ`, `.lksf` flags `false`). -/
@[expose] def v2MiqNatIt : LkInductiveType :=
  let nm := lkStrName1 "Nat"
  { name := nm, type := .sort (.succ .zero)
  , ctors :=
      [ { name := lkStrName2 "Nat" "zero", type := .const nm [] }
      , { name := lkStrName2 "Nat" "succ"
        , type := .forallE (lkStrName1 "a") (.const nm []) (.const nm []) .default } ] }

@[expose] def v2MiqNatDecl : LkDecl := .inductDecl [] 0 [v2MiqNatIt] false

/-- Canonical wire-decoded `String : Type` (`String.mk : Nat → String`, `.lksf` flags `false`). -/
@[expose] def v2MiqStringIt : LkInductiveType :=
  let nm := lkStrName1 "String"
  { name := nm, type := .sort (.succ .zero)
  , ctors :=
      [{ name := lkStrName2 "String" "mk"
       , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") []) (.const nm [])
           .default }] }

@[expose] def v2MiqStringDecl : LkDecl := .inductDecl [] 0 [v2MiqStringIt] false

/-- Canonical wire-decoded `ByteArray : Type` (`ByteArray.mk : Nat → ByteArray`, `.lksf` flags
`false`). -/
@[expose] def v2MiqByteArrayIt : LkInductiveType :=
  let nm := lkStrName1 "ByteArray"
  { name := nm, type := .sort (.succ .zero)
  , ctors :=
      [{ name := lkStrName2 "ByteArray" "mk"
       , type := .forallE (lkStrName1 "a") (.const (lkStrName1 "Nat") []) (.const nm [])
           .default }] }

@[expose] def v2MiqByteArrayDecl : LkDecl := .inductDecl [] 0 [v2MiqByteArrayIt] false

/-- Decidable check for canonical `Eq.{u}` with `.lksf` wire flags `false` (accepting any binder
names and binder infos on `Eq` and `Eq.refl`, matching both `v2MiqEqDecl` and wire-decoded
`v2PolyPropEqLkIt`). -/
@[expose] def v2MiqIsCanonEqDecl : LkDecl → Bool
  | .inductDecl [u] 2 [it] false =>
    v2All5ZeroHypNameEq it.name (lkStrName1 "Eq") &&
    !it.isImpredicative && !it.isK && !it.hasProjections && !it.hasEta && !it.hasLargeElim &&
    (match it.type with
     | .forallE _ (.sort (.param u0))
         (.forallE _ (.bvar 0) (.forallE _ (.bvar 1) (.sort .zero) _) _) _ =>
       v2All5ZeroHypNameEq u0 u
     | _ => false) &&
    (match it.ctors with
     | [c] =>
       v2All5ZeroHypNameEq c.name (lkStrName2 "Eq" "refl") &&
       (match c.type with
        | .forallE _ (.sort (.param u1))
            (.forallE _ (.bvar 0)
              (.app (.app (.app (.const eqNm [.param u2]) (.bvar 1)) (.bvar 0)) (.bvar 0)) _) _ =>
          v2All5ZeroHypNameEq eqNm (lkStrName1 "Eq") &&
          v2All5ZeroHypNameEq u1 u && v2All5ZeroHypNameEq u2 u
        | _ => false)
     | _ => false)
  | _ => false

/-- Decidable check for canonical `Nat` (`Nat.zero : Nat`, `Nat.succ : Nat → Nat`, wire flags
`false`). -/
@[expose] def v2MiqIsCanonNatDecl : LkDecl → Bool
  | .inductDecl [] 0 [it] false =>
    v2All5ZeroHypNameEq it.name (lkStrName1 "Nat") &&
    v2All5ZeroHypExprEq it.type (.sort (.succ .zero)) &&
    !it.isImpredicative && !it.isK && !it.hasProjections && !it.hasEta && !it.hasLargeElim &&
    (match it.ctors with
     | [c0, c1] =>
       v2All5ZeroHypNameEq c0.name (lkStrName2 "Nat" "zero") &&
       v2All5ZeroHypExprEq c0.type (.const (lkStrName1 "Nat") []) &&
       v2All5ZeroHypNameEq c1.name (lkStrName2 "Nat" "succ") &&
       (match c1.type with
        | .forallE _ d b _ =>
          v2All5ZeroHypExprEq d (.const (lkStrName1 "Nat") []) &&
          v2All5ZeroHypExprEq b (.const (lkStrName1 "Nat") [])
        | _ => false)
     | _ => false)
  | _ => false

/-- Decidable check for canonical `String` (`String.mk : Nat → String`, wire flags `false`). -/
@[expose] def v2MiqIsCanonStringDecl : LkDecl → Bool
  | .inductDecl [] 0 [it] false =>
    v2All5ZeroHypNameEq it.name (lkStrName1 "String") &&
    v2All5ZeroHypExprEq it.type (.sort (.succ .zero)) &&
    !it.isImpredicative && !it.isK && !it.hasProjections && !it.hasEta && !it.hasLargeElim &&
    (match it.ctors with
     | [c0] =>
       v2All5ZeroHypNameEq c0.name (lkStrName2 "String" "mk") &&
       (match c0.type with
        | .forallE _ d b _ =>
          v2All5ZeroHypExprEq d (.const (lkStrName1 "Nat") []) &&
          v2All5ZeroHypExprEq b (.const (lkStrName1 "String") [])
        | _ => false)
     | _ => false)
  | _ => false

/-- Decidable check for canonical `ByteArray` (`ByteArray.mk : Nat → ByteArray`, wire flags
`false`). -/
@[expose] def v2MiqIsCanonByteArrayDecl : LkDecl → Bool
  | .inductDecl [] 0 [it] false =>
    v2All5ZeroHypNameEq it.name (lkStrName1 "ByteArray") &&
    v2All5ZeroHypExprEq it.type (.sort (.succ .zero)) &&
    !it.isImpredicative && !it.isK && !it.hasProjections && !it.hasEta && !it.hasLargeElim &&
    (match it.ctors with
     | [c0] =>
       v2All5ZeroHypNameEq c0.name (lkStrName2 "ByteArray" "mk") &&
       (match c0.type with
        | .forallE _ d b _ =>
          v2All5ZeroHypExprEq d (.const (lkStrName1 "Nat") []) &&
          v2All5ZeroHypExprEq b (.const (lkStrName1 "ByteArray") [])
        | _ => false)
     | _ => false)
  | _ => false

/-- Decidable check whether `d` declares `Eq.refl` (only `Eq.{u}` itself should declare it). -/
@[expose] def v2MiqDeclDeclaresEqRefl : LkDecl → Bool
  | .axDecl av => v2All5ZeroHypNameEq av.toConstantVal.name (lkStrName2 "Eq" "refl")
  | .defnDecl dv => v2All5ZeroHypNameEq dv.toConstantVal.name (lkStrName2 "Eq" "refl")
  | .thmDecl tv => v2All5ZeroHypNameEq tv.toConstantVal.name (lkStrName2 "Eq" "refl")
  | .opaqueDecl ov => v2All5ZeroHypNameEq ov.toConstantVal.name (lkStrName2 "Eq" "refl")
  | .quotDecl => false
  | .mutualDefnDecl dvs =>
    dvs.any fun dv => v2All5ZeroHypNameEq dv.toConstantVal.name (lkStrName2 "Eq" "refl")
  | .inductDecl _ _ tys _ =>
    tys.any fun it =>
      v2All5ZeroHypNameEq it.name (lkStrName2 "Eq" "refl") ||
      v2All5ZeroHypNameEq (.str it.name "rec".toUTF8.toList) (lkStrName2 "Eq" "refl") ||
      it.ctors.any fun c => v2All5ZeroHypNameEq c.name (lkStrName2 "Eq" "refl")

/-- Decidable check for the 4 extra canonical inductives (`Eq.{u}` when `Eq.refl` was not yet
declared, `Nat`, and — once `Nat` is declared — `String`, `ByteArray`). -/
@[expose] def v2MiqExtraIndDecl (hasNat hasEqRefl : Bool) (d : LkDecl) : Bool :=
  (!hasEqRefl && v2MiqIsCanonEqDecl d) || v2MiqIsCanonNatDecl d ||
  (hasNat && (v2MiqIsCanonStringDecl d || v2MiqIsCanonByteArrayDecl d))

/-- Decidable Phase-2 zero-hyp inductive predicate covering ALL of `v2All5ZeroHypIndDecl` PLUS
canonical `Eq.{u}`, `Nat`, and (once `Nat` is declared) `String` & `ByteArray`. -/
@[expose] def v2MiqIndDecl (hasNat hasEqRefl : Bool) (d : LkDecl) : Bool :=
  v2All5ZeroHypIndDecl d || v2MiqExtraIndDecl hasNat hasEqRefl d

/-- Decidable Phase-2 multi-inductive + quotient suffix predicate: accepts ANY finite sequence of
`v2MiqIndDecl`, `.quotDecl` (accepted when canonical `Eq` is present, idempotent if repeated,
safely rejected if `Eq` is absent), and safely rejected `.opaqueDecl` / `.mutualDefnDecl`. -/
@[expose] def v2MiqPhase2Stream (hasNat hasEqRefl : Bool) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ =>
      v2MiqIndDecl hasNat hasEqRefl d &&
      v2MiqPhase2Stream (hasNat || v2MiqIsCanonNatDecl d)
        (hasEqRefl || v2MiqDeclDeclaresEqRefl d) rest
    | .quotDecl | .opaqueDecl _ | .mutualDefnDecl _ =>
      v2MiqPhase2Stream hasNat hasEqRefl rest
    | _ => false

/-- Auxiliary Phase-1 → Phase-2 stream predicate tracking whether `"Eq.refl"` was declared in
`nonIndPrefix`. -/
@[expose] def v2MiqStreamAux (hasEqRefl : Bool) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ => v2MiqPhase2Stream false hasEqRefl (d :: rest)
    | _ => tcBound8NonIndDecl d &&
        v2MiqStreamAux (hasEqRefl || v2MiqDeclDeclaresEqRefl d) rest

/-- Decidable unified multi-inductive + quotient stream predicate accepting:
1. empty `[]`,
2. ALL bound-8 non-inductive streams (`ds.all tcBound8NonIndDecl = true`), AND
3. ALL mixed streams `nonIndPrefix ++ indQuotSuffix` where `nonIndPrefix` satisfies
   `tcBound8NonIndDecl` and `indQuotSuffix` satisfies `v2MiqPhase2Stream false`! -/
@[expose] def v2MiqStream (ds : List LkDecl) : Bool := v2MiqStreamAux false ds

/-- Decidable 1-input `.mdata`-free zero-hypothesis multi-inductive + accepted `.quotDecl`
domain covering 100% of malformed `.lksf` streams, empty `[]`, ALL bound-8 non-inductive streams,
and ALL mixed streams `nonIndPrefix ++ indQuotSuffix` over `v2MiqStream`! -/
@[expose] def lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2MiqStream ds

theorem lkSfV2SingleFileStd3NoMDataMultiIndQuotDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataMultiIndQuotDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds → v2MiqStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataMultiIndQuotDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

theorem v2MiqPhase2Stream_of_all_tail {hasNat hasEqRefl : Bool} {ds : List LkDecl}
    (h : ds.all v2All5ZeroHypTailDecl = true) :
    v2MiqPhase2Stream hasNat hasEqRefl ds = true := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hd : d with
    | quotDecl | opaqueDecl _ | mutualDefnDecl _ => exact ih h.2
    | axDecl _ | defnDecl _ | thmDecl _ | inductDecl _ _ _ _ => rw [hd] at h; cases h.1

theorem v2All5ZeroHypStream_to_miqAux {hasEqRefl : Bool} {ds : List LkDecl}
    (h : v2All5ZeroHypStream ds = true) : v2MiqStreamAux hasEqRefl ds = true := by
  induction ds generalizing hasEqRefl with
  | nil => rfl
  | cons d rest ih =>
    cases hd : d with
    | inductDecl lps np tys iu =>
      rw [hd] at h; simp only [v2All5ZeroHypStream, Bool.and_eq_true] at h
      simp only [v2MiqStreamAux, v2MiqPhase2Stream, v2MiqIndDecl, h.1, Bool.true_or, Bool.true_and]
      exact v2MiqPhase2Stream_of_all_tail h.2
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2All5ZeroHypStream, Bool.and_eq_true] at h
      simp only [v2MiqStreamAux, h.1, ih h.2, Bool.and_self]

theorem v2All5ZeroHypStream_to_miq {ds : List LkDecl}
    (h : v2All5ZeroHypStream ds = true) : v2MiqStream ds = true :=
  v2All5ZeroHypStream_to_miqAux h

theorem lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_sub_multiIndQuot {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom at h
  unfold lkSfV2SingleFileStd3NoMDataMultiIndQuotDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2All5ZeroHypStream_to_miq h.2

/-! ## 2. Shadow-`LkEnv` Equivalence & Multi-Step Canonicalization Bridge -/

/-- Exact relation between the real in-memory `LkEnv` (`lkenv`, which stores `.lksf` wire-decoded
small-elim `.recInfo` entries under Regime C) and the canonical large-elim `LkEnv` (`lkenvC`,
which satisfies `TrEnvCastB (fun k => k ≤ 8)`): identical `quotInit`, identical constant domain,
and identical bindings for EVERY non-`.recInfo` constant (`inductInfo`, `ctorInfo`, `axInfo`,
`defnInfo`, `thmInfo`, `quotInfo`, `opaqueInfo`). -/
@[expose] def v2MiqLkEnvRel (lkenv lkenvC : LkEnv) : Prop :=
  lkenv.quotInit = lkenvC.quotInit ∧
  (∀ nm, lkenv.find? nm = none ↔ lkenvC.find? nm = none) ∧
  (∀ nm ci, lkenv.find? nm = some ci → (∃ rv, ci = .recInfo rv) ∨ lkenvC.find? nm = some ci) ∧
  (∀ nm ci, lkenvC.find? nm = some ci → (∃ rv, ci = .recInfo rv) ∨ lkenv.find? nm = some ci)

/-- Tracks whether canonical `Nat : Type` has been declared in `(budSub, env, lkenv)`, enabling
dependent `String.mk : Nat → String` and `ByteArray.mk : Nat → ByteArray` in Phase 2. -/
@[expose] def v2MiqNatInv (hasNat : Bool) (budSub : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) : Prop :=
  hasNat = true →
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    budSub.okConst vNameNat [] ∧
    ∃ iv, lkenv.find? (lkStrName1 "Nat") = some (.inductInfo iv)

/-- Tracks that `"Eq.refl"` is absent from `lkenv` whenever `hasEqRefl = false`. -/
@[expose] def v2MiqNoEqReflInv (hasEqRefl : Bool) (lkenv : LkEnv) : Prop :=
  hasEqRefl = false → lkenv.find? (lkStrName2 "Eq" "refl") = none

theorem v2MiqLkEnvRel_refl (lkenv : LkEnv) : v2MiqLkEnvRel lkenv lkenv :=
  ⟨rfl, fun _ => Iff.rfl, fun _ _ h => Or.inr h, fun _ _ h => Or.inr h⟩

theorem v2MiqLkEnvRel_envFreshAligned {lkenv lkenvC : LkEnv} {env : Spec.VEnv}
    (hRel : v2MiqLkEnvRel lkenv lkenvC) (hFrC : EnvFreshAligned lkenvC env) :
    EnvFreshAligned lkenv env :=
  fun nm h => hFrC nm ((hRel.2.1 nm).mp h)

theorem v2MiqLkEnvRel_trExprS {env : Spec.VEnv} {lkenv lkenvC : LkEnv} {lps : List LkName}
    (hRel : v2MiqLkEnvRel lkenv lkenvC) :
    ∀ {Δ e e'}, TrExprS env lkenv lps Δ e e' → TrExprS env lkenvC lps Δ e e' := by
  intro Δ e e' h; induction h with
  | bvar hb => exact .bvar hb
  | fvar hf => exact .fvar hf
  | sort hs => exact .sort hs
  | const hc => exact .const hc
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ hty hval _ ih1 ih2 ih3 => exact .letE ih1 ih2 hty hval ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    have h1C : lkenvC.find? _ = some (.inductInfo iv) :=
      (hRel.2.2.1 _ _ h1).resolve_left fun ⟨_, h⟩ => by cases h
    have h3C : lkenvC.find? _ = some (.ctorInfo cv) :=
      (hRel.2.2.1 _ _ h3).resolve_left fun ⟨_, h⟩ => by cases h
    exact .proj ih hty ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1C, h2, h3C,
      h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end

private theorem miq_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem miq_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst; simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1; generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, eq_of_beq hp]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem miq_lookupParamIdx_getElem {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {i : Nat} (hi : i < lps.length), lkLookupParamIdx lps (lps[i]'hi) = some i := by
  induction lps with
  | nil => intro i hi; cases hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; intro i hi; cases i with
    | zero => simp [lkLookupParamIdx]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : (a == rest[j]'hj) = false :=
        beq_eq_false_iff_ne.mpr fun he => hnd.1 (he ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, lkLookupParamIdx, hne, Bool.false_eq_true, ↓reduceIte,
        ih hnd.2 hj, Option.map_some]

private theorem miq_vLevelToLkLevel_roundtrip {lps : List LkName} (hnd : lps.Nodup) :
    ∀ (l : VLevel), l.WF lps.length →
      lkLevelToVLevel lps (v2All5ZeroHyp_vLevelToLkLevel lps l) = some l := by
  intro l; induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hw; simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, ih hw, Option.map_some]
  | max a b iha ihb =>
    intro ⟨ha, hb⟩; simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, iha ha, ihb hb]
  | imax a b iha ihb =>
    intro ⟨ha, hb⟩; simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, iha ha, ihb hb]
  | param i =>
    intro hi
    simp only [v2All5ZeroHyp_vLevelToLkLevel, lkLevelToVLevel, List.getD,
      List.getElem?_eq_getElem hi, Option.getD_some, miq_lookupParamIdx_getElem hnd hi,
      Option.map_some]

private theorem miq_vLevelsToLkLevels_roundtrip {lps : List LkName} (hnd : lps.Nodup) :
    ∀ (ls : List VLevel), (∀ l ∈ ls, l.WF lps.length) →
      lkLevelsToVLevels lps (ls.map (v2All5ZeroHyp_vLevelToLkLevel lps)) = some ls := by
  intro ls; induction ls with
  | nil => intro _; rfl
  | cons l rest ih =>
    intro hw
    simp only [List.map_cons, lkLevelsToVLevels,
      miq_vLevelToLkLevel_roundtrip hnd l (hw l List.mem_cons_self),
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

private theorem miq_lookupBVar_pushLam {Δ : VLCtx} {A : VExpr}
    (hbv : ∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) :
    ∀ i < (Δ.pushLam none A).entries.length, (Δ.pushLam none A).lookupBVar i = some (.bvar i) := by
  intro i hi; cases i with
  | zero => rfl
  | succ j =>
    have hj : j < Δ.entries.length := Nat.lt_of_succ_lt_succ hi
    have h := hbv j hj
    simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at h ⊢
    rw [h]; simp [VExpr.liftN]

private theorem miq_vExprToLkExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hnd : lps.Nodup) :
    ∀ {Δ : VLCtx} {e : VExpr}, e.WF lps.length Δ.entries.length →
      (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
      TrExprS env lkenv lps Δ (v2All5ZeroHyp_vExprToLkExpr lps e) e
  | _, .bvar i, ⟨_, hi⟩, hbv => .bvar (hbv i hi)
  | _, .sort l, ⟨hw, _⟩, _ => .sort (miq_vLevelToLkLevel_roundtrip hnd l hw)
  | Δ, .const nm ls, ⟨hw, _⟩, _ => by
    have h1 : TrExprS env lkenv lps Δ
        (.const (vNameToLkName nm) (ls.map (v2All5ZeroHyp_vLevelToLkLevel lps)))
        (.const (lkNameToVName (vNameToLkName nm)) ls) :=
      .const (miq_vLevelsToLkLevels_roundtrip hnd ls hw)
    rwa [lkNameToVName_vNameToLkName] at h1
  | _, .app f a, ⟨⟨hf, ha⟩, ⟨hcf, hca⟩⟩, hbv =>
    .app (miq_vExprToLkExpr_tr hnd ⟨hf, hcf⟩ hbv) (miq_vExprToLkExpr_tr hnd ⟨ha, hca⟩ hbv)
  | _, .lam _ _, ⟨⟨hA, hb⟩, ⟨hcA, hcb⟩⟩, hbv =>
    .lam (miq_vExprToLkExpr_tr hnd ⟨hA, hcA⟩ hbv)
      (miq_vExprToLkExpr_tr hnd ⟨hb, hcb⟩ (miq_lookupBVar_pushLam hbv))
  | _, .forallE _ _, ⟨⟨hA, hb⟩, ⟨hcA, hcb⟩⟩, hbv =>
    .forallE (miq_vExprToLkExpr_tr hnd ⟨hA, hcA⟩ hbv)
      (miq_vExprToLkExpr_tr hnd ⟨hb, hcb⟩ (miq_lookupBVar_pushLam hbv))

private theorem miq_fresh_param_name (lps : List LkName) : ∃ u : LkName, u ∉ lps := by
  let maxN := lps.foldl (fun acc nm => Nat.max acc (match nm with | .num _ n => n | _ => 0)) 0
  refine ⟨.num .anonymous (maxN + 1), fun hmem => ?_⟩
  have hle : ∀ (xs : List LkName) (acc : Nat),
      acc ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro acc; exact Nat.le_refl acc
    | cons _ xs ih => intro acc; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hbound : ∀ (xs : List LkName) (acc n : Nat), .num .anonymous n ∈ xs →
      n ≤ xs.foldl (fun a nm => Nat.max a (match nm with | .num _ n => n | _ => 0)) acc := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro acc n h; rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hle xs _)
      · exact ih _ n htl
  have := hbound lps 0 (maxN + 1) hmem; omega

private theorem miq_addIndTypes_le_addInduct {env : Spec.VEnv} {vd : VInductDecl}
    (hwf : vd.WF env) : (vd.addIndTypes env).LE (vd.addInduct env) := by
  have hLk := addInduct_const_lookup hwf
  have hDfEq : (vd.addIndTypes env).defeqs = env.defeqs := by
    dsimp only [VInductDecl.addIndTypes]; generalize vd.types = ts; generalize env = e0
    induction ts generalizing e0 with | nil => rfl | cons _ _ ih => exact ih _
  refine ⟨fun nm ci hc => ?_, fun df hd => (VInductDecl.le_addInduct hwf).2 df (hDfEq ▸ hd)⟩
  dsimp only [VInductDecl.addIndTypes] at hc
  have hgo : ∀ (ts : List VInductType) (e0 : Spec.VEnv),
      (∀ c0 ci0, e0.constants c0 = some ci0 → (vd.addInduct env).constants c0 = some ci0) →
      (∀ it ∈ ts, (vd.addInduct env).constants it.name = some ⟨vd.uvars, vd.indTypeExpr it⟩) →
      (ts.foldl (fun e it => e.addConstRaw it.name ⟨vd.uvars, vd.indTypeExpr it⟩) e0).constants
        nm = some ci →
      (vd.addInduct env).constants nm = some ci := by
    intro ts; induction ts with
    | nil => intro e0 h0 _ h; exact h0 nm ci h
    | cons it rest ih =>
      intro e0 h0 hts h; dsimp only [List.foldl] at h
      refine ih _ (fun c0 ci0 hc0 => ?_) (fun t ht => hts t (List.mem_cons_of_mem _ ht)) h
      dsimp only [Spec.VEnv.addConstRaw] at hc0
      by_cases he : c0 = it.name
      · subst he; rw [ite_eq_left rfl] at hc0; injection hc0 with hEq; subst hEq
        exact hts it List.mem_cons_self
      · rw [ite_eq_right he] at hc0; exact h0 c0 ci0 hc0
  exact hgo vd.types env (VInductDecl.le_addInduct hwf).1
    (fun it hit => by
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hit
      exact hLk.1 d hd) hc

private theorem miq_trExprS_setRec {env1 env2 : Spec.VEnv} {lkenv1 : LkEnv}
    {rv : LkRecursorVal} {lps : List LkName} (hle : env1.LE env2)
    (hIndNe : ∀ nm iv, lkenv1.find? nm = some (.inductInfo iv) → nm ≠ rv.toConstantVal.name)
    (hCtorNe : ∀ nm cv, lkenv1.find? nm = some (.ctorInfo cv) → nm ≠ rv.toConstantVal.name) :
    ∀ {Δ e e'}, TrExprS env1 lkenv1 lps Δ e e' →
      TrExprS env2 (lkenv1.setConst (.recInfo rv)) lps Δ e e' := by
  intro Δ e e' h; induction h with
  | bvar hb => exact .bvar hb
  | fvar hf => exact .fvar hf
  | sort hs => exact .sort hs
  | const hc => exact .const hc
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ hty hval _ ih1 ih2 ih3 =>
    exact .letE ih1 ih2 (hty.mono_env hle) (hval.mono_env hle) ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    exact .proj ih (hty.mono_env hle)
      ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf,
        (by rw [miq_lkenv_setConst_ne (hIndNe _ _ h1)]; exact h1), h2,
        (by rw [miq_lkenv_setConst_ne (hCtorNe _ _ h3)]; exact h3),
        h4, h5, h6, hle.1 _ _ h7, h8, h9, h10, h11,
        h12.mono_env hle, h13.mono_env hle, h14.mono_env hle (fun hz => hz)⟩

private theorem miq_indDecl_contains_of_vEnv {env env' : Spec.VEnv} {lkenv' : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {vIt : VInductType} {vd : VInductDecl}
    (hfr : EnvFreshAligned lkenv' env') (hEq : env' = vd.addInduct env) (hTypes : vd.types = [vIt])
    (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCMap : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name)) :
    LkEnvContainsDecl lkenv' (.inductDecl lps np [lkIt] false) ∧
    VEnvContainsDecl env' (.inductDecl lps np [lkIt] false) := by
  subst hEq
  have hMatch : ∀ it ∈ [lkIt], ∃ vit ∈ vd.types, vit.name = lkNameToVName it.name ∧
      ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name := by
    intro it hit; rcases List.mem_singleton.mp hit with rfl
    refine ⟨vIt, hTypes ▸ List.mem_cons_self, hNm, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hLen : vIt.ctors.length = it.ctors.length := by
      have h := congrArg List.length hCMap; simpa only [List.length_map] using h
    refine ⟨vIt.ctors[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    have hg := congrArg (fun xs => xs[i]?) hCMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < vIt.ctors.length),
      List.getElem?_eq_getElem hi, Option.map_some] at hg
    exact Option.some.inj hg
  have hVc := vEnvContainsDecl_induct_of_addInduct (env := env) (lps := lps) (np := np)
    (isU := false) hMatch
  exact ⟨vEnvContainsDecl_to_lkEnv hfr hVc, hVc⟩

private def miq_vname_depth : VName → Nat
  | .anonymous => 0
  | .str p _ => 1 + miq_vname_depth p
  | .num p _ => 1 + miq_vname_depth p

private theorem miq_foldl_setConst_find_old {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
    {nm : LkName} (hNe : ∀ p ∈ cs, nm ≠ p.1) :
    ({ constants := cs ++ e0.constants, quotInit := e0.quotInit
     , trustLevel := e0.trustLevel } : LkEnv).find? nm = e0.find? nm := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    unfold LkEnv.find?
    have hbeq : (p.1 == nm) = false := beq_eq_false_iff_ne.mpr (hNe p List.mem_cons_self).symm
    simp only [List.cons_append, List.find?_cons, hbeq]
    exact ih fun q hq => hNe q (List.mem_cons_of_mem _ hq)

private theorem miq_foldl_setConst_find_mem {cs : List (LkName × LkConstInfo)} {e0 : LkEnv}
    (hNd : (cs.map Prod.fst).Nodup) :
    ∀ {p : LkName × LkConstInfo}, p ∈ cs →
      ({ constants := cs ++ e0.constants, quotInit := e0.quotInit
       , trustLevel := e0.trustLevel } : LkEnv).find? p.1 = some p.2 := by
  induction cs with
  | nil => intro _ h; cases h
  | cons p0 rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    intro p hp; unfold LkEnv.find?
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.map_some]
    · have hne : (p0.1 == p.1) = false :=
        beq_eq_false_iff_ne.mpr fun hEq => hNd.1 (hEq ▸ List.mem_map_of_mem htl)
      simp only [List.cons_append, List.find?_cons, hne]
      exact ih hNd.2 htl

private theorem miq_build_shadow_tmp {env : Spec.VEnv} {lkenv lkenvC lkenv' : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    (hRel : v2MiqLkEnvRel lkenv lkenvC)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hCMap : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hCtNd : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup)
    (hCtAbs : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
    (hIndNeRec : lkNameToVName lkIt.name ≠ (lkNameToVName lkIt.name).mkRec)
    (h6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB) :
    ∃ lkenvTmp : LkEnv,
      v2MiqLkEnvRel lkenv' lkenvTmp ∧
      v2Stage6DeclOk env lkenvC lkenvTmp lps lkIt params indices resLvl vCtors false isKB := by
  obtain ⟨hQuotEq, hPresOld, hDomClosed, ⟨iv, hivF, hivNd, hivUv, hivTr⟩, hCtors6,
    ⟨rv, hrvF, hrvEmpty, hrvNd, hrvUv, hrvTr⟩⟩ := h6
  have hCtorsLen : lkIt.ctors.length = vCtors.length := by
    have h := congrArg List.length hCMap; simpa only [List.length_map] using h.symm
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := false, isK := isKB }
  have hCtorExists : ∀ (c : LkConstructor), c ∈ lkIt.ctors →
      ∃ (ciIdx : Nat) (vC : VInductCtor) (cv : LkConstructorVal),
        lkIt.ctors[ciIdx]? = some c ∧ vCtors[ciIdx]? = some vC ∧
        lkNameToVName c.name = vC.name ∧ lkenv'.find? c.name = some (.ctorInfo cv) ∧
        cv.toConstantVal.levelParams.Nodup ∧ lps.length = cv.toConstantVal.levelParams.length ∧
        TrExprS (vd0.addIndTypes env) lkenv' cv.toConstantVal.levelParams .empty
          cv.toConstantVal.type (vd0.ctorTypeExpr vIt0 vC) := by
    intro c hc
    obtain ⟨ciIdx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
    have hltV : ciIdx < vCtors.length := hCtorsLen ▸ hlt
    obtain ⟨hNm, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ := hCtors6 ciIdx _ _
      (List.getElem?_eq_getElem hlt) (List.getElem?_eq_getElem hltV)
    exact ⟨ciIdx, vCtors[ciIdx]'hltV, cv, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hltV, hNm, hcvF, hcvNd, hcvUv, hcvTr⟩
  let recNm0 : LkName := vNameToLkName (lkNameToVName lkIt.name).mkRec
  let ctorPairs : List (LkName × LkConstInfo) :=
    lkIt.ctors.filterMap fun c => (lkenv'.find? c.name).map fun ci => (c.name, ci)
  let newPairs : List (LkName × LkConstInfo) :=
    (lkIt.name, .inductInfo iv) :: (recNm0, .recInfo rv) :: ctorPairs
  let lkenvTmp : LkEnv :=
    { constants := newPairs ++ lkenvC.constants, quotInit := lkenvC.quotInit
    , trustLevel := lkenvC.trustLevel }
  have hCtorInNew : ∀ c ∈ lkIt.ctors, ∀ cv, lkenv'.find? c.name = some (.ctorInfo cv) →
      (c.name, LkConstInfo.ctorInfo cv) ∈ ctorPairs := by
    intro c hc cv hcv; exact List.mem_filterMap.mpr ⟨c, hc, by simp [hcv]⟩
  have hCtorFromNew : ∀ p ∈ ctorPairs, ∃ c ∈ lkIt.ctors, ∃ cv, p = (c.name, .ctorInfo cv) ∧
      lkenv'.find? c.name = some (.ctorInfo cv) := by
    intro p hp
    obtain ⟨c, hc, hfp⟩ := List.mem_filterMap.mp hp
    obtain ⟨_, _, cv, _, _, _, hcvF, _⟩ := hCtorExists c hc
    rw [hcvF] at hfp; simp only [Option.map_some, Option.some.injEq] at hfp; subst hfp
    exact ⟨c, hc, cv, rfl, hcvF⟩
  have hCtorMapNm : ctorPairs.map Prod.fst = lkIt.ctors.map LkConstructor.name := by
    have go : ∀ cs : List LkConstructor,
        (∀ c ∈ cs, ∃ cv, lkenv'.find? c.name = some (.ctorInfo cv)) →
        (cs.filterMap fun c => (lkenv'.find? c.name).map fun ci => (c.name, ci)).map Prod.fst =
          cs.map LkConstructor.name := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro hAll; obtain ⟨cv, hcvF⟩ := hAll c List.mem_cons_self
        simp only [List.filterMap_cons, hcvF, Option.map_some, List.map_cons]
        exact congrArg _ (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    exact go lkIt.ctors fun c hc => let ⟨_, _, cv, _, _, _, h1, _⟩ := hCtorExists c hc; ⟨cv, h1⟩
  have hCtNdLk : (lkIt.ctors.map LkConstructor.name).Nodup := by
    have hOfMap : ∀ (xs : List LkName), (xs.map lkNameToVName).Nodup → xs.Nodup := by
      intro xs; induction xs with
      | nil => intro _; exact .nil
      | cons a rest ih =>
        intro h; rw [List.map_cons, List.nodup_cons] at h
        exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    have hEq : lkIt.ctors.map (fun c => lkNameToVName c.name) =
        (lkIt.ctors.map LkConstructor.name).map lkNameToVName := by
      rw [List.map_map]; rfl
    exact hOfMap _ (hEq ▸ hCtNd)
  have hNewNd : (newPairs.map Prod.fst).Nodup := by
    simp only [newPairs, List.map_cons, hCtorMapNm, List.nodup_cons, List.mem_cons, List.mem_map,
      not_or]
    refine ⟨⟨fun h => hIndNeRec (by
        have h1 := congrArg lkNameToVName h
        simpa only [recNm0, lkNameToVName_vNameToLkName] using h1),
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.1 (congrArg lkNameToVName hEq)⟩,
      fun ⟨c, hc, hEq⟩ => (hCtAbs c hc).2.2 (by
        have h1 := congrArg lkNameToVName hEq
        simpa only [recNm0, lkNameToVName_vNameToLkName] using h1), hCtNdLk⟩
  have hNewNames : ∀ p ∈ newPairs, lkenv.find? p.1 = none := by
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · exact hIndAbs
    · exact hRecAbs
    · obtain ⟨c, hc, _, rfl, _⟩ := hCtorFromNew p hpC; exact (hCtAbs c hc).1
  have hFindOldTmp : ∀ nm, (∀ p ∈ newPairs, nm ≠ p.1) → lkenvTmp.find? nm = lkenvC.find? nm :=
    fun _ h => miq_foldl_setConst_find_old h
  have hFindMemTmp : ∀ p ∈ newPairs, lkenvTmp.find? p.1 = some p.2 :=
    fun _ hp => miq_foldl_setConst_find_mem hNewNd hp
  have hNewInLkenv' : ∀ p ∈ newPairs, lkenv'.find? p.1 = some p.2 := by
    intro p hp; simp only [newPairs, List.mem_cons] at hp
    rcases hp with rfl | rfl | hpC
    · exact hivF
    · exact hrvF
    · obtain ⟨c, _, _, rfl, hcvF⟩ := hCtorFromNew p hpC; exact hcvF
  have hDomNewOrOld : ∀ nm ci, lkenv'.find? nm = some ci →
      lkenv.find? nm = some ci ∨ (nm, ci) ∈ newPairs := by
    intro nm ci hf
    rcases hDomClosed nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
    · exact Or.inl hold
    · cases d0 with
      | succ _ => simp at hIt0
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · rw [hivF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr List.mem_cons_self
        · obtain ⟨_, _, cv, _, _, _, hcvF, _⟩ := hCtorExists lkC (List.mem_of_getElem? hlkC)
          rw [hcvF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hCtorInNew lkC (List.mem_of_getElem? hlkC) cv hcvF)))
        · rw [hrvF] at hf; injection hf with h1; injection h1 with h2; subst h2
          exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRelTmp : v2MiqLkEnvRel lkenv' lkenvTmp := by
    refine ⟨by rw [hQuotEq, hRel.1], ?_, ?_, ?_⟩
    · intro nm
      by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn; rw [hNewInLkenv' p hp, hFindMemTmp p hp]
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOldTmp nm hAllNe]; constructor
        · intro hNone; refine (hRel.2.1 nm).mp ?_
          cases hf : lkenv.find? nm with
          | none => rfl
          | some ci => rw [hPresOld nm ci hf] at hNone; cases hNone
        · intro hNoneC
          have hNone0 := (hRel.2.1 nm).mpr hNoneC
          cases hf : lkenv'.find? nm with
          | none => rfl
          | some ci =>
            rcases hDomNewOrOld nm ci hf with hold | hmem
            · rw [hNone0] at hold; cases hold
            · exact absurd rfl (hAllNe (nm, ci) hmem)
    · intro nm ci hf
      rcases hDomNewOrOld nm ci hf with hold | hmem
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hE => by
          subst hE; rw [hNewNames p hp] at hold; cases hold
        rw [hFindOldTmp nm hAllNe]; exact hRel.2.2.1 nm ci hold
      · exact Or.inr (hFindMemTmp (nm, ci) hmem)
    · intro nm ci hf
      by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn
        rw [hFindMemTmp p hp] at hf; injection hf with hEq; subst hEq
        exact Or.inr (hNewInLkenv' p hp)
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOldTmp nm hAllNe] at hf
        rcases hRel.2.2.2 nm ci hf with hRec | hLk
        · exact Or.inl hRec
        · exact Or.inr (hPresOld nm ci hLk)
  have hStage6C : v2Stage6DeclOk env lkenvC lkenvTmp lps lkIt params indices resLvl vCtors false
      isKB := by
    refine ⟨rfl, fun nm ci hf => ?_, fun nm ci hf => ?_, ?_, ?_, ?_⟩
    · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => by
        subst hEq; rw [(hRel.2.1 p.1).mp (hNewNames p hp)] at hf; cases hf
      rw [hFindOldTmp nm hAllNe]; exact hf
    · by_cases hIn : ∃ p ∈ newPairs, nm = p.1
      · obtain ⟨p, hp, rfl⟩ := hIn
        rw [hFindMemTmp p hp] at hf; injection hf with hEq; subst hEq
        simp only [newPairs, List.mem_cons] at hp
        rcases hp with rfl | rfl | hpC
        · exact Or.inr ⟨0, lkIt, rfl, Or.inl ⟨rfl, iv, rfl⟩⟩
        · exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨rfl, rv, rfl⟩)⟩
        · obtain ⟨c, hc, cv, rfl, _⟩ := hCtorFromNew p hpC
          obtain ⟨ciIdx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
          exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inl ⟨ciIdx, _, List.getElem?_eq_getElem hlt,
            rfl, cv, rfl⟩)⟩
      · have hAllNe : ∀ p ∈ newPairs, nm ≠ p.1 := fun p hp hEq => hIn ⟨p, hp, hEq⟩
        rw [hFindOldTmp nm hAllNe] at hf; exact Or.inl hf
    · exact ⟨iv, hFindMemTmp (lkIt.name, .inductInfo iv) List.mem_cons_self,
        hivNd, hivUv, v2MiqLkEnvRel_trExprS hRelTmp hivTr⟩
    · intro ciIdx lkC vC hlkC hvC
      obtain ⟨hNm, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ := hCtors6 ciIdx lkC vC hlkC hvC
      exact ⟨hNm, cv, hFindMemTmp (lkC.name, .ctorInfo cv)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hCtorInNew lkC (List.mem_of_getElem? hlkC) cv hcvF))),
        hcvNd, hcvUv, v2MiqLkEnvRel_trExprS hRelTmp hcvTr⟩
    · exact ⟨rv, hFindMemTmp (recNm0, .recInfo rv) (List.mem_cons_of_mem _ List.mem_cons_self),
        hrvEmpty, hrvNd, hrvUv, v2MiqLkEnvRel_trExprS hRelTmp hrvTr⟩
  exact ⟨lkenvTmp, hRelTmp, hStage6C⟩

public section

theorem v2Miq_vExprToLkExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hnd : lps.Nodup) {Δ : VLCtx} {e : VExpr} (hwf : e.WF lps.length Δ.entries.length)
    (hbv : ∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) :
    TrExprS env lkenv lps Δ (v2All5ZeroHyp_vExprToLkExpr lps e) e :=
  miq_vExprToLkExpr_tr hnd hwf hbv

/-- **Multi-Inductive Shadow-`LkEnv` Step Canonicalizer (`v2Miq_indStep_canonicalize`):**
given ANY prior state `(budSub, bud, env, oc, lkenv, lkenvC)` with `TrEnvCastB ... env oc lkenvC`,
`v2MiqLkEnvRel lkenv lkenvC`, `EnvFreshAligned lkenvC env`, `v2MiqNatInv hasNat budSub env lkenv`,
and compiled Stage 1–6 check outcomes on real in-memory `lkenv → lkenv'`, constructs the next
canonical state `(budSub', bud', oc', lkenvC', env')` preserving ALL loop invariants (including
`v2MiqLkEnvRel lkenv' lkenvC'`, `LkEnvContainsDecl lkenvC'`, `VEnvContainsDecl env'`, AND
`v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d)`) across BOTH Regime A and Regime C! -/
theorem v2Miq_indStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat : Bool} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isRecB isImpredB isKB hasProjsB hasEtaB isNotZeroB : Bool}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2MiqLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hLpsNd : lps.Nodup)
    (hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hS2 : v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB false
      isNotZeroB)
    (hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false)
    (hS6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB)
    (hNatTy : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      indices = [] ∧ resLvl = .succ .zero) :
    let d : LkDecl := .inductDecl lps params.length [lkIt] false
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' d ∧
      VEnvContainsDecl env' d ∧
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d) budSub' env' lkenv' := by
  intro d
  have hIndNeRec : lkNameToVName lkIt.name ≠ (lkNameToVName lkIt.name).mkRec := fun h => by
    have h1 := congrArg miq_vname_depth h
    have hRec : miq_vname_depth (lkNameToVName lkIt.name).mkRec =
        1 + miq_vname_depth (lkNameToVName lkIt.name) := rfl
    rw [hRec] at h1; omega
  obtain ⟨lkenvTmp, hRelTmp, hS6C⟩ := miq_build_shadow_tmp hRel0 hS1.2.2.1 hS1.2.2.2.1 hS3.1
    hS3.2.1 hS3.2.2.1 hIndNeRec hS6
  have hS1C : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      (v2Obs_okInd1 lps) :=
    ⟨hS1.1, hS1.2.1, (hRel0.2.1 _).mp hS1.2.2.1, (hRel0.2.1 _).mp hS1.2.2.2.1,
     hS1.2.2.2.2.1, hS1.2.2.2.2.2⟩
  have hS3C : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenvC lps lkIt params indices resLvl
      vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB false :=
    ⟨hS3.1, hS3.2.1, fun c hc => ⟨(hRel0.2.1 _).mp (hS3.2.2.1 c hc).1, (hS3.2.2.1 c hc).2⟩,
     hS3.2.2.2⟩
  have hOut := (v2Ind_extract_sound_all_regimes.{10} lps lkIt params indices resLvl vCtors
    isRecB isImpredB isKB hasProjsB hasEtaB false isNotZeroB (v2Obs_okInd1 lps)
    hTr0 hFresh0 hLpsNd hS1C hS2 hS3C hS6C).2
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := false, isK := isKB }
  have hNatUpd : ∀ (vdE : VInductDecl),
      vdE.uvars = lps.length → vdE.params = params → vdE.types = [vIt] → vdE.level = resLvl →
      vdE.WF env → env.LE (vdE.addInduct env) →
      v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl d)
        (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE (v2Obs_okInd1 lps))
        (vdE.addInduct env) lkenv' := by
    intro vdE hUv hPa hTy hLv hwfE hleE hOr
    rcases Bool.or_eq_true_iff.mp hOr with hOld | hIsNat
    · obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hOld
      have hNotDecl : vNameNat ∉ vdE.allDeclaredNames := fun hm => by
        have hNone := hwfE.names_fresh vNameNat hm; rw [hC] at hNone; cases hNone
      have hNot1 : (vdE.indNames.contains vNameNat ||
          (vdE.types.flatMap fun it => it.ctors.map VInductCtor.name).contains vNameNat) =
          false := by
        simp only [Bool.or_eq_false_iff]
        refine ⟨Bool.eq_false_iff.mpr fun hm => hNotDecl ?_,
          Bool.eq_false_iff.mpr fun hm => hNotDecl ?_⟩
        · have hmem := List.contains_iff_mem.mp hm
          unfold VInductDecl.indNames at hmem
          unfold VInductDecl.allDeclaredNames
          exact List.mem_append_left _ (List.mem_append_left _ hmem)
        · have hmem := List.contains_iff_mem.mp hm
          unfold VInductDecl.allDeclaredNames
          exact List.mem_append_left _ (List.mem_append_right _ hmem)
      have hNot2 : (vdE.types.map fun it => it.name.mkRec).contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => hNotDecl (by
          unfold VInductDecl.allDeclaredNames
          exact List.mem_append_right _ (List.contains_iff_mem.mp hm))
      exact ⟨hleE.1 _ _ hC, by dsimp only [addInductBudget]; rw [hNot1, hNot2]; exact hB,
        iv, hS6.2.1 _ _ hIv⟩
    · obtain ⟨hIdx0, hRes1⟩ := hNatTy hIsNat
      dsimp only [d] at hIsNat
      cases hLps0 : lps with
      | cons _ _ => rw [hLps0] at hIsNat; simp [v2MiqIsCanonNatDecl] at hIsNat
      | nil =>
        cases hPar0 : params with
        | cons _ _ => rw [hLps0, hPar0] at hIsNat; simp [v2MiqIsCanonNatDecl] at hIsNat
        | nil =>
          rw [hLps0, hPar0] at hIsNat
          simp only [List.length_nil, v2MiqIsCanonNatDecl, Bool.and_eq_true] at hIsNat
          have hNmEq : lkIt.name = lkStrName1 "Nat" :=
            v2All5ZeroHypNameEq_eq hIsNat.1.1.1.1.1.1.1
          have hVNmEq : vIt.name = vNameNat := by
            dsimp only [vIt]; rw [hNmEq]; rfl
          have h0Lt : 0 < vdE.types.length := by rw [hTy]; simp
          have hLk0 := (addInduct_const_lookup hwfE).1 0 h0Lt
          have hC0 : (vdE.addInduct env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
            have hT0 : vdE.types[0]'h0Lt = vIt := by simp [hTy]
            rw [hT0] at hLk0
            simpa [hUv, hPa, hLv, hLps0, hPar0, vIt, hIdx0, hRes1, hNmEq,
              VInductDecl.indTypeExpr, VExpr.foralls, lkNameToVName_lkStrName1, vNameNat] using hLk0
          have hInInd : vdE.indNames.contains vNameNat = true := by
            rw [List.contains_iff_mem]; unfold VInductDecl.indNames
            rw [hTy, List.map_cons, hVNmEq]; exact List.mem_cons_self
          have hB0 : (addInductBudget (InBound := fun k => k ≤ 8) budSub vdE
              (v2Obs_okInd1 [])).okConst vNameNat [] := by
            dsimp only [addInductBudget]; rw [hInInd]; rfl
          obtain ⟨iv, hivF, _⟩ := hS6.2.2.2.1
          exact ⟨hC0, hB0, iv, hNmEq ▸ hivF⟩
  rcases hOut with hA | hD | hC
  · obtain ⟨hwfbA, _, _, hwf', htr', hle', hfr'⟩ := hA
    have ⟨hLkI, hVI⟩ := miq_indDecl_contains_of_vEnv (env := env) (vd := vd) (vIt := vIt)
      (lps := lps) (np := params.length) hfr' rfl rfl rfl hS3.1
    exact ⟨_, _, _, lkenvTmp, vd.addInduct env, hwf', htr', hRelTmp, hfr', hle', hLkI, hVI,
      hNatUpd vd rfl rfl rfl rfl hwfbA.wf hle'⟩
  · exact False.elim (Bool.false_ne_true hD.1)
  · obtain ⟨_, isKC, _, hwfbC, _, _, hwfC, hleC, hfrC, _⟩ := hC
    let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    obtain ⟨uFresh, huFresh⟩ := miq_fresh_param_name lps
    have hLpsC : (uFresh :: lps).Nodup := List.nodup_cons.mpr ⟨huFresh, hLpsNd⟩
    have hLkC := addInduct_const_lookup hwfbC.wf
    have hRecWf : (vdC.recTypeExpr 0 vIt).WF (uFresh :: lps).length 0 := by
      have hCl := VInductDecl.closed_addInduct hTr0.wf_cast.closed hwfbC.wf
      have hConstWf := hCl.1 _ _ (hLkC.2.2 0 (by simp))
      have hUvEq : vdC.recUvars = (uFresh :: lps).length := by
        simp [VInductDecl.recUvars, vdC, vd]
      rwa [hUvEq] at hConstWf
    let recNm : LkName := vNameToLkName vIt.name.mkRec
    let rvLarge : LkRecursorVal :=
      { toConstantVal :=
          ⟨recNm, uFresh :: lps, v2All5ZeroHyp_vExprToLkExpr (uFresh :: lps)
            (vdC.recTypeExpr 0 vIt)⟩
      , all := [lkIt.name], numParams := params.length, numMotives := 1
      , numMinors := lkIt.ctors.length, numIndices := indices.length, rules := [], k := isKC
      , isUnsafe := false }
    let lkenvC' : LkEnv := lkenvTmp.setConst (.recInfo rvLarge)
    obtain ⟨hQuotEqC, hPresOldC0, hDomClosedC0, ⟨iv, hivF, hivNd, hivUv, hivTr⟩, hCtors6C, _⟩ :=
      hS6C
    have hRecNeInd : lkIt.name ≠ recNm := fun hEq => hIndNeRec (by
      have := congrArg lkNameToVName hEq; rwa [lkNameToVName_vNameToLkName] at this)
    have hRecNeCtor : ∀ c ∈ lkIt.ctors, c.name ≠ recNm := fun c hc hEq => (hS3.2.2.1 c hc).2.2 (by
      have := congrArg lkNameToVName hEq; rwa [lkNameToVName_vNameToLkName] at this)
    have hRecAbsent0 : lkenvC.find? recNm = none := (hRel0.2.1 _).mp hS1.2.2.2.1
    have hPresOldC : ∀ nm ci, lkenvC.find? nm = some ci → lkenvC'.find? nm = some ci := by
      intro nm ci hf
      have hne : nm ≠ recNm := fun hEq => by subst hEq; rw [hRecAbsent0] at hf; cases hf
      rw [miq_lkenv_setConst_ne hne]; exact hPresOldC0 nm ci hf
    have hSetRecSelf : lkenvC'.find? recNm = some (.recInfo rvLarge) :=
      miq_lkenv_setConst_self (lkenv := lkenvTmp) (ci := .recInfo rvLarge)
    have hDomClosedC : AddInductDomainClosed lkenvC lkenvC' [lkIt] := by
      intro nm ci hf
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hf; injection hf with hEq; subst hEq
        exact Or.inr ⟨0, lkIt, rfl, Or.inr (Or.inr ⟨by dsimp only [recNm, vIt], rvLarge, rfl⟩)⟩
      · rw [miq_lkenv_setConst_ne hnm] at hf; exact hDomClosedC0 nm ci hf
    have hIndNeRec' : ∀ nm iv0, lkenvTmp.find? nm = some (.inductInfo iv0) → nm ≠ recNm := by
      intro nm iv0 hf hEq; subst hEq
      rcases hDomClosedC0 recNm (.inductInfo iv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨h1, _, _⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩
          · exact hRecNeInd h1.symm
          · cases hc
          · cases hc
    have hCtorNeRec' : ∀ nm cv0, lkenvTmp.find? nm = some (.ctorInfo cv0) → nm ≠ recNm := by
      intro nm cv0 hf hEq; subst hEq
      rcases hDomClosedC0 recNm (.ctorInfo cv0) hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
      · rw [hRecAbsent0] at hold; cases hold
      · cases d0 with
        | succ _ => simp at hIt0
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
          rcases hnew with ⟨_, _, hc⟩ | ⟨_, lkC, hlkC, h1, _, _⟩ | ⟨_, _, hc⟩
          · cases hc
          · exact hRecNeCtor lkC (List.mem_of_getElem? hlkC) h1.symm
          · cases hc
    have hEqInd : (vd.addIndTypes env).LE (vdC.addInduct env) :=
      miq_addIndTypes_le_addInduct hwfbC.wf
    have hCtorsLen : lkIt.ctors.length = vIt.ctors.length := by
      have h := congrArg List.length hS3.1; simpa only [vIt, List.length_map] using h.symm
    have hTrC' : TrEnvCastB (fun k => k ≤ 8) (addInductBudget (InBound := fun k => k ≤ 8)
        budSub vdC (v2Obs_okInd1 lps)) (addInductBudget (InBound := fun k => k ≤ 8) bud vdC
        (v2Obs_okInd1 lps)) (vdC.addInduct env) (fun I np ni nf nrecs curIdx =>
          oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vdC) I np ni nf nrecs curIdx)
        lkenvC' := by
      refine ⟨hwfC, ?_, ?_, ?_⟩
      · intro nm ci hf
        rcases hDomClosedC nm ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
        · obtain ⟨vc, hvc, hnd, huv, htrE⟩ := hTr0.consts_tr nm ci hold
          exact ⟨vc, hleC.1 _ _ hvc, hnd, huv, Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrE⟩
        · cases d0 with
          | succ _ => simp at hIt0
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
            rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨ciIdx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
            · have hf1 : lkenvC'.find? lkIt.name = some (.inductInfo iv) := by
                rw [miq_lkenv_setConst_ne hRecNeInd]; exact hivF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.indTypeExpr vIt⟩,
                by simpa [vdC, vd, vIt] using hLkC.1 0 (by simp),
                hivNd, hivUv, miq_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec' hCtorNeRec'
                  hivTr⟩
            · have hcLt : ciIdx < vIt.ctors.length := by
                rw [← hCtorsLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
              let vC := vIt.ctors[ciIdx]'hcLt
              obtain ⟨hNmC, cv, hcvF, hcvNd, hcvUv, hcvTr⟩ :=
                hCtors6C ciIdx lkC vC hlkC (List.getElem?_eq_getElem hcLt)
              have hf1 : lkenvC'.find? lkC.name = some (.ctorInfo cv) := by
                rw [miq_lkenv_setConst_ne (hRecNeCtor lkC (List.mem_of_getElem? hlkC))]; exact hcvF
              rw [hf1] at hf; injection hf with h1; injection h1 with h2; subst h2
              exact ⟨⟨vdC.uvars, vdC.ctorTypeExpr vIt vC⟩,
                by rw [hNmC]; simpa [vdC, vd, vIt, vC] using
                  hLkC.2.1 0 (by simp) ciIdx (by simpa [vdC, vd, vIt] using hcLt),
                hcvNd, hcvUv, miq_trExprS_setRec (rv := rvLarge) hEqInd hIndNeRec' hCtorNeRec'
                  hcvTr⟩
            · rw [hSetRecSelf] at hf; injection hf with h1; injection h1 with h2; subst h2
              have hEmpBv : ∀ i < VLCtx.empty.entries.length,
                  VLCtx.empty.lookupBVar i = some (.bvar i) := fun _ hi => nomatch hi
              have hRecIn : (vdC.addInduct env).constants
                  (lkNameToVName (vNameToLkName (lkNameToVName lkIt.name).mkRec)) =
                  some ⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩ := by
                rw [lkNameToVName_vNameToLkName]
                simpa [vdC, vd, vIt] using hLkC.2.2 0 (by simp)
              exact ⟨⟨vdC.recUvars, vdC.recTypeExpr 0 vIt⟩, hRecIn, hLpsC,
                by simp [VInductDecl.recUvars, vdC, vd, rvLarge, LkConstInfo.toConstantVal],
                miq_vExprToLkExpr_tr hLpsC hRecWf hEmpBv⟩
      · intro hq'
        have hQiEq : lkenvC'.quotInit = lkenvC.quotInit := hQuotEqC
        rw [hQiEq] at hq'; have hq0 := hTr0.quot_tr hq'
        exact ⟨hleC.1 _ _ hq0.1, hleC.1 _ _ hq0.2.1, hleC.1 _ _ hq0.2.2.1, hleC.1 _ _ hq0.2.2.2.1,
          hleC.2 _ hq0.2.2.2.2.1, hleC.2 _ hq0.2.2.2.2.2⟩
      · intro nm dv hfd hs
        unfold LkEnv.findDefn? at hfd
        cases hf : lkenvC'.find? nm with
        | none => simp [hf] at hfd
        | some ci =>
          rw [hf] at hfd; cases ci with
          | defnInfo dv0 =>
            simp only [Option.some.injEq] at hfd; subst dv0
            rcases hDomClosedC nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
            · have hfd0 : lkenvC.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
              obtain ⟨vc, val', hvc, htrV, hdf0⟩ := hTr0.defns_tr nm dv hfd0 hs
              exact ⟨vc, val', hleC.1 _ _ hvc,
                Env.QuotProofs.trExprS_mono_env hleC hPresOldC htrV, hleC.2 _ hdf0⟩
            · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
          | _ => simp at hfd
    have hfrC' : EnvFreshAligned lkenvC' (vdC.addInduct env) := by
      intro nm hnone
      by_cases hnm : nm = recNm
      · subst hnm; rw [hSetRecSelf] at hnone; cases hnone
      · rw [miq_lkenv_setConst_ne hnm] at hnone; exact hfrC nm hnone
    have hRelC' : v2MiqLkEnvRel lkenv' lkenvC' := by
      obtain ⟨rv', hrv'F, _⟩ := hS6.2.2.2.2.2
      refine ⟨hRelTmp.1, fun nm => ?_, fun nm ci hf => ?_, fun nm ci hf => ?_⟩
      · by_cases hnm : nm = recNm
        · subst hnm
          have hrv'F' : lkenv'.find? recNm = some (.recInfo rv') := hrv'F
          simp [hrv'F', hSetRecSelf]
        · rw [miq_lkenv_setConst_ne hnm]; exact hRelTmp.2.1 nm
      · by_cases hnm : nm = recNm
        · subst hnm; rw [hrv'F] at hf; injection hf with hEq; subst hEq; exact Or.inl ⟨rv', rfl⟩
        · rw [miq_lkenv_setConst_ne hnm]; exact hRelTmp.2.2.1 nm ci hf
      · by_cases hnm : nm = recNm
        · subst hnm; rw [hSetRecSelf] at hf; injection hf with hEq; subst hEq
          exact Or.inl ⟨rvLarge, rfl⟩
        · rw [miq_lkenv_setConst_ne hnm] at hf; exact hRelTmp.2.2.2 nm ci hf
    have ⟨hLkI, hVI⟩ := miq_indDecl_contains_of_vEnv (env := env) (vd := vdC) (vIt := vIt)
      (lps := lps) (np := params.length) hfrC' rfl rfl rfl hS3.1
    exact ⟨_, _, _, lkenvC', vdC.addInduct env, hwfC, hTrC', hRelC', hfrC', hleC, hLkI, hVI,
      hNatUpd vdC rfl rfl rfl rfl hwfbC.wf hleC⟩

end

public section

/-- **Quotient Shadow-`LkEnv` Step Canonicalizer (`v2Miq_quotStep_canonicalize`):**
transports `lkEnvAddQuotPure lkenv = .ok lkenv'` on the real in-memory `LkEnv` across
`v2MiqLkEnvRel lkenv lkenvC` to `lkEnvAddQuotPure lkenvC = .ok lkenvC'` and
`lkEnvAddQuotPure_sound_trEnvCastB`, covering BOTH genuine fresh `.quotDecl` acceptance
(`quotInit = false → true` after canonical `Eq.{u}`) AND idempotent repeated `.quotDecl`
(`quotInit = true`), preserving ALL loop invariants including `v2MiqLkEnvRel lkenv' lkenvC'` and
`v2MiqNatInv`! -/
theorem v2Miq_quotStep_canonicalize
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC lkenv' : LkEnv}
    {hasNat : Bool}
    (hTr0 : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel0 : v2MiqLkEnvRel lkenv lkenvC)
    (hFresh0 : EnvFreshAligned lkenvC env)
    (hNat0 : v2MiqNatInv hasNat budSub env lkenv)
    (hReflName : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hReflCtor : ∀ cv, lkenv.find? (lkStrName2 "Eq" "refl") = some cv →
      ∀ rv, cv ≠ .recInfo rv)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenvC' : LkEnv) (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
      v2MiqLkEnvRel lkenv' lkenvC' ∧
      EnvFreshAligned lkenvC' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenvC' .quotDecl ∧
      VEnvContainsDecl env' .quotDecl ∧
      v2MiqNatInv hasNat budSub' env' lkenv' := by
  cases hqi : lkenv.quotInit with
  | true =>
    have hEq : lkenv' = lkenv := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
      exact hqOk.symm
    subst hEq
    have hqiC : lkenvC.quotInit = true := hRel0.1.symm.trans hqi
    have hVCont : VEnvContainsDecl env .quotDecl := vEnvContainsDecl_quot_of_quotInit hTr0 hqiC
    have hLkCont : LkEnvContainsDecl lkenvC .quotDecl := vEnvContainsDecl_to_lkEnv hFresh0 hVCont
    exact ⟨budSub, bud, oc, lkenvC, env, hTr0.wf_cast, hTr0, hRel0, hFresh0,
      Spec.VEnv.le_refl _, hLkCont, hVCont, hNat0⟩
  | false =>
    have hqiC : lkenvC.quotInit = false := hRel0.1.symm.trans hqi
    unfold lkEnvAddQuotPure at hqOk
    simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
    cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
    simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
    by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
        lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
    · simp [hdup] at hqOk
    simp only [hdup, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hqOk
    have hdupF := Bool.eq_false_iff.mpr hdup
    simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hdupF
    obtain ⟨⟨⟨hqF, hmkF⟩, hliftF⟩, hindF⟩ := hdupF
    have hqFC : lkenvC.find? (lkStrName1 "Quot") = none := (hRel0.2.1 _).mp hqF
    have hmkFC : lkenvC.find? (lkStrName2 "Quot" "mk") = none := (hRel0.2.1 _).mp hmkF
    have hliftFC : lkenvC.find? (lkStrName2 "Quot" "lift") = none := (hRel0.2.1 _).mp hliftF
    have hindFC : lkenvC.find? (lkStrName2 "Quot" "ind") = none := (hRel0.2.1 _).mp hindF
    have hEqAgree : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) := fun iv h =>
      (hRel0.2.2.1 _ _ h).resolve_left fun ⟨_, hc⟩ => by cases hc
    have hEqAgreeC : ∀ iv, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) := fun iv h =>
      (hRel0.2.2.2 _ _ h).resolve_left fun ⟨_, hc⟩ => by cases hc
    have hReflNameC : ∀ iv, lkenvC.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
        iv.ctors = [lkStrName2 "Eq" "refl"] := fun iv h => hReflName iv (hEqAgreeC iv h)
    have hchkC : lkQuotCheckEqTypePure lkenvC = true := by
      unfold lkQuotCheckEqTypePure at hchk ⊢
      cases hfE : lkenv.find? (lkStrName1 "Eq") with
      | none => simp [hfE] at hchk
      | some ciE =>
        rw [hfE] at hchk; cases ciE with
        | inductInfo iv =>
          rw [hEqAgree iv hfE]; simp only [hReflName iv hfE] at hchk ⊢
          cases hlps : iv.toConstantVal.levelParams with
          | nil => simp [hlps] at hchk
          | cons uEq tl =>
            cases tl with
            | cons _ _ => simp [hlps] at hchk
            | nil =>
              simp only [hlps] at hchk ⊢
              split at hchk
              · rename_i heqv; rw [ite_eq_left heqv]
                cases hfR : lkenv.find? (lkStrName2 "Eq" "refl") with
                | none => simp [hfR] at hchk
                | some rci =>
                  have hfRC : lkenvC.find? (lkStrName2 "Eq" "refl") = some rci :=
                    (hRel0.2.2.1 _ _ hfR).resolve_left fun ⟨rv, hc⟩ => hReflCtor rci hfR rv hc
                  rw [hfR] at hchk; rw [hfRC]; exact hchk
              · cases hchk
        | _ => simp at hchk
    let lkenvC' : LkEnv :=
      { constants :=
          (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
          (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
          (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
          (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenvC.constants
      , quotInit := true
      , trustLevel := lkenvC.trustLevel }
    have hqOkC : lkEnvAddQuotPure lkenvC = .ok lkenvC' := by
      unfold lkEnvAddQuotPure
      simp only [hqiC, Bool.false_eq_true, ↓reduceIte, hchkC, Bool.not_true, LkEnv.contains,
        hqFC, hmkFC, hliftFC, hindFC, Option.isSome_none, Bool.or_self]
      rfl
    have hFrEnv : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
        env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none :=
      ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hFresh0 _ hqFC,
       by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hFresh0 _ hmkFC,
       by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hFresh0 _ hliftFC,
       by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hFresh0 _ hindFC⟩
    obtain ⟨_, hAddQ, _, htr', hle⟩ :=
      lkEnvAddQuotPure_sound_trEnvCastB hTr0 hqiC hReflNameC hFrEnv hqOkC
    have hFindSplit : ∀ (e0 : LkEnv) (nm : LkName),
        ({ constants :=
             (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
             (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
             (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
             (lkStrName1 "Quot", .quotInfo lkQuotVal) :: e0.constants
         , quotInit := true, trustLevel := e0.trustLevel } : LkEnv).find? nm =
        if lkStrName2 "Quot" "ind" == nm then some (.quotInfo lkQuotIndVal)
        else if lkStrName2 "Quot" "lift" == nm then some (.quotInfo lkQuotLiftVal)
        else if lkStrName2 "Quot" "mk" == nm then some (.quotInfo lkQuotMkVal)
        else if lkStrName1 "Quot" == nm then some (.quotInfo lkQuotVal)
        else e0.find? nm := by
      intro e0 nm; unfold LkEnv.find?; simp only [List.find?_cons]
      by_cases h1 : (lkStrName2 "Quot" "ind" == nm) = true
      · simp [h1]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (lkStrName2 "Quot" "lift" == nm) = true
        · simp [h2]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (lkStrName2 "Quot" "mk" == nm) = true
          · simp [h3]
          · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : (lkStrName1 "Quot" == nm) = true <;> simp [h4]
    have hRel' : v2MiqLkEnvRel lkenv' lkenvC' := by
      subst hqOk
      refine ⟨rfl, fun nm => ?_, fun nm ci hf => ?_, fun nm ci hf => ?_⟩
      · rw [hFindSplit lkenv nm, hFindSplit lkenvC nm]
        split; · simp
        split; · simp
        split; · simp
        split; · simp
        exact hRel0.2.1 nm
      · rw [hFindSplit lkenv nm] at hf; rw [hFindSplit lkenvC nm]
        split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
        · rename_i hc1; rw [ite_eq_right hc1]
          split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
          · rename_i hc2; rw [ite_eq_right hc2]
            split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
            · rename_i hc3; rw [ite_eq_right hc3]
              split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
              · rename_i hc4; rw [ite_eq_right hc4]; exact hRel0.2.2.1 nm ci hf
      · rw [hFindSplit lkenvC nm] at hf; rw [hFindSplit lkenv nm]
        split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
        · rename_i hc1; rw [ite_eq_right hc1]
          split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
          · rename_i hc2; rw [ite_eq_right hc2]
            split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
            · rename_i hc3; rw [ite_eq_right hc3]
              split at hf <;> (try rename_i hc; rw [ite_eq_left hc]; exact Or.inr hf)
              · rename_i hc4; rw [ite_eq_right hc4]; exact hRel0.2.2.2 nm ci hf
    have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
      vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOkC)
    have hFr' := envFreshAligned_addQuot hFresh0 hAddQ
    have hLkCont : LkEnvContainsDecl lkenvC' .quotDecl := vEnvContainsDecl_to_lkEnv hFr' hVCont
    have hNat' : v2MiqNatInv hasNat (Env.DeclCicBridge.budQuot8 budSub) env.addQuot lkenv' := by
      intro hN; obtain ⟨hC, hB, iv, hIv⟩ := hNat0 hN
      have hNatNeQ : ∀ s, lkenv.find? s = none → (s == lkStrName1 "Nat") = false := fun s hs =>
        beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hs] at hIv; cases hIv
      refine ⟨hle.1 _ _ hC, ?_, iv, ?_⟩
      · dsimp only [Env.DeclCicBridge.budQuot8]
        rw [ite_eq_right (by intro h; rcases h with h | h | h <;>
              exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h),
            ite_eq_right (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))]
        exact hB
      subst hqOk; rw [hFindSplit lkenv (lkStrName1 "Nat")]
      simp [hNatNeQ _ hindF, hNatNeQ _ hliftF, hNatNeQ _ hmkF, hNatNeQ _ hqF, hIv]
    exact ⟨_, _, _, lkenvC', env.addQuot, htr'.wf_cast, htr', hRel', hFr', hle, hLkCont, hVCont,
      hNat'⟩

/-! ## 3. Concrete Multi-Inductive + Accepted `.quotDecl` `.lksf` Byte Streams & Proofs -/

/-- Helper encoding a `.lksf` stream where each decl entry is `Option SfDeclEnc` (`none` encodes
`.quotDecl` tag `4`). -/
@[expose] def v2MiqEncStream (names : List SfNameEnc) (lvls : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List (Option SfDeclEnc)) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 lvls.length ++
    sfPu32 exprs.length ++ sfPu32 decls.length ++
    names.flatMap sfEncName ++ lvls.flatMap sfEncLevel ++ exprs.flatMap sfEncExpr ++
    decls.flatMap fun od => match od with | none => sfPu8 4 | some d => sfEncDecl d

/-- Concrete `.lksf` bytes: `[Eq.{u}, .quotDecl]` (ACCEPTED `.quotDecl`, `rc = 0` path!). -/
@[expose] def v2MiqEqQuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "Eq", .str 2 "refl", .str 0 "α", .str 0 "a", .str 0 "b"]
    [.zero, .param 1]
    [.sort 0, .sort 1, .const 2 [1], .bvar 0, .bvar 1,
     .forallE 6 4 0 0, .forallE 5 3 5 0, .forallE 4 1 6 0,
     .app 2 4, .app 8 3, .app 9 3,
     .forallE 5 3 10 0, .forallE 4 1 11 0]
    [some (.inductDecl [1] 2 0 [(2, 7, [(3, 12)])]), none]

/-- Concrete `.lksf` bytes: `[idProp, idPropThm, Eq.{u}, .quotDecl]` (mixed non-ind + `Eq` +
accepted `.quotDecl`!). -/
@[expose] def v2MiqMixedEqQuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "Eq", .str 2 "refl", .str 0 "α", .str 0 "a", .str 0 "b",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .param 1]
    [.sort 0, .sort 1, .const 2 [1], .bvar 0, .bvar 1,
     .forallE 6 4 0 0, .forallE 5 3 5 0, .forallE 4 1 6 0,
     .app 2 4, .app 8 3, .app 9 3,
     .forallE 5 3 10 0, .forallE 4 1 11 0,
     .forallE 9 0 0 0, .lam 9 0 3 0,
     .forallE 10 3 4 0, .forallE 9 0 15 0, .lam 10 3 3 0, .lam 9 0 17 0]
    [some (.defnDecl 7 [] 13 14 0 0 1), some (.thmDecl 8 [] 16 18),
     some (.inductDecl [1] 2 0 [(2, 7, [(3, 12)])]), none]

/-- Concrete `.lksf` bytes: `[False, MyNat, MyList.{u}, Eq.{u}, .quotDecl]` (4 inductives +
accepted `.quotDecl`!). -/
@[expose] def v2MiqMulti4EqQuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "MyNat", .str 3 "zero", .str 3 "succ", .str 0 "n",
     .str 0 "MyList", .str 7 "nil", .str 7 "cons", .str 0 "α", .str 0 "hd", .str 0 "tl",
     .str 0 "Eq", .str 13 "refl", .str 0 "a", .str 0 "b"]
    [.zero, .succ 0, .param 1, .succ 2]
    [.sort 0, .sort 1, .sort 2, .sort 3,
     .const 3 [], .forallE 6 4 4 0,
     .const 7 [2], .bvar 0, .bvar 1, .bvar 2,
     .app 6 7, .app 6 8, .app 6 9,
     .forallE 10 3 3 0, .forallE 10 3 10 1,
     .forallE 12 11 12 0, .forallE 11 7 15 0, .forallE 10 3 16 1,
     .const 13 [2],
     .forallE 16 8 0 0, .forallE 15 7 19 0, .forallE 10 2 20 0,
     .app 18 8, .app 22 7, .app 23 7,
     .forallE 15 7 24 0, .forallE 10 2 25 0]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 4), (5, 5)])]),
     some (.inductDecl [1] 1 0 [(7, 13, [(8, 14), (9, 17)])]),
     some (.inductDecl [1] 2 0 [(13, 21, [(14, 26)])]),
     none]

/-- Concrete `.lksf` bytes: `[False, Nat, String, ByteArray, Eq.{u}]` (exact 5-inductive core of
`bs_kissat`!). -/
@[expose] def v2MiqKissatCore5LksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "Nat", .str 3 "zero", .str 3 "succ", .str 0 "a",
     .str 0 "String", .str 7 "mk",
     .str 0 "ByteArray", .str 9 "mk",
     .str 0 "Eq", .str 11 "refl", .str 0 "α", .str 0 "b"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 3 [], .forallE 6 3 3 0,
     .const 7 [], .forallE 6 3 5 0,
     .const 9 [], .forallE 6 3 7 0,
     .const 11 [2], .bvar 0, .bvar 1,
     .forallE 14 11 0 0, .forallE 6 10 12 0, .forallE 13 2 13 0,
     .app 9 11, .app 15 10, .app 16 10,
     .forallE 6 10 17 0, .forallE 13 2 18 0]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 3), (5, 4)])]),
     some (.inductDecl [] 0 0 [(7, 1, [(8, 6)])]),
     some (.inductDecl [] 0 0 [(9, 1, [(10, 8)])]),
     some (.inductDecl [1] 2 0 [(11, 14, [(12, 19)])])]

/-- Concrete `.lksf` bytes: `[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` (5-inductive
`bs_kissat` core + accepted `.quotDecl`!). -/
@[expose] def v2MiqKissatCore5QuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "Nat", .str 3 "zero", .str 3 "succ", .str 0 "a",
     .str 0 "String", .str 7 "mk",
     .str 0 "ByteArray", .str 9 "mk",
     .str 0 "Eq", .str 11 "refl", .str 0 "α", .str 0 "b"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 3 [], .forallE 6 3 3 0,
     .const 7 [], .forallE 6 3 5 0,
     .const 9 [], .forallE 6 3 7 0,
     .const 11 [2], .bvar 0, .bvar 1,
     .forallE 14 11 0 0, .forallE 6 10 12 0, .forallE 13 2 13 0,
     .app 9 11, .app 15 10, .app 16 10,
     .forallE 6 10 17 0, .forallE 13 2 18 0]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 3), (5, 4)])]),
     some (.inductDecl [] 0 0 [(7, 1, [(8, 6)])]),
     some (.inductDecl [] 0 0 [(9, 1, [(10, 8)])]),
     some (.inductDecl [1] 2 0 [(11, 14, [(12, 19)])]),
     none]

/-- Concrete `.lksf` bytes: `[idProp, idPropThm, MyNat, MyList.{u}]` (mixed non-ind +
multi-inductive!). -/
@[expose] def v2MiqMixedMulti2LksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "MyNat", .str 2 "zero", .str 2 "succ", .str 0 "n",
     .str 0 "MyList", .str 6 "nil", .str 6 "cons", .str 0 "α", .str 0 "hd", .str 0 "tl",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .succ 0, .param 1, .succ 2]
    [.sort 0, .sort 1, .sort 3,
     .const 2 [], .forallE 5 3 3 0,
     .const 6 [2], .bvar 0, .bvar 1, .bvar 2,
     .app 5 6, .app 5 7, .app 5 8,
     .forallE 9 2 2 0, .forallE 9 2 9 1,
     .forallE 11 10 11 0, .forallE 10 6 14 0, .forallE 9 2 15 1,
     .forallE 14 0 0 0, .lam 14 0 6 0,
     .forallE 15 6 7 0, .forallE 14 0 19 0, .lam 15 6 6 0, .lam 14 0 21 0]
    [some (.defnDecl 12 [] 17 18 0 0 1), some (.thmDecl 13 [] 20 22),
     some (.inductDecl [] 0 0 [(2, 1, [(3, 3), (4, 4)])]),
     some (.inductDecl [1] 1 0 [(6, 12, [(7, 13), (8, 16)])])]

/-- Concrete `.lksf` bytes: `[.quotDecl]` without `Eq` (safely rejected with `rc ≠ 0`, in
domain!). -/
@[expose] def v2MiqQuotNoEqLksfBytes : List UInt8 :=
  v2MiqEncStream [.anon] [] [] [none]

theorem v2Miq_eqQuot_decode :
    sfDecodeFilePure v2MiqEqQuotLksfBytes = some [v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2Miq_mixedEqQuot_decode :
    sfDecodeFilePure v2MiqMixedEqQuotLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2Miq_multi4EqQuot_decode :
    sfDecodeFilePure v2MiqMulti4EqQuotLksfBytes =
      some [v2All5ZeroHypFalseDecl, v2All5ZeroHypMyNatDecl, v2All5ZeroHypMyListDecl,
        v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2Miq_kissatCore5_decode :
    sfDecodeFilePure v2MiqKissatCore5LksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl,
        v2MiqEqDecl] := by t_kernel_rfl

theorem v2Miq_kissatCore5Quot_decode :
    sfDecodeFilePure v2MiqKissatCore5QuotLksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2MiqByteArrayDecl,
        v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2Miq_mixedMulti2_decode :
    sfDecodeFilePure v2MiqMixedMulti2LksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2All5ZeroHypMyNatDecl,
        v2All5ZeroHypMyListDecl] := by t_kernel_rfl

theorem v2Miq_quotNoEq_decode :
    sfDecodeFilePure v2MiqQuotNoEqLksfBytes = some [.quotDecl] := by t_kernel_rfl

theorem v2Miq_dom_of_decode_some {bs : List UInt8} {ds : List LkDecl}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = some ds) (hStr : v2MiqStream ds = true) :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataMultiIndQuotDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; exact hStr

theorem v2Miq_dom_of_decode_none {bs : List UInt8}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = none) :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataMultiIndQuotDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; rfl

theorem v2Miq_eqQuot_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqEqQuotLksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_eqQuot_decode (by t_kernel_rfl)

theorem v2Miq_mixedEqQuot_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMixedEqQuotLksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_mixedEqQuot_decode (by t_kernel_rfl)

theorem v2Miq_multi4EqQuot_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMulti4EqQuotLksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_multi4EqQuot_decode (by t_kernel_rfl)

theorem v2Miq_kissatCore5_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqKissatCore5LksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_kissatCore5_decode (by t_kernel_rfl)

theorem v2Miq_kissatCore5Quot_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqKissatCore5QuotLksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_kissatCore5Quot_decode (by t_kernel_rfl)

theorem v2Miq_mixedMulti2_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqMixedMulti2LksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_mixedMulti2_decode (by t_kernel_rfl)

theorem v2Miq_quotNoEq_dom :
    lkSfV2SingleFileStd3NoMDataMultiIndQuotDom (1024 * 1024) maxNativeArenaBytes
      #[v2MiqQuotNoEqLksfBytes] = true :=
  v2Miq_dom_of_decode_some (by t_kernel_rfl) v2Miq_quotNoEq_decode (by t_kernel_rfl)

theorem v2Miq_polyPropEq_wire_ok :
    v2MiqIsCanonEqDecl (.inductDecl [lkStrName1 "u"] 2
      [v2All5ZeroHypWireFlags v2PolyPropEqLkIt] false) = true := by t_kernel_rfl

end

#assert_std3 v2MiqEqIt
#assert_std3 v2MiqEqDecl
#assert_std3 v2MiqNatIt
#assert_std3 v2MiqNatDecl
#assert_std3 v2MiqStringIt
#assert_std3 v2MiqStringDecl
#assert_std3 v2MiqByteArrayIt
#assert_std3 v2MiqByteArrayDecl
#assert_std3 v2MiqIsCanonEqDecl
#assert_std3 v2MiqIsCanonNatDecl
#assert_std3 v2MiqIsCanonStringDecl
#assert_std3 v2MiqIsCanonByteArrayDecl
#assert_std3 v2MiqDeclDeclaresEqRefl
#assert_std3 v2MiqExtraIndDecl
#assert_std3 v2MiqIndDecl
#assert_std3 v2MiqPhase2Stream
#assert_std3 v2MiqStreamAux
#assert_std3 v2MiqStream
#assert_std3 lkSfV2SingleFileStd3NoMDataMultiIndQuotDom
#assert_std3 lkSfV2SingleFileStd3NoMDataMultiIndQuotDom_props
#assert_std3 v2MiqPhase2Stream_of_all_tail
#assert_std3 v2All5ZeroHypStream_to_miqAux
#assert_std3 v2All5ZeroHypStream_to_miq
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5ZeroHypDom_sub_multiIndQuot
#assert_std3 v2MiqLkEnvRel
#assert_std3 v2MiqNatInv
#assert_std3 v2MiqNoEqReflInv
#assert_std3 v2MiqLkEnvRel_refl
#assert_std3 v2MiqLkEnvRel_envFreshAligned
#assert_std3 v2MiqLkEnvRel_trExprS
#assert_std3 v2Miq_vExprToLkExpr_tr
#assert_std3 v2Miq_indStep_canonicalize
#assert_std3 v2Miq_quotStep_canonicalize
#assert_std3 v2MiqEncStream
#assert_std3 v2MiqEqQuotLksfBytes
#assert_std3 v2MiqMixedEqQuotLksfBytes
#assert_std3 v2MiqMulti4EqQuotLksfBytes
#assert_std3 v2MiqKissatCore5LksfBytes
#assert_std3 v2MiqKissatCore5QuotLksfBytes
#assert_std3 v2MiqMixedMulti2LksfBytes
#assert_std3 v2MiqQuotNoEqLksfBytes
#assert_std3 v2Miq_eqQuot_decode
#assert_std3 v2Miq_mixedEqQuot_decode
#assert_std3 v2Miq_multi4EqQuot_decode
#assert_std3 v2Miq_kissatCore5_decode
#assert_std3 v2Miq_kissatCore5Quot_decode
#assert_std3 v2Miq_mixedMulti2_decode
#assert_std3 v2Miq_quotNoEq_decode
#assert_std3 v2Miq_dom_of_decode_some
#assert_std3 v2Miq_dom_of_decode_none
#assert_std3 v2Miq_eqQuot_dom
#assert_std3 v2Miq_mixedEqQuot_dom
#assert_std3 v2Miq_multi4EqQuot_dom
#assert_std3 v2Miq_kissatCore5_dom
#assert_std3 v2Miq_kissatCore5Quot_dom
#assert_std3 v2Miq_mixedMulti2_dom
#assert_std3 v2Miq_quotNoEq_dom
#assert_std3 v2Miq_polyPropEq_wire_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
