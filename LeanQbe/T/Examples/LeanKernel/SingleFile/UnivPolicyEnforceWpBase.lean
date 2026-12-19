/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Decidable Policy Checkers, Safe Mode-V Domain, & Step-Indexed Soundness
(`SingleFile/UnivPolicyEnforceWpBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) foundation for Wave-E `SF-E2c`:

1. **Decidable Safe Mode-V Arena Domain (`sfUnivModeVArenaDomChecked`):**
   - Tightens `sfUnivModeVArenaDom` with `8 ≤ mv.length` and exact `hMvTl : 32 ≤ tl ∧ tl ≤ 16777216
     → tl ≤ mv.length` (matching `SF-D2`'s `lk_sf_check_arena_native_modeV_hbody_castB_bridge`).
   - Proves **`sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true`** unconditionally!
2. **Decidable `Sort 0..6`, Canonical-`std3` Axiom (`SF-1a`), Hook-Safety, & Stream Checkers:**
   - `lkLevelMaxEval` / `sfCheckDeclLevelsLe6Bool` → `LkDeclLevelsBound (· ≤ 8)` for `Sort 0..6`.
   - `sfCheckAxiomCanonStd3Bool` backed directly by `SF-1a`'s `roConstInfoIsCanonStd3Axiom`
     (`sfCheckAxiomCanonStd3Bool av = true ↔ LkAxiomIsCanonStd3 av`).
   - Stateless checker `sfCheckStatelessStreamPolicyBool` → `sfUnivStreamPolicyOk`.
   - Step-indexed checker `sfCheckStreamPolicyBool` (tracking declared names & canonical `Eq`,
     supporting all 4 canonical prelude hook inductives `False`, `Eq`, `Iff`, `Nonempty` and
     `.quotDecl`) → shared step lemma `sfCheckDeclsPolicyAux_step_sound` & soundness into
     `SF-3b`/`SF-D2`'s `SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase

open _root_.Std
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
  hiding sfIsBadLksfHeader sfStreamDefP0
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivPolicyEnforceWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Decidable Safe Mode-V Arena Domain (`sfUnivModeVArenaDomChecked`) -/

/-- Decidable `LKMV` 8-byte header bounds check matching `SF-D2`'s
`lk_sf_check_arena_native_modeV_hbody_castB_bridge` (`hMv8` & `hMvTl`):
requires `8 ≤ mv.length` and `32 ≤ tl ∧ tl ≤ 16777216 → tl ≤ mv.length` for `univDecU64 mv`. -/
@[expose] def sfMvHeaderSafeBool (mv : List UInt8) : Bool :=
  match univDecU64 mv with
  | none => false
  | some (tl, _) => !(decide (32 ≤ tl) && decide (tl ≤ 16777216)) || decide (tl ≤ mv.length)

/-- **Decidable Safe Mode-V Arena Domain (`sfUnivModeVArenaDomChecked`)**:
tightens `sfUnivModeVArenaDom` with `8 ≤ mv.length` and `sfMvHeaderSafeBool mv`, directly
discharging BOTH `hMv8` AND `hMvTl` required by `SF-D2`'s
`lk_sf_check_arena_native_modeV_hbody_castB_bridge`! -/
@[expose] def sfUnivModeVArenaDomChecked : NativeDom :=
  lkSfArenaDom (lkSfArenaAbiModeV sfSlabLen) sfSlabLen (fun ins =>
    decide (ins.size = 2) &&
    match ins[1]? with
    | none => false
    | some mv => decide (8 ≤ mv.length) && sfMvHeaderSafeBool mv)

theorem sfUnivModeVArenaDomChecked_implies_arenaDom (ins : NativeInputs)
    (h : sfUnivModeVArenaDomChecked ins = true) :
    nativeArenaDom (lkSfArenaAbiModeV sfSlabLen) maxNativeArenaBytes ins = true :=
  (lkSfArenaDom_implies_arenaDom h).1

theorem sfUnivModeVArenaDomChecked_implies_modeVDom (ins : NativeInputs)
    (h : sfUnivModeVArenaDomChecked ins = true) :
    sfUnivModeVArenaDom ins = true := by
  have ⟨hA, h4k, hEx⟩ := lkSfArenaDom_implies_arenaDom h
  simp only [Bool.and_eq_true] at hEx
  unfold sfUnivModeVArenaDom lkSfArenaDom
  simp only [Bool.and_eq_true]
  exact ⟨⟨hA, decide_eq_true h4k⟩, hEx.1⟩

/-- Direct extractor of `ins.size = 2`, `hMv8`, and `hMvTl` from `sfUnivModeVArenaDomChecked`. -/
theorem sfUnivModeVArenaDomChecked_extract_guards {ins : NativeInputs}
    (h : sfUnivModeVArenaDomChecked ins = true) :
    ins.size = 2 ∧
    8 ≤ ins[1]!.length ∧
    ∀ tl rest, univDecU64 ins[1]! = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ ins[1]!.length := by
  have ⟨_, _, hEx⟩ := lkSfArenaDom_implies_arenaDom h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEx
  obtain ⟨hsz, hmv⟩ := hEx
  have hget1 : ins[1]? = some ins[1]! := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos ins 1 (by omega)]
  rw [hget1] at hmv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmv
  refine ⟨hsz, hmv.1, fun tl rest hdec h32 hmax => ?_⟩
  have hs := hmv.2
  unfold sfMvHeaderSafeBool at hs
  rw [hdec] at hs
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at hs
  rcases hs with (hbad | hbad) | hok
  · exact absurd h32 hbad
  · exact absurd hmax hbad
  · exact hok

private theorem univDecU64_eq_decodeU64LE {bs : List UInt8} (h8 : 8 ≤ bs.length) :
    ∃ rest, univDecU64 bs = some (decodeU64LE bs, rest) := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h8)
  refine ⟨rest, ?_⟩
  unfold univDecU64 decodeU64LE
  simp only [List.take_succ_cons, List.take_zero, List.foldr_cons, List.foldr_nil,
    Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem sfUnivModeVArenaDomChecked_of_lens {bs mv : List UInt8}
    (hlen : bs.length + mv.length + sfSlabLen + 8 ≤ maxNativeArenaBytes)
    (h8 : 8 ≤ mv.length)
    (htl : ∀ tl rest, univDecU64 mv = some (tl, rest) → 32 ≤ tl → tl ≤ 16777216 →
      tl ≤ mv.length) :
    sfUnivModeVArenaDomChecked #[bs, mv] = true := by
  have hmvDom := sfUnivModeVArenaDom_of_lens hlen
  have ⟨hA, h4k, _⟩ := lkSfArenaDom_implies_arenaDom hmvDom
  unfold sfUnivModeVArenaDomChecked lkSfArenaDom
  simp only [Bool.and_eq_true]
  refine ⟨⟨hA, decide_eq_true h4k⟩, decide_eq_true rfl, ?_⟩
  change (decide (8 ≤ mv.length) && sfMvHeaderSafeBool mv) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h8, ?_⟩
  obtain ⟨rest, hdec⟩ := univDecU64_eq_decodeU64LE h8
  unfold sfMvHeaderSafeBool; rw [hdec]
  by_cases hc : 32 ≤ decodeU64LE mv ∧ decodeU64LE mv ≤ 16777216
  · have hle := htl (decodeU64LE mv) rest hdec hc.1 hc.2
    simp [hle]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    left; by_cases h1 : 32 ≤ decodeU64LE mv
    · right; exact fun h2 => hc ⟨h1, h2⟩
    · left; exact h1

/-- **Unconditional Concrete Safe Mode-V Domain Proof (`0` hyps!)**:
`#[bs_kissat, mv_kissat]` satisfies `sfUnivModeVArenaDomChecked` (`8 ≤ mv_kissat.length` and
`decodeU64LE mv_kissat = mv_kissat.length`)! -/
theorem sfUnivModeVArenaDomChecked_bs_mv_kissat :
    sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true := by
  have h8 : 8 ≤ mv_kissat.length := by
    unfold mv_kissat kwEncLkmvBlob sfPu64 sfPu32
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨_, _, hHdr, _, _, _, _⟩ := mv_kissat_decode_ok
  refine sfUnivModeVArenaDomChecked_of_lens bs_kissat_mv_kissat_arena_fits h8 ?_
  intro tl rest hdec _ _
  obtain ⟨rest', hdec'⟩ := univDecU64_eq_decodeU64LE h8
  rw [hdec'] at hdec
  have htlEq : tl = decodeU64LE mv_kissat := (Prod.mk.inj (Option.some.inj hdec)).1.symm
  rw [htlEq, hHdr]; exact Nat.le_refl _

/-! ## 2. Decidable Universe-Ceiling (`Sort 0..6`), Hook-Safety, & Stream Policy Checkers -/

/-- Sound syntactic upper bound on `LkLevel` evaluation when all level params are `≤ pMax`. -/
@[expose] def lkLevelMaxEval (lps : List LkName) (pMax : Nat) : LkLevel → Option Nat
  | .zero => some 0
  | .succ u => (lkLevelMaxEval lps pMax u).map (· + 1)
  | .max u v => do
      let a ← lkLevelMaxEval lps pMax u
      let b ← lkLevelMaxEval lps pMax v
      some (Nat.max a b)
  | .imax u v => do
      let a ← lkLevelMaxEval lps pMax u
      let b ← lkLevelMaxEval lps pMax v
      some (if b == 0 then 0 else Nat.max a b)
  | .param nm =>
      match lkLookupParamIdx lps nm with
      | some _ => some pMax
      | none => none
  | .mvar _ => none

theorem lkLevelMaxEval_sound {lps : List LkName} {pMax : Nat} {v : Nat → Nat}
    (hv : ∀ i < lps.length, v i ≤ pMax) :
    ∀ {uE : LkLevel} {m : Nat} {u' : VLevel},
      lkLevelMaxEval lps pMax uE = some m →
      lkLevelToVLevel lps uE = some u' →
      u'.eval v ≤ m
  | .zero, _, _, hm, hu => by
    simp only [lkLevelMaxEval, Option.some.injEq] at hm
    simp only [lkLevelToVLevel, Option.some.injEq] at hu
    subst hm; subst hu; exact Nat.le_refl 0
  | .succ u, _, _, hm, hu => by
    simp only [lkLevelMaxEval, Option.map_eq_some_iff] at hm
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at hu
    rcases hm with ⟨m0, hm0, rfl⟩; rcases hu with ⟨u0, hu0, rfl⟩
    have ih := lkLevelMaxEval_sound hv hm0 hu0
    simp only [VLevel.eval]; omega
  | .max u w, _, _, hm, hu => by
    unfold lkLevelMaxEval at hm; unfold lkLevelToVLevel at hu
    cases ha : lkLevelMaxEval lps pMax u with
    | none => rw [ha] at hm; cases hm
    | some a =>
      cases hb : lkLevelMaxEval lps pMax w with
      | none => rw [ha, hb] at hm; cases hm
      | some b =>
        rw [ha, hb] at hm; injection hm with hmEq; subst hmEq
        cases hu0 : lkLevelToVLevel lps u with
        | none => rw [hu0] at hu; cases hu
        | some u'0 =>
          cases hw0 : lkLevelToVLevel lps w with
          | none => rw [hu0, hw0] at hu; cases hu
          | some w'0 =>
            rw [hu0, hw0] at hu; injection hu with huEq; subst huEq
            have ih1 := lkLevelMaxEval_sound hv ha hu0
            have ih2 := lkLevelMaxEval_sound hv hb hw0
            simp only [VLevel.eval]
            exact Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_max_left _ _),
              Nat.le_trans ih2 (Nat.le_max_right _ _)⟩
  | .imax u w, _, _, hm, hu => by
    unfold lkLevelMaxEval at hm; unfold lkLevelToVLevel at hu
    cases ha : lkLevelMaxEval lps pMax u with
    | none => rw [ha] at hm; cases hm
    | some a =>
      cases hb : lkLevelMaxEval lps pMax w with
      | none => rw [ha, hb] at hm; cases hm
      | some b =>
        rw [ha, hb] at hm; injection hm with hmEq; subst hmEq
        cases hu0 : lkLevelToVLevel lps u with
        | none => rw [hu0] at hu; cases hu
        | some u'0 =>
          cases hw0 : lkLevelToVLevel lps w with
          | none => rw [hu0, hw0] at hu; cases hu
          | some w'0 =>
            rw [hu0, hw0] at hu; injection hu with huEq; subst huEq
            have ih1 := lkLevelMaxEval_sound hv ha hu0
            have ih2 := lkLevelMaxEval_sound hv hb hw0
            simp only [VLevel.eval]
            by_cases hb0 : b = 0
            · subst hb0; have hwz : w'0.eval v = 0 := Nat.eq_zero_of_le_zero ih2; simp [hwz]
            · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
              split
              · exact Nat.zero_le _
              · exact Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_max_left _ _),
                  Nat.le_trans ih2 (Nat.le_max_right _ _)⟩
  | .param nm, _, _, hm, hu => by
    simp only [lkLevelMaxEval] at hm; simp only [lkLevelToVLevel] at hu
    cases hlk : lkLookupParamIdx lps nm with
    | none => rw [hlk] at hm; cases hm
    | some idx =>
      rw [hlk] at hm hu
      simp only [Option.some.injEq] at hm; subst hm
      simp only [Option.map_some, Option.some.injEq] at hu; subst hu
      exact hv idx (lkLookupParamIdx_lt hlk)
  | .mvar _, _, _, hm, _ => by cases hm

/-- Decidable check that every `.sort u` in `e` evaluates to `≤ 6` (so `u + 2 ≤ 8`). -/
@[expose] def sfCheckExprLevelsLe6Bool (lps : List LkName) (pMax : Nat) : LkExpr → Bool
  | .sort uE =>
      match lkLevelMaxEval lps pMax uE with
      | some m => decide (m ≤ 6)
      | none => false
  | .app f a => sfCheckExprLevelsLe6Bool lps pMax f && sfCheckExprLevelsLe6Bool lps pMax a
  | .lam _ d b _ => sfCheckExprLevelsLe6Bool lps pMax d && sfCheckExprLevelsLe6Bool lps pMax b
  | .forallE _ d b _ => sfCheckExprLevelsLe6Bool lps pMax d && sfCheckExprLevelsLe6Bool lps pMax b
  | .letE _ t val b _ =>
      sfCheckExprLevelsLe6Bool lps pMax t && sfCheckExprLevelsLe6Bool lps pMax val &&
      sfCheckExprLevelsLe6Bool lps pMax b
  | .mdata _ ch => sfCheckExprLevelsLe6Bool lps pMax ch
  | .proj _ _ e => sfCheckExprLevelsLe6Bool lps pMax e
  | .const _ _ | .bvar _ | .fvar _ | .mvar _ | .lit _ => true

theorem sfCheckExprLevelsLe6Bool_sound {bud : VBudget} {env : Spec.VEnv}
    {lps : List LkName} {pMax : Nat} {v : Nat → Nat}
    (hv : ∀ i < lps.length, v i ≤ pMax)
    (hConstBud : ∀ nm us us', lkLevelsToVLevels lps us = some us' →
      env.constants (lkNameToVName nm) ≠ none →
      bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)))
    {e : LkExpr} (h : sfCheckExprLevelsLe6Bool lps pMax e = true) :
    LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e := by
  induction e with
  | sort uE =>
    intro u' hu'; unfold sfCheckExprLevelsLe6Bool at h
    cases hm : lkLevelMaxEval lps pMax uE with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      have hm6 : m ≤ 6 := of_decide_eq_true h
      have hle := lkLevelMaxEval_sound hv hm hu'; omega
  | const nm us => exact fun us' hus' hdec => hConstBud nm us us' hus' hdec
  | app _ _ ih1 ih2 =>
    simp only [sfCheckExprLevelsLe6Bool, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp only [sfCheckExprLevelsLe6Bool, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [sfCheckExprLevelsLe6Bool, Bool.and_eq_true] at h
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih h
  | bvar _ | fvar _ | mvar _ | lit _ => trivial

/-- Decidable `Sort 0..6` universe-ceiling checker across all checked expressions of an `LkDecl`. -/
@[expose] def sfCheckDeclLevelsLe6Bool (pMax : Nat) : LkDecl → Bool
  | .axDecl av => sfCheckExprLevelsLe6Bool av.toConstantVal.levelParams pMax av.toConstantVal.type
  | .defnDecl dv =>
      sfCheckExprLevelsLe6Bool dv.toConstantVal.levelParams pMax dv.toConstantVal.type &&
      sfCheckExprLevelsLe6Bool dv.toConstantVal.levelParams pMax dv.value
  | .thmDecl tv =>
      sfCheckExprLevelsLe6Bool tv.toConstantVal.levelParams pMax tv.toConstantVal.type &&
      sfCheckExprLevelsLe6Bool tv.toConstantVal.levelParams pMax tv.value
  | .opaqueDecl ov =>
      sfCheckExprLevelsLe6Bool ov.toConstantVal.levelParams pMax ov.toConstantVal.type &&
      sfCheckExprLevelsLe6Bool ov.toConstantVal.levelParams pMax ov.value
  | .quotDecl | .mutualDefnDecl _ | .inductDecl _ _ _ _ => true

private theorem getD_le_of_forall {us : List Nat} {pMax : Nat}
    (h : ∀ u ∈ us, u ≤ pMax) (i : Nat) (hi : i < us.length) : us.getD i 0 ≤ pMax := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h _ (List.getElem_mem hi)

/-- Soundness of `sfCheckDeclLevelsLe6Bool pMax` into `LkDeclLevelsBound (· ≤ 8)` for `Sort 0..6`!
-/
theorem sfCheckDeclLevelsLe6Bool_sound {bud : VBudget} {env : Spec.VEnv} {pMax : Nat}
    {d : LkDecl} (hchk : sfCheckDeclLevelsLe6Bool pMax d = true)
    (hConstBud : ∀ (lps : List LkName) (us : List Nat), us.length = lps.length →
      (∀ u ∈ us, u ≤ pMax) →
      ∀ nm lvls us', lkLevelsToVLevels lps lvls = some us' →
        env.constants (lkNameToVName nm) ≠ none →
        bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval (fun i => us.getD i 0)))) :
    LkDeclLevelsBound (fun k => k ≤ 8) bud env (fun us => ∀ u ∈ us, u ≤ pMax) d := by
  cases d with
  | axDecl av =>
    intro us hlen hok
    exact sfCheckExprLevelsLe6Bool_sound (fun i hi => getD_le_of_forall hok i (hlen ▸ hi))
      (hConstBud _ us hlen hok) hchk
  | defnDecl dv | thmDecl dv | opaqueDecl dv =>
    simp only [sfCheckDeclLevelsLe6Bool, Bool.and_eq_true] at hchk
    intro us hlen hok
    exact ⟨sfCheckExprLevelsLe6Bool_sound (fun i hi => getD_le_of_forall hok i (hlen ▸ hi))
      (hConstBud _ us hlen hok) hchk.1,
      sfCheckExprLevelsLe6Bool_sound (fun i hi => getD_le_of_forall hok i (hlen ▸ hi))
        (hConstBud _ us hlen hok) hchk.2⟩
  | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ => trivial

/-- Decidable canonical `<= std3` axiom checker backed directly by `SF-1a`'s
`roConstInfoIsCanonStd3Axiom`! -/
@[expose] def sfCheckAxiomCanonStd3Bool (av : LkAxiomVal) : Bool :=
  roConstInfoIsCanonStd3Axiom
    (.axInfo (lkConstValToRo av.toConstantVal) (if av.isUnsafe then 1#8 else 0#8))

theorem sfCheckAxiomCanonStd3Bool_iff (av : LkAxiomVal) :
    sfCheckAxiomCanonStd3Bool av = true ↔ LkAxiomIsCanonStd3 av :=
  roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff av

/-- Decidable non-hook name check (`lkNameToVName nm ∉ lkStdHookNames`). -/
@[expose] def sfCheckNameNotStdHook (nm : LkName) : Bool :=
  !(lkStdHookNames.contains (lkNameToVName nm))

private theorem sfCheckNameNotStdHook_ne {nm : LkName} (h : sfCheckNameNotStdHook nm = true) :
    lkNameToVName nm ≠ vNameEq ∧ lkNameToVName nm ≠ vNameIff ∧
    lkNameToVName nm ≠ vNameNonempty ∧ lkNameToVName nm ≠ vNameQuot ∧
    lkNameToVName nm ≠ vNameQuotMk ∧ lkNameToVName nm ≠ stdFalseName := by
  simp only [sfCheckNameNotStdHook, lkStdHookNames, List.contains_eq_mem,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem sfCheckNameNotStdHook_respectsStdHooks_defn {nm : LkName}
    (h : sfCheckNameNotStdHook nm = true) (uvars : Nat) (ty val : VExpr) :
    RespectsStdHooks (.defn (lkNameToVName nm) uvars ty val) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sfCheckNameNotStdHook_ne h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    (simp only [declDeclaredNames, List.mem_singleton] at hm; exact absurd hm.symm ‹_›)

theorem sfCheckNameNotStdHook_respectsStdHooks_thm {nm : LkName}
    (h : sfCheckNameNotStdHook nm = true) (uvars : Nat) (ty val : VExpr) :
    RespectsStdHooks (.thm (lkNameToVName nm) uvars ty val) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sfCheckNameNotStdHook_ne h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    (simp only [declDeclaredNames, List.mem_singleton] at hm; exact absurd hm.symm ‹_›)

/-- Decidable syntactic non-shadowing check for an inductive block (`LkInductNoHookShadow`). -/
@[expose] def sfCheckInductNoHookShadowBool (tys : List LkInductiveType) : Bool :=
  lkStdHookNames.all (fun nm => !((lkInductDeclaredNames tys).contains nm))

theorem sfCheckInductNoHookShadowBool_sound {tys : List LkInductiveType}
    (h : sfCheckInductNoHookShadowBool tys = true) : LkInductNoHookShadow tys := by
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp h nm hnm
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  exact h1 hmem

/-! ### Canonical Prelude Hook-Inductive Checkers & Generic `AddInduct` Builders -/

/-- Canonical `False` inductive AST matcher (`lps = []`, `np = 0`, `False : Prop`, `0` ctors). -/
@[expose] def sfCheckCanonFalseInductBool (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) : Bool :=
  lps.isEmpty && np == 0 &&
  match tys with
  | [it] => it.name == lkStrName1 "False" && it.type.eqv (.sort .zero) && it.ctors.isEmpty
  | _ => false

/-- Canonical `Eq.{u}` inductive AST matcher (alpha-invariant under `LkExpr.eqv`). -/
@[expose] def sfCheckCanonEqInductBool (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) : Bool :=
  np == 2 &&
  match lps, tys with
  | [u], [it] =>
      let eqTy := LkExpr.forallE .anonymous (.sort (.param u))
        (.forallE .anonymous (.bvar 0) (.forallE .anonymous (.bvar 1) (.sort .zero) .default)
          .default) .default
      let reflTy := LkExpr.forallE .anonymous (.sort (.param u))
        (.forallE .anonymous (.bvar 0)
          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0))
          .default) .default
      it.name == lkStrName1 "Eq" && it.type.eqv eqTy &&
      match it.ctors with
      | [c] => c.name == lkStrName2 "Eq" "refl" && c.type.eqv reflTy
      | _ => false
  | _, _ => false

/-- Canonical `Iff` inductive AST matcher (alpha-invariant under `LkExpr.eqv`). -/
@[expose] def sfCheckCanonIffInductBool (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) : Bool :=
  lps.isEmpty && np == 2 &&
  match tys with
  | [it] =>
      let iffTy := LkExpr.forallE .anonymous (.sort .zero)
        (.forallE .anonymous (.sort .zero) (.sort .zero) .default) .default
      let introTy := LkExpr.forallE .anonymous (.sort .zero)
        (.forallE .anonymous (.sort .zero)
          (.forallE .anonymous (.forallE .anonymous (.bvar 1) (.bvar 1) .default)
            (.forallE .anonymous (.forallE .anonymous (.bvar 1) (.bvar 3) .default)
              (.app (.app (.const (lkStrName1 "Iff") []) (.bvar 3)) (.bvar 2)) .default)
            .default) .default) .default
      it.name == lkStrName1 "Iff" && it.type.eqv iffTy &&
      match it.ctors with
      | [c] => c.name == lkStrName2 "Iff" "intro" && c.type.eqv introTy
      | _ => false
  | _ => false

/-- Canonical `Nonempty.{u}` inductive AST matcher (alpha-invariant under `LkExpr.eqv`). -/
@[expose] def sfCheckCanonNonemptyInductBool (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) : Bool :=
  np == 1 &&
  match lps, tys with
  | [u], [it] =>
      let neTy := LkExpr.forallE .anonymous (.sort (.param u)) (.sort .zero) .default
      let introTy := LkExpr.forallE .anonymous (.sort (.param u))
        (.forallE .anonymous (.bvar 0)
          (.app (.const (lkStrName1 "Nonempty") [.param u]) (.bvar 1)) .default) .default
      it.name == lkStrName1 "Nonempty" && it.type.eqv neTy &&
      match it.ctors with
      | [c] => c.name == lkStrName2 "Nonempty" "intro" && c.type.eqv introTy
      | _ => false
  | _, _ => false

end

/-! ### Generic `AddInduct` Builder Requiring ONLY `hConstsDom` + Name Freshness -/

private def peVLevelToLkLevel (lps : List LkName) : VLevel → LkLevel
  | .zero => .zero
  | .succ u => .succ (peVLevelToLkLevel lps u)
  | .max u v => .max (peVLevelToLkLevel lps u) (peVLevelToLkLevel lps v)
  | .imax u v => .imax (peVLevelToLkLevel lps u) (peVLevelToLkLevel lps v)
  | .param i => .param (lps.getD i .anonymous)

private def peVExprToLkExpr (lps : List LkName) : VExpr → LkExpr
  | .bvar i => .bvar i
  | .sort l => .sort (peVLevelToLkLevel lps l)
  | .const nm ls => .const (vNameToLkName nm) (ls.map (peVLevelToLkLevel lps))
  | .app f a => .app (peVExprToLkExpr lps f) (peVExprToLkExpr lps a)
  | .lam dom body => .lam .anonymous (peVExprToLkExpr lps dom) (peVExprToLkExpr lps body) .default
  | .forallE dom body =>
      .forallE .anonymous (peVExprToLkExpr lps dom) (peVExprToLkExpr lps body) .default

private theorem pe_lkLookupParamIdx_getD {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {i : Nat}, i < lps.length → lkLookupParamIdx lps (lps.getD i .anonymous) = some i := by
  induction lps with
  | nil => intro _ hi; cases hi
  | cons p ps ih =>
    intro i hi; obtain ⟨hpNot, hndPs⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [lkLookupParamIdx, List.getD]
    | succ j =>
      have hj : j < ps.length := Nat.lt_of_succ_lt_succ hi
      have hmem : ps.getD j .anonymous ∈ ps := by
        simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hne : p ≠ ps.getD j .anonymous := fun heq => hpNot (heq ▸ hmem)
      change (if p == ps.getD j .anonymous then some 0
        else (lkLookupParamIdx ps (ps.getD j .anonymous)).map (· + 1)) = some (j + 1)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, ih hndPs hj, Option.map_some]

private theorem pe_lkLevelToVLevel_inv {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {l : VLevel}, l.WF lps.length → lkLevelToVLevel lps (peVLevelToLkLevel lps l) = some l
  | .zero, _ => rfl
  | .succ u, hu => by
      have ih := pe_lkLevelToVLevel_inv hnd (l := u) hu
      simp [peVLevelToLkLevel, lkLevelToVLevel, ih]
  | .max u v, ⟨hu, hv⟩ => by
      simp [peVLevelToLkLevel, lkLevelToVLevel,
        pe_lkLevelToVLevel_inv hnd hu, pe_lkLevelToVLevel_inv hnd hv]
  | .imax u v, ⟨hu, hv⟩ => by
      simp [peVLevelToLkLevel, lkLevelToVLevel,
        pe_lkLevelToVLevel_inv hnd hu, pe_lkLevelToVLevel_inv hnd hv]
  | .param i, hi => by
      rw [peVLevelToLkLevel, lkLevelToVLevel, pe_lkLookupParamIdx_getD hnd hi]; rfl

private theorem pe_lkLevelsToVLevels_inv {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF lps.length) →
      lkLevelsToVLevels lps (ls.map (peVLevelToLkLevel lps)) = some ls
  | [], _ => rfl
  | l :: ls, h => by
      simp only [List.map_cons, lkLevelsToVLevels,
        pe_lkLevelToVLevel_inv hnd (h l List.mem_cons_self),
        pe_lkLevelsToVLevels_inv hnd (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private def PePureLamCtx (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ i < k, Δ.lookupBVar i = some (.bvar i)

private theorem pe_pureLamCtx_pushLam {k : Nat} {Δ : VLCtx} (h : PePureLamCtx k Δ) (ty : VExpr) :
    PePureLamCtx (k + 1) (Δ.pushLam none ty) := by
  intro i hi; cases i with
  | zero => rfl
  | succ j =>
    have hj := h j (Nat.lt_of_succ_lt_succ hi)
    simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at hj ⊢; rw [hj]; rfl

private theorem pe_vExprToLkExpr_trExprS {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hnd : lps.Nodup) :
    ∀ {e : VExpr} {k : Nat} {Δ : VLCtx}, PePureLamCtx k Δ → e.WF lps.length k →
      TrExprS env lkenv lps Δ (peVExprToLkExpr lps e) e
  | .bvar i, _, _, hΔ, hwf => .bvar (hΔ i hwf.2)
  | .sort l, _, _, _, hwf => .sort (pe_lkLevelToVLevel_inv hnd hwf.1)
  | .const nm ls, _, Δ, _, hwf => by
      have h := TrExprS.const (env := env) (lkenv := lkenv) (Δ := Δ) (nm := vNameToLkName nm)
        (pe_lkLevelsToVLevels_inv hnd hwf.1)
      rwa [lkNameToVName_vNameToLkName] at h
  | .app f a, _, _, hΔ, hwf =>
      .app (pe_vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
        (pe_vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.2, hwf.2.2⟩)
  | .lam dom body, _, _, hΔ, hwf =>
      .lam (pe_vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
        (pe_vExprToLkExpr_trExprS hnd (pe_pureLamCtx_pushLam hΔ dom) ⟨hwf.1.2, hwf.2.2⟩)
  | .forallE dom body, _, _, hΔ, hwf =>
      .forallE (pe_vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
        (pe_vExprToLkExpr_trExprS hnd (pe_pureLamCtx_pushLam hΔ dom) ⟨hwf.1.2, hwf.2.2⟩)

private theorem lkName_num_ne_self : ∀ (u : LkName) (n : Nat), LkName.num u n ≠ u
  | .anonymous, _, h => by cases h
  | .str _ _, _, h => by cases h
  | .num p m, _, h => by injection h with hp _; exact lkName_num_ne_self p m hp

private theorem pe_nodup_sing {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

private theorem pe_list_find?_none_of_all_false {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = false) → xs.find? p = none
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [List.find?_cons, hall x List.mem_cons_self]
    exact pe_list_find?_none_of_all_false (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem pe_list_find?_append_right_of_none {α : Type} {p : α → Bool} :
    ∀ {xs ys : List α}, xs.find? p = none → (xs ++ ys).find? p = ys.find? p
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [List.find?_cons] at h
    cases hx : p x with
    | true => rw [hx] at h; cases h
    | false =>
      rw [hx] at h; simp only [List.cons_append, List.find?_cons, hx]
      exact pe_list_find?_append_right_of_none h

private theorem pe_list_find?_append_left_some {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs ys : List α}, xs.find? p = some a → (xs ++ ys).find? p = some a
  | [], _, h => by cases h
  | x :: xs, ys, h => by
    simp only [List.find?_cons] at h
    cases hx : p x with
    | true => rw [hx] at h; simp only [List.cons_append, List.find?_cons, hx]; exact h
    | false =>
      rw [hx] at h; simp only [List.cons_append, List.find?_cons, hx]
      exact pe_list_find?_append_left_some h

private theorem pe_list_find?_nodup_fst {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {ps : List (α × β)} {k : α} {v : β},
      (ps.map Prod.fst).Nodup → (k, v) ∈ ps → ps.find? (fun p => p.1 == k) = some (k, v)
  | [], _, _, _, h => by cases h
  | (a, b) :: rest, k, v, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; simp
    · have hne : a ≠ k := fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) htail)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact pe_list_find?_nodup_fst hnd.2 htail

private theorem pe_iotaDefEq_mem_of_single {vd : VInductDecl} {vIt : VInductType}
    (htys : vd.types = [vIt]) {ci : Nat} {vC : VInductCtor} (hvC : vIt.ctors[ci]? = some vC) :
    vd.mkIotaDefEq 0 ci vIt vC ∈ vd.allDefEqs ∧
    (vd.mkRecRule ci vC).rhs = (vd.mkIotaDefEq 0 ci vIt vC).rhs ∧
    vd.minorIdxOf 0 ci = ci := by
  have hmi : vd.minorIdxOf 0 ci = ci := by simp [VInductDecl.minorIdxOf]
  have hmemGo : ∀ (base : Nat) (cs : List VInductCtor) (k : Nat),
      cs[k]? = some vC →
      vd.mkIotaDefEq 0 (base + k) vIt vC ∈
        VInductDecl.iotaDefEqs.go vd base (cs.map fun c => (0, c)) := by
    intro base cs; induction cs generalizing base with
    | nil => intro _ h; cases h
    | cons c rest ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        simp [VInductDecl.iotaDefEqs.go, htys]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [List.map_cons, VInductDecl.iotaDefEqs.go, htys, List.getElem?_cons_zero,
          List.mem_cons]
        right; have h1 := ih (base + 1) k' hk
        rwa [show base + 1 + k' = base + (k' + 1) by omega] at h1
  have hallC : vd.allCtors = vIt.ctors.map (fun c => (0, c)) := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, htys]
  have hiota : vd.mkIotaDefEq 0 ci vIt vC ∈ vd.iotaDefEqs := by
    unfold VInductDecl.iotaDefEqs; rw [hallC]; simpa using hmemGo 0 vIt.ctors ci hvC
  refine ⟨?_, rfl, hmi⟩
  simp only [VInductDecl.allDefEqs, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hiota)))

private theorem pe_addInduct1_of_dom
    {lkenv : LkEnv} {env : Spec.VEnv} {vd : VInductDecl} {vIt : VInductType}
    {lps recLps : List LkName} {lkIt : LkInductiveType}
    (hConstsDom : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc, env.constants (lkNameToVName nm) = some vc)
    (htys : vd.types = [vIt]) (hwf : vd.WF env)
    (hnd : lps.Nodup) (huv : vd.uvars = lps.length)
    (hndRec : recLps.Nodup) (huvRec : vd.recUvars = recLps.length)
    (hname : lkNameToVName lkIt.name = vIt.name)
    (hctLen : lkIt.ctors.length = vIt.ctors.length)
    (htrInd : TrExprS env lkenv lps .empty lkIt.type (vd.indTypeExpr vIt))
    (hIndIsTyEnv : env.IsType vd.uvars [] (vd.indTypeExpr vIt))
    (hctors : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC) ∧
      (vd.addIndTypes env).IsType vd.uvars [] (vd.ctorTypeExpr vIt vC) ∧
      (vd.addInduct env).IsType vd.uvars [] (vd.ctorTypeExpr vIt vC))
    (hRecIsTy : (vd.addInduct env).IsType vd.recUvars [] (vd.recTypeExpr 0 vIt)) :
    ∃ lkenv' : LkEnv,
      AddInduct lkenv env lps vd.numParams [lkIt] false lkenv' (vd.addInduct env) := by
  let env' := vd.addInduct env
  have hle : env.LE env' := VInductDecl.le_addInduct hwf
  have hIndLookup : env'.constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩ := by
    simpa [htys] using (addInduct_const_lookup hwf).1 0 (by simp [htys])
  let iv : LkInductiveVal :=
    { toConstantVal := { name := lkIt.name, levelParams := lps, type := lkIt.type }
    , numParams := vd.numParams, numIndices := vIt.indices.length
    , all := [lkIt.name], ctors := lkIt.ctors.map LkConstructor.name
    , numNested := 0, isRec := vd.isRec, isUnsafe := false, isReflexive := vd.isReflexive }
  let mkCtorEntry : Nat → LkConstructor → VInductCtor → LkName × LkConstInfo :=
    fun ci lkC vC =>
      (lkC.name, .ctorInfo
        { toConstantVal := { name := lkC.name, levelParams := lps, type := lkC.type }
        , induct := lkIt.name, cidx := ci, numParams := vd.numParams
        , numFields := vC.fields.length, isUnsafe := false })
  let dLkC : LkConstructor := { name := .anonymous, type := .sort .zero }
  let dVC : VInductCtor := { name := .anonymous, fields := [], fieldSorts := [], indices := [] }
  let ctorPairs : List (LkName × LkConstInfo) :=
    (List.range vIt.ctors.length).map fun ci =>
      mkCtorEntry ci (lkIt.ctors.getD ci dLkC) (vIt.ctors.getD ci dVC)
  let recRules : List LkRecursorRule :=
    (List.range vIt.ctors.length).map fun ci =>
      let lkC := lkIt.ctors.getD ci dLkC; let vC := vIt.ctors.getD ci dVC
      let vr := vd.mkRecRule (vd.minorIdxOf 0 ci) vC
      { ctor := lkC.name, nfields := vr.nfields, rhs := peVExprToLkExpr recLps vr.rhs }
  let recNm : LkName := vNameToLkName vIt.name.mkRec
  let rv : LkRecursorVal :=
    { toConstantVal :=
        { name := recNm, levelParams := recLps
        , type := peVExprToLkExpr recLps (vd.recTypeExpr 0 vIt) }
    , all := [lkIt.name], numParams := vd.numParams, numIndices := vIt.indices.length
    , numMotives := 1, numMinors := vd.allCtors.length
    , rules := recRules, k := vd.isK, isUnsafe := false }
  let newPairs : List (LkName × LkConstInfo) :=
    (lkIt.name, .inductInfo iv) :: ctorPairs ++ [(recNm, .recInfo rv)]
  let lkenv' : LkEnv := { lkenv with constants := newPairs ++ lkenv.constants }
  have hCtorPairsMap : ctorPairs.map Prod.fst = vIt.ctors.map (fun c => vNameToLkName c.name) := by
    apply List.ext_getElem (by simp [ctorPairs])
    intro m hm1 _
    have hmLt : m < vIt.ctors.length := by simpa [ctorPairs] using hm1
    have hlkE : lkIt.ctors[m]? = some (lkIt.ctors[m]'(hctLen ▸ hmLt)) := List.getElem?_eq_getElem _
    have hvE : vIt.ctors[m]? = some vIt.ctors[m] := List.getElem?_eq_getElem hmLt
    have hnmE := (hctors m _ _ hlkE hvE).1
    simp only [ctorPairs, List.map_map, List.getElem_map, List.getElem_range, Function.comp,
      mkCtorEntry, List.getD, hlkE, Option.getD_some]
    rw [← hnmE, vNameToLkName_lkNameToVName]
  have hNewFst : newPairs.map Prod.fst = vd.allDeclaredNames.map vNameToLkName := by
    have hIndNm : lkIt.name = vNameToLkName vIt.name := by rw [← hname, vNameToLkName_lkNameToVName]
    simp [newPairs, VInductDecl.allDeclaredNames, htys, hIndNm, hCtorPairsMap, recNm]
  have hNewNodup : (newPairs.map Prod.fst).Nodup := by
    rw [hNewFst]
    exact hwf.names_nodup.map (f := vNameToLkName) fun _ _ h h' =>
      h (by have h'' := congrArg lkNameToVName h'; simpa [lkNameToVName_vNameToLkName] using h'')
  have hPres : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hfind
    have hNotNew : newPairs.find? (fun p => p.1 == nm) = none :=
      pe_list_find?_none_of_all_false fun p hp => beq_false_of_ne fun heq => by
        have hmem : p.1 ∈ newPairs.map Prod.fst := List.mem_map_of_mem hp
        rw [hNewFst, heq] at hmem
        obtain ⟨vnm, hvmem, hveq⟩ := List.mem_map.mp hmem
        obtain ⟨vc, hvc⟩ := hConstsDom nm ci hfind
        rw [← hveq, lkNameToVName_vNameToLkName, hwf.names_fresh vnm hvmem] at hvc; cases hvc
    unfold LkEnv.find? at hfind ⊢; dsimp only [lkenv']
    rw [pe_list_find?_append_right_of_none hNotNew]; exact hfind
  have hFindInd : lkenv'.find? lkIt.name = some (.inductInfo iv) := by
    unfold LkEnv.find?; dsimp only [lkenv']
    rw [pe_list_find?_append_left_some (pe_list_find?_nodup_fst hNewNodup List.mem_cons_self)]; rfl
  have hFindRec : lkenv'.find? recNm = some (.recInfo rv) := by
    unfold LkEnv.find?; dsimp only [lkenv']
    have hMemRec : (recNm, LkConstInfo.recInfo rv) ∈ newPairs :=
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    rw [pe_list_find?_append_left_some (pe_list_find?_nodup_fst hNewNodup hMemRec)]; rfl
  have hFindCtor : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkenv'.find? lkC.name = some (mkCtorEntry ci lkC vC).2 := by
    intro ci lkC vC hlkC hvC
    have hciLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hmemC : mkCtorEntry ci lkC vC ∈ ctorPairs :=
      List.mem_map.mpr ⟨ci, List.mem_range.mpr hciLt, by simp [List.getD, hlkC, hvC]⟩
    unfold LkEnv.find?; dsimp only [lkenv']
    rw [pe_list_find?_append_left_some
      (pe_list_find?_nodup_fst hNewNodup (by simp [newPairs]; exact Or.inr (Or.inl hmemC)))]; rfl
  have hRecRulesGet : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      recRules[ci]? = some
        { ctor := lkC.name, nfields := (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).nfields
        , rhs := peVExprToLkExpr recLps (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs } := by
    intro ci lkC vC hlkC hvC
    have hciLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hEqV : vIt.ctors[ci]'hciLt = vC := by
      rw [List.getElem?_eq_getElem hciLt] at hvC; exact Option.some.inj hvC
    have hEqL : lkIt.ctors[ci]'(hctLen ▸ hciLt) = lkC := by
      rw [List.getElem?_eq_getElem (hctLen ▸ hciLt)] at hlkC; exact Option.some.inj hlkC
    simp only [recRules, List.getElem?_map, List.getElem?_range hciLt, Option.map_some, List.getD,
      List.getElem?_eq_getElem (hctLen ▸ hciLt), List.getElem?_eq_getElem hciLt, Option.getD_some,
      hEqV, hEqL]
  have hRecWf : (vd.recTypeExpr 0 vIt).WF recLps.length 0 := by
    rw [← huvRec]; simpa [htys] using hwf.synth_closed.2.2.1 0 (by simp [htys])
  have hAddIndTypesLe : (vd.addIndTypes env).LE env' := by
    refine ⟨fun nm ci h => ?_, fun df h =>
      hle.2 df (by simpa [VInductDecl.addIndTypes, htys, VEnv.addConstRaw] using h)⟩
    have h1 : (vd.addIndTypes env).constants nm =
        if nm = vIt.name then some ⟨vd.uvars, vd.indTypeExpr vIt⟩ else env.constants nm := by
      simp [VInductDecl.addIndTypes, htys, VEnv.addConstRaw]
    rw [h1] at h; split at h
    · next heq => subst heq; injection h with hci; subst hci; exact hIndLookup
    · exact hle.1 nm ci h
  refine ⟨lkenv', rfl, hnd, vd, huv, rfl, by simp [htys], .induct hwf, rfl, rfl, hPres, ?_⟩
  intro d lkIt0 vIt0 hlk0 hv0
  cases d with
  | succ _ => cases hlk0
  | zero =>
    simp only [htys, List.getElem?_cons_zero, Option.some.injEq] at hlk0 hv0
    subst hlk0; subst hv0
    obtain ⟨uInd, hIndTy⟩ := hIndIsTyEnv
    refine ⟨hname, hctLen, ⟨vd.indTypeExpr vIt, uInd, htrInd, hIndTy⟩,
      ⟨iv, hFindInd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨hnd, huv, trExprS_mono_env hle hPres htrInd, ⟨uInd, hIndTy.mono_env hle⟩⟩⟩,
      ?_, ⟨rv, hFindRec, rfl, rfl, rfl, by simp [rv, htys], rfl, rfl, rfl,
        by simp [rv, recRules], ?_,
        ⟨hndRec, huvRec, pe_vExprToLkExpr_trExprS hndRec
          (fun _ hi => absurd hi (Nat.not_lt_zero _)) hRecWf, hRecIsTy⟩⟩⟩
    · intro ci lkC vC hlkC hvC
      obtain ⟨hcNm, hcTr, ⟨uC, hcTyInd⟩, hcTy'⟩ := hctors ci lkC vC hlkC hvC
      refine ⟨hcNm, ⟨vd.ctorTypeExpr vIt vC, uC,
        trExprS_mono_env (VEnv.le_refl _) hPres hcTr, hcTyInd⟩,
        ⟨{ toConstantVal := { name := lkC.name, levelParams := lps, type := lkC.type }
         , induct := lkIt.name, cidx := ci, numParams := vd.numParams
         , numFields := vC.fields.length, isUnsafe := false },
         hFindCtor ci lkC vC hlkC hvC, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         ⟨hnd, huv, trExprS_mono_env hAddIndTypesLe hPres hcTr, hcTy'⟩⟩⟩
    · intro ci lkRule lkC vC hrl hlkC hvC
      rw [hRecRulesGet ci lkC vC hlkC hvC] at hrl; injection hrl with hrlEq; subst hrlEq
      obtain ⟨hIotaMem, hRhsEq, hMiEq⟩ := pe_iotaDefEq_mem_of_single htys hvC
      have hIotaWf := hwf.synth_closed.2.2.2 _ hIotaMem
      have hRhsWf : (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs.WF recLps.length 0 := by
        rw [← huvRec, hMiEq, hRhsEq]; exact hIotaWf.2.1
      have hExtra := VEnv.IsDefEq.extra (env := env') (U := vd.recUvars) (Γ := [])
        (df := vd.mkIotaDefEq 0 ci vIt vC) (ls := VLevel.params vd.recUvars)
        (Or.inr hIotaMem) (VLevel.params_length _) (VLevel.params_wf _)
      have hRhsRefl : env'.IsDefEq vd.recUvars []
          (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs
          (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs
          (vd.mkIotaDefEq 0 ci vIt vC).type := by
        rw [hMiEq, hRhsEq]
        have hrr := hExtra.refl_r
        have h1 : (vd.mkIotaDefEq 0 ci vIt vC).rhs.instL (VLevel.params vd.recUvars) =
            (vd.mkIotaDefEq 0 ci vIt vC).rhs := VExpr.instL_id (U := vd.recUvars) hIotaWf.2.1.1
        have h2 : (vd.mkIotaDefEq 0 ci vIt vC).type.instL (VLevel.params vd.recUvars) =
            (vd.mkIotaDefEq 0 ci vIt vC).type := VExpr.instL_id (U := vd.recUvars) hIotaWf.2.2.1
        rwa [h1, h2] at hrr
      exact ⟨rfl, rfl, _, _,
        pe_vExprToLkExpr_trExprS hndRec (fun _ hi => absurd hi (Nat.not_lt_zero _)) hRhsWf,
        hRhsRefl⟩

private theorem pe_eqv_trExprS {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e1 e2 : LkExpr} {v : VExpr},
      e1.eqv e2 = true → TrExprS env lkenv lps Δ e2 v → TrExprS env lkenv lps Δ e1 v
  | Δ, e1, e2, v, heqv, htr => by
    induction htr generalizing e1 with
    | bvar hlk => cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; rw [heqv]; exact .bvar hlk
    | fvar hlk => cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; rw [heqv]; exact .fvar hlk
    | sort hu => cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; rw [heqv]; exact .sort hu
    | const hus =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; rw [heqv.1, heqv.2]; exact .const hus
    | app _ _ ihf iha =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
      exact .app (ihf _ heqv.1) (iha _ heqv.2)
    | lam _ _ iht ihb =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
      exact .lam (iht _ heqv.1) (ihb _ heqv.2)
    | forallE _ _ iht ihb =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
      exact .forallE (iht _ heqv.1) (ihb _ heqv.2)
    | letE _ _ ht hv _ iht ihv ihb =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
      exact .letE (iht _ heqv.1.1.2) (ihv _ heqv.1.2) ht hv (ihb _ heqv.2)
    | lit => cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; rw [heqv]; exact .lit
    | mdata _ ih =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; exact .mdata (ih _ heqv.2)
    | proj _ hty hp ih =>
      cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
      rw [heqv.1.1, heqv.1.2]; exact .proj (ih _ heqv.2) hty hp

private theorem pe_canonFalse_hookSafe {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hConstsDom : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc, env.constants (lkNameToVName nm) = some vc)
    (hFresh : ∀ nm ∈ canonFalseDecl.allDeclaredNames, env.constants nm = none)
    (hchk : sfCheckCanonFalseInductBool lps np tys = true) :
    LkInductHookSafe lkenv env lps np tys ∧
    lkInductDeclaredNames tys = canonFalseDecl.allDeclaredNames := by
  unfold sfCheckCanonFalseInductBool at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hchk
  obtain ⟨⟨rfl, rfl⟩, htys⟩ := hchk
  rcases tys with _ | ⟨it, _ | _⟩ <;> try (cases htys)
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at htys
  obtain ⟨⟨hnm, hty⟩, hctNil⟩ := htys
  have hwf : canonFalseDecl.WF env :=
    { nonempty := vFalseDecl_wf.nonempty, level_wf := vFalseDecl_wf.level_wf
    , names_nodup := vFalseDecl_wf.names_nodup, names_fresh := hFresh
    , params_wf := .nil
    , indices_wf := fun x hx => (by
        simp only [canonFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact .nil)
    , ctors_wf := fun x hx c hc => (by
        simp only [canonFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; cases hc)
    , largeElim_iff := vFalseDecl_wf.largeElim_iff, isK_iff := vFalseDecl_wf.isK_iff
    , synth_closed := vFalseDecl_wf.synth_closed }
  have hFalseC : (canonFalseDecl.addInduct env).constants (VName.mkStr1 "False") =
      some ⟨0, .sort .zero⟩ := by
    simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hwf).1 0 (by simp [canonFalseDecl])
  have hFalseTy : ∀ Γ, (canonFalseDecl.addInduct env).HasType 1 Γ
      (.const (VName.mkStr1 "False") []) (.sort .zero) := fun _ =>
    .constDF hFalseC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
  have hRecIsTy : (canonFalseDecl.addInduct env).IsType 1 []
      (canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]) := by
    have hMot : (canonFalseDecl.addInduct env).HasType 1 []
        (.forallE (.const (VName.mkStr1 "False") []) (.sort (.param 0)))
        (.sort (.imax .zero (.succ (.param 0)))) :=
      .forallEDF (hFalseTy []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
    have hApp : (canonFalseDecl.addInduct env).HasType 1
        [.const (VName.mkStr1 "False") [],
         .forallE (.const (VName.mkStr1 "False") []) (.sort (.param 0))]
        (.app (.bvar 1) (.bvar 0)) (.sort (.param 0)) := by
      simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using
        VEnv.IsDefEq.appDF (env := canonFalseDecl.addInduct env) (U := 1)
          (Γ := [.const (VName.mkStr1 "False") [],
            .forallE (.const (VName.mkStr1 "False") []) (.sort (.param 0))])
          (.bvar (.succ .zero)) (.bvar .zero)
    exact ⟨_, .forallEDF hMot (.forallEDF (hFalseTy _) hApp)⟩
  have hNameV : lkNameToVName it.name = VName.mkStr1 "False" := by rw [hnm]; rfl
  have hDeclEq : lkInductDeclaredNames [it] = canonFalseDecl.allDeclaredNames := by
    simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, canonFalseDecl, hctNil, hNameV]
  have ⟨lkenv', hAdd⟩ := pe_addInduct1_of_dom (vd := canonFalseDecl)
    (vIt := canonFalseDecl.types[0]) (lps := []) (recLps := [lkStrName1 "m"]) (lkIt := it)
    hConstsDom rfl hwf List.nodup_nil rfl (pe_nodup_sing _) rfl hNameV
    (by simp [canonFalseDecl, hctNil]) (pe_eqv_trExprS hty (.sort rfl))
    ⟨.succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩
    (fun _ _ _ h1 => by simp [hctNil] at h1) hRecIsTy
  exact ⟨Or.inr ⟨canonFalseDecl, by simp, rfl, rfl, hDeclEq.symm, lkenv', hAdd⟩, hDeclEq⟩

private theorem pe_canonEq_hookSafe {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hConstsDom : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc, env.constants (lkNameToVName nm) = some vc)
    (hFresh : ∀ nm ∈ canonEqDecl.allDeclaredNames, env.constants nm = none)
    (hchk : sfCheckCanonEqInductBool lps np tys = true) :
    LkInductHookSafe lkenv env lps np tys ∧
    lkInductDeclaredNames tys = canonEqDecl.allDeclaredNames ∧
    ∃ it c, tys = [it] ∧ it.name = lkStrName1 "Eq" ∧ it.ctors = [c] ∧
      c.name = lkStrName2 "Eq" "refl" := by
  unfold sfCheckCanonEqInductBool at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨rfl, hrest⟩ := hchk
  rcases lps with _ | ⟨u, _ | _⟩ <;> try (cases hrest)
  rcases tys with _ | ⟨it, _ | _⟩ <;> try (cases hrest)
  dsimp only at hrest; simp only [Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨⟨hnm, hty⟩, hcts⟩ := hrest
  cases hcs : it.ctors with
  | nil => rw [hcs] at hcts; cases hcts
  | cons c restC =>
    cases restC with
    | cons _ _ => rw [hcs] at hcts; cases hcts
    | nil =>
      rw [hcs] at hcts; simp only [Bool.and_eq_true, beq_iff_eq] at hcts
      obtain ⟨hcnm, hcty⟩ := hcts
      have hwf : canonEqDecl.WF env :=
        { nonempty := vEqDecl_wf.nonempty, level_wf := vEqDecl_wf.level_wf
        , names_nodup := vEqDecl_wf.names_nodup, names_fresh := hFresh
        , params_wf := .cons (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
            (.cons (.bvar .zero) .nil)
        , indices_wf := fun x hx => by
            simp [canonEqDecl] at hx; subst hx; exact .cons (.bvar (.succ .zero)) .nil
        , ctors_wf := fun x hx ct hct => by
            simp [canonEqDecl] at hx; subst hx; simp at hct; subst hct
            exact ⟨.nil, (fun _ h => by simp at h; subst h; rfl), .cons (.bvar .zero) .nil⟩
        , largeElim_iff := vEqDecl_wf.largeElim_iff, isK_iff := vEqDecl_wf.isK_iff
        , synth_closed := vEqDecl_wf.synth_closed }
      let e4 := canonEqDecl.addInduct env
      have hEqC4 : e4.constants vNameEq = some ⟨1, vEqType⟩ := by
        simpa [e4, canonEqDecl, vEqType, VInductDecl.indTypeExpr, VExpr.foralls] using
          (addInduct_const_lookup hwf).1 0 (by simp [canonEqDecl])
      have hEqRefl4 : e4.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
        simpa [e4, canonEqDecl, vEqReflType, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
          VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
          (addInduct_const_lookup hwf).2.1 0 (by simp [canonEqDecl]) 0 (by simp [canonEqDecl])
      have hEqInd4 : (canonEqDecl.addIndTypes env).constants vNameEq = some ⟨1, vEqType⟩ := by
        simp [VInductDecl.addIndTypes, canonEqDecl, vEqType, VEnv.addConstRaw,
          VInductDecl.indTypeExpr, VExpr.foralls]
      have hEqAppAt : ∀ (env0 : Spec.VEnv) (U : Nat) (l : VLevel) (hl : l.WF U) (Γ : List VExpr),
          env0.constants vNameEq = some ⟨1, vEqType⟩ →
          env0.HasType U Γ (.const vNameEq [l])
            (.forallE (.sort l) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
        intro env0 U l hl Γ hc
        have h0 := VEnv.IsDefEq.constDF (env := env0) (U := U) (Γ := Γ) hc rfl rfl
          (fun x hx => by simp at hx; subst hx; exact hl)
          (fun x hx => by simp at hx; subst hx; exact hl) (.cons (fun _ => rfl) .nil)
        simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
      have hEqReflAt2 : ∀ Γ, e4.HasType 2 Γ (.const vNameEqRefl [.param 1])
          (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
            (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
        have h0 := VEnv.IsDefEq.constDF (env := e4) (U := 2) (Γ := Γ)
          (ls1 := [.param 1]) (ls2 := [.param 1]) hEqRefl4 rfl rfl
          (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two)
          (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two) (.cons (fun _ => rfl) .nil)
        simpa [VEnv.HasType, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps] using h0
      have hRecIsTy : e4.IsType 2 [] (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0]) := by
        have hSort1 : ∀ Γ, e4.HasType 2 Γ (.sort (.param 1)) (.sort (.succ (.param 1))) := fun _ =>
          .sortDF (l1 := .param 1) (l2 := .param 1) Nat.one_lt_two Nat.one_lt_two (fun _ => rfl)
        have hEqApp2 : ∀ Γ {α a b : VExpr}, e4.HasType 2 Γ α (.sort (.param 1)) →
            e4.HasType 2 Γ a α → e4.HasType 2 Γ b α →
            e4.HasType 2 Γ (VExpr.apps (.const vNameEq [.param 1]) [α, a, b]) (.sort .zero) := by
          intro Γ α a b hα ha hb
          have h1 := VEnv.IsDefEq.appDF (hEqAppAt e4 2 (.param 1) Nat.one_lt_two Γ hEqC4) hα
          simp only [VExpr.inst, VExpr.liftN_zero] at h1
          have h2 := VEnv.IsDefEq.appDF h1 ha
          simp only [VExpr.inst, show ¬ (1 < 0 + 1) from by decide, ↓reduceIte, Nat.zero_add,
            VExpr.inst_liftN] at h2
          exact .appDF h2 hb
        have hMot : e4.HasType 2 [.bvar 0, .sort (.param 1)]
            (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
              [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
          .forallEDF (.bvar (.succ .zero))
            (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ .zero)))
              (.bvar (.succ .zero)) (.bvar .zero))
              (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_two Nat.zero_lt_two
                (fun _ => rfl)))
        let Γmin : List VExpr :=
          [.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
           .bvar 0, .sort (.param 1)]
        have hReflPf : e4.HasType 2 Γmin
            (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
            (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) := by
          have h1 := VEnv.IsDefEq.appDF (hEqReflAt2 Γmin) (.bvar (.succ (.succ .zero)))
          simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
            VExpr.liftN_zero] at h1
          have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ .zero))
          simpa [VEnv.HasType, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
            VExpr.liftN] using h2
        have hMin : e4.HasType 2 Γmin
            (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.sort (.param 0)) := by
          have hb0 : e4.HasType 2 Γmin (.bvar 0)
              (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [.param 1])
                [.bvar 3, .bvar 2, .bvar 0]) (.sort (.param 0)))) := .bvar .zero
          have h1 := VEnv.IsDefEq.appDF hb0 (.bvar (.succ .zero))
          simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
          exact .appDF h1 hReflPf
        let Γret : List VExpr :=
          [VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0], .bvar 3,
           .app (.app (.bvar 0) (.bvar 1))
             (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]),
           .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
             [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
           .bvar 0, .sort (.param 1)]
        have hRet : e4.HasType 2 Γret (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
            (.sort (.param 0)) := by
          have hb3 : e4.HasType 2 Γret (.bvar 3)
              (.forallE (.bvar 5) (.forallE (VExpr.apps (.const vNameEq [.param 1])
                [.bvar 6, .bvar 5, .bvar 0]) (.sort (.param 0)))) :=
            .bvar (.succ (.succ (.succ .zero)))
          have h1 := VEnv.IsDefEq.appDF hb3 (.bvar (.succ .zero))
          simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
          exact .appDF h1 (.bvar .zero)
        exact ⟨_, .forallEDF (hSort1 []) (.forallEDF (.bvar .zero) (.forallEDF hMot
          (.forallEDF hMin (.forallEDF (.bvar (.succ (.succ (.succ .zero))))
            (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ (.succ (.succ .zero)))))
              (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)) hRet)))))⟩
      have hNameV : lkNameToVName it.name = vNameEq := by rw [hnm]; rfl
      have hCNameV : lkNameToVName c.name = vNameEqRefl := by rw [hcnm]; rfl
      have hDeclEq : lkInductDeclaredNames [it] = canonEqDecl.allDeclaredNames := by
        simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, canonEqDecl, hcs, hNameV,
          hCNameV]
      have ⟨lkenv', hAdd⟩ := pe_addInduct1_of_dom (vd := canonEqDecl)
        (vIt := canonEqDecl.types[0]) (lps := [u]) (recLps := [.num u 0, u]) (lkIt := it)
        hConstsDom rfl hwf (pe_nodup_sing u) rfl
        (List.nodup_cons.mpr ⟨fun h => lkName_num_ne_self u 0 (List.mem_singleton.mp h),
          pe_nodup_sing u⟩) rfl hNameV (by simp [canonEqDecl, hcs])
        (pe_eqv_trExprS hty (.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
          (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))))
        ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
          (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
            (.sortDF trivial trivial (fun _ => rfl))))⟩
        (fun ci lkC vC hlk hv => by
          cases ci with
          | succ _ => simp [hcs] at hlk
          | zero =>
            simp only [hcs, canonEqDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
              Option.some.injEq] at hlk hv
            subst hlk; subst hv
            have htrC : TrExprS (canonEqDecl.addIndTypes env) lkenv [u] .empty c.type vEqReflType :=
              pe_eqv_trExprS hcty
                (.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
                  (.forallE (.bvar rfl) (.app (.app (.app (.const (by
                    simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]))
                    (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))
            have hTyOf : ∀ env0 : Spec.VEnv, env0.constants vNameEq = some ⟨1, vEqType⟩ →
                env0.IsType 1 [] vEqReflType := fun env0 hc => by
              have h1 := VEnv.IsDefEq.appDF (hEqAppAt env0 1 (.param 0) Nat.zero_lt_one
                [.bvar 0, .sort (.param 0)] hc) (.bvar (.succ .zero))
              simp only [VExpr.inst, VExpr.liftN_zero] at h1
              have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero); simp only [VExpr.inst] at h2
              exact ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
                (.forallEDF (.bvar .zero) (.appDF h2 (.bvar .zero)))⟩
            exact ⟨hCNameV, htrC, hTyOf _ hEqInd4, hTyOf _ hEqC4⟩)
        hRecIsTy
      exact ⟨Or.inr ⟨canonEqDecl, by simp, rfl, rfl, hDeclEq.symm, lkenv', hAdd⟩, hDeclEq,
        it, c, rfl, hnm, hcs, hcnm⟩

private theorem pe_canonIff_hookSafe {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hConstsDom : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc, env.constants (lkNameToVName nm) = some vc)
    (hFresh : ∀ nm ∈ canonIffDecl.allDeclaredNames, env.constants nm = none)
    (hchk : sfCheckCanonIffInductBool lps np tys = true) :
    LkInductHookSafe lkenv env lps np tys ∧
    lkInductDeclaredNames tys = canonIffDecl.allDeclaredNames := by
  unfold sfCheckCanonIffInductBool at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hchk
  obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hchk
  rcases tys with _ | ⟨it, _ | _⟩ <;> try (cases hrest)
  dsimp only at hrest; simp only [Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨⟨hnm, hty⟩, hcts⟩ := hrest
  cases hcs : it.ctors with
  | nil => rw [hcs] at hcts; cases hcts
  | cons c restC =>
    cases restC with
    | cons _ _ => rw [hcs] at hcts; cases hcts
    | nil =>
      rw [hcs] at hcts; simp only [Bool.and_eq_true, beq_iff_eq] at hcts
      obtain ⟨hcnm, hcty⟩ := hcts
      have hwf : canonIffDecl.WF env :=
        { nonempty := canonIffDecl_wf.nonempty, level_wf := canonIffDecl_wf.level_wf
        , names_nodup := canonIffDecl_wf.names_nodup, names_fresh := hFresh
        , params_wf := .cons (.sortDF trivial trivial (fun _ => rfl))
            (.cons (.sortDF trivial trivial (fun _ => rfl)) .nil)
        , indices_wf := fun x hx => by simp [canonIffDecl] at hx; subst hx; exact .nil
        , ctors_wf := fun x hx ct hct => by
            simp [canonIffDecl] at hx; subst hx; simp at hct; subst hct
            have hf0 : (canonIffDecl.addIndTypes env).HasType 0 [.sort .zero, .sort .zero]
                (.forallE (.bvar 1) (.bvar 1)) (.sort .zero) :=
              .defeq (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩
                trivial (fun _ => rfl)) (.forallEDF (.bvar (.succ .zero)) (.bvar (.succ .zero)))
            have hf1 : (canonIffDecl.addIndTypes env).HasType 0
                [.forallE (.bvar 1) (.bvar 1), .sort .zero, .sort .zero]
                (.forallE (.bvar 1) (.bvar 3)) (.sort .zero) :=
              .defeq (.sortDF (l1 := .imax .zero .zero) (l2 := .zero) ⟨trivial, trivial⟩
                trivial (fun _ => rfl))
                (.forallEDF (.bvar (.succ .zero)) (.bvar (.succ (.succ (.succ .zero)))))
            exact ⟨.cons trivial (Or.inr fun _ => rfl) hf0 (Or.inl rfl)
              (.cons trivial (Or.inr fun _ => rfl) hf1 (Or.inl rfl) .nil),
              (fun _ h => nomatch h), .nil⟩
        , largeElim_iff := canonIffDecl_wf.largeElim_iff, isK_iff := canonIffDecl_wf.isK_iff
        , synth_closed := canonIffDecl_wf.synth_closed }
      let e4 := canonIffDecl.addInduct env
      let vIffTy : VExpr := .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))
      have hIffC4 : e4.constants vNameIff = some ⟨0, vIffTy⟩ := by
        simpa [e4, vIffTy, canonIffDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
          (addInduct_const_lookup hwf).1 0 (by simp [canonIffDecl])
      have hIffInd4 : (canonIffDecl.addIndTypes env).constants vNameIff = some ⟨0, vIffTy⟩ := by
        simp [VInductDecl.addIndTypes, canonIffDecl, vIffTy, VEnv.addConstRaw,
          VInductDecl.indTypeExpr, VExpr.foralls]
      have hIffIntro4 : e4.constants (VName.mkStr2 "Iff" "intro") =
          some ⟨0, canonIffDecl.ctorTypeExpr canonIffDecl.types[0]
            canonIffDecl.types[0].ctors[0]⟩ := by
        simpa [e4, canonIffDecl] using
          (addInduct_const_lookup hwf).2.1 0 (by simp [canonIffDecl]) 0 (by simp [canonIffDecl])
      have hIffApp : ∀ (env0 : Spec.VEnv) (U : Nat) (Γ : List VExpr) {a b : VExpr},
          env0.constants vNameIff = some ⟨0, vIffTy⟩ →
          env0.HasType U Γ a (.sort .zero) → env0.HasType U Γ b (.sort .zero) →
          env0.HasType U Γ (.app (.app (.const vNameIff []) a) b) (.sort .zero) := by
        intro env0 U Γ a b hc ha hb
        exact .appDF (.appDF (.constDF hc rfl rfl (fun _ h => by cases h)
          (fun _ h => by cases h) .nil) ha) hb
      have hRecIsTy : e4.IsType 1 [] (canonIffDecl.recTypeExpr 0 canonIffDecl.types[0]) := by
        have hProp : ∀ Γ, e4.HasType 1 Γ (.sort .zero) (.sort (.succ .zero)) := fun _ =>
          .sortDF trivial trivial (fun _ => rfl)
        have hMot : e4.HasType 1 [.sort .zero, .sort .zero]
            (.forallE (.app (.app (.const vNameIff []) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))
            (.sort (.imax .zero (.succ (.param 0)))) :=
          .forallEDF (hIffApp e4 1 _ hIffC4 (.bvar (.succ .zero)) (.bvar .zero))
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
        let Γm : List VExpr :=
          [.forallE (.app (.app (.const vNameIff []) (.bvar 1)) (.bvar 0)) (.sort (.param 0)),
           .sort .zero, .sort .zero]
        have hF0 : e4.HasType 1 Γm (.forallE (.bvar 2) (.bvar 2)) (.sort (.imax .zero .zero)) :=
          .forallEDF (.bvar (.succ (.succ .zero))) (.bvar (.succ (.succ .zero)))
        have hF1 : e4.HasType 1 (.forallE (.bvar 2) (.bvar 2) :: Γm)
            (.forallE (.bvar 2) (.bvar 4)) (.sort (.imax .zero .zero)) :=
          .forallEDF (.bvar (.succ (.succ .zero))) (.bvar (.succ (.succ (.succ (.succ .zero)))))
        let Γf : List VExpr := .forallE (.bvar 2) (.bvar 4) :: .forallE (.bvar 2) (.bvar 2) :: Γm
        have hIntroTy : e4.HasType 1 Γf
            (.app (.app (.app (.app (.const (VName.mkStr2 "Iff" "intro") []) (.bvar 4))
              (.bvar 3)) (.bvar 1)) (.bvar 0))
            (.app (.app (.const vNameIff []) (.bvar 4)) (.bvar 3)) := by
          have h0 : e4.HasType 1 Γf (.const (VName.mkStr2 "Iff" "intro") [])
              (.forallE (.sort .zero) (.forallE (.sort .zero)
                (.forallE (.forallE (.bvar 1) (.bvar 1))
                  (.forallE (.forallE (.bvar 1) (.bvar 3))
                    (.app (.app (.const vNameIff []) (.bvar 3)) (.bvar 2)))))) :=
            .constDF hIffIntro4 rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
          have h1 := VEnv.IsDefEq.appDF h0 (.bvar (.succ (.succ (.succ (.succ .zero)))))
          simp only [VExpr.inst, VExpr.liftN] at h1
          have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
          simp only [VExpr.inst] at h2
          have h3 := VEnv.IsDefEq.appDF h2 (.bvar (.succ .zero))
          simp only [VExpr.inst] at h3
          simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.appDF h3 (.bvar .zero)
        have hMin : e4.HasType 1 Γm
            (.forallE (.forallE (.bvar 2) (.bvar 2))
              (.forallE (.forallE (.bvar 2) (.bvar 4))
                (.app (.bvar 2) (.app (.app (.app (.app (.const (VName.mkStr2 "Iff" "intro") [])
                  (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))))
            (.sort (.imax (.imax .zero .zero) (.imax (.imax .zero .zero) (.param 0)))) :=
          .forallEDF hF0 (.forallEDF hF1 (.appDF (.bvar (.succ (.succ .zero))) hIntroTy))
        let Γret : List VExpr :=
          [.app (.app (.const vNameIff []) (.bvar 3)) (.bvar 2),
           .forallE (.forallE (.bvar 2) (.bvar 2))
             (.forallE (.forallE (.bvar 2) (.bvar 4))
               (.app (.bvar 2) (.app (.app (.app (.app (.const (VName.mkStr2 "Iff" "intro") [])
                 (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))),
           .forallE (.app (.app (.const vNameIff []) (.bvar 1)) (.bvar 0)) (.sort (.param 0)),
           .sort .zero, .sort .zero]
        have hRet : e4.HasType 1 Γret (.app (.bvar 2) (.bvar 0)) (.sort (.param 0)) := by
          simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using
            VEnv.IsDefEq.appDF (env := e4) (U := 1) (Γ := Γret)
              (.bvar (.succ (.succ .zero))) (.bvar .zero)
        exact ⟨_, .forallEDF (hProp []) (.forallEDF (hProp _) (.forallEDF hMot
          (.forallEDF hMin (.forallEDF (hIffApp e4 1 _ hIffC4
            (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero)))) hRet))))⟩
      have hNameV : lkNameToVName it.name = vNameIff := by rw [hnm]; rfl
      have hCNameV : lkNameToVName c.name = VName.mkStr2 "Iff" "intro" := by rw [hcnm]; rfl
      have hDeclEq : lkInductDeclaredNames [it] = canonIffDecl.allDeclaredNames := by
        simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, canonIffDecl, hcs, hNameV,
          hCNameV]
      have ⟨lkenv', hAdd⟩ := pe_addInduct1_of_dom (vd := canonIffDecl)
        (vIt := canonIffDecl.types[0]) (lps := []) (recLps := [lkStrName1 "m"]) (lkIt := it)
        hConstsDom rfl hwf List.nodup_nil rfl (pe_nodup_sing _) rfl hNameV
        (by simp [canonIffDecl, hcs])
        (pe_eqv_trExprS hty (.forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl))))
        ⟨_, .forallEDF (.sortDF trivial trivial (fun _ => rfl))
          (.forallEDF (.sortDF trivial trivial (fun _ => rfl))
            (.sortDF trivial trivial (fun _ => rfl)))⟩
        (fun ci lkC vC hlk hv => by
          cases ci with
          | succ _ => simp [hcs] at hlk
          | zero =>
            simp only [hcs, canonIffDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
              Option.some.injEq] at hlk hv
            subst hlk; subst hv
            have htrC : TrExprS (canonIffDecl.addIndTypes env) lkenv [] .empty c.type
                (canonIffDecl.ctorTypeExpr canonIffDecl.types[0] canonIffDecl.types[0].ctors[0]) :=
              pe_eqv_trExprS hcty
                (.forallE (.sort rfl) (.forallE (.sort rfl)
                  (.forallE (.forallE (.bvar rfl) (.bvar rfl))
                    (.forallE (.forallE (.bvar rfl) (.bvar rfl))
                      (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl))))))
            have hTyOf : ∀ env0 : Spec.VEnv, env0.constants vNameIff = some ⟨0, vIffTy⟩ →
                env0.IsType 0 [] (canonIffDecl.ctorTypeExpr canonIffDecl.types[0]
                  canonIffDecl.types[0].ctors[0]) := fun env0 hc =>
              ⟨_, .forallEDF (.sortDF trivial trivial (fun _ => rfl))
                (.forallEDF (.sortDF trivial trivial (fun _ => rfl))
                  (.forallEDF (.forallEDF (.bvar (.succ .zero)) (.bvar (.succ .zero)))
                    (.forallEDF (.forallEDF (.bvar (.succ .zero))
                      (.bvar (.succ (.succ (.succ .zero)))))
                      (hIffApp env0 0 _ hc (.bvar (.succ (.succ (.succ .zero))))
                        (.bvar (.succ (.succ .zero)))))))⟩
            exact ⟨hCNameV, htrC, hTyOf _ hIffInd4, hTyOf _ hIffC4⟩)
        hRecIsTy
      exact ⟨Or.inr ⟨canonIffDecl, by simp, rfl, rfl, hDeclEq.symm, lkenv', hAdd⟩, hDeclEq⟩

private theorem pe_canonNonempty_hookSafe {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hConstsDom : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc, env.constants (lkNameToVName nm) = some vc)
    (hFresh : ∀ nm ∈ canonNonemptyDecl.allDeclaredNames, env.constants nm = none)
    (hchk : sfCheckCanonNonemptyInductBool lps np tys = true) :
    LkInductHookSafe lkenv env lps np tys ∧
    lkInductDeclaredNames tys = canonNonemptyDecl.allDeclaredNames := by
  unfold sfCheckCanonNonemptyInductBool at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨rfl, hrest⟩ := hchk
  rcases lps with _ | ⟨u, _ | _⟩ <;> try (cases hrest)
  rcases tys with _ | ⟨it, _ | _⟩ <;> try (cases hrest)
  dsimp only at hrest; simp only [Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨⟨hnm, hty⟩, hcts⟩ := hrest
  cases hcs : it.ctors with
  | nil => rw [hcs] at hcts; cases hcts
  | cons c restC =>
    cases restC with
    | cons _ _ => rw [hcs] at hcts; cases hcts
    | nil =>
      rw [hcs] at hcts; simp only [Bool.and_eq_true, beq_iff_eq] at hcts
      obtain ⟨hcnm, hcty⟩ := hcts
      have hwf : canonNonemptyDecl.WF env :=
        { nonempty := canonNonemptyDecl_wf.nonempty, level_wf := canonNonemptyDecl_wf.level_wf
        , names_nodup := canonNonemptyDecl_wf.names_nodup, names_fresh := hFresh
        , params_wf := .cons (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)) .nil
        , indices_wf := fun x hx => by simp [canonNonemptyDecl] at hx; subst hx; exact .nil
        , ctors_wf := fun x hx ct hct => by
            simp [canonNonemptyDecl] at hx; subst hx; simp at hct; subst hct
            exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (.bvar .zero) (Or.inl rfl) .nil,
              (fun _ h => nomatch h), .nil⟩
        , largeElim_iff := canonNonemptyDecl_wf.largeElim_iff
        , isK_iff := canonNonemptyDecl_wf.isK_iff
        , synth_closed := canonNonemptyDecl_wf.synth_closed }
      let e4 := canonNonemptyDecl.addInduct env
      let vNeTy : VExpr := .forallE (.sort (.param 0)) (.sort .zero)
      have hNeC4 : e4.constants vNameNonempty = some ⟨1, vNeTy⟩ := by
        simpa [e4, vNeTy, canonNonemptyDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
          (addInduct_const_lookup hwf).1 0 (by simp [canonNonemptyDecl])
      have hNeInd4 : (canonNonemptyDecl.addIndTypes env).constants vNameNonempty =
          some ⟨1, vNeTy⟩ := by
        simp [VInductDecl.addIndTypes, canonNonemptyDecl, vNeTy, VEnv.addConstRaw,
          VInductDecl.indTypeExpr, VExpr.foralls]
      have hNeIntro4 : e4.constants (VName.mkStr2 "Nonempty" "intro") =
          some ⟨1, canonNonemptyDecl.ctorTypeExpr canonNonemptyDecl.types[0]
            canonNonemptyDecl.types[0].ctors[0]⟩ := by
        simpa [e4, canonNonemptyDecl] using
          (addInduct_const_lookup hwf).2.1 0 (by simp [canonNonemptyDecl]) 0
            (by simp [canonNonemptyDecl])
      have hNeApp : ∀ (env0 : Spec.VEnv) (Γ : List VExpr) {α : VExpr},
          env0.constants vNameNonempty = some ⟨1, vNeTy⟩ →
          env0.HasType 1 Γ α (.sort (.param 0)) →
          env0.HasType 1 Γ (.app (.const vNameNonempty [.param 0]) α) (.sort .zero) := by
        intro env0 Γ α hc hα
        have h0 : env0.HasType 1 Γ (.const vNameNonempty [.param 0]) vNeTy := by
          have h := VEnv.IsDefEq.constDF (env := env0) (U := 1) (Γ := Γ)
            (ls1 := [.param 0]) (ls2 := [.param 0]) hc rfl rfl
            (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Nat.zero_lt_one)
            (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Nat.zero_lt_one)
            (.cons (fun _ => rfl) .nil)
          simpa [VEnv.HasType, vNeTy, VExpr.instL, VLevel.inst] using h
        exact .appDF h0 hα
      have hRecIsTy : e4.IsType 1 []
          (canonNonemptyDecl.recTypeExpr 0 canonNonemptyDecl.types[0]) := by
        have hSort0 : ∀ Γ, e4.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) := fun _ =>
          .sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
        have hMot : e4.HasType 1 [.sort (.param 0)]
            (.forallE (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.sort .zero))
            (.sort (.imax .zero (.succ .zero))) :=
          .forallEDF (hNeApp e4 _ hNeC4 (.bvar .zero)) (.sortDF trivial trivial (fun _ => rfl))
        let Γm : List VExpr :=
          [.forallE (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.sort .zero),
           .sort (.param 0)]
        have hIntroTy : e4.HasType 1 (.bvar 1 :: Γm)
            (.app (.app (.const (VName.mkStr2 "Nonempty" "intro") [.param 0]) (.bvar 2)) (.bvar 0))
            (.app (.const vNameNonempty [.param 0]) (.bvar 2)) := by
          have h0 : e4.HasType 1 (.bvar 1 :: Γm)
              (.const (VName.mkStr2 "Nonempty" "intro") [.param 0])
              (.forallE (.sort (.param 0)) (.forallE (.bvar 0)
                (.app (.const vNameNonempty [.param 0]) (.bvar 1)))) := by
            have h := VEnv.IsDefEq.constDF (env := e4) (U := 1) (Γ := .bvar 1 :: Γm)
              (ls1 := [.param 0]) (ls2 := [.param 0]) hNeIntro4 rfl rfl
              (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Nat.zero_lt_one)
              (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Nat.zero_lt_one)
              (.cons (fun _ => rfl) .nil)
            simpa [VEnv.HasType, canonNonemptyDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
              VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
              VExpr.instL, VLevel.inst] using h
          have h1 := VEnv.IsDefEq.appDF h0 (.bvar (.succ (.succ .zero)))
          simp only [VExpr.inst, VExpr.liftN_zero] at h1
          simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.appDF h1 (.bvar .zero)
        have hMin : e4.HasType 1 Γm
            (.forallE (.bvar 1) (.app (.bvar 1)
              (.app (.app (.const (VName.mkStr2 "Nonempty" "intro") [.param 0]) (.bvar 2))
                (.bvar 0))))
            (.sort (.imax (.param 0) .zero)) :=
          .forallEDF (.bvar (.succ .zero)) (.appDF (.bvar (.succ .zero)) hIntroTy)
        let Γret : List VExpr :=
          [.app (.const vNameNonempty [.param 0]) (.bvar 2),
           .forallE (.bvar 1) (.app (.bvar 1)
             (.app (.app (.const (VName.mkStr2 "Nonempty" "intro") [.param 0]) (.bvar 2))
               (.bvar 0))),
           .forallE (.app (.const vNameNonempty [.param 0]) (.bvar 0)) (.sort .zero),
           .sort (.param 0)]
        have hRet : e4.HasType 1 Γret (.app (.bvar 2) (.bvar 0)) (.sort .zero) := by
          simpa [VEnv.HasType, VExpr.inst, VExpr.liftN] using
            VEnv.IsDefEq.appDF (env := e4) (U := 1) (Γ := Γret)
              (.bvar (.succ (.succ .zero))) (.bvar .zero)
        exact ⟨_, .forallEDF (hSort0 []) (.forallEDF hMot (.forallEDF hMin
          (.forallEDF (hNeApp e4 _ hNeC4 (.bvar (.succ (.succ .zero)))) hRet)))⟩
      have hNameV : lkNameToVName it.name = vNameNonempty := by rw [hnm]; rfl
      have hCNameV : lkNameToVName c.name = VName.mkStr2 "Nonempty" "intro" := by rw [hcnm]; rfl
      have hDeclEq : lkInductDeclaredNames [it] = canonNonemptyDecl.allDeclaredNames := by
        simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, canonNonemptyDecl, hcs, hNameV,
          hCNameV]
      have ⟨lkenv', hAdd⟩ := pe_addInduct1_of_dom (vd := canonNonemptyDecl)
        (vIt := canonNonemptyDecl.types[0]) (lps := [u]) (recLps := [u]) (lkIt := it)
        hConstsDom rfl hwf (pe_nodup_sing u) rfl (pe_nodup_sing u) rfl hNameV
        (by simp [canonNonemptyDecl, hcs])
        (pe_eqv_trExprS hty
          (.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])) (.sort rfl)))
        ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
          (.sortDF trivial trivial (fun _ => rfl))⟩
        (fun ci lkC vC hlk hv => by
          cases ci with
          | succ _ => simp [hcs] at hlk
          | zero =>
            simp only [hcs, canonNonemptyDecl, List.getElem_cons_zero, List.getElem?_cons_zero,
              Option.some.injEq] at hlk hv
            subst hlk; subst hv
            have htrC : TrExprS (canonNonemptyDecl.addIndTypes env) lkenv [u] .empty c.type
                (canonNonemptyDecl.ctorTypeExpr canonNonemptyDecl.types[0]
                  canonNonemptyDecl.types[0].ctors[0]) :=
              pe_eqv_trExprS hcty
                (.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
                  (.forallE (.bvar rfl) (.app (.const (by
                    simp [canonNonemptyDecl, VInductDecl.indLvls, VLevel.params,
                      lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx])) (.bvar rfl))))
            have hTyOf : ∀ env0 : Spec.VEnv, env0.constants vNameNonempty = some ⟨1, vNeTy⟩ →
                env0.IsType 1 [] (canonNonemptyDecl.ctorTypeExpr canonNonemptyDecl.types[0]
                  canonNonemptyDecl.types[0].ctors[0]) := fun env0 hc =>
              ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
                (.forallEDF (.bvar .zero) (hNeApp env0 _ hc (.bvar (.succ .zero))))⟩
            exact ⟨hCNameV, htrC, hTyOf _ hNeInd4, hTyOf _ hNeC4⟩)
        hRecIsTy
      exact ⟨Or.inr ⟨canonNonemptyDecl, by simp, rfl, rfl, hDeclEq.symm, lkenv', hAdd⟩, hDeclEq⟩

public section

/-! ### Stateless & Step-Indexed Decidable Stream Policy Checkers -/

/-- Decidable stateless single-declaration policy checker (sound for arbitrary `(env, lkenv)`). -/
@[expose] def sfCheckStatelessDeclPolicyBool (d : LkDecl) : Bool :=
  sfCheckDeclLevelsLe6Bool 6 d &&
  match d with
  | .axDecl av => sfCheckAxiomCanonStd3Bool av
  | .defnDecl dv => (dv.safety == .safeDef) && sfCheckNameNotStdHook dv.toConstantVal.name
  | .thmDecl tv => sfCheckNameNotStdHook tv.toConstantVal.name
  | .opaqueDecl ov => !ov.isUnsafe && sfCheckNameNotStdHook ov.toConstantVal.name
  | .quotDecl => false
  | .mutualDefnDecl vs =>
      match vs with
      | [] => true
      | first :: _ => first.safety == .safeDef
  | .inductDecl _ _ tys isU =>
      !isU && lkInductPhase1NonNested tys && sfCheckInductNoHookShadowBool tys

/-- Decidable stateless stream checker soundly implying `sfUnivStreamPolicyOk LkAxiomIsCanonStd3`.
-/
@[expose] def sfCheckStatelessStreamPolicyBool (bs : List UInt8) : Bool :=
  match sfDecodeFilePure bs with
  | none => false
  | some ds => ds.all sfCheckStatelessDeclPolicyBool

theorem sfCheckStatelessDeclPolicyBool_sound {d : LkDecl}
    (h : sfCheckStatelessDeclPolicyBool d = true) (env : Spec.VEnv) (lkenv : LkEnv) :
    SfDeclPolicyOn LkAxiomIsCanonStd3 env lkenv d ∧ sfCheckDeclLevelsLe6Bool 6 d = true := by
  unfold sfCheckStatelessDeclPolicyBool at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlvl, hbody⟩ := h
  refine ⟨?_, hlvl⟩
  cases d with
  | axDecl av =>
    exact sfDeclPolicyOn_of_canonStd3_ax ((sfCheckAxiomCanonStd3Bool_iff av).mp hbody) env lkenv
  | defnDecl dv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
      ⟨⟨hbody.1, sfCheckNameNotStdHook_respectsStdHooks_defn hbody.2 _⟩, trivial⟩
  | thmDecl tv =>
    exact sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
      ⟨sfCheckNameNotStdHook_respectsStdHooks_thm hbody _, trivial⟩
  | opaqueDecl ov =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbody
    exact sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
      ⟨⟨hbody.1, sfCheckNameNotStdHook_respectsStdHooks_defn hbody.2 _⟩, trivial⟩
  | quotDecl => cases hbody
  | mutualDefnDecl vs =>
    refine sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc) ⟨?_, trivial⟩
    cases vs with | nil => trivial | cons first _ => simpa [Std3DeclPolicy] using hbody
  | inductDecl lps np tys isU =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbody
    exact sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
      ⟨hbody.1.1, hbody.1.2, Or.inl (sfCheckInductNoHookShadowBool_sound hbody.2)⟩

theorem sfCheckStatelessStreamPolicyBool_sound {bs : List UInt8}
    (h : sfCheckStatelessStreamPolicyBool bs = true) :
    sfUnivStreamPolicyOk LkAxiomIsCanonStd3 bs ∧
    (∃ ds, sfDecodeFilePure bs = some ds ∧ ∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true) := by
  unfold sfCheckStatelessStreamPolicyBool at h
  cases hdec : sfDecodeFilePure bs with
  | none => rw [hdec] at h; cases h
  | some ds =>
    rw [hdec] at h
    have hall := List.all_eq_true.mp h
    refine ⟨fun ds' hdec' d hd env1 lkenv1 => ?_,
      ⟨ds, rfl, fun d hd =>
        (sfCheckStatelessDeclPolicyBool_sound (hall d hd) Spec.VEnv.empty {}).2⟩⟩
    rw [hdec] at hdec'; injection hdec' with hEq; subst hEq
    exact (sfCheckStatelessDeclPolicyBool_sound (hall d hd) env1 lkenv1).1

/-- Decidable step-indexed declaration-sequence policy checker tracking declared names (`declared`)
and canonical `Eq` presence (`eqCanon`): accepts canonical `std3` axioms (`propext`, `Quot.sound`,
`Classical.choice`), canonical prelude hook inductives (`False`, `Eq`, `Iff`, `Nonempty`),
`.quotDecl` after canonical `Eq`, safe non-hook defns/thms, Phase-1 non-nested inductives, and
`Sort 0..6` universe ceilings! -/
@[expose] def sfCheckDeclsPolicyAux (declared : List VName) (eqCanon : Bool) :
    List LkDecl → Bool
  | [] => true
  | d :: rest =>
      sfCheckDeclLevelsLe6Bool 6 d &&
      match d with
      | .axDecl av =>
          sfCheckAxiomCanonStd3Bool av &&
          sfCheckDeclsPolicyAux (lkNameToVName av.toConstantVal.name :: declared) eqCanon rest
      | .defnDecl dv =>
          (dv.safety == .safeDef) && sfCheckNameNotStdHook dv.toConstantVal.name &&
          sfCheckDeclsPolicyAux (lkNameToVName dv.toConstantVal.name :: declared) eqCanon rest
      | .thmDecl tv =>
          sfCheckNameNotStdHook tv.toConstantVal.name &&
          sfCheckDeclsPolicyAux (lkNameToVName tv.toConstantVal.name :: declared) eqCanon rest
      | .opaqueDecl ov =>
          !ov.isUnsafe && sfCheckNameNotStdHook ov.toConstantVal.name &&
          sfCheckDeclsPolicyAux (lkNameToVName ov.toConstantVal.name :: declared) eqCanon rest
      | .quotDecl =>
          eqCanon &&
          sfCheckDeclsPolicyAux
            ([vNameQuot, vNameQuotMk, vNameQuotLift, vNameQuotInd] ++ declared) eqCanon rest
      | .mutualDefnDecl vs =>
          (match vs with | [] => true | first :: _ => first.safety == .safeDef) &&
          sfCheckDeclsPolicyAux declared eqCanon rest
      | .inductDecl lps np tys isU =>
          !isU && lkInductPhase1NonNested tys &&
          if sfCheckInductNoHookShadowBool tys then
            sfCheckDeclsPolicyAux (lkInductDeclaredNames tys ++ declared) eqCanon rest
          else if sfCheckCanonFalseInductBool lps np tys &&
              canonFalseDecl.allDeclaredNames.all (fun nm => !declared.contains nm) then
            sfCheckDeclsPolicyAux (canonFalseDecl.allDeclaredNames ++ declared) eqCanon rest
          else if sfCheckCanonEqInductBool lps np tys &&
              canonEqDecl.allDeclaredNames.all (fun nm => !declared.contains nm) then
            sfCheckDeclsPolicyAux (canonEqDecl.allDeclaredNames ++ declared) true rest
          else if sfCheckCanonIffInductBool lps np tys &&
              canonIffDecl.allDeclaredNames.all (fun nm => !declared.contains nm) then
            sfCheckDeclsPolicyAux (canonIffDecl.allDeclaredNames ++ declared) eqCanon rest
          else if sfCheckCanonNonemptyInductBool lps np tys &&
              canonNonemptyDecl.allDeclaredNames.all (fun nm => !declared.contains nm) then
            sfCheckDeclsPolicyAux (canonNonemptyDecl.allDeclaredNames ++ declared) eqCanon rest
          else false

/-- Decidable policy checker on a decoded `List LkDecl` starting from empty `({}, VEnv.empty)`. -/
@[expose] def sfCheckDeclsPolicyBool (ds : List LkDecl) : Bool :=
  sfCheckDeclsPolicyAux [] false ds

/-- **Master Decidable Stream Policy Checker (`sfCheckStreamPolicyBool`)**:
decodes `bs` via `sfDecodeFilePure` and checks `sfCheckDeclsPolicyBool` (covering `SF-1a`
`roConstInfoIsCanonStd3Axiom`, `lkInductPhase1NonNested`, `LkInductHookSafe`, `.quotDecl`
discipline, and `Sort 0..6` `LkDeclLevelsBound`). -/
@[expose] def sfCheckStreamPolicyBool (bs : List UInt8) : Bool :=
  match sfDecodeFilePure bs with
  | none => false
  | some ds => sfCheckDeclsPolicyBool ds

/-- Inductive name-freshness + canonical-`Eq` tracking invariant for `sfCheckDeclsPolicyAux`. -/
@[expose] def SfPolicyTrackInv (declared : List VName) (eqCanon : Bool)
    (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  (∀ nm : VName, nm ∉ declared → env.constants nm = none) ∧
  (eqCanon = true → ∃ iv : LkInductiveVal,
    lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) ∧
    iv.ctors = [lkStrName2 "Eq" "refl"])

theorem sfPolicyTrackInv_empty : SfPolicyTrackInv [] false {} Spec.VEnv.empty :=
  ⟨fun _ _ => rfl, fun h => by cases h⟩

/-- Extract `vd.WF env`, `env' = vd.addInduct env`, `vd.allDeclaredNames = lkInductDeclaredNames
tys`, and lookup preservation from any safe `AddInduct`. -/
theorem addInduct_declaredNames_and_wf {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hadd : AddInduct lkenv env lps np tys false lkenv' env') :
    ∃ vd : VInductDecl,
      vd.WF env ∧ env' = vd.addInduct env ∧ vd.allDeclaredNames = lkInductDeclaredNames tys ∧
      (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
      (∀ (d : Nat) (lkIt : LkInductiveType), tys[d]? = some lkIt →
        ∃ iv : LkInductiveVal,
          lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
          iv.ctors = lkIt.ctors.map LkConstructor.name) := by
  obtain ⟨_, _, vd, _, _, hlen, hdecl, _, _, hpres, htypes⟩ := hadd
  cases hdecl with
  | induct hwf =>
    have hmapInd : vd.types.map VInductType.name = tys.map (fun it => lkNameToVName it.name) := by
      apply List.ext_getElem (by simp [hlen])
      intro d hd1 hd2
      have hdv : d < vd.types.length := by simpa using hd1
      have hdt : d < tys.length := by simpa using hd2
      simpa using (htypes d tys[d] vd.types[d] (List.getElem?_eq_getElem hdt)
        (List.getElem?_eq_getElem hdv)).1.symm
    have hmapRec : vd.types.map (fun it => it.name.mkRec) =
        tys.map (fun it => (lkNameToVName it.name).mkRec) := by
      have h1 := congrArg (List.map VName.mkRec) hmapInd
      simpa [List.map_map, Function.comp_def] using h1
    have hmapCtors : vd.types.flatMap (fun it => it.ctors.map VInductCtor.name) =
        tys.flatMap (fun it => it.ctors.map (fun c => lkNameToVName c.name)) := by
      have hgo : ∀ (vs : List VInductType) (ls : List LkInductiveType),
          vs.length = ls.length →
          (∀ j (hj1 : j < vs.length) (hj2 : j < ls.length),
            ls[j].ctors.length = vs[j].ctors.length ∧
            ∀ ci (hc1 : ci < ls[j].ctors.length) (hc2 : ci < vs[j].ctors.length),
              lkNameToVName ls[j].ctors[ci].name = vs[j].ctors[ci].name) →
          vs.flatMap (fun it => it.ctors.map VInductCtor.name) =
            ls.flatMap (fun it => it.ctors.map (fun c => lkNameToVName c.name)) := by
        intro vs; induction vs with
        | nil => intro ls hlen0 _; cases ls <;> simp at hlen0 ⊢
        | cons v vs' ih =>
          intro ls hlen0 hall; cases ls with
          | nil => simp at hlen0
          | cons l ls' =>
            simp only [List.flatMap_cons]
            have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            have hcEq : v.ctors.map VInductCtor.name =
                l.ctors.map (fun c => lkNameToVName c.name) := by
              apply List.ext_getElem (by simp; exact h0.1.symm)
              intro ci h1 h2
              have h1' : ci < v.ctors.length := by simpa using h1
              have h2' : ci < l.ctors.length := by simpa using h2
              simpa using (h0.2 ci h2' h1').symm
            rw [hcEq]; congr 1
            exact ih ls' (by simpa using hlen0) fun j hj1 hj2 =>
              hall (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      refine hgo vd.types tys hlen fun j hj1 hj2 => ?_
      have h0 := htypes j tys[j] vd.types[j] (List.getElem?_eq_getElem hj2)
        (List.getElem?_eq_getElem hj1)
      exact ⟨h0.2.1, fun ci hc1 hc2 =>
        (h0.2.2.2.2.1 ci tys[j].ctors[ci] vd.types[j].ctors[ci]
          (List.getElem?_eq_getElem hc1) (List.getElem?_eq_getElem hc2)).1⟩
    refine ⟨vd, hwf, rfl, ?_, hpres, fun d lkIt hlk => ?_⟩
    · simp only [VInductDecl.allDeclaredNames, lkInductDeclaredNames, hmapInd, hmapCtors, hmapRec]
    · have hdt : d < tys.length := (List.getElem?_eq_some_iff.mp hlk).1
      have hdv : d < vd.types.length := hlen ▸ hdt
      have h0 := htypes d lkIt vd.types[d] hlk (List.getElem?_eq_getElem hdv)
      obtain ⟨iv, hivF, _, _, _, _, _, hivC, _⟩ := h0.2.2.2.1
      exact ⟨iv, hivF, hivC⟩

end

private theorem pe_vaddInduct_constants_none {env : Spec.VEnv} {vd : VInductDecl} {nm : VName}
    (h0 : env.constants nm = none) (hnot : nm ∉ vd.allDeclaredNames) :
    (vd.addInduct env).constants nm = none := by
  have hnotT : ∀ it ∈ vd.types, nm ≠ it.name := fun it hit heq =>
    hnot (by simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
             exact Or.inl (Or.inl ⟨it, hit, heq.symm⟩))
  have hnotC : ∀ it ∈ vd.types, ∀ c ∈ it.ctors, nm ≠ c.name := fun it hit c hc heq =>
    hnot (by simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_flatMap,
               List.mem_map]
             exact Or.inl (Or.inr ⟨it, hit, c, hc, heq.symm⟩))
  have hnotR : ∀ it ∈ vd.types, nm ≠ it.name.mkRec := fun it hit heq =>
    hnot (by simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
             exact Or.inr ⟨it, hit, heq.symm⟩)
  have hT : ∀ (ts : List VInductType) (e : Spec.VEnv),
      (∀ it ∈ ts, nm ≠ it.name) → e.constants nm = none →
      (ts.foldl (fun acc it => acc.addConstRaw it.name ⟨vd.uvars, vd.indTypeExpr it⟩)
        e).constants nm = none := by
    intro ts; induction ts with
    | nil => intro _ _ he; exact he
    | cons it rest ih =>
      intro e hne he; simp only [List.foldl_cons]
      exact ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (by simp [Spec.VEnv.addConstRaw, hne it List.mem_cons_self, he])
  have hC : ∀ (ts : List VInductType) (e : Spec.VEnv),
      (∀ it ∈ ts, ∀ c ∈ it.ctors, nm ≠ c.name) → e.constants nm = none →
      (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
        acc'.addConstRaw c.name ⟨vd.uvars, vd.ctorTypeExpr it c⟩) acc) e).constants nm = none := by
    intro ts; induction ts with
    | nil => intro _ _ he; exact he
    | cons it rest ih =>
      intro e hne he; simp only [List.foldl_cons]
      refine ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx)) ?_
      have hc0 := hne it List.mem_cons_self
      generalize it.ctors = cs at hc0
      induction cs generalizing e with
      | nil => exact he
      | cons c cs' ihc =>
        simp only [List.foldl_cons]
        exact ihc _ (by simp [Spec.VEnv.addConstRaw, hc0 c List.mem_cons_self, he])
          (fun z hz => hc0 z (List.mem_cons_of_mem _ hz))
  have hR : ∀ (d : Nat) (ts : List VInductType) (e : Spec.VEnv),
      (∀ it ∈ ts, nm ≠ it.name.mkRec) → e.constants nm = none →
      (VInductDecl.addRecs.go vd d e ts).constants nm = none := by
    intro d ts; induction ts generalizing d with
    | nil => intro _ _ he; exact he
    | cons it rest ih =>
      intro e hne he; simp only [VInductDecl.addRecs.go]
      exact ih (d + 1) _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (by simp [Spec.VEnv.addConstRaw, hne it List.mem_cons_self, he])
  unfold VInductDecl.addInduct Spec.VEnv.addDefEqList VInductDecl.addRecs
    VInductDecl.addCtors VInductDecl.addIndTypes
  exact hR 0 vd.types _ hnotR (hC vd.types _ hnotC (hT vd.types env hnotT h0))

private theorem pe_allNotMem_of_allBool {declared : List VName} {nms : List VName}
    (h : nms.all (fun nm => !declared.contains nm) = true) :
    ∀ nm ∈ nms, nm ∉ declared := fun nm hmem hdec => by
  have hb := List.all_eq_true.mp h nm hmem
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hb
  exact hb hdec

public section

/-- **Core Single-Step Policy Soundness Lemma (Shared by 13-Rule `SfStreamPolicyOn` AND 19-Rule
`SfStreamPolicyOnCastB`!)**:
from one checked step of `sfCheckDeclsPolicyAux` and `SfPolicyTrackInv`, yields BOTH:
1. `SfDeclPolicyOn LkAxiomIsCanonStd3 env0 lkenv0 d` (given ONLY `hConstsDom`), AND
2. `sfCheckDeclLevelsLe6Bool 6 d = true`, AND
3. the exact next `(declared', eqCanon')` preserving `SfPolicyTrackInv` across ANY `AddLkDecl`
   step! -/
theorem sfCheckDeclsPolicyAux_step_sound
    {declared : List VName} {eqCanon : Bool} {d : LkDecl} {rest : List LkDecl}
    (hchk : sfCheckDeclsPolicyAux declared eqCanon (d :: rest) = true) :
    sfCheckDeclLevelsLe6Bool 6 d = true ∧
    ∃ (declared' : List VName) (eqCanon' : Bool),
      sfCheckDeclsPolicyAux declared' eqCanon' rest = true ∧
      (∀ (lkenv0 : LkEnv) (env0 : Spec.VEnv),
        SfPolicyTrackInv declared eqCanon lkenv0 env0 →
        (∀ nm ci, lkenv0.find? nm = some ci →
          ∃ vc, env0.constants (lkNameToVName nm) = some vc) →
        SfDeclPolicyOn LkAxiomIsCanonStd3 env0 lkenv0 d) ∧
      (∀ (lkenv0 lkenv1 : LkEnv) (env0 env1 : Spec.VEnv),
        SfPolicyTrackInv declared eqCanon lkenv0 env0 →
        AddLkDecl lkenv0 env0 d lkenv1 env1 →
        SfPolicyTrackInv declared' eqCanon' lkenv1 env1) := by
  unfold sfCheckDeclsPolicyAux at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hlvl, hbody⟩ := hchk
  refine ⟨hlvl, ?_⟩
  cases d with
  | axDecl av =>
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨haxB, hrest⟩ := hbody
    have hax : LkAxiomIsCanonStd3 av := (sfCheckAxiomCanonStd3Bool_iff av).mp haxB
    refine ⟨lkNameToVName av.toConstantVal.name :: declared, eqCanon, hrest,
      fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_canonStd3_ax hax env0 lkenv0,
      fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
    obtain ⟨_, _, hlkAdd, _, _, hvAdd⟩ := hadd
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hvAdd with
    | ax _ _ _ =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]; exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | defnDecl dv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    obtain ⟨⟨hsaf, hnh⟩, hrest⟩ := hbody
    refine ⟨lkNameToVName dv.toConstantVal.name :: declared, eqCanon, hrest,
      fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
        ⟨⟨hsaf, sfCheckNameNotStdHook_respectsStdHooks_defn hnh _⟩, trivial⟩,
      fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
    obtain ⟨_, _, hlkAdd, _, _, _, _, hvAdd⟩ := hadd
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hvAdd with
    | defn _ _ _ _ _ =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]
        exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | thmDecl tv =>
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨hnh, hrest⟩ := hbody
    refine ⟨lkNameToVName tv.toConstantVal.name :: declared, eqCanon, hrest,
      fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
        ⟨sfCheckNameNotStdHook_respectsStdHooks_thm hnh _, trivial⟩,
      fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
    obtain ⟨_, hlkAdd, _, _, _, _, hvAdd⟩ := hadd
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hvAdd with
    | thm _ _ _ _ _ =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]; exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | opaqueDecl ov =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbody
    obtain ⟨⟨hns, hnh⟩, hrest⟩ := hbody
    refine ⟨lkNameToVName ov.toConstantVal.name :: declared, eqCanon, hrest,
      fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
        ⟨⟨hns, sfCheckNameNotStdHook_respectsStdHooks_defn hnh _⟩, trivial⟩,
      fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
    obtain ⟨_, _, hlkAdd, _, _, _, _, hvAdd⟩ := hadd
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hvAdd with
    | opaq _ _ _ _ _ =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]; exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | quotDecl =>
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨heqC, hrest⟩ := hbody
    refine ⟨[vNameQuot, vNameQuotMk, vNameQuotLift, vNameQuotInd] ++ declared, eqCanon, hrest,
      fun lkenv0 env0 hinv _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc) ⟨fun iv hiv => ?_,
        trivial⟩,
      fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
    · obtain ⟨iv0, hiv0, hcts0⟩ := hinv.2 heqC
      rw [hiv0] at hiv; injection hiv with h1; injection h1 with h2; subst h2; exact hcts0
    · rcases hadd with ⟨_, rfl, rfl⟩ | ⟨_, hvAdd, _, _, hpres, _, _, _, _⟩
      · exact ⟨fun nm hnm => hinv.1 nm (fun h => hnm (List.mem_append_right _ h)), hinv.2⟩
      · cases hvAdd with
        | quot _ =>
          refine ⟨fun nm hnm => ?_, fun hEqT => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
            rcases hnm with ⟨⟨h1, h2, h3, h4⟩, hdec⟩
            unfold Spec.VEnv.addQuot Spec.VEnv.addDefEqList Spec.VEnv.addConstRaw
            dsimp only
            rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
            exact hinv.1 nm hdec
          · obtain ⟨iv, hiv, hcts⟩ := hinv.2 hEqT; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | mutualDefnDecl vs =>
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨hsaf, hrest⟩ := hbody
    refine ⟨declared, eqCanon, hrest,
      fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc) ⟨?_, trivial⟩,
      fun _ _ _ _ _ hadd => ?_⟩
    · cases vs with | nil => trivial | cons first _ => simpa [Std3DeclPolicy] using hsaf
    · rcases hadd with ⟨first, restV, hvs, hne, _⟩
      subst hvs; simp only [beq_iff_eq] at hsaf; exact absurd hsaf hne
  | inductDecl lps np tys isU =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbody
    obtain ⟨⟨hisU, hnn⟩, hbr⟩ := hbody
    subst hisU
    by_cases hnh : sfCheckInductNoHookShadowBool tys = true
    · rw [ite_eq_left hnh] at hbr
      refine ⟨lkInductDeclaredNames tys ++ declared, eqCanon, hbr,
        fun lkenv0 env0 _ _ => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
          ⟨rfl, hnn, Or.inl (sfCheckInductNoHookShadowBool_sound hnh)⟩,
        fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
      obtain ⟨vd, _, rfl, hdeclEq, hpres, _⟩ := addInduct_declaredNames_and_wf hadd
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_append, not_or] at hnm
        exact pe_vaddInduct_constants_none (hinv.1 nm hnm.2) (hdeclEq ▸ hnm.1)
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
    rw [ite_eq_right hnh] at hbr
    by_cases hf : sfCheckCanonFalseInductBool lps np tys = true ∧
        canonFalseDecl.allDeclaredNames.all (fun nm => !declared.contains nm) = true
    · rw [ite_eq_left hf] at hbr
      have hDeclEq : lkInductDeclaredNames tys = canonFalseDecl.allDeclaredNames :=
        (pe_canonFalse_hookSafe (lkenv := {}) (env := Spec.VEnv.empty)
          (fun _ _ h => by simp [LkEnv.find?] at h) (fun _ _ => rfl) hf.1).2
      refine ⟨canonFalseDecl.allDeclaredNames ++ declared, eqCanon, hbr,
        fun lkenv0 env0 hinv hdom => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
          ⟨rfl, hnn, (pe_canonFalse_hookSafe hdom
            (fun nm hm => hinv.1 nm (pe_allNotMem_of_allBool hf.2 nm hm)) hf.1).1⟩,
        fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
      obtain ⟨vd, _, rfl, hvdEq, hpres, _⟩ := addInduct_declaredNames_and_wf hadd
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_append, not_or] at hnm
        exact pe_vaddInduct_constants_none (hinv.1 nm hnm.2) (hvdEq.trans hDeclEq ▸ hnm.1)
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
    rw [ite_eq_right hf] at hbr
    by_cases he : sfCheckCanonEqInductBool lps np tys = true ∧
        canonEqDecl.allDeclaredNames.all (fun nm => !declared.contains nm) = true
    · rw [ite_eq_left he] at hbr
      obtain ⟨_, hDeclEq, it, c, htysEq, hitNm, hitCt, hcNm⟩ :=
        pe_canonEq_hookSafe (lkenv := {}) (env := Spec.VEnv.empty)
          (fun _ _ h => by simp [LkEnv.find?] at h) (fun _ _ => rfl) he.1
      refine ⟨canonEqDecl.allDeclaredNames ++ declared, true, hbr,
        fun lkenv0 env0 hinv hdom => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
          ⟨rfl, hnn, (pe_canonEq_hookSafe hdom
            (fun nm hm => hinv.1 nm (pe_allNotMem_of_allBool he.2 nm hm)) he.1).1⟩,
        fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
      obtain ⟨vd, _, rfl, hvdEq, _, hiv0⟩ := addInduct_declaredNames_and_wf hadd
      refine ⟨fun nm hnm => ?_, fun _ => ?_⟩
      · simp only [List.mem_append, not_or] at hnm
        exact pe_vaddInduct_constants_none (hinv.1 nm hnm.2) (hvdEq.trans hDeclEq ▸ hnm.1)
      · obtain ⟨iv, hivF, hivC⟩ := hiv0 0 it (by simp [htysEq])
        rw [hitNm] at hivF; rw [hitCt, List.map_singleton, hcNm] at hivC
        exact ⟨iv, hivF, hivC⟩
    rw [ite_eq_right he] at hbr
    by_cases hi : sfCheckCanonIffInductBool lps np tys = true ∧
        canonIffDecl.allDeclaredNames.all (fun nm => !declared.contains nm) = true
    · rw [ite_eq_left hi] at hbr
      have hDeclEq : lkInductDeclaredNames tys = canonIffDecl.allDeclaredNames :=
        (pe_canonIff_hookSafe (lkenv := {}) (env := Spec.VEnv.empty)
          (fun _ _ h => by simp [LkEnv.find?] at h) (fun _ _ => rfl) hi.1).2
      refine ⟨canonIffDecl.allDeclaredNames ++ declared, eqCanon, hbr,
        fun lkenv0 env0 hinv hdom => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
          ⟨rfl, hnn, (pe_canonIff_hookSafe hdom
            (fun nm hm => hinv.1 nm (pe_allNotMem_of_allBool hi.2 nm hm)) hi.1).1⟩,
        fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
      obtain ⟨vd, _, rfl, hvdEq, hpres, _⟩ := addInduct_declaredNames_and_wf hadd
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_append, not_or] at hnm
        exact pe_vaddInduct_constants_none (hinv.1 nm hnm.2) (hvdEq.trans hDeclEq ▸ hnm.1)
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
    rw [ite_eq_right hi] at hbr
    by_cases hne : sfCheckCanonNonemptyInductBool lps np tys = true ∧
        canonNonemptyDecl.allDeclaredNames.all (fun nm => !declared.contains nm) = true
    · rw [ite_eq_left hne] at hbr
      have hDeclEq : lkInductDeclaredNames tys = canonNonemptyDecl.allDeclaredNames :=
        (pe_canonNonempty_hookSafe (lkenv := {}) (env := Spec.VEnv.empty)
          (fun _ _ h => by simp [LkEnv.find?] at h) (fun _ _ => rfl) hne.1).2
      refine ⟨canonNonemptyDecl.allDeclaredNames ++ declared, eqCanon, hbr,
        fun lkenv0 env0 hinv hdom => sfDeclPolicyOn_of_nonAx (fun _ hc => by cases hc)
          ⟨rfl, hnn, (pe_canonNonempty_hookSafe hdom
            (fun nm hm => hinv.1 nm (pe_allNotMem_of_allBool hne.2 nm hm)) hne.1).1⟩,
        fun lkenv0 lkenv1 env0 env1 hinv hadd => ?_⟩
      obtain ⟨vd, _, rfl, hvdEq, hpres, _⟩ := addInduct_declaredNames_and_wf hadd
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_append, not_or] at hnm
        exact pe_vaddInduct_constants_none (hinv.1 nm hnm.2) (hvdEq.trans hDeclEq ▸ hnm.1)
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
    rw [ite_eq_right hne] at hbr; cases hbr

theorem sfCheckDeclsPolicyAux_levelsLe6 :
    ∀ {ds : List LkDecl} {declared : List VName} {eqCanon : Bool},
      sfCheckDeclsPolicyAux declared eqCanon ds = true →
      ∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true
  | [], _, _, _, _, h => by cases h
  | d :: rest, declared, eqCanon, hchk, x, hx => by
    obtain ⟨hlvl, _, _, hrest, _, _⟩ := sfCheckDeclsPolicyAux_step_sound hchk
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact hlvl
    · exact sfCheckDeclsPolicyAux_levelsLe6 hrest x hxr

theorem sfCheckDeclsPolicyAux_sound_streamPolicyOn :
    ∀ {ds : List LkDecl} {declared : List VName} {eqCanon : Bool}
      {lkenv0 : LkEnv} {env0 : Spec.VEnv},
      sfCheckDeclsPolicyAux declared eqCanon ds = true →
      SfPolicyTrackInv declared eqCanon lkenv0 env0 →
      SfStreamPolicyOn LkAxiomIsCanonStd3 lkenv0 env0 ds ∧
      (∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true)
  | [], _, _, _, _, _, _ => ⟨trivial, fun _ h => by cases h⟩
  | d :: rest, declared, eqCanon, lkenv0, env0, hchk, hinv => by
    obtain ⟨hlvl, declared', eqCanon', hrest, hpol, hpres⟩ :=
      sfCheckDeclsPolicyAux_step_sound hchk
    refine ⟨⟨fun _ _ _ htr _ => hpol lkenv0 env0 hinv (fun nm ci hf =>
        let ⟨vc, hvc, _⟩ := htr.1.consts_tr nm ci hf; ⟨vc, hvc⟩),
      fun lkenv1 env1 hstep =>
        (sfCheckDeclsPolicyAux_sound_streamPolicyOn hrest (hpres lkenv0 lkenv1 env0 env1 hinv
          hstep.1)).1⟩,
      sfCheckDeclsPolicyAux_levelsLe6 hchk⟩

/-- **Master Decidable Checker Soundness into `SF-3b` / `SF-D2` `SfStreamPolicyOn`**:
`sfCheckStreamPolicyBool bs = true` proves BOTH clean decoding `sfDecodeFilePure bs = some ds`,
full step-indexed `SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds`, AND `Sort 0..6`
ceiling `sfCheckDeclLevelsLe6Bool 6 d = true` for every declaration `d ∈ ds`! -/
theorem sfCheckStreamPolicyBool_sound_streamPolicyOn {bs : List UInt8}
    (h : sfCheckStreamPolicyBool bs = true) :
    ∃ ds : List LkDecl,
      sfDecodeFilePure bs = some ds ∧
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds ∧
      (∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true) := by
  unfold sfCheckStreamPolicyBool sfCheckDeclsPolicyBool at h
  cases hdec : sfDecodeFilePure bs with
  | none => rw [hdec] at h; cases h
  | some ds =>
    rw [hdec] at h
    obtain ⟨hpol, hlvl⟩ := sfCheckDeclsPolicyAux_sound_streamPolicyOn h sfPolicyTrackInv_empty
    exact ⟨ds, rfl, hpol, hlvl⟩

/-- Helper: extract step-indexed `SfStreamPolicyOn` from `sfCheckStreamPolicyBool bs = true`. -/
theorem sfStreamPolicyOn_of_checked {bs : List UInt8} (h : sfCheckStreamPolicyBool bs = true) :
    ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds := fun ds hdec => by
  obtain ⟨ds0, hdec0, hpol, _⟩ := sfCheckStreamPolicyBool_sound_streamPolicyOn h
  rw [hdec0] at hdec; injection hdec with hEq; subst hEq; exact hpol

/-- **Non-Vacuous Step-Indexed 19-Rule CastB Stream Policy (`SfStreamPolicyOnCastB`)**:
replaces stateless `∀ d ∈ ds, ∀ env1 lkenv1` with step-indexed tracking across `DeclAddOutcomeCastB`
starting from `({}, Spec.VEnv.empty)`, matching `SF-3b`'s `SfStreamPolicyOn` for 19-rule CastB! -/
@[expose] def SfStreamPolicyOnCastB (CanonAxOk : LkAxiomVal → Prop)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) : List LkDecl → Prop
  | [] => True
  | d :: rest =>
      (WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
       TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
       EnvFreshAligned lkenv env →
       SfDeclPolicyOn CanonAxOk env lkenv d) ∧
      ∀ budSub' bud' oc' lkenv' env',
        DeclAddOutcomeCastB budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' →
        SfStreamPolicyOnCastB CanonAxOk budSub' bud' oc' lkenv' env' rest

/-- **Non-Vacuous Byte-Stream Policy (`sfUnivStepStreamPolicyOk`)**:
holds unconditionally (`0` hyps!) for `bs_kissat`, `bs_kissat_cic`, `sfStreamDefP0`, `bs_cec`,
`bs_cec_cic`, `bs_arisca`, and `bs_arisca_cic`! -/
@[expose] def sfUnivStepStreamPolicyOk (CanonAxOk : LkAxiomVal → Prop) (bs : List UInt8) : Prop :=
  ∀ ds, sfDecodeFilePure bs = some ds →
    SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds

/-- **Non-Vacuous 19-Rule Step-Indexed Native Postcondition (`sfUnivStepNativePostCastB`)**:
identical to `sfUnivNativePostCastB`, except the policy guard is NON-VACUOUS
`sfUnivStepStreamPolicyOk`! -/
@[expose] def sfUnivStepNativePostCastB (CanonAxOk : LkAxiomVal → Prop) : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | none => True
    | some bs =>
      sfUnivStepStreamPolicyOk CanonAxOk bs →
      obs.rc = 0#64 →
        ∃ (ds : List LkDecl) (budSub' bud' : VBudget)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          sfDecodeFilePure bs = some ds ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧
          Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some { uvars := 0, type := .sort .zero } →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName []))

end

private theorem pe_castB_step_pres {declared : List VName} {eqCanon : Bool}
    {d : LkDecl} {rest : List LkDecl}
    (hchk : sfCheckDeclsPolicyAux declared eqCanon (d :: rest) = true) :
    ∃ (declared' : List VName) (eqCanon' : Bool),
      sfCheckDeclsPolicyAux declared' eqCanon' rest = true ∧
      (∀ (lkenv0 : LkEnv) (env0 : Spec.VEnv),
        SfPolicyTrackInv declared eqCanon lkenv0 env0 →
        (∀ nm ci, lkenv0.find? nm = some ci →
          ∃ vc, env0.constants (lkNameToVName nm) = some vc) →
        SfDeclPolicyOn LkAxiomIsCanonStd3 env0 lkenv0 d) ∧
      (∀ (budSub bud budSub' bud' : VBudget)
        (oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv0 lkenv1 : LkEnv) (env0 env1 : Spec.VEnv),
        SfPolicyTrackInv declared eqCanon lkenv0 env0 →
        DeclAddOutcomeCastB budSub bud lkenv0 env0 oc d budSub' bud' lkenv1 env1 oc' →
        SfPolicyTrackInv declared' eqCanon' lkenv1 env1) := by
  obtain ⟨_, dec', eqC', hrestS, hpolMain, hpresAdd⟩ := sfCheckDeclsPolicyAux_step_sound hchk
  cases d with
  | quotDecl =>
    refine ⟨dec', eqC', hrestS, hpolMain, fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
    rcases hout.2.2.2.2 with h1 | ⟨_, hAQ, _⟩
    · exact hpresAdd lkenv0 lkenv1 env0 env1 hinv (Or.inl h1)
    · exact hpresAdd lkenv0 lkenv1 env0 env1 hinv hAQ
  | mutualDefnDecl _ =>
    exact ⟨dec', eqC', hrestS, hpolMain, fun _ _ _ _ _ _ _ _ _ _ _ hout => False.elim hout.2.2.2.2⟩
  | inductDecl lps np tys isU =>
    cases isU with
    | true => unfold sfCheckDeclsPolicyAux at hchk; simp at hchk
    | false =>
      refine ⟨dec', eqC', hrestS, hpolMain, fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
      obtain ⟨_, hAdd, _⟩ := hout.2.2.2.2
      exact hpresAdd lkenv0 lkenv1 env0 env1 hinv hAdd
  | axDecl av =>
    unfold sfCheckDeclsPolicyAux at hchk; simp only [Bool.and_eq_true] at hchk
    refine ⟨lkNameToVName av.toConstantVal.name :: declared, eqCanon, hchk.2.2, hpolMain,
      fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
    obtain ⟨_, _, hlkAdd, ty', _, hAddC⟩ := hout.2.2.2.2
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    generalize hdx : VDecl.ax (lkNameToVName av.toConstantVal.name)
      av.toConstantVal.levelParams.length ty' = dV at hAddC
    cases hAddC with
    | axPropext | axQuotSound | axClassicalChoice =>
      injection hdx with hnmEq _ _
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addConstRaw, hnmEq ▸ hnm.1, ↓reduceIte]; exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
    | defn | thm | quot | induct => cases hdx
  | defnDecl dv =>
    unfold sfCheckDeclsPolicyAux at hchk; simp only [Bool.and_eq_true] at hchk
    refine ⟨lkNameToVName dv.toConstantVal.name :: declared, eqCanon, hchk.2.2, hpolMain,
      fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
    obtain ⟨_, _, hlkAdd, _, _, _, _, hAddC⟩ := hout.2.2.2.2
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hAddC with
    | defn =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]
        exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | thmDecl tv =>
    unfold sfCheckDeclsPolicyAux at hchk; simp only [Bool.and_eq_true] at hchk
    refine ⟨lkNameToVName tv.toConstantVal.name :: declared, eqCanon, hchk.2.2, hpolMain,
      fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
    obtain ⟨_, hlkAdd, _, _, _, _, hAddC⟩ := hout.2.2.2.2
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hAddC with
    | thm =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]; exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩
  | opaqueDecl ov =>
    unfold sfCheckDeclsPolicyAux at hchk; simp only [Bool.and_eq_true] at hchk
    refine ⟨lkNameToVName ov.toConstantVal.name :: declared, eqCanon, hchk.2.2, hpolMain,
      fun _ _ _ _ _ _ lkenv0 lkenv1 env0 env1 hinv hout => ?_⟩
    obtain ⟨_, _, hlkAdd, _, _, _, _, hAddC⟩ := hout.2.2.2.2
    have hpres := (Env.DeclCicBridge.lkEnv_addConst_props hlkAdd).2.2.2.2.1
    cases hAddC with
    | defn =>
      refine ⟨fun nm hnm => ?_, fun heqC => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hnm.1, ↓reduceIte]
        exact hinv.1 nm hnm.2
      · obtain ⟨iv, hiv, hcts⟩ := hinv.2 heqC; exact ⟨iv, hpres _ _ hiv, hcts⟩

public section

theorem sfCheckDeclsPolicyAux_sound_castB :
    ∀ {ds : List LkDecl} {declared : List VName} {eqCanon : Bool}
      {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv0 : LkEnv} {env0 : Spec.VEnv},
      sfCheckDeclsPolicyAux declared eqCanon ds = true →
      SfPolicyTrackInv declared eqCanon lkenv0 env0 →
      SfStreamPolicyOnCastB LkAxiomIsCanonStd3 budSub bud oc lkenv0 env0 ds
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | d :: rest, declared, eqCanon, budSub, bud, oc, lkenv0, env0, hchk, hinv => by
      obtain ⟨dec', eqC', hrest, hpol, hpres⟩ := pe_castB_step_pres hchk
      refine ⟨fun _ htr _ => hpol lkenv0 env0 hinv (fun nm ci hf =>
          let ⟨vc, hvc, _⟩ := htr.consts_tr nm ci hf; ⟨vc, hvc⟩),
        fun budSub' bud' oc' lkenv1 env1 hout =>
          sfCheckDeclsPolicyAux_sound_castB hrest
            (hpres budSub bud budSub' bud' oc oc' lkenv0 lkenv1 env0 env1 hinv hout)⟩

/-- **Master Decidable Checker Soundness into Non-Vacuous 19-Rule CastB + 13-Rule Policy**:
`sfCheckStreamPolicyBool bs = true` simultaneously proves:
1. Non-vacuous 19-rule `sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs`,
2. Exact decoding `sfDecodeFilePure bs = some ds`,
3. Non-vacuous 13-rule `SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds`, AND
4. `Sort 0..6` universe ceiling `∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true`! -/
theorem sfCheckStreamPolicyBool_sound_castB {bs : List UInt8}
    (h : sfCheckStreamPolicyBool bs = true) :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs ∧
    (∃ ds : List LkDecl,
      sfDecodeFilePure bs = some ds ∧
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds ∧
      (∀ d ∈ ds, sfCheckDeclLevelsLe6Bool 6 d = true)) := by
  obtain ⟨ds, hdec, hpol13, hlvl⟩ := sfCheckStreamPolicyBool_sound_streamPolicyOn h
  refine ⟨fun ds' hdec' => ?_, ⟨ds, hdec, hpol13, hlvl⟩⟩
  unfold sfCheckStreamPolicyBool sfCheckDeclsPolicyBool at h
  rw [hdec'] at h
  exact sfCheckDeclsPolicyAux_sound_castB h sfPolicyTrackInv_empty

/-- **`0`-Hyp Stateless `sfUnivStreamPolicyOk` for `sfStreamDefP0`** (no hook inductives!). -/
theorem sfUnivStreamPolicyOk_sfStreamDefP0 :
    sfUnivStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0 := by
  have hdef : sfDecodeFilePure sfStreamDefP0 = some [defP0Decl] := sfDecodeFilePure_defP0
  have hStat : sfCheckStatelessStreamPolicyBool sfStreamDefP0 = true := by
    unfold sfCheckStatelessStreamPolicyBool; rw [hdef]
    simp only [List.all_cons, List.all_nil, sfCheckStatelessDeclPolicyBool,
      sfCheckDeclLevelsLe6Bool, sfCheckExprLevelsLe6Bool, sfCheckNameNotStdHook, lkStdHookNames,
      lkNameToVName, defP0Decl, lkStrName1, vNameEq, vNameIff, vNameNonempty, vNameQuot,
      vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
    decide
  exact (sfCheckStatelessStreamPolicyBool_sound hStat).1

theorem sfCheckStreamPolicyBool_sfStreamDefP0 : sfCheckStreamPolicyBool sfStreamDefP0 = true := by
  have hdef : sfDecodeFilePure sfStreamDefP0 = some [defP0Decl] := sfDecodeFilePure_defP0
  unfold sfCheckStreamPolicyBool sfCheckDeclsPolicyBool; rw [hdef]
  simp only [sfCheckDeclsPolicyAux, sfCheckDeclLevelsLe6Bool, sfCheckExprLevelsLe6Bool,
    sfCheckNameNotStdHook, lkStdHookNames, lkNameToVName, defP0Decl, lkStrName1, vNameEq,
    vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
  decide

theorem sfStreamPolicyOn_sfStreamDefP0 :
    ∀ ds, sfDecodeFilePure sfStreamDefP0 = some ds →
      SfStreamPolicyOn LkAxiomIsCanonStd3 {} Spec.VEnv.empty ds :=
  sfStreamPolicyOn_of_checked sfCheckStreamPolicyBool_sfStreamDefP0

theorem sfUnivStepStreamPolicyOk_sfStreamDefP0 :
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 sfStreamDefP0 :=
  (sfCheckStreamPolicyBool_sound_castB sfCheckStreamPolicyBool_sfStreamDefP0).1

/-- Adversarial policy rejections (`0` hyps): `axiom evil : False`, spoofed `axiom propext : False`,
spoofed `inductive False | mk`, `Sort 7` (exceeds `Sort 0..6`), and `.quotDecl` before `Eq`! -/
theorem sfCheckDeclsPolicyBool_adversarial_rejections :
    sfCheckDeclsPolicyBool [.axDecl
      { toConstantVal := { name := lkStrName1 "evil", levelParams := []
                         , type := .const (lkStrName1 "False") [] }
      , isUnsafe := false }] = false ∧
    sfCheckDeclsPolicyBool [.axDecl
      { toConstantVal := { name := lkStrName1 "propext", levelParams := []
                         , type := .const (lkStrName1 "False") [] }
      , isUnsafe := false }] = false ∧
    sfCheckDeclsPolicyBool [.inductDecl [] 0
      [{ name := lkStrName1 "False", type := .sort .zero
       , ctors := [{ name := lkStrName2 "False" "mk", type := .const (lkStrName1 "False") [] }] }]
      false] = false ∧
    sfCheckDeclsPolicyBool [.defnDecl
      { toConstantVal := { name := lkStrName1 "HighUniv", levelParams := []
                         , type := .sort (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                             (.succ .zero)))))))) }
      , value := .sort (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
      , hints := .opaqueHint, safety := .safeDef, all := [] }] = false ∧
    sfCheckDeclsPolicyBool [.quotDecl] = false := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · simp only [sfCheckDeclsPolicyBool, sfCheckDeclsPolicyAux, sfCheckDeclLevelsLe6Bool,
      sfCheckExprLevelsLe6Bool, sfCheckAxiomCanonStd3Bool, roConstInfoIsCanonStd3Axiom,
      lkConstValToRo, lkNameToRo, lkExprToRo, lkStrName1,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
  · simp only [sfCheckDeclsPolicyBool, sfCheckDeclsPolicyAux, sfCheckDeclLevelsLe6Bool,
      sfCheckExprLevelsLe6Bool, sfCheckAxiomCanonStd3Bool, roConstInfoIsCanonStd3Axiom,
      lkConstValToRo, lkNameToRo, lkExprToRo, lkStrName1,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
  · have hNoShad : sfCheckInductNoHookShadowBool
        [{ name := lkStrName1 "False", type := .sort .zero
         , ctors := [{ name := lkStrName2 "False" "mk"
                     , type := .const (lkStrName1 "False") [] }] }] = false := by
      simp only [sfCheckInductNoHookShadowBool, lkInductDeclaredNames, lkStdHookNames,
        lkStrName1, lkStrName2, vNameEq, vNameIff, vNameNonempty, vNameQuot,
        vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2, VName.mkRec,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    have hF : sfCheckCanonFalseInductBool [] 0
        [{ name := lkStrName1 "False", type := .sort .zero
         , ctors := [{ name := lkStrName2 "False" "mk"
                     , type := .const (lkStrName1 "False") [] }] }] = false := by
      simp [sfCheckCanonFalseInductBool]
    have hI : sfCheckCanonIffInductBool [] 0
        [{ name := lkStrName1 "False", type := .sort .zero
         , ctors := [{ name := lkStrName2 "False" "mk"
                     , type := .const (lkStrName1 "False") [] }] }] = false := by
      simp only [sfCheckCanonIffInductBool, lkStrName1,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    simp [sfCheckDeclsPolicyBool, sfCheckDeclsPolicyAux, hNoShad, hF, hI,
      sfCheckCanonEqInductBool, sfCheckCanonNonemptyInductBool]

/-- **P0 Formal Obstruction #1 (`not_sfUnivStreamPolicyOk_of_hook_induct`, `0` hyps):**
stateless `sfUnivStreamPolicyOk` (`∀ d ∈ ds, ∀ env1 lkenv1, ...`) is **PROVABLY FALSE** on ANY
stream declaring a built-in kernel hook inductive (`False`, `Eq`, `Iff`, `Nonempty`)! -/
theorem not_sfUnivStreamPolicyOk_of_hook_induct {CanonAxOk : LkAxiomVal → Prop}
    {bs : List UInt8} {ds : List LkDecl} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {nm : VName}
    (hdec : sfDecodeFilePure bs = some ds)
    (hmem : LkDecl.inductDecl lps np tys isU ∈ ds)
    (hHook : nm ∈ lkStdHookNames) (hDecl : nm ∈ lkInductDeclaredNames tys) :
    ¬ sfUnivStreamPolicyOk CanonAxOk bs := by
  intro hPol
  let envBad : Spec.VEnv := Spec.VEnv.empty.addConstRaw nm ⟨0, .sort .zero⟩
  have hDeclPol := hPol ds hdec (.inductDecl lps np tys isU) hmem envBad {}
  have hHookSafe : LkInductHookSafe {} envBad lps np tys :=
    (hDeclPol.non_ax_ok (fun _ h => by cases h)).2.2
  rcases hHookSafe with hNoShad | ⟨vd, _, _, _, _, lkenv', hAdd⟩
  · exact hNoShad nm hHook hDecl
  · obtain ⟨vd', hwf', _, hvdEq, _, _⟩ := addInduct_declaredNames_and_wf hAdd
    have hFresh : envBad.constants nm = none := hwf'.names_fresh nm (hvdEq ▸ hDecl)
    have hSome : envBad.constants nm = some ⟨0, .sort .zero⟩ := by
      simp [envBad, Spec.VEnv.addConstRaw]
    rw [hSome] at hFresh; cases hFresh

/-- **P0 Formal Obstruction #2 (`not_sfUnivStreamPolicyOk_of_quotDecl`, `0` hyps):**
stateless `sfUnivStreamPolicyOk` is ALSO provably FALSE on ANY stream containing `.quotDecl`! -/
theorem not_sfUnivStreamPolicyOk_of_quotDecl {CanonAxOk : LkAxiomVal → Prop}
    {bs : List UInt8} {ds : List LkDecl}
    (hdec : sfDecodeFilePure bs = some ds) (hmem : LkDecl.quotDecl ∈ ds) :
    ¬ sfUnivStreamPolicyOk CanonAxOk bs := by
  intro hPol
  let badIv : LkInductiveVal :=
    { toConstantVal := { name := lkStrName1 "Eq", levelParams := [], type := .sort .zero }
    , numParams := 0, numIndices := 0, all := [lkStrName1 "Eq"], ctors := []
    , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let lkenvBad : LkEnv := { constants := [(lkStrName1 "Eq", .inductInfo badIv)] }
  have hDeclPol := hPol ds hdec .quotDecl hmem Spec.VEnv.empty lkenvBad
  have hEqC := (hDeclPol.non_ax_ok (fun _ h => by cases h)).1 badIv
    (by simp [lkenvBad, LkEnv.find?])
  cases hEqC

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfMvHeaderSafeBool
#assert_std3 sfUnivModeVArenaDomChecked
#assert_std3 sfUnivModeVArenaDomChecked_implies_arenaDom
#assert_std3 sfUnivModeVArenaDomChecked_implies_modeVDom
#assert_std3 sfUnivModeVArenaDomChecked_extract_guards
#assert_std3 sfUnivModeVArenaDomChecked_of_lens
#assert_std3 sfUnivModeVArenaDomChecked_bs_mv_kissat
#assert_std3 lkLevelMaxEval
#assert_std3 lkLevelMaxEval_sound
#assert_std3 sfCheckExprLevelsLe6Bool
#assert_std3 sfCheckExprLevelsLe6Bool_sound
#assert_std3 sfCheckDeclLevelsLe6Bool
#assert_std3 sfCheckDeclLevelsLe6Bool_sound
#assert_std3 sfCheckAxiomCanonStd3Bool
#assert_std3 sfCheckAxiomCanonStd3Bool_iff
#assert_std3 sfCheckNameNotStdHook
#assert_std3 sfCheckNameNotStdHook_respectsStdHooks_defn
#assert_std3 sfCheckNameNotStdHook_respectsStdHooks_thm
#assert_std3 sfCheckInductNoHookShadowBool
#assert_std3 sfCheckInductNoHookShadowBool_sound
#assert_std3 sfCheckCanonFalseInductBool
#assert_std3 sfCheckCanonEqInductBool
#assert_std3 sfCheckCanonIffInductBool
#assert_std3 sfCheckCanonNonemptyInductBool
#assert_std3 sfCheckStatelessDeclPolicyBool
#assert_std3 sfCheckStatelessStreamPolicyBool
#assert_std3 sfCheckStatelessDeclPolicyBool_sound
#assert_std3 sfCheckStatelessStreamPolicyBool_sound
#assert_std3 sfCheckDeclsPolicyAux
#assert_std3 sfCheckDeclsPolicyBool
#assert_std3 sfCheckStreamPolicyBool
#assert_std3 SfPolicyTrackInv
#assert_std3 sfPolicyTrackInv_empty
#assert_std3 addInduct_declaredNames_and_wf
#assert_std3 sfCheckDeclsPolicyAux_step_sound
#assert_std3 sfCheckDeclsPolicyAux_levelsLe6
#assert_std3 sfCheckDeclsPolicyAux_sound_streamPolicyOn
#assert_std3 sfCheckStreamPolicyBool_sound_streamPolicyOn
#assert_std3 sfStreamPolicyOn_of_checked
#assert_std3 SfStreamPolicyOnCastB
#assert_std3 sfUnivStepStreamPolicyOk
#assert_std3 sfUnivStepNativePostCastB
#assert_std3 sfCheckDeclsPolicyAux_sound_castB
#assert_std3 sfCheckStreamPolicyBool_sound_castB
#assert_std3 sfUnivStreamPolicyOk_sfStreamDefP0
#assert_std3 sfCheckStreamPolicyBool_sfStreamDefP0
#assert_std3 sfStreamPolicyOn_sfStreamDefP0
#assert_std3 sfUnivStepStreamPolicyOk_sfStreamDefP0
#assert_std3 sfCheckDeclsPolicyBool_adversarial_rejections
#assert_std3 not_sfUnivStreamPolicyOk_of_hook_induct
#assert_std3 not_sfUnivStreamPolicyOk_of_quotDecl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
