/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.XedCore
public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types
public import LeanQbe.T.Examples.Xed.Db.Lower
public import LeanQbe.T.Examples.Xed.Db.Semantics

/-!
# Constructive Bridge: `XedCore` (`XedSubsetText` / `AsmV2`) -> `XedDb.Decodes` (`Db/Bridge.lean`)

Connects the two Intel XED stacks over the shared zero-ISA `LeanQbe.T.XedCore` foundation:
- `matchFormAt_lowerXedForm_of_core`: every 64-bit `XedCore.matchFormAt` (`AsmV2.matchFormAt`)
  match on a bridge-supported `XedForm` produces a matching `Db.Semantics.matchFormAt` witness
  on `lowerXedForm formId f` with identical decoded byte length `len` and matching `FieldEnv`.
- `xedDbDecodes_of_coreMatchFormAt` / `xedDbDecodes_of_coreMatch_long64`: lifts any
  64-bit `XedCore.matchFormAt` match directly to `XedDb.Decodes db .long64 bytes inst` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Semantics

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower

/-- Pattern nonterminals whose 64-bit semantics agree identically between
`XedCore.evalPatternNt` (`AsmV2`) and `Db.Semantics.evalPatternNt`. -/
@[expose] public def xedNtBridgeSupported (nm : String) : Bool :=
  nm == "MODRM" || nm == "DF64" || nm == "FORCE64" || nm == "IMMUNE66_LOOP64" ||
  nm == "IMMUNE66" || nm == "REFINING66" || nm == "IGNORE66" || nm == "ONE" ||
  nm == "SIMM8" || nm == "UIMM8" || nm == "SIMMz" || nm == "UIMMv" ||
  nm == "BRDISP8" || nm == "BRDISP32"

/-- True iff `t : XedCore.XedPatTok` lowers with exact 64-bit semantic preservation. -/
@[expose] public def xedPatTokBridgeSupported : LeanQbe.T.XedCore.XedPatTok → Bool
  | .bits _ => true
  | .capture fld _ => fld != "MOD3" && fld != "MODE" && fld != "EASZ"
  | .guard fld _ _ => fld != "MOD3" && !isDecSkipField fld
  | .nt nm => xedNtBridgeSupported nm

/-- True iff every pattern token of `f : XedCore.XedForm` is bridge-supported. -/
@[expose] public def xedFormBridgeSupported (f : LeanQbe.T.XedCore.XedForm) : Bool :=
  f.pattern.all xedPatTokBridgeSupported

private def EnvAgreesMod3 (e' e : FieldEnv) : Prop :=
  ∀ k, k ≠ "MOD3" → e'.get k = e.get k

private theorem envAgreesMod3_set {e' e : FieldEnv} {fld : String} {v : Nat}
    (hag : EnvAgreesMod3 e' e) :
    EnvAgreesMod3 (e'.set fld v) (e.set fld v) := by
  intro k hk
  by_cases hkf : k = fld
  · subst hkf; rw [FieldEnv.get_set_eq, FieldEnv.get_set_eq]
  · rw [FieldEnv.get_set_ne _ hkf, FieldEnv.get_set_ne _ hkf, hag k hk]

private theorem evalModrmTail_bridge {bytes : ByteArray} {off off' : Nat}
    {env env' env₂ : FieldEnv}
    (heasz : env.get "EASZ" ≠ 1) (hag : EnvAgreesMod3 env' env)
    (h : LeanQbe.T.XedCore.evalModrmTail bytes off env = some (env₂, off')) :
    ∃ env₂', evalModrmTail bytes off env' = some (env₂', off') ∧
      EnvAgreesMod3 env₂' env₂ ∧
      env₂.get "MODE" = env.get "MODE" ∧ env₂.get "EASZ" = env.get "EASZ" := by
  have hmEq : env'.get "MOD" = env.get "MOD" := hag "MOD" (by decide)
  have hrEq : env'.get "RM" = env.get "RM" := hag "RM" (by decide)
  have heEq : env'.get "EASZ" = env.get "EASZ" := hag "EASZ" (by decide)
  have he1F : (env'.get "EASZ" == 1) = false := beq_false_of_ne (heEq ▸ heasz)
  dsimp only [evalModrmTail, LeanQbe.T.XedCore.evalModrmTailMode,
    LeanQbe.T.XedCore.evalModrmTail] at h ⊢
  rw [hmEq, hrEq, he1F]
  by_cases hm3 : (env.get "MOD" == 3) = true
  · rw [ite_eq_left hm3] at h ⊢
    injection h with hp; injection hp with he ho; subst he ho
    exact ⟨env', rfl, hag, rfl, rfl⟩
  · rw [ite_eq_right hm3, ite_eq_right Bool.noConfusion, ite_eq_right hm3]
    rw [ite_eq_right hm3] at h
    have hdisp : ∀ (e1' e1 : FieldEnv) (off1 : Nat) (nd : Bool),
        EnvAgreesMod3 e1' e1 →
        e1.get "MODE" = env.get "MODE" → e1.get "EASZ" = env.get "EASZ" →
        (if env.get "MOD" == 1 then
           match readUIntLE? bytes off1 1 with
           | some d => some ((e1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
           | none => none
         else if env.get "MOD" == 2 || nd then
           match readUIntLE? bytes off1 4 with
           | some d => some ((e1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
           | none => none
         else some (e1, off1)) = some (env₂, off') →
        ∃ env₂',
          (if env.get "MOD" == 1 then
             match readUIntLE? bytes off1 1 with
             | some d => some ((e1'.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
             | none => none
           else if env.get "MOD" == 2 || nd then
             match readUIntLE? bytes off1 4 with
             | some d => some ((e1'.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
             | none => none
           else some (e1', off1)) = some (env₂', off') ∧
          EnvAgreesMod3 env₂' env₂ ∧
          env₂.get "MODE" = env.get "MODE" ∧ env₂.get "EASZ" = env.get "EASZ" := by
      intro e1' e1 off1 nd hag1 hM1 hE1 ht
      by_cases hm1 : (env.get "MOD" == 1) = true
      · rw [ite_eq_left hm1] at ht ⊢
        cases hd : readUIntLE? bytes off1 1 with
        | none => rw [hd] at ht; cases ht
        | some d =>
          rw [hd] at ht
          injection ht with hp; injection hp with he ho; subst he ho
          refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag1), ?_, ?_⟩ <;> (
            rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
            assumption)
      · rw [ite_eq_right hm1] at ht ⊢
        by_cases hm2 : (env.get "MOD" == 2 || nd) = true
        · rw [ite_eq_left hm2] at ht ⊢
          cases hd : readUIntLE? bytes off1 4 with
          | none => rw [hd] at ht; cases ht
          | some d =>
            rw [hd] at ht
            injection ht with hp; injection hp with he ho; subst he ho
            refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag1), ?_, ?_⟩ <;> (
              rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
              assumption)
        · rw [ite_eq_right hm2] at ht ⊢
          injection ht with hp; injection hp with he ho; subst he ho
          exact ⟨e1', rfl, hag1, hM1, hE1⟩
    by_cases hrm4 : (env.get "RM" == 4) = true
    · rw [ite_eq_left hrm4] at h ⊢
      cases hrb : readByteAt? bytes off with
      | none => rw [hrb] at h; cases h
      | some sib =>
        rw [hrb] at h
        dsimp only at h ⊢
        apply hdisp _ _ _ _
          (envAgreesMod3_set (envAgreesMod3_set (envAgreesMod3_set (envAgreesMod3_set hag))))
          _ _ h <;> repeat rw [FieldEnv.get_set_ne _ (by decide)]
    · rw [ite_eq_right hrm4] at h ⊢
      exact hdisp env' env off _ hag rfl rfl h

private theorem evalPatternNt_bridge {bytes : ByteArray} {off off' : Nat}
    {env env' env₂ : FieldEnv} {nm : String}
    (hsup : xedNtBridgeSupported nm = true)
    (hmode : env.get "MODE" = 2) (heasz : env.get "EASZ" ≠ 1) (hag : EnvAgreesMod3 env' env)
    (h : LeanQbe.T.XedCore.evalPatternNt bytes off env nm = some (env₂, off')) :
    ∃ env₂', evalPatternNt bytes off env' nm = some (env₂', off') ∧
      EnvAgreesMod3 env₂' env₂ ∧
      env₂.get "MODE" = 2 ∧ env₂.get "EASZ" ≠ 1 := by
  have hmode' : env'.get "MODE" = 2 := (hag "MODE" (by decide)).trans hmode
  have hosz' : env'.get "OSZ" = env.get "OSZ" := hag "OSZ" (by decide)
  have hrexw' : env'.get "REXW" = env.get "REXW" := hag "REXW" (by decide)
  have hrep' : env'.get "REP" = env.get "REP" := hag "REP" (by decide)
  have heosz' : env'.get "EOSZ" = env.get "EOSZ" := hag "EOSZ" (by decide)
  simp only [xedNtBridgeSupported, Bool.or_eq_true, beq_iff_eq] at hsup
  rcases hsup with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl) | rfl) | rfl) | rfl)
  · obtain ⟨e2', hev, hag2, hM2, hE2⟩ := evalModrmTail_bridge heasz hag h
    exact ⟨e2', hev, hag2, hM2.trans hmode, hE2 ▸ heasz⟩
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "DF64" =
        some ((env.set "DF64" 1).set "EOSZ"
          (if env.get "REXW" == 1 then 3 else if env.get "OSZ" == 1 then 1 else 3), off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "DF64" = .zeroWidth .df64 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hmode', hosz', hrexw']
    dsimp only [↓reduceIte, Option.map, applyFieldUpdates]
    refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "FORCE64" =
        some ((env.set "EOSZ" 3).set "OSZ" 0, off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "FORCE64" = .zeroWidth .force64 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hmode']; dsimp only [↓reduceIte, Option.map, applyFieldUpdates]
    refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "IMMUNE66_LOOP64" =
        some ((env.set "EOSZ" 3).set "OSZ" 0, off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "IMMUNE66_LOOP64" = .zeroWidth .force64 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hmode']; dsimp only [↓reduceIte, Option.map, applyFieldUpdates]
    refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "IMMUNE66" =
        (if env.get "REP" != 0 && env.get "OSZ" != 0 then none
         else some ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0,
           off)) := rfl
    rw [hc0] at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "IMMUNE66" = .zeroWidth .immune66 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hrep', hosz', hmode', hrexw']
    by_cases hbad : (env.get "REP" != 0 && env.get "OSZ" != 0) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h ⊢
      injection h with hp; injection hp with he ho; subst he ho
      dsimp only [Bool.true_and, Option.map, applyFieldUpdates]
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "REFINING66" =
        some ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0, off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "REFINING66" = .zeroWidth .refining66 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hmode', hrexw']
    dsimp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.map, applyFieldUpdates]
    refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "IGNORE66" =
        some ((env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0, off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "IGNORE66" = .zeroWidth .refining66 from rfl]
    dsimp only [evalZeroWidthUpdates]
    rw [hmode', hrexw']
    dsimp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.map, applyFieldUpdates]
    refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "ONE" =
        some (env.set "UIMM0" 1, off) := rfl
    rw [hc0] at h; injection h with hp; injection hp with he ho; subst he ho
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "ONE" = .one from rfl]; dsimp only [Option.map]
    refine ⟨_, rfl, envAgreesMod3_set hag, ?_, ?_⟩
    · rw [FieldEnv.get_set_ne _ (by decide)]; exact hmode
    · rw [FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "SIMM8" =
        (readUIntLE? bytes off 1).map (fun v =>
          ((env.set "UIMM0" v).set "IMM_WIDTH" 8, off + 1)) := rfl
    rw [hc0] at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "SIMM8" = .readImm "UIMM0" "IMM_WIDTH" (.fixed 1 8) from rfl]
    dsimp only [evalImmLenRule]
    cases hr : readUIntLE? bytes off 1 with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "UIMM8" =
        (readUIntLE? bytes off 1).map (fun v =>
          ((env.set "UIMM0" v).set "IMM_WIDTH" 8, off + 1)) := rfl
    rw [hc0] at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "UIMM8" = .readImm "UIMM0" "IMM_WIDTH" (.fixed 1 8) from rfl]
    dsimp only [evalImmLenRule]
    cases hr : readUIntLE? bytes off 1 with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "SIMMz" =
        (let n := if env.get "EOSZ" == 1 then 2 else 4
         (readUIntLE? bytes off n).map fun v =>
           ((env.set "UIMM0" v).set "IMM_WIDTH" (n * 8), off + n)) := rfl
    rw [hc0] at h; dsimp only at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "SIMMz" = .readImm "UIMM0" "IMM_WIDTH" .zEosz from rfl]
    dsimp only [evalImmLenRule]; rw [heosz']
    cases hr : readUIntLE? bytes off (if env.get "EOSZ" == 1 then 2 else 4) with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "UIMMv" =
        (let n := if env.get "EOSZ" == 1 then 2 else if env.get "EOSZ" == 3 then 8 else 4
         (readUIntLE? bytes off n).map fun v =>
           ((env.set "UIMM0" v).set "IMM_WIDTH" (n * 8), off + n)) := rfl
    rw [hc0] at h; dsimp only at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "UIMMv" = .readImm "UIMM0" "IMM_WIDTH" .vEosz from rfl]
    dsimp only [evalImmLenRule]; rw [heosz']
    cases hr : readUIntLE? bytes off
        (if env.get "EOSZ" == 1 then 2 else if env.get "EOSZ" == 3 then 8 else 4) with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "BRDISP8" =
        (readUIntLE? bytes off 1).map (fun v =>
          ((env.set "DISP" v).set "DISP_WIDTH" 8, off + 1)) := rfl
    rw [hc0] at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "BRDISP8" = .readImm "DISP" "DISP_WIDTH" (.fixed 1 8) from rfl]
    dsimp only [evalImmLenRule]
    cases hr : readUIntLE? bytes off 1 with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz
  · have hc0 : LeanQbe.T.XedCore.evalPatternNt bytes off env "BRDISP32" =
        (readUIntLE? bytes off 4).map (fun v =>
          ((env.set "DISP" v).set "DISP_WIDTH" 32, off + 4)) := rfl
    rw [hc0] at h
    unfold evalPatternNt classifyPatternNt
    rw [show classifyNt "BRDISP32" = .readImm "DISP" "DISP_WIDTH" (.fixed 4 32) from rfl]
    dsimp only [evalImmLenRule]
    cases hr : readUIntLE? bytes off 4 with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; injection h with hp; injection hp with he ho; subst he ho
      refine ⟨_, rfl, envAgreesMod3_set (envAgreesMod3_set hag), ?_, ?_⟩
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact hmode
      · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; exact heasz

private theorem matchPatToks_lowerXedPatTok_of_core (bytes : ByteArray) :
    ∀ (pat : List LeanQbe.T.XedCore.XedPatTok) (env env' env₂ : FieldEnv)
      (off len : Nat) (bitBuf : List Bool),
      pat.all xedPatTokBridgeSupported = true →
      env.get "MODE" = 2 →
      env.get "EASZ" ≠ 1 →
      EnvAgreesMod3 env' env →
      LeanQbe.T.XedCore.matchPatToks bytes pat env off bitBuf = some (env₂, len) →
      ∃ env₂',
        matchPatToks bytes (pat.map lowerXedPatTok) env' off bitBuf = some (env₂', len) ∧
        EnvAgreesMod3 env₂' env₂
  | [], env, env', env₂, off, len, bitBuf, _, _, _, hag, h => by
    dsimp only [LeanQbe.T.XedCore.matchPatToks, List.map, matchPatToks] at h ⊢
    by_cases hb : bitBuf.isEmpty = true
    · rw [ite_eq_left hb] at h ⊢
      injection h with hp; injection hp with he hl; subst he hl
      exact ⟨env', rfl, hag⟩
    · rw [ite_eq_right hb] at h; cases h
  | tok :: rest, env, env', env₂, off, len, bitBuf, hsup, hmode, heasz, hag, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hsup
    cases tok with
    | bits bs =>
      dsimp only [LeanQbe.T.XedCore.matchPatToks] at h
      dsimp only [List.map, lowerXedPatTok, matchPatToks]
      rw [List.length_map]
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r =>
        rw [htk] at h; dsimp only at h ⊢
        unfold matchBitVals
        rw [LeanQbe.T.XedCore.matchBitValsVar_map_toBitVal]
        cases hm : LeanQbe.T.XedCore.matchBitVals bs r.1 with
        | none => rw [hm] at h; cases h
        | some _ =>
          rw [hm] at h
          exact matchPatToks_lowerXedPatTok_of_core bytes rest env env' env₂ r.2.1 len r.2.2
            hsup.2 hmode heasz hag h
    | capture fld bs =>
      dsimp only [LeanQbe.T.XedCore.matchPatToks] at h
      dsimp only [List.map, lowerXedPatTok, matchPatToks]
      rw [List.length_map]
      dsimp only [xedPatTokBridgeSupported] at hsup
      simp only [Bool.and_eq_true, bne_iff_ne] at hsup
      cases htk : takeBits bytes off bitBuf bs.length with
      | none => rw [htk] at h; cases h
      | some r =>
        rw [htk] at h; dsimp only at h ⊢
        unfold matchBitVals
        rw [LeanQbe.T.XedCore.matchBitValsVar_map_toBitVal]
        cases hm : LeanQbe.T.XedCore.matchBitVals bs r.1 with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h; dsimp only
          have hag1 : EnvAgreesMod3
              (if fld == "MOD" then (env'.set fld v).set "MOD3" (if v == 3 then 1 else 0)
               else env'.set fld v)
              (env.set fld v) := by
            intro k hk
            by_cases hmod : (fld == "MOD") = true
            · rw [ite_eq_left hmod]
              rw [FieldEnv.get_set_ne _ hk]
              exact envAgreesMod3_set hag k hk
            · rw [ite_eq_right hmod]
              exact envAgreesMod3_set hag k hk
          have hmode1 : (env.set fld v).get "MODE" = 2 := by
            rw [FieldEnv.get_set_ne _ (Ne.symm hsup.1.1.2)]; exact hmode
          have heasz1 : (env.set fld v).get "EASZ" ≠ 1 := by
            rw [FieldEnv.get_set_ne _ (Ne.symm hsup.1.2)]; exact heasz
          exact matchPatToks_lowerXedPatTok_of_core bytes rest (env.set fld v) _ env₂
            r.2.1 len r.2.2 hsup.2 hmode1 heasz1 hag1 h
    | guard fld op val =>
      dsimp only [LeanQbe.T.XedCore.matchPatToks] at h
      dsimp only [List.map, lowerXedPatTok, matchPatToks]
      dsimp only [xedPatTokBridgeSupported] at hsup
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hsup
      have hgEq : evalGuard env' fld op (.num val none) =
          LeanQbe.T.XedCore.evalGuard env fld op val := by
        dsimp only [evalGuard, LeanQbe.T.XedCore.evalGuard]
        rw [hsup.1.2, ite_eq_right Bool.noConfusion, hag fld hsup.1.1]
        cases op <;> rfl
      rw [hgEq]
      by_cases hev : LeanQbe.T.XedCore.evalGuard env fld op val = true
      · rw [ite_eq_left hev] at h ⊢
        exact matchPatToks_lowerXedPatTok_of_core bytes rest env env' env₂ off len bitBuf
          hsup.2 hmode heasz hag h
      · rw [ite_eq_right hev] at h; cases h
    | nt nm =>
      dsimp only [LeanQbe.T.XedCore.matchPatToks] at h
      dsimp only [List.map, lowerXedPatTok, matchPatToks]
      by_cases hbe : (!bitBuf.isEmpty) = true
      · rw [ite_eq_left hbe] at h; cases h
      · rw [ite_eq_right hbe] at h ⊢
        cases hnt : LeanQbe.T.XedCore.evalPatternNt bytes off env nm with
        | none => rw [hnt] at h; cases h
        | some r =>
          rw [hnt] at h
          obtain ⟨env1', hnt', hag1, hmode1, heasz1⟩ :=
            evalPatternNt_bridge hsup.1 hmode heasz hag hnt
          rw [hnt']
          exact matchPatToks_lowerXedPatTok_of_core bytes rest r.1 env1' env₂ r.2 len []
            hsup.2 hmode1 heasz1 hag1 h

/-- Constructive form-matching bridge (`<= std3`): any 64-bit match under
`XedCore.matchFormAt` (`AsmV2.matchFormAt`) produces a matching decoding under
`Db.Semantics.matchFormAt (lowerXedForm formId f)` with identical byte length `len`
and matching `FieldEnv` across all non-`MOD3` fields. -/
private theorem matchFormAt_lowerXedForm_of_core (formId : Nat)
    {f : LeanQbe.T.XedCore.XedForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₁' env₂ : FieldEnv} {bytes : ByteArray}
    (hsup : xedFormBridgeSupported f = true)
    (hmode : env₁.get "MODE" = 2)
    (heasz : env₁.get "EASZ" ≠ 1)
    (hag : ∀ k, k ≠ "MOD3" → env₁'.get k = env₁.get k)
    (hm : LeanQbe.T.XedCore.matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    ∃ env₂',
      matchFormAt (lowerXedForm formId f) sp mp env₁' bytes off₀ = some (env₂', len) ∧
      ∀ k, k ≠ "MOD3" → env₂'.get k = env₂.get k := by
  dsimp only [LeanQbe.T.XedCore.matchFormAt] at hm
  dsimp only [matchFormAt, lowerXedForm]
  by_cases hsp : (f.space != sp || f.mapNo != mp) = true
  · rw [ite_eq_left hsp] at hm; cases hm
  · rw [ite_eq_right hsp] at hm ⊢
    cases hmp : LeanQbe.T.XedCore.matchPatToks bytes f.pattern env₁ off₀ [] with
    | none => rw [hmp] at hm; cases hm
    | some res =>
      rw [hmp] at hm
      rcases res with ⟨e2, l⟩
      dsimp only at hm
      by_cases hc : (decide (1 ≤ l) && decide (l ≤ 15) && decide (l ≤ bytes.size)) = true
      · rw [ite_eq_left hc] at hm
        injection hm with hp; injection hp with he hl; subst he hl
        obtain ⟨env₂', hmp', hag'⟩ :=
          matchPatToks_lowerXedPatTok_of_core bytes f.pattern env₁ env₁' e2 off₀ l []
            hsup hmode heasz hag hmp
        rw [hmp']; dsimp only
        rw [ite_eq_left hc]
        exact ⟨env₂', rfl, hag'⟩
      · rw [ite_eq_right hc] at hm; cases hm

private theorem scanLegacyPrefixes_preserves_mode (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (fuel : Nat) : (scanLegacyPrefixes bytes off env fuel).1.get "MODE" = env.get "MODE" := by
  induction fuel generalizing off env with
  | zero => rfl
  | succ k ih =>
    unfold scanLegacyPrefixes
    cases readByteAt? bytes off with
    | none => rfl
    | some b =>
      dsimp only
      cases hs : stepLegacyPrefix env b with
      | none => rfl
      | some env' =>
        rw [ih]
        unfold stepLegacyPrefix at hs
        generalize b.toNat = n at hs
        by_cases h1 : n = 0x66
        · rw [h1] at hs; cases hs
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
        by_cases h2 : n = 0x67
        · rw [h2] at hs; cases hs
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
        by_cases h3 : n = 0xF0
        · rw [h3] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h4 : n = 0xF2
        · rw [h4] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h5 : n = 0xF3
        · rw [h5] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h6 : n = 0x2E
        · rw [h6] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h7 : n = 0x3E
        · rw [h7] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h8 : n = 0x26
        · rw [h8] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h9 : n = 0x64
        · rw [h9] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h10 : n = 0x65
        · rw [h10] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        by_cases h11 : n = 0x36
        · rw [h11] at hs; cases hs; rw [FieldEnv.get_set_ne _ (by decide)]
        unfold stepLegacyPrefix.match_1 at hs
        simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
          dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8,
          dite_eq_right h9, dite_eq_right h10, dite_eq_right h11] at hs
        cases hs

private theorem setLong64Sizes_mode_easz (env : FieldEnv) (hm : env.get "MODE" = 2) :
    (LeanQbe.T.XedCore.setLong64Sizes env).get "MODE" = 2 ∧
    (LeanQbe.T.XedCore.setLong64Sizes env).get "EASZ" ≠ 1 := by
  unfold LeanQbe.T.XedCore.setLong64Sizes
  refine ⟨?_, ?_⟩
  · repeat rw [FieldEnv.get_set_ne _ (by decide)]
    exact hm
  · rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq]
    by_cases ha : (env.get "ASZ" == 1) = true
    · rw [ite_eq_left ha]; decide
    · rw [ite_eq_right ha]; decide

private theorem decodeVex3_mode_easz (env : FieldEnv) (p1 p2 : UInt8)
    (hm : env.get "MODE" = 2) :
    (LeanQbe.T.XedCore.decodeVex3 env p1 p2).get "MODE" = 2 ∧
    (LeanQbe.T.XedCore.decodeVex3 env p1 p2).get "EASZ" ≠ 1 := by
  unfold LeanQbe.T.XedCore.decodeVex3
  apply setLong64Sizes_mode_easz
  simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
  exact hm

private theorem decodeVex2_mode_easz (env : FieldEnv) (p1 : UInt8)
    (hm : env.get "MODE" = 2) :
    (LeanQbe.T.XedCore.decodeVex2 env p1).get "MODE" = 2 ∧
    (LeanQbe.T.XedCore.decodeVex2 env p1).get "EASZ" ≠ 1 :=
  decodeVex3_mode_easz env _ _ hm

private theorem decodeEvex_mode_easz (env : FieldEnv) (p0 p1 p2 : UInt8)
    (hm : env.get "MODE" = 2) :
    (LeanQbe.T.XedCore.decodeEvex env p0 p1 p2).get "MODE" = 2 ∧
    (LeanQbe.T.XedCore.decodeEvex env p0 p1 p2).get "EASZ" ≠ 1 := by
  unfold LeanQbe.T.XedCore.decodeEvex
  apply setLong64Sizes_mode_easz
  simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
  exact hm

/-- Every 64-bit `evalSpinePrefix .long64` state satisfies `MODE = 2` and `EASZ != 1`. -/
private theorem evalSpinePrefix_long64_mode_easz {bytes : ByteArray}
    {sp : XedSpace} {mp off₀ : Nat} {env₁ : FieldEnv}
    (h : evalSpinePrefix .long64 bytes = some (sp, mp, env₁, off₀)) :
    env₁.get "MODE" = 2 ∧ env₁.get "EASZ" ≠ 1 := by
  dsimp only [evalSpinePrefix] at h
  cases hsc : scanLegacyPrefixes bytes 0 (FieldEnv.empty.set "MODE" XedMode.long64.toNat) 14 with
  | mk envP off1 =>
    rw [hsc] at h
    have hmP : envP.get "MODE" = 2 := by
      have hp := scanLegacyPrefixes_preserves_mode bytes 0
        (FieldEnv.empty.set "MODE" XedMode.long64.toNat) 14
      rw [hsc] at hp; dsimp only at hp
      rw [hp, FieldEnv.get_set_eq]; rfl
    cases hb : readByteAt? bytes off1 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; dsimp only at h
      by_cases hc5 : (b == (0xC5 : UInt8) && XedMode.long64 == .long64 &&
          !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
      · rw [ite_eq_left hc5] at h
        cases hp1 : readByteAt? bytes (off1 + 1) with
        | none => rw [hp1] at h; cases h
        | some p1 =>
          rw [hp1] at h
          injection h with ht; injection ht with _ ht2; injection ht2 with _ ht3
          injection ht3 with henv _; rw [← henv]
          exact decodeVex2_mode_easz envP p1 hmP
      · rw [ite_eq_right hc5] at h
        by_cases hc4 : (b == (0xC4 : UInt8) && XedMode.long64 == .long64 &&
            !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
        · rw [ite_eq_left hc4] at h
          cases hp1 : readByteAt? bytes (off1 + 1) with
          | none => rw [hp1] at h; cases h
          | some p1 =>
            cases hp2 : readByteAt? bytes (off1 + 2) with
            | none => rw [hp1, hp2] at h; cases h
            | some p2 =>
              rw [hp1, hp2] at h
              injection h with ht; injection ht with _ ht2; injection ht2 with _ ht3
              injection ht3 with henv _; rw [← henv]
              exact decodeVex3_mode_easz envP p1 p2 hmP
        · rw [ite_eq_right hc4] at h
          by_cases h62 : (b == (0x62 : UInt8) && XedMode.long64 == .long64 &&
              !(envP.get "OSZ" != 0 || envP.get "REP" != 0 || envP.get "LOCK" != 0)) = true
          · rw [ite_eq_left h62] at h
            cases hp1 : readByteAt? bytes (off1 + 1) with
            | none => rw [hp1] at h; cases h
            | some p1 =>
              cases hp2 : readByteAt? bytes (off1 + 2) with
              | none => rw [hp1, hp2] at h; cases h
              | some p2 =>
                cases hp3 : readByteAt? bytes (off1 + 3) with
                | none => rw [hp1, hp2, hp3] at h; cases h
                | some p3 =>
                  rw [hp1, hp2, hp3] at h
                  injection h with ht; injection ht with _ ht2; injection ht2 with _ ht3
                  injection ht3 with henv _; rw [← henv]
                  exact decodeEvex_mode_easz envP p1 p2 p3 hmP
          · rw [ite_eq_right h62] at h
            have hmR : (if XedMode.long64 == .long64 && (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8)
                then ((((envP.set "REX" 1).set "REXW" ((b.toNat / 8) % 2)).set "REXR"
                  ((b.toNat / 4) % 2)).set "REXX" ((b.toNat / 2) % 2) |>.set "REXB"
                  (b.toNat % 2) |>.set "NOREX" 0, off1 + 1)
                else (envP.set "NOREX" 1, off1)).1.get "MODE" = 2 := by
              by_cases hr : (XedMode.long64 == .long64 &&
                  (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8)) = true
              · rw [ite_eq_left hr]; dsimp only
                simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
                exact hmP
              · rw [ite_eq_right hr]; dsimp only
                rw [FieldEnv.get_set_ne _ (by decide)]; exact hmP
            generalize (if XedMode.long64 == .long64 && (0x40 : UInt8) ≤ b && b ≤ (0x4F : UInt8)
              then _ else _) = rexRes at h hmR
            rcases rexRes with ⟨envR, off2⟩
            dsimp only at h hmR
            cases hpm : peekLegacyMap bytes off2 with
            | none => rw [hpm] at h; cases h
            | some mp' =>
              rw [hpm] at h
              injection h with ht; injection ht with _ ht2; injection ht2 with _ ht3
              injection ht3 with henv _; rw [← henv]
              apply setLong64Sizes_mode_easz
              simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
              exact hmR

/-- Constructive end-to-end decoder bridge (`<= std3`): any `XedCore.XedForm` (`AsmV2`) match at a
64-bit `evalSpinePrefix .long64` state produces a valid `XedDb.Decodes db .long64 bytes inst`
witness on any `db` containing `lowerXedForm formId f`. -/
private theorem xedDbDecodes_of_coreMatchFormAt {db : LoweredXedDb} {formId : Nat}
    {f : LeanQbe.T.XedCore.XedForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₁' env₂ : FieldEnv} {bytes : ByteArray}
    (hmem : lowerXedForm formId f ∈ db.decForms.toList)
    (hsup : xedFormBridgeSupported f = true)
    (hmode : env₁.get "MODE" = 2)
    (heasz : env₁.get "EASZ" ≠ 1)
    (hag : ∀ k, k ≠ "MOD3" → env₁'.get k = env₁.get k)
    (hsp : evalSpinePrefix .long64 bytes = some (sp, mp, env₁', off₀))
    (hm : LeanQbe.T.XedCore.matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    ∃ inst : XedDecodedInst,
      XedDb.Decodes db .long64 bytes inst ∧
      inst.len = len ∧
      inst.iclass = f.iclass ∧
      ∀ k, k ≠ "MOD3" → inst.env.get k = env₂.get k := by
  obtain ⟨env₂', hm', hag'⟩ := matchFormAt_lowerXedForm_of_core formId hsup hmode heasz hag hm
  obtain ⟨h1, h15, hsz⟩ := matchFormAt_bounds hm'
  exact ⟨_, XedDb.Decodes.mk hsp hmem hm' h1 h15 hsz, rfl, rfl, hag'⟩

/-- Direct 64-bit specialization of `xedDbDecodes_of_coreMatchFormAt` (`env₁' = env₁`). -/
public theorem xedDbDecodes_of_coreMatch_long64 {db : LoweredXedDb} {formId : Nat}
    {f : LeanQbe.T.XedCore.XedForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray}
    (hmem : lowerXedForm formId f ∈ db.decForms.toList)
    (hsup : xedFormBridgeSupported f = true)
    (hsp : evalSpinePrefix .long64 bytes = some (sp, mp, env₁, off₀))
    (hm : LeanQbe.T.XedCore.matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    ∃ inst : XedDecodedInst,
      XedDb.Decodes db .long64 bytes inst ∧
      inst.len = len ∧
      inst.iclass = f.iclass ∧
      ∀ k, k ≠ "MOD3" → inst.env.get k = env₂.get k := by
  obtain ⟨hmode, heasz⟩ := evalSpinePrefix_long64_mode_easz hsp
  exact xedDbDecodes_of_coreMatchFormAt hmem hsup hmode heasz (fun _ _ => rfl) hsp hm

end LeanQbe.T.Examples.Xed.Db.Semantics
