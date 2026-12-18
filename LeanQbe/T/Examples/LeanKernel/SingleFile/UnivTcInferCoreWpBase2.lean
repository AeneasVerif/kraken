/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure `lkApps`, Multi-Binder `instantiatePure`/`abstractPure`, & `structLooseBVarRange` Lemmas

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) algebraic & `TrExprS` commutation lemmas split cleanly
from `SingleFile/UnivTcInferCoreWpBase.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpBase2 leaked arch imports: {arch.toList}"

public section

/-! ### Algebraic `instantiatePure` & `lkApps` Spine Lemmas -/

/-- Left-associated kernel application spine `lkApps f [a_0, ..., a_{n-1}]`. -/
@[expose] def lkApps (f : LkExpr) (args : List LkExpr) : LkExpr :=
  args.foldl LkExpr.app f

theorem lkApps_nil (f : LkExpr) : lkApps f [] = f := rfl

theorem lkApps_append (f : LkExpr) (as bs : List LkExpr) :
    lkApps f (as ++ bs) = lkApps (lkApps f as) bs := by
  simp [lkApps, List.foldl_append]

theorem lkApps_snoc (f : LkExpr) (as : List LkExpr) (a : LkExpr) :
    lkApps f (as ++ [a]) = .app (lkApps f as) a := by rw [lkApps_append]; rfl

theorem trExprS_lkApps_iff {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {f : LkExpr} {args : List LkExpr} {e' : VExpr} :
    TrExprS env lkenv lps Δ (lkApps f args) e' ↔
      ∃ f' args', TrExprS env lkenv lps Δ f f' ∧
        ListRel (TrExprS env lkenv lps Δ) args args' ∧ e' = VExpr.apps f' args' := by
  induction args generalizing f with
  | nil =>
    constructor
    · intro h; exact ⟨e', [], h, .nil, rfl⟩
    · rintro ⟨_, _, hf, hfa, rfl⟩; cases hfa; exact hf
  | cons a rest ih =>
    constructor
    · intro h
      obtain ⟨fa', rest', hfa, hrel, rfl⟩ := ih.mp h
      cases hfa with | app hf ha => exact ⟨_, _ :: rest', hf, .cons ha hrel, rfl⟩
    · rintro ⟨f', args', hf, hrel, rfl⟩
      cases hrel with | cons ha hrel' => exact ih.mpr ⟨.app f' _, _, .app hf ha, hrel', rfl⟩

theorem lkExpr_instantiatePure_nil (e : LkExpr) (off : Nat) (rev : Bool) :
    e.instantiatePure off [] rev = e := by unfold LkExpr.instantiatePure; rfl

theorem lkExpr_instantiatePure_singleton_rev (e : LkExpr) (off : Nat) (a : LkExpr) :
    e.instantiatePure off [a] true = e.instantiatePure off [a] false := by
  induction e generalizing off with
  | bvar i =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton]
    by_cases h1 : i < off
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i - off < 1
      · simp [show i - off = 0 by omega]
      · simp [h2]
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [LkExpr.instantiatePure, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 => simp [LkExpr.instantiatePure, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => simp [LkExpr.instantiatePure, ih]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl

end

private theorem lkExpr_inst1_liftB (v a : LkExpr) (off : Nat) :
    (v.liftLooseBVarsPure 0 (off + 1)).instantiatePure off [a] false =
      if off = 0 then v else v.liftLooseBVarsPure 0 off := by
  have aux : ∀ (e : LkExpr) (s off : Nat), s ≤ off →
      (e.liftLooseBVarsPure s (off - s + 1)).instantiatePure off [a] false =
        e.liftLooseBVarsPure s (off - s) := by
    intro e; induction e with
    | bvar i =>
      intro s off hle; have hne1 : off - s + 1 ≠ 0 := Nat.succ_ne_zero _
      unfold LkExpr.liftLooseBVarsPure; rw [ite_eq_right hne1]; dsimp only
      by_cases hsi : s ≤ i
      · rw [ite_eq_left hsi]
        have h1 : ¬ (i + (off - s + 1) < off) := by omega
        have h2 : ¬ (i + (off - s + 1) - off < 1) := by omega
        have h3 : i + (off - s + 1) - 1 = i + (off - s) := by omega
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          h1, List.length_singleton, h2, h3]
        by_cases h0 : off - s = 0
        · rw [ite_eq_left h0, h0, Nat.add_zero]
        · rw [ite_eq_right h0, ite_eq_left hsi]
      · rw [ite_eq_right hsi]
        simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          show i < off by omega]
        by_cases h0 : off - s = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right hsi]
    | app _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_app, instP_app, liftB_app, ih1 s off hle, ih2 s off hle]
    | lam _ _ _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_lam, instP_lam, liftB_lam, ih1 s off hle]
      have h2 := ih2 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h2; rw [h2]
    | forallE _ _ _ _ ih1 ih2 =>
      intro s off hle; rw [liftB_forallE, instP_forallE, liftB_forallE, ih1 s off hle]
      have h2 := ih2 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h2; rw [h2]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      intro s off hle; rw [liftB_letE, instP_letE, liftB_letE, ih1 s off hle, ih2 s off hle]
      have h3 := ih3 (s + 1) (off + 1) (Nat.succ_le_succ hle)
      rw [show off + 1 - (s + 1) = off - s by omega] at h3; rw [h3]
    | mdata _ _ ih => intro s off hle; rw [liftB_mdata, instP_mdata, liftB_mdata, ih s off hle]
    | proj _ _ _ ih => intro s off hle; rw [liftB_proj, instP_proj, liftB_proj, ih s off hle]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro s off _
      by_cases h0 : off - s = 0 <;> simp [LkExpr.liftLooseBVarsPure, h0, LkExpr.instantiatePure]
  have h := aux v 0 off (Nat.zero_le off); simp only [Nat.sub_zero] at h
  by_cases h0 : off = 0
  · subst h0; rw [ite_eq_left rfl]; simpa [liftB_zero] using h
  · rw [ite_eq_right h0]; exact h

public section

/-- Exact algebraic spine-instantiation identity powering `lean__tc_infer_app` (`io = true`). -/
theorem lkExpr_instantiatePure_rev_snoc (e : LkExpr) (off : Nat) (s : List LkExpr) (a : LkExpr) :
    (e.instantiatePure (off + 1) s true).instantiatePure off [a] false =
      e.instantiatePure off (s ++ [a]) true := by
  by_cases hs : s.isEmpty = true
  · rw [List.isEmpty_iff.mp hs, lkExpr_instantiatePure_nil, List.nil_append,
      lkExpr_instantiatePure_singleton_rev]
  · have hne : (s ++ [a]).isEmpty = false := by simp
    induction e generalizing off with
    | bvar i =>
      simp only [LkExpr.instantiatePure, hs, hne, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_singleton]
      by_cases h1 : i < off
      · simp [h1, show i < off + 1 by omega, LkExpr.instantiatePure]
      · by_cases h2 : i = off
        · subst h2
          simp [show i < i + 1 by omega, Nat.lt_irrefl, LkExpr.instantiatePure, List.getD]
        · have h1' : ¬ (i < off + 1) := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases hrel1 : i - (off + 1) < s.length
          · have hrel2 : i - off < s.length + 1 := by omega
            have hidx : s.length + 1 - 1 - (i - off) = s.length - 1 - (i - (off + 1)) := by omega
            have hget : (s ++ [a]).getD (s.length - 1 - (i - (off + 1))) (.bvar 0) =
                s.getD (s.length - 1 - (i - (off + 1))) (.bvar 0) := by
              have hltS : s.length - 1 - (i - (off + 1)) < s.length := by omega
              simp [List.getD, List.getElem?_append_left hltS]
            simp only [hrel1, hrel2, ↓reduceIte, Nat.succ_ne_zero, hidx, hget]
            exact lkExpr_inst1_liftB _ a off
          · simp [hrel1, show ¬ (i - off < s.length + 1) by omega, LkExpr.instantiatePure,
              show ¬ (i - s.length < off) by omega, show ¬ (i - s.length - off < 1) by omega,
              show i - s.length - 1 = i - (s.length + 1) by omega]
    | app _ _ ih1 ih2 => rw [instP_app, instP_app, instP_app, ih1 off, ih2 off]
    | lam _ _ _ _ ih1 ih2 => rw [instP_lam, instP_lam, instP_lam, ih1 off, ih2 (off + 1)]
    | forallE _ _ _ _ ih1 ih2 =>
      rw [instP_forallE, instP_forallE, instP_forallE, ih1 off, ih2 (off + 1)]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      rw [instP_letE, instP_letE, instP_letE, ih1 off, ih2 off, ih3 (off + 1)]
    | mdata _ _ ih => rw [instP_mdata, instP_mdata, instP_mdata, ih off]
    | proj _ _ _ ih => rw [instP_proj, instP_proj, instP_proj, ih off]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [LkExpr.instantiatePure, hs, hne]

/-! ### Multi-Binder Fresh-`fvar` Opening, Abstraction, & Dead-Let Lowering -/

/-- Check that `fid` does not occur as any `.fvar fid` inside `e`. -/
@[expose] def lkExprNoFVar (fid : LkName) : LkExpr → Prop
  | .fvar id => id ≠ fid
  | .app f a => lkExprNoFVar fid f ∧ lkExprNoFVar fid a
  | .lam _ t b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid b
  | .forallE _ t b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid b
  | .letE _ t v b _ => lkExprNoFVar fid t ∧ lkExprNoFVar fid v ∧ lkExprNoFVar fid b
  | .mdata _ e' => lkExprNoFVar fid e'
  | .proj _ _ e' => lkExprNoFVar fid e'
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True

/-- Named `VLCtx` binder slice from outermost-first `bs`. -/
@[expose] def vLCtxOfBinders (bs : List (LkName × VLocalDecl)) :
    List (Option LkName × VLocalDecl) :=
  bs.reverse.map fun p => (some p.1, p.2)

/-- Anonymous counterpart of `vLCtxOfBinders bs`. -/
@[expose] def vLCtxAnonOfBinders (bs : List (LkName × VLocalDecl)) :
    List (Option LkName × VLocalDecl) :=
  bs.reverse.map fun p => (none, p.2)

theorem vLCtxToVCtx_ofBinders (bs : List (LkName × VLocalDecl)) :
    vLCtxToVCtx (vLCtxOfBinders bs) = vLCtxToVCtx (vLCtxAnonOfBinders bs) := by
  unfold vLCtxOfBinders vLCtxAnonOfBinders; generalize bs.reverse = bsR
  induction bsR with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

end

private theorem vLCtxLookupFVar_ofBinders_eq_bvar (esTail : List (Option LkName × VLocalDecl)) :
    ∀ (bsRev : List (LkName × VLocalDecl)), (bsRev.map Prod.fst).Nodup →
      ∀ (rel : Nat) (hrel : rel < bsRev.length),
        vLCtxLookupFVar ((bsRev.map fun p => (some p.1, p.2)) ++ esTail) bsRev[rel].1 =
          vLCtxLookupBVar ((bsRev.map fun p => (none, p.2)) ++ esTail) rel
  | [], _, _, hrel => absurd hrel (Nat.not_lt_zero _)
  | (fid, d) :: rest, hnd, rel, hrel => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases rel with
    | zero => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar]
    | succ j =>
      have hj := Nat.lt_of_succ_lt_succ hrel
      have hne : (fid == rest[j].1) = false := beq_eq_false_iff_ne.mpr
        (fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
      have ih := vLCtxLookupFVar_ofBinders_eq_bvar esTail rest hnd.2 j hj
      cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hne, ih]

private theorem vLCtxLookupFVar_ofBinders_other (esTail : List (Option LkName × VLocalDecl))
    (bs : List (LkName × VLocalDecl)) (id : LkName) (hnot : ∀ p ∈ bs, p.1 ≠ id) :
    vLCtxLookupFVar (vLCtxOfBinders bs ++ esTail) id =
      vLCtxLookupFVar (vLCtxAnonOfBinders bs ++ esTail) id := by
  unfold vLCtxOfBinders vLCtxAnonOfBinders
  have hnotR : ∀ p ∈ bs.reverse, p.1 ≠ id := fun p hp => hnot p (List.mem_reverse.mp hp)
  generalize bs.reverse = bsR at hnotR ⊢
  induction bsR with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨fid, d⟩
    have hne : (fid == id) = false := beq_eq_false_iff_ne.mpr (hnotR (fid, d) List.mem_cons_self)
    have hr := ih (fun x hx => hnotR x (List.mem_cons_of_mem _ hx))
    cases d <;> simp [vLCtxLookupFVar, hne, hr]

private theorem lkExpr_liftB_fvar (id : LkName) (s d : Nat) :
    (LkExpr.fvar id).liftLooseBVarsPure s d = .fvar id := by
  unfold LkExpr.liftLooseBVarsPure; split <;> rfl

private theorem nodup_reverse {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | a :: xs, h => by
    simp only [List.nodup_cons] at h; rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse h.2, by simp, ?_⟩
    intro x hx y hy heq
    have hya : y = a := List.mem_singleton.mp hy
    subst heq; subst hya; exact h.1 (List.mem_reverse.mp hx)

public section

/-- Multi-binder `instantiate_rev` soundness for `infer_{lambda,pi,let}`. -/
theorem trExprS_instantiateRev_fvars {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hfresh : ∀ p ∈ bs, lkExprNoFVar p.1 e)
    (hbvr : e.structLooseBVarRange ≤ bs.length)
    (htr : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprS env lkenv lps ⟨vLCtxOfBinders bs ++ Δ.entries⟩
      (e.instantiatePure 0 (bs.map (fun p => LkExpr.fvar p.1)) true) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact nodup_reverse hnd
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩ →
        (∀ p ∈ bs, lkExprNoFVar p.1 x) → x.structLooseBVarRange ≤ esPre.length + bs.length →
        TrExprS env lkenv lps ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩
          (x.instantiatePure esPre.length fvs true) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hnone hΔ _ hb; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.instantiatePure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprS.bvar hlu
      · unfold LkExpr.instantiatePure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hlt : i < esPre.length
        · rw [ite_eq_left hlt]; rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxAnonOfBinders bs ++ Δ.entries)
            (vLCtxOfBinders bs ++ Δ.entries) hlt] at hlu
          exact .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
        · rw [ite_eq_right hlt]
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hrel : i - esPre.length < fvs.length := by
            have : i + 1 ≤ esPre.length + bs.length := hb; omega
          rw [ite_eq_left hrel]; simp only [↓reduceIte]
          have hidxLt : bs.length - 1 - (i - esPre.length) < bs.length := by omega
          have hget : fvs.getD (fvs.length - 1 - (i - esPre.length)) (.bvar 0) =
              .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            simp only [fvs, hfl, List.getD, List.getElem?_map,
              List.getElem?_eq_getElem hidxLt, Option.map_some, Option.getD_some,
              List.getElem_reverse]
          rw [hget]
          have hlfv : (if esPre.length = 0 then
              LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1
            else (LkExpr.fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1).liftLooseBVarsPure
              0 esPre.length) = .fvar (bs.reverse[i - esPre.length]'(by simp; omega)).1 := by
            split <;> simp [lkExpr_liftB_fvar]
          rw [hlfv]; apply TrExprS.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            vLCtxOfBinders, vLCtxLookupFVar_ofBinders_eq_bvar Δ.entries bs.reverse hndR
              (i - esPre.length) (by simp; omega)]
          rw [VLCtx.lookupBVar, List.append_assoc] at hlu
          rw [← show esPre.length + (i - esPre.length) = i by omega,
            vLCtxLookupBVar_skip_prefix esPre] at hlu
          exact hlu
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ hfr _; subst hΔ
      have hsame : vLCtxLookupFVar (esPre ++ vLCtxOfBinders bs ++ Δ.entries) id =
          vLCtxLookupFVar (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) id := by
        rw [List.append_assoc, List.append_assoc,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
          vLCtxLookupFVar_ofBinders_other Δ.entries bs id (fun p hp => Ne.symm (hfr p hp))]
      have hres : TrExprS env lkenv lps ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ (.fvar id) x' :=
        .fvar (by rw [VLCtx.lookupFVar, hsame]; exact hlu)
      unfold LkExpr.instantiatePure; split <;> exact hres
    | sort hu => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .sort hu
    | const hus => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_app]
      exact .app (ihf esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (iha esPre hnone hΔ (fun p hp => (hfr p hp).2) hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_lam]
      exact .lam (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hfr hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_forallE]
      exact .forallE (iht esPre hnone hΔ (fun p hp => (hfr p hp).1) hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (fun p hp => (hfr p hp).2) (by simp only [List.length_cons]; omega))
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl (fun p hp => (hfr p hp).1) hb.1.1)
        (ihv esPre hnone rfl (fun p hp => (hfr p hp).2.1) hb.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (fun p hp => (hfr p hp).2.2) (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _ _; unfold LkExpr.instantiatePure; split <;> exact .lit
    | mdata _ ih =>
      intro esPre hnone hΔ hfr hb; rw [instP_mdata]; exact .mdata (ih esPre hnone hΔ hfr hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hfr hb; subst hΔ; rw [instP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hfr hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl hfresh (by simpa using hbvr)

end

private theorem lkAbstractScan_fvars_some (off n : Nat) (id : LkName) :
    ∀ (bs : List (LkName × VLocalDecl)) (i : Nat),
      (bs.map Prod.fst).Nodup → i + bs.length = n →
      ∀ (j : Nat) (hj : j < bs.length), bs[j].1 = id →
        lkAbstractScan off n (.fvar id) (bs.map fun p => LkExpr.fvar p.1) i =
          some (off + n - (i + j) - 1)
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | (fid, _) :: rest, i, hnd, hlen, j, hj, hEq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hEq; subst hEq
      have hnone : lkAbstractScan off n (.fvar fid) (rest.map fun p => LkExpr.fvar p.1) (i + 1) =
          none := by
        have hnot : fid ∉ rest.map Prod.fst := hnd.1
        clear hlen hj hnd; generalize i + 1 = k
        induction rest generalizing k with
        | nil => rfl
        | cons q _ ihq =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
      simp [lkAbstractScan, hnone]
    | succ k =>
      simp only [List.getElem_cons_succ] at hEq
      have hrec := lkAbstractScan_fvars_some off n id rest (i + 1) hnd.2 (by simp at hlen; omega)
        k (Nat.lt_of_succ_lt_succ hj) hEq
      simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]

private theorem lkAbstractScan_fvars_none (off n : Nat) (id : LkName) :
    ∀ (bs : List (LkName × VLocalDecl)) (i : Nat), (∀ p ∈ bs, p.1 ≠ id) →
      lkAbstractScan off n (.fvar id) (bs.map fun p => LkExpr.fvar p.1) i = none
  | [], _, _ => rfl
  | (fid, _) :: rest, i, hnot => by
    have hbf : (id == fid) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (hnot (fid, _) List.mem_cons_self))
    simp [lkAbstractScan, lkAbstractScan_fvars_none off n id rest (i + 1)
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]

public section

/-- Multi-binder `abstract` soundness (powering `lk_lctx_mk_pi` in `infer_lambda`/`infer_let`). -/
theorem trExprS_abstract_fvars {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {bs : List (LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps ⟨vLCtxOfBinders bs ++ Δ.entries⟩ e e') :
    TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bs ++ Δ.entries⟩
      (e.abstractPure 0 (bs.map (fun p => LkExpr.fvar p.1))) e' := by
  let fvs := bs.map (fun p => LkExpr.fvar p.1)
  have hndR : (bs.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact nodup_reverse hnd
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)), (∀ y ∈ esPre, y.1 = none) →
        Δ0 = ⟨esPre ++ vLCtxOfBinders bs ++ Δ.entries⟩ → x.structLooseBVarRange ≤ esPre.length →
        TrExprS env lkenv lps ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (x.abstractPure esPre.length fvs) x' := by
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre _ hΔ hb; subst hΔ
      rw [VLCtx.lookupBVar, List.append_assoc] at hlu
      rw [vLCtxLookupBVar_prefix_lt esPre (vLCtxOfBinders bs ++ Δ.entries)
        (vLCtxAnonOfBinders bs ++ Δ.entries) hb] at hlu
      have hres : TrExprS env lkenv lps ⟨esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries⟩
          (.bvar i) x' := .bvar (by simpa [VLCtx.lookupBVar, List.append_assoc] using hlu)
      unfold LkExpr.abstractPure; split <;> exact hres
    | @fvar _ id x' hlu =>
      intro esPre hnone hΔ _; subst hΔ
      by_cases hEmpty : fvs.isEmpty = true
      · have hnil : bs = [] := by simpa [fvs] using List.isEmpty_iff.mp hEmpty
        subst hnil; simpa [LkExpr.abstractPure, hEmpty, vLCtxOfBinders, vLCtxAnonOfBinders]
          using TrExprS.fvar hlu
      · unfold LkExpr.abstractPure; rw [ite_eq_right hEmpty]; dsimp only
        by_cases hmem : id ∈ bs.map Prod.fst
        · obtain ⟨⟨p1, p2⟩, hp, hpid⟩ := List.mem_map.mp hmem
          dsimp only at hpid; subst hpid
          obtain ⟨j, hjB, hEq⟩ := List.mem_iff_getElem.mp hp
          have hEqB : bs[j].1 = p1 := by rw [hEq]
          rw [lkAbstractScan_fvars_some esPre.length fvs.length p1 bs 0 hnd (by simp [fvs])
            j hjB hEqB]; dsimp only
          apply TrExprS.bvar
          have hfl : fvs.length = bs.length := by simp [fvs]
          have hidxEq : esPre.length + fvs.length - (0 + j) - 1 =
              esPre.length + (bs.length - 1 - j) := by rw [hfl]; omega
          rw [hidxEq, VLCtx.lookupBVar, List.append_assoc, vLCtxLookupBVar_skip_prefix esPre]
          have hrelLt : bs.length - 1 - j < bs.reverse.length := by simp; omega
          have hrevEq : (bs.reverse[bs.length - 1 - j]'hrelLt).1 = p1 := by
            simp only [List.getElem_reverse,
              show bs.length - 1 - (bs.length - 1 - j) = j by omega, hEqB]
          have hfv := vLCtxLookupFVar_ofBinders_eq_bvar Δ.entries bs.reverse hndR
            (bs.length - 1 - j) hrelLt
          rw [hrevEq] at hfv
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          rw [vLCtxAnonOfBinders, ← hfv]; exact hlu
        · have hnot : ∀ p ∈ bs, p.1 ≠ id := fun p hp heq =>
            hmem (List.mem_map.mpr ⟨p, hp, heq⟩)
          rw [lkAbstractScan_fvars_none esPre.length fvs.length id bs 0 hnot]; dsimp only
          apply TrExprS.fvar
          rw [VLCtx.lookupFVar, List.append_assoc, vLCtxLookupFVar_skip_none_prefix esPre _ hnone,
            ← vLCtxLookupFVar_ofBinders_other Δ.entries bs id hnot]
          rw [VLCtx.lookupFVar, List.append_assoc,
            vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at hlu
          exact hlu
    | sort hu => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .sort hu
    | const hus => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .const hus
    | app _ _ ihf iha =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_app]; exact .app (ihf esPre hnone hΔ hb.1) (iha esPre hnone hΔ hb.2)
    | lam _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_lam]
      exact .lam (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | forallE _ _ iht ihb =>
      intro esPre hnone hΔ hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [absP_forallE]
      exact .forallE (iht esPre hnone hΔ hb.1)
        (ihb ((none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          (by rw [hΔ]; rfl) (by simp only [List.length_cons]; omega))
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_letE]
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at htyT hvalT
      exact .letE (iht esPre hnone rfl hb.1.1) (ihv esPre hnone rfl hb.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnone y))
          rfl (by simp only [List.length_cons]; omega))
    | lit => intro _ _ _ _; unfold LkExpr.abstractPure; split <;> exact .lit
    | mdata _ ih => intro esPre hnone hΔ hb; rw [absP_mdata]; exact .mdata (ih esPre hnone hΔ hb)
    | proj _ heT htrP ih =>
      intro esPre hnone hΔ hb; subst hΔ; rw [absP_proj]
      have hvEq : vLCtxToVCtx (esPre ++ vLCtxOfBinders bs ++ Δ.entries) =
          vLCtxToVCtx (esPre ++ vLCtxAnonOfBinders bs ++ Δ.entries) := by
        simp only [vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      rw [VLCtx.toVCtx, hvEq] at heT htrP
      exact .proj (ih esPre hnone rfl hb) heT htrP
  exact haux htr [] (fun _ h => nomatch h) rfl (by omega)

/-- Dead-let lowering (`lk_lctx_mk_pi` with `remove_dead_let = 1`). -/
theorem trExprS_lowerLooseBVars_deadLet {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {ty' val' e' : VExpr} {e : LkExpr} (hnb : e.hasLooseBVar 0 = false)
    (htr : TrExprS env lkenv lps (Δ.pushLet none ty' val') e e') :
    TrExprS env lkenv lps Δ (e.lowerLooseBVarsPure 1 1) e' := by
  have haux : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr}, TrExprS env lkenv lps Δ0 x x' →
      ∀ (esPre : List (Option LkName × VLocalDecl)),
        Δ0 = ⟨esPre ++ (none, .vlet ty' val') :: Δ.entries⟩ →
        x.hasLooseBVar esPre.length = false →
        TrExprS env lkenv lps ⟨esPre ++ Δ.entries⟩
          (x.lowerLooseBVarsPure (esPre.length + 1) 1) x' := by
    have hc : ∀ n : Nat, ¬ ((1 : Nat) = 0 ∨ n + 1 < 1) := fun _ => by omega
    intro Δ0 x x' hx; induction hx with
    | @bvar _ i x' hlu =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, beq_eq_false_iff_ne] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; dsimp only
      by_cases hle : esPre.length + 1 ≤ i
      · rw [ite_eq_left hle]; apply TrExprS.bvar
        rw [VLCtx.lookupBVar, show i - 1 = esPre.length + ((i - 1) - esPre.length) by omega,
          vLCtxLookupBVar_skip_prefix esPre]
        rw [VLCtx.lookupBVar, show i = esPre.length + ((i - 1) - esPre.length + 1) by omega,
          vLCtxLookupBVar_skip_prefix esPre] at hlu
        simpa [vLCtxLookupBVar] using hlu
      · rw [ite_eq_right hle]
        rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt esPre
          ((none, .vlet ty' val') :: Δ.entries) Δ.entries (by omega)] at hlu
        exact .bvar hlu
    | fvar hlu =>
      intro esPre hΔ _; subst hΔ; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_drop_let] at hlu; exact .fvar hlu
    | sort hu =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .sort hu
    | const hus =>
      intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .const hus
    | app _ _ ihf iha =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .app (ihf esPre hΔ hnb0.1) (iha esPre hΔ hnb0.2)
    | lam _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .lam (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | forallE _ _ iht ihb =>
      intro esPre hΔ hnb0; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .forallE (iht esPre hΔ hnb0.1) (ihb ((none, .vlam _) :: esPre) (by rw [hΔ]; rfl) hnb0.2)
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      intro esPre hΔ hnb0; subst hΔ; simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb0
      simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at htyT hvalT
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .letE (iht esPre rfl hnb0.1.1) (ihv esPre rfl hnb0.1.2) htyT hvalT
        (ihb ((none, .vlet _ _) :: esPre) rfl hnb0.2)
    | lit => intro _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]; exact .lit
    | mdata _ ih =>
      intro esPre hΔ hnb0; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .mdata (ih esPre hΔ hnb0)
    | proj _ heT htrP ih =>
      intro esPre hΔ hnb0; subst hΔ; simp only [VLCtx.toVCtx, vLCtxToVCtx_drop_let] at heT htrP
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc _)]
      exact .proj (ih esPre rfl hnb0) heT htrP
  exact haux htr [] (by cases Δ; rfl) hnb

/-- If `e.structLooseBVarRange ≤ off`, `instantiatePure off subst rev` is the identity on `e`. -/
theorem lkExpr_instantiatePure_of_bvr_le {e : LkExpr} {off : Nat} {subst : List LkExpr}
    {rev : Bool} (hb : e.structLooseBVarRange ≤ off) :
    e.instantiatePure off subst rev = e := by
  by_cases hs : subst.isEmpty = true
  · unfold LkExpr.instantiatePure; rw [ite_eq_left hs]
  · induction e generalizing off with
    | bvar idx =>
      have hlt : idx < off := hb
      unfold LkExpr.instantiatePure; rw [ite_eq_right hs]; dsimp only; rw [ite_eq_left hlt]
    | app _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_app, ih1 hb.1, ih2 hb.2]
    | lam _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_lam, ih1 hb.1, ih2 (by omega)]
    | forallE _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_forallE, ih1 hb.1, ih2 (by omega)]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [instP_letE, ih1 hb.1.1, ih2 hb.1.2, ih3 (by omega)]
    | mdata _ _ ih => rw [instP_mdata, ih hb]
    | proj _ _ _ ih => rw [instP_proj, ih hb]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.instantiatePure; rw [ite_eq_right hs]

/-- For `infer_proj` non-dependent step: if `bodyE.structLooseBVarRange = 0`, `bodyE` translates
in `Δ` directly to `B'.inst projCur 0`! -/
theorem trExprS_noLooseBVar0_inst_eq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {A' B' projCur : VExpr} {bodyE projE : LkExpr}
    (hcl : env.Closed) (hb0 : bodyE.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A') bodyE B')
    (htrP : TrExprS env lkenv lps Δ projE projCur)
    (hPT : env.HasType lps.length Δ.toVCtx projCur A') :
    TrExprS env lkenv lps Δ bodyE (B'.inst projCur 0) := by
  have h1 := trExprS_instantiate1_lam hcl htr htrP hPT
  rwa [lkExpr_instantiatePure_of_bvr_le (by omega)] at h1

end


/-! ### Pure `structLooseBVarRange`, `LkExprLevelEquiv`, & Round-Trip Lemmas -/

public section

theorem listRel_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      ListRel R xs1 ys1 → ListRel R xs2 ys2 → ListRel R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 hr1, h2 => .cons h1 (listRel_append hr1 h2)

theorem lkExprLevelEquiv_bvr {lps : List LkName} {e1 e2 : LkExpr}
    (h : LkExprLevelEquiv lps e1 e2) : e1.structLooseBVarRange = e2.structLooseBVarRange := by
  induction h with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [LkExpr.structLooseBVarRange, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 => simp [LkExpr.structLooseBVarRange, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => exact ih

theorem lkExprLevelEquiv_noFVar {lps : List LkName} {fid : LkName} {e1 e2 : LkExpr}
    (h : LkExprLevelEquiv lps e1 e2) : lkExprNoFVar fid e1 ↔ lkExprNoFVar fid e2 := by
  induction h with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact Iff.rfl
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp only [lkExprNoFVar]; exact and_congr ih1 ih2
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [lkExprNoFVar]; exact and_congr ih1 (and_congr ih2 ih3)
  | mdata _ _ ih | proj _ _ _ ih => exact ih

theorem lkExprInstantiateLParamsRaw_bvr (e : LkExpr) (ps : List LkName) (vs : List LkLevel) :
    (lkExprInstantiateLParamsRaw e ps vs).structLooseBVarRange = e.structLooseBVarRange := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    simp [lkExprInstantiateLParamsRaw, LkExpr.structLooseBVarRange, ih1, ih2]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp [lkExprInstantiateLParamsRaw, LkExpr.structLooseBVarRange, ih1, ih2, ih3]
  | mdata _ _ ih | proj _ _ _ ih => exact ih

theorem trExprS_bvr_le_entries {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (h : TrExprS env lkenv lps Δ e e') :
    e.structLooseBVarRange ≤ Δ.entries.length := by
  induction h with
  | @bvar Δ i _ hlu =>
    have hlt : ∀ (es : List (Option LkName × VLocalDecl)) (j : Nat) (x : VExpr),
        vLCtxLookupBVar es j = some x → j < es.length := by
      intro es; induction es with
      | nil => intro _ _ h0; cases h0
      | cons hd tl ih =>
        intro j x h0; rcases hd with ⟨_, d⟩
        cases j with
        | zero => exact Nat.zero_lt_succ _
        | succ j' =>
          cases d with
          | vlam _ =>
            simp only [vLCtxLookupBVar] at h0
            cases h1 : vLCtxLookupBVar tl j' with
            | none => rw [h1] at h0; cases h0
            | some y => exact Nat.succ_lt_succ (ih j' y h1)
          | vlet _ _ =>
            simp only [vLCtxLookupBVar] at h0
            exact Nat.succ_lt_succ (ih j' x h0)
    exact hlt Δ.entries i _ hlu
  | fvar _ | sort _ | const _ | lit => exact Nat.zero_le _
  | app _ _ ih1 ih2 => exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLam, List.length_cons] at ih2; exact ⟨ih1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    simp only [VLCtx.pushLet, List.length_cons] at ih3; exact ⟨⟨ih1, ih2⟩, by omega⟩
  | mdata _ ih | proj _ _ _ ih => exact ih

theorem trExprS_empty_bvr_zero {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {e : LkExpr} {e' : VExpr} (h : TrExprS env lkenv lps .empty e e') :
    e.structLooseBVarRange = 0 :=
  Nat.le_zero.mp (trExprS_bvr_le_entries h)

theorem lkApps_bvr_zero {hd : LkExpr} {args : List LkExpr} :
    (lkApps hd args).structLooseBVarRange = 0 ↔
      hd.structLooseBVarRange = 0 ∧ ∀ a ∈ args, a.structLooseBVarRange = 0 := by
  induction args generalizing hd with
  | nil => simp [lkApps]
  | cons a rest ih =>
    have hstep : lkApps hd (a :: rest) = lkApps (.app hd a) rest := rfl
    rw [hstep, ih]; simp [LkExpr.structLooseBVarRange, and_assoc]

theorem lkExpr_liftLooseBVarsPure_of_bvr_le {e : LkExpr} {s d : Nat}
    (hb : e.structLooseBVarRange ≤ s) : e.liftLooseBVarsPure s d = e := by
  by_cases hd0 : d = 0
  · subst hd0; exact liftB_zero e s
  · induction e generalizing s with
    | bvar i =>
      unfold LkExpr.liftLooseBVarsPure; rw [ite_eq_right hd0]; dsimp only
      have hlt : ¬ (s ≤ i) := by simp [LkExpr.structLooseBVarRange] at hb; omega
      rw [ite_eq_right hlt]
    | app _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [liftB_app, ih1 hb.1, ih2 hb.2]
    | lam _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [liftB_lam, ih1 hb.1, ih2 (by omega)]
    | forallE _ _ _ _ ih1 ih2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [liftB_forallE, ih1 hb.1, ih2 (by omega)]
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      rw [liftB_letE, ih1 hb.1.1, ih2 hb.1.2, ih3 (by omega)]
    | mdata _ _ ih => rw [liftB_mdata, ih hb]
    | proj _ _ _ ih => rw [liftB_proj, ih hb]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.liftLooseBVarsPure; rw [ite_eq_right hd0]

theorem lkExpr_instantiatePure_bvr_le {subst : List LkExpr} {rev : Bool}
    (hs : ∀ a ∈ subst, a.structLooseBVarRange = 0) :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off + subst.length →
      (e.instantiatePure off subst rev).structLooseBVarRange ≤ off := by
  intro e; induction e with
  | bvar i =>
    intro off hb
    by_cases hne : subst.isEmpty = true
    · have h0 : subst.length = 0 := by rw [List.isEmpty_iff.mp hne]; rfl
      unfold LkExpr.instantiatePure; rw [ite_eq_left hne]
      simp only [LkExpr.structLooseBVarRange] at hb ⊢; omega
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hne]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; exact hlt
      · rw [ite_eq_right hlt]
        have hrel : i - off < subst.length := by
          simp only [LkExpr.structLooseBVarRange] at hb; omega
        rw [ite_eq_left hrel]
        let idx := if rev then subst.length - 1 - (i - off) else i - off
        have hidx : idx < subst.length := by dsimp only [idx]; split <;> omega
        have hget : subst.getD idx (.bvar 0) = subst[idx]'hidx := by
          simp [List.getD, List.getElem?_eq_getElem hidx]
        have hb0 : (subst[idx]'hidx).structLooseBVarRange = 0 := hs _ (List.getElem_mem hidx)
        have hlift : (subst[idx]'hidx).liftLooseBVarsPure 0 off = subst[idx]'hidx :=
          lkExpr_liftLooseBVarsPure_of_bvr_le (by omega)
        change (if off = 0 then subst.getD idx (.bvar 0)
          else (subst.getD idx (.bvar 0)).liftLooseBVarsPure 0 off).structLooseBVarRange ≤ off
        rw [hget, hlift]; split <;> omega
  | app _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_app]; exact Nat.max_le.mpr ⟨ih1 hb.1, ih2 hb.2⟩
  | lam _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_lam]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | forallE _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_forallE]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_letE]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h3 := ih3 (off := off + 1) (by omega); exact ⟨⟨ih1 hb.1.1, ih2 hb.1.2⟩, by omega⟩
  | mdata _ _ ih => intro off hb; rw [instP_mdata]; exact ih hb
  | proj _ _ _ ih => intro off hb; rw [instP_proj]; exact ih hb
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off _; unfold LkExpr.instantiatePure; split <;> exact Nat.zero_le _

theorem lkExpr_instantiatePure_fvars_bvr_le {ids : List LkName} {e : LkExpr} {off : Nat}
    (hb : e.structLooseBVarRange ≤ off + ids.length) :
    (e.instantiatePure off (ids.map LkExpr.fvar) true).structLooseBVarRange ≤ off :=
  lkExpr_instantiatePure_bvr_le (fun _ ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl) (by simpa using hb)

private theorem lkAbstractScan_lt (off n : Nat) (target : LkExpr) :
    ∀ (xs : List LkExpr) (i idx : Nat), i + xs.length ≤ n →
      lkAbstractScan off n target xs i = some idx → idx < off + n
  | [], _, _, _, h => by cases h
  | x :: rest, i, idx, hlen, h => by
    simp only [lkAbstractScan] at h
    cases hrec : lkAbstractScan off n target rest (i + 1) with
    | some j =>
      rw [hrec] at h; injection h with heq; subst heq
      exact lkAbstractScan_lt off n target rest (i + 1) j (by simp at hlen; omega) hrec
    | none =>
      rw [hrec] at h; dsimp only at h
      cases target <;> cases x <;> simp at h
      · obtain ⟨_, rfl⟩ := h; simp at hlen; omega
      · obtain ⟨_, rfl⟩ := h; simp at hlen; omega

theorem lkExpr_abstractPure_bvr_le {fvs : List LkExpr} :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off →
      (e.abstractPure off fvs).structLooseBVarRange ≤ off + fvs.length := by
  intro e; induction e with
  | bvar i =>
    intro off hb; unfold LkExpr.abstractPure; split <;>
      (simp only [LkExpr.structLooseBVarRange] at hb ⊢; omega)
  | fvar id =>
    intro off _; by_cases hne : fvs.isEmpty = true
    · unfold LkExpr.abstractPure; rw [ite_eq_left hne]; exact Nat.zero_le _
    · unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
      cases hs : lkAbstractScan off fvs.length (.fvar id) fvs 0 with
      | none => exact Nat.zero_le _
      | some idx => exact lkAbstractScan_lt off fvs.length (.fvar id) fvs 0 idx (by omega) hs
  | mvar id =>
    intro off _; by_cases hne : fvs.isEmpty = true
    · unfold LkExpr.abstractPure; rw [ite_eq_left hne]; exact Nat.zero_le _
    · unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
      cases hs : lkAbstractScan off fvs.length (.mvar id) fvs 0 with
      | none => exact Nat.zero_le _
      | some idx => exact lkAbstractScan_lt off fvs.length (.mvar id) fvs 0 idx (by omega) hs
  | app _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [absP_app]; exact Nat.max_le.mpr ⟨ih1 hb.1, ih2 hb.2⟩
  | lam _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [absP_lam]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | forallE _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [absP_forallE]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [absP_letE]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h3 := ih3 (off := off + 1) (by omega); exact ⟨⟨ih1 hb.1.1, ih2 hb.1.2⟩, by omega⟩
  | mdata _ _ ih => intro off hb; rw [absP_mdata]; exact ih hb
  | proj _ _ _ ih => intro off hb; rw [absP_proj]; exact ih hb
  | sort _ | const _ _ | lit _ =>
    intro off _; unfold LkExpr.abstractPure; split <;> exact Nat.zero_le _

theorem lkExpr_lowerLooseBVarsPure_deadLet_bvr :
    ∀ {e : LkExpr} {s k : Nat}, e.hasLooseBVar s = false →
      e.structLooseBVarRange ≤ s + k + 1 →
      (e.lowerLooseBVarsPure (s + 1) 1).structLooseBVarRange ≤ s + k := by
  have hc : ∀ s : Nat, ¬ (1 = 0 ∨ s + 1 < 1) := fun s => by omega
  intro e; induction e with
  | bvar i =>
    intro s k hnb hb
    have hne : i ≠ s := by simpa [LkExpr.hasLooseBVar, beq_eq_false_iff_ne] using hnb
    unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]; dsimp only
    by_cases hge : s + 1 ≤ i
    · rw [ite_eq_left hge]; simp only [LkExpr.structLooseBVarRange] at hb ⊢; omega
    · rw [ite_eq_right hge]; simp only [LkExpr.structLooseBVarRange] at hb ⊢; omega
  | app _ _ ih1 ih2 =>
    intro s k hnb hb
    simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    exact Nat.max_le.mpr ⟨ih1 hnb.1 hb.1, ih2 hnb.2 hb.2⟩
  | lam _ _ _ _ ih1 ih2 =>
    intro s k hnb hb
    simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (s := s + 1) (k := k) hnb.2 (by omega)
    exact ⟨ih1 hnb.1 hb.1, by omega⟩
  | forallE _ _ _ _ ih1 ih2 =>
    intro s k hnb hb
    simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (s := s + 1) (k := k) hnb.2 (by omega)
    exact ⟨ih1 hnb.1 hb.1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro s k hnb hb
    simp only [LkExpr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h3 := ih3 (s := s + 1) (k := k) hnb.2 (by omega)
    exact ⟨⟨ih1 hnb.1.1 hb.1.1, ih2 hnb.1.2 hb.1.2⟩, by omega⟩
  | mdata _ _ ih =>
    intro s k hnb hb; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    exact ih hnb hb
  | proj _ _ _ ih =>
    intro s k hnb hb; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    exact ih hnb hb
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s _ _ _; unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right (hc s)]
    exact Nat.zero_le _

private theorem lkAbstractScan_ids_some (off n : Nat) (id : LkName) :
    ∀ (ids : List LkName) (i : Nat), ids.Nodup → i + ids.length = n →
      ∀ (j : Nat) (_hj : j < ids.length), ids[j] = id →
        lkAbstractScan off n (.fvar id) (ids.map LkExpr.fvar) i =
          some (off + n - (i + j) - 1)
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | fid :: rest, i, hnd, hlen, j, hj, hEq => by
    simp only [List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hEq; subst hEq
      have hnone : lkAbstractScan off n (.fvar fid) (rest.map LkExpr.fvar) (i + 1) = none := by
        have hnot : fid ∉ rest := hnd.1; clear hlen hj hnd; generalize i + 1 = k
        induction rest generalizing k with
        | nil => rfl
        | cons q _ ihq =>
          simp only [List.mem_cons, not_or] at hnot
          simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
      simp [lkAbstractScan, hnone]
    | succ k =>
      simp only [List.getElem_cons_succ] at hEq
      have hrec := lkAbstractScan_ids_some off n id rest (i + 1) hnd.2 (by simp at hlen; omega)
        k (Nat.lt_of_succ_lt_succ hj) hEq
      simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]

private theorem lkAbstractScan_ids_none (off n : Nat) (id : LkName) :
    ∀ (ids : List LkName) (i : Nat), (∀ fid ∈ ids, fid ≠ id) →
      lkAbstractScan off n (.fvar id) (ids.map LkExpr.fvar) i = none
  | [], _, _ => rfl
  | fid :: rest, i, hnot => by
    have hbf : (id == fid) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (hnot fid List.mem_cons_self))
    simp [lkAbstractScan, lkAbstractScan_ids_none off n id rest (i + 1)
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]

theorem lkExpr_abstractPure_instantiatePure_rev {ids : List LkName} (hnd : ids.Nodup) :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off + ids.length →
      (∀ id ∈ ids, lkExprNoFVar id e) →
      (e.instantiatePure off (ids.map LkExpr.fvar) true).abstractPure off
        (ids.map LkExpr.fvar) = e := by
  intro e; induction e with
  | bvar i =>
    intro off hb _
    by_cases hne : (ids.map LkExpr.fvar).isEmpty = true
    · unfold LkExpr.instantiatePure LkExpr.abstractPure; rw [ite_eq_left hne, ite_eq_left hne]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hne]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; unfold LkExpr.abstractPure; rw [ite_eq_right hne]
      · rw [ite_eq_right hlt]
        have hrel : i - off < (ids.map LkExpr.fvar).length := by
          simp only [List.length_map]; have : i + 1 ≤ off + ids.length := hb; omega
        rw [ite_eq_left hrel]; simp only [↓reduceIte]
        have hidx : ids.length - 1 - (i - off) < ids.length := by
          simp only [List.length_map] at hrel; omega
        have hget : (ids.map LkExpr.fvar).getD ((ids.map LkExpr.fvar).length - 1 - (i - off))
            (.bvar 0) = .fvar ids[ids.length - 1 - (i - off)] := by
          simp [List.getD, List.getElem?_eq_getElem hidx]
        rw [hget]
        have hlift : (LkExpr.fvar ids[ids.length - 1 - (i - off)]).liftLooseBVarsPure 0 off =
            .fvar ids[ids.length - 1 - (i - off)] := by
          unfold LkExpr.liftLooseBVarsPure; split <;> rfl
        have hiBound : i + 1 ≤ off + ids.length := hb
        have hrel' : i - off < ids.length := by simpa only [List.length_map] using hrel
        have hcalc : off + ids.length - (0 + (ids.length - 1 - (i - off))) - 1 = i := by omega
        rw [hlift]; by_cases ho0 : off = 0
        · subst ho0; simp only [↓reduceIte]
          unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
          rw [List.length_map,
            lkAbstractScan_ids_some 0 ids.length ids[ids.length - 1 - (i - 0)] ids 0 hnd
              (Nat.zero_add _) (ids.length - 1 - (i - 0)) hidx rfl]
          exact congrArg LkExpr.bvar hcalc
        · simp only [ho0, ↓reduceIte]
          unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
          rw [List.length_map,
            lkAbstractScan_ids_some off ids.length ids[ids.length - 1 - (i - off)] ids 0 hnd
              (Nat.zero_add _) (ids.length - 1 - (i - off)) hidx rfl]
          exact congrArg LkExpr.bvar hcalc
  | fvar nm =>
    intro off _ hfr
    have hne : ∀ id ∈ ids, id ≠ nm := fun id hid => fun heq => (hfr id hid) heq.symm
    by_cases hem : (ids.map LkExpr.fvar).isEmpty = true
    · unfold LkExpr.instantiatePure LkExpr.abstractPure; rw [ite_eq_left hem, ite_eq_left hem]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hem]; dsimp only
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [lkAbstractScan_ids_none off _ nm ids 0 hne]
  | app _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_app, absP_app, ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 hb.2 (fun id h => (hfr id h).2)]
  | lam _ _ _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_lam, absP_lam, ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 (off := off + 1) (by omega) (fun id h => (hfr id h).2)]
  | forallE _ _ _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_forallE, absP_forallE, ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 (off := off + 1) (by omega) (fun id h => (hfr id h).2)]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_letE, absP_letE, ih1 hb.1.1 (fun id h => (hfr id h).1),
      ih2 hb.1.2 (fun id h => (hfr id h).2.1),
      ih3 (off := off + 1) (by omega) (fun id h => (hfr id h).2.2)]
  | mdata _ _ ih => intro off hb hfr; rw [instP_mdata, absP_mdata, ih hb hfr]
  | proj _ _ _ ih => intro off hb hfr; rw [instP_proj, absP_proj, ih hb hfr]
  | mvar id =>
    intro off _ _
    have hmNone : ∀ (xs : List LkName) (n k : Nat),
        lkAbstractScan off n (.mvar id) (xs.map LkExpr.fvar) k = none := by
      intro xs n; induction xs with
      | nil => intro _; rfl
      | cons _ _ ihx => intro k; simp [lkAbstractScan, ihx (k + 1)]
    by_cases hem : (ids.map LkExpr.fvar).isEmpty = true
    · simp [LkExpr.instantiatePure, LkExpr.abstractPure, hem]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hem]; dsimp only
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only; rw [hmNone ids _ 0]
  | sort _ | const _ _ | lit _ =>
    intro off _ _; by_cases hem : (ids.map LkExpr.fvar).isEmpty = true <;>
      simp [LkExpr.instantiatePure, LkExpr.abstractPure, hem]

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkApps
#assert_std3 lkApps_nil
#assert_std3 lkApps_append
#assert_std3 lkApps_snoc
#assert_std3 trExprS_lkApps_iff
#assert_std3 lkExpr_instantiatePure_nil
#assert_std3 lkExpr_instantiatePure_singleton_rev
#assert_std3 lkExpr_instantiatePure_rev_snoc
#assert_std3 lkExprNoFVar
#assert_std3 vLCtxOfBinders
#assert_std3 vLCtxAnonOfBinders
#assert_std3 vLCtxToVCtx_ofBinders
#assert_std3 trExprS_instantiateRev_fvars
#assert_std3 trExprS_abstract_fvars
#assert_std3 trExprS_lowerLooseBVars_deadLet
#assert_std3 lkExpr_instantiatePure_of_bvr_le
#assert_std3 trExprS_noLooseBVar0_inst_eq
#assert_std3 listRel_append
#assert_std3 lkExprLevelEquiv_bvr
#assert_std3 lkExprLevelEquiv_noFVar
#assert_std3 lkExprInstantiateLParamsRaw_bvr
#assert_std3 trExprS_bvr_le_entries
#assert_std3 trExprS_empty_bvr_zero
#assert_std3 lkApps_bvr_zero
#assert_std3 lkExpr_liftLooseBVarsPure_of_bvr_le
#assert_std3 lkExpr_instantiatePure_bvr_le
#assert_std3 lkExpr_instantiatePure_fvars_bvr_le
#assert_std3 lkExpr_abstractPure_bvr_le
#assert_std3 lkExpr_lowerLooseBVarsPure_deadLet_bvr
#assert_std3 lkExpr_abstractPure_instantiatePure_rev

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
