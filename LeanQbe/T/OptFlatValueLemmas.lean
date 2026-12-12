/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatValue
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.CanonLemmas
import LeanQbe.T.GvnLemmas

/-!
# `OptFlatValueLemmas`: Simulation & Equivalence Proofs for `OptFlatValue`

Proves exact `TFlat` structural correspondence (`reifyFunc (Func.<pass> (denoteFunc tf))`),
`wfCheck` preservation, and `denoteFunc` congruence for `foldFlat`, `copyFlat`, `canonFlat`,
and `gvnFlat` via `OptFlatSimKit.sweepKLSim_mutual`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatValue

open OptFlatPlanKit OptFlatSimKit

private theorem recMap_eq_mapArgTup {W : Ty → Type}
    (f : ∀ {t : Ty}, Arg W t → Arg K t)
    (g : {ts : List Ty} → Tup (Arg W) ts → Tup (Arg K) ts)
    (hnil : g (ts := []) () = ())
    (hcons : ∀ {t ts} (a : Arg W t) (as : Tup (Arg W) ts),
      g (ts := t :: ts) (a, as) = (f a, g as)) :
    ∀ {ts : List Ty} (args : Tup (Arg W) ts), g args = mapArgTup f args
  | [], () => hnil
  | _ :: _, (a, as) => by rw [hcons, recMap_eq_mapArgTup f g hnil hcons as]; rfl

private theorem tupMapArg_fout_eq {ts : List Ty} (args : Tup (Arg (FVal K)) ts) :
    tupMapArg (fun _ => Arg.fout) args = mapArgTup Arg.fout args :=
  recMap_eq_mapArgTup Arg.fout _ rfl (fun _ _ => rfl) args

/-! ## 1. `foldFlat` Simulation Proofs -/

private theorem fold_let_eq {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (op : Op (FVal V) ts) (k : Tup (FVal V) ts → Expr (FVal V) L rs) :
    fold next (.let_ op k) =
      match op.simpAct with
      | some act => fold next (k (act.apply op.args))
      | none =>
        match op.simpProv? with
        | some res => fold next (k res)
        | none =>
          let step := op.foldEmit next k
          .let_ step.op fun xs => fold (next + step.ts'.length) (k (step.wrap xs)) := by
  delta fold; dsimp only [Expr.brecOn, Expr.rec, fold._f]
  cases op.simpAct with
  | some _ => rfl
  | none => cases op.simpProv? <;> rfl

private theorem peekFlagsExpr_denote_eq {rs : List Ty}
    (stepFlags : {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8)
    (fuel : Nat) :
    ∀ (nk : Nat) (tf : TFlat rs) {Γ Δ vs ls inD inE},
      CtxTypes Γ vs → TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      peekFlagsExpr stepFlags fuel nk (denote (FVal K) KL tf vs ls) =
        peekFlagsFlat stepFlags fuel nk inD inE tf := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro nk tf Γ Δ vs ls inD inE hΓ hm hwf
    cases tf with
    | @let_ ts op k =>
      have ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      rw [ih (nk + ts.length) k (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk]
    | roAddr _ k =>
      have hk := wf_roAddr hwf
      dsimp only [denote]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + 1) k (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk
    | fnAddr _ k =>
      have hk := wf_fnAddr hwf
      dsimp only [denote]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + 1) k (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk
    | load t a k =>
      have ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + 1) k (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk
    | store v a k =>
      have ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv, denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih nk k hΓ hm hk
    | call _ bs args k =>
      have ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + bs.length) k (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | callTable _ bs idx args k =>
      have ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm idx hi,
        denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + bs.length) k (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | callInd fn bs args k =>
      have ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm fn hf,
        denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [peekFlagsExpr, peekFlagsFlat]
      exact ih (nk + bs.length) k (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | stackalloc _ _ _ _ _ => rfl
    | jnz _ _ _ => dsimp only [denote]; split <;> rfl
    | jump _ _ => dsimp only [denote]; split <;> rfl
    | ret _ => dsimp only [denote]; split <;> rfl
    | exit _ _ => dsimp only [denote]; split <;> rfl
    | hlt => rfl
    | group _ _ => rfl

private theorem peekWant2_denote_eq {ts rs : List Ty} (op : Op (FVal K) ts) (outD : Nat)
    (k : TFlat rs) {Γ Δ vs ls inD inE}
    (hΓ : CtxTypes Γ vs) (hm : TrieCtxMatch inD inE vs)
    (hk : k.wfCheck (pushTypes ts Γ) Δ = true) :
    op.peekWant2 outD (fun xs => denote (FVal K) KL k (pushTup xs vs) ls) =
      peekWant2Flat op outD inD inE k := by
  rcases op with ⟨code, args⟩
  cases code with
  | add t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [Op.peekWant2, peekWant2Flat]; split; rotate_left; · rfl
      rw [peekFlagsExpr_denote_eq _ peekBudget (outD + 1) k
        (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk]; rfl
    | _ => rfl
  | sub t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [Op.peekWant2, peekWant2Flat]; split; rotate_left; · rfl
      rw [peekFlagsExpr_denote_eq _ peekBudget (outD + 1) k
        (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk]; rfl
    | _ => rfl
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      cases o with
      | ult | ugt =>
        dsimp only [Op.peekWant2, peekWant2Flat]; split; rotate_left; · rfl
        rw [peekFlagsExpr_denote_eq _ peekBudget (outD + 1) k
          (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk]; rfl
      | _ => rfl
    | _ => rcases args with ⟨_, _, ⟨⟩⟩; cases o <;> rfl
  | _ => rfl

private theorem fold_callTable_eq {V L} {as bs rs : List Ty} (n : Nat) (tbl : CallTable)
    (idx : Arg (FVal V) i32) (args : Tup (Arg (FVal V)) as)
    (k : Tup (FVal V) bs → Expr (FVal V) L rs) :
    fold n (.callTable tbl idx args k) = match idx.fout with
      | .imm c => match tbl.targets[c.toNat]? with
        | some f => .call f (tupMapArg (fun _ => Arg.fout) args) fun xs =>
            fold (n + bs.length) (k (freshFVals bs xs n))
        | none => .hlt
      | .var v => .callTable tbl (.var v) (tupMapArg (fun _ => Arg.fout) args) fun xs =>
          fold (n + bs.length) (k (freshFVals bs xs n)) := by
  delta fold; dsimp only [Expr.brecOn, Expr.rec, fold._f]
  cases idx.fout with | var _ => rfl | imm c => cases tbl.targets[c.toNat]? <;> rfl

private theorem fold_jnz_eq {V L} {rs : List Ty} (n : Nat) (c : Arg (FVal V) .bool)
    (t e : Expr (FVal V) L rs) :
    fold n (.jnz c t e) = match c.fout with
      | .imm true => fold n t
      | .imm false => fold n e
      | .var v => .jnz (.var v) (fold n t) (fold n e) := by
  delta fold; dsimp only [Expr.brecOn, Expr.rec, fold._f]
  cases c.fout with | var _ => rfl | imm b => cases b <;> rfl

private theorem foldFlatRun_let_eq {ts rs : List Ty} (op : Op K ts) (k : TFlat rs)
    (inD : Nat) (inE : Trie ((t : Ty) × FVal K t)) (outD : Nat) :
    foldFlatRun (.let_ op k) inD inE outD =
      let opW : Op (FVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args⟩
      match opW.simpAct with
      | some act =>
        foldFlatRun k (inD + ts.length) (insertTupEnv inD inE (act.apply opW.args)) outD
      | none =>
        match opW.simpProv? with
        | some res => foldFlatRun k (inD + ts.length) (insertTupEnv inD inE res) outD
        | none =>
          let step := opW.foldEmitCore outD (peekWant2Flat opW outD inD inE k)
          .let_ ⟨step.op.code, idxArgs outD step.op.args⟩
            (foldFlatRun k (inD + ts.length)
              (insertTupEnv inD inE (step.wrap (Tup.levels step.ts' outD)))
              (outD + step.ts'.length)) := by
  delta foldFlatRun; dsimp only [TFlat.brecOn, TFlat.rec, foldFlatRun._f]
  let opW : Op (FVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args⟩
  cases opW.simpAct with | some _ => rfl | none => cases opW.simpProv? <;> rfl

private theorem foldFlatRun_callTable_eq {as rs : List Ty} (tbl : CallTable) (bs : List Ty)
    (idx : Arg K i32) (args : Tup (Arg K) as) (k : TFlat rs)
    (inD : Nat) (inE : Trie ((t : Ty) × FVal K t)) (outD : Nat) :
    foldFlatRun (.callTable tbl bs idx args k) inD inE outD =
      let argsOut := idxArgs outD (mapArgTup Arg.fout (resolveEnvArgs inD inE args))
      let xs := Tup.levels bs outD
      match (resolveEnvArg inD inE idx).fout with
      | .imm c =>
        match tbl.targets[c.toNat]? with
        | some f =>
          .call f bs argsOut (foldFlatRun k (inD + bs.length)
            (insertTupEnv inD inE (freshFVals bs xs outD)) (outD + bs.length))
        | none => .hlt
      | .var v =>
        .callTable tbl bs (idxArg outD (.var v)) argsOut (foldFlatRun k (inD + bs.length)
          (insertTupEnv inD inE (freshFVals bs xs outD)) (outD + bs.length)) := by
  delta foldFlatRun; dsimp only [TFlat.brecOn, TFlat.rec, foldFlatRun._f]
  cases (resolveEnvArg inD inE idx).fout with
  | var _ => rfl
  | imm c => cases tbl.targets[c.toNat]? <;> rfl

private theorem foldFlatRun_jnz_eq {rs : List Ty} (c : Arg K .bool) (t e : TFlat rs)
    (inD : Nat) (inE : Trie ((t : Ty) × FVal K t)) (outD : Nat) :
    foldFlatRun (.jnz c t e) inD inE outD =
      match (resolveEnvArg inD inE c).fout with
      | .imm true => foldFlatRun t inD inE outD
      | .imm false => foldFlatRun e inD inE outD
      | .var v =>
        .jnz (idxArg outD (.var v)) (foldFlatRun t inD inE outD) (foldFlatRun e inD inE outD) := by
  delta foldFlatRun; dsimp only [TFlat.brecOn, TFlat.rec, foldFlatRun._f]
  cases (resolveEnvArg inD inE c).fout with | var _ => rfl | imm b => cases b <;> rfl

private theorem foldFlatAux_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (fold outD (denote (FVal K) KL tf vs ls)) outD ls.length =
        foldFlatRun tf inD inE outD) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (foldB outD (denoteB (FVal K) KL tb vs ls)) outD ls.length =
        foldFlatRunB tb inD inE outD) := by
  refine klSim_mutual ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rs ts Γ Δ vs ls inD outD inE _ op k hΓ _ _ hm hwf ih
    have ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha]
    rw [foldFlatRun_let_eq, fold_let_eq]; dsimp only
    let opW : Op (FVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args⟩
    cases hs : opW.simpAct with
    | some act =>
      dsimp only
      exact ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | none =>
      dsimp only
      cases hp : opW.simpProv? with
      | some res =>
        dsimp only
        exact ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
      | none =>
        dsimp only [Op.foldEmit]
        rw [peekWant2_denote_eq opW outD k hΓ hm hk]
        dsimp only [toTFlat]
        exact congrArg (TFlat.let_ _)
          (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs Γ Δ vs ls inD outD inE _ sym k hΓ _ _ hm hwf ih
    have hk := wf_roAddr hwf
    dsimp only [denote]
    dsimp only [foldFlatRun, fold]
    dsimp only [toTFlat]
    exact congrArg (TFlat.roAddr sym)
      (ih () (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk)
  · intro rs Γ Δ vs ls inD outD inE _ sym k hΓ _ _ hm hwf ih
    have hk := wf_fnAddr hwf
    dsimp only [denote]
    dsimp only [foldFlatRun, fold]
    dsimp only [toTFlat]
    exact congrArg (TFlat.fnAddr sym)
      (ih () (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk)
  · intro rs Γ Δ vs ls inD outD inE _ t a k hΓ _ _ hm hwf ih
    have ⟨ha, hk⟩ := wf_load hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha]; dsimp only [foldFlatRun, fold]
    dsimp only [toTFlat]
    exact congrArg (TFlat.load t _)
      (ih () (CtxTypes.cons hΓ) (trieCtxMatch_singleton hm _ _) hk)
  · intro rs t Γ Δ vs ls inD outD inE _ v a k hΓ _ _ hm hwf ih
    have ⟨hv, ha, hk⟩ := wf_store hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv,
      denoteArg_eq_some_resolveEnvArg hΓ hm a ha]; dsimp only [foldFlatRun, fold]
    dsimp only [toTFlat]
    exact congrArg (TFlat.store _ _) (ih () hΓ hm hk)
  · intro rs as Γ Δ vs ls inD outD inE hint _ f bs args k hΓ _ _ hm hwf ih
    have ⟨ha, hk⟩ := wf_call hwf
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]; dsimp only [foldFlatRun, fold]
    simp only [tupMapArg_fout_eq, toTFlat]
    exact congrArg (TFlat.call f bs _ · hint)
      (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs as Γ Δ vs ls inD outD inE _ tbl bs idx args k hΓ _ _ hm hwf ih
    have ⟨hi, ha, hk⟩ := wf_callTable hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hm idx hi,
      denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
    rw [foldFlatRun_callTable_eq, fold_callTable_eq]; dsimp only
    cases (resolveEnvArg inD inE idx).fout with
    | imm c =>
      dsimp only
      cases tbl.targets[c.toNat]? with
      | some f =>
        simp only [tupMapArg_fout_eq, toTFlat]
        exact congrArg (TFlat.call f bs _ ·)
          (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
      | none => rfl
    | var _ =>
      dsimp only
      simp only [tupMapArg_fout_eq, toTFlat]
      exact congrArg (TFlat.callTable tbl bs _ _)
        (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs as Γ Δ vs ls inD outD inE _ fn bs args k hΓ _ _ hm hwf ih
    have ⟨hf, ha, hk⟩ := wf_callInd hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hm fn hf,
      denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]; dsimp only [foldFlatRun, fold]
    simp only [tupMapArg_fout_eq, toTFlat]
    exact congrArg (TFlat.callInd _ bs _)
      (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs Γ Δ vs ls inD outD inE _ size align ts body k hΓ _ _ hm hwf ihb ihk
    have ⟨hb, hk⟩ := wf_stackalloc hwf
    dsimp only [denote]
    dsimp only [foldFlatRun, fold]
    dsimp only [toTFlat]
    have hcl : CtxLevels ([⟨ts, (0 : KL ts)⟩] : List ((ts : List Ty) × KL ts)) :=
      CtxLevels.nil.cons ts
    exact congr
      (congrArg (TFlat.stackalloc size align ts)
        (ihb (ls' := [⟨ts, 0⟩]) () (CtxTypes.cons hΓ) (.cons .nil) hcl
          (trieCtxMatch_singleton hm _ _) hb))
      (ihk () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs Γ Δ vs ls inD outD inE _ c t e hΓ _ _ hm hwf iht ihe
    have ⟨hc, ht, he⟩ := wf_jnz hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hm c hc]
    rw [foldFlatRun_jnz_eq, fold_jnz_eq]
    cases (resolveEnvArg inD inE c).fout with
    | imm b => cases b with | true => exact iht () ht | false => exact ihe () he
    | var _ => dsimp only [toTFlat]; rw [iht () ht, ihe () he]
  · intro rs ts Γ Δ vs ls inD outD inE _ j args hΓ hΔ hll hm hwf
    have ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨lvl, hlvl, hidx⟩ := lookupL_jump_eq hΔ hll hj
    dsimp only [denote]
    rw [hlvl, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]; dsimp only [foldFlatRun, fold]
    simp only [tupMapArg_fout_eq, toTFlat]; rw [hidx]
  · intro rs Γ Δ vs ls inD outD inE _ vs' hΓ _ _ hm hwf
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm vs' hwf]; dsimp only [foldFlatRun, fold]
    simp only [tupMapArg_fout_eq]; rfl
  · intro rs as Γ Δ vs ls inD outD inE _ f args hΓ _ _ hm hwf
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args hwf]; dsimp only [foldFlatRun, fold]
    simp only [tupMapArg_fout_eq]; rfl
  · intro rs Γ Δ vs ls inD outD inE _ _ _ _ _ _
    dsimp only [denote]; dsimp only [foldFlatRun, fold]; rfl
  · intro rs sig Γ Δ vs ls inD outD inE _ bodies k _ hΔ hll _ hwf ihB ihK
    have ⟨hb_wf, hk_wf⟩ := wf_group hwf
    dsimp only [denote]; dsimp only [foldFlatRun, fold]; dsimp only [toTFlat]
    have hb := ihB () (ctxTypes_pushTup_rev _ hΔ) hll.pushTup hb_wf
    have hk := ihK () (ctxTypes_pushTup_rev _ hΔ) hll.pushTup hk_wf
    simp only [pushTup_length] at hb hk; rw [hb, hk]
  · intro rs Γ Δ vs ls inD outD inE _ _ _ _ _ _
    dsimp only [denoteB]; dsimp only [foldFlatRunB, foldB]; rfl
  · intro rs ts sig Γ Δ vs ls inD outD inE _ b bs hΓ _ _ hm hwf ihb ihbs
    have ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [denoteB]; dsimp only [foldFlatRunB, foldB]; dsimp only [toTBlocks]
    rw [ihb () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hb, ihbs () hbs]

public section

theorem foldFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    foldFlat as tf = reifyFunc (Func.fold (denoteFunc (as := as) tf)) :=
  (foldFlatAux_both.1 tf () (CtxTypes.push _ .nil) .nil CtxLevels.nil
    (trieCtxMatch_initEnv FVal.fresh as) hwf).symm

flat_pass_corollaries foldFlat, Func.fold, Func.fold_wf,
  foldFlat_eq, denoteFunc_foldFlat, foldFlat_wfCheck,
  foldFlatFn, foldFlatFn_toFn, foldFlatFn_wfCheck

end

/-! ## 2. `copyFlat` Simulation Proofs -/

private theorem mkpairEmitStep_emit_next {V : Ty → Type} {b next' : Nat} {a b' : Ty}
    {cx : CVal V a} {cy : CVal V b'} {op' : Op V [.pair a b']}
    {wrap : Tup V [.pair a b'] → Tup (CVal V) [.pair a b']}
    (h : mkpairEmitStep b a b' cx cy = .emit op' next' wrap) :
    next' = b + ([Ty.pair a b']).length := by
  dsimp only [mkpairEmitStep] at h; cases h; rfl

private theorem mkpairProjStep_emit_next {V : Ty → Type} {b next' : Nat} {a b' : Ty}
    {cx : CVal V a} {cy : CVal V b'} {op' : Op V [.pair a b']}
    {wrap : Tup V [.pair a b'] → Tup (CVal V) [.pair a b']}
    (h : mkpairProjStep b a b' cx cy = .emit op' next' wrap) :
    next' = b + ([Ty.pair a b']).length := by
  dsimp only [mkpairProjStep] at h
  split at h
  · split at h
    · split at h
      · cases h
      · exact mkpairEmitStep_emit_next h
    · exact mkpairEmitStep_emit_next h
  · exact mkpairEmitStep_emit_next h

private theorem copyLet_emit_next {V : Ty → Type} {ts : List Ty} (op : Op (CVal V) ts)
    (b next' : Nat) (op' : Op V ts) (wrap : Tup V ts → Tup (CVal V) ts)
    (h : op.copyLet b = .emit op' next' wrap) :
    next' = b + ts.length := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy _ => rcases args with ⟨_, ⟨⟩⟩; dsimp only [Op.copyLet] at h; cases h
  | unpair a b' =>
    rcases args with ⟨p, ⟨⟩⟩; dsimp only [Op.copyLet] at h
    cases hp : p.toCVal.parts <;> simp only [hp] at h
    · cases h; rfl
    · cases h
  | mkpair a b' =>
    rcases args with ⟨x, y, ⟨⟩⟩; dsimp only [Op.copyLet, mkpairStep] at h
    split at h
    · cases h
    · exact mkpairProjStep_emit_next h
  | _ => all_goals (dsimp only [Op.copyLet] at h; cases h; rfl)

private theorem copy_let_eq {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (op : Op (CVal V) ts) (k : Tup (CVal V) ts → Expr (CVal V) L rs) :
    copy next (.let_ op k) =
      match op.copyLet next with
      | .elim res => copy next (k res)
      | .emit op' next' wrap => .let_ op' fun xs => copy next' (k (wrap xs)) := by
  delta copy; dsimp only [Expr.brecOn, Expr.rec, copy._f]
  cases op.copyLet next <;> rfl

private theorem tupCOut_eq {ts : List Ty} (args : Tup (Arg (CVal K)) ts) :
    tupCOut args = mapArgTup Arg.cout args :=
  recMap_eq_mapArgTup Arg.cout _ rfl (fun _ _ => rfl) args

private abbrev copySpec : SweepSim copySweep where
  mkW _ _ o := CVal.fresh o o
  bindSingle d v := CVal.fresh v d
  bindTup ts d xs := freshCVals ts xs d
  mkW_eq _ _ _ := rfl
  bindSingle_eq _ _ _ := rfl
  bindTup_eq := tupFreshWith_self_eq_mkFreshTup (fun {t} => CVal.fresh) _ (fun _ _ _ => rfl)
  freshTup_eq _ _ := rfl
  outArgs _ args := tupCOut args
  outArgs_eq _ {_} args := by dsimp only [copySweep]; exact tupCOut_eq args
  phoasE _ d e := copy d e
  phoasB _ d b := copyB d b
  hlt_p _ _ := rfl
  ret_p _ _ _ := by dsimp only [copy, copySweep]; rw [tupCOut_eq]
  exit_p _ _ _ _ := by dsimp only [copy, copySweep]; rw [tupCOut_eq]
  jump_p _ _ _ _ := by dsimp only [copy, copySweep]; rw [tupCOut_eq]
  store_p _ _ _ _ _ := rfl
  roAddr_p _ _ _ _ := rfl
  fnAddr_p _ _ _ _ := rfl
  load_p _ _ _ _ _ := rfl
  call_p _ _ _ _ _ := rfl
  callTable_p _ _ _ _ _ _ := rfl
  callInd_p _ _ _ _ _ := rfl
  stackalloc_p _ _ _ _ _ _ := rfl
  group_p _ _ _ _ := rfl
  nil_p _ _ := rfl
  cons_p _ _ _ _ := rfl

private theorem copyFlatAux_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (copy outD (denote (CVal K) KL tf vs ls)) outD ls.length =
        copySweep.run tf inD inE outD ()) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (copyB outD (denoteB (CVal K) KL tb vs ls)) outD ls.length =
        copySweep.runB tb inD inE outD ()) := by
  refine sweepKLSim_mutual copySpec ?_ ?_
  · intro rs ts _ op k Γ Δ vs ls inD outD inE hΓ _ _ hm hargs hk ih
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args hargs]
    dsimp only [SweepKL.run, copySweep]
    rw [copy_let_eq]
    cases hst : ({ code := op.code, args := resolveEnvArgs inD inE op.args } :
        Op (CVal K) ts).copyLet outD with
    | elim res =>
      dsimp only
      exact ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | emit op' next' wrap =>
      have hnext := copyLet_emit_next _ outD next' op' wrap hst
      dsimp only [toTFlat]; rw [← hnext]
      exact congrArg (TFlat.let_ _)
        (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs _ c t e Γ Δ vs ls inD outD inE hΓ _ _ hm hc ht he iht ihe
    exact sweepKL_jnz_plain copySpec (fun _ _ => rfl)
      (fun _ _ _ _ _ => rfl)
      () c t e hΓ hm hc ht he iht ihe

public section

theorem copyFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    copyFlat as tf = reifyFunc (Func.copy (denoteFunc (as := as) tf)) :=
  (copyFlatAux_both.1 tf () (CtxTypes.push _ .nil) .nil CtxLevels.nil
    (trieCtxMatch_initEnv CVal.fresh as) hwf).symm

flat_pass_corollaries copyFlat, Func.copy, Func.copy_wf,
  copyFlat_eq, denoteFunc_copyFlat, copyFlat_wfCheck,
  copyFlatFn, copyFlatFn_toFn, copyFlatFn_wfCheck

end

/-! ## 3. `canonFlat` Simulation Proofs -/

private theorem tupCnOut_eq {ts : List Ty} (args : Tup (Arg (CanonVal K)) ts) :
    tupCnOut args = mapArgTup Arg.cnout args :=
  recMap_eq_mapArgTup Arg.cnout _ rfl (fun _ _ => rfl) args

private abbrev canonSpec : SweepSim canonSweep where
  mkW _ _ o := CanonVal.fresh o o
  bindSingle d v := CanonVal.fresh v d
  bindTup ts d xs := freshCanonVals ts xs d
  mkW_eq _ _ _ := rfl
  bindSingle_eq _ _ _ := rfl
  bindTup_eq := tupFreshWith_self_eq_mkFreshTup (fun {t} => CanonVal.fresh) _ (fun _ _ _ => rfl)
  freshTup_eq _ _ := rfl
  outArgs _ args := tupCnOut args
  outArgs_eq _ {_} args := by dsimp only [canonSweep]; exact tupCnOut_eq args
  phoasE _ d e := canon d e
  phoasB _ d b := canonB d b
  hlt_p _ _ := rfl
  ret_p _ _ _ := by dsimp only [canon, canonSweep]; rw [tupCnOut_eq]
  exit_p _ _ _ _ := by dsimp only [canon, canonSweep]; rw [tupCnOut_eq]
  jump_p _ _ _ _ := by dsimp only [canon, canonSweep]; rw [tupCnOut_eq]
  store_p _ _ _ _ _ := rfl
  roAddr_p _ _ _ _ := rfl
  fnAddr_p _ _ _ _ := rfl
  load_p _ _ _ _ _ := rfl
  call_p _ _ _ _ _ := rfl
  callTable_p _ _ _ _ _ _ := rfl
  callInd_p _ _ _ _ _ := rfl
  stackalloc_p _ _ _ _ _ _ := rfl
  group_p _ _ _ _ := rfl
  nil_p _ _ := rfl
  cons_p _ _ _ _ := rfl

private theorem canonFlatAux_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (canon outD (denote (CanonVal K) KL tf vs ls)) outD ls.length =
        canonSweep.run tf inD inE outD ()) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (canonB outD (denoteB (CanonVal K) KL tb vs ls)) outD ls.length =
        canonSweep.runB tb inD inE outD ()) := by
  refine sweepKLSim_mutual canonSpec ?_ ?_
  · intro rs ts _ op k Γ Δ vs ls inD outD inE hΓ _ _ hm hargs hk ih
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args hargs]
    dsimp only [SweepKL.run, canonSweep]
    dsimp only [canon]
    dsimp only [toTFlat]
    exact congrArg (TFlat.let_ _)
      (ih () (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs _ c t e Γ Δ vs ls inD outD inE hΓ _ _ hm hc ht he iht ihe
    exact sweepKL_jnz_plain canonSpec (fun _ _ => rfl)
      (fun _ _ _ _ _ => rfl)
      () c t e hΓ hm hc ht he iht ihe

public section

theorem canonFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    canonFlat as tf = reifyFunc (Func.canon (denoteFunc (as := as) tf)) :=
  (canonFlatAux_both.1 tf () (CtxTypes.push _ .nil) .nil CtxLevels.nil
    (trieCtxMatch_initEnv CanonVal.fresh as) hwf).symm

flat_pass_corollaries canonFlat, Func.canon, Func.canon_wf,
  canonFlat_eq, denoteFunc_canonFlat, canonFlat_wfCheck,
  canonFlatFn, canonFlatFn_toFn, canonFlatFn_wfCheck

end

/-! ## 4. `gvnFlat` Simulation Proofs -/

private theorem gvn_let_eq {V : Ty → Type} {L : List Ty → Type} {sig ts rs : List Ty}
    (next : Nat) (tbl : GvnTbl V) (code : OpCode sig ts) (args : Tup (Arg (GVal V)) sig)
    (k : Tup (GVal V) ts → Expr (GVal V) L rs) :
    gvn next tbl (.let_ ⟨code, args⟩ k) =
      if code.isEffectful then
        .let_ ⟨code, tupGOut args⟩ fun xs =>
          let gs := freshGVals ts xs next
          gvn (next + ts.length) tbl (k gs)
      else
        match tbl.find sig ts code (tupGKey args) with
        | some cached => gvn next tbl (k cached)
        | none =>
          .let_ ⟨code, tupGOut args⟩ fun xs =>
            let gs := freshGVals ts xs next
            gvn (next + ts.length) (tbl.insert sig ts code (tupGKey args) gs) (k gs) := by
  delta gvn; dsimp only [Expr.brecOn, Expr.rec, gvn._f]
  cases code.isEffectful
  · cases tbl.find sig ts code (tupGKey args) <;> rfl
  · rfl

private theorem tupGOut_eq {ts : List Ty} (args : Tup (Arg (GVal K)) ts) :
    tupGOut args = mapArgTup Arg.gout args :=
  recMap_eq_mapArgTup Arg.gout _ rfl (fun _ _ => rfl) args

private abbrev gvnSpec : SweepSim gvnSweep where
  mkW _ _ o := (o, o)
  bindSingle d v := (v, d)
  bindTup ts d xs := freshGVals ts xs d
  mkW_eq _ _ _ := rfl
  bindSingle_eq _ _ _ := rfl
  bindTup_eq := tupFreshWith_self_eq_mkFreshTup (fun {t} x n => (x, n)) _ (fun _ _ _ => rfl)
  freshTup_eq _ _ := rfl
  outArgs _ args := tupGOut args
  outArgs_eq _ {_} args := by dsimp only [gvnSweep]; exact tupGOut_eq args
  phoasE tbl d e := gvn d tbl e
  phoasB tbl d b := gvnB d tbl b
  hlt_p _ _ := rfl
  ret_p _ _ _ := by dsimp only [gvn, gvnSweep]; rw [tupGOut_eq]
  exit_p _ _ _ _ := by dsimp only [gvn, gvnSweep]; rw [tupGOut_eq]
  jump_p _ _ _ _ := by dsimp only [gvn, gvnSweep]; rw [tupGOut_eq]
  store_p _ _ _ _ _ := rfl
  roAddr_p _ _ _ _ := rfl
  fnAddr_p _ _ _ _ := rfl
  load_p _ _ _ _ _ := rfl
  call_p _ _ _ _ _ := rfl
  callTable_p _ _ _ _ _ _ := rfl
  callInd_p _ _ _ _ _ := rfl
  stackalloc_p _ _ _ _ _ _ := rfl
  group_p _ _ _ _ := rfl
  nil_p _ _ := rfl
  cons_p _ _ _ _ := rfl

private theorem gvnFlatAux_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (tbl : GvnTbl K),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (gvn outD tbl (denote (GVal K) KL tf vs ls)) outD ls.length =
        gvnSweep.run tf inD inE outD tbl) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inE} (tbl : GvnTbl K),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (gvnB outD tbl (denoteB (GVal K) KL tb vs ls)) outD ls.length =
        gvnSweep.runB tb inD inE outD tbl) := by
  refine sweepKLSim_mutual gvnSpec ?_ ?_
  · intro rs ts tbl op k Γ Δ vs ls inD outD inE hΓ _ _ hm hargs hk ih
    dsimp only [denote]
    rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args hargs]
    dsimp only [SweepKL.run, gvnSweep]
    rw [gvn_let_eq]
    cases heff : op.code.isEffectful with
    | true =>
      simp only [↓reduceIte, toTFlat]
      exact congrArg (TFlat.let_ _)
        (ih tbl (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hf : tbl.find op.sig ts op.code (tupGKey (resolveEnvArgs inD inE op.args)) with
      | some cached =>
        dsimp only
        exact ih tbl (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
      | none =>
        dsimp only [toTFlat]
        exact congrArg (TFlat.let_ _)
          (ih _ (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs tbl c t e Γ Δ vs ls inD outD inE hΓ _ _ hm hc ht he iht ihe
    exact sweepKL_jnz_plain gvnSpec (fun _ _ => rfl)
      (fun _ _ _ _ _ => rfl)
      tbl c t e hΓ hm hc ht he iht ihe

public section

theorem gvnFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    gvnFlat as tf = reifyFunc (Func.gvn (denoteFunc (as := as) tf)) :=
  (gvnFlatAux_both.1 tf .empty (CtxTypes.push _ .nil) .nil CtxLevels.nil
    (trieCtxMatch_initEnv (fun x next => (x, next)) as) hwf).symm

flat_pass_corollaries gvnFlat, Func.gvn, Func.gvn_wf,
  gvnFlat_eq, denoteFunc_gvnFlat, gvnFlat_wfCheck,
  gvnFlatFn, gvnFlatFn_toFn, gvnFlatFn_wfCheck

end

end OptFlatValue
end LeanQbe.T
