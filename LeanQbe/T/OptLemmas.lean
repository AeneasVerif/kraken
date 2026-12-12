module

public import LeanQbe.T.Opt
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GvnLemmas
public import LeanQbe.T.InlineLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CanonLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.PeelLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.AssumeBitsLemmas

/-!
# Correctness of the Staged Typed-IR Mid-End Pipeline

Composes relational well-formedness (`*_wf`) and WP refinement (`*_spec`) across `Func.opt`,
`Func.earlyOpt`, `Func.lateOpt`, `Fn.renorm`, and `Module.optInline`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Verified `FuncPass` Pipeline Composition Helper -/

private structure FuncPass (as rs : List Ty) where
  run : Func as rs → Func as rs
  wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf
  spec : ∀ {f : Func as rs}, f.Wf → ∀ {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost}, Func.spec Γ f xs m Q X → Func.spec Γ (run f) xs m Q X

private def FuncPass.when {as rs : List Ty} (en : Bool) (p : FuncPass as rs) : FuncPass as rs where
  run f := if en then p.run f else f
  wf hf := by
    cases en
    · exact hf
    · exact p.wf hf
  spec := fun {_} hf {_ _ _ _ _} hs => by
    cases en
    · exact hs
    · exact p.spec hf hs

private def FuncPass.whenPred {as rs : List Ty} (en : Bool) (pred : Func as rs → Bool)
    (p : FuncPass as rs) : FuncPass as rs where
  run f := if en && pred f then p.run f else f
  wf {f} hf := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.wf hf
    · exact hf
  spec {f} hf {_ _ _ _ _} hs := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.spec hf hs
    · exact hs

private def FuncPass.runList {as rs : List Ty} (ps : List (FuncPass as rs)) (f : Func as rs) :
    Func as rs :=
  ps.foldl (fun cur p => p.run cur) f

private theorem FuncPass.runList_wf {as rs : List Ty} :
    ∀ (ps : List (FuncPass as rs)) {f : Func as rs}, f.Wf → (FuncPass.runList ps f).Wf
  | [], _, hf => hf
  | p :: ps, _, hf => FuncPass.runList_wf ps (p.wf hf)

private theorem FuncPass.runList_spec {as rs : List Ty} :
    ∀ (ps : List (FuncPass as rs)) {f : Func as rs}, f.Wf → ∀ {Γ : Env}
      {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost},
      Func.spec Γ f xs m Q X → Func.spec Γ (FuncPass.runList ps f) xs m Q X
  | [], _, _, _, _, _, _, _, hs => hs
  | p :: ps, _, hf, _, _, _, _, _, hs => FuncPass.runList_spec ps (p.wf hf) (p.spec hf hs)

private abbrev fpOf {as rs : List Ty} (run : Func as rs → Func as rs)
    (wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf)
    (spec : ∀ {f : Func as rs}, f.Wf → ∀ {Γ xs m Q X},
      Func.spec Γ f xs m Q X → Func.spec Γ (run f) xs m Q X) : FuncPass as rs :=
  ⟨run, wf, spec⟩

private def optPasses (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.gvn Func.gvn_wf Func.gvn_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf (Func.dceP · 0) (fun hf => Func.dceP_wf hf)
      (fun {_} hf {_ _ _ _ _} h => Func.dceP_spec hf h) ]

/-- The legacy mid-end pipeline preserves well-formedness across every pass. -/
theorem Func.opt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.opt f).Wf :=
  FuncPass.runList_wf (optPasses as rs) hf

/-- The legacy mid-end pipeline refines function contracts across every pass. -/
theorem Func.opt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.opt f) xs m Q X :=
  FuncPass.runList_spec (optPasses as rs) hf h

/-- `Func.simplifyGroupFast` preserves well-formedness. -/
theorem Func.simplifyGroupFast_wf {as rs : List Ty} (f : Func as rs) :
    (Func.simplifyGroupFast f).Wf := by
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases h : hasSimpGroup (reifyFunc f) <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> exact Func.wf_of_denote _ rfl

/-- `Func.simplifyGroupFast` refines function contracts. -/
theorem Func.simplifyGroupFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.simplifyGroupFast f) xs m Q X := by
  have hsp := Func.renorm_spec hf h
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases hc : hasSimpGroup (reifyFunc f) <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact SgpImpl.simplifyGroupPlanFlat_spec (reifyFunc f)
      (PassFlatKit.reifyFunc_wfCheck hf) xs m Q X hsp
  · exact hsp

/-- `Func.peelFastWith` preserves well-formedness. -/
theorem Func.peelFastWith_wf (budget maxSize : Nat) {as rs : List Ty} (f : Func as rs) :
    (Func.peelFastWith budget maxSize f).Wf := by
  rw [Func.peelFastWith_eq budget maxSize]
  dsimp only
  by_cases h : (0 < tflatLoops (reifyFunc f) && tflatLoops (reifyFunc f) ≤ 1 &&
      tflatSize (reifyFunc f) ≤ maxSize) = true <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> exact Func.wf_of_denote _ rfl

/-- `Func.peelFastWith` refines function contracts. -/
theorem Func.peelFastWith_spec (budget maxSize : Nat) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.peelFastWith budget maxSize f) xs m Q X := by
  have hsp := Func.renorm_spec hf h
  rw [Func.peelFastWith_eq budget maxSize]
  dsimp only
  by_cases hc : (0 < tflatLoops (reifyFunc f) && tflatLoops (reifyFunc f) ≤ 1 &&
      tflatSize (reifyFunc f) ≤ maxSize) = true <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact Peel.peelFlat_spec (reifyFunc f) budget (PassFlatKit.reifyFunc_wfCheck hf) hsp
  · exact hsp

/-- `Func.peelFast` preserves well-formedness. -/
theorem Func.peelFast_wf {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) :
    (Func.peelFast f budget).Wf := by
  rw [Func.peelFast_def f budget]
  exact Func.peelFastWith_wf budget 40 f

/-- `Func.peelFast` refines function contracts. -/
theorem Func.peelFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} (budget : Nat := 24)
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.peelFast f budget) xs m Q X := by
  rw [Func.peelFast_def f budget]
  exact Func.peelFastWith_spec budget 40 hf h

theorem tupValBeq_eq_true_iff : {ts : List Ty} → (a b : Tup Val ts) →
    tupValBeq a b = true ↔ a = b
  | [], (), () => ⟨fun _ => rfl, fun _ => rfl⟩
  | t :: _, (a, as), (b, bs) => by
    dsimp only [tupValBeq]
    rw [Bool.and_eq_true, tupValBeq_eq_true_iff as bs]
    cases h : Val.decEq t a b with
    | isTrue hab =>
      subst hab; simp
    | isFalse hne =>
      simp [hne]

theorem vals_tupOfImm : {ts : List Ty} → (cs : Tup Val ts) → vals (tupOfImm (V := Val) cs) = cs
  | [], () => rfl
  | _ :: _, (c, cs) => congrArg (c, ·) (vals_tupOfImm cs)

theorem tupImm?_eq_some_vals : {ts : List Ty} → {vs : Tup (Arg Val) ts} → {cs : Tup Val ts} →
    tupImm? vs = some cs → vals vs = cs
  | [], (), (), _ => rfl
  | _ :: _, (.var _, _), _, h => by cases h
  | _ :: _, (.imm c, rest), (c', cs'), h => by
    dsimp only [tupImm?] at h
    cases hr : tupImm? rest with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg (c, ·) (tupImm?_eq_some_vals hr)

private abbrev ctxTypes_length_eq {α : Type} {f : α → Type}
    {Γ : List α} {vs : List ((a : α) × f a)} (h : CtxTypes Γ vs) : Γ.length = vs.length :=
  PassFlatKit.ctxTypes_len_eq h

private theorem checkArgs_retIdxs_gen :
    (ts suf : List Ty) → checkArgs (pushTypes ts suf) (retIdxs ts) = true
  | [], _ => rfl
  | t :: ts, suf => by
    dsimp only [retIdxs, checkArgs]
    rw [Bool.and_eq_true]
    refine ⟨checkArg_eq_true_iff.mpr ?_, checkArgs_retIdxs_gen ts (t :: suf)⟩
    dsimp only [pushTypes]
    rw [PassFlatKit.pushTypes_eq_append ts (t :: suf)]
    have hlen : (pushTypes ts [] : List Ty).length = ts.length := by
      simpa using PassFlatKit.pushTypes_length ts []
    rw [← hlen]
    exact PassFlatKit.listGet?_append_right (pushTypes ts []) 0

private theorem denoteArgs_retIdxs_gen {V : Ty → Type} :
    {ts : List Ty} → (xs : Tup V ts) → (suf : List ((u : Ty) × V u)) →
    denoteArgs (pushTup xs suf) (retIdxs ts) = some (toArgTup xs)
  | [], (), _ => rfl
  | t :: ts, (x, xs), suf => by
    dsimp only [pushTup, retIdxs, denoteArgs, toArgTup]
    have hhead : denoteArg (pushTup xs (⟨t, x⟩ :: suf)) (.var ts.length) = some (.var x) := by
      dsimp only [denoteArg, lookupV]
      have hpt : pushTup xs (⟨t, x⟩ :: suf) = pushTup xs [] ++ ⟨t, x⟩ :: suf :=
        PassFlatKit.pushTup_append xs [] (⟨t, x⟩ :: suf)
      have hlen : (pushTup xs []).length = ts.length := by
        rw [pushTup_length]; simp
      have hget : listGet? (pushTup xs (⟨t, x⟩ :: suf)) ts.length = some ⟨t, x⟩ := by
        rw [hpt, ← hlen]
        exact PassFlatKit.listGet?_append_right (pushTup xs []) 0
      rw [hget]; dsimp only
      rw [PassFlatKit.castTy_self]
    rw [hhead, denoteArgs_retIdxs_gen xs (⟨t, x⟩ :: suf)]

private theorem checkArgs_tupOfImm (Γ : List Ty) :
    {ts : List Ty} → (cs : Tup Val ts) → checkArgs Γ (tupOfImm cs) = true
  | [], () => rfl
  | _ :: _, (_, cs) => checkArgs_tupOfImm Γ cs

private theorem denoteArgs_tupOfImm {V : Ty → Type} (vs : List ((u : Ty) × V u)) :
    {ts : List Ty} → (cs : Tup Val ts) → denoteArgs vs (tupOfImm cs) = some (tupOfImm cs)
  | [], () => rfl
  | _ :: _, (c, cs) => by
    dsimp only [tupOfImm, denoteArgs, denoteArg]
    rw [denoteArgs_tupOfImm vs cs]

private theorem tupImm?_denoteArgs {V : Ty → Type} {vs : List ((u : Ty) × V u)} :
    {ts : List Ty} → {a : Tup (Arg K) ts} → {a' : Tup (Arg V) ts} →
    denoteArgs vs a = some a' → tupImm? a' = tupImm? a
  | [], (), (), _ => rfl
  | _ :: _, (.var _, _), (_, _), h => by
    dsimp only [denoteArgs, denoteArg] at h
    cases hl : lookupV vs _ _ with
    | none => rw [hl] at h; cases h
    | some v =>
      rw [hl] at h; dsimp only at h
      cases hr : denoteArgs vs _ with
      | none => rw [hr] at h; cases h
      | some r => rw [hr] at h; injection h with h; injection h with h1 _; subst h1; rfl
  | _ :: _, (.imm c, rest), (_, _), h => by
    dsimp only [denoteArgs, denoteArg] at h
    cases hr : denoteArgs vs rest with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h; injection h with h; injection h with h1 h2; subst h1; subst h2
      dsimp only [tupImm?]
      rw [tupImm?_denoteArgs hr]

private theorem listGet?_constRetSig_lt {rs : List Ty} :
    (consts : List (Tup Val rs)) → (suf : List (List Ty)) → {i : Nat} →
    i < consts.length →
    listGet? (pushTypes (constRetSig consts) suf) i = some []
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: cs, suf, i, h => by
    rw [constRetSig, List.map_cons, pushTypes,
      PassFlatKit.pushTypes_eq_append (cs.map fun _ => []) ([] :: suf)]
    have hlen :
        (pushTypes (cs.map fun _ => ([] : List Ty)) [] : List (List Ty)).length = cs.length := by
      simpa using PassFlatKit.pushTypes_length (cs.map fun _ => ([] : List Ty)) []
    by_cases hi : i < cs.length
    · rw [PassFlatKit.listGet?_append_left (by omega)]
      have ih := listGet?_constRetSig_lt cs ([] :: suf) hi
      rw [constRetSig, PassFlatKit.pushTypes_eq_append (cs.map fun _ => []) ([] :: suf),
        PassFlatKit.listGet?_append_left (by omega)] at ih
      exact ih
    · have heq : i = (pushTypes (cs.map fun _ => ([] : List Ty)) [] : List (List Ty)).length := by
        simp only [List.length_cons] at h; omega
      rw [heq]
      exact PassFlatKit.listGet?_append_right _ 0

private theorem findConstOffset_lt {rs : List Ty} :
    (consts : List (Tup Val rs)) → {v : Tup Val rs} → {off : Nat} →
    findConstOffset consts v = some off → off < consts.length
  | [], _, _, h => by cases h
  | c :: cs, v, off, h => by
    dsimp only [findConstOffset] at h
    cases hbeq : tupValBeq c v with
    | true =>
      rw [hbeq] at h; injection h with h; subst h; simp
    | false =>
      rw [hbeq] at h
      exact Nat.lt_trans (findConstOffset_lt cs h) (Nat.lt_succ_self _)

private theorem wfCheck_mkConstRetTBlocks {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    (exitIdx : Nat) (hex : listGet? Δ exitIdx = some rs) :
    (consts : List (Tup Val rs)) →
    (mkConstRetTBlocks exitIdx consts).wfCheck Γ Δ = true
  | [] => rfl
  | c :: cs => by
    dsimp only [mkConstRetTBlocks, TBlocks.wfCheck, TFlat.wfCheck]
    simp only [Bool.and_eq_true]
    exact ⟨⟨checkJump_eq_true_iff.mpr hex, checkArgs_tupOfImm Γ c⟩,
      wfCheck_mkConstRetTBlocks exitIdx hex cs⟩

mutual
private theorem wfCheck_mergeRetsAux {rs : List Ty} (consts : List (Tup Val rs)) :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ Δ' : List (List Ty)} → (baseIdx : Nat) →
    tf.wfCheck Γ Δ = true →
    listGet? Δ' (baseIdx + consts.length) = some rs →
    (∀ off, off < consts.length → listGet? Δ' (baseIdx + off) = some []) →
    (∀ i us, i < Δ.length → listGet? Δ i = some us → listGet? Δ' i = some us) →
    (tf.mergeRetsAux baseIdx consts).wfCheck Γ Δ' = true
  | .roAddr _ k, _, _, _, _, hwf, hex, hcs, hpre
  | .fnAddr _ k, _, _, _, _, hwf, hex, hcs, hpre =>
    wfCheck_mergeRetsAux consts k _ hwf hex hcs hpre
  | .let_ _ k, _, _, _, _, hwf, hex, hcs, hpre | .load _ _ k, _, _, _, _, hwf, hex, hcs, hpre
  | .store _ _ k, _, _, _, _, hwf, hex, hcs, hpre
  | .call _ _ _ k _, _, _, _, _, hwf, hex, hcs, hpre
  | .callTable _ _ _ _ k, _, _, _, _, hwf, hex, hcs, hpre
  | .callInd _ _ _ k, _, _, _, _, hwf, hex, hcs, hpre => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_mergeRetsAux consts k _ hwf.2 hex hcs hpre⟩
  | .stackalloc _ _ _ _ k, _, _, _, _, hwf, hex, hcs, hpre => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_mergeRetsAux consts k _ hwf.2 hex hcs hpre⟩
  | .jnz _ t e, _, _, _, _, hwf, hex, hcs, hpre => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_mergeRetsAux consts t _ hwf.1.2 hex hcs hpre⟩,
      wfCheck_mergeRetsAux consts e _ hwf.2 hex hcs hpre⟩
  | .jump (ts := ts) j args, _, _, _, _, hwf, _, _, hpre => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    have hget := checkJump_eq_true_iff.mp hwf.1
    exact ⟨checkJump_eq_true_iff.mpr (hpre j ts (PassFlatKit.listGet?_lt_length hget) hget), hwf.2⟩
  | .ret vs, _, _, _, baseIdx, hwf, hex, hcs, _ => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    cases hv : tupImm? vs with
    | none =>
      dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
      exact ⟨checkJump_eq_true_iff.mpr hex, hwf⟩
    | some v =>
      dsimp only
      cases hoff : findConstOffset consts v with
      | none =>
        dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true]
        exact ⟨checkJump_eq_true_iff.mpr hex, hwf⟩
      | some off =>
        dsimp only [TFlat.wfCheck, checkArgs]; simp only [Bool.and_true]
        exact checkJump_eq_true_iff.mpr (hcs off (findConstOffset_lt consts hoff))
  | .exit _ _, _, _, _, _, hwf, _, _, _ => hwf
  | .hlt, _, _, _, _, hwf, _, _, _ => hwf
  | .group (sig := sig) bodies k, Γ, Δ, Δ', baseIdx, hwf, hex, hcs, hpre => by
    dsimp only [TFlat.wfCheck, TFlat.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    have hps : (pushTypes sig [] : List (List Ty)).length = sig.length := by
      simpa using PassFlatKit.pushTypes_length sig []
    have hex' : listGet? (pushTypes sig Δ') ((baseIdx + sig.length) + consts.length) = some rs := by
      rw [PassFlatKit.pushTypes_eq_append sig Δ', ← hps,
        show (baseIdx + (pushTypes sig [] : List (List Ty)).length) + consts.length =
          (pushTypes sig [] : List (List Ty)).length + (baseIdx + consts.length) by omega]
      exact (PassFlatKit.listGet?_append_right _ (baseIdx + consts.length)).trans hex
    have hcs' : ∀ off, off < consts.length →
        listGet? (pushTypes sig Δ') ((baseIdx + sig.length) + off) = some [] := by
      intro off hoff
      rw [PassFlatKit.pushTypes_eq_append sig Δ', ← hps,
        show (baseIdx + (pushTypes sig [] : List (List Ty)).length) + off =
          (pushTypes sig [] : List (List Ty)).length + (baseIdx + off) by omega]
      exact (PassFlatKit.listGet?_append_right _ (baseIdx + off)).trans (hcs off hoff)
    have hpre' : ∀ i us, i < (pushTypes sig Δ).length →
        listGet? (pushTypes sig Δ) i = some us → listGet? (pushTypes sig Δ') i = some us := by
      intro i us hlt hget
      rw [PassFlatKit.pushTypes_eq_append sig Δ] at hlt hget
      rw [PassFlatKit.pushTypes_eq_append sig Δ']
      by_cases hi : i < sig.length
      · have hir : i < (pushTypes sig [] : List (List Ty)).length := by omega
        rw [PassFlatKit.listGet?_append_left hir] at hget ⊢; exact hget
      · have hlen : (pushTypes sig [] : List (List Ty)).length ≤ i := by omega
        have hi_eq : i = (pushTypes sig [] : List (List Ty)).length +
            (i - (pushTypes sig [] : List (List Ty)).length) := by omega
        rw [hi_eq, PassFlatKit.listGet?_append_right] at hget ⊢
        exact hpre _ us (by rw [List.length_append] at hlt; omega) hget
    exact ⟨wfCheckB_mergeRetsAux consts bodies (baseIdx + sig.length) hwf.1 hex' hcs' hpre',
      wfCheck_mergeRetsAux consts k (baseIdx + sig.length) hwf.2 hex' hcs' hpre'⟩

private theorem wfCheckB_mergeRetsAux {rs : List Ty} (consts : List (Tup Val rs)) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Γ : List Ty} → {Δ Δ' : List (List Ty)} → (baseIdx : Nat) →
    tb.wfCheck Γ Δ = true →
    listGet? Δ' (baseIdx + consts.length) = some rs →
    (∀ off, off < consts.length → listGet? Δ' (baseIdx + off) = some []) →
    (∀ i us, i < Δ.length → listGet? Δ i = some us → listGet? Δ' i = some us) →
    (tb.mergeRetsAux baseIdx consts).wfCheck Γ Δ' = true
  | _, .nil, _, _, _, _, hwf, _, _, _ => hwf
  | _, .cons b bs, _, _, _, baseIdx, hwf, hex, hcs, hpre => by
    dsimp only [TBlocks.wfCheck, TBlocks.mergeRetsAux] at hwf ⊢
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨wfCheck_mergeRetsAux consts b baseIdx hwf.1 hex hcs hpre,
      wfCheckB_mergeRetsAux consts bs baseIdx hwf.2 hex hcs hpre⟩
end

/-- `TFlat.mergeRets` preserves `wfCheck`. -/
theorem TFlat.wfCheck_mergeRets {rs : List Ty} {Γ : List Ty} {tf : TFlat rs}
    (hwf : tf.wfCheck Γ [] = true) :
    tf.mergeRets.wfCheck Γ [] = true := by
  dsimp only [TFlat.mergeRets]
  by_cases hc : tflatRets tf ≥ 2
  · simp only [hc, ↓reduceIte, TFlat.wfCheck, TBlocks.wfCheck, Bool.and_eq_true]
    let consts := sharedRetConsts tf
    have hex : listGet? (pushTypes (rs :: constRetSig consts) []) consts.length = some rs := by
      dsimp only [pushTypes]
      rw [PassFlatKit.pushTypes_eq_append (constRetSig consts) [rs]]
      have hlen : (pushTypes (constRetSig consts) [] : List (List Ty)).length = consts.length := by
        simpa [consts, constRetSig] using PassFlatKit.pushTypes_length (constRetSig consts) []
      rw [← hlen]
      exact PassFlatKit.listGet?_append_right _ 0
    have hcs : ∀ off, off < consts.length →
        listGet? (pushTypes (rs :: constRetSig consts) []) off = some [] := by
      intro off hoff
      exact listGet?_constRetSig_lt consts [rs] hoff
    refine ⟨⟨?_, wfCheck_mkConstRetTBlocks consts.length hex consts⟩,
      wfCheck_mergeRetsAux consts tf 0 hwf (by simpa using hex) (by simpa using hcs)
        (fun _ _ h => absurd h (Nat.not_lt_zero _))⟩
    exact checkArgs_retIdxs_gen rs Γ
  · simp only [hc, ↓reduceIte]; exact hwf

private theorem mkConstRetTBlocks_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (exitIdx : Nat) (vs0 : List ((t : Ty) × Val t))
    (hexit : ∀ vs m, Q vs m → exit_lbl vs m) :
    (consts : List (Tup Val rs)) → (cLbls : Tup Cont (constRetSig consts)) →
    (suf : List ((ts : List Ty) × Cont ts)) →
    lookupL (pushTup cLbls suf) rs exitIdx = some exit_lbl →
    Closed Γ Q X (denoteB Val Cont (mkConstRetTBlocks exitIdx consts) vs0 (pushTup cLbls suf))
      cLbls →
    ∀ v off, findConstOffset consts v = some off →
      ∃ cl : Cont [], lookupL (pushTup cLbls suf) [] off = some cl ∧ ∀ m, Q v m → cl () m
  | [], (), _, _, _, _, _, h => by cases h
  | c :: cs, (l, ls_c), suf, hlookExit, hClosed, v, off, hoff => by
    dsimp only [findConstOffset] at hoff
    cases hbeq : tupValBeq c v with
    | true =>
      rw [hbeq] at hoff; injection hoff with hoff; subst hoff
      have hcv : c = v := (tupValBeq_eq_true_iff c v).mp hbeq
      subst hcv
      refine ⟨l, ?_, fun m hq => ?_⟩
      · dsimp only [lookupL]
        have hpt : pushTup (as := constRetSig (c :: cs)) (l, ls_c) suf =
            pushTup ls_c (⟨[], l⟩ :: suf) := rfl
        rw [hpt, PassFlatKit.pushTup_eq_append ls_c (⟨[], l⟩ :: suf)]
        have hlen : (pushTup ls_c []).length = cs.length := by
          rw [pushTup_length]; simp
        rw [← hlen, ← Nat.add_zero (pushTup ls_c []).length, PassFlatKit.listGet?_append_right]
        exact PassFlatKit.castListTy_self [] l
      · have h1 := hClosed.1 () m
        dsimp only [mkConstRetTBlocks, denoteB, denote] at h1
        change wp Γ Q X
          (denote Val Cont (.jump exitIdx (tupOfImm c)) vs0 (pushTup ls_c (⟨[], l⟩ :: suf))) m →
          l () m at h1
        dsimp only [denote] at h1
        change lookupL (pushTup ls_c (⟨[], l⟩ :: suf)) rs exitIdx = some exit_lbl at hlookExit
        rw [hlookExit, denoteArgs_tupOfImm] at h1
        change exit_lbl (vals (tupOfImm c)) m → l () m at h1
        rw [vals_tupOfImm] at h1
        exact h1 (hexit c m hq)
    | false =>
      rw [hbeq] at hoff
      exact mkConstRetTBlocks_wp exitIdx vs0 hexit cs ls_c (⟨[], l⟩ :: suf) hlookExit hClosed.2
        v off hoff

mutual
private theorem mergeRetsAux_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (consts : List (Tup Val rs))
    (hexitQ : ∀ vs m, Q vs m → exit_lbl vs m) :
    (tf : TFlat rs) → {G : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    (baseIdx : Nat) →
    CtxTypes G vs → CtxTypes Δ ls → tf.wfCheck G Δ = true →
    lookupL ls' rs (baseIdx + consts.length) = some exit_lbl →
    (∀ v off, findConstOffset consts v = some off →
      ∃ cl : Cont [], lookupL ls' [] (baseIdx + off) = some cl ∧ ∀ m, Q v m → cl () m) →
    (∀ (ts : List Ty) i, i < Δ.length → lookupL ls' ts i = lookupL ls ts i) →
    ∀ m, wp Γ Q X (denote Val Cont tf vs ls) m →
      wp Γ Q X (denote Val Cont (tf.mergeRetsAux baseIdx consts) vs ls') m
  | .let_ op k, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf.1)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [ha] at h ⊢; dsimp only [wp] at h ⊢
    exact Op.wp_mono (fun xs =>
      mergeRetsAux_wp consts hexitQ k baseIdx (CtxTypes.push xs hG) hΔ hwf.2 hex hc hpre m) h
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .load t a k, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hG hwf.1)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [ha] at h ⊢; dsimp only [wp] at h ⊢
    rcases h with ⟨v, hv, hk⟩
    exact ⟨v, hv, mergeRetsAux_wp consts hexitQ k baseIdx (.cons hG) hΔ hwf.2 hex hc hpre m hk⟩
  | .store v a k, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hG hwf.1.1)
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hG hwf.1.2)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [hv, ha] at h ⊢; dsimp only [wp] at h ⊢
    exact ⟨h.1, mergeRetsAux_wp consts hexitQ k baseIdx hG hΔ hwf.2 hex hc hpre _ h.2⟩
  | .call f bs args k _, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf.1)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [ha] at h ⊢; dsimp only [wp] at h ⊢
    rcases h with ⟨P, E, hG', hP, hE⟩
    exact ⟨P, E, hG', fun r m' hr =>
      mergeRetsAux_wp consts hexitQ k baseIdx (CtxTypes.push r hG) hΔ hwf.2 hex hc hpre m'
        (hP r m' hr), hE⟩
  | .callTable tbl bs idx args k, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨idx', hi⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hG hwf.1.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf.1.2)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [hi, ha] at h ⊢; dsimp only [wp] at h ⊢
    rcases h with ⟨f, hf, P, E, hG', hP, hE⟩
    exact ⟨f, hf, P, E, hG', fun r m' hr =>
      mergeRetsAux_wp consts hexitQ k baseIdx (CtxTypes.push r hG) hΔ hwf.2 hex hc hpre m'
        (hP r m' hr), hE⟩
  | .callInd fn _ args _, _, _, vs, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [denote] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .stackalloc size align ts body k, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre,
      m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [TFlat.mergeRetsAux, denote, wp] at h ⊢
    refine ⟨h.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₀ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ Q X (denote Val Cont k (pushTup res vs) ls) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          mergeRetsAux_wp consts hexitQ k baseIdx (CtxTypes.push res hG) hΔ hwf.2
            hex hc hpre m' hkr⟩
    exact h.2 p bs hal hlen m_all hm done hdone₀
  | .jnz cond t e, _, _, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hG hwf.1.1)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [hc'] at h ⊢; dsimp only [wp] at h ⊢
    exact ⟨fun ht => mergeRetsAux_wp consts hexitQ t baseIdx hG hΔ hwf.1.2 hex hc hpre m (h.1 ht),
           fun he => mergeRetsAux_wp consts hexitQ e baseIdx hG hΔ hwf.2 hex hc hpre m (h.2 he)⟩
  | .jump (ts := ts) j args, _, _, vs, ls, ls', _, hG, hΔ, hwf, _, _, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hwf.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf.2)
    have hlt := PassFlatKit.listGet?_lt_length (checkJump_eq_true_iff.mp hwf.1)
    have hl' : lookupL ls' ts j = some j' := (hpre ts j hlt).trans hj
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢
    rw [hj] at h; rw [hl', ha]; rw [ha] at h; exact h
  | .ret vs', _, _, vs, ls, ls', baseIdx, hG, _, hwf, hex, hc, _, m, h => by
    obtain ⟨vs'', hv⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf)
    dsimp only [denote] at h; rw [hv] at h; dsimp only [wp] at h
    dsimp only [TFlat.mergeRetsAux]
    cases hti : tupImm? vs' with
    | none =>
      dsimp only [denote]; rw [hex, hv]; exact hexitQ (vals vs'') m h
    | some v =>
      dsimp only
      cases hoff : findConstOffset consts v with
      | none =>
        dsimp only [denote]; rw [hex, hv]; exact hexitQ (vals vs'') m h
      | some off =>
        obtain ⟨cl, hcl, hwp⟩ := hc v off hoff
        have hti'' : tupImm? vs'' = some v := (tupImm?_denoteArgs hv).trans hti
        have hveq : vals vs'' = v := tupImm?_eq_some_vals hti''
        dsimp only [denote]; rw [hcl, denoteArgs]; dsimp only [wp]
        exact hwp m (hveq ▸ h)
  | .exit f args, _, _, vs, _, _, _, hG, _, hwf, _, _, _, _, h => by
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hG hwf)
    dsimp only [TFlat.mergeRetsAux, denote] at h ⊢; rw [ha] at h ⊢; exact h
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .group (sig := sig) bodies k, G, Δ, vs, ls, ls', baseIdx, hG, hΔ, hwf, hex, hc, hpre, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [TFlat.mergeRetsAux, denote, wp] at h ⊢
    intro Js hClosed
    have hplen : (pushTup Js []).length = sig.length := by rw [pushTup_length]; simp
    have hshift : ∀ {us : List Ty} (idx : Nat),
        lookupL (pushTup Js ls') us (baseIdx + sig.length + idx) =
          lookupL ls' us (baseIdx + idx) := by
      intro us idx
      dsimp only [lookupL]
      rw [PassFlatKit.pushTup_eq_append Js ls',
        show baseIdx + sig.length + idx = (pushTup Js []).length + (baseIdx + idx) by omega,
        PassFlatKit.listGet?_append_right]
    have hex' :
        lookupL (pushTup Js ls') rs ((baseIdx + sig.length) + consts.length) = some exit_lbl := by
      rw [hshift]; exact hex
    have hc' : ∀ v off, findConstOffset consts v = some off →
        ∃ cl : Cont [], lookupL (pushTup Js ls') [] ((baseIdx + sig.length) + off) = some cl ∧
          ∀ m, Q v m → cl () m := fun v off hoff => by
      obtain ⟨cl, hcl, hclQ⟩ := hc v off hoff
      exact ⟨cl, (hshift off).trans hcl, hclQ⟩
    have hpre' : ∀ ts i, i < (pushTypes sig Δ).length →
        lookupL (pushTup Js ls') ts i = lookupL (pushTup Js ls) ts i := by
      intro ts i hi
      have hdl : (pushTypes sig Δ).length = sig.length + Δ.length := by
        simpa using PassFlatKit.pushTypes_length sig Δ
      dsimp only [lookupL]
      rw [PassFlatKit.pushTup_eq_append Js ls', PassFlatKit.pushTup_eq_append Js ls]
      by_cases his : i < sig.length
      · have hir : i < (pushTup Js []).length := by omega
        rw [PassFlatKit.listGet?_append_left hir, PassFlatKit.listGet?_append_left hir]
      · have hieq : i = (pushTup Js []).length + (i - sig.length) := by omega
        rw [hieq, PassFlatKit.listGet?_append_right, PassFlatKit.listGet?_append_right]
        exact hpre ts (i - sig.length) (by omega)
    refine mergeRetsAux_wp consts hexitQ k (baseIdx + sig.length) hG (CtxTypes.push Js hΔ) hwf.2
      hex' hc' hpre' m (h Js ?_)
    rw [closed_iff] at hClosed ⊢
    intro ts i xs m' hb
    rw [PassFlatKit.denoteB_get_eq] at hb
    have hClosed' := hClosed i xs m'
    rw [PassFlatKit.denoteB_get_eq] at hClosed'
    exact hClosed' (mergeRetsB_wp consts hexitQ bodies (baseIdx + sig.length) i hG
      (CtxTypes.push Js hΔ) hwf.1 hex' hc' hpre' xs m' hb)

private theorem mergeRetsB_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (consts : List (Tup Val rs))
    (hexitQ : ∀ vs m, Q vs m → exit_lbl vs m) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → {G : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    (baseIdx : Nat) → {ts : List Ty} → (i : Member ts sig) →
    CtxTypes G vs → CtxTypes Δ ls → tb.wfCheck G Δ = true →
    lookupL ls' rs (baseIdx + consts.length) = some exit_lbl →
    (∀ v off, findConstOffset consts v = some off →
      ∃ cl : Cont [], lookupL ls' [] (baseIdx + off) = some cl ∧ ∀ m, Q v m → cl () m) →
    (∀ (us : List Ty) j, j < Δ.length → lookupL ls' us j = lookupL ls us j) →
    ∀ (xs : Tup Val ts) m,
      wp Γ Q X (denote Val Cont (PassFlatKit.tblocksGet tb i) (pushTup xs vs) ls) m →
      wp Γ Q X (denote Val Cont (PassFlatKit.tblocksGet (tb.mergeRetsAux baseIdx consts) i)
        (pushTup xs vs) ls') m
  | _, .cons b _, _, _, _, _, _, baseIdx, _, .here, hG, hΔ, hwf, hex, hc, hpre, xs, m, h => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact mergeRetsAux_wp consts hexitQ b baseIdx (CtxTypes.push xs hG) hΔ hwf.1 hex hc hpre m h
  | _, .cons _ bs, _, _, _, _, _, baseIdx, _, .there i, hG, hΔ, hwf, hex, hc, hpre, xs, m, h => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    exact mergeRetsB_wp consts hexitQ bs baseIdx i hG hΔ hwf.2 hex hc hpre xs m h
end

/-- `Func.mergeRets` preserves well-formedness. -/
theorem Func.mergeRets_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.mergeRets f).Wf := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · exact Func.wf_of_denote _ rfl
  · exact hf

/-- `Func.mergeRets` refines function contracts. -/
theorem Func.mergeRets_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.mergeRets f) xs m Q X := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · have hwf := PassFlatKit.reifyFunc_wfCheck hf
    have hren : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
      Func.renorm_spec hf h
    dsimp only [Func.spec, Func.wp, denoteFunc, TFlat.mergeRets] at hren ⊢
    simp only [hc, ↓reduceIte]
    dsimp only [denote, wp]
    intro (exit_lbl, cLbls) hClosed
    dsimp only [Closed] at hClosed
    let consts := sharedRetConsts (reifyFunc f)
    have hlookExit :
        lookupL (pushTup cLbls [⟨rs, exit_lbl⟩]) rs (0 + consts.length) = some exit_lbl := by
      dsimp only [lookupL]
      rw [PassFlatKit.pushTup_eq_append cLbls [⟨rs, exit_lbl⟩]]
      have hlen : (pushTup cLbls []).length = consts.length := by
        rw [pushTup_length]; simp [consts, constRetSig]
      rw [Nat.zero_add, ← hlen, ← Nat.add_zero (pushTup cLbls []).length,
        PassFlatKit.listGet?_append_right]
      exact PassFlatKit.castListTy_self rs exit_lbl
    have hexitQ : ∀ vs m', Q vs m' → exit_lbl vs m' := by
      intro vs m' hq
      have h1 := hClosed.1 vs m'
      dsimp only [denote, pushTup] at h1
      rw [denoteArgs_retIdxs_gen] at h1
      change Q (vals (toArgTup vs)) m' → exit_lbl vs m' at h1
      rw [toArgTup_vals] at h1
      exact h1 hq
    have hconsts := mkConstRetTBlocks_wp consts.length (pushTup xs []) hexitQ consts cLbls
      [⟨rs, exit_lbl⟩] (by simpa using hlookExit) hClosed.2
    exact mergeRetsAux_wp consts hexitQ (reifyFunc f) 0 (CtxTypes.push xs .nil) .nil hwf
      hlookExit (fun v off hoff => by simpa using hconsts v off hoff)
      (fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)) m hren
  · exact h

private def earlyCorePasses (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.canon Func.canon_wf Func.canon_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.gvn Func.gvn_wf Func.gvn_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec ]

/-- `Func.earlyCore` preserves well-formedness. -/
theorem Func.earlyCore_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.earlyCore f).Wf := by
  rw [Func.earlyCore_eq]
  exact FuncPass.runList_wf (earlyCorePasses as rs) hf

/-- `Func.earlyCore` refines function contracts. -/
theorem Func.earlyCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyCore f) xs m Q X := by
  rw [Func.earlyCore_eq]
  exact FuncPass.runList_spec (earlyCorePasses as rs) hf h

private def fpDcePCfg {as rs : List Ty} (cfg : OptConfig) : FuncPass as rs where
  run f :=
    if cfg.dceP then
      let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f) then 0 else cfg.dcePRounds
      Func.dceP f rds
    else f
  wf hf := by
    cases cfg.dceP
    · exact hf
    · exact Func.dceP_wf hf _
  spec := fun {_} hf {_ _ _ _ _} hs => by
    cases cfg.dceP
    · exact hs
    · exact Func.dceP_spec hf hs _

private def fpRenorm {as rs : List Ty} : FuncPass as rs where
  run := Func.renorm
  wf _ := Func.renorm_wf _
  spec := fun {_} hf {_ _ _ _ _} hs => Func.renorm_spec hf hs

private def earlyOptPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.earlyCore Func.earlyCore_wf Func.earlyCore_spec
  , FuncPass.whenPred cfg.ifOpt
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf Func.ifOpt Func.ifOpt_wf Func.ifOpt_spec)
  , FuncPass.when cfg.simplifyGroup
      (fpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_spec)
  , FuncPass.when cfg.peel
      (fpOf (Func.peelFastWith cfg.peelBudget cfg.peelMaxSize)
        (fun {_} _ => Func.peelFastWith_wf _ _ _)
        (Func.peelFastWith_spec _ _))
  , FuncPass.whenPred cfg.zeroPeel
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget })
        (Func.zeroPeelWith_wf _) (Func.zeroPeelWith_spec _))
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpDcePCfg cfg
  , fpRenorm ]

/-- Config-parameterized pre-`Legal` mid-end (`Func.earlyOptWith`) preserves well-formedness. -/
theorem Func.earlyOptWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.earlyOptWith cfg f).Wf := by
  rw [Func.earlyOptWith_eq]
  cases !cfg.enableEarly <;> exact Func.renorm_wf _

/-- Config-parameterized pre-`Legal` mid-end (`Func.earlyOptWith`) refines function contracts. -/
theorem Func.earlyOptWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyOptWith cfg f) xs m Q X := by
  rw [Func.earlyOptWith_eq]
  by_cases he : cfg.enableEarly = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact FuncPass.runList_spec (earlyOptPasses cfg as rs) hf h
  · simp only [he, Bool.not_false, ↓reduceIte]
    exact Func.renorm_spec hf h

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) preserves well-formedness. -/
theorem Func.earlyOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.earlyOpt f).Wf := by
  rw [Func.earlyOpt_eq]
  exact Func.earlyOptWith_wf {} hf

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) refines function contracts across every pass. -/
theorem Func.earlyOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyOpt f) xs m Q X := by
  rw [Func.earlyOpt_eq]
  exact Func.earlyOptWith_spec {} hf h

private def lateCorePrePasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.canon Func.canon_wf Func.canon_spec
  , FuncPass.when cfg.divConst (fpOf Func.divConst Func.divConst_wf Func.divConst_spec)
  , fpOf Func.copy Func.copy_wf Func.copy_spec ]

/-- `Func.lateCorePreWith` preserves well-formedness. -/
theorem Func.lateCorePreWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePreWith cfg f).Wf := by
  rw [Func.lateCorePreWith_eq]
  exact FuncPass.runList_wf (lateCorePrePasses cfg as rs) hf

/-- `Func.lateCorePreWith` refines function contracts. -/
theorem Func.lateCorePreWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePreWith cfg f) xs m Q X := by
  rw [Func.lateCorePreWith_eq]
  exact FuncPass.runList_spec (lateCorePrePasses cfg as rs) hf h

/-- `Func.lateCorePre` preserves well-formedness. -/
theorem Func.lateCorePre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePre f).Wf := by
  rw [Func.lateCorePre_def]
  exact Func.lateCorePreWith_wf {} hf

/-- `Func.lateCorePre` refines function contracts. -/
theorem Func.lateCorePre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePre f) xs m Q X := by
  rw [Func.lateCorePre_def]
  exact Func.lateCorePreWith_spec {} hf h

private def lateCorePostPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.memLoad (fpOf Func.memLoad Func.memLoad_wf Func.memLoad_spec)
  , FuncPass.when cfg.loadGather
      (fpOf Func.loadGather (fun {_} _ => Func.loadGather_wf _) Func.loadGather_spec)
  , FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec)
  , FuncPass.when cfg.assumeBits (fpOf Func.assumeBits Func.assumeBits_wf Func.assumeBits_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec ]

/-- `Func.lateCorePostWith` preserves well-formedness. -/
theorem Func.lateCorePostWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateCorePostWith cfg f).Wf := by
  rw [Func.lateCorePostWith_eq]
  exact FuncPass.runList_wf (lateCorePostPasses cfg as rs) hf

/-- `Func.lateCorePostWith` refines function contracts. -/
theorem Func.lateCorePostWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePostWith cfg f) xs m Q X := by
  rw [Func.lateCorePostWith_eq]
  exact FuncPass.runList_spec (lateCorePostPasses cfg as rs) hf h

/-- `Func.lateCorePost` preserves well-formedness. -/
theorem Func.lateCorePost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePost f).Wf := by
  rw [Func.lateCorePost_def]
  exact Func.lateCorePostWith_wf {} hf

/-- `Func.lateCorePost` refines function contracts. -/
theorem Func.lateCorePost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePost f) xs m Q X := by
  rw [Func.lateCorePost_def]
  exact Func.lateCorePostWith_spec {} hf h

/-- `Func.lateCore` preserves well-formedness. -/
theorem Func.lateCore_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCore f).Wf := by
  rw [Func.lateCore_eq, ← Func.lateCorePre_eq, ← Func.lateCorePost_eq]
  exact Func.lateCorePost_wf (Func.renorm_wf _)

/-- `Func.lateCore` refines function contracts. -/
theorem Func.lateCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCore f) xs m Q X := by
  rw [Func.lateCore_eq, ← Func.lateCorePre_eq, ← Func.lateCorePost_eq]
  exact FuncPass.runList_spec
    [ fpOf Func.lateCorePre Func.lateCorePre_wf Func.lateCorePre_spec
    , fpRenorm
    , fpOf Func.lateCorePost Func.lateCorePost_wf Func.lateCorePost_spec ] hf h

private def lateCfgPrePasses (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.ifOpt
      (fpOf Func.ifOptBits (fun hf => Func.ifOptBits_wf hf) Func.ifOptBits_spec)
  , FuncPass.when cfg.simplifyGroup
      (fpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_spec)
  , FuncPass.when cfg.assumeElim
      (fpOf Func.assumeElim (fun hf => Func.assumeElim_wf hf) Func.assumeElim_spec)
  , FuncPass.when cfg.deadLoadElim
      (fpOf Func.deadLoadElim Func.deadLoadElim_wf Func.deadLoadElim_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , FuncPass.whenPred cfg.copyWiden
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.copyWidenWith { useVec16 })
        (Func.copyWidenWith_wf _) (Func.copyWidenWith_spec _))
  , FuncPass.when cfg.addrRange
      (fpOf (Func.addrRangeOptWith foldAddrDisp)
        (Func.addrRangeOptWith_wf foldAddrDisp) (Func.addrRangeOptWith_spec foldAddrDisp))
  , FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec) ]

/-- `Func.lateCfgPreWithCfg` preserves well-formedness. -/
theorem Func.lateCfgPreWithCfg_wf (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) : (Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f).Wf := by
  rw [Func.lateCfgPreWithCfg_eq]
  exact FuncPass.runList_wf (lateCfgPrePasses cfg foldAddrDisp useVec16 as rs) hf

/-- `Func.lateCfgPreWithCfg` refines function contracts. -/
theorem Func.lateCfgPreWithCfg_spec (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f) xs m Q X := by
  rw [Func.lateCfgPreWithCfg_eq]
  exact FuncPass.runList_spec (lateCfgPrePasses cfg foldAddrDisp useVec16 as rs) hf h

/-- `Func.lateCfgPreWith` preserves well-formedness. -/
theorem Func.lateCfgPreWith_wf (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateCfgPreWith foldAddrDisp useVec16 f).Wf := by
  rw [Func.lateCfgPreWith_eq]
  exact Func.lateCfgPreWithCfg_wf {} foldAddrDisp useVec16 hf

/-- `Func.lateCfgPreWith` refines function contracts. -/
theorem Func.lateCfgPreWith_spec (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCfgPreWith foldAddrDisp useVec16 f) xs m Q X := by
  rw [Func.lateCfgPreWith_eq]
  exact Func.lateCfgPreWithCfg_spec {} foldAddrDisp useVec16 hf h

/-- `Func.lateCfgPre` preserves well-formedness. -/
theorem Func.lateCfgPre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPre f).Wf := by
  rw [Func.lateCfgPre_eq]
  exact Func.lateCfgPreWith_wf false false hf

/-- `Func.lateCfgPre` refines function contracts. -/
theorem Func.lateCfgPre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPre f) xs m Q X := by
  rw [Func.lateCfgPre_eq]
  exact Func.lateCfgPreWith_spec false false hf h

private def lateCfgPostPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.whenPred cfg.licm
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf Func.licm Func.licm_wf Func.licm_spec)
  , fpDcePCfg cfg ]

/-- `Func.lateCfgPostWith` preserves well-formedness. -/
theorem Func.lateCfgPostWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPostWith cfg f).Wf := by
  rw [Func.lateCfgPostWith_eq]
  exact FuncPass.runList_wf (lateCfgPostPasses cfg as rs) hf

/-- `Func.lateCfgPostWith` refines function contracts. -/
theorem Func.lateCfgPostWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPostWith cfg f) xs m Q X := by
  rw [Func.lateCfgPostWith_eq]
  exact FuncPass.runList_spec (lateCfgPostPasses cfg as rs) hf h

/-- `Func.lateCfgPost` preserves well-formedness. -/
theorem Func.lateCfgPost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPost f).Wf := by
  rw [Func.lateCfgPost_eq]
  exact Func.lateCfgPostWith_wf {} hf

/-- `Func.lateCfgPost` refines function contracts. -/
theorem Func.lateCfgPost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPost f) xs m Q X := by
  rw [Func.lateCfgPost_eq]
  exact Func.lateCfgPostWith_spec {} hf h

private def fpLoopRotate {as rs : List Ty} (cfg : OptConfig) : FuncPass as rs :=
  FuncPass.whenPred cfg.loopRotate
    (fun g => !cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc g))
    (fpOf Func.loopRotate Func.loopRotate_wf
      (fun {_} hf {_ _ _ _ _} h => Func.loopRotate_spec hf _ h))

/-- `Func.lateLoopRotateWith` preserves well-formedness. -/
theorem Func.lateLoopRotateWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateLoopRotateWith cfg f).Wf := by
  rw [Func.lateLoopRotateWith_eq]
  exact (fpLoopRotate cfg).wf (Func.lateCfgPostWith_wf cfg hf)

/-- `Func.lateLoopRotateWith` refines function contracts. -/
theorem Func.lateLoopRotateWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateLoopRotateWith cfg f) xs m Q X := by
  rw [Func.lateLoopRotateWith_eq]
  exact (fpLoopRotate cfg).spec (Func.lateCfgPostWith_wf cfg hf)
    (Func.lateCfgPostWith_spec cfg hf h)

/-- `Func.lateLoopRotate` preserves well-formedness. -/
theorem Func.lateLoopRotate_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateLoopRotate f).Wf := by
  rw [Func.lateLoopRotate_eq]
  exact Func.lateLoopRotateWith_wf {} hf

/-- `Func.lateLoopRotate` refines function contracts. -/
theorem Func.lateLoopRotate_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateLoopRotate f) xs m Q X := by
  rw [Func.lateLoopRotate_eq]
  exact Func.lateLoopRotateWith_spec {} hf h

/-- `Func.lateCfg` preserves well-formedness. -/
theorem Func.lateCfg_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCfg f).Wf := by
  rw [Func.lateCfg_def]
  exact Func.lateCfgPost_wf (Func.renorm_wf _)

/-- `Func.lateCfg` refines function contracts. -/
theorem Func.lateCfg_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfg f) xs m Q X := by
  rw [Func.lateCfg_def]
  exact FuncPass.runList_spec
    [ fpRenorm
    , fpOf Func.lateCfgPre Func.lateCfgPre_wf Func.lateCfgPre_spec
    , fpRenorm
    , fpOf Func.lateCfgPost Func.lateCfgPost_wf Func.lateCfgPost_spec ] hf h

private def lateTailCleanPasses (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (loops size : Nat) (hasG : Bool) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec)
  , FuncPass.when cfg.memLoad (fpOf Func.memLoad Func.memLoad_wf Func.memLoad_spec)
  , FuncPass.when (cfg.licm && (!cfg.skipLeafLoopPasses || hasG))
      (fpOf Func.licmPure Func.licmPure_wf Func.licmPure_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , FuncPass.when (cfg.pathCond && loops > 0 && size ≥ cfg.pathCondMinSize)
      (fpOf (fun g => Func.fold (Func.pathCondOptWith p34? g))
        (fun hf => Func.fold_wf (Func.pathCondOptWith_wf p34? hf))
        (fun {_} hf {_ _ _ _ _} hs => Func.fold_spec (Func.pathCondOptWith_wf p34? hf)
          (Func.pathCondOptWith_spec p34? hf hs)))
  , FuncPass.when cfg.dceP
      (fpOf (Func.dceP · (if cfg.skipLeafLoopPasses && !hasG then 0 else cfg.dcePRounds))
        (fun hf => Func.dceP_wf hf _) (fun {_} hf {_ _ _ _ _} hs => Func.dceP_spec hf hs _))
  , fpRenorm ]

/-- `Func.lateTailCleanWithCfg` preserves well-formedness. -/
theorem Func.lateTailCleanWithCfg_wf (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailCleanWithCfg cfg p34? f).Wf := by
  rw [Func.lateTailCleanWithCfg_eq]
  dsimp only
  split
  · exact Func.renorm_wf _
  · exact Func.wf_of_denote _ rfl

/-- `Func.lateTailCleanWithCfg` refines function contracts. -/
theorem Func.lateTailCleanWithCfg_spec (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateTailCleanWithCfg cfg p34? f) xs m Q X := by
  have hdenWf : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote _ rfl
  have hdenSp : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
    Func.renorm_spec hf h
  rw [Func.lateTailCleanWithCfg_eq]
  dsimp only
  by_cases hc :
      (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ cfg.lateTailMinSize) = true
  · simp only [hc, ↓reduceIte]
    exact FuncPass.runList_spec
      (lateTailCleanPasses cfg p34? (tflatLoops (reifyFunc f)) (tflatSize (reifyFunc f))
        (hasAnyGroup (reifyFunc f)) as rs)
      hdenWf hdenSp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hdenSp

/-- `Func.lateTailCleanWith` preserves well-formedness. -/
theorem Func.lateTailCleanWith_wf
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailCleanWith p34? f).Wf := by
  rw [Func.lateTailCleanWith_eq]
  exact Func.lateTailCleanWithCfg_wf {} p34? f

/-- `Func.lateTailCleanWith` refines function contracts. -/
theorem Func.lateTailCleanWith_spec
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailCleanWith p34? f) xs m Q X := by
  rw [Func.lateTailCleanWith_eq]
  exact Func.lateTailCleanWithCfg_spec {} p34? hf h

/-- `Func.lateTailClean` preserves well-formedness. -/
theorem Func.lateTailClean_wf {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailClean f).Wf := by
  rw [Func.lateTailClean_eq]
  exact Func.lateTailCleanWithCfg_wf {} none f

/-- `Func.lateTailClean` refines function contracts. -/
theorem Func.lateTailClean_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailClean f) xs m Q X := by
  rw [Func.lateTailClean_eq]
  exact Func.lateTailCleanWithCfg_spec {} none hf h

private def lateCondThreadPasses (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (as rs : List Ty) :
    List (FuncPass as rs) :=
  [ FuncPass.when cfg.condThread
      (fpOf (Func.condThreadLateOptWith p12?)
        (fun {_} _ => Func.condThreadLateOptWith_wf p12? _)
        (Func.condThreadLateOptWith_spec p12?))
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpDcePCfg cfg
  , FuncPass.whenPred cfg.tailDup
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.tailDup · {}) (fun hf => Func.tailDup_wf hf {})
        (fun {_} hf {_ _ _ _ _} hs => tailDup_wp hf {} hs))
  , fpOf (Func.lateTailCleanWithCfg cfg p34?)
      (fun {_} _ => Func.lateTailCleanWithCfg_wf cfg p34? _)
      (Func.lateTailCleanWithCfg_spec cfg p34?)
  , FuncPass.when cfg.mergeRets
      (fpOf Func.mergeRets Func.mergeRets_wf Func.mergeRets_spec) ]

/-- `Func.lateCondThreadWithCfg` preserves well-formedness. -/
theorem Func.lateCondThreadWithCfg_wf (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThreadWithCfg cfg p12? p34? f).Wf := by
  rw [Func.lateCondThreadWithCfg_eq]
  exact FuncPass.runList_wf (lateCondThreadPasses cfg p12? p34? as rs) hf

/-- `Func.lateCondThreadWithCfg` refines function contracts. -/
theorem Func.lateCondThreadWithCfg_spec (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCondThreadWithCfg cfg p12? p34? f) xs m Q X := by
  rw [Func.lateCondThreadWithCfg_eq]
  exact FuncPass.runList_spec (lateCondThreadPasses cfg p12? p34? as rs) hf h

/-- `Func.lateCondThreadWith` preserves well-formedness. -/
theorem Func.lateCondThreadWith_wf
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThreadWith p12? p34? f).Wf := by
  rw [Func.lateCondThreadWith_eq]
  exact Func.lateCondThreadWithCfg_wf {} p12? p34? hf

/-- `Func.lateCondThreadWith` refines function contracts. -/
theorem Func.lateCondThreadWith_spec
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCondThreadWith p12? p34? f) xs m Q X := by
  rw [Func.lateCondThreadWith_eq]
  exact Func.lateCondThreadWithCfg_spec {} p12? p34? hf h

/-- `Func.lateCondThread` preserves well-formedness. -/
theorem Func.lateCondThread_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThread f).Wf := by
  rw [Func.lateCondThread_eq]
  exact Func.lateCondThreadWithCfg_wf {} none none hf

/-- `Func.lateCondThread` refines function contracts. -/
theorem Func.lateCondThread_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCondThread f) xs m Q X := by
  rw [Func.lateCondThread_eq]
  exact Func.lateCondThreadWithCfg_spec {} none none hf h

private def fpRenormStage {as rs : List Ty} (p : FuncPass as rs) : FuncPass as rs where
  run f := Func.renorm (p.run f)
  wf _ := Func.renorm_wf _
  spec := fun {_} hf {_ _ _ _ _} hs => Func.renorm_spec (p.wf hf) (p.spec hf hs)

private def lateOptPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpRenormStage (fpOf (Func.lateCorePreWith cfg) (Func.lateCorePreWith_wf cfg)
      (Func.lateCorePreWith_spec cfg))
  , fpRenormStage (fpOf (Func.lateCorePostWith cfg) (Func.lateCorePostWith_wf cfg)
      (Func.lateCorePostWith_spec cfg))
  , fpRenormStage (fpOf (Func.lateCfgPreWithCfg cfg false false)
      (Func.lateCfgPreWithCfg_wf cfg false false) (Func.lateCfgPreWithCfg_spec cfg false false))
  , fpRenormStage (fpOf (Func.lateCfgPostWith cfg) (Func.lateCfgPostWith_wf cfg)
      (Func.lateCfgPostWith_spec cfg))
  , fpRenormStage (fpLoopRotate cfg)
  , fpRenormStage (FuncPass.when cfg.condThread
      (fpOf Func.condThreadLateOpt (fun {_} _ => Func.condThreadLateOpt_wf _)
        Func.condThreadLateOpt_spec))
  , fpRenormStage ⟨fun f =>
      let f6a := Func.fold f
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f6a) then 0 else cfg.dcePRounds
        Func.dceP f6a rds
      else f6a,
      fun hf => (fpDcePCfg cfg).wf (Func.fold_wf hf),
      fun {_} hf {_ _ _ _ _} hs => (fpDcePCfg cfg).spec (Func.fold_wf hf) (Func.fold_spec hf hs)⟩
  , fpRenormStage (FuncPass.whenPred cfg.tailDup
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.tailDup · {}) (fun hf => Func.tailDup_wf hf {})
        (fun {_} hf {_ _ _ _ _} hs => tailDup_wp hf {} hs)))
  , fpRenormStage (fpOf (Func.lateTailCleanWithCfg cfg none)
      (fun {_} _ => Func.lateTailCleanWithCfg_wf cfg none _)
      (Func.lateTailCleanWithCfg_spec cfg none))
  , fpRenormStage (FuncPass.when cfg.mergeRets
      (fpOf Func.mergeRets Func.mergeRets_wf Func.mergeRets_spec)) ]

/-- Post-`Legal` mid-end (`Func.lateOptWithCfg`) preserves well-formedness. -/
theorem Func.lateOptWithCfg_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (_hf : f.Wf) : (Func.lateOptWithCfg cfg f).Wf := by
  rw [Func.lateOptWithCfg_eq]
  cases !cfg.enableLate <;> exact Func.renorm_wf _

/-- Post-`Legal` mid-end (`Func.lateOptWithCfg`) refines function contracts. -/
theorem Func.lateOptWithCfg_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateOptWithCfg cfg f) xs m Q X := by
  rw [Func.lateOptWithCfg_eq]
  by_cases hl : cfg.enableLate = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact FuncPass.runList_spec (lateOptPasses cfg as rs) hf h
  · simp only [hl, Bool.not_false, ↓reduceIte]
    exact Func.renorm_spec hf h

/-- Post-`Legal` mid-end (`Func.lateOpt`) preserves well-formedness. -/
theorem Func.lateOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateOpt f).Wf := by
  rw [Func.lateOpt_eq]
  exact Func.lateOptWithCfg_wf {} hf

/-- Post-`Legal` mid-end (`Func.lateOpt`) refines function contracts across every pass. -/
theorem Func.lateOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateOpt f) xs m Q X := by
  rw [Func.lateOpt_eq]
  exact Func.lateOptWithCfg_spec {} hf h

/-- `Fn.renorm` unconditionally produces a well-formed function body. -/
theorem Fn.renorm_wf (fn : Fn) : (Fn.renorm fn).Wf :=
  Func.renorm_wf fn.body

/-- `Fn.renorm` refines function contracts for any well-formed function. -/
theorem Fn.renorm_spec {fn : Fn} (hf : fn.Wf) {Γ : Env}
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (Fn.renorm fn).body xs m Q X :=
  Func.renorm_spec hf h

private theorem denoteB_toTBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nv nl : Nat) (vs : List ((_t : Ty) × Unit))
    (ls : List ((_ts : List Ty) × Unit)) :
    {sig : List (List Ty)} → {bs : Blocks K KL rs sig} →
    (∀ {ts} (i : Member ts sig),
      (denote (fun _ => Unit) (fun _ => Unit)
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl)
        (pushTup (Tup.units ts) vs) ls).callsOk allowed exits) →
    (denoteB (fun _ => Unit) (fun _ => Unit) (toTBlocks bs nv nl) vs ls).callsOk allowed exits
  | _, .nil, _ => trivial
  | _, .cons _ _, h =>
      ⟨h .here, denoteB_toTBlocks_callsOk nv nl vs ls fun i => h (.there i)⟩

/-- Reification-denotation round-trip preserves `Expr.callsOk` unconditionally under `Wf`. -/
theorem denote_toTFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx K (fun _ => Unit)} {D : Ctx KL (fun _ => Unit)}
    {e₁ : Expr K KL rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (nv nl : Nat) (vs : List ((_t : Ty) × Unit)) (ls : List ((_ts : List Ty) × Unit)),
      e₂.callsOk allowed exits →
      (denote (fun _ => Unit) (fun _ => Unit) (toTFlat e₁ nv nl) vs ls).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArgs vs (idxArgs nv op₁.args) with
    | none => trivial
    | some _ => exact ih (Tup.levels ts nv) (Tup.units ts) (nv + ts.length) nl _ ls hc
  | roAddr _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    exact ih nv () (nv + 1) nl _ ls hc
  | fnAddr _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    exact ih nv () (nv + 1) nl _ ls hc
  | load _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs (idxArg nv _) with
    | none => trivial
    | some _ => exact ih nv () (nv + 1) nl _ ls hc
  | store _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ <;> cases denoteArg vs _ <;> first | trivial | exact ih nv nl vs ls hc
  | call _ _ _ ih =>
    intro nv nl vs ls ⟨hf, hc⟩
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ with
    | none => trivial
    | some _ =>
      exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
  | callTable _ _ _ _ ih =>
    intro nv nl vs ls ⟨hf, hc⟩
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ with
    | none => trivial
    | some _ =>
      cases denoteArgs vs _ with
      | none => trivial
      | some _ =>
        exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
  | callInd _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ with
    | none => trivial
    | some _ =>
      cases denoteArgs vs _ with
      | none => trivial
      | some _ =>
        exact ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc
  | stackalloc _ _ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    exact ⟨ihb nv () 0 () (nv + 1) 1 (⟨i64, ()⟩ :: vs) [⟨_, ()⟩] hb,
      ihk (Tup.levels _ nv) (Tup.units _) (nv + _) nl (pushTup (Tup.units _) vs) ls hk⟩
  | jnz _ _ _ iht ihe =>
    intro nv nl vs ls ⟨ht, he⟩
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ with
    | none => trivial
    | some _ => exact ⟨iht nv nl vs ls ht, ihe nv nl vs ls he⟩
  | jump _ _ =>
    intro nv nl vs ls _
    dsimp only [toTFlat, denote]
    cases lookupL ls _ _ <;> cases denoteArgs vs _ <;> trivial
  | ret _ =>
    intro nv nl vs ls _
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ <;> trivial
  | exit _ _ =>
    intro nv nl vs ls hf
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ <;> trivial
  | hlt => intro _ _ _ _ _; trivial
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    refine ⟨denoteB_toTBlocks_callsOk nv (nl + sig.length) vs _ fun i => ?_,
            ihk (Tup.levels sig nl) (Tup.units sig) nv (nl + sig.length) vs _ hk⟩
    exact ihb (Tup.levels sig nl) (Tup.units sig) i (Tup.levels _ nv) (Tup.units _)
      (nv + _) (nl + sig.length) _ _ (Blocks.callsOk_get hb i)

/-- `Func.renorm` preserves `callsOk` when the function body is `Wf`. -/
theorem Func.renorm_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((denoteFunc (reifyFunc f)) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  simpa [denoteFunc, reifyFunc] using
    denote_toTFlat_callsOk
      (hf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
      as.length 0 (pushTup (Tup.units as) []) [] hc

private theorem map_eq_append_split {α : Type _} {β : Type _} (f : α → β) :
    ∀ (l : List α) (pre : List β) (a : β) (post : List β),
      l.map f = pre ++ a :: post →
      ∃ pre₀ a₀ post₀, l = pre₀ ++ a₀ :: post₀ ∧
        pre = pre₀.map f ∧ a = f a₀ ∧ post = post₀.map f
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, [], a, post, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[], x, xs, rfl, rfl, h.1.symm, h.2.symm⟩
  | x :: xs, p :: ps, a, post, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨pre₀, a₀, post₀, hl, hpre, ha, hpost⟩ := map_eq_append_split f xs ps a post h.2
    exact ⟨x :: pre₀, a₀, post₀, by simp [hl], by simp [h.1, hpre], ha, hpost⟩

/-- Module correctness theorem for `Module.optInline`: acyclic inlining followed by AST
renormalization preserves `ModuleOk Γ`. -/
theorem Module.optInline_ok {Γ : Env} {M : Module} (maxSize : Nat := 40) :
    ModuleOk Γ M → ModuleOk Γ (M.optInline maxSize) := fun hM => by
  have hInl : ModuleOk Γ (M.inline maxSize) := Module.inline_ok maxSize hM
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · have hnames : (M.optInline maxSize).names = (M.inline maxSize).names := by
      simp [Module.optInline, Module.names, List.map_map, Function.comp_def, Fn.renorm]
    show (M.optInline maxSize).names.Nodup
    exact hnames ▸ hInl.nodup
  · dsimp only [Module.optInline] at hsplit
    obtain ⟨pre₀, fn₀, post₀, hl, hpre, rfl, _⟩ :=
      map_eq_append_split Fn.renorm (M.inline maxSize).fns pre fn post hsplit
    obtain ⟨hwf₀, hcalls₀, hspec₀⟩ := hInl.fnsOk pre₀ fn₀ post₀ hl
    have hsig : pre.map Fn.sig = pre₀.map Fn.sig := by
      rw [hpre, List.map_map]
      congr 1
    refine ⟨Fn.renorm_wf fn₀, ?_, fun xs m Q X hg => Fn.renorm_spec hwf₀ (hspec₀ xs m Q X hg)⟩
    dsimp only [Module.optInline, Module.inline] at hcalls₀ ⊢
    simpa [Fn.callsOk, Fn.renorm, hsig] using Func.renorm_callsOk hwf₀ hcalls₀

end LeanQbe.T
