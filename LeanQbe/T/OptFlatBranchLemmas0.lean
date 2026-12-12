module

public import LeanQbe.T.OptFlatBranch
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.TailDupLemmas

/-!
# Tail-Duplication Equivalence Proofs (`OptFlatBranchLemmas0`)

Proves exact `=` correspondence (`std3` axioms only) between the native `TFlat` pass
`OptFlatBranch.tailDupFlat` and `Func.tailDup`:

* `OptFlatBranch.tailDupWithPlanFlat_eq`
* `OptFlatBranch.tailDupOnceFlat_eq`
* `OptFlatBranch.tailDupLoopFlat_eq`
* `OptFlatBranch.tailDupFlat_eq`
* `OptFlatBranch.denoteFunc_tailDupFlat`
* `OptFlatBranch.tailDupFlat_wfCheck`
* `OptFlatBranch.tailDupFlatFn_toFn` / `OptFlatBranch.tailDupFlatFn_wfCheck`
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatBranch

open OptFlatPlanKit
open OptFlatSimKit
open TailDup

/-! ## 1. `validateDupPlanFlat` Equivalence -/

private theorem validateDupPlanFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (plan : DupPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tf.wfCheck Γ Δ = true →
      validateDupPlanFlat plan inLD inLE tf = validatePlan plan (denote UnitV BoolL tf vs ls)) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (sp : List DupAct × DupPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tb.wfCheck Γ Δ = true →
      validateDupBlocksFlat sp.1 sp.2 inLD inLE tb =
        validateDupBlocks sp.1 sp.2 (denoteB UnitV BoolL tb vs ls) ∧
      validateKeptBlocksFlat sp.1 sp.2 inLD inLE tb =
        validateKeptBlocks sp.1 sp.2 (denoteB UnitV BoolL tb vs ls)) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls => CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) ⟨
    fun plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ ha)
      dsimp only [denote]; rw [h]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (CtxTypes.push (Tup.units _) hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (.cons hΓ) (hmV.cons i64 ()) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      have hk := wf_fnAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (.cons hΓ) (hmV.cons i64 ()) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ ha)
      dsimp only [denote]; rw [h]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (.cons hΓ) (hmV.cons t ()) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      obtain ⟨_, hv'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hv)
      obtain ⟨_, ha'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ ha)
      dsimp only [denote]; rw [hv', ha']; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ hΓ hmV hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan f bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ ha)
      dsimp only [denote]; rw [h]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (CtxTypes.push (Tup.units bs) hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ bs _ _ k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      obtain ⟨_, hi'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hi)
      obtain ⟨_, ha'⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ ha)
      dsimp only [denote]; rw [hi', ha']; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (CtxTypes.push (Tup.units bs) hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ bs _ k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      obtain ⟨_, hf'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hf)
      obtain ⟨_, ha'⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ ha)
      dsimp only [denote]; rw [hf', ha']; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [validateDupPlanFlat, validatePlan]
        exact ih (outVD' := 0) (outLD' := 0) _ (CtxTypes.push (Tup.units bs) hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ _ ts body k hΓ _ hmV hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [validateDupPlanFlat, validatePlan]
        rw [ihb (outVD' := 0) (outLD' := 0) pb (.cons hΓ) (.cons .nil) (hmV.cons i64 ())
            ⟨.cons .nil, TrieCtxMatch.empty.cons ts (true : BoolL ts)⟩ hb,
          ihk (outVD' := 0) (outLD' := 0) pk (CtxTypes.push (Tup.units ts) hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      obtain ⟨_, hc'⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)
      dsimp only [denote]; rw [hc']; dsimp only
      cases plan with
      | node2 pt pe =>
        dsimp only [validateDupPlanFlat, validatePlan]; rw [iht pt ht, ihe pe he]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, hlk, hres⟩ := lookupL_eq_some_resolveLabel hlr.1 hlr.2 hj
      obtain ⟨_, hargs⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ ha)
      dsimp only [denote]; rw [hlk, hargs]; dsimp only
      cases plan with
      | leaf => dsimp only [validateDupPlanFlat, validatePlan]; rw [hres]; rfl
      | node1 _ | node2 _ _ | group _ _ _ => rfl,
    fun plan vs' hΓ _ _ _ hwf => by
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
      dsimp only [denote]; rw [h]; dsimp only; cases plan <;> rfl,
    fun plan _ args hΓ _ _ _ hwf => by
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
      dsimp only [denote]; rw [h]; dsimp only; cases plan <;> rfl,
    fun plan _ _ _ _ _ => by dsimp only [denote]; cases plan <;> rfl,
    @fun sig _ Δ _ _ inVD outVD inLD outLD inVE inLE plan bodies k _ hΔ _ hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote]
      cases plan with
      | group acts pbs pk =>
        dsimp only [validateDupPlanFlat, validatePlan]
        have hNo := ihB (outLD' := outLD) (acts, pbs)
          (ctxTypes_pushTup_rev (noDupBoolTup acts sig) hΔ)
          ⟨ctxTypes_pushTup_rev (noDupBoolTup acts sig) hlr.1,
           trieCtxMatch_insertTupEnv hlr.2 (noDupBoolTup acts sig)⟩ hb
        have hYes := ihB (outLD' := outLD) (acts, pbs)
          (ctxTypes_pushTup_rev (dupBoolTup acts sig) hΔ)
          ⟨ctxTypes_pushTup_rev (dupBoolTup acts sig) hlr.1,
           trieCtxMatch_insertTupEnv hlr.2 (dupBoolTup acts sig)⟩ hb
        have hk' := ihK (outLD' := outLD) pk (ctxTypes_pushTup_rev (dupBoolTup acts sig) hΔ)
          ⟨ctxTypes_pushTup_rev (dupBoolTup acts sig) hlr.1,
           trieCtxMatch_insertTupEnv hlr.2 (dupBoolTup acts sig)⟩ hk
        rw [hNo.1, hYes.2, hk']
      | leaf | node1 _ | node2 _ _ => rfl,
    fun ⟨acts, pbs⟩ _ _ _ _ _ => ⟨by
      cases pbs <;> cases acts <;> rfl,
    by
      cases pbs <;> cases acts <;> rfl⟩,
    fun ⟨acts, pbs⟩ b bs hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only
      cases pbs with
      | nil =>
        exact ⟨by cases acts with | nil => rfl | cons a _ => cases a <;> rfl,
               by cases acts with | nil => rfl | cons a _ => cases a <;> rfl⟩
      | cons pb pbs' =>
        cases acts with
        | nil => exact ⟨rfl, rfl⟩
        | cons a acts' =>
          have htl := ihs (acts', pbs') hbs
          have hhd := ih (outVD' := 0) (outLD' := 0) (inLD' := _) (inLE' := _) pb
            (ctxTypes_pushTup_rev (Tup.units _) hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hb
          refine ⟨?_, ?_⟩
          · cases a with
            | dup => exact congr (congrArg (· && ·) hhd) htl.1
            | keep | drop => exact htl.1
          · cases a with
            | keep => exact congr (congrArg (· && ·) hhd) htl.2
            | dup | drop => exact htl.2⟩

/-! ## 2. `rewriteDupFlat` Equivalence -/

/-- Simulation relation linking `PlanLFlat` payloads to PHOAS `TailDup.DupL K KL`. -/
private def DupLFlatMatch {rs ts : List Ty} : PlanLFlat rs ts → DupL K KL rs ts → Prop
  | .keep l₁, .keep l₂ => l₁ = l₂
  | .dead, .dead => True
  | .splice fFlat, .dup fPhoas =>
    ∀ outVD outLD args, fFlat outVD outLD args = toTFlat (fPhoas args) outVD outLD
  | _, _ => False

private theorem deadTupDup_match {rs : List Ty} :
    (sig : List (List Ty)) →
    TRel (fun _ => DupLFlatMatch (rs := rs)) (deadTupFlat sig) (TailDup.deadTup sig)
  | [] => .nil
  | _ :: sig => .cons trivial (deadTupDup_match sig)

private theorem expandDupKeepFlat_match {rs : List Ty} :
    (acts : List DupAct) → (sig : List (List Ty)) → (Js : Tup KL (filterActsSig acts sig)) →
    TRel (fun _ => DupLFlatMatch (rs := rs))
      (expandDupKeepFlat acts sig Js) (expandKeepLabels acts sig Js)
  | _, [], () => .nil
  | [], _ :: sig, () => .cons trivial (deadTupDup_match sig)
  | .keep :: acts, _ :: sig, (_, js) => .cons rfl (expandDupKeepFlat_match acts sig js)
  | .dup :: acts, _ :: sig, js
  | .drop :: acts, _ :: sig, js => .cons trivial (expandDupKeepFlat_match acts sig js)

private theorem rewriteKeptBlocks_nil_eq {rs : List Ty} :
    (acts : List DupAct) → {sig : List (List Ty)} →
    (bs : Blocks (Arg K) (DupL K KL rs) rs sig) → (ovd old : Nat) →
    toTBlocks (rewriteKeptBlocks acts .nil bs) ovd old =
      mkHltTBlocks (filterActsSig acts sig)
  | _, _, .nil, _, _ => rfl
  | [], _ :: _, .cons _ _, _, _ => rfl
  | .keep :: acts', _ :: _, .cons _ bs, ovd, old => by
    dsimp only [rewriteKeptBlocks, filterActsSig, toTBlocks, toTFlat, mkHltTBlocks]
    exact congrArg (TBlocks.cons .hlt) (rewriteKeptBlocks_nil_eq acts' bs ovd old)
  | .dup :: acts', _ :: _, .cons _ bs, ovd, old
  | .drop :: acts', _ :: _, .cons _ bs, ovd, old => by
    dsimp only [rewriteKeptBlocks, filterActsSig]
    exact rewriteKeptBlocks_nil_eq acts' bs ovd old

private theorem rewriteDupFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (plan : DupPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      TrieRelMatch (fun _ => DupLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteExpr plan (denote (Arg K) (DupL K KL rs) tf vs ls)) outVD outLD =
        rewriteDupFlat plan inVD inVE inLD inLE outVD outLD tf) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (sp : List DupAct × DupPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      TrieRelMatch (fun _ => DupLFlatMatch (rs := rs)) inLD inLE ls → tb.wfCheck Γ Δ = true →
      (∀ (lsF : Tup (PlanLFlat rs) sig) (lsP : Tup (DupL K KL rs) sig),
        TRel (fun _ => DupLFlatMatch (rs := rs)) lsF lsP →
        TRel (fun _ => DupLFlatMatch (rs := rs))
          (buildDupLabelsFlat sp.1 sp.2 inVD inVE inLD inLE tb lsF)
          (buildDupLabels sp.1 sp.2 (denoteB (Arg K) (DupL K KL rs) tb vs ls) lsP)) ∧
      toTBlocks (rewriteKeptBlocks sp.1 sp.2 (denoteB (Arg K) (DupL K KL rs) tb vs ls))
          outVD outLD =
        rewriteDupKeptBlocksFlat sp.1 sp.2 inVD inVE inLD inLE outVD outLD tb) := by
  refine relSim_mutual ⟨
    @fun ts _ Δ _ _ inVD outVD _ _ inVE _ plan op k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, flattenOp, toTFlat]
        refine congrArg (TFlat.let_ _) ?_
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        exact ih _ (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hmL hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        exact congrArg (TFlat.roAddr sym) (ih _ (.cons hΓ) (hmV.cons i64 (Arg.var outVD)) hmL hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hmL hwf ih => by
      have hk := wf_fnAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        exact congrArg (TFlat.fnAddr sym) (ih _ (.cons hΓ) (hmV.cons i64 (Arg.var outVD)) hmL hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ _ _ _ plan t a k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        exact congrArg (TFlat.load t _) (ih _ (.cons hΓ) (hmV.cons t (Arg.var outVD)) hmL hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan v a k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv,
        denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        exact congrArg (TFlat.store _ _) (ih _ hΓ hmV hmL hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ _ inVE _ hint plan f bs args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        refine congrArg (TFlat.call f bs _ · hint) ?_
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        exact ih _ (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ _ inVE _ plan tbl bs idx args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        refine congrArg (TFlat.callTable tbl bs _ _) ?_
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        exact ih _ (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ _ inVE _ plan fn bs args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 _ =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        refine congrArg (TFlat.callInd _ bs _) ?_
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        exact ih _ (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ inVD outVD _ _ inVE _ plan size align ts body k hΓ _ hmV hmL hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        have hmL' : TrieRelMatch (f₁ := PlanLFlat rs) (f₂ := DupL K KL rs)
            (fun ts => DupLFlatMatch (rs := rs) (ts := ts)) 1
            (Trie.empty.insert 0 ⟨ts, (PlanLFlat.keep 0 : PlanLFlat rs ts)⟩)
            ([⟨ts, (DupL.keep 0 : DupL K KL rs ts)⟩] : List ((ts : List Ty) × DupL K KL rs ts)) :=
          (TrieRelMatch.empty (R := fun ts => DupLFlatMatch (rs := rs) (ts := ts))).cons
            (show DupLFlatMatch (rs := rs) (PlanLFlat.keep 0) (DupL.keep 0) from rfl)
        rw [ihb (outVD' := outVD + 1) (outLD' := 1) pb (.cons hΓ) (.cons .nil)
            (hmV.cons i64 (Arg.var outVD)) hmL' hb,
          ihk (outVD' := outVD + ts.length) pk (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hk]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]; dsimp only
      cases plan with
      | node2 pt pe =>
        dsimp only [rewriteExpr, rewriteDupFlat, toTFlat]
        rw [iht pt ht, ihe pe he]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan j args hΓ hΔ hmV hmL hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hΔ hmL hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | leaf =>
        dsimp only [rewriteExpr, rewriteDupFlat]; rw [hres]
        cases w₁ with
        | keep l₁ =>
          cases w₂ with
          | keep l₂ => cases hm; rfl
          | dead | dup _ => exact False.elim hm
        | dead => cases w₂ with | keep _ | dup _ => exact False.elim hm | dead => rfl
        | splice _ =>
          cases w₂ with
          | keep _ | dead => exact False.elim hm
          | dup _ => exact (hm _ _ _).symm
      | node1 _ | node2 _ _ | group _ _ _ => rfl,
    fun plan vs' hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf]; dsimp only
      cases plan <;> rfl,
    fun plan _ args hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf]; dsimp only
      cases plan <;> rfl,
    fun plan _ _ _ _ _ => by dsimp only [denote]; cases plan <;> rfl,
    @fun sig _ Δ vs ls inVD outVD inLD outLD inVE inLE plan bodies k _ hΔ _ hmL hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote]
      cases plan with
      | group acts pbs pk =>
        dsimp only [rewriteExpr, rewriteDupFlat]
        by_cases hkeep : acts.any (· == .keep) = true
        · simp only [hkeep, ↓reduceIte]; dsimp only [toTFlat]
          have hno := expandDupKeepFlat_match (rs := rs) acts sig
            (Tup.levels (filterActsSig acts sig) outLD)
          have hdup := (ihB (outLD' := outLD) (acts, pbs) (ctxTypes_pushTup_rev _ hΔ)
            (TrieRelMatch.pushTup hno hmL) hb).1 _ _ hno
          have hΔ' := ctxTypes_pushTup_rev (buildDupLabels acts pbs
            (denoteB (Arg K) (DupL K KL rs) bodies vs
              (pushTup (expandKeepLabels acts sig (Tup.levels (filterActsSig acts sig) outLD)) ls))
            (expandKeepLabels acts sig (Tup.levels (filterActsSig acts sig) outLD))) hΔ
          have hb' := (ihB (outLD' := outLD + (filterActsSig acts sig).length) (acts, pbs)
            hΔ' (TrieRelMatch.pushTup hdup hmL) hb).2
          have hk' := ihK (outLD' := outLD + (filterActsSig acts sig).length) pk
            hΔ' (TrieRelMatch.pushTup hdup hmL) hk
          rw [hb', hk']
        · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
          have hno := deadTupDup_match (rs := rs) sig
          have hdup := (ihB (outLD' := outLD) (acts, pbs) (ctxTypes_pushTup_rev _ hΔ)
            (TrieRelMatch.pushTup hno hmL) hb).1 _ _ hno
          have hΔ' := ctxTypes_pushTup_rev (buildDupLabels acts pbs
            (denoteB (Arg K) (DupL K KL rs) bodies vs (pushTup (TailDup.deadTup sig) ls))
            (TailDup.deadTup sig)) hΔ
          exact ihK (outLD' := outLD) pk hΔ' (TrieRelMatch.pushTup hdup hmL) hk
      | leaf | node1 _ | node2 _ _ => rfl,
    fun ⟨acts, pbs⟩ _ _ _ _ _ => ⟨by
      intro lsF lsP hrel
      cases lsF; cases lsP; cases hrel; exact .nil,
    by cases pbs <;> cases acts <;> rfl⟩,
    @fun ts sig' _ Δ _ _ inVD outVD inLD outLD inVE inLE ⟨acts, pbs⟩ b bs
        hΓ _ hmV hmL hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only
      refine ⟨?_, ?_⟩
      · intro lsF lsP hrel
        rcases hrel with ⟨⟩ | ⟨hl, hls⟩
        cases pbs with
        | nil =>
          cases acts with
          | nil => exact .cons trivial (deadTupDup_match sig')
          | cons a _ => cases a <;> exact .cons trivial (deadTupDup_match sig')
        | cons pb pbs' =>
          cases acts with
          | nil => exact .cons trivial (deadTupDup_match sig')
          | cons a acts' =>
            have htl := (ihs (acts', pbs') hbs).1 _ _ hls
            cases a with
            | dup =>
              refine .cons (fun ovd old args => ?_) htl
              exact (ih (outVD' := ovd) (outLD' := old) pb
                (ctxTypes_pushTup_rev args hΓ) (trieCtxMatch_insertTupEnv hmV args) hmL hb).symm
            | keep => exact .cons hl htl
            | drop => exact .cons trivial htl
      · cases pbs with
        | nil =>
          cases acts with
          | nil => rfl
          | cons a acts' =>
            exact rewriteKeptBlocks_nil_eq (a :: acts') (.cons _ _) outVD outLD
        | cons pb pbs' =>
          cases acts with
          | nil => rfl
          | cons a acts' =>
            cases a with
            | keep =>
              have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
              rw [mkFreshVar_eq_toArgTup] at hfresh
              exact congr (congrArg TBlocks.cons
                (ih (outVD' := outVD + ts.length) (outLD' := outLD) pb
                  (ctxTypes_pushTup_rev _ hΓ) hfresh hmL hb))
                ((ihs (acts', pbs') hbs).2)
            | dup | drop => exact (ihs (acts', pbs') hbs).2⟩

/-! ## 3. `validateSpecPlanFlat` Equivalence -/

private theorem tupFreshWith_unitArg_eq :
    (ts : List Ty) → (xs : Tup K ts) → (n : Nat) →
    tupFreshWith (W := Arg UnitV) (fun _ _ => .var ()) ts xs n = toArgTup (Tup.units ts)
  | [], (), _ => rfl
  | _ :: ts, (_, xs), n => by
    dsimp only [tupFreshWith, Tup.units, toArgTup]
    rw [tupFreshWith_unitArg_eq ts xs (n + 1)]

private theorem listAll_vals_eq {ty : Ty} (f₁ f₂ : Val ty → Bool) :
    (vs : List (Val ty)) → (∀ v, f₁ v = f₂ v) → vs.all f₁ = vs.all f₂
  | [], _ => rfl
  | v :: vs, hf => by dsimp only [List.all]; rw [hf v, listAll_vals_eq f₁ f₂ vs hf]

private theorem validateSpecPlanFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (plan : SpecPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tf.wfCheck Γ Δ = true →
      validateSpecPlanFlat plan inVD inVE inLD inLE tf =
        validateSpecPlan plan (denote (Arg UnitV) SpecValidL tf vs ls)) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (sp : List BlockSpecAct × SpecPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tb.wfCheck Γ Δ = true →
      validateSpecBlocksFlat sp.1 sp.2 inVD inVE inLD inLE tb =
        validateSpecBlocks sp.1 sp.2 (denoteB (Arg UnitV) SpecValidL tb vs ls)) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls => CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) ⟨
    fun plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        cases hev : evalSpecLet? op.code (flattenArgs (resolveEnvArgs _ _ op.args)) with
        | none =>
          dsimp only
          exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk
        | some out =>
          dsimp only
          exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev out hΓ)
            (trieCtxMatch_insertTupEnv hmV out) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ) (hmV.cons i64 (Arg.var ())) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      have hk := wf_fnAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ) (hmV.cons i64 (Arg.var ())) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ) (hmV.cons t (Arg.var ())) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv,
        denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk hΓ hmV hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan f bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    fun plan _ _ ts body k hΓ _ hmV hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        rw [ihb (outVD' := 0) (outLD' := 0) pb (.cons hΓ) (.cons .nil) (hmV.cons i64 (Arg.var ()))
            ⟨.cons .nil, TrieCtxMatch.empty.cons ts (SpecL.keep () : SpecValidL ts)⟩ hb,
          ihk (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]; dsimp only
      cases plan with
      | node2 pt pe =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        cases flattenArg (resolveEnvArg _ _ c) with
        | imm b => cases b <;> dsimp only <;> first | exact iht pt ht | exact ihe pe he
        | var _ => dsimp only; rw [iht pt ht, ihe pe he]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, hlk, hres⟩ := lookupL_eq_some_resolveLabel hlr.1 hlr.2 hj
      dsimp only [denote]
      rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | leaf => dsimp only [validateSpecPlanFlat, validateSpecPlan]; rw [hres]
      | node1 _ | node2 _ _ | group _ _ _ => rfl,
    fun plan vs' hΓ _ _ _ hwf => by
      obtain ⟨_, hargs⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
      dsimp only [denote]; rw [hargs]; dsimp only
      cases plan <;> rfl,
    fun plan f args hΓ _ _ _ hwf => by
      obtain ⟨_, hargs⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
      dsimp only [denote]; rw [hargs]; dsimp only
      cases plan <;> rfl,
    fun plan _ _ _ _ _ => by dsimp only [denote]; cases plan <;> rfl,
    @fun sig _ Δ _ _ inVD outVD inLD outLD inVE inLE plan bodies k _ hΔ _ hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote]
      cases plan with
      | group acts pbs pk =>
        dsimp only [validateSpecPlanFlat, validateSpecPlan]
        let ls := buildSpecLabels acts sig (Tup.units (specGroupSig acts sig))
        have hlr' : CtxTypes (pushTypes sig Δ) (pushTup ls _) ∧
            TrieCtxMatch (inLD + sig.length) (insertTupEnv inLD inLE ls) (pushTup ls _) :=
          ⟨ctxTypes_pushTup_rev ls hlr.1, trieCtxMatch_insertTupEnv hlr.2 ls⟩
        rw [ihB (outLD' := outLD) (acts, pbs) hlr'.1 hlr' hb,
          ihK (outLD' := outLD) pk hlr'.1 hlr' hk]
      | leaf | node1 _ | node2 _ _ => rfl,
    fun ⟨acts, pbs⟩ _ _ _ _ _ => by cases pbs <;> cases acts <;> rfl,
    @fun ts _ _ _ _ _ _ _ _ _ _ _ ⟨acts, pbs⟩ b bs hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only
      cases pbs with
      | nil => cases acts <;> rfl
      | cons pb pbs' =>
        cases acts with
        | nil => rfl
        | cons a acts' =>
          have htl := ihs (acts', pbs') hbs
          have hkeep := ih (outVD' := 0) (outLD' := 0) pb
            (ctxTypes_pushTup_rev (toArgTup (Tup.units ts)) hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hb
          cases a with
          | keep => exact congr (congrArg (· && ·) hkeep) htl
          | spec p ty vals keepOrig =>
            change ((match specMember? p ty ts with
              | none => validateSpecPlanFlat pb _ (insertTupEnv _ _ (toArgTup (Tup.units ts))) _ _ b
              | some m =>
                (!keepOrig ||
                  validateSpecPlanFlat pb _ (insertTupEnv _ _ (toArgTup (Tup.units ts))) _ _ b) &&
                vals.all (fun v => validateSpecPlanFlat pb _
                  (insertTupEnv _ _
                    (specInsertTupMem m (.imm v) (toArgTup (Tup.units (specEraseMem m))))) _ _ b))
              && validateSpecBlocksFlat acts' pbs' _ _ _ _ bs) =
              ((match specMember? p ty ts with
              | none => validateSpecPlan pb (denote (Arg UnitV) SpecValidL b
                  (pushTup (toArgTup (Tup.units ts)) _) _)
              | some m =>
                (!keepOrig || validateSpecPlan pb (denote (Arg UnitV) SpecValidL b
                  (pushTup (toArgTup (Tup.units ts)) _) _)) &&
                vals.all (fun v => validateSpecPlan pb (denote (Arg UnitV) SpecValidL b
                  (pushTup
                    (specInsertTupMem m (.imm v) (toArgTup (Tup.units (specEraseMem m)))) _) _)))
              && validateSpecBlocks acts' pbs' (denoteB (Arg UnitV) SpecValidL bs _ _))
            cases specMember? p ty ts with
            | none => exact congr (congrArg (· && ·) hkeep) htl
            | some m =>
              have hv : vals.all (fun v => validateSpecPlanFlat pb _ (insertTupEnv _ _
                    (specInsertTupMem m (.imm v) (toArgTup (Tup.units (specEraseMem m)))))
                    _ _ b) =
                  vals.all (fun v => validateSpecPlan pb (denote (Arg UnitV) SpecValidL b
                    (pushTup
                      (specInsertTupMem m (.imm v) (toArgTup (Tup.units (specEraseMem m)))) _)
                    _)) :=
                listAll_vals_eq _ _ vals fun v =>
                  ih (outVD' := 0) (outLD' := 0) pb
                    (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hb
              dsimp only; rw [hkeep, hv, htl]⟩

/-! ## 4. `rewriteSpecFlat` Equivalence -/

private theorem toTFlat_emitSpecL {rs ts : List Ty} (l : SpecL KL ts) (args : Tup (Arg K) ts)
    (ovd old : Nat) :
    toTFlat (l.emit (rs := rs) args) ovd old = emitSpecLFlat ovd old args l := by
  cases l with
  | keep _ => rfl
  | spec m orig? clones =>
    dsimp only [SpecL.emit, emitSpecLFlat]
    cases specGetTupMem m args with
    | var _ => cases orig? <;> rfl
    | imm c =>
      dsimp only
      cases clones.find? (fun p => p.1 == c) with
      | some _ => rfl
      | none => cases orig? <;> rfl

private theorem toTBlocks_specBlocksAppend {rs : List Ty} :
    {s₁ s₂ : List (List Ty)} →
    (bs₁ : Blocks K KL rs s₁) → (bs₂ : Blocks K KL rs s₂) → (ovd old : Nat) →
    toTBlocks (specBlocksAppend bs₁ bs₂) ovd old =
      specBlocksAppendFlat (toTBlocks bs₁ ovd old) (toTBlocks bs₂ ovd old)
  | [], _, .nil, _, _, _ => rfl
  | _ :: _, _, .cons _ bs₁, bs₂, ovd, old =>
    congrArg (TBlocks.cons _) (toTBlocks_specBlocksAppend bs₁ bs₂ ovd old)

private theorem toTBlocks_condConsSpecBlock {rs ts : List Ty} (b : Bool)
    (blk : Unit → Tup K ts → Expr K KL rs) {rest : List (List Ty)} (tl : Blocks K KL rs rest)
    (ovd old : Nat) :
    toTBlocks (condConsSpecBlock b blk tl) ovd old =
      condConsSpecBlockFlat b (fun _ => toTFlat (blk () (Tup.levels ts ovd)) (ovd + ts.length) old)
        (toTBlocks tl ovd old) := by
  cases b <;> rfl

private theorem toTBlocks_mapSpecBlocks {rs ts' : List Ty} {ty : Ty} :
    (vals : List (Val ty)) → (f : Val ty → Tup K ts' → Expr K KL rs) → (ovd old : Nat) →
    toTBlocks (mapSpecBlocks vals f) ovd old =
      mapSpecBlocksFlat vals (fun v => toTFlat (f v (Tup.levels ts' ovd)) (ovd + ts'.length) old)
  | [], _, _, _ => rfl
  | _ :: vs, f, ovd, old => by
    dsimp only [mapSpecBlocks, toTBlocks, mapSpecBlocksFlat]
    rw [toTBlocks_mapSpecBlocks vs f ovd old]

private theorem toTBlocks_mkSpecCurBlocks {rs ts : List Ty} {ty : Ty} (keepOrig : Bool)
    (vals : List (Val ty))
    (rwOrig : Tup K ts → Expr K KL rs)
    (rwVal : (m : Member ty ts) → Val ty → Tup K (specEraseMem m) → Expr K KL rs)
    (rwOrigF : TFlat rs) (rwValF : (m : Member ty ts) → Val ty → TFlat rs)
    (ovd old : Nat)
    (ho : toTFlat (rwOrig (Tup.levels ts ovd)) (ovd + ts.length) old = rwOrigF)
    (hv : ∀ m v, toTFlat (rwVal m v (Tup.levels (specEraseMem m) ovd))
        (ovd + (specEraseMem m).length) old = rwValF m v) :
    (sp : Option (Member ty ts)) →
    toTBlocks (mkSpecCurBlocks keepOrig vals rwOrig rwVal sp) ovd old =
      mkSpecCurBlocksFlat keepOrig vals rwOrigF rwValF sp
  | none => by
    dsimp only [mkSpecCurBlocks, toTBlocks, mkSpecCurBlocksFlat]
    exact congrArg (fun x => TBlocks.cons x .nil) ho
  | some m => by
    dsimp only [mkSpecCurBlocks, mkSpecCurBlocksFlat]
    rw [toTBlocks_condConsSpecBlock, ho, toTBlocks_mapSpecBlocks]
    exact congrArg (condConsSpecBlockFlat (ts := ts) keepOrig (fun _ => rwOrigF)) (by
      induction vals with
      | nil => rfl
      | cons v vs ihv =>
        dsimp only [mapSpecBlocksFlat]
        rw [hv m v, ihv])

private theorem toTBlocks_mkSpecHltBlocks {rs : List Ty} :
    (sig : List (List Ty)) → (ovd old : Nat) →
    toTBlocks (mkSpecHltBlocks (V := K) (L := KL) (rs := rs) sig) ovd old = mkHltTBlocks sig
  | [], _, _ => rfl
  | _ :: sig, ovd, old => by
    dsimp only [mkSpecHltBlocks, toTBlocks, toTFlat, mkHltTBlocks]
    rw [toTBlocks_mkSpecHltBlocks sig ovd old]

private theorem rewriteSpecBlocks_nil_eq {rs : List Ty} :
    (acts : List BlockSpecAct) → {sig : List (List Ty)} →
    (bs : Blocks (Arg K) (SpecL KL) rs sig) → (ovd old : Nat) →
    toTBlocks (rewriteSpecBlocks acts .nil bs) ovd old = mkHltTBlocks (specGroupSig acts sig)
  | _, [], .nil, ovd, old => toTBlocks_mkSpecHltBlocks _ ovd old
  | [], _ :: _, .cons _ _, ovd, old => toTBlocks_mkSpecHltBlocks _ ovd old
  | _ :: _, _ :: _, .cons _ _, ovd, old => toTBlocks_mkSpecHltBlocks _ ovd old

private theorem rewriteSpecFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (plan : SpecPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteSpecExpr plan (denote (Arg K) (SpecL KL) tf vs ls)) outVD outLD =
        rewriteSpecFlat plan inVD inVE inLD inLE outVD outLD tf) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (sp : List BlockSpecAct × SpecPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) → tb.wfCheck Γ Δ = true →
      toTBlocks (rewriteSpecBlocks sp.1 sp.2 (denoteB (Arg K) (SpecL KL) tb vs ls)) outVD outLD =
        rewriteSpecBlocksFlat sp.1 sp.2 inVD inVE inLD inLE outVD outLD tb) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls => CtxTypes Δ ls ∧ TrieCtxMatch inLD inLE ls) ⟨
    @fun ts _ Δ _ _ inVD outVD _ outLD inVE _ plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat]
        cases evalSpecLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args)) with
        | none =>
          dsimp only [toTFlat]
          have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
          rw [mkFreshVar_eq_toArgTup] at hfresh
          refine congrArg (TFlat.let_ _)
            (ih (outVD' := outVD + ts.length) (outLD' := outLD) pk
              (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hk)
        | some out =>
          dsimp only
          exact ih (outVD' := outVD) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev out hΓ) (trieCtxMatch_insertTupEnv hmV out) hlr hk
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ outLD _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        refine congrArg (TFlat.roAddr sym)
          (ih (outVD' := outVD + 1) (outLD' := outLD) pk (.cons hΓ)
            (hmV.cons i64 (Arg.var outVD)) hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ outLD _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      have hk := wf_fnAddr hwf
      dsimp only [denote]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        refine congrArg (TFlat.fnAddr sym)
          (ih (outVD' := outVD + 1) (outLD' := outLD) pk (.cons hΓ)
            (hmV.cons i64 (Arg.var outVD)) hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ _ outVD _ outLD _ _ plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        refine congrArg (TFlat.load t _)
          (ih (outVD' := outVD + 1) (outLD' := outLD) pk (.cons hΓ)
            (hmV.cons t (Arg.var outVD)) hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ _ outVD _ outLD _ _ plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv,
        denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        refine congrArg (TFlat.store _ _)
          (ih (outVD' := outVD) (outLD' := outLD) pk hΓ hmV hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ outLD inVE _ hint plan f bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        refine congrArg (TFlat.call f bs _ · hint)
          (ih (outVD' := outVD + bs.length) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ outLD inVE _ plan tbl bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        refine congrArg (TFlat.callTable tbl bs _ _)
          (ih (outVD' := outVD + bs.length) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ _ Δ _ _ inVD outVD _ outLD inVE _ plan fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf,
        denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | node1 pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV bs outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        refine congrArg (TFlat.callInd _ bs _)
          (ih (outVD' := outVD + bs.length) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hk)
      | leaf | node2 _ _ | group _ _ _ => rfl,
    @fun _ Δ _ _ inVD outVD _ outLD inVE _ plan size align ts body k hΓ _ hmV hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
        rw [mkFreshVar_eq_toArgTup] at hfresh
        rw [ihb (outVD' := outVD + 1) (outLD' := 1) pb (.cons hΓ) (.cons .nil)
            (hmV.cons i64 (Arg.var outVD))
            ⟨.cons .nil, TrieCtxMatch.empty.cons ts (SpecL.keep 0)⟩ hb,
          ihk (outVD' := outVD + ts.length) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hk]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]; dsimp only
      cases plan with
      | node2 pt pe =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat]
        cases flattenArg (resolveEnvArg _ _ c) with
        | imm b => cases b <;> dsimp only <;> first | exact iht pt ht | exact ihe pe he
        | var v => dsimp only [toTFlat]; rw [iht pt ht, ihe pe he]
      | leaf | node1 _ | group _ _ _ => rfl,
    fun plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w, hlk, hres⟩ := lookupL_eq_some_resolveLabel hlr.1 hlr.2 hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]; dsimp only
      cases plan with
      | leaf =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat]; rw [hres]; dsimp only
        exact toTFlat_emitSpecL w _ _ _
      | node1 _ | node2 _ _ | group _ _ _ => rfl,
    fun plan vs' hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf]; dsimp only
      cases plan <;> rfl,
    fun plan f args hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf]; dsimp only
      cases plan <;> rfl,
    fun plan _ _ _ _ _ => by dsimp only [denote]; cases plan <;> rfl,
    @fun sig _ Δ _ _ inVD outVD inLD outLD inVE inLE plan bodies k _ hΔ _ hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote]
      cases plan with
      | group acts pbs pk =>
        dsimp only [rewriteSpecExpr, rewriteSpecFlat, toTFlat]
        let outSig := specGroupSig acts sig
        let ls := buildSpecLabels acts sig (Tup.levels outSig outLD)
        have hlr' : CtxTypes (pushTypes sig Δ) (pushTup ls _) ∧
            TrieCtxMatch (inLD + sig.length) (insertTupEnv inLD inLE ls) (pushTup ls _) :=
          ⟨ctxTypes_pushTup_rev ls hlr.1, trieCtxMatch_insertTupEnv hlr.2 ls⟩
        rw [ihB (outLD' := outLD + outSig.length) (acts, pbs) hlr'.1 hlr' hb,
          ihK (outLD' := outLD + outSig.length) pk hlr'.1 hlr' hk]
      | leaf | node1 _ | node2 _ _ => rfl,
    @fun _ _ _ _ inVD outVD _ outLD _ _ ⟨acts, pbs⟩ _ _ _ _ _ => by
      dsimp only
      cases pbs <;> cases acts <;> exact toTBlocks_mkSpecHltBlocks _ outVD outLD,
    @fun ts sig' _ Δ _ _ inVD outVD inLD outLD inVE inLE ⟨acts, pbs⟩ b bs
        hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only
      cases pbs with
      | nil =>
        cases acts with
        | nil => exact toTBlocks_mkSpecHltBlocks _ outVD outLD
        | cons a acts' => exact rewriteSpecBlocks_nil_eq (a :: acts') (.cons _ _) outVD outLD
      | cons pb pbs' =>
        cases acts with
        | nil => exact toTBlocks_mkSpecHltBlocks _ outVD outLD
        | cons a acts' =>
          have hfresh := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var od) hmV ts outVD
          rw [mkFreshVar_eq_toArgTup] at hfresh
          have horig := ih (outVD' := outVD + ts.length) (outLD' := outLD) pb
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hb
          refine (toTBlocks_specBlocksAppend _ _ outVD outLD).trans
            ((congrArg (fun h => specBlocksAppendFlat h _) ?_).trans
              (congrArg (specBlocksAppendFlat _) (ihs (acts', pbs') hbs)))
          cases a with
          | keep => exact congrArg (fun x => TBlocks.cons x .nil) horig
          | spec p ty vals keepOrig =>
            exact toTBlocks_mkSpecCurBlocks keepOrig vals
              (fun xs => rewriteSpecExpr pb
                (denote (Arg K) (SpecL KL) b (pushTup (toArgTup xs) _) _))
              (fun m v xs => rewriteSpecExpr pb (denote (Arg K) (SpecL KL) b
                (pushTup (specInsertTupMem m (.imm v) (toArgTup xs)) _) _))
              _ _ outVD outLD horig (fun m v =>
                ih (outVD' := outVD + (specEraseMem m).length) (outLD' := outLD) pb
                  (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hb)
              (specMember? p ty ts)⟩

/-! ## 5. Public `tailDupFlat` Equivalence Theorems -/

/-- `constSpecWithPlanFlat as plan tf = reifyFunc (Func.constSpecWithPlan plan (denoteFunc tf))`
under `wfCheck = true`. -/
public theorem constSpecWithPlanFlat_eq {as rs : List Ty} (plan : SpecPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    constSpecWithPlanFlat as plan tf =
      reifyFunc (Func.constSpecWithPlan plan (denoteFunc (as := as) tf)) := by
  dsimp only [constSpecWithPlanFlat, Func.constSpecWithPlan, denoteFunc, reifyFunc]
  have hmU := trieCtxMatch_initEnv (W := Arg UnitV) (fun {t} _ _ => (.var () : Arg UnitV t)) as
  rw [tupFreshWith_unitArg_eq] at hmU
  have hval := validateSpecPlanFlat_both.1 tf plan
    (ctxTypes_pushTup_rev (toArgTup (Tup.units as)) .nil) .nil hmU ⟨.nil, TrieCtxMatch.empty⟩ hwf
    (_outVD := 0) (_outLD := 0)
  rw [hval]
  by_cases hval' : validateSpecPlan plan
      (denote (Arg UnitV) SpecValidL tf (pushTup (toArgTup (Tup.units as)) []) []) = true
  · simp only [hval', ↓reduceIte]
    have hmV := trieCtxMatch_initEnv (fun x _ => Arg.var x) as
    rw [tupFreshVar_eq_toArgTup] at hmV
    have hrw := rewriteSpecFlat_both.1 tf plan (ctxTypes_pushTup_rev _ .nil) .nil hmV
      ⟨.nil, TrieCtxMatch.empty⟩ hwf (outVD := as.length) (outLD := 0)
    exact hrw.symm
  · simp only [hval', Bool.false_eq_true, ↓reduceIte]
    exact (reifyFunc_denoteFunc_eq tf hwf).symm

/-- `constSpecOnceFlat` agrees with `Func.constSpecOnce` on `changed` and reifies `.1`. -/
public theorem constSpecOnceFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (constSpecOnceFlat as tf).1 =
        reifyFunc (Func.constSpecOnce (denoteFunc (as := as) tf)).1 ∧
      (constSpecOnceFlat as tf).2 =
        (Func.constSpecOnce (denoteFunc (as := as) tf)).2 := by
  dsimp only [constSpecOnceFlat, Func.constSpecOnce]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split
  · exact ⟨constSpecWithPlanFlat_eq _ tf hwf, rfl⟩
  · exact ⟨(reifyFunc_denoteFunc_eq tf hwf).symm, rfl⟩

/-- `constSpecLoopFlat` matches `Func.constSpecLoop` on `.2` and reifies `.1` under `wfCheck`. -/
public theorem constSpecLoopFlat_eq {as rs : List Ty} :
    (fuel : Nat) → (tf : TFlat rs) → tf.wfCheck (pushTypes as []) [] = true →
    (constSpecLoopFlat as fuel tf).1 =
        reifyFunc (Func.constSpecLoop fuel (denoteFunc (as := as) tf)).1 ∧
      (constSpecLoopFlat as fuel tf).2 =
        (Func.constSpecLoop fuel (denoteFunc (as := as) tf)).2
  | 0, tf, hwf => ⟨(reifyFunc_denoteFunc_eq tf hwf).symm, rfl⟩
  | fuel + 1, tf, hwf => by
    dsimp only [constSpecLoopFlat, Func.constSpecLoop]
    have h1 := constSpecOnceFlat_eq tf hwf
    rw [h1.2]
    by_cases hch : (Func.constSpecOnce (denoteFunc (as := as) tf)).2 = true
    · simp only [hch, ↓reduceIte]
      have hwf1 : (Func.constSpecOnce (denoteFunc (as := as) tf)).1.Wf :=
        Func.constSpecOnce_wf
      have hwfFlat : (constSpecOnceFlat as tf).1.wfCheck (pushTypes as []) [] = true := by
        rw [h1.1]; exact PassFlatKit.reifyFunc_wfCheck hwf1
      have hrec := constSpecLoopFlat_eq fuel (constSpecOnceFlat as tf).1 hwfFlat
      rw [hrec.1, h1.1]
      exact ⟨congrArg reifyFunc (congrArg (fun f => (Func.constSpecLoop fuel f).1)
        (Func.renorm_eq_self hwf1)), trivial⟩
    · have hchf : (Func.constSpecOnce (denoteFunc (as := as) tf)).2 = false :=
        Bool.eq_false_iff.mpr hch
      simp only [hchf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1.1, trivial⟩

/-- `tailDupWithPlanFlat as plan tf = reifyFunc (Func.tailDupWithPlan plan (denoteFunc tf))`
under `wfCheck = true`. -/
public theorem tailDupWithPlanFlat_eq {as rs : List Ty} (plan : DupPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    tailDupWithPlanFlat as plan tf =
      reifyFunc (Func.tailDupWithPlan plan (denoteFunc (as := as) tf)) := by
  dsimp only [tailDupWithPlanFlat, Func.tailDupWithPlan, denoteFunc, reifyFunc]
  have hmU := trieCtxMatch_insertTupEnv (W := UnitV) .empty (Tup.units as)
  rw [Nat.zero_add] at hmU
  have hval := validateDupPlanFlat_both.1 tf plan
    (ctxTypes_pushTup_rev (Tup.units as) .nil) .nil hmU ⟨.nil, TrieCtxMatch.empty⟩ hwf
    (_outVD := 0) (_outLD := 0)
  rw [hval]
  by_cases hval' : validatePlan plan (denote UnitV BoolL tf (pushTup (Tup.units as) []) []) = true
  · simp only [hval', ↓reduceIte]
    have hmV := trieCtxMatch_initEnv (fun x _ => Arg.var x) as
    rw [tupFreshVar_eq_toArgTup] at hmV
    have hrw := rewriteDupFlat_both.1 tf plan (ctxTypes_pushTup_rev _ .nil) .nil hmV
      (TrieRelMatch.empty (fun _ => DupLFlatMatch (rs := rs))) hwf (outVD := as.length) (outLD := 0)
    exact hrw.symm
  · simp only [hval', Bool.false_eq_true, ↓reduceIte]
    exact (reifyFunc_denoteFunc_eq tf hwf).symm

/-- `tailDupOnceFlat` agrees with `Func.tailDupOnce` on `changed` and reifies `.1`. -/
public theorem tailDupOnceFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (cfg : TailDupConfig := {}) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (tailDupOnceFlat as tf cfg).1 =
        reifyFunc (Func.tailDupOnce (denoteFunc (as := as) tf) cfg).1 ∧
      (tailDupOnceFlat as tf cfg).2 =
        (Func.tailDupOnce (denoteFunc (as := as) tf) cfg).2 := by
  dsimp only [tailDupOnceFlat, Func.tailDupOnce]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split
  · exact ⟨tailDupWithPlanFlat_eq _ tf hwf, rfl⟩
  · exact ⟨(reifyFunc_denoteFunc_eq tf hwf).symm, rfl⟩

/-- `tailDupLoopFlat` matches `reifyFunc ∘ Func.tailDupLoop` under `wfCheck = true`. -/
public theorem tailDupLoopFlat_eq {as rs : List Ty} (cfg : TailDupConfig) :
    (fuel : Nat) → (tf : TFlat rs) → tf.wfCheck (pushTypes as []) [] = true →
    tailDupLoopFlat as cfg fuel tf =
      reifyFunc (Func.tailDupLoop cfg fuel (denoteFunc (as := as) tf))
  | 0, tf, hwf => (reifyFunc_denoteFunc_eq tf hwf).symm
  | fuel + 1, tf, hwf => by
    dsimp only [tailDupLoopFlat, Func.tailDupLoop]
    have h1 := tailDupOnceFlat_eq tf cfg hwf
    rw [h1.2]
    split
    · have hwf1 : (Func.tailDupOnce (denoteFunc (as := as) tf) cfg).1.Wf :=
        Func.tailDupOnce_wf cfg
      have hwfFlat : (tailDupOnceFlat as tf cfg).1.wfCheck (pushTypes as []) [] = true := by
        rw [h1.1]; exact PassFlatKit.reifyFunc_wfCheck hwf1
      rw [tailDupLoopFlat_eq cfg fuel (tailDupOnceFlat as tf cfg).1 hwfFlat, h1.1]
      exact congrArg reifyFunc (congrArg (Func.tailDupLoop cfg fuel) (Func.renorm_eq_self hwf1))
    · exact h1.1

/-- `tailDupFlat as tf cfg = reifyFunc (Func.tailDup (denoteFunc tf) cfg)` under
`wfCheck = true`. -/
public theorem tailDupFlat_eq {as rs : List Ty} (tf : TFlat rs) (cfg : TailDupConfig := {})
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    tailDupFlat as tf cfg = reifyFunc (Func.tailDup (denoteFunc (as := as) tf) cfg) := by
  unfold tailDupFlat Func.tailDup
  have h1 := tailDupLoopFlat_eq cfg cfg.maxIters tf hwf
  cases cfg.constSpec
  · exact h1
  · simp only [↓reduceIte]
    have hf1 : (Func.tailDupLoop cfg cfg.maxIters (denoteFunc (as := as) tf)).Wf :=
      Func.tailDupLoop_wf cfg cfg.maxIters (Func.wf_of_denote tf rfl)
    have hwf1 : (tailDupLoopFlat as cfg cfg.maxIters tf).wfCheck (pushTypes as []) [] = true := by
      rw [h1]; exact PassFlatKit.reifyFunc_wfCheck hf1
    have h2 :=
      constSpecLoopFlat_eq cfg.constSpecIters (tailDupLoopFlat as cfg cfg.maxIters tf) hwf1
    have hch :
        (constSpecLoopFlat as cfg.constSpecIters (tailDupLoopFlat as cfg cfg.maxIters tf)).2 =
        (Func.constSpecLoop cfg.constSpecIters
          (Func.tailDupLoop cfg cfg.maxIters (denoteFunc (as := as) tf))).2 := by
      rw [h2.2, h1]; exact congrArg (fun f => (Func.constSpecLoop cfg.constSpecIters f).2)
        (Func.renorm_eq_self hf1)
    have hres1 :
        (constSpecLoopFlat as cfg.constSpecIters (tailDupLoopFlat as cfg cfg.maxIters tf)).1 =
        reifyFunc (Func.constSpecLoop cfg.constSpecIters
          (Func.tailDupLoop cfg cfg.maxIters (denoteFunc (as := as) tf))).1 := by
      rw [h2.1, h1]
      exact congrArg reifyFunc
        (congrArg (fun f => (Func.constSpecLoop cfg.constSpecIters f).1) (Func.renorm_eq_self hf1))
    rw [hch]
    split
    · have hf2 : (Func.constSpecLoop cfg.constSpecIters
          (Func.tailDupLoop cfg cfg.maxIters (denoteFunc (as := as) tf))).1.Wf :=
        Func.constSpecLoop_wf cfg.constSpecIters hf1
      have hwf2 : (constSpecLoopFlat as cfg.constSpecIters
          (tailDupLoopFlat as cfg cfg.maxIters tf)).1.wfCheck (pushTypes as []) [] = true := by
        rw [hres1]; exact PassFlatKit.reifyFunc_wfCheck hf2
      have h3 := (tailDupOnceFlat_eq _ cfg hwf2).1
      rw [h3, hres1]
      exact congrArg reifyFunc (congrArg (fun f => (Func.tailDupOnce f cfg).1)
        (Func.renorm_eq_self hf2))
    · exact hres1

public section
flat_pass_corollaries_tail cfg : TailDupConfig := {},
  tailDupFlat, Func.tailDup, Func.tailDup_wf,
  tailDupFlat_eq, denoteFunc_tailDupFlat, tailDupFlat_wfCheck,
  tailDupFlatFn, tailDupFlatFn_toFn, tailDupFlatFn_wfCheck
end

end OptFlatBranch
end LeanQbe.T